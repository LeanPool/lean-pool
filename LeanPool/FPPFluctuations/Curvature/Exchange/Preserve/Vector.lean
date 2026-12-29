/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Preserve.Geometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Preserve.Arrays
import LeanPool.FPPFluctuations.Curvature.Identity.Equal.Matched

/-! Preservation of each site's vector from confinement and matching exterior arrays. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

private theorem preserve_sample_eq_inside_change_cuts {μ : PtNorm 1} {t D h : ℝ} {k r : ℕ}
    {o ō : Site} (hh : h < 1 / 2) (hr : 0 < r) {x y : PairSample}
    (hxy : EqOn x y (pairRegion (changeRegion t r (scaleW μ r t) D
      (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō))ᶜ)
    (e : Bool) (c : RCoord)
    (hc : |(edgeMidpoint c.2).1 - ((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ)| ≤ h * r) :
    sampleOf e x c = sampleOf e y c := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hcut : h * (r : ℝ) < r / 2 := by
    linarith only [mul_lt_mul_of_pos_right hh hr']
  apply hxy
  change (e, c) ∉ _
  cases e with
  | false =>
    rintro (⟨_, hs⟩ | ⟨hf, _⟩)
    · apply (not_lt_of_ge ((preserve_change_time hs).1.trans ?_)) hcut
      simpa only [pairSite, Bool.false_eq_true, ite_false, siteVertex, cutSite, vtx,
        Int.cast_mul, Int.cast_natCast] using hc
    · contradiction
  | true =>
    obtain ⟨c, rfl⟩ := (coordShift (siteShift (k ^ 19) (respShift μ k t) o ō)).surjective c
    rintro (⟨ht, _⟩ | ⟨_, hs⟩)
    · contradiction
    · rw [Equiv.symm_apply_apply] at hs
      have ht : (edgeMidpoint (coordShift (siteShift (k ^ 19) (respShift μ k t) o ō) c).2).1 -
            ((pairSite o ō true).1 : ℝ) * (k ^ 19 : ℕ) =
          (edgeMidpoint c.2).1 - ((siteVertex (k ^ 19) (respShift μ k t) o).1 : ℝ) := by
        change (edgeMidpoint (edgeShift (siteShift _ _ _ _) c.2)).1 - _ = _
        rw [preserve_edgeMidpoint_shift]
        simp only [pairSite, ite_true, siteShift, siteVertex, cutSite, vtx, Int.cast_mul,
          Int.cast_sub, Int.cast_natCast]
        ring
      rw [ht] at hc
      exact (not_lt_of_ge ((preserve_change_time hs).1.trans hc)) hcut

private theorem preserve_option_in_time {L d m i q : ℕ} (hL : 0 < L)
    (hq : 1 ≤ q) (hqi : q ≤ i) {κ : OptionKind} (W : OptionWalk L d m i κ) :
    W.InRegion (i - q) (i + q)
      {f | |(edgeMidpoint f).1 - (i : ℝ) * L| ≤ (q : ℝ) * L} := by
  have bounds {f : Edge 1} (hne : ¬ IsJoiningVertical L f)
      (hlo : (i : ℤ) - q ≤ layerOf L f) (hhi : layerOf L f < (i : ℤ) + q) :
      |(edgeMidpoint f).1 - (i : ℝ) * L| ≤ (q : ℝ) * L := by
    have hm := preserve_midpoint_in_layer hL (i := layerOf L f) ⟨hne, rfl⟩
    have hlow : (i : ℝ) - q ≤ (layerOf L f : ℝ) := by exact_mod_cast hlo
    have hhigh : (layerOf L f : ℝ) + 1 ≤ (i : ℝ) + q := by
      exact_mod_cast (show layerOf L f + 1 ≤ (i : ℤ) + q by omega)
    have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    exact abs_le.mpr ⟨by linarith only [hm.1, mul_le_mul_of_nonneg_right hlow hLr],
      by linarith only [hm.2, mul_le_mul_of_nonneg_right hhigh hLr]⟩
  refine ⟨fun f hf hlo => ?_, fun f hf => ?_, fun f hf hhi => ?_⟩
  · obtain ⟨hne, _, hlt⟩ := W.pre_layered.1 f hf
    exact bounds hne (by omega) (by omega)
  · obtain ⟨hne, hlo, hhi⟩ := W.mid_layered.1 f hf
    exact bounds hne (by omega) (by omega)
  · obtain ⟨hne, hlo, _⟩ := W.post_layered.1 f hf
    exact bounds hne (by omega) (by omega)

private theorem preserve_arrival_constants {W : Set ℤ} {s : ℤ} {a b : ℤ → EReal}
    (h : ArraysMatchOn W (fun y => a (y + s)) (fun y => b (y + s))) :
    ∃ c : ℝ, ∀ y ∈ (· + s) '' W, b y = a y + (c : EReal) := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun _ ⟨y, hy, he⟩ => he ▸ hc y hy⟩

/-- Apply the matched-instance theorem to the same site, using the two confined walks and the
window arrays of the original and changed samples. -/
theorem preserve_pairVector_eq {μ : PtNorm 1} {t h₀ B₀ D h b : ℝ} {k r : ℕ} {pr : LayerProblem}
    {o ō : Site} {x y : PairSample} (hk : 0 < k) (hr : 0 < r) (hh : h < 1 / 2)
    (hL : 0 < lagWindow μ t B₀ (k ^ 20) (k ^ 19)) (hd : 1 ≤ respShift μ k t)
    (hq : (⌊h * r / (k ^ 19 : ℕ)⌋₊ : ℝ) * (k ^ 19 : ℕ) = h * r)
    (hq₂ : 2 ≤ ⌊h * r / (k ^ 19 : ℕ)⌋₊)
    (hxy : EqOn x y (pairRegion (changeRegion t r (scaleW μ r t) D
      (siteVertex (k ^ 19) (respShift μ k t) o)) (siteShift (k ^ 19) (respShift μ k t) o ō))ᶜ)
    (hKept : ArraysKept μ t k h₀ pr h b o ō r x y)
    (hJ : y ∈ successTest μ t k h₀ B₀ pr D h b o ō r)
    (hOld : ∀ e : Bool,
      ShortConfined μ t (k ^ 19) (respShift μ k t)
        (pairProblem pr (refProblem μ t (h₀ / 100) k) e) (lagWindow μ t B₀ (k ^ 20) (k ^ 19))
        (pairSite o ō e)
        ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊) ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 :
        ℕ)⌋₊)
        ((· + if e then (ō.2 - o.2) * respShift μ k t else 0) ''
          windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) (-1))
        ((· + if e then (ō.2 - o.2) * respShift μ k t else 0) ''
          windowHeights t (k ^ 19) (respShift μ k t) o r h b (scaleW μ r t) 1)
        ((if e then edgeShift (siteShift (k ^ 19) (respShift μ k t) o ō) else Equiv.refl _) ''
          {f | |relHeight t (siteVertex (k ^ 19) (respShift μ k t) o) (edgeMidpoint f)| <
            D / 2 * scaleW μ r t}) (sampleOf e x))
    (e : Bool)
    (hgrp : ∀ J, ((pairProblem pr (refProblem μ t (h₀ / 100) k) e).grp J).Nonempty)
    (hsp : ∀ v ∈ (pairProblem pr (refProblem μ t (h₀ / 100) k) e).grp .A,
      ∀ w ∈ (pairProblem pr (refProblem μ t (h₀ / 100) k) e).grp .B, v < w)
    (hmargin : ⌊h * r / (k ^ 19 : ℕ)⌋₊ ≤ (pairSite o ō e).1)
    (hmargin' : (pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊ ≤
      (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m)
    (hcell : ∀ v ∈ siteCell (respShift μ k t) (pairSite o ō e).2, |(v : ℝ)| ≤ ((k : ℝ) ^ 20) ^ 3)
    (huniq : ∀ J, ∃! W : FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m,
      IsLexOptimal μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J (sampleOf e x) W)
    (huniq' : ∀ J, ∃! W : FullWalk (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m,
      IsLexOptimal μ t (k ^ 19) (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J (sampleOf e y) W)
    (hσ : ∀ f, 1 ≤ secondaryField (sampleOf e x) f)
    (hσ' : ∀ f, 1 ≤ secondaryField (sampleOf e y) f) :
    pairVector μ t k h₀ B₀ pr o ō e (sampleOf e y) =
      pairVector μ t k h₀ B₀ pr o ō e (sampleOf e x) := by
  let L : ℕ := k ^ 19
  let d := respShift μ k t
  let q : ℕ := ⌊h * r / (k ^ 19 : ℕ)⌋₊
  let i := pairSite o ō e
  let p := pairProblem pr (refProblem μ t (h₀ / 100) k) e
  let s : ℤ := if e then (ō.2 - o.2) * d else 0
  let lag := lagWindow μ t B₀ (k ^ 20) L
  let W₁ := (· + s) '' windowHeights t L d o r h b (scaleW μ r t) (-1)
  let W₂ := (· + s) '' windowHeights t L d o r h b (scaleW μ r t) 1
  let H : Set (Edge 1) := {f | |(edgeMidpoint f).1 - (i.1 : ℝ) * L| ≤ (q : ℝ) * L}
  have hw (kind : WeightKind) (f : Edge 1) (hf : f ∈ H) :
      sampleOf e y (kind, f) = sampleOf e x (kind, f) :=
    (preserve_sample_eq_inside_change_cuts hh hr hxy e (kind, f)
      (by change _ ≤ (q : ℝ) * L at hf; rw [← hq]; exact hf)).symm
  have hm (f : Edge 1) (hf : f ∈ H) : edgeShift (vtx 0 d) f ∈ H := by
    change |(edgeMidpoint (edgeShift (vtx 0 d) f)).1 - (i.1 : ℝ) * L| ≤ (q : ℝ) * L
    rw [preserve_edgeMidpoint_shift]
    change |(edgeMidpoint f).1 - (i.1 : ℝ) * L| ≤ (q : ℝ) * L at hf
    simpa only [vtx, Int.cast_zero, add_zero] using hf
  have hc : ∀ J, ∃ c : ℝ, ∀ z ∈ W₁, arrival μ t L p J (primaryField (sampleOf e y)) (i.1 - q) z =
      arrival μ t L p J (primaryField (sampleOf e x)) (i.1 - q) z + (c : EReal) :=
    fun J => preserve_arrival_constants (hKept e J).1
  have hcs : ∀ J, ∃ c : ℝ, ∀ z ∈ W₁, secArrival μ t L p J (sampleOf e y) (i.1 - q) z =
      secArrival μ t L p J (sampleOf e x) (i.1 - q) z + (c : EReal) :=
    fun J => preserve_arrival_constants (hKept e J).2.1
  choose aa ha using hc
  choose sa hsa using hcs
  obtain ⟨ac, hac⟩ : ∃ c : ℝ, ∀ z ∈ W₂, continuation μ t L p (primaryField (sampleOf e y))
      (i.1 + q) z = continuation μ t L p (primaryField (sampleOf e x)) (i.1 + q) z + (c : EReal) :=
    preserve_arrival_constants (hKept e .A).2.2.1
  obtain ⟨sc, hsc⟩ : ∃ c : ℝ, ∀ z ∈ W₂, secContinuation μ t L p (sampleOf e y)
      (i.1 + q) z = secContinuation μ t L p (sampleOf e x) (i.1 + q) z + (c : EReal) :=
    preserve_arrival_constants (hKept e .A).2.2.2
  have hConfOld := hOld e
  have hConfNew := hJ.1 e e
  rw [assignment_self] at hConfNew
  have hq₂' : 2 ≤ q := hq₂
  have hmargin₁ : q ≤ i.1 := hmargin
  have hzero : (i.2 - i.2) * (d : ℤ) = 0 := by rw [sub_self, zero_mul]
  have hid (f : Edge 1) :
      edgeShift (vtx (((i.1 : ℤ) - i.1) * L) ((i.2 - i.2) * d)) f = f := by
    rw [sub_self, zero_mul, hzero, show vtx 0 0 = 0 from rfl]
    obtain ⟨f, hf⟩ := f
    induction f using Sym2.ind with
    | mk v w =>
      apply Subtype.ext
      change s(v + 0, w + 0) = s(v, w)
      rw [add_zero, add_zero]
  have hImage : (· + (i.2 - i.2) * d) '' W₁ = W₁ := by rw [hzero]; simp
  have hImage' : (· + (i.2 - i.2) * d) '' W₂ = W₂ := by rw [hzero]; simp
  have hImageH : edgeShift (vtx (((i.1 : ℤ) - i.1) * L) ((i.2 - i.2) * d)) '' H = H := by
    rw [show (edgeShift (vtx (((i.1 : ℤ) - i.1) * L) ((i.2 - i.2) * d)) : Edge 1 → Edge 1) =
      id from funext hid, image_id]
  have h₀' : 1 ≤ i.1 := by omega
  have hq₁' : i.1 - q < i.1 := by omega
  have hq₂'' : i.1 + 1 < i.1 + q := by omega
  have hcell' : ∀ z ∈ siteCell d i.2, |(z : ℝ)| ≤ ((k ^ 20 : ℕ) : ℝ) ^ 3 := by
    simpa only [Nat.cast_pow] using hcell
  have hComp := siteVector_eq_of_matched μ t L d (k ^ 20) lag hL hd p p hgrp hgrp hsp hsp
    (sampleOf e x) (sampleOf e y) i i h₀' h₀' hcell' hcell' (i.1 - q) (i.1 + q) (i.1 - q) (i.1 + q)
    hq₁' hq₂'' hmargin' rfl rfl hmargin' W₁ W₂ H
    (fun J κ hκ W hW => ⟨(hConfOld J κ hκ W hW).1, (hConfOld J κ hκ W hW).2.1,
      preserve_option_in_time (pow_pos hk 19) (by omega) hmargin₁ W⟩)
    (fun J κ hκ W hW => by
      rw [hImage, hImage', hImageH]
      exact ⟨(hConfNew J κ hκ W hW).1, (hConfNew J κ hκ W hW).2.1,
        preserve_option_in_time (pow_pos hk 19) (by omega) hmargin₁ W⟩)
    (fun f hf => by rw [hid]; exact hw .primary f hf)
    (fun f hf => by rw [hid]; exact hw .secondary f hf)
    (fun f hf _ z _ => by
      rw [hid, hzero, add_zero]
      classical
      simp only [modLayer, primaryField, auxField, hw .primary f hf, hw .auxiliary f hf,
        hw .primary (edgeShift (vtx 0 d) f) (hm f hf)])
    aa ac
    (fun J z hz => by rw [hzero, add_zero]; exact ha J z hz)
    (fun z hz => by rw [hzero, add_zero]; exact hac z hz)
    sa sc
    (fun J z hz => by rw [hzero, add_zero]; exact hsa J z hz)
    (fun z hz => by rw [hzero, add_zero]; exact hsc z hz)
    huniq huniq' hσ hσ'
  obtain ⟨_, hx, hxa, hy⟩ := hComp
  unfold pairVector siteLambda
  rw [hx, hxa, hy]

end FPPCurvature
