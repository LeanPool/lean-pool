/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Identity.One.Bounds

/-! Interval-test locality on layer edges, including at the boundary of a hole. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem preserve_regionSwapFun_mem {R S : Set RCoord} {a : Vertex 1}
    {c : Bool × RCoord} (hc : c ∈ pairRegion R a) :
    regionSwapFun S a c ∈ pairRegion R a := by
  unfold regionSwapFun
  split
  · rename_i hf
    rcases hc with ⟨_, hR⟩ | ⟨ht, _⟩
    · exact Or.inr ⟨rfl, by simpa only [Equiv.symm_apply_apply] using hR⟩
    · exact (Bool.false_ne_true (hf.1.symm.trans ht)).elim
  · split
    · rename_i ht
      rcases hc with ⟨hf, _⟩ | ⟨_, hR⟩
      · exact (Bool.false_ne_true (hf.symm.trans ht.1)).elim
      · exact Or.inl ⟨rfl, hR⟩
    · exact hc

private theorem preserve_edgeColumn_shift (a : Vertex 1) (e : Edge 1) :
    edgeColumn (edgeShift a e) = edgeColumn e + a.1 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change min (x.1 + a.1) (y.1 + a.1) = min x.1 y.1 + a.1
    omega

private theorem preserve_joiningVertical_shift (L : ℕ) (a : Vertex 1) (b : ℤ)
    (ha : a.1 = b * L) (e : Edge 1) :
    IsJoiningVertical L (edgeShift a e) ↔ IsJoiningVertical L e := by
  have hv : IsVerticalEdge (edgeShift a e) ↔ IsVerticalEdge e := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | mk x y =>
      change x.1 + a.1 = y.1 + a.1 ↔ x.1 = y.1
      exact add_right_cancel_iff
  unfold IsJoiningVertical
  rw [hv, preserve_edgeColumn_shift, ha, Int.dvd_add_left (dvd_mul_left _ _)]

private theorem preserve_sample_agree {L d : ℕ} (hL : (L : ℤ) ≠ 0) (o ō : Site)
    (I : ℤ × ℤ) {x y : PairSample}
    (hxy : EqOn x y (pairRegion
      {c : RCoord | c.2 ∈ layerBand L ((o.1 : ℤ) + I.1) ((o.1 : ℤ) + I.2)}
      (siteShift L d o ō))) (e : Bool) (c : RCoord)
    (hn : ¬ IsJoiningVertical L c.2)
    (hlo : (pairSite o ō e).1 + I.1 ≤ layerOf L c.2)
    (hhi : layerOf L c.2 < (pairSite o ō e).1 + I.2) :
    sampleOf e x c = sampleOf e y c := by
  apply hxy
  cases e with
  | false => exact Or.inl ⟨rfl, hn, hlo, hhi⟩
  | true =>
    obtain ⟨b, rfl⟩ := (coordShift (siteShift L d o ō)).surjective c
    have hshift : layerOf L (coordShift (siteShift L d o ō) b).2 =
        layerOf L b.2 + ((ō.1 : ℤ) - o.1) := by
      change layerOf L (edgeShift (siteShift L d o ō) b.2) = _
      rw [layerOf, preserve_edgeColumn_shift]
      change (edgeColumn b.2 + ((ō.1 : ℤ) - o.1) * L) / (L : ℤ) = _
      rw [Int.add_mul_ediv_right _ _ hL]
      rfl
    rw [hshift] at hlo hhi
    change (ō.1 : ℤ) + I.1 ≤ _ at hlo
    change _ < (ō.1 : ℤ) + I.2 at hhi
    refine Or.inr ⟨rfl, ?_⟩
    change (coordShift (siteShift L d o ō)).symm (coordShift (siteShift L d o ō) b) ∈ _
    rw [Equiv.symm_apply_apply]
    exact ⟨fun hb => hn ((preserve_joiningVertical_shift L (siteShift L d o ō)
      ((ō.1 : ℤ) - o.1) rfl b.2).mpr hb), by omega, by omega⟩

private theorem preserve_option_field_agree (L : ℕ) (t : ℝ) (d : ℕ) (i : ℤ)
    (κ : OptionKind) {ω ω' aux aux' : Config 1}
    (hω : ∀ f : Edge 1, InLayer L i f → ω f = ω' f)
    (haux : ∀ f : Edge 1, InLayer L i f → aux f = aux' f)
    {f : Edge 1} (hf : InLayer L i f) :
    κ.field L t d i ω aux f = κ.field L t d i ω' aux' f := by
  cases hcut : κ.cut with
  | none => simpa only [OptionKind.field, hcut] using hω f hf
  | some z =>
    have hs : InLayer L i (edgeShift (vtx 0 d) f) := by
      refine ⟨fun h => hf.1 ((preserve_joiningVertical_shift L (vtx 0 d) 0
        (by simp only [vtx, zero_mul]) f).mp h), ?_⟩
      simpa only [layerOf, preserve_edgeColumn_shift, vtx, add_zero] using hf.2
    simp only [OptionKind.field, hcut, modLayer, hω f hf, haux f hf, hω _ hs]

private theorem preserve_shellStat_agree (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (c₁ uStar ε Cε : ℝ) (o ō : Site) (I : ℤ × ℤ)
    (hk : (k ^ 19 : ℕ) ≠ 0) {x y : PairSample}
    (hxy : EqOn x y (pairRegion
      {c : RCoord | c.2 ∈ layerBand (k ^ 19) ((o.1 : ℤ) + I.1) ((o.1 : ℤ) + I.2)}
      (siteShift (k ^ 19) (respShift μ k t) o ō))) (e : Bool) :
    shellStat μ t k c₁ uStar ε Cε o ō I e x =
      shellStat μ t k c₁ uStar ε Cε o ō I e y := by
  have hagree := preserve_sample_agree (L := k ^ 19) (by exact_mod_cast hk) o ō I hxy e
  unfold shellStat
  congr 1
  · apply one_intervalZ_congr
    rintro f ⟨i, hlo, hhi, hn, hf⟩
    exact hagree (.primary, f) hn (hf ▸ hlo) (hf ▸ hhi)
  · refine iSup_congr fun κ => iSup_congr fun hκ => ?_
    apply one_intervalZ_congr
    rintro f ⟨i, hlo, hhi, hn, hf⟩
    have hi : i = (pairSite o ō e).1 := by omega
    apply preserve_option_field_agree
    · intro g hg
      exact hagree (.primary, g) hg.1 (by simp [hκ.1, hg.2]) (by simp [hκ.1, hg.2])
    · intro g hg
      exact hagree (.auxiliary, g) hg.1 (by simp [hκ.1, hg.2]) (by simp [hκ.1, hg.2])
    · exact ⟨hn, hf.trans hi⟩

/-- **Locality of the interval tests** (x:test, pl:4947–4954; AUD-P4c P12): `E(I, r)` at the site
pair
`(o, ō)` is determined by the coordinates (all kinds) of the layers `o₁ + I.1 ≤ ι < o₁ + I.2` of
  sample
`false` and of their translates by `ō − o` in sample `true`. The swaps `σ_l` map this region to
  itself;
the statistics read only those layer edges, excluding joining verticals. -/
theorem isDeterminedOutside_intervalTest_layerBand (μ : PtNorm 1) (t : ℝ) (k : ℕ) (hk : 0 < k)
    (h₀ c₁ uStar ε Cε lam Z D : ℝ) (o ō : Site) (I : ℤ × ℤ) (r : ℕ) :
    IsDeterminedOutside
      (pairRegion {c : RCoord | c.2 ∈ layerBand (k ^ 19) ((o.1 : ℤ) + I.1) ((o.1 : ℤ) + I.2)}
        (siteShift (k ^ 19) (respShift μ k t) o ō))ᶜ
      (intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r) := by
  intro x y hxy
  have hagree (A : Finset ℕ) (e : Bool) :
      shellStat μ t k c₁ uStar ε Cε o ō I e
          (arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō) A x) =
        shellStat μ t k c₁ uStar ε Cε o ō I e
          (arrangement (swapRegion μ t k D o) (siteShift (k ^ 19) (respShift μ k t) o ō) A y) := by
    refine preserve_shellStat_agree μ t k c₁ uStar ε Cε o ō I (pow_ne_zero _ hk.ne') ?_ e
    intro c hc
    exact hxy _ (not_not_intro (preserve_regionSwapFun_mem hc))
  unfold intervalTest arrangementTest
  exact forall_congr' fun A => imp_congr_right fun _ =>
    forall_congr' fun e => by rw [hagree A e]

end FPPCurvature
