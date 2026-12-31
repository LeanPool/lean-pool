/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.Preserve.Geometry
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! The two window arrays are read from outside a hole when the windows lie on layer cuts. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice Set

/-- Translating an edge adds the translation vector to its midpoint. -/
theorem preserve_edgeMidpoint_shift (a : Vertex 1) (e : Edge 1) :
    edgeMidpoint (edgeShift a e) =
      ((edgeMidpoint e).1 + (a.1 : ℝ), (edgeMidpoint e).2 + (a.2 0 : ℝ)) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | mk x y =>
    change ((((x.1 + a.1 + (y.1 + a.1) : ℤ) : ℝ) / 2),
        (((x.2 0 + a.2 0 + (y.2 0 + a.2 0) : ℤ) : ℝ) / 2)) =
      ((((x.1 + y.1 : ℤ) : ℝ) / 2) + a.1, (((x.2 0 + y.2 0 : ℤ) : ℝ) / 2) + a.2 0)
    apply Prod.ext <;> push_cast <;> ring

/-- Exterior agreement implies agreement at any edge strictly beyond either cut of the hole. -/
theorem preserve_sample_eq_beyond_hole {μ : PtNorm 1} {t D h : ℝ} {k r : ℕ} {o ō : Site}
    {x y : PairSample} (hxy : EqOn x y (holeRegion μ t k D h o ō r)ᶜ)
    (e : Bool) (c : RCoord)
    (hc : h * r < |(edgeMidpoint c.2).1 - ((pairSite o ō e).1 : ℝ) * (k ^ 19 : ℕ)|) :
    sampleOf e x c = sampleOf e y c := by
  apply hxy
  change (e, c) ∉ holeRegion μ t k D h o ō r
  cases e with
  | false =>
    rintro (⟨_, hb⟩ | ⟨hf, _⟩)
    · apply (not_lt_of_ge hb.1)
      simpa only [pairSite, Bool.false_eq_true, ite_false, siteVertex, cutSite, vtx,
        Int.cast_mul, Int.cast_natCast] using hc
    · contradiction
  | true =>
    obtain ⟨c, rfl⟩ := (coordShift (siteShift (k ^ 19) (respShift μ k t) o ō)).surjective c
    rintro (⟨ht, _⟩ | ⟨_, hb⟩)
    · contradiction
    · rw [Equiv.symm_apply_apply] at hb
      have ht : (edgeMidpoint (coordShift (siteShift (k ^ 19) (respShift μ k t) o ō) c).2).1 -
            ((pairSite o ō true).1 : ℝ) * (k ^ 19 : ℕ) =
          (edgeMidpoint c.2).1 - ((siteVertex (k ^ 19) (respShift μ k t) o).1 : ℝ) := by
        change (edgeMidpoint (edgeShift (siteShift _ _ _ _) c.2)).1 - _ = _
        rw [preserve_edgeMidpoint_shift]
        simp only [pairSite, ite_true, siteShift, siteVertex, cutSite, vtx, Int.cast_mul,
          Int.cast_sub, Int.cast_natCast]
        ring
      rw [ht] at hc
      exact (not_lt_of_ge hb.1) hc

private theorem preserve_walkCost_congr {L : ℕ} {i j : ℤ} {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : IsLayeredWalk L i j p)
    {ω ω' : Config 1} (h : ∀ e ∈ layerBand L i j, ω e = ω' e) :
    walkCost ω p = walkCost ω' p := by
  apply CurvatureVariance.Infra.FPP.walkCost_congr
  intro e he
  rw [SimpleGraph.Walk.edges_eq_map_darts] at he
  obtain ⟨d, hd, heq⟩ := List.mem_map.mp he
  have he' : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  subst e
  exact h _ (hp.1 d hd)

private theorem preserve_layerKernel_congr {μ : PtNorm 1} {t : ℝ} {L : ℕ} {i : ℤ}
    {ω ω' : Config 1} (h : ∀ e ∈ layerBand L i (i + 1), ω e = ω' e) (y w : ℤ) :
    layerKernel μ t L i ω y w = layerKernel μ t L i ω' y w := by
  have he : layeredTime L i (i + 1) ω y w = layeredTime L i (i + 1) ω' y w := by
    unfold layeredTime
    refine iInf_congr fun p => iInf_congr fun hp => ?_
    rw [preserve_walkCost_congr hp h]
  unfold layerKernel
  rw [he]

private theorem preserve_arrival_congr {μ : PtNorm 1} {t : ℝ} {L : ℕ} {pr : LayerProblem}
    {ω ω' : Config 1} (i : ℕ) (h : ∀ e ∈ layerBand L 0 i, ω e = ω' e) (J : Cls) (y : ℤ) :
    arrival μ t L pr J ω i y = arrival μ t L pr J ω' i y := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    simp only [arrival]
    refine iInf_congr fun w => ?_
    rw [ih (fun e ⟨hn, hlo, hhi⟩ => h e ⟨hn, hlo, by omega⟩) w,
      preserve_layerKernel_congr (fun e ⟨hn, hlo, hhi⟩ => h e ⟨hn, by omega, by omega⟩) w y]

private theorem preserve_contFromEnd_congr {μ : PtNorm 1} {t : ℝ} {L : ℕ} {pr : LayerProblem}
    {ω ω' : Config 1} (i : ℕ) (h : ∀ e ∈ layerBand L ((pr.m : ℤ) - i) pr.m, ω e = ω' e)
    (y : ℤ) : contFromEnd μ t L pr ω i y = contFromEnd μ t L pr ω' i y := by
  induction i generalizing y with
  | zero => rfl
  | succ i ih =>
    simp only [contFromEnd]
    refine iInf_congr fun w => ?_
    rw [ih (fun e ⟨hn, hlo, hhi⟩ => h e ⟨hn, by omega, hhi⟩) w,
      preserve_layerKernel_congr (i := (pr.m : ℤ) - ((i : ℤ) + 1))
        (fun e ⟨hn, hlo, hhi⟩ => h e ⟨hn, by omega, by omega⟩) y w]

private theorem preserve_continuation_congr {μ : PtNorm 1} {t : ℝ} {L : ℕ} {pr : LayerProblem}
    {ω ω' : Config 1} (i : ℕ) (h : ∀ e ∈ layerBand L i pr.m, ω e = ω' e) (y : ℤ) :
    continuation μ t L pr ω i y = continuation μ t L pr ω' i y :=
  preserve_contFromEnd_congr (pr.m - i) (fun e ⟨hn, hlo, hhi⟩ => h e ⟨hn, by omega, hhi⟩) y

private theorem preserve_secArrival_congr {μ : PtNorm 1} {t : ℝ} {L : ℕ} {pr : LayerProblem}
    {ω ω' : RSample} (i : ℕ) (h : ∀ e ∈ layerBand L 0 i, ∀ b : WeightKind, ω (b, e) = ω' (b, e))
    (J : Cls) (y : ℤ) : secArrival μ t L pr J ω i y = secArrival μ t L pr J ω' i y := by
  have ha : arrival μ t L pr J (primaryField ω) i y = arrival μ t L pr J (primaryField ω') i y :=
    preserve_arrival_congr i (fun e he => h e he .primary) J y
  unfold secArrival
  refine iInf_congr fun w => iInf_congr fun p => ?_
  simp only [ha]
  by_cases hp : IsLayeredWalk L 0 i p
  · have hpri : walkCost (primaryField ω) p = walkCost (primaryField ω') p :=
      preserve_walkCost_congr hp (fun e he => h e he .primary)
    have hsec : walkCost (secondaryField ω) p = walkCost (secondaryField ω') p :=
      preserve_walkCost_congr hp (fun e he => h e he .secondary)
    rw [show kernelCost μ t (primaryField ω) p = kernelCost μ t (primaryField ω') p by
      unfold kernelCost; rw [hpri], hsec]
    rfl
  · simp only [hp, false_and, iInf_false]

private theorem preserve_secContinuation_congr {μ : PtNorm 1} {t : ℝ} {L : ℕ} {pr : LayerProblem}
    {ω ω' : RSample} (i : ℕ) (h : ∀ e ∈ layerBand L i pr.m, ∀ b : WeightKind, ω (b, e) = ω' (b, e))
    (y : ℤ) : secContinuation μ t L pr ω i y = secContinuation μ t L pr ω' i y := by
  have ha : continuation μ t L pr (primaryField ω) i y =
      continuation μ t L pr (primaryField ω') i y :=
    preserve_continuation_congr i (fun e he => h e he .primary) y
  unfold secContinuation
  refine iInf_congr fun w => iInf_congr fun p => ?_
  simp only [ha]
  by_cases hp : IsLayeredWalk L i pr.m p
  · have hpri : walkCost (primaryField ω) p = walkCost (primaryField ω') p :=
      preserve_walkCost_congr hp (fun e he => h e he .primary)
    have hsec : walkCost (secondaryField ω) p = walkCost (secondaryField ω') p :=
      preserve_walkCost_congr hp (fun e he => h e he .secondary)
    rw [show kernelCost μ t (primaryField ω) p = kernelCost μ t (primaryField ω') p by
      unfold kernelCost; rw [hpri], hsec]
  · simp only [hp, false_and, iInf_false]

/-- At aligned window cuts the exterior arrays match iff they matched for any other pair of samples
with the same exterior coordinates, before and after the change respectively. -/
theorem preserve_arraysKept_congr {μ : PtNorm 1} {t h₀ D h b : ℝ} {k r : ℕ}
    {pr : LayerProblem} {o ō : Site} (hk : 0 < k)
    (hq : (⌊h * r / (k ^ 19 : ℕ)⌋₊ : ℝ) * (k ^ 19 : ℕ) = h * r)
    {x y x' y' : PairSample} (hxy : EqOn x y (holeRegion μ t k D h o ō r)ᶜ)
    (hxy' : EqOn x' y' (holeRegion μ t k D h o ō r)ᶜ) :
    ArraysKept μ t k h₀ pr h b o ō r x x' ↔ ArraysKept μ t k h₀ pr h b o ō r y y' := by
  let L : ℕ := k ^ 19
  let q : ℕ := ⌊h * r / (k ^ 19 : ℕ)⌋₊
  have hL : 0 < L := pow_pos hk _
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hleft (e : Bool) {f : Edge 1} (hf : f ∈ layerBand L 0 ((pairSite o ō e).1 - q : ℕ)) :
      h * r < |(edgeMidpoint f).1 - ((pairSite o ō e).1 : ℝ) * L| := by
    apply lt_abs.mpr
    right
    have hn : q ≤ (pairSite o ō e).1 := by
      obtain ⟨_, hlo, hhi⟩ := hf
      omega
    obtain ⟨hne, _, hlt⟩ := hf
    have hm := (preserve_midpoint_in_layer hL (i := layerOf L f) ⟨hne, rfl⟩).2
    have hcut : (layerOf L f : ℝ) + 1 ≤ ((pairSite o ō e).1 : ℝ) - q := by
      exact_mod_cast (show layerOf L f + 1 ≤ (pairSite o ō e).1 - (q : ℤ) by omega)
    have hbound := mul_le_mul_of_nonneg_right hcut hLr
    change (q : ℝ) * L = h * r at hq
    linarith only [hm, hbound, hq]
  have hright (e : Bool) {f : Edge 1} (hf : f ∈ layerBand L ((pairSite o ō e).1 + q : ℕ)
      (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m) :
      h * r < |(edgeMidpoint f).1 - ((pairSite o ō e).1 : ℝ) * L| := by
    apply lt_abs.mpr
    left
    obtain ⟨hne, hlo, _⟩ := hf
    have hm := (preserve_midpoint_in_layer hL (i := layerOf L f) ⟨hne, rfl⟩).1
    have hcut : ((pairSite o ō e).1 : ℝ) + q ≤ (layerOf L f : ℝ) := by exact_mod_cast hlo
    have hbound := mul_le_mul_of_nonneg_right hcut hLr
    change (q : ℝ) * L = h * r at hq
    linarith only [hm, hbound, hq]
  have hagree {z w : PairSample} (hz : EqOn z w (holeRegion μ t k D h o ō r)ᶜ) (e : Bool) :
      (∀ f ∈ layerBand L 0 ((pairSite o ō e).1 - q : ℕ),
        ∀ b : WeightKind, sampleOf e z (b, f) = sampleOf e w (b, f)) ∧
      (∀ f ∈ layerBand L ((pairSite o ō e).1 + q : ℕ)
        (pairProblem pr (refProblem μ t (h₀ / 100) k) e).m,
        ∀ b : WeightKind, sampleOf e z (b, f) = sampleOf e w (b, f)) :=
    ⟨fun f hf b => preserve_sample_eq_beyond_hole hz e (b, f) (hleft e hf),
      fun f hf b => preserve_sample_eq_beyond_hole hz e (b, f) (hright e hf)⟩
  unfold ArraysKept
  refine forall_congr' fun e => forall_congr' fun J => ?_
  let p := pairProblem pr (refProblem μ t (h₀ / 100) k) e
  let lo := (pairSite o ō e).1 - q
  let hi := (pairSite o ō e).1 + q
  obtain ⟨hl, hh⟩ := hagree hxy e
  obtain ⟨hl', hh'⟩ := hagree hxy' e
  have ha {z w : PairSample} (hl : ∀ f ∈ layerBand L 0 lo,
        ∀ b : WeightKind, sampleOf e z (b, f) = sampleOf e w (b, f)) :
      arrival μ t L p J (primaryField (sampleOf e z)) lo =
        arrival μ t L p J (primaryField (sampleOf e w)) lo :=
    funext (preserve_arrival_congr lo (fun f hf => hl f hf .primary) J)
  have hsa {z w : PairSample} (hl : ∀ f ∈ layerBand L 0 lo,
        ∀ b : WeightKind, sampleOf e z (b, f) = sampleOf e w (b, f)) :
      secArrival μ t L p J (sampleOf e z) lo = secArrival μ t L p J (sampleOf e w) lo :=
    funext (preserve_secArrival_congr lo hl J)
  have hcont {z w : PairSample} (hh : ∀ f ∈ layerBand L hi p.m,
        ∀ b : WeightKind, sampleOf e z (b, f) = sampleOf e w (b, f)) :
      continuation μ t L p (primaryField (sampleOf e z)) hi =
        continuation μ t L p (primaryField (sampleOf e w)) hi :=
    funext (preserve_continuation_congr hi (fun f hf => hh f hf .primary))
  have hscont {z w : PairSample} (hh : ∀ f ∈ layerBand L hi p.m,
        ∀ b : WeightKind, sampleOf e z (b, f) = sampleOf e w (b, f)) :
      secContinuation μ t L p (sampleOf e z) hi = secContinuation μ t L p (sampleOf e w) hi :=
    funext (preserve_secContinuation_congr hi hh)
  rw [ha hl, ha hl', hsa hl, hsa hl', hcont hh, hcont hh', hscont hh, hscont hh']

end FPPCurvature
