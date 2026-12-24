/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Marginal.Edge2
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.Absolute2
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Absolute convergence permits regrouping the signed BFPS series by its
strict descending edge. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private def bfpsConfigEdge {N : ℕ} (A : {A : ParticleArray N // arrayInterlaces A}) : Config N :=
  ⟨arrayEdge A.val, strictAnti_arrayEdge A.val A.prop⟩

open Classical in
private def bfpsEdgeFiberEquiv {N : ℕ} (x : Config N) :
    (bfpsConfigEdge ⁻¹' {x} : Set {A : ParticleArray N // arrayInterlaces A}) ≃
      {A : ParticleArray N // arrayInterlaces A ∧ arrayEdge A = x.val} where
  toFun A := ⟨A.val.val, A.val.prop, congrArg Subtype.val (Set.mem_singleton_iff.mp A.prop)⟩
  invFun A := ⟨⟨A.val, A.prop.1⟩, Set.mem_singleton_iff.mpr (Subtype.ext A.prop.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

open Classical in
theorem bfps_edge_regroup {N : ℕ} (t : ℝ≥0) (y : Config N) (E : Set (Config N)) :
    (∑' A : ParticleArray N, if arrayInterlaces A ∧
        (∃ x ∈ E, arrayEdge A = x.val) then arrayTerminalWeight (bfpsTerminal t y) A else 0) =
      ∑' x : Config N, if x ∈ E then (law t y).real {x} else 0 := by
  classical
  let s : Set (ParticleArray N) := {A | arrayInterlaces A}
  let w := arrayTerminalWeight (bfpsTerminal t y)
  let f (A : s) := if bfpsConfigEdge A ∈ E then w A.val else 0
  have habs : Summable (fun A : s => |w A.val|) := by
    refine ((summable_abs_bfps_interlacing t y).comp_injective
      (Subtype.val_injective : Function.Injective (Subtype.val : s → ParticleArray N))).congr ?_
    intro A
    exact ite_eq_left A.prop
  have hf : Summable f := by
    apply Summable.of_norm
    refine habs.of_nonneg_of_le (fun A => norm_nonneg (f A)) ?_
    intro A
    by_cases h : bfpsConfigEdge A ∈ E
    · simp only [f, ite_eq_left h, Real.norm_eq_abs, le_rfl]
    · simp only [f, ite_eq_right h, norm_zero, abs_nonneg]
  have hsub :
      (∑' A : s, f A) =
        ∑' A : ParticleArray N, if arrayInterlaces A ∧
          (∃ x ∈ E, arrayEdge A = x.val) then w A else 0 := by
    calc
      _ = ∑' A : s, if ∃ x ∈ E, arrayEdge A.val = x.val then w A.val else 0 := by
        apply tsum_congr
        intro A
        have h : (∃ x ∈ E, arrayEdge A.val = x.val) ↔ bfpsConfigEdge A ∈ E := by
          constructor
          · rintro ⟨x, hx, he⟩
            exact (Subtype.ext he : bfpsConfigEdge A = x).symm ▸ hx
          · intro hx
            exact ⟨bfpsConfigEdge A, hx, rfl⟩
        simp only [f, h]
      _ = _ := by
        rw [tsum_subtype s (fun A => if ∃ x ∈ E, arrayEdge A = x.val then w A else 0)]
        apply tsum_congr
        intro A
        by_cases hA : arrayInterlaces A
        · rw [indicator_of_mem (show A ∈ s from hA)]
          simp only [hA, true_and]
        · rw [indicator_of_notMem (show A ∉ s from hA)]
          simp only [hA, false_and, ite_false]
  rw [← hsub, ← (hf.hasSum.tsum_fiberwise bfpsConfigEdge).tsum_eq]
  apply tsum_congr
  intro x
  let e := bfpsEdgeFiberEquiv x
  have hsingle :
      (∑' A : {A : ParticleArray N // arrayInterlaces A ∧ arrayEdge A = x.val}, w A.val) =
        (law t y).real {x} := by
    let fiber : Set (ParticleArray N) := {A | arrayInterlaces A ∧ arrayEdge A = x.val}
    change (∑' A : fiber, w A.val) = _
    rw [tsum_subtype fiber w]
    refine (tsum_congr fun A => ?_).trans (bfps_edge_singleton t y x)
    by_cases h : arrayInterlaces A ∧ arrayEdge A = x.val
    · exact (indicator_of_mem (show A ∈ fiber from h) w).trans (ite_eq_left h).symm
    · exact (indicator_of_notMem (show A ∉ fiber from h) w).trans (ite_eq_right h).symm
  by_cases hx : x ∈ E
  · rw [ite_eq_left hx, ← hsingle, ← e.tsum_eq]
    apply tsum_congr
    intro A
    have he : bfpsConfigEdge A.val = x := Set.mem_singleton_iff.mp A.prop
    exact ite_eq_left (he.symm ▸ hx)
  · rw [ite_eq_right hx]
    calc
      _ = ∑' _A : (bfpsConfigEdge ⁻¹' {x} : Set s), (0 : ℝ) := by
        apply tsum_congr
        intro A
        have he : bfpsConfigEdge A.val = x := Set.mem_singleton_iff.mp A.prop
        exact ite_eq_right (he.symm ▸ hx)
      _ = 0 := tsum_zero

end KPZDirectedLandscape.TASEP
