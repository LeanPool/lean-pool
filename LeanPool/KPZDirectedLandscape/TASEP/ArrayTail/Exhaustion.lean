/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Array.Constraints2
public import LeanPool.KPZDirectedLandscape.TASEP.RowTail.Terminal
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.Absolute2
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.LowerSupport2
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Probability.ConditionalProbability

/-! The finite BFPS rectangles exhaust the series on any subevent. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem tendsto_arrayTail_rectangle_subtype (N : ℕ) (L : ℤ) :
    Tendsto (fun U : ℤ => (rectangleArrays N L U).subtype
      (fun A => ∀ n i, L ≤ A n i)) atTop atTop := by
  apply Monotone.tendsto_atTop_finset
  · intro U V hUV
    apply Finset.subtype_mono
    intro A hA
    exact mem_rectangleArrays.mpr fun n i =>
      ⟨(mem_rectangleArrays.mp hA n i).1, (mem_rectangleArrays.mp hA n i).2.trans hUV⟩
  · intro A
    let a (p : Σ n : Fin N, Fin (n.val + 1)) := A.val p.1 p.2
    obtain ⟨U, hU⟩ := (Set.finite_range a).bddAbove
    refine ⟨U, Finset.mem_subtype.mpr (mem_rectangleArrays.mpr ?_)⟩
    intro n i
    let p : Σ n : Fin N, Fin (n.val + 1) := ⟨n, i⟩
    refine ⟨A.prop n i, hU ?_⟩
    exact ⟨p, rfl⟩

open Classical in
theorem tendsto_bfps_rectangle_sum {N : ℕ} (t : ℝ≥0) (y : Config N) (L : ℤ)
    (E : ParticleArray N → Prop) (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    Tendsto (fun U : ℤ => ∑ A ∈ rectangleArrays N L U with arrayInterlaces A ∧ E A,
      arrayTerminalWeight (bfpsTerminal t y) A) atTop
      (𝓝 (∑' A : ParticleArray N, if arrayInterlaces A ∧ E A then
        arrayTerminalWeight (bfpsTerminal t y) A else 0)) := by
  classical
  let f (A : ParticleArray N) :=
    if arrayInterlaces A ∧ E A then arrayTerminalWeight (bfpsTerminal t y) A else 0
  let s : Set (ParticleArray N) := {A | ∀ n i, L ≤ A n i}
  have hf : Summable f := by
    apply Summable.of_norm
    refine (summable_abs_bfps_interlacing t y).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro A
    by_cases hA : arrayInterlaces A
    · by_cases hE : E A
      · simp only [f, hA, hE, and_self, ite_true, Real.norm_eq_abs, le_rfl]
      · simp only [f, hA, hE, and_false, ite_false, ite_true, norm_zero, abs_nonneg]
    · simp only [f, hA, false_and, ite_false, norm_zero, le_refl]
  have hs : s.indicator f = f := by
    ext A
    by_cases hA : A ∈ s
    · rw [Set.indicator_of_mem hA]
    · rw [Set.indicator_of_notMem hA]
      by_cases hE : arrayInterlaces A ∧ E A
      · simp only [f, ite_eq_left hE]
        by_contra hn
        exact hA (array_bfps_le_coords_of_ne_zero t y hL hE.1 (Ne.symm hn))
      · simp only [f, ite_eq_right hE]
  have hsub : HasSum (fun A : s => f A.val) (∑' A, f A) := by
    change HasSum (f ∘ Subtype.val : s → ℝ) (∑' A, f A)
    rw [hasSum_subtype_iff_indicator, hs]
    exact hf.hasSum
  change Tendsto (fun v : Finset s => ∑ A ∈ v, f A.val) atTop (𝓝 (∑' A, f A)) at hsub
  refine (hsub.comp (tendsto_arrayTail_rectangle_subtype N L)).congr (fun U => ?_)
  change (∑ A ∈ (rectangleArrays N L U).subtype (fun A => ∀ n i, L ≤ A n i), f A.val) = _
  rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem]
  · exact (Finset.sum_filter _ _).symm
  · intro A hA
    exact fun n i => (mem_rectangleArrays.mp hA n i).1

end KPZDirectedLandscape.TASEP
