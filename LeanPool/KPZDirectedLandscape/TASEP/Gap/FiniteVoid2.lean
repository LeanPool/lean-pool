/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Gap.FiniteVoid
public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
import LeanPool.KPZDirectedLandscape.TASEP.ArrayTail.Exhaustion
import LeanPool.KPZDirectedLandscape.TASEP.Marginal.Normalization
import Mathlib.Probability.ConditionalProbability

/-! The normalized finite signed gap weights converge to the TASEP gap probability. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
theorem tendsto_rectangle_gap_weight_div {N m : ℕ} (t : ℝ≥0) (y : Config N)
    (labels : Fin m ↪ Fin N) (a : Fin m → ℝ) (L : ℤ)
    (hL : ∀ j : Fin N, L ≤ y.val j - (N : ℤ)) :
    Tendsto (fun U : ℤ => rectangleGapWeight t y labels a L U /
      rectangleSignedMass L U (bfpsTerminal t y)) atTop
      (𝓝 ((law t y).real {x | ∀ i, a i < (x.val (labels i) : ℝ)})) := by
  let E : Set (Config N) := {x | ∀ i, a i < (x.val (labels i) : ℝ)}
  have h := tendsto_bfps_rectangle_sum t y L
    (fun A => ∀ i, a i < (arrayEdge A (labels i) : ℝ)) hL
  have he : (∑' A : ParticleArray N, if arrayInterlaces A ∧
        (∀ i, a i < (arrayEdge A (labels i) : ℝ)) then
          arrayTerminalWeight (bfpsTerminal t y) A else 0) = (law t y).real E := by
    rw [← bfps_edge_event t y E]
    apply tsum_congr
    intro A
    have hc : (arrayInterlaces A ∧ (∀ i, a i < (arrayEdge A (labels i) : ℝ))) ↔
        arrayInterlaces A ∧ (∃ x ∈ E, arrayEdge A = x.val) := by
      constructor
      · rintro ⟨hi, ha⟩
        exact ⟨hi, ⟨⟨arrayEdge A, strictAnti_arrayEdge A hi⟩, ha, rfl⟩⟩
      · rintro ⟨hi, x, hx, heq⟩
        exact ⟨hi, fun i => by rw [heq]; exact hx i⟩
    simp only [hc]
  have hn : Tendsto (rectangleGapWeight t y labels a L) atTop (𝓝 ((law t y).real E)) := by
    rw [← he]
    convert h using 1
    · funext U
      unfold rectangleGapWeight
      apply Finset.sum_congr
      · ext A
        simp only [Finset.mem_filter]
      · intro A _
        rfl
    · congr 1
      apply tsum_congr
      intro A
      split <;> rfl
  have hz : Tendsto (fun U : ℤ => rectangleSignedMass L U (bfpsTerminal t y)) atTop (𝓝 1) :=
    tendsto_bfps_normalizer t y L hL
  have hd := hn.div hz one_ne_zero
  rw [div_one] at hd
  exact hd

end KPZDirectedLandscape.TASEP
