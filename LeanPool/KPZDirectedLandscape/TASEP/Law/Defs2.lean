/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs

/-!
# Evaluating the finite TASEP law

Measurability of the label fold lets us compute the transition law on events
by summing over the Poisson attempt count.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The terminal configuration is a measurable function of the attempted labels. -/
theorem law_measurable_foldl {N k : ℕ} (y : Config N) :
    Measurable (fun labels : Fin k → Fin N => (List.ofFn labels).foldl attempt y) :=
  Measurable.of_discrete

open Classical in
/-- For positive particle count, evaluate each pushforward on the preimage of the event. -/
theorem law_apply_of_pos {N : ℕ} (hN : 0 < N) (t : ℝ≥0) (y : Config N)
    {s : Set (Config N)} (hs : MeasurableSet s) :
    law t y s =
      letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      ∑' k : ℕ, poissonMeasure ((N : ℝ≥0) * t) {k} *
        (Measure.pi fun _ : Fin k => attemptLabelMeasure N)
          ((fun labels => (List.ofFn labels).foldl attempt y) ⁻¹' s) := by
  simp only [law, dite_eq_left hN, Measure.sum_apply _ hs, smul_apply, smul_eq_mul,
    Measure.map_apply (law_measurable_foldl y) hs]

open Classical in
/-- With no particle labels, the initial configuration is absorbing. -/
theorem law_of_not_pos {N : ℕ} (hN : ¬ 0 < N) (t : ℝ≥0) (y : Config N) :
    law t y = Measure.dirac y := by
  rw [law, dite_eq_right hN]

open Classical in
/-- The probability of a prescribed vector of labels in the conditional experiment. -/
theorem law_label_vector_singleton {N k : ℕ} (hN : 0 < N) (labels : Fin k → Fin N) :
    letI : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    (Measure.pi fun _ : Fin k => attemptLabelMeasure N) {labels} =
      ((N : ℝ≥0∞)⁻¹) ^ k := by
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  change (Measure.pi fun _ : Fin k => attemptLabelMeasure N) {labels} = _
  rw [Measure.pi_singleton]
  simp only [attemptLabelMeasure,
    Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ _),
    Fintype.card_fin, Finset.prod_const, Finset.card_univ]

end KPZDirectedLandscape.TASEP
