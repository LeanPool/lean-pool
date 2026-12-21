/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
public import Mathlib.MeasureTheory.Measure.GiryMonad
import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs2
import LeanPool.KPZDirectedLandscape.TASEP.Semigroup.CountSplit2
import LeanPool.KPZDirectedLandscape.TASEP.Semigroup.Labels2

/-!
# Chapman–Kolmogorov for finite TASEP

The ordered label folds compose on two successive time intervals. The
independent attempt counts combine into a single Poisson count with parameter
proportional to the combined duration. The empty configuration is absorbing.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem semigroup_bind_apply_of_pos {N : ℕ} (hN : 0 < N) (s t : ℝ≥0)
    (y : Config N) {A : Set (Config N)} (hA : MeasurableSet A) :
    Measure.bind (law s y) (law t) A =
      ∑' k : ℕ, ∑' l : ℕ, (poissonMeasure ((N : ℝ≥0) * s) {k} *
        poissonMeasure ((N : ℝ≥0) * t) {l}) *
        semigroupLabelMeasure hN (k + l) ((fun a => (List.ofFn a).foldl attempt y) ⁻¹' A) := by
  have hLaw : Measurable (law (N := N) t) := Measurable.of_discrete
  have hsum : law s y =
      Measure.sum fun k : ℕ =>
        poissonMeasure ((N : ℝ≥0) * s) {k} •
          (semigroupLabelMeasure hN k).map (fun a => (List.ofFn a).foldl attempt y) := by
    simp only [law, dite_eq_left hN, semigroupLabelMeasure]
  have hEval (z : Config N) : law t z A =
      ∑' l : ℕ, poissonMeasure ((N : ℝ≥0) * t) {l} *
        semigroupLabelMeasure hN l ((fun b => (List.ofFn b).foldl attempt z) ⁻¹' A) :=
    law_apply_of_pos hN t z hA
  rw [Measure.bind_apply hA hLaw.aemeasurable, hsum, lintegral_sum_measure]
  apply tsum_congr
  intro k
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_map (Measurable.of_discrete : Measurable (fun z : Config N => law t z A))
      (law_measurable_foldl y)]
  simp_rw [hEval]
  rw [lintegral_tsum (fun _ => Measurable.of_discrete.aemeasurable), ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro l
  rw [lintegral_const_mul _ Measurable.of_discrete, semigroup_label_lintegral hN k l y A,
    mul_assoc]

open Classical in
/-- The transition laws compose over consecutive time intervals. -/
theorem law_add {N : ℕ} (s t : ℝ≥0) (y : Config N) :
    Measure.bind (law s y) (law t) = law (s + t) y := by
  by_cases hN : 0 < N
  · ext1 A hA
    rw [semigroup_bind_apply_of_pos hN s t y hA]
    have hCounts := semigroup_poisson_add N s t (fun n =>
      semigroupLabelMeasure hN n
        ((fun a : Fin n → Fin N => (List.ofFn a).foldl attempt y) ⁻¹' A))
    exact hCounts.trans (law_apply_of_pos hN (s + t) y hA).symm
  · rw [law_of_not_pos hN s y, Measure.dirac_bind Measurable.of_discrete,
      law_of_not_pos hN t y, law_of_not_pos hN (s + t) y]

end KPZDirectedLandscape.TASEP
