/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs
import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs2

/-!
# Total mass and initial law for finite TASEP

Each conditional label experiment has mass one. At time zero only the empty
label vector occurs, and its fold returns the initial configuration.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem poisson_singletons_tsum_one (r : ℝ≥0) :
    ∑' k : ℕ, poissonMeasure r {k} = 1 := by
  simp_rw [poissonMeasure_singleton]
  apply HasSum.tsum_eq
  apply ENNReal.hasSum_coe.mpr
  simpa only [Real.toNNReal_one] using
    (hasSum_one_poissonMeasure r).toNNReal (fun _ => by positivity)

open Classical in
theorem law_isProbabilityMeasure {N : ℕ} (t : ℝ≥0) (y : Config N) :
    IsProbabilityMeasure (law t y) := by
  by_cases hN : 0 < N
  · let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    refine ⟨?_⟩
    rw [law_apply_of_pos hN t y MeasurableSet.univ]
    simp only [preimage_univ, measure_univ, mul_one]
    exact poisson_singletons_tsum_one _
  · rw [law_of_not_pos hN]
    infer_instance

open Classical in
private theorem poisson_singleton_zero_rate_zero : poissonMeasure 0 {0} = 1 := by
  simp [poissonMeasure_singleton]

open Classical in
private theorem poisson_singleton_zero_rate_of_ne_zero {k : ℕ} (hk : k ≠ 0) :
    poissonMeasure 0 {k} = 0 := by
  simp [poissonMeasure_singleton, zero_pow hk]

open Classical in
theorem law_zero {N : ℕ} (y : Config N) : law 0 y = Measure.dirac y := by
  by_cases hN : 0 < N
  · let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    ext s hs
    rw [law_apply_of_pos hN 0 y hs, mul_zero]
    rw [tsum_eq_single 0 (fun k hk => by rw [poisson_singleton_zero_rate_of_ne_zero hk, zero_mul])]
    simp only [poisson_singleton_zero_rate_zero, one_mul, List.ofFn_zero, List.foldl_nil]
    by_cases hy : y ∈ s
    · rw [preimage_const_of_mem hy, measure_univ, Measure.dirac_apply_of_mem hy]
    · rw [preimage_const_of_notMem hy, measure_empty, Measure.dirac_apply y s]
      exact (Set.indicator_of_notMem hy _).symm
  · exact law_of_not_pos hN 0 y

end KPZDirectedLandscape.TASEP
