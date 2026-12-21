/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Generator.Rates
import LeanPool.KPZDirectedLandscape.TASEP.Law.Defs2
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Real series for the Poissonized law

Factor out the exponential and extend the remaining factorial series to
all real arguments. The conditional event probabilities are bounded by one,
so the same convergent majorant works on each bounded interval.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology Nat

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- The factorial term in the real extension of the Poisson series. -/
@[expose] noncomputable def attemptSeriesWeight (s : ℝ) (k : ℕ) : ℝ :=
  s ^ k / (k.factorial : ℝ)

open Classical in
/-- Real extension of a sum of Poisson weights against count coefficients. -/
@[expose] noncomputable def attemptMassSeries (c : ℕ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (-s) * ∑' k, attemptSeriesWeight s k * c k

open Classical in
theorem norm_attemptSeriesWeight_mul_le {c R s : ℝ} (hc : ‖c‖ ≤ 1) (hs : ‖s‖ ≤ R)
    (k : ℕ) : ‖attemptSeriesWeight s k * c‖ ≤ attemptSeriesWeight R k := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hs
  rw [norm_mul, attemptSeriesWeight, norm_div, norm_pow, Real.norm_natCast]
  calc
    ‖s‖ ^ k / (k ! : ℝ) * ‖c‖ ≤ ‖s‖ ^ k / (k ! : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ attemptSeriesWeight R k := by
      rw [mul_one, attemptSeriesWeight]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg s) hs _) (by positivity)

open Classical in
theorem summable_attemptSeriesWeight (s : ℝ) : Summable (attemptSeriesWeight s) :=
  NormedSpace.expSeries_div_summable s

open Classical in
theorem summable_attemptSeriesWeight_mul (c : ℕ → ℝ) (hc : ∀ k, ‖c k‖ ≤ 1) (s : ℝ) :
    Summable fun k => attemptSeriesWeight s k * c k :=
  (summable_attemptSeriesWeight ‖s‖).of_norm_bounded
    (fun k => norm_attemptSeriesWeight_mul_le (hc k) le_rfl k)

open Classical in
theorem norm_attemptCountMass_le_one {N : ℕ} [Nonempty (Fin N)] (y : Config N)
    (A : Set (Config N)) (k : ℕ) : ‖attemptCountMass y A k‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (attemptCountMass_nonneg y A k)]
  exact attemptCountMass_le_one y A k

open Classical in
theorem law_real_eq_attemptMassSeries {N : ℕ} [Nonempty (Fin N)] (hN : 0 < N)
    (t : ℝ≥0) (y : Config N) (A : Set (Config N)) :
    (law t y).real A = attemptMassSeries (attemptCountMass y A) ((N : ℝ) * (t : ℝ)) := by
  rw [measureReal_def, law_apply_of_pos hN t y (MeasurableSet.of_discrete (s := A))]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _
    _))]
  unfold attemptMassSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [ENNReal.toReal_mul, ← measureReal_def, poissonMeasure_real_singleton]
  change Real.exp (-↑((N : ℝ≥0) * t)) * (↑((N : ℝ≥0) * t) : ℝ) ^ k / (k ! : ℝ) *
    attemptCountMass y A k = _
  rw [NNReal.coe_mul, NNReal.coe_natCast, attemptSeriesWeight, mul_div_assoc, mul_assoc]

end KPZDirectedLandscape.TASEP
