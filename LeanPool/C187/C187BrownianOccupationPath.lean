/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187BrownianCylinder
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Tactic

/-!
# A jointly measurable version of the scalar Brownian coordinate law

Evaluate at dyadic times rounded down to the current mesh. The pointwise
limit is a modification of the cylinder coordinates, with zero assigned
where the sequence does not converge. Joint measurability suffices to form
the occupation integrals.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace C187

/-- The index of the last mesh time at or before the given time. -/
noncomputable def gridIndex (n : ℕ) (t : ℝ≥0) : ℕ :=
  ⌊(t : ℝ) * (32 : ℝ) ^ n⌋₊

/-- The time at an index on the mesh of spacing 32 to the power minus n. -/
noncomputable def gridTime (n k : ℕ) : ℝ≥0 :=
  (k : ℝ≥0) / (32 : ℝ≥0) ^ n

/-- The Brownian coordinate at the left endpoint of the time's mesh interval. -/
noncomputable def roundedCoordinate (n : ℕ) (p : ℝ≥0 × BrownianCylinder) : ℝ :=
  brownianCoordinate (gridTime n (gridIndex n p.1)) p.2

private theorem measurable_gridIndex (n : ℕ) : Measurable (gridIndex n) := by
  unfold gridIndex
  exact Nat.measurable_floor.comp (by fun_prop)

private theorem measurable_roundedCoordinate (n : ℕ) : Measurable (roundedCoordinate n) := by
  have h : Measurable fun q : ℕ × BrownianCylinder => brownianCoordinate (gridTime n q.1) q.2 :=
    measurable_from_prod_countable_right fun k => measurable_brownianCoordinate (gridTime n k)
  exact h.comp (((measurable_gridIndex n).comp measurable_fst).prodMk measurable_snd)

private theorem roundedTime_dist_le (n : ℕ) (t : ℝ≥0) :
    (nndist (gridTime n (gridIndex n t) : ℝ) (t : ℝ) : ℝ) ≤ (1 / 32 : ℝ) ^ n := by
  let s : ℝ := (32 : ℝ) ^ n
  have hs : 0 < s := by dsimp [s]; positivity
  have hfloor : (gridIndex n t : ℝ) ≤ (t : ℝ) * s :=
    Nat.floor_le (mul_nonneg t.coe_nonneg hs.le)
  have hnext : (t : ℝ) * s < (gridIndex n t : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hle : (gridIndex n t : ℝ) / s ≤ (t : ℝ) :=
    (div_le_iff₀ hs).2 hfloor
  rw [coe_nndist, Real.dist_eq]
  change |(gridIndex n t : ℝ) / s - (t : ℝ)| ≤ (1 / 32 : ℝ) ^ n
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, div_pow, one_pow]
  apply (le_div_iff₀ hs).2
  rw [sub_mul, div_mul_cancel₀ _ hs.ne']
  linarith

private noncomputable def errorCutoff (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private theorem cutoff_pos (n : ℕ) : 0 < errorCutoff n := by
  unfold errorCutoff
  positivity

private noncomputable def badApproximation (t : ℝ≥0) (n : ℕ) : Set BrownianCylinder :=
  {ω | errorCutoff n ≤ |roundedCoordinate n (t, ω) - brownianCoordinate t ω|}

private theorem cutoffRatio (n : ℕ) :
    (1 / 32 : ℝ) ^ n / errorCutoff n ^ 2 = (1 / 8 : ℝ) ^ n := by
  unfold errorCutoff
  rw [← pow_mul, Nat.mul_comm n 2, pow_mul, ← div_pow]
  norm_num

private theorem unitGaussianTailBase :
    ENNReal.ofReal (1 / 8 : ℝ) ≤ (2⁻¹ : ℝ≥0∞) := by
  calc
    _ ≤ ENNReal.ofReal ((2 : ℝ)⁻¹) := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = _ := by rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private theorem measure_badApproximation_le (t : ℝ≥0) (n : ℕ) :
    brownianCylinderMeasure (badApproximation t n) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
  let s := gridTime n (gridIndex n t)
  let v := nndist (s : ℝ) (t : ℝ)
  have hLaw := brownianCoordinate_isPreBrownianReal.hasLaw_sub s t
  have hm : MeasurableSet {x : ℝ | errorCutoff n ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hGaussian := meas_ge_le_variance_div_sq
    (memLp_id_gaussianReal (μ := 0) (v := v) 2) (cutoff_pos n)
  calc
    _ = gaussianReal 0 v {x : ℝ | errorCutoff n ≤ |x|} := hLaw.measure_eq hm
    _ ≤ ENNReal.ofReal ((v : ℝ) / errorCutoff n ^ 2) := by
      simpa only [integral_id_gaussianReal, variance_id_gaussianReal, id_eq, sub_zero]
          using hGaussian
    _ ≤ ENNReal.ofReal ((1 / 32 : ℝ) ^ n / errorCutoff n ^ 2) :=
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (roundedTime_dist_le n t) (sq_nonneg _))
    _ = ENNReal.ofReal (1 / 8 : ℝ) ^ n := by
      rw [cutoffRatio, ENNReal.ofReal_pow (by norm_num)]
    _ ≤ _ := pow_le_pow_left' unitGaussianTailBase _

private theorem ae_tendsto_roundedCoordinate (t : ℝ≥0) :
    ∀ᵐ ω ∂brownianCylinderMeasure,
      Tendsto (fun n => roundedCoordinate n (t, ω)) atTop (𝓝 (brownianCoordinate t ω)) := by
  have hsum : (∑' n, brownianCylinderMeasure (badApproximation t n)) ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum (measure_badApproximation_le t)) ?_
    rw [ENNReal.tsum_geometric_two]
    exact ENNReal.ofNat_lt_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  apply tendsto_iff_dist_tendsto_zero.2
  have ht : Tendsto errorCutoff atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hω] with n hn
  rw [Real.dist_eq]
  exact (lt_of_not_ge hn).le

open scoped Classical in
/-- The jointly measurable version of the cylinder coordinates, with value zero
where the rounded sequence has no limit. -/
noncomputable def occupationBrownian (t : ℝ≥0) (ω : BrownianCylinder) : ℝ :=
  if ∃ x : ℝ, Tendsto (fun n => roundedCoordinate n (t, ω)) atTop (𝓝 x) then
    limUnder atTop (fun n => roundedCoordinate n (t, ω))
  else 0

theorem measurable_occupationBrownian : Measurable (Function.uncurry occupationBrownian) := by
  classical
  exact Measurable.ite
    (measurableSet_exists_tendsto (l := atTop) measurable_roundedCoordinate)
    (StronglyMeasurable.limUnder (l := atTop)
      (fun n => (measurable_roundedCoordinate n).stronglyMeasurable)).measurable
    measurable_const

theorem ae_eq_occupationBrownian (t : ℝ≥0) :
    brownianCoordinate t =ᵐ[brownianCylinderMeasure] occupationBrownian t := by
  filter_upwards [ae_tendsto_roundedCoordinate t] with ω hω
  unfold occupationBrownian
  rw [ite_eq_left ⟨_, hω⟩, hω.limUnder_eq]

/-- The measurable version has the exact cylinder law on every finite time set. -/
theorem occupationBrownian_isPreBrownianReal :
    IsPreBrownianReal occupationBrownian brownianCylinderMeasure :=
  brownianCoordinate_isPreBrownianReal.congr ae_eq_occupationBrownian

end C187
