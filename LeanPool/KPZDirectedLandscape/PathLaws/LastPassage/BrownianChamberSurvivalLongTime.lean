/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianChamberSurvivalAsymptotic

/-! Long-time survival of Brownian motion in the ordered chamber. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal Topology

namespace PathLaws

/-- The killed total mass, normalized by the Vandermonde of the scaled start,
converges to the positive rank-dependent integral in DOV, Section `SS:brownian`,
by `brownian_chamber_killed_total_mass` and `tendsto_integral_arbitrary_ray_gaussian`. -/
theorem brownian_chamber_killed_total_mass_long_time {n : ℕ}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun t w => w t) (W i).toMeasure)
    (x : Fin n → ℝ) (hx : StrictMono x) :
    IntegrableOn (fun y : Fin n → ℝ =>
      ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
        (∏ k : Fin n, (k.val.factorial : ℝ))) {y | StrictMono y} ∧
    0 < (∫ y in {y : Fin n → ℝ | StrictMono y},
      ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
        (∏ k : Fin n, (k.val.factorial : ℝ))) ∧
    Tendsto (fun T : ℝ≥0 =>
      let Q := fun i => (W i).toMeasure.map (brownianChamberPath T (x i))
      let A := {X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) |
        ∀ u : Set.Icc (0 : ℝ) T, StrictMono (fun i => X i u)}
      let N := ((Measure.pi Q).restrict A).map
        (fun X => fun i => X i ⟨T, T.val_nonneg, le_rfl⟩)
      (N Set.univ).toReal /
        (Matrix.vandermonde (fun i => (Real.sqrt T)⁻¹ * x i)).det)
      atTop (𝓝 (∫ y in {y : Fin n → ℝ | StrictMono y},
        ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
          (∏ k : Fin n, (k.val.factorial : ℝ)))) := by
  classical
  refine ⟨(integral_arbitrary_ray_gaussian_pos n).1,
    (integral_arbitrary_ray_gaussian_pos n).2, ?_⟩
  -- The inverse square-root time approaches zero from the positive side.
  have hcoe : Tendsto (fun T : ℝ≥0 => (T : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have heps : Tendsto (fun T : ℝ≥0 => (Real.sqrt T)⁻¹)
      atTop (𝓝[Set.Ioi 0] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hcoe)
    · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
      exact inv_pos.mpr (Real.sqrt_pos.mpr (show (0 : ℝ) < T from hT))
  have hlim := (tendsto_integral_arbitrary_ray_gaussian x hx).2.2.comp heps
  -- Identify the scaled unit-time integral with the actual killed mass.
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with T hT
  have hm := (brownian_chamber_killed_total_mass W hW T hT x hx).2
  dsimp only [Function.comp_apply]
  rw [hm, integral_div]
  congr 1
  exact (integral_gaussian_chamber_sqrt_time_scale T hT x).2.2.symm

/-- The killed mass has the explicit square-root time power from
`vandermonde_det_mul_start` and `brownian_chamber_killed_total_mass_long_time`.
The exponent sums the numbers of earlier indices. -/
theorem brownian_chamber_killed_total_mass_long_time_explicit {n : ℕ}
    (W : Fin n → ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : ∀ i, IsBrownianReal (fun t w => w t) (W i).toMeasure)
    (x : Fin n → ℝ) (hx : StrictMono x) :
    IntegrableOn (fun y : Fin n → ℝ =>
      ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
        (∏ k : Fin n, (k.val.factorial : ℝ))) {y | StrictMono y} ∧
    0 < (∫ y in {y : Fin n → ℝ | StrictMono y},
      ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
        (∏ k : Fin n, (k.val.factorial : ℝ))) ∧
    Tendsto (fun T : ℝ≥0 =>
      let Q := fun i => (W i).toMeasure.map (brownianChamberPath T (x i))
      let A := {X : Fin n → C(Set.Icc (0 : ℝ) T, ℝ) |
        ∀ u : Set.Icc (0 : ℝ) T, StrictMono (fun i => X i u)}
      let N := ((Measure.pi Q).restrict A).map
        (fun X => fun i => X i ⟨T, T.val_nonneg, le_rfl⟩)
      (N Set.univ).toReal /
        (((Real.sqrt T)⁻¹) ^ (∑ k : Fin n, k.val) * (Matrix.vandermonde x).det))
      atTop (𝓝 (∫ y in {y : Fin n → ℝ | StrictMono y},
        ((∏ j : Fin n, gaussianPDFReal 0 1 (y j)) * (Matrix.vandermonde y).det) /
          (∏ k : Fin n, (k.val.factorial : ℝ)))) := by
  classical
  obtain ⟨hI, hp, ht⟩ := brownian_chamber_killed_total_mass_long_time W hW x hx
  refine ⟨hI, hp, ?_⟩
  -- Expand the Vandermonde scaling and collect the powers of inverse square-root time.
  apply ht.congr'
  filter_upwards with T
  rw [vandermonde_det_mul_start, Finset.prod_pow_eq_pow_sum]

end PathLaws
