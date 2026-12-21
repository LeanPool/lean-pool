/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.StationaryCellNoiseFrontier

/-! Move along m' + ε = m before taking any limit. The source measure stays fixed. -/
@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped NNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.StationaryExp

variable (L : ℝ) [hL : Fact (0 < L)] (d : AddCircle L →ᵇ ℝ) {lo : ℝ} (lo_pos : 0 < lo)
  (dlo : ∀ x, lo ≤ d x)

variable (hd : (∫ y in 0..L, d (y : AddCircle L)) = L)

omit hL in
theorem fixedMean_path_continuous (m u : ℝ) (a c : Driver) :
    Continuous
      (fun e : ℝ => upperCellDriftedPath (Cell.drift (m - e) L u) (m - e) e (a, c)) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  change
    Continuous
      (fun z : ℝ × ℝ≥0 =>
        (upperCellDriftedPath (Cell.drift (m - z.1) L u) (m - z.1) z.1 (a, c)).1 z.2 i)
  fin_cases i <;>
      simp only [upperCellDriftedPath_eval, Cell.drift, upperCellFactor, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.of_apply] <;>
    fun_prop

include hd in
theorem stationaryCorrelation_fixedMean_continuous (m u : ℝ) (n : ℤ) :
    Continuous
      (fun e : ℝ =>
        nativeStationaryCorrelation L d lo_pos dlo (Cell.drift (m - e) L u) (m - e) e n) := by
  let F (e : ℝ) := originalLagMap L d lo_pos dlo (Cell.drift (m - e) L u) (m - e) e
  let C := trajectoryCos L n
  let : IsProbabilityMeasure (PhysicalExp.initialLaw L (fun y => d (y : AddCircle L))) :=
    PhysicalExp.initialLaw_probability hL.out (d.continuous.comp (AddCircle.continuous_mk' L))
      (fun y => lo_pos.le.trans (dlo (y : AddCircle L))) hd
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure (by norm_num)
  let : IsProbabilityMeasure (originalDraw L d) := by unfold originalDraw; infer_instance
  have H (e : ℝ) :=
    originalLagMap_preserves L d lo_pos dlo hd (Cell.drift (m - e) L u) (m - e) e
  have eQ (e : ℝ) :
    nativeStationaryCorrelation L d lo_pos dlo (Cell.drift (m - e) L u) (m - e) e n =
      ∫ z, C (F e z) ∂originalDraw L d := by
    unfold nativeStationaryCorrelation
    rw [← (H e).map_eq, integral_map (H e).aemeasurable]
    exact (measurable_trajectoryCos L n).aestronglyMeasurable
  simp_rw [eQ]
  refine
    continuous_of_dominated (bound := fun _ => 1)
      (fun e => ((measurable_trajectoryCos L n).comp (H e).measurable).aestronglyMeasurable)
      (fun _ => ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      (integrable_const _) (ae_of_all _ fun z => ?_)
  have hpath : Continuous (fun e : ℝ => (F e z).1) :=
    (continuous_upperCellTimeChangedTrajectory L d lo_pos dlo).comp
      ((continuous_const (y := packStart L (z.1, z.2.1))).prodMk
        (fixedMean_path_continuous L m u z.2.2.2.2 z.2.2.1))
  have hi :=
    continuous_trajectoryIncrementEval (upperCellPeriod L) hpath
      (continuous_const (y := z.2.2.2.1.toNNReal))
  exact Real.continuous_cos.comp (((continuous_apply (0 : Fin 2)).comp hi).const_mul (n : ℝ))

end C201.AppendixB.StationaryExp
