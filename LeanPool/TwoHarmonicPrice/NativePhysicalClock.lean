/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalMidpoint

/-! # Native Physical Clock -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

theorem visible (h : ℝ≥0) (x : World ι) :
    torusVisibleDisplacement p 0 (torusTrajectoryWindow p 0 h (traj R x)) =
      (X R h x - X R 0 x).1 0 := by
  change (vec (move R (0 + h * unitInterval.toNNReal 1) x) - vec (move R 0 x)) 0 = _
  simp only [unitInterval.toNNReal_one, mul_one, zero_add, move_zero, vz, sub_zero, X,
    add_zero, add_sub_cancel_left]
  rfl

theorem observation [IsProbabilityMeasure R.ν] (n : ℕ) :
    torusDurationClockCorrelation p 0 (law R) n = corr R n := by
  let _ := isProbabilityMeasure_expMeasure (show (0 : ℝ) < 1 by norm_num)
  let g := fun y : TorusLiftedPath p => Real.cos ((n : ℝ) * torusVisibleDisplacement p 0 y)
  let f := fun z : World ι × ℝ => g (torusTrajectoryWindow p 0 z.2.toNNReal (traj R z.1))
  have gm : Measurable g :=
    Real.continuous_cos.measurable.comp
      (measurable_const.mul (measurable_torusVisibleDisplacement p 0))
  have fm : Measurable f :=
    gm.comp
      ((measurable_torusTrajectoryWindow_duration p).comp
        (measurable_snd.prodMk ((tm R).comp measurable_fst)))
  have b (y) : ‖g y‖ ≤ 1 := by exact_mod_cast Real.abs_cos_le_one _
  have fi : Integrable f (R.ν.prod (expMeasure 1)) :=
    Integrable.of_bound fm.aestronglyMeasurable 1 (ae_of_all _ fun z => b _)
  let K := torusDurationForwardKernel p (law R)
  have gi : Integrable (g ∘ Prod.snd) ((expMeasure 1).compProd K) :=
    Integrable.of_bound (gm.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun z => b _)
  have ex : corr R n = ∫ z, f z ∂R.ν.prod (expMeasure 1) := by simp only [corr, f, g, visible]
  rw [torusDurationClockCorrelation_eq_forward, ex, integral_prod_symm f fi]
  change (∫ z, (g ∘ Prod.snd) z ∂(expMeasure 1).compProd K) = _
  rw [Measure.integral_compProd gi]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  change (∫ y, g y ∂K t) = _
  rw [show K t = _ from torusDurationForwardKernel_apply p (law R) t, torusDurationLaw, law,
    Measure.map_map (measurable_torusTrajectoryWindow p _ _) (tm R),
    integral_map ((measurable_torusTrajectoryWindow p _ _).comp (tm R)).aemeasurable
      gm.aestronglyMeasurable]
  rfl

end Actual
end C201.AppendixB.Selector.Common.Restart
