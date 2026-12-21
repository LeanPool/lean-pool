/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Topology.Metrizable.ContinuousMap
public import LeanPool.TwoHarmonicPrice.NativeSmoothOperator

/-! # Native Smooth Process -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells

namespace Smooth

variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι) (g : Func)

theorem loc_cont (x : World ι) : Continuous (location R · x) := by
  simp_rw [← X_proj]
  exact proj_quot.continuous.comp (X_cont R x)

/-- Subtracts the integrated generator term from the shifted function at time t. -/
def value (t : ℝ≥0) (x : World ι) : Space :=
  g.shift (location R t x) - ∫ r in 0..(t : ℝ), unshifted R g (location R r.toNNReal x)

theorem intv (t : ℝ≥0) (x : World ι) :
    IntervalIntegrable (fun r : ℝ => unshifted R g (location R r.toNNReal x)) volume 0
      (t : ℝ) :=
  ((cont_op R g).comp ((loc_cont R x).comp continuous_real_toNNReal)).intervalIntegrable _ _

theorem val_ad (t : ℝ≥0) : Measurable[filtration R t] (value R g t) := by
  refine (g.shift_c.measurable.comp (loc_ad R t)).sub ?_
  let f := fun r : ℝ => location R (min t r.toNNReal)
  have h :
    @Measurable (ℝ × World ι) Pt (@Prod.instMeasurableSpace _ _ _ (filtration R t)) _
      (fun z => f z.1 z.2) := by
    let : MeasurableSpace (World ι) := filtration R t
    exact
      measurable_uncurry_of_continuous_of_measurable
        (fun x => (loc_cont R x).comp (continuous_const.min continuous_real_toNNReal))
        (fun r => (loc_ad R _).mono ((filtration R).mono (min_le_left t r.toNNReal)) le_rfl)
  have e :
    (fun x => ∫ r in 0..(t : ℝ), unshifted R g (location R r.toNNReal x)) = fun x =>
      ∫ r in Ioc (0 : ℝ) (t : ℝ), unshifted R g (f r x) := by
    funext x
    rw [← intervalIntegral.integral_of_le t.coe_nonneg]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le t.coe_nonneg] at hr
    simp only [f, min_eq_right (Real.toNNReal_le_iff_le_coe.mpr hr.2)]
  rw [e]
  let : MeasurableSpace (World ι) := filtration R t
  exact ((cont_op R g).measurable.comp h).stronglyMeasurable.integral_prod_left'.measurable

theorem val_int (a : IsProbabilityMeasure R.ν) (t : ℝ≥0) : Integrable (value R g t) R.ν := by
  let G : C(Pt, Space) := ⟨g.shift, g.shift_c⟩
  let U : C(Pt, Space) := ⟨unshifted R g, cont_op R g⟩
  refine
    Integrable.of_bound
      ((val_ad R g t).mono ((filtration R).le _) le_rfl).aestronglyMeasurable
      (‖G‖ + ‖U‖ * |(t : ℝ) - 0|) (ae_of_all _ fun x => ?_)
  exact
    (norm_sub_le _ _).trans
      (add_le_add (G.norm_coe_le_norm _)
        (intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => U.norm_coe_le_norm _))

end Smooth
end C201.AppendixB.Selector.Common.Restart
