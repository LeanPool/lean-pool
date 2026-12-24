/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalOperator

/-! # Native Physical Forward -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff ComplexConjugate

namespace C201.AppendixB.Selector.Common.Restart
open _root_.C201.AppendixB.Selector.Cells
open _root_.C201.AppendixB.Path
open scoped unitInterval

namespace Actual

open _root_.C201.AppendixB.Path.Bridge
variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

/-- Expresses the physical position process in three lifted coordinates. -/
def lift (t : ℝ≥0) (x : World ι) :=
  vec (X R t x)
theorem forward (a : IsProbabilityMeasure R.ν) :
    Bridge.Circle.Periodic (filtration R) R.ν (lift R) (fields R) .forward := by
  refine ⟨fun t => vc.measurable.comp (X_ad R t), fun x => vc.comp (X_cont R x), ?_⟩
  intro f c per
  have h : ContDiff ℝ ∞ (cf f) := Complex.ofRealCLM.contDiff.comp (c.comp vs)
  have k :=
    Smooth.generator_smooth R a (cf f) h
      (fun x y e => congrArg Complex.ofReal (per_desc per e))
  let V := fun t x =>
    f (lift R t x) -
      ∫ u in (0 : ℝ)..(t : ℝ),
        generator (fields R).ρ (fields R).M (fields R).v .forward f (lift R u.toNNReal x)
  have z : Martingale (fun t x => (V t x : ℂ)) (filtration R) R.ν := by
    simp_rw [op_eq R c] at k
    simpa only [V, Complex.ofReal_sub, intervalIntegral, integral_complex_ofReal, cf,
      lift] using k
  refine ⟨fun t => ?_, fun s t st => ?_⟩
  · simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re, V] using
      Complex.reCLM.continuous.comp_stronglyMeasurable (z.stronglyMeasurable t)
  · have l := Complex.reCLM.comp_condExp_comm (m := filtration R s) (z.integrable t)
    have m := l.symm.trans ((z.condExp_ae_eq st).fun_comp Complex.reCLM)
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re, V] using m

theorem bind (h : ℝ≥0) :
    NativeWeakTrajectoryWindowBinding p R.ν (traj R) h (onWindow h (lift R)) := by
  refine ae_of_all _ fun x => ⟨?_, fun t => ?_⟩
  · change liftedPathTorusQuotient p (vec (X R 0 x)) = _
    rw [X_origin]
    rfl
  · change
      vec (X R (closedWindowNNReal t) x) - vec (X R 0 x) = vec (move R (t : ℝ).toNNReal x)
    have e : closedWindowNNReal t = (t : ℝ).toNNReal := by
      apply NNReal.eq
      exact (Real.coe_toNNReal _ t.property.1).symm
    rw [e, X_origin, X, vadd, add_sub_cancel_left]

end Actual
end C201.AppendixB.Selector.Common.Restart
