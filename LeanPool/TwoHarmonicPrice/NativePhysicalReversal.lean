/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePhysicalDurationExt

/-! # Native Physical Reversal -/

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

attribute [local instance] clockOpens

theorem reverse_c : Continuous (reverseTorusLiftedPath p) := by
  let e :=
    midpointLiftedPathHomeomorph (liftedPathTorusQuotient p)
      (continuous_liftedPathTorusQuotient p)
  have he : reverseTorusLiftedPath p = e.symm ∘ (Prod.map id Prod.swap) ∘ e := by
    funext z
    apply e.injective
    change _ = e (e.symm _)
    rw [e.apply_symm_apply]
    exact torusMidpoint_reverse_swap p z
  rw [he]
  exact e.symm.continuous.comp ((continuous_id.prodMap continuous_swap).comp e.continuous)

theorem weight_flip (u : ℝ≥0) (x : World ι) :
    weight (opposite R) u (rev R u x) = weight R u x := by
  have a : speed (opposite R) (rev R u x) = speed R (op R u x) := by
    rw [speed_eq, speed_eq, origin_rev]
    rfl
  rw [weight, weight, Real.toNNReal_coe, a, rate_flip R le_rfl, tsub_self, (op R).map_zero,
    mul_comm, id_eq]

theorem swap (a : IsProbabilityMeasure R.ν) (f : ℝ × Paths → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ s, ∫⁻ x, f (s, path (opposite R) s x) ∂R.ν ∂durLaw) =
      ∫⁻ s, ∫⁻ x, f (s, reverseTorusLiftedPath p (path R s x)) ∂R.ν ∂durLaw := by
  let F := fun t x => f (t, path (opposite R) t x)
  let G := fun t x => f (t, reverseTorusLiftedPath p (path R t x))
  have m : Measurable (Function.uncurry F) :=
    mf.comp (measurable_fst.prodMk (pm (opposite R)))
  have n : Measurable (Function.uncurry G) :=
    mf.comp (measurable_fst.prodMk ((measurable_reverseTorusLiftedPath p).comp (pm R)))
  refine (exchange (opposite R) a F m).trans (Eq.trans ?_ (exchange R a G n).symm)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (0 : ℝ)))] with u hu
  have k : Measurable (fun x => weight (opposite R) u x * F (D (opposite R) x u) x) :=
    ((weight_m (opposite R)).comp (measurable_const.prodMk measurable_id)).mul
      (m.comp
        ((((Dcont (opposite R)).measurable).comp
              (measurable_const.prodMk measurable_id)).prodMk
          measurable_id))
  rw [← (rev_pres R u.toNNReal).lintegral_comp k]
  apply lintegral_congr
  intro x
  have b : u = (u.toNNReal : ℝ) := (Real.coe_toNNReal _ hu).symm
  dsimp only [F, G]
  rw [b, Real.toNNReal_coe, weight_flip, Dend, path_flip]

theorem reversed_samples (a : IsProbabilityMeasure R.ν) (t : ℝ≥0) :
    R.ν.map (path (opposite R) t) =
      R.ν.map (fun x => reverseTorusLiftedPath p (path R t x)) := by
  have h :=
    every_time R.ν (path (opposite R)) (fun u x => reverseTorusLiftedPath p (path R u x))
      (pm (opposite R)) ((measurable_reverseTorusLiftedPath p).comp (pm R)) (pc (opposite R))
      (fun x => reverse_c.comp (pc R x)) (swap R a) t t.coe_nonneg
  exact h

theorem path_duration (t : ℝ≥0) : torusDurationLaw p (law R) t = R.ν.map (path R t) := by
  have h : torusTrajectoryWindow p 0 t ∘ traj R = path R t := by
    funext x
    simp only [Function.comp_apply, path, Real.toNNReal_coe]
  exact
    (Measure.map_map (measurable_torusTrajectoryWindow p 0 t) (tm R)).trans
      (congrArg (fun f => R.ν.map f) h)

/-- The negatively driven model is exactly the reversed *full lifted path*
law at every deterministic duration, including zero. -/
theorem reversal (a : IsProbabilityMeasure R.ν) : Reversal R := by
  intro t
  have e := fun Q : Recipe ι => path_duration Q t
  have mt : Measurable (path R t) :=
    (pm R).comp (f := fun x => ((t : ℝ), x)) (measurable_const.prodMk measurable_id)
  have b :=
    (congrArg (fun μ : Measure Paths => μ.map (reverseTorusLiftedPath p)) (e R)).trans
      (Measure.map_map (measurable_reverseTorusLiftedPath p) mt)
  exact (e (opposite R)).trans ((reversed_samples R a t).trans b.symm)

end Actual
end C201.AppendixB.Selector.Common.Restart
