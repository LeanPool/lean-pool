/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePriceLower

/-! # Native Price Sample -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

namespace C201.AppendixB
open _root_.C201.AppendixB.Path Path.Bridge
universe u

namespace Selector.Common.Restart.Actual
open _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι] [Nonempty ι] (R : Recipe ι)

variable {m K : ℝ} {T : Plane}

theorem rev_binding (a : IsProbabilityMeasure R.ν) (h : ℝ≥0) :
    R.ν.map (nativeWeakPhysicalWindowPath p h.coe_nonneg (onWindow h (lift (opposite R)))) =
      (torusDurationLaw p (law R) h).map (reverseTorusLiftedPath p) := by
  have c : ∀ x, Continuous (onWindow h (lift (opposite R)) · x) := fun x =>
    (forward (opposite R) a).cont x |>.comp (continuous_closedWindowNNReal h)
  have e :=
    nativeWeakPhysicalWindowPath_eq_torusTrajectoryWindow p R.ν (traj (opposite R)) _
      (ae_of_all _ c) (bind (opposite R) h)
  refine (Measure.map_congr e).trans ?_
  exact
    (Measure.map_map (measurable_torusTrajectoryWindow p 0 h) (tm (opposite R))).symm.trans
      (reversal R a h)

/-- Packages the stationary model with forward and reversed generator laws on its sample. -/
def model (a : Realizes R m K T) : GeneratorLaw (World ι) p 0 :=
  let _ := a.probability
  ⟨fields R, ⟨R.ν, a.probability⟩, rfl, traj R, tm R, stat R a.stationary, fun h _ =>
    markov R h, filtration R, filtration (opposite R), lift R, lift (opposite R),
    forward R a.probability, minus R a.probability, bind R, rev_binding R a.probability⟩

theorem sample_m (a : Realizes R m K T) : (model R a).m = m := by
  refine Eq.trans ?_ a.mobility
  change (∫ x, (fields R).M (vec (X R 0 x)) 0 0 ∂R.ν) = _
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp only [fields, uv, X_origin, R.lift_M, project_repr]
  rfl

theorem sample_σ (a : Realizes R m K T) :
    (model R a).σ = ∫ x, fluxCost (R.M (origin x)) (R.v (origin x)) ∂R.ν := by
  change
    (∫ x, fluxCost ((fields R).M (vec (X R 0 x))) ((fields R).v (vec (X R 0 x))) ∂R.ν) = _
  simp only [field_cost, X_origin, project_repr]

theorem sample_C (a : Realizes R m K T) (n : ℕ) : (model R a).C n = corr R n := by
  let _ := a.probability
  exact observation R n

end Selector.Common.Restart.Actual

end C201.AppendixB
