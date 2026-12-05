/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Localization.SmallEnergyBounds
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.DensityChangeOfVariables
import LeanPool.ExoticFourSphere.Yamabe.Monopole.Background
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Density.MetricMeasure

namespace OAI

/-! # Volume properties -/

set_option autoImplicit false

public noncomputable section
namespace Yamabe.Localization.Seam.Frontier
open Filter Topology Set MeasureTheory Manifolds Monopole
open scoped Yamabe.NormedInstances

venues X E
venues Y F

lemma vol_props {q : Equation X} {P : Bundle X SO4}
    (eqn : q.RegularBackground P) (bundle : P.Regular ⊤) :
    IsLocallyFiniteMeasure q.metric.volumeMeasure ∧ q.metric.volumeMeasure.IsOpenPosMeasure := by
  have hg := eqn.metric bundle
  exact ⟨hg.isLocallyFiniteMeasure, hg.isOpenPosMeasure⟩

lemma cov_pull (g : Riemannian X)
    {f : Y → X} (hf : Smooth ⊤ f) (dim : Module.finrank ℝ F = Module.finrank ℝ E)
    (inj : Function.Injective f) :
    ChangeOfVariables (g.pull f).volumeMeasure g.volumeMeasure f univ (fun _ => 1) := by
  exact Riemannian.cov_pullWithin dim uniqueDiffOnLeaves_univ MeasurableSet.univ (hf.of_le le_top).smoothOn inj.injOn g

end Yamabe.Localization.Seam.Frontier

end

end OAI
