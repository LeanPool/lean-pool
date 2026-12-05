/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.HybridGeometry
public import LeanPool.ExoticFourSphere.Yamabe.Rn.Coordinates
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Riemannian.Metric
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Surgery.Drilling.CapChart

/-!
# Drill augmentation interface

A family member `b'` obtained by activation and taper, relative to the
pure calibrated model `b`, recording facts for geometric corridor/core
holonomy estimates.
-/

namespace ExoticFourSphere

@[expose] public noncomputable section

namespace Yamabe.Surgery.Drilling
open Set Manifolds _root_.ExoticFourSphere.Yamabe.Localization
open scoped Yamabe.NormedInstances

venue X E4

/-- The augmented with `act_mem`, `ready`, `inside`, `outside`, `ak`. -/
structure Augmented (c : AmbientCapPoint → X) (act tap : ℝ) (θ : Solder AmbientCapPoint E4)
    (b b' : HybridGeometry X) : Prop where
  act_mem : act ∈ Icc (0:ℝ) 1
  ready : act = 1 ∨ tap ≤ 0
  inside : ∀ w : AmbientCapPoint, ‖w.1‖ ≤ 7 → b'.σ (c w) = 1 - act
  outside : ∀ x ∉ c '' {w : AmbientCapPoint | ‖w.1‖ < 8}, b'.σ x = 1
  ak : b'.kahlerData = b.kahlerData
  same : ∀ x ∉ c '' {w : AmbientCapPoint | ‖w.1‖ < 6}, b'.g x = b.g x
  same_of_le : tap ≤ 0 → b'.g = b.g
  pull : ∀ w : AmbientCapPoint, ‖w.1‖ < 10 → Riemannian.pull c b'.g w = θ.metric w

end Yamabe.Surgery.Drilling

end

end ExoticFourSphere
