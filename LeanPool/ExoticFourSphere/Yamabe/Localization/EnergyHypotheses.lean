/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Localization.GeometricInequalities
public import LeanPool.ExoticFourSphere.Yamabe.Localization.EnergyDensity
public import LeanPool.ExoticFourSphere.Yamabe.Localization.GeometricBounds
public import LeanPool.ExoticFourSphere.Yamabe.Localization.EquationConstructionDef

/-!
# Localization: Energy Hypotheses
-/

namespace ExoticFourSphere


@[expose] public noncomputable section

namespace Yamabe.Localization.Energy
open Manifolds Monopole
open MeasureTheory Set Filter Topology
open scoped Yamabe.NormedInstances

venues X E

/-- Coarse hypotheses for a solution to the equation associated to the given base geometry. -/
structure EstimateHypotheses (b : HybridGeometry X) (o : Orientation X) (q : Equation X)
    (B : Bundle X SpinGaugeGroup) (z : Configuration X)
    (A C t : ℝ) : Prop where
  base : b.Regular o
  bound : b.Bound A C
  associatedEquation : b.AssociatedEquation o B.rotationBundle q A t
  bundle : B.Regular ⊤
  config : B.SmoothConfig ⊤ z
  op : q.operator B z = 0
  edge (x) : ¬ Inside x → ‖z.v x‖ ≤ 1

end Yamabe.Localization.Energy

end

end ExoticFourSphere
