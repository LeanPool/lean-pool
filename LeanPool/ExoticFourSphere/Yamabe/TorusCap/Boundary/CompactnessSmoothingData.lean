/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.TemporalGaugeData
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.BackgroundDefs
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.OrdinaryEquation
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.Operator
public import LeanPool.ExoticFourSphere.Yamabe.Localization.CylinderTraceTest
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FilterLimit.Space

/-!
# Temporal gauge smoothing (statement)
-/

namespace ExoticFourSphere

@[expose] public section
namespace Yamabe.TorusCap.Boundary.Compactness
open scoped Yamabe.NormedInstances
open Yamabe.Manifolds Yamabe.Monopole Collar TemporalGauge Set Filter

/-- Hypotheses on one side for temporal smoothing. -/
structure TemporalBounds (C : ℝ) (side : Side) (θ : TorusAngles) (z : Configuration Cyl)
  : Prop where
  reg : SmoothOn 4 z (halfOpen side)
  normal : ∀ x ∈ halfOpen side, (pack (z x)).normal = 0
  op : EqOn (cylinderEquation.operatorWithin 1 z (halfOpen side)) 0 (halfOpen side)
  bounds : ∀ i, ∀ k : ℕ, k ≤ 4 → ∀ x ∈ halfOpen side,
    ‖covIter θ i k (wave θ z x.1) x.2‖ ≤ C

/-- Joint hypotheses including boundary condition. -/
def TemporalGaugePair (C K : ℝ) (zL zR : Configuration Cyl) : Prop :=
  ∃ θ φ : TorusAngles, ‖θ‖ ≤ K ∧ ‖φ‖ ≤ K ∧
    TemporalBounds C .neg θ zL ∧
    TemporalBounds C .pos φ zR ∧
    ∃ u v : TangentialTrace,
      (∀ y, u y = (pack (zL (0,y))).tan) ∧
      (∀ y, v y = (pack (zR (0,y))).tan) ∧
      ∃ tx : Bool, ∃ h ∈ Icc (0:ℝ) 1, Yamabe.Localization.Seam.TraceTest tx φ θ h u v

/-- Conclusion of temporal smoothing on one side. -/
def TemporalGaugeSmooth {I : Type*} (l : Filter I) (side : Side) (z : I → Configuration Cyl)
  : Prop :=
  (∀ᶠ i in l, SmoothOn ⊤ (z i) (halfOpen side)) ∧
  ∃ z₀ : Configuration Cyl, ∀ x ∈ halfOpen side,
    SmoothWithin ⊤ (FilterLimit.extend₂ z z₀) (univ ×ˢ halfOpen side) ((.limitPoint
      : FilterLimit l), x)

end Yamabe.TorusCap.Boundary.Compactness

end

end ExoticFourSphere
