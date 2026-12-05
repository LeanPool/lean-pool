/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.FramedEquations
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinCollar
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.TemporalGaugeData

/-!
# Localization: Seam Bounds
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

open Manifolds Monopole TorusCap TorusCap.Boundary.TemporalGauge

/-- Exterior guard at axial test (`θ` boundary reference parameter). -/
def ExteriorBounds (s : CountTransfer) (e : FramedBundle s.exterior Tor3 SpinGaugeGroup) (ρ : ℝ)
    (θ : TorusAngles) (x : Configuration s.exterior) : Prop :=
  s.clamp e.bundle x < 0 ∧ tubeSize s.exteriorCollar e θ x < ρ

/-- Guard in transmission problem. -/
def TransmissionBounds (s : CountTransfer) (e : FramedBundle s.exterior Tor3 SpinGaugeGroup)
    (ρ : ℝ) (p : Slope) (φ : TorusAngles)
    (x : Configuration s.exterior) (y : Configuration DiskBundle) : Prop :=
  ExteriorBounds s e ρ φ x ∧ tubeSize (DiskBundle.tube p) (DiskBundle.framedSpinBundle p φ) φ y < ρ

end Yamabe.Localization.Seam

end

end

end ExoticFourSphere
