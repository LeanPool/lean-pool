/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Cigar.TransmissionReference
public import LeanPool.ExoticFourSphere.Yamabe.Localization.CylinderTraceTest
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.ConfigurationAction
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinCollar

/-!
# Localization: Cap Regularity
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section

namespace Yamabe.Localization.Seam

open Manifolds Monopole TorusCap Gauge

/-- The Sobolev domain of the disk bundle, using its product model. -/
instance : Sobolev.Domain DiskBundle := .intro (ℂ × ℝ × ℝ)

/-- Proximity of the transmitted traces and cap to the model reference.
torus cap proximity in configuration space is measured after a gauge identity
on the seam. (Traces unaffected.) -/
structure NearCap (p : Slope) (φ : TorusAngles) (ε : ℝ) (u v : TangentialTrace)
    (y : ConfigurationSpace (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 1)) : Prop where
  exteriorTrace : dist u (referenceTrace φ) < ε
  capTrace : dist v (referenceTrace φ) < ε
  cap : ∃ g : SobolevGaugeGroup (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder + 2),
    (∀ z, g ((DiskBundle.tube p).centralSlice z) = 1) ∧
      dist ((configurationAction (1 : Bundle DiskBundle SpinGaugeGroup) (gaugeOrder
        + 1)).act g y) (Cigar.capField φ) < ε

end Yamabe.Localization.Seam

end

end

end ExoticFourSphere
