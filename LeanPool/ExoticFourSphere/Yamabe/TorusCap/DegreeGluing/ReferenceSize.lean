/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Cigar.TransmissionReference
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.TemporalGaugeData
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.SlopeLabels
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinCollar
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Cigar.TransmissionField
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.TemporalGaugeIdentities
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Slope.SlopeRoots
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinCompatibility
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinSolution
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.SobolevConfigs

/-!
# Degree Gluing: Reference Size
-/

namespace ExoticFourSphere


public section
noncomputable section

namespace Yamabe.TorusCap.DegreeGluing
open Manifolds Monopole Gauge Boundary.TemporalGauge

/-- The reference cap solution has zero temporal size. -/
theorem tubeSize_capField {p : Slope} {t : TorusAngles} (ht : t ∈ p.labels) :
    tubeSize (DiskBundle.tube p) (DiskBundle.framedSpinBundle p t) t (configuration
      (Cigar.capField t)) = 0 := by
  have h := Slope.root_labels ht
  have ready := DiskBundle.collar_compatible h
  refine tubeSize_eq_zero ready.tube ?_ ready.bundle ?_ ?_ ?_ ?_
  · norm_num [DiskBundle.tube_width]
  · intro x _
    exact (sobolevConfig_config (Cigar.capField t)).xSm_of_le 6 (by norm_num [gaugeOrder,
      baseOrder_eq]) x
  · intro x _
    rw [Cigar.cfg_capField]
    rfl
  · intro x _
    rw [Cigar.cfg_capField]
    exact congrFun (DiskBundle.curvature_referenceConfiguration t) x
  · rw [Cigar.cfg_capField]
    exact congrFun (DiskBundle.trX0_referenceConfiguration h)

end Yamabe.TorusCap.DegreeGluing

end

end

end ExoticFourSphere
