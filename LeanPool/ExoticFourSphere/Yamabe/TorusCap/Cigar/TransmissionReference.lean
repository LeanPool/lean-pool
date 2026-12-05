/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.Configuration
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Cigar.TransmissionRank
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.Space
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.Basic
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.SobolevOrder
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinReference

/-!
# Cigar: Transmission Reference
-/

namespace ExoticFourSphere


@[expose] public section
noncomputable section

open scoped Topology ContDiff
open Filter
open Yamabe.Manifolds Yamabe.Gauge Yamabe.Monopole

namespace Yamabe.TorusCap.Cigar

/-- Reference cigar solution in Sobolev variables. -/
def capField (t : TorusAngles) : ConfigurationSpace (1 : Bundle DiskBundle SpinGaugeGroup)
    (gaugeOrder + 1) :=
  toConfigurationSpace 1 (gaugeOrder + 1) (DiskBundle.referenceConfiguration t)

end Yamabe.TorusCap.Cigar

end

end

end ExoticFourSphere
