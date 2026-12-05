/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Cigar.TransmissionReference
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Bundle.SobolevConfigs
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.DiskBundle.SpinSolution

/-!
# Cigar: Transmission Field
-/

namespace ExoticFourSphere


open Yamabe.Gauge Yamabe.Monopole
namespace Yamabe.TorusCap.Cigar

public theorem cfg_capField (t : TorusAngles) :
    configuration (capField t) = DiskBundle.referenceConfiguration t :=
  config_toConfigurationSpace (sobolevConfig_of_xSm (DiskBundle.xSm_referenceConfiguration t))

end Yamabe.TorusCap.Cigar

end ExoticFourSphere
