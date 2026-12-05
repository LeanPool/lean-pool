/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarTrace
public import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Bochner.Definitions
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.SobolevOperator
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.MeasuredManifold
public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.Domain
import LeanPool.ExoticFourSphere.Yamabe.TorusCap.Boundary.CollarPacked

/-!
# Boundary: Collar Trace Maps
-/

namespace ExoticFourSphere

public section

noncomputable section
namespace Yamabe.TorusCap.Boundary.Collar
open RestrictionCalculus
open Yamabe.Manifolds Yamabe.Monopole

open Gauge Sobolev ExoticFourSphere.Yamabe.Boundary

venues X EX
include EX
variable [CompactSpace X] [DimensionLEFour EX]

variable {t : Tube X Tor3} {B : FramedBundle X Tor3 SpinGaugeGroup} {q : Equation X}
variable {m : ℕ} [HighOrder m] {i : ℕ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem CollarCompatible.variationTrace_pack (h : CollarCompatible t B q)
    (x : ConfigurationSpace B.bundle m) :
    variationTrace t B m x =
      Modes.map BoundaryFiber.tanL
        (Bochner.configurationTrace m
          ((B.push fullSymbol.ρ).boundaryTrace t m (sobolevDomainIdentification B.bundle
            q.solderForm m x))) := by
  rw [variationTrace_apply, variationJets_eq h level_pos]; rfl

end Yamabe.TorusCap.Boundary.Collar

end
end
end ExoticFourSphere
