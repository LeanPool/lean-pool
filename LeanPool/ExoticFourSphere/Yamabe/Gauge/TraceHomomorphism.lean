/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.LieGroup
public import LeanPool.ExoticFourSphere.Yamabe.Gauge.BoundaryGroup
public import LeanPool.ExoticFourSphere.Yamabe.Sobolev.Domain
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.FramedBundle.Collar

/-!
# Gauge trace: definition

Given a collar/tube in a compact manifold and a bundle framed there, restriction of
gauge transformations to the middle of the tube gives a homomorphism
`SobolevGaugeGroup B.p m →G GaugeTrace m`. The definition is totalized (junk outside validity
hypotheses). See `ExoticFourSphere.Yamabe.Gauge.FramedTrace` for its specification.
-/

namespace ExoticFourSphere

@[expose] public section
noncomputable section
namespace Yamabe.Gauge

open Manifolds Sobolev Monopole
open scoped Yamabe.NormedInstances

local notation "T" => UnitAddTorus (Fin 3)

sobModels X E
variable [CompactSpace X]
variable (t : Tube X T) (B : FramedBundle X T SpinGaugeGroup) [Fact (B.bundle.Regular ⊤)]
variable (m : ℕ) [HighOrder m]

/-- Gauge trace along the seam of a tube, expressed in a trivialization. -/
def gaugeTrace : SobolevGaugeGroup B.bundle m →G GaugeTrace m :=
  Classical.epsilon fun f : SobolevGaugeGroup B.bundle m →G GaugeTrace m =>
    ∀ g y, SpinGaugeGroup.gauge (f g y) =
      (B.frame (0, y))⁻¹ * g (t.embedding (0, y)) * B.frame (0, y)

end Yamabe.Gauge

end

end

end ExoticFourSphere
