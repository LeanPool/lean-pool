/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.CountTransfer.SectorLaw

/-!
# Count Transfer: Integrality
-/

namespace ExoticFourSphere

public section


namespace Yamabe.CountTransfer

open Yamabe.Manifolds Yamabe.Monopole Yamabe.TorusCap Yamabe.Clutching

/-- Index/orientation and gauge connectivity inputs to the final count.
For example, available if the final manifold were diffeomorphic to the sphere. -/
structure SectorConditions (s : CountTransfer) : Prop where
  integral : ∀ B v, s.Mark .new B v → ∀ S, Fredholm.HasIntegralCount (s.equation .new) B S
  null : ∀ B v, s.Mark .new B v → ∀ h, B.Gauge B 0 h →
    HomotopicToOne (MarkedFillings.capGauge (s.glue .new).right v v h)

end Yamabe.CountTransfer

end

end ExoticFourSphere
