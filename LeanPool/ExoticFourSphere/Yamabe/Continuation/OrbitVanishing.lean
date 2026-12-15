/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Continuation.CohomologyEquivalence
public import LeanPool.ExoticFourSphere.Yamabe.Continuation.SphereCover
public import LeanPool.ExoticFourSphere.Yamabe.Continuation.OrbitTopology
import LeanPool.ExoticFourSphere.Yamabe.Continuation.OrbitGysin

/-!
# Odd vanishing descends along orbit quotients
-/

namespace ExoticFourSphere

open TopologicalSpace

namespace Yamabe.Continuation.RationalCohomology.Orbit

/-- For an almost-free continuous action of a group with the specified
spherical cover, evenness of rational Alexander–Spanier cohomology
descends to the orbit space. -/
public theorem AlmostFreeQuotient.even
    {G E B : Type} [Group G] [TopologicalSpace G]
    [TopologicalSpace E] [MetrizableSpace E] [TopologicalSpace B]
    [MulAction G E] [ContinuousSMul G E]
    {p : E → B} (hp : AlmostFreeQuotient G p) (hG : SphericalCover G) (hE : OddVanishes E) :
    OddVanishes B :=
  even_aux hp hG hE

end Yamabe.Continuation.RationalCohomology.Orbit

end ExoticFourSphere
