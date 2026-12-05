/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Surgery.ExceptionalCap.Filling
public import LeanPool.ExoticFourSphere.Yamabe.FourSphere
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import LeanPool.ExoticFourSphere.GeometricTopology.SphereRecognition.EulerCharacteristic
import LeanPool.ExoticFourSphere.Yamabe.Surgery.EulerCharacteristic.ArcFillingConnected
import LeanPool.ExoticFourSphere.Yamabe.Surgery.TorusSurgery.OperationConnected
import LeanPool.ExoticFourSphere.Yamabe.Manifolds.AtlasMathlib
import LeanPool.ExoticFourSphere.Yamabe.Surgery.EulerCharacteristic.Blocks
import LeanPool.ExoticFourSphere.Yamabe.Surgery.EulerCharacteristic.DoubleSurgery

/-!
# Euler Characteristic: Filling Connected
-/

namespace ExoticFourSphere


namespace Yamabe.Surgery.ExceptionalCap

open EulerCharacteristic
open scoped ContDiff Manifold

@[instance] public theorem euler_connected : ConnectedSpace filledManifold :=
  operation.isMarking.connectedSpace surgery_good TorusSurgery.thin_corner

private lemma eulerCharacteristic_two :
  AlgebraicTopology.AugmentedSingular.HasEulerCharacteristic ℚ filledManifold 2 :=
  via_surgeries blocks.value

/-- The simply connected filling is a topological four-sphere by its Euler characteristic. -/
public theorem recognize : SimplyConnectedSpace filledManifold →
    Nonempty (filledManifold ≃ₜ Yamabe.Sphere4) := by
  intro _
  let e := (Rn.vec 4).toContinuousLinearEquiv
  let := Manifolds.charted filledManifold e
  have : IsManifold (𝓡 4) ∞ filledManifold := Manifolds.charted_isManifold filledManifold e
  exact GeometricTopology.SphereRecognition.homeomorphic_of_euler eulerCharacteristic_two

end Yamabe.Surgery.ExceptionalCap

end ExoticFourSphere
