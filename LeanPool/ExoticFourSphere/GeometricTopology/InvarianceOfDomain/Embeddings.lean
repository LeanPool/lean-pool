/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Invariance of domain in Euclidean coordinates

The coordinate formulation used in the local chart arguments follows from Tau Ceti's
invariance of domain for manifolds.
-/

public section

namespace ExoticFourSphere.GeometricTopology.InvarianceOfDomain

open Set

/-- A continuous injection on an open set has open image in a space of the same dimension. -/
theorem open_eqdim {X J : Type*} [NormedAddCommGroup X] [NormedAddCommGroup J]
    [NormedSpace ℝ X] [NormedSpace ℝ J] [FiniteDimensional ℝ X] [FiniteDimensional ℝ J]
    (d : Module.finrank ℝ X = Module.finrank ℝ J) {W : Set X} {f : X → J}
    (h : ContinuousOn f W) (i : InjOn f W) (o : IsOpen W) : IsOpen (f '' W) :=
  IsOpen.image_of_continuousOn_of_injOn (E := X) (F := J) o h i d

end ExoticFourSphere.GeometricTopology.InvarianceOfDomain
