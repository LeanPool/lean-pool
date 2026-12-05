/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Continuation.PerturbedEquation
public import LeanPool.ExoticFourSphere.Yamabe.Continuation.MaximumBound
public import LeanPool.ExoticFourSphere.Yamabe.Monopole.FamilyDef
public import LeanPool.ExoticFourSphere.Yamabe.Manifolds.Solder.InducedOrientation
import LeanPool.ExoticFourSphere.Yamabe.Continuation.CanonicalCompactification

/-!
# Continuation: Compactification
-/

namespace ExoticFourSphere

public section

namespace Yamabe.Continuation.PerturbedEquations
open Manifolds Sobolev Monopole RoundSphere

open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
variable {P : Bundle X SO4}

/-- Compactness for stabilized paths on a manifold diffeomorphic to the sphere.

The equations should mark the same orientation as the chosen sphere coordinates,
and along the path a local maximum estimate is required for the spinor solving
the equation with no forcing. -/
theorem exists_compactification (r : RoundGeometry P) (q : ℝ → Equation X)
    (hq : Equation.RegularFamily P q)
    (ho : ∀ t, (q t).solderForm.orient = r.solderForm.orient)
    (hm : UniformMaximumBound P q)
    (m : ℕ) [HighOrder m] :
    Nonempty (Compactification r q m) :=
  CompactificationProof.exists_compactification r q hq ho hm m

end Yamabe.Continuation.PerturbedEquations

end

end ExoticFourSphere
