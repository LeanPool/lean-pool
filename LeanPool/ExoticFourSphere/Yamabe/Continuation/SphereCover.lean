/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module

public import LeanPool.ExoticFourSphere.Yamabe.Continuation.PolynomialClasses

/-!
# Continuation: Sphere Cover
-/

namespace ExoticFourSphere

namespace Yamabe.Continuation.RationalCohomology

/-- A compact group covered up to finite kernel by the four spherical factors. -/
@[expose] public def SphericalCover (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ (A T : Type) (_ : Group A) (_ : TopologicalSpace A) (_ : Group T) (_ : TopologicalSpace T)
    (_ : IsTopologicalGroup A) (_ : IsTopologicalGroup T)
    (p : A × A × A × T →ₜ* G),
      Function.Surjective p ∧ Finite p.ker ∧
      Nonempty (A ≃ₜ sphereEucl 3) ∧ Nonempty (T ≃ₜ sphereEucl 1)

end Yamabe.Continuation.RationalCohomology

end ExoticFourSphere
