/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
module
public import LeanPool.ExoticFourSphere.Yamabe.Cohomology.CohomologyAlgebra
public import LeanPool.ExoticFourSphere.Yamabe.Continuation.ConstrainedMaps
public import LeanPool.ExoticFourSphere.Yamabe.Continuation.PolynomialClasses
import LeanPool.ExoticFourSphere.Yamabe.Continuation.PathClutching

/-!
# Continuation: Loop Cohomology
-/

namespace ExoticFourSphere

namespace Yamabe.Continuation.RationalCohomology

open Yamabe.Cohomology.AlexanderSpanier

public theorem sphere_cohom
    (n : ℕ) (hn : 0 < n) (X : Type) [TopologicalSpace X]
    (h : Nonempty (X ≃ₜ sphereEucl n)) :
    ∃ x : H X, (cochainComplex X).ClassHasDegree n x ∧ x ≠ 0 ∧
      (∀ y : H X, (cochainComplex X).ClassHasDegree n y → ∃ c : ℚ, c • x = y) ∧
      (∀ k : ℤ, k ≠ n → k ≠ 0 → ∀ y : H X, (cochainComplex X).ClassHasDegree k y → y = 0) :=
  LoopCohomology.sphere_cohom n hn X h

public theorem poly_loop
    (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    (hG : Nonempty (G ≃ₜ sphereEucl 3)) :
    ∃ x : H (Loop G), (cochainComplex (Loop G)).ClassHasDegree 2 x ∧ ∀ k : ℤ,
      (∀ y : H (Loop G), (cochainComplex (Loop G)).ClassHasDegree k y → x*y = 0 → y = 0) ∧
      (k + 2 ≥ 1 → ∀ z : H (Loop G), (cochainComplex (Loop G)).ClassHasDegree (k + 2) z →
        ∃ y : H (Loop G), (cochainComplex (Loop G)).ClassHasDegree k y ∧ x*y = z) :=
  LoopCohomology.poly_loop G hG

end Yamabe.Continuation.RationalCohomology

end ExoticFourSphere
