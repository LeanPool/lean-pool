/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Database of Ring Theory property 000147 -/

@[expose] public section

namespace DartLean

universe u

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- DART `PROP_000147`, "PCI ring" (*"Proper Cyclics are Injective"*): *"the proper right cyclic
modules of `R` (defined as the quotients not isomorphic to `R_R`) are injective `R`-modules"*.

A cyclic module is a quotient `R ⧸ I` of `R` by a one-sided ideal, and it is *proper* exactly
when it is not isomorphic to `R` itself as a module. Per this project's settled left-handed
convention this is formalized on the **left**: `I` ranges over `Ideal R = Submodule R R`, the
lattice of *left* ideals, and `R ⧸ I` is the corresponding cyclic *left* module. DART records
`symmetric = false`, so this is a plain `RingProperty` and `.left`/`.right` must be tracked
separately per ring.

`well_defined`: a ring isomorphism `φ : R ≃+* S` carries `I : Ideal S` back to
`J = Submodule.comap φ I`, and `Submodule.Quotient.equiv` upgrades `φ` to a `φ`-semilinear
equivalence `q : (R ⧸ J) ≃ₛₗ[φ] (S ⧸ I)`. Properness transfers by contraposition (conjugating an
`R`-linear `(R ⧸ J) ≃ₗ[R] R` by `q` and `φ` gives an `S`-linear `(S ⧸ I) ≃ₗ[S] S`), and
injectivity transfers along `q` by `Module.Injective.of_ringEquiv`. -/
@[dart_property]
def P147 : RingProperty.{u} where
  toPred R := ∀ I : Ideal R, ¬ Nonempty ((R ⧸ I) ≃ₗ[R] R) → Module.Injective R (R ⧸ I)
  well_defined {R S} _ _ φ h I hI := by
    have : RingHomSurjective (φ : R →+* S) := ⟨φ.surjective⟩
    have : RingHomSurjective (φ.symm : S →+* R) := ⟨φ.symm.surjective⟩
    -- Pull `I` back along `φ`.
    set J : Ideal R := Submodule.comap (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) I
    have hmap : Submodule.map (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) J = I :=
      Submodule.map_comap_eq_of_surjective φ.toSemilinearEquiv.surjective I
    let q : (R ⧸ J) ≃ₛₗ[(φ : R →+* S)] (S ⧸ I) :=
      Submodule.Quotient.equiv J I φ.toSemilinearEquiv hmap
    -- `R ⧸ J` is a proper cyclic module, because `S ⧸ I` is.
    have hJ : ¬ Nonempty ((R ⧸ J) ≃ₗ[R] R) := by
      rintro ⟨g⟩
      exact hI ⟨q.symm.trans (g.trans φ.toSemilinearEquiv)⟩
    have := h J hJ
    exact Module.Injective.of_ringEquiv φ q

section

universe v w

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Heterogeneous transfer of `P147`'s predicate along a ring isomorphism (same argument as
`P147.well_defined`, without pinning `R` and `S` to a shared universe). -/
theorem P147.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, ¬ Nonempty ((R ⧸ I) ≃ₗ[R] R) → Module.Injective R (R ⧸ I)) :
    ∀ I : Ideal S, ¬ Nonempty ((S ⧸ I) ≃ₗ[S] S) → Module.Injective S (S ⧸ I) := by
  intro I hI
  have : RingHomSurjective (φ : R →+* S) := ⟨φ.surjective⟩
  have : RingHomSurjective (φ.symm : S →+* R) := ⟨φ.symm.surjective⟩
  set J : Ideal R := Submodule.comap (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) I
  have hmap : Submodule.map (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) J = I :=
    Submodule.map_comap_eq_of_surjective φ.toSemilinearEquiv.surjective I
  let q : (R ⧸ J) ≃ₛₗ[(φ : R →+* S)] (S ⧸ I) :=
    Submodule.Quotient.equiv J I φ.toSemilinearEquiv hmap
  have hJ : ¬ Nonempty ((R ⧸ J) ≃ₗ[R] R) := by
    rintro ⟨g⟩
    exact hI ⟨q.symm.trans (g.trans φ.toSemilinearEquiv)⟩
  have := h J hJ
  exact Module.Injective.of_ringEquiv φ q

/-- `P147` is invariant under `ULift`. -/
theorem P147.ulift_iff : RingPropertyULifts.{v, w} P147 P147 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P147.of_ringEquiv ULift.ringEquiv h, fun h => P147.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
