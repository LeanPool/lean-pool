/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P171.Def
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Database of Ring Theory property 000174 -/

@[expose] public section

universe u

namespace DartLean

/-- `PROP_000174`, "almost maximal ring": DART's definition is "`R / I` is a maximal ring for
every nonzero ideal `I`", i.e. `P171` holds of every proper-by-a-nonzero-ideal quotient.

DART records `commutative_only = true`, so this is stated via
    `SymmetricRingProperty.ofCommRingProperty`
over `[CommRing R]` (which also makes every ideal two-sided, so the quotient rings `R ⧸ I` are
available), and `symmetric = true` comes for free from the helper. Note the commutativity of each
quotient `R ⧸ I` is part of `P171`'s own predicate and does not need to be asserted separately
    here.

DART's `I ≠ 0` is read as `I ≠ ⊥`; note this does *not* exclude `I = ⊤`, for which `R ⧸ I` is
the zero ring — that is vacuously a maximal ring, so the reading is harmless. -/
@[dart_property]
def P174 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ ∀ I : Ideal R, I ≠ ⊥ → P171 (R ⧸ I))
  (fun {R S} _ _ φ hq ↦ by
    intro J hJ
    set e := φ.idealComapOrderIso with he
    have hI : (J.comap (φ : R →+* S)) ≠ ⊥ := by
      intro hc
      exact hJ (e.injective (by rw [show e J = J.comap (φ : R →+* S) from rfl, hc, ← e.map_bot]))
    have hJeq : J = (J.comap (φ : R →+* S)).map (φ : R →+* S) :=
      (Ideal.map_comap_of_surjective (φ : R →+* S) φ.surjective J).symm
    exact P171.well_defined
      (Ideal.quotientEquiv (J.comap (φ : R →+* S)) J φ hJeq) (hq _ hI))

section

universe v w

/-- Heterogeneous transfer of `P174`'s predicate along a ring isomorphism of commutative rings
(same argument as `P174.well_defined`, without pinning `R` and `S` to a shared universe). -/
theorem P174.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : ∀ I : Ideal R, I ≠ ⊥ → P171 (R ⧸ I)) : ∀ J : Ideal S, J ≠ ⊥ → P171 (S ⧸ J) := by
  intro J hJ
  set e := φ.idealComapOrderIso with he
  have hI : (J.comap (φ : R →+* S)) ≠ ⊥ := by
    intro hc
    exact hJ (e.injective (by rw [show e J = J.comap (φ : R →+* S) from rfl, hc, ← e.map_bot]))
  have hJeq : J = (J.comap (φ : R →+* S)).map (φ : R →+* S) :=
    (Ideal.map_comap_of_surjective (φ : R →+* S) φ.surjective J).symm
  exact P171.of_ringEquiv
    (Ideal.quotientEquiv (J.comap (φ : R →+* S)) J φ hJeq) (h _ hI)

/-- Heterogeneous transfer of the *wrapped* `P174` predicate along an arbitrary ring
isomorphism `φ : R ≃+* S` (`R` and `S` possibly living in different universes). -/
theorem P174.wrapped_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (h : P174 R) :
    P174 S := by
  obtain ⟨hc, hp⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  have hcS : IsMulCommutative S := φ.toMulEquiv.surjective.isMulCommutative
  let : CommRing S := IsMulCommutative.instCommRing
  exact ⟨hcS, P174.of_ringEquiv φ hp⟩

/-- `P174` is invariant under `ULift`. -/
theorem P174.ulift_iff : RingPropertyULifts.{v, w} P174 P174 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P174.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P174.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
