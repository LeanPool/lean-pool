/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.RingProperties.P170.Def

/-! # Database of Ring Theory property 000171 -/

@[expose] public section

universe u

namespace DartLean

/-- `PROP_000171`, "maximal ring": DART's definition is "`R` is commutative and linearly
compact", i.e. commutativity together with `P170`.

DART records `commutative_only = true`, so commutativity is wrapped existentially via
`SymmetricRingProperty.ofCommRingProperty`, and `symmetric = true` comes for free from that
same helper. Note that `P170`'s predicate makes sense for any ring, so the linear-compactness
clause is reused verbatim with no `CommRing` instance needed — `P170.well_defined` itself only
needs `[Ring R] [Ring S]`, satisfied by the `CommRing` instances the helper supplies. -/
@[dart_property]
def P171 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ P170.left R)
  P170.well_defined

section

universe v w

/-- Heterogeneous transfer of the *wrapped* `P171` predicate (i.e. `P171 R` itself, existential
commutativity witness included) along an arbitrary ring isomorphism `φ : R ≃+* S` (`R` and `S`
possibly living in different universes). Useful for downstream properties (e.g. `P174`) that
reference `P171` at a quotient ring reached via a non-`ULift` isomorphism. -/
theorem P171.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (h : P171 R) :
    P171 S := by
  obtain ⟨hc, hp⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  have hcS : IsMulCommutative S := φ.toMulEquiv.surjective.isMulCommutative
  let : CommRing S := IsMulCommutative.instCommRing
  exact ⟨hcS, P170.of_ringEquiv φ hp⟩

/-- `P171` is invariant under `ULift`. -/
theorem P171.ulift_iff : RingPropertyULifts.{v, w} P171 P171 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P170.ulift_iff.mp hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P170.ulift_iff.mpr hp⟩

end

end DartLean
