/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperties.P76.Def

/-! # Database of Ring Theory property 000154 -/

@[expose] public section

namespace DartLean

/-- `PROP_000154`, "uniserial domain": DART states it as "`R` is a domain whose right
ideals are linearly ordered", i.e. `PROP_000008` (domain) conjoined with `PROP_000076`
(uniserial). Per this project's left-handed convention `P76`'s chain condition
uses Mathlib's `Ideal R` (the *left*-ideal lattice); DART records `symmetric = false`,
so this is a plain `RingProperty`. -/
@[dart_property]
def P154 : RingProperty where
  toPred R := IsDomain R ∧ P76.left R
  well_defined φ h := ⟨φ.isDomain_iff.mp h.1, P76.well_defined φ h.2⟩

section

universe v w

/-- Heterogeneous transfer of `P154`'s predicate along a ring isomorphism. -/
theorem P154.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsDomain R ∧ P76.left R) : IsDomain S ∧ P76.left S :=
  ⟨φ.isDomain_iff.mp h.1, DartLean.P76.transfer φ h.2⟩

/-- `P154` is invariant under `ULift`. -/
theorem P154.ulift_iff : RingPropertyULifts.{v, w} P154 P154 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P154.of_ringEquiv ULift.ringEquiv h, fun h => P154.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
