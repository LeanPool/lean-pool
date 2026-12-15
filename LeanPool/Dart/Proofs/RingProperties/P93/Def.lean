/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.RingProperties.P44.Def

/-! # Database of Ring Theory property 000093 -/

@[expose] public section

namespace DartLean

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- DART `PROP_000093`, "free ideal ring" (fir): "all right ideals are free modules and of unique
rank".

Per this repo's left-handed convention we formalize the *left* version: every left ideal
`I : Ideal R` is free as an `R`-module, together with `InvariantBasisNumber R` — the latter is
what makes "of unique rank" a real condition, i.e. the basis cardinality of each such free ideal
is a well-defined invariant rather than merely "some basis exists". `InvariantBasisNumber` is
DART's own `PROP_000044`, so the second conjunct is literally `P44 R`, and its
isomorphism-invariance is reused from `P44.well_defined`.

DART marks `PROP_000093` `symmetric: false` (left and right firs genuinely differ — Cohn's
one-sided fir examples), so this stays a plain `RingProperty` and `.left`/`.right` must be
tracked separately per ring. -/
@[dart_property]
def P93 : RingProperty where
  toPred R := (∀ I : Ideal R, Module.Free R I) ∧ InvariantBasisNumber R
  well_defined {R S} _ _ φ h := by
    refine ⟨fun J => ?_, P44.well_defined φ h.2⟩
    -- Pull `J : Ideal S` back to an ideal of `R` along `φ.symm`, use freeness there, and push the
    -- resulting basis forward along the φ-semilinear equivalence of submodules.
    have : Module.Free R (Submodule.map φ.symm.toSemilinearEquiv.toLinearMap J) :=
      h.1 (Submodule.map φ.symm.toSemilinearEquiv.toLinearMap J)
    exact Module.Free.of_equiv (φ.symm.toSemilinearEquiv.submoduleMap J).symm

section

universe v w

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
theorem P93_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P93 : RingProperty).left R) : (P93 : RingProperty).left S := by
  change (∀ I : Ideal S, Module.Free S I) ∧ InvariantBasisNumber S
  have h : (∀ I : Ideal R, Module.Free R I) ∧ InvariantBasisNumber R := h
  refine ⟨fun J => ?_, P44.transfer φ h.2⟩
  have : Module.Free R (Submodule.map φ.symm.toSemilinearEquiv.toLinearMap J) :=
    h.1 (Submodule.map φ.symm.toSemilinearEquiv.toLinearMap J)
  exact Module.Free.of_equiv (φ.symm.toSemilinearEquiv.submoduleMap J).symm

/-- `P93` ("free ideal ring") is invariant under `ULift`. -/
theorem P93.ulift_iff : RingPropertyULifts.{v, w} P93 P93 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P93_transfer ULift.ringEquiv h, fun h => P93_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
