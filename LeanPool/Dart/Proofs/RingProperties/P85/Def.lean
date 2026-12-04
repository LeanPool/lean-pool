/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Order.SupIndep

/-! # Database of Ring Theory property 000085 -/

@[expose] public section

namespace DartLean

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- DART `PROP_000085`, "finite uniform dimension": *"R has finite uniform dimension as a right
R module."*

The **uniform (Goldie) dimension** of a module `M` is the supremum of the sizes of families of
nonzero submodules of `M` whose sum is direct.  The property is spelled out as the
absence of an infinite independent family: `M` has finite uniform dimension iff there is **no**
`ℕ`-indexed family of nonzero submodules whose sum is direct.

"Sum is direct" is Mathlib's `iSupIndep`: `∀ i, Disjoint (f i) (⨆ j ≠ i, f j)`, which for
submodules is exactly internal-direct-sum independence.

Note that the classical definition ("no infinite direct sum of nonzero submodules") is equivalent
to the `ℕ`-indexed version stated here: an infinite independent family of nonzero submodules
restricts along any injection `ℕ ↪ ι` to an `ℕ`-indexed one (`iSupIndep.comp`), and conversely an
`ℕ`-indexed one is already infinite because an independent family of nonzero submodules is
injective (`iSupIndep.injective`).

DART states this on the right and marks `PROP_000085` `symmetric: false`; per this repo's settled
left-handed convention we formalize `R` as a *left* module over itself (`Submodule R R` is the
lattice of left ideals).  Left and right uniform dimension genuinely differ for some rings, so
this stays a plain `RingProperty`. -/
@[dart_property]
def P85 : RingProperty where
  toPred R := ¬ ∃ f : ℕ → Submodule R R, (∀ n, f n ≠ ⊥) ∧ iSupIndep f
  well_defined {R S} _ _ φ h := by
    rintro ⟨f, hne, hind⟩
    -- `Submodule.map φ` is an order isomorphism of the two left-ideal lattices; pull the
    -- offending family back along its inverse.
    set E : Submodule R R ≃o Submodule S S :=
      Submodule.orderIsoMapComap φ.toSemilinearEquiv with hE
    refine h ⟨fun n => E.symm (f n), fun n hcon => hne n ?_, hind.map_orderIso E.symm⟩
    simp only at hcon
    exact E.symm.injective (hcon.trans E.symm.map_bot.symm)

section

universe v w

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The `P85.well_defined` argument, restated heterogeneously (verbatim copy). -/
theorem P85.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ¬ ∃ f : ℕ → Submodule R R, (∀ n, f n ≠ ⊥) ∧ iSupIndep f) :
    ¬ ∃ f : ℕ → Submodule S S, (∀ n, f n ≠ ⊥) ∧ iSupIndep f := by
  rintro ⟨f, hne, hind⟩
  set E : Submodule R R ≃o Submodule S S :=
    Submodule.orderIsoMapComap φ.toSemilinearEquiv with hE
  refine h ⟨fun n => E.symm (f n), fun n hcon => hne n ?_, hind.map_orderIso E.symm⟩
  simp only at hcon
  exact E.symm.injective (hcon.trans E.symm.map_bot.symm)

/-- `P85` (finite uniform dimension) is invariant under `ULift`. -/
theorem P85.ulift_iff : RingPropertyULifts.{v, w} P85 P85 := fun {R : Type v} [Ring R] =>
  ⟨P85.transfer ULift.ringEquiv, P85.transfer ULift.ringEquiv.symm⟩

end

end DartLean
