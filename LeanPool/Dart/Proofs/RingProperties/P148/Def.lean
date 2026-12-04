/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.RingProperties.P75.Def
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Order.Atoms
public import LeanPool.Dart.Proofs.Socle.MaxRingUniverse

/-! # Database of Ring Theory property 000148 -/

@[expose] public section

universe u

namespace DartLean

/-- DART `PROP_000148` ("max ring", also known as *right B-ring* (Faith) or *ring satisfying
condition H on the right*): *every nonzero module has a maximal submodule*.

The condition is spelled out with the generic
order-theoretic `IsCoatom` on the complete lattice `Submodule R M` — a maximal proper submodule is
exactly a coatom of that lattice. "Nonzero" is `Nontrivial M`.

**Handedness.** DART states this on the right ("every nonzero right `R` module has a maximal
submodule") and marks `symmetric : false`. Per this project's left-handed convention we
  formalize the
*left* version, i.e. Mathlib's default `Module R M`. So `P148.left R` is "`R` is a left max ring"
and `P148.right R` (= the predicate on `Rᵐᵒᵖ`) is DART's stated right-handed version.

**Universe restriction (not a deviation).** "Every module" is quantified only over modules
`M : Type u` living in the *same* universe as `R`, since a `RingProperty`'s `toPred` must be a
`Prop` in a fixed universe. This loses nothing: `exists_isCoatom_of_small`
(`DartLean/Slop/Socle/MaxRingUniverse.lean`) proves that if every nonzero `Type u` module has a
    maximal
submodule then so does every nonzero module in any universe — pick `m ≠ 0` and a `ℚ/ℤ`-character
`c` with `c m ≠ 0`; the largest submodule `K` inside `ker c` misses `m`, and `M ⧸ K` embeds in
`R → ℚ/ℤ`, so it is small and nonzero, and a maximal submodule of it pulls back to `M`. So `P148`
agrees with DART's universe-unrestricted wording (no Hamsher/Koifman/Bass characterization needed).

**Relation to `P75` (V ring).** This reuses `compHomSubmoduleOrderIso` from
`DartLean/Slop/RingProperties/P75/Def.lean`: restriction of scalars along a ring isomorphism
`φ : R ≃+* S` identifies the two submodule lattices of a fixed abelian group `M` as orders, hence
carries coatoms to coatoms. Here only the *existence* of one coatom has to be transported. -/
@[dart_property]
def P148 : RingProperty.{u} where
  toPred R := ∀ (M : Type u) [AddCommGroup M] [Module R M],
    Nontrivial M → ∃ N : Submodule R M, IsCoatom N
  well_defined {R S} _ _ φ h := by
    intro M _ _ hnt
    let _ : Module R M := Module.compHom M φ.toRingHom
    let e := compHomSubmoduleOrderIso φ M
    obtain ⟨N, hN⟩ := h M hnt
    exact ⟨e N, (e.isCoatom_iff N).mpr hN⟩

section

universe v w

/-- `P148` is invariant under `ULift`: the `ULift R` → `R` direction.

The "easy" direction (per the ULift instructions: lifting a small witness module rather than
shrinking an arbitrary large one) works by lifting a `Type v` module `M` for `R` to the
`Type (max v w)` module `ULift.{w} M` for `S := ULift.{w} R` (restricting scalars along
`e := ULift.ringEquiv : S ≃+* R`, then using `ULift.moduleEquiv : ULift.{w} M ≃ₗ[R] M`), applying
the hypothesis there, and transporting the resulting coatom submodule back down along the
composite order isomorphism `Submodule S (ULift.{w} M) ≃o Submodule R M`.

The other direction (`R` → `ULift R`) is `P148.ulift_iff` below.
-/
theorem P148.ulift_iff_of_ULift {R : Type v} [Ring R] :
    (P148.{max v w} : RingProperty).left (ULift.{w} R) → (P148.{v} : RingProperty).left R := by
  intro h M _ _ hnt
  set e : ULift.{w} R ≃+* R := ULift.ringEquiv with he
  let _ : Module (ULift.{w} R) (ULift.{w} M) := Module.compHom (ULift.{w} M) e.toRingHom
  have hnt' : Nontrivial (ULift.{w} M) := (ULift.up_injective (α := M)).nontrivial
  obtain ⟨N, hN⟩ := h (ULift.{w} M) hnt'
  set ord : Submodule (ULift.{w} R) (ULift.{w} M) ≃o Submodule R M :=
    (compHomSubmoduleOrderIso e (ULift.{w} M)).trans
      (Submodule.orderIsoMapComap ULift.moduleEquiv) with hord
  exact ⟨ord N, ord.isCoatom_iff N |>.mpr hN⟩

/-- `P148` is invariant under `ULift`. The `R → ULift R` direction uses
`exists_isCoatom_of_small` (`DartLean/Slop/Socle/MaxRingUniverse.lean`): a nonzero module in any
    universe
has a nonzero `v`-small quotient (cut out by a `ℚ/ℤ`-character), to which the hypothesis applies. -/
theorem P148.ulift_iff : RingPropertyULifts.{v, w} P148 P148 := fun {R : Type v} [Ring R] => by
  refine ⟨P148.ulift_iff_of_ULift, fun h M _ _ hnt => ?_⟩
  let φ : R ≃+* ULift.{w} R := ULift.ringEquiv.symm
  let _ : Module R M := Module.compHom M φ.toRingHom
  obtain ⟨N, hN⟩ := exists_isCoatom_of_small h M
  exact ⟨compHomSubmoduleOrderIso φ M N, (compHomSubmoduleOrderIso φ M).isCoatom_iff N |>.mpr hN⟩

end

end DartLean
