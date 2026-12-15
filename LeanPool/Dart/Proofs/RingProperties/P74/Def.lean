/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.SimpleModule.Basic

/-! # Database of Ring Theory property 000074 -/

@[expose] public section

universe u

namespace DartLean

/-- DART `PROP_000074` ("primitive"): *"There exists a faithful simple right `R` module."*

Per this project's left-handed convention (see `DartLean/RingProperty.lean` and the
`new-ring-property` skill), we formalize the **left** version: there exists a faithful simple
*left* `R`-module. DART marks `PROP_000074` `symmetric: false` — left primitive and right
primitive are genuinely different (Bergman's example of a left-but-not-right primitive ring), so
this is a plain `RingProperty`, and `P74.right` is the statement DART's English literally names.

Assembled from two Mathlib pieces:
* `IsSimpleModule R M` (`Mathlib.RingTheory.SimpleModule.Basic`), i.e. `IsSimpleOrder
  (Submodule R M)`;
* `FaithfulSMul R M` (`Mathlib.Algebra.Group.Action.Faithful`), i.e. `r₁ • m = r₂ • m` for all `m`
  implies `r₁ = r₂`. For a module this is equivalent to the usual "the annihilator is zero"
  phrasing by subtracting.

**Deviation from DART's literal wording — universe restriction.** `RingProperty.toPred` is
`(R : Type u) [Ring R] : Prop` for one fixed universe `u`, so to state "there exists a faithful
simple module" as a `Prop` at that universe without extra universe-polymorphism machinery, the
existentially quantified module type `M` is restricted to live in the *same* universe `u` as `R`.
DART's definition is universe-unrestricted. This loses no generality: a primitive ring's faithful
simple module can always be realized as `R ⧸ 𝔪` for a maximal left ideal `𝔪`, which lives in
`Type u` whenever `R : Type u`; see `P74_left_of_isSimpleModule_of_faithfulSMul` and
`P74_left_iff_isPrimitive_bot` in `DartLean/Slop/TauCetiBridge/Semiperfect.lean`.

`well_defined` transports a witness along `φ : R ≃+* S` by restriction of scalars: `M` is made an
`S`-module via `Module.compHom M φ.symm.toRingHom`, so `s • m` is *definitionally* `φ.symm s • m`
and the underlying type (hence the submodule lattice) is unchanged. Simplicity transports by
`LinearMap.isSimpleModule_iff_of_bijective` applied to the identity map viewed as a
`φ`-semilinear equivalence; faithfulness transports because `φ.symm` is injective. -/
@[dart_property]
def P74 : RingProperty.{u} where
  toPred R := ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
    IsSimpleModule R M ∧ FaithfulSMul R M
  well_defined {R S} _ _ φ h := by
    obtain ⟨M, _, _, hsimple, hfaithful⟩ := h
    -- Pull the `R`-action back along `φ.symm : S →+* R`: `s • m` is by definition `φ.symm s • m`.
    let : Module S M := Module.compHom M φ.symm.toRingHom
    refine ⟨M, inferInstance, inferInstance, ?_, ?_⟩
    · -- The identity on `M` is `φ`-semilinear for these two actions, and bijective.
      have : RingHomSurjective (φ : R →+* S) := ⟨φ.surjective⟩
      refine (LinearMap.isSimpleModule_iff_of_bijective
        (σ := (φ : R →+* S)) (N := M)
        { toFun := id
          map_add' := fun _ _ => rfl
          map_smul' := fun r m => by
            change r • m = φ.symm (φ r) • m
            rw [φ.symm_apply_apply] }
        Function.bijective_id).mp hsimple
    · -- `s₁ • m = s₂ • m` for all `m` unfolds to `φ.symm s₁ • m = φ.symm s₂ • m`.
      exact ⟨fun {_ _} hs => φ.symm.injective (eq_of_smul_eq_smul (α := M) fun m => hs m)⟩

section

universe v w

/-- **Universe erasure.** `P74`'s defining existential quantifies over a module `M` in the
ring's own universe, but the actual mathematical content does not care which universe `M` lives
in: every faithful simple module is linearly equivalent to `R ⧸ 𝔪` for a maximal left ideal `𝔪`
(`isSimpleModule_iff_quot_maximal`), and that quotient always lives in `R`'s own universe
regardless of `M`'s. This reduces the property to a statement with no leftover module-universe
quantifier at all, which is what makes the `ULift` transfer below possible. `u` here is `R`'s own
universe (matching `M`'s in the LHS, as in `P74`'s own definition), and is universe-polymorphic
so the lemma can be instantiated separately at `v` and at `max v w`. -/
theorem P74.reduce {R : Type u} [Ring R] :
    (∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M),
      IsSimpleModule R M ∧ FaithfulSMul R M) ↔
    (∃ I : Ideal R, I.IsMaximal ∧ FaithfulSMul R (R ⧸ I)) := by
  constructor
  · rintro ⟨M, _, _, hsimple, hfaithful⟩
    obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimple
    refine ⟨I, hI, ?_⟩
    have h1 : Module.annihilator R M = ⊥ := Module.annihilator_eq_bot.mpr hfaithful
    rw [e.annihilator_eq] at h1
    exact Module.annihilator_eq_bot.mp h1
  · rintro ⟨I, hI, hfaithful⟩
    exact ⟨R ⧸ I, inferInstance, inferInstance,
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hI), hfaithful⟩

/-- `FaithfulSMul` transfers along a bijection covering a ring isomorphism `φ`, avoiding the
bundled `≃ₛₗ` notation (whose `RingHomInvPair` side-conditions are awkward to resolve
automatically once `φ.symm.symm` shows up instead of `φ`). -/
theorem P74.faithful_transfer {R : Type*} {S : Type*} {M : Type*} {N : Type*} [Ring R] [Ring S]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N] (φ : R ≃+* S) (e : M ≃ N)
    (he : ∀ (r : R) (m : M), e (r • m) = φ r • e m) (h : FaithfulSMul R M) :
    FaithfulSMul S N := by
  refine ⟨fun {s1 s2} hs => ?_⟩
  have key : φ.symm s1 = φ.symm s2 := by
    apply h.eq_of_smul_eq_smul (α := M)
    intro m
    apply e.injective
    rw [he, he, φ.apply_symm_apply, φ.apply_symm_apply]
    exact hs (e m)
  have := congrArg φ key
  simpa using this

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- The `∃ maximal ideal, faithful` reformulation of `P74` (from `P74.reduce`) transfers along
a ring isomorphism, heterogeneously. -/
theorem P74.transfer_ideal {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∃ I : Ideal R, I.IsMaximal ∧ FaithfulSMul R (R ⧸ I)) :
    ∃ J : Ideal S, J.IsMaximal ∧ FaithfulSMul S (S ⧸ J) := by
  obtain ⟨I, hI, hfaith⟩ := h
  refine ⟨Submodule.map φ.toSemilinearEquiv.toLinearMap I, ?_, ?_⟩
  · rw [Ideal.isMaximal_def] at hI ⊢
    exact (Submodule.orderIsoMapComap φ.toSemilinearEquiv).isCoatom_iff I |>.mpr hI
  · set e := Submodule.Quotient.equiv I (Submodule.map φ.toSemilinearEquiv.toLinearMap I)
      φ.toSemilinearEquiv rfl with he_def
    exact P74.faithful_transfer φ e.toEquiv (fun r m => map_smulₛₗ e r m) hfaith

/-- `P74` (primitive ring) is invariant under `ULift`. -/
theorem P74.ulift_iff : RingPropertyULifts.{v, w} P74 P74 := fun {R : Type v} [Ring R] => by
  change (∃ (M : Type (max v w)) (_ : AddCommGroup M) (_ : Module (ULift.{w} R) M),
      IsSimpleModule (ULift.{w} R) M ∧ FaithfulSMul (ULift.{w} R) M) ↔
    (∃ (M : Type v) (_ : AddCommGroup M) (_ : Module R M),
      IsSimpleModule R M ∧ FaithfulSMul R M)
  rw [P74.reduce, P74.reduce]
  exact ⟨P74.transfer_ideal ULift.ringEquiv, P74.transfer_ideal ULift.ringEquiv.symm⟩

end

end DartLean
