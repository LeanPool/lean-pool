/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # Database of Ring Theory property 000081 -/

@[expose] public section

namespace DartLean

universe u

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- DART `PROP_000081`, "Kasch": *"Every simple right module is isomorphic to a minimal right
ideal of R."*

Per this repo's left-handed convention this is formalized on the **left**: every simple
*left* `R`-module is isomorphic to a minimal *left* ideal of `R`.  DART marks `PROP_000081`
`symmetric: false` (left Kasch and right Kasch genuinely differ), so this stays a plain
`RingProperty` and `.left`/`.right` must be tracked separately per ring.

**"Minimal left ideal"** is `I : Submodule R R` with `IsSimpleModule R I`: submodules of `↥I`
correspond to left ideals of `R` contained in `I`, so `↥I` being a simple module says exactly that
`I` is a minimal nonzero left ideal.  (`Submodule R R` is Mathlib's lattice of *left* ideals.)

**Universe of the quantifier.** `RingProperty.toPred` takes `R : Type u`, so the quantifier
`∀ M : Type u` here ranges only over `R`-modules in `R`'s own universe rather than over all
`Type v`.  This loses nothing: every simple left `R`-module is isomorphic to `R ⧸ m` for some
maximal left ideal `m` (send `x ↦ r • x` for any fixed nonzero `x`), and `R ⧸ m : Type u`.  So the
`Type u` version quantified here already meets a representative of every isomorphism class of
simple left `R`-modules, and is equivalent to the universe-polymorphic statement.  A genuinely
universe-polymorphic `toPred` is not available anyway — the `RingProperty` structure fixes a single
universe — and `ULift`-ing would change nothing since `IsSimpleModule` and `≃ₗ` are both stable
under `ULift`.

**`well_defined`.** Given `φ : R ≃+* S` and a simple `S`-module `M`, restrict scalars along `φ` to
give `M` an `R`-module structure (`Module.compHom M φ`).  The identity function is then a bijective
`φ.symm`-semilinear map `M ≃ₛₗ[φ.symm] M` from the `S`-structure to the `R`-structure, so
`LinearMap.isSimpleModule_iff_of_bijective` makes `M` a simple `R`-module; the hypothesis supplies
a minimal left ideal `I` of `R` and `g : M ≃ₗ[R] ↥I`; and `Submodule.map φ I` is a minimal left
ideal of `S` with
`M ≃ₛₗ[φ.symm] M ≃ₗ[R] ↥I ≃ₛₗ[φ] ↥(Submodule.map φ I)`,
whose composite semilinearity datum is `φ.symm.comp φ = id S`, i.e. an honest `S`-linear
isomorphism. -/
@[dart_property]
def P81 : RingProperty.{u} where
  toPred R := ∀ (M : Type u) [AddCommGroup M] [Module R M], IsSimpleModule R M →
    ∃ I : Submodule R R, IsSimpleModule R I ∧ Nonempty (M ≃ₗ[R] I)
  well_defined {R S} _ _ φ h := by
    intro M _ _ hM
    -- Restrict scalars along `φ`: `r •_R m := φ r •_S m`.
    let : Module R M := Module.compHom M (φ : R →+* S)
    have : RingHomSurjective (φ.symm : S →+* R) := ⟨φ.symm.surjective⟩
    have : RingHomSurjective (φ : R →+* S) := ⟨φ.surjective⟩
    -- The identity function, viewed as a `φ.symm`-semilinear equivalence between the two
    -- module structures on `M`.
    let l : M ≃ₛₗ[(φ.symm : S →+* R)] M :=
      { toFun := id
        map_add' := fun _ _ => rfl
        map_smul' := fun s m => by
          change s • m = (φ (φ.symm s)) • m
          rw [φ.apply_symm_apply]
        invFun := id
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hMR : IsSimpleModule R M :=
      (LinearMap.isSimpleModule_iff_of_bijective (σ := (φ.symm : S →+* R)) l.toLinearMap
        l.bijective).mp hM
    obtain ⟨I, hIsimple, ⟨g⟩⟩ := h M hMR
    refine ⟨Submodule.map (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) I, ?_, ?_⟩
    · exact (LinearMap.isSimpleModule_iff_of_bijective (σ := (φ : R →+* S))
        (φ.toSemilinearEquiv.submoduleMap I).toLinearMap
        (φ.toSemilinearEquiv.submoduleMap I).bijective).mp hIsimple
    · exact ⟨l.trans (g.trans (φ.toSemilinearEquiv.submoduleMap I))⟩

section

universe u1 u2 v w

/-- **Universe erasure.** `P81`'s defining quantifier ranges over a module `M` in the ring's own
universe, but (exactly as `P81`'s own `Def.lean` docstring observes) every simple module is
linearly equivalent to `R ⧸ 𝔍` for a maximal left ideal `𝔍` regardless of which universe it lives
in (`isSimpleModule_iff_quot_maximal`), so the property is equivalent to a statement with no
leftover module-universe quantifier. `u` is `R`'s own universe (matching `M`'s in the LHS, as in
`P81`'s own definition), and this is universe-polymorphic so it can be instantiated at both `v`
and `max v w`.

(The explicit `(R ⧸ 𝔍 : Type u)` ascriptions below work around a higher-order-unification hiccup:
without them Lean tries to synthesize `HasQuotient R (Type u)` literally, rather than inferring
the quotient's *value* type as `Type u`.) -/
theorem P81.reduce {R : Type u} [Ring R] :
    (∀ (M : Type u) [AddCommGroup M] [Module R M], IsSimpleModule R M →
      ∃ I : Submodule R R, IsSimpleModule R I ∧ Nonempty (M ≃ₗ[R] I)) ↔
    (∀ 𝔍 : Ideal R, 𝔍.IsMaximal →
      ∃ I : Submodule R R, IsSimpleModule R I ∧ Nonempty ((R ⧸ 𝔍 : Type u) ≃ₗ[R] I)) := by
  constructor
  · intro h 𝔍 h𝔍
    exact h (R ⧸ 𝔍) (isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp h𝔍))
  · intro h M _ _ hM
    obtain ⟨𝔍, h𝔍, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hM
    obtain ⟨I, hI, ⟨e'⟩⟩ := h 𝔍 h𝔍
    exact ⟨I, hI, ⟨e.trans e'⟩⟩

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- The `∃ maximal ideal, minimal ideal, quotient ≅ minimal ideal` reformulation of `P81` (from
`P81.reduce`) transfers along a ring isomorphism, heterogeneously. Mirrors `P81.well_defined`'s
own argument verbatim (composing the `φ.symm`-semilinear identity map `R ⧸ 𝔍 ≃ₛₗ[φ.symm] S ⧸ 𝔍'`
— via `Submodule.Quotient.equiv` and `comap_equiv_eq_map_symm` — with the given `R ⧸ 𝔍 ≃ₗ[R] I`
and the `φ`-semilinear `↥I ≃ₛₗ[φ] ↥(map φ I)`), just at two different universes. -/
theorem P81.transfer_ideal {R : Type u1} {S : Type u2} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ 𝔍 : Ideal R, 𝔍.IsMaximal →
      ∃ I : Submodule R R, IsSimpleModule R I ∧ Nonempty ((R ⧸ 𝔍 : Type u1) ≃ₗ[R] I)) :
    ∀ 𝔍' : Ideal S, 𝔍'.IsMaximal →
      ∃ I' : Submodule S S, IsSimpleModule S I' ∧ Nonempty ((S ⧸ 𝔍' : Type u2) ≃ₗ[S] I') := by
  intro 𝔍' h𝔍'
  set 𝔍 : Ideal R := Ideal.comap (φ : R →+* S) 𝔍' with h𝔍def
  have h𝔍max : 𝔍.IsMaximal := by
    rw [Ideal.isMaximal_def] at h𝔍' ⊢
    exact φ.idealComapOrderIso.isCoatom_iff 𝔍' |>.mpr h𝔍'
  obtain ⟨I, hI, ⟨g⟩⟩ := h 𝔍 h𝔍max
  have hmap : 𝔍 = Submodule.map (φ.symm.toSemilinearEquiv : S →ₛₗ[(φ.symm : S →+* R)] R) 𝔍' := by
    rw [h𝔍def]
    have h1 : Ideal.comap (φ : R →+* S) 𝔍' = Ideal.map (φ.symm : S →+* R) 𝔍' := by
      have h0 := Ideal.comap_symm (φ.symm) (I := 𝔍')
      rwa [RingEquiv.symm_symm] at h0
    rw [h1]
    have : RingHomSurjective (φ.symm : S →+* R) := ⟨φ.symm.surjective⟩
    rw [Ideal.map_eq_submodule_map (φ.symm : S →+* R) 𝔍']
    rfl
  set l : (S ⧸ 𝔍' : Type u2) ≃ₛₗ[(φ.symm : S →+* R)] (R ⧸ 𝔍 : Type u1) :=
    Submodule.Quotient.equiv 𝔍' 𝔍 φ.symm.toSemilinearEquiv hmap.symm with hl
  refine ⟨Submodule.map (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) I, ?_, ?_⟩
  · exact (LinearMap.isSimpleModule_iff_of_bijective (σ := (φ : R →+* S))
      (φ.toSemilinearEquiv.submoduleMap I).toLinearMap
      (φ.toSemilinearEquiv.submoduleMap I).bijective).mp hI
  · exact ⟨l.trans (g.trans (φ.toSemilinearEquiv.submoduleMap I))⟩

/-- `P81` (Kasch ring) is invariant under `ULift`. -/
theorem P81.ulift_iff : RingPropertyULifts.{v, w} P81 P81 := fun {R : Type v} [Ring R] => by
  change (∀ (M : Type (max v w)) [AddCommGroup M] [Module (ULift.{w} R) M],
      IsSimpleModule (ULift.{w} R) M →
        ∃ I : Submodule (ULift.{w} R) (ULift.{w} R), IsSimpleModule (ULift.{w} R) I ∧
          Nonempty (M ≃ₗ[ULift.{w} R] I)) ↔
    (∀ (M : Type v) [AddCommGroup M] [Module R M], IsSimpleModule R M →
      ∃ I : Submodule R R, IsSimpleModule R I ∧ Nonempty (M ≃ₗ[R] I))
  rw [P81.reduce, P81.reduce]
  exact ⟨P81.transfer_ideal ULift.ringEquiv, P81.transfer_ideal ULift.ringEquiv.symm⟩

end

end DartLean
