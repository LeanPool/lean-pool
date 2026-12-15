/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.RingProperty
public import LeanPool.Dart.Proofs.Injectivity.Essential

/-! # Database of Ring Theory property 000092 -/

@[expose] public section

namespace DartLean

universe u

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- A ring isomorphism `φ : R ≃+* S` transports the CS property (`R` and `S` may live in different
universes, so this also consumes `ULift.ringEquiv`). -/
theorem isCSRing_of_ringEquiv' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S) (h : IsCSRing R) :
    IsCSRing S := by
  set E : Submodule R R ≃o Submodule S S :=
    Submodule.orderIsoMapComap φ.toSemilinearEquiv with hE
  intro N
  obtain ⟨D, ⟨D', hcompl⟩, hle, hess⟩ := h (E.symm N)
  refine ⟨E D, ⟨E D', E.isCompl hcompl⟩, ?_, ?_⟩
  · simpa using E.monotone hle
  · intro K hK hKne hcon
    refine hess (E.symm K) (by simpa using E.symm.monotone hK) (fun hc => hKne ?_) ?_
    · exact E.symm.injective (hc.trans E.symm.map_bot.symm)
    · rw [← E.symm.map_inf, hcon, E.symm.map_bot]

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- A ring isomorphism `φ : R ≃+* S` transports an `R`-module isomorphism between two left ideals
of `R` to an `S`-module isomorphism between their images.

The witness is the composite `Submodule.map φ I ≃ₛₗ[φ.symm] I ≃ₗ[R] D ≃ₛₗ[φ] Submodule.map φ D`,
whose total semilinearity datum is `φ.symm.comp φ = id S` (`RingHomInvPair.triples₂`), i.e. it is
honestly `S`-linear. -/
theorem nonempty_linearEquiv_map' {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    {I D : Submodule R R} (hiso : Nonempty (I ≃ₗ[R] D)) :
    Nonempty (Submodule.map (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) I ≃ₗ[S]
      Submodule.map (φ.toSemilinearEquiv : R →ₛₗ[(φ : R →+* S)] S) D) := by
  obtain ⟨g⟩ := hiso
  exact ⟨(φ.toSemilinearEquiv.submoduleMap I).symm.trans
    (g.trans (φ.toSemilinearEquiv.submoduleMap D))⟩

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- DART `PROP_000092`, "continuous": *"R is right CS, and any right ideal isomorphic to a direct
summand of R is itself a summand."*

Formalized as the conjunction of two conditions:

* `IsCSRing R` — every left ideal is essential in a direct summand (condition C1), the shared
  definition from `DartLean/Slop/Injectivity/Essential.lean` that `P109` and `P110` also use;
* if a left ideal `I` is isomorphic *as a left `R`-module* to a direct summand `D` of `R`, then
  `I` is itself a direct summand (condition C2).

`∃ D', IsCompl D D'` is "`D` is a direct summand of `R`", and `Nonempty (I ≃ₗ[R] D)` is "`I` is
isomorphic to `D`" (`≃ₗ` is data, so it is wrapped in `Nonempty` to land in `Prop`).

DART states this on the right and marks `PROP_000092` `symmetric: false`; per this repo's settled
left-handed convention both conjuncts are the left-module version.  Left and right continuity
genuinely differ, so this stays a plain `RingProperty`. -/
@[dart_property]
def P92 : RingProperty where
  toPred R := IsCSRing R ∧
    ∀ I D : Submodule R R, (∃ D' : Submodule R R, IsCompl D D') → Nonempty (I ≃ₗ[R] D) →
      ∃ I' : Submodule R R, IsCompl I I'
  well_defined {R S} _ _ φ h := by
    obtain ⟨hcs, hC2⟩ := h
    refine ⟨isCSRing_of_ringEquiv' φ hcs, ?_⟩
    -- `F` pushes left ideals of `S` back to `R` along `φ.symm`; `F.symm` pushes them forward.
    let F : Submodule S S ≃o Submodule R R :=
      Submodule.orderIsoMapComap φ.symm.toSemilinearEquiv
    intro I D hDsum hiso
    obtain ⟨D', hD⟩ := hDsum
    have hiso' : Nonempty (F I ≃ₗ[R] F D) := nonempty_linearEquiv_map' φ.symm hiso
    obtain ⟨I', hI'⟩ := hC2 (F I) (F D) ⟨F D', F.isCompl hD⟩ hiso'
    exact ⟨F.symm I', by simpa using F.symm.isCompl hI'⟩

section

universe v w

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
theorem P92_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P92 : RingProperty).left R) : (P92 : RingProperty).left S := by
  change IsCSRing S ∧ ∀ I D : Submodule S S, (∃ D' : Submodule S S, IsCompl D D') →
    Nonempty (I ≃ₗ[S] D) → ∃ I' : Submodule S S, IsCompl I I'
  have h : IsCSRing R ∧ ∀ I D : Submodule R R, (∃ D' : Submodule R R, IsCompl D D') →
      Nonempty (I ≃ₗ[R] D) → ∃ I' : Submodule R R, IsCompl I I' := h
  obtain ⟨hcs, hC2⟩ := h
  refine ⟨isCSRing_of_ringEquiv' φ hcs, ?_⟩
  let F : Submodule S S ≃o Submodule R R :=
    Submodule.orderIsoMapComap φ.symm.toSemilinearEquiv
  intro I D hDsum hiso
  obtain ⟨D', hD⟩ := hDsum
  have hiso' : Nonempty (F I ≃ₗ[R] F D) := nonempty_linearEquiv_map' φ.symm hiso
  obtain ⟨I', hI'⟩ := hC2 (F I) (F D) ⟨F D', F.isCompl hD⟩ hiso'
  exact ⟨F.symm I', by simpa using F.symm.isCompl hI'⟩

/-- `P92` ("continuous") is invariant under `ULift`. -/
theorem P92.ulift_iff : RingPropertyULifts.{v, w} P92 P92 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P92_transfer ULift.ringEquiv h, fun h => P92_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
