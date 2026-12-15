/-
Copyright (c) 2026 Vlad Tsyrklevich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlad Tsyrklevich
-/
-- Modified for Lean Pool.

module

public import LeanPool.Dart.Proofs.Annihilators.Annihilator
public import LeanPool.Dart.Proofs.RingProperties.P85.Def

/-! # Database of Ring Theory property 000086 -/

@[expose] public section

namespace DartLean

universe u

/-- DART `PROP_000086`, "Goldie ring": *"R has finite right uniform dimension and ACC on right
annihilators."*

Two conjuncts, both spelled out locally:

* **finite uniform dimension** — reused verbatim from `P85` (`PROP_000085`): no `ℕ`-indexed
  family of nonzero left ideals whose sum is direct.
* **ACC on annihilators** — the ascending chain condition on the sub-poset of `Ideal R` consisting
  of those left ideals that arise as `leftAnnihilator X` for some `X ⊆ R`, phrased (as in `P88`)
  as `WellFoundedGT` of that subtype.

DART states both conjuncts on the right and marks `PROP_000086` `symmetric: false`; per this
repo's left-handed convention both are formalized on the left — `Submodule R R` is the
lattice of *left* ideals, and correspondingly the annihilator chain condition is on *left*
annihilators `{r | ∀ x ∈ X, r * x = 0}`.

Caveat: the classical "left Goldie" condition pairs
finite left uniform dimension with ACC on **left** annihilators (Lam, *Lectures on Modules and
Rings*, §11), which is what is formalized here; that is the exact mirror of DART's right-handed
sentence, so the two are the honest left/right pair rather than a mismatch. -/
@[dart_property]
def P86 : RingProperty where
  toPred R := P85.left R ∧
    WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X}
  well_defined {R S} _ _ φ h := by
    obtain ⟨h85, hacc⟩ := h
    refine ⟨P85.well_defined φ h85, ?_⟩
    -- The two sub-posets of annihilator ideals are order-isomorphic via `Ideal.map φ`.
    let e : {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} ≃
        {J : Ideal S // ∃ Y : Set S, J = leftAnnihilator Y} :=
      { toFun := fun I => ⟨Ideal.map (φ : R →+* S) I.val, by
          obtain ⟨X, hX⟩ := I.property
          exact ⟨φ '' X, by rw [hX, map_leftAnnihilator]⟩⟩
        invFun := fun J => ⟨Ideal.map (φ.symm : S →+* R) J.val, by
          obtain ⟨Y, hY⟩ := J.property
          exact ⟨φ.symm '' Y, by rw [hY, map_leftAnnihilator]⟩⟩
        left_inv := fun I => Subtype.ext (Ideal.map_of_equiv φ)
        right_inv := fun J => Subtype.ext (by
          have h1 := Ideal.map_of_equiv φ.symm (I := J.val)
          rwa [RingEquiv.symm_symm] at h1) }
    have hmonoFwd : Monotone e := fun I J hij => Ideal.map_mono hij
    have hmonoBwd : Monotone e.symm := fun I J hij => Ideal.map_mono hij
    let eOrd : {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} ≃o
        {J : Ideal S // ∃ Y : Set S, J = leftAnnihilator Y} :=
      e.toOrderIso hmonoFwd hmonoBwd
    have embed : (fun (x y : {J : Ideal S // ∃ Y : Set S, J = leftAnnihilator Y}) => y < x) ↪r
        (fun (x y : {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X}) => y < x) :=
      ⟨eOrd.symm.toEquiv.toEmbedding, fun {a b} => by
        simp only [Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
        exact eOrd.symm.lt_iff_lt⟩
    exact RelEmbedding.wellFounded' embed

section

universe v w

/-- The `P86.well_defined` argument, restated heterogeneously (verbatim copy —
    `map_leftAnnihilator`
and `Ideal.map_of_equiv` are already heterogeneous). -/
theorem P86.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : P85.left R ∧ WellFoundedGT {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X}) :
    P85.left S ∧ WellFoundedGT {J : Ideal S // ∃ Y : Set S, J = leftAnnihilator Y} := by
  obtain ⟨h85, hacc⟩ := h
  refine ⟨P85.transfer φ h85, ?_⟩
  let e : {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} ≃
      {J : Ideal S // ∃ Y : Set S, J = leftAnnihilator Y} :=
    { toFun := fun I => ⟨Ideal.map (φ : R →+* S) I.val, by
        obtain ⟨X, hX⟩ := I.property
        exact ⟨φ '' X, by rw [hX, map_leftAnnihilator]⟩⟩
      invFun := fun J => ⟨Ideal.map (φ.symm : S →+* R) J.val, by
        obtain ⟨Y, hY⟩ := J.property
        exact ⟨φ.symm '' Y, by rw [hY, map_leftAnnihilator]⟩⟩
      left_inv := fun I => Subtype.ext (Ideal.map_of_equiv φ)
      right_inv := fun J => Subtype.ext (by
        have h1 := Ideal.map_of_equiv φ.symm (I := J.val)
        rwa [RingEquiv.symm_symm] at h1) }
  have hmonoFwd : Monotone e := fun I J hij => Ideal.map_mono hij
  have hmonoBwd : Monotone e.symm := fun I J hij => Ideal.map_mono hij
  let eOrd : {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X} ≃o
      {J : Ideal S // ∃ Y : Set S, J = leftAnnihilator Y} :=
    e.toOrderIso hmonoFwd hmonoBwd
  have embed : (fun (x y : {J : Ideal S // ∃ Y : Set S, J = leftAnnihilator Y}) => y < x) ↪r
      (fun (x y : {I : Ideal R // ∃ X : Set R, I = leftAnnihilator X}) => y < x) :=
    ⟨eOrd.symm.toEquiv.toEmbedding, fun {a b} => by
      simp only [Equiv.coe_toEmbedding, OrderIso.coe_toEquiv]
      exact eOrd.symm.lt_iff_lt⟩
  exact RelEmbedding.wellFounded' embed

/-- `P86` (Goldie ring) is invariant under `ULift`. -/
theorem P86.ulift_iff : RingPropertyULifts.{v, w} P86 P86 := fun {R : Type v} [Ring R] =>
  ⟨P86.transfer ULift.ringEquiv, P86.transfer ULift.ringEquiv.symm⟩

end

end DartLean
