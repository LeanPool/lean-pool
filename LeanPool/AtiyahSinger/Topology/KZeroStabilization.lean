/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alpha Squared Labs, Codex
-/
-- Modified for Lean Pool.
module

public import LeanPool.AtiyahSinger.Topology.FiniteProjectiveModuleCategory
public import LeanPool.AtiyahSinger.Topology.ProjectiveKZero
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# Effective equality in the existing finite-projective K-zero group

Public module ID: M1925.

Equality of two positive classes in the original free-group quotient is witnessed
by one common finite projective summand. The proof compares the original quotient
with mathlib's group completion of the standard monoid of module isomorphism classes.
This auxiliary monoid is local to the proof; the original K-zero group is unchanged.

The common-summand criterion is the defining effective equality in Grothendieck
completion, as used in SG I.9 and Karoubi I.6. No cancellation of projective modules
or unstabilized isomorphism is asserted.
-/

@[expose] public noncomputable section

namespace AtiyahSinger

open scoped Matrix

universe u

variable {R : Type u} [CommRing R]

/-- Two projective classes agree exactly when one common finite projective summand
makes their original image modules isomorphic. -/
theorem kZeroClass_eq_iff_exists_stable_image_equiv (p q : IdempotentMatrix R) :
    kZeroClass R p = kZeroClass R q ↔
      ∃ r : IdempotentMatrix R, Nonempty ((p.image × r.image) ≃ₗ[R] (q.image × r.image)) := by
  constructor
  · intro hpq
    -- Form the standard additive monoid of finite-projective module isomorphism classes.
    let C := FiniteProjectiveModuleCat.{u} R
    let s : Setoid C := {
      r := fun P Q ↦ Nonempty (P.obj ≃ₗ[R] Q.obj)
      iseqv := ⟨fun P ↦ ⟨LinearEquiv.refl R P.obj⟩,
        fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩ }
    let M := Quotient s
    let zeroObj : C := FiniteProjectiveModuleCat.of R (Fin 0 → R)
    let sumObj (P Q : C) : C := FiniteProjectiveModuleCat.of R (P.obj × Q.obj)
    let cls : C → M := Quotient.mk s
    let add : M → M → M := Quotient.map₂ sumObj (by
      intro P P' ⟨e⟩ Q Q' ⟨f⟩
      exact ⟨e.prodCongr f⟩)
    let : AddCommMonoid M := {
      add := add
      zero := cls zeroObj
      add_assoc := by
        intro a b c
        refine Quotient.inductionOn₃ a b c ?_
        intro P Q S
        exact Quotient.sound ⟨LinearEquiv.prodAssoc R P.obj Q.obj S.obj⟩
      zero_add := by
        intro a
        refine Quotient.inductionOn a ?_
        intro P
        exact Quotient.sound ⟨LinearEquiv.uniqueProd⟩
      add_zero := by
        intro a
        refine Quotient.inductionOn a ?_
        intro P
        exact Quotient.sound ⟨LinearEquiv.prodUnique⟩
      add_comm := by
        intro a b
        refine Quotient.inductionOn₂ a b ?_
        intro P Q
        exact Quotient.sound ⟨LinearEquiv.prodComm R P.obj Q.obj⟩
      nsmul := @nsmulRec M ⟨cls zeroObj⟩ ⟨add⟩
      nsmul_zero := fun _ ↦ rfl
      nsmul_succ := fun _ _ ↦ rfl }
    let imageObj (r : IdempotentMatrix R) : C := by
      let := r.finite_image
      let := r.projective_image
      exact FiniteProjectiveModuleCat.of R r.image
    let v (r : IdempotentMatrix R) : Algebra.GrothendieckAddGroup M :=
      Algebra.GrothendieckAddGroup.of (cls (imageObj r))
    -- The two original relation families vanish in this concrete group completion.
    have hiso (a b : IdempotentMatrix R) (hab : a.IsEquivalent b) : v a = v b := by
      apply congrArg Algebra.GrothendieckAddGroup.of
      apply Quotient.sound
      exact (IdempotentMatrix.isEquivalent_iff_nonempty_linearEquiv a b).mp hab
    have hadd (a b : IdempotentMatrix R) : v (a.blockSum b) = v a + v b := by
      change Algebra.GrothendieckAddGroup.of (cls (imageObj (a.blockSum b))) =
        Algebra.GrothendieckAddGroup.of (cls (imageObj a)) +
          Algebra.GrothendieckAddGroup.of (cls (imageObj b))
      rw [← map_add]
      apply congrArg Algebra.GrothendieckAddGroup.of
      exact Quotient.sound ⟨a.blockSumImageEquiv b⟩
    obtain ⟨φ, hφ, _⟩ := kZero_universal_property v hiso hadd
    have heq : Algebra.GrothendieckAddGroup.of (cls (imageObj p)) =
        Algebra.GrothendieckAddGroup.of (cls (imageObj q)) :=
      (hφ p).symm.trans ((congrArg φ hpq).trans (hφ q))
    -- Localization equality extracts one actual common summand without cancellation.
    obtain ⟨c, hc⟩ :=
      (AddSubmonoid.LocalizationMap.eq_iff_exists (AddLocalization.addMonoidOf
        (⊤ : AddSubmonoid M))).mp heq
    obtain ⟨P, hP⟩ := Quotient.exists_rep (c : M)
    rw [← hP] at hc
    obtain ⟨e⟩ : Nonempty ((P.obj × p.image) ≃ₗ[R] (P.obj × q.image)) :=
      Quotient.exact hc
    -- Realize that same finite-projective module by an original finite idempotent.
    obtain ⟨r, ⟨a⟩⟩ := exists_idempotentMatrix_of_finite_projective R P.obj
    refine ⟨r, ⟨?_⟩⟩
    exact ((LinearEquiv.refl R p.image).prodCongr a).trans
      ((LinearEquiv.prodComm R p.image P.obj).trans
        (e.trans ((LinearEquiv.prodComm R P.obj q.image).trans
          ((LinearEquiv.refl R q.image).prodCongr a.symm))))
  · rintro ⟨r, ⟨e⟩⟩
    -- The same summand may be cancelled in the group, without cancelling it as a module.
    let a := p.blockSumImageEquiv r
    let b := q.blockSumImageEquiv r
    have h := kZeroClass_eq_of_isEquivalent (p.blockSum r) (q.blockSum r)
      ((IdempotentMatrix.isEquivalent_iff_nonempty_linearEquiv _ _).mpr
        ⟨a.trans (e.trans b.symm)⟩)
    rw [kZeroClass_blockSum, kZeroClass_blockSum] at h
    exact add_right_cancel h

end AtiyahSinger
