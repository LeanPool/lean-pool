/-
Copyright (c) 2026 Vasily Ionin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vasily Ionin
-/
-- Modified by Lean Pool for this import.
module

public import LeanPool.WhiteheadAsphericity.WhiteheadDirect.BalanceCollapse

/-!
# Changes of free basis and the Whitehead move

An automorphism of the free group on the old generators extends to the
ambient free group by fixing every new generator. We transport independence
of the boundary through the abelianized inverse. Independent conjugations of
the attaching words are allowed, for instance when changing their starting
points.
-/

@[expose] public section

open CyclicTowers.Presentation

namespace WhiteheadDirect

universe u
noncomputable section

theorem Ambient.relator_ne_one {J B : Type} {r : J → FreeGroup B}
    (amb : Ambient.{u} r) (j : J) : r j ≠ 1 :=
  relator_ne_one_of_injective amb.inj j

namespace Pivot

section Transport

variable {A B J : Type*} {r : J → FreeGroup A} {s : J → FreeGroup B}

theorem normal_le {G : Type*} [Group G] {v w : J → G}
    (hc : ∀ j, IsConj (v j) (w j)) :
    Subgroup.normalClosure (Set.range w) ≤ Subgroup.normalClosure (Set.range v) := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨j,rfl⟩
  exact Subgroup.conjugatesOfSet_subset_normalClosure
    (Group.mem_conjugatesOfSet_iff.mpr ⟨v j,Set.mem_range_self j,hc j⟩)

/-- The change of free basis descends to an isomorphism of presented groups. -/
def groupEquiv (e : FreeGroup A ≃* FreeGroup B)
    (hc : ∀ j, IsConj (e (r j)) (s j)) : Old r ≃* Old s := by
  refine QuotientGroup.congr (Subgroup.normalClosure (Set.range r))
    (Subgroup.normalClosure (Set.range s)) e ?_
  change Subgroup.map e.toMonoidHom _ = _
  rw [Subgroup.map_normalClosure _ e.toMonoidHom e.surjective, ← Set.range_comp]
  exact le_antisymm (normal_le (fun j => (hc j).symm)) (normal_le hc)

/-- Independence is preserved even if the alphabets and index set are infinite. -/
theorem independent (R : Type*) [CommRing R] (e : FreeGroup A ≃* FreeGroup B)
    (hc : ∀ j, IsConj (e (r j)) (s j)) (hi : Function.Injective (boundary R r)) :
    Function.Injective (boundary R s) := by
  let f := Finsupp.linearCombination R
    (fun b => (chain R (e.symm (FreeGroup.of b))).toAdd)
  have hf : (AddMonoidHom.toMultiplicative f.toAddMonoidHom).comp (chain R) =
      (chain R).comp e.symm.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun b => ?_
    rw [MonoidHom.comp_apply,chain_of]
    change Multiplicative.ofAdd (f (Finsupp.single b 1)) = chain R (e.symm (FreeGroup.of b))
    simp [f]
  have hd : f.comp (boundary R s) = boundary R r := by
    apply Finsupp.lhom_ext
    intro j x
    have hj : f (chain R (s j)).toAdd = (chain R (r j)).toAdd := by
      have h : f (chain R (s j)).toAdd = (chain R (e.symm (s j))).toAdd :=
        congrArg Multiplicative.toAdd (DFunLike.congr_fun hf (s j))
      obtain ⟨c,hc'⟩ := isConj_iff.mp (hc j)
      rw [h, ← hc', map_mul e.symm, map_mul e.symm, map_inv e.symm, e.symm_apply_apply,
        map_mul (chain R), map_mul (chain R), map_inv (chain R),
        mul_comm _ (chain R (r j)), mul_inv_cancel_right]
    rw [LinearMap.comp_apply, boundary, boundary, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, map_smul, hj]
  intro v v' hv
  apply hi
  rw [← hd]
  exact congrArg f hv

end Transport

section Extension

variable {A B U : Type*}

/-- Extend the free-group equivalence by the identity on extra generators. -/
def extend (U : Type*) (e : FreeGroup A ≃* FreeGroup B) :
    FreeGroup (A ⊕ U) →* FreeGroup (B ⊕ U) :=
  FreeGroup.lift (Sum.elim (fun a => FreeGroup.map Sum.inl (e (FreeGroup.of a)))
    (fun u => FreeGroup.of (Sum.inr u)))

@[simp] theorem extend_left (e : FreeGroup A ≃* FreeGroup B) (x : FreeGroup A) :
    extend U e (FreeGroup.map Sum.inl x) = FreeGroup.map Sum.inl (e x) := by
  have h : (extend U e).comp (FreeGroup.map Sum.inl) =
      (FreeGroup.map Sum.inl).comp e.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun a => ?_
    simp [extend]
  exact DFunLike.congr_fun h x

@[simp] theorem extend_right (e : FreeGroup A ≃* FreeGroup B) (u : U) :
    extend U e (FreeGroup.of (Sum.inr u)) = FreeGroup.of (Sum.inr u) := by
  simp [extend]

theorem extend_inverse (U : Type*) (e : FreeGroup A ≃* FreeGroup B) :
    (extend U e.symm).comp (extend U e) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun x => ?_
  cases x with
  | inl a =>
    change extend U e.symm (extend U e (FreeGroup.of (Sum.inl a))) = _
    rw [← FreeGroup.map.of, extend_left, extend_left, e.symm_apply_apply, FreeGroup.map.of]
    rfl
  | inr u => simp

/-- Extend the change of basis over the additional generators in a presentation. -/
def extendEquiv (U : Type*) (e : FreeGroup A ≃* FreeGroup B) :
    FreeGroup (A ⊕ U) ≃* FreeGroup (B ⊕ U) :=
  MonoidHom.toMulEquiv (extend U e) (extend U e.symm)
    (extend_inverse U e) (extend_inverse U e.symm)

end Extension

section Automorphism

variable {A : Type*}

/-- The change of free generators that transfers the specified powers of the pivot. -/
def slide (a : A) (p q : A → ℤ) : FreeGroup A →* FreeGroup A :=
  FreeGroup.lift fun b => FreeGroup.of a ^ p b * FreeGroup.of b * FreeGroup.of a ^ q b

@[simp] theorem slide_of (a : A) (p q : A → ℤ) (b : A) :
    slide a p q (FreeGroup.of b) =
      FreeGroup.of a ^ p b * FreeGroup.of b * FreeGroup.of a ^ q b :=
  FreeGroup.lift_apply_of

theorem slide_inverse (a : A) (p q : A → ℤ) (hp : p a = 0) (hq : q a = 0) :
    (slide a (-p) (-q)).comp (slide a p q) = MonoidHom.id _ := by
  refine FreeGroup.ext_hom _ _ fun b => ?_
  have ha : slide a (-p) (-q) (FreeGroup.of a) = FreeGroup.of a := by
    simp [hp,hq]
  rw [MonoidHom.comp_apply, slide_of, map_mul, map_mul, map_zpow, map_zpow, ha, slide_of,
    Pi.neg_apply, Pi.neg_apply, zpow_neg, zpow_neg, ← mul_assoc, mul_inv_cancel_left,
    inv_mul_cancel_right]
  rfl

/-- A Whitehead automorphism with pivot letter `a`. The two integer
functions give the powers inserted on either side of each generator. -/
def whitehead (a : A) (p q : A → ℤ) (hp : p a = 0) (hq : q a = 0) :
    FreeGroup A ≃* FreeGroup A :=
  MonoidHom.toMulEquiv (slide a p q) (slide a (-p) (-q))
    (slide_inverse a p q hp hq)
    (by simpa only [neg_neg] using
      slide_inverse a (-p) (-q) (by simp [hp]) (by simp [hq]))

@[simp] theorem whitehead_of (a : A) (p q : A → ℤ) (hp : p a = 0) (hq : q a = 0) (b : A) :
    whitehead a p q hp hq (FreeGroup.of b) =
      FreeGroup.of a ^ p b * FreeGroup.of b * FreeGroup.of a ^ q b :=
  slide_of a p q b

@[simp] theorem whitehead_symm_of (a : A) (p q : A → ℤ) (hp : p a = 0) (hq : q a = 0)
    (b : A) : (whitehead a p q hp hq).symm (FreeGroup.of b) =
      FreeGroup.of a ^ (-p b) * FreeGroup.of b * FreeGroup.of a ^ (-q b) :=
  slide_of a (-p) (-q) b

end Automorphism
end Pivot

namespace Ambient

variable {A B J : Type} {r : J → FreeGroup A} {s : J → FreeGroup B}

/-- An arbitrary free change of basis followed by independent conjugations
of the relators preserves the ambient hypothesis. -/
theorem change_basis_conj (h : Ambient.{u} r) (e : FreeGroup A ≃* FreeGroup B)
    (hc : ∀ j, IsConj (e (r j)) (s j)) : Ambient.{u} s := by
  obtain ⟨I,U,w,hi,hg⟩ := h
  let E := Pivot.extendEquiv U e
  have hc' : ∀ t, IsConj (E (combined r w t)) (combined s (E ∘ w) t) := by
    rintro (j | i)
    · obtain ⟨c,hc'⟩ := isConj_iff.mp (hc j)
      change IsConj (Pivot.extend U e (FreeGroup.map Sum.inl (r j)))
        (FreeGroup.map Sum.inl (s j))
      rw [Pivot.extend_left, ← hc', map_mul, map_mul, map_inv]
      exact isConj_iff.mpr ⟨_,rfl⟩
    · exact IsConj.refl _
  let f := Pivot.groupEquiv E hc'
  exact ⟨I,U,E ∘ w, Pivot.independent ℤ E hc' hi,
    ⟨fun x y => f.symm.injective (hg.elim _ _)⟩⟩

theorem change_basis (h : Ambient.{u} r) (e : FreeGroup A ≃* FreeGroup B) :
    Ambient.{u} (e ∘ r) :=
  h.change_basis_conj e (fun _ => IsConj.refl _)

theorem conjugate (h : Ambient.{u} r) (c : J → FreeGroup A) :
    Ambient.{u} (fun j => c j * r j * (c j)⁻¹) :=
  h.change_basis_conj (MulEquiv.refl _) (fun j => isConj_iff.mpr ⟨c j,rfl⟩)

end Ambient

end
end WhiteheadDirect
