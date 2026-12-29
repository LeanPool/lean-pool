/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Combinatorics.Derangements.Finite

/-! # Counting derangements by number of cycles

Remove a distinguished letter from its cycle. The other letter of a
two-cycle becomes a fixed point. In a longer cycle no new fixed point
appears and the number of nontrivial cycles stays the same.
-/

public section

namespace LiebAll.Cycles

open Equiv Equiv.Perm

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Removing a letter loses exactly one cycle if the old cycle was a pair. -/
theorem cut_count (f : Perm α) (x : α) (hx : f x ≠ x) :
    f.cycleType.card = (swap x (f x) * f).cycleType.card + if f (f x) = x then 1 else 0 := by
  induction f using cycle_induction_on with
  | base_one => exact (hx rfl).elim
  | base_cycles f hf =>
    rw [card_cycleType_eq_one.mpr hf]
    split
    · next h =>
      have he := hf.eq_swap_of_apply_apply_eq_self hx h
      rw [← he, show f * f = 1 by rw [he, swap_mul_self], cycleType_one,
        Multiset.card_zero, zero_add]
    · next h =>
      rw [card_cycleType_eq_one.mpr (hf.swap_mul hx h), add_zero]
  | induction_disjoint f g hd _ ihf ihg =>
    have aux (p q : Perm α) (hpq : p.Disjoint q) (hp : p x ≠ x)
        (ih : p.cycleType.card = (swap x (p x) * p).cycleType.card +
          if p (p x) = x then 1 else 0) :
        (p*q).cycleType.card = (swap x ((p*q) x) * (p*q)).cycleType.card +
          if (p*q) ((p*q) x) = x then 1 else 0 := by
      have hq := (hpq x).resolve_left hp
      have hq' := (hpq (p x)).resolve_left (p.injective.ne hp)
      have hs : (swap x (p x)).Disjoint q := by
        intro z
        by_cases h : z = x
        · exact Or.inr (h.symm ▸ hq)
        by_cases h' : z = p x
        · exact Or.inr (h'.symm ▸ hq')
        exact Or.inl (swap_apply_of_ne_of_ne h h')
      simp only [mul_apply, hq, hq', ← mul_assoc, hpq.cycleType_mul,
        (hs.mul_left hpq).cycleType_mul, Multiset.card_add]
      omega
    rcases hd x with hf | hg
    · rw [hd.commute.eq] at hx ⊢
      have hg : g x ≠ x := fun h => hx (hd.symm.mul_apply_eq_iff.mpr ⟨h,hf⟩)
      exact aux g f hd.symm hg (ihg hg)
    · have hf : f x ≠ x := fun h => hx (hd.mul_apply_eq_iff.mpr ⟨h,hg⟩)
      exact aux f g hd hf (ihf hf)

theorem cycleType_permCongr (e : α ≃ β) (f : Perm α) :
    (e.permCongr f).cycleType = f.cycleType := by
  let g : α ≃ {x : β // True} := e.trans (subtypeUnivEquiv (fun _ => trivial)).symm
  have he : e.permCongr f = f.extendDomain g := by
    ext y
    rw [permCongr_apply, extendDomain_apply_subtype f g (show True from trivial)]
    rfl
  rw [he, cycleType_extendDomain]

private def someEquiv (α : Type*) : α ≃ {x : Option α // x ≠ none} where
  toFun a := ⟨some a, Option.some_ne_none _⟩
  invFun
    | ⟨none,h⟩ => (h rfl).elim
    | ⟨some a,_⟩ => a
  left_inv _ := rfl
  right_inv
    | ⟨none,h⟩ => (h rfl).elim
    | ⟨some _,_⟩ => rfl

theorem cycleType_optionCongr (f : Perm α) : cycleType (optionCongr f) = f.cycleType := by
  have he : optionCongr f = f.extendDomain (someEquiv α) := by
    apply Perm.ext; intro y
    cases y with
    | none =>
      rw [extendDomain_apply_not_subtype f (someEquiv α) (b := none) (not_not.mpr rfl)]
      rfl
    | some y => exact (extendDomain_apply_image f (someEquiv α) y).symm
  rw [he, cycleType_extendDomain]

/-- Permutations with no fixed letters and exactly `k` nontrivial cycles. -/
abbrev Class (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :=
  { f : Perm α // (∀ y, f y ≠ y) ∧ f.cycleType.card = k }

theorem card_class_congr (e : α ≃ β) (k : ℕ) :
    Nat.card (Class α k) = Nat.card (Class β k) := by
  apply Nat.card_congr
  refine e.permCongr.subtypeEquiv ?_
  intro f
  rw [cycleType_permCongr]
  apply and_congr_left'
  constructor
  · intro hf y
    rw [permCongr_apply]
    exact fun h => hf (e.symm y) (e.injective (h.trans (e.apply_symm_apply y).symm))
  · intro hf x
    specialize hf (e x)
    rw [permCongr_apply, symm_apply_apply] at hf
    exact fun h => hf (congrArg e h)

private def insertLetter (a : Option α) (f : Perm α) : Perm (Option α) :=
  decomposeOption.symm (a,f)

omit [Fintype α] in
private theorem insert_none (a : Option α) (f : Perm α) :
    insertLetter a f none = a := by
  rw [insertLetter, decomposeOption_symm_apply, mul_apply]
  exact swap_apply_left none a

omit [Fintype α] in
private theorem insert_derangement (a : α) (f : Perm α) :
    (∀ y, insertLetter (some a) f y ≠ y) ↔ ∀ y, y ≠ a → f y ≠ y := by
  constructor
  · intro h y hya he
    apply h (some y)
    rw [insertLetter, decomposeOption_symm_apply, mul_apply, optionCongr_apply,
      Option.map_some, he]
    exact swap_apply_of_ne_of_ne (Option.some_ne_none _) (fun h => hya (Option.some.inj h))
  · rintro h (_ | y)
    · rw [insert_none]; exact Option.some_ne_none _
    rw [insertLetter, decomposeOption_symm_apply, mul_apply, optionCongr_apply, Option.map_some]
    by_cases hfy : f y = a
    · rw [hfy, swap_apply_right]
      exact (Option.some_ne_none _).symm
    rw [swap_apply_of_ne_of_ne (Option.some_ne_none _) (fun h => hfy (Option.some.inj h))]
    intro he
    have he' := Option.some.inj he
    exact h y (fun hya => hfy (he'.trans hya)) he'

private theorem insert_count (a : α) (f : Perm α) :
    (insertLetter (some a) f).cycleType.card =
      f.cycleType.card + if f a = a then 1 else 0 := by
  have h := cut_count (insertLetter (some a) f) none
    (by rw [insert_none]; exact Option.some_ne_none _)
  rw [insert_none, insertLetter, decomposeOption_symm_apply, ← mul_assoc, swap_mul_self,
    one_mul, cycleType_optionCongr, mul_apply, optionCongr_apply, Option.map_some] at h
  by_cases he : f a = a
  · simp only [he, swap_apply_right, ite_true] at h ⊢; exact h
  · rw [swap_apply_of_ne_of_ne (Option.some_ne_none _)
      (fun h => he (Option.some.inj h)), ite_eq_right (Option.some_ne_none _)] at h
    rwa [ite_eq_right he]

private def fixedFiber (a : α) (k : ℕ) :=
  { f : Perm α // (∀ y, y ≠ a → f y ≠ y) ∧ (f.cycleType.card +
    if f a = a then 1 else 0) = k }

private def fiberEquiv (α : Type*) [Fintype α] [DecidableEq α] (k : ℕ) :
    Class (Option α) k ≃ Σ a : α, fixedFiber a k := by
  let p (a : Option α) (f : Perm α) :=
    (∀ y, insertLetter a f y ≠ y) ∧ (insertLetter a f).cycleType.card = k
  have hnone : IsEmpty {f // p none f} := ⟨fun f => f.property.1 none (insert_none _ _)⟩
  calc
    Class (Option α) k ≃ {z : Option α × Perm α // p z.1 z.2} :=
      (subtypeEquivOfSubtype decomposeOption.symm).symm
    _ ≃ Σ a : Option α, {f : Perm α // p a f} := subtypeProdEquivSigmaSubtype p
    _ ≃ Σ a : α, {f : Perm α // p (some a) f} :=
      sigmaOptionEquivOfSome (fun a => {f : Perm α // p a f}) hnone
    _ ≃ Σ a : α, fixedFiber a k := by
      refine sigmaCongrRight fun a => subtypeEquivRight fun f => ?_
      simp only [p, insert_derangement, insert_count]

private def oldClassEquiv (a : α) (k : ℕ) :
    Class { y : α // y ≠ a } k ≃
    { f : Perm α // ((∀ y, y ≠ a → f y ≠ y) ∧ (f.cycleType.card +
      if f a = a then 1 else 0) = k+1) ∧ f a = a } := by
  let q (f : Perm α) := (∀ y, y ≠ a → f y ≠ y) ∧ f.cycleType.card = k
  let p (f : Perm α) := ∀ y, ¬(y ≠ a) → f y = y
  calc
    Class { y : α // y ≠ a } k ≃ {f : {f // p f} // q f.val} := by
      refine (Perm.subtypeEquivSubtypePerm (fun y => y ≠ a)).subtypeEquiv ?_
      intro f
      simp only [q, Perm.subtypeEquivSubtypePerm_apply_coe, cycleType_ofSubtype]
      apply and_congr_left'
      constructor
      · intro h y hy he
        rw [ofSubtype_apply_of_mem f hy] at he
        exact h ⟨y,hy⟩ (Subtype.ext he)
      · rintro h ⟨y,hy⟩ he
        apply h y hy
        rw [ofSubtype_apply_of_mem f hy, he]
    _ ≃ {f : Perm α // p f ∧ q f} := subtypeSubtypeEquivSubtypeInter p q
    _ ≃ _ := by
      refine subtypeEquivRight fun f => ?_
      have h : p f ↔ f a = a := by simp only [p, not_not, forall_eq]
      rw [h]
      by_cases hf : f a = a
      · simp only [q, hf, ite_true, Nat.add_right_cancel_iff, true_and, and_true]
      · simp only [hf, false_and, and_false]

private def splitEquiv (a : α) (k : ℕ) :
    fixedFiber a (k+1) ≃ Class { y : α // y ≠ a } k ⊕ Class α (k+1) := by
  let p (f : Perm α) := (∀ y, y ≠ a → f y ≠ y) ∧
    (f.cycleType.card + if f a = a then 1 else 0) = k+1
  let q (f : Perm α) := f a = a
  refine (sumCompl (fun f : Subtype p => q f.val)).symm.trans (sumCongr ?_ ?_)
  · exact (subtypeSubtypeEquivSubtypeInter p q).trans (oldClassEquiv a k).symm
  · refine (subtypeSubtypeEquivSubtypeInter p (fun f => ¬ q f)).trans ?_
    refine subtypeEquivRight fun f => ?_
    constructor
    · rintro ⟨⟨h,hk⟩,ha⟩
      refine ⟨fun y => ?_, ?_⟩
      · by_cases hy : y = a
        · subst y; exact ha
        · exact h y hy
      · rwa [ite_eq_right ha, add_zero] at hk
    · rintro ⟨h,hk⟩
      exact ⟨⟨fun y _ => h y, by rwa [ite_eq_right (h a), add_zero]⟩, h a⟩

/-- Number of derangements on `n` letters with `k` cycles. -/
@[expose] noncomputable def derangementCount (n k : ℕ) : ℕ :=
  Nat.card (Class (Fin n) k)

theorem derangementCount_succ (n k : ℕ) :
    derangementCount (n+2) (k+1) =
      (n+1) * (derangementCount (n+1) (k+1) + derangementCount n k) := by
  let e : Fin (n+2) ≃ Option (Fin (n+1)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_option])
  let g (a : Fin (n+1)) : {y // y ≠ a} ≃ Fin n :=
    Fintype.equivOfCardEq (by
      change Fintype.card {y // ¬y = a} = _
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin,
        Fintype.card_fin, Nat.add_sub_cancel])
  let h := (fiberEquiv (Fin (n+1)) (k+1)).trans
    (sigmaCongrRight (fun a => splitEquiv a k))
  apply (card_class_congr e (k+1)).trans
  apply (Nat.card_congr h).trans
  rw [Nat.card_sigma]
  have hc (a : Fin (n+1)) :
      Nat.card (Class {y // y ≠ a} k ⊕ Class (Fin (n+1)) (k+1)) =
        derangementCount (n+1) (k+1) + derangementCount n k := by
    rw [Nat.card_sum, add_comm]
    exact congrArg (Nat.card (Class (Fin (n+1)) (k+1)) + ·) (card_class_congr (g a) k)
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

theorem derangementCount_zero_zero : derangementCount 0 0 = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  refine ⟨inferInstance, ⟨1, ?_, card_cycleType_eq_zero.mpr rfl⟩⟩
  intro y
  exact Fin.elim0 y

theorem derangementCount_succ_zero (n : ℕ) : derangementCount (n+1) 0 = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨f,hf,hk⟩
  have he := card_cycleType_eq_zero.mp hk
  exact hf 0 (by rw [he]; rfl)

theorem twice_card_cycleType_le (f : Perm α) :
    2 * f.cycleType.card ≤ Fintype.card α := by
  have le_sum (s : Multiset ℕ) (hs : ∀ i ∈ s, 2 ≤ i) : 2*s.card ≤ s.sum := by
    induction s using Multiset.induction_on with
    | empty => simp only [Multiset.card_zero, mul_zero, Multiset.sum_zero, le_refl]
    | cons a s ih =>
      have ha := hs a (Multiset.mem_cons_self _ _)
      have ht := ih (fun i hi => hs i (Multiset.mem_cons_of_mem hi))
      rw [Multiset.card_cons, Multiset.sum_cons]
      omega
  apply (le_sum f.cycleType (fun _ => two_le_of_mem_cycleType)).trans
  rw [sum_cycleType]
  exact Finset.card_le_univ _

theorem derangementCount_zero {n k : ℕ} (h : n < 2 * k) : derangementCount n k = 0 := by
  apply Nat.card_eq_zero.mpr
  left
  constructor
  rintro ⟨f,_,hk⟩
  have hf := twice_card_cycleType_le f
  rw [hk, Fintype.card_fin] at hf
  exact h.not_ge hf

end LiebAll.Cycles
