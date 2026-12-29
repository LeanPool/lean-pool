/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Circuit
import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Derangements
import Mathlib.GroupTheory.Perm.Fin

/-! # Relabeling derangements as pairs and longer circuits

The lengths of the long circuits can be listed in any order. Equality of
cycle types gives a relabeling. Precomposition with this relabeling is a
bijection on the embeddings in the signed sum.
-/

public section

namespace LiebAll.Cycles

open Equiv Equiv.Perm Finset

private theorem cycleType_blocks {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] (f : Perm α) (tag : α → ι) (g : ι → Perm α)
    (htag : ∀ x, tag (f x) = tag x) (hon : ∀ x, g (tag x) x = f x)
    (hoff : ∀ i x, tag x ≠ i → g i x = x) :
    f.cycleType = ∑ i, (g i).cycleType := by
  classical
  have aux (s : Finset ι) : ∃ p : Perm α,
      p.cycleType = ∑ i ∈ s, (g i).cycleType ∧
      ∀ x, p x = if tag x ∈ s then f x else x := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by rw [cycleType_one, sum_empty], fun x => by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p,hp,hx⟩ := ih
      have hd : (g i).Disjoint p := by
        intro x
        by_cases h : tag x = i
        · exact Or.inr (by rw [hx,h,ite_eq_right hi])
        · exact Or.inl (hoff i x h)
      refine ⟨g i * p, by rw [hd.cycleType_mul, hp, sum_insert hi], ?_⟩
      intro x
      rw [mul_apply, hx]
      by_cases h : tag x = i
      · rw [h, ite_eq_right hi, ite_eq_left (mem_insert_self ..), ← h, hon]
      simp only [mem_insert, or_iff_right h]
      split
      · exact hoff i _ (by rwa [htag])
      · exact hoff i _ h
  obtain ⟨p,hp,hf⟩ := aux univ
  have he : p = f := Perm.ext fun x => by rw [hf, ite_eq_left (mem_univ _)]
  rwa [he] at hp

variable {a b : ℕ}

private def pairMap (k : Fin b → ℕ) (i : Fin a) : Bool ↪ Circuit a k :=
  ⟨fun t => .inl (i,t), fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2⟩

private def longMap (a : ℕ) (k : Fin b → ℕ) (i : Fin b) : Fin (k i+3) ↪ Circuit a k :=
  ⟨fun t => .inr ⟨i,t⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2⟩

private def tag (a : ℕ) (k : Fin b → ℕ) : Circuit a k → Fin a ⊕ Fin b
  | .inl (i,_) => .inl i
  | .inr ⟨i,_⟩ => .inr i

private def block (a : ℕ) (k : Fin b → ℕ) : Fin a ⊕ Fin b → Perm (Circuit a k)
  | .inl i => (swap false true).viaFintypeEmbedding (pairMap k i)
  | .inr i => (finRotate (k i + 3)).viaFintypeEmbedding (longMap a k i)

private theorem block_on (a : ℕ) (k : Fin b → ℕ) (x : Circuit a k) :
    block a k (tag a k x) x = circuitPerm a k x := by
  rcases x with ⟨i,t⟩ | ⟨i,t⟩
  · change ((swap false true).viaFintypeEmbedding (pairMap k i)) (pairMap k i t) = _
    rw [viaFintypeEmbedding_apply_image]
    cases t <;> rfl
  · change ((finRotate (k i+3)).viaFintypeEmbedding (longMap a k i)) (longMap a k i t) = _
    rw [viaFintypeEmbedding_apply_image, finRotate_apply]
    rfl

private theorem block_off (a : ℕ) (k : Fin b → ℕ) (i : Fin a ⊕ Fin b) (x : Circuit a k)
    (h : tag a k x ≠ i) : block a k i x = x := by
  cases i with
  | inl i =>
    apply viaFintypeEmbedding_apply_notMem_range (swap false true) (pairMap k i)
    rintro ⟨t,rfl⟩
    exact h rfl
  | inr i =>
    apply viaFintypeEmbedding_apply_notMem_range (finRotate (k i+3)) (longMap a k i)
    rintro ⟨t,rfl⟩
    exact h rfl

theorem circuitPerm_cycleType (a : ℕ) (k : Fin b → ℕ) :
    (circuitPerm a k).cycleType =
      (∑ _ : Fin a, ({2} : Multiset ℕ)) + ∑ i, ({k i+3} : Multiset ℕ) := by
  have htag (x : Circuit a k) : tag a k (circuitPerm a k x) = tag a k x := by
    rcases x with ⟨i,t⟩ | ⟨i,t⟩ <;> rfl
  rw [cycleType_blocks _ _ _ htag (block_on a k) (block_off a k), Fintype.sum_sum_type]
  congr 1
  · apply sum_congr rfl
    intro i _
    rw [block, viaFintypeEmbedding, cycleType_extendDomain]
    exact isSwap_iff_cycleType.mp (card_supportFinset_eq_two.mp (card_supportFinset_swap
        (by decide)))
  · apply sum_congr rfl
    intro i _
    rw [block, viaFintypeEmbedding, cycleType_extendDomain]
    exact cycleType_finRotate (n := k i + 1)

private theorem splitLengths (s : Multiset ℕ) (hs : ∀ j ∈ s, 2 ≤ j) :
    ∃ (a b : ℕ) (k : Fin b → ℕ),
      s = (∑ _ : Fin a, ({2} : Multiset ℕ)) + (∑ i, ({k i+3} : Multiset ℕ)) ∧
      s.card = a+b ∧ s.sum = 2*a + ∑ i, (k i+3) := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,Fin.elim0, by simp⟩
  | cons j s ih =>
    obtain ⟨a,b,k,h,hc,hm⟩ := ih (fun _ ht => hs _ (Multiset.mem_cons_of_mem ht))
    have hj := hs j (Multiset.mem_cons_self ..)
    by_cases he : j = 2
    · subst j
      refine ⟨a+1,b,k,?_,?_,?_⟩
      · rw [Fin.sum_univ_succ, add_assoc, ← h, Multiset.singleton_add]
      · rw [Multiset.card_cons, hc]; omega
      · rw [Multiset.sum_cons, hm]; omega
    · refine ⟨a,b+1,Fin.cons (α := fun _ => ℕ) (j-3) k,?_,?_,?_⟩
      · rw [Fin.sum_univ_succ, Fin.cons_zero, show j-3+3 = j by omega]
        simp only [Fin.cons_succ]
        rw [add_left_comm, ← h, Multiset.singleton_add]
      · rw [Multiset.card_cons, hc]; omega
      · rw [Multiset.sum_cons, hm, Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        omega

theorem exists_circuit {l : ℕ} (π : Perm (Fin l)) (hπ : ∀ i, π i ≠ i) :
    ∃ (a b : ℕ) (k : Fin b → ℕ), l = 2*a + (∑ i, (k i+3)) ∧
      π.cycleType.card = a+b ∧
      ∃ e : Fin l ≃ Circuit a k, ∀ i, e (π i) = circuitPerm a k (e i) := by
  obtain ⟨a,b,k,h,hc,hm⟩ := splitLengths π.cycleType (fun _ => two_le_of_mem_cycleType)
  have hs : π.supportFinset = univ := by
    ext i
    simp only [mem_supportFinset_iff, mem_univ, iff_true]
    exact hπ i
  rw [sum_cycleType, hs, card_univ, Fintype.card_fin] at hm
  refine ⟨a,b,k,hm,hc,?_⟩
  let e : Fin l ≃ Circuit a k := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma,
      Fintype.card_fin, Fintype.card_bool, hm, mul_comm 2]
    simp only [Fintype.card_fin])
  have hconj : IsConj (e.permCongr π) (circuitPerm a k) := by
    rw [isConj_iff_cycleType_eq, cycleType_permCongr, circuitPerm_cycleType]
    exact h
  obtain ⟨g,hg⟩ := isConj_iff.mp hconj
  refine ⟨e.trans g,fun i => ?_⟩
  rw [← hg, trans_apply, trans_apply, Perm.mul_apply,
    show g⁻¹ (g (e i)) = e i from g.symm_apply_apply _, Perm.mul_apply,
    permCongr_apply, symm_apply_apply]

theorem embedding_sum_equiv {n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix (Fin n) (Fin n) ℂ) (π : Perm α) (σ : Perm β)
    (e : α ≃ β) (he : ∀ i, e (π i) = σ (e i)) :
    (∑ f : α ↪ Fin n, ∏ i, A (f i) (f (π i))) =
      ∑ g : β ↪ Fin n, ∏ i, A (g i) (g (σ i)) := by
  classical
  refine Fintype.sum_equiv (e.embeddingCongr (Equiv.refl (Fin n))) _ _ fun f => ?_
  refine Fintype.prod_equiv e _ _ fun i => ?_
  change A (f i) (f (π i)) = A (f (e.symm (e i))) (f (e.symm (σ (e i))))
  rw [← he, symm_apply_apply, symm_apply_apply]

theorem signedHypothesis_of_circuits {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {H x M : ℝ} {R : ℕ → ℝ}
    (h : ∀ (a b : ℕ) (k : Fin b → ℕ), 2 ≤ 2 * a + (∑ i, (k i + 3)) →
      2 * a + (∑ i, (k i + 3)) ≤ n →
      ‖∑ f : Circuit a k ↪ Fin n, ∏ i, A (f i) (f (circuitPerm a k i))‖ ≤
      Real.exp H * R (a + b) * x ^ (a + b) * M ^ ((2 * a + ∑ i, (k i + 3)) - 2 * (a + b))) :
    SignedHypothesis A H x M R := by
  intro l hlo hhi π hπ
  obtain ⟨a,b,k,hl,hc,e,he⟩ := exists_circuit π hπ
  rw [embedding_sum_equiv A π (circuitPerm a k) e he, hc, hl]
  exact h a b k (hlo.trans_eq hl) (hl.symm.trans_le hhi)

end LiebAll.Cycles
