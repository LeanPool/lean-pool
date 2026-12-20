/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.AllOrders.MovingRound

/-!
# The first nonpositive boundary graph

Apply the affine crossing lemma to all pairs of disjoint subsets of the
original set of labels. Rounding to entire fibres ensures the conclusion
also holds for every pair of subsets of the intermediate graph.
-/

@[expose] public section

open Finset Fdf
open scoped BigOperators
noncomputable section
namespace FonDerFlaassV2

variable {V : Type} {G : V → V → Prop} {x y : V} {S A B : Finset V} {k d : ℕ} {t : ℤ}

open scoped Classical in
theorem copiedSet_in (hy : y ∈ S) (hA : A ⊆ S) (hxA : x ∈ A) :
    copiedSet S x y A = insert y A := by
  ext u
  rw [copiedSet, mem_filter]
  by_cases h : u = y
  · simp [coordCopy, h, hy, hxA]
  · simp [coordCopy, h, and_iff_right_of_imp (fun hu => hA hu)]

open scoped Classical in
theorem copiedSet_out (hA : A ⊆ S) (hxA : x ∉ A) :
    copiedSet S x y A = A.erase y := by
  ext u
  rw [copiedSet, mem_filter]
  by_cases h : u = y
  · simp [coordCopy, h, hxA]
  · simp [coordCopy, h, and_iff_right_of_imp (fun hu => hA hu)]

open scoped Classical in
private theorem copied_unit_step (hy : y ∈ S) (hA : A ⊆ S) (x : V) (t : ℤ) :
    ((copiedSet S x y A).card : ℤ) - t ≤ (A.card : ℤ) - t + 1 ∧
    (A.card : ℤ) - t ≤ ((copiedSet S x y A).card : ℤ) - t + 1 := by
  by_cases hx : x ∈ A
  · rw [copiedSet_in hy hA hx]
    by_cases h : y ∈ A
    · rw [insert_eq_of_mem h]
      omega
    · rw [card_insert_of_notMem h]
      omega
  · rw [copiedSet_out hA hx]
    by_cases h : y ∈ A
    · rw [card_erase_of_mem h]
      omega
    · rw [erase_eq_of_notMem h]
      omega

open scoped Classical in
theorem no_core_score (h0 : ¬hasCore G S t) (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (hta : t ≤ (A.card : ℤ)) (htb : t ≤ (B.card : ℤ)) : score G A B t ≤ 0 := by
  by_contra! hp
  have h := (err_nonneg G A B).trans_lt (sub_pos.mp hp)
  apply h0
  refine ⟨A, B, ha, hb, hd, ?_, ?_, hp⟩
  · by_contra! hle
    rw [show (A.card : ℤ) - t = 0 by omega, zero_mul] at h
    omega
  · by_contra! hle
    rw [show (B.card : ℤ) - t = 0 by omega, mul_zero] at h
    omega

open scoped Classical in
theorem moving_excess (S A : Finset V) (ha : A ⊆ S) (x y : V) (hk : k ≤ d) (t : ℤ) :
    ((movingSet S x y k d A).card : ℤ) - t * d =
      segment k d ((A.card : ℤ) - t) (((copiedSet S x y A).card : ℤ) - t) := by
  rw [moving_card S A ha x y hk]
  unfold segment
  ring

open scoped Classical in
/-- Data at the first rational crossing where a copied bipartite core has positive score. -/
structure FirstCopy (G : V → V → Prop) (S : Finset V) (x y : V) (t : ℤ)
    (A B : Finset V) (k d : ℕ) : Prop where
  subA : A ⊆ S
  subB : B ⊆ S
  disj : Disjoint A B
  startA : t ≤ (A.card : ℤ)
  startB : t ≤ (B.card : ℤ)
  endA : t < ((copiedSet S x y A).card : ℤ)
  endB : t < ((copiedSet S x y B).card : ℤ)
  endPos : 0 < score (coordRemap G (coordCopy x y)) (copiedSet S x y A) (copiedSet S x y B) t
  numerator : (k : ℤ) = -score G A B t
  denominator : (d : ℤ) = score (coordRemap G (coordCopy x y)) (copiedSet S x y A)
    (copiedSet S x y B) t - score G A B t
  before : k < d
  zero : score (movingGraph G x y k) (movingSet S x y k d A) (movingSet S x y k d B) (t * d) = 0
  noPos : ¬hasCore (movingGraph G x y k) (S ×ˢ range d) (t * d)

open scoped Classical in
theorem FirstCopy.swap (h : FirstCopy G S x y t A B k d) :
    FirstCopy G S x y t B A k d := by
  refine ⟨h.subB, h.subA, h.disj.symm, h.startB, h.startA, h.endB, h.endA,
    ?_, ?_, ?_, h.before, ?_, h.noPos⟩
  · rw [score_swap]
    exact h.endPos
  · rw [score_swap]
    exact h.numerator
  · rw [score_swap, score_swap G]
    exact h.denominator
  · rw [score_swap]
    exact h.zero

open scoped Classical in
theorem obtain_firstCopy (ho : oriented G) (S : Finset V) (t : ℤ)
    (hx : x ∈ S) (hy : y ∈ S) (hna : ¬adj G x y) (h0 : ¬hasCore G S t)
    (h1 : hasCore (coordRemap G (coordCopy x y)) S t) :
    ∃ A B : Finset V, ∃ k d : ℕ, FirstCopy G S x y t A B k d := by
  let Q := (S.powerset ×ˢ S.powerset).filter (fun i => Disjoint i.1 i.2)
  have mem (A B : Finset V) : (A, B) ∈ Q ↔ A ⊆ S ∧ B ⊆ S ∧ Disjoint A B := by
    simp [Q, and_assoc]
  let a (i : Finset V × Finset V) := (i.1.card : ℤ) - t
  let b (i : Finset V × Finset V) := (i.2.card : ℤ) - t
  let p (i : Finset V × Finset V) := score G i.1 i.2 t
  let a' (i : Finset V × Finset V) := ((copiedSet S x y i.1).card : ℤ) - t
  let b' (i : Finset V × Finset V) := ((copiedSet S x y i.2).card : ℤ) - t
  let p' (i : Finset V × Finset V) :=
    score (coordRemap G (coordCopy x y)) (copiedSet S x y i.1) (copiedSet S x y i.2) t
  have hstep (i : Finset V × Finset V) (hi : i ∈ Q) :
      a' i ≤ a i + 1 ∧ a i ≤ a' i + 1 ∧ b' i ≤ b i + 1 ∧ b i ≤ b' i + 1 := by
    obtain ⟨ha, hb, _⟩ := (mem _ _).mp hi
    have h := copied_unit_step hy ha x t
    exact ⟨h.1, h.2, copied_unit_step hy hb x t⟩
  have hcap (i : Finset V × Finset V) (_ : i ∈ Q) : p' i ≤ a' i * b' i :=
    sub_le_self _ (err_nonneg _ _ _)
  have hstart (i : Finset V × Finset V) (hi : i ∈ Q) : 0 ≤ a i → 0 ≤ b i → p i ≤ 0 := by
    obtain ⟨ha, hb, hd⟩ := (mem _ _).mp hi
    exact fun h k => no_core_score h0 ha hb hd (sub_nonneg.mp h) (sub_nonneg.mp k)
  have hend : ∃ i ∈ Q, 0 < a' i ∧ 0 < b' i ∧ 0 < p' i := by
    obtain ⟨A, B, ha, hb, hd, hA, hB, hp⟩ := copied_core ho hx t h1
    exact ⟨(A, B), (mem _ _).mpr ⟨ha, hb, hd⟩, sub_pos.mpr hA, sub_pos.mpr hB, hp⟩
  obtain ⟨⟨A, B⟩, hi, k, d, hk, hd, hkd, ha, hb, hA, hB, hp, hz, hall⟩ :=
    first_boundary Q a b p a' b' p' hstep hcap hstart hend
  obtain ⟨hSA, hSB, hAB⟩ := (mem _ _).mp hi
  refine ⟨A, B, k, d, hSA, hSB, hAB, sub_nonneg.mp ha, sub_nonneg.mp hb,
    sub_pos.mp hA, sub_pos.mp hB, hp, hk, hd, hkd, ?_, ?_⟩
  · rw [moving_score ho S A B hSA hSB hna hkd.le, show segment k d (score G A B t)
      (score (coordRemap G (coordCopy x y)) (copiedSet S x y A) (copiedSet S x y B) t) = 0 from hz,
      mul_zero]
  intro hcore
  obtain ⟨U, W, hU, hW, hUW, hU', hW', hscore⟩ := moving_core ho hx t hcore
  have hU0 := sub_pos.mpr hU'
  have hW0 := sub_pos.mpr hW'
  rw [moving_excess S U hU _ _ hkd.le] at hU0
  rw [moving_excess S W hW _ _ hkd.le] at hW0
  have hneg := hall (U, W) ((mem _ _).mpr ⟨hU, hW, hUW⟩) hU0 hW0
  rw [moving_score ho S U W hU hW hna hkd.le] at hscore
  exact (not_le_of_gt hscore) (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg d) hneg)

end FonDerFlaassV2
