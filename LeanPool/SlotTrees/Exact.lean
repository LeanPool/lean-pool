/-
Copyright (c) 2026 Artem Ripatti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artem Ripatti
-/
module

public import LeanPool.SlotTrees.Fractional
public import LeanPool.SlotTrees.Place

/-!
# Exact transfer of deficiency (Section 3)

The lower bound is the score argument in Roles. Here we construct a
packing attaining it. Each unfinished role is represented by a finset
of *unused* labels. In particular YYZ is never used in this proof.
-/
@[expose] public section

namespace SlotTree
open Bins Finset ThreeLists
noncomputable section

namespace Fill
variable {k G : ℕ} {P : ThreeLists k}

open scoped Classical in
/-- The union of the three sets of unused labels, embedded in the item type. -/
def pile (A B C : Finset (Fin k)) : Finset (Items k 0) :=
  (A.disjSum (B.disjSum C)).disjSum ∅

open scoped Classical in
/-- The item representing a start label. -/
def X (i : Fin k) : Items k 0 := .inl (.inl i)
open scoped Classical in
/-- The item representing a duration label. -/
def Y (i : Fin k) : Items k 0 := .inl (.inr (.inl i))
open scoped Classical in
/-- The item representing a finish label. -/
def Z (i : Fin k) : Items k 0 := .inl (.inr (.inr i))

open scoped Classical in
private theorem two {A : Finset (Fin k)} (h : 2 ≤ A.card) :
    ∃ i j : Fin k, i ∈ A ∧ j ∈ A.erase i := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (A.erase i).card by rw [card_erase_of_mem hi]; omega)
  exact ⟨i, j, hi, hj⟩

open scoped Classical in
private theorem close {A B C : Finset (Fin k)} (h : Strong P G)
    (a c b : ℕ) (x : 2 * a ≤ A.card) (y : c ≤ B.card) (z : a + 2 * c ≤ C.card)
    (room : 2 * b + a + c ≥ A.card + B.card + C.card) :
    Place (144 * G) (weights P G 0) (pile A B C) b := by
  induction a generalizing A C b with
  | succ a ih =>
    obtain ⟨i, j, hi, hj⟩ := two (show 2 ≤ A.card by omega)
    obtain ⟨l, hl⟩ := card_pos.mp (show 0 < C.card by omega)
    have ca : ((A.erase i).erase j).card = A.card - 2 := by
      rw [card_erase_of_mem hj, card_erase_of_mem hi]; omega
    have cc := card_erase_of_mem hl
    have rest := ih (A := (A.erase i).erase j) (C := C.erase l) (b := b - 1)
      (by omega) (by omega) (by omega)
    have ok : weights P G 0 (X i) + weights P G 0 (X j) + weights P G 0 (Z l) ≤ 144 * G := by
      have := h.2 i
      have := h.2 j
      have := h.2 l
      simp only [X, Z, weights, Sum.elim_inl, Sum.elim_inr]
      omega
    have eq : insert (X i) (insert (X j) (insert (Z l)
        (pile ((A.erase i).erase j) B (C.erase l)))) = pile A B C := by
      have := (mem_erase.mp hj).2
      ext u
      rcases u with ((u|u|u)|u) <;> simp [pile, X, Z] <;> grind
    have done := rest.triple _ _ _ ok
    rw [eq] at done
    exact done.more (by omega)
  | zero =>
    induction c generalizing B C b with
    | zero =>
      apply pairs (size_range h)
      simp only [pile, card_disjSum, card_empty]
      omega
    | succ c ih =>
      obtain ⟨i, j, hi, hj⟩ := two (show 2 ≤ C.card by omega)
      obtain ⟨l, hl⟩ := card_pos.mp (show 0 < B.card by omega)
      have cc : ((C.erase i).erase j).card = C.card - 2 := by
        rw [card_erase_of_mem hj, card_erase_of_mem hi]; omega
      have cb := card_erase_of_mem hl
      have rest := ih (B := B.erase l) (C := (C.erase i).erase j) (b := b - 1)
        (by omega) (by omega) (by omega)
      have ok : weights P G 0 (Z i) + weights P G 0 (Z j) + weights P G 0 (Y l) ≤ 144 * G := by
        have := h.2 l
        simp only [Y, Z, weights, Sum.elim_inl, Sum.elim_inr]
        omega
      have eq : insert (Z i) (insert (Z j) (insert (Y l)
          (pile A (B.erase l) ((C.erase i).erase j)))) = pile A B C := by
        have := (mem_erase.mp hj).2
        ext u
        rcases u with ((u|u|u)|u) <;> simp [pile, Y, Z] <;> grind
      have done := rest.triple _ _ _ ok
      rw [eq] at done
      exact done.more (by omega)

open scoped Classical in
private theorem fill {d q : ℕ} (h : Strong P G) (M : P.Matching d)
    (s : Finset (Fin d)) (A B C : Finset (Fin k))
    (ha : A.card = s.card + q) (hb : B.card = s.card + q) (hc : C.card = s.card + q)
    (live : ∀ i ∈ s, M.x i ∈ A ∧ M.y i ∈ B ∧ M.z i ∈ C) :
    Place (144 * G) (weights P G 0) (pile A B C) (s.card + q + (q + 7) / 8) := by
  induction s using Finset.induction_on generalizing A B C with
  | empty =>
    simp only [card_empty, Nat.zero_add] at *
    exact close h (q / 2) ((q - q / 2) / 2) _ (by omega) (by omega) (by omega) (by omega)
  | @insert i s hi ih =>
    obtain ⟨hx, hy, hz⟩ := live i (mem_insert_self _ _)
    rw [card_insert_of_notMem hi] at ha hb hc ⊢
    have left := ih (A.erase (M.x i)) (B.erase (M.y i)) (C.erase (M.z i))
      (by rw [card_erase_of_mem hx]; omega)
      (by rw [card_erase_of_mem hy]; omega)
      (by rw [card_erase_of_mem hz]; omega) (by
        intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        obtain ⟨a, b, c⟩ := live j (mem_insert_of_mem hj)
        exact ⟨mem_erase.mpr ⟨M.x.injective.ne hji, a⟩,
          mem_erase.mpr ⟨M.y.injective.ne hji, b⟩, mem_erase.mpr ⟨M.z.injective.ne hji, c⟩⟩)
    have ok : weights P G 0 (X (M.x i)) + weights P G 0 (Y (M.y i)) +
        weights P G 0 (Z (M.z i)) ≤ 144 * G :=
      (one_each h _ _ _).mpr (M.fits i)
    have eq : insert (X (M.x i)) (insert (Y (M.y i)) (insert (Z (M.z i))
        (pile (A.erase (M.x i)) (B.erase (M.y i)) (C.erase (M.z i))))) = pile A B C := by
      ext u
      rcases u with ((u|u|u)|u) <;> simp [pile, X, Y, Z] <;> grind
    have done := left.triple _ _ _ ok
    rw [eq] at done
    exact done.more (by omega)

open scoped Classical in
theorem upper {q : ℕ} (h : Strong P G) (hq : q ≤ k)
    (M : P.Matching (k - q)) :
    Packs (144 * G) (weights P G 0) (k + (q + 7) / 8) := by
  have eq : (univ : Finset (Fin k)).card = (univ : Finset (Fin (k - q))).card + q :=
    by simp [Nat.sub_add_cancel hq]
  have yes := fill h M univ univ univ univ eq eq eq (by simp)
  have all : pile (k := k) univ univ univ = univ := by
    ext x
    rcases x with ((x|x|x)|x)
    all_goals first | (simp [pile]; done) | exact Fin.elim0 x
  rw [all, ← eq, card_univ, Fintype.card_fin] at yes
  exact yes.total

end Fill

open scoped Classical in
/-- Theorem 5 for arbitrary nonnegative integer lists with a t-fold plan. -/
theorem exact_transfer {t k q G : ℕ} {P : ThreeLists k} (h : Strong P G)
    (ht : 0 < t) (plan : P.Plan t) (deficit : P.deficit q)
    (attained : Nonempty (P.Matching (k - q))) :
    IsLeast {d | Packs (144 * G) (weights P G 0) d} (k + (q + 7) / 8) ∧
    ∀ M : Model, IsLeast (Costs M (144 * G) (weights P G 0)) (k : ℝ) := by
  obtain ⟨A⟩ := attained
  have hq := deficit _ A
  refine ⟨⟨Fill.upper h (by omega) A, ?_⟩, ?_⟩
  · intro d hd
    have := integral_lower (r := 0) h deficit (b := d) hd
    omega
  · intro M
    have := (fractional_core h ht plan).optimal (size_range h) M
    have eq : Fintype.card (Items k 0) = 3 * k := by simp [Items]; omega
    rw [eq] at this
    convert this using 1
    push_cast
    ring

end
end SlotTree
