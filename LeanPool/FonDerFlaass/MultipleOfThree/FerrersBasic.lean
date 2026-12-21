/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.Basic

/-! # Ferrers Basic -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
/-- The nonnegative shortfall of out-degree `h` from threshold `j`. -/
def fdef (j h : ℤ) : ℤ := max 0 (j - h)

open scoped Classical in
/-- The total out-degree shortfall at threshold `j` over the induced graph on `S`. -/
def fT (G : V → V → Prop) (S : Finset V) (j : ℤ) : ℤ :=
  ∑ x ∈ S, fdef j (deg G S x)

open scoped Classical in
/-- The number of vertices in `B` not adjacent to `a`. -/
def fMiss (G : V → V → Prop) (B : Finset V) (a : V) : ℤ :=
  ∑ b ∈ B, bit (¬ adj G a b)

open scoped Classical in
/-- Count incoming arcs to `b` and nonadjacent vertices among the vertices of `X`. -/
def fIn (G : V → V → Prop) (X : Finset V) (b : V) : ℤ :=
  ∑ a ∈ X, (bit (G a b) + bit (¬ adj G a b))

open scoped Classical in
/-- Count the first `k` increments of a starting degree that remain below the threshold. -/
def fInternalLoss (j x : ℤ) (k : ℕ) : ℤ :=
  ∑ l ∈ range k, bit (x + (l : ℤ) < j)

open scoped Classical in
theorem ferrers_def_step (j h : ℤ) :
    fdef j h - fdef j (h + 1) = bit (h < j) := by
  unfold fdef bit
  by_cases q : h < j
  · rw [ite_eq_left q, max_eq_right (by omega : 0 ≤ j - h), max_eq_right (by omega : 0 ≤ j - (h
    + 1))]
    ring
  · rw [ite_eq_right q, max_eq_left (by omega : j - h ≤ 0), max_eq_left (by omega : j - (h + 1)
    ≤ 0)]
    ring

open scoped Classical in
theorem ferrers_def_loss (j h : ℤ) (k : ℕ) :
    fdef j (h + k) = fdef j h - fInternalLoss j h k := by
  induction k with
  | zero => simp [fInternalLoss]
  | succ k ih =>
    unfold fInternalLoss at ih ⊢
    rw [Nat.cast_succ, sum_range_succ, ←add_assoc]
    have hh := ferrers_def_step j (h + k)
    linarith

open scoped Classical in
theorem ferrers_cost_step (j h : ℤ) :
    cost (j + 1) h - cost j h = 2 * fdef j h := by
  unfold cost fdef
  by_cases hn : h ≤ j - 1
  · rw [max_eq_right (by omega : 0 ≤ j + 1 - h), max_eq_right (by omega : 0 ≤ j + 1 - 1 - h),
      max_eq_right (by omega : 0 ≤ j - h), max_eq_right (by omega : 0 ≤ j - 1 - h)]
    ring
  · have hm : j ≤ h := by omega
    rw [max_eq_left (by omega : j + 1 - 1 - h ≤ 0), max_eq_left (by omega : j - h ≤ 0)]
    simp

open scoped Classical in
theorem ferrers_cost_sum (h : ℤ) (r : ℕ) (hh : 0 ≤ h) :
    cost r h = 2 * (∑ j ∈ range r, fdef j h) := by
  induction r with
  | zero =>
    simp only [Nat.cast_zero, sum_range_zero, mul_zero, cost]
    rw [max_eq_left (by omega : 0 - h ≤ 0)]
    ring
  | succ r ih =>
    rw [Nat.cast_succ, sum_range_succ]
    have h := ferrers_cost_step (r : ℤ) h
    linarith

open scoped Classical in
theorem ferrers_qsum_integral (G : V → V → Prop) (S : Finset V) (r : ℕ) :
    qsum G S r = 2 * ∑ j ∈ range r, fT G S j := by
  unfold qsum fT
  have hs (v : V) := ferrers_cost_sum (deg G S v) r (deg_nonneg _ _ _)
  simp only [hs, ←mul_sum]
  congr 1
  exact sum_comm

open scoped Classical in
theorem ferrers_degree_union (G : V → V → Prop) (A B : Finset V)
    (hd : Disjoint A B) (x : V) :
    deg G (A ∪ B) x = deg G A x + deg G B x := by
  unfold deg
  exact sum_union hd

open scoped Classical in
theorem ferrers_iterated_sum (G : V → V → Prop) (X B : Finset V) :
    (∑ b ∈ B, fIn G X b) = ∑ a ∈ X, (deg G B a + fMiss G B a) := by
  unfold fIn deg fMiss
  simp only [sum_add_distrib]
  congr 1 <;> exact sum_comm

open scoped Classical in
theorem ferrers_col_degree (G : V → V → Prop) (ho : oriented G)
    (A X : Finset V) (hX : X ⊆ A) (b : V) :
    deg G A b = (X.card : ℤ) - fIn G X b + deg G (A\X) b := by
  have hsum : ∑ a ∈ X, (bit (G b a) + (bit (G a b) + bit (¬ adj G a b))) =
      (X.card : ℤ) := by
    calc
      _ = ∑ _a ∈ X, (1 : ℤ) := by
        apply sum_congr rfl
        intro a _
        by_cases ha : G a b
        · simp [bit, adj, ha, ho.2 _ _ ha]
        · by_cases hb : G b a <;> simp [bit, adj, ha, hb]
      _ = _ := by simp
  simp only [sum_add_distrib] at hsum
  have hd := sum_sdiff hX (f:=fun a => bit (G b a))
  unfold deg fIn
  simp only [sum_add_distrib]
  linarith

open scoped Classical in
theorem ferrers_cut (G : V → V → Prop) (ho : oriented G)
    (A B X : Finset V) (hX : X ⊆ A) (hAB : Disjoint A B) (j : ℤ)
    (hj : j = (X.card : ℤ)) (hB : ∀ b ∈ B, deg G B b = 0) :
    fT G (A ∪ B) j ≥
      j ^ 2 - (∑ b ∈ B, min (fIn G X b) (deg G (A\X) b)) +
      (∑ a ∈ X, fMiss G B a) + (∑ a ∈ X, fdef (deg G B a) j) -
      (∑ a ∈ X, fInternalLoss j (deg G B a) (deg G A a).toNat) := by
  have hxB : Disjoint X B := hAB.mono_left hX
  have hset : X ∪ B ⊆ A ∪ B := union_subset_union hX Subset.rfl
  have hsub : (∑ v ∈ X ∪ B, fdef j (deg G (A ∪ B) v)) ≤ fT G (A ∪ B) j :=
    sum_le_sum_of_subset_of_nonneg hset (fun _ _ _ => le_max_left _ _)
  rw [sum_union hxB] at hsub
  have ha : (∑ a ∈ X, fdef j (deg G (A ∪ B) a)) =
      (∑ a ∈ X, fdef j (deg G B a)) -
      ∑ a ∈ X, fInternalLoss j (deg G B a) (deg G A a).toNat := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [ferrers_degree_union G A B hAB a, add_comm]
    have hh := ferrers_def_loss j (deg G B a) (deg G A a).toNat
    rw [Int.toNat_of_nonneg (deg_nonneg _ _ _)] at hh
    exact hh
  have hb : (∑ b ∈ B, fdef j (deg G (A ∪ B) b)) =
      (∑ b ∈ B, fIn G X b) - (∑ b ∈ B, min (fIn G X b) (deg G (A\X) b)) := by
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro b hb
    rw [ferrers_degree_union G A B hAB b, hB b hb, add_zero,
      ferrers_col_degree G ho A X hX b, ←hj]
    unfold fdef
    by_cases h : fIn G X b ≤ deg G (A\X) b
    · rw [min_eq_left h, max_eq_left (by omega)]
      ring
    · rw [min_eq_right (by omega), max_eq_right (by omega)]
      ring
  have hmax (u : ℤ) : fdef j u = j - u + fdef u j := by
    unfold fdef
    by_cases h : j ≤ u
    · rw [max_eq_left (by omega : j - u ≤ 0), max_eq_right (by omega : 0 ≤ u - j)]
      ring
    · rw [max_eq_right (by omega : 0 ≤ j - u), max_eq_left (by omega : u - j ≤ 0)]
      ring
  have hrow : (∑ a ∈ X, fdef j (deg G B a)) =
      j ^ 2 - (∑ a ∈ X, deg G B a) + (∑ a ∈ X, fdef (deg G B a) j) := by
    simp_rw [hmax]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ←hj, pow_two]
  rw [ha, hb, hrow, ferrers_iterated_sum] at hsub
  rw [sum_add_distrib] at hsub
  linarith only [hsub]

end Fdf
