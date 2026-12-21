/-
Copyright (c) 2026 Haozun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haozun Huang
-/
module

public import LeanPool.FonDerFlaass.MultipleOfThree.FerrersInternal

/-! # Ferrers Budget -/

@[expose] public section

open Finset
open scoped BigOperators
noncomputable section

namespace Fdf
variable {V : Type}

open scoped Classical in
theorem ferrers_min_split (k a b : ℤ) (_hk : 0 ≤ k) (_ha : 0 ≤ a) (hb : 0 ≤ b) :
    min k (a + b) ≤ min k a + b := by omega

open scoped Classical in
theorem ferrers_pivot_budget (x k d c : ℤ) (hx : 0 ≤ x) (_hk : 0 ≤ k)
    (_hd : 0 ≤ d) (hc : 0 ≤ c) :
    x * min k d ≤ min x c * d + k * max 0 (x - c) := by
  by_cases h : x ≤ c
  · rw [min_eq_left h, max_eq_left (by omega : x - c ≤ 0), mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hx
  · rw [min_eq_right (by omega : c ≤ x), max_eq_right (by omega : 0 ≤ x - c)]
    have h1 := mul_le_mul_of_nonneg_left (min_le_right k d) hc
    have h2 := mul_le_mul_of_nonneg_right (min_le_left k d) (by omega : 0 ≤ x - c)
    calc
      x * min k d = c * min k d + min k d * (x - c) := by ring
      _ ≤ c * d + k * (x - c) := add_le_add h1 h2

open scoped Classical in
theorem ferrers_early_budget (u c : ℕ) (nonadj backward : ℕ)
    (h : nonadj + backward ≤ u) (hnonadj : nonadj ≤ c) :
    (nonadj : ℤ) + min (backward : ℤ) (max 0 ((c : ℤ) - u)) ≤ c := by omega

open scoped Classical in
theorem ferrers_slack_budget (r u : ℕ) (x : ℤ) :
    (max 0 ((r : ℤ) - 1 - u))* max 0 (x - ((r : ℤ) - 1)) ≤
      ∑ j ∈ Ico (u + 1) r, fdef x (j : ℤ) := by
  calc
    _ = ∑ _j ∈ Ico (u + 1) r, max 0 (x - ((r : ℤ) - 1)) := by
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
      congr 1
      omega
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      have h := (mem_Ico.mp hj).2
      unfold fdef
      exact max_le_max le_rfl (by omega)


open scoped Classical in
/-- The out-neighbours of `a` that belong to `B`. -/
def fTrueOut (G : V → V → Prop) (B : Finset V) (a : V) : Finset V :=
  B.filter (G a)

open scoped Classical in
/-- The vertices of `A` not adjacent to `u`. -/
def fNonAdj (G : V → V → Prop) (A : Finset V) (u : V) : Finset V :=
  A.filter fun v => ¬adj G u v

open scoped Classical in
theorem ferrers_pivot_real (G : V → V → Prop) (A B : Finset V)
    (idx : V → ℕ) (u : V) (hu : u ∈ A) (k : ℤ) (hk : 0 ≤ k)
    (ho : oriented G) (hc : clean G) (hd : Disjoint A B)
    (hB : ∀ b ∈ B, ∀ c ∈ B, ¬adj G b c)
    (hsort : ∀ v ∈ A, idx u < idx v → deg G B u + fMiss G B u ≤
      deg G B v + fMiss G B v) :
    (∑ b ∈ fTrueOut G B u, min k (deg G (fAhead A idx u) b)) ≤
      (deg G B u) * min k (fLate G A idx u) +
      ∑ v ∈ fNonAdj G (fAhead A idx u) u, fMiss G B v := by
  let T := fAhead A idx u
  let L := T.filter (adj G u)
  let R := fNonAdj G T u
  let U := fTrueOut G B u
  have hLR : L ∪ R = T := by
    ext v
    simp only [L, R, fNonAdj, mem_union, mem_filter]
    tauto
  have hdis : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro v hv hvr
    exact (mem_filter.mp hvr).2 (mem_filter.mp hv).2
  have hL : (L.card : ℤ) = fLate G A idx u := ferrers_card_filter (p := adj G u) T
  have hU : (U.card : ℤ) = deg G B u := ferrers_card_filter (p := G u) B
  change (∑ b ∈ U, min k (deg G T b)) ≤ _
  have hpt (b : V) : min k (deg G T b) ≤ min k (L.card : ℤ) + deg G R b := by
    rw [←hLR, ferrers_degree_union G L R hdis]
    have hh : deg G L b ≤ (L.card : ℤ) := by
      unfold deg
      calc
        _ ≤ ∑ _v ∈ L, (1 : ℤ) := sum_le_sum fun _ _ => bit_le_one _
        _ = _ := by simp
    exact le_trans (min_le_min le_rfl (add_le_add hh le_rfl))
      (ferrers_min_split k _ _ hk (by omega) (deg_nonneg _ _ _))
  calc
    _ ≤ ∑ b ∈ U, (min k (L.card : ℤ) + deg G R b) := sum_le_sum fun b _ => hpt b
    _ = (deg G B u) * min k (fLate G A idx u) + ∑ b ∈ U, deg G R b := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, hL, hU]
    _ ≤ _ := by
      apply add_le_add le_rfl
      simp only [deg]
      rw [sum_comm]
      apply sum_le_sum
      intro v hv
      have hvt := mem_filter.mp hv
      have hva := mem_filter.mp hvt.1
      have hvB : v ∉ B := fun h => disjoint_left.mp hd hva.1 h
      have huB : u ∉ B := fun h => disjoint_left.mp hd hu h
      have heq : (∑ x ∈ U, bit (G x v)) = (fInv G B u v).card := by
        rw [show ((fInv G B u v).card: ℤ) = ∑ b ∈ B, bit (G u b ∧ G b v) from
          ferrers_card_filter (p := fun b => G u b ∧ G b v) B]
        unfold U fTrueOut
        rw [sum_filter]
        apply sum_congr rfl
        intro b _
        by_cases h : G u b <;> simp [h, bit]
      rw [heq]
      exact ferrers_inv_le_gap G ho B u v huB hvB hB hvt.2 hc (hsort v hva.1 hva.2)


open scoped Classical in
theorem ferrers_pivot_full (G : V → V → Prop) (A B : Finset V)
    (idx : V → ℕ) (u : V) (hu : u ∈ A) (k c : ℤ) (hk : 0 ≤ k) (hcc : 0 ≤ c)
    (ho : oriented G) (hc : clean G) (hd : Disjoint A B)
    (hB : ∀ b ∈ B, ∀ d ∈ B, ¬adj G b d)
    (hsort : ∀ v ∈ A, idx u < idx v → deg G B u + fMiss G B u ≤
      deg G B v + fMiss G B v) :
    (∑ b ∈ fFill G B u, min k (deg G (fAhead A idx u) b)) ≤
      k * fMiss G B u + k * max 0 (deg G B u - c) +
      min (deg G B u) c * fLate G A idx u +
      ∑ v ∈ fNonAdj G (fAhead A idx u) u, fMiss G B v := by
  have hh : fTrueOut G B u ∪ fGap G B u = fFill G B u := by
    ext b
    simp only [fTrueOut, fGap, fFill, mem_union, mem_filter]
    tauto
  have hd' : Disjoint (fTrueOut G B u) (fGap G B u) := by
    refine disjoint_left.mpr ?_
    intro b hb hg
    exact (mem_filter.mp hg).2 (Or.inl (mem_filter.mp hb).2)
  rw [←hh, sum_union hd']
  have h₁ := ferrers_pivot_real G A B idx u hu k hk ho hc hd hB hsort
  have h₂ : (∑ b ∈ fGap G B u, min k (deg G (fAhead A idx u) b)) ≤ k * fMiss G B u := by
    calc
      _ ≤ ∑ _b ∈ fGap G B u, k := sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by rw [sum_const, nsmul_eq_mul, ferrers_gap_card, mul_comm]
  have hd0 : 0 ≤ fLate G A idx u := deg_nonneg _ _ _
  have hx0 : 0 ≤ deg G B u := deg_nonneg _ _ _
  have h₃ := ferrers_pivot_budget _ _ _ _ hx0 hk hd0 hcc
  linarith only [h₁, h₂, h₃]

end Fdf
