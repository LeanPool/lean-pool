/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.TicketResidueWindows

/-! # Ticket Low High Probability -/

@[expose] public section

namespace U1.Chi
open Finset
noncomputable section

/-- The exceptional tangential choices whose Euclidean residues belong to A. -/
def allowedResidueIndices (o : ℤ) (L d : ℕ) (A : Finset ℤ) : Finset ℕ :=
  (range L).filter fun k => (o + (k : ℤ)) % (d : ℤ) ∈ A

theorem allowedResidueIndices_card_le (o : ℤ) (L d : ℕ) (A : Finset ℤ) (hd : 0 < d)
    (hL : d ≤ L) (hA : ∀ b ∈ A, 0 ≤ b ∧ b < (d : ℤ)) :
    ((allowedResidueIndices o L d A).card : ℝ) ≤ (A.card : ℝ) * (2 * (L : ℝ) / (d : ℝ)) := by
  classical
  have h :=
    sum_card_fiberwise_eq_card_filter (range L) A (fun k : ℕ => (o + (k : ℤ)) % (d : ℤ))
  change
    (∑ b ∈ A, (intervalResidueFiber o L d b).card) = (allowedResidueIndices o L d A).card at h
  rw [← h, Nat.cast_sum]
  calc
    _ ≤ ∑ _b ∈ A, (2 * (L : ℝ) / (d : ℝ)) :=
      sum_le_sum fun b hb => (intervalResidueFiber_bounds o b L d hd hL (hA b hb)).2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Generic two-coordinate low-lift bound: independent uniform tangential choices
hit two specified residue sets of size at most b with probability at most (2b/d)². -/
theorem low_pair_ticket_probability_bound (o₁ o₂ : ℤ) (L d b : ℕ) (A B : Finset ℤ)
    (hd : 0 < d) (hL : d ≤ L) (hA : ∀ a ∈ A, 0 ≤ a ∧ a < (d : ℤ))
    (hB : ∀ a ∈ B, 0 ≤ a ∧ a < (d : ℤ)) (hbA : A.card ≤ b) (hbB : B.card ≤ b) :
    (((allowedResidueIndices o₁ L d A ×ˢ allowedResidueIndices o₂ L d B).card : ℝ) /
        (L : ℝ) ^ 2) ≤
      (2 * (b : ℝ) / (d : ℝ)) ^ 2 :=
  by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (hd.trans_le hL)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hC : 0 ≤ 2 * (L : ℝ) / (d : ℝ) := by positivity
  have hA' :=
    (allowedResidueIndices_card_le o₁ L d A hd hL hA).trans
      (mul_le_mul_of_nonneg_right (show (A.card : ℝ) ≤ (b : ℝ) by exact_mod_cast hbA) hC)
  have hB' :=
    (allowedResidueIndices_card_le o₂ L d B hd hL hB).trans
      (mul_le_mul_of_nonneg_right (show (B.card : ℝ) ≤ (b : ℝ) by exact_mod_cast hbB) hC)
  rw [card_product, Nat.cast_mul]
  refine
    (div_le_div_of_nonneg_right (mul_le_mul hA' hB' (by positivity) (by positivity))
          (sq_nonneg _)).trans_eq
      ?_
  field_simp

/-- Generic high-lift bound: after two tangential residues are revealed, at most
one uniform assignment matches a specified scalar, hence probability ≤ (2d/L)². -/
theorem high_pair_ticket_atom_bound (o₁ o₂ b₁ b₂ : ℤ) (L d : ℕ) (hd : 0 < d) (hL : d ≤ L)
    (hb₁ : 0 ≤ b₁ ∧ b₁ < (d : ℤ)) (hb₂ : 0 ≤ b₂ ∧ b₂ < (d : ℤ)) :
    (1 : ℝ) /
        (((intervalResidueFiber o₁ L d b₁ ×ˢ intervalResidueFiber o₂ L d b₂).card : ℝ)) ≤
      (2 * (d : ℝ) / (L : ℝ)) ^ 2 :=
  by
  have hL' : 0 < (L : ℝ) := by exact_mod_cast (hd.trans_le hL)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hbase : 0 < (L : ℝ) / (2 * (d : ℝ)) := by positivity
  have h₁ := (intervalResidueFiber_bounds o₁ b₁ L d hd hL hb₁).1
  have h₂ := (intervalResidueFiber_bounds o₂ b₂ L d hd hL hb₂).1
  have hprod :
    ((L : ℝ) / (2 * (d : ℝ))) ^ 2 ≤
      (((intervalResidueFiber o₁ L d b₁ ×ˢ intervalResidueFiber o₂ L d b₂).card : ℝ)) :=
    by
    rw [card_product, Nat.cast_mul, pow_two]
    exact mul_le_mul h₁ h₂ hbase.le ((hbase.trans_le h₁).le)
  refine (one_div_le_one_div_of_le (sq_pos_of_pos hbase) hprod).trans_eq ?_
  field_simp

end
end U1.Chi
