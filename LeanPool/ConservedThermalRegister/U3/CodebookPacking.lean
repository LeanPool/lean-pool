/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.U3.ReportCoordinates

/-! # U3 Codebook Packing -/

@[expose] public section
namespace U3
open Finset
noncomputable section
variable {d : ℕ} {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]

omit [Nonempty M] in
/-- An off-diagonal displacement of a uniformly averaged codebook is exactly Haar.
No independence of the physical sites or reports enters the combinatorial averaging. -/
theorem codebook_displacement (W : G d → ℝ) (m j : M) (h : m ≠ j) :
    (∑ c : M → G d, W (c m - c j)) =
      (Fintype.card (M → G d) : ℝ) * haarMass d * (∑ t, W t) := by
  let f (c : M → G d) := W (c m - c j)
  have inv (t : G d) : (∑ c : M → G d, W (t + (c m - c j))) = ∑ c : M → G d, f c := by
    let mask (i : M) := if i = m then t else 0
    have eq (c : M → G d) : W (t + (c m - c j)) = f (mask + c) := by
      dsimp [f, mask]; simp [Ne.symm h, add_sub_assoc]
    simp_rw [eq]; exact Equiv.sum_comp (Equiv.addLeft mask) f
  have swap : (∑ t : G d, ∑ c : M → G d, W (t + (c m - c j))) =
      (Fintype.card (M → G d) : ℝ) * (∑ t, W t) := by
    rw [sum_comm]; simp only [show ∀ a : G d, (∑ t, W (t + a)) = ∑ t, W t from
      fun a => Equiv.sum_comp (Equiv.addRight a) W, sum_const, card_univ, nsmul_eq_mul]
  simp only [inv, sum_const, card_univ, nsmul_eq_mul] at swap
  have hc : (Fintype.card (G d) : ℝ) * haarMass d = 1 := by simpa using haar_normalized d
  change (∑ c, f c) = _
  calc
    _ = haarMass d * ((Fintype.card (G d) : ℝ) * (∑ c, f c)) := by
      rw [← mul_assoc, mul_comm (haarMass d), hc, one_mul]
    _ = _ := by
      rw [swap]
      ring

/-- Total pairwise cost for rivals of message `m`, evaluated at the transmitted codeword minus
each rival's codeword. -/
def interference (W : G d → ℝ) (c : M → G d) (m : M) :=
  ∑ j ∈ univ.erase m, W (c m - c j)

/-- Some deterministic codebook attains the random-translation interference budget. -/
theorem exists_packed_book (W : G d → ℝ) :
    ∃ c : M → G d, (∑ m, interference W c m) ≤
      (Fintype.card M : ℝ) * (Fintype.card M - 1) * haarMass d * (∑ t, W t) := by
  let B := (Fintype.card M : ℝ) * (Fintype.card M - 1) * haarMass d * (∑ t, W t)
  have mass : (∑ c : M → G d, ∑ m, interference W c m) = ∑ _ : M → G d, B := by
    rw [sum_comm]; unfold interference
    have row (m : M) :
        (∑ c : M → G d, ∑ j ∈ univ.erase m, W (c m - c j)) =
        (Fintype.card M - 1 : ℝ) * ((Fintype.card (M → G d) : ℝ) * haarMass d * (∑ t, W t)) := by
      rw [sum_comm]
      rw [sum_congr rfl (fun j hj => codebook_displacement W m j (Ne.symm (mem_erase.mp hj).1))]
      rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul,
        Nat.cast_sub (Fintype.card_pos (α := M)), Nat.cast_one]
    simp only [row, sum_const, card_univ, nsmul_eq_mul, B]; ring
  by_contra! h
  have lt : (∑ _ : M → G d, B) < ∑ c : M → G d, ∑ m, interference W c m :=
    sum_lt_sum_of_nonempty univ_nonempty fun c _ => h c
  linarith
end
end U3
