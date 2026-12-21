/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Extract.Cubes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exchanging the two steps

Split the integer starts into residue classes of the auxiliary step.
The normalization is exact for the zero-extended word, even when the
last row has fewer than M points. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse

variable {M N j k : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ}

/-- The subsequence in one residue class of the auxiliary step. -/
def row (B : ℤ → ℂ) (j b : ℕ) (v : ℕ) : ℂ := B ((b : ℤ) + j * (v : ℤ))

/-- The prime progression average in the coordinates of a single row. -/
def sample (M : ℕ) (S : Finset ℕ) (B : ℤ → ℂ) (h a : Fin k → ℕ) (j b : ℕ) : ℂ :=
  𝔼 p ∈ S, 𝔼 v ∈ range M, row B j b v *
    ∏ i, conjugationPower (a i) (row B j b (v + p * h i))

/-- Gowers norm along the progression with step `j` and initial point `b`. -/
def rowNorm (s M : ℕ) (B : ℤ → ℂ) (j b : ℕ) : ℝ :=
  finiteSupportGowersNorm s (window M) (fun y => B ((b : ℤ) + j * y))

/-- Average Gowers power over steps and their residue classes. -/
def rows (s M : ℕ) (T : Finset ℕ) (B : ℤ → ℂ) : ℝ :=
  𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)

/-- Divide by the auxiliary step. Zero extension makes the padding exact. -/
theorem split_starts (hj : 0 < j) (hcover : N ≤ j * M) (F : ℕ → ℂ)
    (hF : ∀ x, N ≤ x → F x = 0) :
    (𝔼 x ∈ range N, F x) =
      ((j : ℂ) * M / N) * (𝔼 b ∈ range j, 𝔼 y ∈ range M, F (b + j * y)) := by
  let r (u : ℕ × ℕ) := u.1 + j * u.2
  have he : (∑ x ∈ range N, F x) = ∑ u ∈ range j ×ˢ range M, F (r u) := by
    rw [sum_subset (range_mono hcover) (fun x _ hx => hF x (not_lt.mp (mt mem_range.mpr hx)))]
    refine sum_nbij' (fun x => (x%j, x / j)) r ?_ ?_ ?_ ?_ ?_
    · intro x hx
      have hu := mem_range.mp hx
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt x hj),
        mem_range.mpr ((Nat.div_lt_iff_lt_mul hj).mpr (by rwa [mul_comm]))⟩
    · rintro ⟨b, y⟩ hu
      obtain ⟨hb, hy⟩ := mem_product.mp hu
      simp only [mem_range] at hb hy
      change b + j * y ∈ range (j * M)
      rw [mem_range]
      have h := Nat.mul_le_mul_left j hy
      rw [Nat.mul_succ] at h
      omega
    · intro x _
      exact Nat.mod_add_div _ _
    · rintro ⟨b, y⟩ hu
      have hb : b < j := mem_range.mp (mem_product.mp hu).1
      change ((b + j * y)%j, (b + j * y) / j) = (b, y)
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.add_mul_div_left b y hj,
        Nat.div_eq_of_lt hb, zero_add]
    · intro x _
      change F x = F (x%j + j * (x / j))
      rw [Nat.mod_add_div]
  rw [expect_eq_sum_div_card, card_range, he, ← card_mul_expect,
    card_product, card_range, card_range, Nat.cast_mul, expect_product, div_mul_eq_mul_div]

/-- The two step averages commute before the prime estimate is made.
The smallest shift is zero, so padding is always legitimate. -/
theorem interchange (hB : Supported N B)
    (hT : ∀ j ∈ T, 0 < j ∧ N ≤ j * M) (S : Finset ℕ) (h a : Fin k → ℕ) :
    pattern N S T B h a =
      𝔼 j ∈ T, ((j : ℂ) * M / N) * (𝔼 b ∈ range j, sample M S B h a j b) := by
  rw [pattern, expect_comm]
  refine expect_congr rfl fun j hj => ?_
  unfold sample
  rw [expect_comm (range j) S, mul_expect]
  refine expect_congr rfl fun p _ => ?_
  let F (x : ℕ) := B x * ∏ i, conjugationPower (a i) (B ((x : ℤ) + p * (j : ℤ) * h i))
  have hF (x : ℕ) (hx : N ≤ x) : F x = 0 := by
    have hn : (x : ℤ) ∉ window N := fun hx' => by
      have := (mem_Ico.mp hx').2
      omega
    unfold F
    rw [hB x hn, zero_mul]
  rw [split_starts (hT _ hj).1 (hT _ hj).2 F hF]
  refine congrArg (_ * ·) (expect_congr rfl fun b _ => expect_congr rfl fun y _ => ?_)
  simp only [F, row, Nat.cast_add, Nat.cast_mul]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  congr 2
  ring

/-- Jensen for the powers of two occurring in the Gowers normalization. -/
theorem power_mean {ι : Type*} {A : Finset ι} (hA : A.Nonempty)
    (f : ι → ℝ) (s : ℕ) :
    (𝔼 x ∈ A, f x) ^ (2 ^ s) ≤ 𝔼 x ∈ A, f x ^ (2 ^ s) := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    have h : (𝔼 x ∈ A, f x) ^ 2 ≤ 𝔼 x ∈ A, f x ^ 2 := by
      simpa only [mul_one, one_pow, expect_const hA] using
        expect_mul_sq_le_sq_mul_sq A f (fun _ => (1 : ℝ))
    simp_rw [pow_succ' 2 s, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) h _).trans (ih (fun x => f x ^ 2))

theorem power_rows (hT : T.Nonempty) (hj : ∀ j ∈ T, 0 < j) (s M : ℕ) (B : ℤ → ℂ) :
    (𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b) ^ (2 ^ s) ≤ rows s M T B := by
  refine (power_mean hT _ s).trans (expect_le_expect fun j hj' => ?_)
  exact power_mean ⟨0, mem_range.mpr (hj j hj')⟩ _ s

private theorem complex_mean_sq {ι : Type*} {A : Finset ι} (ha : A.Nonempty) (f : ι → ℂ) :
    ‖𝔼 x ∈ A, f x‖^2 ≤ 𝔼 x ∈ A, ‖f x‖^2 := by
  have hu := power_mean ha (fun x => ‖f x‖) 1
  rw [pow_one] at hu
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (RCLike.norm_expect_le (K := ℂ) (s := A) (f := f)) 2).trans hu

/-- Uniform bound for the mean of the squared prime samples after padding. -/
theorem interchange_sq (hB : Supported N B) (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j * M ∧ j * M ≤ 3 * N)
    (S : Finset ℕ) (h a : Fin k → ℕ) :
    ‖pattern N S T B h a‖^2 ≤
      9 * (𝔼 j ∈ T, 𝔼 b ∈ range j, ‖sample M S B h a j b‖^2) := by
  rw [interchange (T := T) (M := M) hB (fun j hj₀ => ⟨(hj j hj₀).1, (hj j hj₀).2.1⟩) S h a]
  rw [mul_expect]
  refine (complex_mean_sq hT _).trans (expect_le_expect fun j hj' => ?_)
  have hi := hj _ hj'
  have hc : ‖(j : ℂ) * M / N‖ ≤ 3 := by
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
      div_le_iff₀ (Nat.cast_pos.mpr hN)]
    exact_mod_cast hi.2.2
  rw [norm_mul, mul_pow]
  have hleft : ‖(j : ℂ) * M / N‖ ^ 2 ≤ 9 :=
    (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (by norm_num)
  have hright := complex_mean_sq (A := range j) ⟨0, mem_range.mpr hi.1⟩ (sample M S B h a j)
  exact mul_le_mul hleft hright (sq_nonneg _) (by norm_num)

end Chowla.Extract
