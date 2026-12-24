/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtMixGrid

/-! # Sqrt Mix Blocks -/

@[expose] public section

noncomputable section
namespace Twist.RootGap.Mixer
open Finset

/-- Sum the blocks, charging one final incomplete block. -/
theorem aggregate {r x e : ℝ} {s : ℕ} {a : ℤ}
    (hs : 0 < s) (hr : r ≤ 1 / 2) (he : 0 ≤ e)
    (hc : IsCoprime (s : ℤ) a) (ha : |(s : ℝ) * x - a| ≤ e) (H : ℕ) :
    (∑ j ∈ range H, bad r x (j + 1)) ≤ (H : ℝ) * (1 - 2 * r + 2 * e + 1 / s) + s := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  let L := (1 - 2 * r + 2 * e + 1 / (s : ℝ))
  have hL : 0 ≤ L := by unfold L; linarith [show (0 : ℝ) ≤ 1 / s by positivity]
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    rcases le_or_gt s H with h|h
    · have h₁ := ih (H - s) (by omega)
      have h₂ := block hs hr he hc ha (H - s)
      have hh : (H : ℝ) = ((H - s: ℕ): ℝ) + s := by exact_mod_cast (Nat.sub_add_cancel h).symm
      conv_lhs => rw [← Nat.sub_add_cancel h, sum_range_add]
      have h₃ : (s : ℝ) * L = (s : ℝ) * (1 - 2 * r + 2 * e) + 1 := by
        unfold L
        rw [mul_add, mul_one_div_cancel hs'.ne']
      change _ ≤ (H : ℝ) * L + s
      rw [hh, add_mul, h₃]
      exact (add_le_add h₁ h₂).trans (by unfold L; linarith)
    · have hu : (H : ℝ) ≤ s := by exact_mod_cast h.le
      calc
        _ ≤ ∑ _ ∈ range H, (1 : ℝ) := sum_le_sum fun i _ => bad_le _ _ _
        _ = (H : ℝ) := by simp
        _ ≤ _ := hu.trans (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hL))

/-- Radius of the phase interval used for one mixing block. -/
def radius (M : ℕ) : ℝ := 1 / 4 - 1 / (8 * (M : ℝ))

/-- Rational denominator used in one step of the mixture. -/
theorem approx (x : ℝ) {B : ℕ} (hB : 0 < B) :
    ∃ (s : ℕ) (a : ℤ), 0 < s ∧ s ≤ B ∧ IsCoprime (s : ℤ) a ∧
      |(s : ℝ) * x - a| ≤ 1 / B := by
  obtain ⟨q, hq, hq'⟩ := Real.exists_rat_abs_sub_le_and_den_le x hB
  have hs : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB
  refine ⟨q.den, q.num, q.den_pos, hq', ?_, ?_⟩
  · apply IsCoprime.symm
    exact (Int.isCoprime_iff_gcd_eq_one).2 (by simpa [Int.gcd] using q.reduced)
  rw [Rat.cast_def, ← div_div, le_div_iff₀ hs] at hq
  rw [← abs_of_pos hs, ← abs_mul, abs_of_pos hs, sub_mul, div_mul_cancel₀ _ hs.ne',
    mul_comm x] at hq
  exact hq.trans (one_div_le_one_div_of_le hBr (by linarith))

theorem regular {M B H : ℕ} {s : ℕ} {a : ℤ} {x : ℝ}
    (hM : 0 < M) (hB : 16 * M ≤ B) (hH : H = B * M)
    (hs : 0 < s) (hsB : s ≤ B) (hc : IsCoprime (s : ℤ) a)
    (ha : |(s : ℝ) * x - a| ≤ 1 / B) :
    (∑ j ∈ range H, bad (radius M) x (j + 1)) / (H : ℝ) ≤
      1 / 2 + 5 / (2 * (M : ℝ)) + (if s ≤ M then 1 / (s : ℝ) else 0) := by
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hb : 16 * (M : ℝ) ≤ B := by exact_mod_cast hB
  have hb' : (0 : ℝ) < B := by linarith
  have hh : (H : ℝ) = (B : ℝ) * M := by exact_mod_cast hH
  have hh' : (0 : ℝ) < H := hh.symm ▸ mul_pos hb' hm
  have hr : radius M ≤ 1 / 2 := by
    unfold radius
    linarith [show (0 : ℝ) ≤ 1 / (8 * M) by positivity]
  have hb2 : (1 : ℝ) / B ≤ 1 / (16 * M) := one_div_le_one_div_of_le (by positivity) hb
  have hs2 : (s : ℝ) / H ≤ 1 / M := by
    rw [hh]
    have h : (s : ℝ) ≤ B := by exact_mod_cast hsB
    calc
      _ ≤ (B : ℝ) / (B * M) := div_le_div_of_nonneg_right h (by positivity)
      _ = 1 / (M : ℝ) := by field_simp
  have hs3 : 1 / (s : ℝ) ≤ 1 / (M : ℝ) + (if s ≤ M then 1 / (s : ℝ) else 0) := by
    split
    · exact le_add_of_nonneg_left (by positivity)
    · rw [add_zero]
      exact one_div_le_one_div_of_le hm (by exact_mod_cast (show M ≤ s by omega))
  have h := div_le_div_of_nonneg_right (aggregate hs hr (by positivity) hc ha H) hh'.le
  rw [add_div, mul_div_cancel_left₀ _ hh'.ne'] at h
  apply h.trans
  unfold radius
  have e₁ : (1 : ℝ) / (16 * M) = (1 / (M : ℝ)) / 16 := by field_simp
  have e₂ : (1 : ℝ) / (8 * M) = (1 / (M : ℝ)) / 8 := by field_simp
  have e₃ : (5 : ℝ) / (2 * M) = 5 / 2 * (1 / (M : ℝ)) := by field_simp
  linarith only [hb2, hs2, hs3, e₁, e₂, e₃, show (0 : ℝ) ≤ 1 / M by positivity]

/-- If the random factor clears the denominator, all shorter future
multipliers are safe. -/
theorem rescue {M B H : ℕ} {s : ℕ} {a : ℤ} {x : ℝ}
    (hM : 0 < M) (hH : 0 < H) (hB : B = 16 * M * H)
    (ha : |(s : ℝ) * x - a| ≤ 1 / B) {u q : ℕ} (hu : u ≤ M) (hd : s ∣ u)
    (hq : q ≤ H) (hs : 0 < s) :
    bad (radius M) x (u * q) = 0 := by
  obtain ⟨v, rfl⟩ := hd
  have hv : v ≤ M := (Nat.le_mul_of_pos_left _ hs).trans hu
  have hm : (0 : ℝ) < M := by exact_mod_cast hM
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  have hb : (B : ℝ) = 16 * M * (H : ℝ) := by exact_mod_cast hB
  apply bad_near (k := (v : ℤ) * q * a)
  push_cast
  rw [show (s : ℝ) * v * q * x - v * q * a = (v : ℝ) * q * (s * x - a) by ring, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ v * q by positivity)]
  have hvq : (v : ℝ) * q ≤ (M : ℝ) * H := by exact_mod_cast Nat.mul_le_mul hv hq
  apply (mul_le_mul hvq ha (abs_nonneg _) (by positivity)).trans
  rw [hb, show (M : ℝ) * H * (1 / (16 * M * (H : ℝ))) = 1 / 16 by field_simp]
  unfold radius
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8) (show (8 : ℝ) ≤ 8 * M by linarith)]

end Twist.RootGap.Mixer
