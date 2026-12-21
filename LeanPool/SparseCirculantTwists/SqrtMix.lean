/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SqrtMixBound

/-! # Sqrt Mix -/

@[expose] public section

noncomputable section
namespace Twist.RootGap
open Lower Finset

namespace Mixer

theorem rho_test {n : ℕ} [NeZero n] (r : ℝ) (y : ZMod n) (q : ℕ) :
    (if r < rho ((q: ZMod n) * y) then (1 : ℝ) else 0) = bad r ((y.val : ℝ) / n) q := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have he : Int.fract ((q : ℝ) * ((y.val : ℝ) / n)) =
      (((q: ZMod n) * y).val: ℝ) / n := by
    rw [← mul_div_assoc, ← Nat.cast_mul, Int.fract_div_natCast_eq_div_natCast_mod,
      ← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  unfold bad rho
  rw [he]
  have h : ((q: ZMod n) * y).val ≤ n := (ZMod.val_lt _).le
  simp only [Nat.cast_min, Nat.cast_sub h, lt_div_iff₀ hn, lt_min_iff, div_lt_iff₀ hn]
  have hh : r * (n : ℝ) < (n : ℝ) - ((q: ZMod n) * y).val ↔
      (((q: ZMod n) * y).val: ℝ) < (1 - r) * n := by constructor <;> intro h₁ <;> linarith
  simp only [hh]

theorem size (l : ℕ) : height (2 ^ l) (4 * l) = 2 ^ (8 * l ^ 2 + 16 * l) := by
  unfold height
  rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_mul, ← pow_add, ← pow_mul]
  congr 1
  ring

theorem terminal (l : ℕ) : (4 / 5: ℝ) ^ (4 * l) ≤ 1 / (2 : ℝ) ^ l := by
  rw [pow_mul, show (1 : ℝ) / 2 ^ l = (1 / 2: ℝ) ^ l by rw [div_pow, one_pow]]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

end Mixer

/-- A common finite multiplier distribution, uniform over all input residues. -/
theorem mixer {n : ℕ} [NeZero n] (l : ℕ) (hl : 4 ≤ l) :
    ∃ π : ℕ → ℝ, (∀ q, 0 ≤ π q) ∧
      (∑ q ∈ Finset.Icc (1 : ℕ) (2 ^ (8 * l ^ 2 + 16 * l)), π q) = 1 ∧
      ∀ y : ZMod n,
        (∑ q ∈ Finset.Icc (1 : ℕ) (2 ^ (8 * l ^ 2 + 16 * l)),
          if 1 / 4 - 1 / (8 * (2 : ℝ) ^ l) < rho ((q: ZMod n) * y) then π q else 0) ≤
            1 / 2 + 3 / (2 : ℝ) ^ l := by
  have hm : (0 : ℕ) < 2 ^ l := (by decide : (0 : ℕ) < 2 ^ 4).trans_le (Nat.pow_le_pow_right
    (by decide) hl)
  rw [← Mixer.size l]
  refine ⟨Mixer.mass (2 ^ l) (4 * l), Mixer.mass_nonneg hm (4 * l),
    Mixer.mass_one hm (4 * l), ?_⟩
  intro y
  rw [Mixer.mass_sum hm (4 * l) (fun q : ℕ => 1 / 4 - 1 / (8 * (2 : ℝ) ^ l) < rho ((q: ZMod n)
    * y))]
  simp_rw [Mixer.rho_test]
  have ht := Mixer.bound hm (4 * l) ((y.val : ℝ) / n)
  unfold Mixer.radius at ht
  push_cast at ht
  apply ht.trans
  have h2 : (5 : ℝ) / (2 * 2 ^ l) = 5 / 2 * (1 / 2 ^ l) := by field_simp
  have h3 : (3 : ℝ) / 2 ^ l = 3 * (1 / 2 ^ l) := by ring
  linarith only [h2, h3, Mixer.terminal l]

end Twist.RootGap
