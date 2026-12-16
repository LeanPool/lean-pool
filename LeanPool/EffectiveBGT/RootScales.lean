/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RootNorm

/-! Three choices of precision for the sample construction. -/

@[expose] public noncomputable section
namespace BGT.Root
open Matrix Walks Finset Equiv Spectral Real

variable {u i j k d y : ℕ}

/-- Exponent of the sample resolution used for the fine net. -/
def fineSamplingExponent : ℕ := 1710 + 10

namespace Size
variable (h : Size u)
include h

theorem le_pow (i : ℕ) (p : 0 < i) : u ≤ u ^ i := by simpa using h.pow (show 1 ≤ i from p)
theorem two_pow (i : ℕ) (p : 0 < i) : 2 ≤ u ^ i :=
  (by decide : 2 ≤ 10000).trans (h.lower.trans (h.le_pow i p))

theorem sum_pow (w : i < k) (v : j < k) : u ^ i + u ^ j ≤ u ^ k := by
  have a := h.grow_nat w
  have b := h.grow_nat v
  omega

theorem poly_le_exp (p : i ≤ 10000) (q : 2 ≤ j) : u ^ i ≤ 2 ^ (u ^ j) := by
  apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := u)).le i).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left u (p.trans h.lower)).trans
    (by rw [← sq]; exact h.pow q))

theorem sample_cost (hy : y ≤ u ^ j) (lt : i + i + j + j < k) : tupleBits (u ^ i) y ≤ u ^ k := by
  have p := h.grow_nat lt
  have q := pow_pos h.pos (i + i + j + j)
  calc
    _ ≤ tupleBits (u ^ i) (u ^ j) := by unfold tupleBits samples; gcongr
    _ = 16 * u ^ (i + i + j + j) + 1 := by unfold tupleBits samples; simp only [pow_add]; ring
    _ ≤ _ := by omega

theorem first_cost : tupleBits (u ^ 2) 100 ≤ u ^ 7 :=
  h.sample_cost (j := 1) (by
    rw [pow_one]
    exact (by decide : 100 ≤ 10000).trans h.lower) (by decide)

theorem coarse_cost : tupleBits (u ^ 8) (u ^ 30) ≤ u ^ 100 :=
  h.sample_cost (j := 30) le_rfl (by decide)

theorem fine_cost : tupleBits (u ^ 8) (u ^ fineSamplingExponent) ≤ u ^ 3500 :=
  h.sample_cost (j := fineSamplingExponent) le_rfl (by decide)

theorem ramp_budget (i : ℕ) :
    2 * ρ (u ^ (i + 10)) ^ 2 + 4 * ((↑(u ^ 8 : ℕ) : ℝ) * (2 * ρ (u ^ (i + 10)))) ^ 2 ≤ (ρ u ^ i) ^
        2 := by
  have q : ρ (u ^ (i + 10)) = ρ u ^ (i + 10) := by rw [ρ, Nat.cast_pow, ρ, inv_pow]
  have z : ((↑(u ^ 8 : ℕ) : ℝ) * (2 * ρ u ^ (i + 10))) = 2 * ρ u ^ (i + 2) := by
    rw [Nat.cast_pow, mul_left_comm, show i + 10=8 + (i + 2) by omega, h.adjust]
  rw [q, z]
  have a := pow_le_pow_left₀ (pow_nonneg h.rp.le _) (h.mono (show i + 2 ≤ i + 10 by omega)) 2
  have b := pow_le_pow_left₀ (by have := h.rp; positivity) (h.tiny (show i < i + 2 by omega)) 2
  linarith only [a, b, sq_nonneg (ρ u ^ (i + 2))]

end Size

theorem log_card_bound {a n : ℕ} (p : 0 < a) (size : a ≤ 2 ^ n) :
    log (a : ℝ) ≤ n := by
  have q : (a : ℝ) ≤ 2 ^ n := by exact_mod_cast size
  apply (log_le_log (Nat.cast_pos.mpr p) q).trans
  rw [log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])

end BGT.Root
