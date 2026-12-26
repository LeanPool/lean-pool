/-
Copyright (c) 2026 Eric Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Li
-/
/- Modified for Lean Pool. Imports, proofs and formatting adapted to the pinned toolchain. -/

module

public import LeanPool.RationalSlopeExponents.Sampling
public import Mathlib.Data.Nat.Sqrt

/-!
# The sharp fixed-number estimate for rational projections

This proof assumes no circuit construction or matrix multiplication
estimate. It combines two-digit interpolation for dilations with the
dense graph selection and the evaluated total-degree boxes.
-/

@[expose] public section

noncomputable section
namespace Slopes.Interpolation
open Slopes.Total Slopes.Strips Slopes.Dilation
variable {R : List ℚ} {s : ℚ} {k D : ℕ}

lemma small_charge (k : ℕ) (hD : 0 < D) :
    charge k (D.sqrt + 1) D ≤ 8192 * 4 ^ k * (k + 1) * D := by
  have hh : (D.sqrt + 1) * (D.sqrt + 1) ≤ 4 * D := by
    nlinarith [Nat.sqrt_le D, Nat.sqrt_le_self D]
  unfold charge
  calc
    _ ≤ 256 * 4 ^ k * (D + (8 * k + 1) * (4 * D)) := by gcongr
    _ ≤ _ := by
      have hp : 0 ≤ 4 ^ k * D := Nat.zero_le ..
      linarith

theorem polynomial_dilates (hD : 0 < D) (he : Eval R D D s) :
    Bound R s (8192 * 4 ^ R.length * (R.length + 1) * D) := by
  intro A ha K hk h1 hr
  exact Good.raise hk (small_charge _ hD)
    (bounded_eval he (Nat.succ_pos _) (Nat.lt_succ_sqrt D) A ha K hk h1 hr)

theorem rational_dilates (hD : 0 < D) (he : Ratio R s D) :
    Bound R s (16384 * 4 ^ R.length * (R.length + 1) * D) := by
  obtain ⟨x, y, hx, hy, hn, rfl⟩ := he
  intro A ha K hk h1 hr
  have hh := quotient ha hk hn (polynomial_dilates hD hx A ha K hk h1 hr)
    (polynomial_dilates hD hy A ha K hk h1 hr)
  convert hh using 2
  ring

/-- A quantitative constant depending only on the number of additional slopes. -/
def fixedKConstant (k : ℕ) : ℝ := 230000 * 4 ^ k * ((k : ℝ) + 1)

lemma fixedKConstant_pos (k : ℕ) : 0 < fixedKConstant k := by unfold fixedKConstant; positivity

theorem upper (hc : PositiveComplexity R s D) :
    SD R s ≤ 2 - 1 / (fixedKConstant R.length * D) := by
  have ht := scalar_upper (rational_dilates hc.1 hc.2.1)
  push_cast at ht
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hc.1
  apply ht.trans
  apply sub_le_sub_left
  apply one_div_le_one_div_of_le (by positivity)
  have hp : (1 : ℝ) ≤ 4 ^ R.length := one_le_pow₀ (by norm_num)
  have hh : (1 : ℝ) ≤ (4 : ℝ) ^ R.length * ((R.length : ℝ) + 1) * D := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp
      (by linarith [Nat.cast_nonneg (α := ℝ) R.length])) hd
  unfold fixedKConstant
  linarith

theorem sharp (hc : PositiveComplexity R s D) :
    2 - 6 * (3 * (R.length : ℝ) + 1) * Real.log 2 / D ≤ SD R s ∧
    SD R s ≤ 2 - 1 / (230000 * 4 ^ R.length * ((R.length : ℝ) + 1) * D) :=
  ⟨SD_lower hc, upper hc⟩

/-- Exactly the quantifier order of the fixed-number conjecture,
using the least positive complexity. -/
theorem fixed_k (k : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (R : List ℚ) (s : ℚ) (D : ℕ),
      Instance k D R s →
      2 - C / D ≤ SD R s ∧ SD R s ≤ 2 - c / D := by
  let c := 1 / fixedKConstant k
  let C := 6 * (3 * (k : ℝ) + 1) * Real.log 2
  have hp : 0 < c := one_div_pos.mpr (fixedKConstant_pos k)
  refine ⟨c, max c C, hp, le_max_left .., ?_⟩
  intro R s D h
  have hl : 2 - C / D ≤ SD R s := by
    unfold C
    rw [← h.length]
    exact SD_lower h.complexity
  constructor
  · apply le_trans _ hl
    apply sub_le_sub_left
    exact div_le_div_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)
  · have hu := upper h.complexity
    rw [h.length] at hu
    unfold c
    rwa [show 1 / fixedKConstant k / D = 1 / (fixedKConstant k * D) by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring]

end Slopes.Interpolation
