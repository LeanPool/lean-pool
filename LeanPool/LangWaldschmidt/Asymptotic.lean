/-
Copyright (c) 2026 Quanyu Tang, Lei Wu, Shenhao Xu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang, Lei Wu, Shenhao Xu
-/
module

public import LeanPool.LangWaldschmidt.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Asymptotic factorization of the normalized gap

Lean Pool narrowed the tactic imports and updated the proof to use `heightLimit`
and `gapLeadingConstant` under the new module paths.
-/

public noncomputable section

open Filter Topology

namespace LangWaldschmidt

/-- Explicit asymptotic constant, equivalent to `60 * gapLeadingConstant * heightLimit ^ (1 +
  ε) / logMultiplier`. -/
@[expose] def asymptoticConstant (ε : ℝ) : ℝ := gapLeadingConstant * heightLimit ^ (1 +
  ε) / 10296594

lemma asymptoticConstant_pos (ε : ℝ) : 0 < asymptoticConstant ε :=
  div_pos (mul_pos gapLeadingConstant_pos (Real.rpow_pos_of_pos heightLimit_pos _)) (by norm_num)

private lemma normalized_factorization (ε : ℝ) {n : ℕ} (hn : 120 ≤ n) :
    normalized ε n / (n : ℝ) ^ (-2 + 15 * ε) =
      ((n : ℝ) ^ 16 * (gap n : ℝ)) * ((height n : ℝ) / (n : ℝ) ^ 15) ^ (1 + ε) /
        ((maxExponent n : ℝ) / (n : ℝ)) := by
  let x : ℝ := n
  have hx : 0 < x := by dsimp [x]; exact_mod_cast (by omega : 0 < n)
  have hT : 0 < (height n : ℝ) := by exact_mod_cast height_pos hn
  have hB : 0 < (maxExponent n : ℝ) := by exact_mod_cast maxExponent_pos n
  have hpower : x ^ (-2 + 15 * ε) * x ^ 16 * x = (x ^ 15) ^ (1 + ε) := by
    have h16 : x ^ (16 : ℝ) = x ^ (16 : ℕ) := Real.rpow_natCast x 16
    have h15 : x ^ (15 : ℝ) = x ^ (15 : ℕ) := Real.rpow_natCast x 15
    calc
      x ^ (-2 + 15 * ε) * x ^ 16 * x = x ^ ((-2 + 15 * ε) + 16 + 1 : ℝ) := by
        rw [Real.rpow_add hx ((-2 + 15 * ε) + 16) 1, Real.rpow_add hx (-2 + 15 * ε) 16,
          h16, Real.rpow_one]
      _ = x ^ (15 * (1 + ε)) := by congr 1; ring
      _ = (x ^ 15) ^ (1 + ε) := by rw [← h15, Real.rpow_mul hx.le]
  change (gap n : ℝ) * (height n : ℝ) ^ (1 + ε) / (maxExponent n : ℝ) / x ^ (-2 + 15 * ε) = _
  rw [Real.div_rpow hT.le (pow_nonneg hx.le _), ← hpower]
  have hp := Real.rpow_pos_of_pos hx (-2 + 15 * ε)
  field_simp [hx.ne', hp.ne', hB.ne']
  ring

/-- The normalized expression divided by the stated power tends to the explicit constant. -/
lemma normalized_limit (ε : ℝ) :
    Tendsto (fun n : ℕ ↦ normalized ε n / (n : ℝ) ^ (-2 + 15 * ε)) atTop
      (𝓝 (asymptoticConstant ε)) := by
  have hT : Tendsto (fun n : ℕ ↦ ((height n : ℝ) / (n : ℝ) ^ 15) ^ (1 +
    ε)) atTop (𝓝 (heightLimit ^ (1 + ε))) :=
    (Real.continuousAt_rpow_const heightLimit (1 +
      ε) (Or.inl heightLimit_pos.ne')).tendsto.comp height_limit
  have ht := (gap_limit.mul hT).div max_limit (by norm_num : (10296594 : ℝ) ≠ 0)
  exact ht.congr' (eventually_large.mono (fun _ hn ↦ (normalized_factorization ε hn).symm))

end LangWaldschmidt
