/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Target
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.Hilbert16.Paper.Exponent
public import LeanPool.Hilbert16.Paper.FiniteWitnesses

/-!
# Asymptotic lower bound for Hilbert's sixteenth problem

The corollary on the growth of the Hilbert numbers in Liu, Qin and Sun,
[*A power lower bound for the Hilbert numbers of planar polynomial vector
fields*](https://arxiv.org/abs/2611.37789), follows from the finite-witness construction
and the strict lower bound for the exponent.
-/

@[expose] public section

/-- A polynomial vector field of degree at most `D` can have at least a positive
constant times `D ^ (555251 / 250000)` distinct hyperbolic limit cycles, for every
sufficiently large natural `D`. The proof takes the threshold to be 343 and the constant
to be `343 ^ (-555251 / 250000)`. -/
theorem hilbert16_power_lower_bound : Hilbert16Target.MainClaim := by
  let β : ℝ := Real.log 367 / Real.log (Real.sqrt (101 + Real.sqrt 10593))
  have hlam : 0 ≤ (101 : ℝ) + Real.sqrt 10593 := by positivity
  have hβ : Hilbert16Target.exponent ≤ β := by
    dsimp [β]
    rw [Real.log_sqrt hlam, div_div_eq_mul_div, mul_comm (Real.log 367) 2]
    exact Hilbert16.exponent_lower_bound.le
  refine ⟨((343 : ℝ) ^ Hilbert16Target.exponent)⁻¹, 343, ?_, ?_⟩
  · exact inv_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)
  · intro D hD
    obtain ⟨_, X, k, O, _, _, _, _, hdegree, hcount, hinj, hcycles⟩ :=
      Hilbert16.Paper.finite_witnesses D hD
    refine ⟨X, k, O, hdegree, ?_, hinj, hcycles⟩
    have hbase : 1 ≤ (D : ℝ) / 343 := by
      apply (one_le_div (by norm_num : (0 : ℝ) < 343)).2
      exact_mod_cast hD
    calc
      ((343 : ℝ) ^ Hilbert16Target.exponent)⁻¹ * (D : ℝ) ^ Hilbert16Target.exponent =
          ((D : ℝ) / 343) ^ Hilbert16Target.exponent := by
        rw [Real.div_rpow (Nat.cast_nonneg D) (by norm_num)]
        simp only [div_eq_mul_inv, mul_comm]
      _ ≤ ((D : ℝ) / 343) ^ β := Real.rpow_le_rpow_of_exponent_le hbase hβ
      _ ≤ (k : ℝ) := hcount.le
