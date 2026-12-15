/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.BinomialLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A point-mass estimate on the scale of the standard deviation, retaining the
variance rather than the number of trials in the normalization. -/

@[expose] public section

namespace IrregularRegular
open Real

/-- The mass of an atom of a binomial distribution. -/
noncomputable def binMass (n k : ℕ) (p : ℝ) : ℝ :=
  (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- The variance of the binomial distribution, in elementary coordinates. -/
noncomputable def binVariance (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * (p * (1 - p))

theorem binMass_symm {n k : ℕ} (hk : k ≤ n) (p : ℝ) :
    binMass n (n - k) (1 - p) = binMass n k p := by
  rw [binMass, binMass, Nat.choose_symm hk, Nat.sub_sub_self hk, sub_sub_cancel]
  ring

theorem binMass_nonneg (n k : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ binMass n k p :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp _)) (pow_nonneg (sub_nonneg.mpr hq) _)

private theorem binMass_pos {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    0 < binMass n k p :=
  mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos hk) (pow_pos hp _)) (pow_pos (sub_pos.mpr hq)
    _)

/-- Exponential and prefactor bounds for every point whose squared standardized
error is bounded. The point may be either endpoint of the support. -/
theorem binMass_ge_of_standardized_error (K : ℝ) (hK : 0 ≤ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, k ≤ n → ∀ p : ℝ, 0 < p → p < 1 →
      0 < binVariance n p → ((k : ℝ) - (n : ℝ) * p) ^ 2 ≤ K * binVariance n p →
      c / sqrt (binVariance n p + 1) ≤ binMass n k p := by
  obtain ⟨C, hC, h⟩ := log_binomial_mass_lower_sharp
  let M := K + 2
  have hM : 1 ≤ M := by dsimp [M]; linarith
  refine ⟨exp (-C - K - log M / 2), exp_pos _, ?_⟩
  intro n k hk p hp hq hV he
  let V := binVariance n p
  have hVr : V = (n : ℝ) * (p * (1 - p)) := rfl
  have hn : (0 : ℝ) < n := by
    by_contra! hne
    have hh := Nat.cast_nonneg (α := ℝ) n
    change 0 < V at hV
    rw [hVr, le_antisymm hne hh, zero_mul] at hV
    exact (lt_irrefl 0) hV
  have hPos : 0 < binMass n k p := binMass_pos hk hp hq
  have hV1 : 0 < V + 1 := by change 0 < V at hV; linarith
  have hLogs : 0 ≤ log M ∧ 0 ≤ log (V + 1) :=
    ⟨log_nonneg hM, log_nonneg (by change 0 < V at hV; linarith)⟩
  have hRatio : ((k : ℝ) - (n : ℝ) * p) ^ 2 / V ≤ K := (div_le_iff₀ hV).mpr he
  have hLog : -C - K - log M / 2 - log (V + 1) / 2 ≤ log (binMass n k p) := by
    by_cases h0 : k = 0
    · subst k
      have h₁ : -(p / (1 - p)) ≤ log (1 - p) := by
        have h₀ := log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr hq))
        rw [log_inv] at h₀
        have hEq : (1 - p)⁻¹ - 1 = p / (1 - p) := by field_simp [(sub_pos.mpr hq).ne']; ring
        rw [hEq] at h₀
        linarith only [h₀]
      have h₂ := mul_le_mul_of_nonneg_left h₁ hn.le
      have hEq : ((0 : ℝ) - (n : ℝ) * p) ^ 2 / V = (n : ℝ) * (p / (1 - p)) := by
        rw [hVr]
        field_simp [hp.ne', (sub_pos.mpr hq).ne', hn.ne']
        ring
      rw [Nat.cast_zero, hEq] at hRatio
      simp only [binMass, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.sub_zero,
        one_mul, log_pow]
      linarith only [h₂, hRatio, hC, hLogs.1, hLogs.2]
    · by_cases hN : k = n
      · subst k
        have h₁ : -((1 - p) / p) ≤ log p := by
          have h₀ := log_le_sub_one_of_pos (inv_pos.mpr hp)
          rw [log_inv] at h₀
          have hEq : p⁻¹ - 1 = (1 - p) / p := by field_simp [hp.ne']
          rw [hEq] at h₀
          linarith only [h₀]
        have h₂ := mul_le_mul_of_nonneg_left h₁ hn.le
        have hEq : ((n : ℝ) - (n : ℝ) * p) ^ 2 / V = (n : ℝ) * ((1 - p) / p) := by
          rw [hVr]
          field_simp [hp.ne', (sub_pos.mpr hq).ne', hn.ne']
        rw [hEq] at hRatio
        simp only [binMass, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
          mul_one, log_pow]
        linarith only [h₂, hRatio, hC, hLogs.1, hLogs.2]
      · let l := n - k
        have hl : 0 < l := by dsimp [l]; omega
        have hkl : k + l = n := Nat.add_sub_of_le hk
        have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero h0
        have hlr : (0 : ℝ) < l := by exact_mod_cast hl
        have hsum : (k : ℝ) + l = n := by exact_mod_cast hkl
        have hSt := h k l (Nat.pos_of_ne_zero h0) hl p hp hq
        rw [hsum, hkl, ← hVr] at hSt
        change _ ≤ log (binMass n k p) at hSt
        have hpref : (k : ℝ) * l / n ≤ M * (V + 1) := by
          have hz : (k : ℝ) * l / n = V + ((k : ℝ) - (n : ℝ) * p) * (1 - 2 * p) -
              ((k : ℝ) - (n : ℝ) * p) ^ 2 / n := by
            rw [hVr]
            field_simp [hn.ne']
            linear_combination (k : ℝ) * (hsum)
          have hErr : |(k : ℝ) - (n : ℝ) * p| ≤ M * (V + 1) - V := by
            let E := (k : ℝ) - (n : ℝ) * p
            have hS : E ^ 2 ≤ K * V := he
            have hA : |E| ≤ (E ^ 2 + 1) / 2 := by
              have hAA := sq_nonneg (|E| - 1)
              rw [sub_sq, sq_abs] at hAA
              linarith only [hAA]
            change |E| ≤ _
            have hNV : 0 ≤ V := hV.le
            have hKV : 0 ≤ K * V := mul_nonneg hK hNV
            dsimp [M]
            nlinarith only [hA, hS, hNV, hK, hKV]
          have hAbs : |1 - 2 * p| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          have hterm : ((k : ℝ) - (n : ℝ) * p) * (1 - 2 * p) ≤ |(k : ℝ) - (n : ℝ) * p| := by
            calc
              _ ≤ |((k : ℝ) - (n : ℝ) * p) * (1 - 2 * p)| := le_abs_self _
              _ ≤ _ := by rw [abs_mul]; simpa only [mul_one] using
                mul_le_mul_of_nonneg_left hAbs (abs_nonneg ((k : ℝ) - (n : ℝ) * p))
          rw [hz]
          linarith only [hErr, hterm, div_nonneg (sq_nonneg ((k : ℝ) - (n : ℝ) * p)) hn.le]
        have hLp := log_le_log (div_pos (mul_pos hkr hlr) hn) hpref
        rw [log_div (mul_pos hkr hlr).ne' hn.ne', log_mul hkr.ne' hlr.ne',
          log_mul (lt_of_lt_of_le zero_lt_one hM).ne' hV1.ne'] at hLp
        linarith only [hSt, hLp, hRatio]
  change exp (-C - K - log M / 2) / sqrt (V + 1) ≤ _
  apply (log_le_log_iff (div_pos (exp_pos _) (sqrt_pos.2 hV1)) hPos).mp
  rw [log_div (exp_pos _).ne' (sqrt_pos.2 hV1).ne', log_exp, log_sqrt hV1.le]
  exact hLog

end IrregularRegular
