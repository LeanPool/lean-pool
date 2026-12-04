/-
Copyright (c) 2026 G. V. Chudnovsky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. V. Chudnovsky
-/

-- Modified for Lean Pool.

module

public import LeanPool.ExpAlpha.TailId

/-!
# The sharp tail estimate: coefficients bounded by B/k!  =>  remainder ≤ B e^R (1+R)^J / J!.
-/

@[expose] public section

open Polynomial

namespace ExpAlpha

theorem norm_eval_one_mul_exp_le' (Qc : ℂ[X]) (ω : ℂ) (J : ℕ) (hdeg : Qc.natDegree ≤ J)
    (B R : ℝ) (hB : ∀ k, ‖Qc.coeff k‖ ≤ B / (k.factorial : ℝ)) (hR : ‖ω‖ ≤ R) (hR0 : 0 ≤ R) :
    ‖Qc.eval 1 * Complex.exp ω
        - ∑ j ∈ Finset.range J, PowerSeries.coeff j ((Qc : PowerSeries ℂ) * E ω)‖
      ≤ B * Real.exp R / (J.factorial : ℝ) * (1 + R) ^ J := by
  rw [eval_one_mul_exp]
  have hB0 : 0 ≤ B := by
    have h := hB 0
    rw [Nat.factorial_zero, Nat.cast_one, div_one] at h
    exact (norm_nonneg _).trans h
  have hc0 : 0 ≤ B * Real.exp R / (J.factorial : ℝ) :=
    div_nonneg (mul_nonneg hB0 (Real.exp_pos _).le) (Nat.cast_nonneg _)
  have hterm : ∀ k ∈ Finset.range (Qc.natDegree + 1),
      ‖Qc.coeff k * (Complex.exp ω - ∑ i ∈ Finset.range (J - k), ω ^ i / (i.factorial : ℂ))‖
        ≤ B * Real.exp R / (J.factorial : ℝ)
          * ((1 : ℝ) ^ k * R ^ (J - k) * (J.choose k : ℝ)) := by
    intro k hk
    have hk' : k ≤ J := by
      have := Finset.mem_range.mp hk
      omega
    rw [norm_mul]
    have ht := complex_exp_tail ω (J - k)
    have hfk : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hfj : (0 : ℝ) < ((J - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (J - k)
    have hch : (0 : ℝ) < (J.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk'
    have hJ : (J.factorial : ℝ)
        = (J.choose k : ℝ) * (k.factorial : ℝ) * ((J - k).factorial : ℝ) := by
      exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hk').symm
    have h3 : ‖ω‖ ^ (J - k) / ((J - k).factorial : ℝ) * Real.exp ‖ω‖
        ≤ R ^ (J - k) / ((J - k).factorial : ℝ) * Real.exp R :=
      mul_le_mul (div_le_div₀ (pow_nonneg hR0 _) (pow_le_pow_left₀ (norm_nonneg _) hR _) hfj
        le_rfl) (Real.exp_le_exp.mpr hR) (Real.exp_pos _).le
        (div_nonneg (pow_nonneg hR0 _) hfj.le)
    have h4 := mul_le_mul (hB k) (ht.trans h3) (norm_nonneg _) (div_nonneg hB0 hfk.le)
    refine h4.trans (le_of_eq ?_)
    rw [hJ, one_pow, one_mul]
    have hfk' := hfk.ne'
    have hfj' := hfj.ne'
    have hch' := hch.ne'
    field_simp
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
  rw [← Finset.mul_sum] at hsum
  have hsub : ∑ k ∈ Finset.range (Qc.natDegree + 1), ((1 : ℝ) ^ k * R ^ (J - k) * (J.choose k : ℝ))
      ≤ ∑ k ∈ Finset.range (J + 1), ((1 : ℝ) ^ k * R ^ (J - k) * (J.choose k : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun k _ _ => mul_nonneg (mul_nonneg (pow_nonneg zero_le_one _) (pow_nonneg hR0 _))
        (Nat.cast_nonneg _))
  have hpow : ∑ k ∈ Finset.range (J + 1), ((1 : ℝ) ^ k * R ^ (J - k) * (J.choose k : ℝ))
      = (1 + R) ^ J := (add_pow 1 R J).symm
  refine hsum.trans ?_
  refine (mul_le_mul_of_nonneg_left hsub hc0).trans ?_
  rw [hpow]

end ExpAlpha
