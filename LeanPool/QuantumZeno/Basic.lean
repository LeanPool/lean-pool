/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
-- Modified for Lean Pool to use the pool module system and pinned dependencies.

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential bounds and telescoping

Tools for the Zeno product formula, in a complete normed algebra over `ℝ` with `‖1‖ = 1`.

* `norm_exp_sub_one_sub_le`: `‖exp X − 1 − X‖ ≤ ‖X‖² e^{‖X‖}`;
* `norm_pow_succ_sub_pow_succ_le`: `‖S^{m+1} − T^{m+1}‖ ≤ (m + 1) C^m ‖S − T‖` when
  `‖S‖, ‖T‖ ≤ C`;
* `pow_sub_pow_eq_sum` and `norm_pow_sub_pow_le_of_forall`: the telescoping sum
  `Sⁿ − Tⁿ = Σₖ Sᵏ (S − T) T^{n−1−k}`, and the bound `n M² ‖S − T‖` when every power below `n`
  has norm at most `M`.

The exponential remainder estimate adapts Zayn Blore's Lie–Trotter development
(`LieTrotter/Basic.lean`, commit `24e7c03`, https://github.com/zblore/lie-trotter-lean,
Apache-2.0). That file also proves a related estimate, `norm_pow_sub_pow_le_of_norm_le`.
The telescoping estimates here come from Blore's Zeno development (commit `4f322e6`).
-/

@[expose] public section

open NormedSpace

namespace Zeno

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
variable [NormOneClass 𝔸]

private theorem factorial_inv_nonneg (n : ℕ) : 0 ≤ (n.factorial : ℝ)⁻¹ :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

private theorem hasSum_exp_real (r : ℝ) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ * r ^ n) (Real.exp r) := by
  simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using (exp_series_hasSum_exp' (𝕂 := ℝ) r)

omit [NormOneClass 𝔸] in
/-- The second-order remainder: `‖exp X − 1 − X‖ ≤ ‖X‖² e^{‖X‖}`. -/
theorem norm_exp_sub_one_sub_le (X : 𝔸) :
    ‖exp X - 1 - X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ := by
  set f : ℕ → 𝔸 := fun n => ((n.factorial : ℝ))⁻¹ • X ^ n with hf
  have hsum : HasSum f (exp X) := exp_series_hasSum_exp' (𝕂 := ℝ) X
  have hsplit : (∑ i ∈ Finset.range 2, f i) + ∑' i, f (i + 2) = ∑' i, f i :=
    hsum.summable.sum_add_tsum_nat_add 2
  have hf01 : (∑ i ∈ Finset.range 2, f i) = 1 + X := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [hf]
  have htail : exp X - 1 - X = ∑' i, f (i + 2) := by
    rw [← hsum.tsum_eq, ← hsplit, hf01]
    abel
  have hterm : ∀ i : ℕ, ‖f (i + 2)‖
      ≤ ‖X‖ ^ 2 * (((i.factorial : ℝ))⁻¹ * ‖X‖ ^ i) := by
    intro i
    rw [hf]
    have hle : (i.factorial : ℝ) ≤ ((i + 2).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right i 2)
    have hfe := inv_anti₀ (by exact_mod_cast Nat.factorial_pos i) hle
    calc ‖(((i + 2).factorial : ℝ))⁻¹ • X ^ (i + 2)‖
        = (((i + 2).factorial : ℝ))⁻¹ * ‖X ^ (i + 2)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (factorial_inv_nonneg (i + 2))]
      _ ≤ (((i + 2).factorial : ℝ))⁻¹ * ‖X‖ ^ (i + 2) :=
          mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.succ_pos _))
            (factorial_inv_nonneg (i + 2))
      _ ≤ ((i.factorial : ℝ))⁻¹ * ‖X‖ ^ (i + 2) :=
          mul_le_mul_of_nonneg_right hfe (by positivity)
      _ = ‖X‖ ^ 2 * (((i.factorial : ℝ))⁻¹ * ‖X‖ ^ i) := by
          rw [pow_add]
          ac_rfl
  rw [htail]
  exact tsum_of_norm_bounded ((hasSum_exp_real ‖X‖).mul_left (‖X‖ ^ 2)) hterm

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- Telescoping with a common bound: if `‖S‖, ‖T‖ ≤ C` then
`‖S^{m+1} − T^{m+1}‖ ≤ (m + 1) C^m ‖S − T‖`. -/
theorem norm_pow_succ_sub_pow_succ_le {S T : 𝔸} {C : ℝ} (hS : ‖S‖ ≤ C) (hT : ‖T‖ ≤ C)
    (m : ℕ) : ‖S ^ (m + 1) - T ^ (m + 1)‖ ≤ (m + 1) * C ^ m * ‖S - T‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans hS
  induction m with
  | zero => simp
  | succ m ih =>
    have hdecomp : S ^ (m + 1 + 1) - T ^ (m + 1 + 1)
        = (S ^ (m + 1) - T ^ (m + 1)) * S + T ^ (m + 1) * (S - T) := by
      rw [pow_succ S (m + 1), pow_succ T (m + 1), sub_mul, mul_sub]
      abel
    have hTm : ‖T ^ (m + 1)‖ ≤ C ^ (m + 1) :=
      (norm_pow_le' T (Nat.succ_pos m)).trans (pow_le_pow_left₀ (norm_nonneg _) hT _)
    calc ‖S ^ (m + 1 + 1) - T ^ (m + 1 + 1)‖
        ≤ ‖S ^ (m + 1) - T ^ (m + 1)‖ * ‖S‖ + ‖T ^ (m + 1)‖ * ‖S - T‖ := by
          rw [hdecomp]
          exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ((m + 1) * C ^ m * ‖S - T‖) * C + C ^ (m + 1) * ‖S - T‖ := by
          gcongr
      _ = ((m + 1 : ℕ) + 1 : ℝ) * C ^ (m + 1) * ‖S - T‖ := by
          push_cast; ring

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- The telescoping sum `Sⁿ − Tⁿ = Σ_{k < n} Sᵏ (S − T) T^{n−1−k}`, with no commutativity. -/
theorem pow_sub_pow_eq_sum (S T : 𝔸) (n : ℕ) :
    S ^ n - T ^ n = ∑ k ∈ Finset.range n, S ^ k * (S - T) * T ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ k ∈ Finset.range n, S ^ k * (S - T) * T ^ (n - k)
        = (S ^ n - T ^ n) * T := by
      rw [ih, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk := Finset.mem_range.mp hk
      rw [mul_assoc _ (T ^ (n - 1 - k)), ← pow_succ, show n - 1 - k + 1 = n - k by omega]
    rw [hsum, pow_succ S n, pow_succ T n, sub_mul, mul_sub]
    abel

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- Telescoping with a bound on every power: if `‖Sᵏ‖, ‖Tᵏ‖ ≤ M` for all `k < n`, then
`‖Sⁿ − Tⁿ‖ ≤ n M² ‖S − T‖`. -/
theorem norm_pow_sub_pow_le_of_forall {S T : 𝔸} {M : ℝ} (n : ℕ)
    (hS : ∀ k < n, ‖S ^ k‖ ≤ M) (hT : ∀ k < n, ‖T ^ k‖ ≤ M) :
    ‖S ^ n - T ^ n‖ ≤ n * (M * M * ‖S - T‖) := by
  rw [pow_sub_pow_eq_sum]
  calc ‖∑ k ∈ Finset.range n, S ^ k * (S - T) * T ^ (n - 1 - k)‖
      ≤ ∑ k ∈ Finset.range n, ‖S ^ k * (S - T) * T ^ (n - 1 - k)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range n, M * M * ‖S - T‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk := Finset.mem_range.mp hk
        have hM : 0 ≤ M := (norm_nonneg _).trans (hS k hk)
        calc ‖S ^ k * (S - T) * T ^ (n - 1 - k)‖
            ≤ ‖S ^ k‖ * ‖S - T‖ * ‖T ^ (n - 1 - k)‖ :=
              (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                (norm_nonneg _))
          _ ≤ M * ‖S - T‖ * M := by
              gcongr
              · exact hS k hk
              · exact hT _ (by omega)
          _ = M * M * ‖S - T‖ := by ring
    _ = n * (M * M * ‖S - T‖) := by simp

end Zeno
