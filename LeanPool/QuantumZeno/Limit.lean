/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import LeanPool.QuantumZeno.Basic
public import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# The Zeno product formula in a Banach algebra

For an idempotent `P` and any `A` in a complete normed algebra over `ℝ` with `‖1‖ = 1`,

  `(P exp(A/n) P)ⁿ → exp(PAP) P`.

Put `X = P exp(A/n) P`, `B = PAP` and `Y = P exp(B/n) P`.

* `B` commutes with `P`, so `Y = exp(B/n) P` and `Yⁿ = exp(B) P` (`pow_corner_step`).
* `X − Y = P(exp(A/n) − 1 − A/n)P − P(exp(B/n) − 1 − B/n)P`, since `P(A/n)P = B/n = P(B/n)P`
  (`corner_step_sub`); both remainders are `O(1/n²)`.
* The powers of `X` stay bounded for `k ≤ n` (`norm_pow_corner_step_le`): with
  `W = 1 + (exp(A/n) − 1)P` one has `X^{k+1} = P W^{k+1}`, and `‖exp(A/n) − 1‖ = O(1/n)`.
  The same applies to `Y`, which is the same construction with `B` in place of `A`.
* Telescoping then gives `‖Xⁿ − Yⁿ‖ = O(1/n)` (`zeno_limit`).

When `‖P‖ ≤ 1` the step factors have norm at most `e^{‖A‖/n}` and the telescoping gives the
explicit rate `2‖A‖² e^{‖A‖} / n` (`norm_zeno_sub_le`).
-/

@[expose] public section

open NormedSpace Filter Topology

namespace Zeno

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸]

section Algebra

variable {P : 𝔸} (hP : IsIdempotentElem P)
include hP

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- `P` commutes with its corner `PAP`. -/
theorem commute_corner (A : 𝔸) : Commute P (P * A * P) := by
  have h1 : P * (P * A * P) = P * A * P := by rw [← mul_assoc, ← mul_assoc, hP.eq]
  have h2 : P * A * P * P = P * A * P := by rw [mul_assoc (P * A), hP.eq]
  exact h1.trans h2.symm

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- `P (PAP) P = PAP`. -/
theorem corner_corner (A : 𝔸) : P * (P * A * P) * P = P * A * P := by
  have h : P * (P * A * P) * P = (P * P) * A * (P * P) := by simp only [mul_assoc]
  rw [h, hP.eq]

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- The corner step for `B = PAP` is `exp(cB) P`. -/
theorem corner_step_corner (A : 𝔸) (c : ℝ) :
    P * exp (c • (P * A * P)) * P = exp (c • (P * A * P)) * P := by
  have hc : Commute P (exp (c • (P * A * P))) :=
    ((commute_corner hP A).smul_right c).exp_right
  rw [hc.eq, mul_assoc, hP.eq]

omit [NormOneClass 𝔸] in
/-- `(P exp(B/n) P)ⁿ = exp(B) P` for `B = PAP` and `n ≥ 1`. -/
theorem pow_corner_step (A : 𝔸) {n : ℕ} (hn : 1 ≤ n) :
    (P * exp ((n : ℝ)⁻¹ • (P * A * P)) * P) ^ n = exp (P * A * P) * P := by
  have hc : Commute (exp ((n : ℝ)⁻¹ • (P * A * P))) P :=
    (((commute_corner hP A).smul_right _).exp_right).symm
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  rw [corner_step_corner hP, hc.mul_pow, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ hnpos.ne', one_smul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hP.pow_succ_eq]

omit [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- One step of the difference: the first-order terms cancel,
`P E P − P F P = P(E − 1 − cA)P − P(F − 1 − cB)P` for `E = exp(cA)`, `F = exp(cB)`, `B = PAP`. -/
theorem corner_step_sub (A E F : 𝔸) (c : ℝ) :
    P * E * P - P * F * P
      = P * (E - 1 - c • A) * P - P * (F - 1 - c • (P * A * P)) * P := by
  have hA : P * (c • A) * P = c • (P * A * P) := by rw [mul_smul_comm, smul_mul_assoc]
  have hB : P * (c • (P * A * P)) * P = c • (P * A * P) := by
    rw [mul_smul_comm, smul_mul_assoc, corner_corner hP]
  simp only [mul_sub, sub_mul, mul_one, hP.eq, hA, hB]
  abel

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] in
/-- `X = P E P` factors as `P W` with `W = 1 + (E − 1) P`, and `X^{k+1} = P W^{k+1}`. -/
theorem pow_succ_corner (E : 𝔸) (k : ℕ) :
    (P * E * P) ^ (k + 1) = P * (1 + (E - 1) * P) ^ (k + 1) := by
  set W := 1 + (E - 1) * P with hW
  have hX : P * E * P = P * W := by
    rw [hW, mul_add, mul_one, ← mul_assoc, mul_sub, mul_one, sub_mul, hP.eq]
    abel
  have hPWP : P * W * P = P * W := by
    rw [← hX, mul_assoc (P * E), hP.eq]
  rw [hX]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ih, ← mul_assoc, hPWP, mul_assoc, ← pow_succ']

end Algebra

omit [NormOneClass 𝔸] in
/-- `‖exp X − 1‖ ≤ ‖X‖ (‖X‖ e^{‖X‖} + 1)`. -/
theorem norm_exp_sub_one_le (X : 𝔸) : ‖exp X - 1‖ ≤ ‖X‖ * (‖X‖ * Real.exp ‖X‖ + 1) := by
  calc ‖exp X - 1‖ = ‖(exp X - 1 - X) + X‖ := by rw [sub_add_cancel]
    _ ≤ ‖exp X - 1 - X‖ + ‖X‖ := norm_add_le _ _
    _ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ + ‖X‖ := by gcongr; exact norm_exp_sub_one_sub_le X
    _ = ‖X‖ * (‖X‖ * Real.exp ‖X‖ + 1) := by ring

/-- The bound on the powers of the step: `K(A, P) = 1 + ‖P‖ exp(‖A‖ ‖P‖ (‖A‖ e^{‖A‖} + 1))`. -/
noncomputable def powBound (A P : 𝔸) : ℝ :=
  1 + ‖P‖ * Real.exp (‖A‖ * ‖P‖ * (‖A‖ * Real.exp ‖A‖ + 1))

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [NormOneClass 𝔸] in
theorem one_le_powBound (A P : 𝔸) : 1 ≤ powBound A P := by
  unfold powBound
  have : 0 ≤ ‖P‖ * Real.exp (‖A‖ * ‖P‖ * (‖A‖ * Real.exp ‖A‖ + 1)) := by positivity
  linarith

/-- The powers `(P exp(A/n) P)^k` with `k ≤ n` are bounded by `powBound A P`, for any
idempotent `P`. -/
theorem norm_pow_corner_step_le {P : 𝔸} (hP : IsIdempotentElem P) (A : 𝔸) {n : ℕ} (hn : 1 ≤ n)
    {k : ℕ} (hk : k ≤ n) :
    ‖(P * exp ((n : ℝ)⁻¹ • A) * P) ^ k‖ ≤ powBound A P := by
  rcases k with _ | k
  · simp [one_le_powBound]
  set a := ‖A‖ with ha
  set p := ‖P‖ with hp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hninv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hninv1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  have hnorm : ‖(n : ℝ)⁻¹ • A‖ = (n : ℝ)⁻¹ * a := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hninv]
  -- `z = ‖exp(A/n) − 1‖ ≤ (a/n)(a e^a + 1)`
  set z := ‖exp ((n : ℝ)⁻¹ • A) - 1‖ with hz
  have hz_le : z ≤ (n : ℝ)⁻¹ * (a * (a * Real.exp a + 1)) := by
    have h := norm_exp_sub_one_le ((n : ℝ)⁻¹ • A)
    rw [hnorm] at h
    refine h.trans ?_
    have ha0 : 0 ≤ a := norm_nonneg _
    have h1 : (n : ℝ)⁻¹ * a ≤ a := by nlinarith
    have h2 : Real.exp ((n : ℝ)⁻¹ * a) ≤ Real.exp a := Real.exp_le_exp.mpr h1
    calc (n : ℝ)⁻¹ * a * ((n : ℝ)⁻¹ * a * Real.exp ((n : ℝ)⁻¹ * a) + 1)
        ≤ (n : ℝ)⁻¹ * a * (a * Real.exp a + 1) := by gcongr
      _ = (n : ℝ)⁻¹ * (a * (a * Real.exp a + 1)) := by ring
  have hW : ‖1 + (exp ((n : ℝ)⁻¹ • A) - 1) * P‖ ≤ 1 + z * p :=
    (norm_add_le _ _).trans (by rw [norm_one]; gcongr; exact norm_mul_le _ _)
  have hz0 : 0 ≤ z := norm_nonneg _
  have hp0 : 0 ≤ p := norm_nonneg _
  have hexp : (1 + z * p) ^ (k + 1) ≤ Real.exp (a * p * (a * Real.exp a + 1)) := by
    calc (1 + z * p) ^ (k + 1) ≤ Real.exp (z * p) ^ (k + 1) := by
          gcongr
          linarith [Real.add_one_le_exp (z * p)]
      _ = Real.exp ((k + 1 : ℕ) * (z * p)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (n * ((n : ℝ)⁻¹ * (a * (a * Real.exp a + 1)) * p)) := by
          refine Real.exp_le_exp.mpr ?_
          have hk' : ((k + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hk
          have : z * p ≤ (n : ℝ)⁻¹ * (a * (a * Real.exp a + 1)) * p := by gcongr
          calc ((k + 1 : ℕ) : ℝ) * (z * p) ≤ n * (z * p) := by gcongr
            _ ≤ n * ((n : ℝ)⁻¹ * (a * (a * Real.exp a + 1)) * p) := by gcongr
      _ = Real.exp (a * p * (a * Real.exp a + 1)) := by
          congr 1; field_simp
  rw [pow_succ_corner hP]
  calc ‖P * (1 + (exp ((n : ℝ)⁻¹ • A) - 1) * P) ^ (k + 1)‖
      ≤ p * ‖1 + (exp ((n : ℝ)⁻¹ • A) - 1) * P‖ ^ (k + 1) :=
        (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le' _ (Nat.succ_pos k))
    _ ≤ p * (1 + z * p) ^ (k + 1) := by gcongr
    _ ≤ p * Real.exp (a * p * (a * Real.exp a + 1)) := by gcongr
    _ ≤ powBound A P := by unfold powBound; linarith

omit [NormOneClass 𝔸] in
/-- The remainder at step `n`: `‖exp(X/n) − 1 − X/n‖ ≤ ‖X‖² e^{‖X‖} / n²` for `n ≥ 1`. -/
theorem norm_remainder_le (X : 𝔸) {n : ℕ} (hn : 1 ≤ n) :
    ‖exp ((n : ℝ)⁻¹ • X) - 1 - (n : ℝ)⁻¹ • X‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ / n ^ 2 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hninv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hnorm : ‖(n : ℝ)⁻¹ • X‖ = (n : ℝ)⁻¹ * ‖X‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hninv]
  refine (norm_exp_sub_one_sub_le _).trans ?_
  rw [hnorm]
  have hx0 : 0 ≤ ‖X‖ := norm_nonneg _
  have h1 : (n : ℝ)⁻¹ * ‖X‖ ≤ ‖X‖ := by
    have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    nlinarith
  calc ((n : ℝ)⁻¹ * ‖X‖) ^ 2 * Real.exp ((n : ℝ)⁻¹ * ‖X‖)
      ≤ ((n : ℝ)⁻¹ * ‖X‖) ^ 2 * Real.exp ‖X‖ := by gcongr
    _ = ‖X‖ ^ 2 * Real.exp ‖X‖ / n ^ 2 := by field_simp

/-- **The Zeno product formula.** For any idempotent `P` and any `A`,
`(P exp(A/n) P)ⁿ → exp(PAP) P`. -/
theorem zeno_limit (P A : 𝔸) (hP : IsIdempotentElem P) :
    Tendsto (fun n : ℕ => (P * exp ((n : ℝ)⁻¹ • A) * P) ^ n) atTop
      (𝓝 (exp (P * A * P) * P)) := by
  set B := P * A * P with hB
  set M := powBound A P + powBound B P with hM
  set D := ‖P‖ * ‖P‖ * (‖A‖ ^ 2 * Real.exp ‖A‖ + ‖B‖ ^ 2 * Real.exp ‖B‖) with hD
  have hbound : ∀ n : ℕ, 1 ≤ n →
      ‖(P * exp ((n : ℝ)⁻¹ • A) * P) ^ n - exp B * P‖ ≤ (n : ℝ)⁻¹ * (M * M * D) := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hKA := one_le_powBound A P
    have hKB := one_le_powBound B P
    rw [← pow_corner_step hP A hn]
    have htel := norm_pow_sub_pow_le_of_forall (S := P * exp ((n : ℝ)⁻¹ • A) * P)
      (T := P * exp ((n : ℝ)⁻¹ • B) * P) (M := M) n
      (fun k hk => (norm_pow_corner_step_le hP A hn hk.le).trans (by linarith))
      (fun k hk => (norm_pow_corner_step_le hP B hn hk.le).trans (by linarith))
    refine htel.trans ?_
    have hstep : ‖P * exp ((n : ℝ)⁻¹ • A) * P - P * exp ((n : ℝ)⁻¹ • B) * P‖ ≤ D / n ^ 2 := by
      rw [corner_step_sub hP A _ _ ((n : ℝ)⁻¹)]
      have hRA := norm_remainder_le A hn
      have hRB := norm_remainder_le B hn
      calc ‖P * (exp ((n : ℝ)⁻¹ • A) - 1 - (n : ℝ)⁻¹ • A) * P
            - P * (exp ((n : ℝ)⁻¹ • B) - 1 - (n : ℝ)⁻¹ • B) * P‖
          ≤ ‖P‖ * ‖exp ((n : ℝ)⁻¹ • A) - 1 - (n : ℝ)⁻¹ • A‖ * ‖P‖
            + ‖P‖ * ‖exp ((n : ℝ)⁻¹ • B) - 1 - (n : ℝ)⁻¹ • B‖ * ‖P‖ := by
            refine (norm_sub_le _ _).trans (add_le_add ?_ ?_) <;>
              exact (norm_mul_le _ _).trans
                (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ ‖P‖ * (‖A‖ ^ 2 * Real.exp ‖A‖ / n ^ 2) * ‖P‖
            + ‖P‖ * (‖B‖ ^ 2 * Real.exp ‖B‖ / n ^ 2) * ‖P‖ := by gcongr
        _ = D / n ^ 2 := by rw [hD]; ring
    have hM0 : 0 ≤ M * M := by positivity
    calc (n : ℝ) * (M * M * ‖P * exp ((n : ℝ)⁻¹ • A) * P - P * exp ((n : ℝ)⁻¹ • B) * P‖)
        ≤ n * (M * M * (D / n ^ 2)) := by gcongr
      _ = (n : ℝ)⁻¹ * (M * M * D) := by field_simp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * (M * M * D)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (M * M * D)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hbound n hn

/-- **The explicit rate**, when `‖P‖ ≤ 1` (for example an orthogonal projection in a
C*-algebra): `‖(P exp(A/n) P)ⁿ − exp(PAP) P‖ ≤ 2‖A‖² e^{‖A‖} / n` for `n ≥ 1`. -/
theorem norm_zeno_sub_le (P A : 𝔸) (hP : IsIdempotentElem P) (hP1 : ‖P‖ ≤ 1) (n : ℕ)
    (hn : 1 ≤ n) :
    ‖(P * exp ((n : ℝ)⁻¹ • A) * P) ^ n - exp (P * A * P) * P‖
      ≤ 2 * ‖A‖ ^ 2 * Real.exp ‖A‖ / n := by
  set B := P * A * P with hB
  set a := ‖A‖ with ha
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hninv : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
  have hp0 : 0 ≤ ‖P‖ := norm_nonneg _
  have hBa : ‖B‖ ≤ a := by
    calc ‖B‖ ≤ ‖P‖ * ‖A‖ * ‖P‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) hp0)
      _ ≤ 1 * a * 1 := by gcongr
      _ = a := by ring
  have hcorner : ∀ X : 𝔸, ‖P * X * P‖ ≤ ‖X‖ := fun X =>
    calc ‖P * X * P‖ ≤ ‖P‖ * ‖X‖ * ‖P‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) hp0)
      _ ≤ 1 * ‖X‖ * 1 := by gcongr
      _ = ‖X‖ := by ring
  set C := Real.exp ((n : ℝ)⁻¹ * a) with hC
  have hexpn : ∀ X : 𝔸, ‖X‖ ≤ a → ‖P * exp ((n : ℝ)⁻¹ • X) * P‖ ≤ C := fun X hX =>
    (hcorner _).trans ((TauCeti.norm_exp_smul_le (by simp) X _).trans (Real.exp_le_exp.mpr (by
      rw [Real.norm_eq_abs, abs_of_nonneg hninv, mul_comm]
      exact mul_le_mul_of_nonneg_left hX hninv)))
  have hrem : ∀ X : 𝔸, ‖X‖ ≤ a →
      ‖exp ((n : ℝ)⁻¹ • X) - 1 - (n : ℝ)⁻¹ • X‖ ≤ a ^ 2 / n ^ 2 * C := fun X hX => by
    refine (norm_exp_sub_one_sub_le _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hninv, hC]
    have hX0 : 0 ≤ ‖X‖ := norm_nonneg _
    calc ((n : ℝ)⁻¹ * ‖X‖) ^ 2 * Real.exp ((n : ℝ)⁻¹ * ‖X‖)
        ≤ ((n : ℝ)⁻¹ * a) ^ 2 * Real.exp ((n : ℝ)⁻¹ * a) := by gcongr
      _ = a ^ 2 / n ^ 2 * Real.exp ((n : ℝ)⁻¹ * a) := by field_simp
  have hstep : ‖P * exp ((n : ℝ)⁻¹ • A) * P - P * exp ((n : ℝ)⁻¹ • B) * P‖
      ≤ 2 * (a ^ 2 / n ^ 2 * C) := by
    rw [corner_step_sub hP A _ _ ((n : ℝ)⁻¹)]
    calc ‖P * (exp ((n : ℝ)⁻¹ • A) - 1 - (n : ℝ)⁻¹ • A) * P
          - P * (exp ((n : ℝ)⁻¹ • B) - 1 - (n : ℝ)⁻¹ • B) * P‖
        ≤ ‖exp ((n : ℝ)⁻¹ • A) - 1 - (n : ℝ)⁻¹ • A‖
          + ‖exp ((n : ℝ)⁻¹ • B) - 1 - (n : ℝ)⁻¹ • B‖ :=
          (norm_sub_le _ _).trans (add_le_add (hcorner _) (hcorner _))
      _ ≤ a ^ 2 / n ^ 2 * C + a ^ 2 / n ^ 2 * C := add_le_add (hrem A le_rfl) (hrem B hBa)
      _ = 2 * (a ^ 2 / n ^ 2 * C) := by ring
  have hCn : C ^ n = Real.exp a := by
    rw [hC, ← Real.exp_nat_mul]
    congr 1
    field_simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← pow_corner_step hP A hn]
  have htel := norm_pow_succ_sub_pow_succ_le (hexpn A le_rfl) (hexpn B hBa) m
  refine htel.trans ?_
  rw [pow_succ] at hCn
  calc ((m : ℝ) + 1) * C ^ m * ‖P * exp (((m + 1 : ℕ) : ℝ)⁻¹ • A) * P
        - P * exp (((m + 1 : ℕ) : ℝ)⁻¹ • B) * P‖
      ≤ ((m : ℝ) + 1) * C ^ m * (2 * (a ^ 2 / ((m + 1 : ℕ) : ℝ) ^ 2 * C)) := by gcongr
    _ = 2 * a ^ 2 * (C ^ m * C) / ((m + 1 : ℕ) : ℝ) := by push_cast; field_simp
    _ = 2 * a ^ 2 * Real.exp a / ((m + 1 : ℕ) : ℝ) := by rw [hCn]

end Zeno
