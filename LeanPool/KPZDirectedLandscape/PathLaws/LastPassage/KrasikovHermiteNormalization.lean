/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.HermiteExtendedFiniteKernel
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic

/-! # Krasikov hermite normalization -/

@[expose] public section

namespace PathLaws

/-- The parity-dependent constant in Krasikov, Theorem 1, for its stated range. -/
noncomputable def krasikovConstant (k : ℕ) (_hk : 6 ≤ k) : ℝ :=
  if Even k then
    (2 * (k : ℝ) * Real.sqrt (4 * (k : ℝ) - 2) * (k.factorial : ℝ)^2) /
      (Real.sqrt (8 * (k : ℝ)^2 - 8 * k + 3) * ((k / 2).factorial : ℝ)^2)
  else
    (Real.sqrt (16 * (k : ℝ)^2 - 16 * k + 6) * (k.factorial : ℝ) *
      ((k - 1).factorial : ℝ)) /
      (Real.sqrt (2 * (k : ℝ) - 1) * ((k / 2).factorial : ℝ)^2)

/-- Krasikov's exponential correction in Theorem 1 is bounded uniformly for
sufficiently large degrees. -/
theorem krasikov_exponential_correction_le (k : ℕ) (hk : 14 ≤ k) :
    Real.exp (15 / 8 * (1 + 12 / (4 * (2 * (k : ℝ)) ^ (1 / 3 : ℝ) - 9))) ≤
      Real.exp (75 / 8) := by
  -- From 2k ≥ 27, the cube root is at least 3.
  have hk' : (14 : ℝ) ≤ k := by exact_mod_cast hk
  have hroot : (3 : ℝ) ≤ (2 * (k : ℝ)) ^ (1 / 3 : ℝ) := by
    have h := Real.rpow_le_rpow (show (0 : ℝ) ≤ 27 by norm_num)
      (show (27 : ℝ) ≤ 2 * k by linarith) (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    have h27 : (27 : ℝ) ^ (1 / 3 : ℝ) = 3 := by
      rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    linarith
  -- The denominator is at least three, so the correction is at most exp(75/8).
  apply Real.exp_le_exp.mpr
  have hd : (3 : ℝ) ≤ 4 * (2 * (k : ℝ)) ^ (1 / 3 : ℝ) - 9 := by linarith
  have hf : 12 / (4 * (2 * (k : ℝ)) ^ (1 / 3 : ℝ) - 9) ≤ 4 := by
    rw [div_le_iff₀ (by linarith : 0 < 4 * (2 * (k : ℝ)) ^ (1 / 3 : ℝ) - 9)]
    linarith
  linarith

/-- Lean derivation of the central factorial-ratio identity from the Stirling
passage between Adler–van Moerbeke (7.7) and (7.8). -/
theorem krasikov_factorial_ratio_stirling (m : ℕ) (hm : 0 < m) :
    ((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2) =
      Stirling.stirlingSeq (2 * m) /
        (Stirling.stirlingSeq m ^ 2 * Real.sqrt (m : ℝ)) := by
  -- Unfold the Stirling factors and simplify the powers and square roots.
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hroot : Real.sqrt (2 * (2 * m : ℕ)) = 2 * Real.sqrt (m : ℝ) := by
    rw [show (2 * (2 * m : ℕ) : ℝ) = 4 * (m : ℝ) by push_cast; ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hpow : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      (2 : ℝ) ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
    rw [show ((2 * m : ℕ) : ℝ) / Real.exp 1 = 2 * ((m : ℝ) / Real.exp 1) by
      push_cast; ring, mul_pow]
  have hs := Real.sq_sqrt hmR.le
  have hs₂ := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * m by positivity)
  unfold Stirling.stirlingSeq
  rw [hroot, hpow]
  simp only [div_pow, mul_pow, hs₂, ← pow_mul, Nat.mul_comm m 2]
  rw [show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by rw [pow_mul]; norm_num]
  field_simp
  nlinarith only [hs]

/-- Lean derivation of the effective central factorial-ratio bound, using the
Stirling passage between Adler–van Moerbeke (7.7) and (7.8). -/
theorem krasikov_factorial_ratio_le (m : ℕ) (hm : 0 < m) :
    ((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2) ≤
      (Stirling.stirlingSeq 1 / Real.pi) / Real.sqrt (m : ℝ) := by
  -- Bound the Stirling numerator from above and its denominator from below.
  have hupper : Stirling.stirlingSeq (2 * m) ≤ Stirling.stirlingSeq 1 := by
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * m ≠ 0)
    rw [hn]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  have hlower : Real.sqrt Real.pi ≤ Stirling.stirlingSeq m :=
    Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hpos : 0 < Stirling.stirlingSeq m := lt_of_lt_of_le (by positivity) hlower
  have hsquare : Real.pi ≤ Stirling.stirlingSeq m ^ 2 := by
    nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi, sq_nonneg
      (Stirling.stirlingSeq m - Real.sqrt Real.pi)]
  have hnum : 0 ≤ Stirling.stirlingSeq (2 * m) := by
    unfold Stirling.stirlingSeq
    positivity
  rw [krasikov_factorial_ratio_stirling m hm]
  have hroot : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
  rw [div_div]
  apply div_le_div₀ (le_trans hnum hupper) hupper (by positivity : 0 < Real.pi * Real.sqrt (m : ℝ))
  exact mul_le_mul_of_nonneg_right hsquare hroot.le

/-- The even-case normalization of the constant from Krasikov, Theorem 1,
derived for the normalization in Adler–van Moerbeke (7.8). -/
theorem krasikov_even_normalization (m : ℕ) (hm : 6 ≤ 2 * m) :
    krasikovConstant (2 * m) hm /
        (2 ^ (2 * m) * ((2 * m).factorial : ℝ) * Real.sqrt Real.pi) =
      ((2 * (2 * m : ℕ) : ℝ) * Real.sqrt (4 * (2 * m : ℕ) - 2) /
        Real.sqrt (8 * ((2 * m : ℕ) : ℝ)^2 - 8 * (2 * m : ℕ) + 3)) *
        (((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ)^2)) /
          Real.sqrt Real.pi := by
  -- Cancel the common factorial and rewrite the even power.
  have he : Even (2 * m) := ⟨m, by omega⟩
  have hp : (2 : ℝ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
  unfold krasikovConstant
  rw [ite_eq_left he, show 2 * m / 2 = m by omega, hp]
  field_simp

/-- The odd-case normalization of the constant from Krasikov, Theorem 1,
derived for the normalization in Adler–van Moerbeke (7.8). -/
theorem krasikov_odd_normalization (m : ℕ) (hm : 6 ≤ 2 * m + 1) :
    krasikovConstant (2 * m + 1) hm /
        (2 ^ (2 * m + 1) * ((2 * m + 1).factorial : ℝ) * Real.sqrt Real.pi) =
      (Real.sqrt (16 * ((2 * m + 1 : ℕ) : ℝ)^2 - 16 * (2 * m + 1 : ℕ) + 6) /
        Real.sqrt (2 * (2 * m + 1 : ℕ) - 1)) *
        (((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ)^2)) /
          (2 * Real.sqrt Real.pi) := by
  -- Cancel the odd factorial and use the preceding even factorial.
  have he : ¬ Even (2 * m + 1) := by simp
  have hp : (2 : ℝ) ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_add, pow_mul]; norm_num; ring
  unfold krasikovConstant
  rw [ite_eq_right he, show (2 * m + 1) / 2 = m by omega,
    show 2 * m + 1 - 1 = 2 * m by omega, hp]
  field_simp

/-- An even-case prefactor estimate derived from Krasikov, Theorem 1, for the
normalization in Adler–van Moerbeke (7.8). -/
theorem krasikov_even_prefactor_le (m : ℕ) (hm : 6 ≤ 2 * m) :
    (2 * (2 * m : ℕ) : ℝ) * Real.sqrt (4 * (2 * m : ℕ) - 2) /
      Real.sqrt (8 * ((2 * m : ℕ) : ℝ)^2 - 8 * (2 * m : ℕ) + 3) ≤
        4 * Real.sqrt (m : ℝ) := by
  -- Both sides are nonnegative, and the denominator is positive.
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have hA : 0 ≤ 4 * ((2 * m : ℕ) : ℝ) - 2 := by push_cast; linarith
  have hB : 0 < 8 * ((2 * m : ℕ) : ℝ)^2 - 8 * (2 * m : ℕ) + 3 := by
    push_cast; nlinarith
  have hroot := Real.sq_sqrt hA
  have hden := Real.sq_sqrt hB.le
  have hmroot := Real.sq_sqrt (show (0 : ℝ) ≤ m by linarith)
  have hp : 0 < Real.sqrt (8 * ((2 * m : ℕ) : ℝ)^2 - 8 * (2 * m : ℕ) + 3) :=
    Real.sqrt_pos.2 hB
  rw [div_le_iff₀ hp]
  -- Square the inequality and compare the resulting polynomials.
  have hs : (2 * (2 * m : ℕ) : ℝ) ^ 2 * (4 * ((2 * m : ℕ) : ℝ) - 2) ≤
      16 * (m : ℝ) * (8 * ((2 * m : ℕ) : ℝ)^2 - 8 * (2 * m : ℕ) + 3) := by
    push_cast
    nlinarith [sq_nonneg ((m : ℝ) - 1), mul_nonneg (show (0 : ℝ) ≤ m by linarith)
      (sq_nonneg ((m : ℝ) - 1))]
  have hn : 0 ≤ (2 * (2 * m : ℕ) : ℝ) * Real.sqrt (4 * (2 * m : ℕ) - 2) := by positivity
  have hn' : 0 ≤ 4 * Real.sqrt (m : ℝ) *
      Real.sqrt (8 * ((2 * m : ℕ) : ℝ)^2 - 8 * (2 * m : ℕ) + 3) := by positivity
  nlinarith [sq_nonneg ((2 * (2 * m : ℕ) : ℝ) * Real.sqrt (4 * (2 * m : ℕ) - 2) -
    4 * Real.sqrt (m : ℝ) * Real.sqrt (8 * ((2 * m : ℕ) : ℝ)^2 - 8 * (2 * m : ℕ) + 3))]

/-- An odd-case prefactor estimate derived from Krasikov, Theorem 1, for the
normalization in Adler–van Moerbeke (7.8). -/
theorem krasikov_odd_prefactor_le (m : ℕ) (hm : 6 ≤ 2 * m + 1) :
    Real.sqrt (16 * ((2 * m + 1 : ℕ) : ℝ)^2 - 16 * (2 * m + 1 : ℕ) + 6) /
      Real.sqrt (2 * (2 * m + 1 : ℕ) - 1) ≤ 8 * Real.sqrt (m : ℝ) := by
  -- Both sides are nonnegative, and the denominator is positive.
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have hA : 0 ≤ 16 * ((2 * m + 1 : ℕ) : ℝ)^2 - 16 * (2 * m + 1 : ℕ) + 6 := by
    push_cast; nlinarith
  have hB : 0 < 2 * ((2 * m + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hroot := Real.sq_sqrt hA
  have hden := Real.sq_sqrt hB.le
  have hmroot := Real.sq_sqrt (show (0 : ℝ) ≤ m by linarith)
  rw [div_le_iff₀ (Real.sqrt_pos.2 hB)]
  -- Square the inequality and compare the resulting polynomials.
  have hs : 16 * ((2 * m + 1 : ℕ) : ℝ)^2 - 16 * (2 * m + 1 : ℕ) + 6 ≤
      64 * (m : ℝ) * (2 * ((2 * m + 1 : ℕ) : ℝ) - 1) := by
    push_cast; nlinarith
  have hn := Real.sqrt_nonneg (16 * ((2 * m + 1 : ℕ) : ℝ)^2 - 16 * (2 * m + 1 : ℕ) + 6)
  have hn' : 0 ≤ 8 * Real.sqrt (m : ℝ) * Real.sqrt (2 * (2 * m + 1 : ℕ) - 1) := by positivity
  nlinarith [sq_nonneg (Real.sqrt (16 * ((2 * m + 1 : ℕ) : ℝ)^2 - 16 * (2 * m + 1 : ℕ) + 6) -
    8 * Real.sqrt (m : ℝ) * Real.sqrt (2 * (2 * m + 1 : ℕ) - 1))]

/-- The combined even and odd normalization estimate derived from Krasikov,
Theorem 1, for the normalization in Adler–van Moerbeke (7.8). -/
theorem krasikov_normalized_constant_le (k : ℕ) (hk : 6 ≤ k) :
    krasikovConstant k hk / (2 ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi) ≤
      4 * (Stirling.stirlingSeq 1 / Real.pi) / Real.sqrt Real.pi := by
  -- The Stirling bound has a positive coefficient.
  have hc : 0 ≤ Stirling.stirlingSeq 1 / Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    unfold Stirling.stirlingSeq
    positivity
  have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  -- In either parity, the square-root growth cancels the inverse-root ratio.
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨m, hmEq⟩ := he
    have hkEq : k = 2 * m := by omega
    cases hkEq
    have hm : 0 < m := by omega
    have hr : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have hf := krasikov_factorial_ratio_le m hm
    have hq := krasikov_even_prefactor_le m hk
    have hprod := mul_le_mul hq hf (by positivity) (by positivity : 0 ≤ 4 * Real.sqrt (m : ℝ))
    rw [krasikov_even_normalization]
    apply div_le_div_of_nonneg_right _ hp.le
    calc
      _ ≤ (4 * Real.sqrt (m : ℝ)) * ((Stirling.stirlingSeq 1 / Real.pi) / Real.sqrt (m : ℝ))
        := hprod
      _ = 4 * (Stirling.stirlingSeq 1 / Real.pi) := by field_simp
  · obtain ⟨m, hmEq⟩ := ho
    have hkEq : k = 2 * m + 1 := by omega
    cases hkEq
    have hm : 0 < m := by omega
    have hr : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have hf := krasikov_factorial_ratio_le m hm
    have hq := krasikov_odd_prefactor_le m hk
    have hprod := mul_le_mul hq hf (by positivity)
      (by positivity : 0 ≤ 8 * Real.sqrt (m : ℝ))
    rw [krasikov_odd_normalization]
    have hs : (8 * Real.sqrt (m : ℝ)) *
        ((Stirling.stirlingSeq 1 / Real.pi) / Real.sqrt (m : ℝ)) =
          8 * (Stirling.stirlingSeq 1 / Real.pi) := by field_simp
    rw [hs] at hprod
    apply (div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt Real.pi)).2
    have := (div_le_iff₀ hp).1 (le_refl (4 * (Stirling.stirlingSeq 1 / Real.pi) / Real.sqrt
      Real.pi))
    nlinarith

/-- The combined normalization and exponential-correction estimate derived
from Krasikov, Theorem 1, for the normalization in Adler–van Moerbeke (7.8). -/
theorem krasikov_normalized_corrected_le (k : ℕ) (hk : 14 ≤ k) :
    (krasikovConstant k (by omega) / (2 ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi)) *
      Real.exp (15 / 8 * (1 + 12 / (4 * (2 * (k : ℝ)) ^ (1 / 3 : ℝ) - 9))) ≤
    (4 * (Stirling.stirlingSeq 1 / Real.pi) / Real.sqrt Real.pi) * Real.exp (75 / 8) := by
  -- Multiply the uniform parity estimate by the eventual correction estimate.
  have hc : 0 ≤ Stirling.stirlingSeq 1 / Real.pi := by
    apply div_nonneg _ Real.pi_pos.le
    unfold Stirling.stirlingSeq
    positivity
  exact mul_le_mul (krasikov_normalized_constant_le k (by omega))
    (krasikov_exponential_correction_le k hk) (Real.exp_pos _).le (by positivity)

/-- The upper envelope of Krasikov, Theorem 1, gives the uniform mode decay
used in Adler–van Moerbeke (7.7)–(7.8). The polynomial estimate is an explicit
input. -/
theorem hermiteMode_bound_of_krasikov
    (henvelope : ∀ (k : ℕ) (hk : 6 ≤ k) (x : ℝ),
      (2 * (k : ℝ)) ^ (1 / 6 : ℝ) * (physicistsHermite k x ^ 2 * Real.exp (-x ^ 2)) ≤
        (2 / 3) * krasikovConstant k hk *
          Real.exp (15 / 8 * (1 + 12 / (4 * (2 * (k : ℝ)) ^ (1 / 3 : ℝ) - 9)))) :
    ∃ C > 0, ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x : ℝ,
      |hermiteMode k x| ≤ C * (k : ℝ) ^ (-(1 / 12) : ℝ) := by
  -- Collect the uniform prefactors and reserve the coordinate scaling for the end.
  let B := (4 * (Stirling.stirlingSeq 1 / Real.pi) / Real.sqrt Real.pi) * Real.exp (75 / 8)
  let A := (2 / 3 : ℝ) * (2 : ℝ) ^ (-(1 / 6) : ℝ) * B
  have hB : 0 < B := by
    dsimp [B, Stirling.stirlingSeq]
    positivity
  have hA : 0 < A := by dsimp only [A]; positivity
  have hscale : 0 < Real.sqrt (Real.sqrt 2) := by positivity
  refine ⟨Real.sqrt A / Real.sqrt (Real.sqrt 2), by positivity, 14, ?_⟩
  intro k hk x
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let y := x / Real.sqrt 2
  let D : ℝ := 2 ^ k * (k.factorial : ℝ) * Real.sqrt Real.pi
  let E := Real.exp (15 / 8 * (1 + 12 / (4 * (2 * (k : ℝ)) ^ (1 / 3 : ℝ) - 9)))
  have hD : 0 < D := by dsimp only [D]; positivity
  have hroot : 0 < (2 * (k : ℝ)) ^ (1 / 6 : ℝ) := by positivity
  -- Square the physicists' normalization to recover the polynomial and its Gaussian weight.
  have hsquare : physicistsHermiteMode k y ^ 2 =
      (physicistsHermite k y ^ 2 * Real.exp (-y ^ 2)) / D := by
    have hexp : Real.exp (-(y ^ 2 / 2)) ^ 2 = Real.exp (-y ^ 2) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    unfold physicistsHermiteMode
    simp only [div_pow, mul_pow, hexp]
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k.factorial),
      Real.sq_sqrt (Real.sqrt_nonneg Real.pi)]
  -- Divide the source envelope by the positive power and factorial normalization.
  have hraw : physicistsHermite k y ^ 2 * Real.exp (-y ^ 2) ≤
      (2 / 3) * krasikovConstant k (by omega) * E / (2 * (k : ℝ)) ^ (1 / 6 : ℝ) := by
    apply (le_div_iff₀ hroot).2
    rw [mul_comm]
    exact henvelope k (by omega) y
  have hinverse : ((2 * (k : ℝ)) ^ (1 / 6 : ℝ))⁻¹ =
      (2 : ℝ) ^ (-(1 / 6) : ℝ) * (k : ℝ) ^ (-(1 / 6) : ℝ) := by
    rw [← Real.rpow_neg (by positivity), Real.mul_rpow (by norm_num) hkpos.le]
  have hbound : physicistsHermiteMode k y ^ 2 ≤ A * (k : ℝ) ^ (-(1 / 6) : ℝ) := by
    calc
      physicistsHermiteMode k y ^ 2 = _ := hsquare
      _ ≤ ((2 / 3) * krasikovConstant k (by omega) * E /
          (2 * (k : ℝ)) ^ (1 / 6 : ℝ)) / D :=
        div_le_div_of_nonneg_right hraw hD.le
      _ = ((2 / 3) * (2 : ℝ) ^ (-(1 / 6) : ℝ) * (k : ℝ) ^ (-(1 / 6) : ℝ)) *
          (krasikovConstant k (by omega) / D * E) := by
        simp only [div_eq_mul_inv] at hinverse ⊢
        rw [hinverse]
        ring
      _ ≤ ((2 / 3) * (2 : ℝ) ^ (-(1 / 6) : ℝ) * (k : ℝ) ^ (-(1 / 6) : ℝ)) * B :=
        mul_le_mul_of_nonneg_left (krasikov_normalized_corrected_le k hk) (by positivity)
      _ = _ := by dsimp only [A]; ring
  -- Taking square roots changes the degree exponent from −1/6 to −1/12.
  have hpower : Real.sqrt ((k : ℝ) ^ (-(1 / 6) : ℝ)) =
      (k : ℝ) ^ (-(1 / 12) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hkpos.le]
    norm_num
  have habs := Real.sqrt_le_sqrt hbound
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul hA.le, hpower] at habs
  -- Transfer the bound to the unit-variance coordinate through the accepted scaling.
  have hy : Real.sqrt 2 * y = x := by dsimp only [y]; field_simp
  rw [physicistsHermiteMode_eq_scaled, hy, abs_mul, abs_of_pos hscale] at habs
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hscale).2 (by simpa only [mul_comm] using habs)

end PathLaws
