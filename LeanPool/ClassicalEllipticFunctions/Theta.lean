/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Jacobi's odd theta function

For `Im τ > 0` let
`θ₁(z | τ) = i Σ_{n ∈ ℤ} (−1)ⁿ e^{iπ(n − ½)²τ + iπ(2n − 1)z}
  = 2 Σ_{n ≥ 0} (−1)ⁿ e^{iπ(n + ½)²τ} sin (2n + 1)πz`,
Jacobi's odd theta function, written in the variable `πz` (the `θ₁(πz | τ)` of Whittaker–Watson).
Through Mathlib's `jacobiTheta₂`, `θ₁(z | τ) = i e^{iπτ/4 − iπz} θ(z + ½ − τ/2 | τ)`.

## Main results

* `jacobiTheta₁_add_one`, `jacobiTheta₁_add_mul_τ`, `jacobiTheta₁_neg`, `jacobiTheta₁_τ_add_one`:
  `θ₁(z + 1) = −θ₁(z)`, `θ₁(z + τ) = −e^{−iπτ − 2iπz} θ₁(z)`, `θ₁` is odd in `z`, and
  `θ₁(z | τ + 1) = e^{iπ/4} θ₁(z | τ)`;
* `jacobiTheta₁_int_add_int_mul`: `θ₁` vanishes at every point `m + nτ`;
* `jacobiTheta₁_eq_jacobiTheta₂`: the expression through `jacobiTheta₂`;
* `hasSum_jacobiTheta₁_sin`: the sine series;
* `jacobiTheta₁_transformation`: Jacobi's imaginary transformation
  `θ₁(z | τ) = i √(i/τ) e^{−iπz²/τ} θ₁(z/τ | −1/τ)`;
* `hasSum_deriv_jacobiTheta₁_cos`: the cosine series of `∂θ₁/∂z`;
* `deriv_jacobiTheta₁_zero_transformation`:
  `θ₁'(0 | τ) = (i/τ) √(i/τ) θ₁'(0 | −1/τ)`;
* `jacobi_identity_odd_squares`: for `Re T > 0`,
  `Σ_{n ≥ 0} (−1)ⁿ (2n + 1) e^{−π(n + ½)²T} = T^{−3/2} Σ_{n ≥ 0} (−1)ⁿ (2n + 1) e^{−π(n + ½)²/T}`.

Square roots are principal: `Re (i/τ) > 0` for `Im τ > 0`.
-/

@[expose] public section

namespace LeanPool.ClassicalEllipticFunctions

open Complex
open scoped Real

/-- The term `(−1)ⁿ e^{iπ(n − ½)²τ + iπ(2n − 1)z}` of `θ₁`. -/
noncomputable def jacobiTheta₁Term (z τ : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * exp ((n - 1 / 2) ^ 2 * I * π * τ + (2 * n - 1) * I * π * z)

/-- Jacobi's odd theta function `θ₁(z | τ) = i Σ (−1)ⁿ e^{iπ(n − ½)²τ + iπ(2n − 1)z}`. -/
noncomputable def jacobiTheta₁ (z τ : ℂ) : ℂ := I * ∑' n : ℤ, jacobiTheta₁Term z τ n

theorem exp_odd_mul_pi_I (n : ℤ) : exp ((2 * n - 1) * I * π) = -1 := by
  rw [show (2 * (n : ℂ) - 1) * I * π = n * (2 * π * I) - π * I by ring, exp_sub,
    exp_int_mul_two_pi_mul_I, exp_pi_mul_I]
  ring

/-- `θ₁(z + 1 | τ) = −θ₁(z | τ)`. -/
theorem jacobiTheta₁_add_one (z τ : ℂ) : jacobiTheta₁ (z + 1) τ = -jacobiTheta₁ z τ := by
  have h : ∀ n, jacobiTheta₁Term (z + 1) τ n = -jacobiTheta₁Term z τ n := by
    intro n
    simp only [jacobiTheta₁Term]
    rw [show (n - 1 / 2 : ℂ) ^ 2 * I * π * τ + (2 * n - 1) * I * π * (z + 1) =
      ((n - 1 / 2) ^ 2 * I * π * τ + (2 * n - 1) * I * π * z) + (2 * n - 1) * I * π by ring,
      exp_add, exp_odd_mul_pi_I]
    ring
  simp only [jacobiTheta₁, h, tsum_neg]
  ring

/-- `θ₁(z + 2 | τ) = θ₁(z | τ)`. -/
theorem jacobiTheta₁_add_two (z τ : ℂ) : jacobiTheta₁ (z + 2) τ = jacobiTheta₁ z τ := by
  rw [show z + 2 = z + 1 + 1 by ring, jacobiTheta₁_add_one, jacobiTheta₁_add_one, neg_neg]

/-- `θ₁(z + τ | τ) = −e^{−iπτ − 2iπz} θ₁(z | τ)`. -/
theorem jacobiTheta₁_add_mul_τ (z τ : ℂ) :
    jacobiTheta₁ (z + τ) τ = -exp (-I * π * τ - 2 * I * π * z) * jacobiTheta₁ z τ := by
  have h : ∀ n : ℤ, jacobiTheta₁Term (z + τ) τ n =
      -exp (-I * π * τ - 2 * I * π * z) * jacobiTheta₁Term z τ (n + 1) := by
    intro n
    simp only [jacobiTheta₁Term]
    rw [zpow_add_one₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have e : ((n : ℂ) - 1 / 2) ^ 2 * I * π * τ + (2 * n - 1) * I * π * (z + τ) =
        (-I * π * τ - 2 * I * π * z) +
          ((((n + 1 : ℤ) : ℂ) - 1 / 2) ^ 2 * I * π * τ +
            (2 * ((n + 1 : ℤ) : ℂ) - 1) * I * π * z) := by
      push_cast; ring
    rw [e, exp_add]
    ring
  have hs : ∑' n : ℤ, jacobiTheta₁Term z τ (n + 1) = ∑' n : ℤ, jacobiTheta₁Term z τ n :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (jacobiTheta₁Term z τ)
  simp only [jacobiTheta₁, h, tsum_mul_left, hs]
  ring

theorem neg_one_zpow_one_sub (n : ℤ) : (-1 : ℂ) ^ (1 - n) = -(-1 : ℂ) ^ n := by
  have h1 : ((-1 : ℂ) ^ n) * (-1 : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  rw [zpow_sub₀ (by norm_num), zpow_one, div_eq_mul_inv, inv_eq_of_mul_eq_one_right h1]
  ring

/-- `θ₁` is odd in `z`. -/
theorem jacobiTheta₁_neg (z τ : ℂ) : jacobiTheta₁ (-z) τ = -jacobiTheta₁ z τ := by
  have h : ∀ n : ℤ, jacobiTheta₁Term (-z) τ n = -jacobiTheta₁Term z τ (1 - n) := by
    intro n
    simp only [jacobiTheta₁Term]
    rw [neg_one_zpow_one_sub]
    push_cast
    rw [show ((n : ℂ) - 1 / 2) ^ 2 * I * π * τ + (2 * n - 1) * I * π * -z =
      (1 - (n : ℂ) - 1 / 2) ^ 2 * I * π * τ + (2 * (1 - (n : ℂ)) - 1) * I * π * z by ring]
    ring
  have hs : ∑' n : ℤ, jacobiTheta₁Term z τ (1 - n) = ∑' n : ℤ, jacobiTheta₁Term z τ n :=
    (Equiv.subLeft (1 : ℤ)).tsum_eq (jacobiTheta₁Term z τ)
  simp only [jacobiTheta₁, h, tsum_neg, hs]
  ring

/-- `θ₁(z | τ + 1) = e^{iπ/4} θ₁(z | τ)`. -/
theorem jacobiTheta₁_τ_add_one (z τ : ℂ) :
    jacobiTheta₁ z (τ + 1) = exp (π * I / 4) * jacobiTheta₁ z τ := by
  have h : ∀ n : ℤ, jacobiTheta₁Term z (τ + 1) n = exp (π * I / 4) * jacobiTheta₁Term z τ n := by
    intro n
    obtain ⟨k, hk⟩ := Int.even_mul_pred_self n
    have hk' : (n : ℂ) * (n - 1) = k + k := by exact_mod_cast hk
    simp only [jacobiTheta₁Term]
    rw [show ((n : ℂ) - 1 / 2) ^ 2 * I * π * (τ + 1) + (2 * n - 1) * I * π * z =
        (((n : ℂ) - 1 / 2) ^ 2 * I * π * τ + (2 * n - 1) * I * π * z) +
          (k * (2 * π * I) + π * I / 4) by linear_combination (I * π) * hk',
      exp_add, exp_add, exp_add, exp_int_mul_two_pi_mul_I]
    ring
  simp only [jacobiTheta₁, h, tsum_mul_left]
  ring

theorem jacobiTheta₁_zero (τ : ℂ) : jacobiTheta₁ 0 τ = 0 := by
  have h := jacobiTheta₁_neg 0 τ
  rw [neg_zero] at h
  exact CharZero.eq_neg_self_iff.1 h

theorem jacobiTheta₁_add_int_eq_zero_iff (z τ : ℂ) (m : ℤ) :
    jacobiTheta₁ (z + m) τ = 0 ↔ jacobiTheta₁ z τ = 0 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [← ih, show z + ((m + 1 : ℤ) : ℂ) = z + ((m : ℤ) : ℂ) + 1 by push_cast; ring,
      jacobiTheta₁_add_one, neg_eq_zero]
  | pred m ih =>
    rw [← ih, show z + ((-(m : ℤ) : ℤ) : ℂ) = z + ((-(m : ℤ) - 1 : ℤ) : ℂ) + 1 by push_cast; ring,
      jacobiTheta₁_add_one, neg_eq_zero]

theorem jacobiTheta₁_add_int_mul_eq_zero_iff (z τ : ℂ) (m : ℤ) :
    jacobiTheta₁ (z + m * τ) τ = 0 ↔ jacobiTheta₁ z τ = 0 := by
  have step : ∀ w, jacobiTheta₁ (w + τ) τ = 0 ↔ jacobiTheta₁ w τ = 0 := fun w => by
    rw [jacobiTheta₁_add_mul_τ, mul_eq_zero, or_iff_right (neg_ne_zero.2 (exp_ne_zero _))]
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [show z + ((m + 1 : ℤ) : ℂ) * τ = z + ((m : ℤ) : ℂ) * τ + τ by push_cast; ring]
    exact (step _).trans ih
  | pred m ih =>
    have h := step (z + ((-(m : ℤ) - 1 : ℤ) : ℂ) * τ)
    rw [show z + ((-(m : ℤ) - 1 : ℤ) : ℂ) * τ + τ = z + ((-(m : ℤ) : ℤ) : ℂ) * τ by
      push_cast; ring] at h
    exact h.symm.trans ih

/-- `θ₁` vanishes at every point `m + nτ` of the lattice `ℤ + ℤτ`. -/
theorem jacobiTheta₁_int_add_int_mul (τ : ℂ) (m n : ℤ) : jacobiTheta₁ (m + n * τ) τ = 0 := by
  rw [← zero_add (m : ℂ), jacobiTheta₁_add_int_mul_eq_zero_iff, jacobiTheta₁_add_int_eq_zero_iff]
  exact jacobiTheta₁_zero τ

/-! ### Through `jacobiTheta₂` -/

theorem neg_one_zpow_eq_exp (n : ℤ) : (-1 : ℂ) ^ n = exp (π * I * n) := by
  rw [← cpow_intCast, cpow_def_of_ne_zero (neg_ne_zero.mpr one_ne_zero), log_neg_one]

theorem jacobiTheta₁Term_eq (z τ : ℂ) (n : ℤ) :
    jacobiTheta₁Term z τ n = exp (π * I * τ / 4 - π * I * z) *
      jacobiTheta₂_term n (z + 1 / 2 - τ / 2) τ := by
  rw [jacobiTheta₁Term, jacobiTheta₂_term, neg_one_zpow_eq_exp, ← exp_add, ← exp_add]
  congr 1
  ring

/-- `θ₁(z | τ) = i e^{iπτ/4 − iπz} θ(z + ½ − τ/2 | τ)`, with Mathlib's
`jacobiTheta₂ z τ = Σ e^{2πinz + πin²τ}`. -/
theorem jacobiTheta₁_eq_jacobiTheta₂ (z τ : ℂ) :
    jacobiTheta₁ z τ =
      I * exp (π * I * τ / 4 - π * I * z) * jacobiTheta₂ (z + 1 / 2 - τ / 2) τ := by
  rw [jacobiTheta₁, jacobiTheta₂]
  simp_rw [jacobiTheta₁Term_eq]
  rw [tsum_mul_left]
  ring

theorem summable_jacobiTheta₁Term (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    Summable (jacobiTheta₁Term z τ) := by
  rw [show jacobiTheta₁Term z τ = fun n => _ from funext (jacobiTheta₁Term_eq z τ)]
  exact ((summable_jacobiTheta₂_term_iff _ _).2 hτ).mul_left _

theorem neg_one_pow_shift (n : ℕ) :
    (-1 : ℂ) ^ ((n : ℤ) + 1) = -(-1 : ℂ) ^ n ∧ (-1 : ℂ) ^ (-((n : ℤ) + 1) + 1) = (-1 : ℂ) ^ n := by
  constructor
  · rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one, mul_neg_one]
  · rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, zpow_neg, zpow_natCast, ← inv_pow, inv_neg,
      inv_one]

/-- The sine series `θ₁(z | τ) = 2 Σ_{n ≥ 0} (−1)ⁿ e^{iπ(n + ½)²τ} sin (2n + 1)πz`. -/
theorem hasSum_jacobiTheta₁_sin (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ => 2 * ((-1 : ℂ) ^ n * exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * τ) *
      sin ((2 * n + 1) * π * z))) (jacobiTheta₁ z τ) := by
  have hs := (summable_jacobiTheta₁Term z hτ).hasSum
  have hg : HasSum (fun n : ℤ => jacobiTheta₁Term z τ (n + 1))
      (∑' n : ℤ, jacobiTheta₁Term z τ n) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.2 hs
  have hp := (hg.nat_add_neg_add_one).mul_left I
  rw [← jacobiTheta₁] at hp
  convert hp using 2 with n
  obtain ⟨z1, z2⟩ := neg_one_pow_shift n
  simp only [jacobiTheta₁Term, z1, z2, sin, Int.cast_add, Int.cast_neg, Int.cast_natCast,
    Int.cast_one]
  rw [show (((n : ℂ) + 1 - 1 / 2) ^ 2 * I * π * τ + (2 * ((n : ℂ) + 1) - 1) * I * π * z) =
      ((n : ℂ) + 1 / 2) ^ 2 * I * π * τ + (2 * n + 1) * π * z * I by ring,
    show ((-((n : ℂ) + 1) + 1 - 1 / 2) ^ 2 * I * π * τ + (2 * (-((n : ℂ) + 1) + 1) - 1) * I * π * z)
      = ((n : ℂ) + 1 / 2) ^ 2 * I * π * τ + -((2 * n + 1) * π * z) * I by ring,
    exp_add, exp_add]
  ring_nf

/-! ### The transformation `τ ↦ −1/τ` -/

theorem im_neg_inv_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hn : 0 < normSq τ := normSq_pos.2 (fun h => by simp [h] at hτ)
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
  exact div_pos hτ hn

theorem cpow_half_inv {τ : ℂ} (hτ : 0 < τ.im) :
    1 / (-I * τ) ^ (1 / 2 : ℂ) = (I / τ) ^ (1 / 2 : ℂ) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have harg : (-I * τ).arg ≠ π := by
    rw [Ne, arg_eq_pi_iff]
    intro h
    have : (-I * τ).re = τ.im := by simp
    linarith [h.1]
  rw [show I / τ = (-I * τ)⁻¹ by field_simp; exact I_sq, inv_cpow _ _ harg, one_div]

/-- **Jacobi's imaginary transformation.**
`θ₁(z | τ) = i √(i/τ) e^{−iπz²/τ} θ₁(z/τ | −1/τ)`, with the principal square root. -/
theorem jacobiTheta₁_transformation (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta₁ z τ =
      I * (I / τ) ^ (1 / 2 : ℂ) * exp (-(I * π * z ^ 2 / τ)) * jacobiTheta₁ (z / τ) (-1 / τ) := by
  have hτ0 : τ ≠ 0 := fun h => by simp [h] at hτ
  have hz : jacobiTheta₂ ((z + 1 / 2 - τ / 2) / τ) (-1 / τ) =
      jacobiTheta₂ (z / τ + 1 / 2 - (-1 / τ) / 2) (-1 / τ) := by
    rw [← jacobiTheta₂_add_left]
    congr 1
    field_simp
    ring
  have he : exp (π * I * τ / 4 - π * I * z) * exp (-π * I * (z + 1 / 2 - τ / 2) ^ 2 / τ) =
      I * (exp (-(I * π * z ^ 2 / τ)) * exp (π * I * (-1 / τ) / 4 - π * I * (z / τ))) := by
    have e : exp (π * I * τ / 4 - π * I * z) * exp (-π * I * (z + 1 / 2 - τ / 2) ^ 2 / τ) =
        exp (π / 2 * I) *
          (exp (-(I * π * z ^ 2 / τ)) * exp (π * I * (-1 / τ) / 4 - π * I * (z / τ))) := by
      rw [← exp_add, ← exp_add, ← exp_add]
      congr 1
      field_simp
      ring
    rwa [exp_pi_div_two_mul_I] at e
  rw [jacobiTheta₁_eq_jacobiTheta₂, jacobiTheta₁_eq_jacobiTheta₂, jacobiTheta₂_functional_equation,
    hz, ← cpow_half_inv hτ]
  linear_combination (I * (1 / (-I * τ) ^ (1 / 2 : ℂ)) *
    jacobiTheta₂ (z / τ + 1 / 2 - (-1 / τ) / 2) (-1 / τ)) * he

/-! ### The derivative in `z` -/

theorem hasDerivAt_jacobiTheta₁_fst (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (fun w => jacobiTheta₁ w τ) (I * exp (π * I * τ / 4 - π * I * z) *
      (-(π * I) * jacobiTheta₂ (z + 1 / 2 - τ / 2) τ + jacobiTheta₂' (z + 1 / 2 - τ / 2) τ)) z := by
  have hw : HasDerivAt (fun z : ℂ => z + 1 / 2 - τ / 2) 1 z :=
    ((hasDerivAt_id z).add_const (1 / 2 : ℂ)).sub_const (τ / 2)
  have hE : HasDerivAt (fun z : ℂ => exp (π * I * τ / 4 - π * I * z))
      (exp (π * I * τ / 4 - π * I * z) * (-(π * I))) z := by
    have : HasDerivAt (fun z : ℂ => π * I * τ / 4 - π * I * z) (-(π * I)) z := by
      convert ((hasDerivAt_id z).const_mul (π * I)).const_sub (π * I * τ / 4) using 1 <;>
        first | rfl | ring
    exact this.cexp
  simp_rw [jacobiTheta₁_eq_jacobiTheta₂]
  convert (hE.const_mul I).mul ((hasDerivAt_jacobiTheta₂_fst _ hτ).comp z hw)
    using 1 <;> first | rfl | (simp only [Function.comp_def]; ring)

theorem differentiableAt_jacobiTheta₁_fst (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ (fun w => jacobiTheta₁ w τ) z :=
  (hasDerivAt_jacobiTheta₁_fst z hτ).differentiableAt

/-- `∂θ₁/∂z = i Σ iπ(2n − 1)(−1)ⁿ e^{iπ(n − ½)²τ + iπ(2n − 1)z}`, term by term. -/
theorem hasSum_deriv_jacobiTheta₁ (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℤ => I * ((2 * n - 1) * I * π * jacobiTheta₁Term z τ n))
      (deriv (fun w => jacobiTheta₁ w τ) z) := by
  rw [(hasDerivAt_jacobiTheta₁_fst z hτ).deriv]
  have h1 := (hasSum_jacobiTheta₂_term (z + 1 / 2 - τ / 2) hτ).mul_left
    (I * exp (π * I * τ / 4 - π * I * z) * (-(π * I)))
  have h2 := (hasSum_jacobiTheta₂'_term (z + 1 / 2 - τ / 2) hτ).mul_left
    (I * exp (π * I * τ / 4 - π * I * z))
  convert h1.add h2 using 1
  · funext n
    rw [jacobiTheta₁Term_eq, jacobiTheta₂'_term]
    ring
  · ring

/-- The cosine series
`∂θ₁/∂z (z | τ) = 2π Σ_{n ≥ 0} (−1)ⁿ (2n + 1) e^{iπ(n + ½)²τ} cos (2n + 1)πz`. -/
theorem hasSum_deriv_jacobiTheta₁_cos (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n : ℕ => 2 * π * ((-1 : ℂ) ^ n * (2 * n + 1) *
      exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * τ) * cos ((2 * n + 1) * π * z)))
      (deriv (fun w => jacobiTheta₁ w τ) z) := by
  have hg : HasSum (fun n : ℤ => I * ((2 * ((n + 1 : ℤ) : ℂ) - 1) * I * π *
      jacobiTheta₁Term z τ (n + 1))) (deriv (fun w => jacobiTheta₁ w τ) z) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.2 (hasSum_deriv_jacobiTheta₁ z hτ)
  convert hg.nat_add_neg_add_one using 1
  funext n
  obtain ⟨z1, z2⟩ := neg_one_pow_shift n
  simp only [jacobiTheta₁Term, z1, z2, cos, Int.cast_add, Int.cast_neg, Int.cast_natCast,
    Int.cast_one]
  rw [show (((n : ℂ) + 1 - 1 / 2) ^ 2 * I * π * τ + (2 * ((n : ℂ) + 1) - 1) * I * π * z) =
      ((n : ℂ) + 1 / 2) ^ 2 * I * π * τ + (2 * n + 1) * π * z * I by ring,
    show ((-((n : ℂ) + 1) + 1 - 1 / 2) ^ 2 * I * π * τ + (2 * (-((n : ℂ) + 1) + 1) - 1) * I * π * z)
      = ((n : ℂ) + 1 / 2) ^ 2 * I * π * τ + -((2 * n + 1) * π * z) * I by ring,
    exp_add, exp_add]
  linear_combination (π * ((-1 : ℂ) ^ n * (2 * n + 1) * exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * τ) *
    (exp ((2 * n + 1) * π * z * I) + exp (-((2 * n + 1) * π * z) * I)))) * I_sq

/-- `θ₁'(0 | τ) = (i/τ) √(i/τ) θ₁'(0 | −1/τ)`, by differentiating the transformation at `0`. -/
theorem deriv_jacobiTheta₁_zero_transformation {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun z => jacobiTheta₁ z τ) 0 =
      I / τ * (I / τ) ^ (1 / 2 : ℂ) * deriv (fun z => jacobiTheta₁ z (-1 / τ)) 0 := by
  have hτ' := im_neg_inv_pos hτ
  have hf : (fun z => jacobiTheta₁ z τ) = fun z => I * (I / τ) ^ (1 / 2 : ℂ) *
      exp (-(I * π * z ^ 2 / τ)) * jacobiTheta₁ (z / τ) (-1 / τ) :=
    funext fun z => jacobiTheta₁_transformation z hτ
  have d1 : HasDerivAt (fun z => exp (-(I * π * z ^ 2 / τ)))
      (exp (-(I * π * 0 ^ 2 / τ)) * -(I * π * (2 * 0) / τ)) 0 := by
    have := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul (I * π)).div_const τ |>.neg |>.cexp
    convert this using 1
    ring
  have d2 : HasDerivAt (fun z => jacobiTheta₁ (z / τ) (-1 / τ))
      (deriv (fun w => jacobiTheta₁ w (-1 / τ)) (0 / τ) * (1 / τ)) 0 :=
    (differentiableAt_jacobiTheta₁_fst _ hτ').hasDerivAt.comp 0 ((hasDerivAt_id 0).div_const τ)
  have d := (d1.mul d2).const_mul (I * (I / τ) ^ (1 / 2 : ℂ))
  have e : (fun z => I * (I / τ) ^ (1 / 2 : ℂ) * exp (-(I * π * z ^ 2 / τ)) *
      jacobiTheta₁ (z / τ) (-1 / τ)) = fun z => I * (I / τ) ^ (1 / 2 : ℂ) *
      (exp (-(I * π * z ^ 2 / τ)) * jacobiTheta₁ (z / τ) (-1 / τ)) := by
    funext z; ring
  rw [hf, e]
  refine d.deriv.trans ?_
  simp only [zero_div, jacobiTheta₁_zero, mul_zero, zero_add, zero_pow two_ne_zero, neg_zero,
    exp_zero, one_mul]
  ring

/-- **Jacobi's identity for the derivative at `0`.** For `Re T > 0`,
`Σ_{n ≥ 0} (−1)ⁿ (2n + 1) e^{−π(n + ½)²T} = T^{−3/2} Σ_{n ≥ 0} (−1)ⁿ (2n + 1) e^{−π(n + ½)²/T}`,
with the principal power. -/
theorem jacobi_identity_odd_squares {T : ℂ} (hT : 0 < T.re) :
    ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * n + 1) * exp (-(((n : ℂ) + 1 / 2) ^ 2 * π * T)) =
      1 / T ^ (3 / 2 : ℂ) *
        ∑' n : ℕ, (-1 : ℂ) ^ n * (2 * n + 1) * exp (-(((n : ℂ) + 1 / 2) ^ 2 * π / T)) := by
  have hT0 : T ≠ 0 := fun h => by simp [h] at hT
  have hτ : 0 < (I * T).im := by simpa using hT
  have hτ' := im_neg_inv_pos hτ
  have hπ : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hs1 := hasSum_deriv_jacobiTheta₁_cos 0 hτ
  have hs2 := hasSum_deriv_jacobiTheta₁_cos 0 hτ'
  have e1 : ∀ n : ℕ, exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * (I * T)) =
      exp (-(((n : ℂ) + 1 / 2) ^ 2 * π * T)) := fun n => by
    congr 1; linear_combination (((n : ℂ) + 1 / 2) ^ 2 * π * T) * I_sq
  have e2 : ∀ n : ℕ, exp (((n : ℂ) + 1 / 2) ^ 2 * I * π * (-1 / (I * T))) =
      exp (-(((n : ℂ) + 1 / 2) ^ 2 * π / T)) := fun n => by
    congr 1; field_simp
  simp only [mul_zero, cos_zero, mul_one, e1, e2] at hs1 hs2
  have h := deriv_jacobiTheta₁_zero_transformation hτ
  rw [← hs1.tsum_eq, ← hs2.tsum_eq, tsum_mul_left, tsum_mul_left,
    show I / (I * T) = 1 / T by field_simp] at h
  have harg : T.arg ≠ π := fun h => by rw [arg_eq_pi_iff] at h; linarith [h.1]
  have hc : 1 / T ^ (3 / 2 : ℂ) = 1 / T * (1 / T) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, cpow_add _ _ hT0, cpow_one, one_div T,
      inv_cpow _ _ harg, one_div (T * _), mul_inv]
  rw [hc]
  apply mul_left_cancel₀ hπ
  rw [h]
  ring

end LeanPool.ClassicalEllipticFunctions
