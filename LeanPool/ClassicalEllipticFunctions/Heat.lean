/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ClassicalEllipticFunctions.Theta
import Mathlib.Analysis.Calculus.Deriv.CompMul
import TauCeti.NumberTheory.ModularForms.JacobiTheta.HeatEquation

/-!
# The heat equation for Jacobi's theta functions

The heat equation for Mathlib's `jacobiTheta₂ z τ = Σ e^{2πinz + πin²τ}` and for `θ₁`, from the heat
equations of Tau Ceti for `jacobiTheta₂` and for the shifted functions
`e^{2ibz + iπb²τ} θ(z/π + c + bτ, τ)`, of which `θ₁(z/π, τ)` is a multiple for
`b = -1/2`, `c = 1/2`.

The derivatives of `jacobiTheta₂` are also given term by term.

## Main results

* `hasDerivAt_jacobiTheta₂_snd`: `∂θ/∂τ = Σ πin² e^{2πinz + πin²τ}`;
* `jacobiTheta₂_fderiv_apply`: the Fréchet derivative of `(z, τ) ↦ θ(z, τ)` in the direction
  `(a, b)` is `a ∂θ/∂z + b ∂θ/∂τ`;
* `hasDerivAt_jacobiTheta₂'_fst`: `∂²θ/∂z² = Σ (2πin)² e^{2πinz + πin²τ}`;
* `jacobiTheta₂_heat`: `∂²θ/∂z² = 4πi ∂θ/∂τ`;
* `jacobiTheta₁_heat`: `∂²θ₁/∂z² = 4πi ∂θ₁/∂τ`.
-/

@[expose] public section

namespace LeanPool.ClassicalEllipticFunctions

open Complex
open scoped Real

/-- The `τ`-derivative of Jacobi's `θ`, term by term. -/
noncomputable def jacobiTheta₂τ (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, π * I * n ^ 2 * jacobiTheta₂_term n z τ

/-- The second `z`-derivative of Jacobi's `θ`, term by term. -/
noncomputable def jacobiTheta₂'' (z τ : ℂ) : ℂ :=
  ∑' n : ℤ, (2 * π * I * n) ^ 2 * jacobiTheta₂_term n z τ

theorem hasSum_jacobiTheta₂_fderiv_apply (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (a b : ℂ) :
    HasSum (fun n : ℤ => jacobiTheta₂_term n z τ * (2 * π * I * n * a + π * I * n ^ 2 * b))
      (jacobiTheta₂_fderiv z τ (a, b)) := by
  refine ((hasSum_jacobiTheta₂_term_fderiv z hτ).mapL
    (ContinuousLinearMap.apply ℂ ℂ (a, b))).congr_fun fun n => ?_
  simp only [ContinuousLinearMap.apply_apply, jacobiTheta₂_term_fderiv, jacobiTheta₂_term,
    smul_apply, add_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul]

theorem hasDerivAt_jacobiTheta₂_snd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (jacobiTheta₂ z) (jacobiTheta₂τ z τ) τ :=
  (summable_and_hasDerivAt_jacobiTheta₂_apply z hτ).2

theorem hasDerivAt_jacobiTheta₂'_fst (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (jacobiTheta₂' · τ) (jacobiTheta₂'' z τ) z := by
  rw [jacobiTheta₂'', (TauCeti.hasSum_deriv_jacobiTheta₂' z hτ).tsum_eq]
  exact (TauCeti.differentiableAt_jacobiTheta₂'_fst z τ).hasDerivAt

/-- The heat equation for Jacobi's `θ`: `∂²θ/∂z² = 4πi ∂θ/∂τ`, term by term. -/
theorem jacobiTheta₂''_eq (z τ : ℂ) : jacobiTheta₂'' z τ = 4 * π * I * jacobiTheta₂τ z τ := by
  rw [jacobiTheta₂'', jacobiTheta₂τ, ← tsum_mul_left]
  congr 1
  funext n
  ring

theorem jacobiTheta₂_fderiv_apply (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (a b : ℂ) :
    jacobiTheta₂_fderiv z τ (a, b) = a * jacobiTheta₂' z τ + b * jacobiTheta₂τ z τ := by
  rw [show (a, b) = a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ)) by ext <;> simp, map_add,
    map_smul, map_smul, TauCeti.jacobiTheta₂_fderiv_apply_one_zero,
    TauCeti.jacobiTheta₂_fderiv_apply_zero_one, (hasDerivAt_jacobiTheta₂'_fst z hτ).deriv,
    jacobiTheta₂''_eq, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero]), smul_eq_mul, smul_eq_mul]

private lemma deriv_comp_pi_mul (F : ℂ → ℂ) (v : ℂ) :
    deriv (fun v => F (π * v)) v = π * deriv F (π * v) :=
  deriv_comp_mul_left (π : ℂ) F v

/-- **The heat equation for `θ`**: `∂²θ/∂z² = 4πi ∂θ/∂τ`, for `Im τ > 0`. -/
theorem jacobiTheta₂_heat (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w => deriv (fun w => jacobiTheta₂ w τ) w) z =
      4 * π * I * deriv (fun s => jacobiTheta₂ z s) τ := by
  refine Eq.trans ?_
    (congrArg (4 * π * I * ·) (TauCeti.hasDerivAt_jacobiTheta₂_snd z hτ.ne').deriv).symm
  exact (mul_inv_cancel_left₀ (by simp [Real.pi_ne_zero]) _).symm

/-- **The heat equation for `θ₁`**: `∂²θ₁/∂z² = 4πi ∂θ₁/∂τ`. -/
theorem jacobiTheta₁_heat (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    deriv (fun v => deriv (fun v => jacobiTheta₁ v t) v) v =
      4 * π * I * deriv (fun t => jacobiTheta₁ v t) t := by
  let F : ℂ → ℂ → ℂ := fun s w => exp (2 * I * (-1 / 2) * w + π * I * (-1 / 2) ^ 2 * s) *
    jacobiTheta₂ (w / π + 1 / 2 + -1 / 2 * s) s
  have hF : ∀ v s, jacobiTheta₁ v s = I * F s (π * v) := by
    intro v s
    have e1 : 2 * I * (-1 / 2) * (π * v) + π * I * (-1 / 2) ^ 2 * s =
        π * I * s / 4 - π * I * v := by ring
    have e2 : π * v / π + 1 / 2 + -1 / 2 * s = v + 1 / 2 - s / 2 := by
      rw [mul_div_cancel_left₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]
      ring
    simp only [F]
    rw [e1, e2, jacobiTheta₁_eq_jacobiTheta₂, mul_assoc]
  have h1 : deriv (fun v => jacobiTheta₁ v t) = fun v => I * (π * deriv (F t) (π * v)) :=
    funext fun v => by simp only [hF, deriv_const_mul_field, deriv_comp_pi_mul]
  have h2 : deriv (fun s => jacobiTheta₁ v s) t =
      I * (-(I * π / 4) * deriv (deriv (F t)) (π * v)) := by
    simp only [hF]
    exact ((TauCeti.hasDerivAt_cexp_mul_jacobiTheta₂_snd (-1 / 2) (1 / 2) (π * v) ht.ne').const_mul
      I).deriv
  rw [h1, h2]
  simp only [deriv_const_mul_field, deriv_comp_pi_mul]
  linear_combination π ^ 2 * I * deriv (deriv (F t)) (π * v) * I_sq

end LeanPool.ClassicalEllipticFunctions
