/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.ClassicalEllipticFunctions.Theta
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds

/-!
# The heat equation for Jacobi's theta functions

Mathlib provides the joint holomorphy of `jacobiTheta₂ z τ = Σ e^{2πinz + πin²τ}` and its first
`z`-derivative `jacobiTheta₂'`. This file computes its `τ`-derivative and its second `z`-derivative
term by term, and deduces the heat equation, for `jacobiTheta₂` and for `θ₁`.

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
  have h := (hasSum_jacobiTheta₂_term_fderiv z hτ).mapL (ContinuousLinearMap.apply ℂ ℂ (a, b))
  have e : ∀ n : ℤ, (ContinuousLinearMap.apply ℂ ℂ (a, b)) (jacobiTheta₂_term_fderiv n z τ) =
      jacobiTheta₂_term n z τ * (2 * π * I * n * a + π * I * n ^ 2 * b) := by
    intro n
    simp only [ContinuousLinearMap.apply_apply, jacobiTheta₂_term_fderiv, jacobiTheta₂_term,
      smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  simp only [e] at h
  exact h

theorem jacobiTheta₂_fderiv_apply (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) (a b : ℂ) :
    jacobiTheta₂_fderiv z τ (a, b) = a * jacobiTheta₂' z τ + b * jacobiTheta₂τ z τ := by
  have h1 := hasSum_jacobiTheta₂'_term z hτ
  have h2 : HasSum (fun n : ℤ => π * I * n ^ 2 * jacobiTheta₂_term n z τ)
      (jacobiTheta₂_fderiv z τ (0, 1)) := by
    convert hasSum_jacobiTheta₂_fderiv_apply z hτ 0 1 using 1
    funext n; ring
  rw [jacobiTheta₂τ, h2.tsum_eq]
  refine (hasSum_jacobiTheta₂_fderiv_apply z hτ a b).unique ?_
  convert (h1.mul_left a).add (h2.mul_left b) using 1
  funext n
  simp only [jacobiTheta₂'_term]
  ring

theorem hasDerivAt_jacobiTheta₂_snd (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (jacobiTheta₂ z) (jacobiTheta₂τ z τ) τ := by
  have h := (hasFDerivAt_jacobiTheta₂ z hτ).comp_hasDerivAt τ
    ((hasDerivAt_const τ z).prodMk (hasDerivAt_id τ))
  rw [jacobiTheta₂_fderiv_apply z hτ, zero_mul, zero_add, one_mul] at h
  exact h

theorem hasDerivAt_jacobiTheta₂'_fst (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    HasDerivAt (jacobiTheta₂' · τ) (jacobiTheta₂'' z τ) z := by
  obtain ⟨T, hT, hτ'⟩ := exists_between hτ
  obtain ⟨S, hz⟩ := exists_gt |z.im|
  have hVo : IsOpen {u : ℂ | |u.im| < S} :=
    (_root_.continuous_abs.comp continuous_im).isOpen_preimage _ isOpen_Iio
  have hVp : IsPreconnected {u : ℂ | |u.im| < S} := by
    refine Convex.isPreconnected ?_
    have h := (convex_halfSpace_im_gt (-S)).inter (convex_halfSpace_im_lt S)
    convert h using 1
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, abs_lt]
  have hg : ∀ (n : ℤ) (u : ℂ), u ∈ {u : ℂ | |u.im| < S} →
      HasDerivAt (fun u => jacobiTheta₂'_term n u τ)
        ((2 * π * I * n) ^ 2 * jacobiTheta₂_term n u τ) u := by
    intro n u _
    have h1 : HasDerivAt (fun u : ℂ => 2 * π * I * n * u + π * I * n ^ 2 * τ)
        (2 * π * I * n) u := by
      have := ((hasDerivAt_id u).const_mul (2 * π * I * (n : ℂ))).add_const
        (π * I * (n : ℂ) ^ 2 * τ)
      simpa only [id, mul_one] using this
    have h2 := h1.cexp.const_mul (2 * π * I * (n : ℂ))
    have e : (fun u => jacobiTheta₂'_term n u τ) =
        fun u => 2 * π * I * n * exp (2 * π * I * n * u + π * I * n ^ 2 * τ) := rfl
    rw [e]
    convert h2 using 1
    rw [jacobiTheta₂_term]
    ring
  have hu : ∀ (n : ℤ) (u : ℂ), u ∈ {u : ℂ | |u.im| < S} →
      ‖(2 * π * I * n) ^ 2 * jacobiTheta₂_term n u τ‖ ≤
        (2 * π) ^ 2 * ((|n| ^ 2 : ℝ) * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|))) := by
    intro n u hu
    have hn : ‖(2 * π * I * (n : ℂ))‖ = 2 * π * |n| := by
      simp only [norm_mul, Complex.norm_two, norm_I, Complex.norm_of_nonneg Real.pi_pos.le,
        norm_intCast, mul_one, Int.cast_abs]
    rw [norm_mul, norm_pow, hn, mul_pow, mul_assoc]
    gcongr
    exact norm_jacobiTheta₂_term_le hT (le_of_lt hu) hτ'.le n
  have hsum := (summable_pow_mul_jacobiTheta₂_term_bound S hT 2).mul_left ((2 * π) ^ 2)
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun (n : ℤ) (u : ℂ) => jacobiTheta₂'_term n u τ)
    (g' := fun (n : ℤ) (u : ℂ) => (2 * π * I * n) ^ 2 * jacobiTheta₂_term n u τ)
    (u := fun n : ℤ => (2 * π) ^ 2 * ((|n| ^ 2 : ℝ) * Real.exp (-π * (T * n ^ 2 - 2 * S * |n|))))
    hsum hVo hVp hg hu hz (hasSum_jacobiTheta₂'_term z hτ).summable hz
  exact key

/-- The heat equation for Jacobi's `θ`: `∂²θ/∂z² = 4πi ∂θ/∂τ`, term by term. -/
theorem jacobiTheta₂''_eq (z τ : ℂ) : jacobiTheta₂'' z τ = 4 * π * I * jacobiTheta₂τ z τ := by
  rw [jacobiTheta₂'', jacobiTheta₂τ, ← tsum_mul_left]
  congr 1
  funext n
  ring

/-- **The heat equation for `θ`**: `∂²θ/∂z² = 4πi ∂θ/∂τ`, for `Im τ > 0`. -/
theorem jacobiTheta₂_heat (z : ℂ) {τ : ℂ} (hτ : 0 < τ.im) :
    deriv (fun w => deriv (fun w => jacobiTheta₂ w τ) w) z =
      4 * π * I * deriv (fun s => jacobiTheta₂ z s) τ := by
  have hD : deriv (fun w => jacobiTheta₂ w τ) = fun w => jacobiTheta₂' w τ :=
    funext fun w => (hasDerivAt_jacobiTheta₂_fst w hτ).deriv
  rw [hD, (hasDerivAt_jacobiTheta₂'_fst z hτ).deriv, (hasDerivAt_jacobiTheta₂_snd z hτ).deriv,
    jacobiTheta₂''_eq]

/-- **The heat equation for `θ₁`**: `∂²θ₁/∂z² = 4πi ∂θ₁/∂τ`. -/
theorem jacobiTheta₁_heat (v : ℂ) {t : ℂ} (ht : 0 < t.im) :
    deriv (fun v => deriv (fun v => jacobiTheta₁ v t) v) v =
      4 * π * I * deriv (fun t => jacobiTheta₁ v t) t := by
  have hw : ∀ v : ℂ, HasDerivAt (fun v : ℂ => v + 1 / 2 - t / 2) 1 v := fun v =>
    ((hasDerivAt_id v).add_const (1 / 2 : ℂ)).sub_const (t / 2)
  have hE : ∀ v : ℂ, HasDerivAt (fun v : ℂ => exp (π * I * t / 4 - π * I * v))
      (exp (π * I * t / 4 - π * I * v) * (-(π * I))) v := fun v => by
    have : HasDerivAt (fun v : ℂ => π * I * t / 4 - π * I * v) (-(π * I)) v := by
      convert ((hasDerivAt_id v).const_mul (π * I)).const_sub (π * I * t / 4) using 1 <;>
        first | rfl | ring
    exact this.cexp
  have hD : deriv (fun v => jacobiTheta₁ v t) = fun v => I * exp (π * I * t / 4 - π * I * v) *
      (-(π * I) * jacobiTheta₂ (v + 1 / 2 - t / 2) t + jacobiTheta₂' (v + 1 / 2 - t / 2) t) :=
    funext fun v => (hasDerivAt_jacobiTheta₁_fst v ht).deriv
  have h2 : HasDerivAt (fun v => I * exp (π * I * t / 4 - π * I * v) *
      (-(π * I) * jacobiTheta₂ (v + 1 / 2 - t / 2) t + jacobiTheta₂' (v + 1 / 2 - t / 2) t))
      (I * exp (π * I * t / 4 - π * I * v) * (-(π * I)) *
        (-(π * I) * jacobiTheta₂ (v + 1 / 2 - t / 2) t + jacobiTheta₂' (v + 1 / 2 - t / 2) t) +
        I * exp (π * I * t / 4 - π * I * v) * (-(π * I) * jacobiTheta₂' (v + 1 / 2 - t / 2) t +
          jacobiTheta₂'' (v + 1 / 2 - t / 2) t)) v := by
    convert ((hE v).const_mul I).mul ((((hasDerivAt_jacobiTheta₂_fst _ ht).comp v
      (hw v)).const_mul (-(π * I))).add ((hasDerivAt_jacobiTheta₂'_fst _ ht).comp v (hw v)))
      using 1 <;> first | rfl | (simp only [Function.comp_def, Pi.add_apply]; ring)
  have hcurve : HasDerivAt (fun s : ℂ => (v + 1 / 2 - s / 2, s)) ((-1 / 2 : ℂ), (1 : ℂ)) t := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_id t)
    convert ((hasDerivAt_id t).div_const 2).const_sub (v + 1 / 2) using 1 <;>
      first | rfl | ring
  have hEt : HasDerivAt (fun s : ℂ => exp (π * I * s / 4 - π * I * v))
      (exp (π * I * t / 4 - π * I * v) * (π * I / 4)) t := by
    have : HasDerivAt (fun s : ℂ => π * I * s / 4 - π * I * v) (π * I / 4) t := by
      convert (((hasDerivAt_id t).const_mul (π * I)).div_const 4).sub_const (π * I * v)
        using 1 <;> first | rfl | ring
    exact this.cexp
  have h3 : HasDerivAt (fun s => jacobiTheta₁ v s) (I * exp (π * I * t / 4 - π * I * v) *
      (π * I / 4 * jacobiTheta₂ (v + 1 / 2 - t / 2) t +
        (-1 / 2 * jacobiTheta₂' (v + 1 / 2 - t / 2) t +
          jacobiTheta₂τ (v + 1 / 2 - t / 2) t))) t := by
    have hF : HasFDerivAt (fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
        (jacobiTheta₂_fderiv (v + 1 / 2 - t / 2) t) (v + 1 / 2 - t / 2, t) :=
      hasFDerivAt_jacobiTheta₂ (v + 1 / 2 - t / 2) ht
    have hc := HasFDerivAt.comp_hasDerivAt (l := fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2)
      (f := fun s : ℂ => (v + 1 / 2 - s / 2, s)) t hF hcurve
    have := (hEt.const_mul I).mul hc
    rw [jacobiTheta₂_fderiv_apply _ ht] at this
    have e : (fun s => jacobiTheta₁ v s) = fun s => I * exp (π * I * s / 4 - π * I * v) *
        ((fun p : ℂ × ℂ => jacobiTheta₂ p.1 p.2) ∘ fun s => (v + 1 / 2 - s / 2, s)) s :=
      funext fun s => jacobiTheta₁_eq_jacobiTheta₂ v s
    rw [e]
    convert this using 1
    simp only [Function.comp_apply]
    ring
  rw [hD, h2.deriv, h3.deriv, jacobiTheta₂''_eq]
  ring

end LeanPool.ClassicalEllipticFunctions
