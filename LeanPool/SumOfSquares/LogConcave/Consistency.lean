/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.LogConcave.TaylorConsistency
public import LeanPool.SumOfSquares.LogConcave.MollifiedDrift

/-!
# Taylor consistency and the equation error of the discounted sum

* **Taylor consistency** (`ProbabilityTheory.LogConcave.norm_generator_sub_stepOp_le`): for any
  vector field `b`, `h > 0`, and `w` with `‖D²w‖ ≤ C₂`, `‖D³w‖ ≤ C₃`, the error
  `e_h = 𝓛_b w - (P_h w - w)/h` has
  `‖e_h(x)‖ ≤ (h/2) C₂ ‖b(x)‖² + (2C₃/3) (h² ‖b(x)‖³ + 2^{3/2} √h E‖G‖³)`.
* **Mollified drift** (`ProbabilityTheory.LogConcave.mollifiedDrift`): for a convex potential `V`
  with curvature in `[κ, Λ]` and `a > 0`, `b_a(x) = E ∇V(x + aG)` is a smooth drift with
  curvature in `[κ, Λ]`, `‖D²b_a‖ ≤ Λ/a`, and `‖D³b_a‖ ≤ 2Λ/a²`
  (`ProbabilityTheory.LogConcave.IsConvexPotential.isSmoothDrift_mollifiedDrift`), and
  `‖b_a - ∇V‖ ≤ Λ a √|ι|`
  (`ProbabilityTheory.LogConcave.IsConvexPotential.norm_mollifiedDrift_sub_le`).
* **The equation error** (`ProbabilityTheory.LogConcave.equationError`)
  `e = s u - 𝓛_V u - f` of the original generator has polynomial growth with `u` and `f`
  (`ProbabilityTheory.LogConcave.IsConvexPotential.hasPolyGrowth_equationError`),
  `∫ e dμ = s ∫ u dμ - ∫ f dμ`
  (`ProbabilityTheory.IsSmoothLogConcave.integral_equationError`), and **it can be made small**
  (`ProbabilityTheory.IsSmoothLogConcave.exists_integral_norm_equationError_le`): for a smooth
  log-concave law `μ` with curvature in `[κ, Λ]`, `f` with bounded first three derivatives,
  `s ≥ 0` with `s + κ > 0`, and `ξ > 0`, there are `a, h > 0` (`2Λh ≤ 1`) and `n` such that the
  discounted sum `u` of `f` for the drift `b_a` has `E ‖e - E e‖⁴ ≤ ξ⁴`. Thus `u_tilde = u - E u`
  solves `(s - 𝓛_V) u_tilde = f - E f + e_tilde` with a centered `e_tilde = e - E e`, small in
  `L⁴`; for `s = 0`,
  `f = id`, and `E X = 0` this is `x + 𝓛_V u = -e`.

**Proof sketch.** *Taylor.* Along `t ↦ w(x + tΔ)`, `Δ = -h b(x) + √(2h) G`, three comparison
steps give the sharp remainder `‖w(x + Δ) - w x - Dw Δ - D²w[Δ, Δ]/2‖ ≤ C₃ ‖Δ‖³/6`. Since
`E G = 0` and `E D²w[G, G] = Δw(x)` (the covariance of `G` is `I`), the first two terms integrate
to `h 𝓛_b w + (h²/2) D²w[b, b]`, and `(α + β)³ ≤ 4 (α³ + β³)` bounds the remainder.
*Mollified drift.* `D b_a = E D(∇V)(x + aG)` by differentiation under the integral, which gives
the symmetry and the curvature bounds. The standard Gaussian has the density `c e^{-‖v‖²/2}`
(`ProbabilityTheory.stdGaussian_eq_withDensity`), so after a translation `x` sits only in the
kernel; then
`D²b_a(x)[u] = a⁻¹ E ⟨G, u⟩ D(∇V)(x + aG)` and
`D³b_a(x)[u, v] = a⁻² E (⟨G, u⟩⟨G, v⟩ - ⟨u, v⟩) D(∇V)(x + aG)`, with `E |⟨G, u⟩| ≤ ‖u‖`,
`E |⟨G, u⟩⟨G, v⟩ - ⟨u, v⟩| ≤ 2 ‖u‖ ‖v‖`; `‖b_a - ∇V‖ ≤ Λ a E‖G‖ ≤ Λ a √|ι|`.
*Equation error.* `𝓛_V u` is continuous with polynomial growth, so integrable, and
`E 𝓛_V u = 0`. By telescoping for the drift `b_a`, `e = -ρⁿ Fₙ - e_h - Du (b_a - ∇V)`, so with
`c₀ = -ρⁿ Fₙ(0)` and `Z = (1 + ‖x‖)³`,
`‖e - c₀‖ ≤ ((ρσ)ⁿ L₁ + √h K_a + L₁ Λ a √|ι|/(s + κ)) Z` for `h ≤ 1`, a constant `K_a` free of
`h, n`; then `E ‖e - E e‖⁴ ≤ τ⁴ E (Z + E Z)⁴` for the bracket `τ`. Choose `a`, then `h`, then
`n`.
-/

@[expose] public section

open MeasureTheory Laplacian
open scoped RealInnerProductSpace

namespace ProbabilityTheory

namespace LogConcave

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- The **equation error** `s u - 𝓛_V u - f` of `u` for the source `f`. -/
noncomputable def equationError (V : EuclideanSpace ℝ ι → ℝ) (s : ℝ)
    (u f : EuclideanSpace ℝ ι → F) (x : EuclideanSpace ℝ ι) : F :=
  s • u x - generator (gradient V) u x - f x

omit [CompleteSpace F] in
/-- The equation error of `u` of polynomial growth through order two, for a source `f` of
polynomial growth, has polynomial growth. -/
theorem IsConvexPotential.hasPolyGrowth_equationError {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}
    (hV : IsConvexPotential V κ Λ) (s : ℝ) {u f : EuclideanSpace ℝ ι → F}
    (hu : HasPolyGrowth 2 u) (hf : HasPolyGrowth 0 f) :
    HasPolyGrowth 0 (equationError V s u f) :=
  (((hu.mono (Nat.zero_le _)).const_smul s).sub
    (hV.hasPolyGrowth_generator (Nat.zero_le 1) hu)).sub hf

namespace TaylorAux

section Assembly

variable {ι : Type*} [Fintype ι] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace F']

local notation "𝔼" => EuclideanSpace ℝ ι

omit [CompleteSpace F'] in
/-- The equation error splits as `e = -ρⁿ Fₙ - e_h - Du (b - ∇V)`. -/
private lemma equationError_eq {V : 𝔼 → ℝ} {b : 𝔼 → 𝔼} {κ Λ M₃ M₄ : ℝ}
    (hb : IsSmoothDrift b κ Λ M₃ M₄) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hΛh : 2 * Λ * h ≤ 1)
    {f : 𝔼 → F'} {L : ℝ} (hf : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖) (n : ℕ) (x : 𝔼) :
    equationError V s (discountedSum b s h n f) f x =
      -((1 + s * h)⁻¹ ^ n • (stepOp b h)^[n] f x) -
        (generator b (discountedSum b s h n f) x -
          h⁻¹ • (stepOp b h (discountedSum b s h n f) x - discountedSum b s h n f x)) -
        fderiv ℝ (discountedSum b s h n f) x (b x - gradient V x) := by
  have ht := hb.discountedSum_telescope hs hh hΛh hf n x
  simp only [equationError, generator, map_sub]
  linear_combination (norm := module) ht

omit [Fintype ι] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] in
private lemma taylor_bound_le {h C₂ C₃ β R t m : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hβ0 : 0 ≤ β) (hβ : β ≤ R * t) (ht : 1 ≤ t) (hm : 0 ≤ m) :
    h / 2 * C₂ * β ^ 2 + 2 * C₃ / 3 * (h ^ 2 * β ^ 3 + 2 * √2 * √h * m) ≤
      √h * (C₂ / 2 * R ^ 2 + 2 * C₃ / 3 * (R ^ 3 + 2 * √2 * m)) * t ^ 3 := by
  have hR : 0 ≤ R := by nlinarith
  have hs1 : √h ≤ 1 := Real.sqrt_le_one.mpr hh1
  have hs : h ≤ √h := by
    calc h = √h * √h := (Real.mul_self_sqrt hh0).symm
      _ ≤ √h * 1 := by gcongr
      _ = √h := mul_one _
  have hs2 : h ^ 2 ≤ √h := by nlinarith
  have ht3 : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have hβ2 : β ^ 2 ≤ R ^ 2 * t ^ 3 := by
    calc β ^ 2 ≤ (R * t) ^ 2 := pow_le_pow_left₀ hβ0 hβ 2
      _ = R ^ 2 * t ^ 2 := mul_pow _ _ _
      _ ≤ R ^ 2 * t ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by norm_num)) (by positivity)
  have hβ3 : β ^ 3 ≤ R ^ 3 * t ^ 3 := by
    calc β ^ 3 ≤ (R * t) ^ 3 := pow_le_pow_left₀ hβ0 hβ 3
      _ = R ^ 3 * t ^ 3 := mul_pow _ _ _
  have e1 : h / 2 * C₂ * β ^ 2 ≤ √h / 2 * C₂ * (R ^ 2 * t ^ 3) := by gcongr
  have e2 : h ^ 2 * β ^ 3 ≤ √h * (R ^ 3 * t ^ 3) := by gcongr
  have e3 : 2 * √2 * √h * m ≤ 2 * √2 * √h * m * t ^ 3 := le_mul_of_one_le_right (by positivity) ht3
  calc h / 2 * C₂ * β ^ 2 + 2 * C₃ / 3 * (h ^ 2 * β ^ 3 + 2 * √2 * √h * m)
      ≤ √h / 2 * C₂ * (R ^ 2 * t ^ 3) +
          2 * C₃ / 3 * (√h * (R ^ 3 * t ^ 3) + 2 * √2 * √h * m * t ^ 3) := by gcongr
    _ = _ := by ring

/-- The pointwise bound `‖e(x) - c₀‖ ≤ ((ρσ)ⁿ L₁ + √h K + C₁ δ₀) (1 + ‖x‖)³`, with
`c₀ = -ρⁿ Fₙ(0)`, for a drift `b` with `‖b - ∇V‖ ≤ δ₀`. -/
private lemma norm_equationError_sub_le {V : 𝔼 → ℝ} {κ Λ : ℝ} (hV : IsConvexPotential V κ Λ)
    {b : 𝔼 → 𝔼} {M₃ M₄ : ℝ} (hb : IsSmoothDrift b κ Λ M₃ M₄) {δ₀ : ℝ}
    (hbV : ∀ x, ‖b x - gradient V x‖ ≤ δ₀) {f : 𝔼 → F'} {L₁ L₂ L₃ : ℝ}
    (hf : HasBoundedDerivs f L₁ L₂ L₃) {s h : ℝ} (hs : 0 ≤ s) (hh : 0 < h) (hh1 : h ≤ 1)
    (hΛh : 2 * Λ * h ≤ 1) (n : ℕ) {C₁ C₂ C₃ : ℝ}
    (hu : HasBoundedDerivs (discountedSum b s h n f) C₁ C₂ C₃) (x : 𝔼) :
    ‖equationError V s (discountedSum b s h n f) f x -
        -((1 + s * h)⁻¹ ^ n • (stepOp b h)^[n] f 0)‖ ≤
      (((1 + s * h)⁻¹ * (1 - κ * h)) ^ n * L₁ +
        √h * (C₂ / 2 * (‖gradient V 0‖ + Λ + δ₀) ^ 2 + 2 * C₃ / 3 *
          ((‖gradient V 0‖ + Λ + δ₀) ^ 3 + 2 * √2 * ∫ g, ‖g‖ ^ 3 ∂stdGaussian 𝔼)) +
        C₁ * δ₀) * (1 + ‖x‖) ^ 3 := by
  have hdec := equationError_eq (V := V) hb hs hh hΛh hf.norm_sub_le n x
  set u := discountedSum b s h n f
  set Fn := (stepOp b h)^[n] f
  set ρ := (1 + s * h)⁻¹
  have hρ : 0 ≤ ρ := inv_nonneg.2 (by positivity)
  have hΛ : 0 ≤ Λ := hV.curv_nonneg.trans hV.curv_le
  have hσ : 0 ≤ 1 - κ * h := by nlinarith [hV.curv_le]
  have hδ₀ : 0 ≤ δ₀ := (norm_nonneg _).trans (hbV 0)
  have hC₁ : 0 ≤ C₁ := (norm_nonneg _).trans (hu.norm_fderiv_le 0)
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans (hu.norm_iteratedFDeriv_two_le 0)
  have hC₃ : 0 ≤ C₃ := (norm_nonneg _).trans (hu.norm_iteratedFDeriv_three_le 0)
  have hm : 0 ≤ ∫ g, ‖g‖ ^ 3 ∂stdGaussian 𝔼 := integral_nonneg fun _ ↦ by positivity
  have ht : 1 ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
  have hx3 : ‖x‖ ≤ (1 + ‖x‖) ^ 3 :=
    (le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ ht (by norm_num))
  have hL₁ : 0 ≤ L₁ := (norm_nonneg _).trans (hf.norm_fderiv_le 0)
  have B1 : ‖ρ ^ n • (Fn x - Fn 0)‖ ≤ (ρ * (1 - κ * h)) ^ n * L₁ * ‖x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have := hb.norm_iterate_stepOp_sub_le hh hΛh hf.norm_sub_le n x 0
    rw [sub_zero] at this
    calc ρ ^ n * ‖Fn x - Fn 0‖ ≤ ρ ^ n * (L₁ * (1 - κ * h) ^ n * ‖x‖) := by gcongr
      _ = (ρ * (1 - κ * h)) ^ n * L₁ * ‖x‖ := by rw [mul_pow]; ring
  have hβ : ‖b x‖ ≤ (‖gradient V 0‖ + Λ + δ₀) * (1 + ‖x‖) := by
    have h1 : ‖b x‖ ≤ ‖gradient V x‖ + ‖b x - gradient V x‖ := norm_le_insert' _ _
    have h2 := hV.norm_gradient_le x
    nlinarith [hbV x, norm_nonneg (gradient V 0), norm_nonneg x]
  have B2 := (norm_generator_sub_stepOp_le hu b hh x).trans
    (taylor_bound_le hh.le hh1 hC₂ hC₃ (norm_nonneg _) hβ ht hm)
  have B3 : ‖fderiv ℝ u x (b x - gradient V x)‖ ≤ C₁ * δ₀ :=
    ((fderiv ℝ u x).le_opNorm _).trans (mul_le_mul (hu.norm_fderiv_le x) (hbV x)
      (norm_nonneg _) hC₁)
  have hsplit : equationError V s u f x - -(ρ ^ n • Fn 0) =
      -(ρ ^ n • (Fn x - Fn 0)) - (generator b u x - h⁻¹ • (stepOp b h u x - u x)) -
        fderiv ℝ u x (b x - gradient V x) := by
    rw [hdec]; module
  have hA : ‖-(ρ ^ n • (Fn x - Fn 0))‖ ≤ (ρ * (1 - κ * h)) ^ n * L₁ * (1 + ‖x‖) ^ 3 := by
    rw [norm_neg]
    exact B1.trans (mul_le_mul_of_nonneg_left hx3
      (mul_nonneg (pow_nonneg (mul_nonneg hρ hσ) n) hL₁))
  have hC : C₁ * δ₀ ≤ C₁ * δ₀ * (1 + ‖x‖) ^ 3 :=
    le_mul_of_one_le_right (mul_nonneg hC₁ hδ₀) (one_le_pow₀ ht)
  rw [hsplit]
  calc _ ≤ ‖-(ρ ^ n • (Fn x - Fn 0))‖ + ‖generator b u x - h⁻¹ • (stepOp b h u x - u x)‖ +
        ‖fderiv ℝ u x (b x - gradient V x)‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ (ρ * (1 - κ * h)) ^ n * L₁ * (1 + ‖x‖) ^ 3 + √h * (C₂ / 2 * (‖gradient V 0‖ + Λ + δ₀) ^ 2 +
          2 * C₃ / 3 * ((‖gradient V 0‖ + Λ + δ₀) ^ 3 +
            2 * √2 * ∫ g, ‖g‖ ^ 3 ∂stdGaussian 𝔼)) * (1 + ‖x‖) ^ 3 +
          C₁ * δ₀ * (1 + ‖x‖) ^ 3 := by linarith
    _ = _ := by ring

omit [Fintype ι] in
/-- If `‖e - c₀‖ ≤ τ Z` pointwise, then `E ‖e - E e‖⁴ ≤ τ⁴ E (Z + E Z)⁴`. -/
private lemma integral_norm_sub_integral_pow_four_le {μ : Measure 𝔼} [IsProbabilityMeasure μ]
    {e : 𝔼 → F'} (he : Integrable e μ) (c₀ : F') {τ : ℝ} {Z : 𝔼 → ℝ}
    (hZ : Integrable Z μ) (hZ4 : Integrable (fun x ↦ (Z x + ∫ y, Z y ∂μ) ^ 4) μ)
    (hb : ∀ x, ‖e x - c₀‖ ≤ τ * Z x) :
    ∫ x, ‖e x - ∫ y, e y ∂μ‖ ^ 4 ∂μ ≤ τ ^ 4 * ∫ x, (Z x + ∫ y, Z y ∂μ) ^ 4 ∂μ := by
  set M := ∫ y, Z y ∂μ
  have h1 : ‖(∫ y, e y ∂μ) - c₀‖ ≤ τ * M := by
    have : (∫ y, e y ∂μ) - c₀ = ∫ y, (e y - c₀) ∂μ := by
      rw [integral_sub he (integrable_const _), integral_const]; simp
    rw [this]
    exact (norm_integral_le_of_norm_le (hZ.const_mul τ) (ae_of_all _ hb)).trans_eq
      (integral_const_mul _ _)
  have h2 : ∀ x, ‖e x - ∫ y, e y ∂μ‖ ^ 4 ≤ τ ^ 4 * (Z x + M) ^ 4 := by
    intro x
    have : ‖e x - ∫ y, e y ∂μ‖ ≤ τ * (Z x + M) :=
      calc ‖e x - ∫ y, e y ∂μ‖ = ‖(e x - c₀) - ((∫ y, e y ∂μ) - c₀)‖ := by congr 1; abel
        _ ≤ ‖e x - c₀‖ + ‖(∫ y, e y ∂μ) - c₀‖ := norm_sub_le _ _
        _ ≤ τ * Z x + τ * M := add_le_add (hb x) h1
        _ = τ * (Z x + M) := by ring
    calc ‖e x - ∫ y, e y ∂μ‖ ^ 4 ≤ (τ * (Z x + M)) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) this 4
      _ = τ ^ 4 * (Z x + M) ^ 4 := mul_pow _ _ _
  calc ∫ x, ‖e x - ∫ y, e y ∂μ‖ ^ 4 ∂μ ≤ ∫ x, τ ^ 4 * (Z x + M) ^ 4 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun x ↦ by positivity) (hZ4.const_mul _)
          (ae_of_all _ h2)
    _ = τ ^ 4 * ∫ x, (Z x + M) ^ 4 ∂μ := integral_const_mul _ _

omit [Fintype ι] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] in
private lemma exists_step {K τ Λ : ℝ} (hK : 0 ≤ K) (hτ : 0 < τ) (hΛ : 0 ≤ Λ) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ 2 * Λ * h ≤ 1 ∧ √h * K ≤ τ / 3 := by
  set t := τ / (3 * (K + 1))
  have ht : 0 < t := by positivity
  refine ⟨min (min 1 (1 / (2 * Λ + 1))) (t ^ 2), by positivity,
    (min_le_left _ _).trans (min_le_left _ _), ?_, ?_⟩
  · have h1 : min (min 1 (1 / (2 * Λ + 1))) (t ^ 2) ≤ 1 / (2 * Λ + 1) :=
      (min_le_left _ _).trans (min_le_right _ _)
    calc 2 * Λ * min (min 1 (1 / (2 * Λ + 1))) (t ^ 2) ≤ 2 * Λ * (1 / (2 * Λ + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  · have h1 : √(min (min 1 (1 / (2 * Λ + 1))) (t ^ 2)) ≤ t := by
      rw [Real.sqrt_le_left ht.le]; exact min_le_right _ _
    calc √(min (min 1 (1 / (2 * Λ + 1))) (t ^ 2)) * K ≤ t * K := by gcongr
      _ ≤ τ / 3 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith

omit [Fintype ι] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] in
private lemma exists_pow_mul_le {q L ε : ℝ} (hq1 : q < 1) (hL : 0 ≤ L) (hε : 0 < ε) :
    ∃ n : ℕ, q ^ n * L ≤ ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (L + 1)) hq1
  refine ⟨n, (mul_le_mul_of_nonneg_right hn.le hL).trans ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

omit [Fintype ι] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] in
private lemma exists_pos_mul_le {k τ : ℝ} (hk : 0 ≤ k) (hτ : 0 < τ) : ∃ a > 0, k * a ≤ τ / 3 := by
  refine ⟨τ / (3 * (1 + k)), by positivity, ?_⟩
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

omit [Fintype ι] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] in
private lemma pow_four_mul_le {ξ N : ℝ} (hξ : 0 < ξ) (hN : 0 ≤ N) :
    (ξ / (1 + N)) ^ 4 * N ≤ ξ ^ 4 := by
  have h1 : N ≤ (1 + N) ^ 4 := (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (le_add_of_nonneg_right hN) (by norm_num))
  calc (ξ / (1 + N)) ^ 4 * N ≤ (ξ / (1 + N)) ^ 4 * (1 + N) ^ 4 := by gcongr
    _ = ξ ^ 4 := by rw [← mul_pow, div_mul_cancel₀ _ (by positivity)]

end Assembly

end TaylorAux

end LogConcave

open LogConcave

namespace IsSmoothLogConcave

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {μ : Measure (EuclideanSpace ℝ ι)} {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

omit [CompleteSpace F] in
/-- `∫ (s u - 𝓛_V u - f) dμ = s ∫ u dμ - ∫ f dμ` for `u` of polynomial growth through order two
and integrable `f`. -/
theorem integral_equationError (hμ : IsSmoothLogConcave μ V κ Λ) (s : ℝ)
    {u f : EuclideanSpace ℝ ι → F} (hu : HasPolyGrowth 2 u) (hf : Integrable f μ) :
    ∫ x, equationError V s u f x ∂μ = s • ∫ x, u x ∂μ - ∫ x, f x ∂μ := by
  have iu : Integrable u μ :=
    hμ.integrable_of_hasPolyGrowth (hu.mono (Nat.zero_le _))
  have iL : Integrable (generator (gradient V) u) μ :=
    hμ.integrable_of_hasPolyGrowth
      (hμ.toIsConvexPotential.hasPolyGrowth_generator (Nat.zero_le 1) hu)
  have i1 : Integrable (fun x ↦ s • u x) μ := iu.smul s
  have i2 : Integrable (fun x ↦ s • u x - generator (gradient V) u x) μ := i1.sub iL
  simp only [equationError]
  rw [integral_sub i2 hf, integral_sub i1 iL, integral_smul,
    hμ.integral_generator_eq_zero hu, sub_zero]

/-- **The equation error can be made small**: for `f` with bounded first three derivatives,
`s ≥ 0`, `s + κ > 0`, and `ξ > 0`, there are `a, h > 0` with `2Λh ≤ 1` and `n` such that the
discounted sum `u` of `f` for the mollified drift `b_a` has `E ‖e - E e‖⁴ ≤ ξ⁴` for the equation
error `e = s u - 𝓛_V u - f`. -/
theorem exists_integral_norm_equationError_le (hμ : IsSmoothLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → F} {L₁ L₂ L₃ : ℝ} (hf : HasBoundedDerivs f L₁ L₂ L₃) {s : ℝ}
    (hs : 0 ≤ s) (hsκ : 0 < s + κ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ a h : ℝ, ∃ n : ℕ, 0 < a ∧ 0 < h ∧ 2 * Λ * h ≤ 1 ∧
      ∫ x, ‖equationError V s (discountedSum (mollifiedDrift V a) s h n f) f x -
          ∫ y, equationError V s (discountedSum (mollifiedDrift V a) s h n f) f y ∂μ‖ ^ 4 ∂μ ≤
        ξ ^ 4 := by
  have hV := hμ.toIsConvexPotential
  have := hμ.isProbabilityMeasure
  have hΛ : 0 ≤ Λ := hV.curv_nonneg.trans hV.curv_le
  have hL₁ : 0 ≤ L₁ := (norm_nonneg _).trans (hf.norm_fderiv_le 0)
  have hL₂ : 0 ≤ L₂ := (norm_nonneg _).trans (hf.norm_iteratedFDeriv_two_le 0)
  have hL₃ : 0 ≤ L₃ := (norm_nonneg _).trans (hf.norm_iteratedFDeriv_three_le 0)
  have hZ1 : ∀ x : EuclideanSpace ℝ ι, 1 ≤ (1 + ‖x‖) ^ 3 := fun x ↦
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  have hZ : Integrable (fun x : EuclideanSpace ℝ ι ↦ (1 + ‖x‖) ^ 3) μ :=
    hμ.integrable_of_hasPolyGrowth (hasPolyGrowth_zero_iff.2 ⟨by fun_prop, 1, 3,
      fun x ↦ by rw [one_mul, Real.norm_of_nonneg (by positivity)]⟩)
  set M := ∫ x, (1 + ‖x‖) ^ 3 ∂μ with hMdef
  have hM : 0 ≤ M := integral_nonneg fun x ↦ zero_le_one.trans (hZ1 x)
  have hZ4 : Integrable (fun x : EuclideanSpace ℝ ι ↦ ((1 + ‖x‖) ^ 3 + M) ^ 4) μ := by
    refine hμ.integrable_of_hasPolyGrowth (hasPolyGrowth_zero_iff.2 ⟨by fun_prop,
      (1 + M) ^ 4, 12, fun x ↦ ?_⟩)
    rw [Real.norm_of_nonneg (by positivity), show (1 + M) ^ 4 * (1 + ‖x‖) ^ 12 =
      ((1 + M) * (1 + ‖x‖) ^ 3) ^ 4 by ring]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [hZ1 x]) 4
  set N := ∫ x, ((1 + ‖x‖) ^ 3 + M) ^ 4 ∂μ with hNdef
  have hN : 0 ≤ N := integral_nonneg fun x ↦ by positivity
  set τ := ξ / (1 + N) with hτdef
  have hτ : 0 < τ := by positivity
  obtain ⟨a, ha, haδ⟩ := TaylorAux.exists_pos_mul_le
    (by positivity : 0 ≤ L₁ / (s + κ) * Λ * √(Fintype.card ι)) hτ
  have hb := hV.isSmoothDrift_mollifiedDrift ha
  have hK : 0 ≤ (L₂ / (s + κ) + L₁ * (Λ / a) / (s + κ) ^ 2) / 2 *
      (‖gradient V 0‖ + Λ + Λ * a * √(Fintype.card ι)) ^ 2 +
      2 * (L₃ / (s + κ) + 3 * L₂ * (Λ / a) / (s + κ) ^ 2 +
        L₁ * (2 * Λ / a ^ 2 / (s + κ) ^ 2 + 3 * (Λ / a) ^ 2 / (s + κ) ^ 3)) / 3 *
      ((‖gradient V 0‖ + Λ + Λ * a * √(Fintype.card ι)) ^ 3 +
        2 * √2 * ∫ g, ‖g‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι)) := by
    have : 0 ≤ ∫ g, ‖g‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι) :=
      integral_nonneg fun _ ↦ by positivity
    positivity
  obtain ⟨h, hh, hh1, hΛh, hhK⟩ := TaylorAux.exists_step hK hτ hΛ
  have hq1 : (1 + s * h)⁻¹ * (1 - κ * h) < 1 := by
    rw [inv_mul_lt_iff₀ (by positivity), mul_one]
    nlinarith [mul_pos hsκ hh]
  obtain ⟨n, hn⟩ := TaylorAux.exists_pow_mul_le hq1 hL₁ (by positivity : 0 < τ / 3)
  refine ⟨a, h, n, ha, hh, hΛh, ?_⟩
  have hu := hb.hasBoundedDerivs_discountedSum hs hsκ hh hΛh hf n
  have hpt := TaylorAux.norm_equationError_sub_le hV hb (hV.norm_mollifiedDrift_sub_le ha.le) hf
    hs hh hh1 hΛh n hu
  have hpt' : ∀ x, ‖equationError V s (discountedSum (mollifiedDrift V a) s h n f) f x -
      -((1 + s * h)⁻¹ ^ n • (stepOp (mollifiedDrift V a) h)^[n] f 0)‖ ≤ τ * (1 + ‖x‖) ^ 3 := by
    intro x
    refine (hpt x).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have : L₁ / (s + κ) * (Λ * a * √(Fintype.card ι)) =
        L₁ / (s + κ) * Λ * √(Fintype.card ι) * a := by ring
    linarith
  have hup := hu.hasPolyGrowth
  have he : Integrable (equationError V s (discountedSum (mollifiedDrift V a) s h n f) f) μ :=
    hμ.integrable_of_hasPolyGrowth (hV.hasPolyGrowth_equationError s (hup.mono (by norm_num))
      (hf.hasPolyGrowth.mono (Nat.zero_le _)))
  refine (TaylorAux.integral_norm_sub_integral_pow_four_le he _ hZ hZ4 hpt').trans ?_
  exact TaylorAux.pow_four_mul_le hξ hN

end IsSmoothLogConcave

end ProbabilityTheory
