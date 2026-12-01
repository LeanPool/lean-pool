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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Interpolation.Weight

/-!
# Stein interpolation for one pseudo-expectation

Let `Y` be a random vector in `ℝ^ι` on a probability space `(Ω, P)` with a **Stein pair**
`(H, r)` of order `m` (`SoS.AntiConcentration.SteinPair`): `Y` is isotropic with moments through
order `2m`, `H` and `r` are square integrable, and `E [Yᵢ f(Y)] = E [(H ∇f(Y))ᵢ] + E [rᵢ f(Y)]`
for polynomials `f` of degree at most `m - 1`. Its bounds (`SoS.AntiConcentration.SteinBounds`):
`E S² ≤ K_s² I` for `S = (H + Hᵀ)/2`, `E Hᵀ H ≤ K_h² I`, `E r rᵀ ≤ η² I`, and
`Var Tr (B H) ≤ J ζ^α` for `B ≥ 0`, `Tr B ≤ 1`, `B ≤ ζ I`.

With `G` a standard Gaussian independent of `Y` (an inner integral against `gaussianReal 0 1`),
`Z_μ = ⟨μ, Y⟩ + √(1 - ‖μ‖²) G`, and the interpolation
`W_{ρ,μ}(v) = ⟨ρ v + (1 - ρ) μ, Y⟩ + √(1 - ρ²) √(1 - ‖μ‖²) G`
(`SoS.AntiConcentration.interpPoly`), a polynomial `q` in one variable has the **endpoint bound**
`E q(Z_μ) ≤ b` for `‖μ‖ ≤ 1` (`SoS.AntiConcentration.EndpointBound`) and a **derivative bound**
`E L' p(W_{ρ,μ}(v))² ≤ B²` for `p = q'`, `q''`, `‖μ‖ ≤ 1`, `ρ ∈ [0, 1]`, and sphere
pseudo-expectations `L'` of degree `2m` (`SoS.AntiConcentration.DerivBound`).

* `F(ρ) = E L q(W_{ρ,μ}(v))` (`SoS.AntiConcentration.interpValue`) has `F(0) = E q(Z_μ)`,
  `F(1) = L E q(⟨Y, v⟩)`, is continuous on `[0, 1]`, and for `0 < ρ < 1`
  `F'(ρ) = E L [{ρ (v_barᵀ H v_bar - (1 - ‖μ‖²)) + v_barᵀ H μ} q''(W)] + E L [⟨r, v_bar⟩ q'(W)]`,
  `v_bar = v - μ`
  (`SoS.AntiConcentration.hasDerivAt_interpValue`).
* **One-child bound** (`SoS.AntiConcentration.apply_expect_le_of_cov_le`): a sphere
  pseudo-expectation `L` of degree `≥ 2m` with `Σ ≤ ζ I` has
  `L E q(⟨Y, v⟩) ≤ b + B₂ [√V + (2 K_s + K_h) √ζ + √J ζ^{α/2} + η] + η B₁`,
  `V = E Var_L (vᵀ H v)`.

**Proof sketch.** Everything is polynomial, so `F` is computed in a polynomial ring with
indeterminates `x` (for `Y`), `g` (for `G`), and `v`, along the linear path
`W_ρ = ρ ⟨x, v⟩ + (1 - ρ) ⟨μ, x⟩ + √(1 - ρ²) √(1 - ‖μ‖²) g`, with no differentiation under the
integral; Gaussian integration by parts and the Stein identity give `F'(ρ)`. For the bound take
`μ = L v`; the mean value theorem gives `F(1) = F(0) + F'(c)` for some `0 < c < 1`. The
Cauchy–Schwarz inequality for `(D, D') ↦ E L (D D')` and the derivative bounds give
`F'(c) ≤ B₂ ‖A‖ + B₁ ‖⟨r, v_bar⟩‖`, `‖D‖ = √(E L D²)`, for the weight `A` of `q''(W)`, and
`‖A‖ ≤ √V + (2 K_s + K_h) √ζ + √J ζ^{α/2} + η`, `‖⟨r, v_bar⟩‖ ≤ η`.

The parts are in `…AntiConcentration.Interpolation.*`: `Basic` (the definitions), `Expectation`
(symbolic expectations as integrals), `Path` (the symbolic path and Gaussian averages),
`Derivative` (`F(0)`, `F(1)`, and `F'`), `CauchySchwarz` (Cauchy–Schwarz and Minkowski for `E L`),
and `Weight` (the bound on `‖A‖`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory ProbabilityTheory

namespace AntiConcentration.Interp

open Conditioning

section Final

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {Y : Ω → ι → ℝ} {H : Ω → Matrix ι ι ℝ} {r : Ω → ι → ℝ} {m ℓ : ℕ}
  {q : MvPolynomial (Fin 1) ℝ}

omit [DecidableEq ι] in
/-- The derivative bound `E L' p(W)² ≤ B²` for `L' = L`, as a bound on the root. -/
theorem sqrt_integral_le_of_derivBound {p : MvPolynomial (Fin 1) ℝ} {B : ℝ}
    (hB : DerivBound P Y p m B) (hB₀ : 0 ≤ B) (hℓ : 2 * m ≤ ℓ) (L : PseudoExpectation ι ℓ)
    (hL : L.Satisfies (sphereSystem ι)) {μ : ι → ℝ} (hμ : ∑ i, μ i ^ 2 ≤ 1) {ρ : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    √(∫ ω, ∫ g, L (aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) p ^ 2) ∂gaussianReal 0 1 ∂P) ≤ B := by
  have h := hB μ hμ ρ hρ₀ hρ₁ (L.mono hℓ) (hL.mono hℓ)
  simp only [PseudoExpectation.mono_apply] at h
  calc _ ≤ √(B ^ 2) := Real.sqrt_le_sqrt h
    _ = B := Real.sqrt_sq hB₀

/-- The derivative of the interpolation is at most `B₂ E + η B₁`. -/
theorem deriv_le [IsProbabilityMeasure P] (hY : SteinPair P Y H r m)
    {Ks Kh η J α : ℝ} (hb : SteinBounds P H r Ks Kh η J α) (hq : q.totalDegree ≤ m)
    {B₁ B₂ : ℝ} (hB₁ : DerivBound P Y (pderiv 0 q) m B₁)
    (hB₂ : DerivBound P Y (pderiv 0 (pderiv 0 q)) m B₂) (hB₁₀ : 0 ≤ B₁) (hB₂₀ : 0 ≤ B₂)
    (hℓ : 2 * m ≤ ℓ) (hℓ2 : 2 ≤ ℓ) (L : PseudoExpectation ι ℓ)
    (hL : L.Satisfies (sphereSystem ι)) {ζ : ℝ} (hζ : 0 ≤ ζ)
    (hcov : (ζ • (1 : Matrix ι ι ℝ) - L.cov).PosSemidef) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∫ ω, ∫ g, L ((C c * (centerSubst L.mean (quadForm (H ω)) - C (1 - ∑ i, L.mean i ^ 2)) +
          centerSubst L.mean (linForm (H ω *ᵥ L.mean))) *
            aeval (fun _ ↦ interpPoly c L.mean (Y ω) g) (pderiv 0 (pderiv 0 q)) +
        centerSubst L.mean (linForm (r ω)) * aeval (fun _ ↦ interpPoly c L.mean (Y ω) g)
          (pderiv 0 q)) ∂gaussianReal 0 1 ∂P ≤
      B₂ * (√(∫ ω, L.var (quadForm (H ω)) ∂P) + (2 * Ks + Kh) * √ζ + √J * ζ ^ (α / 2) + η) +
        η * B₁ := by
  have hμ := L.sum_mean_sq_le_one hL hℓ2
  have hd1 := ((totalDegree_pderiv_le 0 q).trans tsub_le_self).trans hq
  have hd2 := ((totalDegree_pderiv_le 0 _).trans tsub_le_self).trans hd1
  rw [integral_apply_add_interp hY L (isL2_weight hY _ c)
    (isL2_centerSubst_linForm hY.memLp_r _) _ _ hd2 hd1]
  have hE : 0 ≤ √(∫ ω, L.var (quadForm (H ω)) ∂P) + (2 * Ks + Kh) * √ζ +
      √J * ζ ^ (α / 2) + η := by
    have := hb.Ks_nonneg; have := hb.Kh_nonneg; have := hb.η_nonneg
    have := Real.rpow_nonneg hζ (α / 2)
    positivity
  refine add_le_add ?_ ?_
  · by_cases hq2 : pderiv 0 (pderiv 0 q) = 0
    · simp only [hq2, map_zero, mul_zero, integral_zero]
      exact mul_nonneg hB₂₀ hE
    have hm2 : 2 ≤ m := by
      have h1 := totalDegree_pderiv_add_one_le hq2
      have h2 := totalDegree_pderiv_add_one_le (p := q) (i := 0) fun h ↦ hq2 (by simp [h])
      omega
    refine (le_abs_self _).trans ((abs_integral_apply_mul_interp_le hY L (isL2_weight hY _ c)
      (fun ω ↦ totalDegree_weight_le _ c (H ω)) (by omega) _ _ hd2 (by omega)).trans ?_)
    rw [mul_comm B₂]
    exact mul_le_mul (sqrt_integral_weight_sq_le hY hm2 hb L hL (by omega) hζ hcov hc0 hc1)
      (sqrt_integral_le_of_derivBound hB₂ hB₂₀ hℓ L hL hμ hc0 hc1) (Real.sqrt_nonneg _) hE
  · refine (le_abs_self _).trans ((abs_integral_apply_mul_interp_le hY L
      (isL2_centerSubst_linForm hY.memLp_r _) (fun ω ↦ totalDegree_centerSubst_linForm_le _ _)
      (by omega) _ _ hd1 (by omega)).trans ?_)
    refine mul_le_mul ?_ (sqrt_integral_le_of_derivBound hB₁ hB₁₀ hℓ L hL hμ hc0 hc1)
      (Real.sqrt_nonneg _) hb.η_nonneg
    calc _ ≤ √(η ^ 2 * L.cov.trace) := Real.sqrt_le_sqrt
          (integral_apply_centerSubst_linForm_sq_le_trace L hℓ2 hY.memLp_r hb.residual_le)
      _ ≤ √(η ^ 2) := Real.sqrt_le_sqrt (mul_le_of_le_one_right (sq_nonneg η)
          (L.trace_cov_le_one hL hℓ2))
      _ = η := Real.sqrt_sq hb.η_nonneg

end Final

end AntiConcentration.Interp

namespace AntiConcentration

open Conditioning Interp

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} {Y : Ω → ι → ℝ} {H : Ω → Matrix ι ι ℝ} {r : Ω → ι → ℝ} {m ℓ : ℕ}
  {q : MvPolynomial (Fin 1) ℝ} [DecidableEq ι]

/-- **Stein interpolation for one pseudo-expectation**: a sphere pseudo-expectation of degree at
least `2m` with covariance `Σ ≤ ζ I` has
`L E q(⟨Y, v⟩) ≤ b + B₂ [√V + (2 K_s + K_h) √ζ + √J ζ^{α/2} + η] + η B₁`,
`V = E Var_L (vᵀ H v)`. -/
theorem apply_expect_le_of_cov_le [IsProbabilityMeasure P] (hY : SteinPair P Y H r m)
    {Ks Kh η J α : ℝ} (hb : SteinBounds P H r Ks Kh η J α) (hq : q.totalDegree ≤ m)
    {b B₁ B₂ : ℝ} (hend : EndpointBound P Y q b) (hB₁ : DerivBound P Y (pderiv 0 q) m B₁)
    (hB₂ : DerivBound P Y (pderiv 0 (pderiv 0 q)) m B₂) (hB₁₀ : 0 ≤ B₁) (hB₂₀ : 0 ≤ B₂)
    (hℓ : 2 * m ≤ ℓ) (L : PseudoExpectation ι ℓ) (hL : L.Satisfies (sphereSystem ι)) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hcov : (ζ • (1 : Matrix ι ι ℝ) - L.cov).PosSemidef) :
    L (momentExpect (measureMoment (P.map Y))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ))) q)) ≤
      b + B₂ * (√(∫ ω, L.var (quadForm (H ω)) ∂P) + (2 * Ks + Kh) * √ζ + √J * ζ ^ (α / 2) + η) +
        η * B₁ := by
  have hE : 0 ≤ √(∫ ω, L.var (quadForm (H ω)) ∂P) + (2 * Ks + Kh) * √ζ +
      √J * ζ ^ (α / 2) + η := by
    have := hb.Ks_nonneg; have := hb.Kh_nonneg; have := hb.η_nonneg
    have := Real.rpow_nonneg hζ (α / 2)
    positivity
  have hmvt : ∀ μ : ι → ℝ, ∑ i, μ i ^ 2 ≤ 1 → ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      interpValue P Y q L μ 1 - interpValue P Y q L μ 0 =
        ∫ ω, ∫ g, L ((C c * (centerSubst μ (quadForm (H ω)) - C (1 - ∑ i, μ i ^ 2)) +
            centerSubst μ (linForm (H ω *ᵥ μ))) *
              aeval (fun _ ↦ interpPoly c μ (Y ω) g) (pderiv 0 (pderiv 0 q)) +
          centerSubst μ (linForm (r ω)) * aeval (fun _ ↦ interpPoly c μ (Y ω) g) (pderiv 0 q))
          ∂gaussianReal 0 1 ∂P := fun μ hμ ↦ by
    obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (interpValue P Y q L μ) _ zero_lt_one
      (continuousOn_interpValue hY hq L μ)
      fun x hx ↦ hasDerivAt_interpValue hY hq L hμ hx.1 hx.2
    exact ⟨c, hc, by rw [h, sub_zero, div_one]⟩
  have h0 : ∀ μ : ι → ℝ, ∑ i, μ i ^ 2 ≤ 1 → interpValue P Y q L μ 0 ≤ b := fun μ hμ ↦ by
    rw [interpValue_zero]; exact hend μ hμ
  by_cases hq0 : pderiv 0 q = 0
  · obtain ⟨c, -, hc⟩ := hmvt 0 (by simp)
    simp only [hq0, map_zero, mul_zero, add_zero, integral_zero] at hc
    rw [← interpValue_one hY hq L 0]
    have := h0 0 (by simp)
    nlinarith [mul_nonneg hB₂₀ hE, mul_nonneg hb.η_nonneg hB₁₀]
  have hℓ2 : 2 ≤ ℓ := by
    have := totalDegree_pderiv_add_one_le hq0
    omega
  obtain ⟨c, hc, hF⟩ := hmvt L.mean (L.sum_mean_sq_le_one hL hℓ2)
  rw [← interpValue_one hY hq L L.mean]
  have := deriv_le hY hb hq hB₁ hB₂ hB₁₀ hB₂₀ hℓ hℓ2 L hL hζ hcov hc.1.le hc.2.le
  have := h0 L.mean (L.sum_mean_sq_le_one hL hℓ2)
  linarith

end AntiConcentration

end SoS
