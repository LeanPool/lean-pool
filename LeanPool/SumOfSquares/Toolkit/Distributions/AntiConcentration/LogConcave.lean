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

public import LeanPool.SumOfSquares.LogConcave.DiscountedSteinPair
public import LeanPool.SumOfSquares.LogConcave.Envelope
public import LeanPool.SumOfSquares.LogConcave.Smoothing
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.StronglyLogConcave
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.PoincareStein
public import LeanPool.SumOfSquares.LogConcave.Products
public import LeanPool.SumOfSquares.Toolkit.Distributions.Poincare
public import LeanPool.SumOfSquares.Toolkit.Gaussian.Poincare

/-!
# Anti-concentration of log-concave laws

Let `X` be a random vector on `ℝ^ι` with an isotropic log-concave law `μ = p dx`
(`ProbabilityTheory.IsLogConcaveLaw`, `ProbabilityTheory.IsIsotropic`; uniform laws on convex
bodies are included) and Poincaré constant `P` (`ProbabilityTheory.HasPoincareConst`; then
`P ≥ 1` for nonempty `ι`). For `0 < δ ≤ 1` let `q` be the Laplace box majorant with
`a = 1/(16 (√P + 1))` (`SoS.AntiConcentration.laplaceMajorant`).

* **Anti-concentration of log-concave laws** (`SoS.Derives.log_concave_anti_concentration`): for
  `m ≥ 4 · 2^{⌊16 (√P + 1)/δ⌋}` and `k ≥ 2^148 P⁴ δ^{-36}`,
  `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ 3457 δ`, in degree `2m + 6k + 2`, with size
  `(m + 3k + 2) (n + 1)^{m+3k+1} (3457 δ + ‖q‖₁ E(1 + ‖X‖²)^m)`, `n = |ι|`. As `q ≥ 0` and
  `q ≥ 1` on `[-δ, δ]`, this certifies `P(|⟨X, v⟩| ≤ δ) ≤ 3457 δ` on the sphere.
* **Products of log-concave laws** (`SoS.Derives.anti_concentration_of_isLogConcave_pi`): if `X`
  has independent coordinates with log-concave densities, mean zero, and variance one, its law is
  an isotropic log-concave law (`ProbabilityTheory.isLogConcaveLaw_pi`,
  `ProbabilityTheory.isIsotropic_pi`) with Poincaré constant `1024/9`
  (`ProbabilityTheory.hasPoincareConst_pi_of_isLogConcave`), so for the Laplace box majorant `q`
  with `a = 3/560`, `m ≥ 4 · 2^{⌊560/(3δ)⌋}`, and `k ≥ 2^188/(6561 δ^36)`,
  `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ 3457 δ`, in degree `2m + 6k + 2`, with size
  `(m + 3k + 2) (n + 1)^{m+3k+1} (3457 δ + ‖q‖₁ E(1 + ‖X‖²)^m)`.
* **The pseudo-expectation bound** (`SoS.AntiConcentration.apply_expect_le_of_isLogConcaveLaw`):
  under the same hypotheses, every sphere pseudo-expectation of degree at least `2m + 6k + 2`
  has `L E q(⟨X, v⟩) ≤ 3457 δ`.

On the way, for a standard Gaussian `G` independent of `X`:

* for `μ` with Poincaré constant `P ≥ 1` and a finite second moment, the polynomial Poincaré
  inequality `E f² - (E f)² ≤ P ∑ₒ E (∂ₒ f)²` of the joint law of `(X, G)`
  (`SoS.AntiConcentration.momentExpect_sq_sub_sq_le_jointLaw`), and for isotropic `μ` its
  certified moments: `∏_{s=1}^j (1 + s²) P^j ‖a‖^{2j} - E ⟨a, (X, G)⟩^{2j}` is a sum of squares in
  `a` (`SoS.AntiConcentration.isSumSq_moment_jointLaw`);
* for isotropic smooth log-concave `μ` (`ProbabilityTheory.IsSmoothLogConcave`), the projections
  `Z_θ = ⟨θ, X⟩ + √(1 - ‖θ‖²) G`, `‖θ‖ ≤ 1`, have law at most `3 e^{-|t|/32} dt`
  (`SoS.AntiConcentration.endpointLaw_le_three_smul_withDensity_exp`), hence `E q(Z_θ) ≤ 3456 δ`
  (`SoS.AntiConcentration.endpointBound_laplaceMajorant_of_isSmoothLogConcave`), and with
  Poincaré constant `P` the pseudo-expectation bound `3457 δ`
  (`SoS.AntiConcentration.apply_expect_le_of_isSmoothLogConcave`);
* `steinIndex K K (8K) (1/2) (2^8/δ²) δ ≤ k` for `K = 2^14 P δ^{-3}` and `k ≥ 2^148 P⁴ δ^{-36}`
  (`SoS.AntiConcentration.steinIndex_le_of_logConcave`).

**Proof sketch.** *Joint Poincaré*: averaging over `x ∼ μ` turns a polynomial `h(x, g)` into a
polynomial `A_h(g)` with `A_h' = A_{∂_G h}`. For each `g` the Poincaré inequality of `μ` for the
slice `x ↦ f(x, g)` gives `A_{f²} - A_f² ≤ P ∑ᵢ A_{(∂ᵢ f)²}`; the Gaussian Poincaré inequality for
`A_f` (`SoS.integral_sq_sub_sq_le_gaussianReal`, from the Hermite expansion) and Jensen,
`A_h² ≤ A_{h²}`, give `E A_f² - (E A_f)² ≤ E (∂_G f)²`; add, with `P ≥ 1`. The
certified moments follow by `SoS.Derives.moment_le_of_poincare`, as `(X, G)` is centered.
*Smooth laws*: the discounted Stein pair with `η = δ³/2^14`
(`ProbabilityTheory.IsSmoothLogConcave.exists_stein_pair_of_hasPoincareConst`) gives a Stein pair
`(Du, x + 𝓛_V u)` with bounds `K_s = K_h = P/η`, `η`, `J = 8P/η`, `α = 1/2`
(`SoS.AntiConcentration.steinBounds_jacobian_of_le`); the certified moments give the derivative
bounds `B₁ = 2^11/δ` and `B₂ = 2^8/δ²`, as `a² P ≤ 2^{-8}`
(`SoS.AntiConcentration.derivBound_laplaceMajorant_of_sq_mul_le`); `a ≤ 1/32` and
`∫ q(t) e^{-a|t|} dt ≤ 1152 δ` give the endpoint bound
(`SoS.AntiConcentration.endpointBound_laplaceMajorant_of_le_three_smul`);
`η (B₁ + B₂) = δ²/8 + δ/64 ≤ δ/4`, and `SoS.AntiConcentration.apply_expect_le` concludes. The
four thresholds of `steinIndex` are `1`, `6 · 2^48 P² δ^{-12}`, `81 · 2^96 P⁴ δ^{-24}`, and
`2^148 P⁴ δ^{-36}`. *General laws*: for `ε > 0` the smoothed law is smooth log-concave,
isotropic, and has Poincaré constant `P`
(`ProbabilityTheory.LogConcave.isSmoothLogConcave_smoothedLaw`), so the smooth bound holds for it
with the same `q`, `m`, and `k`; each moment of `X_ε` tends to that of `X`, and `L E q(⟨X, v⟩)` is
a finite combination of moments (`SoS.AntiConcentration.tendsto_apply_momentExpect_smoothedLaw`).
*Certificate*: duality on the sphere from the pseudo-expectation bound
(`SoS.Derives.anti_concentration_of_apply_expect_le`).

## References

* [S. Tiegel, *Dimension-independent anti-concentration certificates for log-concave
  distributions*][Tie26]
* [S. Karmalkar, A. R. Klivans, and P. K. Kothari, *List-decodable linear regression*][KKK19]
* [A. Bakshi, P. K. Kothari, G. Rajendran, M. Tulsiani, and A. Vijayaraghavan, *Efficient
  certificates of anti-concentration beyond Gaussians*][BKRTV24]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset MeasureTheory ProbabilityTheory ProbabilityTheory.LogConcave Filter
open scoped RealInnerProductSpace Matrix Topology

/-! ### The Gaussian Poincaré inequality for polynomials on the line -/

section Gaussian

/-- The Gaussian Poincaré inequality `E_g[W²] - E_g[W]² ≤ E_g[‖∇W‖²]` for a real polynomial `W`. -/
private theorem gaussian_expect_sq_sub_sq_le {κ : Type*} [Fintype κ] (W : MvPolynomial κ ℝ) :
    Gaussian.expect (W ^ 2) - Gaussian.expect W ^ 2 ≤ Gaussian.expect (∑ c, pderiv c W ^ 2) := by
  classical
  obtain ⟨w, rfl⟩ := Gaussian.exists_eq_sum_hermiteMv W
  rw [Finsupp.sum, Gaussian.expect_sum_C_mul_hermiteMv_sq_sub_sq, Gaussian.expect_sum_pderiv_sq,
    sum_filter]
  refine sum_le_sum fun α _ ↦ ?_
  split_ifs with h
  · have : (1 : ℝ) ≤ α.degree := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 ((Finsupp.degree_eq_zero_iff α).not.2 h)
    nlinarith [sq_nonneg (w α)]
  · positivity

/-- **The Gaussian Poincaré inequality for polynomials on the line**:
`∫ g² dγ - (∫ g dγ)² ≤ ∫ (g')² dγ` for the standard Gaussian `γ` and every polynomial `g`. -/
theorem integral_sq_sub_sq_le_gaussianReal (g : Polynomial ℝ) :
    ∫ x, g.eval x ^ 2 ∂gaussianReal 0 1 - (∫ x, g.eval x ∂gaussianReal 0 1) ^ 2 ≤
      ∫ x, (Polynomial.derivative g).eval x ^ 2 ∂gaussianReal 0 1 := by
  have hW : ∀ (p : Polynomial ℝ) (x : Unit → ℝ),
      eval x (Polynomial.aeval (X () : MvPolynomial Unit ℝ) p) = p.eval (x ()) := fun p x ↦ by
    have h := Polynomial.aeval_algHom_apply (aeval x : MvPolynomial Unit ℝ →ₐ[ℝ] ℝ) (X ()) p
    rw [aeval_X, Polynomial.coe_aeval_eq_eval] at h
    rw [h]
    rfl
  have hd : pderiv () (Polynomial.aeval (X () : MvPolynomial Unit ℝ) g) =
      Polynomial.aeval (X ()) (Polynomial.derivative g) := by
    rw [Derivation.map_aeval, pderiv_X_self, smul_eq_mul, mul_one]
  have h := gaussian_expect_sq_sub_sq_le (Polynomial.aeval (X () : MvPolynomial Unit ℝ) g)
  rw [Fintype.sum_unique, hd] at h
  simp only [Gaussian.expect_eq_integral, map_pow, hW] at h
  have e : ∀ F : ℝ → ℝ, Continuous F →
      ∫ x : Unit → ℝ, F (x ()) ∂Measure.pi (fun _ ↦ gaussianReal 0 1) =
        ∫ y, F y ∂gaussianReal 0 1 := fun F hF ↦ integral_comp_eval hF.aestronglyMeasurable
  rwa [e (fun y ↦ g.eval y ^ 2) (by fun_prop), e (fun y ↦ g.eval y) (by fun_prop),
    e (fun y ↦ (Polynomial.derivative g).eval y ^ 2) (by fun_prop)] at h

end Gaussian

namespace AntiConcentration

/-- `steinIndex K K (8K) (1/2) (2^8/δ²) δ ≤ k` for `K = P/η`, `η = δ³/2^14`,
`k ≥ 2^148 P⁴ δ^{-36}`, `P ≥ 1`, and `0 < δ ≤ 1`. -/
theorem steinIndex_le_of_logConcave {P δ : ℝ} (hP1 : 1 ≤ P) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {k : ℕ}
    (hk : 2 ^ 148 * P ^ 4 / δ ^ 36 ≤ k) :
    steinIndex (P / (δ ^ 3 / 2 ^ 14)) (P / (δ ^ 3 / 2 ^ 14)) (8 * (P / (δ ^ 3 / 2 ^ 14)))
      (1 / 2) (2 ^ 8 / δ ^ 2) δ ≤ k := by
  rw [steinIndex, Nat.ceil_le]
  refine le_trans ?_ hk
  set w := δ⁻¹ with hw
  have hw1 : 1 ≤ w := (one_le_inv₀ hδ).2 hδ1
  have hK : P / (δ ^ 3 / 2 ^ 14) = 2 ^ 14 * P * w ^ 3 := by
    rw [hw]
    field_simp
  have hT : 2 ^ 148 * P ^ 4 / δ ^ 36 = 2 ^ 148 * P ^ 4 * w ^ 36 := by
    rw [hw]
    field_simp
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hJ : √(8 * (2 ^ 14 * P * w ^ 3)) ^ 2 = 2 ^ 17 * P * w ^ 3 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hP4 : 1 ≤ P ^ 4 := one_le_pow₀ hP1
  have hP2 : P ^ 2 ≤ P ^ 4 := pow_le_pow_right₀ hP1 (by norm_num)
  have hw36 : 1 ≤ w ^ 36 := one_le_pow₀ hw1
  have hw12 : w ^ 12 ≤ w ^ 36 := pow_le_pow_right₀ hw1 (by norm_num)
  have hw24 : w ^ 24 ≤ w ^ 36 := pow_le_pow_right₀ hw1 (by norm_num)
  have two_pow : ∀ {a b : ℕ}, a ≤ b → (2 : ℝ) ^ a ≤ 2 ^ b := fun h ↦
    pow_le_pow_right₀ (by norm_num) h
  have c1 : (1 : ℝ) ≤ 2 ^ 148 := one_le_pow₀ (by norm_num)
  have c2 : (2 : ℝ) ^ 48 * 6 ≤ 2 ^ 148 :=
    calc (2 : ℝ) ^ 48 * 6 ≤ 2 ^ 48 * 2 ^ 3 := by norm_num
      _ = 2 ^ 51 := by rw [← pow_add]
      _ ≤ 2 ^ 148 := two_pow (by norm_num)
  have c3 : ((3 : ℝ) * 2 ^ 24) ^ 4 ≤ 2 ^ 148 :=
    calc ((3 : ℝ) * 2 ^ 24) ^ 4 = 81 * 2 ^ 96 := by norm_num
      _ ≤ 2 ^ 7 * 2 ^ 96 := by norm_num
      _ = 2 ^ 103 := by rw [← pow_add]
      _ ≤ 2 ^ 148 := two_pow (by norm_num)
  rw [hT, hK]
  refine max_le (max_le (max_le ?_ ?_) ?_) ?_
  · calc (1 : ℝ) ≤ 1 * 1 := by norm_num
      _ ≤ 2 ^ 148 * (P ^ 4 * w ^ 36) :=
        mul_le_mul c1 (one_le_mul_of_one_le_of_one_le hP4 hw36) zero_le_one
          (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  · have e : (4 * √6 * (2 ^ 8 / δ ^ 2) * (2 ^ 14 * P * w ^ 3) / δ) ^ 2 =
        2 ^ 48 * √6 ^ 2 * P ^ 2 * w ^ 12 := by
      rw [hw]
      ring
    rw [e, h6]
    calc _ = (2 ^ 48 * 6) * (P ^ 2 * w ^ 12) := by ring
      _ ≤ 2 ^ 148 * (P ^ 4 * w ^ 36) :=
        mul_le_mul c2 (mul_le_mul hP2 hw12 (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  · have e : (4 * (2 ^ 8 / δ ^ 2) * (2 * (2 ^ 14 * P * w ^ 3) + 2 ^ 14 * P * w ^ 3) / δ) ^ 4 =
        (3 * 2 ^ 24) ^ 4 * P ^ 4 * w ^ 24 := by
      rw [hw]
      ring
    rw [e]
    calc _ = (3 * 2 ^ 24) ^ 4 * (P ^ 4 * w ^ 24) := by ring
      _ ≤ 2 ^ 148 * (P ^ 4 * w ^ 36) :=
        mul_le_mul c3 (mul_le_mul_of_nonneg_left hw24 (by positivity))
          (by positivity) (by positivity)
      _ = _ := (mul_assoc _ _ _).symm
  · have e : (4 * (2 ^ 8 / δ ^ 2) * √(8 * (2 ^ 14 * P * w ^ 3)) / δ) ^ (4 / (1 / 2) : ℝ) =
        2 ^ 80 * (√(8 * (2 ^ 14 * P * w ^ 3)) ^ 2) ^ 4 * w ^ 24 := by
      rw [show (4 / (1 / 2) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hw]
      ring
    have c4 : (2 : ℝ) ^ 80 * (2 ^ 17) ^ 4 = 2 ^ 148 := by rw [← pow_mul, ← pow_add]
    rw [e, hJ]
    refine le_of_eq ?_
    calc _ = (2 ^ 80 * (2 ^ 17) ^ 4) * (P ^ 4 * w ^ 36) := by ring
      _ = _ := by rw [c4, mul_assoc]

/-! ### The joint law of `X` and an independent Gaussian -/

section Joint

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} {P : ℝ}

/-- Integrating out `X ∼ μ`: `x^β ↦ E[X^{β.some}] g^{β none}`, a polynomial in the Gaussian
coordinate `g`, where `β.some` is the `ι`-part of `β`. -/
private noncomputable def xAvg (μ : Measure (EuclideanSpace ℝ ι)) :
    MvPolynomial (Option ι) ℝ →ₗ[ℝ] Polynomial ℝ :=
  (basisMonomials (Option ι) ℝ).constr ℝ fun β ↦
    Polynomial.monomial (β none) (measureMoment (μ.map WithLp.ofLp) β.some)

private theorem xAvg_monomial (β : Option ι →₀ ℕ) (r : ℝ) :
    xAvg μ (monomial β r) =
      Polynomial.monomial (β none) (r * measureMoment (μ.map WithLp.ofLp) β.some) := by
  have e : monomial β r = r • (basisMonomials (Option ι) ℝ) β := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, xAvg, Module.Basis.constr_basis, Polynomial.smul_monomial, smul_eq_mul]

/-- `d/dg` commutes with integrating out `X`. -/
private theorem derivative_xAvg (f : MvPolynomial (Option ι) ℝ) :
    Polynomial.derivative (xAvg μ f) = xAvg μ (pderiv none f) := by
  have h : Polynomial.derivative.comp (xAvg μ) = (xAvg μ).comp (pderiv none).toLinearMap :=
    (basisMonomials (Option ι) ℝ).ext fun β ↦ by
      simp only [coe_basisMonomials, LinearMap.comp_apply, Derivation.coeFn_coe, xAvg_monomial,
        pderiv_monomial, Polynomial.derivative_monomial]
      have hm : (β - Finsupp.single none 1).some = β.some := by
        ext i
        rw [Finsupp.some_apply, Finsupp.some_apply, Finsupp.tsub_apply,
          Finsupp.single_eq_of_ne (Option.some_ne_none i), tsub_zero]
      rw [hm, Finsupp.tsub_apply, Finsupp.single_eq_same]
      congr 1
      ring
  exact LinearMap.congr_fun h f

private theorem eval_xAvg (f : MvPolynomial (Option ι) ℝ) (g : ℝ) :
    (xAvg μ f).eval g =
      ∑ β ∈ f.support, f.coeff β * measureMoment (μ.map WithLp.ofLp) β.some * g ^ β none := by
  conv_lhs => rw [f.as_sum, map_sum]
  simp only [xAvg_monomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

/-- The slice `x ↦ f(x, g)` of `f` at the Gaussian coordinate `g`. -/
private noncomputable def sliceAt (g : ℝ) : MvPolynomial (Option ι) ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  aeval fun o ↦ o.elim (C g) X

omit [Fintype ι] in
private theorem eval_sliceAt (g : ℝ) (f : MvPolynomial (Option ι) ℝ) (x : ι → ℝ) :
    eval x (sliceAt g f) = eval (fun o ↦ o.elim g x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [sliceAt]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o h =>
    rw [map_mul, map_mul, h, map_mul]
    cases o <;> simp [sliceAt]

omit [Fintype ι] in
private theorem pderiv_sliceAt (g : ℝ) (i : ι) (f : MvPolynomial (Option ι) ℝ) :
    pderiv i (sliceAt g f) = sliceAt g (pderiv (some i) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [sliceAt]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o h =>
    rw [map_mul, Derivation.leibniz, h, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    cases o with
    | none => simp [sliceAt]
    | some j =>
      by_cases hij : i = j
      · subst hij
        simp [sliceAt]
      · simp [sliceAt, pderiv_X, Ne.symm hij]

/-- The moments of `(X, G)` are products of moments of `X` and of `G`. -/
private theorem measureMoment_jointLaw [SFinite μ] (β : Option ι →₀ ℕ) :
    measureMoment (jointLaw μ WithLp.ofLp) β =
      measureMoment (μ.map WithLp.ofLp) β.some * ∫ g, g ^ β none ∂gaussianReal 0 1 := by
  rw [measureMoment, jointLaw_eq_map, integral_map
    (aemeasurable_jointVec (P := μ) (Y := WithLp.ofLp) (by fun_prop))
    (by fun_prop : Continuous fun y : Option ι → ℝ ↦ ∏ o, y o ^ β o).aestronglyMeasurable,
    measureMoment_map_ofLp, ← integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  simp only [jointVec, Fintype.prod_option, Option.elim, Finsupp.some_apply]
  ring

/-- The expectation under `(X, G)` is the Gaussian expectation of the `X`-average. -/
private theorem momentExpect_jointLaw [SFinite μ] (f : MvPolynomial (Option ι) ℝ) :
    momentExpect (measureMoment (jointLaw μ WithLp.ofLp)) f =
      ∫ g, (xAvg μ f).eval g ∂gaussianReal 0 1 := by
  simp_rw [eval_xAvg]
  rw [integral_finsetSum _ fun β _ ↦ (Gaussian.integrable_pow_gaussianReal _).const_mul _,
    momentExpect]
  refine sum_congr rfl fun β _ ↦ ?_
  rw [measureMoment_jointLaw, integral_const_mul, smul_eq_mul]
  ring

/-- When `‖x‖` has finite moments of every order under a finite measure, every polynomial in
the coordinates is integrable. -/
private theorem integrable_eval [IsFiniteMeasure μ]
    (hmom : ∀ n : ℕ, Integrable (fun x ↦ ‖x‖ ^ n) μ) (p : MvPolynomial ι ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ eval (WithLp.ofLp x) p) μ := by
  have hm : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) := by fun_prop
  refine (integrable_eval_of_memLp (fun i ↦ (memLp_map_measure_iff
    (measurable_pi_apply i).aestronglyMeasurable hm.aemeasurable).2 ?_) le_rfl).comp_measurable hm
  exact (memLp_of_integrable_norm_pow aestronglyMeasurable_id (hmom _)).of_le (by fun_prop)
    (ae_of_all _ fun x ↦ PiLp.norm_apply_le x i)

/-- When `‖x‖` has finite moments of every order under a finite measure, every monomial
`∏ᵢ xᵢ^{nᵢ}` is integrable. -/
private theorem integrable_prod_pow [IsFiniteMeasure μ]
    (hmom : ∀ n : ℕ, Integrable (fun x ↦ ‖x‖ ^ n) μ) (n : ι → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ ∏ i, x i ^ n i) μ := by
  simpa using integrable_eval hmom (∏ i, X i ^ n i)

/-- The `X`-average at `g` is the integral of the slice at `g`. -/
private theorem eval_xAvg_eq_integral [IsFiniteMeasure μ]
    (hmom : ∀ n : ℕ, Integrable (fun x ↦ ‖x‖ ^ n) μ) (f : MvPolynomial (Option ι) ℝ) (g : ℝ) :
    (xAvg μ f).eval g = ∫ x, eval (WithLp.ofLp x) (sliceAt g f) ∂μ := by
  simp_rw [eval_sliceAt, eval_eq', Fintype.prod_option, Option.elim_none, Option.elim_some]
  rw [integral_finsetSum _ fun β _ ↦
    ((integrable_prod_pow hmom _).const_mul (g ^ β none)).const_mul _, eval_xAvg]
  refine sum_congr rfl fun β _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, measureMoment_map_ofLp]
  simp only [Finsupp.some_apply]
  ring

/-- **Jensen's inequality** `(E p)² ≤ E p²` for a polynomial `p`. -/
private theorem sq_integral_eval_le [IsProbabilityMeasure μ]
    (hmom : ∀ n : ℕ, Integrable (fun x ↦ ‖x‖ ^ n) μ) (p : MvPolynomial ι ℝ) :
    (∫ x, eval (WithLp.ofLp x) p ∂μ) ^ 2 ≤ ∫ x, eval (WithLp.ofLp x) p ^ 2 ∂μ := by
  have h2 := integrable_eval hmom (p ^ 2)
  simp_rw [map_pow] at h2
  have hm : MemLp (fun x : EuclideanSpace ℝ ι ↦ eval (WithLp.ofLp x) p) 2 μ :=
    (memLp_two_iff_integrable_sq ((continuous_eval p).comp
      (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable).2 h2
  have h := variance_nonneg (fun x : EuclideanSpace ℝ ι ↦ eval (WithLp.ofLp x) p) μ
  rw [variance_eq_sub hm] at h
  simp only [Pi.pow_apply] at h
  linarith

private theorem sq_eval_xAvg_le [IsProbabilityMeasure μ]
    (hmom : ∀ n : ℕ, Integrable (fun x ↦ ‖x‖ ^ n) μ) (f : MvPolynomial (Option ι) ℝ) (g : ℝ) :
    (xAvg μ f).eval g ^ 2 ≤ (xAvg μ (f ^ 2)).eval g := by
  rw [eval_xAvg_eq_integral hmom, eval_xAvg_eq_integral hmom, map_pow]
  simpa only [map_pow] using sq_integral_eval_le hmom (sliceAt g f)

omit [Fintype ι] in
private theorem integrable_eval_sq_gaussianReal (p : Polynomial ℝ) :
    Integrable (fun g ↦ p.eval g ^ 2) (gaussianReal 0 1) := by
  have h := Gaussian.integrable_eval_gaussianReal (p ^ 2)
  simp only [Polynomial.eval_pow] at h
  exact h

/-- **The polynomial Poincaré inequality of `(X, G)`**: for `μ` with Poincaré constant `P ≥ 1`
and a finite second moment, the moments of the joint law of `X ∼ μ` and an independent standard
Gaussian `G` satisfy `E f² - (E f)² ≤ P ∑ₒ E (∂ₒ f)²` for every polynomial `f`. -/
theorem momentExpect_sq_sub_sq_le_jointLaw [IsProbabilityMeasure μ]
    (hP : HasPoincareConst μ P) (hP1 : 1 ≤ P) (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ)
    (f : MvPolynomial (Option ι) ℝ) :
    momentExpect (measureMoment (jointLaw μ WithLp.ofLp)) (f ^ 2) -
        momentExpect (measureMoment (jointLaw μ WithLp.ofLp)) f ^ 2 ≤
      P * ∑ o, momentExpect (measureMoment (jointLaw μ WithLp.ofLp)) (pderiv o f ^ 2) := by
  have hmom := hP.integrable_norm_pow h2
  have hi := fun p : Polynomial ℝ ↦ Gaussian.integrable_eval_gaussianReal p
  have hi2 := fun p : Polynomial ℝ ↦ integrable_eval_sq_gaussianReal p
  have hA := eval_xAvg_eq_integral (μ := μ) hmom
  have h1 : ∀ g, (xAvg μ (f ^ 2)).eval g - (xAvg μ f).eval g ^ 2 ≤
      P * ∑ i, (xAvg μ (pderiv (some i) f ^ 2)).eval g := fun g ↦ by
    have h := hP.integral_eval_sq_sub_sq_le h2 (sliceAt g f)
    simp only [hA, map_pow, ← pderiv_sliceAt]
    exact h
  have hG := integral_sq_sub_sq_le_gaussianReal (xAvg μ f)
  rw [derivative_xAvg] at hG
  have hd : ∫ g, (xAvg μ (pderiv none f)).eval g ^ 2 ∂gaussianReal 0 1 ≤
      ∫ g, (xAvg μ (pderiv none f ^ 2)).eval g ∂gaussianReal 0 1 :=
    integral_mono (hi2 _) (hi _) fun g ↦ sq_eval_xAvg_le hmom _ g
  have hd0 : 0 ≤ ∫ g, (xAvg μ (pderiv none f ^ 2)).eval g ∂gaussianReal 0 1 :=
    integral_nonneg fun g ↦ (sq_nonneg _).trans (sq_eval_xAvg_le hmom _ g)
  have hI : ∫ g, ((xAvg μ (f ^ 2)).eval g - (xAvg μ f).eval g ^ 2) ∂gaussianReal 0 1 ≤
      ∫ g, P * ∑ i, (xAvg μ (pderiv (some i) f ^ 2)).eval g ∂gaussianReal 0 1 :=
    integral_mono ((hi _).sub (hi2 _)) ((integrable_finsetSum _ fun i _ ↦ hi _).const_mul P) h1
  rw [integral_sub (hi _) (hi2 _), integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hi _] at hI
  simp only [momentExpect_jointLaw, Fintype.sum_option]
  nlinarith [mul_le_mul_of_nonneg_right hP1 hd0]

/-- **Certified moments of `(X, G)`**: for isotropic `μ` with Poincaré constant `P ≥ 1`,
`∏_{s=1}^j (1 + s²) P^j ‖a‖^{2j} - E ⟨a, (X, G)⟩^{2j}` is a sum of squares in `a`. -/
theorem isSumSq_moment_jointLaw [IsProbabilityMeasure μ] (hiso : IsIsotropic μ)
    (hP : HasPoincareConst μ P) (hP1 : 1 ≤ P) (j : ℕ) :
    IsSumSq (C ((∏ s ∈ Icc 1 j, (1 + (s : ℝ) ^ 2)) * P ^ j) * (∑ o, X o ^ 2) ^ j -
      momentExpect (measureMoment (jointLaw μ WithLp.ofLp)) (pairing ^ (2 * j))) := by
  classical
  have h2 := hiso.integrable_norm_sq
  have hmom := hP.integrable_norm_pow h2
  refine (Derives.moment_le_of_poincare j ?_ ?_ (fun p _ ↦ ?_)
    fun f _ ↦ momentExpect_sq_sub_sq_le_jointLaw hP hP1 h2 f).isSumSq_of_empty
  · rw [measureMoment_jointLaw]
    simp [measureMoment_map_ofLp]
  · intro o
    rw [measureMoment_jointLaw]
    cases o with
    | none => simp [integral_id_gaussianReal]
    | some i =>
      have h := hiso.integral_inner_eq_zero (EuclideanSpace.single i (1 : ℝ))
      simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at h
      simp [measureMoment_map_ofLp, Finsupp.single_apply, h]
  · rw [momentExpect_jointLaw]
    exact integral_nonneg fun g ↦ (sq_nonneg _).trans (sq_eval_xAvg_le hmom p g)

end Joint

/-! ### The Laplace endpoint and the pseudo-expectation bound for smooth laws -/

section Smooth

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
  {V : EuclideanSpace ℝ ι → ℝ} {κ Λ P : ℝ}

/-- **The envelope of the projections**: for isotropic smooth log-concave `μ` and `‖θ‖ ≤ 1`,
`Z_θ = ⟨θ, X⟩ + √(1 - ‖θ‖²) G` has law at most `3` times `e^{-|t|/32} dt`. -/
theorem endpointLaw_le_three_smul_withDensity_exp (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) {θ : ι → ℝ} (hθ : ∑ i, θ i ^ 2 ≤ 1) :
    endpointLaw μ WithLp.ofLp θ ≤
      ENNReal.ofReal 3 • volume.withDensity fun t ↦ ENNReal.ofReal (Real.exp (-|t| / 32)) := by
  have hn : ‖WithLp.toLp 2 θ‖ ^ 2 = ∑ i, θ i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have e : (fun p : EuclideanSpace ℝ ι × ℝ ↦
      ∑ i, θ i * WithLp.ofLp p.1 i + √(1 - ∑ i, θ i ^ 2) * p.2) =
      fun z ↦ ⟪WithLp.toLp 2 θ, z.1⟫ + √(1 - ‖WithLp.toLp 2 θ‖ ^ 2) * z.2 := by
    funext z
    rw [hn, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [endpointLaw, e]
  exact hμ.map_le_three_smul_withDensity_exp hiso
    ((sq_le_one_iff₀ (norm_nonneg _)).1 (hn.trans_le hθ))

/-- **The Laplace endpoint** `E q(Z_θ) ≤ 3456 δ` for isotropic smooth log-concave `μ`, the
Laplace box majorant `q` with `a = 1/(16 (√P + 1))`, `P ≥ 1`, and `δ > 0`. -/
theorem endpointBound_laplaceMajorant_of_isSmoothLogConcave (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hP1 : 1 ≤ P) {δ : ℝ} (hδ : 0 < δ) :
    EndpointBound μ WithLp.ofLp (laplaceMajorant (1 / (16 * (√P + 1))) δ) (3456 * δ) := by
  have := hμ.isProbabilityMeasure
  have hs : 1 ≤ √P := Real.one_le_sqrt.2 hP1
  refine endpointBound_laplaceMajorant_of_le_three_smul (PiLp.continuous_ofLp 2 _).aemeasurable
    (fun _ hθ ↦ endpointLaw_le_three_smul_withDensity_exp hμ hiso hθ) (by positivity) ?_ hδ
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `η (2^11/δ + 2^8/δ²) ≤ δ/4` for `η = δ³/2^14` and `0 < δ ≤ 1`. -/
private theorem eta_mul_le_of_logConcave {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ ^ 3 / 2 ^ 14 * (2 ^ 11 / δ + 2 ^ 8 / δ ^ 2) ≤ δ / 4 := by
  rw [show δ ^ 3 / 2 ^ 14 * (2 ^ 11 / δ + 2 ^ 8 / δ ^ 2) = δ ^ 2 / 8 + δ / 64 by
    field_simp
    ring]
  nlinarith

/-- **The pseudo-expectation bound for smooth laws**: for isotropic smooth log-concave `μ` with
Poincaré constant `P ≥ 1`, `0 < δ ≤ 1`, `m ≥ 4 · 2^{⌊16 (√P + 1)/δ⌋}`, and `k ≥ 2^148 P⁴ δ^{-36}`,
every sphere pseudo-expectation of degree at least `2m + 6k + 2` has
`L E q(⟨X, v⟩) ≤ 3457 δ` for the Laplace box majorant `q` with `a = 1/(16 (√P + 1))`. -/
theorem apply_expect_le_of_isSmoothLogConcave (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hP : HasPoincareConst μ P) (hP1 : 1 ≤ P) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {m k : ℕ} (hm : 4 * 2 ^ ⌊16 * (√P + 1) / δ⌋₊ ≤ m)
    (hk : 2 ^ 148 * P ^ 4 / δ ^ 36 ≤ k) {ℓ : ℕ} (hℓ : 2 * m + 6 * k + 2 ≤ ℓ)
    (L : PseudoExpectation ι ℓ) (hL : L.Satisfies (sphereSystem ι)) :
    L (momentExpect (measureMoment (μ.map WithLp.ofLp))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
          (laplaceMajorant (1 / (16 * (√P + 1))) δ))) ≤ 3457 * δ := by
  classical
  have := hμ.isProbabilityMeasure
  have hη : 0 < δ ^ 3 / 2 ^ 14 := by positivity
  have hη1 : δ ^ 3 / 2 ^ 14 ≤ 1 / 2 := by
    have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ1
    linarith
  obtain ⟨u, hu3, hDu, hr, htr⟩ := hμ.exists_stein_pair_of_hasPoincareConst hiso hP hP1 hη hη1
  have hq : (laplaceMajorant (1 / (16 * (√P + 1))) δ).totalDegree ≤ m :=
    (totalDegree_laplaceMajorant_le _ δ).trans
      (by rwa [laplaceIndex, one_div_mul_eq_div, one_div_div])
  have hYm : Integrable (fun x : EuclideanSpace ℝ ι ↦ (∑ i, WithLp.ofLp x i ^ 2) ^ m) μ :=
    (hμ.integrable_norm_pow (2 * m)).congr (ae_of_all _ fun x ↦ by
      dsimp only
      rw [pow_mul, EuclideanSpace.real_norm_sq_eq])
  have hD := isSumSq_moment_jointLaw hiso hP hP1
  have hY : AEMeasurable (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) μ :=
    (PiLp.continuous_ofLp 2 _).aemeasurable
  have hac : (1 / (16 * (√P + 1))) ^ 2 * P ≤ 1 / 256 := by
    have hs : √P ^ 2 = P := Real.sq_sqrt (by linarith)
    have hs0 : 0 ≤ √P := Real.sqrt_nonneg P
    rw [div_pow, one_pow, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h1 := derivBound_laplaceMajorant_of_sq_mul_le hY hP1 (by positivity) hac hYm hδ hδ1 hq
    (r := 1) (by norm_num) fun j _ ↦ hD j
  have h2 := derivBound_laplaceMajorant_of_sq_mul_le hY hP1 (by positivity) hac hYm hδ hδ1 hq
    (r := 2) (by norm_num) fun j _ ↦ hD j
  rw [show 14 - 3 * 1 = 11 by norm_num, pow_one] at h1
  rw [show 14 - 3 * 2 = 8 by norm_num] at h2
  have h := apply_expect_le
    (steinPair_jacobian hμ hiso (hu3.mono (by norm_num)) m)
    (steinBounds_jacobian_of_le hη.le hDu hr htr) hq hδ
    (endpointBound_laplaceMajorant_of_isSmoothLogConcave hμ hiso hP1 hδ) h1 h2
    (by positivity) (by positivity) (eta_mul_le_of_logConcave hδ hδ1)
    (steinIndex_le_of_logConcave hP1 hδ hδ1 hk) hℓ L hL
  linarith

end Smooth

/-! ### Smoothing -/

section Smoothing

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} {P : ℝ}

/-- **The pseudo-expectation bound**: for an isotropic log-concave law `μ` on `ℝ^ι` with
Poincaré constant `P`, `0 < δ ≤ 1`, `m ≥ 4 · 2^{⌊16 (√P + 1)/δ⌋}`, and
`k ≥ 2^148 P⁴ δ^{-36}`, every sphere pseudo-expectation of degree at least `2m + 6k + 2` has
`L E q(⟨X, v⟩) ≤ 3457 δ` for the Laplace box majorant `q` with `a = 1/(16 (√P + 1))`. -/
theorem apply_expect_le_of_isLogConcaveLaw {p : EuclideanSpace ℝ ι → ℝ}
    (hμ : IsLogConcaveLaw μ p) (hiso : IsIsotropic μ) (hP : HasPoincareConst μ P) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m k : ℕ} (hm : 4 * 2 ^ ⌊16 * (√P + 1) / δ⌋₊ ≤ m)
    (hk : 2 ^ 148 * P ^ 4 / δ ^ 36 ≤ k) {ℓ : ℕ} (hℓ : 2 * m + 6 * k + 2 ≤ ℓ)
    (L : PseudoExpectation ι ℓ) (hL : L.Satisfies (sphereSystem ι)) :
    L (momentExpect (measureMoment (μ.map WithLp.ofLp))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
          (laplaceMajorant (1 / (16 * (√P + 1))) δ))) ≤ 3457 * δ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (not_satisfies_sphereSystem_of_isEmpty (by omega) L hL).elim
  have := hμ.isProbabilityMeasure
  have hP1 := hP.one_le hiso
  refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_apply_momentExpect_smoothedLaw
      (hP.integrable_norm_pow hiso.integrable_norm_sq) L _)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact apply_expect_le_of_isSmoothLogConcave (isSmoothLogConcave_smoothedLaw hμ hε)
    (isIsotropic_smoothedLaw hiso ε) (hasPoincareConst_smoothedLaw_of_one_le hP hP1 ε) hP1 hδ
    hδ1 hm hk hℓ L hL

end Smoothing

end AntiConcentration

namespace Derives

open AntiConcentration

variable {ι : Type*} [Fintype ι]

/-- **Anti-concentration of log-concave laws**: for an isotropic log-concave law on `ℝ^ι` with
Poincaré constant `P`, `0 < δ ≤ 1`, `m ≥ 4 · 2^{⌊16 (√P + 1)/δ⌋}`, and
`k ≥ 2^148 P⁴ δ^{-36}`: `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ 3457 δ` for the Laplace box majorant `q`
with `a = 1/(16 (√P + 1))`, in degree `2m + 6k + 2`, with size
`(m + 3k + 2) (n + 1)^{m+3k+1} (3457 δ + ‖q‖₁ E(1 + ‖X‖²)^m)`, `n = |ι|`.

Known; SoS proof in [Tie26, Theorem 1.2], in degree `exp(O(1/δ))` with unspecified constants and
through the KLS theorem; here with explicit constants and the Poincaré constant `P` as a
hypothesis. -/
theorem log_concave_anti_concentration {μ : Measure (EuclideanSpace ℝ ι)}
    {p : EuclideanSpace ℝ ι → ℝ} (hμ : IsLogConcaveLaw μ p) (hiso : IsIsotropic μ) {P : ℝ}
    (hP : HasPoincareConst μ P) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m k : ℕ}
    (hm : 4 * 2 ^ ⌊16 * (√P + 1) / δ⌋₊ ≤ m) (hk : 2 ^ 148 * P ^ 4 / δ ^ 36 ≤ k) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) (2 * m + 6 * k + 2) 0
      (((m : ℝ) + 3 * k + 2) * ((Fintype.card ι : ℝ) + 1) ^ (m + 3 * k + 1) *
        (3457 * δ + coeffNorm1 (laplaceMajorant (1 / (16 * (√P + 1))) δ) *
          ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂(μ.map WithLp.ofLp)))
      (C (3457 * δ) - momentExpect (measureMoment (μ.map WithLp.ofLp))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
          (laplaceMajorant (1 / (16 * (√P + 1))) δ))) := by
  have hq : (laplaceMajorant (1 / (16 * (√P + 1))) δ).totalDegree ≤ m :=
    (totalDegree_laplaceMajorant_le _ δ).trans
      (by rwa [laplaceIndex, one_div_mul_eq_div, one_div_div])
  have := hμ.isProbabilityMeasure
  rw [show 2 * m + 6 * k + 2 = 2 * (m + 3 * k + 1) by ring]
  refine (anti_concentration_of_apply_expect_le _ (coeff_laplaceMajorant_of_odd _ _) hq (by omega)
    (integrable_one_add_sum_sq_pow_map_ofLp hμ.integrable_norm_pow m) fun L hL ↦
      apply_expect_le_of_isLogConcaveLaw hμ hiso hP hδ hδ1 hm hk (by omega) L hL).mono_size
        (le_of_eq ?_)
  rw [abs_of_nonneg (mul_nonneg (by norm_num) hδ.le)]
  push_cast
  ring

/-- `variance id ν = 1` for a centered `ν` with `∫ x² dν = 1`. -/
private theorem variance_id_eq_one {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hmean : ∫ x, x ∂ν = 0) (hvar : ∫ x, x ^ 2 ∂ν = 1) : variance id ν = 1 := by
  have hint : Integrable (fun x : ℝ ↦ x ^ 2) ν := by
    by_contra h
    rw [integral_undef h] at hvar
    norm_num at hvar
  rw [variance_eq_sub ((memLp_two_iff_integrable_sq aestronglyMeasurable_id).2 hint)]
  simp only [Pi.pow_apply, id_eq, hvar, hmean]
  norm_num

/-- **Anti-concentration for products of log-concave laws**: let `X ∼ ∏ᵢ νᵢ` for probability
measures `νᵢ = pᵢ(x) dx` on `ℝ` with log-concave densities, mean zero, and variance one. For
`0 < δ ≤ 1`, `q` the Laplace box majorant with `a = 3/560`, `m ≥ 4 · 2^{⌊560/(3δ)⌋}`, and
`k ≥ 2^188/(6561 δ^36)`: `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ 3457 δ`, in degree `2m + 6k + 2`, with size
`(m + 3k + 2) (n + 1)^{m+3k+1} (3457 δ + ‖q‖₁ E(1 + ‖X‖²)^m)`, `n = |ι|`.

Known; for products, a case of [Tie26, Theorem 1.2], which uses the KLS theorem; here without it,
with the Poincaré constant `1024/9`. -/
theorem anti_concentration_of_isLogConcave_pi {p : ι → ℝ → ℝ} {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] (hp : ∀ i, IsLogConcave (p i))
    (hν : ∀ i, ν i = volume.withDensity fun x ↦ ENNReal.ofReal (p i x))
    (hmean : ∀ i, ∫ x, x ∂ν i = 0) (hvar : ∀ i, ∫ x, x ^ 2 ∂ν i = 1) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {m k : ℕ} (hm : 4 * 2 ^ ⌊560 / (3 * δ)⌋₊ ≤ m)
    (hk : 2 ^ 188 / (6561 * δ ^ 36) ≤ k) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) (2 * m + 6 * k + 2) 0
      (((m : ℝ) + 3 * k + 2) * ((Fintype.card ι : ℝ) + 1) ^ (m + 3 * k + 1) *
        (3457 * δ + coeffNorm1 (laplaceMajorant (3 / 560) δ) *
          ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂(Measure.pi ν)))
      (C (3457 * δ) - momentExpect (measureMoment (Measure.pi ν))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
          (laplaceMajorant (3 / 560) δ))) := by
  have hvar' : ∀ i, variance id (ν i) = 1 := fun i ↦ variance_id_eq_one (hmean i) (hvar i)
  have hs : √(1024 / 9 : ℝ) = 32 / 3 := by
    rw [show (1024 / 9 : ℝ) = (32 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h := log_concave_anti_concentration (m := m) (k := k) (isLogConcaveLaw_pi hp hν)
    (isIsotropic_pi hmean hvar') (hasPoincareConst_pi_of_isLogConcave hp hν hmean hvar') hδ hδ1
    (by rw [hs, show (16 : ℝ) * (32 / 3 + 1) / δ = 560 / (3 * δ) by ring]; exact hm)
    (by rwa [show (2 : ℝ) ^ 148 * (1024 / 9) ^ 4 / δ ^ 36 = 2 ^ 188 / (6561 * δ ^ 36) by ring])
  have hmap : ((Measure.pi ν).map (WithLp.toLp 2) : Measure (EuclideanSpace ℝ ι)).map
      WithLp.ofLp = Measure.pi ν := by
    rw [Measure.map_map (PiLp.volume_preserving_ofLp ι).measurable
      (PiLp.volume_preserving_toLp ι).measurable]
    exact Measure.map_id
  rwa [hmap, hs, show (1 : ℝ) / (16 * (32 / 3 + 1)) = 3 / 560 by norm_num] at h

end Derives

end SoS
