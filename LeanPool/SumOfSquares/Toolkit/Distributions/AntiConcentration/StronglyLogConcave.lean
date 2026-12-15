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

public import LeanPool.SumOfSquares.LogConcave.Marginal
public import LeanPool.SumOfSquares.LogConcave.Smoothing
public import LeanPool.SumOfSquares.LogConcave.StronglyLogConcaveSteinPair
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.SubgaussianStein

/-!
# Anti-concentration of strongly log-concave laws

Let `X` be an isotropic random vector on `ℝ^ι` whose law `μ = p dx` is strongly
log-concave with curvature `κ > 0`: `p e^{κ ‖·‖²/2}` is log-concave, that is, `p = e^{-V}` with
`V - κ ‖·‖²/2` convex, `V = +∞` allowed (`ProbabilityTheory.IsStronglyLogConcaveLaw`,
`ProbabilityTheory.IsIsotropic`; then `κ ≤ 1` for nonempty `ι`). For `0 < δ ≤ 1` let
`ℓ = log (112/δ)`, `u = √(2^27 ℓ/κ)` (`SoS.AntiConcentration.stronglyLogConcaveScale`), and
`q(t) = q_{δ/u}(t/u)` the rescaled box majorant.

* **Anti-concentration of strongly log-concave laws**
  (`SoS.Derives.strongly_log_concave_anti_concentration`): for
  `m ≥ 2^26 ℓ/(κ δ²)` and `k ≥ 2^66 κ^{-4} δ^{-24}`, `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ (18 √2 + 2) δ`,
  in degree `2m + 6k + 2`, with size
  `(m + 3k + 2) (n + 1)^{m+3k+1} ((18 √2 + 2) δ + ‖q‖₁ E(1 + ‖X‖²)^m)`, `n = |ι|`. As `q ≥ 0`
  and `q ≥ 1` on `[-δ, δ]`, this certifies
  `P(|⟨X, v⟩| ≤ δ) ≤ (18 √2 + 2) δ` on the sphere.
* **The pseudo-expectation bounds**
  (`SoS.AntiConcentration.apply_expect_le_of_isStronglyLogConcaveLaw`, and
  `SoS.AntiConcentration.apply_expect_le_of_isSmoothStronglyLogConcave` for a density `∝ e^{-V}`
  with a `C²` potential, `κ I ≤ D²V ≤ Λ I`, `0 < κ ≤ Λ`,
  `ProbabilityTheory.IsSmoothStronglyLogConcave`): under the same hypotheses, every sphere
  pseudo-expectation of degree at least `2m + 6k + 2` has `L E q(⟨X, v⟩) ≤ (18 √2 + 2) δ`.

On the way, for the smooth case, the hypotheses of the interface
(`SoS.AntiConcentration.apply_expect_le`) and of `SoS.Derives.anti_concentration_of_mgf_le`, for
`H = Du` (`ProbabilityTheory.LogConcave.jacobian`) and `r = x + 𝓛_V u`
(`ProbabilityTheory.LogConcave.residual`):

* the Stein pair of every order, for `u` of polynomial growth through order two
  (`SoS.AntiConcentration.steinPair_jacobian`); its bounds `K_s = K_h = K`, `η`, `J`, `α = 1/2`
  from `‖Du‖ ≤ K`, `E ⟨r, c⟩² ≤ η² ‖c‖²`, and `Var Tr (B Du) ≤ J ζ^{1/2}`
  (`SoS.AntiConcentration.steinBounds_jacobian_of_le`), hence `K = κ⁻¹`, `J = 20/κ` for an
  approximate Stein solution `u` with `0 ≤ η ≤ 1` (`SoS.AntiConcentration.steinBounds_jacobian`);
* the moment generating function `E e^{⟨h, (X, G)⟩} ≤ e^{‖h‖²/(2κ)}` of `X` and an independent
  standard Gaussian `G` (`SoS.AntiConcentration.integrable_exp_jointLaw`,
  `SoS.AntiConcentration.integral_exp_jointLaw_le`);
* the density cap `√2` of the projections `Z_θ = ⟨θ, X⟩ + √(1 - ‖θ‖²) G`, `‖θ‖ ≤ 1`
  (`SoS.AntiConcentration.endpointLaw_le_sqrt_two_smul`);
* `steinIndex κ⁻¹ κ⁻¹ (20/κ) (1/2) (16/δ²) δ ≤ k` for `k ≥ 2^66 κ^{-4} δ^{-24}`
  (`SoS.AntiConcentration.steinIndex_le_of_stronglyLogConcave`);

and, if all moments of `μ` are finite, `L E F(X_ε) → L E F(X)` as `ε → 0` for the smoothed law of
`X_ε = (X + ε G')/√(1 + ε²)` (`SoS.AntiConcentration.tendsto_apply_momentExpect_smoothedLaw`).

**Proof sketch.** *Smooth laws*: work with `Y = WithLp.ofLp X`. Stein pair: the moments, the
entries of `Du`, and the coordinates of `r` are continuous of polynomial growth, hence square
integrable (`‖Δu‖ ≤ |ι| ‖D²u‖`, `‖∇V(x)‖ ≤ ‖∇V(0)‖ + Λ ‖x‖`); isotropy and the Stein identity for
polynomials are those of `μ`. Bounds: `‖Hc‖, ‖Hᵀc‖ ≤ ‖Du‖ ‖c‖ ≤ κ⁻¹ ‖c‖` pointwise, hence also
for `(H + Hᵀ)/2`; the residual and trace-variance bounds are those of the approximate Stein
solution. MGF: `E e^{⟨a, X⟩ + b G} = E e^{⟨a, X⟩} e^{b²/2} ≤ e^{‖a‖²/(2κ)} e^{b²/(2κ)}`, as
`κ ≤ 1`. Constants: with `t = 1/κ ≥ 1` and `w = 1/δ ≥ 1`, the four thresholds of `steinIndex` are
`1`, `24576 t² w⁶`, `192⁴ t⁴ w¹²`, and `64⁸ (20 t)⁴ w²⁴`, all at most `2^66 t⁴ w²⁴`. Take an
approximate Stein solution with `η = δ³/256`
(`ProbabilityTheory.IsSmoothStronglyLogConcave.exists_isSteinSolution`), so that
`η (16/δ + 16/δ²) = (δ² + δ)/16 ≤ δ/4`; with `c = 1/κ` the projections are sub-Gaussian, the
derivative bounds are `16 δ^{-r}`, and the endpoint bound is `(18 √2 + 1) δ` (density cap
`B = √2`), and the interface gives `(18 √2 + 2) δ`. *General laws*: `κ ≤ 1`, so for `ε > 0` the
smoothed law is isotropic and strongly log-concave with curvature in `[κ, (1 + ε²)/ε²]`
(`ProbabilityTheory.LogConcave.isSmoothStronglyLogConcave_smoothedLaw_of_le_one`), and the smooth
bound holds for it with the same `q`, `m`, and `k`; a log-concave law has all moments, each moment
of `X_ε` tends to that of `X`, and `L E q(⟨X, v⟩)` is a finite combination of moments.
*Certificate*: duality on the sphere from the pseudo-expectation bounds
(`SoS.Derives.anti_concentration_of_apply_expect_le`).

## References

* [S. Tiegel, *Dimension-independent anti-concentration certificates for log-concave
  distributions*][Tie26]
* [P. Raghavendra and M. Yau, *List decodable learning via sum of squares*][RY20]
* [S. Karmalkar, A. R. Klivans, and P. K. Kothari, *List-decodable linear regression*][KKK19]
-/

@[expose] public section

namespace SoS

open MvPolynomial MeasureTheory ProbabilityTheory ProbabilityTheory.LogConcave
open scoped RealInnerProductSpace Matrix

namespace AntiConcentration

/-- The scale `u = √(2^27 κ⁻¹ log (112/δ))` of the box majorant for a strongly log-concave law. -/
noncomputable def stronglyLogConcaveScale (κ δ : ℝ) : ℝ := √(2 ^ 27 * κ⁻¹ * Real.log (112 / δ))

/-- `steinIndex κ⁻¹ κ⁻¹ (20/κ) (1/2) (16/δ²) δ ≤ k` for `k ≥ 2^66 κ^{-4} δ^{-24}`, `0 < κ ≤ 1`,
and `0 < δ ≤ 1`. -/
theorem steinIndex_le_of_stronglyLogConcave {κ δ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {k : ℕ} (hk : 2 ^ 66 / (κ ^ 4 * δ ^ 24) ≤ k) :
    steinIndex κ⁻¹ κ⁻¹ (20 / κ) (1 / 2) (16 / δ ^ 2) δ ≤ k := by
  rw [steinIndex, Nat.ceil_le]
  refine le_trans ?_ hk
  set t := κ⁻¹ with ht
  set w := δ⁻¹ with hw
  have ht1 : 1 ≤ t := (one_le_inv₀ hκ).2 hκ1
  have hw1 : 1 ≤ w := (one_le_inv₀ hδ).2 hδ1
  have hT : 2 ^ 66 / (κ ^ 4 * δ ^ 24) = 2 ^ 66 * t ^ 4 * w ^ 24 := by
    rw [ht, hw]
    field_simp
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h20 : √(20 / κ) ^ 2 = 20 * t := by rw [Real.sq_sqrt (by positivity), ht]; ring
  have ht4 : 1 ≤ t ^ 4 := one_le_pow₀ ht1
  have hw24 : 1 ≤ w ^ 24 := one_le_pow₀ hw1
  have hw6 : w ^ 6 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
  have hw12 : w ^ 12 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
  have ht2 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
  have hP : 0 ≤ t ^ 4 * w ^ 24 := by positivity
  rw [hT]
  refine max_le (max_le (max_le ?_ ?_) ?_) ?_
  · nlinarith [mul_le_mul ht4 hw24 zero_le_one (by positivity)]
  · have e : (4 * √6 * (16 / δ ^ 2) * t / δ) ^ 2 = 4096 * √6 ^ 2 * t ^ 2 * w ^ 6 := by
      rw [hw]
      ring
    rw [e, h6]
    nlinarith [mul_le_mul ht2 hw6 (by positivity) (by positivity)]
  · have e : (4 * (16 / δ ^ 2) * (2 * t + t) / δ) ^ 4 = 192 ^ 4 * t ^ 4 * w ^ 12 := by
      rw [hw]
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hw12 (by positivity : (0 : ℝ) ≤ t ^ 4)]
  · have e : (4 * (16 / δ ^ 2) * √(20 / κ) / δ) ^ (4 / (1 / 2) : ℝ) =
        64 ^ 8 * (√(20 / κ) ^ 2) ^ 4 * w ^ 24 := by
      rw [show (4 / (1 / 2) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hw]
      ring
    rw [e, h20]
    nlinarith

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
  {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

/-! ### The Stein pair and its bounds -/

/-- **The Stein pair** of every order: `H = Du` and `r = x + 𝓛_V u`, for `u` of polynomial growth
through order two. -/
theorem steinPair_jacobian [DecidableEq ι] (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : HasPolyGrowth 2 u) (m : ℕ) :
    SteinPair μ WithLp.ofLp (jacobian u) (fun x ↦ ⇑(residual V u x)) m where
  aemeasurable := (PiLp.continuous_ofLp 2 _).aemeasurable
  integrable_pow := by
    refine (hμ.integrable_of_hasPolyGrowth (hasPolyGrowth_eval ((∑ i, X i ^ 2) ^ m) 0)).congr
      (ae_of_all _ fun x ↦ ?_)
    simp
  memLp_H i j := hμ.memLp_two_of_hasPolyGrowth (by
    simpa [jacobian, dirDeriv] using ((hu.dirDeriv (k := 1) (EuclideanSpace.single j 1)).mono
      (Nat.zero_le _)).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i))
  memLp_r i := hμ.memLp_two_of_hasPolyGrowth (by
    simpa using (hμ.toIsConvexPotential.hasPolyGrowth_residual hu).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i))
  isotropic i j := by
    have h := hiso.integral_inner_mul_inner (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply] at h
    exact h
  stein f _ i := hμ.integral_mul_eval hu f i

omit [Fintype ι] in
private theorem integral_le_of_le [IsProbabilityMeasure μ] {f : EuclideanSpace ℝ ι → ℝ} {b : ℝ}
    (h0 : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ b) : ∫ x, f x ∂μ ≤ b := by
  simpa using integral_mono_of_nonneg (ae_of_all _ h0) (integrable_const (μ := μ) b)
    (ae_of_all _ h)

variable [DecidableEq ι]

private theorem sum_jacobian_mulVec_sq_le_of_le {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} {K : ℝ} (hK : ‖fderiv ℝ u x‖ ≤ K) (c : ι → ℝ) :
    ∑ a, (jacobian u x *ᵥ c) a ^ 2 ≤ K ^ 2 * ∑ a, c a ^ 2 :=
  (sum_jacobian_mulVec_sq_le u x c).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hK 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private theorem sum_symmPart_mulVec_sq_le_of_le {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : EuclideanSpace ℝ ι} {K : ℝ} (hK : ‖fderiv ℝ u x‖ ≤ K) (c : ι → ℝ) :
    ∑ a, (Conditioning.symmPart (jacobian u x) *ᵥ c) a ^ 2 ≤ K ^ 2 * ∑ a, c a ^ 2 := by
  have h1 := sum_jacobian_mulVec_sq_le_of_le hK c
  have h2 := (sum_transpose_jacobian_mulVec_sq_le u x c).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hK 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have h3 : ∑ a, (Conditioning.symmPart (jacobian u x) *ᵥ c) a ^ 2 ≤
      (∑ a, (jacobian u x *ᵥ c) a ^ 2 + ∑ a, ((jacobian u x)ᵀ *ᵥ c) a ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    simp only [Conditioning.symmPart, Matrix.smul_mulVec, Matrix.add_mulVec, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul]
    nlinarith [sq_nonneg ((jacobian u x *ᵥ c) a - ((jacobian u x)ᵀ *ᵥ c) a)]
  linarith

/-- **The Stein bounds** `K_s = K_h = K`, `η`, `J`, `α = 1/2` of `H = Du` and `r = x + 𝓛_V u`,
from `‖Du‖ ≤ K`, `E ⟨r, c⟩² ≤ η² ‖c‖²`, and `Var Tr (B Du) ≤ J ζ^{1/2}` for `B ≥ 0` with
`Tr B ≤ 1` and `B ≤ ζ I`. -/
theorem steinBounds_jacobian_of_le [IsProbabilityMeasure μ]
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {K η J : ℝ} (hη : 0 ≤ η)
    (hDu : ∀ x, ‖fderiv ℝ u x‖ ≤ K)
    (hr : ∀ c, ∫ x, ⟪residual V u x, c⟫ ^ 2 ∂μ ≤ η ^ 2 * ‖c‖ ^ 2)
    (htr : ∀ (B : Matrix ι ι ℝ) (ζ : ℝ), B.PosSemidef → B.trace ≤ 1 → 0 ≤ ζ →
      (ζ • (1 : Matrix ι ι ℝ) - B).PosSemidef →
        variance (fun x ↦ (B * jacobian u x).trace) μ ≤ J * ζ ^ (1 / 2 : ℝ)) :
    SteinBounds μ (jacobian u) (fun x ↦ ⇑(residual V u x)) K K η J (1 / 2) where
  Ks_nonneg := (norm_nonneg _).trans (hDu 0)
  Kh_nonneg := (norm_nonneg _).trans (hDu 0)
  η_nonneg := hη
  α_pos := by norm_num
  α_le_one := by norm_num
  sqMeanLE_symmPart c := integral_le_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    fun x ↦ sum_symmPart_mulVec_sq_le_of_le (hDu x) c
  sqMeanLE c := integral_le_of_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    fun x ↦ sum_jacobian_mulVec_sq_le_of_le (hDu x) c
  residual_le c := by
    have h := hr (WithLp.toLp 2 c)
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
      PiLp.toLp_apply] using h
  variance_trace_le := htr

/-- **The Stein bounds** `K_s = K_h = κ⁻¹`, `η`, `J = 20/κ`, `α = 1/2` of an approximate Stein
solution, for `0 ≤ η ≤ 1`. -/
theorem steinBounds_jacobian (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) {η : ℝ} {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : IsSteinSolution μ V κ η u) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1) :
    SteinBounds μ (jacobian u) (fun x ↦ ⇑(residual V u x)) κ⁻¹ κ⁻¹ η (20 / κ) (1 / 2) := by
  have := hμ.toIsSmoothLogConcave.isProbabilityMeasure
  exact steinBounds_jacobian_of_le hη₀ hu.norm_fderiv_le
    (hu.integral_inner_residual_sq_le hμ.toIsSmoothLogConcave)
    fun B ζ hB htr hζ hBζ ↦ hu.variance_trace_le hμ hiso hη₀ hη₁ hB htr hζ hBζ

omit [DecidableEq ι]

/-! ### The joint law and the projections -/

private theorem sum_joint (h : Option ι → ℝ) (z : EuclideanSpace ℝ ι × ℝ) :
    ∑ o, h o * jointVec WithLp.ofLp z o =
      ⟪WithLp.toLp 2 fun i ↦ h (some i), z.1⟫ + h none * z.2 := by
  rw [Fintype.sum_option, add_comm, EuclideanSpace.inner_eq_star_dotProduct]
  simp [jointVec, dotProduct, mul_comm]

private theorem continuous_exp_sum (h : Option ι → ℝ) :
    Continuous fun x : Option ι → ℝ ↦ Real.exp (∑ o, h o * x o) := by
  fun_prop

/-- `e^{⟨h, (X, G)⟩}` is integrable. -/
theorem integrable_exp_jointLaw (hμ : IsSmoothStronglyLogConcave μ V κ Λ) (h : Option ι → ℝ) :
    Integrable (fun x ↦ Real.exp (∑ o, h o * x o)) (jointLaw μ WithLp.ofLp) := by
  rw [jointLaw_eq_map, integrable_map_measure (continuous_exp_sum h).aestronglyMeasurable
    (aemeasurable_jointVec (P := μ) (Y := WithLp.ofLp) (by fun_prop))]
  refine ((hμ.integrable_exp_inner (WithLp.toLp 2 fun i ↦ h (some i))).mul_prod
    (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (h none))).congr
    (ae_of_all _ fun z ↦ ?_)
  simp only [Function.comp_apply, sum_joint, Real.exp_add]

/-- **The moment generating function** of `(X, G)`: `E e^{⟨h, (X, G)⟩} ≤ e^{‖h‖²/(2κ)}`. -/
theorem integral_exp_jointLaw_le [Nonempty ι] (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (h : Option ι → ℝ) :
    ∫ x, Real.exp (∑ o, h o * x o) ∂jointLaw μ WithLp.ofLp ≤
      Real.exp (κ⁻¹ * (∑ o, h o ^ 2) / 2) := by
  have := hμ.toIsSmoothLogConcave.isProbabilityMeasure
  rw [jointLaw_eq_map,
    integral_map (aemeasurable_jointVec (P := μ) (Y := WithLp.ofLp) (by fun_prop))
      (continuous_exp_sum h).aestronglyMeasurable]
  simp only [sum_joint, Real.exp_add]
  rw [integral_prod_mul (fun x : EuclideanSpace ℝ ι ↦
      Real.exp ⟪WithLp.toLp 2 fun i ↦ h (some i), x⟫) fun g ↦ Real.exp (h none * g),
    integral_exp_mul_gaussianReal]
  have hκ := hμ.curv_pos
  have h1 := hμ.integral_exp_inner_le hiso.integral_id (WithLp.toLp 2 fun i ↦ h (some i))
  rw [EuclideanSpace.real_norm_sq_eq] at h1
  simp only at h1
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, Fintype.sum_option]
  have hb : h none ^ 2 / 2 ≤ κ⁻¹ * h none ^ 2 / 2 := by
    have : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ).2 (hμ.curv_le_one hiso)
    nlinarith [sq_nonneg (h none)]
  have e : (∑ i, h (some i) ^ 2) / (2 * κ) = κ⁻¹ * (∑ i, h (some i) ^ 2) / 2 := by
    field_simp
  rw [e]
  linarith

/-- **The density cap**: the projections `Z_θ`, `‖θ‖ ≤ 1`, have density at most `√2`. -/
theorem endpointLaw_le_sqrt_two_smul (hμ : IsSmoothLogConcave μ V κ Λ) (hiso : IsIsotropic μ)
    {θ : ι → ℝ} (hθ : ∑ i, θ i ^ 2 ≤ 1) :
    endpointLaw μ WithLp.ofLp θ ≤ ENNReal.ofReal √2 • volume := by
  have hn : ‖WithLp.toLp 2 θ‖ ^ 2 = ∑ i, θ i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  have e : (fun p : EuclideanSpace ℝ ι × ℝ ↦
      ∑ i, θ i * WithLp.ofLp p.1 i + √(1 - ∑ i, θ i ^ 2) * p.2) =
      fun z ↦ ⟪WithLp.toLp 2 θ, z.1⟫ + √(1 - ‖WithLp.toLp 2 θ‖ ^ 2) * z.2 := by
    funext z
    rw [hn, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [endpointLaw, e]
  exact hμ.map_le_sqrt_two_smul_volume hiso
    ((sq_le_one_iff₀ (norm_nonneg _)).1 (hn.trans_le hθ))

/-- `η (16/δ + 16/δ²) ≤ δ/4` for `η = δ³/256` and `0 < δ ≤ 1`. -/
private theorem eta_mul_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    δ ^ 3 / 256 * (16 / δ + 16 / δ ^ 2) ≤ δ / 4 := by
  rw [show δ ^ 3 / 256 * (16 / δ + 16 / δ ^ 2) = (δ ^ 2 + δ) / 16 by field_simp; ring]
  nlinarith

/-- The rescaled box majorant `q` for `u = √(2^27 log (112/δ)/κ)` has degree at most `m` for
`m ≥ 2^26 log (112/δ)/(κ δ²)`, `κ > 0`, and `0 < δ ≤ 1`. -/
private theorem totalDegree_scaledBoxMajorant_stronglyLogConcaveScale_le {δ : ℝ} (hκ : 0 < κ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m : ℕ} (hm : 2 ^ 26 * κ⁻¹ * Real.log (112 / δ) / δ ^ 2 ≤ m) :
    (scaledBoxMajorant (stronglyLogConcaveScale κ δ) δ).totalDegree ≤ m := by
  have hdeg := four_mul_boxIndex_div_sqrt_le (c := κ⁻¹.toNNReal) hδ hδ1
  rw [Real.coe_toNNReal _ (inv_pos.2 hκ).le] at hdeg
  unfold stronglyLogConcaveScale
  exact (totalDegree_scaledBoxMajorant_le _ _).trans (by exact_mod_cast hdeg.trans hm)

/-! ### The pseudo-expectation bounds -/

/-- **The pseudo-expectation bound for smooth laws**: for an isotropic strongly log-concave law
with curvature at least `κ`, `0 < δ ≤ 1`, `m ≥ 2^26 log (112/δ)/(κ δ²)`, and
`k ≥ 2^66 κ^{-4} δ^{-24}`, every sphere pseudo-expectation of degree at least `2m + 6k + 2` has
`L E q(⟨X, v⟩) ≤ (18 √2 + 2) δ` for the box majorant `q` rescaled to
`u = √(2^27 log (112/δ)/κ)`. -/
theorem apply_expect_le_of_isSmoothStronglyLogConcave
    (hμ : IsSmoothStronglyLogConcave μ V κ Λ) (hiso : IsIsotropic μ) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) {m k : ℕ} (hm : 2 ^ 26 * κ⁻¹ * Real.log (112 / δ) / δ ^ 2 ≤ m)
    (hk : 2 ^ 66 / (κ ^ 4 * δ ^ 24) ≤ k) {ℓ : ℕ} (hℓ : 2 * m + 6 * k + 2 ≤ ℓ)
    (L : PseudoExpectation ι ℓ) (hL : L.Satisfies (sphereSystem ι)) :
    L (momentExpect (measureMoment (μ.map WithLp.ofLp))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
          (scaledBoxMajorant (stronglyLogConcaveScale κ δ) δ))) ≤ (18 * √2 + 2) * δ := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (not_satisfies_sphereSystem_of_isEmpty (by omega) L hL).elim
  have := hμ.toIsSmoothLogConcave.isProbabilityMeasure
  have hκ := hμ.curv_pos
  have hc : 0 < κ⁻¹ := inv_pos.2 hκ
  obtain ⟨_, _, _, -, -, -, hu⟩ :=
    hμ.exists_isSteinSolution hiso.integral_id (η := δ ^ 3 / 256) (by positivity)
  have hη1 : δ ^ 3 / 256 ≤ 1 := by
    have : δ ^ 3 ≤ 1 := pow_le_one₀ hδ.le hδ1
    linarith
  have hY := steinPair_jacobian hμ.toIsSmoothLogConcave hiso
    (hu.hasPolyGrowth.mono (by norm_num)) m
  have hint := integrable_exp_jointLaw hμ
  have hmgf := integral_exp_jointLaw_le hμ hiso
  have hq := totalDegree_scaledBoxMajorant_stronglyLogConcaveScale_le hκ hδ hδ1 hm
  have hend := endpointBound_scaledBoxMajorant (c := κ⁻¹.toNNReal) hY.aemeasurable hδ hδ1
    (Real.toNNReal_pos.2 hc) (Real.sqrt_nonneg 2)
    (fun θ hθ ↦ endpointLaw_le_sqrt_two_smul hμ.toIsSmoothLogConcave hiso hθ)
    fun θ hθ ↦ hasSubgaussianMGF_endpointLaw_of_mgf_le hint hmgf hY.aemeasurable hc.le hθ
  rw [Real.coe_toNNReal _ hc.le] at hend
  have h := apply_expect_le hY (steinBounds_jacobian hμ hiso hu (by positivity) hη1) hq hδ hend
    (derivBound_scaledBoxMajorant_of_mgf_le hint hmgf hY.aemeasurable hY.integrable_pow hδ
      hδ1 (r := 1) (by norm_num) hq)
    (derivBound_scaledBoxMajorant_of_mgf_le hint hmgf hY.aemeasurable hY.integrable_pow hδ
      hδ1 (r := 2) (by norm_num) hq)
    (by positivity) (by positivity) (by rw [pow_one]; exact eta_mul_le hδ hδ1)
    (steinIndex_le_of_stronglyLogConcave hκ (hμ.curv_le_one hiso) hδ hδ1 hk) hℓ L hL
  linarith

/-- The moments of the law on `ι → ℝ` of a measure `ν` on Euclidean space are integrals against
`ν`. -/
theorem measureMoment_map_ofLp (ν : Measure (EuclideanSpace ℝ ι)) (β : ι →₀ ℕ) :
    measureMoment (ν.map WithLp.ofLp) β = ∫ x, ∏ i, x i ^ β i ∂ν :=
  integral_map (PiLp.continuous_ofLp 2 _).aemeasurable
    (by fun_prop : Continuous fun y : ι → ℝ ↦ ∏ i, y i ^ β i).aestronglyMeasurable

section Smoothing

open Filter
open scoped Topology

private theorem measureMoment_map_ofLp_eq_integral_eval (ν : Measure (EuclideanSpace ℝ ι))
    (β : ι →₀ ℕ) :
    measureMoment (ν.map WithLp.ofLp) β = ∫ x, eval (WithLp.ofLp x) (monomial β 1) ∂ν := by
  rw [measureMoment_map_ofLp]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [eval_monomial, one_mul, Finsupp.prod_fintype _ _ fun i ↦ pow_zero _]

/-- **The smoothing limit**: if all moments of `μ` are finite, then
`L E_ε F(X_ε) → L E F(X)` as `ε → 0`, for every linear `L` and polynomial `F` in `x` with
coefficients polynomials in `v`. -/
theorem tendsto_apply_momentExpect_smoothedLaw [IsProbabilityMeasure μ]
    (hmom : ∀ n : ℕ, Integrable (fun x ↦ ‖x‖ ^ n) μ) {ℓ : ℕ} (L : PseudoExpectation ι ℓ)
    (F : MvPolynomial ι (MvPolynomial ι ℝ)) :
    Tendsto (fun ε ↦ L (momentExpect (measureMoment ((smoothedLaw μ ε).map WithLp.ofLp)) F))
      (𝓝 0) (𝓝 (L (momentExpect (measureMoment (μ.map WithLp.ofLp)) F))) := by
  simp only [momentExpect, map_sum, map_smul, smul_eq_mul, measureMoment_map_ofLp_eq_integral_eval]
  exact tendsto_finsetSum _ fun β _ ↦ (tendsto_integral_eval_smoothedLaw hmom _).mul_const _

/-- **The pseudo-expectation bound**: for an isotropic strongly log-concave law `μ = p dx` with
curvature `κ > 0` (`p e^{κ ‖·‖²/2}` log-concave), `0 < δ ≤ 1`, `m ≥ 2^26 log (112/δ)/(κ δ²)`, and
`k ≥ 2^66 κ^{-4} δ^{-24}`, every sphere pseudo-expectation of degree at least `2m + 6k + 2` has
`L E q(⟨X, v⟩) ≤ (18 √2 + 2) δ` for the box majorant `q` rescaled to
`u = √(2^27 log (112/δ)/κ)`. -/
theorem apply_expect_le_of_isStronglyLogConcaveLaw {p : EuclideanSpace ℝ ι → ℝ}
    (hμ : IsStronglyLogConcaveLaw μ p κ) (hκ : 0 < κ) (hiso : IsIsotropic μ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m k : ℕ} (hm : 2 ^ 26 * κ⁻¹ * Real.log (112 / δ) / δ ^ 2 ≤ m)
    (hk : 2 ^ 66 / (κ ^ 4 * δ ^ 24) ≤ k) {ℓ : ℕ} (hℓ : 2 * m + 6 * k + 2 ≤ ℓ)
    (L : PseudoExpectation ι ℓ) (hL : L.Satisfies (sphereSystem ι)) :
    L (momentExpect (measureMoment (μ.map WithLp.ofLp))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
          (scaledBoxMajorant (stronglyLogConcaveScale κ δ) δ))) ≤ (18 * √2 + 2) * δ := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact (not_satisfies_sphereSystem_of_isEmpty (by omega) L hL).elim
  have := hμ.isProbabilityMeasure
  have hκ1 := hμ.curv_le_one hκ hiso
  refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_apply_momentExpect_smoothedLaw hμ.toIsLogConcaveLaw.integrable_norm_pow L _)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact apply_expect_le_of_isSmoothStronglyLogConcave
    (isSmoothStronglyLogConcave_smoothedLaw_of_le_one hμ hκ hκ1 hε) (isIsotropic_smoothedLaw hiso ε)
    hδ hδ1 hm hk hℓ L hL

end Smoothing

/-- `E(1 + ‖X‖²)^m < ∞` for `X = WithLp.ofLp Y`, `Y ∼ μ`, when `μ` is finite with all moments. -/
theorem integrable_one_add_sum_sq_pow_map_ofLp [IsFiniteMeasure μ]
    (hμ : ∀ n : ℕ, Integrable (fun x ↦ ‖x‖ ^ n) μ) (m : ℕ) :
    Integrable (fun x : ι → ℝ ↦ (1 + ∑ i, x i ^ 2) ^ m) (μ.map WithLp.ofLp) := by
  refine integrable_one_add_sum_sq_pow ((integrable_map_measure
    (Continuous.aestronglyMeasurable (by fun_prop)) (PiLp.continuous_ofLp 2 _).aemeasurable).2
    ((hμ (2 * m)).congr (ae_of_all _ fun x ↦ ?_)))
  simp [pow_mul, EuclideanSpace.real_norm_sq_eq]

end AntiConcentration

namespace Derives

open AntiConcentration

variable {ι : Type*} [Fintype ι]

/-- **Anti-concentration of strongly log-concave laws**: for an isotropic strongly
log-concave law `μ = p dx` on `ℝ^ι` with curvature `κ > 0` (`p e^{κ ‖·‖²/2}` log-concave),
`0 < δ ≤ 1`, `m ≥ 2^26 log (112/δ)/(κ δ²)`, and `k ≥ 2^66 κ^{-4} δ^{-24}`:
`{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ (18 √2 + 2) δ` for the box majorant `q` rescaled to
`u = √(2^27 log (112/δ)/κ)`, in degree `2m + 6k + 2`, with size
`(m + 3k + 2) (n + 1)^{m+3k+1} ((18 √2 + 2) δ + ‖q‖₁ E(1 + ‖X‖²)^m)`, `n = |ι|`.

Known; SoS proof in [Tie26, Theorem 1.2], in degree `O(κ⁻¹δ⁻² + δ⁻³⁰)`; here with explicit
constants, in the incomparable degree `O(κ⁻¹δ⁻² log(1/δ) + κ⁻⁴δ⁻²⁴)`. -/
theorem strongly_log_concave_anti_concentration
    {μ : Measure (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι → ℝ} {κ : ℝ}
    (hμ : IsStronglyLogConcaveLaw μ p κ) (hκ : 0 < κ) (hiso : IsIsotropic μ) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) {m k : ℕ} (hm : 2 ^ 26 * κ⁻¹ * Real.log (112 / δ) / δ ^ 2 ≤ m)
    (hk : 2 ^ 66 / (κ ^ 4 * δ ^ 24) ≤ k) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) (2 * m + 6 * k + 2) 0
      (((m : ℝ) + 3 * k + 2) * ((Fintype.card ι : ℝ) + 1) ^ (m + 3 * k + 1) *
        ((18 * √2 + 2) * δ + coeffNorm1 (scaledBoxMajorant (stronglyLogConcaveScale κ δ) δ) *
          ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂(μ.map WithLp.ofLp)))
      (C ((18 * √2 + 2) * δ) - momentExpect (measureMoment (μ.map WithLp.ofLp))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
          (scaledBoxMajorant (stronglyLogConcaveScale κ δ) δ))) := by
  have := hμ.isProbabilityMeasure
  rw [show 2 * m + 6 * k + 2 = 2 * (m + 3 * k + 1) by ring]
  refine (anti_concentration_of_apply_expect_le _ (coeff_scaledBoxMajorant_of_odd _ _)
    (totalDegree_scaledBoxMajorant_stronglyLogConcaveScale_le hκ hδ hδ1 hm) (by omega)
    (integrable_one_add_sum_sq_pow_map_ofLp hμ.integrable_norm_pow m) fun L hL ↦
      apply_expect_le_of_isStronglyLogConcaveLaw hμ hκ hiso hδ hδ1 hm hk (by omega) L hL).mono_size
        (le_of_eq ?_)
  rw [abs_of_nonneg (mul_nonneg (by positivity) hδ.le)]
  push_cast
  ring

end Derives

end SoS
