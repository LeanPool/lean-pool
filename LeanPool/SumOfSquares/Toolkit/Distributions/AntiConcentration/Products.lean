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

public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.Galerkin
public import LeanPool.SumOfSquares.Toolkit.Distributions.AntiConcentration.SubgaussianStein
public import LeanPool.SumOfSquares.DensityOfSums
public import LeanPool.SumOfSquares.SubgaussianMGF
public import LeanPool.SumOfSquares.UniformDistribution

/-!
# Anti-concentration for products of subgaussian Poincaré marginals

Let `X ∼ ∏ᵢ νᵢ` on `ℝ^ι` have independent coordinates with laws `νᵢ`, probability measures on
`ℝ`, and let `G` be a standard Gaussian independent of `X`.

* **The joint law** (`SoS.AntiConcentration.jointLaw_eq_pi`): the law of `(X, G)` is the product
  of the `νᵢ` and the standard Gaussian, in the coordinate `none`.
* **Its moment generating function** (`SoS.AntiConcentration.integrable_exp_jointLaw_pi`,
  `SoS.AntiConcentration.integral_exp_jointLaw_pi_le`): if `∫ e^{h x} dνᵢ ≤ e^{K h²/2}` for all
  `i` and `h`, and `K ≥ 1`, then `E e^{⟨h, (X, G)⟩} ≤ e^{K ‖h‖²/2}`.
* **The density of the projections** (`SoS.AntiConcentration.endpointLaw_le_smul_volume`): if
  `νᵢ ≤ L • volume` for all `i`, the law of `Z_θ = ⟨θ, X⟩ + √(1 - ‖θ‖²) G`, `‖θ‖ ≤ 1`, is at most
  `16 max(L, 1/√(2π)) • volume`.
* **Anti-concentration for products of subgaussian Poincaré marginals**
  (`SoS.Derives.anti_concentration_of_poincare_pi_of_mgf_le`): let the `νᵢ` have variance one,
  density at most `L` (`νᵢ ≤ L · volume`), the polynomial Poincaré inequality
  `∫ g² dνᵢ - (∫ g dνᵢ)² ≤ P ∫ (g')² dνᵢ` for polynomials `g` of degree at most `m - 1`, and
  `e^{hx}` integrable with `∫ e^{hx} dνᵢ ≤ e^{σ² h²/2}` for every real `h`. For `0 < δ ≤ 1`, `q`
  the box majorant rescaled to `u = √(2^27 σ² log (112/δ))`, `m ≥ 2^26 σ² log (112/δ)/δ²`, and
  `k ≥ 2^31 P² δ^{-12}`: `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ (288 max(L, 1/√(2π)) + 2) δ`, in degree
  `2m + 6k + 2`, with size
  `(m + 3k + 2) (n + 1)^{m+3k+1} ((288 max(L, 1/√(2π)) + 2) δ + ‖q‖₁ E(1 + ‖X‖²)^m)`,
  `n = |ι|`. The degree is `O(σ² δ^{-2} log (1/δ) + P² δ^{-12})`, independently of `|ι|`.
* **The solid cube** (`SoS.Derives.anti_concentration_uniform`): the uniform distribution on
  `[-√3, √3]^ι`, with `P = 3/2`, `σ = 1`, and `L = 1/(2√3)`
  (`ProbabilityTheory.integral_eval_sq_sub_sq_uniform_le`,
  `ProbabilityTheory.integral_exp_mul_uniform_le`): for `0 < δ ≤ 1`, `q` the box majorant rescaled
  to `u = √(2^27 log (112/δ))`, `m ≥ 2^26 log (112/δ)/δ²`, and `k ≥ 9 · 2^29 δ^{-12}`,
  `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ (288/√(2π) + 2) δ`, in degree `2m + 6k + 2`, with size
  `(m + 3k + 2) (n + 1)^{m+3k+1} ((288/√(2π) + 2) δ + ‖q‖₁ E(1 + ‖X‖²)^m)`.

**Proof sketch.** *Joint law*: the preimage of a box `∏ₒ sₒ` of `ℝ^{Option ι}` in
`ℝ^ι × ℝ` is `(∏ᵢ s_{some i}) × s_none`. *Moment generating function*: by Fubini,
`E e^{⟨h, (X, G)⟩} = E e^{h_none G} ∏ᵢ E e^{hᵢ Xᵢ} ≤ e^{h_none²/2} ∏ᵢ e^{K hᵢ²/2}`. *Density*:
`Z_θ` is the unit combination `(θ, √(1 - ‖θ‖²))` of the coordinates of `(X, G)`, whose laws are
at most `max(L, 1/√(2π)) • volume` (`ProbabilityTheory.gaussianReal_le_smul_volume`), so
`P(Z_θ ∈ [a, b]) ≤ 16 max(L, 1/√(2π)) (b - a)` (`ProbabilityTheory.measure_sum_mul_mem_Icc_le`),
and such interval bounds are a measure inequality
(`ProbabilityTheory.le_smul_volume_of_measure_Icc_le`). *Assembly*: the linear test gives
`P ≥ 1` (`SoS.AntiConcentration.Galerkin.one_le_of_poincare`); each `νᵢ` has all moments, is
centered (`ProbabilityTheory.HasSubgaussianMGF.integral_eq_zero`), and has
`1 = ∫ x² dνᵢ ≤ σ²` (`ProbabilityTheory.HasSubgaussianMGF.integral_sq_le`), so `m ≥ 2`. The
Galerkin kernels give a diagonal Stein pair of order `m` with `K_s = K_h = √P`, `η = 0`,
`J = P - 1`, and `α = 1` (`SoS.AntiConcentration.exists_steinPair_pi`), and
`SoS.Derives.anti_concentration_of_mgf_le` applies with `c = σ²` and
`B = 16 max(L, 1/√(2π))`; the three thresholds of `steinIndex √P √P (P - 1) 1 (16/δ²) δ` are
`24576 P δ^{-6}`, `192⁴ P² δ^{-12}`, and `64⁴ (P - 1)² δ^{-12}`, all at most `2^31 P² δ^{-12}`
(`SoS.AntiConcentration.Products.steinIndex_le`).

## References

* [S. Karmalkar, A. R. Klivans, and P. K. Kothari, *List-decodable linear regression*][KKK19]
* [A. Bakshi, P. K. Kothari, G. Rajendran, M. Tulsiani, and A. Vijayaraghavan, *Efficient
  certificates of anti-concentration beyond Gaussians*][BKRTV24]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory ProbabilityTheory

namespace AntiConcentration

/-! ### Product laws -/

section ProductLaw

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]

omit [Fintype ι] in
private theorem isProbabilityMeasure_elim (o : Option ι) :
    IsProbabilityMeasure (o.elim (gaussianReal 0 1) ν) := by
  cases o <;> dsimp only [Option.elim] <;> infer_instance

/-- **The joint law of a product law**: for `Y ∼ ∏ᵢ νᵢ`, the law of `(Y, G)` is the product of
the `νᵢ` and the standard Gaussian, in the coordinate `none`. -/
theorem jointLaw_eq_pi :
    jointLaw (Measure.pi ν) id = Measure.pi fun o : Option ι ↦ o.elim (gaussianReal 0 1) ν := by
  have := isProbabilityMeasure_elim (ν := ν)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [jointLaw_eq_map, Measure.map_apply_of_aemeasurable (aemeasurable_jointVec aemeasurable_id)
    (MeasurableSet.univ_pi hs)]
  have e : jointVec (id : (ι → ℝ) → ι → ℝ) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i ↦ s (some i)) ×ˢ s none := by
    ext z
    simp [jointVec, Option.forall]
    tauto
  rw [e, Measure.prod_prod, Measure.pi_pi, Fintype.prod_option, mul_comm]
  rfl

/-- `E e^{⟨h, (Y, G)⟩}` is finite for `Y ∼ ∏ᵢ νᵢ` when every `∫ e^{h x} dνᵢ` is. -/
theorem integrable_exp_jointLaw_pi
    (hint : ∀ i (h : ℝ), Integrable (fun x ↦ Real.exp (h * x)) (ν i)) (h : Option ι → ℝ) :
    Integrable (fun x ↦ Real.exp (∑ o, h o * x o)) (jointLaw (Measure.pi ν) id) := by
  have := isProbabilityMeasure_elim (ν := ν)
  rw [jointLaw_eq_pi]
  simp_rw [Real.exp_sum]
  refine Integrable.fintype_prod (f := fun o x ↦ Real.exp (h o * x)) fun o ↦ ?_
  cases o with
  | none => exact integrable_exp_mul_gaussianReal _
  | some i => exact hint i _

/-- **The subgaussian bound for the joint law of a product law**: if
`∫ e^{h x} dνᵢ ≤ e^{K h²/2}` for all `i` and `h`, with `K ≥ 1`, then
`E e^{⟨h, (Y, G)⟩} ≤ e^{K ‖h‖²/2}` for `Y ∼ ∏ᵢ νᵢ`. -/
theorem integral_exp_jointLaw_pi_le {K : ℝ} (hK : 1 ≤ K)
    (hmgf : ∀ i (h : ℝ), ∫ x, Real.exp (h * x) ∂ν i ≤ Real.exp (K * h ^ 2 / 2))
    (h : Option ι → ℝ) :
    ∫ x, Real.exp (∑ o, h o * x o) ∂jointLaw (Measure.pi ν) id ≤
      Real.exp (K * (∑ o, h o ^ 2) / 2) := by
  have := isProbabilityMeasure_elim (ν := ν)
  rw [jointLaw_eq_pi]
  simp_rw [Real.exp_sum]
  rw [integral_fintype_prod_eq_prod (fun o x ↦ Real.exp (h o * x)), mul_sum, sum_div,
    Real.exp_sum]
  refine prod_le_prod₀ (fun o _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le) fun o _ ↦ ?_
  cases o with
  | none =>
    refine (integral_exp_mul_gaussianReal _).trans_le (Real.exp_le_exp.2 ?_)
    nlinarith [mul_nonneg (sub_nonneg.2 hK) (sq_nonneg (h none))]
  | some i => exact hmgf i _

/-- **The density of the projections of a product law**: if `νᵢ ≤ L • volume` for all `i`, the
law of `Z_θ = ⟨θ, Y⟩ + √(1 - ‖θ‖²) G`, `Y ∼ ∏ᵢ νᵢ`, `‖θ‖ ≤ 1`, is at most
`16 max(L, 1/√(2π)) • volume`. -/
theorem endpointLaw_le_smul_volume {L : ℝ} (hL : ∀ i, ν i ≤ ENNReal.ofReal L • volume)
    {θ : ι → ℝ} (hθ : ∑ i, θ i ^ 2 ≤ 1) :
    endpointLaw (Measure.pi ν) id θ ≤
      ENNReal.ofReal (16 * max L (√(2 * Real.pi))⁻¹) • volume := by
  have hg : Measurable fun x : Option ι → ℝ ↦ ∑ o, o.elim (√(1 - ∑ i, θ i ^ 2)) θ * x o :=
    (by fun_prop : Continuous fun x : Option ι → ℝ ↦
      ∑ o, o.elim (√(1 - ∑ i, θ i ^ 2)) θ * x o).measurable
  have := isProbabilityMeasure_endpointLaw (P := Measure.pi ν) aemeasurable_id θ
  have := isProbabilityMeasure_elim (ν := ν)
  have hle : ∀ o : Option ι, o.elim (gaussianReal 0 1) ν ≤
      ENNReal.ofReal (max L (√(2 * Real.pi))⁻¹) • volume := fun o ↦ by
    cases o with
    | none =>
      have h := gaussianReal_le_smul_volume 0 one_ne_zero
      rw [NNReal.coe_one, mul_one] at h
      exact h.trans (by gcongr; exact le_max_right _ _)
    | some i => exact (hL i).trans (by gcongr; exact le_max_left _ _)
  refine le_smul_volume_of_measure_Icc_le (by positivity) fun a b _ ↦ ?_
  rw [endpointLaw_eq_map aemeasurable_id, Measure.map_apply hg measurableSet_Icc, jointLaw_eq_pi]
  exact measure_sum_mul_mem_Icc_le hle (sum_endpointWeight_sq hθ) a b

end ProductLaw

namespace Products

/-! ### The number of conditioning rounds -/

/-- The number of conditioning rounds for a product: `steinIndex ≤ 2^31 P² δ^{-12}`. -/
theorem steinIndex_le {P δ : ℝ} (hP : 1 ≤ P) (hδ : 0 < δ) (hδ1 : δ ≤ 1) {k : ℕ}
    (hk : 2 ^ 31 * P ^ 2 / δ ^ 12 ≤ k) : steinIndex √P √P (P - 1) 1 (16 / δ ^ 2) δ ≤ k := by
  rw [steinIndex, Nat.ceil_le]
  refine le_trans ?_ hk
  set w := δ⁻¹ with hw
  have hw1 : 1 ≤ w := one_le_inv₀ hδ |>.2 hδ1
  have hs : √P ^ 2 = P := Real.sq_sqrt (by linarith)
  have h6 : √6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs1 : √(P - 1) ^ 2 = P - 1 := Real.sq_sqrt (by linarith)
  have hT : 2 ^ 31 * P ^ 2 / δ ^ 12 = 2 ^ 31 * P ^ 2 * w ^ 12 := by rw [hw]; ring
  have hP2 : 1 ≤ P ^ 2 := one_le_pow₀ hP
  have hw12 : 1 ≤ w ^ 12 := one_le_pow₀ hw1
  have hw6 : w ^ 6 ≤ w ^ 12 := pow_le_pow_right₀ hw1 (by norm_num)
  have hPP : P ≤ P ^ 2 := by nlinarith
  rw [hT]
  refine max_le (max_le (max_le ?_ ?_) ?_) ?_
  · nlinarith [mul_le_mul hP2 hw12 zero_le_one (by positivity)]
  · have e : (4 * √6 * (16 / δ ^ 2) * √P / δ) ^ 2 = 4096 * √6 ^ 2 * √P ^ 2 * w ^ 6 := by
      rw [hw]
      ring
    rw [e, h6, hs]
    have := mul_le_mul hPP hw6 (by positivity) (by positivity)
    nlinarith [mul_nonneg (zero_le_one.trans hP) (pow_nonneg (zero_le_one.trans hw1) 6)]
  · have e : (4 * (16 / δ ^ 2) * (2 * √P + √P) / δ) ^ 4 = 192 ^ 4 * (√P ^ 2) ^ 2 * w ^ 12 := by
      rw [hw]
      ring
    rw [e, hs]
    nlinarith [mul_nonneg (zero_le_one.trans hP2) (zero_le_one.trans hw12)]
  · have e : (4 * (16 / δ ^ 2) * √(P - 1) / δ) ^ ((4 : ℝ) / 1) =
        64 ^ 4 * (√(P - 1) ^ 2) ^ 2 * w ^ 12 := by
      rw [div_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, hw]
      ring
    rw [e, hs1]
    have h1 : (P - 1) ^ 2 ≤ P ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hw12)]

/-- `2^26 σ² log (112/δ)/δ² ≥ 2` for `σ² ≥ 1` and `0 < δ ≤ 1`. -/
private theorem two_le_boxDegree {σ δ : ℝ} (hσ : 1 ≤ σ ^ 2) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    2 ≤ 2 ^ 26 * σ ^ 2 * Real.log (112 / δ) / δ ^ 2 := by
  have hℓ := Real.one_sub_inv_le_log_of_pos (show 0 < 112 / δ by positivity)
  rw [inv_div] at hℓ
  have hℓ' : 1 / 2 ≤ Real.log (112 / δ) := by linarith
  have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul hσ hℓ' (by norm_num) (by linarith)]

end Products

end AntiConcentration

namespace Derives

open AntiConcentration AntiConcentration.Products

variable {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
  [∀ i, IsProbabilityMeasure (ν i)] {P L δ : ℝ} {m k : ℕ}

/-- **Anti-concentration for products of subgaussian Poincaré marginals**: let `X ∼ ∏ᵢ νᵢ` for
probability measures `νᵢ` on `ℝ` of variance one with density at most `L`, the polynomial Poincaré
inequality `∫ g² dνᵢ - (∫ g dνᵢ)² ≤ P ∫ (g')² dνᵢ` for polynomials `g` of degree at most `m - 1`,
and `e^{hx}` integrable with `∫ e^{hx} dνᵢ ≤ e^{σ² h²/2}` for every real `h`. For `0 < δ ≤ 1`, `q`
the box majorant rescaled to `u = √(2^27 σ² log (112/δ))`, `m ≥ 2^26 σ² log (112/δ)/δ²`, and
`k ≥ 2^31 P²/δ^12`: `{‖v‖² = 1} ⊢ E q(⟨X, v⟩) ≤ (288 max(L, 1/√(2π)) + 2) δ`, in degree
`2m + 6k + 2`, with size
`(m + 3k + 2) (n + 1)^{m+3k+1} ((288 max(L, 1/√(2π)) + 2) δ + ‖q‖₁ E(1 + ‖X‖²)^m)`, `n = |ι|`.

No SoS source found; [KKK19, Lemma 5.7] (Boolean directions, identically distributed coordinates
with light tails, degree `O(δ⁻² log²(1/δ))`), [BKRTV24, Theorem 3.1] (another formulation, for a
larger class, degree growing with the dimension), and [Tie26, Theorem 1.2] (log-concave laws in
degree `exp(O(1/δ))`, strongly log-concave laws in degree polynomial in `1/δ`) are incomparable SoS
proofs; here all unit directions, in degree polynomial in `1/δ` and independent of the dimension,
also for coordinates that are not log-concave. -/
theorem anti_concentration_of_poincare_pi_of_mgf_le {σ : ℝ}
    (hL : ∀ i, ν i ≤ ENNReal.ofReal L • volume) (hvar : ∀ i, ∫ x, x ^ 2 ∂ν i = 1)
    (hpoinc : ∀ i, ∀ g : Polynomial ℝ, g.natDegree + 1 ≤ m →
      ∫ x, g.eval x ^ 2 ∂ν i - (∫ x, g.eval x ∂ν i) ^ 2 ≤
        P * ∫ x, (Polynomial.derivative g).eval x ^ 2 ∂ν i)
    (hint : ∀ i (h : ℝ), Integrable (fun x ↦ Real.exp (h * x)) (ν i))
    (hmgf : ∀ i (h : ℝ), ∫ x, Real.exp (h * x) ∂ν i ≤ Real.exp (σ ^ 2 * h ^ 2 / 2))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hm : 2 ^ 26 * σ ^ 2 * Real.log (112 / δ) / δ ^ 2 ≤ m)
    (hk : 2 ^ 31 * P ^ 2 / δ ^ 12 ≤ k) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) (2 * m + 6 * k + 2) 0
      (((m : ℝ) + 3 * k + 2) * ((Fintype.card ι : ℝ) + 1) ^ (m + 3 * k + 1) *
        ((288 * max L (√(2 * Real.pi))⁻¹ + 2) * δ +
          coeffNorm1 (scaledBoxMajorant (√(2 ^ 27 * σ ^ 2 * Real.log (112 / δ))) δ) *
            ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂(Measure.pi ν)))
      (C ((288 * max L (√(2 * Real.pi))⁻¹ + 2) * δ) -
        momentExpect (measureMoment (Measure.pi ν))
          (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
            (scaledBoxMajorant (√(2 ^ 27 * σ ^ 2 * Real.log (112 / δ))) δ))) := by
  classical
  rcases isEmpty_or_nonempty ι with _ | _
  · refine (derives_sphere_of_isEmpty _ _ _ _ (m + 3 * k + 1) m).mono_size (le_of_eq ?_)
    rw [abs_of_nonneg (mul_nonneg (add_nonneg (mul_nonneg (by norm_num)
      ((inv_nonneg.2 (Real.sqrt_nonneg _)).trans (le_max_right _ _))) (by norm_num)) hδ.le)]
    push_cast
    ring
  have i₀ : ι := Classical.arbitrary ι
  have hX : ∀ i, HasSubgaussianMGF id (σ ^ 2).toNNReal (ν i) := fun i ↦
    ⟨hint i, fun t ↦ by simpa [mgf, Real.coe_toNNReal _ (sq_nonneg σ)] using hmgf i t⟩
  have hmean : ∀ i, ∫ x, x ∂ν i = 0 := fun i ↦ (hX i).integral_eq_zero
  have hσ : 1 ≤ σ ^ 2 := by
    simpa [hvar i₀, Real.coe_toNNReal _ (sq_nonneg σ)] using (hX i₀).integral_sq_le
  have hm2 : 2 ≤ m := by exact_mod_cast (two_le_boxDegree hσ hδ hδ1).trans hm
  have hP : 1 ≤ P := Galerkin.one_le_of_poincare (N := 1) le_rfl (hmean i₀) (hvar i₀)
    fun g hg ↦ hpoinc i₀ g (by omega)
  obtain ⟨τ, hY, hb⟩ := exists_steinPair_pi hm2
    (fun i ↦ integrable_pow_of_integrable_exp_mul one_ne_zero (hint i 1) (hint i (-1)) _)
    hmean hvar hpoinc
  have h := anti_concentration_of_mgf_le hY hb
    (integrable_exp_jointLaw_pi hint) (integral_exp_jointLaw_pi_le hσ hmgf)
    (B := 16 * max L (√(2 * Real.pi))⁻¹)
    (fun θ hθ ↦ endpointLaw_le_smul_volume hL hθ) hδ hδ1 hm
    (steinIndex_le hP hδ hδ1 hk) (by rw [zero_mul]; positivity)
  rwa [Measure.map_id, show 18 * (16 * max L (√(2 * Real.pi))⁻¹) + 2 =
    288 * max L (√(2 * Real.pi))⁻¹ + 2 by ring] at h

private theorem max_inv_eq :
    max (2 * √3)⁻¹ (√(2 * Real.pi))⁻¹ = (√(2 * Real.pi))⁻¹ := by
  refine max_eq_right (inv_anti₀ (Real.sqrt_pos.2 (by positivity)) ?_)
  rw [show (2 : ℝ) * √3 = √(2 ^ 2 * 3) by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_le_four])

/-- **Anti-concentration for the solid cube**: for the uniform distribution on
`[-√3, √3]^ι` (centered, variance one), `0 < δ ≤ 1`, `q` the box majorant rescaled to
`u = √(2^27 log (112/δ))`, `m ≥ 2^26 log (112/δ)/δ²`, and `k ≥ 9 · 2^29/δ^12`:
`{‖v‖² = 1} ⊢ E q(⟨ω, v⟩) ≤ (288/√(2π) + 2) δ`, in degree `2m + 6k + 2`, with size
`(m + 3k + 2) (n + 1)^{m+3k+1} ((288/√(2π) + 2) δ + ‖q‖₁ E(1 + ‖ω‖²)^m)`, `n = |ι|`.

Known; for the uniform distribution on a cube, a case of [Tie26, Theorem 1.2], in degree
`exp(O(1/δ))` through the KLS theorem; here in degree polynomial in `1/δ`, with explicit
constants. -/
theorem anti_concentration_uniform (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hm : 2 ^ 26 * Real.log (112 / δ) / δ ^ 2 ≤ m) (hk : 2 ^ 31 * (3 / 2) ^ 2 / δ ^ 12 ≤ k) :
    Derives (System.eqs {∑ i, X i ^ 2 - 1} : System ι) (2 * m + 6 * k + 2) 0
      (((m : ℝ) + 3 * k + 2) * ((Fintype.card ι : ℝ) + 1) ^ (m + 3 * k + 1) *
        ((288 * (√(2 * Real.pi))⁻¹ + 2) * δ +
          coeffNorm1 (scaledBoxMajorant (√(2 ^ 27 * Real.log (112 / δ))) δ) *
            ∫ x, (1 + ∑ i, x i ^ 2) ^ m ∂(Measure.pi fun _ : ι ↦ volume[|Set.Icc (-√3) √3])))
      (C ((288 * (√(2 * Real.pi))⁻¹ + 2) * δ) - momentExpect (measureMoment
          (Measure.pi fun _ : ι ↦ volume[|Set.Icc (-√3) √3]))
        (aeval (fun _ : Fin 1 ↦ (pairing : MvPolynomial ι (MvPolynomial ι ℝ)))
          (scaledBoxMajorant (√(2 ^ 27 * Real.log (112 / δ))) δ))) := by
  have h := anti_concentration_of_poincare_pi_of_mgf_le
    (ν := fun _ : ι ↦ volume[|Set.Icc (-√3) √3]) (P := 3 / 2) (L := (2 * √3)⁻¹) (σ := 1)
    (fun _ ↦ uniform_le_smul_volume) (fun _ ↦ integral_sq_uniform)
    (fun _ g _ ↦ integral_eval_sq_sub_sq_uniform_le g)
    (fun _ h ↦ integrable_uniform (by fun_prop))
    (fun _ h ↦ by rw [one_pow, one_mul]; exact integral_exp_mul_uniform_le h)
    hδ hδ1 (by rwa [one_pow, mul_one]) hk
  rwa [max_inv_eq, one_pow, mul_one] at h

end Derives

end SoS
