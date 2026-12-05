/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187GroundBranchTaylor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# C187 Pass B, Lemma 3: occupation-moment bounds for the Feynman–Kac Taylor terms

The path law, its exponential occupation moment, and the Feynman–Kac
identification are inputs. The bounds below are valid for each starting point.
-/

@[expose] public section

open Asymptotics MeasureTheory Filter
open scoped ENNReal Topology

namespace C187

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The square-root endpoint moment, to be used for square-integrable integrands. -/
noncomputable def realL2Size (μ : Measure Ω) (F : Ω → ℝ) : ℝ :=
  Real.sqrt (∫ ω, ‖F ω‖ ^ 2 ∂μ)

private theorem realL2Size_nonneg (μ : Measure Ω) (F : Ω → ℝ) :
    0 ≤ realL2Size μ F := Real.sqrt_nonneg _

/-- A finite exponential moment of absolute occupation at twice the chosen
rate controls the path-space L² norm needed for Cauchy–Schwarz. -/
theorem feynmanKac_exponential_L2_of_moment (μ : Measure Ω) (A J : Ω → ℝ)
    {r M : ℝ} (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hA : AEStronglyMeasurable A μ) (hAJ : ∀ᵐ ω ∂μ, ‖A ω‖ ≤ J ω)
    (hExp : (∫⁻ ω, ENNReal.ofReal (Real.exp (2 * r * J ω)) ∂μ) ≤ ENNReal.ofReal (M ^ 2)) :
    MemLp (fun ω => Real.exp (r * ‖A ω‖)) 2 μ ∧
      realL2Size μ (fun ω => Real.exp (r * ‖A ω‖)) ≤ M := by
  let G := fun ω => Real.exp (r * ‖A ω‖)
  have hG : AEStronglyMeasurable G μ := by dsimp [G]; fun_prop
  have hsq : ∀ᵐ ω ∂μ, ‖G ω‖ ^ 2 ≤ Real.exp (2 * r * J ω) := by
    filter_upwards [hAJ] with ω hω
    change ‖Real.exp (r * ‖A ω‖)‖ ^ 2 ≤ _
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), sq, ← Real.exp_add]
    apply Real.exp_le_exp_of_le
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hω (by positivity)
  have hlin : (∫⁻ ω, ENNReal.ofReal (‖G ω‖ ^ 2) ∂μ) ≤ ENNReal.ofReal (M ^ 2) :=
    (lintegral_mono_ae (hsq.mono fun _ hω => ENNReal.ofReal_le_ofReal hω)).trans hExp
  have hSqMeas : AEStronglyMeasurable (fun ω => ‖G ω‖ ^ 2) μ := hG.norm.pow 2
  have hnonneg : 0 ≤ᵐ[μ] (fun ω => ‖G ω‖ ^ 2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  have hSq : Integrable (fun ω => ‖G ω‖ ^ 2) μ :=
    ⟨hSqMeas, (hasFiniteIntegral_iff_ofReal hnonneg).2
      (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  have hMem : MemLp G 2 μ := by
    apply (integrable_norm_rpow_iff hG (by norm_num) (by norm_num)).1
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hSq
  refine ⟨hMem, ?_⟩
  change Real.sqrt (∫ ω, ‖G ω‖ ^ 2 ∂μ) ≤ M
  rw [← Real.sqrt_sq hM]
  apply Real.sqrt_le_sqrt
  rw [integral_eq_lintegral_of_nonneg_ae hnonneg hSqMeas]
  simpa only [ENNReal.toReal_ofReal (sq_nonneg M)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin

private theorem exp_occupation_le {b g a : ℝ} (hg : ‖g‖ ≤ b) :
    Real.exp (-g * a) ≤ Real.exp (b * ‖a‖) := by
  apply Real.exp_le_exp_of_le
  calc
    -g * a ≤ |(-g) * a| := le_abs_self _
    _ = ‖g‖ * ‖a‖ := by simp [abs_mul, Real.norm_eq_abs]
    _ ≤ b * ‖a‖ := mul_le_mul_of_nonneg_right hg (norm_nonneg _)

private theorem occupation_power_bound (η a : ℝ) (hη : 0 < η) (n : ℕ) :
    ‖a‖ ^ n / (n.factorial : ℝ) ≤ η⁻¹ ^ n * Real.exp (η * ‖a‖) := by
  have hpow := Real.pow_div_factorial_le_exp (η * ‖a‖) (mul_nonneg hη.le (norm_nonneg a)) n
  calc
    ‖a‖ ^ n / (n.factorial : ℝ)
        = η⁻¹ ^ n * ((η * ‖a‖) ^ n / (n.factorial : ℝ)) := by
      rw [mul_pow, ← mul_div_assoc, ← mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hη.ne', one_pow, one_mul]
    _ ≤ η⁻¹ ^ n * Real.exp (η * ‖a‖) :=
      mul_le_mul_of_nonneg_left hpow (pow_nonneg (inv_nonneg.mpr hη.le) _)

private theorem norm_exp_affine_remainder_le (x : ℝ) :
    ‖Real.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x : ℂ) 2
  have hs : (∑ m ∈ Finset.range 2, (x : ℂ) ^ m / (m.factorial : ℂ)) = 1 + (x : ℂ) := by
    norm_num [Finset.sum_range_succ]
  rw [hs, ← sub_sub] at h
  simpa only [← Complex.ofReal_exp, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real] using h

private theorem occupation_remainder_bound {b η g a : ℝ} (hη : 0 < η) (hg : ‖g‖ ≤ b) :
    ‖Real.exp (-g * a) - 1 - g * (-a)‖ ≤
      (2 * η⁻¹ ^ 2 * ‖g‖ ^ 2) * Real.exp ((b + η) * ‖a‖) := by
  have hga : ‖-g * a‖ = ‖g‖ * ‖a‖ := by rw [norm_mul, norm_neg]
  have hnorm : ‖-g * a‖ ≤ b * ‖a‖ := hga ▸ mul_le_mul_of_nonneg_right hg (norm_nonneg _)
  have hpow := occupation_power_bound η a hη 2
  have hfact : ((2 : ℕ).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfact] at hpow
  have hpow' : ‖a‖ ^ 2 ≤ 2 * η⁻¹ ^ 2 * Real.exp (η * ‖a‖) := by linarith
  calc
    ‖Real.exp (-g * a) - 1 - g * (-a)‖
        ≤ ‖-g * a‖ ^ 2 * Real.exp ‖-g * a‖ := by
      rw [mul_neg, neg_mul]
      exact norm_exp_affine_remainder_le _
    _ ≤ (‖g‖ ^ 2 * ‖a‖ ^ 2) * Real.exp (b * ‖a‖) := by
      rw [hga, mul_pow]
      gcongr
    _ ≤ (‖g‖ ^ 2 * (2 * η⁻¹ ^ 2 * Real.exp (η * ‖a‖))) *
        Real.exp (b * ‖a‖) := by gcongr
    _ = _ := by rw [add_mul, Real.exp_add]; ring

private theorem product_estimate (μ : Measure Ω) {F G M : Ω → ℝ} {c : ℝ}
    (hF : MemLp F 2 μ) (hM : MemLp M 2 μ) (hG : AEStronglyMeasurable G μ)
    (hc : 0 ≤ c) (hbound : ∀ᵐ ω ∂μ, ‖G ω‖ ≤ c * ‖M ω‖) :
    Integrable (fun ω => G ω * F ω) μ ∧
      ‖∫ ω, G ω * F ω ∂μ‖ ≤ c * (realL2Size μ M * realL2Size μ F) := by
  have hg : MemLp G 2 μ := (hM.norm.const_mul c).mono' hG hbound
  have hgf : Integrable (fun ω => G ω * F ω) μ := hg.integrable_mul hF
  have hmf : Integrable (fun ω => ‖M ω‖ * ‖F ω‖) μ := hM.norm.integrable_mul hF.norm
  have hholder : (∫ ω, ‖M ω‖ * ‖F ω‖ ∂μ) ≤ realL2Size μ M * realL2Size μ F := by
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      (h2.symm ▸ hM) (h2.symm ▸ hF)
    simpa only [realL2Size, Real.sqrt_eq_rpow, Real.rpow_two] using hh
  refine ⟨hgf, (norm_integral_le_integral_norm _).trans ?_⟩
  calc
    (∫ ω, ‖G ω * F ω‖ ∂μ) ≤ ∫ ω, c * (‖M ω‖ * ‖F ω‖) ∂μ := by
      apply integral_mono_ae hgf.norm (hmf.const_mul c)
      filter_upwards [hbound] with ω hω
      rw [norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
    _ = c * (∫ ω, ‖M ω‖ * ‖F ω‖ ∂μ) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hholder hc

/-- For any order, the normalized occupation coefficient is integrable and enjoys
the Cauchy–Schwarz bound with one larger exponential moment. The case `n = 0`
gives the semigroup's heat bound, and `n = 1, 2` bound its first Taylor terms. -/
theorem feynmanKac_coefficient_bound (μ : Measure Ω) (W A F : Ω → ℝ)
    {b η g : ℝ} (hη : 0 < η) (hg : ‖g‖ ≤ b) (n : ℕ)
    (hW : AEStronglyMeasurable W μ) (hA : AEStronglyMeasurable A μ)
    (hWbound : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) (hF : MemLp F 2 μ)
    (hMoment : MemLp (fun ω => Real.exp ((b + η) * ‖A ω‖)) 2 μ) :
    Integrable (fun ω => (W ω * (Real.exp (-g * A ω) *
      ((-A ω) ^ n / (n.factorial : ℝ)))) * F ω) μ ∧
    ‖∫ ω, (W ω * (Real.exp (-g * A ω) * ((-A ω) ^ n / (n.factorial : ℝ)))) *
      F ω ∂μ‖ ≤ η⁻¹ ^ n *
      (realL2Size μ (fun ω => Real.exp ((b + η) * ‖A ω‖)) * realL2Size μ F) := by
  apply product_estimate μ hF hMoment
  · fun_prop
  · positivity
  · filter_upwards [hWbound] with ω hω
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), norm_div, norm_pow,
      norm_neg, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    calc
      ‖W ω‖ * (Real.exp (-g * A ω) * (‖A ω‖ ^ n / (n.factorial : ℝ)))
        ≤ 1 * (Real.exp (b * ‖A ω‖) * (η⁻¹ ^ n * Real.exp (η * ‖A ω‖))) := by
        refine mul_le_mul hω (mul_le_mul (exp_occupation_le hg)
          (occupation_power_bound η (A ω) hη n) (by positivity) (by positivity))
          (by positivity) zero_le_one
      _ = _ := by rw [add_mul, Real.exp_add]; ring

/-- The integrated ground-branch semigroup remainder at zero coupling is quadratic
in the coupling with the same larger occupation moment controlling all starting points. -/
theorem feynmanKac_affine_remainder_bound (μ : Measure Ω) (W A F : Ω → ℝ)
    {b η g : ℝ} (hη : 0 < η) (hg : ‖g‖ ≤ b)
    (hW : AEStronglyMeasurable W μ) (hA : AEStronglyMeasurable A μ)
    (hWbound : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ 1) (hF : MemLp F 2 μ)
    (hMoment : MemLp (fun ω => Real.exp ((b + η) * ‖A ω‖)) 2 μ) :
    ‖(∫ ω, (W ω * Real.exp (-g * A ω)) * F ω ∂μ) -
      (∫ ω, W ω * F ω ∂μ) - g * (∫ ω, (W ω * (-A ω)) * F ω ∂μ)‖ ≤
      (2 * η⁻¹ ^ 2 * ‖g‖ ^ 2) *
        (realL2Size μ (fun ω => Real.exp ((b + η) * ‖A ω‖)) * realL2Size μ F) := by
  have hb : ‖(0 : ℝ)‖ ≤ b := by rw [norm_zero]; exact (norm_nonneg g).trans hg
  have hgInt : Integrable (fun ω => (W ω * Real.exp (-g * A ω)) * F ω) μ := by
    simpa using (feynmanKac_coefficient_bound μ W A F hη hg 0 hW hA hWbound hF hMoment).1
  have h₀Int : Integrable (fun ω => W ω * F ω) μ := by
    simpa using (feynmanKac_coefficient_bound μ W A F hη hb 0 hW hA hWbound hF hMoment).1
  have h₁Int : Integrable (fun ω => (W ω * (-A ω)) * F ω) μ := by
    simpa using (feynmanKac_coefficient_bound μ W A F hη hb 1 hW hA hWbound hF hMoment).1
  let G := fun ω => W ω * (Real.exp (-g * A ω) - 1 - g * (-A ω))
  have hG : AEStronglyMeasurable G μ := by dsimp [G]; fun_prop
  have hbound : ∀ᵐ ω ∂μ, ‖G ω‖ ≤
      (2 * η⁻¹ ^ 2 * ‖g‖ ^ 2) * ‖Real.exp ((b + η) * ‖A ω‖)‖ := by
    filter_upwards [hWbound] with ω hω
    change ‖W ω * (Real.exp (-g * A ω) - 1 - g * (-A ω))‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hω).trans (occupation_remainder_bound hη hg)
  have hGInt := (product_estimate μ hF hMoment hG (by positivity) hbound).2
  have hGprod : ∀ ω, G ω * F ω =
      (W ω * Real.exp (-g * A ω)) * F ω - W ω * F ω - g * ((W ω * (-A ω)) * F ω) := by
    intro ω
    simp only [G]
    ring
  have heq := integral_sub (hgInt.sub h₀Int) (h₁Int.const_mul g)
  simp only [Pi.sub_apply] at heq
  rw [integral_congr_ae (Eventually.of_forall hGprod), heq,
    integral_sub hgInt h₀Int, integral_const_mul] at hGInt
  exact hGInt

section CompactTarget

variable {K E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem eventually_norm_lt (b : ℝ) (hb : 0 < b) :
    ∀ᶠ g : ℝ in 𝓝 0, ‖g‖ < b := by
  change {g : ℝ | ‖g‖ < b} ∈ 𝓝 0
  simpa [Metric.ball, dist_eq_norm] using Metric.ball_mem_nhds (0 : ℝ) hb

/-- A spatially uniform first-order expansion gives a continuous coefficient and an
operator-norm quadratic remainder. Only the real-parameter operators are required
to take values in continuous functions. -/
theorem compact_operator_expansion_of_pointwise_remainder
    (S : ℝ → E →L[ℝ] C(K, ℝ)) (coeff : E → K → ℝ) {b C B : ℝ}
    (hb : 0 < b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hcoeff : ∀ f k, ‖coeff f k‖ ≤ B * ‖f‖)
    (hrem : ∀ g, ‖g‖ ≤ b → ∀ f k,
      ‖S g f k - S 0 f k - g * coeff f k‖ ≤ (C * ‖f‖) * ‖g‖ ^ 2) :
    ∃ S₁ : E →L[ℝ] C(K, ℝ),
      (∀ f k, S₁ f k = coeff f k) ∧ HasQuadraticExpansion S (S 0) S₁ := by
  let D : ℝ → E →L[ℝ] C(K, ℝ) := fun g => g⁻¹ • (S g - S 0)
  have hD (g : ℝ) (hg : g ≠ 0) (hgb : ‖g‖ ≤ b) (f : E) (k : K) :
      ‖D g f k - coeff f k‖ ≤ (C * ‖f‖) * ‖g‖ := by
    have hD_eq : D g f k - coeff f k = g⁻¹ * (S g f k - S 0 f k - g * coeff f k) := by
      change g⁻¹ • (S g f - S 0 f) k - coeff f k = _
      change (g⁻¹ : ℝ) * (S g f k - S 0 f k) - coeff f k = _
      field_simp
    calc
      ‖D g f k - coeff f k‖
          = ‖g⁻¹‖ * ‖S g f k - S 0 f k - g * coeff f k‖ := by rw [hD_eq, norm_mul]
      _ ≤ ‖g⁻¹‖ * ((C * ‖f‖) * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hrem g hgb f k) (norm_nonneg _)
      _ = (C * ‖f‖) * ‖g‖ := by
        rw [norm_inv, pow_two]
        field_simp
  have hU (f : E) : TendstoUniformly (fun g : ℝ => ⇑(D g f)) (coeff f) (𝓝[≠] (0 : ℝ)) := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have he : Tendsto (fun g : ℝ => (C * ‖f‖) * ‖g‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using
        ((continuous_norm.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).const_mul (C * ‖f‖)
    have hgb : ∀ᶠ g : ℝ in 𝓝[≠] 0, ‖g‖ < b :=
      nhdsWithin_le_nhds (eventually_norm_lt b hb)
    have hne : ∀ᶠ g : ℝ in 𝓝[≠] 0, g ≠ 0 :=
      self_mem_nhdsWithin
    filter_upwards [(tendsto_order.1 he).2 ε hε, hgb, hne] with g hεg hbg hng k
    rw [dist_comm, dist_eq_norm]
    exact (hD g hng hbg.le f k).trans_lt hεg
  have hcontinuous (f : E) : Continuous (coeff f) :=
    (hU f).continuous <| (Eventually.of_forall fun g => (D g f).continuous).frequently
  let L : E →ₗ[ℝ] C(K, ℝ) :=
    { toFun := fun f => ⟨coeff f, hcontinuous f⟩
      map_add' := fun f₁ f₂ => by
        ext k
        change coeff (f₁ + f₂) k = coeff f₁ k + coeff f₂ k
        exact tendsto_nhds_unique ((hU (f₁ + f₂)).tendsto_at k) (by
          simpa only [map_add, ContinuousMap.add_apply] using
            ((hU f₁).tendsto_at k).add ((hU f₂).tendsto_at k))
      map_smul' := fun t f => by
        ext k
        change coeff (t • f) k = t * coeff f k
        exact tendsto_nhds_unique ((hU (t • f)).tendsto_at k) (by
          simpa only [map_smul, ContinuousMap.smul_apply, smul_eq_mul] using
            ((hU f).tendsto_at k).const_mul t) }
  have hL (f : E) : ‖L f‖ ≤ B * ‖f‖ :=
    (ContinuousMap.norm_le _ (mul_nonneg hB (norm_nonneg _))).2 (hcoeff f)
  let S₁ := L.mkContinuous B hL
  refine ⟨S₁, fun _ _ => rfl, ?_⟩
  unfold HasQuadraticExpansion
  apply IsBigO.of_bound C
  filter_upwards [eventually_norm_lt b hb] with g hg
  rw [norm_pow]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (sq_nonneg _))
  intro f
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro k
  change ‖S g f k - S 0 f k - g * coeff f k‖ ≤ (C * ‖g‖ ^ 2) * ‖f‖
  rw [mul_right_comm]
  exact hrem g hg.le f k

/-- Uniform path moments and endpoint bounds yield the required compact-target
Feynman–Kac operator expansion, with the signed occupation insert as coefficient.

Here `S` carries the continuous representatives of the real-coupling operators.
The Feynman–Kac formula, the exponential occupation bound, and the free endpoint
bound enter as the three displayed analytic hypotheses. -/
theorem feynmanKac_compact_operator_expansion (S : ℝ → E →L[ℝ] C(K, ℝ))
    (μ : K → Measure Ω) (W A : K → Ω → ℝ) (F : K → E → Ω → ℝ)
    {b η M H : ℝ} (hb : 0 < b) (hη : 0 < η) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hW : ∀ k, AEStronglyMeasurable (W k) (μ k))
    (hA : ∀ k, AEStronglyMeasurable (A k) (μ k))
    (hWbound : ∀ k, ∀ᵐ ω ∂μ k, ‖W k ω‖ ≤ 1)
    (hMoment : ∀ k, MemLp (fun ω => Real.exp ((b + η) * ‖A k ω‖)) 2 (μ k) ∧
      realL2Size (μ k) (fun ω => Real.exp ((b + η) * ‖A k ω‖)) ≤ M)
    (hEndpoint : ∀ k f, MemLp (F k f) 2 (μ k) ∧ realL2Size (μ k) (F k f) ≤ H * ‖f‖)
    (hFK : ∀ g, ‖g‖ ≤ b → ∀ f k, S g f k =
      ∫ ω, (W k ω * Real.exp (-g * A k ω)) * F k f ω ∂μ k) :
    ∃ S₁ : E →L[ℝ] C(K, ℝ),
      (∀ f k, S₁ f k = ∫ ω, (W k ω * (-A k ω)) * F k f ω ∂μ k) ∧
      HasQuadraticExpansion S (S 0) S₁ := by
  have hb₀ : ‖(0 : ℝ)‖ ≤ b := by simpa using hb.le
  have hF (k : K) (f : E) :
      realL2Size (μ k) (fun ω => Real.exp ((b + η) * ‖A k ω‖)) *
        realL2Size (μ k) (F k f) ≤ (M * H) * ‖f‖ := by
    rw [mul_assoc]
    exact mul_le_mul (hMoment k).2 (hEndpoint k f).2 (realL2Size_nonneg _ _) hM
  refine compact_operator_expansion_of_pointwise_remainder S
    (fun f k => ∫ ω, (W k ω * (-A k ω)) * F k f ω ∂μ k) hb
    (show 0 ≤ 2 * η⁻¹ ^ 2 * (M * H) by positivity)
    (show 0 ≤ η⁻¹ * (M * H) by positivity) ?_ ?_
  · intro f k
    have hc := (feynmanKac_coefficient_bound (μ k) (W k) (A k) (F k f)
      hη hb₀ 1 (hW k) (hA k) (hWbound k) (hEndpoint k f).1 (hMoment k).1).2
    have hh := mul_le_mul_of_nonneg_left (hF k f) (inv_nonneg.mpr hη.le)
    have hc' : ‖∫ ω, (W k ω * (-A k ω)) * F k f ω ∂μ k‖ ≤ η⁻¹ *
        (realL2Size (μ k) (fun ω => Real.exp ((b + η) * ‖A k ω‖)) *
          realL2Size (μ k) (F k f)) := by simpa using hc
    exact hc'.trans (by simpa only [mul_assoc] using hh)
  · intro g hg f k
    rw [hFK g hg f k, hFK 0 hb₀ f k]
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    have hr := feynmanKac_affine_remainder_bound (μ k) (W k) (A k) (F k f)
      hη hg (hW k) (hA k) (hWbound k) (hEndpoint k f).1 (hMoment k).1
    refine hr.trans ((mul_le_mul_of_nonneg_left (hF k f) (by positivity)).trans_eq ?_)
    ring

/-- Compact-uniform ground-state expansion from the Feynman–Kac semigroup and
the quadratic energy and L² eigenvector expansions. -/
theorem compact_uniform_ground_branch_of_feynmanKac
    (t : ℝ) (energy : ℝ → ℝ) (e₀ e₁ : ℝ) (ψ : ℝ → E) (ψ₀ ψ₁ : E)
    (S : ℝ → E →L[ℝ] C(K, ℝ)) (rep : ℝ → C(K, ℝ))
    (μ : K → Measure Ω) (W A : K → Ω → ℝ) (F : K → E → Ω → ℝ)
    {b η M H : ℝ} (hb : 0 < b) (hη : 0 < η) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hW : ∀ k, AEStronglyMeasurable (W k) (μ k))
    (hA : ∀ k, AEStronglyMeasurable (A k) (μ k))
    (hWbound : ∀ k, ∀ᵐ ω ∂μ k, ‖W k ω‖ ≤ 1)
    (hMoment : ∀ k, MemLp (fun ω => Real.exp ((b + η) * ‖A k ω‖)) 2 (μ k) ∧
      realL2Size (μ k) (fun ω => Real.exp ((b + η) * ‖A k ω‖)) ≤ M)
    (hEndpoint : ∀ k f, MemLp (F k f) 2 (μ k) ∧ realL2Size (μ k) (F k f) ≤ H * ‖f‖)
    (hFK : ∀ g, ‖g‖ ≤ b → ∀ f k, S g f k =
      ∫ ω, (W k ω * Real.exp (-g * A k ω)) * F k f ω ∂μ k)
    (hE : HasQuadraticExpansion energy e₀ e₁) (hψ : HasQuadraticExpansion ψ ψ₀ ψ₁)
    (hrep : ∀ᶠ g in 𝓝 0, rep g = Real.exp (t * energy g) • S g (ψ g)) :
    ∃ S₁ : E →L[ℝ] C(K, ℝ),
      (∀ f k, S₁ f k = ∫ ω, (W k ω * (-A k ω)) * F k f ω ∂μ k) ∧
      HasQuadraticExpansion rep (Real.exp (t * e₀) • S 0 ψ₀)
        (Real.exp (t * e₀) • (S₁ ψ₀ + S 0 ψ₁ + (t * e₁) • S 0 ψ₀)) := by
  obtain ⟨S₁, hcoeff, hS⟩ :=
    feynmanKac_compact_operator_expansion S μ W A F hb hη hM hH hW hA hWbound
      hMoment hEndpoint hFK
  exact ⟨S₁, hcoeff,
    compact_uniform_ground_branch_expansion t energy e₀ e₁ ψ ψ₀ ψ₁ S (S 0) S₁ rep
      hE hψ hS hrep⟩

end CompactTarget

end C187
