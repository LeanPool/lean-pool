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

public import LeanPool.SumOfSquares.LogConcave.BrascampLieb
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Poincaré inequalities

A measure `μ` on a real inner product space has **Poincaré constant** `P`
(`ProbabilityTheory.HasPoincareConst μ P`) if `Var f ≤ P E ‖∇f‖²` for every compactly supported
`C¹` function `f`; so does every `P' ≥ P` (`ProbabilityTheory.HasPoincareConst.mono`). Let `μ` be
a probability measure on `ℝ^ι` with Poincaré constant `P` and a finite second moment (for
instance an isotropic `μ`, `ProbabilityTheory.IsIsotropic.integrable_norm_sq`).

* **The cutoff extension** (`ProbabilityTheory.HasPoincareConst.variance_le_of_memLp`): the
  inequality holds for every `C¹` function `f` with `f, ∇f ∈ L²(μ)`.
* **All moments are finite** (`ProbabilityTheory.HasPoincareConst.integrable_norm_pow`).
* Hence the inequality holds for `C¹` functions whose values and first derivatives grow at most
  polynomially (`ProbabilityTheory.HasPoincareConst.variance_le_of_hasPolyGrowth`), in particular
  for polynomials: `E f² - (E f)² ≤ P ∑ᵢ E (∂ᵢ f)²`
  (`ProbabilityTheory.HasPoincareConst.integral_eval_sq_sub_sq_le`).
* For isotropic `μ`, **the fourth moment** `E ⟨a, X⟩⁴ ≤ (1 + 4P) ‖a‖⁴`
  (`ProbabilityTheory.HasPoincareConst.integral_inner_pow_four_le`), and `P ≥ 1` for nonempty `ι`
  (`ProbabilityTheory.HasPoincareConst.one_le`).

The standard Gaussian on `ℝ^ι` has Poincaré constant `1`
(`ProbabilityTheory.hasPoincareConst_stdGaussian`).

**Proof sketch.** Limits: if `gₙ → f` and `‖∇gₙ‖ → ‖∇f‖` pointwise with `|gₙ| ≤ G ∈ L²` and
`‖∇gₙ‖² ≤ H ∈ L¹`, dominated convergence passes `E gₙ² - (E gₙ)² ≤ P E ‖∇gₙ‖²` to `f`.
* Cutoff: for a smooth `χ` equal to `1` on the unit ball and to `0` outside the ball of radius
  two, `gₙ(x) = χ(x/R) f(x)` with `R = n + 1` (`ProbabilityTheory.LogConcave.cutoff`) is a
  compactly supported `C¹` test, equal to `f` near `x` once `R > ‖x‖`, with `|gₙ| ≤ |f|` and
  `‖∇gₙ‖ ≤ ‖∇f‖ + ‖Dχ‖_∞ |f|`.
* Moments: for a unit `e`, `s = ⟨e, x⟩`, `t ≥ 2`, and `a > 0`, the bounded `C¹` function
  `h_a(s) = s^t/(1 + a s^{2t})` has `h_a'(s) = t s^{t-1} (1 - a s^{2t})/(1 + a s^{2t})²`, so
  `|h_a'(s)| ≤ t |s|^{t-1}` and the cutoff extension gives
  `E h_a(s)² ≤ (E |s|^t)² + max(P, 0) t² E s^{2t-2}` for every `a`; Fatou's lemma as `a → 0`
  gives `E s^{2t} < ∞`. By induction from the second moment every coordinate has all moments, and
  `‖x‖^{2k} ≤ d^{k-1} ∑ᵢ xᵢ^{2k}`.
* Polynomial growth: `(1 + ‖x‖)^N ≤ 2^{N-1} (1 + ‖x‖^N)` (Mathlib's `add_pow_le`), so
  `f, ∇f ∈ L²`. The fourth moment is the
  inequality for `⟨a, x⟩²`, with `‖∇⟨a, x⟩²‖ = 2 |⟨a, x⟩| ‖a‖` and `E ⟨a, X⟩² = ‖a‖²`; `P ≥ 1` is
  the inequality for `⟨eᵢ, x⟩`, of variance one and gradient `eᵢ`.
* Gaussian: `stdGaussian` is strongly log-concave with potential `‖x‖²/2` and curvature one
  (`ProbabilityTheory.isSmoothStronglyLogConcave_stdGaussian`), so it satisfies the inequality for
  smooth compactly supported tests (`ProbabilityTheory.IsSmoothStronglyLogConcave.variance_le`). A
  compactly supported `C¹` test `f` is the pointwise limit of the mollifications `φₙ * f` (bumps
  `φₙ` of radius `(n + 1)⁻¹`), with
  `D(φₙ * f) = φₙ * Df → Df`, `|φₙ * f| ≤ 3 sup |f|`, and `‖φₙ * Df‖ ≤ 3 sup ‖Df‖`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace ProbabilityTheory

open LogConcave

/-- `μ` has **Poincaré constant** `P`: `Var f ≤ P E ‖∇f‖²` for every compactly supported `C¹`
function `f`. -/
def HasPoincareConst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] (μ : Measure E) (P : ℝ) : Prop :=
  ∀ f : E → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
    variance f μ ≤ P * ∫ x, ‖gradient f x‖ ^ 2 ∂μ

/-- A larger constant is a Poincaré constant. -/
theorem HasPoincareConst.mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {μ : Measure E} {P P' : ℝ}
    (hP : HasPoincareConst μ P) (hPP' : P ≤ P') : HasPoincareConst μ P' := fun f hf hc ↦
  (hP f hf hc).trans (mul_le_mul_of_nonneg_right hPP' (integral_nonneg fun _ ↦ sq_nonneg _))

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} {P : ℝ}

namespace LogConcave.Poincare

/-! ### Calculus and limits -/

/-- `‖∇(g ∘ ⟨e, ·⟩)(x)‖ = |g'(⟨e, x⟩)| ‖e‖`. -/
private lemma norm_gradient_comp_inner {g : ℝ → ℝ} {g' : ℝ} {e x : EuclideanSpace ℝ ι}
    (h : HasDerivAt g g' ⟪e, x⟫) : ‖gradient (fun y ↦ g ⟪e, y⟫) x‖ = |g'| * ‖e‖ := by
  have hd : HasFDerivAt (fun y ↦ g ⟪e, y⟫) (g' • innerSL ℝ e) x :=
    h.comp_hasFDerivAt x (innerSL ℝ e).hasFDerivAt
  rw [norm_gradient_eq, hd.fderiv, norm_smul, innerSL_apply_norm, Real.norm_eq_abs]

/-- The Poincaré inequality passes to pointwise limits `gₙ → f`, `‖∇gₙ‖ → ‖∇f‖` under the
dominations `|gₙ| ≤ G ∈ L²` and `‖∇gₙ‖² ≤ H ∈ L¹`. -/
private lemma variance_le_of_tendsto [IsProbabilityMeasure μ] {g : ℕ → EuclideanSpace ℝ ι → ℝ}
    {f G H : EuclideanSpace ℝ ι → ℝ} (hg : ∀ n, ContDiff ℝ 1 (g n)) (hf : ContDiff ℝ 1 f)
    (hG : MemLp G 2 μ) (hH : Integrable H μ) (hgG : ∀ n x, |g n x| ≤ G x)
    (hgH : ∀ n x, ‖gradient (g n) x‖ ^ 2 ≤ H x)
    (hlim : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x)))
    (hlim' : ∀ x, Tendsto (fun n ↦ ‖gradient (g n) x‖) atTop (𝓝 ‖gradient f x‖))
    (hP : ∀ n, variance (g n) μ ≤ P * ∫ x, ‖gradient (g n) x‖ ^ 2 ∂μ) :
    variance f μ ≤ P * ∫ x, ‖gradient f x‖ ^ 2 ∂μ := by
  have hfG : ∀ x, |f x| ≤ G x := fun x ↦
    le_of_tendsto' ((continuous_abs.tendsto _).comp (hlim x)) fun n ↦ hgG n x
  have hmem : ∀ {u : EuclideanSpace ℝ ι → ℝ}, Continuous u → (∀ x, |u x| ≤ G x) →
      MemLp u 2 μ := fun hu h ↦ hG.of_le hu.aestronglyMeasurable (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (h x).trans (le_abs_self _))
  have h1 : Tendsto (fun n ↦ ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence G (fun n ↦ (hg n).continuous.aestronglyMeasurable)
      (hG.integrable one_le_two) (fun n ↦ ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
        (hgG n x)) (ae_of_all _ hlim)
  have h2 : Tendsto (fun n ↦ ∫ x, g n x ^ 2 ∂μ) atTop (𝓝 (∫ x, f x ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ G x ^ 2)
      (fun n ↦ ((hg n).continuous.pow 2).aestronglyMeasurable) hG.integrable_sq
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgG n x) 2)
      (ae_of_all _ fun x ↦ (hlim x).pow 2)
  have h3 : Tendsto (fun n ↦ ∫ x, ‖gradient (g n) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖gradient f x‖ ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence H
      (fun n ↦ ((continuous_gradient (hg n)).norm.pow 2).aestronglyMeasurable) hH
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hgH n x)
      (ae_of_all _ fun x ↦ (hlim' x).pow 2)
  rw [variance_eq_sub (hmem hf.continuous hfG)]
  refine le_of_tendsto_of_tendsto' (h2.sub (h1.pow 2)) (h3.const_mul P) fun n ↦ ?_
  exact (variance_eq_sub (hmem (hg n).continuous (hgG n))).symm.le.trans (hP n)

/-- Fatou: a pointwise limit of nonnegative functions with bounded integrals is integrable. -/
private lemma integrable_of_tendsto_of_integral_le {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure Ω} {g : ℕ → Ω → ℝ} {F : Ω → ℝ} {B : ℝ} (hg : ∀ n, Integrable (g n) ν)
    (hg0 : ∀ n x, 0 ≤ g n x) (hgB : ∀ n, ∫ x, g n x ∂ν ≤ B)
    (hlim : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (F x))) : Integrable F ν := by
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n ↦ (hg n).1) (ae_of_all _ hlim), ?_⟩
  have h1 : ∫⁻ x, ‖F x‖ₑ ∂ν ≤ liminf (fun n ↦ ∫⁻ x, ‖g n x‖ₑ ∂ν) atTop :=
    (lintegral_congr fun x ↦ ((hlim x).eNorm.liminf_eq).symm).trans_le
      (lintegral_liminf_le' fun n ↦ (hg n).1.aemeasurable.eNorm)
  have h2 : ∀ n, ∫⁻ x, ‖g n x‖ₑ ∂ν ≤ ENNReal.ofReal B := fun n ↦ by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hg n)]
    refine ENNReal.ofReal_le_ofReal ((integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans_le (hgB n))
    exact Real.norm_of_nonneg (hg0 n x)
  exact h1.trans_lt ((liminf_le_of_frequently_le' (Frequently.of_forall h2)).trans_lt
    ENNReal.ofReal_lt_top)

/-! ### Real inequalities -/

private lemma pow_le_one_add_pow {r : ℝ} (hr : 0 ≤ r) {k n : ℕ} (hkn : k ≤ n) :
    r ^ k ≤ 1 + r ^ n := by
  rcases le_total r 1 with h | h
  · have := pow_le_one₀ (n := k) hr h
    have := pow_nonneg hr n
    linarith
  · have := pow_le_pow_right₀ h hkn
    linarith

/-! ### The truncations `s^{m+2}/(1 + a s^{2m+4})` -/

/-- The bounded truncation `s^{m+2}/(1 + a s^{2m+4})` of `s^{m+2}`. -/
private noncomputable def trunc (m : ℕ) (a s : ℝ) : ℝ :=
  s ^ (m + 2) / (1 + a * s ^ (2 * m + 4))

private lemma pow_two_mul_add_four_nonneg (m : ℕ) (s : ℝ) : 0 ≤ s ^ (2 * m + 4) :=
  Even.pow_nonneg ⟨m + 2, by ring⟩ s

private lemma one_add_mul_pow_pos (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    0 < 1 + a * s ^ (2 * m + 4) := by
  have := mul_nonneg ha (pow_two_mul_add_four_nonneg m s)
  linarith

private lemma contDiff_trunc (m : ℕ) {a : ℝ} (ha : 0 ≤ a) : ContDiff ℝ 1 (trunc m a) := by
  unfold trunc
  exact (contDiff_id.pow _).div (contDiff_const.add (contDiff_const.mul (contDiff_id.pow _)))
    fun s ↦ (one_add_mul_pow_pos m ha s).ne'

private lemma hasDerivAt_trunc (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    HasDerivAt (trunc m a) ((m + 2) * s ^ (m + 1) * (1 - a * s ^ (2 * m + 4)) /
      (1 + a * s ^ (2 * m + 4)) ^ 2) s := by
  have hw := (one_add_mul_pow_pos m ha s).ne'
  have h := (hasDerivAt_pow (m + 2) s).div
    (((hasDerivAt_pow (2 * m + 4) s).const_mul a).const_add 1) hw
  unfold trunc
  convert h using 1
  rw [show m + 2 - 1 = m + 1 by omega, show 2 * m + 4 - 1 = 2 * m + 3 by omega]
  push_cast
  ring

private lemma abs_deriv_trunc_le (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    |(m + 2) * s ^ (m + 1) * (1 - a * s ^ (2 * m + 4)) / (1 + a * s ^ (2 * m + 4)) ^ 2| ≤
      (m + 2) * |s| ^ (m + 1) := by
  have hv : 0 ≤ a * s ^ (2 * m + 4) := mul_nonneg ha (pow_two_mul_add_four_nonneg m s)
  set v := a * s ^ (2 * m + 4)
  have h1 : |1 - v| ≤ (1 + v) ^ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  rw [abs_div, abs_mul, abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < m + 2),
    abs_of_pos (by positivity : (0 : ℝ) < (1 + v) ^ 2), div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma trunc_sq_le (m : ℕ) {a : ℝ} (ha : 0 < a) (s : ℝ) : trunc m a s ^ 2 ≤ a⁻¹ := by
  have hv : 0 ≤ a * s ^ (2 * m + 4) := mul_nonneg ha.le (pow_two_mul_add_four_nonneg m s)
  unfold trunc
  rw [div_pow, div_le_iff₀ (by positivity), ← pow_mul, show (m + 2) * 2 = 2 * m + 4 by ring,
    ← div_eq_inv_mul, le_div_iff₀ ha]
  nlinarith [sq_nonneg (a * s ^ (2 * m + 4))]

private lemma abs_trunc_le (m : ℕ) {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    |trunc m a s| ≤ |s| ^ (m + 2) := by
  unfold trunc
  rw [abs_div, abs_pow, abs_of_pos (one_add_mul_pow_pos m ha s)]
  exact div_le_self (by positivity)
    (le_add_of_nonneg_right (mul_nonneg ha (pow_two_mul_add_four_nonneg m s)))

private lemma tendsto_trunc (m : ℕ) (s : ℝ) :
    Tendsto (fun n : ℕ ↦ trunc m (1 / ((n : ℝ) + 1)) s) atTop (𝓝 (s ^ (m + 2))) := by
  have h : Tendsto (fun n : ℕ ↦ 1 + 1 / ((n : ℝ) + 1) * s ^ (2 * m + 4)) atTop
      (𝓝 (1 + 0 * s ^ (2 * m + 4))) :=
    tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _)
  have h' := (tendsto_const_nhds (x := s ^ (m + 2))).div h (by simp)
  rw [zero_mul, add_zero, div_one] at h'
  exact h'.congr fun n ↦ rfl

private lemma integrable_trunc_sq [IsFiniteMeasure μ] (m : ℕ) {a : ℝ} (ha : 0 < a)
    (e : EuclideanSpace ℝ ι) : Integrable (fun x ↦ trunc m a ⟪e, x⟫ ^ 2) μ := by
  have hc : Continuous (trunc m a) := (contDiff_trunc m ha.le).continuous
  exact (integrable_const a⁻¹).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact trunc_sq_le m ha _)

/-- `⟨e, X⟩² ≤ ‖X‖²` is integrable for a unit `e` and a finite second moment. -/
private lemma integrable_inner_sq (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) : Integrable (fun x ↦ ⟪e, x⟫ ^ 2) μ :=
  h2.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm e x).trans_eq
      (by rw [he, one_mul])) 2)

private lemma integrable_abs_inner_pow [IsFiniteMeasure μ] {e : EuclideanSpace ℝ ι} {m : ℕ}
    (hm : Integrable (fun x ↦ ⟪e, x⟫ ^ (2 * m + 2)) μ) :
    Integrable (fun x ↦ |⟪e, x⟫| ^ (m + 2)) μ :=
  ((integrable_const 1).add hm).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity), Pi.add_apply,
        ← Even.pow_abs ⟨m + 1, by ring⟩ ⟪e, x⟫]
      exact pow_le_one_add_pow (abs_nonneg _) (by omega))

/-! ### Mollification -/

/-- The mollifiers: bumps at `0` of outer radius `(n + 1)⁻¹`. -/
private noncomputable def moll (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ ι) where
  rIn := 1 / ((n : ℝ) + 2)
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The mollification `φₙ * f`. -/
private noncomputable def mollify (f : EuclideanSpace ℝ ι → ℝ) (n : ℕ) :
    EuclideanSpace ℝ ι → ℝ :=
  convolution ((moll n).normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

omit [Fintype ι] in
private lemma tendsto_rOut_moll : Tendsto (fun n ↦ (moll (ι := ι) n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private lemma contDiff_mollify {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) (n : ℕ) :
    ContDiff ℝ 3 (mollify f n) :=
  (moll n).hasCompactSupport_normed.contDiff_convolution_left (n := 3) _ (moll n).contDiff_normed
    hf.locallyIntegrable

private lemma hasCompactSupport_mollify {f : EuclideanSpace ℝ ι → ℝ} (hcf : HasCompactSupport f)
    (n : ℕ) : HasCompactSupport (mollify f n) :=
  (moll n).hasCompactSupport_normed.convolution _ hcf

private lemma fderiv_mollify {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hcf : HasCompactSupport f) (n : ℕ) (x : EuclideanSpace ℝ ι) :
    fderiv ℝ (mollify f n) x = convolution ((moll n).normed volume) (fderiv ℝ f)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume x := by
  rw [mollify, (hcf.hasFDerivAt_convolution_right _
    ((moll n).contDiff_normed (n := 0)).continuous.locallyIntegrable hf x).fderiv]
  simp only [convolution_def]
  congr 1

private lemma tendsto_mollify {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f)
    (x : EuclideanSpace ℝ ι) : Tendsto (fun n ↦ mollify f n x) atTop (𝓝 (f x)) := by
  exact ContDiffBump.convolution_tendsto_right_of_continuous (G := EuclideanSpace ℝ ι)
    (μ := volume) (φ := moll) (l := atTop) tendsto_rOut_moll hf x

private lemma tendsto_fderiv_mollify {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 1 f)
    (hcf : HasCompactSupport f) (x : EuclideanSpace ℝ ι) :
    Tendsto (fun n ↦ fderiv ℝ (mollify f n) x) atTop (𝓝 (fderiv ℝ f x)) := by
  simp_rw [fderiv_mollify hf hcf]
  exact ContDiffBump.convolution_tendsto_right_of_continuous (G := EuclideanSpace ℝ ι)
    (μ := volume) (φ := moll) (l := atTop) tendsto_rOut_moll (hf.continuous_fderiv one_ne_zero) x

/-- `‖φ * g‖ ≤ 3M` for `‖g‖ ≤ M`. -/
private lemma norm_convolution_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : ContDiffBump (0 : EuclideanSpace ℝ ι)) {g : EuclideanSpace ℝ ι → F}
    (hg : Continuous g) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (x : EuclideanSpace ℝ ι) :
    ‖convolution (φ.normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume x‖ ≤ 3 * M := by
  have h := φ.dist_normed_convolution_le (μ := volume) (x₀ := x) (ε := 2 * M)
    hg.aestronglyMeasurable fun y _ ↦ (dist_le_norm_add_norm _ _).trans (by linarith [hM y, hM x])
  rw [dist_eq_norm] at h
  have := norm_le_insert'
    (convolution (φ.normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume x) (g x)
  linarith [hM x]

/-- A compactly supported `C³` function has polynomial growth through order three. -/
private lemma hasPolyGrowth_of_hasCompactSupport {g : EuclideanSpace ℝ ι → ℝ}
    (hg : ContDiff ℝ 3 g) (hcg : HasCompactSupport g) : HasPolyGrowth 3 g := by
  obtain ⟨L₁, L₂, L₃, h⟩ := exists_hasBoundedDerivs_of_hasCompactSupport hg hcg
  exact h.hasPolyGrowth

end LogConcave.Poincare

/-- The standard Gaussian on `ℝ^ι` has Poincaré constant `1`. -/
theorem hasPoincareConst_stdGaussian : HasPoincareConst (stdGaussian (EuclideanSpace ℝ ι)) 1 := by
  intro f hf hcf
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hcf
  have hf' := hf.continuous_fderiv one_ne_zero
  obtain ⟨M', hM'⟩ := hf'.bounded_above_of_compact_support (hcf.fderiv ℝ)
  have hd := Poincare.fderiv_mollify hf hcf
  refine Poincare.variance_le_of_tendsto (g := Poincare.mollify f) (G := fun _ ↦ 3 * M)
    (H := fun _ ↦ (3 * M') ^ 2)
    (fun n ↦ (Poincare.contDiff_mollify hf.continuous n).of_le (by norm_num)) hf (memLp_const _)
    (integrable_const _) (fun n x ↦ ?_) (fun n x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_) fun n ↦ ?_
  · rw [← Real.norm_eq_abs]
    exact Poincare.norm_convolution_le (Poincare.moll n) hf.continuous hM x
  · rw [norm_gradient_eq, hd]
    exact pow_le_pow_left₀ (norm_nonneg _) (Poincare.norm_convolution_le _ hf' hM' x) 2
  · exact Poincare.tendsto_mollify hf.continuous x
  · simp_rw [norm_gradient_eq]
    exact (Poincare.tendsto_fderiv_mollify hf hcf x).norm
  · have h := isSmoothStronglyLogConcave_stdGaussian.variance_le
      (Poincare.hasPolyGrowth_of_hasCompactSupport (Poincare.contDiff_mollify hf.continuous n)
        (Poincare.hasCompactSupport_mollify hcf n))
    rwa [inv_one] at h

namespace HasPoincareConst

variable [IsProbabilityMeasure μ]

/-- **The cutoff extension**: the Poincaré inequality holds for every `C¹` function `f` with
`f, ∇f ∈ L²(μ)`. -/
theorem variance_le_of_memLp (hP : HasPoincareConst μ P) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 1 f) (hf2 : MemLp f 2 μ) (hg2 : MemLp (gradient f) 2 μ) :
    variance f μ ≤ P * ∫ x, ‖gradient f x‖ ^ 2 ∂μ := by
  obtain ⟨C, -, hC⟩ := exists_norm_fderiv_bump_le (ι := ι)
  have hi1 := (memLp_two_iff_integrable_sq_norm hg2.aestronglyMeasurable).1 hg2
  have hi2 := (memLp_two_iff_integrable_sq_norm hf2.aestronglyMeasurable).1 hf2
  refine Poincare.variance_le_of_tendsto (g := LogConcave.cutoff f) (G := fun x ↦ ‖f x‖)
    (H := fun x ↦ 2 * ‖gradient f x‖ ^ 2 + 2 * C ^ 2 * ‖f x‖ ^ 2)
    (fun n ↦ contDiff_cutoff hf n) hf hf2.norm ((hi1.const_mul 2).add (hi2.const_mul _))
    (fun n x ↦ ?_) (fun n x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
    fun n ↦ hP _ (contDiff_cutoff hf n) (hasCompactSupport_cutoff f n)
  · exact (abs_cutoff_le f n x).trans_eq (Real.norm_eq_abs _).symm
  · have h := norm_gradient_cutoff_le (hf.differentiable one_ne_zero) hC n x
    rw [← Real.norm_eq_abs] at h
    nlinarith [sq_nonneg (‖gradient f x‖ - C * ‖f x‖),
      norm_nonneg (gradient (LogConcave.cutoff f n) x)]
  · exact tendsto_const_nhds.congr' ((eventually_cutoff_eventuallyEq f x).mono
      fun n hn ↦ hn.eq_of_nhds.symm)
  · exact tendsto_const_nhds.congr' ((eventually_cutoff_eventuallyEq f x).mono
      fun n hn ↦ by beta_reduce; rw [hn.gradient_eq])

/-- `E (s^{m+2}/(1 + a s^{2m+4}))² ≤ max(P, 0) (m+2)² E s^{2m+2} + (E |s|^{m+2})²` for
`s = ⟨e, X⟩`, by the cutoff extension. -/
private lemma integral_trunc_sq_le (hP : HasPoincareConst μ P) {e : EuclideanSpace ℝ ι}
    (he : ‖e‖ = 1) {m : ℕ} (hm : Integrable (fun x ↦ ⟪e, x⟫ ^ (2 * m + 2)) μ) {a : ℝ}
    (ha : 0 < a) :
    ∫ x, Poincare.trunc m a ⟪e, x⟫ ^ 2 ∂μ ≤
      max P 0 * ((m + 2) ^ 2 * ∫ x, ⟪e, x⟫ ^ (2 * m + 2) ∂μ) +
        (∫ x, |⟪e, x⟫| ^ (m + 2) ∂μ) ^ 2 := by
  set F : EuclideanSpace ℝ ι → ℝ := fun x ↦ Poincare.trunc m a ⟪e, x⟫ with hF_def
  have hFc : ContDiff ℝ 1 F :=
    (Poincare.contDiff_trunc m ha.le).comp (contDiff_const.inner ℝ contDiff_id)
  have hgrad : ∀ x, ‖gradient F x‖ ^ 2 ≤ (m + 2) ^ 2 * ⟪e, x⟫ ^ (2 * m + 2) := fun x ↦ by
    rw [hF_def, Poincare.norm_gradient_comp_inner (Poincare.hasDerivAt_trunc m ha.le _), he,
      mul_one]
    calc _ ≤ ((m + 2) * |⟪e, x⟫| ^ (m + 1)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (Poincare.abs_deriv_trunc_le m ha.le _) 2
      _ = _ := by
          rw [mul_pow, ← pow_mul, Even.pow_abs ⟨m + 1, by ring⟩]
          ring_nf
  have hgc : Continuous (gradient F) := continuous_gradient hFc
  have hint : Integrable (fun x ↦ ‖gradient F x‖ ^ 2) μ :=
    (hm.const_mul _).mono' (hgc.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hgrad x)
  have hF2 : MemLp F 2 μ := (memLp_two_iff_integrable_sq hFc.continuous.aestronglyMeasurable).2
    (Poincare.integrable_trunc_sq m ha e)
  have hg2 : MemLp (gradient F) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable).2 hint
  have hvar := hP.variance_le_of_memLp hFc hF2 hg2
  rw [variance_eq_sub hF2] at hvar
  simp only [Pi.pow_apply] at hvar
  have h1 : P * ∫ x, ‖gradient F x‖ ^ 2 ∂μ ≤
      max P 0 * ((m + 2) ^ 2 * ∫ x, ⟪e, x⟫ ^ (2 * m + 2) ∂μ) := by
    refine (mul_le_mul_of_nonneg_right (le_max_left P 0)
      (integral_nonneg fun _ ↦ sq_nonneg _)).trans ?_
    have := integral_mono hint (hm.const_mul ((m + 2) ^ 2)) hgrad
    rw [integral_const_mul] at this
    exact mul_le_mul_of_nonneg_left this (le_max_right P 0)
  have h3 : (∫ x, F x ∂μ) ^ 2 ≤ (∫ x, |⟪e, x⟫| ^ (m + 2) ∂μ) ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) (abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Poincare.integrable_abs_inner_pow hm)
        (ae_of_all _ fun x ↦ Poincare.abs_trunc_le m ha.le _))) 2
  linarith

/-- The moment step: `E ⟨e, X⟩^{2m+2} < ∞` gives `E ⟨e, X⟩^{2m+4} < ∞`. -/
private lemma integrable_inner_pow_add_four (hP : HasPoincareConst μ P)
    {e : EuclideanSpace ℝ ι} (he : ‖e‖ = 1) {m : ℕ}
    (hm : Integrable (fun x ↦ ⟪e, x⟫ ^ (2 * m + 2)) μ) :
    Integrable (fun x ↦ ⟪e, x⟫ ^ (2 * m + 4)) μ :=
  Poincare.integrable_of_tendsto_of_integral_le
    (g := fun n x ↦ Poincare.trunc m (1 / ((n : ℝ) + 1)) ⟪e, x⟫ ^ 2)
    (fun n ↦ Poincare.integrable_trunc_sq m (by positivity) e) (fun n x ↦ sq_nonneg _)
    (fun n ↦ integral_trunc_sq_le hP he hm (by positivity)) fun x ↦ by
      convert (Poincare.tendsto_trunc m ⟪e, x⟫).pow 2 using 2
      ring

/-- **All moments are finite** for a Poincaré constant and a finite second moment. -/
theorem integrable_norm_pow (hP : HasPoincareConst μ P) (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ)
    (n : ℕ) : Integrable (fun x ↦ ‖x‖ ^ n) μ := by
  classical
  have hdir : ∀ e : EuclideanSpace ℝ ι, ‖e‖ = 1 → ∀ m,
      Integrable (fun x ↦ ⟪e, x⟫ ^ (2 * m + 2)) μ := by
    intro e he m
    induction m with
    | zero => simpa using Poincare.integrable_inner_sq h2 he
    | succ m ih =>
      rw [show 2 * (m + 1) + 2 = 2 * m + 4 by ring]
      exact integrable_inner_pow_add_four hP he ih
  have hcoord : ∀ i m, Integrable (fun x : EuclideanSpace ℝ ι ↦ x i ^ (2 * m + 2)) μ :=
    fun i m ↦ by
      simpa [EuclideanSpace.inner_single_left] using
        hdir (EuclideanSpace.single i 1) (by simp) m
  have heven : ∀ m, Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ (2 * m + 2)) μ := fun m ↦ by
    refine ((integrable_finsetSum Finset.univ fun i _ ↦ hcoord i m).const_mul
      ((Fintype.card ι : ℝ) ^ m)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity), show 2 * m + 2 = 2 * (m + 1) by ring, pow_mul,
      EuclideanSpace.real_norm_sq_eq]
    simpa [← pow_mul] using pow_sum_le_card_mul_sum_pow (s := Finset.univ)
      (f := fun i ↦ x i ^ 2) (fun i _ ↦ sq_nonneg _) m
  refine ((integrable_const (1 : ℝ)).add (heven n)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact Poincare.pow_le_one_add_pow (norm_nonneg x) (by omega)

/-- Functions bounded by `C (1 + ‖x‖)^N` are in `L²`. -/
private lemma memLp_of_norm_le (hP : HasPoincareConst μ P)
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ) {F : Type*} [NormedAddCommGroup F]
    {u : EuclideanSpace ℝ ι → F} (hu : AEStronglyMeasurable u μ) {C : ℝ} {N : ℕ}
    (hb : ∀ x, ‖u x‖ ≤ C * (1 + ‖x‖) ^ N) : MemLp u 2 μ := by
  refine (memLp_two_iff_integrable_sq_norm hu).2 ?_
  have hi : Integrable (fun x : EuclideanSpace ℝ ι ↦ C ^ 2 * (2 ^ (2 * N - 1) *
      (1 + ‖x‖ ^ (2 * N)))) μ :=
    (((integrable_const 1).add (hP.integrable_norm_pow h2 _)).const_mul _).const_mul _
  refine hi.mono' (hu.norm.pow 2) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖u x‖ ^ 2 ≤ (C * (1 + ‖x‖) ^ N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb x) 2
    _ = C ^ 2 * (1 + ‖x‖) ^ (2 * N) := by ring
    _ ≤ C ^ 2 * (2 ^ (2 * N - 1) * (1 + ‖x‖ ^ (2 * N))) := by
        gcongr
        simpa using add_pow_le zero_le_one (norm_nonneg x) (2 * N)

/-- Functions of polynomial growth are in `L²`. -/
private lemma memLp_of_hasPolyGrowth (hP : HasPoincareConst μ P)
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ) {k : ℕ} {f : EuclideanSpace ℝ ι → ℝ}
    (hf : HasPolyGrowth k f) : MemLp f 2 μ := by
  obtain ⟨hc, C, N, hb⟩ := hf
  exact memLp_of_norm_le hP h2 hc.continuous.aestronglyMeasurable (C := C) (N := N) fun x ↦ by
    simpa using hb 0 (Nat.zero_le k) x

/-- The Poincaré inequality for `C¹` functions whose values and first derivatives grow at most
polynomially, for a finite second moment. -/
theorem variance_le_of_hasPolyGrowth (hP : HasPoincareConst μ P)
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ) {f : EuclideanSpace ℝ ι → ℝ} (hf : HasPolyGrowth 1 f) :
    variance f μ ≤ P * ∫ x, ‖gradient f x‖ ^ 2 ∂μ := by
  have hc : ContDiff ℝ 1 f := hf.1
  obtain ⟨C, N, hb⟩ := hf.2
  refine hP.variance_le_of_memLp hc (memLp_of_hasPolyGrowth hP h2 hf)
    (memLp_of_norm_le hP h2 (continuous_gradient hc).aestronglyMeasurable (C := C)
      (N := N) fun x ↦ ?_)
  rw [norm_gradient_eq, ← norm_iteratedFDeriv_one]
  exact hb 1 le_rfl x

/-- An isotropic law with Poincaré constant `P` on a nonempty `ι` has `P ≥ 1`. -/
theorem one_le [Nonempty ι] (hP : HasPoincareConst μ P) (hiso : IsIsotropic μ) : 1 ≤ P := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  set e : EuclideanSpace ℝ ι := EuclideanSpace.single i 1
  have he : ‖e‖ = 1 := by simp [e]
  have h2 := hiso.integrable_norm_sq
  have hpg : HasPolyGrowth 1 fun x : EuclideanSpace ℝ ι ↦ ⟪e, x⟫ := by
    simpa using (hasPolyGrowth_inner_const e).pow 1
  have hid : Integrable (fun x : EuclideanSpace ℝ ι ↦ x) μ :=
    (integrable_norm_iff aestronglyMeasurable_id).1 (by simpa using hP.integrable_norm_pow h2 1)
  have h := hP.variance_le_of_hasPolyGrowth h2 hpg
  rw [variance_eq_sub (memLp_of_hasPolyGrowth hP h2 hpg)] at h
  simp only [Pi.pow_apply] at h
  rw [integral_inner hid, hiso.integral_id, inner_zero_right] at h
  have hg : ∀ x, ‖gradient (fun y ↦ ⟪e, y⟫) x‖ ^ 2 = 1 := fun x ↦ by
    rw [Poincare.norm_gradient_comp_inner (g := fun s ↦ s) (hasDerivAt_id' _), he]
    simp
  have hvar : ∫ x, ⟪e, x⟫ ^ 2 ∂μ = 1 := by
    simpa [sq, he] using hiso.integral_inner_mul_inner e e
  simp_rw [hg, hvar] at h
  simpa using h

/-- **The Poincaré inequality for polynomials** `E f² - (E f)² ≤ P ∑ᵢ E (∂ᵢ f)²`, for a finite
second moment. -/
theorem integral_eval_sq_sub_sq_le (hP : HasPoincareConst μ P)
    (h2 : Integrable (fun x ↦ ‖x‖ ^ 2) μ) (f : MvPolynomial ι ℝ) :
    ∫ x, MvPolynomial.eval (⇑x) f ^ 2 ∂μ - (∫ x, MvPolynomial.eval (⇑x) f ∂μ) ^ 2 ≤
      P * ∑ i, ∫ x, MvPolynomial.eval (⇑x) (MvPolynomial.pderiv i f) ^ 2 ∂μ := by
  have h := hP.variance_le_of_hasPolyGrowth h2 (hasPolyGrowth_eval f 1)
  rw [variance_eq_sub (memLp_of_hasPolyGrowth hP h2 (hasPolyGrowth_eval f 0))] at h
  simp only [Pi.pow_apply] at h
  refine h.trans_eq ?_
  congr 1
  rw [← integral_finsetSum _ fun i _ ↦ (memLp_of_hasPolyGrowth hP h2
    (hasPolyGrowth_eval (MvPolynomial.pderiv i f) 0)).integrable_sq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [EuclideanSpace.real_norm_sq_eq, gradient_eval_apply]

/-- **The fourth moment** `E ⟨a, X⟩⁴ ≤ (1 + 4P) ‖a‖⁴` for isotropic `μ`. -/
theorem integral_inner_pow_four_le (hP : HasPoincareConst μ P) (hiso : IsIsotropic μ)
    (a : EuclideanSpace ℝ ι) : ∫ x, ⟪a, x⟫ ^ 4 ∂μ ≤ (1 + 4 * P) * ‖a‖ ^ 4 := by
  have h2 := hiso.integrable_norm_sq
  have hpg := (hasPolyGrowth_inner_const (k := 1) a).pow 2
  have h := hP.variance_le_of_hasPolyGrowth h2 hpg
  rw [variance_eq_sub (memLp_of_hasPolyGrowth hP h2 hpg)] at h
  simp only [Pi.pow_apply] at h
  have hsq : ∫ x, ⟪a, x⟫ ^ 2 ∂μ = ‖a‖ ^ 2 := by
    simpa [sq] using hiso.integral_inner_mul_inner a a
  have hg : ∀ x, ‖gradient (fun y ↦ ⟪a, y⟫ ^ 2) x‖ ^ 2 = 4 * ‖a‖ ^ 2 * ⟪a, x⟫ ^ 2 := fun x ↦ by
    rw [Poincare.norm_gradient_comp_inner (g := fun s ↦ s ^ 2) (hasDerivAt_pow 2 _)]
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, abs_mul, mul_pow, sq_abs]
    norm_num
    ring
  have h4 : ∫ x, (⟪a, x⟫ ^ 2) ^ 2 ∂μ = ∫ x, ⟪a, x⟫ ^ 4 ∂μ := by
    congr 1
    funext x
    ring
  simp_rw [hg] at h
  rw [integral_const_mul, hsq, h4] at h
  nlinarith [h]

end HasPoincareConst

end ProbabilityTheory
