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

public import LeanPool.SumOfSquares.LogConcave
public import LeanPool.SumOfSquares.LogConcave.Poincare
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian smoothing of log-concave laws

A **log-concave law** on `ℝ^ι` (`ProbabilityTheory.IsLogConcaveLaw μ p`) is a probability measure
`μ = p dx` with a measurable log-concave density `p`; densities vanishing outside a convex set,
such as uniform densities on convex bodies, are included. It is **strongly log-concave** with
curvature `κ` (`ProbabilityTheory.IsStronglyLogConcaveLaw μ p κ`) if moreover `p e^{κ ‖·‖²/2}` is
log-concave, that is, `p = e^{-V}` with `V - κ ‖·‖²/2` convex (`V = +∞` allowed). For `X ∼ μ`, a
standard Gaussian `G` on `ℝ^ι` independent of `X`, and real `ε`, the **smoothed law**
(`ProbabilityTheory.LogConcave.smoothedLaw μ ε`) is the law of `X_ε = (X + εG)/√(1 + ε²)`.

* **Smoothness** (`ProbabilityTheory.LogConcave.isSmoothLogConcave_smoothedLaw`): for `ε > 0`,
  `X_ε` is smooth log-concave with curvature in `[0, (1 + ε²)/ε²]`, for the potential
  `V_ε(z) = -log ∫ p(x) e^{-‖√(1 + ε²) z - x‖²/(2ε²)} dx`
  (`ProbabilityTheory.LogConcave.smoothedPotential`).
* **Strong log-concavity**
  (`ProbabilityTheory.LogConcave.isSmoothStronglyLogConcave_smoothedLaw`): for `μ` strongly
  log-concave with curvature `κ > 0` and `ε > 0`, `X_ε` is smooth strongly log-concave with
  curvature in `[κ (1 + ε²)/(1 + κ ε²), (1 + ε²)/ε²]`, hence in `[κ, (1 + ε²)/ε²]` for `κ ≤ 1`
  (`ProbabilityTheory.LogConcave.isSmoothStronglyLogConcave_smoothedLaw_of_le_one`; curvature
  bounds can be weakened, `ProbabilityTheory.IsSmoothStronglyLogConcave.mono`). If `μ` is
  isotropic, then `κ ≤ 1` (`ProbabilityTheory.IsStronglyLogConcaveLaw.curv_le_one`).
* **Isotropy** (`ProbabilityTheory.LogConcave.isIsotropic_smoothedLaw`): `X_ε` is isotropic if `X`
  is.
* **Poincaré** (`ProbabilityTheory.LogConcave.hasPoincareConst_smoothedLaw`): if `μ` has Poincaré
  constant `P`, then `X_ε` has Poincaré constant `(P + ε²)/(1 + ε²)`, hence `P` for `P ≥ 1`
  (`ProbabilityTheory.LogConcave.hasPoincareConst_smoothedLaw_of_one_le`).
* **Moments**: a log-concave law has all moments
  (`ProbabilityTheory.IsLogConcaveLaw.integrable_norm_pow`); if all moments of `μ` are finite,
  then `E f(X_ε) → E f(X)` as `ε → 0` for every polynomial `f`
  (`ProbabilityTheory.LogConcave.tendsto_integral_eval_smoothedLaw`).

**Proof sketch.** Write `s = √(1 + ε²)`, `k_y(x) = e^{-‖y - x‖²/(2ε²)}`, and
`f(y) = ∫ p k_y`, so that `V_ε(z) = -log f(s z)`; `f > 0` since `∫ p = 1`.
* Density: the standard Gaussian has the density `e^{-‖g‖²/2}/∫ e^{-‖g‖²/2}`
  (`ProbabilityTheory.stdGaussian_eq_withDensity`). Tonelli and the substitution
  `g = (s z - x)/ε` give `E h(X_ε) = c ∫ h(z) f(s z) dz` for some `c > 0`, and normalization
  forces `c = 1/∫ e^{-V_ε}`.
* Smoothness: the Gaussian kernel and its first two derivatives are bounded and `p` is integrable,
  so `f` is `C²` by differentiation under the integral, with
  `Df(y) w = -ε⁻² ∫ p k_y ⟨y - x, w⟩` and `D²f(y)(w, w) = ∫ p k_y (ε⁻⁴ ⟨y - x, w⟩² - ε⁻² ‖w‖²)`.
* Upper curvature: along lines, `D²(-log f)(w, w) = ((Df w)² - f D²f(w, w))/f²`, which is at most
  `ε⁻² ‖w‖²` by Cauchy–Schwarz `(∫ p k_y ⟨y - x, w⟩)² ≤ ∫ p k_y ∫ p k_y ⟨y - x, w⟩²`; the chain
  rule for `z ↦ s z` gives `(1 + ε²)/ε²`.
* Lower curvature: `(x, y) ↦ p(x) k_y(x)` is log-concave, so Prékopa–Leindler makes `f`
  log-concave and `V_ε` convex. For `κ`: with `a = 1 + κ ε²`, completing the square gives
  `p(x) k_y(x) e^{κ ‖y‖²/(2a)} = p(x) e^{κ ‖x‖²/2} e^{-a ‖y/a - x‖²/(2ε²)}`, so
  `f(y) e^{κ ‖y‖²/(2a)}` is the smoothed density of the log-concave `p e^{κ ‖·‖²/2}` at width
  `ε/√a`, evaluated at `y/a`; hence `V_ε - κ s² ‖·‖²/(2a)` is convex. A `C²` function `W` with
  `W - c ‖·‖²/2` convex has `D²W ≥ c I`: along lines, the derivative of `W - c ‖·‖²/2` is
  monotone. Isotropic strongly log-concave laws have curvature at most one, so `X_1`, with
  curvature `2κ/(1 + κ)`, gives `κ ≤ 1`.
* Isotropy: expand `⟨a, X_ε⟩ ⟨b, X_ε⟩` under `μ ⊗ γ`; the cross terms vanish by independence and
  centering, and `E ⟨a, G⟩ ⟨b, G⟩ = ⟨a, b⟩`.
* Poincaré: for a test `h` and `F(x, g) = h(x/s + εg/s)`, `Var F = E_g Var_x F + Var_g E_x F`. The
  first term is at most `P s⁻² E ‖∇h(X_ε)‖²`, as `F(·, g)` is a compactly supported test; the
  second at most `ε² s⁻² E ‖∇h(X_ε)‖²` by the Gaussian Poincaré inequality for the bounded `C¹`
  function `g ↦ E_x F(x, g)` with bounded gradient (the cutoff extension) and Jensen.
* Moments: `X = √2 X_1 - G` and the smooth log-concave `X_1` has all moments. Convergence:
  dominated convergence under `μ ⊗ γ`: a polynomial is at most `C (1 + ‖x‖)^N`, and
  `1 + ‖X_ε‖ ≤ (1 + ‖X‖)(1 + ‖G‖)` for `|ε| < 1`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι]

/-- A **log-concave law**: a probability measure `μ = p dx` with a measurable log-concave
density `p`. -/
structure IsLogConcaveLaw (μ : Measure (EuclideanSpace ℝ ι)) (p : EuclideanSpace ℝ ι → ℝ) :
    Prop where
  /-- `p` is measurable. -/
  measurable : Measurable p
  /-- `p` is log-concave. -/
  isLogConcave : IsLogConcave p
  /-- `μ` has the density `p`. -/
  eq_withDensity : μ = volume.withDensity fun x ↦ ENNReal.ofReal (p x)
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ

/-- A **strongly log-concave law** with curvature `κ`: a log-concave law `μ = p dx` such that
`p e^{κ ‖·‖²/2}` is log-concave, that is, `p = e^{-V}` with `V - κ ‖·‖²/2` convex (`V = +∞`
allowed). -/
structure IsStronglyLogConcaveLaw (μ : Measure (EuclideanSpace ℝ ι))
    (p : EuclideanSpace ℝ ι → ℝ) (κ : ℝ) : Prop extends IsLogConcaveLaw μ p where
  /-- `p e^{κ ‖·‖²/2}` is log-concave. -/
  isLogConcave_mul_exp : IsLogConcave fun x ↦ p x * Real.exp (κ * ‖x‖ ^ 2 / 2)

/-- Strong log-concavity with curvature in `[κ, Λ]` gives it with curvature in `[κ', Λ']` for
`0 < κ' ≤ κ` and `Λ ≤ Λ'`. -/
theorem IsSmoothStronglyLogConcave.mono {μ : Measure (EuclideanSpace ℝ ι)}
    {V : EuclideanSpace ℝ ι → ℝ} {κ Λ κ' Λ' : ℝ} (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    (hκ' : 0 < κ') (hκ : κ' ≤ κ) (hΛ : Λ ≤ Λ') : IsSmoothStronglyLogConcave μ V κ' Λ' :=
  ⟨⟨hμ.contDiff, hκ'.le, (hκ.trans hμ.curv_le).trans hΛ,
    fun x v ↦ (mul_le_mul_of_nonneg_right hκ (sq_nonneg _)).trans (hμ.hessian_lower x v),
    fun x v ↦ (hμ.hessian_upper x v).trans (mul_le_mul_of_nonneg_right hΛ (sq_nonneg _))⟩,
    hκ', hμ.eq_withDensity⟩

namespace LogConcave

/-- The **smoothed law**: the law of `(X + εG)/√(1 + ε²)` for `X ∼ μ` and an independent standard
Gaussian `G` on `ℝ^ι`. -/
noncomputable def smoothedLaw (μ : Measure (EuclideanSpace ℝ ι)) (ε : ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  (μ.prod (stdGaussian (EuclideanSpace ℝ ι))).map fun z ↦ (√(1 + ε ^ 2))⁻¹ • (z.1 + ε • z.2)

/-- The potential `V_ε(z) = -log ∫ p(x) e^{-‖√(1 + ε²) z - x‖²/(2ε²)} dx` of the smoothed law of
`p dx`. -/
noncomputable def smoothedPotential (p : EuclideanSpace ℝ ι → ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ ι) : ℝ :=
  -Real.log (∫ x, p x * Real.exp (-‖√(1 + ε ^ 2) • z - x‖ ^ 2 / (2 * ε ^ 2)))

namespace Smoothing

/-! ### The Gaussian kernel -/

/-- The Gaussian kernel `e^{-‖u‖²/(2ε²)}`. -/
private noncomputable def kern (ε : ℝ) (u : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (-‖u‖ ^ 2 / (2 * ε ^ 2))

/-- The derivative `-ε⁻² e^{-‖u‖²/(2ε²)} ⟨u, ·⟩` of the Gaussian kernel. -/
private noncomputable def kern1 (ε : ℝ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (-(ε ^ 2)⁻¹ * kern ε u) • innerSL ℝ u

/-- The real inner product as a continuous bilinear map. -/
private noncomputable def innerR : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ

private lemma innerR_apply (u v : EuclideanSpace ℝ ι) : innerR u v = ⟪u, v⟫ := rfl

/-- The second derivative of the Gaussian kernel. -/
private noncomputable def kern2 (ε : ℝ) (u : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (-(ε ^ 2)⁻¹ * kern ε u) • innerR + (-(ε ^ 2)⁻¹ • kern1 ε u).smulRight (innerR u)

variable {ε : ℝ}

private lemma kern_pos (ε : ℝ) (u : EuclideanSpace ℝ ι) : 0 < kern ε u := Real.exp_pos _

private lemma kern_le_one (ε : ℝ) (u : EuclideanSpace ℝ ι) : kern ε u ≤ 1 := by
  rw [kern, Real.exp_le_one_iff, neg_div]
  exact neg_nonpos.2 (by positivity)

private lemma kern_le_one' (ε : ℝ) (u : EuclideanSpace ℝ ι) : ‖kern ε u‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (kern_pos ε u).le]; exact kern_le_one ε u

private lemma contDiff_kern (ε : ℝ) : ContDiff ℝ ⊤ (kern (ι := ι) ε) :=
  Real.contDiff_exp.comp (((contDiff_norm_sq ℝ).neg).div_const _)

@[fun_prop]
private lemma continuous_kern (ε : ℝ) : Continuous (kern (ι := ι) ε) :=
  (contDiff_kern ε).continuous

private lemma hasFDerivAt_kern (hε : ε ≠ 0) (u : EuclideanSpace ℝ ι) :
    HasFDerivAt (kern ε) (kern1 ε u) u := by
  have h := (((hasStrictFDerivAt_norm_sq u).hasFDerivAt.fun_neg).mul_const
    (2 * ε ^ 2)⁻¹).exp
  convert h using 1
  · ext v
    simp [kern, div_eq_mul_inv]
  · ext v
    simp only [kern1, kern, smul_apply, innerSL_apply_apply, smul_eq_mul, neg_apply, nsmul_eq_mul,
      neg_div]
    field_simp
    ring_nf

private lemma fderiv_kern (hε : ε ≠ 0) : fderiv ℝ (kern (ι := ι) ε) = kern1 ε :=
  funext fun u ↦ (hasFDerivAt_kern hε u).fderiv

private lemma hasFDerivAt_kern1 (hε : ε ≠ 0) (u : EuclideanSpace ℝ ι) :
    HasFDerivAt (kern1 ε) (kern2 ε u) u := by
  have hc : HasFDerivAt (fun u ↦ -(ε ^ 2)⁻¹ * kern ε u) (-(ε ^ 2)⁻¹ • kern1 ε u) u :=
    (hasFDerivAt_kern hε u).const_mul _
  exact hc.smul (innerR (ι := ι)).hasFDerivAt

private lemma kern1_apply (ε : ℝ) (u v : EuclideanSpace ℝ ι) :
    kern1 ε u v = -(ε ^ 2)⁻¹ * kern ε u * ⟪u, v⟫ := by
  simp [kern1]

private lemma kern2_apply (ε : ℝ) (u v w : EuclideanSpace ℝ ι) :
    kern2 ε u v w =
      -(ε ^ 2)⁻¹ * kern ε u * ⟪v, w⟫ + (ε ^ 2)⁻¹ ^ 2 * kern ε u * ⟪u, v⟫ * ⟪u, w⟫ := by
  simp only [kern2, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerR_apply, smul_eq_mul, kern1_apply]
  ring

private lemma fderiv_kern1 (hε : ε ≠ 0) : fderiv ℝ (kern1 (ι := ι) ε) = kern2 ε :=
  funext fun u ↦ (hasFDerivAt_kern1 hε u).fderiv

private lemma contDiff_kern1 (hε : ε ≠ 0) : ContDiff ℝ ⊤ (kern1 (ι := ι) ε) := by
  rw [← fderiv_kern hε]
  exact (contDiff_kern ε).fderiv_right le_rfl

private lemma continuous_kern1 (hε : ε ≠ 0) : Continuous (kern1 (ι := ι) ε) :=
  (contDiff_kern1 hε).continuous

private lemma continuous_kern2 (hε : ε ≠ 0) : Continuous (kern2 (ι := ι) ε) := by
  rw [← fderiv_kern1 hε]
  exact (contDiff_kern1 hε).continuous_fderiv (by simp)

/-- `e^{-x}(1 + x) ≤ 1`, so `‖u‖² e^{-‖u‖²/(2ε²)} ≤ 2ε²`. -/
private lemma kern_mul_norm_sq_le (hε : ε ≠ 0) (u : EuclideanSpace ℝ ι) :
    kern ε u * ‖u‖ ^ 2 ≤ 2 * ε ^ 2 := by
  set x := ‖u‖ ^ 2 / (2 * ε ^ 2)
  have hx : 0 ≤ x := by positivity
  have h1 : kern ε u * (1 + x) ≤ 1 := by
    have : kern ε u = Real.exp (-x) := by rw [kern, neg_div]
    rw [this]
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x := by
          gcongr; linarith [Real.add_one_le_exp x]
      _ = 1 := by rw [← Real.exp_add]; simp
  have h2 : ‖u‖ ^ 2 = 2 * ε ^ 2 * x := by
    simp only [x]; field_simp
  have hk := kern_pos ε u
  rw [h2]
  nlinarith

private lemma kern_mul_norm_le (hε : ε ≠ 0) (u : EuclideanSpace ℝ ι) :
    kern ε u * ‖u‖ ≤ 1 + 2 * ε ^ 2 := by
  have h1 := kern_mul_norm_sq_le hε u
  have h2 := kern_le_one ε u
  have hk := kern_pos ε u
  nlinarith [sq_nonneg (‖u‖ - 1), norm_nonneg u]

private lemma norm_kern1_le (hε : ε ≠ 0) (u : EuclideanSpace ℝ ι) :
    ‖kern1 ε u‖ ≤ (ε ^ 2)⁻¹ * (1 + 2 * ε ^ 2) := by
  rw [kern1, norm_smul, innerSL_apply_norm, norm_mul, norm_neg, Real.norm_of_nonneg
    (inv_nonneg.2 (sq_nonneg ε)), Real.norm_of_nonneg (kern_pos ε u).le, mul_assoc]
  gcongr
  exact kern_mul_norm_le hε u

private lemma norm_kern2_le (hε : ε ≠ 0) (u : EuclideanSpace ℝ ι) :
    ‖kern2 ε u‖ ≤ 3 * (ε ^ 2)⁻¹ := by
  have hi : ‖(innerR : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ)‖ ≤ 1 :=
    norm_innerSL_le ℝ
  have hk := kern_pos ε u
  have hk1 := kern_le_one ε u
  have hk2 := kern_mul_norm_sq_le hε u
  have he : 0 ≤ (ε ^ 2)⁻¹ := inv_nonneg.2 (sq_nonneg ε)
  have hu : ‖innerR u‖ = ‖u‖ := innerSL_apply_norm ℝ u
  have hk1u : ‖kern1 ε u‖ = (ε ^ 2)⁻¹ * kern ε u * ‖u‖ := by
    rw [kern1, norm_smul, innerSL_apply_norm, norm_mul, norm_neg, Real.norm_of_nonneg he,
      Real.norm_of_nonneg hk.le]
  calc ‖kern2 ε u‖ ≤ ‖(-(ε ^ 2)⁻¹ * kern ε u) • (innerR : EuclideanSpace ℝ ι →L[ℝ] _)‖ +
        ‖(-(ε ^ 2)⁻¹ • kern1 ε u).smulRight (innerR u)‖ := norm_add_le _ _
    _ = (ε ^ 2)⁻¹ * kern ε u * ‖(innerR : EuclideanSpace ℝ ι →L[ℝ] _)‖ +
        (ε ^ 2)⁻¹ * ((ε ^ 2)⁻¹ * (kern ε u * ‖u‖ ^ 2)) := by
      rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, norm_smul, hk1u, hu]
      simp only [norm_mul, norm_neg, Real.norm_of_nonneg he, Real.norm_of_nonneg hk.le]
      ring
    _ ≤ (ε ^ 2)⁻¹ * 1 * 1 + (ε ^ 2)⁻¹ * ((ε ^ 2)⁻¹ * (2 * ε ^ 2)) := by gcongr
    _ ≤ 3 * (ε ^ 2)⁻¹ := by
      rw [show (ε ^ 2)⁻¹ * (2 * ε ^ 2) = 2 by field_simp]
      linarith

/-! ### Convolution with a bounded kernel -/

section Conv

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {q : EuclideanSpace ℝ ι → ℝ}
  {K : EuclideanSpace ℝ ι → F} {C : ℝ}

private lemma integrable_smul_comp_sub (hq : Integrable q) (hK : Continuous K) (hC : ∀ u, ‖K u‖ ≤ C)
    (y : EuclideanSpace ℝ ι) : Integrable fun x ↦ q x • K (y - x) :=
  (hq.norm.mul_const C).mono' (hq.aestronglyMeasurable.smul
    (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))

private lemma continuous_integral_smul_comp_sub (hq : Integrable q) (hK : Continuous K)
    (hC : ∀ u, ‖K u‖ ≤ C) : Continuous fun y ↦ ∫ x, q x • K (y - x) :=
  continuous_of_dominated (fun y ↦ (integrable_smul_comp_sub hq hK hC y).aestronglyMeasurable)
    (fun y ↦ ae_of_all _ fun x ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    (hq.norm.mul_const C) (ae_of_all _ fun x ↦ by fun_prop)

private lemma hasFDerivAt_integral_smul_comp_sub (hq : Integrable q)
    (hK : Continuous K) (hC : ∀ u, ‖K u‖ ≤ C) {K' : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι →L[ℝ] F}
    {C' : ℝ} (hK' : Continuous K') (hC' : ∀ u, ‖K' u‖ ≤ C') (hd : ∀ u, HasFDerivAt K (K' u) u)
    (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun y ↦ ∫ x, q x • K (y - x)) (∫ x, q x • K' (y - x)) y := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun x ↦ ‖q x‖ * C')
    (F' := fun y x ↦ q x • K' (y - x))
    (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun y ↦ (integrable_smul_comp_sub hq hK hC y).aestronglyMeasurable)
    (integrable_smul_comp_sub hq hK hC y)
    (integrable_smul_comp_sub hq hK' hC' y).aestronglyMeasurable
    (ae_of_all _ fun x y _ ↦ ?_) (hq.norm.mul_const C') (ae_of_all _ fun x y _ ↦ ?_)
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hC' _) (norm_nonneg _)
  · have := ((hd (y - x)).comp y ((hasFDerivAt_id y).sub_const x)).const_smul (q x)
    simp only [ContinuousLinearMap.comp_id] at this
    exact this

end Conv

/-! ### The smoothed density -/

variable {q : EuclideanSpace ℝ ι → ℝ}

/-- The unnormalized density `y ↦ ∫ q(x) e^{-‖y - x‖²/(2ε²)} dx`. -/
private noncomputable def dens (q : EuclideanSpace ℝ ι → ℝ) (ε : ℝ) (y : EuclideanSpace ℝ ι) : ℝ :=
  ∫ x, q x * kern ε (y - x)

/-- Its derivative. -/
private noncomputable def dens1 (q : EuclideanSpace ℝ ι → ℝ) (ε : ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∫ x, q x • kern1 ε (y - x)

/-- Its second derivative. -/
private noncomputable def dens2 (q : EuclideanSpace ℝ ι → ℝ) (ε : ℝ) (y : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∫ x, q x • kern2 ε (y - x)

private lemma hasFDerivAt_dens (hq : Integrable q) (hε : ε ≠ 0) (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (dens q ε) (dens1 q ε y) y :=
  hasFDerivAt_integral_smul_comp_sub (F := ℝ) hq (continuous_kern ε) (kern_le_one' ε)
    (continuous_kern1 hε) (norm_kern1_le hε) (hasFDerivAt_kern hε) y

private lemma hasFDerivAt_dens1 (hq : Integrable q) (hε : ε ≠ 0) (y : EuclideanSpace ℝ ι) :
    HasFDerivAt (dens1 q ε) (dens2 q ε y) y :=
  hasFDerivAt_integral_smul_comp_sub hq (continuous_kern1 hε) (norm_kern1_le hε)
    (continuous_kern2 hε) (norm_kern2_le hε) (hasFDerivAt_kern1 hε) y

private lemma contDiff_dens (hq : Integrable q) (hε : ε ≠ 0) : ContDiff ℝ 2 (dens q ε) := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by norm_num,
    contDiff_succ_iff_hasFDerivAt]
  refine ⟨dens1 q ε, ?_, hasFDerivAt_dens hq hε⟩
  rw [Nat.cast_one, contDiff_one_iff_hasFDerivAt]
  exact ⟨dens2 q ε, continuous_integral_smul_comp_sub hq (continuous_kern2 hε)
    (norm_kern2_le hε), hasFDerivAt_dens1 hq hε⟩

private lemma dens1_apply (hq : Integrable q) (hε : ε ≠ 0) (y v : EuclideanSpace ℝ ι) :
    dens1 q ε y v = ∫ x, q x * kern1 ε (y - x) v :=
  ContinuousLinearMap.integral_apply
    (integrable_smul_comp_sub hq (continuous_kern1 hε) (norm_kern1_le hε) y) v

private lemma dens2_apply (hq : Integrable q) (hε : ε ≠ 0) (y v w : EuclideanSpace ℝ ι) :
    dens2 q ε y v w = ∫ x, q x * kern2 ε (y - x) v w := by
  have hi := integrable_smul_comp_sub hq (continuous_kern2 hε) (norm_kern2_le hε) y
  rw [dens2, ContinuousLinearMap.integral_apply hi,
    ContinuousLinearMap.integral_apply (hi.apply_continuousLinearMap v)]
  rfl

/-! ### Second derivatives along lines -/

section Line

variable {V : EuclideanSpace ℝ ι → ℝ}

omit [Fintype ι] in
private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (z v : E)
    (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ z + t • v) v t := by
  simpa using ((hasDerivAt_id t).smul_const v).const_add z

/-- The second derivative of a `C²` function along a line is its Hessian form. -/
private lemma fderiv_fderiv_apply_eq (hV : ContDiff ℝ 2 V) (z v : EuclideanSpace ℝ ι) {g : ℝ → ℝ}
    {L : ℝ} (hg : ∀ t, HasDerivAt (fun t ↦ V (z + t • v)) (g t) t) (hL : HasDerivAt g L 0) :
    fderiv ℝ (fderiv ℝ V) z v v = L := by
  have hV1 : Differentiable ℝ V := hV.differentiable (by simp)
  have hV2 : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hg' : g = fun t ↦ fderiv ℝ V (z + t • v) v := funext fun t ↦
    (hg t).unique ((hV1 _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line z v t))
  have h2 := ((hV2 _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_line z v 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  simp only [zero_smul, add_zero, map_zero] at h2
  rw [hg'] at hL
  exact h2.unique hL

/-- The Hessian form of a `C²` function `V` with `V - κ ‖·‖²/2` convex is at least `κ ‖v‖²`. -/
private lemma mul_norm_sq_le_fderiv_fderiv {κ : ℝ} (hV : ContDiff ℝ 2 V)
    (hc : ConvexOn ℝ Set.univ fun x ↦ V x - κ / 2 * ‖x‖ ^ 2) (z v : EuclideanSpace ℝ ι) :
    κ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) z v v := by
  have hV1 : Differentiable ℝ V := hV.differentiable (by simp)
  have hV2 : Differentiable ℝ (fderiv ℝ V) :=
    (hV.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  have hl : ∀ t : ℝ, κ * ⟪z + t • v, v⟫ = κ * ⟪z, v⟫ + t * (κ * ‖v‖ ^ 2) := fun t ↦ by
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hg : ∀ t : ℝ, HasDerivAt (fun t ↦ V (z + t • v) - κ / 2 * ‖z + t • v‖ ^ 2)
      (fderiv ℝ V (z + t • v) v - κ * ⟪z + t • v, v⟫) t := fun t ↦ by
    exact (((hV1 _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line z v t)).sub
      ((hasDerivAt_line z v t).norm_sq.const_mul (κ / 2))).congr_deriv (by ring)
  have hconv : ConvexOn ℝ Set.univ fun t : ℝ ↦ V (z + t • v) - κ / 2 * ‖z + t • v‖ ^ 2 := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    obtain rfl : b = 1 - a := by linarith
    have e : z + (a • t₁ + (1 - a) • t₂) • v = a • (z + t₁ • v) + (1 - a) • (z + t₂ • v) := by
      simp only [smul_eq_mul]
      module
    have := hc.2 (Set.mem_univ (z + t₁ • v)) (Set.mem_univ (z + t₂ • v)) ha hb hab
    simp only at this ⊢
    rw [e]
    exact this
  have hmono : Monotone fun t : ℝ ↦ fderiv ℝ V (z + t • v) v - κ * ⟪z + t • v, v⟫ := by
    intro t₁ t₂ h
    have := ConvexOn.monotoneOn_deriv hconv (fun t _ ↦ (hg t).differentiableAt) (Set.mem_univ t₁)
      (Set.mem_univ t₂) h
    rwa [(hg t₁).deriv, (hg t₂).deriv] at this
  have h2 := ((hV2 _).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_line z v 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) v)
  simp only [zero_smul, add_zero, map_zero] at h2
  have h3 : HasDerivAt (fun t : ℝ ↦ κ * ⟪z + t • v, v⟫) (κ * ‖v‖ ^ 2) 0 := by
    simp only [hl]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (κ * ‖v‖ ^ 2)).const_add (κ * ⟪z, v⟫)
  have := (h2.sub h3).nonneg_of_monotone hmono
  linarith

end Line

/-! ### The Hessian of `-log` of the smoothed density -/

/-- `(∫ ρ U)² ≤ ∫ ρ ∫ ρ U²` for `ρ ≥ 0`. -/
private lemma sq_integral_mul_le {ρ U : EuclideanSpace ℝ ι → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (h0 : Integrable ρ) (h1 : Integrable fun x ↦ ρ x * U x)
    (h2 : Integrable fun x ↦ ρ x * U x ^ 2) (hpos : 0 < ∫ x, ρ x) :
    (∫ x, ρ x * U x) ^ 2 ≤ (∫ x, ρ x) * ∫ x, ρ x * U x ^ 2 := by
  set A := ∫ x, ρ x
  set B := ∫ x, ρ x * U x
  set C := ∫ x, ρ x * U x ^ 2
  have key : 0 ≤ ∫ x, ρ x * (A * U x - B) ^ 2 :=
    integral_nonneg fun x ↦ mul_nonneg (hρ x) (sq_nonneg _)
  have hexp : ∫ x, ρ x * (A * U x - B) ^ 2 = A ^ 2 * C - 2 * A * B * B + B ^ 2 * A := by
    have : (fun x ↦ ρ x * (A * U x - B) ^ 2) =
        fun x ↦ A ^ 2 * (ρ x * U x ^ 2) - 2 * A * B * (ρ x * U x) + B ^ 2 * ρ x := by
      funext x; ring
    rw [this, integral_add _ (h0.const_mul _), integral_sub (h2.const_mul _) (h1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    exact (h2.const_mul _).sub (h1.const_mul _)
  rw [hexp] at key
  nlinarith

private lemma integrable_mul_kern (hq : Integrable q) (ε : ℝ) (y : EuclideanSpace ℝ ι) :
    Integrable fun x ↦ q x * kern ε (y - x) :=
  hq.mul_bdd ((continuous_kern ε).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ kern_le_one' ε _)

private lemma integrable_mul_kern_mul_inner (hq : Integrable q) (hε : ε ≠ 0)
    (y w : EuclideanSpace ℝ ι) :
    Integrable fun x ↦ q x * kern ε (y - x) * ⟪y - x, w⟫ := by
  have h := hq.mul_bdd (c := (1 + 2 * ε ^ 2) * ‖w‖)
    (g := fun x ↦ kern ε (y - x) * ⟪y - x, w⟫) (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (kern_pos ε _).le, Real.norm_eq_abs]
      calc kern ε (y - x) * |⟪y - x, w⟫| ≤ kern ε (y - x) * (‖y - x‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (kern_pos ε _).le
        _ = kern ε (y - x) * ‖y - x‖ * ‖w‖ := by ring
        _ ≤ (1 + 2 * ε ^ 2) * ‖w‖ :=
            mul_le_mul_of_nonneg_right (kern_mul_norm_le hε _) (norm_nonneg w))
  simpa only [mul_assoc] using h

private lemma integrable_mul_kern_mul_inner_sq (hq : Integrable q) (hε : ε ≠ 0)
    (y w : EuclideanSpace ℝ ι) :
    Integrable fun x ↦ q x * kern ε (y - x) * ⟪y - x, w⟫ ^ 2 := by
  have h := hq.mul_bdd (c := 2 * ε ^ 2 * ‖w‖ ^ 2)
    (g := fun x ↦ kern ε (y - x) * ⟪y - x, w⟫ ^ 2) (by fun_prop) (ae_of_all _ fun x ↦ by
      rw [norm_mul, Real.norm_of_nonneg (kern_pos ε _).le, norm_pow, Real.norm_eq_abs]
      have h1 : |⟪y - x, w⟫| ^ 2 ≤ ‖y - x‖ ^ 2 * ‖w‖ ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      calc kern ε (y - x) * |⟪y - x, w⟫| ^ 2 ≤ kern ε (y - x) * (‖y - x‖ ^ 2 * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (kern_pos ε _).le
        _ = kern ε (y - x) * ‖y - x‖ ^ 2 * ‖w‖ ^ 2 := by ring
        _ ≤ 2 * ε ^ 2 * ‖w‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (kern_mul_norm_sq_le hε _) (by positivity))
  simpa only [mul_assoc] using h

private lemma dens1_apply_eq (hq : Integrable q) (hε : ε ≠ 0) (y w : EuclideanSpace ℝ ι) :
    dens1 q ε y w = -(ε ^ 2)⁻¹ * ∫ x, q x * kern ε (y - x) * ⟪y - x, w⟫ := by
  rw [dens1_apply hq hε, ← integral_const_mul]
  congr 1; funext x; rw [kern1_apply]; ring

private lemma dens2_apply_eq (hq : Integrable q) (hε : ε ≠ 0) (y w : EuclideanSpace ℝ ι) :
    dens2 q ε y w w = -(ε ^ 2)⁻¹ * ‖w‖ ^ 2 * dens q ε y +
      (ε ^ 2)⁻¹ ^ 2 * ∫ x, q x * kern ε (y - x) * ⟪y - x, w⟫ ^ 2 := by
  rw [dens2_apply hq hε, dens, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((integrable_mul_kern hq ε y).const_mul _)
      ((integrable_mul_kern_mul_inner_sq hq hε y w).const_mul _)]
  congr 1; funext x; rw [kern2_apply, real_inner_self_eq_norm_sq]; ring

/-- `-D² log f ≤ ε⁻² I` for the smoothed density `f`. -/
private lemma hess_le (hq : Integrable q) (hq0 : ∀ x, 0 ≤ q x) (hε : ε ≠ 0)
    (hpos : ∀ y, 0 < dens q ε y) (y w : EuclideanSpace ℝ ι) :
    (dens1 q ε y w ^ 2 - dens2 q ε y w w * dens q ε y) / dens q ε y ^ 2 ≤
      (ε ^ 2)⁻¹ * ‖w‖ ^ 2 := by
  have hcs := sq_integral_mul_le (ρ := fun x ↦ q x * kern ε (y - x)) (U := fun x ↦ ⟪y - x, w⟫)
    (fun x ↦ mul_nonneg (hq0 x) (kern_pos ε _).le) (integrable_mul_kern hq ε y)
    (integrable_mul_kern_mul_inner hq hε y w) (integrable_mul_kern_mul_inner_sq hq hε y w)
    (hpos y)
  rw [dens1_apply_eq hq hε, dens2_apply_eq hq hε]
  have hA := hpos y
  change (∫ x, q x * kern ε (y - x) * ⟪y - x, w⟫) ^ 2 ≤
    dens q ε y * ∫ x, q x * kern ε (y - x) * ⟪y - x, w⟫ ^ 2 at hcs
  set A := dens q ε y
  set B := ∫ x, q x * kern ε (y - x) * ⟪y - x, w⟫
  set C := ∫ x, q x * kern ε (y - x) * ⟪y - x, w⟫ ^ 2
  set c := (ε ^ 2)⁻¹
  have hc : 0 ≤ c := inv_nonneg.2 (sq_nonneg ε)
  rw [div_le_iff₀ (by positivity)]
  have : c ^ 2 * (B ^ 2 - A * C) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) (by linarith)
  nlinarith

private lemma contDiff_neg_log_dens (hq : Integrable q) (hε : ε ≠ 0) (hpos : ∀ y, 0 < dens q ε y)
    (s : ℝ) : ContDiff ℝ 2 fun z : EuclideanSpace ℝ ι ↦ -Real.log (dens q ε (s • z)) :=
  (((contDiff_dens hq hε).comp (contDiff_const_smul s)).log fun _ ↦ (hpos _).ne').neg

/-- The Hessian form of `z ↦ -log f(s z)` for the smoothed density `f`. -/
private lemma fderiv_fderiv_neg_log_dens (hq : Integrable q) (hε : ε ≠ 0)
    (hpos : ∀ y, 0 < dens q ε y) (s : ℝ) (z v : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ fun z ↦ -Real.log (dens q ε (s • z))) z v v =
      (dens1 q ε (s • z) (s • v) ^ 2 - dens2 q ε (s • z) (s • v) (s • v) * dens q ε (s • z)) /
        dens q ε (s • z) ^ 2 := by
  set y := s • z
  set w := s • v
  have hline : ∀ t : ℝ, s • (z + t • v) = y + t • w := fun t ↦ by
    simp only [y, w, smul_add, smul_comm s t]
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ dens q ε (y + t • w)) (dens1 q ε (y + t • w) w) t :=
    fun t ↦ (hasFDerivAt_dens hq hε _).comp_hasDerivAt t (hasDerivAt_line y w t)
  have hg : ∀ t : ℝ, HasDerivAt (fun t ↦ -Real.log (dens q ε (s • (z + t • v))))
      (-(dens1 q ε (y + t • w) w / dens q ε (y + t • w))) t := fun t ↦ by
    simp only [hline]
    exact ((hd t).log (hpos _).ne').neg
  have h1 : HasDerivAt (fun t : ℝ ↦ dens1 q ε (y + t • w) w) (dens2 q ε y w w) 0 := by
    have := ((hasFDerivAt_dens1 hq hε _).comp_hasDerivAt 0 (hasDerivAt_line y w 0)).clm_apply
      (hasDerivAt_const (0 : ℝ) w)
    simpa using this
  have hL := (h1.div (hd 0) (hpos _).ne').neg
  simp only [zero_smul, add_zero] at hL
  rw [fderiv_fderiv_apply_eq (contDiff_neg_log_dens hq hε hpos s) z v hg hL]
  field_simp
  ring

/-! ### Log-concavity of the smoothed density -/

private lemma isLogConcave_kern (ε : ℝ) : IsLogConcave (kern (ι := ι) ε) := by
  have hc : ConvexOn ℝ Set.univ fun u : EuclideanSpace ℝ ι ↦ (2 * ε ^ 2)⁻¹ • ‖u‖ ^ 2 :=
    ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).smul (by positivity)
  convert IsLogConcave.exp_neg hc using 2 with u
  rw [kern, smul_eq_mul, neg_div, div_eq_inv_mul]

private lemma isLogConcave_dens (hq : IsLogConcave q) (hqm : Measurable q)
    (hqi : ∀ y, Integrable fun x ↦ q x * kern ε (y - x)) : IsLogConcave (dens q ε) := by
  refine ⟨fun y ↦ integral_nonneg fun x ↦ mul_nonneg (hq.nonneg x) (kern_pos ε _).le,
    fun y₀ y₁ a b ha hb hab ↦ ?_⟩
  obtain rfl : a = 1 - b := by linarith
  have hk := isLogConcave_kern (ι := ι) ε
  have hmeas : ∀ y : EuclideanSpace ℝ ι,
      Measurable fun x ↦ ENNReal.ofReal (q x * kern ε (y - x)) := fun y ↦
    (hqm.mul ((continuous_kern ε).comp
      (continuous_const.sub continuous_id)).measurable).ennreal_ofReal
  have key := IsLogConcave.lintegral_rpow_mul_lintegral_rpow_le volume (hmeas y₀) (hmeas y₁)
    (hmeas ((1 - b) • y₀ + b • y₁)) hb (by linarith) fun x₀ x₁ ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hq.nonneg _) (kern_pos ε _).le) ha,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hq.nonneg _) (kern_pos ε _).le) hb,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg (hq.nonneg _) (kern_pos ε _).le) _)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.mul_rpow (hq.nonneg _) (kern_pos ε _).le,
        Real.mul_rpow (hq.nonneg _) (kern_pos ε _).le, mul_mul_mul_comm]
      have h2 := hk.rpow_mul_rpow_le (y₀ - x₀) (y₁ - x₁) (1 - b) b ha hb hab
      have h3 : (1 - b) • (y₀ - x₀) + b • (y₁ - x₁) =
          (1 - b) • y₀ + b • y₁ - ((1 - b) • x₀ + b • x₁) := by module
      rw [h3] at h2
      exact mul_le_mul (hq.rpow_mul_rpow_le x₀ x₁ (1 - b) b ha hb hab) h2
        (mul_nonneg (Real.rpow_nonneg (kern_pos ε _).le _) (Real.rpow_nonneg (kern_pos ε _).le _))
        (hq.nonneg _)
  have hof : ∀ y, ∫⁻ x, ENNReal.ofReal (q x * kern ε (y - x)) = ENNReal.ofReal (dens q ε y) :=
    fun y ↦ (ofReal_integral_eq_lintegral_ofReal (hqi y)
      (ae_of_all _ fun x ↦ mul_nonneg (hq.nonneg x) (kern_pos ε _).le)).symm
  have hd0 : ∀ y, 0 ≤ dens q ε y := fun y ↦
    integral_nonneg fun x ↦ mul_nonneg (hq.nonneg x) (kern_pos ε _).le
  rw [hof, hof, hof, ENNReal.ofReal_rpow_of_nonneg (hd0 _) ha,
    ENNReal.ofReal_rpow_of_nonneg (hd0 _) hb, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hd0 _) _)]
    at key
  exact (ENNReal.ofReal_le_ofReal_iff (hd0 _)).1 key

omit [Fintype ι] in
/-- `-log f` is convex for a positive log-concave `f`. -/
private lemma convexOn_neg_log {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : IsLogConcave f) (hpos : ∀ x, 0 < f x) : ConvexOn ℝ Set.univ fun x ↦ -Real.log (f x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have h := hf.rpow_mul_rpow_le x y a b ha hb hab
  have h2 := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos (hpos x) a) (Real.rpow_pos_of_pos (hpos y) b)) h
  rw [Real.log_mul (Real.rpow_pos_of_pos (hpos x) a).ne' (Real.rpow_pos_of_pos (hpos y) b).ne',
    Real.log_rpow (hpos x), Real.log_rpow (hpos y)] at h2
  simp only [smul_eq_mul]
  linarith

private lemma dens_pos (hq0 : ∀ x, 0 ≤ q x) (hqi : Integrable q) (hq1 : 0 < ∫ x, q x) (ε : ℝ)
    (y : EuclideanSpace ℝ ι) : 0 < dens q ε y := by
  have hsupp : Function.support (fun x ↦ q x * kern ε (y - x)) = Function.support q := by
    ext x; simp [(kern_pos ε (y - x)).ne']
  rw [dens, integral_pos_iff_support_of_nonneg
    (fun x ↦ mul_nonneg (hq0 x) (kern_pos ε _).le) (integrable_mul_kern hqi ε y), hsupp]
  exact (integral_pos_iff_support_of_nonneg hq0 hqi).1 hq1

/-- `e^{-‖y - x‖²/(2ε²)} e^{c ‖y‖²/2} = e^{κ ‖x‖²/2} e^{-a ‖y/a - x‖²/(2ε²)}` for
`a = 1 + κ ε² > 0` and `c = κ/a`. -/
private lemma kern_mul_exp_eq (hε : ε ≠ 0) {κ : ℝ} (ha : 0 < 1 + κ * ε ^ 2)
    (x y : EuclideanSpace ℝ ι) :
    kern ε (y - x) * Real.exp (κ / (1 + κ * ε ^ 2) * ‖y‖ ^ 2 / 2) =
      Real.exp (κ * ‖x‖ ^ 2 / 2) * kern (ε / √(1 + κ * ε ^ 2)) ((1 + κ * ε ^ 2)⁻¹ • y - x) := by
  rw [kern, kern, ← Real.exp_add, ← Real.exp_add, div_pow, Real.sq_sqrt ha.le, norm_sub_sq_real,
    norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_of_nonneg (inv_nonneg.2 ha.le),
    mul_pow]
  congr 1
  obtain ⟨a, rfl⟩ : ∃ a, κ = (a - 1) / ε ^ 2 := ⟨κ * ε ^ 2 + 1, by field_simp; ring⟩
  have e : 1 + (a - 1) / ε ^ 2 * ε ^ 2 = a := by field_simp; ring
  rw [e] at ha ⊢
  have ha' : a ≠ 0 := ha.ne'
  field_simp
  ring

/-- The smoothed density of `q` times `e^{c ‖y‖²/2}` is the smoothed density of `q e^{κ ‖·‖²/2}`
at width `ε/√a` and `y/a`, for `a = 1 + κ ε² > 0` and `c = κ/a`. -/
private lemma dens_mul_exp_eq (hε : ε ≠ 0) {κ : ℝ} (ha : 0 < 1 + κ * ε ^ 2)
    (y : EuclideanSpace ℝ ι) :
    dens q ε y * Real.exp (κ / (1 + κ * ε ^ 2) * ‖y‖ ^ 2 / 2) =
      dens (fun x ↦ q x * Real.exp (κ * ‖x‖ ^ 2 / 2)) (ε / √(1 + κ * ε ^ 2))
        ((1 + κ * ε ^ 2)⁻¹ • y) := by
  rw [dens, dens, ← integral_mul_const]
  congr 1
  funext x
  rw [mul_assoc, kern_mul_exp_eq hε ha, mul_assoc]

/-! ### Change of variables -/

/-- `∫⁻ F = |R|^d ∫⁻ F(R w) dw`. -/
private lemma lintegral_eq_comp_smul {F : EuclideanSpace ℝ ι → ℝ≥0∞} (hF : Measurable F) {R : ℝ}
    (hR : R ≠ 0) :
    ∫⁻ g, F g = ENNReal.ofReal |R ^ Fintype.card ι| * ∫⁻ w, F (R • w) := by
  have h := lintegral_map (μ := (volume : Measure (EuclideanSpace ℝ ι))) hF
    (measurable_const_smul R)
  rw [Measure.map_addHaar_smul _ hR, lintegral_smul_measure, finrank_euclideanSpace] at h
  rw [← h, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
    mul_inv_cancel₀ (pow_ne_zero _ hR), abs_one, ENNReal.ofReal_one, one_mul]

/-- The change of variables `g = (s z - x)/ε` in `∫ f((x + ε g)/s) φ(g) dg`. -/
private lemma lintegral_comp_affine {f φ : EuclideanSpace ℝ ι → ℝ≥0∞} (hf : Measurable f)
    (hφ : Measurable φ) {s ε : ℝ} (hs : s ≠ 0) (hε : ε ≠ 0) (x : EuclideanSpace ℝ ι) :
    ∫⁻ g, f (s⁻¹ • (x + ε • g)) * φ g =
      ENNReal.ofReal |(s / ε) ^ Fintype.card ι| * ∫⁻ z, f z * φ (ε⁻¹ • (s • z - x)) := by
  rw [lintegral_eq_comp_smul (by fun_prop) (div_ne_zero hs hε)]
  congr 1
  have h := lintegral_add_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ ι)))
    (fun z ↦ f z * φ (ε⁻¹ • (s • z - x))) (s⁻¹ • x)
  rw [← h]
  congr 1
  funext w
  congr 2
  · rw [smul_add, smul_smul, smul_smul, show s⁻¹ * ε * (s / ε) = 1 by field_simp, one_smul]
  · rw [smul_add, smul_smul, mul_inv_cancel₀ hs, one_smul, add_sub_cancel_left, smul_smul,
      show ε⁻¹ * s = s / ε by field_simp]

end Smoothing

variable {μ : Measure (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι → ℝ} {P ε : ℝ}

namespace Smoothing

/-! ### The density of the smoothed law -/

private lemma integral_density (hμ : IsLogConcaveLaw μ p) : ∫ x, p x = 1 := by
  have := hμ.isProbabilityMeasure
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hμ.isLogConcave.nonneg)
    hμ.measurable.aestronglyMeasurable, lintegral_eq_one_of_eq_withDensity hμ.eq_withDensity,
    ENNReal.toReal_one]

private lemma integrable_density (hμ : IsLogConcaveLaw μ p) : Integrable p :=
  integrable_of_integral_eq_one (integral_density hμ)

private lemma isProbabilityMeasure_smoothedLaw [IsProbabilityMeasure μ] (ε : ℝ) :
    IsProbabilityMeasure (smoothedLaw μ ε) :=
  by unfold smoothedLaw; infer_instance

private lemma ofReal_stdGaussianDensity_smul (hε : ε ≠ 0) (u : EuclideanSpace ℝ ι) :
    ENNReal.ofReal (stdGaussianDensity (ε⁻¹ • u)) =
      ENNReal.ofReal (stdGaussianConst ι) * ENNReal.ofReal (kern ε u) := by
  rw [stdGaussianDensity, ← ENNReal.ofReal_mul stdGaussianConst_pos.le, kern, norm_smul, norm_inv,
    Real.norm_eq_abs, mul_pow, inv_pow, sq_abs]
  congr 3
  field_simp

/-- Integrating `f((x + εG)/s)` against the Gaussian. -/
private lemma lintegral_stdGaussian_affine (hε : 0 < ε) {f : EuclideanSpace ℝ ι → ℝ≥0∞}
    (hf : Measurable f) (x : EuclideanSpace ℝ ι) :
    ∫⁻ g, f ((√(1 + ε ^ 2))⁻¹ • (x + ε • g)) ∂stdGaussian (EuclideanSpace ℝ ι) =
      ENNReal.ofReal (|(√(1 + ε ^ 2) / ε) ^ Fintype.card ι| * stdGaussianConst ι) *
        ∫⁻ z, ENNReal.ofReal (kern ε (√(1 + ε ^ 2) • z - x)) * f z := by
  have hs : √(1 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hm : Measurable fun g : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (stdGaussianDensity g) :=
    continuous_stdGaussianDensity.measurable.ennreal_ofReal
  rw [stdGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  simp_rw [mul_comm (ENNReal.ofReal (stdGaussianDensity _))]
  rw [lintegral_comp_affine hf hm hs hε.ne' x]
  simp_rw [ofReal_stdGaussianDensity_smul hε.ne', ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 1; funext z; ring

/-- The smoothed law has the density `c f(√(1 + ε²) z)` for the smoothed density `f`. -/
private lemma lintegral_smoothedLaw (hμ : IsLogConcaveLaw μ p) (hε : 0 < ε)
    {f : EuclideanSpace ℝ ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂smoothedLaw μ ε = ∫⁻ z, ENNReal.ofReal
      (|(√(1 + ε ^ 2) / ε) ^ Fintype.card ι| * stdGaussianConst ι * dens p ε (√(1 + ε ^ 2) • z)) *
        f z := by
  have hT : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (√(1 + ε ^ 2))⁻¹ • (z.1 + ε • z.2) := by fun_prop
  have hc : 0 ≤ |(√(1 + ε ^ 2) / ε) ^ Fintype.card ι| * stdGaussianConst ι :=
    mul_nonneg (abs_nonneg _) stdGaussianConst_pos.le
  have hp0 := hμ.isLogConcave.nonneg
  have hmk : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (p z.2 * kern ε (√(1 + ε ^ 2) • z.1 - z.2)) * f z.1 :=
    ((hμ.measurable.comp measurable_snd).mul ((continuous_kern ε).comp
      (by fun_prop)).measurable).ennreal_ofReal.mul (hf.comp measurable_fst)
  rw [smoothedLaw, lintegral_map hf hT,
    lintegral_prod (fun z ↦ f ((√(1 + ε ^ 2))⁻¹ • (z.1 + ε • z.2))) (hf.comp hT).aemeasurable]
  simp_rw [lintegral_stdGaussian_affine hε hf]
  rw [hμ.eq_withDensity, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hμ.measurable.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [Pi.mul_apply]
  generalize |(√(1 + ε ^ 2) / ε) ^ Fintype.card ι| * stdGaussianConst ι = c at hc ⊢
  have h1 : ∀ x, ENNReal.ofReal (p x) * (ENNReal.ofReal c *
      ∫⁻ z, ENNReal.ofReal (kern ε (√(1 + ε ^ 2) • z - x)) * f z) =
      ∫⁻ z, ENNReal.ofReal c * (ENNReal.ofReal (p x * kern ε (√(1 + ε ^ 2) • z - x)) * f z) := by
    intro x
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    congr 1; funext z
    rw [ENNReal.ofReal_mul (hp0 x)]; ring
  simp_rw [h1]
  rw [lintegral_lintegral_swap ((hmk.comp measurable_swap).const_mul _).aemeasurable]
  congr 1; funext z
  have hm : Measurable fun x ↦ ENNReal.ofReal (p x * kern ε (√(1 + ε ^ 2) • z - x)) :=
    (hμ.measurable.mul ((continuous_kern ε).comp (by fun_prop)).measurable).ennreal_ofReal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const _ hm, ← mul_assoc,
    ENNReal.ofReal_mul hc]
  congr 2
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_mul_kern (integrable_density hμ) ε _)
    (ae_of_all _ fun x ↦ mul_nonneg (hp0 x) (kern_pos ε _).le)).symm

/-- The smoothed law has the density `e^{-V_ε}/∫ e^{-V_ε}`, with `e^{-V_ε}` integrable. -/
private lemma smoothedLaw_eq_withDensity (hμ : IsLogConcaveLaw μ p) (hε : 0 < ε)
    (hpos : ∀ y, 0 < dens p ε y) :
    Integrable (fun z ↦ Real.exp (-smoothedPotential p ε z)) ∧
      smoothedLaw μ ε = volume.withDensity fun z ↦ ENNReal.ofReal
        (Real.exp (-smoothedPotential p ε z) / ∫ y, Real.exp (-smoothedPotential p ε y)) := by
  have := hμ.isProbabilityMeasure
  set c := |(√(1 + ε ^ 2) / ε) ^ Fintype.card ι| * stdGaussianConst ι
  have hc : 0 < c := mul_pos (abs_pos.2 (pow_ne_zero _ (div_ne_zero
    (Real.sqrt_pos.2 (by positivity)).ne' hε.ne'))) stdGaussianConst_pos
  have hexp : ∀ z, Real.exp (-smoothedPotential p ε z) = dens p ε (√(1 + ε ^ 2) • z) := fun z ↦ by
    rw [smoothedPotential, neg_neg]; exact Real.exp_log (hpos _)
  have hcont : Continuous fun z ↦ Real.exp (-smoothedPotential p ε z) := by
    rw [show (fun z ↦ Real.exp (-smoothedPotential p ε z)) = fun z ↦ dens p ε (√(1 + ε ^ 2) • z)
      from funext hexp]
    exact ((contDiff_dens (integrable_density hμ) hε.ne').continuous.comp (continuous_const_smul _))
  have heq : smoothedLaw μ ε = volume.withDensity fun z ↦
      ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-smoothedPotential p ε z)) := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_smoothedLaw hμ hε hf, lintegral_withDensity_eq_lintegral_mul _
      (hcont.measurable.ennreal_ofReal.const_mul _) hf]
    refine lintegral_congr fun z ↦ ?_
    simp only [Pi.mul_apply]
    rw [hexp, ENNReal.ofReal_mul hc.le]
  have h1 : ENNReal.ofReal c * ∫⁻ z, ENNReal.ofReal (Real.exp (-smoothedPotential p ε z)) = 1 := by
    have := isProbabilityMeasure_smoothedLaw (μ := μ) ε
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_eq_one_of_eq_withDensity heq
  have hfin : ∫⁻ z, ENNReal.ofReal (Real.exp (-smoothedPotential p ε z)) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop ↦ ?_
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at h1
    exact ENNReal.top_ne_one h1
  have hint : Integrable fun z ↦ Real.exp (-smoothedPotential p ε z) :=
    ⟨hcont.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2 hfin⟩
  have hcI : c * ∫ y, Real.exp (-smoothedPotential p ε y) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      hcont.aestronglyMeasurable, ← ENNReal.toReal_ofReal hc.le, ← ENNReal.toReal_mul, h1,
      ENNReal.toReal_one]
  refine ⟨hint, heq.trans (congrArg _ (funext fun z ↦ ?_))⟩
  rw [← ENNReal.ofReal_mul hc.le]
  congr 1
  rw [eq_div_iff (integral_exp_pos hint).ne', mul_right_comm, hcI, one_mul]

/-! ### Strong log-concavity -/

/-- `V_ε - κ (1 + ε²)/(1 + κ ε²) ‖·‖²/2` is convex for a strongly log-concave law with curvature
`κ ≥ 0`. -/
private lemma convexOn_smoothedPotential_sub {κ : ℝ} (hμ : IsStronglyLogConcaveLaw μ p κ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) :
    ConvexOn ℝ Set.univ fun z ↦
      smoothedPotential p ε z - κ * (1 + ε ^ 2) / (1 + κ * ε ^ 2) / 2 * ‖z‖ ^ 2 := by
  have ha : 0 < 1 + κ * ε ^ 2 := by positivity
  have hs2 : √(1 + ε ^ 2) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hpi := integrable_density hμ.toIsLogConcaveLaw
  have hpos : ∀ y, 0 < dens p ε y := dens_pos hμ.isLogConcave.nonneg hpi
    (by rw [integral_density hμ.toIsLogConcaveLaw]; norm_num) ε
  have he := dens_mul_exp_eq (q := p) hε.ne' ha
  have hinv : ∀ y : EuclideanSpace ℝ ι, (1 + κ * ε ^ 2)⁻¹ • (1 + κ * ε ^ 2) • y = y := fun y ↦ by
    rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hqi : ∀ y, Integrable fun x ↦ p x * Real.exp (κ * ‖x‖ ^ 2 / 2) *
      kern (ε / √(1 + κ * ε ^ 2)) (y - x) := fun y ↦ by
    refine ((integrable_mul_kern hpi ε ((1 + κ * ε ^ 2) • y)).mul_const
      (Real.exp (κ / (1 + κ * ε ^ 2) * ‖(1 + κ * ε ^ 2) • y‖ ^ 2 / 2))).congr
      (ae_of_all _ fun x ↦ ?_)
    have h := kern_mul_exp_eq hε.ne' ha x ((1 + κ * ε ^ 2) • y)
    rw [hinv] at h
    simp only
    rw [mul_assoc, h, mul_assoc]
  have hlc := isLogConcave_dens hμ.isLogConcave_mul_exp
    (hμ.measurable.mul (by fun_prop)) hqi
  have hpos' : ∀ y, 0 < dens (fun x ↦ p x * Real.exp (κ * ‖x‖ ^ 2 / 2))
      (ε / √(1 + κ * ε ^ 2)) y := fun y ↦ by
    rw [← hinv y, ← he]
    exact mul_pos (hpos _) (Real.exp_pos _)
  refine ((convexOn_neg_log hlc hpos').comp_linearMap
    (((1 + κ * ε ^ 2)⁻¹ * √(1 + ε ^ 2)) • LinearMap.id)).congr fun z _ ↦ ?_
  have hV : smoothedPotential p ε z = -Real.log (dens p ε (√(1 + ε ^ 2) • z)) := rfl
  simp only [Function.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  rw [← smul_smul, ← he, Real.log_mul (hpos _).ne' (Real.exp_pos _).ne', Real.log_exp, hV,
    norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hs2]
  ring

/-! ### Isotropy -/


/-! ### Moments -/

private lemma integrable_one_add_norm_pow {ν : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure ν]
    (hmom : ∀ n : ℕ, Integrable (fun x ↦ ‖x‖ ^ n) ν) (N : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖) ^ N) ν :=
  (((integrable_const 1).add (hmom N)).const_mul (2 ^ (N - 1))).mono' (by fun_prop)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      simpa using add_pow_le zero_le_one (norm_nonneg x) N)

/-! ### Poincaré -/

section Poincare

variable {f : EuclideanSpace ℝ ι → ℝ}

omit [Fintype ι] in
private lemma hasFDerivAt_comp_smul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ}
    (hh : Differentiable ℝ h) (a : ℝ) (c x : E) :
    HasFDerivAt (fun x ↦ h (a • x + c)) (a • fderiv ℝ h (a • x + c)) x := by
  have h' := (hh (a • x + c)).hasFDerivAt.comp x (((hasFDerivAt_id x).const_smul a).add_const c)
  convert h' using 1 <;> ext <;> simp

omit [Fintype ι] in
private lemma hasFDerivAt_comp_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ}
    (hh : Differentiable ℝ h) (b : ℝ) (c g : E) :
    HasFDerivAt (fun g ↦ h (c + b • g)) (b • fderiv ℝ h (c + b • g)) g := by
  have h' := (hh (c + b • g)).hasFDerivAt.comp g (((hasFDerivAt_id g).const_smul b).const_add c)
  convert h' using 1 <;> ext <;> simp

/-- The Poincaré inequality for the slices `x ↦ f(a x + c)`. -/
private lemma variance_slice_le (hP : HasPoincareConst μ P)
    (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) {a : ℝ} (ha : a ≠ 0)
    (c : EuclideanSpace ℝ ι) :
    variance (fun x ↦ f (a • x + c)) μ ≤ P * (a ^ 2 * ∫ x, ‖fderiv ℝ f (a • x + c)‖ ^ 2 ∂μ) := by
  have hA : (fun x ↦ f (a • x + c)) =
      f ∘ ((Homeomorph.smulOfNeZero a ha).trans (Homeomorph.addRight c)) := rfl
  have h := hP (fun x ↦ f (a • x + c)) (hf.comp (by fun_prop))
    (by rw [hA]; exact hfc.comp_homeomorph _)
  refine h.trans_eq ?_
  congr 1
  rw [← integral_const_mul]
  congr 1; funext x
  rw [norm_gradient_eq, (hasFDerivAt_comp_smul_add (hf.differentiable (by simp)) a c x).fderiv,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

section Slice

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {ν γ : Measure E}
  {F : E × E → ℝ} {M : ℝ}

omit [Fintype ι] in
private lemma continuous_integral_slice [IsFiniteMeasure ν] (hF : Continuous F)
    (hM : ∀ z, ‖F z‖ ≤ M) :
    Continuous fun g ↦ ∫ x, F (x, g) ∂ν :=
  continuous_of_dominated (fun g ↦ (hF.comp (by fun_prop)).aestronglyMeasurable)
    (fun g ↦ ae_of_all _ fun x ↦ hM _) (integrable_const M)
    (ae_of_all _ fun x ↦ hF.comp (by fun_prop))

omit [Fintype ι] [NormedAddCommGroup E] [BorelSpace E] in
private lemma norm_integral_slice_le [IsProbabilityMeasure ν] (hM : ∀ z, ‖F z‖ ≤ M) (g : E) :
    ‖∫ x, F (x, g) ∂ν‖ ≤ M := by
  simpa using norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ fun x ↦ hM (x, g))

omit [Fintype ι] in
private lemma integrable_integral_slice_sq [IsProbabilityMeasure ν] [IsFiniteMeasure γ]
    (hF : Continuous F) (hM : ∀ z, ‖F z‖ ≤ M) :
    Integrable (fun g ↦ ∫ x, F (x, g) ^ 2 ∂ν) γ := by
  have hM2 : ∀ z, ‖F z ^ 2‖ ≤ M ^ 2 := fun z ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM z) 2
  exact Integrable.of_bound (continuous_integral_slice (ν := ν) (hF.pow 2) hM2).aestronglyMeasurable
    _ (ae_of_all _ (norm_integral_slice_le (ν := ν) hM2))

omit [Fintype ι] in
private lemma integrable_sq_integral_slice [IsProbabilityMeasure ν] [IsFiniteMeasure γ]
    (hF : Continuous F) (hM : ∀ z, ‖F z‖ ≤ M) :
    Integrable (fun g ↦ (∫ x, F (x, g) ∂ν) ^ 2) γ :=
  Integrable.of_bound ((continuous_integral_slice (ν := ν) hF hM).pow 2).aestronglyMeasurable
    (M ^ 2) (ae_of_all _ fun g ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_slice_le hM g) 2)

omit [Fintype ι] in
/-- **Variance decomposition** `Var F = E_g Var_x F + Var_g E_x F`. -/
private lemma variance_prod_eq [SecondCountableTopology E] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure γ] (hF : Continuous F)
    (hM : ∀ z, ‖F z‖ ≤ M) :
    variance F (ν.prod γ) = ∫ g, (∫ x, F (x, g) ^ 2 ∂ν - (∫ x, F (x, g) ∂ν) ^ 2) ∂γ +
      variance (fun g ↦ ∫ x, F (x, g) ∂ν) γ := by
  have hM2 : ∀ z, ‖F z ^ 2‖ ≤ M ^ 2 := fun z ↦ by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hM z) 2
  have hF2 : Continuous fun z ↦ F z ^ 2 := hF.pow 2
  have hΨc := continuous_integral_slice (ν := ν) hF hM
  rw [variance_eq_sub (MemLp.of_bound hF.aestronglyMeasurable M (ae_of_all _ hM)),
    variance_eq_sub (MemLp.of_bound hΨc.aestronglyMeasurable M
      (ae_of_all _ (norm_integral_slice_le hM)))]
  simp only [Pi.pow_apply]
  rw [integral_prod_symm _ (Integrable.of_bound hF2.aestronglyMeasurable _ (ae_of_all _ hM2)),
    integral_prod_symm _ (Integrable.of_bound hF.aestronglyMeasurable _ (ae_of_all _ hM)),
    integral_sub (integrable_integral_slice_sq hF hM) (integrable_sq_integral_slice hF hM)]
  ring

end Slice

/-- The Gaussian part: `Var_g E_x f(a x + b g) ≤ b² E_g E_x ‖∇f(a x + b g)‖²`. -/
private lemma variance_integral_slice_le [IsProbabilityMeasure μ] (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (a b : ℝ) :
    variance (fun g ↦ ∫ x, f (a • x + b • g) ∂μ) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      ∫ g, b ^ 2 * ∫ x, ‖fderiv ℝ f (a • x + b • g)‖ ^ 2 ∂μ ∂stdGaussian (EuclideanSpace ℝ ι) := by
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hL⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  have hfd := hf.differentiable (by simp)
  have hdc := hf.continuous_fderiv one_ne_zero
  set Ψ := fun g ↦ ∫ x, f (a • x + b • g) ∂μ
  set Ψ' := fun g ↦ ∫ x, b • fderiv ℝ f (a • x + b • g) ∂μ
  have hd : ∀ g, HasFDerivAt Ψ (Ψ' g) g := fun g ↦ by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ ↦ |b| * L)
      (s := Set.univ) (F' := fun g x ↦ b • fderiv ℝ f (a • x + b • g)) Filter.univ_mem
      (Eventually.of_forall fun g ↦ (hf.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (Integrable.of_bound (hf.continuous.comp (by fun_prop)).aestronglyMeasurable M
        (ae_of_all _ fun x ↦ hM _))
      ((hdc.comp (by fun_prop)).const_smul b).aestronglyMeasurable
      (ae_of_all _ fun x g _ ↦ ?_) (integrable_const _)
      (ae_of_all _ fun x g _ ↦ hasFDerivAt_comp_add_smul hfd b (a • x) g)
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg b)
  have hΨ'c : Continuous Ψ' :=
    continuous_of_dominated (fun g ↦ ((hdc.comp (by fun_prop)).const_smul b).aestronglyMeasurable)
      (fun g ↦ ae_of_all _ fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hL _) (abs_nonneg b))
      (integrable_const (|b| * L)) (ae_of_all _ fun x ↦ (hdc.comp (by fun_prop)).const_smul b)
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun g ↦ (hd g).continuousAt
  have hC1 : ContDiff ℝ 1 Ψ := contDiff_one_iff_hasFDerivAt.2 ⟨Ψ', hΨ'c, hd⟩
  have hgrad : gradient Ψ = fun g ↦ (InnerProductSpace.toDual ℝ _).symm (Ψ' g) :=
    funext fun g ↦ by
      change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ Ψ g) = _
      rw [(hd g).fderiv]
  have hΨ'b : ∀ g, ‖Ψ' g‖ ≤ |b| * ∫ x, ‖fderiv ℝ f (a • x + b • g)‖ ∂μ := fun g ↦ by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    rw [← integral_const_mul]
    congr 1; funext x; rw [norm_smul, Real.norm_eq_abs]
  have hD : ∀ g, MemLp (fun x ↦ ‖fderiv ℝ f (a • x + b • g)‖) 2 μ := fun g ↦
    MemLp.of_bound (hdc.comp (by fun_prop)).norm.aestronglyMeasurable L
      (ae_of_all _ fun x ↦ by rw [norm_norm]; exact hL _)
  have hgc : Continuous (gradient Ψ) := by
    rw [hgrad]; exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp hΨ'c
  have hgb : ∀ g, ‖gradient Ψ g‖ ≤ |b| * L := fun g ↦ by
    rw [hgrad, LinearIsometryEquiv.norm_map]
    refine (hΨ'b g).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg b))
    refine (le_abs_self _).trans ?_
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun x ↦ ‖fderiv ℝ f (a • x + b • g)‖) (ae_of_all _ fun x ↦ by
        rw [norm_norm]; exact hL _)
  have hvar := hasPoincareConst_stdGaussian.variance_le_of_memLp hC1
    (MemLp.of_bound hΨc.aestronglyMeasurable M (ae_of_all _ (norm_integral_slice_le
      (F := fun z ↦ f (a • z.1 + b • z.2)) (fun z ↦ hM _))))
    (MemLp.of_bound hgc.aestronglyMeasurable _ (ae_of_all _ hgb))
  refine hvar.trans ?_
  rw [one_mul]
  refine integral_mono (Integrable.of_bound (hgc.norm.pow 2).aestronglyMeasurable ((|b| * L) ^ 2)
    (ae_of_all _ fun g ↦ ?_)) ?_ fun g ↦ ?_
  · rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hgb g) 2
  · refine (Integrable.of_bound ?_ (L ^ 2) (ae_of_all _ fun g ↦ ?_)).const_mul _
    · exact (continuous_integral_slice (ν := μ)
        (F := fun z ↦ ‖fderiv ℝ f (a • z.1 + b • z.2)‖ ^ 2) (by fun_prop) (M := L ^ 2)
        (fun z ↦ by rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hL _) 2)
        ).aestronglyMeasurable
    · exact norm_integral_slice_le (ν := μ) (F := fun z ↦ ‖fderiv ℝ f (a • z.1 + b • z.2)‖ ^ 2)
        (fun z ↦ by rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hL _) 2) g
  · change ‖gradient Ψ g‖ ^ 2 ≤ _
    rw [hgrad, LinearIsometryEquiv.norm_map]
    calc ‖Ψ' g‖ ^ 2 ≤ (|b| * ∫ x, ‖fderiv ℝ f (a • x + b • g)‖ ∂μ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hΨ'b g) 2
      _ = b ^ 2 * (∫ x, ‖fderiv ℝ f (a • x + b • g)‖ ∂μ) ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ b ^ 2 * ∫ x, ‖fderiv ℝ f (a • x + b • g)‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left (sq_integral_le_integral_sq (hD g)) (sq_nonneg b)

end Poincare

end Smoothing

open Smoothing


/-- **Smoothness**: for `ε > 0` the smoothed law of a log-concave law is smooth log-concave with
curvature in `[0, (1 + ε²)/ε²]`. -/
theorem isSmoothLogConcave_smoothedLaw (hμ : IsLogConcaveLaw μ p) (hε : 0 < ε) :
    IsSmoothLogConcave (smoothedLaw μ ε) (smoothedPotential p ε) 0 ((1 + ε ^ 2) / ε ^ 2) := by
  set s := √(1 + ε ^ 2)
  have hs2 : s ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hpi := integrable_density hμ
  have hpos : ∀ y, 0 < dens p ε y :=
    dens_pos hμ.isLogConcave.nonneg hpi (by rw [integral_density hμ]; norm_num) ε
  have hV : smoothedPotential p ε = fun z ↦ -Real.log (dens p ε (s • z)) := rfl
  have hcd : ContDiff ℝ 2 (smoothedPotential p ε) := contDiff_neg_log_dens hpi hε.ne' hpos s
  have hconv : ConvexOn ℝ Set.univ fun z ↦ smoothedPotential p ε z - 0 / 2 * ‖z‖ ^ 2 := by
    have := (convexOn_neg_log (isLogConcave_dens hμ.isLogConcave hμ.measurable
      (integrable_mul_kern hpi ε)) hpos).comp_linearMap (s • LinearMap.id)
    simpa [hV, Function.comp_def] using this
  obtain ⟨hint, hdens⟩ := smoothedLaw_eq_withDensity hμ hε hpos
  have hd2 : Differentiable ℝ (fderiv ℝ (smoothedPotential p ε)) :=
    (hcd.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  refine ⟨⟨hcd, le_rfl, by positivity, fun z v ↦ ?_, fun z v ↦ ?_⟩, hint, hdens⟩
  · rw [real_inner_comm, inner_fderiv_gradient (hd2 z)]
    exact mul_norm_sq_le_fderiv_fderiv hcd hconv z v
  · rw [real_inner_comm, inner_fderiv_gradient (hd2 z), hV,
      fderiv_fderiv_neg_log_dens hpi hε.ne' hpos s z v]
    calc _ ≤ (ε ^ 2)⁻¹ * ‖s • v‖ ^ 2 := hess_le hpi hμ.isLogConcave.nonneg hε.ne' hpos _ _
      _ = (1 + ε ^ 2) / ε ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, hs2]; ring

/-- **Strong log-concavity**: for `κ > 0` and `ε > 0` the smoothed law of a strongly log-concave
law with curvature `κ` is strongly log-concave with curvature in
`[κ (1 + ε²)/(1 + κ ε²), (1 + ε²)/ε²]`. -/
theorem isSmoothStronglyLogConcave_smoothedLaw {κ : ℝ} (hμ : IsStronglyLogConcaveLaw μ p κ)
    (hκ : 0 < κ) (hε : 0 < ε) :
    IsSmoothStronglyLogConcave (smoothedLaw μ ε) (smoothedPotential p ε)
      (κ * (1 + ε ^ 2) / (1 + κ * ε ^ 2)) ((1 + ε ^ 2) / ε ^ 2) := by
  have h := isSmoothLogConcave_smoothedLaw hμ.toIsLogConcaveLaw hε
  have hd2 : Differentiable ℝ (fderiv ℝ (smoothedPotential p ε)) :=
    (h.contDiff.fderiv_right (m := 1) (by norm_num)).differentiable (by simp)
  refine ⟨⟨h.contDiff, by positivity, ?_, fun z v ↦ ?_, h.hessian_upper⟩, by positivity,
    h.eq_withDensity⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg ε]
  · rw [real_inner_comm, inner_fderiv_gradient (hd2 z)]
    exact mul_norm_sq_le_fderiv_fderiv h.contDiff
      (convexOn_smoothedPotential_sub hμ hκ.le hε) z v

/-- For `0 < κ ≤ 1` and `ε > 0` the smoothed law of a strongly log-concave law with curvature `κ`
is strongly log-concave with curvature in `[κ, (1 + ε²)/ε²]`. -/
theorem isSmoothStronglyLogConcave_smoothedLaw_of_le_one {κ : ℝ}
    (hμ : IsStronglyLogConcaveLaw μ p κ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hε : 0 < ε) :
    IsSmoothStronglyLogConcave (smoothedLaw μ ε) (smoothedPotential p ε) κ ((1 + ε ^ 2) / ε ^ 2) :=
  (isSmoothStronglyLogConcave_smoothedLaw hμ hκ hε).mono hκ (by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg hκ.le (sq_nonneg ε)]) le_rfl

/-- The smoothed law of an isotropic probability measure is isotropic. -/
theorem isIsotropic_smoothedLaw [IsProbabilityMeasure μ] (hiso : IsIsotropic μ) (ε : ℝ) :
    IsIsotropic (smoothedLaw μ ε) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  have hG := isIsotropic_stdGaussian (ι := ι)
  have hT : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (√(1 + ε ^ 2))⁻¹ • (z.1 + ε • z.2) := by fun_prop
  have hs2 : (√(1 + ε ^ 2)) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hs : √(1 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hfst : ∀ f : EuclideanSpace ℝ ι → ℝ, ∫ z, f z.1 ∂μ.prod γ = ∫ x, f x ∂μ := fun f ↦ by
    simp [integral_fun_fst]
  have hsnd : ∀ f : EuclideanSpace ℝ ι → ℝ, ∫ z, f z.2 ∂μ.prod γ = ∫ x, f x ∂γ := fun f ↦ by
    simp [integral_fun_snd]
  refine ⟨?_, fun a b ↦ ?_⟩
  · have h1 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1) (μ.prod γ) :=
      (hiso.integrable_id).comp_fst γ
    have h2 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ε • z.2) (μ.prod γ) :=
      ((hG.integrable_id).comp_snd μ).smul ε
    rw [smoothedLaw, integral_map hT.aemeasurable (f := fun x ↦ x)
      continuous_id.aestronglyMeasurable, integral_smul, integral_add h1 h2, integral_smul,
      integral_fun_fst (f := fun x ↦ x), integral_fun_snd (f := fun x ↦ x), hiso.integral_id,
      hG.integral_id]
    simp
  · rw [smoothedLaw, integral_map hT.aemeasurable (by fun_prop)]
    have h : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
        ⟪a, (√(1 + ε ^ 2))⁻¹ • (z.1 + ε • z.2)⟫ * ⟪b, (√(1 + ε ^ 2))⁻¹ • (z.1 + ε • z.2)⟫ =
          ((√(1 + ε ^ 2))⁻¹) ^ 2 * (⟪a, z.1⟫ * ⟪b, z.1⟫ + ε * (⟪a, z.1⟫ * ⟪b, z.2⟫) +
            ε * (⟪b, z.1⟫ * ⟪a, z.2⟫) + ε ^ 2 * (⟪a, z.2⟫ * ⟪b, z.2⟫)) := fun z ↦ by
      simp only [inner_smul_right, inner_add_right]; ring
    simp_rw [h]
    have i1 := (hiso.integrable_inner_mul_inner a b).comp_fst γ
    have i2 := ((hiso.integrable_inner a).mul_prod
      (hG.integrable_inner b)).const_mul ε
    have i3 := ((hiso.integrable_inner b).mul_prod
      (hG.integrable_inner a)).const_mul ε
    have i4 := ((hG.integrable_inner_mul_inner a b).comp_snd μ).const_mul (ε ^ 2)
    have i12 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ⟪a, z.1⟫ * ⟪b, z.1⟫ + ε * (⟪a, z.1⟫ * ⟪b, z.2⟫)) (μ.prod γ) := i1.add i2
    have i123 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        ⟪a, z.1⟫ * ⟪b, z.1⟫ + ε * (⟪a, z.1⟫ * ⟪b, z.2⟫) + ε * (⟪b, z.1⟫ * ⟪a, z.2⟫))
        (μ.prod γ) := i12.add i3
    rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_mul (fun x ↦ ⟪a, x⟫) (fun g ↦ ⟪b, g⟫),
      integral_prod_mul (fun x ↦ ⟪b, x⟫) (fun g ↦ ⟪a, g⟫),
      hfst (fun x ↦ ⟪a, x⟫ * ⟪b, x⟫), hsnd (fun x ↦ ⟪a, x⟫ * ⟪b, x⟫),
      hiso.integral_inner_mul_inner, hG.integral_inner_mul_inner,
      hG.integral_inner_eq_zero, hG.integral_inner_eq_zero, inv_pow, hs2]
    field_simp
    ring

/-- If `μ` has Poincaré constant `P`, its smoothed law has Poincaré constant
`(P + ε²)/(1 + ε²)`. -/
theorem hasPoincareConst_smoothedLaw [IsProbabilityMeasure μ] (hP : HasPoincareConst μ P)
    (ε : ℝ) : HasPoincareConst (smoothedLaw μ ε) ((P + ε ^ 2) / (1 + ε ^ 2)) := by
  intro f hf hfc
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  set a := (√(1 + ε ^ 2))⁻¹
  set b := (√(1 + ε ^ 2))⁻¹ * ε
  have ha : a ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  have hs2 : (√(1 + ε ^ 2)) ^ 2 = 1 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hT : (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ (√(1 + ε ^ 2))⁻¹ •
      (z.1 + ε • z.2)) = fun z ↦ a • z.1 + b • z.2 := by
    funext z; rw [smul_add, smul_smul]
  have hTc : Continuous fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ a • z.1 + b • z.2 := by
    fun_prop
  have hTm := hTc.measurable
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨L, hL⟩ := (hfc.fderiv ℝ).exists_bound_of_continuous (hf.continuous_fderiv one_ne_zero)
  have hdc := hf.continuous_fderiv one_ne_zero
  have hL2 : ∀ z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι,
      ‖‖fderiv ℝ f (a • z.1 + b • z.2)‖ ^ 2‖ ≤ L ^ 2 := fun z ↦ by
    rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (hL _) 2
  have hGi : Integrable (fun g ↦ ∫ x, ‖fderiv ℝ f (a • x + b • g)‖ ^ 2 ∂μ) γ :=
    Integrable.of_bound (continuous_integral_slice (ν := μ)
      (F := fun z ↦ ‖fderiv ℝ f (a • z.1 + b • z.2)‖ ^ 2) (by fun_prop) hL2).aestronglyMeasurable
      _ (ae_of_all _ (norm_integral_slice_le (ν := μ) hL2))
  have hgrad : Continuous fun y ↦ ‖gradient f y‖ ^ 2 := by
    simp_rw [norm_gradient_eq]; fun_prop
  rw [smoothedLaw, hT, variance_map hf.continuous.aemeasurable hTm.aemeasurable,
    integral_map hTm.aemeasurable hgrad.aestronglyMeasurable,
    integral_prod_symm (fun z ↦ ‖gradient f (a • z.1 + b • z.2)‖ ^ 2)
      (Integrable.of_bound (hgrad.comp hTc).aestronglyMeasurable
      (L ^ 2) (ae_of_all _ fun z ↦ by simpa only [norm_gradient_eq] using hL2 z))]
  simp only [norm_gradient_eq]
  rw [variance_prod_eq (ν := μ) (hf.continuous.comp hTc) (fun z ↦ hM _)]
  have h1 : ∫ g, (∫ x, f (a • x + b • g) ^ 2 ∂μ - (∫ x, f (a • x + b • g) ∂μ) ^ 2) ∂γ ≤
      ∫ g, P * (a ^ 2 * ∫ x, ‖fderiv ℝ f (a • x + b • g)‖ ^ 2 ∂μ) ∂γ := by
    refine integral_mono ((integrable_integral_slice_sq (ν := μ) (hf.continuous.comp hTc)
      (fun z ↦ hM _)).sub (integrable_sq_integral_slice (ν := μ) (hf.continuous.comp hTc)
      (fun z ↦ hM _))) ((hGi.const_mul _).const_mul _) fun g ↦ ?_
    have h := variance_slice_le hP hf hfc ha (b • g)
    have hc : Continuous fun x ↦ f (a • x + b • g) := hf.continuous.comp (by fun_prop)
    rw [variance_eq_sub (MemLp.of_bound hc.aestronglyMeasurable M
      (ae_of_all _ fun x ↦ hM _))] at h
    simpa only [Pi.pow_apply] using h
  have h2 := variance_integral_slice_le (μ := μ) hf hfc a b
  refine (add_le_add h1 h2).trans_eq ?_
  rw [integral_const_mul, integral_const_mul, integral_const_mul, ← mul_assoc, ← add_mul]
  congr 1
  simp only [a, b, mul_pow, inv_pow, hs2]
  field_simp

/-- If `μ` has Poincaré constant `P ≥ 1`, so has its smoothed law. -/
theorem hasPoincareConst_smoothedLaw_of_one_le [IsProbabilityMeasure μ]
    (hP : HasPoincareConst μ P) (hP1 : 1 ≤ P) (ε : ℝ) : HasPoincareConst (smoothedLaw μ ε) P :=
  (hasPoincareConst_smoothedLaw hP ε).mono <| by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ε]

/-- **Moments**: `E f(X_ε) → E f(X)` as `ε → 0` for every polynomial `f`, if all moments of `μ`
are finite. -/
theorem tendsto_integral_eval_smoothedLaw [IsProbabilityMeasure μ]
    (hmom : ∀ n : ℕ, Integrable (fun x ↦ ‖x‖ ^ n) μ) (f : MvPolynomial ι ℝ) :
    Tendsto (fun ε ↦ ∫ x, MvPolynomial.eval (⇑x) f ∂smoothedLaw μ ε) (𝓝 0)
      (𝓝 (∫ x, MvPolynomial.eval (⇑x) f ∂μ)) := by
  set γ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨hcd, C, N, hC⟩ := hasPolyGrowth_eval f 0
  have hcont : Continuous fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (⇑x) f := hcd.continuous
  have hbd : ∀ x : EuclideanSpace ℝ ι, |MvPolynomial.eval (⇑x) f| ≤ C * (1 + ‖x‖) ^ N := by
    intro x
    simpa [norm_iteratedFDeriv_zero] using hC 0 le_rfl x
  have hsq : Continuous fun ε : ℝ ↦ (√(1 + ε ^ 2))⁻¹ :=
    (by fun_prop : Continuous fun ε : ℝ ↦ √(1 + ε ^ 2)).inv₀
      fun ε ↦ (Real.sqrt_pos.2 (by positivity)).ne'
  have hT : ∀ ε : ℝ, Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (√(1 + ε ^ 2))⁻¹ • (z.1 + ε • z.2) := fun ε ↦ by fun_prop
  have hlhs : ∀ ε, ∫ x, MvPolynomial.eval (⇑x) f ∂smoothedLaw μ ε =
      ∫ z, MvPolynomial.eval (⇑((√(1 + ε ^ 2))⁻¹ • (z.1 + ε • z.2))) f ∂μ.prod γ := fun ε ↦
    integral_map (hT ε).aemeasurable hcont.aestronglyMeasurable
  have hrhs : ∫ x, MvPolynomial.eval (⇑x) f ∂μ =
      ∫ z, MvPolynomial.eval (⇑((√(1 + (0 : ℝ) ^ 2))⁻¹ • (z.1 + (0 : ℝ) • z.2))) f ∂μ.prod γ := by
    simp [integral_fun_fst (f := fun x : EuclideanSpace ℝ ι ↦ MvPolynomial.eval (⇑x) f)]
  simp_rw [hlhs]
  rw [hrhs]
  refine (continuousAt_of_dominated (bound := fun z ↦ C * ((1 + ‖z.1‖) ^ N * (1 + ‖z.2‖) ^ N))
    (Eventually.of_forall fun ε ↦ (hcont.comp (by fun_prop)).aestronglyMeasurable) ?_ ?_
    (ae_of_all _ fun z ↦ (hcont.comp ((hsq.smul (by fun_prop)))).continuousAt)).tendsto
  · filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with ε hε
    refine ae_of_all _ fun z ↦ ?_
    rw [Real.norm_eq_abs]
    have hC0 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hbd 0)
    refine (hbd _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ N
    have hs1 : (√(1 + ε ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by nlinarith))
    have hε1 : |ε| ≤ 1 := abs_le.2 ⟨hε.1.le, hε.2.le⟩
    calc 1 + ‖(√(1 + ε ^ 2))⁻¹ • (z.1 + ε • z.2)‖ ≤ 1 + (‖z.1‖ + ‖z.2‖) := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
          have h1 : ‖z.1 + ε • z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := (norm_add_le _ _).trans (by
            rw [norm_smul, Real.norm_eq_abs]
            nlinarith [norm_nonneg z.2])
          nlinarith [norm_nonneg (z.1 + ε • z.2), inv_nonneg.2 (Real.sqrt_nonneg (1 + ε ^ 2))]
      _ ≤ (1 + ‖z.1‖) * (1 + ‖z.2‖) := by nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  · exact ((integrable_one_add_norm_pow hmom N).mul_prod
      (integrable_one_add_norm_pow integrable_norm_pow_stdGaussian N)).const_mul C

end LogConcave

open LogConcave

variable {μ : Measure (EuclideanSpace ℝ ι)} {p : EuclideanSpace ℝ ι → ℝ}

/-- **Moments**: a log-concave law has all moments. -/
theorem IsLogConcaveLaw.integrable_norm_pow (hμ : IsLogConcaveLaw μ p) (n : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ n) μ := by
  have := hμ.isProbabilityMeasure
  have hT : Measurable fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      (√(1 + (1 : ℝ) ^ 2))⁻¹ • (z.1 + (1 : ℝ) • z.2) := by fun_prop
  have h1 := (isSmoothLogConcave_smoothedLaw hμ one_pos).integrable_norm_pow n
  rw [smoothedLaw, integrable_map_measure (by fun_prop) hT.aemeasurable] at h1
  have h2 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.2‖ ^ n)
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))) :=
    (integrable_norm_pow_stdGaussian n).comp_snd μ
  have h3 : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1‖ ^ n)
      (μ.prod (stdGaussian (EuclideanSpace ℝ ι))) := by
    refine ((h1.const_mul (2 ^ (n - 1) * √2 ^ n)).add (h2.const_mul (2 ^ (n - 1)))).mono'
      (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    set w := (√(1 + (1 : ℝ) ^ 2))⁻¹ • (z.1 + (1 : ℝ) • z.2) with hw
    have e : √2 • w - z.2 = z.1 := by
      rw [hw, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, smul_smul,
        mul_inv_cancel₀ (Real.sqrt_pos.2 two_pos).ne', one_smul, one_smul, add_sub_cancel_right]
    have hle : ‖z.1‖ ≤ √2 * ‖w‖ + ‖z.2‖ := by
      rw [← e]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simp only [Function.comp_apply, Pi.add_apply, norm_pow, norm_norm]
    calc ‖z.1‖ ^ n ≤ (√2 * ‖w‖ + ‖z.2‖) ^ n := pow_le_pow_left₀ (norm_nonneg _) hle n
      _ ≤ 2 ^ (n - 1) * ((√2 * ‖w‖) ^ n + ‖z.2‖ ^ n) :=
        add_pow_le (by positivity) (norm_nonneg _) n
      _ = _ := by rw [mul_pow]; ring
  simpa using h3.integral_prod_left

/-- A strongly log-concave law with curvature `κ > 0` that is isotropic has `κ ≤ 1`. -/
theorem IsStronglyLogConcaveLaw.curv_le_one [Nonempty ι] {κ : ℝ}
    (hμ : IsStronglyLogConcaveLaw μ p κ) (hκ : 0 < κ) (hiso : IsIsotropic μ) : κ ≤ 1 := by
  have := hμ.isProbabilityMeasure
  have h := (isSmoothStronglyLogConcave_smoothedLaw hμ hκ one_pos).curv_le_one
    (isIsotropic_smoothedLaw hiso 1)
  rw [div_le_one (by positivity)] at h
  linarith

end ProbabilityTheory
