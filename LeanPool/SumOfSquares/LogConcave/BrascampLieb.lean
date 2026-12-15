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

public import LeanPool.SumOfSquares.LogConcave.Bochner
public import LeanPool.SumOfSquares.LogConcave.Consistency
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Probability.Moments.Tilted

/-!
# The Brascamp–Lieb inequality and the moment generating function

Let `μ` be a strongly log-concave law with potential `V` and curvature in `[κ, Λ]`, `κ > 0`.

* **The finite approximate inverse**
  (`ProbabilityTheory.IsSmoothStronglyLogConcave.exists_integral_sq_le`): for `f` with bounded first
  three derivatives and `ε > 0` there is `w` (a discounted sum of finitely many Gaussian
  integrals) of polynomial growth through order three with `‖f - E f + 𝓛_V w‖₂ ≤ ε`.
* **Brascamp–Lieb**
  (`ProbabilityTheory.IsSmoothStronglyLogConcave.variance_le_integral_inner_inverse`):
  `Var f ≤ E ⟨(D²V)⁻¹ ∇f, ∇f⟩` for `f` of polynomial growth through order three, in particular
  for polynomials; hence the **Poincaré inequality** `Var f ≤ κ⁻¹ E ‖∇f‖²`
  (`ProbabilityTheory.IsSmoothStronglyLogConcave.variance_le`).
* **Linear tilts** (`ProbabilityTheory.IsSmoothStronglyLogConcave.tilted`): `μ` tilted by
  `⟨a, ·⟩` is strongly log-concave with potential `V - ⟨a, ·⟩` and the same curvature;
  `e^{⟨a, X⟩}` is integrable (`ProbabilityTheory.IsSmoothStronglyLogConcave.integrable_exp_inner`);
  hence, for `E X = 0`, the **moment generating function** bound `E e^{⟨a, X⟩} ≤ e^{‖a‖²/(2κ)}`
  (`ProbabilityTheory.IsSmoothStronglyLogConcave.integral_exp_inner_le`).
* An isotropic strongly log-concave law on a nonempty `ι` has `κ ≤ 1`
  (`ProbabilityTheory.IsSmoothStronglyLogConcave.curv_le_one`).

The smooth truncations `f_R(x) = χ(x/R) f(x)`, `R = n + 1`
(`ProbabilityTheory.LogConcave.cutoff`, for a bump `χ`: `ProbabilityTheory.LogConcave.bump`)
equal `f` near `x` once `R > ‖x‖`, have `|f_R| ≤ |f|`, `‖∇f_R‖ ≤ ‖∇f‖ + C |f|`, and compact
support, and are `C^m` with `f`; a compactly supported `C³` function has bounded first three
derivatives (`ProbabilityTheory.LogConcave.exists_hasBoundedDerivs_of_hasCompactSupport`).

**Proof sketch.** Approximate inverse: the discounted sum `u` with `s = 0` for the mollified drift
has equation error `e = -𝓛_V u - f` with `E e = -E f`, so `g = f - E f + 𝓛_V u = -(e - E e)`
and `(E g²)² ≤ E g⁴ ≤ ε⁴`. Brascamp–Lieb for `f` with bounded derivatives: with `g = f - E f`,
`r = g + 𝓛_V w`, `I = E g²`, and `A = E ⟨(D²V)⁻¹ ∇f, ∇f⟩`, integration by parts gives
`I = E g r + E ⟨∇f, ∇w⟩`; Cauchy–Schwarz gives `|E g r| ≤ √I ε` and `E (𝓛_V w)² ≤ (√I + ε)²`;
weighted Cauchy–Schwarz and Bochner give `|E ⟨∇f, ∇w⟩| ≤ √A (E ⟨D²V ∇w, ∇w⟩)^{1/2} ≤
√A (√I + ε)`. Thus `I ≤ √A (√I + ε) + √I ε` for every `ε > 0`, whence `√I ≤ √A`. For `f` of
polynomial growth this applies to `f_R`, which equals `f` near `x` once `R > ‖x‖`, with
`|f_R| ≤ |f|` and `‖∇f_R‖ ≤ ‖∇f‖ + C |f|`, so dominated convergence passes to the limit. Tilts:
`μ` is Lebesgue measure tilted by `-V`, tilts compose, and `e^{⟨a, x⟩ - V(x)}` is dominated by a
Gaussian. MGF: the cumulant generating function `ψ` of `⟨a, X⟩` has `ψ(0) = ψ'(0) = 0` and
`ψ''(t) = Var_t ⟨a, X⟩ ≤ ‖a‖²/κ` by Poincaré for the tilted law, so `ψ(1) ≤ ‖a‖²/(2κ)` by Taylor.
Isotropy: `1 = Var ⟨eᵢ, X⟩ ≤ κ⁻¹`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace ProbabilityTheory

namespace LogConcave

section Real

/-- The discriminant bound: `2tP ≤ A + t²B` for all `t` gives `P² ≤ AB`. -/
private theorem sq_le_mul_of_forall {A B P : ℝ} (h : ∀ t : ℝ, 2 * t * P ≤ A + t ^ 2 * B) :
    P ^ 2 ≤ A * B := by
  have := discrim_le_zero (a := B) (b := -(2 * P)) (c := A) fun t ↦ by nlinarith [h t]
  rw [discrim] at this
  nlinarith

/-- Cauchy–Schwarz from a pointwise quadratic bound: if `2t p ≤ α + t² β` for all `t`,
then `(E p)² ≤ E α E β`. -/
private theorem sq_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p α β : Ω → ℝ}
    (hp : Integrable p μ) (hα : Integrable α μ) (hβ : Integrable β μ)
    (h : ∀ t x, 2 * t * p x ≤ α x + t ^ 2 * β x) :
    (∫ x, p x ∂μ) ^ 2 ≤ (∫ x, α x ∂μ) * ∫ x, β x ∂μ := by
  refine sq_le_mul_of_forall fun t ↦ ?_
  have := integral_mono (hp.const_mul (2 * t)) (hα.add (hβ.const_mul (t ^ 2))) (fun x ↦ h t x)
  rwa [integral_const_mul, Pi.add_def, integral_add hα (hβ.const_mul _), integral_const_mul]
    at this

/-- If `a² ≤ A (a + ε) + a ε` for every `ε > 0` and `A ≥ 0`, then `a ≤ A`. -/
private theorem le_of_forall_sq_le {a A : ℝ} (hA : 0 ≤ A)
    (h : ∀ ε > 0, a ^ 2 ≤ A * (a + ε) + a * ε) : a ≤ A := by
  by_contra! hlt
  have ha : 0 < a := hA.trans_lt hlt
  set ε := a * (a - A) / (2 * (A + a))
  have hε : 0 < ε := by have : 0 < a - A := by linarith
                        positivity
  have h1 := h ε hε
  have h2 : ε * (A + a) = a * (a - A) / 2 := by
    simp only [ε]; field_simp
  nlinarith

/-- `(E g²)² ≤ E g⁴` for a probability measure. -/
private theorem sq_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (h2 : Integrable (fun x ↦ g x ^ 2) μ)
    (h4 : Integrable (fun x ↦ g x ^ 4) μ) :
    (∫ x, g x ^ 2 ∂μ) ^ 2 ≤ ∫ x, g x ^ 4 ∂μ := by
  have := sq_integral_le h2 h4 (integrable_const (1 : ℝ)) fun t x ↦ by
    nlinarith [sq_nonneg (g x ^ 2 - t)]
  simpa using this

end Real

section Inverse

variable {ι : Type*} [Fintype ι] {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

/-- The Hessian of a `κ`-convex potential, `κ > 0`, is invertible. -/
private theorem isInvertible_hessian (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ)
    (x : EuclideanSpace ℝ ι) : (fderiv ℝ (gradient V) x).IsInvertible := by
  set H := fderiv ℝ (gradient V) x
  have hinj : Function.Injective H := by
    refine (injective_iff_map_eq_zero H).2 fun v hv ↦ ?_
    have := hV.hessian_lower x v
    rw [hv, inner_zero_left] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by nlinarith [sq_nonneg ‖v‖]) (sq_nonneg _)))
  exact ⟨(LinearEquiv.ofInjectiveEndo H.toLinearMap hinj).toContinuousLinearEquiv, rfl⟩

/-- `D²V (D²V)⁻¹ v = v`. -/
private theorem hessian_apply_inverse (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ)
    (x v : EuclideanSpace ℝ ι) :
    fderiv ℝ (gradient V) x ((fderiv ℝ (gradient V) x).inverse v) = v :=
  (isInvertible_hessian hV hκ x).self_apply_inverse v

/-- `κ ‖(D²V)⁻¹ v‖² ≤ ⟨(D²V)⁻¹ v, v⟩`. -/
private theorem mul_norm_sq_le_inner_inverse (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ)
    (x v : EuclideanSpace ℝ ι) :
    κ * ‖(fderiv ℝ (gradient V) x).inverse v‖ ^ 2 ≤
      ⟪(fderiv ℝ (gradient V) x).inverse v, v⟫ := by
  have := hV.hessian_lower x ((fderiv ℝ (gradient V) x).inverse v)
  rwa [hessian_apply_inverse hV hκ, real_inner_comm] at this

/-- `‖(D²V)⁻¹ v‖ ≤ κ⁻¹ ‖v‖`. -/
private theorem norm_inverse_apply_le (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ)
    (x v : EuclideanSpace ℝ ι) : ‖(fderiv ℝ (gradient V) x).inverse v‖ ≤ κ⁻¹ * ‖v‖ := by
  set c := (fderiv ℝ (gradient V) x).inverse v
  have h1 := mul_norm_sq_le_inner_inverse hV hκ x v
  have h2 : ⟪c, v⟫ ≤ ‖c‖ * ‖v‖ := real_inner_le_norm c v
  rw [le_inv_mul_iff₀ hκ]
  rcases (norm_nonneg c).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact norm_nonneg v
  · nlinarith

/-- `‖(D²V)⁻¹‖ ≤ κ⁻¹`. -/
private theorem norm_inverse_le (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ)
    (x : EuclideanSpace ℝ ι) : ‖(fderiv ℝ (gradient V) x).inverse‖ ≤ κ⁻¹ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_inverse_apply_le hV hκ x)

/-- `⟨(D²V)⁻¹ v, v⟩ ≥ 0`. -/
private theorem inner_inverse_nonneg (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ)
    (x v : EuclideanSpace ℝ ι) : 0 ≤ ⟪(fderiv ℝ (gradient V) x).inverse v, v⟫ :=
  (mul_nonneg hκ.le (sq_nonneg _)).trans (mul_norm_sq_le_inner_inverse hV hκ x v)

/-- `⟨(D²V)⁻¹ v, v⟩ ≤ κ⁻¹ ‖v‖²`. -/
private theorem inner_inverse_le (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ)
    (x v : EuclideanSpace ℝ ι) : ⟪(fderiv ℝ (gradient V) x).inverse v, v⟫ ≤ κ⁻¹ * ‖v‖ ^ 2 := by
  calc ⟪(fderiv ℝ (gradient V) x).inverse v, v⟫
      ≤ ‖(fderiv ℝ (gradient V) x).inverse v‖ * ‖v‖ := real_inner_le_norm _ _
    _ ≤ κ⁻¹ * ‖v‖ * ‖v‖ := by gcongr; exact norm_inverse_apply_le hV hκ x v
    _ = κ⁻¹ * ‖v‖ ^ 2 := by ring

/-- `x ↦ (D²V(x))⁻¹` is continuous. -/
private theorem continuous_inverse (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ) :
    Continuous fun x ↦ (fderiv ℝ (gradient V) x).inverse := by
  have hc : Continuous (fderiv ℝ (gradient V)) :=
    (contDiff_gradient (n := 1) hV.contDiff).continuous_fderiv one_ne_zero
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  refine continuous_iff_continuousAt.2 fun x ↦ ?_
  obtain ⟨e, he⟩ := isInvertible_hessian hV hκ x
  have hu := NormedRing.inverse_continuousAt e.toUnit
  have he' : ((e.toUnit : (_ →L[ℝ] _)ˣ) : _ →L[ℝ] _) = fderiv ℝ (gradient V) x := he
  rw [he'] at hu
  exact hu.comp hc.continuousAt

/-- **Weighted Cauchy–Schwarz**: `2t ⟨a, b⟩ ≤ ⟨(D²V)⁻¹ a, a⟩ + t² ⟨D²V b, b⟩`. -/
private theorem two_mul_inner_le (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ)
    (x a b : EuclideanSpace ℝ ι) (t : ℝ) :
    2 * t * ⟪a, b⟫ ≤ ⟪(fderiv ℝ (gradient V) x).inverse a, a⟫ +
      t ^ 2 * ⟪fderiv ℝ (gradient V) x b, b⟫ := by
  set c := (fderiv ℝ (gradient V) x).inverse a
  have hc : fderiv ℝ (gradient V) x c = a := hessian_apply_inverse hV hκ x a
  have hpos : 0 ≤ ⟪fderiv ℝ (gradient V) x (c - t • b), c - t • b⟫ :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans (hV.hessian_lower x (c - t • b))
  have hsym : ⟪fderiv ℝ (gradient V) x b, c⟫ = ⟪a, b⟫ := by
    rw [← hc, real_inner_comm, inner_fderiv_gradient_comm hV.contDiff, real_inner_comm]
  rw [map_sub, map_smul, hc] at hpos
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hsym,
    RCLike.conj_to_real] at hpos
  rw [real_inner_comm a c]
  nlinarith

end Inverse

section Growth

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)} {V : EuclideanSpace ℝ ι → ℝ}
  {κ Λ : ℝ}

/-- Products of continuous functions of polynomial growth are integrable. -/
private theorem integrable_mul_of_hasPolyGrowth (hμ : IsSmoothLogConcave μ V κ Λ)
    {f g : EuclideanSpace ℝ ι → ℝ} (hf : HasPolyGrowth 0 f) (hg : HasPolyGrowth 0 g) :
    Integrable (fun x ↦ f x * g x) μ :=
  hμ.integrable_of_hasPolyGrowth
    (HasPolyGrowth.bilinear (ContinuousLinearMap.mul ℝ ℝ) hf hg)

/-- Inner products of continuous fields of polynomial growth are integrable. -/
private theorem integrable_inner_of_hasPolyGrowth (hμ : IsSmoothLogConcave μ V κ Λ)
    {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : HasPolyGrowth 0 f)
    (hg : HasPolyGrowth 0 g) : Integrable (fun x ↦ ⟪f x, g x⟫) μ :=
  hμ.integrable_of_hasPolyGrowth (HasPolyGrowth.bilinear (innerSL ℝ) hf hg)

/-- Squares of continuous functions of polynomial growth are integrable. -/
private theorem integrable_sq_of_hasPolyGrowth (hμ : IsSmoothLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : HasPolyGrowth 0 f) : Integrable (fun x ↦ f x ^ 2) μ := by
  simpa [sq] using integrable_mul_of_hasPolyGrowth hμ hf hf

/-- `x ↦ (D²V(x))⁻¹` is continuous and bounded by `κ⁻¹`. -/
private theorem hasPolyGrowth_inverse (hV : IsConvexPotential V κ Λ) (hκ : 0 < κ) :
    HasPolyGrowth 0 fun x ↦ (fderiv ℝ (gradient V) x).inverse :=
  hasPolyGrowth_zero_iff.2 ⟨continuous_inverse hV hκ, κ⁻¹, 0,
    fun x ↦ by simpa using norm_inverse_le hV hκ x⟩

/-- `⟨(D²V)⁻¹ ∇f, ∇f⟩` is integrable for `f` of polynomial growth through order one. -/
private theorem integrable_inner_inverse (hμ : IsSmoothLogConcave μ V κ Λ) (hκ : 0 < κ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : HasPolyGrowth 1 f) :
    Integrable (fun x ↦ ⟪(fderiv ℝ (gradient V) x).inverse (gradient f x), gradient f x⟫) μ :=
  integrable_inner_of_hasPolyGrowth hμ (HasPolyGrowth.bilinear
    (ContinuousLinearMap.id ℝ _) (hasPolyGrowth_inverse hμ.toIsConvexPotential hκ)
    hf.gradient) hf.gradient

/-- `⟨D²V ∇w, ∇w⟩` is integrable for `w` of polynomial growth through order one. -/
private theorem integrable_inner_hessian (hμ : IsSmoothLogConcave μ V κ Λ)
    {w : EuclideanSpace ℝ ι → ℝ} (hw : HasPolyGrowth 1 w) :
    Integrable (fun x ↦ ⟪fderiv ℝ (gradient V) x (gradient w x), gradient w x⟫) μ :=
  integrable_inner_of_hasPolyGrowth hμ (HasPolyGrowth.bilinear
    (ContinuousLinearMap.id ℝ _) hμ.toIsConvexPotential.hasPolyGrowth_hessian
    hw.gradient) hw.gradient

/-- `X` is integrable. -/
private theorem integrable_id (hμ : IsSmoothLogConcave μ V κ Λ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x) μ :=
  hμ.integrable_of_hasPolyGrowth
    (hasPolyGrowth_zero_iff.2 ⟨continuous_id, 1, 1, fun x ↦ by simp⟩)

end Growth

section Linear

variable {ι : Type*} [Fintype ι]

/-- `∇ (V - ⟨a, ·⟩) = ∇V - a`. -/
private theorem gradient_sub_inner {V : EuclideanSpace ℝ ι → ℝ} (hV : Differentiable ℝ V)
    (a : EuclideanSpace ℝ ι) : gradient (fun x ↦ V x - ⟪a, x⟫) = fun x ↦ gradient V x - a := by
  funext x
  have hd : fderiv ℝ (fun x ↦ V x - ⟪a, x⟫) x = fderiv ℝ V x - innerSL ℝ a :=
    ((hV x).hasFDerivAt.sub (innerSL ℝ a).hasFDerivAt).fderiv
  rw [gradient_eq_rieszL, gradient_eq_rieszL]
  simp only [hd, map_sub, rieszL_innerSL]

end Linear

section Cutoff

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- A smooth cutoff `χ`: `χ = 1` on the unit ball, `χ = 0` outside the ball of radius two. -/
noncomputable def bump : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The truncation `f_R(x) = χ(x/R) f(x)` at `R = n + 1`. -/
noncomputable def cutoff (f : EuclideanSpace ℝ ι → ℝ) (n : ℕ) (x : EuclideanSpace ℝ ι) : ℝ :=
  bump ι (((n : ℝ) + 1)⁻¹ • x) * f x

/-- `f_R = f` near every `x` with `‖x‖ < R`. -/
theorem cutoff_eventuallyEq (f : EuclideanSpace ℝ ι → ℝ) {n : ℕ} {x : EuclideanSpace ℝ ι}
    (hx : ‖x‖ < n + 1) : cutoff f n =ᶠ[𝓝 x] f := by
  filter_upwards [(continuous_norm.isOpen_preimage _ isOpen_Iio).mem_nhds hx] with y hy
  have hy' : ‖y‖ < n + 1 := hy
  rw [cutoff, (bump ι).one_of_mem_closedBall, one_mul]
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < n + 1), inv_mul_le_iff₀ (by positivity)]
  change ‖y‖ ≤ (n + 1) * 1
  linarith

/-- For every `x`, eventually `f_R = f` near `x`. -/
theorem eventually_cutoff_eventuallyEq (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    ∀ᶠ n in atTop, cutoff f n =ᶠ[𝓝 x] f :=
  eventually_atTop.2 ⟨⌈‖x‖⌉₊, fun n hn ↦ cutoff_eventuallyEq f (by
    have h1 := Nat.le_ceil ‖x‖
    have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
    linarith)⟩

/-- `|f_R| ≤ |f|`. -/
theorem abs_cutoff_le (f : EuclideanSpace ℝ ι → ℝ) (n : ℕ) (x : EuclideanSpace ℝ ι) :
    |cutoff f n x| ≤ |f x| := by
  rw [cutoff, abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨?_, (bump ι).le_one⟩)
  linarith [(bump ι).nonneg (x := ((n : ℝ) + 1)⁻¹ • x)]

/-- The cutoff `χ` has bounded derivative. -/
theorem exists_norm_fderiv_bump_le :
    ∃ C, 0 ≤ C ∧ ∀ y, ‖fderiv ℝ (bump ι) y‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((bump ι).contDiff (n := 1)).continuous_fderiv one_ne_zero
    |>.bounded_above_of_compact_support ((bump ι).hasCompactSupport.fderiv ℝ)
  exact ⟨max C 0, le_max_right _ _, fun y ↦ (hC y).trans (le_max_left _ _)⟩

/-- `‖∇f_R‖ ≤ ‖∇f‖ + C |f|` for `‖Dχ‖ ≤ C`. -/
theorem norm_gradient_cutoff_le {f : EuclideanSpace ℝ ι → ℝ} (hf : Differentiable ℝ f) {C : ℝ}
    (hC : ∀ y, ‖fderiv ℝ (bump ι) y‖ ≤ C) (n : ℕ) (x : EuclideanSpace ℝ ι) :
    ‖gradient (cutoff f n) x‖ ≤ ‖gradient f x‖ + C * |f x| := by
  rw [norm_gradient_eq, norm_gradient_eq]
  set c : ℝ := ((n : ℝ) + 1)⁻¹
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
  have hχ : HasFDerivAt (fun y ↦ bump ι (c • y))
      ((fderiv ℝ (bump ι) (c • x)).comp (c • ContinuousLinearMap.id ℝ _)) x :=
    (((bump ι).contDiff (n := 1)).differentiable one_ne_zero (c • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul c)
  have hd : fderiv ℝ (cutoff f n) x =
      bump ι (c • x) • fderiv ℝ f x + f x • fderiv ℝ (fun y ↦ bump ι (c • y)) x :=
    fderiv_fun_mul hχ.differentiableAt (hf x)
  have hnχ : ‖(fderiv ℝ (bump ι) (c • x)).comp (c • ContinuousLinearMap.id ℝ _)‖ ≤ C := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc0]
    have hid : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have h1 := hC (c • x)
    have h2 : c * ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)‖ ≤ 1 := by nlinarith
    nlinarith [norm_nonneg (fderiv ℝ (bump ι) (c • x)),
      norm_nonneg (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))]
  rw [hd, hχ.fderiv]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [(bump ι).nonneg (x := c • x)], (bump ι).le_one⟩
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right hnχ (abs_nonneg _)

/-- `f_R` has compact support. -/
theorem hasCompactSupport_cutoff (f : EuclideanSpace ℝ ι → ℝ) (n : ℕ) :
    HasCompactSupport (cutoff f n) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (2 * (n + 1)))
    fun x hx ↦ ?_
  rw [cutoff, (bump ι).zero_of_le_dist, zero_mul]
  rw [mem_closedBall_zero_iff, not_le] at hx
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < n + 1), le_inv_mul_iff₀ (by positivity)]
  change (n + 1) * 2 ≤ ‖x‖
  linarith

/-- `f_R` is `C^m` for `C^m` `f`. -/
theorem contDiff_cutoff {m : ℕ} {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ m f) (n : ℕ) :
    ContDiff ℝ m (cutoff f n) :=
  ((bump ι).contDiff.comp (contDiff_const_smul _)).mul hf

/-- A compactly supported `C³` function has bounded first three derivatives. -/
theorem exists_hasBoundedDerivs_of_hasCompactSupport {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 3 f) (hcf : HasCompactSupport f) :
    ∃ L₁ L₂ L₃, HasBoundedDerivs f L₁ L₂ L₃ := by
  obtain ⟨L₁, h₁⟩ := (hf.continuous_fderiv (by norm_num)).bounded_above_of_compact_support
    (hcf.fderiv ℝ)
  obtain ⟨L₂, h₂⟩ := (hf.continuous_iteratedFDeriv (m := 2) (by norm_num))
    |>.bounded_above_of_compact_support (hcf.iteratedFDeriv 2)
  obtain ⟨L₃, h₃⟩ := (hf.continuous_iteratedFDeriv (m := 3) (by norm_num))
    |>.bounded_above_of_compact_support (hcf.iteratedFDeriv 3)
  exact ⟨L₁, L₂, L₃, hf, h₁, h₂, h₃⟩

/-- The truncation of a `C³` function has bounded first three derivatives. -/
theorem hasBoundedDerivs_cutoff {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 3 f) (n : ℕ) :
    ∃ L₁ L₂ L₃, HasBoundedDerivs (cutoff f n) L₁ L₂ L₃ :=
  exists_hasBoundedDerivs_of_hasCompactSupport (contDiff_cutoff hf n) (hasCompactSupport_cutoff f n)

end Cutoff

end LogConcave

open LogConcave

namespace IsSmoothStronglyLogConcave


variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
  {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

/-- **The finite approximate inverse**: for `f` with bounded first three derivatives and `ε > 0`
there is `w` of polynomial growth through order three with `E (f - E f + 𝓛_V w)² ≤ ε²`. -/
theorem exists_integral_sq_le (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → ℝ} {L₁ L₂ L₃ : ℝ} (hf : HasBoundedDerivs f L₁ L₂ L₃) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ w : EuclideanSpace ℝ ι → ℝ, HasPolyGrowth 3 w ∧
      ∫ x, (f x - ∫ y, f y ∂μ + generator (gradient V) w x) ^ 2 ∂μ ≤ ε ^ 2 := by
  have hμ' := hμ.toIsSmoothLogConcave
  have := hμ'.isProbabilityMeasure
  have hV := hμ.toIsConvexPotential
  have hκ : 0 < 0 + κ := by simpa using hμ.curv_pos
  obtain ⟨a, h, n, ha, hh, hΛh, hint⟩ :=
    hμ'.exists_integral_norm_equationError_le hf le_rfl hκ hε
  set u := discountedSum (mollifiedDrift V a) 0 h n f
  have hu : HasPolyGrowth 3 u :=
    ((hV.isSmoothDrift_mollifiedDrift ha).hasBoundedDerivs_discountedSum
      le_rfl hκ hh hΛh hf n).hasPolyGrowth
  have hf3 := hf.hasPolyGrowth
  set m := ∫ y, f y ∂μ
  set g := fun x ↦ f x - m + generator (gradient V) u x
  have hg : HasPolyGrowth 0 g := ((hf3.mono (Nat.zero_le 3)).sub (hasPolyGrowth_const m)).add
    ((hV.hasPolyGrowth_generator le_rfl hu).mono (Nat.zero_le 1))
  have he : ∀ x, equationError V 0 u f x - ∫ y, equationError V 0 u f y ∂μ = -g x := by
    intro x
    rw [hμ'.integral_equationError 0 (hu.mono (by norm_num))
      (hμ'.integrable_of_hasPolyGrowth (hf3.mono (Nat.zero_le 3)))]
    simp only [equationError, g, zero_smul, zero_sub]
    ring
  have h4 : ∫ x, g x ^ 4 ∂μ ≤ ε ^ 4 := by
    refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun x ↦ ?_)) hint
    simp only [he, Real.norm_eq_abs, abs_neg, (by decide : Even 4).pow_abs]
  have i2 := LogConcave.integrable_sq_of_hasPolyGrowth hμ' hg
  have i4 : Integrable (fun x ↦ g x ^ 4) μ := by
    have := LogConcave.integrable_sq_of_hasPolyGrowth hμ'
      (HasPolyGrowth.bilinear (ContinuousLinearMap.mul ℝ ℝ) hg hg)
    refine this.congr (ae_of_all _ fun x ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply']
    ring
  refine ⟨u, hu, ?_⟩
  have hnn : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
  refine (pow_le_pow_iff_left₀ hnn (by positivity) two_ne_zero).1 ?_
  calc (∫ x, g x ^ 2 ∂μ) ^ 2 ≤ ∫ x, g x ^ 4 ∂μ := LogConcave.sq_integral_sq_le i2 i4
    _ ≤ ε ^ 4 := h4
    _ = (ε ^ 2) ^ 2 := by ring

/-- One step of Brascamp–Lieb for `f` with bounded derivatives: with `I = E (f - E f)²` and
`A = E ⟨(D²V)⁻¹ ∇f, ∇f⟩`, `I ≤ √A (√I + ε) + √I ε` for every `ε > 0`. -/
private theorem integral_sq_le_step (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → ℝ} {L₁ L₂ L₃ : ℝ} (hf : HasBoundedDerivs f L₁ L₂ L₃) {ε : ℝ}
    (hε : 0 < ε) : ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ ≤
      √(∫ x, ⟪(fderiv ℝ (gradient V) x).inverse (gradient f x), gradient f x⟫ ∂μ) *
        (√(∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) + ε) + √(∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ) * ε := by
  have hμ' := hμ.toIsSmoothLogConcave
  have hV := hμ.toIsConvexPotential
  obtain ⟨w, hw, hr⟩ := hμ.exists_integral_sq_le hf hε
  set m := ∫ y, f y ∂μ
  set g : EuclideanSpace ℝ ι → ℝ := fun x ↦ f x - m
  set L := generator (gradient V) w
  set r : EuclideanSpace ℝ ι → ℝ := fun x ↦ g x + L x
  set I := ∫ x, g x ^ 2 ∂μ
  set A := ∫ x, ⟪(fderiv ℝ (gradient V) x).inverse (gradient f x), gradient f x⟫ ∂μ
  have hr' : ∫ x, r x ^ 2 ∂μ ≤ ε ^ 2 := hr
  have hf1 : HasPolyGrowth 1 f := hf.hasPolyGrowth.mono (by norm_num)
  have hw1 : HasPolyGrowth 1 w := hw.mono (by norm_num)
  have hg : HasPolyGrowth 3 g :=
    hf.hasPolyGrowth.sub (hasPolyGrowth_const m)
  have hL0 : HasPolyGrowth 0 L :=
    (hV.hasPolyGrowth_generator le_rfl hw).mono (Nat.zero_le 1)
  have hg0 : HasPolyGrowth 0 g := hg.mono (Nat.zero_le 3)
  have hr0 : HasPolyGrowth 0 r := hg0.add hL0
  have iI := LogConcave.integrable_sq_of_hasPolyGrowth hμ' hg0
  have irr := LogConcave.integrable_sq_of_hasPolyGrowth hμ' hr0
  have igr := LogConcave.integrable_mul_of_hasPolyGrowth hμ' hg0 hr0
  have igL : Integrable (fun x ↦ g x * -L x) μ :=
    LogConcave.integrable_mul_of_hasPolyGrowth hμ' hg0 (hL0.neg)
  have iP := LogConcave.integrable_inner_of_hasPolyGrowth hμ'
    hf1.gradient hw1.gradient
  have hA : 0 ≤ A := integral_nonneg fun x ↦ LogConcave.inner_inverse_nonneg hV hμ.curv_pos x _
  have hI : 0 ≤ I := integral_nonneg fun x ↦ sq_nonneg _
  have h1 : I = ∫ x, g x * r x ∂μ + ∫ x, ⟪gradient f x, gradient w x⟫ ∂μ := by
    have hibp : ∫ x, g x * -L x ∂μ = ∫ x, ⟪gradient g x, gradient w x⟫ ∂μ :=
      hμ'.integral_mul_neg_generator (hg.mono (by norm_num))
        (hw.mono (by norm_num))
    rw [show gradient g = gradient f from funext (gradient_sub_const f m)] at hibp
    rw [← hibp, ← integral_add igr igL]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [r]
    ring
  have hQ : |∫ x, g x * r x ∂μ| ≤ √I * ε := by
    have h2 : (∫ x, g x * r x ∂μ) ^ 2 ≤ I * ε ^ 2 :=
      (LogConcave.sq_integral_le igr iI irr fun t x ↦ by
        nlinarith [sq_nonneg (g x - t * r x)]).trans (mul_le_mul_of_nonneg_left hr' hI)
    have := Real.abs_le_sqrt h2
    rwa [Real.sqrt_mul hI, Real.sqrt_sq hε.le] at this
  have hM : ∫ x, L x ^ 2 ∂μ ≤ (√I + ε) ^ 2 := by
    have h3 : ∫ x, L x ^ 2 ∂μ = ∫ x, r x ^ 2 ∂μ - 2 * ∫ x, g x * r x ∂μ + I := by
      have i1 : Integrable (fun x ↦ r x ^ 2 - 2 * (g x * r x)) μ := irr.sub (igr.const_mul 2)
      have : ∫ x, L x ^ 2 ∂μ = ∫ x, (r x ^ 2 - 2 * (g x * r x) + g x ^ 2) ∂μ := by
        congr 1 with x
        simp only [r]
        ring
      rw [this, integral_add i1 iI, integral_sub irr (igr.const_mul 2), integral_const_mul]
    have := Real.sq_sqrt hI
    nlinarith [(abs_le.1 hQ).1]
  have hP : |∫ x, ⟪gradient f x, gradient w x⟫ ∂μ| ≤ √A * (√I + ε) := by
    have h4 : ∫ x, ⟪fderiv ℝ (gradient V) x (gradient w x), gradient w x⟫ ∂μ ≤
        ∫ x, L x ^ 2 ∂μ := by
      classical
      rw [hμ'.integral_generator_sq hw, le_add_iff_nonneg_left]
      exact integral_nonneg fun x ↦ by unfold hessNormSq; positivity
    have h5 := LogConcave.sq_integral_le iP (LogConcave.integrable_inner_inverse hμ'
      hμ.curv_pos hf1) (LogConcave.integrable_inner_hessian hμ' hw1)
      fun t x ↦ LogConcave.two_mul_inner_le hV hμ.curv_pos x _ _ t
    have := Real.abs_le_sqrt (h5.trans (mul_le_mul_of_nonneg_left (h4.trans hM) hA))
    rwa [Real.sqrt_mul hA, Real.sqrt_sq (by positivity)] at this
  calc I = ∫ x, g x * r x ∂μ + ∫ x, ⟪gradient f x, gradient w x⟫ ∂μ := h1
    _ ≤ √I * ε + √A * (√I + ε) :=
        add_le_add ((le_abs_self _).trans hQ) ((le_abs_self _).trans hP)
    _ = √A * (√I + ε) + √I * ε := by ring

/-- **Brascamp–Lieb** for `f` with bounded first three derivatives. -/
private theorem variance_le_of_hasBoundedDerivs (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → ℝ} {L₁ L₂ L₃ : ℝ} (hf : HasBoundedDerivs f L₁ L₂ L₃) :
    variance f μ ≤
      ∫ x, ⟪(fderiv ℝ (gradient V) x).inverse (gradient f x), gradient f x⟫ ∂μ := by
  rw [variance_eq_integral hf.contDiff.continuous.aemeasurable]
  set I := ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ
  set A := ∫ x, ⟪(fderiv ℝ (gradient V) x).inverse (gradient f x), gradient f x⟫ ∂μ
  have hI : 0 ≤ I := integral_nonneg fun x ↦ sq_nonneg _
  have hA : 0 ≤ A := integral_nonneg fun x ↦
    LogConcave.inner_inverse_nonneg hμ.toIsConvexPotential hμ.curv_pos x _
  have key : √I ≤ √A := LogConcave.le_of_forall_sq_le (Real.sqrt_nonneg _) fun ε hε ↦ by
    rw [Real.sq_sqrt hI]
    exact integral_sq_le_step hμ hf hε
  calc I = √I ^ 2 := (Real.sq_sqrt hI).symm
    _ ≤ √A ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) key 2
    _ = A := Real.sq_sqrt hA

/-- The energies `E ⟨(D²V)⁻¹ ∇f_R, ∇f_R⟩` of the truncations converge. -/
private theorem tendsto_integral_inner_inverse_cutoff (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : HasPolyGrowth 3 f) :
    Tendsto (fun n ↦ ∫ x, ⟪(fderiv ℝ (gradient V) x).inverse
        (gradient (LogConcave.cutoff f n) x), gradient (LogConcave.cutoff f n) x⟫ ∂μ) atTop
      (𝓝 (∫ x, ⟪(fderiv ℝ (gradient V) x).inverse (gradient f x), gradient f x⟫ ∂μ)) := by
  have hμ' := hμ.toIsSmoothLogConcave
  have hV := hμ.toIsConvexPotential
  have hκ := hμ.curv_pos
  obtain ⟨C, -, hC⟩ := LogConcave.exists_norm_fderiv_bump_le (ι := ι)
  have hg0 : HasPolyGrowth 0 (gradient f) :=
    (hf.mono (by norm_num)).gradient
  have hf0 : HasPolyGrowth 0 f := hf.mono (Nat.zero_le 3)
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ κ⁻¹ * (2 * ⟪gradient f x, gradient f x⟫ + 2 * C ^ 2 * f x ^ 2)) (fun n ↦ ?_)
    ?_ (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · obtain ⟨L₁, L₂, L₃, hb⟩ := LogConcave.hasBoundedDerivs_cutoff hf.1 n
    have hg : Continuous (gradient (LogConcave.cutoff f n)) :=
      (contDiff_gradient (n := 2) hb.contDiff).continuous
    exact (((LogConcave.continuous_inverse hV hκ).clm_apply hg).inner hg).aestronglyMeasurable
  · exact (((LogConcave.integrable_inner_of_hasPolyGrowth hμ' hg0 hg0).const_mul 2).add
      ((LogConcave.integrable_sq_of_hasPolyGrowth hμ' hf0).const_mul _)).const_mul _
  · rw [Real.norm_eq_abs, abs_of_nonneg (LogConcave.inner_inverse_nonneg hV hκ x _)]
    refine (LogConcave.inner_inverse_le hV hκ x _).trans ?_
    have h := LogConcave.norm_gradient_cutoff_le (hf.1.differentiable (by norm_num)) hC n x
    rw [real_inner_self_eq_norm_sq]
    gcongr
    nlinarith [sq_nonneg (‖gradient f x‖ - C * |f x|), sq_abs (f x),
      norm_nonneg (gradient (LogConcave.cutoff f n) x)]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [LogConcave.eventually_cutoff_eventuallyEq f x] with n hn
    rw [hn.gradient_eq]

/-- The variances of the truncations converge. -/
private theorem tendsto_variance_cutoff (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : HasPolyGrowth 3 f) :
    Tendsto (fun n ↦ variance (LogConcave.cutoff f n) μ) atTop (𝓝 (variance f μ)) := by
  have hμ' := hμ.toIsSmoothLogConcave
  have := hμ'.isProbabilityMeasure
  have hc : Continuous f := hf.1.continuous
  have hcn : ∀ n, Continuous (LogConcave.cutoff f n) := fun n ↦
    (((LogConcave.bump ι).continuous.comp (continuous_const_smul _)).mul hc)
  have hf0 : HasPolyGrowth 0 f := hf.mono (Nat.zero_le 3)
  have i1 : Integrable f μ := hμ'.integrable_of_hasPolyGrowth hf0
  have i2 := LogConcave.integrable_sq_of_hasPolyGrowth hμ' hf0
  have hsq : ∀ n x, LogConcave.cutoff f n x ^ 2 ≤ f x ^ 2 := fun n x ↦
    sq_le_sq.2 (LogConcave.abs_cutoff_le f n x)
  have i2n : ∀ n, Integrable (fun x ↦ LogConcave.cutoff f n x ^ 2) μ := fun n ↦
    i2.mono' ((hcn n).pow 2).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hsq n x)
  have key : ∀ g : EuclideanSpace ℝ ι → ℝ, Continuous g → Integrable (fun x ↦ g x ^ 2) μ →
      variance g μ = ∫ x, g x ^ 2 ∂μ - (∫ x, g x ∂μ) ^ 2 := fun g hg h ↦ by
    rw [variance_eq_sub ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2 h)]
    rfl
  have hlim : ∀ x, ∀ᶠ n in atTop, LogConcave.cutoff f n x = f x := fun x ↦
    (LogConcave.eventually_cutoff_eventuallyEq f x).mono fun n hn ↦ hn.eq_of_nhds
  have h1 : Tendsto (fun n ↦ ∫ x, LogConcave.cutoff f n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ |f x|)
      (fun n ↦ (hcn n).aestronglyMeasurable) i1.abs
      (fun n ↦ ae_of_all _ fun x ↦ LogConcave.abs_cutoff_le f n x)
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ((hlim x).mono fun n hn ↦ hn.symm))
  have h2 : Tendsto (fun n ↦ ∫ x, LogConcave.cutoff f n x ^ 2 ∂μ) atTop
      (𝓝 (∫ x, f x ^ 2 ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ f x ^ 2)
      (fun n ↦ ((hcn n).pow 2).aestronglyMeasurable) i2
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hsq n x)
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr'
        ((hlim x).mono fun n hn ↦ by simp only [hn]))
  rw [key f hc i2]
  exact (h2.sub (h1.pow 2)).congr fun n ↦ (key _ (hcn n) (i2n n)).symm

/-- **Brascamp–Lieb**: `Var f ≤ E ⟨(D²V)⁻¹ ∇f, ∇f⟩` for `f` of polynomial growth through order
three. -/
theorem variance_le_integral_inner_inverse (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    {f : EuclideanSpace ℝ ι → ℝ} (hf : HasPolyGrowth 3 f) :
    variance f μ ≤
      ∫ x, ⟪(fderiv ℝ (gradient V) x).inverse (gradient f x), gradient f x⟫ ∂μ :=
  le_of_tendsto_of_tendsto' (tendsto_variance_cutoff hμ hf)
    (tendsto_integral_inner_inverse_cutoff hμ hf) fun n ↦ by
      obtain ⟨L₁, L₂, L₃, hb⟩ := LogConcave.hasBoundedDerivs_cutoff hf.1 n
      exact variance_le_of_hasBoundedDerivs hμ hb

/-- **The Poincaré inequality** `Var f ≤ κ⁻¹ E ‖∇f‖²` for `f` of polynomial growth through order
three. -/
theorem variance_le (hμ : IsSmoothStronglyLogConcave μ V κ Λ) {f : EuclideanSpace ℝ ι → ℝ}
    (hf : HasPolyGrowth 3 f) : variance f μ ≤ κ⁻¹ * ∫ x, ‖gradient f x‖ ^ 2 ∂μ := by
  have hμ' := hμ.toIsSmoothLogConcave
  have hg0 : HasPolyGrowth 0 (gradient f) :=
    (hf.mono (by norm_num)).gradient
  have i : Integrable (fun x ↦ ‖gradient f x‖ ^ 2) μ :=
    (LogConcave.integrable_inner_of_hasPolyGrowth hμ' hg0 hg0).congr
      (ae_of_all _ fun x ↦ real_inner_self_eq_norm_sq _)
  refine (hμ.variance_le_integral_inner_inverse hf).trans ?_
  rw [← integral_const_mul]
  exact integral_mono (LogConcave.integrable_inner_inverse hμ' hμ.curv_pos
    (hf.mono (by norm_num))) (i.const_mul _)
    fun x ↦ LogConcave.inner_inverse_le hμ.toIsConvexPotential hμ.curv_pos x _

/-- **Linear tilts**: `μ` tilted by `⟨a, ·⟩` is strongly log-concave with potential
`V - ⟨a, ·⟩` and the same curvature. -/
theorem tilted (hμ : IsSmoothStronglyLogConcave μ V κ Λ) (a : EuclideanSpace ℝ ι) :
    IsSmoothStronglyLogConcave (μ.tilted fun x ↦ ⟪a, x⟫) (fun x ↦ V x - ⟪a, x⟫) κ Λ := by
  have hV := hμ.toIsConvexPotential
  have hH : fderiv ℝ (gradient fun x ↦ V x - ⟪a, x⟫) = fderiv ℝ (gradient V) := by
    rw [LogConcave.gradient_sub_inner (hV.contDiff.differentiable (by norm_num)) a]
    funext x
    exact fderiv_sub_const _
  have hμV : μ = volume.tilted fun x ↦ -V x := hμ.eq_withDensity
  refine { toIsConvexPotential := ⟨hV.contDiff.sub (innerSL ℝ a).contDiff, hV.curv_nonneg,
    hV.curv_le, fun x v ↦ ?_, fun x v ↦ ?_⟩, curv_pos := hμ.curv_pos, eq_withDensity := ?_ }
  · rw [hH]; exact hV.hessian_lower x v
  · rw [hH]; exact hV.hessian_upper x v
  · rw [hμV, tilted_tilted hμ.integrable_exp_neg]
    change volume.tilted _ = volume.tilted fun x ↦ -(V x - ⟪a, x⟫)
    congr 1
    funext x
    simp only [Pi.add_apply]
    ring

/-- `e^{⟨a, X⟩}` is integrable. -/
theorem integrable_exp_inner (hμ : IsSmoothStronglyLogConcave μ V κ Λ) (a : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ Real.exp ⟪a, x⟫) μ := by
  have hV := hμ.toIsConvexPotential
  have hc : Continuous V := hV.contDiff.continuous
  rw [hμ.eq_withDensity]
  set Z := ∫ y, Real.exp (-V y)
  have hZ : 0 ≤ Z := integral_nonneg fun y ↦ (Real.exp_pos _).le
  set K := Real.exp (-V 0 + ‖gradient V 0‖ ^ 2 / κ)
  have hm : Measurable fun x ↦ ENNReal.ofReal (Real.exp (-V x) / Z) :=
    ((hc.measurable.neg.exp).div_const Z).ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine ((integrable_exp_neg_mul_sq_norm_add_inner a
    (by linarith [hμ.curv_pos] : 0 < κ / 4)).const_mul (K / Z)).mono'
    (hm.ennreal_toReal.smul
      (Real.measurable_exp.comp (innerSL ℝ a).continuous.measurable)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hρ : 0 ≤ Real.exp (-V x) / Z := div_nonneg (Real.exp_pos _).le hZ
  rw [ENNReal.toReal_ofReal hρ, Real.norm_eq_abs, smul_eq_mul,
    abs_of_nonneg (mul_nonneg hρ (Real.exp_pos _).le), Real.exp_add]
  calc Real.exp (-V x) / Z * Real.exp ⟪a, x⟫
      ≤ K * Real.exp (-(κ / 4) * ‖x‖ ^ 2) / Z * Real.exp ⟪a, x⟫ := by
        gcongr
        exact hV.exp_neg_le hμ.curv_pos x
    _ = K / Z * (Real.exp (-(κ / 4) * ‖x‖ ^ 2) * Real.exp ⟪a, x⟫) := by ring

/-- **The moment generating function** `E e^{⟨a, X⟩} ≤ e^{‖a‖²/(2κ)}` for `E X = 0`. -/
theorem integral_exp_inner_le (hμ : IsSmoothStronglyLogConcave μ V κ Λ) (hmean : ∫ x, x ∂μ = 0)
    (a : EuclideanSpace ℝ ι) :
    ∫ x, Real.exp ⟪a, x⟫ ∂μ ≤ Real.exp (‖a‖ ^ 2 / (2 * κ)) := by
  have hμ' := hμ.toIsSmoothLogConcave
  have := hμ'.isProbabilityMeasure
  set X : EuclideanSpace ℝ ι → ℝ := fun x ↦ ⟪a, x⟫
  have hint : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * X x)) μ := fun t ↦ by
    simpa [X, real_inner_smul_left] using hμ.integrable_exp_inner (t • a)
  have hs : Set.Icc (0 : ℝ) 1 ⊆ interior (integrableExpSet X μ) := by
    have : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall hint
    simp [this]
  have hc : μ[X] = 0 := by
    simp only [X]
    rw [integral_inner (LogConcave.integrable_id hμ') a, hmean, inner_zero_right]
  obtain ⟨u, hu, h2⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul one_pos hc hs
  have hvar : iteratedDeriv 2 (cgf X μ) u ≤ ‖a‖ ^ 2 / κ := by
    rw [← variance_tilted_mul (hs (Set.mem_Icc_of_Ioo hu))]
    have htilt : μ.tilted (u * X ·) = μ.tilted fun x ↦ ⟪u • a, x⟫ := by
      congr 1
      funext x
      simp [X, real_inner_smul_left]
    rw [htilt]
    have hμu := hμ.tilted (u • a)
    have := hμu.toIsSmoothLogConcave.isProbabilityMeasure
    refine (hμu.variance_le (LogConcave.hasPolyGrowth_inner_const a)).trans_eq ?_
    simp_rw [gradient_inner_const]
    simp [div_eq_inv_mul]
  have hmgf : mgf X μ 1 = ∫ x, Real.exp ⟪a, x⟫ ∂μ := by simp [mgf, X]
  rw [← hmgf, ← exp_cgf (hint 1), Real.exp_le_exp, h2]
  calc iteratedDeriv 2 (cgf X μ) u * 1 ^ 2 / 2 ≤ ‖a‖ ^ 2 / κ * 1 ^ 2 / 2 := by gcongr
    _ = ‖a‖ ^ 2 / (2 * κ) := by ring

/-- An isotropic strongly log-concave law on a nonempty `ι` has `κ ≤ 1`. -/
theorem curv_le_one [Nonempty ι] (hμ : IsSmoothStronglyLogConcave μ V κ Λ) (hiso : IsIsotropic μ) :
    κ ≤ 1 := by
  have hμ' := hμ.toIsSmoothLogConcave
  have := hμ'.isProbabilityMeasure
  obtain ⟨i⟩ := ‹Nonempty ι›
  set v : EuclideanSpace ℝ ι := EuclideanSpace.basisFun ι ℝ i
  have hv : ‖v‖ = 1 := (EuclideanSpace.basisFun ι ℝ).orthonormal.1 i
  have hX : variance (fun x ↦ ⟪v, x⟫) μ = 1 := by
    rw [variance_eq_integral (X := fun x ↦ ⟪v, x⟫) (innerSL ℝ v).continuous.aemeasurable,
      integral_inner (LogConcave.integrable_id hμ') v, hiso.integral_id, inner_zero_right]
    simp only [sub_zero, sq]
    rw [hiso.integral_inner_mul_inner v v, real_inner_self_eq_norm_sq, hv, one_pow]
  have h := hμ.variance_le (LogConcave.hasPolyGrowth_inner_const v)
  rw [hX] at h
  simp_rw [gradient_inner_const] at h
  simp only [hv, one_pow, integral_const, probReal_univ, smul_eq_mul, mul_one] at h
  exact (one_le_inv₀ hμ.curv_pos).1 h

end IsSmoothStronglyLogConcave

end ProbabilityTheory
