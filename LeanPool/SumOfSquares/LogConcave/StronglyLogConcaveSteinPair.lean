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
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The Stein pair of a strongly log-concave law

For `u : ℝ^ι → ℝ^ι` let `H = Du` (the matrix `ProbabilityTheory.LogConcave.jacobian u`,
`Hᵢⱼ = ∂ⱼ uᵢ`) and `r = x + 𝓛_V u` (`ProbabilityTheory.LogConcave.residual`). An **approximate
Stein solution** (`ProbabilityTheory.LogConcave.IsSteinSolution μ V κ η u`) has polynomial growth
through order three, `‖Du‖ ≤ κ⁻¹`, and `E ‖r‖⁴ ≤ η⁴`.

* **Existence** (`ProbabilityTheory.IsSmoothStronglyLogConcave.exists_isSteinSolution`): for a
  strongly log-concave law with `E X = 0` and `η > 0`, the discounted sum
  `u = h ∑_{j<n} P_h^j id` for a mollified drift is one, for suitable `a, h, n`.
* **The Stein identity** (`ProbabilityTheory.IsSmoothLogConcave.integral_inner_mul`,
  `ProbabilityTheory.IsSmoothLogConcave.integral_mul_eval`): for every `u` of polynomial growth
  through order two and every test `φ` of polynomial growth through order one (in particular
  every polynomial), `E ⟨c, X⟩ φ(X) = E ⟨c, H ∇φ⟩ + E ⟨c, r⟩ φ`.
* `‖H c‖, ‖Hᵀ c‖ ≤ ‖Du‖ ‖c‖` (`ProbabilityTheory.LogConcave.sum_jacobian_mulVec_sq_le`,
  `ProbabilityTheory.LogConcave.sum_transpose_jacobian_mulVec_sq_le`), and `r` has polynomial
  growth for `u` of polynomial growth through order two
  (`ProbabilityTheory.LogConcave.IsConvexPotential.hasPolyGrowth_residual`).
* **A Gram factorization** `B = ∑ₖ cₖ cₖᵀ` of `B ≥ 0` (`ProbabilityTheory.LogConcave.exists_gram`),
  with `B x = ∑ₖ ⟨cₖ, x⟩ cₖ` (`ProbabilityTheory.LogConcave.gramVec`), `‖B‖_F² ≤ √ζ` and
  `‖B‖_F Tr B ≤ √ζ` for `B ≤ ζ I`, `Tr B ≤ 1` (`ProbabilityTheory.LogConcave.sum_sq_le_sqrt`),
  `Tr (B Du) = ∑ₖ ⟨cₖ, ∇⟨cₖ, u⟩⟩` (`ProbabilityTheory.LogConcave.trace_mul_jacobian_eq`),
  `E ‖B X‖² = ‖B‖_F²` for isotropic `μ`, and `E ‖B X‖⁴ ≤ K ‖B‖_F⁴` whenever
  `E ⟨a, X⟩⁴ ≤ K ‖a‖⁴` for all `a`
  (`ProbabilityTheory.LogConcave.integral_norm_gramVec_pow_four_le`), hence
  `E ⟨B X, w⟩² ≤ √K ‖B‖_F² ε²` when `E ‖w‖⁴ ≤ ε⁴`
  (`ProbabilityTheory.LogConcave.integral_inner_gramVec_sq_le`); and for `f = Tr (B Du)` with
  `‖Du‖ ≤ C` and `E ‖D²⟨a, u⟩‖_F² ≤ (1 + η)² ‖a‖²`, `-E ⟨B X, Du ∇f⟩ ≤ C (1 + η) ‖B‖_F Tr B`
  (`ProbabilityTheory.LogConcave.neg_integral_inner_gramVec_le`).
* For an approximate Stein solution: `E ⟨r, c⟩² ≤ η² ‖c‖²`
  (`ProbabilityTheory.LogConcave.IsSteinSolution.integral_inner_residual_sq_le`), the **Hessian
  energy** `E ‖D²⟨c, u⟩‖_F² ≤ (1 + η)² ‖c‖²` for isotropic `μ`
  (`ProbabilityTheory.LogConcave.IsSteinSolution.integral_hessNormSq_le`), and the **trace
  variance** `Var Tr (B H) ≤ (20/κ) ζ^{1/2}` for `B ≥ 0`, `Tr B ≤ 1`, `B ≤ ζ I`, `η ≤ 1`
  (`ProbabilityTheory.LogConcave.IsSteinSolution.variance_trace_le`).
* Moments from Poincaré, for isotropic `μ`: `E ⟨a, X⟩⁴ ≤ (1 + 4/κ) ‖a‖⁴`
  (`ProbabilityTheory.IsSmoothStronglyLogConcave.integral_inner_pow_four_le`) and
  `Var (Xᵀ B X) ≤ (4/κ) ‖B‖_F²`
  (`ProbabilityTheory.IsSmoothStronglyLogConcave.variance_quadForm_le`).

**Proof sketch.** Existence: for `s = 0` and `f = id` the equation error of the discounted sum is
`-r`, centered as `E X = 0`, so its `L⁴` bound is the residual bound, and `‖Du‖ ≤ 1/κ`. Stein:
integrate by parts against `⟨c, u⟩`, as `-𝓛_V ⟨c, u⟩ = ⟨c, x - r⟩`. Hessian energy: Bochner for
`⟨c, u⟩` and Minkowski in `L²` for `𝓛_V ⟨c, u⟩ = ⟨c, r⟩ - ⟨c, x⟩`. Moments: Poincaré for
`⟨a, x⟩²` and `xᵀ B x`, with gradients `2 ⟨a, x⟩ a` and `(B + Bᵀ) x`. Trace variance: write
`B = ∑ₖ cₖ cₖᵀ`, so `f = Tr (B H) = ∑ₖ ⟨cₖ, ∇⟨cₖ, u⟩⟩` and `‖∇f‖ ≤ ∑ₖ ‖cₖ‖ ‖D²⟨cₖ, u⟩‖_F`.
The Stein identities for the tests `⟨cₖ, x⟩ (f - E f)` sum to
`Var f = Cov (XᵀBX, f) - E ⟨BX, H ∇f⟩ - E ⟨BX, r⟩ (f - E f)`. Cauchy–Schwarz with
`Var (XᵀBX) ≤ 4κ⁻¹ ‖B‖_F²`, the Hessian energy, `E ‖BX‖² = ‖B‖_F²`, and
`E ‖BX‖⁴ ≤ (1 + 4/κ) ‖B‖_F⁴` (expand `‖BX‖⁴` in the rows `bᵢ` of `B` and use Cauchy–Schwarz with
`E ⟨bᵢ, X⟩⁴ ≤ (1 + 4/κ) ‖bᵢ‖⁴`) gives, for `η ≤ 1` and
`κ ≤ 1` (isotropy), `Var f ≤ 16 κ⁻¹ ‖B‖_F² + 4 κ⁻¹ ‖B‖_F Tr B`. Finally `‖B‖_F² ≤ ζ Tr B` and
`‖B‖_F ≤ Tr B`, so `‖B‖_F² ≤ min (ζ, 1) ≤ ζ^{1/2}` and `‖B‖_F Tr B ≤ ζ^{1/2}`.
-/

@[expose] public section

open MeasureTheory Matrix
open scoped RealInnerProductSpace

namespace ProbabilityTheory

namespace LogConcave

variable {ι : Type*} [Fintype ι]

/-- The **residual** `r = x + 𝓛_V u`. -/
noncomputable def residual (V : EuclideanSpace ℝ ι → ℝ)
    (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x + generator (gradient V) u x

/-- An **approximate Stein solution**: `u` has polynomial growth through order three,
`‖Du‖ ≤ κ⁻¹`, and the residual `r = x + 𝓛_V u` has `E ‖r‖⁴ ≤ η⁴`. -/
structure IsSteinSolution (μ : Measure (EuclideanSpace ℝ ι)) (V : EuclideanSpace ℝ ι → ℝ)
    (κ η : ℝ) (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop where
  /-- `u` has polynomial growth through order three. -/
  hasPolyGrowth : HasPolyGrowth 3 u
  /-- `‖Du‖ ≤ κ⁻¹`. -/
  norm_fderiv_le : ∀ x, ‖fderiv ℝ u x‖ ≤ κ⁻¹
  /-- `E ‖r‖⁴ ≤ η⁴`. -/
  integral_norm_residual_pow_le : ∫ x, ‖residual V u x‖ ^ 4 ∂μ ≤ η ^ 4

/-- The residual of `u` of polynomial growth through order two grows at most polynomially. -/
theorem IsConvexPotential.hasPolyGrowth_residual {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}
    (hV : IsConvexPotential V κ Λ) {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hu : HasPolyGrowth 2 u) : HasPolyGrowth 0 (residual V u) :=
  hasPolyGrowth_id.add (hV.hasPolyGrowth_generator (Nat.zero_le 1) hu)

variable [DecidableEq ι]

/-- The Jacobian matrix `Hᵢⱼ = ∂ⱼ uᵢ` of `u` at `x`. -/
noncomputable def jacobian (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ u x (EuclideanSpace.single j 1) i

/-- `‖H c‖² ≤ ‖Du‖² ‖c‖²`. -/
theorem sum_jacobian_mulVec_sq_le (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (c : ι → ℝ) :
    ∑ i, (jacobian u x *ᵥ c) i ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 * ∑ i, c i ^ 2 := by
  set c' : EuclideanSpace ℝ ι := WithLp.toLp 2 c
  have h : ∀ i, (jacobian u x *ᵥ c) i = fderiv ℝ u x c' i := by
    intro i
    conv_rhs => rw [eq_sum_single c']
    simp [c', jacobian, Matrix.mulVec, dotProduct, map_sum, mul_comm]
  have hn : ‖fderiv ℝ u x c'‖ ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 * ‖c'‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ u x).le_opNorm _) 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hn
  simpa [h, c'] using hn

/-- `‖Hᵀ c‖² ≤ ‖Du‖² ‖c‖²`. -/
theorem sum_transpose_jacobian_mulVec_sq_le (u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) (c : ι → ℝ) :
    ∑ i, ((jacobian u x)ᵀ *ᵥ c) i ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 * ∑ i, c i ^ 2 := by
  set A := fderiv ℝ u x
  set c' : EuclideanSpace ℝ ι := WithLp.toLp 2 c
  have h : ∀ j, ((jacobian u x)ᵀ *ᵥ c) j = ContinuousLinearMap.adjoint A c' j := by
    intro j
    have := A.adjoint_inner_right (EuclideanSpace.single j 1) c'
    rw [EuclideanSpace.inner_single_left] at this
    simp only [map_one, one_mul] at this
    rw [this]
    simp [c', A, jacobian, Matrix.mulVec, dotProduct, PiLp.inner_apply, mul_comm]
  have hn : ‖ContinuousLinearMap.adjoint A c'‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖c'‖ ^ 2 := by
    rw [← mul_pow, ← LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A]
    exact pow_le_pow_left₀ (norm_nonneg _) ((ContinuousLinearMap.adjoint A).le_opNorm _) 2
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq] at hn
  simpa [h, c'] using hn

end LogConcave

open LogConcave

variable {ι : Type*} [Fintype ι] {μ : Measure (EuclideanSpace ℝ ι)}
  {V : EuclideanSpace ℝ ι → ℝ} {κ Λ η : ℝ}

namespace IsSmoothLogConcave

/-- **The Stein identity** `E ⟨c, X⟩ φ(X) = E ⟨c, Du ∇φ⟩ + E ⟨c, r⟩ φ` for `u` of polynomial growth
through order two and `φ` through order one. -/
theorem integral_inner_mul (hμ : IsSmoothLogConcave μ V κ Λ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 2 u)
    {φ : EuclideanSpace ℝ ι → ℝ} (hφ : HasPolyGrowth 1 φ) (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪c, x⟫ * φ x ∂μ =
      ∫ x, ⟪c, fderiv ℝ u x (gradient φ x)⟫ ∂μ + ∫ x, ⟪c, residual V u x⟫ * φ x ∂μ := by
  have hw : HasPolyGrowth 2 (fun y => ⟪c, u y⟫) := hu.continuousLinearMap_comp (innerSL ℝ c)
  have hibp := hμ.integral_mul_neg_generator hφ hw
  have hgen := fun x ↦ (inner_generator hu.1 (gradient V) c x).symm
  have hgrad : ∀ x, ⟪gradient φ x, gradient (fun y => ⟪c, u y⟫) x⟫ =
      ⟪c, fderiv ℝ u x (gradient φ x)⟫ := fun x => by
    rw [real_inner_comm, inner_gradient_inner (hu.1.differentiable (by norm_num) x)]
  simp_rw [hgen, hgrad] at hibp
  have hr := hμ.toIsConvexPotential.hasPolyGrowth_residual hu
  have i1 : Integrable (fun x => φ x * -⟪c, generator (gradient V) u x⟫) μ :=
    hμ.integrable_of_hasPolyGrowth ((hφ.mono (Nat.zero_le _)).mul
      (((hμ.toIsConvexPotential.hasPolyGrowth_generator (Nat.zero_le 1) hu).continuousLinearMap_comp
        (innerSL ℝ c)).neg))
  have i2 : Integrable (fun x => ⟪c, residual V u x⟫ * φ x) μ :=
    hμ.integrable_of_hasPolyGrowth ((hr.continuousLinearMap_comp (innerSL ℝ c)).mul
      (hφ.mono (Nat.zero_le _)))
  rw [← hibp, ← integral_add i1 i2]
  congr 1
  funext x
  simp only [LogConcave.residual, inner_add_right]
  ring

/-- **The Stein identity for polynomials**, in coordinates:
`E Xᵢ p(X) = E ∑ⱼ Hᵢⱼ ∂ⱼ p(X) + E rᵢ p(X)`. -/
theorem integral_mul_eval [DecidableEq ι] (hμ : IsSmoothLogConcave μ V κ Λ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 2 u)
    (p : MvPolynomial ι ℝ) (i : ι) :
    ∫ x, x i * MvPolynomial.eval (⇑x) p ∂μ =
      ∫ x, ∑ j, jacobian u x i j * MvPolynomial.eval (⇑x) (MvPolynomial.pderiv j p) ∂μ +
        ∫ x, residual V u x i * MvPolynomial.eval (⇑x) p ∂μ := by
  have h := hμ.integral_inner_mul hu (hasPolyGrowth_eval p 1) (EuclideanSpace.single i 1)
  simp only [EuclideanSpace.inner_single_left, map_one, one_mul] at h
  rw [h]
  congr 2
  funext x
  conv_lhs => rw [eq_sum_single (gradient (fun y : EuclideanSpace ℝ ι ↦
    MvPolynomial.eval (⇑y) p) x)]
  simp [map_sum, jacobian, gradient_eval_apply, mul_comm]

end IsSmoothLogConcave

namespace IsSmoothStronglyLogConcave

/-- **Existence of approximate Stein solutions**: for `E X = 0` and `η > 0` there are `a, h > 0`
with `2Λh ≤ 1` and `n` such that `u = h ∑_{j<n} P_h^j id` for the mollified drift `b_a` is an
approximate Stein solution. -/
theorem exists_isSteinSolution (hμ : IsSmoothStronglyLogConcave μ V κ Λ) (hmean : ∫ x, x ∂μ = 0)
    (hη : 0 < η) :
    ∃ a h : ℝ, ∃ n : ℕ, 0 < a ∧ 0 < h ∧ 2 * Λ * h ≤ 1 ∧
      IsSteinSolution μ V κ η (discountedSum (mollifiedDrift V a) 0 h n id) := by
  have hs := hμ.toIsSmoothLogConcave
  have hκ : 0 < 0 + κ := by simpa using hμ.curv_pos
  obtain ⟨a, h, n, ha, hh, hΛh, he⟩ :=
    hs.exists_integral_norm_equationError_le hasBoundedDerivs_id le_rfl hκ hη
  refine ⟨a, h, n, ha, hh, hΛh, ?_⟩
  have hd := (hμ.toIsConvexPotential.isSmoothDrift_mollifiedDrift ha).hasBoundedDerivs_discountedSum
    le_rfl hκ hh hΛh hasBoundedDerivs_id n
  set u := discountedSum (mollifiedDrift V a) 0 h n (id : EuclideanSpace ℝ ι → _)
  have hpg : HasPolyGrowth 3 u := hd.hasPolyGrowth
  refine ⟨hpg, fun x => by simpa using hd.norm_fderiv_le x, ?_⟩
  have hint : ∫ y, equationError V 0 u id y ∂μ = 0 := by
    rw [hs.integral_equationError 0 (hpg.mono (by norm_num))
      (hs.integrable_of_hasPolyGrowth (hasPolyGrowth_id))]
    simpa using hmean
  rw [hint] at he
  refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) he
  have e : equationError V 0 u id x - 0 = -LogConcave.residual V u x := by
    simp only [equationError, LogConcave.residual, zero_smul, zero_sub, id, sub_zero]
    abel
  rw [e, norm_neg]

/-- `E ⟨a, X⟩⁴ ≤ (1 + 4/κ) ‖a‖⁴` for isotropic `μ`. -/
theorem integral_inner_pow_four_le (hμ : IsSmoothStronglyLogConcave μ V κ Λ) (hiso : IsIsotropic μ)
    (a : EuclideanSpace ℝ ι) : ∫ x, ⟪a, x⟫ ^ 4 ∂μ ≤ (1 + 4 / κ) * ‖a‖ ^ 4 := by
  classical
  have hs := hμ.toIsSmoothLogConcave
  have := hs.isProbabilityMeasure
  have hκ := hμ.curv_pos
  set p : MvPolynomial ι ℝ := (∑ i, MvPolynomial.C (a i) * MvPolynomial.X i) ^ 2
  have hf : (fun x : EuclideanSpace ℝ ι => ⟪a, x⟫ ^ 2) =
      fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (⇑x) p := by
    funext x; simp [p, inner_eq_sum]
  have hpg : HasPolyGrowth 3 (fun x : EuclideanSpace ℝ ι => ⟪a, x⟫ ^ 2) :=
    hf ▸ hasPolyGrowth_eval p 3
  have hgrad : ∀ x, ‖gradient (fun x : EuclideanSpace ℝ ι => ⟪a, x⟫ ^ 2) x‖ ^ 2 =
      4 * ‖a‖ ^ 2 * ⟪a, x⟫ ^ 2 := by
    intro x
    rw [hf, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq a, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gradient_eval_apply]
    simp [p, map_sum, Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X,
      Pi.single_apply, inner_eq_sum]
    ring
  have hE2 : ∫ x, ⟪a, x⟫ ^ 2 ∂μ = ‖a‖ ^ 2 := by
    simpa [sq, real_inner_self_eq_norm_sq] using hiso.integral_inner_mul_inner a a
  have hvar := hμ.variance_le hpg
  simp_rw [hgrad] at hvar
  rw [integral_const_mul, hE2,
    variance_eq_sub (hs.memLp_two_of_hasPolyGrowth (hpg.mono (Nat.zero_le _)))] at hvar
  have e4 : ∫ x, ((fun x : EuclideanSpace ℝ ι => ⟪a, x⟫ ^ 2) ^ 2) x ∂μ = ∫ x, ⟪a, x⟫ ^ 4 ∂μ := by
    congr 1; funext x; simp only [Pi.pow_apply]; ring
  rw [e4, hE2] at hvar
  have e : (1 + 4 / κ) * ‖a‖ ^ 4 = (‖a‖ ^ 2) ^ 2 + κ⁻¹ * (4 * ‖a‖ ^ 2 * ‖a‖ ^ 2) := by
    field_simp
  linarith

/-- `Var (Xᵀ B X) ≤ (4/κ) ‖B‖_F²` for isotropic `μ`. -/
theorem variance_quadForm_le (hμ : IsSmoothStronglyLogConcave μ V κ Λ) (hiso : IsIsotropic μ)
    (B : Matrix ι ι ℝ) :
    variance (fun x ↦ ∑ i, ∑ j, B i j * x i * x j) μ ≤ 4 / κ * ∑ i, ∑ j, B i j ^ 2 := by
  classical
  have hs := hμ.toIsSmoothLogConcave
  have := hs.isProbabilityMeasure
  have hκ := hμ.curv_pos
  set p : MvPolynomial ι ℝ :=
    ∑ i, ∑ j, MvPolynomial.C (B i j) * MvPolynomial.X i * MvPolynomial.X j
  have hf : (fun x : EuclideanSpace ℝ ι => ∑ i, ∑ j, B i j * x i * x j) =
      fun x : EuclideanSpace ℝ ι => MvPolynomial.eval (⇑x) p := by
    funext x; simp [p]
  rw [hf]
  refine (hμ.variance_le (hasPolyGrowth_eval p 3)).trans ?_
  have hn : ∀ x : EuclideanSpace ℝ ι,
      ‖gradient (fun y : EuclideanSpace ℝ ι => MvPolynomial.eval (⇑y) p) x‖ ^ 2 =
        ∑ k, (∑ j, (B k j + B j k) * x j) ^ 2 := by
    intro x
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gradient_eval_apply]
    congr 1
    simp only [map_sum, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, MvPolynomial.derivation_C, add_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_irrel,
      Finset.sum_const_zero, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      add_mul, p]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  simp_rw [hn]
  rw [integral_finsetSum _ fun k _ => hs.integrable_of_hasPolyGrowth
    (hasPolyGrowth_sum_mul_pow _ 2)]
  simp_rw [hiso.integral_sum_mul_sq]
  have h1 : ∀ k j, (B k j + B j k) ^ 2 ≤ 2 * B k j ^ 2 + 2 * B j k ^ 2 := fun k j => by
    nlinarith [sq_nonneg (B k j - B j k)]
  have h2 : ∑ k, ∑ j, (B k j + B j k) ^ 2 ≤ 4 * ∑ i, ∑ j, B i j ^ 2 := by
    calc ∑ k, ∑ j, (B k j + B j k) ^ 2 ≤ ∑ k, ∑ j, (2 * B k j ^ 2 + 2 * B j k ^ 2) :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => h1 k j
      _ = 4 * ∑ i, ∑ j, B i j ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
          rw [Finset.sum_comm (f := fun k j => B j k ^ 2)]
          ring
  rw [div_eq_mul_inv, mul_comm 4 κ⁻¹, mul_assoc]
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hκ.le)

end IsSmoothStronglyLogConcave

namespace LogConcave

/-! ### A Gram factorization of `B` -/

variable {m : ℕ} {B : Matrix ι ι ℝ} {c : Fin m → EuclideanSpace ℝ ι}

omit [Fintype ι] in
/-- A Gram factorization `B = ∑ₖ cₖ cₖᵀ` of `B ≥ 0`. -/
theorem exists_gram [Finite ι] (hB : B.PosSemidef) :
    ∃ m : ℕ, ∃ c : Fin m → EuclideanSpace ℝ ι, ∀ i j, B i j = ∑ k, c k i * c k j := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hB
  refine ⟨m, fun k ↦ WithLp.toLp 2 (v k), fun i j ↦ ?_⟩
  rw [hv]
  simp [Matrix.sum_apply, vecMulVec_apply]

/-- `xᵀ B v = ∑ₖ ⟨cₖ, x⟩ ⟨cₖ, v⟩`. -/
theorem sum_mul_mul_eq (hc : ∀ i j, B i j = ∑ k, c k i * c k j) (x v : EuclideanSpace ℝ ι) :
    ∑ i, ∑ j, B i j * x i * v j = ∑ k, ⟪c k, x⟫ * ⟪c k, v⟫ := by
  calc ∑ i, ∑ j, B i j * x i * v j = ∑ i, ∑ j, ∑ k, c k i * x i * (c k j * v j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hc, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k, ∑ i, ∑ j, c k i * x i * (c k j * v j) := Finset.sum_comm_cycle
    _ = ∑ k, ⟪c k, x⟫ * ⟪c k, v⟫ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_eq_sum, inner_eq_sum, Finset.sum_mul_sum]

/-- `Tr B = ∑ₖ ‖cₖ‖²`. -/
theorem trace_eq (hc : ∀ i j, B i j = ∑ k, c k i * c k j) : B.trace = ∑ k, ‖c k‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.trace, Matrix.diag, hc, sq]
  exact Finset.sum_comm

/-- `‖B‖_F² = ∑ₖ ∑ₗ ⟨cₖ, cₗ⟩²`. -/
theorem sum_sq_eq (hc : ∀ i j, B i j = ∑ k, c k i * c k j) :
    ∑ i, ∑ j, B i j ^ 2 = ∑ k, ∑ l, ⟪c k, c l⟫ ^ 2 := by
  have h : ∀ i j, B i j ^ 2 = ∑ l, B i j * c l i * c l j := fun i j ↦ by
    calc B i j ^ 2 = B i j * ∑ l, c l i * c l j := by rw [sq, ← hc i j]
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  calc ∑ i, ∑ j, B i j ^ 2 = ∑ i, ∑ j, ∑ l, B i j * c l i * c l j := by simp_rw [h]
    _ = ∑ l, ∑ k, ⟪c k, c l⟫ * ⟪c k, c l⟫ := by
        rw [Finset.sum_comm_cycle]; exact Finset.sum_congr rfl fun l _ ↦ sum_mul_mul_eq hc _ _
    _ = _ := by rw [Finset.sum_comm]; simp_rw [sq]

/-- `∑ₖ ⟨cₖ, v⟩² ≤ ζ ‖v‖²` for `B ≤ ζ I`. -/
theorem sum_inner_sq_le [DecidableEq ι] (hc : ∀ i j, B i j = ∑ k, c k i * c k j) {ζ : ℝ}
    (hBζ : (ζ • (1 : Matrix ι ι ℝ) - B).PosSemidef) (v : EuclideanSpace ℝ ι) :
    ∑ k, ⟪c k, v⟫ ^ 2 ≤ ζ * ‖v‖ ^ 2 := by
  have h := hBζ.dotProduct_mulVec_nonneg v.ofLp
  have e : star v.ofLp ⬝ᵥ (ζ • (1 : Matrix ι ι ℝ) - B) *ᵥ v.ofLp =
      ζ * ‖v‖ ^ 2 - ∑ i, ∑ j, B i j * v i * v j := by
    rw [EuclideanSpace.real_norm_sq_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, star_trivial, smul_eq_mul]
    simp only [dotProduct, mulVec, Finset.mul_sum, sq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e, sum_mul_mul_eq hc] at h
  simp_rw [sq]
  linarith

/-- `‖B‖_F² ≤ √ζ` and `‖B‖_F Tr B ≤ √ζ` for `0 ≤ B ≤ ζ I`, `Tr B ≤ 1`. -/
theorem sum_sq_le_sqrt [DecidableEq ι] (hc : ∀ i j, B i j = ∑ k, c k i * c k j) {ζ : ℝ}
    (hBζ : (ζ • (1 : Matrix ι ι ℝ) - B).PosSemidef) (htr : B.trace ≤ 1) (hζ : 0 ≤ ζ) :
    ∑ i, ∑ j, B i j ^ 2 ≤ √ζ ∧ √(∑ i, ∑ j, B i j ^ 2) * B.trace ≤ √ζ := by
  have hb : 0 ≤ B.trace := by rw [trace_eq hc]; positivity
  have hS0 : 0 ≤ ∑ i, ∑ j, B i j ^ 2 := by positivity
  have hSζ : ∑ i, ∑ j, B i j ^ 2 ≤ ζ := by
    have h1 : ∑ i, ∑ j, B i j ^ 2 ≤ ζ * B.trace := by
      rw [sum_sq_eq hc, Finset.sum_comm, trace_eq hc, Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ ↦ sum_inner_sq_le hc hBζ (c l)
    nlinarith
  have hS1 : ∑ i, ∑ j, B i j ^ 2 ≤ 1 := by
    have h1 : ∑ i, ∑ j, B i j ^ 2 ≤ B.trace ^ 2 := by
      rw [sum_sq_eq hc, trace_eq hc, sq, Finset.sum_mul_sum]
      exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ inner_sq_le _ _
    nlinarith
  refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), ?_⟩
  calc √(∑ i, ∑ j, B i j ^ 2) * B.trace ≤ √(∑ i, ∑ j, B i j ^ 2) * 1 := by gcongr
    _ ≤ √ζ := by rw [mul_one]; exact Real.sqrt_le_sqrt hSζ

/-- `Tr (B Du) = ∑ₖ ⟨cₖ, ∇⟨cₖ, u⟩⟩`. -/
theorem trace_mul_jacobian_eq [DecidableEq ι] (hc : ∀ i j, B i j = ∑ k, c k i * c k j)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : Differentiable ℝ u)
    (x : EuclideanSpace ℝ ι) :
    (B * jacobian u x).trace = ∑ k, ⟪c k, gradient (fun y ↦ ⟪c k, u y⟫) x⟫ := by
  set A := fderiv ℝ u x
  have hk : ∀ k, ⟪c k, gradient (fun y ↦ ⟪c k, u y⟫) x⟫ =
      ∑ i, ∑ j, c k i * c k j * A (EuclideanSpace.single i 1) j := by
    intro k
    rw [real_inner_comm, inner_gradient_inner (hu x)]
    have hA : A (c k) = ∑ i, c k i • A (EuclideanSpace.single i 1) := by
      conv_lhs => rw [eq_sum_single (c k)]
      simp [map_sum]
    rw [hA, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_right, inner_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hk]
  simp only [jacobian, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, hc,
    Finset.sum_mul]
  exact Finset.sum_comm_cycle

variable (c) in
/-- The map `x ↦ B x = ∑ₖ ⟨cₖ, x⟩ cₖ` for `B = ∑ₖ cₖ cₖᵀ`. -/
noncomputable def gramVec : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ k, (innerSL ℝ (c k)).smulRight (c k)

/-- `B x = ∑ₖ ⟨cₖ, x⟩ cₖ`. -/
theorem gramVec_apply (x : EuclideanSpace ℝ ι) : gramVec c x = ∑ k, ⟪c k, x⟫ • c k := by
  simp [gramVec]

/-- `⟨B x, v⟩ = ∑ₖ ⟨cₖ, x⟩ ⟨cₖ, v⟩`. -/
theorem inner_gramVec (x v : EuclideanSpace ℝ ι) :
    ⟪gramVec c x, v⟫ = ∑ k, ⟪c k, x⟫ * ⟪c k, v⟫ := by
  simp [gramVec_apply, sum_inner, real_inner_smul_left]

/-- `B` is self-adjoint: `⟨B x, v⟩ = ⟨x, B v⟩`. -/
theorem inner_gramVec_comm (x v : EuclideanSpace ℝ ι) : ⟪gramVec c x, v⟫ = ⟪x, gramVec c v⟫ := by
  rw [inner_gramVec, real_inner_comm, inner_gramVec]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- `‖B x‖² = ∑ᵢ (∑ⱼ Bⱼᵢ xⱼ)²`. -/
theorem norm_gramVec_sq (hc : ∀ i j, B i j = ∑ k, c k i * c k j) (x : EuclideanSpace ℝ ι) :
    ‖gramVec c x‖ ^ 2 = ∑ i, (∑ j, B j i * x j) ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  have h : gramVec c x i = ∑ k, ⟪c k, x⟫ * ⟪c k, EuclideanSpace.single i 1⟫ := by
    rw [← inner_gramVec]; simp [EuclideanSpace.inner_single_right]
  rw [h, ← sum_mul_mul_eq hc]
  simp [PiLp.single_apply]

/-- `E ‖B X‖² = ‖B‖_F²` for isotropic `μ`. -/
theorem integral_norm_gramVec_sq (hμ : IsSmoothLogConcave μ V κ Λ) (hiso : IsIsotropic μ)
    (hc : ∀ i j, B i j = ∑ k, c k i * c k j) :
    ∫ x, ‖gramVec c x‖ ^ 2 ∂μ = ∑ i, ∑ j, B i j ^ 2 := by
  simp_rw [norm_gramVec_sq hc]
  rw [integral_finsetSum _ fun i _ ↦ hμ.integrable_of_hasPolyGrowth
    (hasPolyGrowth_sum_mul_pow _ 2)]
  simp_rw [hiso.integral_sum_mul_sq]
  exact Finset.sum_comm

/-- `E ‖B X‖⁴ ≤ K ‖B‖_F⁴` if `E ⟨a, X⟩⁴ ≤ K ‖a‖⁴` for every `a`. -/
theorem integral_norm_gramVec_pow_four_le (hμ : IsSmoothLogConcave μ V κ Λ)
    (hc : ∀ i j, B i j = ∑ k, c k i * c k j) {K : ℝ} (hK : 0 ≤ K)
    (h4 : ∀ a, ∫ x, ⟪a, x⟫ ^ 4 ∂μ ≤ K * ‖a‖ ^ 4) :
    ∫ x, ‖gramVec c x‖ ^ 4 ∂μ ≤ K * (∑ i, ∑ j, B i j ^ 2) ^ 2 := by
  have hpg : ∀ i n, HasPolyGrowth 0 (fun x : EuclideanSpace ℝ ι ↦ (∑ j, B j i * x j) ^ n) :=
    fun i n ↦ hasPolyGrowth_sum_mul_pow _ n
  have e : ∀ x, ‖gramVec c x‖ ^ 4 =
      ∑ i, ∑ l, (∑ j, B j i * x j) ^ 2 * (∑ j, B j l * x j) ^ 2 := by
    intro x
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, norm_gramVec_sq hc, sq, Finset.sum_mul_sum]
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun l _ ↦
    hμ.integrable_of_hasPolyGrowth ((hpg i 2).mul (hpg l 2))]
  simp_rw [integral_finsetSum _ fun l _ ↦ hμ.integrable_of_hasPolyGrowth
    ((hpg _ 2).mul (hpg l 2))]
  have h4' : ∀ i, √(∫ x, ((∑ j, B j i * x j) ^ 2) ^ 2 ∂μ) ≤ √K * ∑ j, B j i ^ 2 := by
    intro i
    have h := h4 (WithLp.toLp 2 (fun j ↦ B j i))
    simp only [inner_eq_sum] at h
    rw [show ‖(WithLp.toLp 2 (fun j ↦ B j i) : EuclideanSpace ℝ ι)‖ ^ 4 =
      (∑ j, B j i ^ 2) ^ 2 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
        EuclideanSpace.real_norm_sq_eq]] at h
    calc √(∫ x, ((∑ j, B j i * x j) ^ 2) ^ 2 ∂μ) ≤ √(K * (∑ j, B j i ^ 2) ^ 2) := by
          apply Real.sqrt_le_sqrt
          simpa [← pow_mul, mul_comm] using h
      _ = _ := by rw [Real.sqrt_mul hK, Real.sqrt_sq (by positivity)]
  calc ∑ i, ∑ l, ∫ x, (∑ j, B j i * x j) ^ 2 * (∑ j, B j l * x j) ^ 2 ∂μ
      ≤ ∑ i, ∑ l, (√K * ∑ j, B j i ^ 2) * (√K * ∑ j, B j l ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
        refine (integral_mul_le_sqrt (hμ.memLp_two_of_hasPolyGrowth (hpg i 2))
          (hμ.memLp_two_of_hasPolyGrowth (hpg l 2))).trans ?_
        exact mul_le_mul (h4' i) (h4' l) (Real.sqrt_nonneg _) (by positivity)
    _ = K * (∑ i, ∑ j, B i j ^ 2) ^ 2 := by
        rw [← Finset.sum_mul_sum, ← Finset.mul_sum, Finset.sum_comm (f := fun i j ↦ B j i ^ 2)]
        rw [show √K * (∑ i, ∑ j, B i j ^ 2) * (√K * ∑ i, ∑ j, B i j ^ 2) =
          (√K * √K) * (∑ i, ∑ j, B i j ^ 2) ^ 2 by ring, Real.mul_self_sqrt hK]


/-- `E ⟪B X, w⟫² ≤ √K ‖B‖_F² ε²` if `E ⟨a, X⟩⁴ ≤ K ‖a‖⁴` for every `a` and `E ‖w‖⁴ ≤ ε⁴`. -/
theorem integral_inner_gramVec_sq_le (hμ : IsSmoothLogConcave μ V κ Λ)
    (hc : ∀ i j, B i j = ∑ k, c k i * c k j) {K : ℝ} (hK : 0 ≤ K)
    (h4 : ∀ a, ∫ x, ⟪a, x⟫ ^ 4 ∂μ ≤ K * ‖a‖ ^ 4) {w : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hw : HasPolyGrowth 0 w) {ε : ℝ} (hε : ∫ x, ‖w x‖ ^ 4 ∂μ ≤ ε ^ 4) :
    ∫ x, ⟪gramVec c x, w x⟫ ^ 2 ∂μ ≤ √K * (∑ i, ∑ j, B i j ^ 2) * ε ^ 2 := by
  have hy : HasPolyGrowth 0 (gramVec c) := (gramVec c).hasPolyGrowth
  have hS0 : 0 ≤ ∑ i, ∑ j, B i j ^ 2 := by positivity
  calc ∫ x, ⟪gramVec c x, w x⟫ ^ 2 ∂μ
      ≤ ∫ x, ‖gramVec c x‖ ^ 2 * ‖w x‖ ^ 2 ∂μ :=
        integral_mono (hμ.integrable_of_hasPolyGrowth ((hy.inner hw).pow 2))
          (hμ.integrable_of_hasPolyGrowth ((hy.norm_pow 2).mul (hw.norm_pow 2)))
          fun x ↦ inner_sq_le _ _
    _ ≤ √(∫ x, (‖gramVec c x‖ ^ 2) ^ 2 ∂μ) * √(∫ x, (‖w x‖ ^ 2) ^ 2 ∂μ) :=
        integral_mul_le_sqrt (hμ.memLp_two_of_hasPolyGrowth (hy.norm_pow 2))
          (hμ.memLp_two_of_hasPolyGrowth (hw.norm_pow 2))
    _ ≤ (√K * ∑ i, ∑ j, B i j ^ 2) * ε ^ 2 := by
        gcongr
        · calc √(∫ x, (‖gramVec c x‖ ^ 2) ^ 2 ∂μ) ≤ √(K * (∑ i, ∑ j, B i j ^ 2) ^ 2) := by
                apply Real.sqrt_le_sqrt
                simpa [← pow_mul] using integral_norm_gramVec_pow_four_le hμ hc hK h4
            _ = _ := by rw [Real.sqrt_mul hK, Real.sqrt_sq hS0]
        · calc √(∫ x, (‖w x‖ ^ 2) ^ 2 ∂μ) ≤ √((ε ^ 2) ^ 2) := by
                apply Real.sqrt_le_sqrt
                simpa [← pow_mul] using hε
            _ = ε ^ 2 := Real.sqrt_sq (sq_nonneg _)

/-- `-E ⟪B X, Du ∇f⟫ ≤ C (1 + η) ‖B‖_F Tr B` for `f = ∑ₖ ⟪cₖ, ∇⟪cₖ, u⟫⟫ = Tr (B Du)`, isotropic
`μ`, `‖Du‖ ≤ C`, and `E ‖D²⟨a, u⟩‖_F² ≤ (1 + η)² ‖a‖²` for every `a`. -/
theorem neg_integral_inner_gramVec_le [DecidableEq ι] (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hc : ∀ i j, B i j = ∑ k, c k i * c k j)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 3 u) {C : ℝ}
    (hnorm : ∀ x, ‖fderiv ℝ u x‖ ≤ C) (hη : 0 ≤ η)
    (hhess : ∀ a, ∫ x, hessNormSq (fun y ↦ ⟪a, u y⟫) x ∂μ ≤ (1 + η) ^ 2 * ‖a‖ ^ 2) :
    -∫ x, ⟪gramVec c x, fderiv ℝ u x
        (gradient (fun y ↦ ∑ k, ⟪c k, gradient (fun z ↦ ⟪c k, u z⟫) y⟫) x)⟫ ∂μ ≤
      C * ((1 + η) * √(∑ i, ∑ j, B i j ^ 2) * B.trace) := by
  classical
  have hC : 0 ≤ C := (norm_nonneg _).trans (hnorm 0)
  set w : Fin m → EuclideanSpace ℝ ι → ℝ := fun k z ↦ ⟪c k, u z⟫
  set h : Fin m → EuclideanSpace ℝ ι → ℝ := fun k y ↦ ⟪c k, gradient (w k) y⟫
  have hw : ∀ k, HasPolyGrowth 3 (w k) := fun k ↦
    hu.continuousLinearMap_comp (innerSL ℝ (c k))
  have hh : ∀ k, HasPolyGrowth 2 (h k) := fun k ↦
    (hasPolyGrowth_const (c k)).inner ((hw k).gradient)
  have hgrad : ∀ x, gradient (fun y ↦ ∑ k, h k y) x = ∑ k, gradient (h k) x := fun x ↦
    gradient_fun_sum fun k _ ↦ (hh k).1.differentiable (by norm_num) x
  have hy : HasPolyGrowth 0 (gramVec c) := (gramVec c).hasPolyGrowth
  have hG : ∀ k, HasPolyGrowth 0 (gradient (h k)) := fun k ↦
    ((hh k).gradient (k := 1)).mono (Nat.zero_le _)
  have hDu : HasPolyGrowth 0 (fderiv ℝ u) :=
    (hu.fderiv (k := 2)).mono (Nat.zero_le _)
  have hpt : ∀ x, -⟪gramVec c x, fderiv ℝ u x (gradient (fun y ↦ ∑ k, h k y) x)⟫ ≤
      C * ∑ k, ‖gramVec c x‖ * ‖gradient (h k) x‖ := by
    intro x
    rw [hgrad, ← Finset.mul_sum, ← mul_assoc, mul_comm C, mul_assoc]
    calc -⟪gramVec c x, fderiv ℝ u x (∑ k, gradient (h k) x)⟫
        ≤ ‖gramVec c x‖ * ‖fderiv ℝ u x (∑ k, gradient (h k) x)‖ :=
          (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖gramVec c x‖ * (C * ∑ k, ‖gradient (h k) x‖) := by
          gcongr
          exact ((fderiv ℝ u x).le_opNorm _).trans (mul_le_mul (hnorm x)
            (norm_sum_le _ _) (norm_nonneg _) hC)
  have hint : Integrable (fun x ↦ ⟪gramVec c x, fderiv ℝ u x
      (gradient (fun y ↦ ∑ k, h k y) x)⟫) μ := hμ.integrable_of_hasPolyGrowth (hy.inner
        (HasPolyGrowth.bilinear (ContinuousLinearMap.apply ℝ _)
          (((HasPolyGrowth.sum Finset.univ fun k _ ↦ hh k).gradient (k := 1)).mono
            (Nat.zero_le _)) hDu))
  have hint2 : ∀ k ∈ Finset.univ, Integrable (fun x ↦ ‖gramVec c x‖ * ‖gradient (h k) x‖) μ :=
    fun k _ ↦ hμ.integrable_of_hasPolyGrowth (HasPolyGrowth.mul
      (by simpa using hy.norm_pow 1) (by simpa using (hG k).norm_pow 1))
  have hk : ∀ k, ∫ x, ‖gramVec c x‖ * ‖gradient (h k) x‖ ∂μ ≤
      √(∑ i, ∑ j, B i j ^ 2) * ((1 + η) * ‖c k‖ ^ 2) := by
    intro k
    refine (integral_mul_le_sqrt (hμ.memLp_two_of_hasPolyGrowth (by simpa using hy.norm_pow 1))
      (hμ.memLp_two_of_hasPolyGrowth (by simpa using (hG k).norm_pow 1))).trans ?_
    rw [integral_norm_gramVec_sq hμ hiso hc]
    gcongr
    calc √(∫ x, ‖gradient (h k) x‖ ^ 2 ∂μ) ≤ √(∫ x, ‖c k‖ ^ 2 * hessNormSq (w k) x ∂μ) := by
          refine Real.sqrt_le_sqrt (integral_mono (hμ.integrable_of_hasPolyGrowth
            ((hG k).norm_pow 2)) ((hμ.integrable_of_hasPolyGrowth
              ((hw k).hessNormSq)).const_mul _) fun x ↦ ?_)
          have h1 := norm_gradient_inner_gradient_le (hw k) (c k) x
          calc ‖gradient (h k) x‖ ^ 2 ≤ (‖c k‖ * √(hessNormSq (w k) x)) ^ 2 := by gcongr
            _ = _ := by rw [mul_pow, Real.sq_sqrt (hessNormSq_nonneg _ _)]
      _ ≤ √(‖c k‖ ^ 2 * ((1 + η) ^ 2 * ‖c k‖ ^ 2)) := by
          rw [integral_const_mul]
          gcongr
          exact hhess (c k)
      _ = (1 + η) * ‖c k‖ ^ 2 := by
          rw [show ‖c k‖ ^ 2 * ((1 + η) ^ 2 * ‖c k‖ ^ 2) = ((1 + η) * ‖c k‖ ^ 2) ^ 2 by ring,
            Real.sqrt_sq (by positivity)]
  calc -∫ x, ⟪gramVec c x, fderiv ℝ u x (gradient (fun y ↦ ∑ k, h k y) x)⟫ ∂μ
      = ∫ x, -⟪gramVec c x, fderiv ℝ u x (gradient (fun y ↦ ∑ k, h k y) x)⟫ ∂μ :=
        (integral_neg _).symm
    _ ≤ ∫ x, C * ∑ k, ‖gramVec c x‖ * ‖gradient (h k) x‖ ∂μ :=
        integral_mono hint.neg ((integrable_finsetSum _ hint2).const_mul _) hpt
    _ = C * ∑ k, ∫ x, ‖gramVec c x‖ * ‖gradient (h k) x‖ ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ hint2]
    _ ≤ C * ∑ k, √(∑ i, ∑ j, B i j ^ 2) * ((1 + η) * ‖c k‖ ^ 2) := by
        gcongr with k; exact hk k
    _ = _ := by rw [trace_eq hc, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-! ### The gradient of `Tr (B H)` and the summed Stein identity -/

/-- The Stein identity for the test `⟪a, x⟫ g(x)`. -/
private theorem integral_stein_prod (hμ : IsSmoothLogConcave μ V κ Λ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 3 u)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : HasPolyGrowth 2 g) (a : EuclideanSpace ℝ ι) :
    ∫ x, ⟪a, x⟫ * (⟪a, x⟫ * g x) ∂μ =
      ∫ x, (⟪a, x⟫ * ⟪a, fderiv ℝ u x (gradient g x)⟫ + g x * ⟪a, fderiv ℝ u x a⟫) ∂μ +
        ∫ x, ⟪a, residual V u x⟫ * (⟪a, x⟫ * g x) ∂μ := by
  have hlin : HasPolyGrowth 3 (fun x : EuclideanSpace ℝ ι => ⟪a, x⟫) :=
    hasPolyGrowth_inner_const a
  have hφ : HasPolyGrowth 1 (fun x => ⟪a, x⟫ * g x) :=
    (hlin.mono (by norm_num)).mul (hg.mono (by norm_num))
  rw [hμ.integral_inner_mul (hu.mono (by norm_num)) hφ a]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [gradient_mul' (hlin.1.differentiable (by norm_num) x) (hg.1.differentiable (by norm_num) x),
    gradient_inner_const, map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right,
    real_inner_smul_right]

/-- **The summed Stein identity**
`E (Xᵀ B X) g = E ⟪B X, Du ∇g⟫ + E g ∑ₖ ⟪cₖ, Du cₖ⟫ + E ⟪B X, r⟫ g`. -/
private theorem integral_stein_sum (hμ : IsSmoothLogConcave μ V κ Λ)
    {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : HasPolyGrowth 3 u)
    {g : EuclideanSpace ℝ ι → ℝ} (hg : HasPolyGrowth 2 g)
    (hc : ∀ i j, B i j = ∑ k, c k i * c k j) :
    ∫ x : EuclideanSpace ℝ ι, (∑ i, ∑ j, B i j * x i * x j) * g x ∂μ =
      ∫ x, (⟪gramVec c x, fderiv ℝ u x (gradient g x)⟫ +
        g x * ∑ k, ⟪c k, fderiv ℝ u x (c k)⟫) ∂μ +
        ∫ x, ⟪gramVec c x, residual V u x⟫ * g x ∂μ := by
  have hlin : ∀ k, HasPolyGrowth 0 (fun x : EuclideanSpace ℝ ι => ⟪c k, x⟫) := fun k =>
    hasPolyGrowth_inner_const (c k)
  have hg0 := hg.mono (Nat.zero_le _)
  have hDu : HasPolyGrowth 0 (fderiv ℝ u) := (hu.fderiv (k := 2)).mono (Nat.zero_le _)
  have hr := hμ.toIsConvexPotential.hasPolyGrowth_residual (hu.mono (by norm_num))
  have hDa : ∀ {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}, HasPolyGrowth 0 v →
      HasPolyGrowth 0 (fun x => fderiv ℝ u x (v x)) := fun hv =>
    HasPolyGrowth.bilinear (ContinuousLinearMap.apply ℝ _) hv hDu
  have i1 : ∀ k ∈ Finset.univ, Integrable (fun x => ⟪c k, x⟫ * (⟪c k, x⟫ * g x)) μ :=
    fun k _ => hμ.integrable_of_hasPolyGrowth ((hlin k).mul ((hlin k).mul hg0))
  have i2 : ∀ k ∈ Finset.univ, Integrable (fun x => ⟪c k, x⟫ *
      ⟪c k, fderiv ℝ u x (gradient g x)⟫ + g x * ⟪c k, fderiv ℝ u x (c k)⟫) μ :=
    fun k _ => hμ.integrable_of_hasPolyGrowth (((hlin k).mul
      ((hasPolyGrowth_const (c k)).inner (hDa ((hg.gradient (k := 1)).mono (Nat.zero_le _))))).add
      (hg0.mul ((hasPolyGrowth_const (c k)).inner (hDa (hasPolyGrowth_const (c k))))))
  have i3 : ∀ k ∈ Finset.univ, Integrable (fun x => ⟪c k, residual V u x⟫ *
      (⟪c k, x⟫ * g x)) μ := fun k _ => hμ.integrable_of_hasPolyGrowth
    (((hasPolyGrowth_const (c k)).inner hr).mul ((hlin k).mul hg0))
  have h := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => integral_stein_prod hμ hu hg (c k)
  rw [← integral_finsetSum _ i1, Finset.sum_add_distrib, ← integral_finsetSum _ i2,
    ← integral_finsetSum _ i3] at h
  convert h using 3
  · rw [sum_mul_mul_eq hc, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  · funext x
    rw [inner_gramVec, Finset.mul_sum, ← Finset.sum_add_distrib]
  · funext x
    rw [inner_gramVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]; ring

end LogConcave

namespace LogConcave.IsSteinSolution

variable {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- `E ‖r‖² ≤ η²`. -/
private theorem integral_norm_residual_sq_le (hμ : IsSmoothLogConcave μ V κ Λ)
    (hu : IsSteinSolution μ V κ η u) : ∫ x, ‖residual V u x‖ ^ 2 ∂μ ≤ η ^ 2 := by
  have := hμ.isProbabilityMeasure
  have hr := hμ.toIsConvexPotential.hasPolyGrowth_residual (hu.hasPolyGrowth.mono (by norm_num))
  refine (integral_le_sqrt (hμ.memLp_two_of_hasPolyGrowth (hr.norm_pow 2))).trans ?_
  have h4 : ∫ x, (‖residual V u x‖ ^ 2) ^ 2 ∂μ ≤ (η ^ 2) ^ 2 := by
    simpa [← pow_mul] using hu.integral_norm_residual_pow_le
  simpa [Real.sqrt_sq (sq_nonneg η)] using Real.sqrt_le_sqrt h4

/-- `E ⟨r, c⟩² ≤ η² ‖c‖²`. -/
theorem integral_inner_residual_sq_le (hμ : IsSmoothLogConcave μ V κ Λ)
    (hu : IsSteinSolution μ V κ η u) (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪residual V u x, c⟫ ^ 2 ∂μ ≤ η ^ 2 * ‖c‖ ^ 2 := by
  have hr := hμ.toIsConvexPotential.hasPolyGrowth_residual (hu.hasPolyGrowth.mono (by norm_num))
  calc ∫ x, ⟪residual V u x, c⟫ ^ 2 ∂μ ≤ ∫ x, ‖residual V u x‖ ^ 2 * ‖c‖ ^ 2 ∂μ :=
        integral_mono (hμ.integrable_of_hasPolyGrowth ((hr.inner (hasPolyGrowth_const c)).pow 2))
          ((hμ.integrable_of_hasPolyGrowth (hr.norm_pow 2)).mul_const _)
          fun x => inner_sq_le _ _
    _ = (∫ x, ‖residual V u x‖ ^ 2 ∂μ) * ‖c‖ ^ 2 := integral_mul_const _ _
    _ ≤ η ^ 2 * ‖c‖ ^ 2 := by gcongr; exact integral_norm_residual_sq_le hμ hu

/-- **The Hessian energy** `E ‖D²⟨c, u⟩‖_F² ≤ (1 + η)² ‖c‖²` for isotropic `μ`. -/
theorem integral_hessNormSq_le [DecidableEq ι] (hμ : IsSmoothLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hu : IsSteinSolution μ V κ η u) (hη : 0 ≤ η) (c : EuclideanSpace ℝ ι) :
    ∫ x, hessNormSq (fun y ↦ ⟪c, u y⟫) x ∂μ ≤ (1 + η) ^ 2 * ‖c‖ ^ 2 := by
  have hw : HasPolyGrowth 3 (fun y => ⟪c, u y⟫) :=
    hu.hasPolyGrowth.continuousLinearMap_comp (innerSL ℝ c)
  refine (hμ.integral_hessNormSq_le hw).trans ?_
  have hu2 := hu.hasPolyGrowth.mono (show 2 ≤ 3 by norm_num)
  have hr := hμ.toIsConvexPotential.hasPolyGrowth_residual hu2
  have hgen : ∀ x, generator (gradient V) (fun y => ⟪c, u y⟫) x =
      ⟪residual V u x, c⟫ - ⟪c, x⟫ := fun x => by
    rw [(inner_generator hu2.1 _ c x).symm, LogConcave.residual, inner_add_left,
      real_inner_comm x c, real_inner_comm (generator (gradient V) u x) c]
    ring
  simp_rw [hgen]
  have hX : ∫ x, ⟪c, x⟫ ^ 2 ∂μ ≤ ‖c‖ ^ 2 := by
    simpa [sq, real_inner_self_eq_norm_sq] using (hiso.integral_inner_mul_inner c c).le
  have h := integral_sub_sq_le (hμ.memLp_two_of_hasPolyGrowth (hr.inner (hasPolyGrowth_const c)))
    (hμ.memLp_two_of_hasPolyGrowth ((innerSL ℝ c).hasPolyGrowth))
    (mul_nonneg hη (norm_nonneg c)) (norm_nonneg c)
    (by rw [mul_pow]; exact integral_inner_residual_sq_le hμ hu c) (by simpa using hX)
  refine h.trans_eq ?_
  ring


/-- `E ⟪B X, r⟫² ≤ 4 ‖B‖_F² / κ` for `η ≤ 1`, `κ ≤ 1`. -/
private theorem integral_inner_gramVec_residual_sq_le (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hu : IsSteinSolution μ V κ η u) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hκ1 : κ ≤ 1) {m : ℕ} {B : Matrix ι ι ℝ} {c : Fin m → EuclideanSpace ℝ ι}
    (hc : ∀ i j, B i j = ∑ k, c k i * c k j) :
    ∫ x, ⟪gramVec c x, residual V u x⟫ ^ 2 ∂μ ≤ 4 * (∑ i, ∑ j, B i j ^ 2) / κ := by
  have hκ := hμ.curv_pos
  have hS0 : 0 ≤ ∑ i, ∑ j, B i j ^ 2 := by positivity
  have hsq : √(1 + 4 / κ) ≤ 4 / κ := by
    have ht : 1 ≤ κ⁻¹ := (one_le_inv₀ hκ).2 hκ1
    refine (Real.sqrt_le_sqrt (show 1 + 4 / κ ≤ (4 / κ) ^ 2 by
      rw [div_eq_mul_inv]; nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  calc ∫ x, ⟪gramVec c x, residual V u x⟫ ^ 2 ∂μ
      ≤ √(1 + 4 / κ) * (∑ i, ∑ j, B i j ^ 2) * η ^ 2 :=
        integral_inner_gramVec_sq_le hμ.toIsSmoothLogConcave hc (by positivity)
          (hμ.integral_inner_pow_four_le hiso)
          (hμ.toIsConvexPotential.hasPolyGrowth_residual (hu.hasPolyGrowth.mono (by norm_num)))
          hu.integral_norm_residual_pow_le
    _ ≤ (4 / κ * ∑ i, ∑ j, B i j ^ 2) * 1 := by
        gcongr
        nlinarith
    _ = _ := by ring

/-- `E (Xᵀ B X) g ≤ (4 ‖B‖_F² / κ)^{1/2} (E g²)^{1/2}` for centered `g`. -/
private theorem integral_quadForm_mul_le (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) {m : ℕ} {B : Matrix ι ι ℝ} {c : Fin m → EuclideanSpace ℝ ι}
    (hc : ∀ i j, B i j = ∑ k, c k i * c k j) {g : EuclideanSpace ℝ ι → ℝ} (hg : HasPolyGrowth 0 g)
    (hgi : ∫ x, g x ∂μ = 0) :
    ∫ x : EuclideanSpace ℝ ι, (∑ i, ∑ j, B i j * x i * x j) * g x ∂μ ≤
      √(4 * (∑ i, ∑ j, B i j ^ 2) / κ) * √(∫ x, g x ^ 2 ∂μ) := by
  have hs := hμ.toIsSmoothLogConcave
  have := hs.isProbabilityMeasure
  have hQ : HasPolyGrowth 0 (fun x : EuclideanSpace ℝ ι => ∑ i, ∑ j, B i j * x i * x j) := by
    rw [show (fun x : EuclideanSpace ℝ ι => ∑ i, ∑ j, B i j * x i * x j) =
      fun x => ∑ k, ⟪c k, x⟫ * ⟪c k, x⟫ from funext fun x => sum_mul_mul_eq hc x x]
    exact HasPolyGrowth.sum _ fun k _ =>
      (hasPolyGrowth_inner_const (c k)).mul (hasPolyGrowth_inner_const (c k))
  set EQ := ∫ y : EuclideanSpace ℝ ι, ∑ i, ∑ j, B i j * y i * y j ∂μ
  have e : ∫ x : EuclideanSpace ℝ ι, (∑ i, ∑ j, B i j * x i * x j) * g x ∂μ =
      ∫ x : EuclideanSpace ℝ ι, (∑ i, ∑ j, B i j * x i * x j - EQ) * g x ∂μ := by
    rw [show (fun x : EuclideanSpace ℝ ι => (∑ i, ∑ j, B i j * x i * x j - EQ) * g x) =
      fun x => (∑ i, ∑ j, B i j * x i * x j) * g x - EQ * g x from funext fun x => by ring,
      integral_sub (hs.integrable_of_hasPolyGrowth (hQ.mul hg))
        ((hs.integrable_of_hasPolyGrowth hg).const_mul _), integral_const_mul, hgi, mul_zero,
      sub_zero]
  rw [e]
  refine (integral_mul_le_sqrt (hs.memLp_two_of_hasPolyGrowth (hQ.sub (hasPolyGrowth_const _)))
    (hs.memLp_two_of_hasPolyGrowth hg)).trans ?_
  gcongr
  rw [← variance_eq_integral (hQ.continuous).aemeasurable]
  exact (IsSmoothStronglyLogConcave.variance_quadForm_le hμ hiso B).trans_eq (by ring)

/-- `Var Tr (B H) ≤ 16 ‖B‖_F² / κ + 4 κ⁻¹ ‖B‖_F Tr B` for `B = ∑ₖ cₖ cₖᵀ`. -/
private theorem variance_trace_le_aux [DecidableEq ι] (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hu : IsSteinSolution μ V κ η u) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hκ1 : κ ≤ 1) {m : ℕ} {B : Matrix ι ι ℝ} {c : Fin m → EuclideanSpace ℝ ι}
    (hc : ∀ i j, B i j = ∑ k, c k i * c k j) :
    variance (fun x ↦ (B * jacobian u x).trace) μ ≤
      16 * (∑ i, ∑ j, B i j ^ 2) / κ + 4 * κ⁻¹ * (√(∑ i, ∑ j, B i j ^ 2) * B.trace) := by
  have hs := hμ.toIsSmoothLogConcave
  have := hs.isProbabilityMeasure
  have hκ := hμ.curv_pos
  have hud : Differentiable ℝ u := hu.hasPolyGrowth.1.differentiable (by norm_num)
  obtain ⟨F, hF⟩ : ∃ F : EuclideanSpace ℝ ι → ℝ,
      F = fun y => ∑ k, ⟪c k, gradient (fun z => ⟪c k, u z⟫) y⟫ := ⟨_, rfl⟩
  have hT2 := neg_integral_inner_gramVec_le hs hiso hc hu.hasPolyGrowth hu.norm_fderiv_le hη₀
    (integral_hessNormSq_le hs hiso hu hη₀)
  rw [← hF] at hT2
  rw [show (fun x ↦ (B * jacobian u x).trace) = F from hF ▸ funext (trace_mul_jacobian_eq hc hud)]
  have hFpg : HasPolyGrowth 2 F := hF ▸ HasPolyGrowth.sum _ fun k _ =>
    (hasPolyGrowth_const (c k)).inner
      ((hu.hasPolyGrowth.continuousLinearMap_comp (innerSL ℝ (c k))).gradient)
  obtain ⟨g, hgd⟩ : ∃ g : EuclideanSpace ℝ ι → ℝ, g = fun x => F x - ∫ y, F y ∂μ := ⟨_, rfl⟩
  have hg : HasPolyGrowth 2 g := hgd ▸ hFpg.sub (hasPolyGrowth_const _)
  have hg0 := hg.mono (Nat.zero_le 2)
  have hgint := hs.integrable_of_hasPolyGrowth hg0
  have hvar : variance F μ = ∫ x, g x ^ 2 ∂μ := by
    rw [variance_eq_integral (hFpg.continuous).aemeasurable, hgd]
  have hgi : ∫ x, g x ∂μ = 0 := by
    rw [hgd, integral_sub (hs.integrable_of_hasPolyGrowth (hFpg.mono (Nat.zero_le 2)))
      (integrable_const _)]
    simp
  have hgF : ∫ x, g x * F x ∂μ = ∫ x, g x ^ 2 ∂μ := by
    have e : ∀ x, g x * F x = g x ^ 2 + (∫ y, F y ∂μ) * g x := fun x => by rw [hgd]; ring
    simp_rw [e]
    rw [integral_add (hs.integrable_of_hasPolyGrowth (hg0.pow 2)) (hgint.const_mul _),
      integral_const_mul, hgi, mul_zero, add_zero]
  have hst := integral_stein_sum hs hu.hasPolyGrowth hg hc
  have htr : ∀ x, ∑ k, ⟪c k, fderiv ℝ u x (c k)⟫ = F x := fun x => by
    rw [hF]
    exact Finset.sum_congr rfl fun k _ => by rw [eq_comm, real_inner_comm,
      inner_gradient_inner (hud x)]
  have hgrad : ∀ x, gradient g x = gradient F x := fun x => by
    rw [hgd]; exact gradient_sub_const F _ x
  simp only [hgrad, htr] at hst
  have hy : HasPolyGrowth 0 (gramVec c) := (gramVec c).hasPolyGrowth
  have hDu : HasPolyGrowth 0 (fderiv ℝ u) :=
    (hu.hasPolyGrowth.fderiv (k := 2)).mono (Nat.zero_le _)
  have i1 : Integrable (fun x => ⟪gramVec c x, fderiv ℝ u x (gradient F x)⟫) μ :=
    hs.integrable_of_hasPolyGrowth (hy.inner (HasPolyGrowth.bilinear (ContinuousLinearMap.apply ℝ _)
      ((hFpg.gradient (k := 1)).mono (Nat.zero_le _)) hDu))
  have i2 : Integrable (fun x => g x * F x) μ :=
    hs.integrable_of_hasPolyGrowth (hg0.mul (hFpg.mono (Nat.zero_le 2)))
  rw [integral_add i1 i2, hgF] at hst
  have hT1 := integral_quadForm_mul_le hμ hiso hc hg0 hgi
  have hr := hμ.toIsConvexPotential.hasPolyGrowth_residual (hu.hasPolyGrowth.mono (by norm_num))
  have hT3 : -∫ x, ⟪gramVec c x, residual V u x⟫ * g x ∂μ ≤
      √(4 * (∑ i, ∑ j, B i j ^ 2) / κ) * √(∫ x, g x ^ 2 ∂μ) := by
    rw [← integral_neg]
    refine le_trans (le_of_eq (by simp only [neg_mul])) ((integral_mul_le_sqrt
      (hs.memLp_two_of_hasPolyGrowth ((hy.inner hr).neg))
      (hs.memLp_two_of_hasPolyGrowth hg0)).trans ?_)
    gcongr
    simpa using integral_inner_gramVec_residual_sq_le hμ hiso hu hη₀ hη₁ hκ1 hc
  have hb : 0 ≤ B.trace := by rw [trace_eq hc]; positivity
  have hY2 := Real.sq_sqrt (integral_nonneg fun x => sq_nonneg (g x) : 0 ≤ ∫ x, g x ^ 2 ∂μ)
  have hA2 := Real.sq_sqrt (by positivity : 0 ≤ 4 * (∑ i, ∑ j, B i j ^ 2) / κ)
  have hD : κ⁻¹ * ((1 + η) * √(∑ i, ∑ j, B i j ^ 2) * B.trace) ≤
      2 * κ⁻¹ * (√(∑ i, ∑ j, B i j ^ 2) * B.trace) := by
    have := mul_nonneg (inv_nonneg.2 hκ.le) (mul_nonneg (Real.sqrt_nonneg
      (∑ i, ∑ j, B i j ^ 2)) hb)
    nlinarith
  have key : ∫ x, g x ^ 2 ∂μ ≤ 2 * (√(4 * (∑ i, ∑ j, B i j ^ 2) / κ) * √(∫ x, g x ^ 2 ∂μ)) +
      κ⁻¹ * ((1 + η) * √(∑ i, ∑ j, B i j ^ 2) * B.trace) := by
    linarith
  have hsq := sq_nonneg (√(∫ x, g x ^ 2 ∂μ) - 2 * √(4 * (∑ i, ∑ j, B i j ^ 2) / κ))
  have e16 : 16 * (∑ i, ∑ j, B i j ^ 2) / κ = 4 * (4 * (∑ i, ∑ j, B i j ^ 2) / κ) := by ring
  rw [hvar, e16]
  nlinarith

/-- **The trace variance** `Var Tr (B H) ≤ (20/κ) ζ^{1/2}` for `B ≥ 0` with `Tr B ≤ 1` and
`B ≤ ζ I`, for an isotropic strongly log-concave law and `0 ≤ η ≤ 1`. -/
theorem variance_trace_le [DecidableEq ι] (hμ : IsSmoothStronglyLogConcave μ V κ Λ)
    (hiso : IsIsotropic μ) (hu : IsSteinSolution μ V κ η u) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    {B : Matrix ι ι ℝ} {ζ : ℝ} (hB : B.PosSemidef) (htr : B.trace ≤ 1) (hζ : 0 ≤ ζ)
    (hBζ : (ζ • (1 : Matrix ι ι ℝ) - B).PosSemidef) :
    variance (fun x ↦ (B * jacobian u x).trace) μ ≤ 20 / κ * ζ ^ (1 / 2 : ℝ) := by
  have hκ := hμ.curv_pos
  rcases isEmpty_or_nonempty ι with hι | hι
  · have h0 : (fun x ↦ (B * jacobian u x).trace) = 0 := by funext x; simp [Matrix.trace]
    rw [h0, variance_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hζ _)
  obtain ⟨m, c, hc⟩ := exists_gram hB
  obtain ⟨h1, h2⟩ := sum_sq_le_sqrt hc hBζ htr hζ
  refine (variance_trace_le_aux hμ hiso hu hη₀ hη₁ (hμ.curv_le_one hiso) hc).trans ?_
  rw [← Real.sqrt_eq_rpow]
  calc 16 * (∑ i, ∑ j, B i j ^ 2) / κ + 4 * κ⁻¹ * (√(∑ i, ∑ j, B i j ^ 2) * B.trace)
      ≤ 16 * √ζ / κ + 4 * κ⁻¹ * √ζ := by gcongr
    _ = 20 / κ * √ζ := by ring

end LogConcave.IsSteinSolution

end ProbabilityTheory
