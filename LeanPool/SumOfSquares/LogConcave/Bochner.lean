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

public import LeanPool.SumOfSquares.LogConcave.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Bochner identity

For a smooth log-concave law `μ` with potential `V` (curvature in `[κ, Λ]`, `κ ≥ 0`) and
`w : ℝ^ι → ℝ` of polynomial growth through order three
(`ProbabilityTheory.LogConcave.HasPolyGrowth 3 w`):

* the **Bochner identity** (`ProbabilityTheory.IsSmoothLogConcave.integral_generator_sq`)
  `E (𝓛_V w)² = E ‖D²w‖_F² + E ⟨D²V ∇w, ∇w⟩`, with `‖D²w‖_F² = ∑ᵢ ‖D(∇w) eᵢ‖²`
  (`ProbabilityTheory.LogConcave.hessNormSq`);
* hence `E ‖D²w‖_F² ≤ E (𝓛_V w)²`, as `D²V ≥ 0`
  (`ProbabilityTheory.IsSmoothLogConcave.integral_hessNormSq_le`).

For the Frobenius norm: `‖D²w‖_F²` has polynomial growth (`HasPolyGrowth.hessNormSq`),
`‖D²w(x) v‖ ≤ ‖D²w(x)‖_F ‖v‖` (`ProbabilityTheory.LogConcave.norm_fderiv_gradient_apply_le`), and
`‖∇⟨a, ∇w⟩‖ ≤ ‖a‖ ‖D²w‖_F` (`ProbabilityTheory.LogConcave.norm_gradient_inner_gradient_le`).

**Proof sketch.** The commutation `∇ 𝓛_V w = 𝓛_V ∇w - D²V ∇w`
(`ProbabilityTheory.LogConcave.gradient_generator`) and integration by parts with `f = 𝓛_V w`,
`g = w` give
`E (𝓛_V w)² = -E ⟨∇ 𝓛_V w, ∇w⟩ = -∑ₖ E (𝓛_V ∂ₖ w) ∂ₖ w + E ⟨D²V ∇w, ∇w⟩`, and once more with
`f = g = ∂ₖ w` gives `-E (𝓛_V ∂ₖ w) ∂ₖ w = E ‖∇ ∂ₖ w‖²`, whose sum over `k` is `E ‖D²w‖_F²`.
Every integrand is continuous of polynomial growth, as `‖∇V(x)‖ ≤ ‖∇V(0)‖ + Λ ‖x‖` and
`‖D²V‖ ≤ Λ`.
-/

@[expose] public section

open MeasureTheory Laplacian
open scoped RealInnerProductSpace

namespace ProbabilityTheory

namespace LogConcave

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The squared Frobenius norm `‖D²w(x)‖_F² = ∑ᵢ ‖D(∇w)(x) eᵢ‖²` of the Hessian. -/
noncomputable def hessNormSq (w : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ∑ i, ‖fderiv ℝ (gradient w) x (EuclideanSpace.single i 1)‖ ^ 2

/-- `‖D²w‖_F² ≥ 0`. -/
theorem hessNormSq_nonneg (w : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ hessNormSq w x := by
  unfold hessNormSq; positivity

/-- The squared Frobenius norm of the Hessian of `w` of polynomial growth through order three
has polynomial growth. -/
protected theorem HasPolyGrowth.hessNormSq {w : EuclideanSpace ℝ ι → ℝ}
    (hw : HasPolyGrowth 3 w) : HasPolyGrowth 0 (hessNormSq w) :=
  HasPolyGrowth.sum Finset.univ fun i _ ↦
    (((hw.gradient (k := 2)).dirDeriv (EuclideanSpace.single i (1 : ℝ))).mono
      (Nat.zero_le _)).norm_pow 2

/-- `‖D²w(x) v‖ ≤ ‖D²w(x)‖_F ‖v‖`. -/
theorem norm_fderiv_gradient_apply_le (w : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    ‖fderiv ℝ (gradient w) x v‖ ≤ √(hessNormSq w x) * ‖v‖ := by
  set M := fderiv ℝ (gradient w) x
  calc ‖M v‖ = ‖∑ i, v i • M (EuclideanSpace.single i 1)‖ := by
        conv_lhs => rw [eq_sum_single v]
        simp [map_sum]
    _ ≤ ∑ i, |v i| * ‖M (EuclideanSpace.single i 1)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ √(∑ i, |v i| ^ 2) * √(∑ i, ‖M (EuclideanSpace.single i 1)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = √(hessNormSq w x) * ‖v‖ := by
        rw [mul_comm, hessNormSq, EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, M]

/-- `‖∇⟨a, ∇w⟩‖ ≤ ‖a‖ ‖D²w‖_F`. -/
theorem norm_gradient_inner_gradient_le {w : EuclideanSpace ℝ ι → ℝ} (hw : HasPolyGrowth 3 w)
    (a x : EuclideanSpace ℝ ι) :
    ‖gradient (fun y ↦ ⟪a, gradient w y⟫) x‖ ≤ ‖a‖ * √(hessNormSq w x) := by
  have hd : DifferentiableAt ℝ (gradient w) x :=
    (hw.gradient (k := 2)).1.differentiable (by norm_num) x
  have h : HasFDerivAt (fun y ↦ innerSL ℝ a (gradient w y))
      ((innerSL ℝ a).comp (fderiv ℝ (gradient w) x)) x :=
    (innerSL ℝ a).hasFDerivAt.comp x hd.hasFDerivAt
  rw [norm_gradient_eq, show (fun y ↦ ⟪a, gradient w y⟫) = fun y ↦ innerSL ℝ a (gradient w y)
    from rfl, h.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc ‖((innerSL ℝ a).comp (fderiv ℝ (gradient w) x)) v‖
      = |⟪a, fderiv ℝ (gradient w) x v⟫| := by simp
    _ ≤ ‖a‖ * ‖fderiv ℝ (gradient w) x v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖a‖ * (√(hessNormSq w x) * ‖v‖) := by gcongr; exact norm_fderiv_gradient_apply_le w x v
    _ = _ := by ring

omit [DecidableEq ι] in
/-- `⟨∇ 𝓛_V w, ∇w⟩ = ∑ₖ (𝓛_V ∂ₖ w) ∂ₖ w - ⟨D²V ∇w, ∇w⟩`. -/
private theorem inner_gradient_generator {V w : EuclideanSpace ℝ ι → ℝ} (hV : ContDiff ℝ 2 V)
    (hw : ContDiff ℝ 3 w) (x : EuclideanSpace ℝ ι) :
    ⟪gradient (generator (gradient V) w) x, gradient w x⟫ =
      ∑ k, generator (gradient V) (dirDeriv (EuclideanSpace.basisFun ι ℝ k) w) x *
          dirDeriv (EuclideanSpace.basisFun ι ℝ k) w x -
        ⟪fderiv ℝ (gradient V) x (gradient w x), gradient w x⟫ := by
  rw [gradient_generator hV hw x, inner_sub_left]
  congr 1
  rw [← (EuclideanSpace.basisFun ι ℝ).sum_inner_mul_inner]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm, inner_generator (contDiff_gradient hw)]
  have hfun : (fun y ↦ ⟪EuclideanSpace.basisFun ι ℝ k, gradient w y⟫) =
      dirDeriv (EuclideanSpace.basisFun ι ℝ k) w := funext fun y ↦ inner_gradient w _ y
  rw [hfun, inner_gradient]
  rfl

/-- `‖D²w‖_F² = ∑ₖ ‖∇ ∂ₖ w‖²`. -/
private theorem hessNormSq_eq_sum {w : EuclideanSpace ℝ ι → ℝ} (hw : ContDiff ℝ 2 w)
    (x : EuclideanSpace ℝ ι) : hessNormSq w x = ∑ k,
      ⟪gradient (dirDeriv (EuclideanSpace.basisFun ι ℝ k) w) x,
        gradient (dirDeriv (EuclideanSpace.basisFun ι ℝ k) w) x⟫ := by
  set b := EuclideanSpace.basisFun ι ℝ
  have hd : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have h1 : ∀ i, ‖fderiv ℝ (gradient w) x (EuclideanSpace.single i 1)‖ ^ 2 =
      ∑ k, ⟪b k, fderiv ℝ (gradient w) x (b i)⟫ ^ 2 := fun i ↦ by
    rw [b.sum_sq_inner_right, EuclideanSpace.basisFun_apply]
  have h2 : ∀ k, ⟪gradient (dirDeriv (b k) w) x, gradient (dirDeriv (b k) w) x⟫ =
      ∑ i, ⟪b k, fderiv ℝ (gradient w) x (b i)⟫ ^ 2 := fun k ↦ by
    rw [real_inner_self_eq_norm_sq, ← b.sum_sq_inner_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient, fderiv_dirDeriv hd, inner_fderiv_gradient hd]
  simp only [hessNormSq, h1, h2]
  exact Finset.sum_comm

end LogConcave

open LogConcave

namespace IsSmoothLogConcave

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (EuclideanSpace ℝ ι)}
  {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

/-- The **Bochner identity** `E (𝓛_V w)² = E ‖D²w‖_F² + E ⟨D²V ∇w, ∇w⟩`. -/
theorem integral_generator_sq (hμ : IsSmoothLogConcave μ V κ Λ) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : HasPolyGrowth 3 w) :
    ∫ x, generator (gradient V) w x ^ 2 ∂μ =
      ∫ x, hessNormSq w x ∂μ + ∫ x, ⟪fderiv ℝ (gradient V) x (gradient w x), gradient w x⟫ ∂μ := by
  set b := EuclideanSpace.basisFun ι ℝ
  have hV := hμ.toIsConvexPotential
  have hw2 : HasPolyGrowth 2 w := hw.mono (by norm_num)
  have hd2 : ∀ k, HasPolyGrowth 2 (dirDeriv (b k) w) := fun k ↦
    hw.dirDeriv _
  have hd1 : ∀ k, HasPolyGrowth 1 (dirDeriv (b k) w) := fun k ↦
    (hd2 k).mono (by norm_num)
  have hg0 : HasPolyGrowth 0 (gradient w) :=
    (hw.mono (by norm_num)).gradient
  have iA : ∀ k ∈ Finset.univ, Integrable (fun x ↦ generator (gradient V)
      (dirDeriv (b k) w) x * dirDeriv (b k) w x) μ := fun k _ ↦
    hμ.integrable_of_hasPolyGrowth (HasPolyGrowth.bilinear (ContinuousLinearMap.mul ℝ ℝ)
      (hV.hasPolyGrowth_generator (Nat.zero_le 1) (hd2 k))
      ((hd1 k).mono (Nat.zero_le 1)))
  have iG : ∀ k ∈ Finset.univ, Integrable (fun x ↦ ⟪gradient (dirDeriv (b k) w) x,
      gradient (dirDeriv (b k) w) x⟫) μ := fun k _ ↦
    hμ.integrable_of_hasPolyGrowth (HasPolyGrowth.bilinear (innerSL ℝ)
      (hd1 k).gradient (hd1 k).gradient)
  have iH : Integrable (fun x ↦ ⟪fderiv ℝ (gradient V) x (gradient w x), gradient w x⟫) μ :=
    hμ.integrable_of_hasPolyGrowth (HasPolyGrowth.bilinear (innerSL ℝ)
      (HasPolyGrowth.bilinear (ContinuousLinearMap.id ℝ _)
        hV.hasPolyGrowth_hessian hg0) hg0)
  have hA : ∀ k, ∫ x, generator (gradient V) (dirDeriv (b k) w) x *
      dirDeriv (b k) w x ∂μ = -∫ x, ⟪gradient (dirDeriv (b k) w) x,
        gradient (dirDeriv (b k) w) x⟫ ∂μ := fun k ↦ by
    rw [← hμ.integral_mul_neg_generator (hd1 k) (hd2 k), ← integral_neg]
    congr 1 with x
    ring
  calc ∫ x, generator (gradient V) w x ^ 2 ∂μ
      = -∫ x, generator (gradient V) w x * -generator (gradient V) w x ∂μ := by
        rw [← integral_neg]
        congr 1 with x
        ring
    _ = -∫ x, ⟪gradient (generator (gradient V) w) x, gradient w x⟫ ∂μ := by
        rw [hμ.integral_mul_neg_generator (hV.hasPolyGrowth_generator le_rfl hw) hw2]
    _ = -((∑ k, ∫ x, generator (gradient V) (dirDeriv (b k) w) x *
          dirDeriv (b k) w x ∂μ) -
          ∫ x, ⟪fderiv ℝ (gradient V) x (gradient w x), gradient w x⟫ ∂μ) := by
        simp_rw [inner_gradient_generator hV.contDiff hw.1]
        rw [integral_sub (integrable_finsetSum _ iA) iH, integral_finsetSum _ iA]
    _ = ∫ x, hessNormSq w x ∂μ +
          ∫ x, ⟪fderiv ℝ (gradient V) x (gradient w x), gradient w x⟫ ∂μ := by
        simp_rw [hA, hessNormSq_eq_sum hw2.1]
        rw [integral_finsetSum _ iG, Finset.sum_neg_distrib]
        ring

/-- `E ‖D²w‖_F² ≤ E (𝓛_V w)²`. -/
theorem integral_hessNormSq_le (hμ : IsSmoothLogConcave μ V κ Λ) {w : EuclideanSpace ℝ ι → ℝ}
    (hw : HasPolyGrowth 3 w) :
    ∫ x, hessNormSq w x ∂μ ≤ ∫ x, generator (gradient V) w x ^ 2 ∂μ := by
  rw [hμ.integral_generator_sq hw, le_add_iff_nonneg_right]
  exact integral_nonneg fun x ↦ (mul_nonneg hμ.curv_nonneg (sq_nonneg _)).trans
    (hμ.hessian_lower x _)

end IsSmoothLogConcave

end ProbabilityTheory
