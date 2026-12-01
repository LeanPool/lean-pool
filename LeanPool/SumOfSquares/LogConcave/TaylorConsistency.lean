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

public import LeanPool.SumOfSquares.LogConcave.Construction
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Taylor consistency of a Gaussian step

Bounds the second-order Taylor remainder by the third derivative bound.
Averaging the Taylor terms over a standard Gaussian yields
`ProbabilityTheory.LogConcave.norm_generator_sub_stepOp_le`.
-/

@[expose] public section

open MeasureTheory Laplacian
open scoped RealInnerProductSpace

namespace ProbabilityTheory

namespace LogConcave

namespace TaylorAux

section General

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

private lemma hasDerivAt_comp_line {G : E₀ → F'} (hG : Differentiable ℝ G) (x d : E₀) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ G (x + t • d)) (fderiv ℝ G (x + t • d) d) t := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x + t • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  exact (hG _).hasFDerivAt.comp_hasDerivAt t h1

omit [NormedSpace ℝ F'] in
private lemma norm_le_of_hasDerivAt [NormedSpace ℝ F'] {r r' : ℝ → F'} {B B' : ℝ → ℝ}
    (hr : ∀ t, HasDerivAt r (r' t) t) (hB : ∀ t, HasDerivAt B (B' t) t) (h0 : ‖r 0‖ ≤ B 0)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖r' t‖ ≤ B' t) : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖r t‖ ≤ B t :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t _ ↦ (hr t).continuousAt.continuousWithinAt) (fun t _ ↦ (hr t).hasDerivWithinAt) h0 hB
    (fun t ht ↦ hb t (Set.Ico_subset_Icc_self ht))

private lemma norm_apply_three_le (A : E₀ →L[ℝ] E₀ →L[ℝ] E₀ →L[ℝ] F') (d : E₀) :
    ‖A d d d‖ ≤ ‖A‖ * ‖d‖ ^ 3 := by
  calc ‖A d d d‖ ≤ ‖A d‖ * ‖d‖ * ‖d‖ := (A d).le_opNorm₂ d d
    _ ≤ ‖A‖ * ‖d‖ * ‖d‖ * ‖d‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (A.le_opNorm d) (norm_nonneg d)) (norm_nonneg d)
    _ = ‖A‖ * ‖d‖ ^ 3 := by rw [pow_succ, pow_succ, pow_one, ← mul_assoc, ← mul_assoc]

/-- The sharp second-order Taylor remainder: `‖w(x + d) - w(x) - Dw(x) d - D²w(x)[d, d]/2‖ ≤
C ‖d‖³/6` when `‖D³w‖ ≤ C`. -/
private lemma norm_taylor_two_le {w : E₀ → F'} (hw : ContDiff ℝ 3 w) {C : ℝ}
    (hC : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ w)) y‖ ≤ C) (x d : E₀) :
    ‖w (x + d) - w x - fderiv ℝ w x d - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ w) x d d‖ ≤
      C / 6 * ‖d‖ ^ 3 := by
  set G₁ := fderiv ℝ w
  set G₂ := fderiv ℝ G₁
  set G₃ := fderiv ℝ G₂
  have d0 : Differentiable ℝ w := hw.differentiable (by norm_num)
  have hD : ContDiff ℝ 2 G₁ := hw.fderiv_right (by norm_num)
  have d1 : Differentiable ℝ G₁ := hD.differentiable (by norm_num)
  have d2 : Differentiable ℝ G₂ :=
    (hD.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  set M := C * ‖d‖ ^ 3
  have p0 : ∀ t, HasDerivAt (fun t ↦ w (x + t • d)) (G₁ (x + t • d) d) t :=
    hasDerivAt_comp_line d0 x d
  have p1 : ∀ t, HasDerivAt (fun t ↦ G₁ (x + t • d) d) (G₂ (x + t • d) d d) t := fun t ↦ by
    simpa using (hasDerivAt_comp_line d1 x d t).clm_apply (hasDerivAt_const t d)
  have p2 : ∀ t, HasDerivAt (fun t ↦ G₂ (x + t • d) d d) (G₃ (x + t • d) d d d) t := fun t ↦ by
    simpa using ((hasDerivAt_comp_line d2 x d t).clm_apply (hasDerivAt_const t d)).clm_apply
      (hasDerivAt_const t d)
  have b3 : ∀ t : ℝ, ‖G₃ (x + t • d) d d d‖ ≤ M := fun t ↦
    (norm_apply_three_le _ d).trans (mul_le_mul_of_nonneg_right (hC _) (by positivity))
  have s2 := norm_le_of_hasDerivAt (r := fun t ↦ G₂ (x + t • d) d d - G₂ x d d)
    (B := fun t ↦ M * t) (fun t ↦ (p2 t).sub_const _)
    (fun t ↦ by simpa using (hasDerivAt_id t).const_mul M) (by simp) (fun t _ ↦ b3 t)
  have s1 := norm_le_of_hasDerivAt (r := fun t ↦ G₁ (x + t • d) d - G₁ x d - t • G₂ x d d)
    (r' := fun t ↦ G₂ (x + t • d) d d - G₂ x d d) (B := fun t ↦ M * t ^ 2 / 2)
    (B' := fun t ↦ M * t) (fun t ↦ by
      have h := ((p1 t).sub_const (G₁ x d)).sub ((hasDerivAt_id t).smul_const (G₂ x d d))
      exact h.congr_deriv (by simp))
    (fun t ↦ by
      convert ((hasDerivAt_pow 2 t).const_mul M).div_const 2 using 1; ring) (by simp) s2
  have s0 := norm_le_of_hasDerivAt
    (r := fun t ↦ w (x + t • d) - w x - t • G₁ x d - (t ^ 2 / 2) • G₂ x d d)
    (r' := fun t ↦ G₁ (x + t • d) d - G₁ x d - t • G₂ x d d) (B := fun t ↦ M * t ^ 3 / 6)
    (B' := fun t ↦ M * t ^ 2 / 2) (fun t ↦ by
      have := (((p0 t).sub_const (w x)).sub ((hasDerivAt_id t).smul_const (G₁ x d))).sub
        (((hasDerivAt_pow 2 t).div_const 2).smul_const (G₂ x d d))
      exact this.congr_deriv (by simp))
    (fun t ↦ by
      convert ((hasDerivAt_pow 3 t).const_mul M).div_const 6 using 1; ring) (by simp) s1
  have := s0 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, one_pow, mul_one] at this
  exact (by simpa using this : _ ≤ M / 6).trans_eq (by simp only [M]; ring)


end General

section Gaussian

variable {ι : Type*} [Fintype ι]

local notation "𝔼" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

private lemma integrable_bilin_stdGaussian (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] F') :
    Integrable (fun g ↦ B g g) γ := by
  refine Integrable.mono' ((integrable_norm_pow_stdGaussian 2).const_mul ‖B‖)
    (by fun_prop) (ae_of_all _ fun g ↦ ?_)
  calc ‖B g g‖ ≤ ‖B‖ * ‖g‖ * ‖g‖ := B.le_opNorm₂ g g
    _ = ‖B‖ * ‖g‖ ^ 2 := by ring

private lemma integral_bilin_stdGaussian [CompleteSpace F'] (B : 𝔼 →L[ℝ] 𝔼 →L[ℝ] F') :
    ∫ g, B g g ∂γ = ∑ i, B (EuclideanSpace.basisFun ι ℝ i) (EuclideanSpace.basisFun ι ℝ i) := by
  classical
  set e := EuclideanSpace.basisFun ι ℝ
  have hg : ∀ g : 𝔼, B g g = ∑ i, ∑ j, (⟪e i, g⟫ * ⟪e j, g⟫) • B (e i) (e j) := by
    intro g
    conv_lhs => rw [← e.sum_repr' g]
    simp only [map_sum, map_smul, sum_apply, smul_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  have hint : ∀ i j, Integrable (fun g : 𝔼 ↦ ⟪e i, g⟫ * ⟪e j, g⟫) γ := by
    intro i j
    refine Integrable.mono' ((integrable_norm_pow_stdGaussian 2).const_mul (‖e i‖ * ‖e j‖))
      (by fun_prop) (ae_of_all _ fun g ↦ ?_)
    rw [norm_mul]
    calc ‖⟪e i, g⟫‖ * ‖⟪e j, g⟫‖ ≤ (‖e i‖ * ‖g‖) * (‖e j‖ * ‖g‖) := by
          gcongr <;> exact norm_inner_le_norm _ _
      _ = ‖e i‖ * ‖e j‖ * ‖g‖ ^ 2 := by ring
  rw [show (fun g ↦ B g g) = _ from funext hg]
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (hint i j).smul_const _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ (hint i j).smul_const _]
  simp_rw [integral_smul_const, isIsotropic_stdGaussian.integral_inner_mul_inner, e.inner_eq_ite]
  simp
end Gaussian


section Taylor

variable {ι : Type*} [Fintype ι] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [CompleteSpace F']

local notation "𝔼" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

private lemma add_pow_three_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (α + β) ^ 3 ≤ 4 * (α ^ 3 + β ^ 3) := by
  nlinarith [mul_nonneg (add_nonneg hα hβ) (sq_nonneg (α - β))]

/-- The second-order Taylor remainder of `w` at `x` with increment `d`. -/
private noncomputable def rem (w : 𝔼 → F') (x d : 𝔼) : F' :=
  w (x + d) - w x - fderiv ℝ w x d - (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ w) x d d

/-- `P_h w(x) = w(x) - h Dw(x) b(x) + (h²/2) D²w(x)[b(x), b(x)] + h Δw(x) + E R`. -/
private lemma stepOp_eq {w : 𝔼 → F'} {L₁ C₂ C₃ : ℝ} (hw : HasBoundedDerivs w L₁ C₂ C₃) (b : 𝔼 → 𝔼)
    {h : ℝ} (hh : 0 < h) (x : 𝔼) :
    stepOp b h w x = w x - h • fderiv ℝ w x (b x) +
      (h ^ 2 / 2) • fderiv ℝ (fderiv ℝ w) x (b x) (b x) + h • Δ w x +
      ∫ g, rem w x (-(h • b x) + √(2 * h) • g) ∂γ := by
  set c := √(2 * h) with hc
  have hc2 : c ^ 2 = 2 * h := Real.sq_sqrt (by positivity)
  set D := fderiv ℝ w x
  set B := fderiv ℝ (fderiv ℝ w) x
  set v : 𝔼 := -(h • b x) with hv
  set L : 𝔼 →L[ℝ] F' := c • D + (c / 2) • B v + (c / 2) • B.flip v
  set K₀ : F' := w x + D v + (1 / 2 : ℝ) • B v v
  have hP : ∀ g, w (x + (v + c • g)) =
      K₀ + L g + (c ^ 2 / 2) • B g g + rem w x (v + c • g) := by
    intro g
    simp only [rem, K₀, L, D, B, map_add, map_smul, add_apply, smul_apply,
      ContinuousLinearMap.flip_apply]
    module
  have hstep : stepOp b h w x = ∫ g, w (x + (v + c • g)) ∂γ := by
    simp only [stepOp, v]
    congr 1; funext g; congr 1; abel
  have iw : Integrable (fun g ↦ w (x + (v + c • g))) γ := by
    simpa only [add_assoc] using integrable_comp_add_smul_stdGaussian hw.norm_sub_le (x + v) c
  have iL : Integrable (fun g ↦ L g) γ := L.integrable_comp IsGaussian.integrable_id
  have iB : Integrable (fun g ↦ (c ^ 2 / 2) • B g g) γ := (integrable_bilin_stdGaussian B).smul _
  have i1 : Integrable (fun g : 𝔼 ↦ K₀ + L g) γ := (integrable_const _).add iL
  have i2 : Integrable (fun g ↦ K₀ + L g + (c ^ 2 / 2) • B g g) γ := i1.add iB
  have iR : Integrable (fun g ↦ rem w x (v + c • g)) γ := by
    refine (iw.sub i2).congr (ae_of_all _ fun g ↦ ?_)
    simp only [Pi.sub_apply, hP g]
    abel
  rw [hstep, integral_congr_ae (ae_of_all _ hP), integral_add i2 iR, integral_add i1 iB,
    integral_add (integrable_const _) iL,
    integral_const, L.integral_comp_comm (φ := fun g : 𝔼 ↦ g) IsGaussian.integrable_id,
    integral_smul,
    integral_bilin_stdGaussian, ← laplacian_eq_sum_fderiv_fderiv (EuclideanSpace.basisFun ι ℝ)]
  simp only [probReal_univ, one_smul, integral_id_stdGaussian, map_zero, add_zero, hc2, K₀,
    hv, map_neg, map_smul, neg_apply, smul_apply]
  module

omit [CompleteSpace F'] in
/-- `‖E R‖ ≤ (2C₃/3) (h³ ‖b(x)‖³ + (2h)^{3/2} E ‖G‖³)`. -/
private lemma norm_integral_rem_le {w : 𝔼 → F'} {L₁ C₂ C₃ : ℝ} (hw : HasBoundedDerivs w L₁ C₂ C₃)
    (b : 𝔼 → 𝔼) {h : ℝ} (hh : 0 < h) (x : 𝔼) :
    ‖∫ g, rem w x (-(h • b x) + √(2 * h) • g) ∂γ‖ ≤
      2 * C₃ / 3 * (h ^ 3 * ‖b x‖ ^ 3 + √(2 * h) ^ 3 * ∫ g, ‖g‖ ^ 3 ∂γ) := by
  have hC₃ : 0 ≤ C₃ := (norm_nonneg _).trans (hw.norm_iteratedFDeriv_three_le 0)
  have hC : ∀ y, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ w)) y‖ ≤ C₃ := fun y ↦
    (norm_iteratedFDeriv_three_eq w y) ▸ hw.norm_iteratedFDeriv_three_le y
  set c := √(2 * h)
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hpt : ∀ g, ‖rem w x (-(h • b x) + c • g)‖ ≤
      2 * C₃ / 3 * (h ^ 3 * ‖b x‖ ^ 3) + 2 * C₃ / 3 * c ^ 3 * ‖g‖ ^ 3 := by
    intro g
    have n1 : ‖-(h • b x) + c • g‖ ≤ h * ‖b x‖ + c * ‖g‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg hh.le, Real.norm_of_nonneg hc]
    have n3 : ‖-(h • b x) + c • g‖ ^ 3 ≤ 4 * ((h * ‖b x‖) ^ 3 + (c * ‖g‖) ^ 3) :=
      (pow_le_pow_left₀ (norm_nonneg _) n1 3).trans
        (add_pow_three_le (by positivity) (by positivity))
    calc ‖rem w x (-(h • b x) + c • g)‖ ≤ C₃ / 6 * ‖-(h • b x) + c • g‖ ^ 3 :=
          norm_taylor_two_le hw.contDiff hC x _
      _ ≤ C₃ / 6 * (4 * ((h * ‖b x‖) ^ 3 + (c * ‖g‖) ^ 3)) := by gcongr
      _ = _ := by ring
  have iρ : Integrable (fun g : 𝔼 ↦
      2 * C₃ / 3 * (h ^ 3 * ‖b x‖ ^ 3) + 2 * C₃ / 3 * c ^ 3 * ‖g‖ ^ 3) γ :=
    (integrable_const _).add ((integrable_norm_pow_stdGaussian 3).const_mul _)
  refine (norm_integral_le_of_norm_le iρ (ae_of_all _ hpt)).trans_eq ?_
  rw [integral_add (integrable_const _) ((integrable_norm_pow_stdGaussian 3).const_mul _),
    integral_const, integral_const_mul]
  simp only [probReal_univ, one_smul]
  ring

end Taylor



end TaylorAux

variable {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F]

/-- **Taylor consistency**: `‖𝓛_b w(x) - (P_h w(x) - w(x))/h‖ ≤
(h/2) C₂ ‖b(x)‖² + (2C₃/3) (h² ‖b(x)‖³ + 2^{3/2} √h E‖G‖³)` for `‖D²w‖ ≤ C₂`, `‖D³w‖ ≤ C₃`. -/
theorem norm_generator_sub_stepOp_le {w : EuclideanSpace ℝ ι → F} {L₁ C₂ C₃ : ℝ}
    (hw : HasBoundedDerivs w L₁ C₂ C₃) (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) {h : ℝ}
    (hh : 0 < h) (x : EuclideanSpace ℝ ι) :
    ‖generator b w x - h⁻¹ • (stepOp b h w x - w x)‖ ≤
      h / 2 * C₂ * ‖b x‖ ^ 2 + 2 * C₃ / 3 * (h ^ 2 * ‖b x‖ ^ 3 +
        2 * √2 * √h * ∫ g, ‖g‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι)) := by
  have e := TaylorAux.stepOp_eq hw b hh x
  set R := ∫ g, TaylorAux.rem w x (-(h • b x) + √(2 * h) • g) ∂stdGaussian (EuclideanSpace ℝ ι)
  set B := fderiv ℝ (fderiv ℝ w) x
  have key : generator b w x - h⁻¹ • (stepOp b h w x - w x) =
      -((h / 2) • B (b x) (b x)) - h⁻¹ • R := by
    rw [e, generator]
    have hk : h⁻¹ * h = 1 := inv_mul_cancel₀ hh.ne'
    linear_combination (norm := module)
      -hk • (Δ w x - fderiv ℝ w x (b x) + (h / 2) • B (b x) (b x))
  have hB : ‖B (b x) (b x)‖ ≤ C₂ * ‖b x‖ ^ 2 := by
    have hB' : ‖B‖ ≤ C₂ :=
      (norm_iteratedFDeriv_two_eq w x) ▸ hw.norm_iteratedFDeriv_two_le x
    calc ‖B (b x) (b x)‖ ≤ ‖B‖ * ‖b x‖ * ‖b x‖ := B.le_opNorm₂ _ _
      _ ≤ C₂ * ‖b x‖ * ‖b x‖ := by gcongr
      _ = C₂ * ‖b x‖ ^ 2 := by ring
  have hR := TaylorAux.norm_integral_rem_le hw b hh x
  have hc3 : √(2 * h) ^ 3 = 2 * h * (√2 * √h) := by
    rw [pow_succ, Real.sq_sqrt (by positivity), Real.sqrt_mul (by norm_num)]
  rw [key]
  calc ‖-((h / 2) • B (b x) (b x)) - h⁻¹ • R‖ ≤ ‖(h / 2) • B (b x) (b x)‖ + ‖h⁻¹ • R‖ := by
        simpa using norm_sub_le (-((h / 2) • B (b x) (b x))) (h⁻¹ • R)
    _ ≤ h / 2 * (C₂ * ‖b x‖ ^ 2) + h⁻¹ * (2 * C₃ / 3 * (h ^ 3 * ‖b x‖ ^ 3 +
          √(2 * h) ^ 3 * ∫ g, ‖g‖ ^ 3 ∂stdGaussian (EuclideanSpace ℝ ι))) := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
        gcongr
    _ = _ := by
        rw [hc3]
        field_simp

end LogConcave

end ProbabilityTheory
