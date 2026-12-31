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
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Gaussian mollification of a convex gradient

Gaussian averaging preserves the Hessian bounds of the gradient and controls
the second and third derivatives and the distance to the original drift.
-/

@[expose] public section

open MeasureTheory Laplacian
open scoped RealInnerProductSpace

namespace ProbabilityTheory

namespace LogConcave

variable {ι : Type*} [Fintype ι]

/-- The **mollified drift** `b_a(x) = E ∇V(x + aG)`, for a standard Gaussian `G` on `ℝ^ι`. -/
noncomputable def mollifiedDrift (V : EuclideanSpace ℝ ι → ℝ) (a : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  ∫ g, gradient V (x + a • g) ∂stdGaussian (EuclideanSpace ℝ ι)

namespace MollifyAux

local notation "𝔼" => EuclideanSpace ℝ ι
local notation "γ" => stdGaussian (EuclideanSpace ℝ ι)

private lemma integrable_exp_neg_mul_sq_norm {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : 𝔼 ↦ Real.exp (-b * ‖z‖ ^ 2)) := by
  simpa using integrable_exp_neg_mul_sq_norm_add_inner (0 : 𝔼) hb

/-- Change of variables: `E Ψ(G) = ∫ ρ(z - y) Ψ(z - y) dz` for every shift `y`. -/
private lemma integral_stdGaussian_eq {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Ψ : 𝔼 → G) (y : 𝔼) : ∫ g, Ψ g ∂γ = ∫ z, stdGaussianDensity (z - y) • Ψ (z - y) := by
  rw [stdGaussian_eq_withDensity, integral_withDensity_eq_integral_toReal_smul
    continuous_stdGaussianDensity.measurable.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (stdGaussianDensity_pos _).le]
  exact (integral_sub_right_eq_self (fun z ↦ stdGaussianDensity z • Ψ z) y).symm

private lemma exp_shift_le (z y : 𝔼) :
    Real.exp (-(1 / 4) * ‖z - y‖ ^ 2) ≤
      Real.exp (‖y‖ ^ 2 / 4) * Real.exp (-(1 / 8) * ‖z‖ ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h' : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
    have := norm_le_insert' z y; linarith
  nlinarith [norm_nonneg (z - y), norm_nonneg y, norm_nonneg z, sq_nonneg (‖z - y‖ - ‖y‖)]

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The lift `liftBil B T f v = B (T v) f` of a bilinear map. -/
private noncomputable def liftBil (B : W →L[ℝ] F' →L[ℝ] G) :
    (𝔼 →L[ℝ] W) →L[ℝ] F' →L[ℝ] (𝔼 →L[ℝ] G) :=
  ((ContinuousLinearMap.compL ℝ 𝔼 W G) ∘L B.flip).flip

@[simp] private lemma liftBil_apply (B : W →L[ℝ] F' →L[ℝ] G) (T : 𝔼 →L[ℝ] W) (f : F') (v : 𝔼) :
    liftBil B T f v = B (T v) f := rfl

/-- The kernel integral `x ↦ ∫ B (ψ (z - a⁻¹ x)) (H (a z)) dz`. -/
private noncomputable def kint (B : W →L[ℝ] F' →L[ℝ] G) (ψ : 𝔼 → W) (H : 𝔼 → F') (a : ℝ) (x : 𝔼) :
    G :=
  ∫ z, B (ψ (z - a⁻¹ • x)) (H (a • z))

private lemma integrable_kernel (B : W →L[ℝ] F' →L[ℝ] G) {ψ : 𝔼 → W} (hψc : Continuous ψ) {K : ℝ}
    (hψb : ∀ w, ‖ψ w‖ ≤ K * Real.exp (-(1 / 4) * ‖w‖ ^ 2)) {H : 𝔼 → F'} (hH : Continuous H)
    {Λ : ℝ} (hHb : ∀ z, ‖H z‖ ≤ Λ) (a : ℝ) (y : 𝔼) :
    Integrable fun z ↦ B (ψ (z - y)) (H (a • z)) := by
  have hint : Integrable fun z : 𝔼 ↦ ‖B‖ * K * Λ * Real.exp (-(1 / 4) * ‖z - y‖ ^ 2) :=
    ((integrable_exp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 4)).comp_sub_right y).const_mul
      _
  refine hint.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  calc ‖B (ψ (z - y)) (H (a • z))‖ ≤ ‖B‖ * ‖ψ (z - y)‖ * ‖H (a • z)‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (K * Real.exp (-(1 / 4) * ‖z - y‖ ^ 2)) * Λ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hψb _) (norm_nonneg _)) (hHb _) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hψb _)))
    _ = _ := by ring


private lemma exp_shift_le_of_norm_le {y : 𝔼} {R : ℝ} (hy : ‖y‖ ≤ R) (z : 𝔼) :
    Real.exp (-(1 / 4) * ‖z - y‖ ^ 2) ≤
      Real.exp (R ^ 2 / 4) * Real.exp (-(1 / 8) * ‖z‖ ^ 2) := by
  refine (exp_shift_le z y).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  refine Real.exp_le_exp.2 ?_
  have := norm_nonneg y
  nlinarith

private lemma hasFDerivAt_kernel (B : W →L[ℝ] F' →L[ℝ] G) {ψ : 𝔼 → W} {ψ' : 𝔼 → 𝔼 →L[ℝ] W}
    (hψ : ∀ w, HasFDerivAt ψ (ψ' w) w) (H : 𝔼 → F') (a : ℝ) (z x : 𝔼) :
    HasFDerivAt (fun x ↦ B (ψ (z - a⁻¹ • x)) (H (a • z)))
      (-(a⁻¹) • liftBil B (ψ' (z - a⁻¹ • x)) (H (a • z))) x := by
  have h1 : HasFDerivAt (fun x : 𝔼 ↦ z - a⁻¹ • x) (-(a⁻¹ • ContinuousLinearMap.id ℝ 𝔼)) x := by
    exact ((hasFDerivAt_id x).const_smul a⁻¹).const_sub z
  have h2 := ((B.flip (H (a • z))).hasFDerivAt).comp x ((hψ (z - a⁻¹ • x)).comp x h1)
  refine h2.congr_fderiv ?_
  ext v
  simp

private lemma hasFDerivAt_kint (B : W →L[ℝ] F' →L[ℝ] G) {ψ : 𝔼 → W} {ψ' : 𝔼 → 𝔼 →L[ℝ] W}
    (hψ : ∀ w, HasFDerivAt ψ (ψ' w) w) (hψ'c : Continuous ψ') {K : ℝ}
    (hψb : ∀ w, ‖ψ w‖ ≤ K * Real.exp (-(1 / 4) * ‖w‖ ^ 2))
    (hψ'b : ∀ w, ‖ψ' w‖ ≤ K * Real.exp (-(1 / 4) * ‖w‖ ^ 2)) {H : 𝔼 → F'} (hH : Continuous H)
    {Λ : ℝ} (hHb : ∀ z, ‖H z‖ ≤ Λ) (a : ℝ) (x₀ : 𝔼) :
    HasFDerivAt (kint B ψ H a) (-(a⁻¹) • kint (liftBil B) ψ' H a x₀) x₀ := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun w ↦ (hψ w).continuousAt
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hψb 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hHb 0)
  set R := |a⁻¹| * (‖x₀‖ + 1)
  have hint : Integrable fun z : 𝔼 ↦ |a⁻¹| * ‖liftBil (ι := ι) B‖ * K * Λ * Real.exp (R ^ 2 / 4) *
      Real.exp (-(1 / 8) * ‖z‖ ^ 2) :=
    (integrable_exp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x z ↦ B (ψ (z - a⁻¹ • x)) (H (a • z)))
    (F' := fun x z ↦ -(a⁻¹) • liftBil B (ψ' (z - a⁻¹ • x)) (H (a • z)))
    (Metric.ball_mem_nhds x₀ one_pos)
    (Filter.Eventually.of_forall fun x ↦
      (integrable_kernel B hψc hψb hH hHb a _).aestronglyMeasurable)
    (integrable_kernel B hψc hψb hH hHb a _) (by fun_prop) (ae_of_all _ fun z x hx ↦ ?_) hint
    (ae_of_all _ fun z x _ ↦ hasFDerivAt_kernel B hψ H a z x)
  · rw [integral_smul] at key
    exact key
  have hx' : ‖a⁻¹ • x‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := norm_le_insert' x x₀
    have := (Metric.mem_ball.1 hx)
    rw [dist_eq_norm] at this
    linarith
  calc ‖-(a⁻¹) • liftBil B (ψ' (z - a⁻¹ • x)) (H (a • z))‖
      ≤ |a⁻¹| * (‖liftBil (ι := ι) B‖ * ‖ψ' (z - a⁻¹ • x)‖ * ‖H (a • z)‖) := by
        rw [norm_smul, norm_neg, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((liftBil (ι := ι) B).le_opNorm₂ _ _) (abs_nonneg _)
    _ ≤ |a⁻¹| * (‖liftBil (ι := ι) B‖ *
          (K * (Real.exp (R ^ 2 / 4) * Real.exp (-(1 / 8) * ‖z‖ ^ 2))) * Λ) := by
        gcongr
        · exact (hψ'b _).trans (mul_le_mul_of_nonneg_left (exp_shift_le_of_norm_le hx' z) hK)
        · exact hHb _
    _ = _ := by ring


private lemma continuous_kint (B : W →L[ℝ] F' →L[ℝ] G) {ψ : 𝔼 → W} (hψc : Continuous ψ) {K : ℝ}
    (hψb : ∀ w, ‖ψ w‖ ≤ K * Real.exp (-(1 / 4) * ‖w‖ ^ 2)) {H : 𝔼 → F'} (hH : Continuous H)
    {Λ : ℝ} (hHb : ∀ z, ‖H z‖ ≤ Λ) (a : ℝ) : Continuous (kint B ψ H a) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hψb 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  set R := |a⁻¹| * (‖x₀‖ + 1)
  have hint : Integrable fun z : 𝔼 ↦ ‖B‖ * K * Λ * Real.exp (R ^ 2 / 4) *
      Real.exp (-(1 / 8) * ‖z‖ ^ 2) :=
    (integrable_exp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _
  refine continuousAt_of_dominated (F := fun x z ↦ B (ψ (z - a⁻¹ • x)) (H (a • z)))
    (Filter.Eventually.of_forall fun x ↦
      (integrable_kernel B hψc hψb hH hHb a _).aestronglyMeasurable)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ one_pos) fun x hx ↦
      ae_of_all _ fun z ↦ ?_) hint
    (ae_of_all _ fun z ↦ (by fun_prop : Continuous fun x ↦ B (ψ (z - a⁻¹ • x)) (H (a • z)))
      |>.continuousAt)
  have hx' : ‖a⁻¹ • x‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := norm_le_insert' x x₀
    have := (Metric.mem_ball.1 hx)
    rw [dist_eq_norm] at this
    linarith
  calc ‖B (ψ (z - a⁻¹ • x)) (H (a • z))‖ ≤ ‖B‖ * ‖ψ (z - a⁻¹ • x)‖ * ‖H (a • z)‖ :=
        B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (K * (Real.exp (R ^ 2 / 4) * Real.exp (-(1 / 8) * ‖z‖ ^ 2))) * Λ := by
        gcongr
        · exact (hψb _).trans (mul_le_mul_of_nonneg_left (exp_shift_le_of_norm_le hx' z) hK)
        · exact hHb _
    _ = _ := by ring

/-- `Dρ(w) = -ρ(w) ⟪w, ·⟫`. -/
private noncomputable def dens1 (w : 𝔼) : 𝔼 →L[ℝ] ℝ := -(stdGaussianDensity w) • innerSL ℝ w

/-- The real inner product as a continuous bilinear map. -/
private noncomputable def ipL : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ := innerSL ℝ

@[simp] private lemma ipL_apply (u v : 𝔼) : ipL u v = ⟪u, v⟫ := rfl

/-- `D²ρ(w) = ρ(w) (⟪w, ·⟫ ⟪w, ·⟫ - ⟪·, ·⟫)`. -/
private noncomputable def dens2 (w : 𝔼) : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ :=
  stdGaussianDensity w • ((ipL w).smulRight (ipL w) - ipL)

@[simp] private lemma dens1_apply (w u : 𝔼) : dens1 w u = -(stdGaussianDensity w * ⟪w, u⟫) := by
  simp [dens1]

@[simp] private lemma dens2_apply (w u v : 𝔼) :
    dens2 w u v = stdGaussianDensity w * (⟪w, u⟫ * ⟪w, v⟫ - ⟪u, v⟫) := by
  simp [dens2]

private lemma hasFDerivAt_dens (w : 𝔼) : HasFDerivAt stdGaussianDensity (dens1 w) w := by
  have h := (((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_mul (-(1 / 2 : ℝ))).exp).const_mul
    (stdGaussianConst ι)
  refine h.congr_fderiv ?_
  ext u
  simp [dens1, stdGaussianDensity]
  ring

private lemma hasFDerivAt_dens1 (w : 𝔼) : HasFDerivAt dens1 (dens2 w) w := by
  have h := ((hasFDerivAt_dens w).neg).smul ((ipL (ι := ι)).hasFDerivAt (x := w))
  refine h.congr_fderiv ?_
  ext u v
  simp [dens2]
  ring

private lemma continuous_dens1 : Continuous (dens1 (ι := ι)) :=
  continuous_iff_continuousAt.2 fun w ↦ (hasFDerivAt_dens1 w).continuousAt

private lemma continuous_dens2 : Continuous (dens2 (ι := ι)) := by
  unfold dens2
  have : Continuous fun w : 𝔼 ↦ (ipL w).smulRight (ipL w) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ 𝔼 (𝔼 →L[ℝ] ℝ)).continuous₂.comp
      (ipL.continuous.prodMk ipL.continuous) :)
  exact continuous_stdGaussianDensity.smul (this.sub continuous_const)


private lemma exp_mul_sq_add_one_le (t : ℝ) :
    Real.exp (-(1 / 2) * t ^ 2) * (t ^ 2 + 1) ≤ 4 * Real.exp (-(1 / 4) * t ^ 2) := by
  have h1 : t ^ 2 + 1 ≤ 4 * Real.exp (t ^ 2 / 4) := by
    have := Real.add_one_le_exp (t ^ 2 / 4); linarith
  have h2 : Real.exp (-(1 / 2) * t ^ 2) * Real.exp (t ^ 2 / 4) = Real.exp (-(1 / 4) * t ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (-(1 / 2) * t ^ 2) * (t ^ 2 + 1)
      ≤ Real.exp (-(1 / 2) * t ^ 2) * (4 * Real.exp (t ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by rw [← h2]; ring

private lemma norm_le_dens_mul (w : 𝔼) {f : ℝ} (hf : f ≤ ‖w‖ ^ 2 + 1) :
    stdGaussianDensity w * f ≤ 4 * stdGaussianConst ι * Real.exp (-(1 / 4) * ‖w‖ ^ 2) := by
  have := exp_mul_sq_add_one_le ‖w‖
  calc stdGaussianDensity w * f ≤ stdGaussianDensity w * (‖w‖ ^ 2 + 1) :=
        mul_le_mul_of_nonneg_left hf (stdGaussianDensity_pos w).le
    _ = stdGaussianConst ι * (Real.exp (-(1 / 2) * ‖w‖ ^ 2) * (‖w‖ ^ 2 + 1)) := by
        rw [stdGaussianDensity]; ring
    _ ≤ stdGaussianConst ι * (4 * Real.exp (-(1 / 4) * ‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left this stdGaussianConst_pos.le
    _ = _ := by ring

private lemma norm_dens_le (w : 𝔼) :
    ‖stdGaussianDensity w‖ ≤ 4 * stdGaussianConst ι * Real.exp (-(1 / 4) * ‖w‖ ^ 2) := by
  rw [Real.norm_of_nonneg (stdGaussianDensity_pos w).le, ← mul_one (stdGaussianDensity w)]
  exact norm_le_dens_mul w (by nlinarith [sq_nonneg ‖w‖])

private lemma norm_dens1_le (w : 𝔼) :
    ‖dens1 w‖ ≤ 4 * stdGaussianConst ι * Real.exp (-(1 / 4) * ‖w‖ ^ 2) := by
  rw [dens1, norm_smul, norm_neg, Real.norm_of_nonneg (stdGaussianDensity_pos w).le,
    innerSL_apply_norm]
  exact norm_le_dens_mul w (by nlinarith [sq_nonneg (‖w‖ - 1)])

private lemma norm_dens2_le (w : 𝔼) :
    ‖dens2 w‖ ≤ 4 * stdGaussianConst ι * Real.exp (-(1 / 4) * ‖w‖ ^ 2) := by
  rw [dens2, norm_smul, Real.norm_of_nonneg (stdGaussianDensity_pos w).le]
  refine norm_le_dens_mul w ?_
  refine (norm_sub_le _ _).trans ?_
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have h1 : ‖ipL w‖ = ‖w‖ := innerSL_apply_norm ℝ w
  have h2 : ‖(ipL : 𝔼 →L[ℝ] 𝔼 →L[ℝ] ℝ)‖ ≤ 1 := norm_innerSL_le ℝ
  rw [h1]; nlinarith


private lemma integrable_inner_stdGaussian (u : 𝔼) : Integrable (fun g : 𝔼 ↦ ⟪g, u⟫) γ :=
  (isIsotropic_stdGaussian.integrable_inner u).congr (ae_of_all _ fun _ ↦ real_inner_comm _ _)

private lemma integrable_inner_mul_inner_stdGaussian (u v : 𝔼) :
    Integrable (fun g : 𝔼 ↦ ⟪g, u⟫ * ⟪g, v⟫) γ :=
  (isIsotropic_stdGaussian.integrable_inner_mul_inner u v).congr
    (ae_of_all _ fun g ↦ by simp only; rw [real_inner_comm g u, real_inner_comm g v])

/-- `E ⟪G, u⟫ ⟪G, v⟫ = ⟪u, v⟫`. -/
private lemma integral_inner_mul_inner_stdGaussian' (u v : 𝔼) :
    ∫ g, ⟪g, u⟫ * ⟪g, v⟫ ∂γ = ⟪u, v⟫ := by
  rw [← isIsotropic_stdGaussian.integral_inner_mul_inner u v]
  congr 1 with g
  rw [real_inner_comm g u, real_inner_comm g v]

/-- `E |⟪G, u⟫| ≤ ‖u‖`. -/
private lemma integral_abs_inner_le (u : 𝔼) : ∫ g, |⟪g, u⟫| ∂γ ≤ ‖u‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hpt : ∀ g : 𝔼, |⟪g, u⟫| ≤ (⟪g, u⟫ * ⟪g, u⟫) / (2 * ‖u‖) + ‖u‖ / 2 := by
    intro g
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (|⟪g, u⟫| - ‖u‖), sq_abs ⟪g, u⟫]
  calc ∫ g, |⟪g, u⟫| ∂γ ≤ ∫ g, ((⟪g, u⟫ * ⟪g, u⟫) / (2 * ‖u‖) + ‖u‖ / 2) ∂γ :=
        integral_mono (integrable_inner_stdGaussian u).abs
          (((integrable_inner_mul_inner_stdGaussian u u).div_const _).add (integrable_const _))
          hpt
    _ = ‖u‖ := by
        rw [integral_add ((integrable_inner_mul_inner_stdGaussian u u).div_const _)
          (integrable_const _), integral_div, integral_inner_mul_inner_stdGaussian',
          real_inner_self_eq_norm_sq]
        simp only [integral_const, probReal_univ, one_smul]
        field_simp
        ring

/-- `E |⟪G, u⟫ ⟪G, v⟫| ≤ ‖u‖ ‖v‖`. -/
private lemma integral_abs_inner_mul_inner_le (u v : 𝔼) :
    ∫ g, |⟪g, u⟫ * ⟪g, v⟫| ∂γ ≤ ‖u‖ * ‖v‖ := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hpt : ∀ g : 𝔼, |⟪g, u⟫ * ⟪g, v⟫| ≤
      (‖v‖ ^ 2 * (⟪g, u⟫ * ⟪g, u⟫) + ‖u‖ ^ 2 * (⟪g, v⟫ * ⟪g, v⟫)) / (2 * (‖u‖ * ‖v‖)) := by
    intro g
    rw [le_div_iff₀ (by positivity), abs_mul]
    nlinarith [sq_nonneg (‖v‖ * |⟪g, u⟫| - ‖u‖ * |⟪g, v⟫|), sq_abs ⟪g, u⟫, sq_abs ⟪g, v⟫]
  have hi : Integrable (fun g : 𝔼 ↦ ‖v‖ ^ 2 * (⟪g, u⟫ * ⟪g, u⟫) +
      ‖u‖ ^ 2 * (⟪g, v⟫ * ⟪g, v⟫)) γ :=
    ((integrable_inner_mul_inner_stdGaussian u u).const_mul _).add
      ((integrable_inner_mul_inner_stdGaussian v v).const_mul _)
  calc ∫ g, |⟪g, u⟫ * ⟪g, v⟫| ∂γ ≤ ∫ g, (‖v‖ ^ 2 * (⟪g, u⟫ * ⟪g, u⟫) +
        ‖u‖ ^ 2 * (⟪g, v⟫ * ⟪g, v⟫)) / (2 * (‖u‖ * ‖v‖)) ∂γ :=
        integral_mono (integrable_inner_mul_inner_stdGaussian u v).abs (hi.div_const _) hpt
    _ = ‖u‖ * ‖v‖ := by
        rw [integral_div, integral_add ((integrable_inner_mul_inner_stdGaussian u u).const_mul _)
          ((integrable_inner_mul_inner_stdGaussian v v).const_mul _), integral_const_mul,
          integral_const_mul, integral_inner_mul_inner_stdGaussian',
          integral_inner_mul_inner_stdGaussian', real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq]
        field_simp
        ring

/-- `E |⟪G, u⟫ ⟪G, v⟫ - ⟪u, v⟫| ≤ 2 ‖u‖ ‖v‖`. -/
private lemma integral_abs_inner_mul_inner_sub_le (u v : 𝔼) :
    ∫ g, |⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫| ∂γ ≤ 2 * (‖u‖ * ‖v‖) := by
  have hi := (integrable_inner_mul_inner_stdGaussian u v).abs
  calc ∫ g, |⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫| ∂γ ≤ ∫ g, (|⟪g, u⟫ * ⟪g, v⟫| + |⟪u, v⟫|) ∂γ :=
        integral_mono ((integrable_inner_mul_inner_stdGaussian u v).sub
          (integrable_const _)).abs (hi.add (integrable_const _)) fun g ↦ abs_sub _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := by
        rw [integral_add hi (integrable_const _)]
        simp only [integral_const, probReal_univ, one_smul]
        exact add_le_add (integral_abs_inner_mul_inner_le u v) (abs_real_inner_le_norm u v)
    _ = _ := by ring


omit [Fintype ι] in
private lemma add_smul_sub_inv_smul {a : ℝ} (ha : a ≠ 0) (x z : 𝔼) :
    x + a • (z - a⁻¹ • x) = a • z := by
  rw [smul_sub, smul_smul, mul_inv_cancel₀ ha, one_smul, add_sub_cancel]

/-- The scalar multiplication `ℝ × F' → F'` as a bilinear map. -/
private noncomputable abbrev B₀ : ℝ →L[ℝ] F' →L[ℝ] F' := ContinuousLinearMap.lsmul ℝ ℝ

/-- The bilinear map `(T, f) ↦ (v ↦ T v • f)`. -/
private noncomputable abbrev B₁ : (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] F' →L[ℝ]
    (EuclideanSpace ℝ ι →L[ℝ] F') :=
  liftBil B₀

/-- The bilinear map `(T, f) ↦ (u ↦ v ↦ T u v • f)`. -/
private noncomputable abbrev B₂ :
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] F' →L[ℝ]
      (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] F') :=
  liftBil B₁

private lemma gaussianSmooth_eq_kint {H : 𝔼 → F'} {a : ℝ} (ha : a ≠ 0) :
    gaussianSmooth a H = kint B₀ stdGaussianDensity H a := by
  funext x
  rw [gaussianSmooth, integral_stdGaussian_eq _ (a⁻¹ • x)]
  simp [kint, add_smul_sub_inv_smul ha]

variable {H : EuclideanSpace ℝ ι → F'} {Λ : ℝ}

private lemma kint_dens1_apply (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) {a : ℝ} (ha : a ≠ 0)
    (x u : 𝔼) :
    kint B₁ dens1 H a x u = -∫ g, ⟪g, u⟫ • H (x + a • g) ∂γ := by
  rw [kint, ContinuousLinearMap.integral_apply
    (integrable_kernel _ continuous_dens1 norm_dens1_le hH hHb a _),
    integral_stdGaussian_eq _ (a⁻¹ • x), ← integral_neg]
  congr 1 with z
  simp [add_smul_sub_inv_smul ha, smul_smul]

private lemma kint_dens2_apply (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) {a : ℝ} (ha : a ≠ 0)
    (x u v : 𝔼) :
    kint (B₂) dens2 H a x u v =
      ∫ g, (⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫) • H (x + a • g) ∂γ := by
  have hi := integrable_kernel (B₂) continuous_dens2 norm_dens2_le hH hHb a
    (a⁻¹ • x)
  rw [kint, ContinuousLinearMap.integral_apply hi, ContinuousLinearMap.integral_apply
    (hi.apply_continuousLinearMap u), integral_stdGaussian_eq _ (a⁻¹ • x)]
  congr 1 with z
  simp [add_smul_sub_inv_smul ha, smul_smul]

private lemma norm_kint_dens1_le (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) {a : ℝ} (ha : a ≠ 0)
    (x : 𝔼) : ‖kint B₁ dens1 H a x‖ ≤ Λ := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hHb 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hΛ fun u ↦ ?_
  rw [kint_dens1_apply hH hHb ha, norm_neg]
  calc ‖∫ g, ⟪g, u⟫ • H (x + a • g) ∂γ‖ ≤ ∫ g, |⟪g, u⟫| * Λ ∂γ :=
        norm_integral_le_of_norm_le ((integrable_inner_stdGaussian u).abs.mul_const Λ)
          (ae_of_all _ fun g ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hHb _) (abs_nonneg _))
    _ = (∫ g, |⟪g, u⟫| ∂γ) * Λ := integral_mul_const _ _
    _ ≤ ‖u‖ * Λ := mul_le_mul_of_nonneg_right (integral_abs_inner_le u) hΛ
    _ = Λ * ‖u‖ := mul_comm _ _

private lemma norm_kint_dens2_le (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) {a : ℝ} (ha : a ≠ 0)
    (x : 𝔼) : ‖kint (B₂) dens2 H a x‖ ≤ 2 * Λ := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hHb 0)
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
  rw [kint_dens2_apply hH hHb ha]
  have hi : Integrable (fun g : 𝔼 ↦ |⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫|) γ :=
    ((integrable_inner_mul_inner_stdGaussian u v).sub (integrable_const _)).abs
  calc ‖∫ g, (⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫) • H (x + a • g) ∂γ‖
      ≤ ∫ g, |⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫| * Λ ∂γ :=
        norm_integral_le_of_norm_le (hi.mul_const Λ)
          (ae_of_all _ fun g ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hHb _) (abs_nonneg _))
    _ = (∫ g, |⟪g, u⟫ * ⟪g, v⟫ - ⟪u, v⟫| ∂γ) * Λ := integral_mul_const _ _
    _ ≤ (2 * (‖u‖ * ‖v‖)) * Λ :=
        mul_le_mul_of_nonneg_right (integral_abs_inner_mul_inner_sub_le u v) hΛ
    _ = 2 * Λ * ‖u‖ * ‖v‖ := by ring

/-- The two kernel derivatives of `T_a H`, `x ↦ -a⁻¹ K₁(x)` and `x ↦ a⁻² K₂(x)`. -/
private lemma hasFDerivAt_gaussianSmooth_kint (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) {a : ℝ}
    (ha : a ≠ 0) (x : 𝔼) :
    HasFDerivAt (gaussianSmooth a H) (-(a⁻¹) • kint B₁ dens1 H a x) x := by
  rw [gaussianSmooth_eq_kint ha]
  exact hasFDerivAt_kint B₀ hasFDerivAt_dens continuous_dens1 norm_dens_le norm_dens1_le hH hHb
    a x

private lemma hasFDerivAt_kint_dens1 (hH : Continuous H) (hHb : ∀ z, ‖H z‖ ≤ Λ) (a : ℝ) (x : 𝔼) :
    HasFDerivAt (fun x ↦ -(a⁻¹) • kint B₁ dens1 H a x)
      (-(a⁻¹) • (-(a⁻¹) • kint (B₂) dens2 H a x)) x :=
  (hasFDerivAt_kint (ι := ι) (B₁ (F' := F')) hasFDerivAt_dens1 continuous_dens2 norm_dens1_le
    norm_dens2_le hH hHb a x).const_smul (-(a⁻¹))

omit [NormedSpace ℝ F'] in
private lemma integrable_of_bounded {f : 𝔼 → F'} (hf : Continuous f) {C : ℝ} (h : ∀ g, ‖f g‖ ≤ C) :
    Integrable f γ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ h)

private lemma inner_gaussianSmooth_apply_apply {H : 𝔼 → 𝔼 →L[ℝ] 𝔼} (hH : Continuous H) {Λ : ℝ}
    (hHb : ∀ z, ‖H z‖ ≤ Λ) (a : ℝ) (x v w : 𝔼) :
    ⟪gaussianSmooth a H x v, w⟫ = ∫ g, ⟪H (x + a • g) v, w⟫ ∂γ := by
  have hi : Integrable (fun g : 𝔼 ↦ H (x + a • g)) γ :=
    integrable_of_bounded (hH.comp (by fun_prop)) fun g ↦ hHb _
  rw [gaussianSmooth, ContinuousLinearMap.integral_apply hi, real_inner_comm,
    ← integral_inner (hi.apply_continuousLinearMap v)]
  simp_rw [real_inner_comm w]

/-- `E ‖G‖ ≤ √|ι|`. -/
private lemma integral_norm_le_sqrt_card : ∫ g, ‖g‖ ∂γ ≤ √(Fintype.card ι) := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h0
    have hz : ∀ g : 𝔼, ‖g‖ = 0 := fun g ↦ by rw [Subsingleton.elim g 0, norm_zero]
    simp [hz]
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 < √d := Real.sqrt_pos.2 (by simp [d, hpos])
  have hsq : ∫ g, ‖g‖ ^ 2 ∂γ = d := by
    have e : ∀ g : 𝔼, ‖g‖ ^ 2 = ∑ i, ⟪g, EuclideanSpace.basisFun ι ℝ i⟫ *
        ⟪g, EuclideanSpace.basisFun ι ℝ i⟫ := fun g ↦ by
      rw [← real_inner_self_eq_norm_sq, ← (EuclideanSpace.basisFun ι ℝ).sum_inner_mul_inner g g]
      simp_rw [real_inner_comm g (EuclideanSpace.basisFun ι ℝ _)]
    simp_rw [e]
    rw [integral_finsetSum _ fun i _ ↦ integrable_inner_mul_inner_stdGaussian _ _]
    simp_rw [integral_inner_mul_inner_stdGaussian', real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun ι ℝ).orthonormal.1, one_pow]
    simp [d]
  have hpt : ∀ g : 𝔼, ‖g‖ ≤ ‖g‖ ^ 2 / (2 * √d) + √d / 2 := fun g ↦ by
    rw [div_add_div _ _ (by positivity) (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖g‖ - √d)]
  calc ∫ g, ‖g‖ ∂γ ≤ ∫ g, (‖g‖ ^ 2 / (2 * √d) + √d / 2) ∂γ :=
        integral_mono (by simpa using integrable_norm_pow_stdGaussian (ι := ι) 1)
          (((integrable_norm_pow_stdGaussian 2).div_const _).add (integrable_const _)) hpt
    _ = √d := by
        rw [integral_add ((integrable_norm_pow_stdGaussian 2).div_const _) (integrable_const _),
          integral_div, hsq]
        simp only [integral_const, probReal_univ, one_smul]
        have hd2 : √d * √d = d := Real.mul_self_sqrt (by positivity)
        have : d / (2 * √d) = √d / 2 := by
          rw [div_eq_div_iff (by positivity) (by norm_num)]
          nlinarith [hd2]
        linarith

end MollifyAux

namespace IsConvexPotential

variable {V : EuclideanSpace ℝ ι → ℝ} {κ Λ : ℝ}

open MollifyAux in
/-- The mollified drift is a smooth drift with curvature in `[κ, Λ]`, `‖D²b_a‖ ≤ Λ/a`, and
`‖D³b_a‖ ≤ 2Λ/a²`. -/
theorem isSmoothDrift_mollifiedDrift (hV : IsConvexPotential V κ Λ) {a : ℝ} (ha : 0 < a) :
    IsSmoothDrift (mollifiedDrift V a) κ Λ (Λ / a) (2 * Λ / a ^ 2) := by
  have hg := contDiff_gradient (n := 1) hV.contDiff
  have hHc : Continuous (fderiv ℝ (gradient V)) := hg.continuous_fderiv one_ne_zero
  have hHb := hV.norm_fderiv_gradient_le
  have hb1 : ∀ x, HasFDerivAt (mollifiedDrift V a) (gaussianSmooth a (fderiv ℝ (gradient V)) x) x :=
    hasFDerivAt_gaussianSmooth (hg.differentiable one_ne_zero) hHb hHc a
  have hS1 := hasFDerivAt_gaussianSmooth_kint hHc hHb ha.ne'
  have hS2 := hasFDerivAt_kint_dens1 hHc hHb a
  have hS2c := ((continuous_kint (B₂) continuous_dens2 norm_dens2_le hHc hHb
    a).const_smul (-(a⁻¹))).const_smul (-(a⁻¹))
  have e1 := funext fun x ↦ (hb1 x).fderiv
  have e2 := funext fun x ↦ (hS1 x).fderiv
  have e3 := funext fun x ↦ (hS2 x).fderiv
  have hbd : ∀ x v, ‖⟪fderiv ℝ (gradient V) x v, v⟫‖ ≤ Λ * ‖v‖ * ‖v‖ := fun x v ↦
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((fderiv ℝ (gradient V) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hHb x) (norm_nonneg _))) (norm_nonneg _))
  have hi : ∀ x v, Integrable (fun g ↦ ⟪fderiv ℝ (gradient V) (x + a • g) v, v⟫)
      (stdGaussian (EuclideanSpace ℝ ι)) := fun x v ↦
    integrable_of_bounded (by fun_prop) fun g ↦ hbd _ v
  refine ⟨?_, hV.curv_nonneg, hV.curv_le, fun x v w ↦ ?_, fun x v ↦ ?_, fun x v ↦ ?_,
    fun x ↦ ?_, fun x ↦ ?_⟩
  · refine contDiff_succ_iff_hasFDerivAt (n := 2).2 ⟨_, ?_, hb1⟩
    refine contDiff_succ_iff_hasFDerivAt (n := 1).2 ⟨_, ?_, hS1⟩
    exact contDiff_succ_iff_hasFDerivAt (n := 0).2 ⟨_, contDiff_zero.2 hS2c, hS2⟩
  · rw [e1, inner_gaussianSmooth_apply_apply hHc hHb, real_inner_comm,
      inner_gaussianSmooth_apply_apply hHc hHb]
    exact integral_congr_ae (ae_of_all _ fun g ↦ by
      simp only
      rw [real_inner_comm, inner_fderiv_gradient_comm hV.contDiff, real_inner_comm])
  · rw [e1, inner_gaussianSmooth_apply_apply hHc hHb]
    calc κ * ‖v‖ ^ 2 = ∫ _g, κ * ‖v‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) := by simp
      _ ≤ _ := integral_mono (integrable_const _) (hi x v) fun g ↦ hV.hessian_lower _ v
  · rw [e1, inner_gaussianSmooth_apply_apply hHc hHb]
    calc _ ≤ ∫ _g, Λ * ‖v‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι)) :=
          integral_mono (hi x v) (integrable_const _) fun g ↦ hV.hessian_upper _ v
      _ = Λ * ‖v‖ ^ 2 := by simp
  · rw [norm_iteratedFDeriv_two_eq, e1, e2, norm_smul, norm_neg, Real.norm_eq_abs, abs_inv,
      abs_of_pos ha, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_kint_dens1_le hHc hHb ha.ne' x) (by positivity)
  · rw [norm_iteratedFDeriv_three_eq, e1, e2, e3, norm_smul, norm_smul, norm_neg,
      Real.norm_eq_abs, abs_inv, abs_of_pos ha]
    calc a⁻¹ * (a⁻¹ * ‖kint (B₂) dens2 (fderiv ℝ (gradient V)) a x‖)
        ≤ a⁻¹ * (a⁻¹ * (2 * Λ)) := by
          gcongr
          exact norm_kint_dens2_le hHc hHb ha.ne' x
      _ = 2 * Λ / a ^ 2 := by field_simp

/-- `‖b_a(x) - ∇V(x)‖ ≤ Λ a √|ι|`. -/
theorem norm_mollifiedDrift_sub_le (hV : IsConvexPotential V κ Λ) {a : ℝ} (ha : 0 ≤ a)
    (x : EuclideanSpace ℝ ι) :
    ‖mollifiedDrift V a x - gradient V x‖ ≤ Λ * a * √(Fintype.card ι) := by
  have hΛ : 0 ≤ Λ := hV.curv_nonneg.trans hV.curv_le
  have hd := (contDiff_gradient (n := 1) hV.contDiff).differentiable one_ne_zero
  have hlip := norm_sub_le_of_norm_fderiv_le hd hV.norm_fderiv_gradient_le
  have hi := integrable_comp_add_smul_stdGaussian hlip x a
  have e : mollifiedDrift V a x - gradient V x =
      ∫ g, (gradient V (x + a • g) - gradient V x) ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul]
    rfl
  rw [e]
  calc ‖∫ g, (gradient V (x + a • g) - gradient V x) ∂(stdGaussian (EuclideanSpace ℝ ι))‖
      ≤ ∫ g, Λ * a * ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ ι)) :=
        norm_integral_le_of_norm_le ((by simpa using integrable_norm_pow_stdGaussian (ι := ι) 1 :
          Integrable (fun g : EuclideanSpace ℝ ι ↦ ‖g‖) _).const_mul _)
          (ae_of_all _ fun g ↦ by
            refine (hlip _ _).trans (le_of_eq ?_)
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ha, mul_assoc])
    _ = Λ * a * ∫ g, ‖g‖ ∂(stdGaussian (EuclideanSpace ℝ ι)) := integral_const_mul _ _
    _ ≤ Λ * a * √(Fintype.card ι) :=
        mul_le_mul_of_nonneg_left MollifyAux.integral_norm_le_sqrt_card (by positivity)

end IsConvexPotential

end LogConcave

end ProbabilityTheory
