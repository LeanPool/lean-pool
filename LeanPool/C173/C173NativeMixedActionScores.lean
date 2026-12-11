/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173NativeMixedActionEnvelope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FunProp

/-! # Literal linear and quadratic coefficients of the affine B5 action -/
@[expose] public section
noncomputable section

open MeasureTheory Set Finset
open scoped NNReal BigOperators

namespace C173.Call47
open Pathwise Call46

variable {ι : Type*} [Fintype ι]

/-- Signed affine change of the matrix at a scalar parameter displacement. -/
def affineStiffness (K D : ι → ι → ℝ) (s : ℝ) : ι → ι → ℝ :=
  fun i j ↦ K i j + s * D i j

/-- The force in a direction consisting of a signed matrix shift and a
signed change of the common onsite quartic coefficient. -/
def mixedDirectionalForce (D : ι → ι → ℝ) (du : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, D i j * z j) + du * (z i)^3

/-- Directional derivative coefficient of the exact B5 action, before the
partition-function ratio. The force term includes both the baseline and
the current signed perturbing force. -/
def mixedActionLinearScore (K₀ K D : ι → ι → ℝ) (T u du H : ℝ)
    (x : ℝ → ι → ℝ) : ℝ :=
  -(quarticPotential (fun _ ↦ du) 0 D (x 0) +
    quarticPotential (fun _ ↦ du) 0 D (x H))/(2*T) +
    H*(∑ i, D i i)/2 + (3*du/2)*(∫ t in 0..H, radiusSq (x t)) -
    (∫ t in 0..H, ∑ i, mixedDirectionalForce D du (x t) i *
      (quarticForce K₀ 0 0 (x t) i + extraForce K₀ K u (x t) i))/(2*T)

/-- With fixed coefficients the linear action score is measurable in the state path. -/
theorem measurable_mixedActionLinearScore {H : ℝ} (hH : 0 ≤ H)
    (K₀ K D : ι → ι → ℝ) (T u du : ℝ) :
    Measurable (fun p : StatePath ι H ↦
      mixedActionLinearScore K₀ K D T u du H (extendPath hH p)) := by
  have hW : Continuous (quarticPotential (fun _ : ι ↦ du) 0 D) := by
    unfold quarticPotential
    fun_prop
  have he (t : ℝ) : Continuous (fun p : StatePath ι H ↦ extendPath hH p t) :=
    continuous_eval_const (projIcc 0 H hH t)
  have hMass : Continuous (radiusSq : (ι → ℝ) → ℝ) := by unfold radiusSq; fun_prop
  have hProd : Continuous (fun x : ι → ℝ ↦ ∑ i, mixedDirectionalForce D du x i *
      (quarticForce K₀ 0 0 x i + extraForce K₀ K u x i)) := by
    unfold mixedDirectionalForce quarticForce extraForce Call33.deltaForce
    fun_prop
  have hEndpoint := (hW.comp (he 0)).measurable.add (hW.comp (he H)).measurable
  have hRadius := (measurable_extendPath_integral hH hMass).const_mul (3 * du / 2)
  have hForce := (measurable_extendPath_integral hH hProd).div_const (2 * T)
  exact (((hEndpoint.neg.div_const (2 * T)).add measurable_const).add hRadius).sub hForce

/-- Coefficient of squared affine displacement, not the second derivative.
The latter is twice this term. -/
def mixedActionQuadraticScore (D : ι → ι → ℝ) (T du H : ℝ) (x : ℝ → ι → ℝ) : ℝ :=
  -(∫ t in 0..H, ∑ i, (mixedDirectionalForce D du (x t) i)^2)/(4*T)

private theorem quarticPotential_affine (K D : ι → ι → ℝ) (u du s : ℝ) (x : ι → ℝ) :
    quarticPotential (fun _ ↦ u+s*du) 0 (affineStiffness K D s) x =
      quarticPotential (fun _ ↦ u) 0 K x + s * quarticPotential (fun _ ↦ du) 0 D x := by
  have hk : (∑ i, ∑ j, affineStiffness K D s i j*x i*x j) =
      (∑ i, ∑ j, K i j*x i*x j) + s*(∑ i, ∑ j, D i j*x i*x j) := by
    simp only [affineStiffness, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have hu : (∑ i, (u+s*du)*x i^4) = (∑ i, u*x i^4) + s*(∑ i, du*x i^4) := by
    simp only [add_mul, sum_add_distrib, mul_sum, mul_assoc]
  simp only [quarticPotential, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, hk, hu]
  ring

private theorem extraForce_affine (K₀ K D : ι → ι → ℝ) (u du s : ℝ)
    (x : ι → ℝ) (i : ι) :
    extraForce K₀ (affineStiffness K D s) (u+s*du) x i =
      extraForce K₀ K u x i + s * mixedDirectionalForce D du x i := by
  have h (j : ι) : affineStiffness K D s i j - K₀ i j = (K i j-K₀ i j)+s*D i j := by
    unfold affineStiffness
    ring
  simp only [extraForce, Call33.deltaForce, mixedDirectionalForce, h, add_mul,
    sum_add_distrib, mul_add, mul_sum, mul_assoc]
  ring

/-- Exact second-degree variation of the **printed** unrestricted action
along any signed affine stiffness/quartic direction. This algebra does
not assign a Gibbs law to parameter values outside the physical half-box. -/
theorem mixedFullAction_affine_exact {H : ℝ} (hH : 0 ≤ H) (p : StatePath ι H)
    (K₀ K D : ι → ι → ℝ) {T : ℝ} (hT : 0 < T) (u du s : ℝ) :
    let x := extendPath hH p
    mixedFullAction K₀ (affineStiffness K D s) T (u+s*du) H x =
      mixedFullAction K₀ K T u H x + s * mixedActionLinearScore K₀ K D T u du H x +
        s^2 * mixedActionQuadraticScore D T du H x := by
  let x := extendPath hH p
  let U (t : ℝ) (i : ι) := extraForce K₀ K u (x t) i
  let V (t : ℝ) (i : ι) := mixedDirectionalForce D du (x t) i
  let F (t : ℝ) (i : ι) := quarticForce K₀ 0 0 (x t) i
  let A (t : ℝ) := ∑ i, U t i * F t i
  let B (t : ℝ) := ∑ i, V t i * F t i
  let C (t : ℝ) := ∑ i, (U t i)^2
  let E (t : ℝ) := ∑ i, V t i * U t i
  let L (t : ℝ) := ∑ i, (V t i)^2
  have hx : Continuous x := (map_continuous p).comp continuous_projIcc
  have hU (i : ι) : Continuous (fun t ↦ U t i) := by
    have h : Continuous (fun z : ι → ℝ ↦ extraForce K₀ K u z i) := by
      unfold extraForce Call33.deltaForce
      fun_prop
    exact h.comp hx
  have hV (i : ι) : Continuous (fun t ↦ V t i) := by
    have h : Continuous (fun z : ι → ℝ ↦ mixedDirectionalForce D du z i) := by
      unfold mixedDirectionalForce
      fun_prop
    exact h.comp hx
  have hF (i : ι) : Continuous (fun t ↦ F t i) :=
    ((continuous_apply i).comp (continuous_quarticForce K₀ 0 0)).comp hx
  have hi (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 H :=
    hf.intervalIntegrable _ _
  have hA : IntervalIntegrable A volume 0 H :=
    hi A (continuous_finsetSum _ (fun i _ ↦ (hU i).mul (hF i)))
  have hB : IntervalIntegrable B volume 0 H :=
    hi B (continuous_finsetSum _ (fun i _ ↦ (hV i).mul (hF i)))
  have hC : IntervalIntegrable C volume 0 H :=
    hi C (continuous_finsetSum _ (fun i _ ↦ (hU i).pow 2))
  have hE : IntervalIntegrable E volume 0 H :=
    hi E (continuous_finsetSum _ (fun i _ ↦ (hV i).mul (hU i)))
  have hL : IntervalIntegrable L volume 0 H :=
    hi L (continuous_finsetSum _ (fun i _ ↦ (hV i).pow 2))
  have hTrace : (∑ i, (affineStiffness K D s i i-K₀ i i)) =
      (∑ i, (K i i-K₀ i i)) + s*(∑ i, D i i) := by
    have h (i : ι) : affineStiffness K D s i i-K₀ i i = (K i i-K₀ i i)+s*D i i := by
      unfold affineStiffness
      ring
    simp only [h, sum_add_distrib, mul_sum]
  have hAF :
      (∫ t in 0..H, ∑ i, extraForce K₀ (affineStiffness K D s) (u+s*du) (x t) i * F t i) =
      (∫ t in 0..H, A t) + s*(∫ t in 0..H, B t) := by
    have h (t : ℝ) :
        (∑ i, extraForce K₀ (affineStiffness K D s) (u+s*du) (x t) i * F t i) =
        A t+s*B t := by
      simp only [extraForce_affine, A, B, U, V, add_mul, sum_add_distrib, mul_sum, mul_assoc]
    simp_rw [h]
    have hBs : IntervalIntegrable (fun t ↦ s*B t) volume 0 H := hB.const_mul s
    rw [intervalIntegral.integral_add hA hBs, intervalIntegral.integral_const_mul]
  have hCF :
      (∫ t in 0..H, ∑ i, (extraForce K₀ (affineStiffness K D s) (u+s*du) (x t) i)^2) =
      (∫ t in 0..H, C t) + (2*s)*(∫ t in 0..H, E t) + s^2*(∫ t in 0..H, L t) := by
    have h (t : ℝ) :
        (∑ i, (extraForce K₀ (affineStiffness K D s) (u+s*du) (x t) i)^2) =
        C t+(2*s)*E t+s^2*L t := by
      simp only [extraForce_affine, C, E, L, U, V, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      ring
    simp_rw [h]
    have hEs : IntervalIntegrable (fun t ↦ (2*s)*E t) volume 0 H := hE.const_mul (2*s)
    have hLs : IntervalIntegrable (fun t ↦ s^2*L t) volume 0 H := hL.const_mul (s^2)
    have hSum : IntervalIntegrable (fun t ↦ C t+(2*s)*E t) volume 0 H := hC.add hEs
    rw [intervalIntegral.integral_add hSum hLs, intervalIntegral.integral_add hC hEs,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hM :
      (∫ t in 0..H, ∑ i, V t i * (F t i+U t i)) =
      (∫ t in 0..H, B t) + (∫ t in 0..H, E t) := by
    have h (t : ℝ) : (∑ i, V t i * (F t i+U t i)) = B t + E t := by
      simp only [B, E, mul_add, sum_add_distrib]
    simp_rw [h]
    exact intervalIntegral.integral_add hB hE
  change mixedFullAction K₀ (affineStiffness K D s) T (u+s*du) H x =
      mixedFullAction K₀ K T u H x + s * mixedActionLinearScore K₀ K D T u du H x +
        s^2 * mixedActionQuadraticScore D T du H x
  simp only [mixedFullAction, mixedActionLinearScore, mixedActionQuadraticScore]
  change -((quarticPotential (fun _ ↦ u+s*du) 0 (affineStiffness K D s) (x 0) -
        quarticPotential 0 0 K₀ (x 0)) +
      (quarticPotential (fun _ ↦ u+s*du) 0 (affineStiffness K D s) (x H) -
        quarticPotential 0 0 K₀ (x H)))/(2*T) +
      H*(∑ i, (affineStiffness K D s i i-K₀ i i))/2 +
      (3*(u+s*du)/2)*(∫ t in 0..H, radiusSq (x t)) -
      (∫ t in 0..H, ∑ i, extraForce K₀ (affineStiffness K D s) (u+s*du) (x t) i * F t i)/(2*T) -
      (∫ t in 0..H, ∑ i, (extraForce K₀ (affineStiffness K D s) (u+s*du) (x t) i)^2)/(4*T) = _
  rw [quarticPotential_affine K D u du s (x 0), quarticPotential_affine K D u du s (x H),
    hTrace, hAF, hCF]
  change _ = -((quarticPotential (fun _ ↦ u) 0 K (x 0)-quarticPotential 0 0 K₀ (x 0)) +
      (quarticPotential (fun _ ↦ u) 0 K (x H)-quarticPotential 0 0 K₀ (x H)))/(2*T) +
    H*(∑ i, (K i i-K₀ i i))/2 + (3*u/2)*(∫ t in 0..H, radiusSq (x t)) -
    (∫ t in 0..H, A t)/(2*T) - (∫ t in 0..H, C t)/(4*T) +
    s*(-(quarticPotential (fun _ ↦ du) 0 D (x 0)+
      quarticPotential (fun _ ↦ du) 0 D (x H))/(2*T) + H*(∑ i, D i i)/2 +
      (3*du/2)*(∫ t in 0..H, radiusSq (x t)) - (∫ t in 0..H, ∑ i, V t i * (F t i+U t i))/(2*T)) +
    s^2*(-(∫ t in 0..H, L t)/(4*T))
  rw [hM]
  field_simp [hT.ne']
  ring

end C173.Call47
