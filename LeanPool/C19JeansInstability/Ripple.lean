/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/
module

public import LeanPool.C19JeansInstability.Background

/-! # Live force on a density ripple -/
@[expose] public section
namespace C19Jeans

open BigOperators C19Core.CoarseGraining LeanDirac Complex
noncomputable section

variable {Site : Type}

/-- A real spatial profile, with the factor of two in the native ruler stencil. -/
def SpatialMode (g : C19Lattice Site) (k : ℝ) (φ : Site → ℝ) : Prop :=
  ∀ i, spectralRulerForce g (fun j => (φ j : ℂ)) i = ((-2*k : ℝ) : ℂ) * φ i

theorem stencil_scale (g : C19Lattice Site) (z : ℂ) (f : Site → ℂ) (i : Site) :
    spectralRulerForce g (fun j => z * f j) i = z * spectralRulerForce g f i := by
  simp only [spectralRulerForce, Complex.real_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem mode_scale {g : C19Lattice Site} {k : ℝ} {φ : Site → ℝ}
    (hm : SpatialMode g k φ) (z : ℂ) (i : Site) :
    spectralRulerForce g (fun j => z * (φ j : ℂ)) i = (-2 * (k : ℂ)) * z * φ i := by
  rw [stencil_scale, hm i]
  push_cast
  ring

theorem population_real_mode (p : ℝ) (u : ℂ) (v : ℝ) :
    populationVariation (p : ℂ) (u * (v : ℂ)) = 2 * p * u.re * v := by
  simp [populationVariation, Complex.mul_re, Complex.mul_im]
  ring

theorem real_population (p : ℝ) : normSq (p : ℂ) = p ^ 2 := by
  simp [normSq_apply, pow_two]

theorem area_mode {g : C19Lattice Site} {k : ℝ} {φ : Site → ℝ}
    (hm : SpatialMode g k φ) (c p : ℝ) (v u : ℂ) (i : Site) :
    areaVariation g (fun _ => (c : ℂ)) (fun _ => (p : ℂ))
      (fun j => v * (φ j : ℂ)) (fun j => u * (φ j : ℂ)) i =
    (c : ℂ) * ((-2 * (k : ℂ)) * ((p : ℂ) * v + (c : ℂ) * u) * φ i) := by
  have hc : (fun _ : Site => (c : ℂ)) * (fun _ => (p : ℂ)) = fun _ => (c : ℂ) * p := rfl
  have hd : (fun j : Site => v * (φ j : ℂ)) * (fun _ => (p : ℂ)) +
      (fun _ => (c : ℂ)) * (fun j => u * (φ j : ℂ)) =
      fun j => ((p : ℂ) * v + (c : ℂ) * u) * φ j := by
    funext j
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  simp only [areaVariation, hc, stencil_const, mul_zero, zero_add, hd, mode_scale hm]
  have hc' : star (c : ℂ) = c := by
    apply Complex.ext <;> simp
  rw [hc']

@[simp] theorem population_zero : populationVariation 0 0 = 0 := by
  simp [populationVariation]

/-- Spatial coefficients after the carrier term has been removed from the matter row. -/
def gamma : ℝ := 2 / 361

/-- Matter stiffness multiplying the C19 spatial symbol. -/
def matterSpatial (b k : ℝ) : ℝ := gamma * b * k
/-- Combined native spring and occupied-field stiffness in the regulator row. -/
def chiSpatial (b k : ℝ) : ℝ := (2 + gamma * occupation b) * k
/-- Onsite radial regulator stiffness from the derivative of the bare well. -/
def chiRadial (b : ℝ) : ℝ := 2 * b * wellSlope b
/-- Reciprocal radial coupling from the population and area forces. -/
def realMix (b k : ℝ) : ℝ := matterAmplitude b * chiAmplitude b * (2 + gamma*k)
/-- Reciprocal angular coupling from the area force. -/
def phaseMix (b k : ℝ) : ℝ := matterAmplitude b * chiAmplitude b * (gamma*k)

/-- First variation of the matter force before subtracting the carrier contribution. -/
def psiRippleForce (b k : ℝ) (u v : ℂ) : ℂ :=
  -((restRate b + matterSpatial b k : ℝ) : ℂ) * u -
    ((2 * occupation b * u.re + realMix b k * v.re : ℝ) : ℂ) -
    (phaseMix b k : ℂ) * (v.im : ℝ) * I

/-- First variation of the regulator force on the same spatial profile. -/
def chiRippleForce (b k : ℝ) (u v : ℂ) : ℂ :=
  -(chiSpatial b k : ℂ) * v -
    ((chiRadial b * v.re + realMix b k * u.re : ℝ) : ℂ) -
    (phaseMix b k : ℂ) * (u.im : ℝ) * I

/-- Exact live tangent of the matter force at the occupied orbit's rotating origin. -/
theorem psi_variation_mode {g : C19Lattice Site} {k b : ℝ} {φ : Site → ℝ}
    (hb : Background b) (hm : SpatialMode g k φ) (u v : ℂ) (i : Site) :
    psiForceVariation g (fun _ => (matterAmplitude b : ℂ)) (fun _ => (chiAmplitude b : ℂ))
      (fun _ => 0) (fun j => u * (φ j : ℂ)) (fun j => v * (φ j : ℂ)) (fun _ => 0) i =
      psiRippleForce b k u v * φ i := by
  have hv : v = (v.re : ℂ) + (v.im : ℂ)*I := by apply Complex.ext <;> simp
  have hp : (matterAmplitude b : ℂ)^2 = (occupation b : ℂ) := by exact_mod_cast matter_sq hb
  have hc : (chiAmplitude b : ℂ)^2 = (b : ℂ) := by exact_mod_cast chi_sq hb
  unfold psiForceVariation psiRippleForce matterSpatial realMix phaseMix restRate gamma
  simp only [real_population, matter_sq hb, chi_sq hb, map_zero,
    population_real_mode, population_zero, add_zero, area_mode hm]
  have hz : areaVariation g (fun _ => 0) (fun _ => (matterAmplitude b : ℂ))
      (fun _ => 0) (fun j => u * (φ j : ℂ)) i = 0 := by
    simp [areaVariation]
  rw [hz, add_zero]
  push_cast
  linear_combination (norm := ring) -2*(u.re:ℂ)*(φ i:ℂ)*hp -2*(k:ℂ)*u*(φ i:ℂ)/361*hc -
    2*(matterAmplitude b:ℂ)*(chiAmplitude b:ℂ)*(k:ℂ)*(φ i:ℂ)/361*hv

/-- Exact live tangent of the regulator force, including its own spring and area response. -/
theorem chi_variation_mode {g : C19Lattice Site} {k b : ℝ} {φ : Site → ℝ}
    (hb : Background b) (hm : SpatialMode g k φ) (u v : ℂ) (i : Site) :
    chiForceVariation g (fun _ => (matterAmplitude b : ℂ)) (fun _ => (chiAmplitude b : ℂ))
      (fun _ => 0) (fun j => u * (φ j : ℂ)) (fun j => v * (φ j : ℂ)) (fun _ => 0) i =
      chiRippleForce b k u v * φ i := by
  have hu : u = (u.re : ℂ) + (u.im : ℂ)*I := by apply Complex.ext <;> simp
  have hp : (matterAmplitude b : ℂ)^2 = (occupation b : ℂ) := by exact_mod_cast matter_sq hb
  have hc : (chiAmplitude b : ℂ)^2 = (b : ℂ) := by exact_mod_cast chi_sq hb
  unfold chiForceVariation chiRippleForce chiSpatial chiRadial realMix phaseMix gamma
  simp only [real_population, matter_sq hb, chi_sq hb, normSq_zero, add_zero,
    population_real_mode, population_zero, mode_scale hm, area_mode hm]
  have hzero : occupation b + calibrationWell b = 0 := by simp [occupation]
  rw [hzero]
  push_cast
  linear_combination (norm := ring) -2*(k:ℂ)*v*(φ i:ℂ)/361*hp -
    2*(wellSlope b:ℂ)*(v.re:ℂ)*(φ i:ℂ)*hc -
    2*(matterAmplitude b:ℂ)*(chiAmplitude b:ℂ)*(k:ℂ)*(φ i:ℂ)/361*hu

end
end C19Jeans
