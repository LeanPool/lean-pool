/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.C173.C173StaticEq30StrongContrast
public import LeanPool.C173.C173StaticHermiteNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The fourth normalized coefficient is the harmonic-centered native
D9 bracket and exactly the printed Hermite profile. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal BigOperators

namespace C173.StaticEq30

open Call38 (PairGraph Site pairStiffness)
open SpringProfile (staticFactor staticH2Weight staticH4Weight staticHermiteContrast)

/-- The exact physical normalization of the scalar initial observation. -/
def standardObservation (α T y : ℝ) : ℝ := y / Real.sqrt (16*T/α)

/-- Fourth numerator jet minus its actual common harmonic expectation. -/
def centeredFourthContrast (α κ T y : ℝ) : ℝ := nativeCenteredFourth α κ T y

/-- Standard normality under exactly the reference used for the centered
coefficient and the root norm. -/
theorem standardObservation_hasLaw {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    HasLaw (standardObservation α T) (gaussianReal 0 1)
      (gaussianReal 0 (Real.toNNReal (16*T/α))) := by
  let v := 16*T/α
  have hv : 0 < v := by dsimp [v]; positivity
  let c := (Real.sqrt v)⁻¹
  have hs : HasLaw (fun x : ℝ ↦ c*x) (gaussianReal 0 1) (gaussianReal 0 v.toNNReal) := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, Real.coe_toNNReal _ hv.le,
      c, inv_pow, Real.sq_sqrt hv.le]
    exact inv_mul_cancel₀ hv.ne'
  have he : standardObservation α T = fun x : ℝ ↦ c*x := by
    funext x
    unfold standardObservation c v
    rw [div_eq_mul_inv, mul_comm]
  rw [he]
  exact hs

private theorem m_hasLaw {α T : ℝ} (hα : 0 < α) (hT : 0 < T) :
    HasLaw (fun y : ℝ ↦ y/16) (gaussianReal 0 (Real.toNNReal (T/(16*α))))
      (gaussianReal 0 (Real.toNNReal (16*T/α))) := by
  have he : (fun y : ℝ ↦ y/16) = fun y : ℝ ↦ (1/16)*y := by
    funext y
    ring
  rw [he]
  refine ⟨by fun_prop, ?_⟩
  rw [gaussianReal_map_const_mul, mul_zero]
  congr 1
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (by positivity :
    0 ≤ 16*T/α), Real.coe_toNNReal _ (by positivity : 0 ≤ T/(16*α))]
  field_simp [hα.ne']

private theorem gaussianReal_even_integrable (v : ℝ≥0) (n : ℕ) :
    Integrable (fun m : ℝ ↦ m^(2*n)) (gaussianReal 0 v) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := v)
    (↑(2*n : ℕ)) (ENNReal.natCast_ne_top _)).integrable_norm_pow'
  simpa only [id_eq, Real.norm_eq_abs, pow_mul, sq_abs] using h

private theorem raw_centered {α κ T y : ℝ} (hα : 0 < α) (hT : 0 < T) :
    centeredFourthContrast α κ T y =
      let b := initialCovA α κ T
      let d := doubledEdgeWeight α κ T
      let v := T/(16*α)
      let m := y/16
      (192*(24:ℝ)^4)/(24*(4*T)^4) * (b^6*(m^4-3*v^2)+6*b^5*d*(m^2-v)) := by
  let v := T/(16*α)
  have hv : 0 ≤ v := by dsimp [v]; positivity
  let Q := gaussianReal 0 (Real.toNNReal (16*T/α))
  let V := gaussianReal 0 v.toNNReal
  let m (y : ℝ) := y/16
  let b := initialCovA α κ T
  let d := doubledEdgeWeight α κ T
  have hl : HasLaw m V Q := m_hasLaw hα hT
  have h₂ : Integrable (fun x : ℝ ↦ x^2) V :=
    gaussianReal_even_integrable v.toNNReal 1
  have h₄ : Integrable (fun x : ℝ ↦ x^4) V :=
    gaussianReal_even_integrable v.toNNReal 2
  have h₂m : Integrable (fun y ↦ (m y)^2) Q := hl.integrable_comp h₂
  have h₄m : Integrable (fun y ↦ (m y)^4) Q := hl.integrable_comp h₄
  have hm2 : (∫ y, (m y)^2 ∂Q) = v := by
    rw [show (∫ y, (m y)^2 ∂Q) = ∫ x : ℝ, x^2 ∂V from
      hl.integral_comp h₂.aestronglyMeasurable]
    simpa [V, Nat.doubleFactorial, Real.coe_toNNReal _ hv] using
      C173.centered_gaussian_even_moment v.toNNReal 1
  have hm4 : (∫ y, (m y)^4 ∂Q) = 3*v^2 := by
    rw [show (∫ y, (m y)^4 ∂Q) = ∫ x : ℝ, x^4 ∂V from
      hl.integral_comp h₄.aestronglyMeasurable]
    simpa [V, Nat.doubleFactorial, Real.coe_toNNReal _ hv] using
      C173.centered_gaussian_even_moment v.toNNReal 2
  unfold centeredFourthContrast nativeCenteredFourth fourthContrastMean
  change _ - (∫ x, (192*(24:ℝ)^4)/(24*(4*T)^4) *
      (b^6*(m x)^4+(6*b^5*d)*(m x)^2+3*b^4*d^2) ∂Q) = _
  let f₄ : ℝ → ℝ := fun y ↦ b^6*(m y)^4
  let f₂ : ℝ → ℝ := fun y ↦ (6*b^5*d)*(m y)^2
  let f₀ : ℝ → ℝ := fun _ ↦ 3*b^4*d^2
  have hI₄ : Integrable f₄ Q := h₄m.const_mul _
  have hI₂ : Integrable f₂ Q := h₂m.const_mul _
  have hI₀ : Integrable f₀ Q := integrable_const _
  have hmean : (∫ x, ((f₄+f₂)+f₀) x ∂Q) =
      b^6*(3*v^2)+(6*b^5*d)*v+3*b^4*d^2 := by
    change (∫ x, (f₄+f₂) x+f₀ x ∂Q) = _
    rw [integral_add (hI₄.add hI₂) hI₀]
    change (∫ x, f₄ x+f₂ x ∂Q)+(∫ x, f₀ x ∂Q) = _
    rw [integral_add hI₄ hI₂]
    change (∫ x, b^6*(m x)^4 ∂Q)+(∫ x, (6*b^5*d)*(m x)^2 ∂Q)+
      (∫ _ : ℝ, 3*b^4*d^2 ∂Q) = _
    rw [integral_const_mul, integral_const_mul, hm2, hm4]
    simp [Q]
  rw [integral_const_mul]
  change _ - ((192*(24:ℝ)^4)/(24*(4*T)^4) * ∫ x, ((f₄+f₂)+f₀) x ∂Q) = _
  rw [hmean]
  simp [fourthRawContrast, b, d, v]
  ring

/-- Centering D9 gives the exact normalized Hermite profile with both
dimensionful scaling and the handwritten coefficients. -/
theorem centeredFourthContrast_eq_hermite {α κ T y : ℝ} (hα : 0 < α)
    (hκ : 0 ≤ κ) (hT : 0 < T) :
    centeredFourthContrast α κ T y =
      (T/α^2)^4 * staticHermiteContrast (κ/α) (standardObservation α T y) := by
  let q := κ/α
  let v := T/(16*α)
  let m := y/16
  let z := standardObservation α T y
  let b := initialCovA α κ T
  let d := doubledEdgeWeight α κ T
  let r := 1+8*q
  have hr : 0 < r := by dsimp [r,q]; positivity
  have hp : 0 < α+4*κ := by positivity
  have hM : 0 < α+8*κ := by positivity
  have hmsq : m^2 = v*z^2 := by
    have hv : 0 ≤ 16*T/α := by positivity
    dsimp [m,v,z,standardObservation]
    simp only [div_pow, Real.sq_sqrt hv]
    field_simp [hα.ne', hT.ne']
  have hb : b = (T/α)*staticFactor q := by
    change initialCovA α κ T = _
    rw [initialCovA_physical hα hκ]
    unfold staticFactor
    dsimp [q]
    have hp' : 0 < 1+4*(κ/α) := by positivity
    have hm' : 0 < 1+8*(κ/α) := by positivity
    field_simp [hα.ne', hp.ne', hM.ne', hp'.ne', hm'.ne']
  have hd : r*d = -b*v := by
    change r*(b*initialCovJ α κ T+(1/2)*b^2) = _
    have hb' : b = T*κ / ((α+4*κ)*(α+8*κ)) := initialCovA_physical hα hκ
    rw [hb']
    dsimp [r,q,v,initialCovJ]
    field_simp [hα.ne', hp.ne', hM.ne']
    ring
  have hscale : (192*(24:ℝ)^4)/(24*(4*T)^4) * (b^6*v^2) =
      (T/α^2)^4 * ((81/2) * staticFactor q^6) := by
    rw [hb]
    dsimp [v]
    field_simp [hα.ne', hT.ne']
    ring
  have hbr := Call25.centered_static_bracket q b d v m z hmsq hd
  have hbr' : b^6*(m^4-3*v^2)+6*b^5*d*(m^2-v) =
      b^6*v^2*((z^4-6*z^2+3)+(48*q/r)*(z^2-1)) := by
    apply (mul_left_cancel₀ hr.ne')
    change (1+8*q) * _ = _
    rw [hbr]
    field_simp [hr.ne']
    ring
  rw [raw_centered hα hT]
  change (192*(24:ℝ)^4)/(24*(4*T)^4) * (b^6*(m^4-3*v^2)+6*b^5*d*(m^2-v)) = _
  rw [hbr', ← mul_assoc, hscale]
  unfold staticHermiteContrast staticH2Weight staticH4Weight
  change _ = (T/α^2)^4 *
    (1944 * staticFactor q ^ 6 * q / r * (z^2-1) + (81/2)*staticFactor q^6*(z^4-6*z^2+3))
  ring

end C173.StaticEq30
