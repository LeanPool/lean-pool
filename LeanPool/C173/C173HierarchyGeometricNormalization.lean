/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyNormalize
import Mathlib.Algebra.Ring.GeomSum

/-! # Finite scalar division for a common strong Taylor jet -/
@[expose] public section
noncomputable section
open MeasureTheory Finset
open scoped NNReal ENNReal BigOperators

namespace C173.Hierarchy

/-- Truncated geometric inverse of a scalar normalizer near one. -/
def inverseJet (m : ℕ) (z : ℝ) : ℝ :=
  ∑ j ∈ range (m+1), (1-z)^j

/-- Exact residual of the ordinary finite reciprocal polynomial. -/
theorem inverseJet_mul (m : ℕ) (z : ℝ) :
    inverseJet m z * z = 1-(1-z)^(m+1) := by
  simpa only [inverseJet, sub_sub_cancel] using geom_sum_mul_neg (1-z) (m+1)

variable {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q]

/-- A common numerator jet and its actual integral generate a common
normalized polynomial approximation. The geometric polynomial avoids any
assumed regularity or reciprocal-integrability of the likelihood. -/
theorem finite_geometric_quotient_error (m : ℕ) {f j : Y → ℝ}
    (hf : MemLp f 2 Q) (hj : MemLp j 2 Q)
    {c e u : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hu : 0 ≤ u) (hu₁ : u ≤ 1)
    (hsmall : (c + e) * u ≤ 1 / 2) (hOne : lpNorm (f - 1) 2 Q ≤ c * u)
    (hJet : lpNorm (f - j) 2 Q ≤ e * u ^ (m + 1)) :
    let F := ∫ y, f y ∂Q
    let J := ∫ y, j y ∂Q
    let a := fun y ↦ f y/F - inverseJet m J * j y
    MemLp a 2 Q ∧ lpNorm a 2 Q ≤ (10*e+4*(c+e)^(m+1))*u^(m+1) := by
  dsimp only
  let F := ∫ y, f y ∂Q
  let J := ∫ y, j y ∂Q
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have ht : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
  have hC : MemLp (1 : Y → ℝ) 2 Q := memLp_const 1
  have hCnorm : lpNorm (1 : Y → ℝ) 2 Q = 1 := by
    simp [lpNorm_one' (by norm_num : (2:ℝ≥0∞) ≠ 0) ht, Measure.real]
  have hUp : u^(m+1) ≤ u := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hu (pow_le_one₀ hu hu₁)
  have hS₁ : c*u ≤ 1/2 := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right he) hu).trans hsmall
  have hS₂ : lpNorm (j-1) 2 Q ≤ (c+e)*u := by
    have h := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (f := j) (g := f) (h := (1 : Y → ℝ)) hj hf hp
    rw [lpNorm_sub_comm j f] at h
    exact h.trans (by linarith only [hOne, hJet, mul_le_mul_of_nonneg_left hUp he])
  obtain ⟨hF,hfQ,_⟩ := normalize_near_one hp ht hf hOne hS₁
  obtain ⟨hJ,hjQ,_⟩ := normalize_near_one hp ht hj hS₂ hsmall
  have hJN : lpNorm j 2 Q ≤ 2 := by
    have h := lpNorm_le_lpNorm_add_lpNorm_sub' (f := j) hC hp
    rw [hCnorm] at h
    linarith only [h,hS₂,hsmall]
  have hdiff : |1-J| ≤ (c+e)*u := by
    have h := norm_integral_le_integral_norm (μ := Q) (fun y ↦ j y-1)
    have hi : Integrable j Q := hj.integrable hp
    rw [integral_sub hi (integrable_const 1)] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.norm_eq_abs] at h
    have ha : (∫ y, |j y-1| ∂Q) = lpNorm (j-1) 1 Q := by
      simpa only [Pi.sub_apply, Pi.one_apply, Real.norm_eq_abs] using
        (lpNorm_one_eq_integral_norm (hj.sub hC).aestronglyMeasurable).symm
    change |J-1| ≤ ∫ y, |j y-1| ∂Q at h
    have hbb : lpNorm (j-1) 1 Q ≤ lpNorm (j-1) 2 Q :=
      ENNReal.toReal_mono (hj.sub hC).eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp)
    rw [ha] at h
    rw [abs_sub_comm]
    exact h.trans (hbb.trans hS₂)
  have hJpos : 0 < J := (by norm_num : (0:ℝ) < 1/2).trans_le hJ
  have hJi : J⁻¹ ≤ 2 := by rw [inv_eq_one_div,div_le_iff₀ hJpos]; linarith only [hJ]
  have hG : J⁻¹ - inverseJet m J = J⁻¹*(1-J)^(m+1) := by
    field_simp [hJpos.ne']
    linarith only [inverseJet_mul m J]
  have hGeom : lpNorm (fun y ↦ j y/J - inverseJet m J * j y) 2 Q ≤
      4*(c+e)^(m+1)*u^(m+1) := by
    have hEq : (fun y ↦ j y/J - inverseJet m J * j y) =
        (J⁻¹*(1-J)^(m+1)) • j := by
      funext y
      change j y/J - inverseJet m J * j y = (J⁻¹*(1-J)^(m+1))*j y
      rw [← hG, div_eq_inv_mul]
      ring
    rw [hEq, lpNorm_const_smul]
    change ‖J⁻¹ * (1-J)^(m+1)‖ * lpNorm j 2 Q ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr hJpos),abs_pow]
    have hPow := pow_le_pow_left₀ (abs_nonneg _) hdiff (m+1)
    rw [mul_pow] at hPow
    calc
      _ ≤ (2*(((c+e)^(m+1))*u^(m+1)))*2 :=
        mul_le_mul (mul_le_mul hJi hPow (by positivity) (by norm_num))
          hJN lpNorm_nonneg (by positivity)
      _ = _ := by ring
  obtain ⟨_,hNorm⟩ := normalize_quotient_contrast hf hj hF hJ hJN hJet
  let a : Y → ℝ := fun y ↦ f y/F
  let b : Y → ℝ := fun y ↦ j y/J
  let c₀ : Y → ℝ := fun y ↦ inverseJet m J * j y
  have hcM : MemLp c₀ 2 Q := hj.const_mul _
  refine ⟨hfQ.sub hcM, ?_⟩
  change lpNorm (a-c₀) 2 Q ≤ _
  exact (lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub hfQ hjQ hp).trans (by
    change lpNorm (a-b) 2 Q ≤ _ at hNorm
    change lpNorm (b-c₀) 2 Q ≤ _ at hGeom
    nlinarith only [hNorm,hGeom])

end C173.Hierarchy
