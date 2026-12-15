/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Explicit probability normalization for the homogeneous strong remainder -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace C173.Hierarchy
variable {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] in
private theorem lpNorm_const_mul_real (c : ℝ) (f : Y → ℝ) (p : ℝ≥0∞) :
    lpNorm (fun x ↦ c * f x) p Q = |c| * lpNorm f p Q := by
  change lpNorm (c • f) p Q = _
  simp [lpNorm_const_smul, Real.norm_eq_abs]

private theorem lpNorm_one_prob {p : ℝ≥0∞} (hp₀ : p ≠ 0) (hpTop : p ≠ ⊤) :
    lpNorm (1 : Y → ℝ) p Q = 1 := by
  simp [lpNorm_one' hp₀ hpTop, Measure.real]

private theorem real_lpNorm_lower {f : Y → ℝ} {p q : ℝ≥0∞} (hpq : p ≤ q)
    (hf : MemLp f q Q) : lpNorm f p Q ≤ lpNorm f q Q :=
  ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hpq)

private theorem integral_abs_le_lpNorm {f : Y → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p Q) : |∫ y, f y ∂Q| ≤ lpNorm f p Q := by
  calc
    _ ≤ ∫ y, ‖f y‖ ∂Q := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ = lpNorm f 1 Q := (lpNorm_one_eq_integral_norm hf.aestronglyMeasurable).symm
    _ ≤ _ := real_lpNorm_lower hp hf

/-- Quantitative normalization by the actual integral, controlled only by
the first-order lp error from one. -/
theorem normalize_near_one {f : Y → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpTop : p ≠ ⊤)
    (hf : MemLp f p Q) {a : ℝ} (ha : lpNorm (f - 1) p Q ≤ a) (ha₁ : a ≤ 1 / 2) :
    let D := ∫ x, f x ∂Q
    1/2 ≤ D ∧
      MemLp (fun x ↦ f x / D) p Q ∧ lpNorm (fun x ↦ f x / D - 1) p Q ≤ 4*a := by
  dsimp only
  let D := ∫ x, f x ∂Q
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have h1 : MemLp (1 : Y → ℝ) p Q := memLp_const 1
  have hF : Integrable f Q := hf.integrable hp
  have hE := (integral_abs_le_lpNorm hp (hf.sub h1)).trans ha
  change |∫ x, f x - 1 ∂Q| ≤ a at hE
  rw [integral_sub hF (integrable_const 1)] at hE
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hE
  change |D-1| ≤ a at hE
  have hD : 1/2 ≤ D := by have := (abs_le.mp hE).1; linarith
  have hD0 : 0 < D := (by norm_num : (0:ℝ) < 1/2).trans_le hD
  have hDi : D⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ hD0]; linarith
  refine ⟨hD, (by simpa only [div_eq_inv_mul] using hf.const_mul D⁻¹), ?_⟩
  let c : Y → ℝ := fun _ ↦ D-1
  have hc : MemLp c p Q := memLp_const _
  have hcN : lpNorm c p Q = |D-1| := by
    simp [c, lpNorm_const' hp0 hpTop, Measure.real, Real.norm_eq_abs]
  have he : (fun x ↦ f x / D - 1) = fun x ↦ D⁻¹*((f-1-c) x) := by
    funext x
    simp only [Pi.sub_apply, Pi.one_apply, c]
    field_simp [hD0.ne']
    ring
  rw [he, lpNorm_const_mul_real, abs_of_pos (inv_pos.mpr hD0)]
  calc
    _ ≤ 2 * (lpNorm (f-1) p Q + lpNorm c p Q) :=
      mul_le_mul hDi (lpNorm_sub_le (hf.sub h1) hp) lpNorm_nonneg (by norm_num)
    _ ≤ 4*a := by rw [hcN]; linarith

/-- Taking the true two integrals as denominators does not lose the
strong L² order of the unnormalized contrast. -/
theorem normalize_quotient_contrast {f g : Y → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q)
    (hF : (1 / 2 : ℝ) ≤ ∫ x, f x ∂Q) (hG : (1 / 2 : ℝ) ≤ ∫ x, g x ∂Q)
    (hGnorm : lpNorm g 2 Q ≤ 2) {e : ℝ} (hE : lpNorm (f - g) 2 Q ≤ e) :
    let D := ∫ x, f x ∂Q
    let E := ∫ x, g x ∂Q
    MemLp (fun x ↦ f x/D-g x/E) 2 Q ∧ lpNorm (fun x ↦ f x/D-g x/E) 2 Q ≤ 10*e := by
  dsimp only
  let D := ∫ x, f x ∂Q
  let E := ∫ x, g x ∂Q
  have hD : 0 < D := (by norm_num : (0:ℝ) < 1/2).trans_le hF
  have hE0 : 0 < E := (by norm_num : (0:ℝ) < 1/2).trans_le hG
  have hDi : D⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hD]
    change (1 : ℝ) ≤ 2 * D
    linarith only [hF]
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hΔ := (integral_abs_le_lpNorm hp (hf.sub hg)).trans hE
  change |∫ x, f x - g x ∂Q| ≤ e at hΔ
  rw [integral_sub (hf.integrable hp) (hg.integrable hp)] at hΔ
  change |D-E| ≤ e at hΔ
  have hprod : (1/4:ℝ) ≤ D*E := by
    nlinarith only [mul_le_mul hF hG (by norm_num : (0:ℝ) ≤ 1/2) hD.le]
  have he₀ : 0 ≤ e := lpNorm_nonneg.trans hE
  have hc : |(E-D)/(D*E)| ≤ 4*e := by
    rw [abs_div, abs_of_pos (mul_pos hD hE0), abs_sub_comm, div_le_iff₀ (mul_pos hD hE0)]
    have he := mul_le_mul_of_nonneg_right hprod he₀
    exact hΔ.trans (by nlinarith only [he])
  have heq : (fun x ↦ f x/D-g x/E) = (fun x ↦ D⁻¹*(f-g) x) +
      (fun x ↦ ((E-D)/(D*E))*g x) := by
    funext x
    simp only [Pi.add_apply, Pi.sub_apply]
    field_simp [hD.ne',hE0.ne']
    ring
  refine ⟨?_, ?_⟩
  · have he : (fun x ↦ f x / D - g x / E) = (fun x ↦ D⁻¹ * f x) - (fun x ↦ E⁻¹ * g x) := by
      funext x
      simp only [Pi.sub_apply, div_eq_inv_mul]
    rw [he]
    exact (hf.const_mul D⁻¹).sub (hg.const_mul E⁻¹)
  · rw [heq]
    apply (lpNorm_add_le ((hf.sub hg).const_mul _) hp).trans
    rw [lpNorm_const_mul_real, lpNorm_const_mul_real, abs_of_pos (inv_pos.mpr hD)]
    have h₁ := mul_le_mul hDi hE lpNorm_nonneg (show (0:ℝ) ≤ 2 by norm_num)
    have h₂ := mul_le_mul hc hGnorm lpNorm_nonneg (mul_nonneg (by norm_num) he₀)
    linarith only [h₁,h₂]

end C173.Hierarchy
