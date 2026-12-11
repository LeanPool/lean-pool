/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import LeanPool.C173.C173HierarchyNormalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Exact centered coefficient under actual probability normalization -/
@[expose] public section
noncomputable section
open MeasureTheory
open scoped NNReal ENNReal

namespace C173.RookPath
open Hierarchy

variable {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q]

omit [IsProbabilityMeasure Q] in
private theorem real_norm_mul (c : ℝ) (f : Y → ℝ) :
    lpNorm (fun x ↦ c * f x) 2 Q = |c| * lpNorm f 2 Q := by
  change lpNorm (c • f) 2 Q = _
  simp [lpNorm_const_smul, Real.norm_eq_abs]

private theorem real_integral_abs_le_l2 {f : Y → ℝ} (h : MemLp f 2 Q) :
    |∫ y, f y ∂Q| ≤ lpNorm f 2 Q := by
  calc
    _ ≤ ∫ y, ‖f y‖ ∂Q := by simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := Q) f
    _ = lpNorm f 1 Q := (lpNorm_one_eq_integral_norm h.aestronglyMeasurable).symm
    _ ≤ _ := ENNReal.toReal_mono h.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))

private theorem real_lp_const_one : lpNorm (1 : Y → ℝ) 2 Q = 1 := by
  simp [lpNorm_one' (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤),Measure.real]

/-- A strong unnormalized fourth-order contrast leaves its centered
coefficient after division by the actual masses, with an order-five
remainder. No expansion or guessed values of the two denominators. -/
theorem normalize_fourth_centered {f g q : Y → ℝ} (hf : MemLp f 2 Q) (hg : MemLp g 2 Q)
    (hq : MemLp q 2 Q) {u a e : ℝ} (hu : 0 ≤ u) (_ha : 0 ≤ a) (he : 0 ≤ e)
    (hsmall : a * u ≤ 1 / 4)
    (hf₁ : lpNorm (f - 1) 2 Q ≤ a * u) (hg₁ : lpNorm (g - 1) 2 Q ≤ a * u)
    (hE : lpNorm (f - g - u ^ 4 • q) 2 Q ≤ e * u ^ 5) :
    let F := ∫ y, f y ∂Q
    let G := ∫ y, g y ∂Q
    let J := ∫ y, q y ∂Q
    let Qc : Y → ℝ := fun y ↦ q y-J
    let D := fun y ↦ f y/F-g y/G-u^4*Qc y
    MemLp D 2 Q ∧ lpNorm D 2 Q ≤ (6*e+2*a*lpNorm Qc 2 Q+8*a*|J|)*u^5 := by
  dsimp only
  let F := ∫ y, f y ∂Q
  let G := ∫ y, g y ∂Q
  let J := ∫ y, q y ∂Q
  let v : Y → ℝ := fun y ↦ q y-J
  let r : Y → ℝ := fun y ↦ f y/F
  let s : Y → ℝ := fun y ↦ g y/G
  let E := f-g-u^4 • q
  let I := ∫ y, E y ∂Q
  have hp : (1:ℝ≥0∞) ≤ 2 := by norm_num
  have hpTop : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
  have hOne : MemLp (1 : Y → ℝ) 2 Q := memLp_const 1
  have hv : MemLp v 2 Q := hq.sub (memLp_const _)
  have hEM : MemLp E 2 Q := (hf.sub hg).sub (hq.const_smul _)
  have hIa : |I| ≤ e*u^5 := (real_integral_abs_le_l2 hEM).trans hE
  have hMassF : |F-1| ≤ a*u := by
    have h := (real_integral_abs_le_l2 (hf.sub hOne)).trans hf₁
    change |∫ y, f y - 1 ∂Q| ≤ a*u at h
    rw [integral_sub (hf.integrable hp) (integrable_const 1)] at h
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul] using h
  obtain ⟨hF,hr,_⟩ := normalize_near_one hp hpTop hf hf₁ (hsmall.trans (by norm_num))
  obtain ⟨hG,hs,hs₁⟩ := normalize_near_one hp hpTop hg hg₁ (hsmall.trans (by norm_num))
  have hFpos : 0 < F := (by norm_num : (0:ℝ) < 1/2).trans_le hF
  have hGpos : 0 < G := (by norm_num : (0:ℝ) < 1/2).trans_le hG
  have hInvF : F⁻¹ ≤ 2 := by rw [inv_eq_one_div,div_le_iff₀ hFpos]; linarith only [hF]
  have hInvF₀ : 0 ≤ F⁻¹ := inv_nonneg.mpr hFpos.le
  have hFi : |F⁻¹-1| ≤ 2*a*u := by
    rw [show F⁻¹-1 = F⁻¹*(1-F) by field_simp [hFpos.ne']]
    rw [abs_mul,abs_of_nonneg hInvF₀, abs_sub_comm]
    exact (mul_le_mul hInvF hMassF (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hsNorm : lpNorm s 2 Q ≤ 2 := by
    have h := lpNorm_le_lpNorm_add_lpNorm_sub' (f := s) (μ := Q) hOne hp
    rw [real_lp_const_one] at h
    change lpNorm (s-1) 2 Q ≤ 4*(a*u) at hs₁
    linarith only [h,hs₁,hsmall]
  have hInt : I = F-G-u^4*J := by
    have hQa : Integrable (fun y ↦ u^4*q y) Q := (hq.integrable hp).const_mul _
    change (∫ y, ((f y-g y)-u^4*q y) ∂Q) = _
    have hFG : Integrable (fun y ↦ f y-g y) Q := (hf.sub hg).integrable hp
    rw [integral_sub hFG hQa, integral_sub (hf.integrable hp) (hg.integrable hp),
      integral_const_mul]
  let X := fun y ↦ F⁻¹*(E y-I*s y)
  let Y₀ := fun y ↦ (u^4*(F⁻¹-1))*v y
  let Z := fun y ↦ (-u^4*F⁻¹*J)*(s y-1)
  have hX0 : MemLp X 2 Q := (hEM.sub (hs.const_mul I)).const_mul _
  have hY0 : MemLp Y₀ 2 Q := hv.const_mul _
  have hZ0 : MemLp Z 2 Q := (hs.sub hOne).const_mul _
  have hKey : (fun y ↦ r y-s y-u^4*v y) = X+Y₀+Z := by
    funext y
    simp only [X,Y₀,Z, r,s,v,E,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hInt]
    field_simp [hFpos.ne',hGpos.ne']
    ring
  have hX : lpNorm X 2 Q ≤ 6*e*u^5 := by
    change lpNorm (fun y ↦ F⁻¹*((E-(fun z ↦ I*s z)) y)) 2 Q ≤ _
    rw [real_norm_mul,abs_of_nonneg hInvF₀]
    have hL := lpNorm_sub_le hEM (g := fun z ↦ I*s z) hp
    rw [real_norm_mul] at hL
    have hIs := mul_le_mul hIa hsNorm lpNorm_nonneg (mul_nonneg he (pow_nonneg hu _))
    have hEfull : lpNorm (E-(fun z ↦ I*s z)) 2 Q ≤ 3*e*u^5 := by
      linarith only [hL,hE,hIs]
    exact (mul_le_mul hInvF hEfull lpNorm_nonneg (by norm_num)).trans_eq (by ring)
  have hY : lpNorm Y₀ 2 Q ≤ 2*a*lpNorm v 2 Q*u^5 := by
    rw [show Y₀ = (fun y ↦ (u^4*(F⁻¹-1))*v y) from rfl,real_norm_mul,abs_mul,
      abs_of_nonneg (pow_nonneg hu _)]
    rw [mul_assoc]
    have hfull := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFi (lpNorm_nonneg (f := v)
      (p := 2) (μ := Q))) (pow_nonneg hu 4)
    calc
      _ ≤ u^4*(2*a*u*lpNorm v 2 Q) := hfull
      _ = _ := by ring
  have hZ : lpNorm Z 2 Q ≤ 8*a*|J| *u^5 := by
    change lpNorm (fun y ↦ (-u^4*F⁻¹*J)*(s-1) y) 2 Q ≤ _
    rw [real_norm_mul,abs_mul,abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hu _),abs_of_nonneg hInvF₀]
    have hs' : lpNorm (s-1) 2 Q ≤ 4*(a*u) := hs₁
    have hB := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hInvF (pow_nonneg hu 4)) (abs_nonneg J)
    exact (mul_le_mul hB hs' lpNorm_nonneg (by positivity)).trans_eq (by ring)
  change MemLp (fun y ↦ r y-s y-u^4*v y) 2 Q ∧ lpNorm (fun y ↦ r y-s y-u^4*v y) 2 Q ≤ _
  rw [hKey]
  refine ⟨(hX0.add hY0).add hZ0, ?_⟩
  have hsum₀ := lpNorm_add_le hX0 (g := Y₀) hp
  have hsum₁ := lpNorm_add_le (hX0.add hY0) (g := Z) hp
  linarith only [hsum₀,hsum₁,hX,hY,hZ]

end C173.RookPath
