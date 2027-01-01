/-
Copyright (c) 2026 Kaarel Kurik. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kaarel Kurik
-/
-- Adapted for Lean Pool from Kaarel Kurik’s upstream formalization.
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import LeanPool.MandelbrotLocalConnectivity.YzItf

/-! # The capacity lemma

Paper proof: `notes-review/Yoccoz-proof.md`, section 4. `cap : Cap`: **a continuum has positive
capacity**, by the length-area method on vertical lines, with the constant `1 / (2 R)`.
-/

public section

open Set Filter Topology Metric Complex MeasureTheory

noncomputable section
namespace MLC.Yoc

/-- area by vertical lines -/
lemma lint_lines {g : ℂ → ENNReal} (hg : Measurable g) :
    ∫⁻ z, g z = ∫⁻ x : ℝ, ∫⁻ y : ℝ, g (x + y * I) :=
  by
  have h1 := Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hg
  have h2 : Measurable fun a : ℝ × ℝ => g (Complex.measurableEquivRealProd.symm a) :=
    hg.comp Complex.measurableEquivRealProd.symm.measurable
  rw [← h1, Measure.volume_eq_prod, lintegral_prod _ h2.aemeasurable]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  congr 1
  exact Complex.mk_eq_add_mul_I x y

/-- the estimate on one line -/
lemma cap_line {R y₁ : ℝ} (hy : y₁ ∈ Ioo (-R) R) {w : ℝ → ℝ} (h0 : w (-R) = 0)
    (h1 : 1 ≤ w y₁) (hw : AbsolutelyContinuousOnInterval w (-R) R) {v : ℝ → ℝ}
    (hv : Measurable v) (hd : ∀ᵐ y, |deriv w y| ≤ v y) :
    ENNReal.ofReal (1 / (2 * R)) ≤ ∫⁻ y, ENNReal.ofReal (v y ^ 2) := by
  have hR : 0 < R := by linarith [hy.1, hy.2]
  have h2 : ∫ y in (-R)..y₁, deriv w y = w y₁ - w (-R) :=
    (hw.mono (by rw [uIcc_of_le hy.1.le, uIcc_of_le (by linarith)]; exact
        Icc_subset_Icc_right hy.2.le)).integral_deriv_eq_sub
  rw [h0, sub_zero, intervalIntegral.integral_of_le hy.1.le] at h2
  have h3 : (1 : ENNReal) ≤ ∫⁻ y in Ioc (-R) y₁, ‖deriv w y‖ₑ := by
    refine le_trans ?_ (eNorm_integral_le_lintegral_eNorm _)
    rw [h2, Real.eNorm_eq_ofReal (by linarith), ← ENNReal.ofReal_one]; exact
        ENNReal.ofReal_le_ofReal h1
  set J := ∫⁻ y, ENNReal.ofReal (v y ^ 2) with hJ
  have h4 : ∫⁻ y in Ioc (-R) y₁, ‖deriv w y‖ₑ ≤ ENNReal.ofReal R * J + ENNReal.ofReal (1 / 2) := by
    calc ∫⁻ y in Ioc (-R) y₁, ‖deriv w y‖ₑ ≤ ∫⁻ y in Ioc (-R) R, ‖deriv w y‖ₑ :=
        lintegral_mono_set (Ioc_subset_Ioc_right hy.2.le)
      _ ≤ ∫⁻ y in Ioc (-R) R, (ENNReal.ofReal R * ENNReal.ofReal (v y ^ 2)
          + ENNReal.ofReal (1 / (4 * R))) := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hd] with y hy
        rw [← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_add (by positivity)
            (by positivity), Real.eNorm_eq_ofReal_abs]
        refine ENNReal.ofReal_le_ofReal (hy.trans ?_)
        have h5 : 0 ≤ R * (v y - 1 / (2 * R)) ^ 2 := by positivity
        have h6 : R * (v y - 1 / (2 * R)) ^ 2 = R * v y ^ 2 + 1 / (4 * R) - v y :=
            by field_simp; ring
        linarith
      _ = ENNReal.ofReal R * (∫⁻ y in Ioc (-R) R, ENNReal.ofReal (v y ^ 2))
          + ENNReal.ofReal (1 / (4 * R)) * volume (Ioc (-R) R) := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ (by fun_prop),
            setLIntegral_const]
      _ ≤ ENNReal.ofReal R * J + ENNReal.ofReal (1 / 2) := by
        gcongr
        · exact setLIntegral_le_lintegral _ _
        · rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (by positivity)]; exact
            ENNReal.ofReal_le_ofReal (by field_simp; norm_num)
  have h5 := h3.trans h4
  by_cases hT : J = ⊤
  · rw [hT]; exact le_top
  rw [← ENNReal.ofReal_toReal hT] at h5 ⊢
  rw [← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_add (by positivity) (by norm_num),
      ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ (by positivity)]; linarith

/-- **The capacity lemma.** -/
theorem cap : Cap := by
  intro F a b R hF ha hb hab hR u hu hu1 hu0 hac v hv hd
  have hm : Measurable fun z => ENNReal.ofReal (v z ^ 2) := by fun_prop
  rw [lint_lines hm]
  have key : ∀ᵐ x : ℝ, x ∈ Ioo a.re b.re → ENNReal.ofReal (1 / (2 * R)) ≤ ∫⁻ y : ℝ,
      ENNReal.ofReal (v (x + y * I) ^ 2) := by
    filter_upwards [hac, hd] with x h1 h2 hx
    obtain ⟨p, hp, hpx⟩ := hF.intermediate_value ha hb continuous_re.continuousOn ⟨hx.1.le, hx.2.le⟩
    have e : (x : ℂ) + p.im * I = p := by rw [← hpx]; exact re_add_im p
    have hpR : ‖p‖ < R := by by_contra! h; have := hu1 p hp; rw [hu0 p h] at this; linarith
    refine cap_line (y₁ := p.im) (abs_lt.1 ((abs_im_le_norm p).trans_lt hpR))
        ?_ (by rw [e]; exact hu1 p hp) h1 (v := fun y => v (x + y * I)) (hv.comp (by fun_prop)) h2
    refine hu0 _ ?_
    calc R = |((x : ℂ) + ((-R : ℝ) : ℂ) * I).im| := by simp [abs_of_pos hR]
      _ ≤ _ := abs_im_le_norm _
  calc ENNReal.ofReal ((b.re - a.re) / (2 * R)) = ∫⁻ _ in Ioo a.re b.re, ENNReal.ofReal (1 /
      (2 * R)) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]; congr
            1; ring
    _ ≤ ∫⁻ x in Ioo a.re b.re, ∫⁻ y : ℝ, ENNReal.ofReal (v (x + y * I) ^ 2) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2 key)
    _ ≤ _ := setLIntegral_le_lintegral _ _

end MLC.Yoc
