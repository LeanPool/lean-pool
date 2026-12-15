/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The terminal-cut error integrates over a short interval, and truncation of
the recentered lag integral loses only its tail (pl:3430–3439). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem tel_integrable_bounded_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f φ : Ω → ℝ} (hf : Integrable f P) (hφ : Measurable φ) (hb : ∀ a, |φ a| ≤ 1) :
    Integrable (fun a => φ a * f a) P := by
  refine hf.norm.mono' (hφ.aestronglyMeasurable.mul hf.aestronglyMeasurable) (ae_of_all _ fun a =>
    ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (hb a)

theorem tel_integral_localized_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {R C : ℝ} (hR : 0 ≤ R)
    (φ : ℝ → ℝ) (hφ : Measurable φ) (hφb : ∀ b, |φ b| ≤ 1)
    (E : Ω × ℝ → ℝ) (hE : Measurable E) (Δ : Ω → ℝ)
    (hbound : ∀ᵐ ω ∂P, ∀ b, 0 ≤ E (ω, b) ∧ E (ω, b) ≤ |C| ∧
      (|b - Δ ω| > |C| → E (ω, b) = 0)) :
    IntegrableOn (fun b => φ b * ∫ ω, E (ω, b) ∂P) (Ioc (-R) R) ∧
      |∫ b in (-R)..R, φ b * ∫ ω, E (ω, b) ∂P| ≤ 2 * C ^ 2 := by
  have hh : -R ≤ R := by linarith only [hR]
  let ν := (volume : Measure ℝ).restrict (Ioc (-R) R)
  have he : Integrable E (P.prod ν) := by
    refine (integrable_const |C|).mono' hE.aestronglyMeasurable ?_
    have h := (Measure.quasiMeasurePreserving_fst (μ := P) (ν := ν)).ae hbound
    filter_upwards [h] with q hq
    rw [Real.norm_eq_abs, abs_of_nonneg (hq q.2).1]
    exact (hq q.2).2.1
  have hw : Integrable (fun q : Ω × ℝ => φ q.2 * E q) (P.prod ν) :=
    tel_integrable_bounded_weight he (hφ.comp measurable_snd) (fun q => hφb q.2)
  have hwi := hw.integral_prod_right
  simp only [integral_const_mul] at hwi
  refine ⟨hwi, ?_⟩
  rw [intervalIntegral.integral_of_le hh]
  simp_rw [← integral_const_mul]
  rw [← integral_integral_swap hw]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hsec : ∀ᵐ ω ∂P, Integrable (fun b => φ b * E (ω, b)) ν := hw.prod_right_ae
  have hconst : (∫ _ : Ω, 2 * C ^ 2 ∂P) = 2 * C ^ 2 := by simp
  rw [← hconst]
  refine integral_mono_ae hw.integral_prod_left.norm (integrable_const (2 * C ^ 2)) ?_
  filter_upwards [hbound, hsec] with ω hω hωi
  let I := Icc (Δ ω - |C|) (Δ ω + |C|)
  let g : ℝ → ℝ := I.indicator fun _ => |C|
  have hg : Integrable g volume := by
    apply (integrable_indicator_iff measurableSet_Icc).mpr
    exact integrableOn_const (C := |C|) (by simp [I] : volume I ≠ ⊤)
  have hgb (b : ℝ) : |φ b * E (ω, b)| ≤ g b := by
    dsimp only [g]
    by_cases hb : b ∈ I
    · rw [indicator_of_mem hb, abs_mul, abs_of_nonneg (hω b).1]
      exact (mul_le_of_le_one_left (hω b).1 (hφb b)).trans (hω b).2.1
    · have hfar : |C| < |b - Δ ω| := by
        apply lt_of_not_ge
        intro h
        obtain ⟨hl, hh⟩ := abs_le.mp h
        exact hb ⟨by linarith only [hl], by linarith only [hh]⟩
      rw [(hω b).2.2 hfar, mul_zero, abs_zero, indicator_of_notMem hb]
  calc
    ‖∫ b, φ b * E (ω, b) ∂ν‖ ≤ ∫ b, ‖φ b * E (ω, b)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ b, g b ∂ν := integral_mono hωi.norm hg.integrableOn (fun b => by
      rw [Real.norm_eq_abs]; exact hgb b)
    _ ≤ ∫ b, g b ∂volume := integral_mono_measure Measure.restrict_le_self
      (ae_of_all _ fun b => indicator_nonneg (s := I) (fun _ _ => abs_nonneg C) b) hg
    _ = 2 * C ^ 2 := by
      dsimp only [g]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, measureReal_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith only [abs_nonneg C])]
      rw [show Δ ω + |C| - (Δ ω - |C|) = 2 * |C| by ring]
      rw [mul_assoc, ← pow_two, sq_abs]

theorem tel_integral_truncate_lag {R C : ℝ} (hR : 0 ≤ R) (hC : |C| < R / 2)
    (f φ : ℝ → ℝ) (hf : Integrable f) (hφ : Measurable φ) (hφb : ∀ b, |φ b| ≤ 1) :
    |(∫ c, φ c * f c) - (∫ b in (-R)..R, φ (b - C) * f (b - C))| ≤
      ∫ c in {c | R / 2 < |c|}, |f c| := by
  let g (c : ℝ) := φ c * f c
  have hg : Integrable g := tel_integrable_bounded_weight hf hφ hφb
  have hx : -R - C ≤ R - C := by linarith only [hR]
  let I := Ioc (-R - C) (R - C)
  have hI : MeasurableSet I := measurableSet_Ioc
  have hs : Iᶜ ⊆ {c | R / 2 < |c|} := by
    intro c hc
    change R / 2 < |c|
    apply lt_of_not_ge
    intro h
    obtain ⟨hlo, hhi⟩ := abs_le.mp h
    obtain ⟨hclo, hchi⟩ := abs_lt.mp hC
    exact hc ⟨by linarith only [hlo, hclo, hchi], by linarith only [hhi, hclo, hchi]⟩
  have ht : (∫ b in (-R)..R, φ (b - C) * f (b - C)) = ∫ c in I, g c := by
    simpa only [g, I, sub_eq_add_neg, intervalIntegral.integral_of_le (by linarith only [hx] :
      -R + -C ≤ R + -C)] using
      (intervalIntegral.integral_comp_add_right (a := -R) (b := R) g (-C))
  rw [ht, ← integral_add_compl hI hg, add_sub_cancel_left]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    (∫ c in Iᶜ, ‖g c‖) ≤ ∫ c in Iᶜ, |f c| :=
      integral_mono hg.norm.integrableOn hf.abs.integrableOn (fun c => by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hφb _))
    _ ≤ _ := setIntegral_mono_set hf.abs.integrableOn
      (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ hs)

end FPPCurvature
