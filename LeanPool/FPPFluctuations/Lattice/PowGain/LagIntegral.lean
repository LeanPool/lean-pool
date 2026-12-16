/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPinCore.Huber
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Expectations of lagged minima and their clipped-quadratic representation. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPLattice

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem pow_gain_abs_min_add_le (x y lag : ℝ) :
    |min x (y + lag)| ≤ |x| + |y| + |lag| := by
  rcases le_total x (y + lag) with h | h
  · rw [min_eq_left h]
    linarith only [abs_nonneg y, abs_nonneg lag]
  · rw [min_eq_right h]
    linarith only [abs_add_le y lag, abs_nonneg x]

theorem pow_gain_integrable_min_add (f g : Ω → ℝ)
    (hf : Integrable f P) (hg : Integrable g P) (lag : ℝ) :
    Integrable (fun ω => min (f ω) (g ω + lag)) P := by
  refine ((hf.norm.add hg.norm).add (integrable_const |lag|)).mono'
    (hf.aestronglyMeasurable.aemeasurable.min
      (hg.aestronglyMeasurable.aemeasurable.add_const lag)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  simpa only [Real.norm_eq_abs, Pi.add_apply] using pow_gain_abs_min_add_le (f ω) (g ω) lag

theorem pow_gain_integral_min_le_of_saving (X : Ω → ℝ) (hX : Integrable X P) (b p : ℝ)
    (hp : 0 ≤ p) (hbase : ∀ᵐ ω ∂P, X ω ≤ b)
    (hsave : ENNReal.ofReal p ≤ P {ω | X ω + 2 ≤ b})
    (hm : MeasurableSet {ω | X ω + 2 ≤ b}) :
    (∫ ω, X ω ∂P) ≤ b - 2 * p := by
  let S := {ω | X ω + 2 ≤ b}
  let Y : Ω → ℝ := S.indicator (fun _ => 2)
  have hY : Integrable Y P := (integrable_const (2 : ℝ)).indicator hm
  have hp' : p ≤ P.real S := by
    simpa only [ENNReal.toReal_ofReal hp, measureReal_def] using
      ENNReal.toReal_mono (measure_ne_top P S) hsave
  have h := integral_mono_ae hX ((integrable_const b).sub hY) (by
    filter_upwards [hbase] with ω hω
    change X ω ≤ b - Y ω
    by_cases h : ω ∈ S
    · rw [show Y ω = 2 from indicator_of_mem h _]
      change X ω + 2 ≤ b at h
      linarith only [h]
    · rw [show Y ω = 0 from indicator_of_notMem h _, sub_zero]
      exact hω)
  change (∫ ω, X ω ∂P) ≤ (∫ ω, b - Y ω ∂P) at h
  rw [integral_sub (integrable_const b) hY, integral_const, probReal_univ, one_smul,
    show (∫ ω, Y ω ∂P) = P.real S * 2 from integral_indicator_const 2 hm] at h
  linarith only [h, hp']

theorem pow_gain_integrable_lagged_min (f g : Ω → ℝ)
    (hf : Integrable f P) (hg : Integrable g P) (hfm : Measurable f) (hgm : Measurable g)
    (H : ℝ) :
    Integrable (fun z : ℝ × Ω => min (f z.2) (g z.2 + z.1))
      ((volume.restrict (Ioc (-H) H)).prod P) := by
  let J := volume.restrict (Ioc (-H) H)
  let A : ℝ × Ω → ℝ := fun z => min (f z.2) (g z.2 + z.1)
  have hmA : Measurable A :=
  (hfm.comp measurable_snd).min ((hgm.comp measurable_snd).add measurable_fst)
  refine (integrable_prod_iff hmA.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact ae_of_all _ fun lag => pow_gain_integrable_min_add f g hf hg lag
  · let M := (∫ ω, ‖f ω‖ ∂P) + (∫ ω, ‖g ω‖ ∂P) + H
    refine (integrable_const M).mono'
      hmA.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with lag hlag
    have h₀ : 0 ≤ ∫ ω, ‖A (lag, ω)‖ ∂P :=
      integral_nonneg fun _ => norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg h₀]
    have hlag' : |lag| ≤ H := abs_le.mpr ⟨hlag.1.le, hlag.2⟩
    have hb := integral_mono (pow_gain_integrable_min_add f g hf hg lag).norm
      ((hf.norm.add hg.norm).add (integrable_const H)) (fun ω => by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        exact (pow_gain_abs_min_add_le _ _ _).trans (add_le_add_right hlag' _))
    change _ ≤ (∫ ω, (‖f ω‖ + ‖g ω‖) + H ∂P) at hb
    have hsum := integral_add (hf.norm.add hg.norm) (integrable_const H)
    simp only [Pi.add_apply] at hsum
    rw [hsum, integral_add hf.norm hg.norm, integral_const, probReal_univ, one_smul] at hb
    exact hb

theorem pow_gain_integral_lagged_min (f g : Ω → ℝ) (hf : Integrable f P) (hg : Integrable g P)
    (hfm : Measurable f) (hgm : Measurable g) (H : ℝ) (hH : 0 ≤ H) :
    (∫ lag in Ioc (-H) H, ∫ ω, min (f ω) (g ω + lag) ∂P) =
      H * ((∫ ω, f ω ∂P) + (∫ ω, g ω ∂P)) - H ^ 2 / 2 -
        ∫ ω, powHuber H (f ω - g ω) ∂P := by
  let J := volume.restrict (Ioc (-H) H)
  let A : ℝ × Ω → ℝ := fun z => min (f z.2) (g z.2 + z.1)
  have hI : Integrable A (J.prod P) := pow_gain_integrable_lagged_min f g hf hg hfm hgm H
  have hH' : -H ≤ H := by linarith only [hH]
  have hid (ω : Ω) : (∫ lag, A (lag, ω) ∂J) =
      H * (f ω + g ω) - H ^ 2 / 2 - powHuber H (f ω - g ω) := by
    change (∫ lag in Ioc (-H) H, min (f ω) (g ω + lag)) = _
    rw [← intervalIntegral.integral_of_le hH', pow_integral_min_eq _ _ _ hH]
  have hlinear : Integrable (fun ω => H * (f ω + g ω) - H ^ 2 / 2) P :=
    ((hf.add hg).const_mul H).sub (integrable_const _)
  have hHub : Integrable (fun ω => powHuber H (f ω - g ω)) P := by
    refine (hlinear.sub hI.integral_prod_right).congr (ae_of_all _ fun ω => ?_)
    change H * (f ω + g ω) - H ^ 2 / 2 - (∫ lag, A (lag, ω) ∂J) = _
    rw [hid]
    ring
  change (∫ lag, ∫ ω, A (lag, ω) ∂P ∂J) = _
  rw [← integral_prod A hI, integral_prod_symm A hI]
  simp_rw [hid]
  rw [integral_sub hlinear hHub]
  have hlin := integral_sub ((hf.add hg).const_mul H) (integrable_const (H ^ 2 / 2))
  simp only [Pi.add_apply] at hlin
  rw [hlin, integral_const_mul, integral_add hf hg, integral_const, probReal_univ, one_smul]

theorem pow_gain_band_mass {E : Set Ω} (hE : MeasurableSet E)
    {D : Ω → ℝ} (hD : Measurable D) :
    let S := {z : ℝ × Ω | z.2 ∈ E ∧ D z.2 + 1 < z.1 ∧ z.1 < D z.2 + 2}
    MeasurableSet S ∧ (volume.prod P) S = P E := by
  classical
  intro S
  have hm₁ : Measurable (fun z : ℝ × Ω => D z.2 + 1) :=
    (hD.comp measurable_snd).add_const _
  have hm₂ : Measurable (fun z : ℝ × Ω => D z.2 + 2) :=
    (hD.comp measurable_snd).add_const _
  have hS : MeasurableSet S := (measurable_snd hE).inter
    ((measurableSet_lt hm₁ measurable_fst).inter (measurableSet_lt measurable_fst hm₂))
  refine ⟨hS, ?_⟩
  rw [Measure.prod_apply_symm hS]
  trans ∫⁻ ω, E.indicator (fun _ => 1) ω ∂P
  · apply lintegral_congr
    intro ω
    by_cases h : ω ∈ E
    · rw [indicator_of_mem h]
      have he : (Prod.mk · ω) ⁻¹' S = Ioo (D ω + 1) (D ω + 2) := by
        ext lag
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, h, true_and, mem_Ioo]
      rw [he, Real.volume_Ioo, show D ω + 2 - (D ω + 1) = 1 by ring, ENNReal.ofReal_one]
    · rw [indicator_of_notMem h]
      have he : (Prod.mk · ω) ⁻¹' S = ∅ := by
        ext lag
        simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, h, false_and, Set.mem_empty_iff_false]
      rw [he, measure_empty]
  · rw [lintegral_indicator_const hE, one_mul]

theorem pow_gain_integrate_lag_loss (H : ℝ) (F : ℝ → ℝ)
    (hF : IntegrableOn F (Ioc (-H) H)) {L : ℝ × Ω → ℝ≥0∞}
    (hL : Measurable L) {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 0 ≤ p)
    (hbudget : (∫⁻ lag, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ)
    {S : Set (ℝ × Ω)} (hS : MeasurableSet S) (hmass : 1 / 2 ≤
      ((volume.restrict (Ioc (-H) H)).prod P).real S)
    (hbound : ∀ᵐ lag ∂volume,
      F lag ≤ (∫ ω, (L (lag, ω)).toReal ∂P) -
        2 * p * P.real ((Prod.mk lag) ⁻¹' S)) :
    (∫ lag in Ioc (-H) H, F lag) ≤ δ - p := by
  let J := volume.restrict (Ioc (-H) H)
  have hfinite : (∫⁻ z, L z ∂(J.prod P)) ≤ ENNReal.ofReal δ := by
    rw [lintegral_prod _ hL.aemeasurable]
    exact (lintegral_mono' (Measure.restrict_le_self) le_rfl).trans hbudget
  have hI := integrable_toReal_of_lintegral_ne_top hL.aemeasurable
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfinite)
  have hsum : (∫ lag, ∫ ω, (L (lag, ω)).toReal ∂P ∂J) ≤ δ := by
    rw [← integral_prod _ hI, integral_toReal hL.aemeasurable
      (ae_lt_top hL (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfinite))]
    simpa only [ENNReal.toReal_ofReal hδ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinite
  let Y : ℝ × Ω → ℝ := S.indicator (fun _ => 1)
  have hY : Integrable Y (J.prod P) := (integrable_const 1).indicator hS
  have hinner (lag : ℝ) : (∫ ω, Y (lag, ω) ∂P) = P.real ((Prod.mk lag) ⁻¹' S) := by
    change (∫ ω, ((Prod.mk lag) ⁻¹' S).indicator (fun _ : Ω => (1 : ℝ)) ω ∂P) = _
    exact integral_indicator_one (measurable_prodMk_left hS)
  have hInt : (∫ lag, ∫ ω, Y (lag, ω) ∂P ∂J) = (J.prod P).real S := by
    rw [← integral_prod _ hY]
    exact integral_indicator_one hS
  have h := integral_mono_ae hF
    (hI.integral_prod_left.sub (hY.integral_prod_left.const_mul (2 * p))) (by
      filter_upwards [ae_restrict_of_ae hbound] with lag hl
      change F lag ≤ (∫ ω, (L (lag, ω)).toReal ∂P) - 2 * p * (∫ ω, Y (lag, ω) ∂P)
      rwa [hinner])
  change (∫ lag, F lag ∂J) ≤ (∫ lag, (∫ ω, (L (lag, ω)).toReal ∂P) -
    2 * p * (∫ ω, Y (lag, ω) ∂P) ∂J) at h
  rw [integral_sub hI.integral_prod_left (hY.integral_prod_left.const_mul (2 * p)),
    integral_const_mul, hInt] at h
  linarith only [h, hsum, mul_le_mul_of_nonneg_left hmass (show 0 ≤ 2 * p by positivity)]

end FPPLattice
