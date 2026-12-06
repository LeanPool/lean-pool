/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173DriftMoment
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite-horizon state moments from a pathwise three-term energy estimate. -/

@[expose] public section

open MeasureTheory Set

namespace C173

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem nonnegative_three_term_power {a b d q : ℝ}
    (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    (2 * a + 2 * b + 2 * d) ^ q ≤
      (2 : ℝ) ^ q * (3 : ℝ) ^ (q - 1) * (a ^ q + b ^ q + d ^ q) := by
  let f : Fin 3 → ℝ := ![a, b, d]
  have hf (i : Fin 3) : 0 ≤ f i := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hd
  have hj := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := f) hq (fun i _ => hf i)
  have hs : (a + b + d) ^ q ≤ (3 : ℝ) ^ (q - 1) * (a ^ q + b ^ q + d ^ q) := by
    simpa [f, Fin.sum_univ_three, add_assoc] using hj
  rw [show 2 * a + 2 * b + 2 * d = 2 * (a + b + d) by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

/-- Three nonnegative terms in the pathwise energy envelope give an integrable energy power
and the corresponding bound on its expectation. -/
theorem stateEnergy_moment_of_majorization {μ : Measure Ω} {X A B D : Ω → ℝ} {q : ℝ}
    (hq : 1 ≤ q) (hX : AEStronglyMeasurable X μ)
    (hne : ∀ᵐ w ∂μ, 0 ≤ X w ∧ 0 ≤ A w ∧ 0 ≤ B w ∧ 0 ≤ D w)
    (he : ∀ᵐ w ∂μ, X w ≤ 2 * A w + 2 * B w + 2 * D w)
    (hA : Integrable (fun w => A w ^ q) μ)
    (hB : Integrable (fun w => B w ^ q) μ)
    (hD : Integrable (fun w => D w ^ q) μ) :
    Integrable (fun w => X w ^ q) μ ∧
      (∫ w, X w ^ q ∂μ) ≤ (2 : ℝ) ^ q * (3 : ℝ) ^ (q - 1) *
        ((∫ w, A w ^ q ∂μ) + (∫ w, B w ^ q ∂μ) + (∫ w, D w ^ q ∂μ)) := by
  let c := (2 : ℝ) ^ q * (3 : ℝ) ^ (q - 1)
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hle : (fun w => X w ^ q) ≤ᵐ[μ]
      (fun w => c * (A w ^ q + B w ^ q + D w ^ q)) := by
    filter_upwards [hne, he] with w ⟨hx, ha, hb, hd⟩ h
    exact (Real.rpow_le_rpow hx h hq0).trans (nonnegative_three_term_power hq ha hb hd)
  have hi : Integrable (fun w => c * (A w ^ q + B w ^ q + D w ^ q)) μ :=
    ((hA.add hB).add hD).const_mul _
  have hx : Integrable (fun w => X w ^ q) μ := by
    refine hi.mono' ((Real.continuous_rpow_const hq0).comp_aestronglyMeasurable hX) ?_
    filter_upwards [hne, hle] with w h h'
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg h.1 q)] using h'
  refine ⟨hx, (integral_mono_ae hx hi hle).trans_eq ?_⟩
  have hAB : Integrable (fun w => A w ^ q + B w ^ q) μ := hA.add hB
  rw [integral_const_mul, integral_add hAB hD, integral_add hA hB]

private theorem integrable_intervalIntegral_power {μ : Measure Ω} [SFinite μ] {a b : ℝ}
    (hab : a < b) {F : Ω × ℝ → ℝ} {q : ℝ} (hq : 1 ≤ q)
    (hF : Integrable F (μ.prod (volume.restrict (Ioc a b))))
    (hqF : Integrable (fun z => ‖F z‖ ^ q) (μ.prod (volume.restrict (Ioc a b))))
    (hn : ∀ᵐ w ∂μ, 0 ≤ ∫ s in a..b, F (w, s)) :
    Integrable (fun w => (∫ s in a..b, F (w, s)) ^ q) μ := by
  let ν := volume.restrict (Ioc a b)
  have hm : 0 < ν.real univ := by
    rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc_of_le hab.le]
    exact sub_pos.mpr hab
  let : NeZero ν := ⟨fun h => by simp [h] at hm⟩
  simp_rw [intervalIntegral.integral_of_le hab.le] at hn ⊢
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  let c := ν.real univ ^ q / ν.real univ
  have hi : Integrable (fun w => c * ∫ s, ‖F (w, s)‖ ^ q ∂ν) μ :=
    hqF.integral_prod_left.const_mul _
  refine hi.mono' ((Real.continuous_rpow_const hq0).comp_aestronglyMeasurable
    hF.integral_prod_left.aestronglyMeasurable) ?_
  filter_upwards [hn, hF.prod_right_ae, hqF.prod_right_ae] with w hnw hw hqw
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hnw q), ← Real.norm_of_nonneg hnw]
  exact norm_integral_rpow_le hq hw hqw

/-- This bound applies to the exact pathwise energy estimate with an integrable
initial energy, integrated forcing and endpoint forcing energy. -/
theorem stateEnergy_moment_of_interval_envelope {μ : Measure Ω} [IsFiniteMeasure μ]
    {t H : ℝ} (ht : 0 < t) (htH : t ≤ H) {X A D : Ω → ℝ} {F : Ω × ℝ → ℝ}
    {q M : ℝ} (hq : 1 ≤ q) (hM0 : 0 ≤ M) (hX : AEStronglyMeasurable X μ)
    (hne : ∀ᵐ w ∂μ, 0 ≤ X w ∧ 0 ≤ A w ∧ 0 ≤ (∫ s in 0..t, F (w, s)) ∧ 0 ≤ D w)
    (he : ∀ᵐ w ∂μ, X w ≤ 2 * A w + 2 * (∫ s in 0..t, F (w, s)) + 2 * D w)
    (hA : Integrable (fun w => A w ^ q) μ) (hD : Integrable (fun w => D w ^ q) μ)
    (hF : Integrable F (μ.prod (volume.restrict (Ioc 0 t))))
    (hqF : Integrable (fun z => ‖F z‖ ^ q) (μ.prod (volume.restrict (Ioc 0 t))))
    (hM : ∀ᵐ s ∂(volume.restrict (Ioc 0 t)), (∫ w, ‖F (w, s)‖ ^ q ∂μ) ≤ M) :
    Integrable (fun w => X w ^ q) μ ∧
      (∫ w, X w ^ q ∂μ) ≤ (2 : ℝ) ^ q * (3 : ℝ) ^ (q - 1) *
        ((∫ w, A w ^ q ∂μ) + H ^ q * M + (∫ w, D w ^ q ∂μ)) := by
  have hB := integrable_intervalIntegral_power ht hq hF hqF (hne.mono (fun _ h => h.2.2.1))
  obtain ⟨hXi, hXiBound⟩ := stateEnergy_moment_of_majorization hq hX hne he hA hB hD
  refine ⟨hXi, hXiBound.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  apply add_le_add_right
  have heq :
      (fun w => (∫ s in 0..t, F (w, s)) ^ q) =ᵐ[μ]
        (fun w => ‖∫ s in 0..t, F (w, s)‖ ^ q) := by
    filter_upwards [hne] with w hw
    rw [Real.norm_of_nonneg hw.2.2.1]
  rw [integral_congr_ae heq]
  exact (by simpa only [sub_zero] using
    integral_norm_intervalIntegral_rpow_le ht hq hF hqF hM :
      (∫ w, ‖∫ s in 0..t, F (w, s)‖ ^ q ∂μ) ≤ t ^ q * M).trans
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.le htH (zero_le_one.trans hq)) hM0)

end C173
