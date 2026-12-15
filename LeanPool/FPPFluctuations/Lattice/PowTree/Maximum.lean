/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Real

/-! Finite simultaneous envelopes from individual exponential tails. -/

public section

namespace FPPLattice

open MeasureTheory Set
open scoped ENNReal

/-- Truncating at a square threshold controls the expected overshoot by an exponentially
small multiple of the tail scale. -/
theorem powTree_integral_overshoot_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {Y : Ω → ℝ}, Integrable Y P → ∀ {b d : ℝ}, 0 < b → 1 ≤ d →
      (∀ x : ℝ, 1 ≤ x → P {ω | b * x ^ 2 < Y ω} ≤ ENNReal.ofReal (Real.exp (-x))) →
      (∫ ω, max (Y ω - 2 * b * d ^ 2) 0 ∂P) ≤ 2 * b * Real.exp (-d) * K := by
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let G := fun v : ℝ => Real.exp (-Real.sqrt v)
  have hG : Integrable G ν := by
    have h := integrableOn_rpow_mul_exp_neg_rpow (p := (1 / 2 : ℝ)) (s := 0)
      (by norm_num) (by norm_num)
    simpa only [IntegrableOn, ν, G, Real.rpow_zero, one_mul, ← Real.sqrt_eq_rpow] using h
  refine ⟨∫ v, G v ∂ν, integral_nonneg (fun _ => (Real.exp_pos _).le), ?_⟩
  intro Y hY b d hb hd htail
  let U := fun ω => max (Y ω / (2 * b) - d ^ 2) 0
  have hb' : 0 < 2 * b := by positivity
  have hU : Integrable U P := ((hY.div_const _).sub (integrable_const _)).sup (integrable_const _)
  have hrel : (fun ω => max (Y ω - 2 * b * d ^ 2) 0) = fun ω => (2 * b) * U ω := by
    funext ω
    dsimp only [U]
    rw [mul_max_of_nonneg _ _ hb'.le, mul_zero, mul_sub,
      show 2 * b * (Y ω / (2 * b)) = Y ω by field_simp]
  have htail' : ∀ᵐ v ∂ν, P.real {ω | v < U ω} ≤ Real.exp (-d) * G v := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    have hv₀ : 0 < v := hv
    have hx : 1 ≤ d + Real.sqrt v := hd.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    have ht : b * (d + Real.sqrt v) ^ 2 ≤ 2 * b * (v + d ^ 2) := by
      have hh := Real.sq_sqrt hv₀.le
      have h := (show (d + Real.sqrt v) ^ 2 ≤ 2 * (v + d ^ 2) by
        nlinarith only [hh, sq_nonneg (d - Real.sqrt v)])
      calc
        _ ≤ b * (2 * (v + d ^ 2)) := mul_le_mul_of_nonneg_left h hb.le
        _ = _ := by ring
    have hsub : {ω | v < U ω} ⊆ {ω | b * (d + Real.sqrt v) ^ 2 < Y ω} := by
      intro ω hω
      change v < max (Y ω / (2 * b) - d ^ 2) 0 at hω
      have h := (lt_max_iff.mp hω).resolve_right (not_lt_of_ge hv₀.le)
      have hh := (lt_div_iff₀ hb').mp (show v + d ^ 2 < Y ω / (2 * b) by linarith only [h])
      exact ht.trans_lt (by rwa [mul_comm])
    have hh := (measure_mono hsub).trans (htail _ hx)
    have h := (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (Real.exp_pos _).le).mp hh
    simpa only [G, measureReal_def, ← Real.exp_add, neg_add_rev, add_comm] using h
  have hmeasure : Integrable (fun v => P.real {ω | v < U ω}) ν := by
    apply (hG.const_mul (Real.exp (-d))).mono'
    · have hmono : Antitone (fun v : ℝ => P {ω | v < U ω}) :=
        fun _ _ huv => measure_mono (fun _ hω => huv.trans_lt hω)
      exact hmono.measurable.ennreal_toReal.aestronglyMeasurable
    · filter_upwards [htail'] with v hv
      simpa only [Real.norm_of_nonneg measureReal_nonneg] using hv
  rw [hrel, integral_const_mul, hU.integral_eq_integral_meas_lt
    (ae_of_all _ fun _ => le_max_right _ _)]
  calc
    _ ≤ (2 * b) * ∫ v, Real.exp (-d) * G v ∂ν :=
      mul_le_mul_of_nonneg_left (integral_mono_ae hmeasure (hG.const_mul _) htail') hb'.le
    _ = _ := by rw [integral_const_mul]; ring

/-- A common envelope for finitely many variables with the same tail bound. -/
theorem powTree_exists_maximum_envelope {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ∃ K : ℝ, 0 < K ∧ ∀ {ι : Type*} (I : Finset ι) (Y : ι → Ω → ℝ)
      {b d : ℝ}, 0 < b → 1 ≤ d → (I.card : ℝ) ≤ Real.exp d →
      (∀ i ∈ I, Integrable (Y i) P) →
      (∀ i ∈ I, ∀ x : ℝ, 1 ≤ x →
        P {ω | b * x ^ 2 < Y i ω} ≤ ENNReal.ofReal (Real.exp (-x))) →
      ∃ V : Ω → ℝ, Integrable V P ∧ (∀ ω, 0 ≤ V ω) ∧
        (∫ ω, V ω ∂P) ≤ K * b * d ^ 2 ∧ ∀ i ∈ I, ∀ ω, Y i ω ≤ V ω := by
  obtain ⟨K, hK, hovershoot⟩ := powTree_integral_overshoot_le P
  refine ⟨2 * (1 + K), by positivity, ?_⟩
  intro ι I Y b d hb hd hcard hY htail
  let A := 2 * b * d ^ 2
  let U := fun i ω => max (Y i ω - A) 0
  have hU (i) (hi : i ∈ I) : Integrable (U i) P :=
    ((hY i hi).sub (integrable_const _)).sup (integrable_const 0)
  have hnonneg (i ω) : 0 ≤ U i ω := le_max_right _ _
  refine ⟨fun ω => A + ∑ i ∈ I, U i ω,
    (integrable_const A).add (integrable_finsetSum _ hU),
    fun ω => add_nonneg (by dsimp [A]; positivity) (Finset.sum_nonneg fun i _ => hnonneg i ω),
    ?_, ?_⟩
  · rw [integral_add (integrable_const _) (integrable_finsetSum _ hU),
      integral_finsetSum _ hU]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hsum : ∑ i ∈ I, ∫ ω, U i ω ∂P ≤ 2 * b * K := by
      calc
        _ ≤ ∑ _i ∈ I, (2 * b * Real.exp (-d) * K) :=
          Finset.sum_le_sum fun i hi => hovershoot (hY i hi) hb hd (htail i hi)
        _ = (I.card : ℝ) * (2 * b * Real.exp (-d) * K) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
        _ ≤ Real.exp d * (2 * b * Real.exp (-d) * K) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * b * K := by
          rw [show Real.exp d * (2 * b * Real.exp (-d) * K) =
            (Real.exp d * Real.exp (-d)) * (2 * b * K) by ring, ← Real.exp_add,
            add_neg_cancel, Real.exp_zero, one_mul]
    have hd' : 1 ≤ d ^ 2 := one_le_pow₀ hd
    have h := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 2 * b * K by positivity)
    dsimp [A]
    nlinarith only [hsum, h]
  · classical
    intro i hi ω
    have h := Finset.single_le_sum (f := fun i => U i ω) (fun j _ => hnonneg j ω) hi
    have h' : Y i ω - A ≤ U i ω := le_max_left _ _
    linarith only [h, h']

end FPPLattice
