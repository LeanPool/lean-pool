/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The covariance test from the integral drop under an ordered coupling. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace FPPLattice

theorem int_covariance_bound_of_conditioning_coupling {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℝ)
    (hT : MemLp T 2 P) {A H : Set Ω} (hA : MeasurableSet A) (hH : MeasurableSet H)
    (hpos : 0 < P A) {d : ℝ} (_hd : 0 ≤ d)
    (J : Measure (Ω × Ω)) (hfst : J.map Prod.fst = P)
    (hsnd : J.map Prod.snd = (P A)⁻¹ • P.restrict A)
    (hmono : ∀ᵐ z ∂J, T z.2 ≤ T z.1)
    (hdrop : ∀ᵐ z ∂J, z.1 ∈ H → T z.2 + d ≤ T z.1) :
    d * (P H).toReal ≤ -covariance T (fun ω => (A.indicator (fun _ => 1) ω : ℝ) /
      (P A).toReal - 1) P := by
  have hTi : Integrable T P := hT.integrable (by norm_num)
  have hTc : Integrable T (J.map Prod.snd) := by
    rw [hsnd]
    exact hTi.integrableOn.smul_measure (by simpa using hpos.ne')
  have h1 : Integrable (fun z : Ω × Ω => T z.1) J :=
    (integrable_map_measure (hfst ▸ hTi.aestronglyMeasurable)
      measurable_fst.aemeasurable).mp (hfst ▸ hTi)
  have h2 : Integrable (fun z : Ω × Ω => T z.2) J :=
    (integrable_map_measure hTc.aestronglyMeasurable measurable_snd.aemeasurable).mp hTc
  let I : Ω → ℝ := H.indicator (fun _ => d)
  have hI : Integrable I (J.map Prod.fst) := by
    rw [hfst]
    exact (integrable_const d).indicator hH
  have hIJ : Integrable (fun z : Ω × Ω => I z.1) J :=
    (integrable_map_measure hI.aestronglyMeasurable measurable_fst.aemeasurable).mp hI
  have hi : ∫ ω, I ω ∂P = d * (P H).toReal := by
    rw [show I = H.indicator (fun _ => d) from rfl, integral_indicator_const d hH]
    simp [smul_eq_mul, mul_comm, Measure.real]
  have hbound : d * (P H).toReal ≤
      (∫ ω, T ω ∂P) - (∫ ω in A, T ω ∂P) / (P A).toReal := by
    calc
      d * (P H).toReal = ∫ z, I z.1 ∂J := by
        rw [← integral_map measurable_fst.aemeasurable hI.aestronglyMeasurable, hfst, hi]
      _ ≤ ∫ z, T z.1 - T z.2 ∂J := by
        apply integral_mono_ae hIJ (h1.sub h2)
        filter_upwards [hmono, hdrop] with z hm hdz
        change I z.1 ≤ T z.1 - T z.2
        by_cases hz : z.1 ∈ H
        · simpa only [I, indicator_of_mem hz, le_sub_iff_add_le, add_comm] using hdz hz
        · simpa only [I, indicator_of_notMem hz, sub_nonneg] using hm
      _ = _ := by
        have hTf : Integrable T (J.map Prod.fst) := by rwa [hfst]
        rw [integral_sub h1 h2,
          ← integral_map measurable_fst.aemeasurable hTf.aestronglyMeasurable,
          ← integral_map measurable_snd.aemeasurable hTc.aestronglyMeasurable,
          hfst, hsnd, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
          div_eq_inv_mul]
  let K : Ω → ℝ := fun ω => A.indicator (fun _ => 1) ω / (P A).toReal
  have hK : MemLp K 2 P := by
    have hIA : MemLp (A.indicator (fun _ => (1 : ℝ))) 2 P :=
      memLp_indicator_const 2 hA.nullMeasurableSet 1 (Or.inr (measure_ne_top P A))
    simpa only [K, div_eq_mul_inv] using hIA.mul_const ((P A).toReal⁻¹)
  have hEK : ∫ ω, K ω ∂P = 1 := by
    dsimp only [K]
    rw [integral_div, integral_indicator_const 1 hA, smul_eq_mul, mul_one, Measure.real,
      div_self (ENNReal.toReal_ne_zero.mpr ⟨hpos.ne', measure_ne_top P A⟩)]
  have hTK : ∫ ω, T ω * K ω ∂P = (∫ ω in A, T ω ∂P) / (P A).toReal := by
    have hprod : (fun ω => T ω * K ω) =
        fun ω => A.indicator T ω / (P A).toReal := by
      funext ω
      by_cases hw : ω ∈ A <;> simp [K, hw, div_eq_mul_inv]
    rw [hprod, integral_div, integral_indicator hA]
  change d * (P H).toReal ≤ -covariance T (fun ω => K ω - 1) P
  rw [covariance_sub_const_right (hK.integrable (by norm_num)), covariance_eq_sub hT hK]
  change d * (P H).toReal ≤ -((∫ ω, T ω * K ω ∂P) - (∫ ω, T ω ∂P) * ∫ ω, K ω ∂P)
  rw [hTK, hEK, mul_one, neg_sub]
  exact hbound

end FPPLattice
