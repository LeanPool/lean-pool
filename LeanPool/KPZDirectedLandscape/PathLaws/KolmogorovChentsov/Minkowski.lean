/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.KolmogorovChentsov.RpowBasic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# KC-01b: Minkowski's inequality for finite and countable sums, all `ν > 0`

Interface of helper item KC-01b. With `ρ = max ν 1`, the functional `F ↦ (∫⁻ F ^ ν) ^ (1 / ρ)` is
subadditive: Minkowski for `ν ≥ 1`, subadditivity of `x ↦ x ^ ν` for `ν ≤ 1`.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory
open scoped ENNReal

/-- Minkowski bounds the moment root of a finite sum for every positive exponent
(Krätschmer–Urusov, Theorem 1.1, moment estimate). -/
theorem lintegral_rpow_finsetSum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) {ν : ℝ}
    (hν : 0 < ν) :
    (∫⁻ ω, (∑ i ∈ s, f i ω) ^ ν ∂μ) ^ (1 / max ν 1) ≤
      ∑ i ∈ s, (∫⁻ ω, f i ω ^ ν ∂μ) ^ (1 / max ν 1) := by
  classical
  rcases le_total ν 1 with hsmall | hlarge
  · rw [max_eq_right hsmall]
    simp only [div_one, ENNReal.rpow_one]
    calc
      _ ≤ ∫⁻ ω, ∑ i ∈ s, f i ω ^ ν ∂μ :=
        lintegral_mono fun ω => rpow_finsetSum_le_sum_rpow s (fun i => f i ω) hν hsmall
      _ = _ := lintegral_finsetSum' s fun i hi => (hf i hi).pow_const ν
  · rw [max_eq_left hlarge]
    induction s using Finset.induction_on with
    | empty => simp [hν]
    | insert i s hi ih =>
      have hfi := hf i (Finset.mem_insert_self i s)
      have hfs : ∀ j ∈ s, AEMeasurable (f j) μ :=
        fun j hj => hf j (Finset.mem_insert_of_mem hj)
      simp only [Finset.sum_insert hi]
      have hadd := ENNReal.lintegral_Lp_add_le hfi
        (Finset.aemeasurable_fun_sum s hfs) hlarge
      simp only [Pi.add_apply] at hadd
      exact hadd.trans (add_le_add (le_refl _) (ih hfs))

/-- Minkowski bounds the moment root of a countable sum for every positive exponent
(Krätschmer–Urusov, Theorem 1.1, moment estimate). -/
theorem lintegral_rpow_tsum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [Countable ι]
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) {ν : ℝ} (hν : 0 < ν) :
    (∫⁻ ω, (∑' i, f i ω) ^ ν ∂μ) ^ (1 / max ν 1) ≤
      ∑' i, (∫⁻ ω, f i ω ^ ν ∂μ) ^ (1 / max ν 1) := by
  classical
  have hp : 0 < 1 / max ν 1 := one_div_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right ν 1))
  have hpow (ω : Ω) : (∑' i, f i ω) ^ ν =
      ⨆ s : Finset ι, (∑ i ∈ s, f i ω) ^ ν := by
    rw [tsum_eq_iSup_sum]
    exact (ENNReal.orderIsoRpow ν hν).map_iSup _
  simp_rw [hpow]
  rw [lintegral_iSup_directed]
  · have hout := (ENNReal.orderIsoRpow (1 / max ν 1) hp).map_iSup
      (fun s : Finset ι => ∫⁻ ω, (∑ i ∈ s, f i ω) ^ ν ∂μ)
    simp only [ENNReal.orderIsoRpow_apply] at hout
    rw [hout]
    exact iSup_le fun s => (lintegral_rpow_finsetSum_le s (fun i _ => hf i) hν).trans
      (sum_le_tsum s)
  · intro s
    exact (Finset.aemeasurable_fun_sum s (fun i _ => hf i)).pow_const ν
  · intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · exact fun ω =>
        ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset Finset.subset_union_left) hν.le
    · exact fun ω =>
        ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset Finset.subset_union_right) hν.le

end PathLaws

end
