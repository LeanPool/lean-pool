/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
import LeanPool.FPPFluctuations.Arr.Abstract.Integral
import LeanPool.FPPFluctuations.Arr.Point.Unity
import LeanPool.FPPFluctuations.Many.Rise
import LeanPool.FPPFluctuations.Negative.Core
import LeanPool.FPPFluctuations.Record.Basic
import LeanPool.FPPFluctuations.IsotropicVariance.Infra.TimeConstant.Limit
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Negative fluctuations at records

Failure of the record tail bound forces the axial marginal of a subsequential
limit to be nonnegative. The corrected marginal identity and spatial continuity
then give nonnegativity of the whole corrected unit field, contradicting the
limit-field argument in Lemma `negative` (paper/growth.tex, lines 297–311).
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Filter Set
open FPPFluctuations.Arr FPPFluctuations.Record
open scoped ENNReal Topology
open Topology

namespace FPPFluctuations.Negative

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem continuous_neg_unit_eval : Continuous (fun ζ : FieldArray => ζ unitPair (0, 0)) :=
  (continuous_eval_const (0, 0)).comp (continuous_apply unitPair)

private theorem neg_envelope_pos (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) :
    0 < envelope X s :=
  (Real.rpow_pos_of_pos (zero_lt_one.trans_le hs) _).trans_le (trialScale_envelope X hs).2.1

private theorem prelimLaw_measure_unit_le (X : Setting.{u} 1) {s : ℝ} (hs : 1 ≤ s) (c : ℝ) :
    (prelimLaw X s (envelope X s) : Measure FieldArray) {ζ | ζ unitPair (0, 0) ≤ -c} =
      X.P {ω | X.TRV s ω ≤ s - c * envelope X s} := by
  change (X.P.map (prelimField X s (envelope X s))) {ζ | ζ unitPair (0, 0) ≤ -c} = _
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_prelimField X s (envelope X s))
    (isClosed_le continuous_neg_unit_eval continuous_const).measurableSet]
  congr 1
  ext ω
  change (prelimField X s (envelope X s) ω unitPair (0, 0) ≤ -c) ↔ _
  rw [prelimField_unitPair_zero, div_le_iff₀ (neg_envelope_pos X hs)]
  change X.TRV s ω - s ≤ -c * envelope X s ↔ X.TRV s ω ≤ s - c * envelope X s
  rw [sub_le_iff_le_add, neg_mul, sub_eq_add_neg, add_comm s]

private theorem ae_unit_eval_nonneg_of_vanishing_tail {ν : ℕ → ProbabilityMeasure FieldArray}
    {μ : ProbabilityMeasure FieldArray} (hν : Tendsto ν atTop (𝓝 μ))
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (htail : ∀ k, (ν k : Measure FieldArray) {ζ | ζ unitPair (0, 0) ≤ -a k} ≤
      ENNReal.ofReal (a k)) :
    ∀ᵐ ζ ∂(μ : Measure FieldArray), 0 ≤ ζ unitPair (0, 0) := by
  have hsmall (b : ℝ) (hb : 0 < b) :
      (μ : Measure FieldArray) {ζ | ζ unitPair (0, 0) < -b} = 0 := by
    let G : Set FieldArray := {ζ | ζ unitPair (0, 0) < -b}
    have hG : IsOpen G := isOpen_lt continuous_neg_unit_eval continuous_const
    have hle : ∀ᶠ k in atTop, (ν k : Measure FieldArray) G ≤ ENNReal.ofReal (a k) := by
      filter_upwards [ha.eventually_lt_const hb] with k hk
      refine (measure_mono ?_).trans (htail k)
      intro ζ hζ
      exact (show ζ unitPair (0, 0) < -b from hζ).le.trans (neg_le_neg hk.le)
    have htop : Tendsto (fun k => ENNReal.ofReal (a k)) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using (ENNReal.continuous_ofReal.tendsto
        0).comp ha
    apply le_antisymm _ bot_le
    calc
      _ ≤ atTop.liminf (fun k => (ν k : Measure FieldArray) G) :=
        ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG
      _ ≤ atTop.limsup (fun k => ENNReal.ofReal (a k)) :=
        liminf_le_limsup_of_frequently_le hle.frequently
      _ = 0 := htop.limsup_eq
  have hall (j : ℕ) : ∀ᵐ ζ ∂(μ : Measure FieldArray),
      -(1 / ((j : ℝ) + 1)) ≤ ζ unitPair (0, 0) := by
    simpa only [ae_iff, not_le] using hsmall (1 / ((j : ℝ) + 1)) (by positivity)
  filter_upwards [ae_all_iff.mpr hall] with ζ hζ
  have hzero : Tendsto (fun j : ℕ => -(1 / ((j : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
  exact le_of_tendsto' hzero hζ

private theorem ae_kin_le_of_unit_marginal {μ : Measure FieldArray}
    (hzero : ∀ᵐ ζ ∂μ, 0 ≤ ζ unitPair (0, 0))
    (hmap : ∀ x y : ℝ,
      μ.map (fun ζ => ζ unitPair (x, y) - kin 1 x y) = μ.map (fun ζ => ζ unitPair (0, 0))) :
    ∀ᵐ ζ ∂μ, ∀ x y : ℝ, kin 1 x y ≤ ζ unitPair (x, y) := by
  have hpoint (x y : ℝ) : ∀ᵐ ζ ∂μ, kin 1 x y ≤ ζ unitPair (x, y) := by
    have hcont : Continuous (fun ζ : FieldArray => ζ unitPair (x, y) - kin 1 x y) :=
      ((continuous_eval_const (x, y)).comp (continuous_apply unitPair)).sub
        continuous_const
    have h := congrArg (fun ν : Measure ℝ => ν (Iio 0)) (hmap x y)
    rw [Measure.map_apply hcont.measurable measurableSet_Iio,
      Measure.map_apply continuous_neg_unit_eval.measurable measurableSet_Iio] at h
    have hz : μ ((fun ζ : FieldArray => ζ unitPair (0, 0)) ⁻¹' Iio 0) = 0 := by
      change μ {ζ | ζ unitPair (0, 0) < 0} = 0
      simpa only [ae_iff, not_le] using hzero
    have hh := h.trans hz
    change μ {ζ | ζ unitPair (x, y) - kin 1 x y < 0} = 0 at hh
    simpa only [ae_iff, not_le, sub_lt_zero] using hh
  let castPair : ℚ × ℚ → ℝ × ℝ := Prod.map Rat.cast Rat.cast
  have hdense : DenseRange castPair := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hrat (q : ℚ × ℚ) : ∀ᵐ ζ ∂μ, kin 1 (castPair q).1 (castPair q).2 ≤ ζ unitPair (castPair q) :=
    hpoint _ _
  filter_upwards [ae_all_iff.mpr hrat] with ζ hζ
  let S : Set (ℝ × ℝ) := {z | kin 1 z.1 z.2 ≤ ζ unitPair z}
  have hS : IsClosed S := isClosed_le
    (((continuous_snd.sub continuous_fst).pow 2).div_const _) (ζ unitPair).continuous
  have hsub : range castPair ⊆ S := range_subset_iff.mpr hζ
  exact fun x y => closure_minimal hsub hS (hdense (x, y))

private theorem prelimLaw_unit_eval_square_bound (m M : ℝ) (X : Setting.{u} 1)
    (hn : X.IsNormalized) (hm : 0 < m) (hρ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    {L : ℕ → ℝ} (hL : IsRecordSeq X L) :
    ∀ᶠ k in atTop, ∫⁻ ζ, ENNReal.ofReal (ζ unitPair (0, 0) ^ 2)
      ∂(prelimLaw X (L k) (envelope X (L k)) : Measure FieldArray) ≤ 4 := by
  obtain ⟨L₀, hL₀⟩ := lintegral_exp_prelim_unit_eq_two m M X hn hm hρ
  filter_upwards [hL.2.eventually_ge_atTop L₀] with k hk
  let s := L k
  let A := envelope X s
  have hmeas : Measurable (fun ζ : FieldArray => ENNReal.ofReal (Real.exp |ζ unitPair (0, 0)|)) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      continuous_neg_unit_eval.abs)).measurable
  have hexp : ∫⁻ ζ, ENNReal.ofReal (Real.exp |ζ unitPair (0, 0)|)
      ∂(prelimLaw X s A : Measure FieldArray) = 2 := by
    change (∫⁻ ζ, ENNReal.ofReal (Real.exp |ζ unitPair (0, 0)|)
      ∂(X.P.map (prelimField X s A))) = 2
    rw [lintegral_map' hmeas.aemeasurable
      (aemeasurable_prelimField X s A)]
    simpa only [prelimField, ContinuousMap.coe_mk, unitPair, pair, TimePair.u, TimePair.v,
      Rat.cast_zero, Rat.cast_one] using hL₀ s hk (hL.1 k)
  calc
    _ ≤ ∫⁻ ζ, (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp |ζ unitPair (0, 0)|)
        ∂(prelimLaw X s A : Measure FieldArray) := by
      apply lintegral_mono
      intro ζ
      let z := ζ unitPair (0, 0)
      have h := Real.pow_div_factorial_le_exp |z| (abs_nonneg z) 2
      norm_num [sq_abs] at h
      change ENNReal.ofReal (z ^ 2) ≤ (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp |z|)
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [h])
    _ = 4 := by
      rw [lintegral_const_mul _ hmeas, hexp]
      norm_num

private theorem prelimLaw_unit_eval_mean_nonneg (X : Setting.{u} 1) (hn : X.IsNormalized)
    {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ ∫ ζ, ζ unitPair (0, 0) ∂(prelimLaw X s (envelope X s) : Measure FieldArray) := by
  change 0 ≤ ∫ ζ, ζ unitPair (0, 0) ∂(X.P.map (prelimField X s (envelope X s)))
  rw [integral_map (aemeasurable_prelimField X s (envelope X s))
    continuous_neg_unit_eval.measurable.aestronglyMeasurable]
  simp_rw [prelimField_unitPair_zero X s (envelope X s)]
  rw [integral_div, integral_sub (Infra.TimeConstant.integrable_TRV X s) (integrable_const s),
    integral_const, probReal_univ, one_smul]
  exact div_nonneg (sub_nonneg.mpr (Infra.TimeConstant.mean_ge_of_isNormalized X hn
    (zero_le_one.trans hs))) (neg_envelope_pos X hs).le

private theorem unit_eval_tail_of_arrLimit (X : Setting.{u} 1) {L : ℕ → ℝ}
    {μ : ProbabilityMeasure FieldArray} (hL : IsRecordSeq X L) (hμ : IsArrLimit X L μ)
    {c p L₀ : ℝ} (htail : ∀ s : ℝ, L₀ ≤ s → IsRecord X s →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV s ω ≤ s - c * envelope X s}) :
    ENNReal.ofReal p ≤ (μ : Measure FieldArray) {ζ | ζ unitPair (0, 0) ≤ -c} := by
  let F : Set FieldArray := {ζ | ζ unitPair (0, 0) ≤ -c}
  have hF : IsClosed F := isClosed_le continuous_neg_unit_eval continuous_const
  have hevent : ∀ᶠ k in atTop,
      ENNReal.ofReal p ≤ (prelimLaw X (L k) (envelope X (L k)) : Measure FieldArray) F := by
    filter_upwards [hL.2.eventually_ge_atTop L₀] with k hk
    simpa only [F, prelimLaw_measure_unit_le X (hL.1 k).1] using htail (L k) hk (hL.1 k)
  exact (le_limsup_of_frequently_le hevent.frequently).trans
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hμ hF)

private theorem unit_eval_variance_ge {μ : ProbabilityMeasure FieldArray}
    (hLp : MemLp (fun ζ : FieldArray => ζ unitPair (0, 0)) 2 (μ : Measure FieldArray))
    (hmean : 0 ≤ ∫ ζ, ζ unitPair (0, 0) ∂(μ : Measure FieldArray))
    {c p : ℝ} (hc : 0 < c)
    (htail : ENNReal.ofReal p ≤ (μ : Measure FieldArray) {ζ | ζ unitPair (0, 0) ≤ -c}) :
    p * c ^ 2 ≤ variance (fun ζ : FieldArray => ζ unitPair (0, 0)) (μ : Measure FieldArray) := by
  let f : FieldArray → ℝ := fun ζ => ζ unitPair (0, 0)
  let a := ∫ ζ, f ζ ∂(μ : Measure FieldArray)
  have hsub : {ζ | f ζ ≤ -c} ⊆ {ζ | c ≤ |f ζ - a|} := by
    intro ζ hζ
    change f ζ ≤ -c at hζ
    change c ≤ |f ζ - a|
    have ha : 0 ≤ a := hmean
    exact (by linarith only [ha, hζ] : c ≤ -(f ζ - a)).trans (neg_le_abs _)
  have hbound := (htail.trans (measure_mono hsub)).trans (meas_ge_le_variance_div_sq hLp hc)
  have hnonneg : 0 ≤ variance f (μ : Measure FieldArray) / c ^ 2 :=
    div_nonneg (variance_nonneg _ _) (sq_nonneg _)
  exact (le_div_iff₀ (sq_pos_of_pos hc)).mp ((ENNReal.ofReal_le_ofReal_iff hnonneg).mp hbound)

section ArrInputs

variable
  (hExists : ∀ (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L : ℕ → ℝ) (_hL : IsRecordSeq X L),
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : ProbabilityMeasure FieldArray, IsArrLimit X (L ∘ φ) μ)
  (hTimeShift : ∀ (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (_ : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (_ : IsArrLimit X L μ) (r : ℚ),
    (μ : Measure FieldArray).map (timeShift r) = μ)
  (hComposable : ∀ (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (_ : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (_ : IsArrLimit X L μ),
    ∀ᵐ ζ ∂(μ : Measure FieldArray), IsComposable ζ)
  (hSteps : ∀ (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (_ : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (_ : IsArrLimit X L μ) (n : ℕ) (t : Fin (n + 1) → ℚ)
    (ht : StrictMono t),
    iIndepFun (fun (i : Fin n) (ζ : FieldArray) =>
      ζ (pair (t i.castSucc) (t i.succ) (ht i.castSucc_lt_succ))) (μ : Measure FieldArray))
  (hMarginal : ∀ (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (_ : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (_ : IsArrLimit X L μ) (p : TimePair) (x y : ℝ),
    (μ : Measure FieldArray).map (fun ζ => ζ p (x, y) - kin p.dur x y) =
      (μ : Measure FieldArray).map (fun ζ => ζ (pair 0 p.dur p.dur_pos) (0, 0)))
  (hUnity : ∀ (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (_ : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (_ : IsArrLimit X L μ),
    ∫⁻ ζ, ENNReal.ofReal (Real.exp |ζ unitPair (0, 0)|) ∂(μ : Measure FieldArray) = 2)
  (hPressure : ∀ (m M : ℝ), ∃ b₀ : ℕ, 0 < b₀ ∧
    ∀ (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (L : ℕ → ℝ) (_ : IsRecordSeq X L)
    (μ : ProbabilityMeasure FieldArray) (_ : IsArrLimit X L μ) (r : ℚ) (hr : 0 < r) (h lam : ℝ),
    0 < h → 0 < lam →
      1 ≤ ∑' j : ℤ, (∫⁻ ζ, ENNReal.ofReal (Real.exp (-lam * cellMin ζ (pair 0 r hr) h j))
        ∂(μ : Measure FieldArray)) ^ ((b₀ : ℝ)⁻¹))

include hTimeShift hComposable hSteps hUnity hPressure in
/-- The properties of Lemma `arr` exclude a nonnegative corrected unit field. -/
theorem false_of_ae_kin_le_of_isArrLimit_of_arr (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized)
    (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) {L : ℕ → ℝ} (_ : IsRecordSeq X L)
    {μ : ProbabilityMeasure FieldArray} (_ : IsArrLimit X L μ)
    (hnn : ∀ᵐ ζ ∂(μ : Measure FieldArray), ∀ x y : ℝ, kin 1 x y ≤ ζ unitPair (x, y)) : False := by
  rename_i hn hm hρ hL hμ
  obtain ⟨b₀, hb₀, hp⟩ := hPressure m M
  exact false_of_ae_kin_le_of_limitProps (μ : Measure FieldArray) b₀ hb₀
    (hTimeShift m M X hn hm hρ hL hμ) (hSteps m M X hn hm hρ hL hμ)
    (hComposable m M X hn hm hρ hL hμ) (hUnity m M X hn hm hρ hL hμ)
    (hp X hn hm hρ L hL μ hμ) hnn

include hExists hTimeShift hComposable hSteps hMarginal hUnity hPressure in
/-- Lemma `negative` (neg), conditional on the limit properties of Lemma `arr`. -/
theorem neg_of_record_of_arr (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized) (_ : 0 < m)
    (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ c p L₀ : ℝ, 0 < c ∧ 0 < p ∧ ∀ L : ℝ, L₀ ≤ L → IsRecord X L →
      ENNReal.ofReal p ≤ X.P {ω | X.TRV L ω ≤ L - c * envelope X L} := by
  rename_i hn hm hρ
  by_contra hneg
  let a (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hfail (j : ℕ) : ∃ s : ℝ, (j : ℝ) ≤ s ∧ IsRecord X s ∧
      X.P {ω | X.TRV s ω ≤ s - a j * envelope X s} < ENNReal.ofReal (a j) := by
    have ha : 0 < a j := by dsimp only [a]; positivity
    by_contra h
    apply hneg
    refine ⟨a j, a j, j, ha, ha, fun s hs hrec => ?_⟩
    by_contra hle
    exact h ⟨s, hs, hrec, lt_of_not_ge hle⟩
  choose L hLge hLrec hLtail using hfail
  have hL : IsRecordSeq X L :=
    ⟨hLrec, tendsto_atTop_mono hLge tendsto_natCast_atTop_atTop⟩
  obtain ⟨φ, hφ, μ, hμ⟩ := hExists m M X hn hm hρ L hL
  have ha : Tendsto (a ∘ φ) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hzero := ae_unit_eval_nonneg_of_vanishing_tail hμ ha fun k => by
    simp only [Function.comp_apply]
    rw [prelimLaw_measure_unit_le X (hLrec (φ k)).1]
    exact (hLtail (φ k)).le
  have hunit (x y : ℝ) :
      (μ : Measure FieldArray).map (fun ζ => ζ unitPair (x, y) - kin 1 x y) =
        (μ : Measure FieldArray).map (fun ζ => ζ unitPair (0, 0)) := by
    have hd : unitPair.dur = 1 := by norm_num [unitPair, pair, TimePair.dur]
    have hp : pair 0 unitPair.dur unitPair.dur_pos = unitPair :=
      Subtype.ext (congrArg (Prod.mk 0) hd)
    have h := hMarginal m M X hn hm hρ (hL.comp hφ) hμ unitPair x y
    rw [hp] at h
    simpa only [hd, Rat.cast_one] using h
  exact false_of_ae_kin_le_of_isArrLimit_of_arr hTimeShift hComposable hSteps hUnity hPressure
    m M X hn hm hρ (hL.comp hφ) hμ (ae_kin_le_of_unit_marginal hzero hunit)

include hExists hTimeShift hComposable hSteps hMarginal hUnity hPressure in
/-- Uniform positive variance of the axial limit field, conditional on Lemma `arr`. -/
theorem variance_ge_of_isArrLimit_of_arr (m M : ℝ) (X : Setting.{u} 1) (_ : X.IsNormalized)
    (_ : 0 < m) (_ : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (L : ℕ → ℝ) (μ : ProbabilityMeasure FieldArray), IsRecordSeq X L →
      IsArrLimit X L μ →
        c₁ ≤ variance (fun ζ : FieldArray => ζ unitPair (0, 0)) (μ : Measure FieldArray) := by
  rename_i hn hm hρ
  obtain ⟨c, p, L₀, hc, hp, htail⟩ :=
    neg_of_record_of_arr hExists hTimeShift hComposable hSteps hMarginal hUnity hPressure
      m M X hn hm hρ
  refine ⟨p * c ^ 2, mul_pos hp (sq_pos_of_pos hc), fun L μ hL hμ => ?_⟩
  have hsquare := prelimLaw_unit_eval_square_bound m M X hn hm hρ hL
  have hmean := tendsto_integral_of_tendsto_of_sq hμ continuous_neg_unit_eval
    (by norm_num : (4 : ℝ≥0∞) ≠ ∞) hsquare
  have hnonneg := ge_of_tendsto' hmean
    (fun k => prelimLaw_unit_eval_mean_nonneg X hn (hL.1 k).1)
  have hfin := lintegral_le_of_tendsto hμ (continuous_neg_unit_eval.pow 2)
    (fun ζ => sq_nonneg (ζ unitPair (0, 0))) hsquare
  have hsq : Integrable (fun ζ : FieldArray => ζ unitPair (0, 0) ^ 2) (μ : Measure FieldArray) :=
    ⟨(continuous_neg_unit_eval.pow 2).measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ζ : FieldArray => sq_nonneg (ζ
        unitPair (0, 0)))).mpr
        (hfin.trans_lt (by norm_num))⟩
  have hLp := (memLp_two_iff_integrable_sq
    continuous_neg_unit_eval.measurable.aestronglyMeasurable).mpr hsq
  exact unit_eval_variance_ge hLp hnonneg hc (unit_eval_tail_of_arrLimit X hL hμ htail)

end ArrInputs

end FPPFluctuations.Negative
