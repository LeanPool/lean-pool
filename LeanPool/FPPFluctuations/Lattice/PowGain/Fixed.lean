/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowGain.Costs
public import LeanPool.FPPFluctuations.Lattice.PowGain.Comparison
import LeanPool.FPPFluctuations.Lattice.Contact.Bounds
import Mathlib.MeasureTheory.Integral.Prod

/-! The gain at one width after the switch mass and copy estimates are supplied. -/

public section

open MeasureTheory Set Filter
open scoped ENNReal

namespace FPPLattice

open CurvatureVariance

theorem pow_gain_of_lagged_min (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (μ : PtNorm 1) (n m : ℕ) (t p lam H p₀ δ : ℝ) (i j a : ℤ)
    (hH : 0 ≤ H) (hp₀ : 0 ≤ p₀) (hδ : 0 ≤ δ)
    (letCost : ℤ → ℤ → Config 1 → ℝ)
    (hc : ∀ k b, Measurable (letCost k b) ∧ Integrable (letCost k b) P ∧
      ∀ᵐ ω ∂P, powPinCost μ n t p lam k b ω = (letCost k b ω : EReal))
    (hstation : (∫ ω, letCost (i - m) (a - m) ω ∂P) = ∫ ω, letCost i a ω ∂P)
    (L : ℝ × Config 1 → ℝ≥0∞) (hL : Measurable L)
    (hbudget : (∫⁻ lag : ℝ, ∫⁻ ω, L (lag, ω) ∂P) ≤ ENNReal.ofReal δ)
    (S : Set (ℝ × Config 1)) (hS : MeasurableSet S)
    (hmass : 1 / 2 ≤ ((volume.restrict (Ioc (-H) H)).prod P).real S)
    (hprob :
      let g := fun x : ℤ => p * x
      let f := fun y : ℤ => -(n * slopeCost μ t) - p * ((y : ℝ) - n * t) + lam * |(y : ℝ) - a|
      ∀ᵐ lag : ℝ ∂volume,
        ∃ fill : Config 1 × Config 1 → Config 1, MeasurePreserving fill (P.prod P) P ∧
          ∀ᵐ ω ∂P,
            (∀ ξ, powShiftedTwoMin n m (fill (ω, ξ)) {i} {j} g g f lag ≤
              (powCompetition n {i} {j} g g f).U ω lag + (L (lag, ω) : EReal)) ∧
            ((lag, ω) ∈ S → ENNReal.ofReal p₀ ≤ P {ξ |
              powShiftedTwoMin n m (fill (ω, ξ)) {i} {j} g g f lag + 2 ≤
                (powCompetition n {i} {j} g g f).U ω lag + (L (lag, ω) : EReal)})) :
    (∫ ω, powHuber H (letCost (i - m) (a - m) ω - letCost j a ω) ∂P) ≥
      (∫ ω, powHuber H (letCost i a ω - letCost j a ω) ∂P) + (p₀ - δ) := by
  let g := fun x : ℤ => p * x
  let f := fun y : ℤ => -(n * slopeCost μ t) - p * ((y : ℝ) - n * t) + lam * |(y : ℝ) - a|
  let u := letCost i a
  let v := letCost j a
  let u' := letCost (i - m) (a - m)
  let U := fun lag ω => min (u ω) (v ω + lag)
  let X := fun lag ω => min (u' ω) (v ω + lag)
  have hU (lag : ℝ) : ∀ᵐ ω ∂P, (powCompetition n {i} {j} g g f).U ω lag = (U lag ω : EReal) := by
    filter_upwards [(hc i a).2.2, (hc j a).2.2] with ω hi hj
    change min (famMin n ω {i} g f) (famMin n ω {j} (fun k => g k + lag) f) = _
    rw [famMin_add_lag, pow_gain_famMin_pinCost, pow_gain_famMin_pinCost, hi, hj, ← EReal.coe_add]
    rcases le_total (u ω) (v ω + lag) with hh | hh
    · rw [min_eq_left (EReal.coe_le_coe_iff.mpr hh)]
      exact congrArg Real.toEReal (min_eq_left hh).symm
    · rw [min_eq_right (EReal.coe_le_coe_iff.mpr hh)]
      exact congrArg Real.toEReal (min_eq_right hh).symm
  have hX (lag : ℝ) : ∀ᵐ ω ∂P, powShiftedTwoMin n m ω {i} {j} g g f lag = (X lag ω : EReal) := by
    filter_upwards [(hc (i - m) (a - m)).2.2, (hc j a).2.2] with ω hi hj
    unfold powShiftedTwoMin
    rw [pow_gain_shifted_famMin_pinCost, pow_gain_famMin_pinCost, hi, hj, ← EReal.coe_add]
    rcases le_total (u' ω) (v ω + lag) with hh | hh
    · rw [min_eq_left (EReal.coe_le_coe_iff.mpr hh)]
      exact congrArg Real.toEReal (min_eq_left hh).symm
    · rw [min_eq_right (EReal.coe_le_coe_iff.mpr hh)]
      exact congrArg Real.toEReal (min_eq_right hh).symm
  let J := volume.restrict (Ioc (-H) H)
  have hmU := pow_gain_integrable_lagged_min u v (hc i a).2.1 (hc j a).2.1 (hc i a).1 (hc j a).1 H
  have hmX := pow_gain_integrable_lagged_min u' v (hc _ _).2.1 (hc j a).2.1 (hc _ _).1 (hc j a).1 H
  have hUI : Integrable (fun lag => ∫ ω, U lag ω ∂P) J := hmU.integral_prod_left
  have hXI : Integrable (fun lag => ∫ ω, X lag ω ∂P) J := hmX.integral_prod_left
  have hLfin : ∀ᵐ lag : ℝ ∂volume, (∫⁻ ω, L (lag, ω) ∂P) < ⊤ :=
    ae_lt_top hL.lintegral_prod_right' (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbudget)
  have hlag : ∀ᵐ lag ∂volume,
      (∫ ω, X lag ω ∂P) - (∫ ω, U lag ω ∂P) ≤ (∫ ω, (L (lag, ω)).toReal ∂P) -
        2 * p₀ * P.real ((Prod.mk lag) ⁻¹' S) := by
    filter_upwards [hprob, hLfin] with lag hl hLlag
    obtain ⟨fill, hfill, hh⟩ := hl
    have hm : Measurable (X lag) := (hc _ _).1.min ((hc j a).1.add_const _)
    have hxe : ∀ᵐ ω ∂P, ∀ᵐ ξ ∂P, powShiftedTwoMin n m (fill (ω, ξ)) {i} {j} g g f lag =
        (X lag (fill (ω, ξ)) : EReal) := by
      exact Measure.ae_ae_of_ae_prod (p := fun z =>
        powShiftedTwoMin n m (fill z) {i} {j} g g f lag = (X lag (fill z) : EReal))
        (hfill.quasiMeasurePreserving.ae_eq_comp (hX lag))
    have hmL : Measurable (fun ω => L (lag, ω)) := hL.comp measurable_prodMk_left
    have hLt : ∀ᵐ ω ∂P, L (lag, ω) < ⊤ := ae_lt_top hmL hLlag.ne
    refine pow_gain_lag_expectation_le (X lag) (U lag) hm
      (pow_gain_integrable_min_add u' v (hc _ _).2.1 (hc j a).2.1 lag)
      (pow_gain_integrable_min_add u v (hc i a).2.1 (hc j a).2.1 lag)
      fill hfill _ hmL hLlag.ne _ (measurable_prodMk_left hS) p₀ hp₀ ?_ ?_
    · filter_upwards [hxe, hh, hU lag] with ω hxe hh hu
      filter_upwards [hxe] with ξ hxi
      rw [← hxi, ← hu]
      exact hh.1 ξ
    · filter_upwards [hxe, hh, hU lag, hLt] with ω hxe hh hu hLt hω
      refine (hh.2 hω).trans_eq (measure_congr (eventuallyEqSet_iff.mpr ?_))
      filter_upwards [hxe] with ξ hxi
      rw [hxi, hu, ← EReal.coe_ennreal_toReal hLt.ne,
        show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
  have hsign := pow_gain_integrate_lag_loss H _ (hXI.sub hUI) hL hδ hp₀ hbudget hS hmass hlag
  change (∫ lag, (∫ ω, X lag ω ∂P) - (∫ ω, U lag ω ∂P) ∂J) ≤ δ - p₀ at hsign
  rw [integral_sub hXI hUI, pow_gain_integral_lagged_min u' v (hc _ _).2.1 (hc j a).2.1
    (hc _ _).1 (hc j a).1 H hH, pow_gain_integral_lagged_min u v (hc _ _).2.1 (hc j a).2.1
    (hc _ _).1 (hc j a).1 H hH] at hsign
  change (∫ ω, u' ω ∂P) = (∫ ω, u ω ∂P) at hstation
  rw [hstation] at hsign
  linarith only [hsign]

end FPPLattice
