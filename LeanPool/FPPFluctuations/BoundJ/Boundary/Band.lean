/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import LeanPool.FPPFluctuations.Shift.Basic
import LeanPool.FPPFluctuations.Strip.Contacts
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Ring

/-! # Integrating a measurable majorant for the boundary count over the contact band -/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.BoundJ

open Shift Strip
universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- A measurable count majorant costs its expectation times the length of the
contact band. The counted events are arbitrary subsets of the contact events. -/
theorem boundary_mass_le_of_majorant (X : Setting.{u} 1) {m M : ℝ}
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M)
    (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ)
    (S : ℤ × ℤ → Set X.Ω) (F : X.Ω → ℝ≥0∞) (hF : Measurable F)
    (hcount : ∀ c ω, (∑' p : ℤ × ℤ, {q | (frameOf X hm hX n a b hn hab ω).IsContact h c q ∧
      ω ∈ S q}.indicator (fun _ => (1 : ℝ≥0∞)) p) ≤ F ω) :
    contactMassOn X hm hX n a b hn hab h S ≤
      (∫⁻ ω, F ω ∂X.P) * ENNReal.ofReal (2 * ((1 + 2 * M) * h)) := by
  let d (ω : X.Ω) := flatRV X M n a ω - flatRV X M n b ω
  let r := (1 + 2 * M) * h
  have hd : AEMeasurable d X.P :=
    (measurable_flatRV X hm hX n a hn).sub (measurable_flatRV X hm hX n b hn)
  obtain ⟨D, hD, hdD⟩ := hd
  let W (s : ℝ) := Icc (s - r) (s + r)
  let G (c : ℝ) (ω : X.Ω) := (W (D ω)).indicator (fun _ => F ω) c
  have hG : Measurable (Function.uncurry G) := by
    change Measurable (({z : ℝ × X.Ω | z.1 ∈ W (D z.2)}).indicator (F ∘ Prod.snd))
    apply hF.comp measurable_snd |>.indicator
    exact (measurableSet_le ((hD.comp measurable_snd).sub_const r) measurable_fst).inter
      (measurableSet_le measurable_fst ((hD.comp measurable_snd).add_const r))
  have hslice (ω : X.Ω) : ∫⁻ c, G c ω = F ω * ENNReal.ofReal (2 * r) := by
    change (∫⁻ c, (W (D ω)).indicator (fun _ => F ω) c) = _
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
    congr 2
    ring
  calc
    contactMassOn X hm hX n a b hn hab h S ≤ ∫⁻ c, ∫⁻ ω, G c ω ∂X.P := by
      apply lintegral_mono
      intro c
      apply lintegral_mono_ae
      filter_upwards [hdD] with ω hω
      by_cases hc : c ∈ W (D ω)
      · rw [show G c ω = F ω from indicator_of_mem hc (fun _ => F ω)]
        exact hcount c ω
      · have hnot (p : ℤ × ℤ) :
            ¬ (frameOf X hm hX n a b hn hab ω).IsContact h c p := by
          intro hp
          have hb := Frame.abs_sub_le_of_isContact _ hp
          change |d ω - c| ≤ r at hb
          change d ω = D ω at hω
          have hb' := abs_le.mp hb
          apply hc
          rw [← hω]
          exact ⟨by linarith only [hb'.2], by linarith only [hb'.1]⟩
        simp only [mem_ofPred_eq, hnot, false_and, not_false_eq_true,
          indicator_of_notMem, tsum_zero, zero_le]
    _ = ∫⁻ ω, (∫⁻ c, G c ω ∂volume) ∂X.P := lintegral_lintegral_swap hG.aemeasurable
    _ = (∫⁻ ω, F ω ∂X.P) * ENNReal.ofReal (2 * r) := by
      simp_rw [hslice]
      exact lintegral_mul_const _ hF

end FPPFluctuations.BoundJ
