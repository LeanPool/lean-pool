/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import LeanPool.FPPFluctuations.BoundJ.Boundary.Band
import LeanPool.FPPFluctuations.BoundJ.Boundary.Lattice
import LeanPool.FPPFluctuations.BoundJ.Boundary.Route
import LeanPool.FPPFluctuations.Direction.Main
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Metric
import LeanPool.FPPFluctuations.Top.Contacts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Ring

/-! # Boundary contribution to the contact mass

The terminal and near-source counts are deterministic. For the other labels,
Lemma `direction` bounds the probability of a near-optimal route through the
label, independently of the contact parameter (growth.tex l.747–750).
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set Metric
open scoped ENNReal

namespace FPPFluctuations.BoundJ

open Shift Strip Direction
universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem boundary_count_indicator {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    (∑' p, S.indicator (fun _ => (1 : ℝ≥0∞)) p) = ENNReal.ofReal (S.ncard : ℝ) := by
  classical
  rw [← hS.coe_toFinset, ← sum_eq_tsum_indicator, Finset.sum_const,
    nsmul_eq_mul, mul_one, Set.ncard_coe_finset, ENNReal.ofReal_natCast]

private theorem boundary_integral_majorant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : (ℤ × ℤ) → Set Ω) (B : ℝ≥0∞) :
    (∫⁻ ω, B + ∑' p, (toMeasurable μ (S p)).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ) =
      B + ∑' p, μ (S p) := by
  have hm (p : ℤ × ℤ) : Measurable ((toMeasurable μ (S p)).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum (fun p => (hm p).aemeasurable)]
  congr 1
  apply tsum_congr
  intro p
  rw [lintegral_indicator_const (measurableSet_toMeasurable _ _), one_mul, measure_toMeasurable]

private theorem boundary_mass_count {m M h H K : ℝ} (Fr : Frame m M) (c : ℝ)
    (hh : 1 ≤ h) (hH : h ≤ H)
    (hwindow : ∀ t l : ℝ, 0 ≤ l →
      {p ∈ Fr.contacts h c | Fr.D c (label p) ∈ Icc t (t + l)}.Finite ∧
        (({p ∈ Fr.contacts h c | Fr.D c (label p) ∈ Icc t (t + l)}).ncard : ℝ) ≤
          K * (1 + h + l) ^ 2)
    (hK : 0 ≤ K) :
    let S := {p | Fr.IsContact h c p ∧ (Fr.n - Pt.lon (label p) ≤ H ∨
      dist (label p) (pt 0 Fr.a) ≤ 4 * H)}
    S.Finite ∧ (S.ncard : ℝ) ≤ (K * (3 + M) ^ 2 + 169) * H ^ 2 := by
  dsimp only
  let t := Fr.U c - M * H
  let l := M * H + h
  let W := {p ∈ Fr.contacts h c | Fr.D c (label p) ∈ Icc t (t + l)}
  let N := {p : ℤ × ℤ | dist (label p) (pt 0 Fr.a) ≤ 4 * H}
  have hH₁ : 1 ≤ H := hh.trans hH
  have hH₀ : 0 ≤ H := zero_le_one.trans hH₁
  have hM := Fr.bounds.upper_pos.le
  obtain ⟨hWf, hW⟩ := hwindow t l (by dsimp [l]; positivity)
  obtain ⟨hNf, hN⟩ := boundary_ncard_near_le Fr.a (4 * H) (by positivity)
  have hsub : {p | Fr.IsContact h c p ∧ (Fr.n - Pt.lon (label p) ≤ H ∨
      dist (label p) (pt 0 Fr.a) ≤ 4 * H)} ⊆ W ∪ N := by
    rintro p ⟨hp, ht | hpN⟩
    · have hV := (toTerminal_bounds Fr.bounds hp.1).2.trans
        (mul_le_mul_of_nonneg_left ht hM)
      have hV₀ := (mul_nonneg Fr.bounds.pos.le (sub_nonneg.mpr hp.1.2)).trans
        (toTerminal_bounds Fr.bounds hp.1).1
      have hU := Fr.U_le_D_add_V c hp.1
      have hDv := hp.2.1
      change Fr.D c (label p) + Fr.V (label p) ≤ Fr.U c + h at hDv
      change Fr.V (label p) ≤ M * H at hV
      change 0 ≤ Fr.V (label p) at hV₀
      exact Or.inl ⟨hp, ⟨by dsimp [t]; linarith only [hU, hV],
        by dsimp [t, l]; linarith only [hDv, hV₀]⟩⟩
    · exact Or.inr hpN
  refine ⟨(hWf.union hNf).subset hsub, ?_⟩
  have hw : (W.ncard : ℝ) ≤ K * ((3 + M) * H) ^ 2 := by
    apply hW.trans
    apply mul_le_mul_of_nonneg_left _ hK
    apply pow_le_pow_left₀ (by dsimp [l]; positivity)
    dsimp [l]
    linarith only [hH, hH₁]
  have hnear : (N.ncard : ℝ) ≤ (13 * H) ^ 2 := by
    apply hN.trans
    apply pow_le_pow_left₀ (by positivity)
    linarith only [hH₁]
  calc
    _ ≤ ((W ∪ N).ncard : ℝ) :=
      Nat.cast_le.mpr (Set.ncard_le_ncard hsub (hWf.union hNf))
    _ ≤ (W.ncard : ℝ) + (N.ncard : ℝ) := by
      exact_mod_cast Set.ncard_union_le W N
    _ ≤ K * ((3 + M) * H) ^ 2 + (13 * H) ^ 2 := add_le_add hw hnear
    _ = _ := by ring

/-- **BOUNDJ-B** (l.747–750). Terminal labels are counted in an arrival-time
window, nearby initial labels in a lattice disk, and the remaining labels
by the probability that a near-optimal strip route violates the cone. -/
theorem contactMassOn_boundary_le (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized)
    (hm : 0 < m) (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) :
    ∃ C h₂ : ℝ, ∀ (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b) (h : ℝ), h₂ ≤ h →
      contactMassOn X hm hX n a b hn hab h (fun p => {_ω | ¬ IsInterior n h p}) ≤
        ENNReal.ofReal (h ^ C) := by
  classical
  obtain ⟨K₀, hK₀, hwindow⟩ := ncard_contacts_window_le m M
  obtain ⟨C, c₀, σ, R₁, hc₀, hσ, hdir⟩ := measure_stripRoute_not_cone m M X hnorm hm hX
  obtain ⟨R, K₁, hR, hK₁, hsum⟩ := boundary_tsum_exp_le c₀ σ (max 0 C) hc₀ hσ (le_max_left ..)
  let K := K₀ * (3 + M) ^ 2 + 169
  let L := (K + K₁) * (2 * (1 + 2 * M))
  have hM : 0 < M := by
    obtain ⟨ω⟩ := (nonempty_of_isProbabilityMeasure X.P : Nonempty X.Ω)
    exact hm.trans_le ((hX ω (pt 0 0)).1.trans (hX ω (pt 0 0)).2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨12002, max (max R R₁) (max (2 + 2 * M) L), ?_⟩
  intro n a b hn hab h hh₂
  have hR' : R ≤ h := (le_max_left R R₁).trans ((le_max_left ..).trans hh₂)
  have hR₁ : R₁ ≤ h := (le_max_right R R₁).trans ((le_max_left ..).trans hh₂)
  have hhM : 2 + 2 * M ≤ h := (le_max_left _ L).trans ((le_max_right ..).trans hh₂)
  have hhL : L ≤ h := (le_max_right (2 + 2 * M) L).trans ((le_max_right ..).trans hh₂)
  have hh : 1 ≤ h := hR.trans hR'
  have hh₀ : 0 ≤ h := zero_le_one.trans hh
  let H := h ^ (6000 : ℝ)
  have hhH : h ≤ H := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hh (by norm_num : (1 : ℝ) ≤ 6000)
  have hH : 1 ≤ H := hh.trans hhH
  have htol : (1 + 2 * M) * h + 1 ≤ h ^ 2 := by
    have hm' := mul_le_mul_of_nonneg_right hhM hh₀
    linarith only [hm', hh, pow_two h]
  have h4 : h ^ (4 : ℕ) ≤ H := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  let Fr := frameOf X hm hX n a b hn hab
  let d (p : ℤ × ℤ) := dist (label p) (pt 0 a)
  let E (p : ℤ × ℤ) : Set X.Ω := if 4 * H < d p then
    {ω | ∃ γ : RectifiableCurve (Pt 1), IsStripRoute M (X.ρ ω) n a (Real.sqrt (d p)) γ ∧
      ∃ t ∈ Icc (0 : ℝ) 1, d p ≤ dist (γ.toFun t) (pt 0 a) ∧
        Pt.lon (γ.toFun t) < dist (γ.toFun t) (pt 0 a) / 2}
    else ∅
  have hEsum : ∑' p, X.P (E p) ≤ ENNReal.ofReal K₁ := by
    have hd (p : ℤ × ℤ) (hp : X.P (E p) ≠ 0) : 4 * H < d p := by
      by_contra! h
      exact hp (by simp only [E, ite_eq_right (not_lt.mpr h), measure_empty])
    refine hsum a _ (fun p hp => hR'.trans (hhH.trans (by linarith only [hd p hp, hH]))) ?_
    intro p hp
    have hdp := hd p hp
    have hR₁p : R₁ ≤ d p := hR₁.trans (hhH.trans (by linarith only [hdp, hH]))
    rw [show E p = _ from ite_eq_left hdp]
    exact (hdir (d p) hR₁p n hn a).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right 0 C) (Real.exp_pos _).le))
  let F (ω : X.Ω) := ENNReal.ofReal (K * H ^ 2) +
    ∑' p, (toMeasurable X.P (E p)).indicator (fun _ => (1 : ℝ≥0∞)) ω
  have hJ (p : ℤ × ℤ) :
      Measurable ((toMeasurable X.P (E p)).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_toMeasurable _ _)
  have hF : Measurable F :=
    measurable_const.add (Measurable.tsum hJ)
  have hmass := boundary_mass_le_of_majorant X hm hX n a b hn hab h
    (fun p => {_ω | ¬ IsInterior n h p}) F hF
  have hmajor (c : ℝ) (ω : X.Ω) :
      (∑' p : ℤ × ℤ, {q | (Fr ω).IsContact h c q ∧ ¬ IsInterior n h q}.indicator
        (fun _ => (1 : ℝ≥0∞)) p) ≤ F ω := by
    let S := {p | (Fr ω).IsContact h c p ∧ (n - Pt.lon (label p) ≤ H ∨ d p ≤ 4 * H)}
    obtain ⟨hf, hcard⟩ := boundary_mass_count (Fr ω) c hh hhH (hwindow _ h c hh) hK₀.le
    change S.Finite at hf
    change (S.ncard : ℝ) ≤ K * H ^ 2 at hcard
    have hcount :
        (∑' p : ℤ × ℤ, {q | (Fr ω).IsContact h c q ∧ ¬ IsInterior n h q}.indicator
          (fun _ => (1 : ℝ≥0∞)) p) ≤
        (∑' p : ℤ × ℤ, (S.indicator (fun _ => (1 : ℝ≥0∞)) p +
          (toMeasurable X.P (E p)).indicator (fun _ => (1 : ℝ≥0∞)) ω)) := by
      apply tsum_le_tsum
      intro p
      change _ ≤ S.indicator (fun _ => (1 : ℝ≥0∞)) p +
        (toMeasurable X.P (E p)).indicator (fun _ => (1 : ℝ≥0∞)) ω
      by_cases hp : p ∈ {q | (Fr ω).IsContact h c q ∧ ¬ IsInterior n h q}
      · rw [indicator_of_mem hp]
        by_cases hpS : p ∈ S
        · rw [indicator_of_mem hpS]
          exact le_self_add
        · have hpT : H < n - Pt.lon (label p) :=
            lt_of_not_ge (fun ht => hpS ⟨hp.1, Or.inl ht⟩)
          have hpD : 4 * H < d p := lt_of_not_ge (fun hd => hpS ⟨hp.1, Or.inr hd⟩)
          have hpI : Pt.lon (label p) ≤ H := le_of_not_gt fun hi => hp.2 ⟨hi, hpT⟩
          have hd₄ : h ^ (4 : ℕ) ≤ d p := h4.trans (by linarith only [hpD, hH])
          have hsqrt : h ^ (2 : ℕ) ≤ Real.sqrt (d p) := by
            apply (Real.le_sqrt (by positivity) dist_nonneg).2
            convert hd₄ using 1
            ring
          obtain ⟨γ, hg, hpγ⟩ := boundary_exists_route (Fr ω) hp.1 (htol.trans hsqrt)
          have hmem : ω ∈ E p := by
            rw [show E p = _ from ite_eq_left hpD]
            refine ⟨γ, hg, 1 / 2, by constructor <;> norm_num, ?_, ?_⟩
            · rw [hpγ]
            · rw [hpγ]
              linarith only [hpI, hpD, hH]
          rw [indicator_of_mem (subset_toMeasurable _ _ hmem)]
          exact le_add_self
      · rw [indicator_of_notMem hp]
        exact zero_le
    rw [tsum_add, boundary_count_indicator hf] at hcount
    exact hcount.trans (add_le_add_left (ENNReal.ofReal_le_ofReal hcard) _)
  have hbound := hmass hmajor
  rw [show (∫⁻ ω, F ω ∂X.P) = _ from boundary_integral_majorant X.P E _] at hbound
  apply hbound.trans
  calc
    _ ≤ (ENNReal.ofReal (K * H ^ 2) + ENNReal.ofReal K₁) *
        ENNReal.ofReal (2 * ((1 + 2 * M) * h)) :=
      mul_le_mul_left (add_le_add_right hEsum _) _
    _ ≤ ENNReal.ofReal (L * h ^ (12001 : ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) hK₁, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hH₂ : 1 ≤ H ^ (2 : ℕ) := one_le_pow₀ hH
      have hsum' : K * H ^ 2 + K₁ ≤ (K + K₁) * H ^ 2 := by
        have hK₁' := mul_le_mul_of_nonneg_left hH₂ hK₁
        linarith only [hK₁']
      have he : H ^ 2 * h = h ^ (12001 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh₀]
        rw [show (6000 : ℝ) * ((2 : ℕ) : ℝ) = 12000 by norm_num,
          show (12001 : ℝ) = 12000 + 1 by norm_num,
          Real.rpow_add_one (zero_lt_one.trans_le hh).ne']
      rw [← he]
      calc
        _ ≤ ((K + K₁) * H ^ 2) * (2 * ((1 + 2 * M) * h)) :=
          mul_le_mul_of_nonneg_right hsum' (by positivity)
        _ = _ := by dsimp only [L]; ring
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [show (12002 : ℝ) = 12001 + 1 by norm_num,
        Real.rpow_add_one (zero_lt_one.trans_le hh).ne', mul_comm L]
      exact mul_le_mul_of_nonneg_left hhL (Real.rpow_nonneg hh₀ _)

end FPPFluctuations.BoundJ
