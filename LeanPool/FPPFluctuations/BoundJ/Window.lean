/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
public import Mathlib.Data.Set.Card
import LeanPool.FPPFluctuations.Shift.Basic
import LeanPool.FPPFluctuations.Strip.Contacts
import LeanPool.FPPFluctuations.Strip.Counting
import LeanPool.FPPFluctuations.Top.Contacts
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counting end-window contacts and integrating the contact band

The end-window count and integrated band estimate implement the use of Lemma `top` and
equation `band` in the pinned manuscript, lines 747–750 and 754–763.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.BoundJ

universe u

open Strip Shift

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- At most `C(1 + h + L)²` contact labels arrive within `L` of the latest contact. -/
theorem ncard_endWindow_le (m M : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ (Fr : Frame m M) (h c L : ℝ),
    1 ≤ h → 0 ≤ L →
      {p | IsEndWindow Fr h c L p}.Finite ∧
        (({p | IsEndWindow Fr h c L p}).ncard : ℝ) ≤ C * (1 + h + L) ^ 2 := by
  classical
  obtain ⟨C, hC, hwindow⟩ := Strip.ncard_contacts_window_le m M
  obtain ⟨_, _, hcontacts⟩ := Strip.crude_contacts m M
  refine ⟨C, hC, ?_⟩
  intro Fr h c L hh hL
  have hfin := (hcontacts Fr h c hh).1
  by_cases hne : (Fr.contacts h c).Nonempty
  · obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image hfin.toFinset
      (fun p => Fr.D c (label p)) (hfin.toFinset_nonempty.mpr hne)
    let t := Fr.D c (label q) - L
    have hsub : {p | IsEndWindow Fr h c L p} ⊆
        {p ∈ Fr.contacts h c | Fr.D c (label p) ∈ Icc t (t + L)} := by
      intro p hp
      have hp' : IsEndWindow Fr h c L p := hp
      have hlast := hp'.2 q (hfin.mem_toFinset.mp hq)
      have hle := hmax p (hfin.mem_toFinset.mpr hp'.1)
      refine ⟨hp'.1, sub_le_iff_le_add.mpr hlast, ?_⟩
      simpa only [t, sub_add_cancel] using hle
    obtain ⟨hWfin, hWcard⟩ := hwindow Fr h c hh t L hL
    exact ⟨hWfin.subset hsub, (Nat.cast_le.mpr (ncard_le_ncard hsub hWfin)).trans hWcard⟩
  · have hempty : {p | IsEndWindow Fr h c L p} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp (fun ⟨p, hp⟩ => hne ⟨p, hp.1⟩)
    rw [hempty, Set.ncard_empty, Nat.cast_zero]
    exact ⟨finite_empty, mul_nonneg hC.le (sq_nonneg _)⟩

/-- A pathwise count `N` costs at most `N · 2C₀h` after integration over the offset.
Null-measurability is needed for each event at fixed offset. The band itself supplies
a jointly measurable majorant via a measurable version of the flat-cost difference. -/
theorem lintegral_tsum_measure_le_of_count (m M : ℝ) (X : Setting.{u} 1) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (n a b : ℝ) (hn : 1 ≤ n) (hab : a < b)
    {h N : ℝ} (_hh : 0 ≤ h) (hN : 0 ≤ N) (E : ℝ → ℤ × ℤ → Set X.Ω)
    (hEm : ∀ c p, NullMeasurableSet (E c p) X.P)
    (hEc : ∀ c p ω, ω ∈ E c p → (frameOf X hm hX n a b hn hab ω).IsContact h c p)
    (hcount : ∀ c ω, {p | ω ∈ E c p}.Finite ∧ (({p | ω ∈ E c p}).ncard : ℝ) ≤ N) :
    ∫⁻ c, ∑' p : ℤ × ℤ, X.P (E c p) ≤ ENNReal.ofReal (N * (2 * (1 + 2 * M) * h)) := by
  classical
  let d (ω : X.Ω) := flatRV X M n a ω - flatRV X M n b ω
  let r := (1 + 2 * M) * h
  let W (s : ℝ) := Icc (s - r) (s + r)
  have hd : AEMeasurable d X.P :=
    (measurable_flatRV X hm hX n a hn).sub (measurable_flatRV X hm hX n b hn)
  obtain ⟨D, hD, hdD⟩ := hd
  let G (c : ℝ) (ω : X.Ω) := (W (D ω)).indicator (fun _ => ENNReal.ofReal N) c
  have hG : Measurable (Function.uncurry G) := by
    change Measurable (({z : ℝ × X.Ω | z.1 ∈ W (D z.2)}).indicator
      (fun _ => ENNReal.ofReal N))
    exact measurable_const.indicator
      ((measurableSet_le ((hD.comp measurable_snd).sub_const r) measurable_fst).inter
        (measurableSet_le measurable_fst ((hD.comp measurable_snd).add_const r)))
  let I (c : ℝ) (p : ℤ × ℤ) := (E c p).indicator (fun _ => (1 : ℝ≥0∞))
  have hmass (c : ℝ) : ∑' p, X.P (E c p) = ∫⁻ ω, ∑' p, I c p ω ∂X.P := by
    rw [lintegral_tsum fun p => aemeasurable_const.indicator₀ (hEm c p)]
    exact tsum_congr fun p => (lintegral_indicator_one₀ (hEm c p)).symm
  have hmajor (c : ℝ) : ∀ᵐ ω ∂X.P, (∑' p, I c p ω) ≤ G c ω := by
    filter_upwards [hdD] with ω hω
    let S := {p | ω ∈ E c p}
    obtain ⟨hfin, hcard⟩ : S.Finite ∧ (S.ncard : ℝ) ≤ N := hcount c ω
    have hsum : (∑' p, I c p ω) = (S.ncard : ℝ≥0∞) := by
      calc
        (∑' p, I c p ω) = ∑' p, S.indicator (fun _ => (1 : ℝ≥0∞)) p := by
          apply tsum_congr
          intro p
          by_cases hp : p ∈ S
          · rw [show I c p ω = 1 from indicator_of_mem (show ω ∈ E c p from hp) _,
              indicator_of_mem hp]
          · rw [show I c p ω = 0 from indicator_of_notMem (show ω ∉ E c p from hp) _,
              indicator_of_notMem hp]
        _ = (S.ncard : ℝ≥0∞) := by
          rw [← hfin.coe_toFinset, ← sum_eq_tsum_indicator, Finset.sum_const,
            nsmul_eq_mul, mul_one, Set.ncard_coe_finset]
    by_cases hc : c ∈ W (D ω)
    · rw [hsum, show G c ω = ENNReal.ofReal N from indicator_of_mem hc _,
        ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcard
    · have hnot (p : ℤ × ℤ) : ω ∉ E c p := by
        intro hp
        have hband := (frameOf X hm hX n a b hn hab ω).abs_sub_le_of_isContact (hEc c p ω hp)
        change |d ω - c| ≤ r at hband
        obtain ⟨hl, hu⟩ := abs_le.mp hband
        apply hc
        rw [← hω]
        exact ⟨by linarith only [hu], by linarith only [hl]⟩
      simp only [I, indicator_of_notMem (hnot _), tsum_zero, zero_le]
  have hslice (ω : X.Ω) : ∫⁻ c, G c ω = ENNReal.ofReal (N * (2 * r)) := by
    change (∫⁻ c, (W (D ω)).indicator (fun _ => ENNReal.ofReal N) c) = _
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
      show D ω + r - (D ω - r) = 2 * r by ring, ← ENNReal.ofReal_mul hN]
  calc
    (∫⁻ c, ∑' p, X.P (E c p)) ≤ ∫⁻ c, ∫⁻ ω, G c ω ∂X.P :=
      lintegral_mono fun c => (hmass c).le.trans (lintegral_mono_ae (hmajor c))
    _ = ∫⁻ ω, (∫⁻ c, G c ω ∂volume) ∂X.P := lintegral_lintegral_swap hG.aemeasurable
    _ = ENNReal.ofReal (N * (2 * (1 + 2 * M) * h)) := by
      simp_rw [hslice]
      rw [lintegral_const, measure_univ, mul_one]
      dsimp [r]
      rw [mul_assoc 2]

end FPPFluctuations.BoundJ
