/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.FabryPerotInterface.Basic
public import LeanPool.FabryPerotInterface.Interval

/-! # Fabry-Perot interface: degeneracy and kills

The pinned peak carries no width information at
all, and no single trough, contrast, or
half-maximum readout across systems returns width,
by explicit witness pairs with equal readouts and
different widths. Kill criteria are exact: a peak
off one, a trough below sharp or at or above one,
a half-maximum crossing past the critical width, a
third-phase readout mismatch, and disjoint
recovered intervals each kill the candidate with
errors included. Mismatch kills, no refit.
Candidate model only.
-/

namespace LeanPool.FabryPerotInterface

public section

theorem degeneracy_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ F H sigma : Rat,
        0 < F → 0 < H → 0 ≤ sigma →
        f (transmit F H sigma 0) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ F H sigma : Rat,
          0 < F → 0 < H → 0 ≤ sigma →
          f (trough F H sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ F H sigma : Rat,
          0 < F → 0 < H → 0 ≤ sigma →
          f (contrast F H sigma) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ F H sigma : Rat,
          0 < F → 0 < H → 0 ≤ sigma →
          f (halfS F H sigma) = sigma) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => ?_⟩
  · obtain ⟨f, hf⟩ := h
    have h0 := hf 3 1 0 (by grind) (by grind) (by grind)
    have h1 := hf 3 1 1 (by grind) (by grind) (by grind)
    rw [transmit_peak] at h0 h1
    grind
  · obtain ⟨f, hf⟩ := h
    have h0 := hf 3 1 0 (by grind) (by grind) (by grind)
    have h1 := hf 6 1 1 (by grind) (by grind) (by grind)
    have e0 : trough 3 1 0 = 1 / 4 := by
      rw [trough_sharp (by grind)]; grind
    have e1 : trough 6 1 1 = 1 / 4 := by
      rw [trough_eq]
      unfold effF; grind
    rw [e0] at h0
    rw [e1] at h1
    grind
  · obtain ⟨f, hf⟩ := h
    have h0 := hf 3 1 0 (by grind) (by grind) (by grind)
    have h1 := hf 6 1 1 (by grind) (by grind) (by grind)
    have e0 : contrast 3 1 0 = 3 / 5 := by
      unfold contrast
      rw [effF_zero (by grind)]; grind
    have e1 : contrast 6 1 1 = 3 / 5 := by
      unfold contrast effF; grind
    rw [e0] at h0
    rw [e1] at h1
    grind
  · obtain ⟨f, hf⟩ := h
    have h0 := hf 3 1 0 (by grind) (by grind) (by grind)
    have h1 := hf 6 1 1 (by grind) (by grind) (by grind)
    have e0 : halfS 3 1 0 = 1 / 3 := by
      unfold halfS
      rw [effF_zero (by grind)]
    have e1 : halfS 6 1 1 = 1 / 3 := by
      unfold halfS effF; grind
    rw [e0] at h0
    rw [e1] at h1
    grind

theorem falsification_kill_criteria {F H sigma p t : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma) :
    (p ≠ 1 → ∀ b : Rat, 0 ≤ b →
        transmit F H b 0 ≠ p)
      ∧ (t < 1 / (1 + F) → ∀ b : Rat, 0 ≤ b →
          trough F H b ≠ t)
      ∧ (1 ≤ t → ∀ b : Rat, 0 ≤ b → trough F H b ≠ t)
      ∧ (critSigma F H < sigma → ∀ s : Rat, 0 ≤ s →
          s ≤ 1 → transmit F H sigma s ≠ 1 / 2)
      ∧ (∀ v u : Rat, 0 < v → 0 < u → u < 1 →
          u ≠ transmit F H sigma v →
          recSigma F H v u ≠ sigma)
      ∧ (∀ F2 H2 lo1 hi1 lo2 hi2 : Rat,
          0 < F2 → 0 < H2 → 0 < lo1 → hi1 < 1 →
          lo1 ≤ hi1 → 0 < lo2 → hi2 < 1 → lo2 ≤ hi2 →
          recHi F H hi1 < recLo F2 H2 lo2 →
          ¬ (lo1 ≤ trough F H sigma
            ∧ trough F H sigma ≤ hi1
            ∧ lo2 ≤ trough F2 H2 sigma
            ∧ trough F2 H2 sigma ≤ hi2)) := by
  refine ⟨fun hp b _hb heq => ?_,
    fun ht b hb heq => ?_, fun ht b hb heq => ?_,
    fun hcrit s hv hv1 heq => ?_,
    fun v u hv hu0 hu1 hne heq => ?_,
    fun F2 H2 lo1 hi1 lo2 hi2 hF2 hH2 hlo1 hhi1 hle1
      hlo2 hhi2 hle2 hdisj hmem => ?_⟩
  · rw [transmit_peak] at heq
    exact hp heq.symm
  · have hge : 1 / (1 + F) ≤ trough F H b := by
      rw [← trough_sharp hH]
      exact trough_mono_sigma hF hH (by grind) hb
    grind
  · have hlt := trough_lt_one hF hH hb
    grind
  · have hgt : 1 / 2 < trough F H sigma :=
      (trough_gt_half_iff hF hH hs).mpr hcrit
    have hle : trough F H sigma
        ≤ transmit F H sigma s := by
      unfold trough
      exact transmit_anti_s hF hH hs hv hv1
    grind
  · have h1 : transmit F H (recSigma F H v u) v = u :=
      transmit_recSigma hF hH hv hu0 hu1
    rw [heq] at h1
    exact hne h1.symm
  · have hb1 := mem_bounds hF hH hs hlo1 hhi1 hle1
      ⟨hmem.1, hmem.2.1⟩
    have hb2 := mem_bounds hF2 hH2 hs hlo2 hhi2 hle2
      ⟨hmem.2.2.1, hmem.2.2.2⟩
    grind

theorem capstone_fabry_perot_interface {F H sigma s : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 < sigma)
    (hv : 0 < s) (_hv1 : s ≤ 1) :
    transmit F H sigma 0 = 1
      ∧ trough F H 0 < trough F H sigma
      ∧ contrast F H sigma < contrast F H 0
      ∧ sharpTrans F s < transmit F H sigma s
      ∧ ((∃ v : Rat, 0 ≤ v ∧ v ≤ 1
            ∧ transmit F H sigma v = 1 / 2)
          ↔ sigma ≤ critSigma F H)
      ∧ recSigma F H 1 (trough F H sigma) = sigma
      ∧ (¬ ∃ f : Rat → Rat, ∀ F H sigma : Rat,
          0 < F → 0 < H → 0 ≤ sigma →
          f (transmit F H sigma 0) = sigma) := by
  have hregime := peak_trough_regime_exact hF hH (show (0 : Rat) ≤ sigma by grind)
  refine ⟨transmit_peak,
    trough_strictMono_sigma hF hH (by grind) hs,
    contrast_strictAnti_sigma hF hH (by grind) hs,
    transmit_gt_sharp hF hH hs hv,
    hregime.2.2.1, recSigma_trough hF hH (show (0 : Rat) ≤ sigma by grind),
    degeneracy_obstruction.1⟩
