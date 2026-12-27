/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.FabryPerotInterface.Basic

/-! # Fabry-Perot interface: interval readouts

Interval trough readouts force sharp bounds on
recovered width, with the readout interval
intersected with the feasible range at or above
the sharp trough, so no negative width bound is
ever claimed from a raw inverse below the sharp
trough. Width intervals trap every readout, and
two systems sharing one width have overlapping
recovered intervals; disjoint recovered intervals
falsify a common width with errors included.
Candidate model only. No added numbers: bounds are
declared inputs.
-/

namespace LeanPool.FabryPerotInterface

public section

/-- Sharp lower width bound from an interval trough
readout: the raw inverse bound cut at zero width. -/
@[expose] def recLo (F H lo : Rat) : Rat :=
  max 0 (recSigma F H 1 lo)
/-- Upper width bound from an interval trough
readout. -/
@[expose] def recHi (F H hi : Rat) : Rat :=
  recSigma F H 1 hi

theorem recLo_nonneg (F H lo : Rat) : 0 ≤ recLo F H lo := by
  unfold recLo
  by_cases h : 0 ≤ recSigma F H 1 lo
  · have e : max (0 : Rat) (recSigma F H 1 lo)
        = recSigma F H 1 lo := by
      unfold max; grind
    rw [e]; exact h
  · have e : max (0 : Rat) (recSigma F H 1 lo) = 0 := by
      unfold max; grind
    rw [e]; grind

theorem recLo_cases (F H lo : Rat) :
    recLo F H lo = 0 ∨ recLo F H lo = recSigma F H 1 lo := by
  unfold recLo max
  by_cases h : (0 : Rat) ≤ recSigma F H 1 lo <;> grind

theorem recLo_eq_zero_of_le {F H lo : Rat} (hF : 0 < F)
    (hH : 0 < H) (hlo : 0 < lo) (hlo1 : lo < 1)
    (h : lo ≤ 1 / (1 + F)) : recLo F H lo = 0 := by
  have hsharp : sharpTrans F 1 = 1 / (1 + F) := by
    unfold sharpTrans airy; grind
  have hrec : recSigma F H 1 lo ≤ 0 := by
    by_cases hc : 0 ≤ recSigma F H 1 lo
    · have h2 := (recSigma_nonneg_iff hF hH (by grind)
        hlo hlo1).mp hc
      rw [hsharp] at h2
      by_cases heq : lo = 1 / (1 + F)
      · have h3 : recSigma F H 1 lo
            = recSigma F H 1 (trough F H 0) := by
          rw [trough_sharp hH, heq]
        rw [recSigma_trough hF hH (by grind)] at h3
        grind
      · grind
    · grind
  unfold recLo max
  grind

theorem recLo_eq_rec_of_ge {F H lo : Rat} (hF : 0 < F)
    (hH : 0 < H) (hlo : 0 < lo) (hlo1 : lo < 1)
    (h : 1 / (1 + F) ≤ lo) :
    recLo F H lo = recSigma F H 1 lo := by
  have hsharp : sharpTrans F 1 = 1 / (1 + F) := by
    unfold sharpTrans airy; grind
  have hrec : 0 ≤ recSigma F H 1 lo :=
    (recSigma_nonneg_iff hF hH (by grind) hlo hlo1).mpr
      (by rw [hsharp]; exact h)
  unfold recLo max
  grind

theorem trough_le_iff_rec {F H w t : Rat} (hF : 0 < F)
    (hH : 0 < H) (hw : 0 ≤ w) (ht0 : 0 < t) (ht1 : t < 1)
    (hrec : 0 ≤ recSigma F H 1 t) :
    trough F H w ≤ t ↔ w ≤ recSigma F H 1 t := by
  constructor
  · intro h
    by_cases hc : w ≤ recSigma F H 1 t
    · exact hc
    · have hlt := trough_strictMono_sigma hF hH hrec
        (show recSigma F H 1 t < w by grind)
      rw [trough_recSigma hF hH ht0 ht1] at hlt
      grind
  · intro h
    have hle := trough_mono_sigma hF hH hw h
    rw [trough_recSigma hF hH ht0 ht1] at hle
    exact hle

theorem le_trough_iff_rec {F H w t : Rat} (hF : 0 < F)
    (hH : 0 < H) (hw : 0 ≤ w) (ht0 : 0 < t) (ht1 : t < 1)
    (hrec : 0 ≤ recSigma F H 1 t) :
    t ≤ trough F H w ↔ recSigma F H 1 t ≤ w := by
  constructor
  · intro h
    by_cases hc : recSigma F H 1 t ≤ w
    · exact hc
    · have hlt := trough_strictMono_sigma hF hH hw
        (show w < recSigma F H 1 t by grind)
      rw [trough_recSigma hF hH ht0 ht1] at hlt
      grind
  · intro h
    have hle := trough_mono_sigma hF hH hrec h
    rw [trough_recSigma hF hH ht0 ht1] at hle
    exact hle

theorem recHi_nonneg_of_ge {F H hi : Rat} (hF : 0 < F)
    (hH : 0 < H) (hhi : 0 < hi) (hhi1 : hi < 1)
    (h : 1 / (1 + F) ≤ hi) : 0 ≤ recHi F H hi := by
  unfold recHi
  have hsharp : sharpTrans F 1 = 1 / (1 + F) := by
    unfold sharpTrans airy; grind
  exact (recSigma_nonneg_iff hF hH (by grind) hhi hhi1).mpr
    (by rw [hsharp]; exact h)

theorem mem_bounds {F H sigma lo hi : Rat} (hF : 0 < F)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hlo : 0 < lo)
    (hhi1 : hi < 1) (hlohi : lo ≤ hi)
    (hmem : lo ≤ trough F H sigma
      ∧ trough F H sigma ≤ hi) :
    recLo F H lo ≤ sigma ∧ sigma ≤ recHi F H hi := by
  have htpos := trough_pos hF hH hs
  have ht1 := trough_lt_one hF hH hs
  have hhi : 0 < hi := by grind
  constructor
  · rcases recLo_cases F H lo with h0 | hrec
    · rw [h0]; exact hs
    · rw [hrec, ← recSigma_trough hF hH hs]
      exact recSigma_mono_t hF hH (by grind) hlo
        (by grind : lo < 1) ht1 hmem.1
  · unfold recHi
    rw [← recSigma_trough hF hH hs]
    exact recSigma_mono_t hF hH (by grind) htpos ht1 hhi1
      hmem.2

theorem halfS_mono_sigma {F H a b : Rat} (hF : 0 < F)
    (hH : 0 < H) (ha : 0 ≤ a) (h : a ≤ b) :
    halfS F H a ≤ halfS F H b := by
  by_cases hab : a = b
  · grind
  · have hlt := halfS_strictMono_sigma hF hH ha
      (show a < b by grind)
    grind

theorem interval_readout_bounds {F H sigma lo hi : Rat}
    (hF : 0 < F) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hlo : 0 < lo) (hlohi : lo ≤ hi) (hhi1 : hi < 1)
    (hfeas : 1 / (1 + F) ≤ hi)
    (hmem : lo ≤ trough F H sigma
      ∧ trough F H sigma ≤ hi) :
    recLo F H lo ≤ recHi F H hi
      ∧ recLo F H lo ≤ sigma ∧ sigma ≤ recHi F H hi
      ∧ (1 / (1 + F) ≤ lo →
          recHi F H hi - recLo F H lo
            = H * F * (hi / (1 - hi) - lo / (1 - lo)))
      ∧ (lo ≤ 1 / (1 + F) → recLo F H lo = 0)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 1 / (1 + F) ≤ t
          ∧ t < 1 ∧ recSigma F H 1 t = recLo F H lo)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 1 / (1 + F) ≤ t
          ∧ t < 1 ∧ recSigma F H 1 t = recHi F H hi)
      ∧ (∀ w : Rat, recLo F H lo ≤ w → w ≤ recHi F H hi →
          ∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 1 / (1 + F) ≤ t
            ∧ t < 1 ∧ recSigma F H 1 t = w) := by
  have hhi : 0 < hi := by grind
  have hlo1 : lo < 1 := by grind
  have hrecHi := recHi_nonneg_of_ge hF hH hhi hhi1 hfeas
  have hbounds := mem_bounds hF hH hs hlo hhi1 hlohi hmem
  have hsharp_le_trough : ∀ w : Rat, 0 ≤ w →
      1 / (1 + F) ≤ trough F H w := by
    intro w hw
    rw [← trough_sharp hH]
    exact trough_mono_sigma hF hH (by grind) hw
  refine ⟨by grind, hbounds.1, hbounds.2, ?_, ?_, ?_, ?_, ?_⟩
  · intro hge
    rw [recLo_eq_rec_of_ge hF hH hlo hlo1 hge]
    unfold recHi recSigma
    have e1 : (1 - hi) ≠ 0 := by grind
    have e2 : (1 - lo) ≠ 0 := by grind
    grind
  · intro hle
    exact recLo_eq_zero_of_le hF hH hlo hlo1 hle
  · by_cases hge : 1 / (1 + F) ≤ lo
    · exact ⟨lo, by grind, hlohi, hge, hlo1,
        (recLo_eq_rec_of_ge hF hH hlo hlo1 hge).symm⟩
    · refine ⟨1 / (1 + F), by grind, hfeas, by grind, ?_,
        ?_⟩
      · have hF1 : (0 : Rat) < 1 + F := by grind
        rw [Rat.div_lt_iff hF1]; grind
      · have h1 : recSigma F H 1 (1 / (1 + F)) = 0 := by
          rw [← trough_sharp hH]
          exact recSigma_trough hF hH (by grind)
        rw [h1]
        exact (recLo_eq_zero_of_le hF hH hlo hlo1
          (by grind)).symm
  · exact ⟨hi, hlohi, by grind, hfeas, hhi1, rfl⟩
  · intro w hwlo hwhi
    have hw : 0 ≤ w := by
      have := recLo_nonneg F H lo; grind
    refine ⟨trough F H w, ?_, ?_, hsharp_le_trough w hw,
      trough_lt_one hF hH hw, recSigma_trough hF hH hw⟩
    · by_cases hge : 1 / (1 + F) ≤ lo
      · have hrecLo : recLo F H lo = recSigma F H 1 lo :=
          recLo_eq_rec_of_ge hF hH hlo hlo1 hge
        have hrec : 0 ≤ recSigma F H 1 lo := by
          rw [← hrecLo]; exact recLo_nonneg F H lo
        exact (le_trough_iff_rec hF hH hw hlo hlo1 hrec).mpr
          (by rw [← hrecLo]; exact hwlo)
      · have h1 := hsharp_le_trough w hw
        grind
    · exact (trough_le_iff_rec hF hH hw hhi hhi1
        hrecHi).mpr hwhi

theorem interval_width_bounds {F H sigma a b s : Rat}
    (hF : 0 < F) (hH : 0 < H) (ha : 0 ≤ a)
    (hlo : a ≤ sigma) (hhi : sigma ≤ b) (hv : 0 ≤ s) :
    effF F H b ≤ effF F H sigma
      ∧ effF F H sigma ≤ effF F H a
      ∧ trough F H a ≤ trough F H sigma
      ∧ trough F H sigma ≤ trough F H b
      ∧ contrast F H b ≤ contrast F H sigma
      ∧ contrast F H sigma ≤ contrast F H a
      ∧ transmit F H a s ≤ transmit F H sigma s
      ∧ transmit F H sigma s ≤ transmit F H b s
      ∧ halfS F H a ≤ halfS F H sigma
      ∧ halfS F H sigma ≤ halfS F H b := by
  have hs : 0 ≤ sigma := by grind
  refine ⟨effF_anti_sigma hF hH hs hhi,
    effF_anti_sigma hF hH ha hlo,
    trough_mono_sigma hF hH ha hlo,
    trough_mono_sigma hF hH hs hhi,
    contrast_anti_sigma hF hH hs hhi,
    contrast_anti_sigma hF hH ha hlo,
    transmit_mono_sigma hF hH ha hlo hv,
    transmit_mono_sigma hF hH hs hhi hv,
    halfS_mono_sigma hF hH ha hlo,
    halfS_mono_sigma hF hH hs hhi⟩

theorem interval_common_width
    {F1 H1 F2 H2 sigma lo1 hi1 lo2 hi2 : Rat}
    (hF1 : 0 < F1) (hH1 : 0 < H1) (hF2 : 0 < F2)
    (hH2 : 0 < H2) (hs : 0 ≤ sigma)
    (hlo1 : 0 < lo1) (hhi1 : hi1 < 1) (hle1 : lo1 ≤ hi1)
    (hlo2 : 0 < lo2) (hhi2 : hi2 < 1) (hle2 : lo2 ≤ hi2)
    (hmem1 : lo1 ≤ trough F1 H1 sigma
      ∧ trough F1 H1 sigma ≤ hi1)
    (hmem2 : lo2 ≤ trough F2 H2 sigma
      ∧ trough F2 H2 sigma ≤ hi2) :
    recLo F1 H1 lo1 ≤ sigma ∧ sigma ≤ recHi F1 H1 hi1
      ∧ recLo F2 H2 lo2 ≤ sigma ∧ sigma ≤ recHi F2 H2 hi2
      ∧ recLo F1 H1 lo1 ≤ recHi F2 H2 hi2
      ∧ recLo F2 H2 lo2 ≤ recHi F1 H1 hi1
      ∧ ¬ (recHi F1 H1 hi1 < recLo F2 H2 lo2)
      ∧ ¬ (recHi F2 H2 hi2 < recLo F1 H1 lo1) := by
  have hb1 := mem_bounds hF1 hH1 hs hlo1 hhi1 hle1 hmem1
  have hb2 := mem_bounds hF2 hH2 hs hlo2 hhi2 hle2 hmem2
  refine ⟨hb1.1, hb1.2, hb2.1, hb2.2, by grind, by grind,
    by grind, by grind⟩
