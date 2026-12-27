/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module
public import LeanPool.LogisticFixedPointInterface.Basic

/-! # Logistic fixed-point interface: interval readouts

Interval fixed-point readouts force sharp bounds on
recovered width, with the readout interval
intersected with the feasible range at or below
the sharp fixed point and above zero, so the lower
width bound is cut at zero and never a raw negative
inverse from a readout above sharp. The recovered
width is affine in the readout, so the exact span
inside the feasible range is scale times sharp
parameter times readout span. Width intervals trap
every readout and regime, and two systems sharing
one width have overlapping recovered intervals;
disjoint recovered intervals falsify a common width
with errors included. Candidate model only. No
added numbers: bounds are declared inputs.
-/

namespace LeanPool.LogisticFixedPointInterface

public section

/-- Sharp lower width bound from an interval
fixed-point readout: the raw inverse bound from
the upper readout end, cut at zero width. -/
@[expose] def recLo (R H hi : Rat) : Rat :=
  max 0 (recSigmaX R H hi)
/-- Upper width bound from an interval fixed-point
readout: the inverse bound from the lower end. -/
@[expose] def recHi (R H lo : Rat) : Rat :=
  recSigmaX R H lo

theorem recLo_nonneg (R H hi : Rat) : 0 ≤ recLo R H hi := by
  unfold recLo; grind

theorem recLo_cases (R H hi : Rat) :
    recLo R H hi = 0 ∨ recLo R H hi = recSigmaX R H hi := by
  unfold recLo; grind

theorem recLo_eq_zero_of_sharp_lt {R H hi : Rat}
    (hR : 0 < R) (hH : 0 < H) (h : sharpFixed R < hi) :
    recLo R H hi = 0 := by
  unfold recLo
  have hneg : recSigmaX R H hi < 0 := by
    rw [recSigmaX_eq_mul hR]
    have hp : (0 : Rat) < H * R := Rat.mul_pos hH hR
    have hh := Rat.mul_pos hp
      (show (0 : Rat) < hi - sharpFixed R by grind)
    grind
  grind

theorem recLo_eq_rec_of_le_sharp {R H hi : Rat}
    (hR : 0 < R) (hH : 0 < H) (h : hi ≤ sharpFixed R) :
    recLo R H hi = recSigmaX R H hi := by
  unfold recLo
  have hnn : (0 : Rat) ≤ recSigmaX R H hi :=
    (recSigmaX_nonneg_iff hR hH).mpr h
  grind

theorem recHi_nonneg_of_le_sharp {R H lo : Rat}
    (hR : 0 < R) (hH : 0 < H) (h : lo ≤ sharpFixed R) :
    0 ≤ recHi R H lo := by
  unfold recHi
  exact (recSigmaX_nonneg_iff hR hH).mpr h

theorem recLo_le_recHi {R H lo hi : Rat} (hR : 0 < R)
    (hH : 0 < H) (hle : lo ≤ hi) (hfeas : lo ≤ sharpFixed R) :
    recLo R H hi ≤ recHi R H lo := by
  unfold recLo recHi
  have h1 : recSigmaX R H hi ≤ recSigmaX R H lo :=
    recSigmaX_anti hR hH hle
  have h2 : (0 : Rat) ≤ recSigmaX R H lo :=
    (recSigmaX_nonneg_iff hR hH).mpr hfeas
  grind

theorem mem_bounds {R H sigma lo hi : Rat} (hR : 0 < R)
    (hH : 0 < H) (_hs : 0 ≤ sigma)
    (hmem : lo ≤ xStar R H sigma ∧ xStar R H sigma ≤ hi) :
    recLo R H hi ≤ sigma ∧ sigma ≤ recHi R H lo := by
  have hrec := recSigmaX_xStar hR hH _hs
  have h1 : recSigmaX R H hi ≤ sigma := by
    have hh := recSigmaX_anti hR hH hmem.2
    grind
  have h2 : sigma ≤ recSigmaX R H lo := by
    have hh := recSigmaX_anti hR hH hmem.1
    grind
  unfold recLo recHi
  exact ⟨by grind, h2⟩

theorem span_exact {R H lo hi : Rat} (hR : 0 < R)
    (_hH : 0 < H) (hhi : hi ≤ sharpFixed R) :
    recHi R H lo - recLo R H hi = H * R * (hi - lo) := by
  rw [recLo_eq_rec_of_le_sharp hR _hH hhi]
  unfold recHi
  rw [recSigmaX_eq_mul hR, recSigmaX_eq_mul hR]
  grind

theorem endpoint_lo_attained {R H lo hi : Rat}
    (hR : 0 < R) (hH : 0 < H) (hlo : 0 < lo)
    (hle : lo ≤ hi) (hfeas : lo ≤ sharpFixed R) :
    ∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 < t
      ∧ t ≤ sharpFixed R ∧ recSigmaX R H t = recLo R H hi := by
  by_cases hhi : hi ≤ sharpFixed R
  · exact ⟨hi, hle, by grind, by grind, hhi,
      (recLo_eq_rec_of_le_sharp hR hH hhi).symm⟩
  · refine ⟨sharpFixed R, hfeas, by grind, by grind,
      by grind, ?_⟩
    rw [recLo_eq_zero_of_sharp_lt hR hH (by grind)]
    rw [recSigmaX_eq_mul hR]; grind

theorem endpoint_hi_attained {R H lo hi : Rat}
    (_hR : 0 < R) (_hH : 0 < H) (hlo : 0 < lo)
    (hle : lo ≤ hi) (hfeas : lo ≤ sharpFixed R) :
    ∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 < t
      ∧ t ≤ sharpFixed R ∧ recSigmaX R H t = recHi R H lo := by
  exact ⟨lo, by grind, hle, hlo, hfeas, rfl⟩

theorem every_width_between {R H lo hi w : Rat}
    (hR : 0 < R) (hH : 0 < H) (_hle : lo ≤ hi)
    (_hfeas : lo ≤ sharpFixed R)
    (hw1 : recLo R H hi ≤ w) (hw2 : w ≤ recHi R H lo) :
    ∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 ≤ w
      ∧ recSigmaX R H t = w ∧ t = xStar R H w := by
  have hw0 : (0 : Rat) ≤ w := by
    have h := recLo_nonneg R H hi; grind
  refine ⟨xStar R H w, ?_, ?_, hw0,
    recSigmaX_xStar hR hH hw0, rfl⟩
  · exact (xStar_ge_iff_rec hR hH hw0).mpr hw2
  · by_cases hhi : hi ≤ sharpFixed R
    · rw [recLo_eq_rec_of_le_sharp hR hH hhi] at hw1
      exact (xStar_le_iff_rec hR hH hw0).mpr hw1
    · have h1 : xStar R H w ≤ sharpFixed R :=
        xStar_le_sharp hR hH hw0
      grind

theorem interval_readout_bounds {R H sigma lo hi : Rat}
    (hR : 0 < R) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hlo : 0 < lo) (hle : lo ≤ hi) (hhi1 : hi < 1)
    (hfeas : lo ≤ sharpFixed R)
    (hmem : lo ≤ xStar R H sigma
      ∧ xStar R H sigma ≤ hi) :
    recLo R H hi ≤ recHi R H lo
      ∧ recLo R H hi ≤ sigma ∧ sigma ≤ recHi R H lo
      ∧ 0 ≤ recLo R H hi
      ∧ (recLo R H hi = 0
          ∨ recLo R H hi = recSigmaX R H hi)
      ∧ (hi ≤ sharpFixed R →
          recHi R H lo - recLo R H hi = H * R * (hi - lo))
      ∧ (sharpFixed R < hi → recLo R H hi = 0)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 < t
          ∧ t ≤ sharpFixed R
          ∧ recSigmaX R H t = recLo R H hi)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 < t
          ∧ t ≤ sharpFixed R
          ∧ recSigmaX R H t = recHi R H lo)
      ∧ (∀ w : Rat, recLo R H hi ≤ w → w ≤ recHi R H lo →
          ∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ 0 ≤ w
            ∧ recSigmaX R H t = w ∧ t = xStar R H w)
      ∧ lo ≤ sharpFixed R ∧ 0 < lo ∧ hi < 1 := by
  have hb := mem_bounds hR hH hs hmem
  exact ⟨recLo_le_recHi hR hH hle hfeas, hb.1, hb.2,
    recLo_nonneg R H hi, recLo_cases R H hi,
    fun hhi => span_exact hR hH hhi,
    fun hhi => recLo_eq_zero_of_sharp_lt hR hH hhi,
    endpoint_lo_attained hR hH hlo hle hfeas,
    endpoint_hi_attained hR hH hlo hle hfeas,
    fun w hw1 hw2 =>
      every_width_between hR hH hle hfeas hw1 hw2,
    hfeas, hlo, hhi1⟩

/-! ## Width-interval trapping -/

theorem interval_width_bounds {R H sigma a b : Rat}
    (hR : 0 < R) (hH : 0 < H) (ha : 0 ≤ a)
    (h1 : a ≤ sigma) (h2 : sigma ≤ b) :
    effR R H b ≤ effR R H sigma
      ∧ effR R H sigma ≤ effR R H a
      ∧ xStar R H b ≤ xStar R H sigma
      ∧ xStar R H sigma ≤ xStar R H a
      ∧ multOf R H a ≤ multOf R H sigma
      ∧ multOf R H sigma ≤ multOf R H b
      ∧ (b < sigma3 R H → 3 < effR R H sigma
          ∧ multOf R H sigma < -1)
      ∧ (sigma3 R H < a → b < sigma1 R H →
          1 < effR R H sigma ∧ effR R H sigma < 3
            ∧ absRat (multOf R H sigma) < 1)
      ∧ (sigma1 R H < a → effR R H sigma < 1
          ∧ xStar R H sigma < 0) := by
  have hs : (0 : Rat) ≤ sigma := by grind
  refine ⟨effR_anti hR hH hs h2, effR_anti hR hH ha h1,
    xStar_anti hR hH hs h2, xStar_anti hR hH ha h1,
    multOf_mono hR hH ha h1, multOf_mono hR hH hs h2,
    fun hb => ⟨?_, ?_⟩, fun ha3 hb1 => ?_,
    fun ha1 => ⟨?_, ?_⟩⟩
  · exact (overstable_iff hR hH hs).mpr (by grind)
  · exact (multOf_lt_neg_one_iff hR hH hs).mpr (by grind)
  · have hstable := (stable_iff hR hH hs).mpr
      ⟨by grind, by grind⟩
    have habs := (absMult_lt_one_iff hR hH hs).mpr
      ⟨by grind, by grind⟩
    exact ⟨hstable.1, hstable.2, habs⟩
  · exact (extinction_iff hR hH hs).mpr (by grind)
  · exact (xStar_neg_iff hR hH hs).mpr (by grind)

/-! ## Common width across two systems -/

theorem interval_common_width {R1 H1 R2 H2 sigma
    lo1 hi1 lo2 hi2 : Rat}
    (hR1 : 0 < R1) (hH1 : 0 < H1) (hR2 : 0 < R2)
    (hH2 : 0 < H2) (hs : 0 ≤ sigma)
    (hmem1 : lo1 ≤ xStar R1 H1 sigma
      ∧ xStar R1 H1 sigma ≤ hi1)
    (hmem2 : lo2 ≤ xStar R2 H2 sigma
      ∧ xStar R2 H2 sigma ≤ hi2) :
    recLo R1 H1 hi1 ≤ sigma ∧ sigma ≤ recHi R1 H1 lo1
      ∧ recLo R2 H2 hi2 ≤ sigma ∧ sigma ≤ recHi R2 H2 lo2
      ∧ recLo R1 H1 hi1 ≤ recHi R2 H2 lo2
      ∧ recLo R2 H2 hi2 ≤ recHi R1 H1 lo1
      ∧ ¬ recHi R1 H1 lo1 < recLo R2 H2 hi2
      ∧ ¬ recHi R2 H2 lo2 < recLo R1 H1 hi1 := by
  have hb1 := mem_bounds hR1 hH1 hs hmem1
  have hb2 := mem_bounds hR2 hH2 hs hmem2
  exact ⟨hb1.1, hb1.2, hb2.1, hb2.2, by grind, by grind,
    by grind, by grind⟩

theorem disjoint_falsifies {R1 H1 R2 H2 sigma
    lo1 hi1 lo2 hi2 : Rat}
    (hR1 : 0 < R1) (hH1 : 0 < H1) (hR2 : 0 < R2)
    (hH2 : 0 < H2) (hs : 0 ≤ sigma)
    (hdisj : recHi R1 H1 lo1 < recLo R2 H2 hi2) :
    ¬ (lo1 ≤ xStar R1 H1 sigma ∧ xStar R1 H1 sigma ≤ hi1
      ∧ lo2 ≤ xStar R2 H2 sigma
      ∧ xStar R2 H2 sigma ≤ hi2) := by
  intro hmem
  have hb1 := mem_bounds hR1 hH1 hs ⟨hmem.1, hmem.2.1⟩
  have hb2 := mem_bounds hR2 hH2 hs ⟨hmem.2.2.1, hmem.2.2.2⟩
  grind

end

end LeanPool.LogisticFixedPointInterface
