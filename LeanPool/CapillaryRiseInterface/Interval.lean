/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.CapillaryRiseInterface.Basic

/-! # Capillary rise: interval readouts

Interval height readouts are intersected with the
feasible positive height range before any width
bound is stated. Sharp attainable bounds, every
width between attained, endpoint attainment, and
the unbounded-width regime when the readout
interval reaches zero height are proved, never a
raw inverse outside the feasible range. Candidate
only, declared inputs only, no added numbers.
-/

namespace LeanPool.CapillaryRiseInterface

public section

theorem le_div_of_mul_le {a b c : Rat} (_hc : 0 < c)
    (_h : a * c ≤ b) : a ≤ b / c := by
  by_cases he : a * c = b
  · have h2 : a = b / c := by grind
    grind
  · have hlt : a * c < b := by grind
    have h2 := (Rat.lt_div_iff _hc).mpr hlt
    grind

theorem div_le_of_le_mul {a b c : Rat} (_hc : 0 < c)
    (_h : a ≤ b * c) : a / c ≤ b := by
  by_cases he : a = b * c
  · have h2 : a / c = b := by grind
    grind
  · have hlt : a < b * c := by grind
    have h2 := (Rat.div_lt_iff _hc).mpr hlt
    grind

theorem mul_le_of_le_div {a b c : Rat} (_hc : 0 < c)
    (_h : a ≤ b / c) : a * c ≤ b := by
  by_cases he : a = b / c
  · rw [he]
    have e : b / c * c = b := by grind
    rw [e]; grind
  · have hlt : a < b / c := by grind
    have h2 := (Rat.lt_div_iff _hc).mp hlt
    grind

theorem le_mul_of_div_le {a b c : Rat} (_hc : 0 < c)
    (_h : a / c ≤ b) : a ≤ b * c := by
  by_cases he : a / c = b
  · have h2 : a = b * c := by grind
    grind
  · have hlt : a / c < b := by grind
    have h2 := (Rat.div_lt_iff _hc).mp hlt
    grind

theorem widthOf_antitone_height {A h1 h2 : Rat}
    (_hA : 0 < A) (_h1 : 0 < h1) (_h2 : h1 < h2) :
    widthOf A h2 < widthOf A h1 :=
  height_antitone_width _hA _h1 _h2

theorem widthOf_le_of_le_height {A h1 h2 : Rat}
    (_hA : 0 < A) (_h1 : 0 < h1) (_h2 : h1 ≤ h2) :
    widthOf A h2 ≤ widthOf A h1 := by
  by_cases he : h1 = h2
  · rw [he]; grind
  · have := widthOf_antitone_height _hA _h1 (show h1 < h2 by grind)
    grind

theorem height_interval_width_bounds {A lo hi h : Rat}
    (_hA : 0 < A) (_hlo : 0 < lo) (_h1 : lo ≤ h)
    (_h2 : h ≤ hi) :
    A / hi ≤ widthOf A h ∧ widthOf A h ≤ A / lo := by
  have hhi : 0 < hi := by grind
  have hh : 0 < h := by grind
  constructor
  · have := widthOf_le_of_le_height _hA hh _h2
    unfold widthOf at this ⊢; exact this
  · have := widthOf_le_of_le_height _hA _hlo _h1
    unfold widthOf at this ⊢; exact this

theorem every_width_between_attained {A lo hi w : Rat}
    (_hA : 0 < A) (_hlo : 0 < lo) (_hlohi : lo ≤ hi)
    (_hw1 : A / hi ≤ w) (_hw2 : w ≤ A / lo) :
    ∃ h : Rat, lo ≤ h ∧ h ≤ hi ∧ widthOf A h = w := by
  have hhi : 0 < hi := by grind
  have hwpos : 0 < w := by
    have := div_pos_of_pos _hA hhi; grind
  refine ⟨A / w, ?_, ?_, ?_⟩
  · apply le_div_of_mul_le hwpos
    have := mul_le_of_le_div _hlo _hw2; grind
  · apply div_le_of_le_mul hwpos
    have := le_mul_of_div_le hhi _hw1; grind
  · unfold widthOf; grind

theorem interval_endpoint_attained {A lo hi : Rat}
    (_hA : 0 < A) (_hlo : 0 < lo) (_hlohi : lo ≤ hi) :
    widthOf A hi = A / hi ∧ widthOf A lo = A / lo := by
  unfold widthOf; exact ⟨rfl, rfl⟩

theorem feasible_unbounded_width {A lo hi w : Rat}
    (_hA : 0 < A) (_hlo : lo ≤ 0) (_hhi : 0 < hi)
    (_hw : A / hi ≤ w) :
    ∃ h : Rat, lo ≤ h ∧ h ≤ hi ∧ 0 < h ∧ widthOf A h = w := by
  have hwpos : 0 < w := by
    have := div_pos_of_pos _hA _hhi; grind
  refine ⟨A / w, ?_, ?_, div_pos_of_pos _hA hwpos, ?_⟩
  · have := div_pos_of_pos _hA hwpos; grind
  · apply div_le_of_le_mul hwpos
    have := le_mul_of_div_le _hhi _hw; grind
  · unfold widthOf; grind

theorem no_feasible_height {lo hi : Rat} (_hhi : hi ≤ 0) :
    ¬ ∃ h : Rat, lo ≤ h ∧ h ≤ hi ∧ 0 < h := by
  rintro ⟨h, _h1, h2, h3⟩; grind

theorem width_interval_height_bounds {A slo shi sigma : Rat}
    (_hA : 0 < A) (_hslo : 0 < slo) (_h1 : slo ≤ sigma)
    (_h2 : sigma ≤ shi) :
    A / shi ≤ eqHeight A sigma ∧ eqHeight A sigma ≤ A / slo := by
  have hshi : 0 < shi := by grind
  have hs : 0 < sigma := by grind
  constructor
  · have := widthOf_le_of_le_height _hA hs _h2
    unfold widthOf at this
    unfold eqHeight
    exact this
  · have := widthOf_le_of_le_height _hA _hslo _h1
    unfold widthOf at this
    unfold eqHeight
    exact this

theorem width_interval_margin_bounds {A slo shi sigma D : Rat}
    (_hA : 0 < A) (_hslo : 0 < slo) (_h1 : slo ≤ sigma)
    (_h2 : sigma ≤ shi) :
    A / shi - D ≤ heightMargin A sigma D ∧
      heightMargin A sigma D ≤ A / slo - D := by
  have := width_interval_height_bounds _hA _hslo _h1 _h2
  unfold heightMargin; grind

theorem common_width_overlap {lo1 hi1 lo2 hi2 s : Rat}
    (_h1 : lo1 ≤ s) (_h2 : s ≤ hi1) (_h3 : lo2 ≤ s)
    (_h4 : s ≤ hi2) : lo1 ≤ hi2 ∧ lo2 ≤ hi1 := by
  constructor <;> grind

theorem disjoint_no_common_width {lo1 hi1 lo2 hi2 s : Rat}
    (_hdis : hi1 < lo2) :
    ¬ (lo1 ≤ s ∧ s ≤ hi1 ∧ lo2 ≤ s ∧ s ≤ hi2) := by
  rintro ⟨_a, b, c, _d⟩; grind

theorem height_ratio_two_drives {A1 A2 sigma : Rat}
    (_hA2 : A2 ≠ 0) (_hs : sigma ≠ 0) :
    eqHeight A1 sigma / eqHeight A2 sigma = A1 / A2 := by
  unfold eqHeight; grind


theorem width_bounds_widen {A lo1 lo2 hi1 hi2 h : Rat}
    (_hA : 0 < A) (_hlo : 0 < lo2) (_hle : lo2 ≤ lo1)
    (_h1 : lo1 ≤ h) (_h2 : h ≤ hi1) (_hhi : hi1 ≤ hi2) :
    A / hi2 ≤ widthOf A h ∧ widthOf A h ≤ A / lo2 := by
  have hhi2 : 0 < hi2 := by grind
  have hh : 0 < h := by grind
  constructor
  · have hle1 : h ≤ hi2 := by grind
    have := widthOf_le_of_le_height _hA hh hle1
    unfold widthOf at this ⊢; exact this
  · have hle2 : lo2 ≤ h := by grind
    have := widthOf_le_of_le_height _hA _hlo hle2
    unfold widthOf at this ⊢; exact this

theorem height_in_interval_of_width {A lo hi sigma : Rat}
    (_hA : 0 < A) (_hlo : 0 < lo) (_hlohi : lo ≤ hi)
    (_hs : 0 < sigma) (_h1 : A / hi ≤ sigma)
    (_h2 : sigma ≤ A / lo) :
    lo ≤ eqHeight A sigma ∧ eqHeight A sigma ≤ hi := by
  obtain ⟨h, hh1, hh2, hh3⟩ :=
    every_width_between_attained _hA _hlo _hlohi _h1 _h2
  have hheq : h = eqHeight A sigma := by
    unfold widthOf at hh3
    unfold eqHeight
    grind
  grind

/-! ## Main declarations -/

theorem interval_readout_bounds {A lo hi h w : Rat} (_hA : 0 < A) (_hlo
: 0 < lo) (_hlohi : lo ≤ hi) (_h1 : lo ≤ h) (_h2 : h ≤ hi) (_hw1 : A /
hi ≤ w) (_hw2 : w ≤ A / lo) :
    (A / hi ≤ widthOf A h ∧ widthOf A h ≤ A / lo) ∧ (∃ h' : Rat, lo ≤ h'
    ∧ h' ≤ hi ∧ widthOf A h' = w) ∧ widthOf A hi = A / hi ∧ widthOf A lo
    = A / lo := by
  exact ⟨height_interval_width_bounds _hA _hlo _h1 _h2,
    every_width_between_attained _hA _hlo _hlohi _hw1 _hw2,
    (interval_endpoint_attained _hA _hlo _hlohi).1, (interval_endpoint_attained _hA _hlo _hlohi).2⟩

/-- Unbounded widths occur only in the distinct regime
where the readout interval reaches nonpositive heights:
`lo ≤ 0 < hi`. This is not part of the bounded
`0 < lo` readout theorem above. -/
theorem interval_unbounded_width {A lo hi w : Rat} (_hA : 0 < A)
    (_hlo : lo ≤ 0) (_hhi : 0 < hi) (_hw : A / hi ≤ w) :
    ∃ h : Rat, lo ≤ h ∧ h ≤ hi ∧ 0 < h ∧ widthOf A h = w :=
  feasible_unbounded_width _hA _hlo _hhi _hw

theorem interval_width_bounds {A slo shi sigma D : Rat} (_hA : 0 < A)
(_hslo : 0 < slo) (_h1 : slo ≤ sigma) (_h2 : sigma ≤ shi) (_hD : 0 < D)
:
    (A / shi ≤ eqHeight A sigma ∧ eqHeight A sigma ≤ A / slo) ∧ (A / shi
    - D ≤ heightMargin A sigma D ∧ heightMargin A sigma D ≤ A / slo - D)
    ∧ (shi < critWidth A D → D < eqHeight A sigma) ∧ (critWidth A D <
    slo → eqHeight A sigma < D) := by
  exact ⟨width_interval_height_bounds _hA _hslo _h1 _h2,
    width_interval_margin_bounds _hA _hslo _h1 _h2,
    fun hlt => (demand_lt_height_iff (by grind) _hD).mpr (by grind),
    fun hlt => (height_lt_demand_iff (by grind) _hD).mpr (by grind)⟩

theorem interval_common_width {A1 A2 lo1 hi1 lo2 hi2 s : Rat} (_hA1 : 0
< A1) (_hA2 : 0 < A2) (_hs : 0 < s) (_h1 : lo1 ≤ s) (_h2 : s ≤ hi1) (_h3
: lo2 ≤ s) (_h4 : s ≤ hi2) :
    (lo1 ≤ hi2 ∧ lo2 ≤ hi1) ∧ eqHeight A1 s / eqHeight A2 s = A1 / A2 ∧
    widthOf A1 (eqHeight A1 s) = s ∧ widthOf A2 (eqHeight A2 s) = s ∧
    (hi1 < lo2 → False) := by
  exact ⟨common_width_overlap _h1 _h2 _h3 _h4,
    height_ratio_two_drives (ne_zero_of_pos _hA2) (ne_zero_of_pos _hs),
    widthOf_eqHeight (ne_zero_of_pos _hA1) (ne_zero_of_pos _hs),
    widthOf_eqHeight (ne_zero_of_pos _hA2) (ne_zero_of_pos _hs),
    fun hdis => disjoint_no_common_width hdis ⟨_h1, _h2, _h3, _h4⟩⟩

end

end LeanPool.CapillaryRiseInterface
