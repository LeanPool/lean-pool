/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

public import LeanPool.BuoyancyDraftInterface.Basic

/-! # Buoyancy draft: sharp interval width bounds

Interval draft readouts are intersected with the feasible specimen range
before width bounds are stated; sharp endpoints and every width between
are attained by feasible drafts, and disjoint common-width intervals
falsify. Candidate only, declared inputs only, no added numbers.
-/

namespace LeanPool.BuoyancyDraftInterface

public section
/-- Sharp lower width bound from a draft interval,
intersected with the feasible specimen range. -/
@[expose] def widthLo (a c f H lo : Rat) : Rat :=
  max 0 (widthOfDraft a c f H lo)

/-- Sharp upper width bound from a draft interval,
intersected with the feasible specimen range. -/
@[expose] def widthHi (a c f H hi : Rat) : Rat :=
  min H (widthOfDraft a c f H hi)

theorem widthOfDraft_le_iff {a c f H sigma d : Rat}
    (_hf : 0 < f) (_hca : a < c) :
    (widthOfDraft a c f H d ≤ sigma ↔
      d ≤ draft a c f H sigma) := by
  unfold widthOfDraft widthOfMass draft massPerArea
  have hc : (0:Rat) < c - a := by grind
  rw [div_le_iff_pos hc, le_div_iff_pos _hf]
  grind

theorem le_widthOfDraft_iff {a c f H sigma d : Rat}
    (_hf : 0 < f) (_hca : a < c) :
    (sigma ≤ widthOfDraft a c f H d ↔
      draft a c f H sigma ≤ d) := by
  unfold widthOfDraft widthOfMass draft massPerArea
  have hc : (0:Rat) < c - a := by grind
  rw [le_div_iff_pos hc, div_le_iff_pos _hf]
  grind

theorem widthLo_nonneg {a c f H lo : Rat} :
    0 ≤ widthLo a c f H lo := by
  unfold widthLo; grind

theorem widthHi_le_height {a c f H hi : Rat} :
    widthHi a c f H hi ≤ H := by
  unfold widthHi; grind

theorem widthLo_le {a c f H sigma lo : Rat}
    (_hf : 0 < f) (_hca : a < c) (_hs0 : 0 ≤ sigma)
    (_hlo : lo ≤ draft a c f H sigma) :
    widthLo a c f H lo ≤ sigma := by
  unfold widthLo
  have h2 := (widthOfDraft_le_iff _hf _hca).mpr _hlo
  grind

theorem le_widthHi {a c f H sigma hi : Rat}
    (_hf : 0 < f) (_hca : a < c) (_hsH : sigma ≤ H)
    (_hhi : draft a c f H sigma ≤ hi) :
    sigma ≤ widthHi a c f H hi := by
  unfold widthHi
  have h2 := (le_widthOfDraft_iff _hf _hca).mpr _hhi
  grind

theorem draft_widthLo_ge {a c f H lo : Rat}
    (_hf : 0 < f) (_hca : a < c) :
    lo ≤ draft a c f H (widthLo a c f H lo) := by
  by_cases h : widthOfDraft a c f H lo ≤ 0
  · have hLo : widthLo a c f H lo = 0 := by
      unfold widthLo; grind
    rw [hLo]
    exact (widthOfDraft_le_iff _hf _hca).mp h
  · have hLo : widthLo a c f H lo
        = widthOfDraft a c f H lo := by
      unfold widthLo; grind
    rw [hLo, draft_widthOfDraft (ne_zero_of_pos _hf)
      (by grind)]; grind

theorem draft_widthHi_le {a c f H hi : Rat}
    (_hf : 0 < f) (_hca : a < c) :
    draft a c f H (widthHi a c f H hi) ≤ hi := by
  by_cases h : H ≤ widthOfDraft a c f H hi
  · have hHi : widthHi a c f H hi = H := by
      unfold widthHi; grind
    rw [hHi]
    exact (le_widthOfDraft_iff _hf _hca).mp h
  · have hHi : widthHi a c f H hi
        = widthOfDraft a c f H hi := by
      unfold widthHi; grind
    rw [hHi, draft_widthOfDraft (ne_zero_of_pos _hf)
      (by grind)]; grind

theorem draft_widthLo_le {a c f H sigma lo hi : Rat}
    (_hf : 0 < f) (_hca : a < c) (_hH : 0 < H)
    (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H)
    (_hlo : lo ≤ draft a c f H sigma)
    (_hhi : draft a c f H sigma ≤ hi) :
    draft a c f H (widthLo a c f H lo) ≤ hi := by
  have h1 := draft_mono (H := H) _hf _hca
    (widthLo_le _hf _hca _hs0 _hlo)
  grind

theorem draft_widthHi_ge {a c f H sigma lo hi : Rat}
    (_hf : 0 < f) (_hca : a < c) (_hH : 0 < H)
    (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H)
    (_hlo : lo ≤ draft a c f H sigma)
    (_hhi : draft a c f H sigma ≤ hi) :
    lo ≤ draft a c f H (widthHi a c f H hi) := by
  have h1 := draft_mono (H := H) _hf _hca
    (le_widthHi _hf _hca _hsH _hhi)
  grind

theorem interval_between {a c f H lo hi w : Rat}
    (_hf : 0 < f) (_hca : a < c) (_hH : 0 < H)
    (_hw1 : widthLo a c f H lo ≤ w)
    (_hw2 : w ≤ widthHi a c f H hi) :
    lo ≤ draft a c f H w ∧ draft a c f H w ≤ hi ∧
      0 ≤ w ∧ w ≤ H := by
  have hnn := widthLo_nonneg (a := a) (c := c) (f := f)
    (H := H) (lo := lo)
  have hleH := widthHi_le_height (a := a) (c := c)
    (f := f) (H := H) (hi := hi)
  refine ⟨?_, ?_, by grind, by grind⟩
  · have h1 := draft_widthLo_ge (H := H) (lo := lo) _hf _hca
    have h2 := draft_mono (H := H) _hf _hca _hw1
    grind
  · have h1 := draft_mono (H := H) _hf _hca _hw2
    have h2 := draft_widthHi_le (H := H) (hi := hi) _hf _hca
    grind

theorem widthLo_mono {a c f H lo1 lo2 : Rat}
    (_hf : 0 < f) (_hca : a < c) (_h : lo1 ≤ lo2) :
    widthLo a c f H lo1 ≤ widthLo a c f H lo2 := by
  unfold widthLo widthOfDraft widthOfMass
  have hc : (0:Rat) < c - a := by grind
  have hdiv : (f * lo1 - a * H) / (c - a)
      ≤ (f * lo2 - a * H) / (c - a) := by
    rw [div_le_iff_pos hc]
    have heq : (f * lo2 - a * H) / (c - a) * (c - a)
        = f * lo2 - a * H := by grind
    rw [heq]
    have hprod : f * lo1 ≤ f * lo2 := by
      have := mul_nonneg_rat (by grind : (0:Rat) ≤ f)
        (show (0:Rat) ≤ lo2 - lo1 by grind)
      grind
    grind
  grind

theorem widthHi_mono {a c f H hi1 hi2 : Rat}
    (_hf : 0 < f) (_hca : a < c) (_h : hi1 ≤ hi2) :
    widthHi a c f H hi1 ≤ widthHi a c f H hi2 := by
  unfold widthHi widthOfDraft widthOfMass
  have hc : (0:Rat) < c - a := by grind
  have hdiv : (f * hi1 - a * H) / (c - a)
      ≤ (f * hi2 - a * H) / (c - a) := by
    rw [div_le_iff_pos hc]
    have heq : (f * hi2 - a * H) / (c - a) * (c - a)
        = f * hi2 - a * H := by grind
    rw [heq]
    have hprod : f * hi1 ≤ f * hi2 := by
      have := mul_nonneg_rat (by grind : (0:Rat) ≤ f)
        (show (0:Rat) ≤ hi2 - hi1 by grind)
      grind
    grind
  grind

theorem widthLo_le_widthHi {a c f H sigma lo hi : Rat}
    (_hf : 0 < f) (_hca : a < c) (_hs0 : 0 ≤ sigma)
    (_hsH : sigma ≤ H)
    (_hlo : lo ≤ draft a c f H sigma)
    (_hhi : draft a c f H sigma ≤ hi) :
    widthLo a c f H lo ≤ widthHi a c f H hi := by
  have h1 := widthLo_le _hf _hca _hs0 _hlo
  have h2 := le_widthHi _hf _hca _hsH _hhi
  grind

theorem draft_interval_width_span {a c f H lo hi : Rat}
    (_hf : 0 < f) (_hca : a < c)
    (_hlo : 0 ≤ widthOfDraft a c f H lo)
    (_hhi : widthOfDraft a c f H hi ≤ H) :
    widthHi a c f H hi - widthLo a c f H lo
      = f * (hi - lo) / (c - a) := by
  unfold widthHi widthLo widthOfDraft widthOfMass
  have hhi2 : (f * hi - a * H) / (c - a) ≤ H := _hhi
  have hlo2 : 0 ≤ (f * lo - a * H) / (c - a) := _hlo
  have hmin : min H ((f * hi - a * H) / (c - a))
      = (f * hi - a * H) / (c - a) := by grind
  have hmax : max 0 ((f * lo - a * H) / (c - a))
      = (f * lo - a * H) / (c - a) := by grind
  rw [hmin, hmax]
  grind

/-! ## Main declarations -/

theorem interval_readout_bounds {a c f H sigma lo hi : Rat} (_hf : 0 < f) (_hca : a < c) (_hH : 0
    < H) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) (_hlo : lo ≤ draft a c f H sigma) (_hhi : draft a c
    f H sigma ≤ hi) :
    widthLo a c f H lo ≤ sigma ∧ sigma ≤ widthHi a c f H hi ∧ lo ≤ draft a c f H (widthLo a c f H
      lo) ∧ draft a c f H (widthLo a c f H lo) ≤ hi ∧ lo ≤ draft a c f H (widthHi a c f H hi) ∧
      draft a c f H (widthHi a c f H hi) ≤ hi ∧ (∀ w : Rat, widthLo a c f H lo ≤ w → w ≤ widthHi a
      c f H hi → lo ≤ draft a c f H w ∧ draft a c f H w ≤ hi ∧ 0 ≤ w ∧ w ≤ H) := by
  exact ⟨widthLo_le _hf _hca _hs0 _hlo, le_widthHi _hf _hca _hsH _hhi, draft_widthLo_ge _hf _hca,
    draft_widthLo_le _hf _hca _hH _hs0 _hsH _hlo _hhi, draft_widthHi_ge _hf _hca _hH _hs0 _hsH
    _hlo _hhi, draft_widthHi_le _hf _hca, fun w hw1 hw2 => interval_between _hf _hca _hH hw1 hw2⟩

theorem interval_width_bounds {a c f H s1 s2 : Rat} (_hf : 0 < f) (_hca : a < c) (_h : s1 ≤ s2) :
    draft a c f H s1 ≤ draft a c f H s2 ∧ massPerArea a c H s1 ≤ massPerArea a c H s2 ∧ reserve a
      c f H s2 ≤ reserve a c f H s1 ∧ freeboard a c f H s2 ≤ freeboard a c f H s1 ∧ (s2 <
      critWidth a c f H → draft a c f H s2 < H) ∧ (critWidth a c f H < s1 → H < draft a c f H s1)
      := by
  exact ⟨draft_mono _hf _hca _h, mass_mono _hca _h, reserve_antitone _hca _h, freeboard_antitone
    _hf _hca _h, fun h => (draft_lt_height_iff _hf _hca).mpr h, fun h => (height_lt_draft_iff _hf
    _hca).mpr h⟩

theorem interval_common_width {a c f H sigma lo1 hi1 lo2 hi2 : Rat} (_hf : 0 < f) (_hca : a < c)
    (_hH : 0 < H) (_hs0 : 0 ≤ sigma) (_hsH : sigma ≤ H) (_hlo1 : lo1 ≤ draft a c f H sigma) (_hhi1
    : draft a c f H sigma ≤ hi1) (_hlo2 : lo2 ≤ draft a c f H sigma) (_hhi2 : draft a c f H sigma
    ≤ hi2) :
    max (widthLo a c f H lo1) (widthLo a c f H lo2) ≤ sigma ∧ sigma ≤ min (widthHi a c f H hi1)
      (widthHi a c f H hi2) ∧ max (widthLo a c f H lo1) (widthLo a c f H lo2) ≤ min (widthHi a c f
      H hi1) (widthHi a c f H hi2) ∧ ¬ (widthHi a c f H hi1 < widthLo a c f H lo2) ∧ ¬ (widthHi a
      c f H hi2 < widthLo a c f H lo1) := by
  have h1 := widthLo_le _hf _hca _hs0 _hlo1; have h2 := widthLo_le _hf _hca _hs0 _hlo2; have h3 :=
    le_widthHi _hf _hca _hsH _hhi1; have h4 := le_widthHi _hf _hca _hsH _hhi2; exact ⟨by grind, by
    grind, by grind, by grind, by grind⟩
