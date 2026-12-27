/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiffusionWidthInterface.Basic

/-! # Diffusion width interface: interval feasibility

Interval displacement readouts force the squared
width into sharp bounds with endpoints attained and
exact spans; interval width readouts force the
readout into sharp bounds; two times share the
common squared width, so disjoint recovered
intervals falsify with errors included, no refit.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known diffusion
relation and the specified dynamics.
No values are assigned and no data is invented.
Greg D. Partin's C19 foundation is credited
distinctly in the card and formalization; Partin
is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout;
no root or floating point.
-/

namespace LeanPool.DiffusionWidthInterface

public section


theorem interval_sq_bounds {a sigma t lo hi : Rat}
    (h1 : lo ≤ msd a sigma t) (h2 : msd a sigma t ≤ hi) :
    lo - a * t ≤ sigma * sigma
      ∧ sigma * sigma ≤ hi - a * t := by
  unfold msd at h1 h2
  constructor <;> grind

theorem interval_sq_span (a t lo hi : Rat) :
    (hi - a * t) - (lo - a * t) = hi - lo := by grind

theorem interval_sq_endpoints {a t lo hi : Rat}
    (h : lo ≤ hi) :
    (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ y - a * t = lo - a * t)
      ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ y - a * t = hi - a * t) :=
  ⟨⟨lo, by grind, h, rfl⟩, ⟨hi, h, by grind, rfl⟩⟩

theorem interval_msd_bounds {a s lo hi t : Rat}
    (hlo : 0 ≤ lo) (h1 : lo ≤ s) (h2 : s ≤ hi) :
    msd a lo t ≤ msd a s t ∧ msd a s t ≤ msd a hi t := by
  constructor
  · exact msd_mono_width_le hlo h1
  · exact msd_mono_width_le (by grind) h2

theorem interval_msd_span (a lo hi t : Rat) :
    msd a hi t - msd a lo t = hi * hi - lo * lo := by
  unfold msd; grind

theorem interval_common_sq {a sigma t1 t2 lo1 hi1 lo2 hi2 : Rat}
    (ha1 : lo1 ≤ msd a sigma t1) (ha2 : msd a sigma t1 ≤ hi1)
    (hb1 : lo2 ≤ msd a sigma t2) (hb2 : msd a sigma t2 ≤ hi2) :
    lo1 - a * t1 ≤ sigma * sigma
      ∧ sigma * sigma ≤ hi1 - a * t1
      ∧ lo2 - a * t2 ≤ sigma * sigma
      ∧ sigma * sigma ≤ hi2 - a * t2
      ∧ ¬ (hi1 - a * t1 < lo2 - a * t2)
      ∧ ¬ (hi2 - a * t2 < lo1 - a * t1) := by
  have h1 := interval_sq_bounds ha1 ha2
  have h2 := interval_sq_bounds hb1 hb2
  refine ⟨h1.1, h1.2, h2.1, h2.2, ?_, ?_⟩ <;> grind

theorem interval_slope_bounds {a sigma t1 t2 lo hi : Rat}
    (h : t1 < t2) (h1 : lo ≤ msd a sigma t2)
    (h2 : msd a sigma t2 ≤ hi) :
    slope (msd a sigma t1) lo t1 t2 ≤ a
      ∧ a ≤ slope (msd a sigma t1) hi t1 t2 := by
  have hne : (0 : Rat) < t2 - t1 := by grind
  have hmul : msd a sigma t2 - msd a sigma t1
      = a * (t2 - t1) := by
    rw [msd_diff_time]
  unfold slope
  rw [div_le_iff_of_pos hne, le_div_iff_of_pos hne]
  constructor <;> grind


/-- Main: interval_readout_bounds. -/
theorem interval_readout_bounds {a sigma t lo hi : Rat} (h1 : lo ≤ msd a sigma t) (h2 : msd a sigma t ≤ hi) :
    lo - a * t ≤ sigma * sigma ∧ sigma * sigma ≤ hi - a * t ∧ (hi - a * t) - (lo - a * t) = hi - lo ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ y - a * t = lo - a * t) ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ y - a * t = hi - a * t) := by
  exact ⟨(interval_sq_bounds h1 h2).1, (interval_sq_bounds h1 h2).2, interval_sq_span a t lo hi, ⟨lo, by grind, by grind, rfl⟩, ⟨hi, by grind, by grind, rfl⟩⟩

/-- Main: interval_width_bounds. -/
theorem interval_width_bounds {a lo hi t s : Rat} (hlo : 0 ≤ lo) (hhi : lo ≤ hi) (hs1 : lo ≤ s) (hs2 : s ≤ hi) :
    msd a lo t ≤ msd a s t ∧ msd a s t ≤ msd a hi t ∧ msd a hi t - msd a lo t = hi * hi - lo * lo ∧ (∃ x : Rat, lo ≤ x ∧ x ≤ hi ∧ msd a x t = msd a lo t) ∧ (∃ x : Rat, lo ≤ x ∧ x ≤ hi ∧ msd a x t = msd a hi t) := by
  exact ⟨(interval_msd_bounds hlo hs1 hs2).1, (interval_msd_bounds hlo hs1 hs2).2, interval_msd_span a lo hi t, ⟨lo, by grind, hhi, rfl⟩, ⟨hi, hhi, by grind, rfl⟩⟩

/-- Main: interval_common_width. -/
theorem interval_common_width {a sigma t1 t2 lo1 hi1 lo2 hi2 : Rat} (ha1 : lo1 ≤ msd a sigma t1) (ha2 : msd a sigma t1 ≤ hi1) (hb1 : lo2 ≤ msd a sigma t2) (hb2 : msd a sigma t2 ≤ hi2) :
    lo1 - a * t1 ≤ sigma * sigma ∧ sigma * sigma ≤ hi1 - a * t1 ∧ lo2 - a * t2 ≤ sigma * sigma ∧ sigma * sigma ≤ hi2 - a * t2 ∧ ¬ (hi1 - a * t1 < lo2 - a * t2) ∧ ¬ (hi2 - a * t2 < lo1 - a * t1) := by
  exact interval_common_sq ha1 ha2 hb1 hb2
