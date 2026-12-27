/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiffusionWidthInterface.Basic
public import Mathlib.Algebra.Group.Even

import Mathlib.Analysis.Real.Sqrt

/-! # Diffusion width interface: interval feasibility

Observation intervals translate to squared-width bounds. Every translated interval
with positive span above zero contains a rational square. A singleton intersection
is feasible exactly when its offset is a rational square. Endpoint offsets are
attained by nonnegative rational widths under the same rational-square condition.
The proof uses density of rationals between real square roots.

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
this Apache-2.0 source. Observations and widths are rational.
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
theorem interval_readout_bounds {a sigma t lo hi : Rat} (h1 : lo ≤ msd a sigma t) (h2 : msd a sigma
    t ≤ hi) :
    lo - a * t ≤ sigma * sigma ∧
      sigma * sigma ≤ hi - a * t ∧
      (hi - a * t) - (lo - a * t) = hi - lo ∧
      (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ y - a * t = lo - a * t) ∧
      (∃ y : Rat, lo ≤ y ∧ y ≤ hi ∧ y - a * t = hi - a * t) := by
  exact ⟨(interval_sq_bounds h1 h2).1,
    (interval_sq_bounds h1 h2).2,
    interval_sq_span a t lo hi,
    ⟨lo, by grind, by grind, rfl⟩,
    ⟨hi, by grind, by grind, rfl⟩⟩

/-- Main: interval_width_bounds. -/
theorem interval_width_bounds {a lo hi t s : Rat} (hlo : 0 ≤ lo) (hhi : lo ≤ hi) (hs1 : lo ≤ s) (hs2
    : s ≤ hi) :
    msd a lo t ≤ msd a s t ∧
      msd a s t ≤ msd a hi t ∧
      msd a hi t - msd a lo t = hi * hi - lo * lo ∧
      (∃ x : Rat, lo ≤ x ∧ x ≤ hi ∧ msd a x t = msd a lo t) ∧
      (∃ x : Rat, lo ≤ x ∧ x ≤ hi ∧ msd a x t = msd a hi t) := by
  exact ⟨(interval_msd_bounds hlo hs1 hs2).1,
    (interval_msd_bounds hlo hs1 hs2).2,
    interval_msd_span a lo hi t,
    ⟨lo, by grind, hhi, rfl⟩,
    ⟨hi, hhi, by grind, rfl⟩⟩

/-- Main: interval_common_width. -/
theorem interval_common_width {a sigma t1 t2 lo1 hi1 lo2 hi2 : Rat} (ha1 : lo1 ≤ msd a sigma t1)
    (ha2 : msd a sigma t1 ≤ hi1) (hb1 : lo2 ≤ msd a sigma t2) (hb2 : msd a sigma t2 ≤ hi2) :
    lo1 - a * t1 ≤ sigma * sigma ∧
      sigma * sigma ≤ hi1 - a * t1 ∧
      lo2 - a * t2 ≤ sigma * sigma ∧
      sigma * sigma ≤ hi2 - a * t2 ∧
      ¬ (hi1 - a * t1 < lo2 - a * t2) ∧
      ¬ (hi2 - a * t2 < lo1 - a * t1) := by
  exact interval_common_sq ha1 ha2 hb1 hb2

/-- A squared width is realized by exactly one nonnegative rational width when it is a square. -/
theorem square_attainment_iff (offset : Rat) :
    (∃! width : Rat, 0 ≤ width ∧ width * width = offset) ↔ IsSquare offset := by
  constructor
  · rintro ⟨width, ⟨_, hwidth⟩, _⟩
    exact ⟨width, hwidth.symm⟩
  · rintro ⟨root, hroot⟩
    have hwidth : |root| * |root| = offset := by rw [abs_mul_abs_self, ← hroot]
    refine ⟨|root|, ⟨abs_nonneg root, hwidth⟩, ?_⟩
    intro width hw
    apply msd_eq_width (a := 0) (t := 0) hw.1 (abs_nonneg root)
    unfold msd
    rw [hw.2, hwidth]

/-- Fixing coefficient and time leaves a target attainable exactly on the rational-square domain. -/
theorem readout_target_realizable_iff (a t y : Rat) :
    (∃! width : Rat, 0 ≤ width ∧ msd a width t = y) ↔ IsSquare (y - a * t) := by
  have htarget (width : Rat) : msd a width t = y ↔ width * width = y - a * t := by
    unfold msd
    constructor <;> grind
  simpa only [htarget] using square_attainment_iff (y - a * t)

private theorem rational_square_between {lo hi : Rat} (hlo : 0 ≤ lo) (hlt : lo < hi) :
    ∃ width : Rat, 0 ≤ width ∧ lo < width * width ∧ width * width < hi := by
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hlo.trans hlt.le
  have hltR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt
  obtain ⟨width, hloW, hhiW⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt hloR hltR)
  have hwR : (0 : ℝ) ≤ (width : ℝ) := (Real.sqrt_nonneg _).trans hloW.le
  have hLo := (sq_lt_sq₀ (Real.sqrt_nonneg (lo : ℝ)) hwR).2 hloW
  have hHi := (sq_lt_sq₀ hwR (Real.sqrt_nonneg (hi : ℝ))).2 hhiW
  rw [Real.sq_sqrt hloR] at hLo
  rw [Real.sq_sqrt hhiR] at hHi
  refine ⟨width, ?_, ?_, ?_⟩
  · exact_mod_cast hwR
  · rw [← pow_two]
    exact_mod_cast hLo
  · rw [← pow_two]
    exact_mod_cast hHi

private theorem square_interval_feasible_iff {lo hi : Rat} (hlo : 0 ≤ lo) :
    (∃ width : Rat, 0 ≤ width ∧ lo ≤ width * width ∧ width * width ≤ hi) ↔
      lo < hi ∨ (lo = hi ∧ IsSquare hi) := by
  constructor
  · rintro ⟨width, _, hLower, hUpper⟩
    rcases lt_or_eq_of_le (hLower.trans hUpper) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, ⟨width, le_antisymm (h ▸ hLower) hUpper⟩⟩
  · rintro (hlt | ⟨heq, hsq⟩)
    · obtain ⟨width, hw, hLower, hUpper⟩ := rational_square_between hlo hlt
      exact ⟨width, hw, hLower.le, hUpper.le⟩
    · obtain ⟨width, ⟨hw, hwidth⟩, _⟩ := (square_attainment_iff hi).2 hsq
      exact ⟨width, hw, by rw [heq, hwidth], by rw [hwidth]⟩

/-- Two interval observations with a fixed coefficient share a nonnegative rational width
precisely when the translated, nonnegative offset interval has positive span or is a singleton
at a rational square. Every offset in the intersection, including each endpoint, is attained by
a unique nonnegative rational width exactly when that offset is a rational square. -/
theorem joint_interval_feasibility (a t₁ t₂ lo₁ hi₁ lo₂ hi₂ : Rat) :
    let lower := max 0 (max (lo₁ - a * t₁) (lo₂ - a * t₂))
    let upper := min (hi₁ - a * t₁) (hi₂ - a * t₂)
    ((∃ width : Rat, 0 ≤ width ∧
        (lo₁ ≤ msd a width t₁ ∧ msd a width t₁ ≤ hi₁) ∧
        (lo₂ ≤ msd a width t₂ ∧ msd a width t₂ ≤ hi₂)) ↔
      lower < upper ∨ (lower = upper ∧ IsSquare upper)) ∧
    (∀ offset : Rat, lower ≤ offset → offset ≤ upper →
      ((∃! width : Rat, 0 ≤ width ∧ width * width = offset ∧
          (lo₁ ≤ msd a width t₁ ∧ msd a width t₁ ≤ hi₁) ∧
          (lo₂ ≤ msd a width t₂ ∧ msd a width t₂ ≤ hi₂)) ↔ IsSquare offset)) := by
  intro lower upper
  have hb (width : Rat) (hw : 0 ≤ width) :
      (lo₁ ≤ msd a width t₁ ∧ msd a width t₁ ≤ hi₁) ∧
        (lo₂ ≤ msd a width t₂ ∧ msd a width t₂ ≤ hi₂) ↔
      lower ≤ width * width ∧ width * width ≤ upper := by
    dsimp [lower, upper]
    simp only [max_le_iff, le_min_iff, msd]
    have hsq := sq_nonneg width
    constructor <;> intro h <;> refine ⟨?_, ?_⟩ <;> grind
  constructor
  · have hlower : 0 ≤ lower := le_max_left _ _
    rw [← square_interval_feasible_iff hlower]
    constructor
    · rintro ⟨w, hw, hs⟩
      exact ⟨w, hw, (hb w hw).1 hs⟩
    · rintro ⟨w, hw, hs⟩
      exact ⟨w, hw, (hb w hw).2 hs⟩
  · intro offset hlo hhi
    constructor
    · rintro ⟨width, ⟨_, hwidth, _⟩, _⟩
      exact ⟨width, hwidth.symm⟩
    · intro hsq
      obtain ⟨w, hw, huniq⟩ := (square_attainment_iff offset).2 hsq
      have hin := (hb w hw.1).2 ⟨hw.2 ▸ hlo, hw.2 ▸ hhi⟩
      exact ⟨w, ⟨hw.1, hw.2, hin⟩, fun s hs => huniq s ⟨hs.1, hs.2.1⟩⟩

/-- A single interval observation uses the same rational-square feasibility condition. -/
theorem interval_readout_feasible_iff (a t lo hi : Rat) :
    ((∃ width : Rat, 0 ≤ width ∧ lo ≤ msd a width t ∧ msd a width t ≤ hi) ↔
      max 0 (lo - a * t) < hi - a * t ∨
        (max 0 (lo - a * t) = hi - a * t ∧ IsSquare (hi - a * t))) := by
  simpa only [max_self, min_self, and_self] using (joint_interval_feasibility a t t lo hi lo hi).1

end

end DiffusionWidthInterface

end LeanPool
