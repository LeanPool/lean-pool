/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Basic
public import Mathlib.Algebra.Group.Even

import Mathlib.Analysis.Real.Sqrt

/-! # Vortex core interface: interval readouts

The positive angular observation band translates to a squared-width interval.
A translated endpoint corresponds to a positive rational width precisely when
its offset is a positive rational square.
Speed on an inside-core radius interval is trapped
between endpoint speeds, and on an outside-core
interval between the reversed endpoint speeds,
because the profile turns over at the width.
Two radii sharing one width have overlapping
recovered intervals; disjoint recovered intervals
falsify a common width with errors included.
Candidate only, no added numbers, declared inputs
only. Greg D. Partin C19 credited distinctly in
the card and formalization, not a coauthor, no
C19 result used.
-/

namespace LeanPool.VortexCoreInterface

public section

theorem recoveredSq_anti_readout
    {G r a1 a2 : Rat} (hG : 0 < G)
    (ha1 : 0 < a1) (h : a1 < a2) :
    recoveredSq G r a2 < recoveredSq G r a1 := by
  change G / a2 - r * r < G / a1 - r * r
  have hdiv : G / a2 < G / a1 := by
    rw [div_lt_div_of_pos (by grind) ha1]
    have hpos : 0 < G * (a2 - a1) :=
      Rat.mul_pos hG (by grind)
    grind
  grind

theorem recoveredSq_bounds_of_angular_interval
    {G sigma r lo hi : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : 0 < lo)
    (h1 : lo ≤ angular G sigma r)
    (h2 : angular G sigma r ≤ hi) :
    recoveredSq G r hi ≤ sigma * sigma
      ∧ sigma * sigma ≤ recoveredSq G r lo := by
  have hrec := recoveredSq_angular (G := G) (r := r) hG hs
  constructor
  · by_cases he : angular G sigma r = hi
    · rw [← hrec, ← he]
    · have hlt : angular G sigma r < hi := by grind
      have hanti : recoveredSq G r hi
          < recoveredSq G r (angular G sigma r) :=
        recoveredSq_anti_readout hG
          (angular_pos hG hs) hlt
      grind
  · by_cases he : lo = angular G sigma r
    · rw [← hrec, ← he]
    · have hlt : lo < angular G sigma r := by grind
      have hanti : recoveredSq G r (angular G sigma r)
          < recoveredSq G r lo :=
        recoveredSq_anti_readout hG hlo hlt
      grind

/-- Algebraic endpoints of the inverse range. Physical attainment uses a positive square. -/
theorem recoveredSq_endpoint_attained
    {G r lo hi : Rat} :
    recoveredSq G r hi ≤ recoveredSq G r hi
      ∧ recoveredSq G r lo ≤ recoveredSq G r lo
      ∧ recoveredSq G r lo - recoveredSq G r hi
        = G / lo - G / hi := by
  refine ⟨by grind, by grind, ?_⟩
  change (G / lo - r * r) - (G / hi - r * r)
      = G / lo - G / hi
  grind

theorem speed_mem_inside_interval
    {G sigma lo hi r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : 0 < lo)
    (h1 : lo ≤ r) (h2 : r ≤ hi) (h3 : hi ≤ sigma) :
    speed G sigma lo ≤ speed G sigma r
      ∧ speed G sigma r ≤ speed G sigma hi := by
  constructor
  · by_cases he : lo = r
    · rw [he]
    · have hlt : lo < r := by grind
      have hmono := speed_mono_inside hG hs hlo hlt
        (by grind : r ≤ sigma)
      grind
  · by_cases he : r = hi
    · rw [he]
    · have hlt : r < hi := by grind
      have hmono := speed_mono_inside hG hs
        (by grind : (0 : Rat) < r) hlt h3
      grind

theorem speed_mem_outside_interval
    {G sigma lo hi r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : sigma ≤ lo)
    (h1 : lo ≤ r) (h2 : r ≤ hi) :
    speed G sigma hi ≤ speed G sigma r
      ∧ speed G sigma r ≤ speed G sigma lo := by
  constructor
  · by_cases he : r = hi
    · rw [he]
    · have hlt : r < hi := by grind
      have hmono := speed_mono_outside hG hs
        (by grind : sigma ≤ r) hlt
      grind
  · by_cases he : lo = r
    · rw [he]
    · have hlt : lo < r := by grind
      have hmono := speed_mono_outside hG hs hlo hlt
      grind

theorem speed_mem_width_interval
    {G lo hi sigma r : Rat} (hG : 0 < G)
    (hlo : 0 < lo) (h1 : lo ≤ sigma)
    (h2 : sigma ≤ hi) (hr : 0 < r) :
    speed G hi r ≤ speed G sigma r
      ∧ speed G sigma r ≤ speed G lo r := by
  constructor
  · by_cases he : sigma = hi
    · rw [he]
    · have hlt : sigma < hi := by grind
      have hanti := speed_anti_width hG
        (by grind : (0 : Rat) < sigma) hlt hr
      grind
  · by_cases he : lo = sigma
    · rw [he]
    · have hlt : lo < sigma := by grind
      have hanti := speed_anti_width hG hlo hlt hr
      grind

theorem angular_mem_width_interval
    {G lo hi sigma r : Rat} (hG : 0 < G)
    (hlo : 0 < lo) (h1 : lo ≤ sigma)
    (h2 : sigma ≤ hi) :
    angular G hi r ≤ angular G sigma r
      ∧ angular G sigma r ≤ angular G lo r := by
  constructor
  · by_cases he : sigma = hi
    · rw [he]
    · have hlt : sigma < hi := by grind
      have hanti : angular G hi r < angular G sigma r :=
        angular_anti_width hG
          (by grind : (0 : Rat) < sigma) hlt
      grind
  · by_cases he : lo = sigma
    · rw [he]
    · have hlt : lo < sigma := by grind
      have hanti : angular G sigma r < angular G lo r :=
        angular_anti_width hG hlo hlt
      grind

theorem common_width_overlap
    {G sigma r1 r2 lo1 hi1 lo2 hi2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (ha1 : lo1 ≤ angular G sigma r1)
    (hb1 : angular G sigma r1 ≤ hi1)
    (ha2 : lo2 ≤ angular G sigma r2)
    (hb2 : angular G sigma r2 ≤ hi2) :
    recoveredSq G r1 hi1 ≤ recoveredSq G r2 lo2
      ∧ recoveredSq G r2 hi2
        ≤ recoveredSq G r1 lo1 := by
  have hb1' := recoveredSq_bounds_of_angular_interval
    hG hs hlo1 ha1 hb1
  have hb2' := recoveredSq_bounds_of_angular_interval
    hG hs hlo2 ha2 hb2
  constructor <;> grind

theorem disjoint_recovered_falsifies
    {G sigma r1 r2 lo1 hi1 lo2 hi2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (hdis : recoveredSq G r2 lo2
      < recoveredSq G r1 hi1) :
    ¬ (lo1 ≤ angular G sigma r1
      ∧ angular G sigma r1 ≤ hi1
      ∧ lo2 ≤ angular G sigma r2
      ∧ angular G sigma r2 ≤ hi2) := by
  intro h
  have hover := common_width_overlap hG hs hlo1 hlo2
    h.1 h.2.1 h.2.2.1 h.2.2.2
  grind

/-! ## Main declarations: interval -/

theorem interval_readout_bounds
    {G sigma r lo hi : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : 0 < lo)
    (h1 : lo ≤ angular G sigma r)
    (h2 : angular G sigma r ≤ hi) :
    recoveredSq G r hi ≤ sigma * sigma
      ∧ sigma * sigma ≤ recoveredSq G r lo
      ∧ recoveredSq G r lo - recoveredSq G r hi
        = G / lo - G / hi
      ∧ recoveredSq G r (angular G sigma r)
        = sigma * sigma := by
  have hb := recoveredSq_bounds_of_angular_interval
    hG hs hlo h1 h2
  refine ⟨hb.1, hb.2, ?_, recoveredSq_angular hG hs⟩
  change (G / lo - r * r) - (G / hi - r * r)
      = G / lo - G / hi
  grind

theorem interval_width_bounds
    {G sigma lo hi r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : 0 < lo)
    (hr : 0 < r) (h1 : lo ≤ r) (h2 : r ≤ hi) :
    (hi ≤ sigma
      → speed G sigma lo ≤ speed G sigma r
        ∧ speed G sigma r ≤ speed G sigma hi)
      ∧ (sigma ≤ lo
        → speed G sigma hi ≤ speed G sigma r
          ∧ speed G sigma r ≤ speed G sigma lo)
      ∧ (lo ≤ sigma → sigma ≤ hi
        → speed G hi r ≤ speed G sigma r
          ∧ speed G sigma r ≤ speed G lo r) := by
  refine ⟨fun h => speed_mem_inside_interval
      hG hs hlo h1 h2 h,
    fun h => speed_mem_outside_interval hG hs h h1 h2,
    fun ha hb => speed_mem_width_interval
      hG hlo ha hb hr⟩

theorem interval_common_width
    {G sigma r1 r2 lo1 hi1 lo2 hi2 : Rat}
    (hG : 0 < G) (hs : 0 < sigma)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2) :
    (lo1 ≤ angular G sigma r1
      → angular G sigma r1 ≤ hi1
      → lo2 ≤ angular G sigma r2
      → angular G sigma r2 ≤ hi2
      → recoveredSq G r1 hi1 ≤ recoveredSq G r2 lo2
        ∧ recoveredSq G r2 hi2
          ≤ recoveredSq G r1 lo1)
      ∧ (recoveredSq G r2 lo2
          < recoveredSq G r1 hi1
        → ¬ (lo1 ≤ angular G sigma r1
          ∧ angular G sigma r1 ≤ hi1
          ∧ lo2 ≤ angular G sigma r2
          ∧ angular G sigma r2 ≤ hi2)) := by
  refine ⟨fun a b c d => common_width_overlap
      hG hs hlo1 hlo2 a b c d,
    fun hdis => disjoint_recovered_falsifies
      hG hs hlo1 hlo2 hdis⟩

private theorem angular_interval_iff_recovered
    {G sigma r lo hi : Rat} (hG : 0 < G) (hσ : 0 < sigma)
    (hlo : 0 < lo) (hhi : 0 < hi) :
    lo ≤ angular G sigma r ∧ angular G sigma r ≤ hi ↔
      recoveredSq G r hi ≤ sigma * sigma ∧ sigma * sigma ≤ recoveredSq G r lo := by
  constructor
  · exact fun h => recoveredSq_bounds_of_angular_interval hG hσ hlo h.1 h.2
  · rintro ⟨hLower, hUpper⟩
    have hReadout := recoveredSq_angular (r := r) hG hσ
    constructor
    · by_contra! h
      have hFlip := recoveredSq_anti_readout (r := r) hG (angular_pos hG hσ) h
      rw [hReadout] at hFlip
      exact (not_lt_of_ge hUpper) hFlip
    · by_contra! h
      have hFlip := recoveredSq_anti_readout (r := r) hG hhi h
      rw [hReadout] at hFlip
      exact (not_lt_of_ge hLower) hFlip

private theorem positive_width_iff (offset : Rat) :
    (∃! width : Rat, 0 < width ∧ width * width = offset) ↔ 0 < offset ∧ IsSquare offset := by
  constructor
  · rintro ⟨width, ⟨hp, hsq⟩, _⟩
    exact ⟨hsq ▸ sq_pos_of_pos hp, ⟨width, hsq.symm⟩⟩
  · rintro ⟨hp, root, hroot⟩
    have hsq : |root| * |root| = offset := by rw [abs_mul_abs_self, ← hroot]
    have hpos : 0 < |root| := by
      have hnn := abs_nonneg root
      grind
    refine ⟨|root|, ⟨hpos, hsq⟩, ?_⟩
    intro w hw
    exact (mul_self_inj_of_nonneg hw.1.le hpos.le).1 (hw.2.trans hsq.symm)

/-- Exact angular observations have a unique positive width precisely at positive rational squares.
This applies to both endpoints of a positive angular observation band. -/
theorem angular_readout_attainment_iff (G r value : Rat) (hG : 0 < G) (hv : 0 < value) :
    (∃! width : Rat, 0 < width ∧ angular G width r = value) ↔
      0 < recoveredSq G r value ∧ IsSquare (recoveredSq G r value) := by
  have hp (width : Rat) :
      (0 < width ∧ angular G width r = value) ↔
        0 < width ∧ width * width = recoveredSq G r value := by
    constructor
    · rintro ⟨hPositive, hReadout⟩
      have hSquare := recoveredSq_angular (r := r) hG hPositive
      exact ⟨hPositive, hReadout ▸ hSquare.symm⟩
    · rintro ⟨hPositive, hSquare⟩
      have hden := denom_ne_zero (r := r) hPositive
      refine ⟨hPositive, ?_⟩
      simp only [angular, denom, recoveredSq] at *
      grind
  simpa only [hp] using positive_width_iff (recoveredSq G r value)

private theorem positive_rational_square_between {lo hi : Rat} (hlo : 0 ≤ lo) (hlt : lo < hi) :
    ∃ width : Rat, 0 < width ∧ lo < width * width ∧ width * width < hi := by
  have hloR : (0 : ℝ) ≤ (lo : ℝ) := by exact_mod_cast hlo
  have hhiR : (0 : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hlo.trans hlt.le
  have hltR : (lo : ℝ) < (hi : ℝ) := by exact_mod_cast hlt
  obtain ⟨width, hloW, hhiW⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt hloR hltR)
  have hwR : (0 : ℝ) < (width : ℝ) := (Real.sqrt_nonneg _).trans_lt hloW
  have hLo := (sq_lt_sq₀ (Real.sqrt_nonneg (lo : ℝ)) hwR.le).2 hloW
  have hHi := (sq_lt_sq₀ hwR.le (Real.sqrt_nonneg (hi : ℝ))).2 hhiW
  rw [Real.sq_sqrt hloR] at hLo
  rw [Real.sq_sqrt hhiR] at hHi
  refine ⟨width, ?_, ?_, ?_⟩
  · exact_mod_cast hwR
  · rw [← pow_two]
    exact_mod_cast hLo
  · rw [← pow_two]
    exact_mod_cast hHi

private theorem positive_square_interval_iff {lo hi : Rat} (hlo : 0 ≤ lo) :
    (∃ width : Rat, 0 < width ∧ lo ≤ width * width ∧ width * width ≤ hi) ↔
      lo < hi ∨ (lo = hi ∧ 0 < hi ∧ IsSquare hi) := by
  constructor
  · rintro ⟨width, hp, hL, hU⟩
    rcases lt_or_eq_of_le (hL.trans hU) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, (sq_pos_of_pos hp).trans_le hU, ⟨width, le_antisymm (h ▸ hL) hU⟩⟩
  · rintro (hlt | ⟨heq, hp, hsq⟩)
    · obtain ⟨width, hw, hL, hU⟩ := positive_rational_square_between hlo hlt
      exact ⟨width, hw, hL.le, hU.le⟩
    · obtain ⟨width, ⟨hw, hwidth⟩, _⟩ := (positive_width_iff hi).2 ⟨hp, hsq⟩
      exact ⟨width, hw, by rw [heq, hwidth], by rw [hwidth]⟩

/-- Two positive angular observation bands share a positive rational width if the clipped
inverse intersection has positive span, or is a singleton at a positive rational square.
Any offset in the intersection, including an endpoint, is realized iff it is a positive square. -/
theorem joint_angular_bands_feasible (G r₁ r₂ lo₁ hi₁ lo₂ hi₂ : Rat)
    (hG : 0 < G) (hlo₁ : 0 < lo₁) (hhi₁ : 0 < hi₁) (hlo₂ : 0 < lo₂) (hhi₂ : 0 < hi₂) :
    let lower := max 0 (max (recoveredSq G r₁ hi₁) (recoveredSq G r₂ hi₂))
    let upper := min (recoveredSq G r₁ lo₁) (recoveredSq G r₂ lo₂)
    ((∃ width : Rat, 0 < width ∧
        (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
        (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂)) ↔
      lower < upper ∨ (lower = upper ∧ 0 < upper ∧ IsSquare upper)) ∧
    (∀ offset : Rat, lower ≤ offset → offset ≤ upper →
      ((∃! width : Rat, 0 < width ∧ width * width = offset ∧
          (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
          (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂)) ↔
        0 < offset ∧ IsSquare offset)) := by
  intro lower upper
  have hb (width : Rat) (hw : 0 < width) :
      (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
        (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂) ↔
      lower ≤ width * width ∧ width * width ≤ upper := by
    dsimp [lower, upper]
    simp only [angular_interval_iff_recovered hG hw hlo₁ hhi₁,
      angular_interval_iff_recovered hG hw hlo₂ hhi₂, max_le_iff, le_min_iff]
    have hsq := sq_nonneg width
    tauto
  constructor
  · rw [← positive_square_interval_iff (le_max_left _ _ : 0 ≤ lower)]
    constructor
    · rintro ⟨w, hw, h⟩
      exact ⟨w, hw, (hb w hw).1 h⟩
    · rintro ⟨w, hw, h⟩
      exact ⟨w, hw, (hb w hw).2 h⟩
  · intro offset hlo hhi
    constructor
    · rintro ⟨width, ⟨hp, hwidth, _⟩, _⟩
      exact ⟨hwidth ▸ sq_pos_of_pos hp, ⟨width, hwidth.symm⟩⟩
    · intro hsq
      obtain ⟨w, hw, huniq⟩ := (positive_width_iff offset).2 hsq
      have hin := (hb w hw.1).2 ⟨hw.2 ▸ hlo, hw.2 ▸ hhi⟩
      exact ⟨w, ⟨hw.1, hw.2, hin⟩, fun s hs => huniq s ⟨hs.1, hs.2.1⟩⟩

end

end VortexCoreInterface

end LeanPool
