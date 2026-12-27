/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.VortexCoreInterface.Basic
public import Mathlib.Algebra.Group.Even

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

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

private theorem recoveredSq_anti_readout_le {G r a₁ a₂ : Rat} (hG : 0 < G)
    (ha₁ : 0 < a₁) (h : a₁ ≤ a₂) :
    recoveredSq G r a₂ ≤ recoveredSq G r a₁ := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact (recoveredSq_anti_readout hG ha₁ hlt).le
  · rfl

theorem recoveredSq_bounds_of_angular_interval
    {G sigma r lo hi : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : 0 < lo)
    (h1 : lo ≤ angular G sigma r)
    (h2 : angular G sigma r ≤ hi) :
    recoveredSq G r hi ≤ sigma * sigma
      ∧ sigma * sigma ≤ recoveredSq G r lo := by
  rw [← recoveredSq_angular (r := r) hG hs]
  exact ⟨recoveredSq_anti_readout_le hG (angular_pos hG hs) h2,
    recoveredSq_anti_readout_le hG hlo h1⟩

/-- The span between inverse endpoints before imposing rational-square attainment. -/
theorem recoveredSq_span {G r lo hi : Rat} :
    recoveredSq G r lo - recoveredSq G r hi = G / lo - G / hi := by
  simp only [recoveredSq_def]
  ring

private theorem speed_mono_inside_le {G sigma r₁ r₂ : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (h₁ : 0 < r₁) (h : r₁ ≤ r₂) (h₂ : r₂ ≤ sigma) :
    speed G sigma r₁ ≤ speed G sigma r₂ := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact (speed_mono_inside hG hs h₁ hlt h₂).le
  · rfl

private theorem speed_mono_outside_le {G sigma r₁ r₂ : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (h₁ : sigma ≤ r₁) (h : r₁ ≤ r₂) :
    speed G sigma r₂ ≤ speed G sigma r₁ := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact (speed_mono_outside hG hs h₁ hlt).le
  · rfl

theorem speed_mem_inside_interval
    {G sigma lo hi r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : 0 < lo)
    (h1 : lo ≤ r) (h2 : r ≤ hi) (h3 : hi ≤ sigma) :
    speed G sigma lo ≤ speed G sigma r
      ∧ speed G sigma r ≤ speed G sigma hi :=
  ⟨speed_mono_inside_le hG hs hlo h1 (h2.trans h3),
    speed_mono_inside_le hG hs (hlo.trans_le h1) h2 h3⟩

theorem speed_mem_outside_interval
    {G sigma lo hi r : Rat} (hG : 0 < G)
    (hs : 0 < sigma) (hlo : sigma ≤ lo)
    (h1 : lo ≤ r) (h2 : r ≤ hi) :
    speed G sigma hi ≤ speed G sigma r
      ∧ speed G sigma r ≤ speed G sigma lo :=
  ⟨speed_mono_outside_le hG hs (hlo.trans h1) h2,
    speed_mono_outside_le hG hs hlo h1⟩

private theorem angular_anti_width_le {G s₁ s₂ r : Rat} (hG : 0 < G)
    (hs₁ : 0 < s₁) (h : s₁ ≤ s₂) :
    angular G s₂ r ≤ angular G s₁ r := by
  rcases lt_or_eq_of_le h with hlt | rfl
  · exact (angular_anti_width hG hs₁ hlt).le
  · rfl

theorem angular_mem_width_interval
    {G lo hi sigma r : Rat} (hG : 0 < G)
    (hlo : 0 < lo) (h1 : lo ≤ sigma)
    (h2 : sigma ≤ hi) :
    angular G hi r ≤ angular G sigma r
      ∧ angular G sigma r ≤ angular G lo r :=
  ⟨angular_anti_width_le hG (hlo.trans_le h1) h2,
    angular_anti_width_le hG hlo h1⟩

theorem speed_mem_width_interval
    {G lo hi sigma r : Rat} (hG : 0 < G)
    (hlo : 0 < lo) (h1 : lo ≤ sigma)
    (h2 : sigma ≤ hi) (hr : 0 < r) :
    speed G hi r ≤ speed G sigma r
      ∧ speed G sigma r ≤ speed G lo r := by
  simp only [speed_eq_radius_mul_angular]
  rcases angular_mem_width_interval (r := r) hG hlo h1 h2 with ⟨lower, upper⟩
  exact ⟨mul_le_mul_of_nonneg_left lower hr.le, mul_le_mul_of_nonneg_left upper hr.le⟩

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
  exact ⟨hb.1, hb.2, recoveredSq_span, recoveredSq_angular hG hs⟩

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

/-- At a positive width, two angular bands constrain the unknown coefficient to the
intersection of the two scaled bands. Every coefficient in that interval is positive. -/
theorem angular_coefficient_interval {width G r₁ r₂ lo₁ hi₁ lo₂ hi₂ : Rat}
    (hw : 0 < width) (hlo₁ : 0 < lo₁) :
    (0 < G ∧ (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
        (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂)) ↔
      max (lo₁ * denom width r₁) (lo₂ * denom width r₂) ≤ G ∧
        G ≤ min (hi₁ * denom width r₁) (hi₂ * denom width r₂) := by
  simp only [angular_def, le_div_iff₀ (denom_pos hw), div_le_iff₀ (denom_pos hw),
    max_le_iff, le_min_iff]
  have hpositive := mul_pos hlo₁ (denom_pos (r := r₁) hw)
  grind

/-- Eliminate an unknown positive circulation coefficient from two ordered angular
observation bands. A band that cannot fall strictly with radius is impossible.
If the bands overlap in the other direction, no upper width bound is needed.
For separated bands, the inferred squared-width interval must contain a positive
rational square. The first clause gives the exact width bounds for any candidate. -/
theorem joint_angular_bands_unknown_coefficient (r₁ r₂ lo₁ hi₁ lo₂ hi₂ : Rat)
    (hr₁ : 0 ≤ r₁) (hr : r₁ < r₂) (hlo₁ : 0 < lo₁) (hlo₂ : 0 < lo₂)
    (hband₁ : lo₁ ≤ hi₁) (hband₂ : lo₂ ≤ hi₂) :
    let lower := max 0 ((lo₂ * (r₂ * r₂) - hi₁ * (r₁ * r₁)) / (hi₁ - lo₂))
    let upper := (hi₂ * (r₂ * r₂) - lo₁ * (r₁ * r₁)) / (lo₁ - hi₂)
    (∀ width : Rat, 0 < width →
      ((∃ G : Rat, 0 < G ∧ (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
          (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂)) ↔
        lo₂ < hi₁ ∧ lower ≤ width * width ∧
          (lo₁ ≤ hi₂ ∨ (hi₂ < lo₁ ∧ width * width ≤ upper)))) ∧
    ((∃ width G : Rat, 0 < width ∧ 0 < G ∧
        (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
        (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂)) ↔
      lo₂ < hi₁ ∧ (lo₁ ≤ hi₂ ∨
        (hi₂ < lo₁ ∧ (lower < upper ∨ (lower = upper ∧ 0 < upper ∧ IsSquare upper))))) := by
  intro lower upper
  have hsq : r₁ * r₁ < r₂ * r₂ := mul_self_lt_mul_self hr₁ hr
  have hWidth (width : Rat) (hw : 0 < width) :
      (∃ G : Rat, 0 < G ∧ (lo₁ ≤ angular G width r₁ ∧ angular G width r₁ ≤ hi₁) ∧
          (lo₂ ≤ angular G width r₂ ∧ angular G width r₂ ≤ hi₂)) ↔
        lo₂ < hi₁ ∧ lower ≤ width * width ∧
          (lo₁ ≤ hi₂ ∨ (hi₂ < lo₁ ∧ width * width ≤ upper)) := by
    have hp₁ : 0 < denom width r₁ := denom_pos hw
    have hp₂ : 0 < denom width r₂ := denom_pos hw
    have hden : denom width r₁ < denom width r₂ := by
      simpa only [denom_def, add_lt_add_iff_right] using hsq
    have h21 : lo₂ * denom width r₂ ≤ hi₁ * denom width r₁ ↔
        lo₂ < hi₁ ∧ lower ≤ width * width := by
      constructor
      · intro h
        have hlt := (mul_lt_mul_of_pos_left hden hlo₂).trans_le h
        have hsep : lo₂ < hi₁ := lt_of_mul_lt_mul_right hlt hp₁.le
        refine ⟨hsep, max_le (sq_nonneg width) ((div_le_iff₀ (sub_pos.mpr hsep)).2 ?_)⟩
        simp only [denom_def] at h
        nlinarith only [h]
      · rintro ⟨hsep, h⟩
        have hlimit := (div_le_iff₀ (sub_pos.mpr hsep)).1 ((le_max_right _ _).trans h)
        simp only [denom_def]
        nlinarith only [hlimit]
    have h12 : lo₁ * denom width r₁ ≤ hi₂ * denom width r₂ ↔
        lo₁ ≤ hi₂ ∨ (hi₂ < lo₁ ∧ width * width ≤ upper) := by
      rcases le_or_gt lo₁ hi₂ with hOverlap | hsep
      · have hpositive : 0 ≤ hi₂ := (hlo₂.trans_le hband₂).le
        have h := (mul_le_mul_of_nonneg_right hOverlap hp₁.le).trans
          (mul_le_mul_of_nonneg_left hden.le hpositive)
        simp [h, hOverlap]
      · have hNot := not_le.mpr hsep
        simp only [hNot, hsep, true_and, false_or, upper, le_div_iff₀ (sub_pos.mpr hsep), denom_def]
        constructor <;> intro h <;> nlinarith only [h]
    have hself₁ := mul_le_mul_of_nonneg_right hband₁ hp₁.le
    have hself₂ := mul_le_mul_of_nonneg_right hband₂ hp₂.le
    simp only [angular_coefficient_interval hw hlo₁]
    constructor
    · rintro ⟨G, hLow, hHigh⟩
      rcases le_min_iff.mp hHigh with ⟨hHigh₁, hHigh₂⟩
      obtain ⟨hsep, hLowWidth⟩ := h21.mp ((le_max_right _ _).trans (hLow.trans hHigh₁))
      exact ⟨hsep, hLowWidth, h12.mp ((le_max_left _ _).trans (hLow.trans hHigh₂))⟩
    · rintro ⟨hsep, hLowWidth, hUpWidth⟩
      refine ⟨max _ _, le_rfl, le_min ?_ ?_⟩
      · exact max_le hself₁ (h21.mpr ⟨hsep, hLowWidth⟩)
      · exact max_le (h12.mpr hUpWidth) hself₂
  refine ⟨hWidth, ?_⟩
  have hLowerZero : 0 ≤ lower := le_max_left _ _
  constructor
  · rintro ⟨width, G, hw, hG⟩
    obtain ⟨hsep, hl, hUpper⟩ := (hWidth width hw).mp ⟨G, hG⟩
    refine ⟨hsep, hUpper.imp_right ?_⟩
    rintro ⟨hOrder, hu⟩
    exact ⟨hOrder, (positive_square_interval_iff hLowerZero).1 ⟨width, hw, hl, hu⟩⟩
  · rintro ⟨hsep, hOverlap | ⟨hOrder, hSquare⟩⟩
    · obtain ⟨width, hw, hl, _⟩ := positive_rational_square_between hLowerZero
        (show lower < lower + 1 by linarith)
      obtain ⟨G, hG⟩ := (hWidth width hw).mpr ⟨hsep, hl.le, Or.inl hOverlap⟩
      exact ⟨width, G, hw, hG⟩
    · obtain ⟨width, hw, hl, hu⟩ := (positive_square_interval_iff hLowerZero).2 hSquare
      obtain ⟨G, hG⟩ := (hWidth width hw).mpr ⟨hsep, hl, Or.inr ⟨hOrder, hu⟩⟩
      exact ⟨width, G, hw, hG⟩

end

end VortexCoreInterface

end LeanPool
