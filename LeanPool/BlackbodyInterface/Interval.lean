/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BlackbodyInterface.Basic

/-! # Blackbody interface: interval feasibility

Interval-valued readouts force sharp bounds with
endpoints attained. An effective temperature
readout in an interval forces the width into the
reversed recovered-width interval, an interval
width forces flux and peak into sharp bounds, and
two temperatures sharing one width have recovered
width intervals that overlap at that width;
disjoint recovered intervals falsify the common
width with errors included, no refit.

Candidate model only. Claims only what Lean proves.
No added numbers: interval bounds are declared
inputs, not measured values. Greg D. Partin's C19
foundation is credited distinctly in the card and
formalization; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo
DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct
from this Apache-2.0 source.
-/

namespace LeanPool.BlackbodyInterface

public section

theorem recoveredWidth_antitone {T H e1 e2 : Rat}
    (hT : 0 < T) (hH : 0 < H) (he1 : 0 < e1)
    (h : e1 < e2) :
    recoveredWidth T H e2 < recoveredWidth T H e1 := by
  unfold recoveredWidth
  rw [div_lt_div_of_pos (by grind) he1]
  have h1 : H * (T - e2) * e1
      = H * T * e1 - H * e2 * e1 := by grind
  have h2 : H * (T - e1) * e2
      = H * T * e2 - H * e1 * e2 := by grind
  rw [h1, h2]
  have h3 : H * T * e1 < H * T * e2 := by
    have hp : (0:Rat) < H * T := Rat.mul_pos hH hT
    exact Rat.mul_lt_mul_of_pos_left h hp
  grind

theorem recoveredWidth_mono_le {T H e1 e2 : Rat}
    (hT : 0 < T) (hH : 0 < H) (he1 : 0 < e1)
    (h : e1 ≤ e2) :
    recoveredWidth T H e2 ≤ recoveredWidth T H e1 := by
  by_cases he : e1 = e2
  · rw [he]; grind
  · have := recoveredWidth_antitone hT hH he1
      (show e1 < e2 by grind)
    grind

theorem interval_eff_width_bounds {T H sigma lo hi : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hlo : 0 < lo) (h1 : lo ≤ effTemp T H sigma)
    (h2 : effTemp T H sigma ≤ hi) :
    recoveredWidth T H hi ≤ sigma
      ∧ sigma ≤ recoveredWidth T H lo := by
  have heff : 0 < effTemp T H sigma :=
    effTemp_pos hT hH hs
  have hrec := recoveredWidth_eq hT hH hs
  constructor
  · have hle := recoveredWidth_mono_le hT hH heff h2
    rw [hrec] at hle
    exact hle
  · have hle := recoveredWidth_mono_le hT hH hlo h1
    rw [hrec] at hle
    exact hle

theorem interval_eff_span {T H lo hi : Rat}
    (hlo : 0 < lo) (hhi : 0 < hi) :
    recoveredWidth T H lo - recoveredWidth T H hi
      = H * T * (hi - lo) / (lo * hi) := by
  unfold recoveredWidth
  have h1 : lo ≠ 0 := by grind
  have h2 : hi ≠ 0 := by grind
  have h3 : lo * hi ≠ 0 := by grind
  grind

theorem interval_eff_endpoint_lo {T H lo : Rat}
    (hH : 0 < H) (hlo : 0 < lo) (h : lo ≤ T) :
    effTemp T H (recoveredWidth T H lo) = lo :=
  effTemp_recovered hH hlo h

theorem interval_eff_endpoint_hi {T H hi : Rat}
    (hH : 0 < H) (hhi : 0 < hi) (h : hi ≤ T) :
    effTemp T H (recoveredWidth T H hi) = hi :=
  effTemp_recovered hH hhi h

theorem interval_width_flux_bounds
    {a T H sigma slo shi : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (hslo : 0 ≤ slo) (h1 : slo ≤ sigma)
    (h2 : sigma ≤ shi) :
    flux a T H shi ≤ flux a T H sigma
      ∧ flux a T H sigma ≤ flux a T H slo := by
  constructor
  · exact flux_mono_width_le ha hT hH
      (by grind) h2
  · exact flux_mono_width_le ha hT hH hslo h1

theorem interval_width_peak_bounds
    {b T H sigma slo shi : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hslo : 0 ≤ slo) (h1 : slo ≤ sigma)
    (h2 : sigma ≤ shi) :
    peak b T H slo ≤ peak b T H sigma
      ∧ peak b T H sigma ≤ peak b T H shi := by
  constructor
  · exact peak_mono_width_le hb hT hH hslo h1
  · exact peak_mono_width_le hb hT hH
      (by grind) h2

theorem interval_width_flux_span {a T H slo shi : Rat} :
    flux a T H slo - flux a T H shi
      = sharpFlux a T
        * (quartic (soften H slo)
          - quartic (soften H shi)) := by
  rw [flux_eq_sharp_mul, flux_eq_sharp_mul]
  grind

theorem interval_peak_eff_bounds {b T H sigma lo hi : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hlo : 0 < lo)
    (h1 : lo ≤ peak b T H sigma)
    (h2 : peak b T H sigma ≤ hi) :
    b / hi ≤ effTemp T H sigma
      ∧ effTemp T H sigma ≤ b / lo := by
  have hpeak : 0 < peak b T H sigma :=
    peak_pos hb hT hH hs
  have hhi : 0 < hi := by grind
  constructor
  · rw [div_le_iff_of_pos hhi]
    have h3 := peak_mul_effTemp (b := b) hT hH hs
    have h4 := Rat.mul_le_mul_of_nonneg_right h2
      (by have := effTemp_pos hT hH hs; grind :
        (0:Rat) ≤ effTemp T H sigma)
    grind
  · rw [le_div_iff_of_pos hlo]
    have h3 := peak_mul_effTemp (b := b) hT hH hs
    have h4 := Rat.mul_le_mul_of_nonneg_right h1
      (by have := effTemp_pos hT hH hs; grind :
        (0:Rat) ≤ effTemp T H sigma)
    grind

theorem interval_peak_width_bounds
    {b T H sigma lo hi : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hlo : 0 < lo)
    (h1 : lo ≤ peak b T H sigma)
    (h2 : peak b T H sigma ≤ hi) :
    recoveredWidth T H (b / lo) ≤ sigma
      ∧ sigma ≤ recoveredWidth T H (b / hi) := by
  have hbounds := interval_peak_eff_bounds hb hT hH
    hs hlo h1 h2
  have hblo : 0 < b / lo :=
    div_pos_of_pos_of_pos hb hlo
  have hbhi : 0 < b / hi :=
    div_pos_of_pos_of_pos hb (by grind)
  exact interval_eff_width_bounds hT hH hs hbhi
    hbounds.1 hbounds.2

theorem interval_common_overlap
    {t1 t2 H sigma lo1 hi1 lo2 hi2 : Rat}
    (ht1 : 0 < t1) (ht2 : 0 < t2) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (h1 : lo1 ≤ effTemp t1 H sigma)
    (h2 : effTemp t1 H sigma ≤ hi1)
    (h3 : lo2 ≤ effTemp t2 H sigma)
    (h4 : effTemp t2 H sigma ≤ hi2) :
    recoveredWidth t1 H hi1
        ≤ recoveredWidth t2 H lo2
      ∧ recoveredWidth t2 H hi2
        ≤ recoveredWidth t1 H lo1 := by
  have hb1 := interval_eff_width_bounds ht1 hH hs
    hlo1 h1 h2
  have hb2 := interval_eff_width_bounds ht2 hH hs
    hlo2 h3 h4
  constructor <;> grind

theorem interval_disjoint_falsifies
    {t1 t2 H lo1 hi1 lo2 hi2 : Rat}
    (ht1 : 0 < t1) (ht2 : 0 < t2) (hH : 0 < H)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (hdis : recoveredWidth t1 H lo1
      < recoveredWidth t2 H hi2) :
    ¬ ∃ sigma : Rat, 0 ≤ sigma
      ∧ lo1 ≤ effTemp t1 H sigma
      ∧ effTemp t1 H sigma ≤ hi1
      ∧ lo2 ≤ effTemp t2 H sigma
      ∧ effTemp t2 H sigma ≤ hi2 := by
  rintro ⟨sigma, hs, h1, h2, h3, h4⟩
  have hb1 := interval_eff_width_bounds ht1 hH hs
    hlo1 h1 h2
  have hb2 := interval_eff_width_bounds ht2 hH hs
    hlo2 h3 h4
  grind

/-! ## Mains: Interval -/

/-- Main: interval_readout_bounds. -/
theorem interval_readout_bounds
    {T H sigma lo hi : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hlo : 0 < lo) (h1 : lo ≤ effTemp T H sigma)
    (h2 : effTemp T H sigma ≤ hi)
    (hloT : lo ≤ T) (hhiT : hi ≤ T) :
    recoveredWidth T H hi ≤ sigma
      ∧ sigma ≤ recoveredWidth T H lo
      ∧ recoveredWidth T H lo - recoveredWidth T H hi
        = H * T * (hi - lo) / (lo * hi)
      ∧ effTemp T H (recoveredWidth T H lo) = lo
      ∧ effTemp T H (recoveredWidth T H hi) = hi := by
  have hb := interval_eff_width_bounds hT hH hs
    hlo h1 h2
  exact ⟨hb.1, hb.2,
    interval_eff_span hlo (by grind),
    interval_eff_endpoint_lo hH hlo hloT,
    interval_eff_endpoint_hi hH (by grind) hhiT⟩

/-- Main: interval_width_bounds. -/
theorem interval_width_bounds
    {a b T H sigma slo shi : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (hslo : 0 ≤ slo)
    (h1 : slo ≤ sigma) (h2 : sigma ≤ shi) :
    flux a T H shi ≤ flux a T H sigma
      ∧ flux a T H sigma ≤ flux a T H slo
      ∧ peak b T H slo ≤ peak b T H sigma
      ∧ peak b T H sigma ≤ peak b T H shi
      ∧ flux a T H slo - flux a T H shi
        = sharpFlux a T
          * (quartic (soften H slo)
            - quartic (soften H shi)) := by
  have hf := interval_width_flux_bounds ha hT hH
    hslo h1 h2
  have hp := interval_width_peak_bounds hb hT hH
    hslo h1 h2
  exact ⟨hf.1, hf.2, hp.1, hp.2,
    interval_width_flux_span⟩

/-- Main: interval_common_width. -/
theorem interval_common_width
    {t1 t2 H sigma lo1 hi1 lo2 hi2 : Rat}
    (ht1 : 0 < t1) (ht2 : 0 < t2) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (h1 : lo1 ≤ effTemp t1 H sigma)
    (h2 : effTemp t1 H sigma ≤ hi1)
    (h3 : lo2 ≤ effTemp t2 H sigma)
    (h4 : effTemp t2 H sigma ≤ hi2) :
    recoveredWidth t1 H hi1
        ≤ recoveredWidth t2 H lo2
      ∧ recoveredWidth t2 H hi2
        ≤ recoveredWidth t1 H lo1
      ∧ (recoveredWidth t1 H lo1
          < recoveredWidth t2 H hi2 →
        ¬ ∃ s : Rat, 0 ≤ s
          ∧ lo1 ≤ effTemp t1 H s
          ∧ effTemp t1 H s ≤ hi1
          ∧ lo2 ≤ effTemp t2 H s
          ∧ effTemp t2 H s ≤ hi2) := by
  have hov := interval_common_overlap ht1 ht2 hH hs
    hlo1 hlo2 h1 h2 h3 h4
  exact ⟨hov.1, hov.2,
    fun hdis => interval_disjoint_falsifies ht1 ht2
      hH hlo1 hlo2 hdis⟩
