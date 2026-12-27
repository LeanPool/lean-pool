/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BlackbodyInterface.Basic

/-! # Blackbody interface: attainment

Width attains every effective temperature and flux
tolerance and drives peak past every target, exact
arrival at zero effective temperature or sharp
readouts at positive width is obstructed, and
the driven width is unique among nonnegative widths at a calibrated
sharp temperature and scale. The temperature and coefficient formulas
give witnesses for attaining the prescribed readout.

Candidate model only. Claims only what Lean proves.
No added numbers: tolerances and targets are
declared inputs. Greg D. Partin's C19 foundation
is credited distinctly in the card and
formalization; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo
DOI 10.5281/zenodo.24525538, CC BY 4.0, distinct
from this Apache-2.0 source.
-/

namespace LeanPool.BlackbodyInterface

public section

theorem effTemp_tolerance {T H eps : Rat}
    (hT : 0 < T) (hH : 0 < H) (heps : 0 < eps) :
    ∃ sigma : Rat, 0 ≤ sigma
      ∧ effTemp T H sigma < eps := by
  by_cases hle : T < eps
  · exact ⟨0, by grind, by
      rw [effTemp_zero_width hH]; exact hle⟩
  · refine ⟨recoveredWidth T H (eps / 2),
      recoveredWidth_nonneg hH (by grind) (by grind), ?_⟩
    rw [effTemp_recovered hH (by grind) (by grind)]
    grind

theorem flux_tolerance {a T H eps : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (heps : 0 < eps) :
    ∃ sigma : Rat, 0 ≤ sigma
      ∧ flux a T H sigma < eps := by
  obtain ⟨sigma, hs, heff⟩ := effTemp_tolerance hT hH
    (eps := eps / (2 * (a + eps)))
    (div_pos_of_pos_of_pos heps (by grind))
  refine ⟨sigma, hs, ?_⟩
  have heffpos : 0 < effTemp T H sigma :=
    effTemp_pos hT hH hs
  have hbound : eps / (2 * (a + eps)) < 1 := by
    rw [div_lt_iff_of_pos (by grind)]
    grind
  have heff1 : effTemp T H sigma < 1 := by grind
  have hq : quartic (effTemp T H sigma)
      < effTemp T H sigma :=
    quartic_lt_self heffpos heff1
  unfold flux
  have h1 : a * quartic (effTemp T H sigma)
      < a * (eps / (2 * (a + eps))) := by
    have h2 : quartic (effTemp T H sigma)
        < eps / (2 * (a + eps)) := by grind
    exact Rat.mul_lt_mul_of_pos_left h2 ha
  have h2 : a * (eps / (2 * (a + eps))) < eps := by
    have heq : a * (eps / (2 * (a + eps)))
        = a * eps / (2 * (a + eps)) := by
      have hne : (2:Rat) * (a + eps) ≠ 0 := by grind
      grind
    rw [heq, div_lt_iff_of_pos
      (by grind : (0:Rat) < 2 * (a + eps))]
    have hsq : (0:Rat) < eps * eps :=
      Rat.mul_pos heps heps
    have hae : (0:Rat) < a * eps := Rat.mul_pos ha heps
    have hexp : eps * (2 * (a + eps))
        = 2 * (a * eps) + 2 * (eps * eps) := by grind
    grind
  grind

theorem peak_exceeds {b T H Y : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H) :
    ∃ sigma : Rat, 0 ≤ sigma
      ∧ Y < peak b T H sigma := by
  by_cases hY : 0 < Y
  · obtain ⟨sigma, hs, heff⟩ := effTemp_tolerance hT hH
      (eps := b / Y) (div_pos_of_pos_of_pos hb hY)
    exact ⟨sigma, hs,
      (peak_gt_iff hb hT hH hs hY).mpr heff⟩
  · exact ⟨0, by grind, by
      have h1 := peak_pos hb hT hH (by grind :
        (0:Rat) ≤ 0)
      grind⟩

theorem effTemp_ne_zero {T H sigma : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    effTemp T H sigma ≠ 0 := by
  have := effTemp_pos hT hH hs
  grind

theorem flux_ne_zero {a T H sigma : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) :
    flux a T H sigma ≠ 0 := by
  have := flux_pos ha hT hH hs
  grind

theorem flux_ne_sharp {a T H sigma : Rat}
    (ha : 0 < a) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 < sigma) :
    flux a T H sigma ≠ sharpFlux a T := by
  have := flux_lt_sharp ha hT hH hs
  grind

theorem peak_ne_sharp {b T H sigma : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 < sigma) :
    peak b T H sigma ≠ sharpPeak b T := by
  have := peak_gt_sharp hb hT hH hs
  grind

theorem driven_width_unique {T H e s1 s2 : Rat}
    (hT : 0 < T) (hH : 0 < H)
    (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (h1 : effTemp T H s1 = e)
    (h2 : effTemp T H s2 = e) :
    s1 = s2 := by
  by_cases hlt : s1 < s2
  · have := effTemp_antitone hT hH hs1 hlt
    grind
  · by_cases hgt : s2 < s1
    · have := effTemp_antitone hT hH hs2 hgt
      grind
    · grind

theorem driven_width_attained {T H e : Rat}
    (hH : 0 < H) (he : 0 < e) (h : e ≤ T) :
    0 ≤ recoveredWidth T H e
      ∧ effTemp T H (recoveredWidth T H e) = e :=
  ⟨recoveredWidth_nonneg hH he h,
    effTemp_recovered hH he h⟩

theorem driven_peak_width_attained {b T H lam : Rat}
    (hb : 0 < b) (_hT : 0 < T) (hH : 0 < H)
    (hlam : 0 < lam) (h : b / lam ≤ T) :
    0 ≤ recoveredWidthFromPeak T H b lam
      ∧ peak b T H (recoveredWidthFromPeak T H b lam)
        = lam := by
  unfold recoveredWidthFromPeak recoveredTemp
  have h1 := driven_width_attained hH
    (div_pos_of_pos_of_pos hb hlam) h
  refine ⟨h1.1, ?_⟩
  unfold peak
  rw [h1.2]
  have h2 : b ≠ 0 := by grind
  have h3 : lam ≠ 0 := by grind
  grind

theorem driven_temp_peak {b H sigma lam : Rat}
    (hb : 0 < b) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hlam : 0 < lam) :
    peak b (b / (lam * soften H sigma)) H sigma
      = lam := by
  unfold peak effTemp
  have h1 : soften H sigma ≠ 0 := by
    have := soften_pos hH hs
    grind
  have h2 : lam ≠ 0 := by grind
  have h3 : b ≠ 0 := by grind
  grind

theorem driven_temp_unique {b t1 t2 H sigma lam : Rat}
    (hb : 0 < b) (ht1 : 0 < t1) (ht2 : 0 < t2)
    (hH : 0 < H) (hs : 0 ≤ sigma)
    (h1 : peak b t1 H sigma = lam)
    (h2 : peak b t2 H sigma = lam) :
    t1 = t2 := by
  by_cases hlt : t1 < t2
  · have := peak_antitone_temp hb ht1 hlt hH hs
    grind
  · by_cases hgt : t2 < t1
    · have := peak_antitone_temp hb ht2 hgt hH hs
      grind
    · grind

theorem driven_flux_coeff {T H sigma Y : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    flux (Y / quartic (effTemp T H sigma)) T H sigma
      = Y := by
  unfold flux
  have hq : quartic (effTemp T H sigma) ≠ 0 := by
    have := quartic_pos (effTemp_pos hT hH hs)
    grind
  grind

theorem driven_peak_coeff {T H sigma lam : Rat}
    (hT : 0 < T) (hH : 0 < H) (hs : 0 ≤ sigma) :
    peak (lam * effTemp T H sigma) T H sigma = lam := by
  unfold peak
  have hne : effTemp T H sigma ≠ 0 := by
    have := effTemp_pos hT hH hs
    grind
  grind

/-! ## Mains: Attainment -/

/-- Main: tolerance_attainment. -/
theorem tolerance_attainment {a b T H eps Y : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (heps : 0 < eps) :
    (∃ sigma : Rat, 0 ≤ sigma
      ∧ effTemp T H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
        ∧ flux a T H sigma < eps)
      ∧ (∃ sigma : Rat, 0 ≤ sigma
        ∧ Y < peak b T H sigma) := by
  exact ⟨effTemp_tolerance hT hH heps,
    flux_tolerance ha hT hH heps,
    peak_exceeds hb hT hH⟩

/-- Main: finite_arrival_obstruction. -/
theorem finite_arrival_obstruction
    {a b T H sigma : Rat}
    (ha : 0 < a) (hb : 0 < b) (hT : 0 < T)
    (hH : 0 < H) (hs : 0 < sigma) :
    effTemp T H sigma ≠ 0
      ∧ flux a T H sigma ≠ 0
      ∧ flux a T H sigma ≠ sharpFlux a T
      ∧ peak b T H sigma ≠ sharpPeak b T
      ∧ 0 < effTemp T H sigma := by
  exact ⟨effTemp_ne_zero hT hH (by grind),
    flux_ne_zero ha hT hH (by grind),
    flux_ne_sharp ha hT hH hs,
    peak_ne_sharp hb hT hH hs,
    effTemp_pos hT hH (by grind)⟩

/-- Main: driven_attainment. -/
theorem driven_attainment {b T H sigma e lam Y : Rat}
    (hb : 0 < b) (hT : 0 < T) (hH : 0 < H)
    (hs : 0 ≤ sigma) (he : 0 < e) (hle : e ≤ T)
    (hlam : 0 < lam) :
    (0 ≤ recoveredWidth T H e
      ∧ effTemp T H (recoveredWidth T H e) = e)
      ∧ (∀ s1 s2 : Rat, 0 ≤ s1 → 0 ≤ s2 →
          effTemp T H s1 = e → effTemp T H s2 = e →
          s1 = s2)
      ∧ peak b (b / (lam * soften H sigma)) H sigma
        = lam
      ∧ flux (Y / quartic (effTemp T H sigma)) T H sigma
        = Y
      ∧ peak (lam * effTemp T H sigma) T H sigma
        = lam := by
  exact ⟨driven_width_attained hH he hle,
    fun s1 s2 hs1 hs2 h1 h2 =>
      driven_width_unique hT hH hs1 hs2 h1 h2,
    driven_temp_peak hb hH hs hlam,
    driven_flux_coeff hT hH hs,
    driven_peak_coeff hT hH hs⟩
