/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ToomreDiskInterface.Basic

/-! # Toomre disk interface: interval readouts

Interval peak-wavenumber and minimum-frequency
readouts force sharp dispersion bounds with
endpoints attained. Two disks sharing one
interface width have overlapping recovered
width-squared intervals; disjoint intervals
falsify the common width with errors included.
Candidate model only; declared inputs only.
-/

namespace LeanPool.ToomreDiskInterface

public section

/-- Width squared recovered from a peak readout. -/
@[expose] def recoveredWidthSqPeak
    (B v p : Rat) : Rat :=
  recoveredDispSqPeak B p - v * v

theorem recoveredDispSqPeak_pos {B p : Rat}
    (hB : 0 < B) (hp : 0 < p) :
    0 < recoveredDispSqPeak B p := by
  unfold recoveredDispSqPeak
  exact div_pos_of_pos_of_pos hB (by grind)

theorem recoveredDispSqPeak_anti {B p1 p2 : Rat}
    (hB : 0 < B) (hp1 : 0 < p1) (hp : p1 < p2) :
    recoveredDispSqPeak B p2
      < recoveredDispSqPeak B p1 := by
  unfold recoveredDispSqPeak
  rw [div_lt_div_of_pos (by grind) (by grind)]
  have h := Rat.mul_lt_mul_of_pos_left hp hB
  grind

theorem recoveredDispSqPeak_le_of_le
    {B p1 p2 : Rat}
    (hB : 0 < B) (hp1 : 0 < p1) (hp : p1 ≤ p2) :
    recoveredDispSqPeak B p2
      ≤ recoveredDispSqPeak B p1 := by
  by_cases he : p1 = p2
  · rw [he]
    grind
  · have hlt := recoveredDispSqPeak_anti hB hp1
      (show p1 < p2 by grind)
    grind

theorem recoveredDispSqPeak_span {B lo hi : Rat}
    (hlo : lo ≠ 0) (hhi : hi ≠ 0) :
    recoveredDispSqPeak B lo
        - recoveredDispSqPeak B hi
      = B * (hi - lo) / (2 * lo * hi) := by
  unfold recoveredDispSqPeak
  grind

theorem dispSq_bounds_of_peak_interval
    {B D lo hi : Rat}
    (hB : 0 < B) (hD : 0 < D)
    (hlo : 0 < lo) (hlo_le : lo ≤ peakK B D)
    (hhi_le : peakK B D ≤ hi) :
    recoveredDispSqPeak B hi ≤ D
      ∧ D ≤ recoveredDispSqPeak B lo := by
  have hpeak : 0 < peakK B D := peakK_pos hB hD
  have hrec : recoveredDispSqPeak B (peakK B D)
      = D :=
    recoveredDispSqPeak_peak (by grind) (by grind)
  constructor
  · have h := recoveredDispSqPeak_le_of_le hB
      hpeak hhi_le
    rw [hrec] at h
    exact h
  · have h := recoveredDispSqPeak_le_of_le hB
      hlo hlo_le
    rw [hrec] at h
    exact h

theorem peak_interval_endpoints_attained
    {B lo hi : Rat} (_hlo : 0 < lo) (hhi : lo ≤ hi) :
    (∃ p : Rat, lo ≤ p ∧ p ≤ hi
      ∧ recoveredDispSqPeak B p
        = recoveredDispSqPeak B hi)
    ∧ (∃ p : Rat, lo ≤ p ∧ p ≤ hi
      ∧ recoveredDispSqPeak B p
        = recoveredDispSqPeak B lo) := by
  constructor
  · exact ⟨hi, hhi, by grind, rfl⟩
  · exact ⟨lo, by grind, hhi, rfl⟩

theorem recoveredDispSqMin_mono {K B m1 m2 : Rat}
    (hB : 0 < B) (hm : m1 < m2) (hm2 : m2 < K) :
    recoveredDispSqMin K B m1
      < recoveredDispSqMin K B m2 := by
  unfold recoveredDispSqMin
  rw [div_lt_div_of_pos (by grind) (by grind)]
  have hs := sq_pos_of_ne (by grind : B ≠ 0)
  have hden : 4 * (K - m2) < 4 * (K - m1) := by
    grind
  have h := Rat.mul_lt_mul_of_pos_left hden hs
  grind

theorem recoveredDispSqMin_le_of_le
    {K B m1 m2 : Rat}
    (hB : 0 < B) (hm : m1 ≤ m2) (hm2 : m2 < K) :
    recoveredDispSqMin K B m1
      ≤ recoveredDispSqMin K B m2 := by
  by_cases he : m1 = m2
  · rw [he]
    grind
  · have hlt := recoveredDispSqMin_mono hB
      (show m1 < m2 by grind) hm2
    grind

theorem recoveredDispSqMin_span {K B lo hi : Rat}
    (hlo : K - lo ≠ 0) (hhi : K - hi ≠ 0) :
    recoveredDispSqMin K B hi
        - recoveredDispSqMin K B lo
      = B * B * (hi - lo)
        / (4 * (K - hi) * (K - lo)) := by
  unfold recoveredDispSqMin
  grind

theorem dispSq_bounds_of_min_interval
    {K B D lo hi : Rat}
    (hB : 0 < B) (hD : 0 < D)
    (hlo_le : lo ≤ minOmegaSq K B D)
    (hhi_le : minOmegaSq K B D ≤ hi)
    (hhi : hi < K) :
    recoveredDispSqMin K B lo ≤ D
      ∧ D ≤ recoveredDispSqMin K B hi := by
  have hrec : recoveredDispSqMin K B
        (minOmegaSq K B D) = D :=
    recoveredDispSqMin_min (by grind) (by grind)
  have hminlt : minOmegaSq K B D < K := by
    unfold minOmegaSq
    have hpos : 0 < B * B / (4 * D) :=
      div_pos_of_pos_of_pos
        (sq_pos_of_ne (by grind : B ≠ 0)) (by grind)
    grind
  constructor
  · have h := recoveredDispSqMin_le_of_le hB
      hlo_le hminlt
    rw [hrec] at h
    exact h
  · have h := recoveredDispSqMin_le_of_le hB
      hhi_le hhi
    rw [hrec] at h
    exact h

theorem min_interval_endpoints_attained
    {K B lo hi : Rat} (hhi : lo ≤ hi) :
    (∃ m : Rat, lo ≤ m ∧ m ≤ hi
      ∧ recoveredDispSqMin K B m
        = recoveredDispSqMin K B lo)
    ∧ (∃ m : Rat, lo ≤ m ∧ m ≤ hi
      ∧ recoveredDispSqMin K B m
        = recoveredDispSqMin K B hi) := by
  constructor
  · exact ⟨lo, by grind, hhi, rfl⟩
  · exact ⟨hi, hhi, by grind, rfl⟩

theorem widthSq_bounds_of_peak_interval
    {B v sigma lo hi : Rat}
    (hB : 0 < B) (hv : 0 < v)
    (hlo : 0 < lo)
    (hlo_le : lo ≤ peakK B (dispSq v sigma))
    (hhi_le : peakK B (dispSq v sigma) ≤ hi) :
    recoveredWidthSqPeak B v hi ≤ sigma * sigma
      ∧ sigma * sigma
        ≤ recoveredWidthSqPeak B v lo := by
  have hD : 0 < dispSq v sigma :=
    dispSq_pos_of_v_ne (by grind)
  have h := dispSq_bounds_of_peak_interval
    hB hD hlo hlo_le hhi_le
  unfold recoveredWidthSqPeak dispSq at *
  constructor <;> grind

theorem readout_bounds_of_widthSq_interval
    {K B v lo hi D : Rat}
    (hK : 0 < K) (hB : 0 < B)
    (hlo : 0 < v * v + lo)
    (hDlo : v * v + lo ≤ D)
    (hDhi : D ≤ v * v + hi) :
    peakK B (v * v + hi) ≤ peakK B D
      ∧ peakK B D ≤ peakK B (v * v + lo)
      ∧ minOmegaSq K B (v * v + lo)
        ≤ minOmegaSq K B D
      ∧ minOmegaSq K B D
        ≤ minOmegaSq K B (v * v + hi)
      ∧ qSq K B (v * v + lo) ≤ qSq K B D
      ∧ qSq K B D ≤ qSq K B (v * v + hi) := by
  have hD : 0 < D := by grind
  have hhiD : 0 < v * v + hi := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases he : D = v * v + hi
    · rw [he]
      grind
    · have hlt := peakK_anti_dispSq hB hD
        (show D < v * v + hi by grind)
      grind
  · by_cases he : v * v + lo = D
    · rw [he]
      grind
    · have hlt := peakK_anti_dispSq hB hlo
        (show v * v + lo < D by grind)
      grind
  · exact minOmegaSq_mono_dispSq hB hlo hDlo
  · exact minOmegaSq_mono_dispSq hB hD hDhi
  · by_cases he : v * v + lo = D
    · rw [he]
      grind
    · have hlt := qSq_mono_dispSq hK hB
        (show v * v + lo < D by grind)
      grind
  · by_cases he : D = v * v + hi
    · rw [he]
      grind
    · have hlt := qSq_mono_dispSq hK hB
        (show D < v * v + hi by grind)
      grind

theorem common_width_intervals_overlap
    {B1 B2 v1 v2 sigma lo1 hi1 lo2 hi2 : Rat}
    (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hv1 : 0 < v1) (hv2 : 0 < v2)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (h1lo : lo1 ≤ peakK B1 (dispSq v1 sigma))
    (h1hi : peakK B1 (dispSq v1 sigma) ≤ hi1)
    (h2lo : lo2 ≤ peakK B2 (dispSq v2 sigma))
    (h2hi : peakK B2 (dispSq v2 sigma) ≤ hi2) :
    recoveredWidthSqPeak B1 v1 hi1
        ≤ recoveredWidthSqPeak B2 v2 lo2
      ∧ recoveredWidthSqPeak B2 v2 hi2
        ≤ recoveredWidthSqPeak B1 v1 lo1 := by
  have h1 := widthSq_bounds_of_peak_interval
    hB1 hv1 hlo1 h1lo h1hi
  have h2 := widthSq_bounds_of_peak_interval
    hB2 hv2 hlo2 h2lo h2hi
  constructor <;> grind

theorem disjoint_width_intervals_falsify
    {B1 B2 v1 v2 sigma lo1 hi1 lo2 hi2 : Rat}
    (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hv1 : 0 < v1) (hv2 : 0 < v2)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (h1lo : lo1 ≤ peakK B1 (dispSq v1 sigma))
    (h1hi : peakK B1 (dispSq v1 sigma) ≤ hi1)
    (h2lo : lo2 ≤ peakK B2 (dispSq v2 sigma))
    (h2hi : peakK B2 (dispSq v2 sigma) ≤ hi2)
    (hdisj :
      recoveredWidthSqPeak B1 v1 lo1
          < recoveredWidthSqPeak B2 v2 hi2
        ∨ recoveredWidthSqPeak B2 v2 lo2
          < recoveredWidthSqPeak B1 v1 hi1) :
    False := by
  have h := common_width_intervals_overlap
    hB1 hB2 hv1 hv2 hlo1 hlo2
    h1lo h1hi h2lo h2hi
  grind

/-! ## Interval mains -/

/-- Main: interval_peak_bounds. -/
theorem interval_peak_bounds
    {B D lo hi : Rat}
    (hB : 0 < B)
    (hD : 0 < D)
    (hlo : 0 < lo)
    (hlo_le : lo ≤ peakK B D)
    (hhi_le : peakK B D ≤ hi)
    :
    recoveredDispSqPeak B hi ≤ D
      ∧ D ≤ recoveredDispSqPeak B lo
      ∧ recoveredDispSqPeak B lo
          - recoveredDispSqPeak B hi
        = B * (hi - lo) / (2 * lo * hi)
      ∧ (∃ p : Rat, lo ≤ p ∧ p ≤ hi
          ∧ recoveredDispSqPeak B p
            = recoveredDispSqPeak B hi)
      ∧ (∃ p : Rat, lo ≤ p ∧ p ≤ hi
          ∧ recoveredDispSqPeak B p
            = recoveredDispSqPeak B lo) := by
  have hbounds := dispSq_bounds_of_peak_interval
    hB hD hlo hlo_le hhi_le
  have hhi : lo ≤ hi := by grind
  have hend := @peak_interval_endpoints_attained B lo hi
    hlo hhi
  refine ⟨hbounds.1, hbounds.2, ?_, hend.1, hend.2⟩
  exact recoveredDispSqPeak_span
    (by grind) (by grind)

/-- Main: interval_min_bounds. -/
theorem interval_min_bounds
    {K B D lo hi : Rat}
    (hB : 0 < B)
    (hD : 0 < D)
    (hlo_le : lo ≤ minOmegaSq K B D)
    (hhi_le : minOmegaSq K B D ≤ hi)
    (hhi : hi < K)
    :
    recoveredDispSqMin K B lo ≤ D
      ∧ D ≤ recoveredDispSqMin K B hi
      ∧ recoveredDispSqMin K B hi
          - recoveredDispSqMin K B lo
        = B * B * (hi - lo)
          / (4 * (K - hi) * (K - lo))
      ∧ (∃ m : Rat, lo ≤ m ∧ m ≤ hi
          ∧ recoveredDispSqMin K B m
            = recoveredDispSqMin K B lo)
      ∧ (∃ m : Rat, lo ≤ m ∧ m ≤ hi
          ∧ recoveredDispSqMin K B m
            = recoveredDispSqMin K B hi) := by
  have hbounds := dispSq_bounds_of_min_interval
    hB hD hlo_le hhi_le hhi
  have hle : lo ≤ hi := by grind
  have hend := @min_interval_endpoints_attained K B lo hi hle
  refine ⟨hbounds.1, hbounds.2, ?_, hend.1, hend.2⟩
  exact recoveredDispSqMin_span
    (by grind) (by grind)

/-- Main: interval_common_width. -/
theorem interval_common_width
    {B1 B2 v1 v2 sigma lo1 hi1 lo2 hi2 : Rat}
    (hB1 : 0 < B1)
    (hB2 : 0 < B2)
    (hv1 : 0 < v1)
    (hv2 : 0 < v2)
    (hlo1 : 0 < lo1)
    (hlo2 : 0 < lo2)
    (h1lo : lo1 ≤ peakK B1 (dispSq v1 sigma))
    (h1hi : peakK B1 (dispSq v1 sigma) ≤ hi1)
    (h2lo : lo2 ≤ peakK B2 (dispSq v2 sigma))
    (h2hi : peakK B2 (dispSq v2 sigma) ≤ hi2)
    :
    recoveredWidthSqPeak B1 v1 hi1 ≤ sigma * sigma
      ∧ sigma * sigma
        ≤ recoveredWidthSqPeak B1 v1 lo1
      ∧ recoveredWidthSqPeak B2 v2 hi2
        ≤ sigma * sigma
      ∧ sigma * sigma
        ≤ recoveredWidthSqPeak B2 v2 lo2
      ∧ recoveredWidthSqPeak B1 v1 hi1
        ≤ recoveredWidthSqPeak B2 v2 lo2
      ∧ recoveredWidthSqPeak B2 v2 hi2
        ≤ recoveredWidthSqPeak B1 v1 lo1
      ∧ ¬ (recoveredWidthSqPeak B1 v1 lo1
            < recoveredWidthSqPeak B2 v2 hi2
          ∨ recoveredWidthSqPeak B2 v2 lo2
            < recoveredWidthSqPeak B1 v1 hi1) := by
  have h1 := widthSq_bounds_of_peak_interval
    hB1 hv1 hlo1 h1lo h1hi
  have h2 := widthSq_bounds_of_peak_interval
    hB2 hv2 hlo2 h2lo h2hi
  have hover := common_width_intervals_overlap
    hB1 hB2 hv1 hv2 hlo1 hlo2
    h1lo h1hi h2lo h2hi
  refine ⟨h1.1, h1.2, h2.1, h2.2,
    hover.1, hover.2, ?_⟩
  intro hdisj
  exact disjoint_width_intervals_falsify
    hB1 hB2 hv1 hv2 hlo1 hlo2
    h1lo h1hi h2lo h2hi hdisj
