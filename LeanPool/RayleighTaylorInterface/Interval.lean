/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.RayleighTaylorInterface.Basic

/-! # Rayleigh-Taylor interface: interval readouts

Interval buoyancy readouts force sharp recovered
width bounds with endpoints attained. A width
interval traps the buoyancy drive and the growth
rate squared between the reversed endpoint
readouts, because wider width mixes more. Two
systems sharing one width have overlapping
recovered intervals; disjoint recovered intervals
falsify a common width with errors included.
Candidate only, no added numbers, declared inputs
only. Greg D. Partin C19 credited distinctly in
the card and formalization, not a coauthor, no
C19 result used.
-/

namespace LeanPool.RayleighTaylorInterface

public section

theorem recoveredWidth_antitone_readout
    {a H y1 y2 : Rat}
    (ha : 0 < a) (hH : 0 < H)
    (h1 : 0 < y1) (h2 : y1 < y2) :
    recoveredWidth a H y2 < recoveredWidth a H y1 := by
  rw [recoveredWidth_def, recoveredWidth_def]
  have hdiv : a / y2 < a / y1 := by
    rw [div_lt_div_of_pos (by grind) h1]
    have hp : 0 < a * (y2 - y1) :=
      Rat.mul_pos ha (by grind)
    grind
  have key := Rat.mul_lt_mul_of_pos_left hdiv hH
  grind

theorem recoveredWidth_le_of_readout_le
    {a H y1 y2 : Rat}
    (ha : 0 < a) (hH : 0 < H)
    (h1 : 0 < y1) (h2 : y1 ≤ y2) :
    recoveredWidth a H y2 ≤ recoveredWidth a H y1 := by
  by_cases he : y1 = y2
  · rw [he]
    grind
  · have hlt := recoveredWidth_antitone_readout
      ha hH h1 (show y1 < y2 by grind)
    grind

theorem recoveredWidth_span {a H ylo yhi : Rat}
    (_ha : 0 < a) (_hH : 0 < H)
    (hlo : 0 < ylo) (hle : ylo ≤ yhi) :
    recoveredWidth a H ylo - recoveredWidth a H yhi
      = H * a * (yhi - ylo) / (ylo * yhi) := by
  have hne1 : ylo ≠ 0 := by grind
  have hne2 : yhi ≠ 0 := by grind
  rw [recoveredWidth_def, recoveredWidth_def]
  grind

theorem interval_readout_bounds
    {a H y ylo yhi : Rat}
    (ha : 0 < a) (hH : 0 < H)
    (hlo : 0 < ylo) (hle : ylo ≤ yhi)
    (hy1 : ylo ≤ y) (hy2 : y ≤ yhi) :
    recoveredWidth a H yhi ≤ recoveredWidth a H y
      ∧ recoveredWidth a H y ≤ recoveredWidth a H ylo
      ∧ recoveredWidth a H ylo
          - recoveredWidth a H yhi
        = H * a * (yhi - ylo) / (ylo * yhi)
      ∧ (∃ z : Rat, ylo ≤ z ∧ z ≤ yhi
          ∧ recoveredWidth a H z
            = recoveredWidth a H ylo)
      ∧ (∃ z : Rat, ylo ≤ z ∧ z ≤ yhi
          ∧ recoveredWidth a H z
            = recoveredWidth a H yhi) := by
  have hypos : 0 < y := by grind
  refine ⟨recoveredWidth_le_of_readout_le ha hH hypos hy2,
    recoveredWidth_le_of_readout_le ha hH hlo hy1,
    recoveredWidth_span ha hH hlo hle,
    ⟨ylo, by grind, hle, rfl⟩,
    ⟨yhi, hle, by grind, rfl⟩⟩

theorem buoy_span_width_interval
    {h l g H slo shi : Rat}
    (_hh : 0 < h) (_hl : 0 < l) (_hlt : l < h)
    (_hg : 0 < g) (hH : 0 < H)
    (hlo : 0 < slo) (hle : slo ≤ shi) :
    buoy h l g H slo - buoy h l g H shi
      = sharpBuoy h l g * H * (shi - slo)
        / ((H + slo) * (H + shi)) := by
  have hne1 : H + slo ≠ 0 := by grind
  have hne2 : H + shi ≠ 0 := by grind
  rw [buoy_eq_sharp_mul_soft, buoy_eq_sharp_mul_soft,
    soft_def, soft_def]
  grind

theorem interval_width_bounds
    {h l g T H slo shi sigma k : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (_hT : 0 < T) (hH : 0 < H)
    (hlo : 0 < slo) (hle : slo ≤ shi)
    (h1 : slo ≤ sigma) (h2 : sigma ≤ shi)
    (hk : 0 < k) :
    buoy h l g H shi ≤ buoy h l g H sigma
      ∧ buoy h l g H sigma ≤ buoy h l g H slo
      ∧ growthSq h l g T H shi k
          ≤ growthSq h l g T H sigma k
      ∧ growthSq h l g T H sigma k
          ≤ growthSq h l g T H slo k
      ∧ buoy h l g H slo - buoy h l g H shi
        = sharpBuoy h l g * H * (shi - slo)
          / ((H + slo) * (H + shi)) := by
  have hsig : 0 < sigma := by grind
  have hb1 := buoy_le_of_sigma_le hh hl hlt hg hH
    hsig h2
  have hb2 := buoy_le_of_sigma_le hh hl hlt hg hH
    hlo h1
  refine ⟨hb1, hb2, ?_, ?_,
    buoy_span_width_interval hh hl hlt hg hH hlo hle⟩
  · have key := Rat.mul_le_mul_of_nonneg_right hb1
      (by grind : (0 : Rat) ≤ k)
    rw [growthSq_def, growthSq_def]
    grind
  · have key := Rat.mul_le_mul_of_nonneg_right hb2
      (by grind : (0 : Rat) ≤ k)
    rw [growthSq_def, growthSq_def]
    grind

theorem sigma_mem_recovered_interval
    {h l g H sigma ylo yhi : Rat}
    (hh : 0 < h) (hl : 0 < l) (hlt : l < h)
    (hg : 0 < g) (hH : 0 < H) (hs : 0 < sigma)
    (hlo : 0 < ylo)
    (hy1 : ylo ≤ buoy h l g H sigma)
    (hy2 : buoy h l g H sigma ≤ yhi) :
    recoveredWidth (sharpBuoy h l g) H yhi ≤ sigma
      ∧ sigma ≤ recoveredWidth (sharpBuoy h l g) H ylo := by
  have ha := sharpBuoy_pos_of_lt hh hl hlt hg
  have hb := buoy_pos_of_lt hh hl hlt hg hH hs
  have hrec := recoveredWidth_buoy hh hl hlt hg hH hs
  constructor
  · have hle := recoveredWidth_le_of_readout_le
      ha hH hb hy2
    rw [hrec] at hle
    exact hle
  · have hle := recoveredWidth_le_of_readout_le
      ha hH hlo hy1
    rw [hrec] at hle
    exact hle

theorem interval_common_width
    {h1 l1 g1 h2 l2 g2 H sigma
      y1lo y1hi y2lo y2hi : Rat}
    (hh1 : 0 < h1) (hl1 : 0 < l1) (hlt1 : l1 < h1)
    (hg1 : 0 < g1)
    (hh2 : 0 < h2) (hl2 : 0 < l2) (hlt2 : l2 < h2)
    (hg2 : 0 < g2)
    (hH : 0 < H) (hs : 0 < sigma)
    (hlo1 : 0 < y1lo) (hlo2 : 0 < y2lo)
    (hy11 : y1lo ≤ buoy h1 l1 g1 H sigma)
    (hy12 : buoy h1 l1 g1 H sigma ≤ y1hi)
    (hy21 : y2lo ≤ buoy h2 l2 g2 H sigma)
    (hy22 : buoy h2 l2 g2 H sigma ≤ y2hi) :
    ¬ recoveredWidth (sharpBuoy h1 l1 g1) H y1lo
        < recoveredWidth (sharpBuoy h2 l2 g2) H y2hi
      ∧ ¬ recoveredWidth (sharpBuoy h2 l2 g2) H y2lo
          < recoveredWidth (sharpBuoy h1 l1 g1) H y1hi
      ∧ recoveredWidth (sharpBuoy h1 l1 g1) H y1hi
          ≤ sigma
      ∧ sigma
          ≤ recoveredWidth (sharpBuoy h1 l1 g1) H y1lo
      ∧ recoveredWidth (sharpBuoy h2 l2 g2) H y2hi
          ≤ sigma
      ∧ sigma
          ≤ recoveredWidth (sharpBuoy h2 l2 g2) H y2lo := by
  have hm1 := sigma_mem_recovered_interval
    hh1 hl1 hlt1 hg1 hH hs hlo1 hy11 hy12
  have hm2 := sigma_mem_recovered_interval
    hh2 hl2 hlt2 hg2 hH hs hlo2 hy21 hy22
  refine ⟨by grind, by grind, hm1.1, hm1.2, hm2.1, hm2.2⟩
