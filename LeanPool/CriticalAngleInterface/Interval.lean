/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalAngleInterface.Basic

/-! # Critical angle interface: interval feasibility

A readout at nonnegative width lies in the positive
feasible range, at most the sharp sine. An interval
readout therefore forces the width into the sharp
attainable bounds obtained by intersecting the
readout interval with that feasible range: the raw
inverse endpoint is cut off at zero width, both
endpoints are attained by feasible readouts, and
every width between them is attained. Two interval
readouts share the common width in both sharp
intervals, and disjoint sharp intervals falsify with
errors included, no refit.

Candidate model only. Claims only what Lean proves.
No added numbers: declared inputs only.
Greg D. Partin's C19 foundation is credited
distinctly; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source. Exact `Rat` throughout.
-/

namespace LeanPool.CriticalAngleInterface

public section

theorem recoveredWidth_anti_readout {r H s t1 t2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hsin : 0 < s)
    (h1 : 0 < t1) (h : t1 < t2) :
    recoveredWidth r H s t2 < recoveredWidth r H s t1 := by
  simp only [recoveredWidth]
  have hnum : 0 < r * s := Rat.mul_pos hr hsin
  have hdiv : r * s / t2 < r * s / t1 := by
    rw [div_lt_div_of_pos (by grind) h1]
    have h2 := Rat.mul_lt_mul_of_pos_left h hnum
    grind
  have h3 := Rat.mul_lt_mul_of_pos_left
    (show r * s / t2 - 1 < r * s / t1 - 1 by grind) hH
  grind

theorem recoveredWidth_anti_readout_le {r H s t1 t2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hsin : 0 < s)
    (h1 : 0 < t1) (h : t1 ≤ t2) :
    recoveredWidth r H s t2 ≤ recoveredWidth r H s t1 := by
  by_cases he : t1 = t2
  · rw [he]; grind
  · have hlt : t1 < t2 := by grind
    have := recoveredWidth_anti_readout hr hH hsin h1 hlt
    grind

theorem recoveredWidth_nonneg_of_le_sharp
    {r H s t : Rat} (hH : 0 < H) (ht : 0 < t)
    (h : t ≤ r * s) : 0 ≤ recoveredWidth r H s t := by
  simp only [recoveredWidth]
  have hdiv : (1 : Rat) ≤ r * s / t := by
    rw [le_div_iff_of_pos ht]
    grind
  have h2 := Rat.mul_le_mul_of_nonneg_left
    (show (0 : Rat) ≤ r * s / t - 1 by grind)
    (by grind : (0 : Rat) ≤ H)
  grind

theorem recoveredWidth_nonpos_of_sharp_le
    {r H s t : Rat} (hH : 0 < H) (ht : 0 < t)
    (h : r * s ≤ t) : recoveredWidth r H s t ≤ 0 := by
  simp only [recoveredWidth]
  have hdiv : r * s / t ≤ 1 := by
    rw [div_le_iff_of_pos ht]
    grind
  have h2 := mul_nonpos_of_nonneg_of_nonpos
    (by grind : (0 : Rat) ≤ H)
    (show r * s / t - 1 ≤ 0 by grind)
  grind

theorem recoveredWidth_at_sharp {r H s : Rat}
    (hr : 0 < r) (hsin : 0 < s) :
    recoveredWidth r H s (r * s) = 0 := by
  simp only [recoveredWidth]
  have hne : r * s ≠ 0 := by
    have hpos := Rat.mul_pos hr hsin
    grind
  grind

theorem transSine_le_sharp_of_nonneg
    {r H sigma s : Rat} (hr : 0 < r) (hH : 0 < H)
    (hs : 0 ≤ sigma) (hsin : 0 < s) :
    transSine r H sigma s ≤ r * s :=
  transSine_le_sharp hr hH hs (by grind)

theorem interval_readout_bounds {r H sigma s lo hi : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 < s) (hlo : 0 < lo)
    (h1 : lo ≤ transSine r H sigma s)
    (h2 : transSine r H sigma s ≤ hi) :
    max 0 (recoveredWidth r H s hi) ≤ sigma
      ∧ sigma ≤ recoveredWidth r H s lo
      ∧ 0 ≤ recoveredWidth r H s lo
      ∧ (hi ≤ r * s
          → recoveredWidth r H s lo
              - max 0 (recoveredWidth r H s hi)
            = H * (r * s / lo - r * s / hi))
      ∧ (r * s ≤ hi
          → max 0 (recoveredWidth r H s hi) = 0)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ t ≤ r * s
          ∧ recoveredWidth r H s t
            = max 0 (recoveredWidth r H s hi))
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ t ≤ r * s
          ∧ recoveredWidth r H s t
            = recoveredWidth r H s lo)
      ∧ (∀ x : Rat,
          max 0 (recoveredWidth r H s hi) ≤ x
          → x ≤ recoveredWidth r H s lo
          → ∃ t : Rat, lo ≤ t ∧ t ≤ hi ∧ t ≤ r * s
            ∧ recoveredWidth r H s t = x) := by
  have hrec := recoveredWidth_at hr hH hs hsin
  have htpos : 0 < transSine r H sigma s :=
    transSine_pos hr hH hs hsin
  have hhi : 0 < hi := by grind
  have hsharp : transSine r H sigma s ≤ r * s :=
    transSine_le_sharp_of_nonneg hr hH hs hsin
  have hlo_sharp : lo ≤ r * s := by grind
  have hupper : sigma ≤ recoveredWidth r H s lo := by
    have h := recoveredWidth_anti_readout_le hr hH hsin
      hlo h1
    rw [hrec] at h
    exact h
  have hlower_raw : recoveredWidth r H s hi ≤ sigma := by
    have h := recoveredWidth_anti_readout_le hr hH hsin
      htpos h2
    rw [hrec] at h
    exact h
  have hlower : max 0 (recoveredWidth r H s hi) ≤ sigma := by
    grind
  have hrec_lo_nonneg : 0 ≤ recoveredWidth r H s lo :=
    recoveredWidth_nonneg_of_le_sharp hH hlo hlo_sharp
  refine ⟨hlower, hupper, hrec_lo_nonneg, ?_, ?_, ?_,
    ⟨lo, by grind, by grind, hlo_sharp, rfl⟩, ?_⟩
  · intro hhi_sharp
    have hnonneg : 0 ≤ recoveredWidth r H s hi :=
      recoveredWidth_nonneg_of_le_sharp hH hhi hhi_sharp
    have hmax : max 0 (recoveredWidth r H s hi)
        = recoveredWidth r H s hi := by grind
    rw [hmax]
    simp only [recoveredWidth]
    grind
  · intro hsharp_hi
    have hnonpos : recoveredWidth r H s hi ≤ 0 :=
      recoveredWidth_nonpos_of_sharp_le hH hhi hsharp_hi
    grind
  · refine ⟨min hi (r * s), ?_, by grind, by grind, ?_⟩
    · by_cases hcase : hi ≤ r * s
      · have hmin : min hi (r * s) = hi := by grind
        rw [hmin]
        grind
      · have hmin : min hi (r * s) = r * s := by grind
        rw [hmin]
        exact hlo_sharp
    · by_cases hcase : hi ≤ r * s
      · have hmin : min hi (r * s) = hi := by grind
        have hnonneg : 0 ≤ recoveredWidth r H s hi :=
          recoveredWidth_nonneg_of_le_sharp hH hhi hcase
        rw [hmin]
        grind
      · have hmin : min hi (r * s) = r * s := by grind
        have hnonpos : recoveredWidth r H s hi ≤ 0 :=
          recoveredWidth_nonpos_of_sharp_le hH hhi
            (by grind)
        rw [hmin, recoveredWidth_at_sharp hr hsin]
        grind
  · intro x hx1 hx2
    have hx_nonneg : 0 ≤ x := by grind
    refine ⟨transSine r H x s, ?_, ?_,
      transSine_le_sharp_of_nonneg hr hH hx_nonneg hsin,
      recoveredWidth_at hr hH hx_nonneg hsin⟩
    · by_cases he : x = recoveredWidth r H s lo
      · rw [he]
        have h := recoveredWidth_at hr hH
          hrec_lo_nonneg hsin
        have hle : lo ≤ transSine r H
            (recoveredWidth r H s lo) s := by
          by_cases hlt : transSine r H
              (recoveredWidth r H s lo) s < lo
          · have hanti := recoveredWidth_anti_readout
              hr hH hsin
              (transSine_pos hr hH hrec_lo_nonneg hsin)
              hlt
            rw [h] at hanti
            grind
          · grind
        exact hle
      · have hlt : x < recoveredWidth r H s lo := by grind
        by_cases hle : lo ≤ transSine r H x s
        · exact hle
        · have hanti := recoveredWidth_anti_readout
            hr hH hsin (transSine_pos hr hH hx_nonneg hsin)
            (by grind : transSine r H x s < lo)
          rw [recoveredWidth_at hr hH hx_nonneg hsin]
            at hanti
          grind
    · by_cases hle : transSine r H x s ≤ hi
      · exact hle
      · have hanti := recoveredWidth_anti_readout
          hr hH hsin hhi
          (by grind : hi < transSine r H x s)
        rw [recoveredWidth_at hr hH hx_nonneg hsin]
          at hanti
        grind

theorem interval_width_bounds {r H s lo hi x : Rat}
    (hr : 0 < r) (hH : 0 < H) (hsin : 0 < s)
    (hlo : 0 ≤ lo) (hhi : lo ≤ hi)
    (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    transSine r H hi s ≤ transSine r H x s
      ∧ transSine r H x s ≤ transSine r H lo s
      ∧ transSine r H lo s - transSine r H hi s
          = r * H * s / (H + lo) - r * H * s / (H + hi)
      ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi
          ∧ transSine r H y s = transSine r H lo s)
      ∧ (∃ y : Rat, lo ≤ y ∧ y ≤ hi
          ∧ transSine r H y s = transSine r H hi s) := by
  refine ⟨?_, ?_, ?_, ⟨lo, by grind, by grind, rfl⟩,
    ⟨hi, by grind, by grind, rfl⟩⟩
  · by_cases he : x = hi
    · rw [he]; grind
    · have hlt : x < hi := by grind
      have h := transSine_anti_width hr hH (by grind) hlt hsin
      grind
  · by_cases he : lo = x
    · rw [he]; grind
    · have hlt : lo < x := by grind
      have h := transSine_anti_width hr hH hlo hlt hsin
      grind
  · rw [transSine_eq, transSine_eq]

theorem interval_common_width
    {r H sigma s1 s2 lo1 hi1 lo2 hi2 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin1 : 0 < s1) (hsin2 : 0 < s2)
    (hlo1 : 0 < lo1) (hlo2 : 0 < lo2)
    (ha1 : lo1 ≤ transSine r H sigma s1)
    (ha2 : transSine r H sigma s1 ≤ hi1)
    (hb1 : lo2 ≤ transSine r H sigma s2)
    (hb2 : transSine r H sigma s2 ≤ hi2) :
    max 0 (recoveredWidth r H s1 hi1) ≤ sigma
      ∧ sigma ≤ recoveredWidth r H s1 lo1
      ∧ max 0 (recoveredWidth r H s2 hi2) ≤ sigma
      ∧ sigma ≤ recoveredWidth r H s2 lo2
      ∧ ¬ (recoveredWidth r H s1 lo1
            < max 0 (recoveredWidth r H s2 hi2))
      ∧ ¬ (recoveredWidth r H s2 lo2
            < max 0 (recoveredWidth r H s1 hi1)) := by
  have hA := interval_readout_bounds hr hH hs hsin1 hlo1 ha1 ha2
  have hB := interval_readout_bounds hr hH hs hsin2 hlo2 hb1 hb2
  refine ⟨hA.1, hA.2.1, hB.1, hB.2.1, by grind, by grind⟩
