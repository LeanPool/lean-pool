/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalAngleInterface.Basic

/-! # Critical angle interface: interval feasibility

Interval readouts force the width into sharp bounds
with endpoints attained; two interval readouts share
the common width, and disjoint recovered intervals
falsify with errors included, no refit.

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

theorem interval_readout_bounds {r H sigma s lo hi : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 ≤ sigma)
    (hsin : 0 < s) (hlo : 0 < lo)
    (h1 : lo ≤ transSine r H sigma s)
    (h2 : transSine r H sigma s ≤ hi) :
    recoveredWidth r H s hi ≤ sigma
      ∧ sigma ≤ recoveredWidth r H s lo
      ∧ recoveredWidth r H s lo - recoveredWidth r H s hi
          = H * (r * s / lo - r * s / hi)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi
          ∧ recoveredWidth r H s t
            = recoveredWidth r H s lo)
      ∧ (∃ t : Rat, lo ≤ t ∧ t ≤ hi
          ∧ recoveredWidth r H s t
            = recoveredWidth r H s hi) := by
  have hrec := recoveredWidth_at hr hH hs hsin
  have htpos : 0 < transSine r H sigma s :=
    transSine_pos hr hH hs hsin
  have hhi : 0 < hi := by grind
  refine ⟨?_, ?_, ?_, ⟨lo, by grind, by grind, rfl⟩,
    ⟨hi, by grind, by grind, rfl⟩⟩
  · have h := recoveredWidth_anti_readout_le hr hH hsin
      htpos h2
    rw [hrec] at h
    exact h
  · have h := recoveredWidth_anti_readout_le hr hH hsin
      hlo h1
    rw [hrec] at h
    exact h
  · simp only [recoveredWidth]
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
    recoveredWidth r H s1 hi1 ≤ sigma
      ∧ sigma ≤ recoveredWidth r H s1 lo1
      ∧ recoveredWidth r H s2 hi2 ≤ sigma
      ∧ sigma ≤ recoveredWidth r H s2 lo2
      ∧ ¬ (recoveredWidth r H s1 lo1
            < recoveredWidth r H s2 hi2)
      ∧ ¬ (recoveredWidth r H s2 lo2
            < recoveredWidth r H s1 hi1) := by
  have hA := interval_readout_bounds hr hH hs hsin1 hlo1 ha1 ha2
  have hB := interval_readout_bounds hr hH hs hsin2 hlo2 hb1 hb2
  refine ⟨hA.1, hA.2.1, hB.1, hB.2.1, by grind, by grind⟩
