/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.LocalClockInterface.Attainment
public import LeanPool.LocalClockInterface.Basic
public import LeanPool.LocalClockInterface.Evolution
public import LeanPool.LocalClockInterface.Regimes

/-! # Local clock interface: obstructions and kill criteria

Candidate model only. Claims only what Lean proves.
No added numbers: concrete pairs below are witnesses
inside the relations, not physical values. Ratios
alone cannot return the width, a single squared rate
cannot return depth or width separately, and every
kill criterion is a proved impossibility: mismatch
kills the candidate, no refit. Greg D. Partin's C19
foundation is credited distinctly in the card and
formalization; Partin is not a coauthor and no C19
result is used. Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source.
-/

namespace LeanPool.LocalClockInterface

public section

/-- Main: ratio and single-readout obstructions. No
function of the deficit ratio returns the width, no
function of a single squared rate returns the width
or the depth, and joint scaling of scale and width
leaves every squared rate unchanged, so no readout
of rates alone returns the width without the scale.
Absolute readout identification is the way through,
proved separately. -/
theorem ratio_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ u1 u2 H sigma : Rat,
      0 < u2 → 0 < H → 0 ≤ sigma →
      f ((1 - rateSq u1 H sigma)
        / (1 - rateSq u2 H sigma)) = sigma)
    ∧ (¬ ∃ f : Rat → Rat, ∀ u H sigma : Rat,
      0 < H → 0 ≤ sigma →
      f (rateSq u H sigma) = sigma)
    ∧ (¬ ∃ f : Rat → Rat, ∀ u H sigma : Rat,
      0 < H → 0 ≤ sigma →
      f (rateSq u H sigma) = u)
    ∧ (∀ u H sigma t : Rat, 0 < t → 0 < H →
      0 ≤ sigma →
      rateSq u (t * H) (t * sigma)
        = rateSq u H sigma) := by
  refine ⟨?_, ?_, ?_, fun u H sigma t ht hH hs =>
    rateSq_scaling ht hH hs⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 2 1 1 0 (by grind) (by grind)
      (by grind)
    have h2 := hf 2 1 1 1 (by grind) (by grind)
      (by grind)
    rw [deficit_ratio_eq (by grind) (by grind)
      (by grind)] at h1
    rw [deficit_ratio_eq (by grind) (by grind)
      (by grind)] at h2
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 1 1 1 (by grind) (by grind)
    have h2 := hf 1 2 2 (by grind) (by grind)
    have e : rateSq 1 1 1 = rateSq 1 2 2 := by
      unfold rateSq effDepth
      grind
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 2 1 1 (by grind) (by grind)
    have h2 := hf 1 1 0 (by grind) (by grind)
    have e : rateSq 2 1 1 = rateSq 1 1 0 := by
      unfold rateSq effDepth
      grind
    grind

theorem kill_deeper_faster {u1 u2 H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) (h : u1 < u2) :
    ¬ rateSq u1 H sigma ≤ rateSq u2 H sigma := by
  have hlt := rateSq_anti_depth hH hs h
  grind

theorem kill_wider_slower {u H s1 s2 : Rat}
    (hu : 0 < u) (hH : 0 < H) (hs1 : 0 ≤ s1)
    (h : s1 < s2) :
    ¬ rateSq u H s2 ≤ rateSq u H s1 := by
  have hlt := rateSq_mono_sigma hu hH hs1 h
  grind

theorem kill_deficit_ratio {u1 u2 H sigma : Rat}
    (hu2 : u2 ≠ 0) (hH : 0 < H) (hs : 0 ≤ sigma) :
    ¬ (1 - rateSq u1 H sigma)
        / (1 - rateSq u2 H sigma) ≠ u1 / u2 := by
  rw [deficit_ratio_eq hu2 hH hs]
  grind

theorem kill_closure {u1 u2 u3 H sigma : Rat}
    (h1 : rateSq u1 H sigma ≠ 0)
    (h2 : rateSq u2 H sigma ≠ 0)
    (h3 : rateSq u3 H sigma ≠ 0) :
    ¬ redshiftSq u1 u2 H sigma
        * redshiftSq u2 u3 H sigma
        * redshiftSq u3 u1 H sigma ≠ 1 := by
  rw [rate_ratio_closure h1 h2 h3]
  grind

theorem kill_below_threshold {u H sigma : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : sigma ≤ H * (u - 1)) :
    ¬ 0 < rateSq u H sigma := by
  have hiff := rateSq_pos_iff (u := u) hH hs
  grind

theorem kill_phase_sign {a b dStar gain : Rat}
    {n : Nat} (h : b < a)
    (hG : 0 < geomSum (1 - gain) n) :
    phase a dStar gain n < phase b dStar gain n := by
  have hdiff := phase_two_clocks a b dStar gain n
  have hmul := Rat.mul_pos
    (show (0 : Rat) < a - b by grind) hG
  grind

/-- Main: exact kill criteria. Deeper running faster,
wider running slower, a deficit ratio off the depth
ratio, three-clock closure off one, a positive
squared rate at or below the horizon threshold, and
the wrong phase ordering are each impossible.
Mismatch kills, no refit. -/
theorem falsification_kill_criteria
    {u1 u2 u3 H sigma s2 a b dStar gain : Rat}
    {n : Nat} (hu1 : 0 < u1) (hu2 : 0 < u2)
    (hH : 0 < H) (hs : 0 ≤ sigma)
    (hdepth : u1 < u2) (hwidth : sigma < s2)
    (h1 : rateSq u1 H sigma ≠ 0)
    (h2 : rateSq u2 H sigma ≠ 0)
    (h3 : rateSq u3 H sigma ≠ 0)
    (hphase : b < a)
    (hG : 0 < geomSum (1 - gain) n) :
    (¬ rateSq u1 H sigma ≤ rateSq u2 H sigma)
      ∧ (¬ rateSq u1 H s2 ≤ rateSq u1 H sigma)
      ∧ (¬ (1 - rateSq u1 H sigma)
          / (1 - rateSq u2 H sigma) ≠ u1 / u2)
      ∧ (¬ redshiftSq u1 u2 H sigma
          * redshiftSq u2 u3 H sigma
          * redshiftSq u3 u1 H sigma ≠ 1)
      ∧ (sigma ≤ H * (u2 - 1) →
        ¬ 0 < rateSq u2 H sigma)
      ∧ phase a dStar gain n
        < phase b dStar gain n := by
  refine ⟨kill_deeper_faster hH hs hdepth,
    kill_wider_slower hu1 hH hs hwidth,
    kill_deficit_ratio (by grind) hH hs,
    kill_closure h1 h2 h3,
    fun h => kill_below_threshold hH hs h,
    kill_phase_sign hphase hG⟩

/-- Main: capstone. Width softens the depth and the
clock runs faster than sharp, deeper runs slower,
squared redshift softens below sharp, three clocks
close, an absolute readout identifies the width, the
horizon threshold is exact, stable gains attain
every tolerance, and the deficit ratio cannot return the
width. Candidate only. -/
theorem capstone_local_clock_interface
    {deep shallow H sigma eps : Rat}
    (hshallow : 0 < shallow)
    (hH : 0 < H) (hs : 0 < sigma)
    (h : shallow < deep)
    (hr : 0 < rateSq deep H sigma)
    (hsharp : 0 < sharpRateSq deep)
    (heps : 0 < eps) :
    sharpRateSq deep < rateSq deep H sigma
      ∧ rateSq deep H sigma < rateSq shallow H sigma
      ∧ 1 < redshiftSq deep shallow H sigma
      ∧ redshiftSq deep shallow H sigma
        < sharpRateSq shallow / sharpRateSq deep
      ∧ (∀ thresholdDepth : Rat, 1 < thresholdDepth →
        0 < H * (thresholdDepth - 1) ∧
          (0 < rateSq thresholdDepth H sigma ↔ H * (thresholdDepth - 1) < sigma))
      ∧ recoveredSigma deep H
          (rateSq deep H sigma) = sigma
      ∧ (∃ n : Nat,
        absR (relaxIter (effDepth shallow H sigma)
            (1 / 2) (effDepth deep H sigma) n
          - effDepth shallow H sigma) < eps)
      ∧ (¬ ∃ f : Rat → Rat, ∀ u1 u2 H' s' : Rat,
        0 < u2 → 0 < H' → 0 ≤ s' →
        f ((1 - rateSq u1 H' s')
          / (1 - rateSq u2 H' s')) = s') := by
  refine ⟨rateSq_gt_sharp (by grind) hH hs,
    rateSq_anti_depth hH (by grind) h,
    redshiftSq_gt_one hH (by grind) h hr,
    redshiftSq_softened (by grind) (by grind) hH hs h
      hr hsharp,
    (fun _ hdepth => ⟨Rat.mul_pos hH (by grind), rateSq_pos_iff hH (by grind)⟩),
    recoveredSigma_rateSq (by grind) hH (by grind),
    deviation_tolerance (by grind) (by grind) heps,
    ratio_obstruction.1⟩
