/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.AcousticRulerInterface.Basic

/-! # Acoustic ruler interface: obstructions and kill criteria

Ratios alone cannot return the width and a single angle cannot split ruler from width, both proved
as no-function obstructions. Kill criteria are exact impossibilities; mismatch kills the candidate
with no refit.

Candidate model only. Claims only what Lean proves.
No added numbers: every quantity is a declared
input variable or falls out of the known ruler
relation and the specified dynamics. No values
are assigned and no data is invented. Greg D.
Partin's C19 foundation is credited distinctly in
the card and formalization; Partin is not a
coauthor and no C19 result is used. Background:
Joseph Bolle, Zenodo DOI 10.5281/zenodo.24525538,
CC BY 4.0, distinct from this Apache-2.0 source.
Exact `Rat` throughout; no root or floating point.
-/

namespace LeanPool.AcousticRulerInterface

public section

theorem ratio_no_width : ¬ ∃ f : Rat → Rat,
    ∀ r sigma d1 d2 : Rat, 0 < r → 0 ≤ sigma →
      0 < d1 → 0 < d2 →
      f (angle r sigma d1 / angle r sigma d2) = sigma := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 1 1 2 (by grind) (by grind)
    (by grind) (by grind)
  have h2 := hf 1 2 1 2 (by grind) (by grind)
    (by grind) (by grind)
  rw [angle_ratio_dist (r := 1) (sigma := 1) (by decide) (by decide)] at h1
  rw [angle_ratio_dist (r := 1) (sigma := 2) (by decide) (by decide)] at h2
  grind

theorem single_angle_no_split : ¬ ∃ f : Rat → Rat,
    ∀ r sigma d : Rat, 0 < r → 0 ≤ sigma → 0 < d →
      f (angle r sigma d) = sigma := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 1 1 (by grind) (by grind) (by grind)
  have h2 := hf 2 0 1 (by grind) (by grind) (by grind)
  have e : angle 1 1 1 = angle 2 0 1 := by
    unfold angle; grind
  rw [e] at h1
  grind

theorem kill_wider_smaller {r s1 s2 d : Rat}
    (hd : 0 < d) (h : s1 < s2) :
    ¬ angle r s2 d ≤ angle r s1 d := by
  have := angle_mono_width (r := r) hd h
  grind

theorem kill_farther_larger {r sigma d1 d2 : Rat}
    (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1)
    (h : d1 < d2) :
    ¬ angle r sigma d1 ≤ angle r sigma d2 := by
  have := angle_anti_dist hr hs h1 h
  grind

theorem kill_ratio_off {r sigma d1 d2 : Rat}
    (hr : 0 < r) (hs : 0 ≤ sigma) (hne : d2 / d1 ≠ 1) :
    angle r sigma d1 / angle r sigma d2 ≠ 1 := by
  rw [angle_ratio_dist hr hs]
  exact hne

theorem kill_closure_off {r sigma d1 d2 d3 : Rat}
    (hr : 0 < r) (hs : 0 ≤ sigma) (h1 : 0 < d1)
    (h2 : 0 < d2) (h3 : 0 < d3) :
    ¬ (angle r sigma d1 / angle r sigma d2)
        * (angle r sigma d2 / angle r sigma d3)
        * (angle r sigma d3 / angle r sigma d1) ≠ 1 := by
  rw [angle_closure hr hs h1 h2 h3]
  grind

theorem kill_bias_reversed {r sigma d : Rat}
    (hr : 0 < r) (hs : 0 < sigma) (hd : 0 < d) :
    ¬ d ≤ inferredDist r sigma d := by
  have := inferredDist_lt hr hs hd
  grind

theorem kill_excess_off {r sigma d : Rat}
    (hd : 0 < d) (hs : 0 < sigma) :
    ¬ angle r sigma d ≤ sharpAngle r d := by
  have := angle_gt_sharp (r := r) hs hd
  grind

/-- Neither the ratio nor a single angle alone identifies the width across the stated inputs.
At a known positive distance, `angle_mul_dist` recovers the effective ruler, and `angle_trade`
shows that different ruler-width decompositions give the same angle at that distance. -/
theorem ratio_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ r sigma d1 d2 : Rat, 0 < r → 0 ≤ sigma → 0 < d1 → 0 < d2 → f (angle r
      sigma d1 / angle r sigma d2) = sigma) ∧ (¬ ∃ f : Rat → Rat, ∀ r sigma d : Rat, 0 < r → 0 ≤
      sigma → 0 < d → f (angle r sigma d) = sigma) := by
  exact ⟨ratio_no_width, single_angle_no_split⟩
/-- At fixed ruler and distance a larger width increases the angle. At fixed positive effective
ruler a greater positive distance decreases it. Strict excess and strict distance underestimate
require positive width, and the three positive-distance ratios close to one. -/
theorem falsification_kill_criteria {r sigma s1 s2 d d1 d2 d3 : Rat} (hr : 0 < r) (hs : 0 < sigma)
    (hd : 0 < d) (h1 : 0 < d1) (h2 : 0 < d2) (h3 : 0 < d3) (hwidth : s1 < s2) (hdist : d1 < d2) :
    ¬ angle r s2 d ≤ angle r s1 d ∧ ¬ angle r sigma d1 ≤ angle r sigma d2 ∧ ¬ d ≤ inferredDist r
      sigma d ∧ ¬ angle r sigma d ≤ sharpAngle r d ∧ (angle r sigma d1 / angle r sigma d2) * (angle
      r sigma d2 / angle r sigma d3) * (angle r sigma d3 / angle r sigma d1) = 1 := by
  exact ⟨kill_wider_smaller hd hwidth,
    kill_farther_larger hr (by grind) h1 hdist,
    kill_bias_reversed hr hs hd,
    kill_excess_off hd hs,
    angle_closure hr (by grind) h1 h2 h3⟩
/-- Main: capstone: excess, identification, distance bias. Candidate only. -/
theorem capstone_acoustic_ruler_interface {r sigma d : Rat} (hr : 0 < r) (hs : 0 < sigma) (hd : 0 <
    d) :
    sharpAngle r d < angle r sigma d ∧ angle r sigma d - sharpAngle r d = sigma / d ∧
      recoveredWidth r d (angle r sigma d) = sigma ∧ inferredDist r sigma d < d ∧ biasFrac r sigma
      < 1 := by
  exact ⟨angle_gt_sharp hs hd, angle_excess hd,
    recoveredWidth_angle hd, inferredDist_lt hr hs hd,
    bias_lt_one hr (by grind)⟩

end

end LeanPool.AcousticRulerInterface
