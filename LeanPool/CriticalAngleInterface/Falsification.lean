/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CriticalAngleInterface.Basic

/-! # Critical angle interface: obstructions and kill criteria

A single transmitted sine cannot split ratio, width,
and incident sine; the sine ratio cannot return
width; the critical sine cannot return ratio. Kill
criteria are exact: critical ratio, ratio closure,
recovered width constant across sines, margin
identity, feasibility threshold, elimination.
Mismatch kills, no refit. The capstone is a
conjunction of separate facts, not a single
equivalence; only its feasibility component is an
iff.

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

theorem degeneracy_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ r H sigma s : Rat,
        0 < r → 0 < H → 0 ≤ sigma → 0 < s
        → f (transSine r H sigma s) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ r H sigma s1 s2 : Rat,
          0 < r → 0 < H → 0 ≤ sigma → 0 < s1 → 0 < s2
          → f (transSine r H sigma s2
              / transSine r H sigma s1) = sigma)
      ∧ (¬ ∃ f : Rat → Rat, ∀ r H sigma : Rat,
          0 < r → 0 < H → 0 ≤ sigma
          → f (critSine r H sigma) = r)
      ∧ transSine 2 1 0 (1 / 4)
          = transSine 2 1 1 (1 / 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 2 1 0 (1 / 4) (by grind) (by grind)
      (by grind) (by grind)
    have h2 := hf 2 1 1 (1 / 2) (by grind) (by grind)
      (by grind) (by grind)
    have heq : transSine 2 1 0 (1 / 4)
        = transSine 2 1 1 (1 / 2) := by
      rw [transSine_eq, transSine_eq]
      grind
    rw [heq] at h1
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 2 1 0 (1 / 4) (1 / 2) (by grind) (by grind)
      (by grind) (by grind) (by grind)
    have h2 := hf 2 1 1 (1 / 4) (1 / 2) (by grind) (by grind)
      (by grind) (by grind) (by grind)
    have heq : transSine 2 1 0 (1 / 2)
          / transSine 2 1 0 (1 / 4)
        = transSine 2 1 1 (1 / 2)
          / transSine 2 1 1 (1 / 4) := by
      rw [transSine_ratio (by grind) (by grind) (by grind)
        (by grind : (0:Rat) < 1 / 4),
        transSine_ratio (by grind) (by grind) (by grind)
        (by grind : (0:Rat) < 1 / 4)]
    rw [heq] at h1
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 2 1 1 (by grind) (by grind) (by grind)
    have h2 := hf 1 1 0 (by grind) (by grind) (by grind)
    have heq : critSine 2 1 1 = critSine 1 1 0 := by
      simp only [critSine]
      grind
    rw [heq] at h1
    grind
  · rw [transSine_eq, transSine_eq]
    grind

theorem falsification_kill_criteria {r H sigma s1 s2 s3 : Rat}
    (hr : 0 < r) (hH : 0 < H) (hs : 0 < sigma)
    (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) :
    critSine r H sigma / sharpCrit r = (H + sigma) / H
      ∧ (transSine r H sigma s2 / transSine r H sigma s1)
          * (transSine r H sigma s3
              / transSine r H sigma s2)
          * (transSine r H sigma s1
              / transSine r H sigma s3) = 1
      ∧ recoveredWidth r H s1 (transSine r H sigma s1)
          = recoveredWidth r H s2 (transSine r H sigma s2)
      ∧ margin r H sigma s1
          = sharpMargin r s1 + r * s1 * hes H sigma
      ∧ (transSine r H sigma s1 ≤ 1
          ↔ s1 ≤ critSine r H sigma)
      ∧ (1 ≤ critSine r H sigma ↔ elimWidth H r ≤ sigma)
      ∧ sharpCrit r < critSine r H sigma := by
  refine ⟨critSine_ratio_sharp hr hH,
    transSine_closure hr hH (by grind) h1 h2 h3, ?_,
    margin_exact hr hH (by grind),
    feasible_iff hr hH (by grind),
    elim_iff hr hH (by grind),
    critSine_gt_sharp hr hH hs⟩
  rw [recoveredWidth_at hr hH (by grind) h1,
    recoveredWidth_at hr hH (by grind) h2]

theorem capstone_critical_angle_interface
    {r H sigma s : Rat} (hr : 1 < r) (hH : 0 < H)
    (hs : 0 < sigma) (hsin : 0 < s) (hsin1 : s ≤ 1) :
    transSine r H sigma s < sharpSine r s
      ∧ sharpCrit r < critSine r H sigma
      ∧ (transSine r H sigma s ≤ 1
          ↔ s ≤ critSine r H sigma)
      ∧ recoveredWidth r H s (transSine r H sigma s)
          = sigma
      ∧ (elimWidth H r ≤ sigma
          → transSine r H sigma s ≤ 1)
      ∧ margin r H sigma s
          = sharpMargin r s + r * s * hes H sigma := by
  refine ⟨transSine_lt_sharp (by grind) hH hs hsin,
    critSine_gt_sharp (by grind) hH hs,
    feasible_iff (by grind) hH (by grind),
    recoveredWidth_at (by grind) hH (by grind) hsin,
    fun h => all_transmit_of_elim (by grind) hH
      (by grind) h hsin1,
    margin_exact (by grind) hH (by grind)⟩
