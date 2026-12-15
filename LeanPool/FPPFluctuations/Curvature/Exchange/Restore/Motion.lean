/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Basic
import Mathlib.Tactic.Linarith

/-! Motion on the removed hole pieces and on the replacement crossing. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- An upper budget for two pieces gives individual budgets when each has a lower bound. This
also controls their discarded total from below after short-segment estimates have been applied. -/
theorem restore_pair_budget {a b total lowerA lowerB : ℝ}
    (htotal : a + b ≤ total) (ha : -lowerA ≤ a) (hb : -lowerB ≤ b) :
    a ≤ total + lowerB ∧ b ≤ total + lowerA ∧ -(lowerA + lowerB) ≤ a + b := by
  exact ⟨by linarith only [htotal, hb], by linarith only [htotal, ha], by linarith only [ha, hb]⟩

/-- Add the motion bounds on the two ordinary pieces and the height displacement of the option.
The points at the hole faces therefore have nearby scaled heights even for a displaced option. -/
theorem restore_height_across_option {Y : Vertex 1 → ℝ} {a b c d : Vertex 1}
    {pre middle post : ℝ} (hpre : |Y b - Y a| ≤ pre)
    (hmid : |Y c - Y b| ≤ middle) (hpost : |Y d - Y c| ≤ post) :
    |Y d - Y a| ≤ pre + middle + post := by
  rw [abs_sub_comm] at hpre hmid hpost ⊢
  exact (abs_sub_le (Y a) (Y c) (Y d)).trans
    (add_le_add ((abs_sub_le (Y a) (Y b) (Y c)).trans (add_le_add hpre hmid)) hpost)

/-- The compactness motion estimate controls the crossing at its central cut. It also bounds the
radius-scale heights of all vertices once their times are bounded relative to the entry cut. -/
theorem restore_crossing_height {L : ℕ} {a c b y w : ℤ}
    (q : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (U Y : Vertex 1 → ℝ) (M E δ : ℝ)
    (hentry : |Y (cutSite L a y)| ≤ M)
    (htime : ∀ x ∈ q.support, |U x - U (cutSite L a y)| ≤ δ)
    (hmotion : ∀ i j : ℕ, i ≤ q.length → j ≤ q.length →
      |U (q.getVert j) - U (q.getVert i)| ≤ δ → |Y (q.getVert j) - Y (q.getVert i)| ≤ E) :
    (∀ x ∈ q.support, |Y x| ≤ M + E) ∧
    |Y (cutPoint L c q) - Y (cutSite L a y)| ≤ E := by
  have hm (x : Vertex 1) (hx : x ∈ q.support) : |Y x - Y (cutSite L a y)| ≤ E := by
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hx
    have ht := htime _ hx
    have ht' : |U (q.getVert j) - U (q.getVert 0)| ≤ δ := by
      simpa only [Walk.getVert_zero] using ht
    simpa only [Walk.getVert_zero] using hmotion 0 j (Nat.zero_le _) hj ht'
  refine ⟨fun x hx => ?_, hm _ ?_⟩
  · have hh := abs_sub_le (Y x) (Y (cutSite L a y)) 0
    simp only [sub_zero] at hh
    exact hh.trans (by simpa only [add_comm] using add_le_add (hm x hx) hentry)
  · exact Walk.getVert_mem_support _ _

end FPPCurvature
