/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Cuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import LeanPool.FPPFluctuations.Curvature.Marks.Defs.ApiRadii
import Mathlib.Tactic.Ring

/-! Exact grid cuts for the two witness anchors, the corrections and the retained bands. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At sufficiently large marked radii, all the fixed cuts of restoration lie on the layer grid. -/
theorem restore_mark_sixteenth (h₀ : ℝ) (hh₀ : 0 < h₀) (hh₀' : h₀ < 1 / 10000) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ r ∈ markRadii h₀ k, ∃ s : ℕ, 0 < s ∧ r = 16 * s * k ^ 19 := by
  obtain ⟨kd, hd⟩ := pow_dvd_of_mem_markRadii h₀ hh₀ hh₀' 4
  refine ⟨max 2 kd, ?_⟩
  intro k hk r hr
  obtain ⟨j, _, hj, _, _⟩ := (mem_markRadii_iff h₀ k r).mp hr
  have hn : (r : ℝ) = (2 ^ j : ℕ) * (k ^ 19 : ℕ) := by exact_mod_cast hj
  obtain ⟨s, hs⟩ := hd k (by omega) r hr 1 (Or.inl rfl) (2 ^ j) (by simpa only [one_mul] using
    hn.symm)
  have hs' : 0 < s := by
    have hj' : 0 < (2 : ℕ) ^ j := by positivity
    omega
  exact ⟨s, hs', by rw [hj, hs]; rfl⟩

/-- With the exact divisibility, the cut of a multiple of one sixteenth has no rounding loss. -/
theorem restore_grid_cut {L : ℕ} (hL : (0 : ℝ) < L)
    (o : Site) {r : ℝ} {s : ℕ} (hr : r = 16 * s * L) (j : ℤ) :
    scaledCut L r o ((j : ℝ) / 16) = (o.1 : ℤ) + j * s := by
  apply restore_scaledCut_eq_of_mul hL
  rw [hr, Int.cast_mul, Int.cast_natCast]
  ring

/-- The layer cut has its prescribed scaled time at any height. -/
theorem restore_time_cut {L d : ℕ} (o : Site) {r U : ℝ} (hr : 0 < r)
    {c y : ℤ} (hc : (((c - o.1 : ℤ) : ℝ) * L) = U * r) :
    scaledU (siteVertex L d o) r (cutSite L c y) = U := by
  rw [sep_scaledU_cutSite, hc, mul_div_cancel_right₀ _ hr.ne']

end FPPCurvature
