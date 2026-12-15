/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutTimes
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutGeometry

/-! Exact times of the trim, correction and hole cuts in either sample's coordinates. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- All fixed cuts preserve their scaled times under translation to the original sample. -/
theorem restore_frame_cut_times {L d : ℕ} (hL : (0 : ℝ) < L) (o o' : Site)
    {r h : ℝ} (hr : 0 < r) {s : ℕ} (hgrid : r = 16 * s * L)
    {σ : ℤ} (hσ : h * r = (σ : ℝ) * L) :
    let kt : ℤ := (o'.1 : ℤ) - o.1
    let U := scaledU (siteVertex L d o') r
    (∀ y : ℤ, U (cutSite L (scaledCut L r o (-1 / 2) + kt) y) = -1 / 2) ∧
    (∀ y : ℤ, U (cutSite L (scaledCut L r o (-7 / 16) + kt) y) = -7 / 16) ∧
    (∀ y : ℤ, U (cutSite L ((o.1 : ℤ) - σ + kt) y) = -h) ∧
    (∀ y : ℤ, U (cutSite L ((o.1 : ℤ) + σ + kt) y) = h) ∧
    (∀ y : ℤ, U (cutSite L (scaledCut L r o (1 / 8) + kt) y) = 1 / 8) ∧
    (∀ y : ℤ, U (cutSite L (scaledCut L r o (7 / 16) + kt) y) = 7 / 16) ∧
    (∀ y : ℤ, U (cutSite L (scaledCut L r o (1 / 2) + kt) y) = 1 / 2) := by
  intro kt U
  have hgrid' (j y : ℤ) :
      U (cutSite L (scaledCut L r o ((j : ℝ) / 16) + kt) y) = (j : ℝ) / 16 := by
    change scaledU (siteVertex L d o') r (cutSite L (scaledCut L r o ((j : ℝ) / 16) + kt) y) = _
    rw [restore_scaledCut_shift]
    exact restore_time_grid_cut hL o' hr hgrid j y
  have hholes (y : ℤ) := restore_time_hole_faces (d := d) o' hr hσ y
  have hn : (o.1 : ℤ) - σ + kt = (o'.1 : ℤ) - σ := by dsimp [kt]; omega
  have hp : (o.1 : ℤ) + σ + kt = (o'.1 : ℤ) + σ := by dsimp [kt]; omega
  exact ⟨fun y => by simpa only [show ((-8 : ℤ) : ℝ) / 16 = -1 / 2 by norm_num] using hgrid' (-8) y,
    fun y => by simpa only [show ((-7 : ℤ) : ℝ) / 16 = -7 / 16 by norm_num] using hgrid' (-7) y,
    fun y => hn ▸ (hholes y).1, fun y => hp ▸ (hholes y).2,
    fun y => by simpa only [show ((2 : ℤ) : ℝ) / 16 = 1 / 8 by norm_num] using hgrid' 2 y,
    fun y => by simpa only [show ((7 : ℤ) : ℝ) / 16 = 7 / 16 by norm_num] using hgrid' 7 y,
    fun y => by simpa only [show ((8 : ℤ) : ℝ) / 16 = 1 / 2 by norm_num] using hgrid' 8 y⟩

end FPPCurvature
