/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks

/-! Exact coordinate transport at corresponding cuts. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Translating a cut site adds the site offsets to its cut index and height. Both scaled
coordinates are invariant under these substitutions. -/
theorem restore_cut_coords_shift {L d : ℕ} (μ : PtNorm 1) (t r : ℝ) (o o' : Site) (i y : ℤ) :
    let k : ℤ := (o'.1 : ℤ) - o.1
    let w : ℤ := (o'.2 - o.2) * d
    scaledU (siteVertex L d o') r (cutSite L (i + k) (y + w)) =
      scaledU (siteVertex L d o) r (cutSite L i y) ∧
    scaledY μ t (siteVertex L d o') r (cutSite L (i + k) (y + w)) =
      scaledY μ t (siteVertex L d o) r (cutSite L i y) := by
  intro k w
  rw [← restore_shift_cutSite]
  exact restore_scaled_coords_shift μ t r L d o o' _

/-- Scaled time at a cut is independent of height. -/
theorem restore_cut_time_height_irrel {L d : ℕ} (o : Site) (r : ℝ) (i y z : ℤ) :
    scaledU (siteVertex L d o) r (cutSite L i y) =
      scaledU (siteVertex L d o) r (cutSite L i z) := by
  rw [sep_scaledU_cutSite, sep_scaledU_cutSite]

end FPPCurvature
