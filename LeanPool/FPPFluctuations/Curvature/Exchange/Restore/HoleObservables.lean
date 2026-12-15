/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Observables
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Cuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transport
import Mathlib.Tactic.Linarith

/-! Read the restored center and the exact near-face height in the target statement's coordinates.
-/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- Convert the two hole-face heights into the coordinates of the statement. The new walk has
the exact translated entry height, and its center is within the allowed motion of both old faces. -/
theorem restore_hole_observables {L d m m' : ℕ} (μ : PtNorm 1) (t r h : ℝ)
    (o o' : Site) {κ : OptionKind} (W : OptionWalk L d m o.1 κ) (R : FullWalk L m')
    {s : ℕ} (hL : (0 : ℝ) < L) (hs : 0 < s) (hso : s ≤ o.1)
    (hsr : h * r = (s : ℝ) * L) {yn yp : ℤ}
    (hn : walkCutHeight L ((o.1 : ℤ) - s) W.pre = yn)
    (hp : walkCutHeight L ((o.1 : ℤ) + s) W.post = yp)
    (hrest : walkCutHeight L ((o'.1 : ℤ) - s) R.walk = yn + (o'.2 - o.2) * d)
    {A B E : ℝ} (hB : 0 ≤ B) (hE : A + B ≤ E) :
    let Y := scaledY μ t (siteVertex L d o) r
    let Y' := scaledY μ t (siteVertex L d o') r
    |Y' (cutPoint L o'.1 R.walk) -
      Y' (cutSite L ((o'.1 : ℤ) - s) (yn + (o'.2 - o.2) * d))| ≤ A →
    |Y (cutSite L ((o.1 : ℤ) + s) yp) - Y (cutSite L ((o.1 : ℤ) - s) yn)| ≤ B →
    walkCutHeight L ((o'.1 : ℤ) - ⌊h * r / L⌋₊) R.walk =
      W.cutHeight (o.1 - ⌊h * r / L⌋₊) + (o'.2 - o.2) * d ∧
    (∀ σ : ℤ, σ = 1 ∨ σ = -1 →
      |Y' (cutPoint L o'.1 R.walk) -
        Y (cutSite L ((o.1 : ℤ) + σ * ⌊h * r / L⌋₊)
          (W.cutHeight ((o.1 : ℤ) + σ * ⌊h * r / L⌋₊).toNat))| ≤ E) := by
  intro Y Y' hc hgap
  obtain ⟨hnear, hfar⟩ := restore_option_face_heights W hs hso
  rw [hn] at hnear
  rw [hp] at hfar
  have hfloor := (restore_hole_floor_cuts hL o hsr).1
  have hshift :
      Y' (cutSite L ((o'.1 : ℤ) - s) (yn + (o'.2 - o.2) * d)) =
        Y (cutSite L ((o.1 : ℤ) - s) yn) := by
    have hc : ((o.1 : ℤ) - s) + ((o'.1 : ℤ) - o.1) = (o'.1 : ℤ) - s := by omega
    rw [← hc, ← restore_shift_cutSite]
    exact (restore_scaled_coords_shift μ t r L d o o' _).2
  rw [hshift] at hc
  rw [hfloor]
  refine ⟨hnear.symm ▸ hrest, ?_⟩
  rintro σ (rfl | rfl)
  · simp only [one_mul, hfar]
    rw [abs_sub_comm] at hgap
    exact (abs_sub_le _ (Y (cutSite L ((o.1 : ℤ) - s) yn)) _).trans
      ((add_le_add hc hgap).trans hE)
  · have hs' : (o.1 : ℤ) + -1 * (s : ℤ) = (o.1 : ℤ) - s := by omega
    rw [hs', Int.toNat_sub, hnear]
    exact hc.trans (by linarith only [hE, hB])

end FPPCurvature
