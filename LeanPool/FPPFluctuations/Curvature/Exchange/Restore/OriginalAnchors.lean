/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.CutGeometry
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks

/-! The two restored witness heights at the translated trim cuts. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- At a trim cut in the original sample, the witness height agrees with its scaled row target. -/
theorem restore_shifted_witness_cut {L d : ℕ} (hL : 1 ≤ L)
    (μ : PtNorm 1) (t r u : ℝ) (hr : 0 < r) (o o' : Site) (pr : LayerProblem)
    (π : Cls → FullWalk L pr.m) (J : Cls)
    (hleft : 8 * r ≤ (o'.1 : ℝ) * L) (hright : (o'.1 : ℝ) * L + 8 * r ≤ (pr.m : ℝ) * L) :
    let a := scaledCut L r o u + ((o'.1 : ℤ) - o.1)
    |scaledU (siteVertex L d o') r (cutSite L a 0)| ≤ 8 →
    0 ≤ a ∧ a ≤ pr.m ∧
    scaledY μ t (siteVertex L d o') r (cutSite L a (walkCutHeight L a (π J).walk)) =
      witY μ t L d pr o' r π J (scaledCut L r o' u) := by
  intro a hu
  have ha := sep_cut_in_problem hL o' hr hleft hright (c := a)
    (by rwa [← sep_scaledU_cutSite (d := d) o' r a 0])
  refine ⟨ha.1, ha.2, ?_⟩
  have hshift : a = scaledCut L r o' u := restore_scaledCut_shift L r u o o'
  rw [← hshift, witY, sep_cutPoint_eq hL _ ha.1 ha.2]

end FPPCurvature
