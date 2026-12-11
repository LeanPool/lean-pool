/-
Copyright (c) 2026 Yimin Zhong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yimin Zhong
-/

/-
Modified by Lean Pool for the port and certificate replay.
-/

module

public import LeanPool.BlaschkeLebesgue.Certificates.Generated.ShortHullSuite
public import LeanPool.BlaschkeLebesgue.Certificates.Generated.PairChordCertificate

/-! # The three-dimensional constant-width volume bound

The small-radius radial estimate and the large-radius clipped-hull estimate meet
at the same cutoff. Bilinear interpolation bounds the completion integral throughout
each rectangle in the total deficit and its proportion.
-/

public noncomputable section

namespace BlaschkeLebesgue

/-- The full geometric target, discharged by the finite kernel certificates. -/
theorem constantWidthVolumeBound : ConstantWidthVolumeBound :=
  Certificates.CompletionBudget.volume_bound_of_hull_budget
    (Certificates.ShortHull.hull_budget Certificates.ShortHull.allEdges
      Certificates.ShortHull.allBaselines Certificates.ShortHull.allRadii)
    (fun _ _ ha hb hab ↦ Certificates.PairChord.Cover.pairLower
      Certificates.PairChord.Cover.quadratures ha hb hab)

/-- Every convex body of constant width `w>0` in Euclidean three-space has
Lebesgue volume strictly greater than `0.4144*w^3`. -/
theorem constantWidth_volume_gt (K : ConvexBody Space)
    (hinterior : (interior (K : Set Space)).Nonempty) (w : ℝ) (hw : 0 < w)
    (hwidth : HasConstantWidth K w) : (259 / 625 : ℝ) * w ^ 3 < bodyVolume K :=
  constantWidthVolumeBound K hinterior w hw hwidth

end BlaschkeLebesgue
