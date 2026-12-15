/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YMain.PairLift
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Sample
import LeanPool.FPPFluctuations.Curvature.Found.Change.Basic

/-! Extend each channel-list entry to the same support for its row and sample. -/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace FPPCurvature

open CurvatureVariance

/-- All candidates in a row can use a common declared support while still changing only their
individual box edges. -/
theorem yMain_lift_row_change (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (g : Bool) (a : Vertex 1) {V S : Set (Edge 1)} (hVS : V ⊆ S) {C : ℝ≥0∞}
    (T : LocalChange (fun _ : Edge 1 => F) V C) (hdec : T.IsDecreasing)
    (hread : T.ReadsOutside Vᶜ) :
    ∃ U : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1)
        ((fun x => (g, (WeightKind.primary, edgeShift a x))) '' S) C,
      U.IsDecreasing ∧ U.ReadsOutside ((fun x => (g, (WeightKind.primary, edgeShift a x))) '' S)ᶜ ∧
      (∀ q c, c ∉ (fun x => (g, (WeightKind.primary, edgeShift a x))) '' V → U.toFun q c = q.1 c) ∧
      ∀ (q : PairSample × Fresh) (x : Edge 1),
        U.toFun q (g, (WeightKind.primary, edgeShift a x)) =
          T.toFun (fun y => q.1 (g, (WeightKind.primary, edgeShift a y)), q.2) x := by
  let embed (x : Edge 1) : Bool × RCoord := (g, (WeightKind.primary, edgeShift a x))
  obtain ⟨U, hU, hUd, hUr⟩ :=
    exists_pairLift_localChange F (fun c : Bool × RCoord => coordLaw F c.2.1) g a (fun _ => rfl) T
  have hsub : embed '' V ⊆ embed '' S := image_mono hVS
  refine ⟨U.mono hsub, hUd hdec, ?_, U.apply_of_notMem, hU⟩
  intro q q' hf he x hx
  by_cases hv : x ∈ embed '' V
  · exact hUr hread q q' hf (fun y hy => he y (not_not_intro (hsub (not_not.mp hy)))) x hv
  · exact (U.apply_of_notMem q x hv).trans
      ((he x (not_not_intro hx)).trans (U.apply_of_notMem q' x hv).symm)

end FPPCurvature
