/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.OfferBlockWalkLocalAuxPrice

/-!
# Helpers for `offerBlockWalk_local`: the walk of the alternative in a merged world

Source: Part V, Sections 9.3 and 9.5. With the occurrence shifts at the two ends (`EndShift`) and
the data on the walls
(`WallData`), the four nodes of the alternative of the merged world are those of the world, shifted,
and the walk of the
alternative of the merged world is `offerBody` of the merged alternative completion with all the
occurrence indices carried by
the shifts (`offerBlockWalk_eq`), hence is the walk of the world (`offerBody_merge`). Together with
`offerPrice_merge` this is the
deterministic content of `offerBlockWalk_local`.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CopyWindowLocal
  AhlbergHoffman.Strict.Improvement.LinkLocalityAux

namespace AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-- The walk of the alternative of the merged world is that of the world. -/
theorem offerBlockWalk_merge (π : RoadPair P g n) (L : ℕ) (φ : ℝ) (m : ℤ) (c : Fin 4) (I : Set
  Plane)
    (x y : World π.U BlockLabel) {κGP1 κWP1 κGO1 κGP2 κWP2 κGO2 : ℤ} {κw : ℤ → ℤ} (hL : 1 ≤ L)
    (hφ0 : 0 ≤ φ) (hφ1 : φ < 1)
    (hex : ∀ (j : ℤ) (i : Fin 2), ∃ z : ℤ, ((n : ℝ) • ((j : ℝ) • directionA g + φ • directionB g))
      i = z)
    (hE1 : EndShift π L φ m c I x y (pairEnds L m c).1 κGP1 κWP1 κGO1 κw)
    (hE2 : EndShift π L φ m c I x y (pairEnds L m c).2 κGP2 κWP2 κGO2 κw)
    (hD : WallData π L φ (pairEnds L m c).1 (pairEnds L m c).2 I (completionWorld π L (.offer m c)
      x)
      (completionWorld π L (.offer m c) y) κw)
    (htu : (pairEnds L m c).1 + 3 ≤ (pairEnds L m c).2) :
    offerBlockWalk π L φ m c (mergeWorld I x y) = offerBlockWalk π L φ m c x := by
  classical
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hwlo : winLo L ≤ -2 := by unfold winLo; linarith
  have hcO := CrossingCostLocalAux.completionWorld_mergeWorld π L (.offer m c) I x y
  rcases hnt : primaryNode π L φ (pairEnds L m c).1 x with _ | ⟨gt, wt⟩
  · have e1 : primaryNode π L φ (pairEnds L m c).1 (mergeWorld I x y) = none := by
      rw [hE1.node, hnt]; rfl
    simp [offerBlockWalk, hnt, e1]
  rcases hnu : primaryNode π L φ (pairEnds L m c).2 x with _ | ⟨gu, wu⟩
  · have e1 : primaryNode π L φ (pairEnds L m c).2 (mergeWorld I x y) = none := by
      rw [hE2.node, hnu]; rfl
    simp [offerBlockWalk, hnu, e1]
  rcases hnl : offerNode π L φ m c ((pairEnds L m c).1 + 1) x with _ | ⟨gl, wl⟩
  · have e1 : offerNode π L φ m c ((pairEnds L m c).1 + 1) (mergeWorld I x y) = none := by
      rw [hE1.node_succ, hnl]; rfl
    simp [offerBlockWalk, hnl, e1]
  rcases hnk : offerNode π L φ m c ((pairEnds L m c).2 - 1) x with _ | ⟨gk, wk⟩
  · have e1 : offerNode π L φ m c ((pairEnds L m c).2 - 1) (mergeWorld I x y) = none := by
      rw [hE2.node_pred, hnk]; rfl
    simp [offerBlockWalk, hnk, e1]
  have e1 : primaryNode π L φ (pairEnds L m c).1 (mergeWorld I x y) = some (gt + κGP1,
    wt + κWP1) := by
    rw [hE1.node, hnt]; rfl
  have e2 : primaryNode π L φ (pairEnds L m c).2 (mergeWorld I x y) = some (gu + κGP2,
    wu + κWP2) := by
    rw [hE2.node, hnu]; rfl
  have e3 : offerNode π L φ m c ((pairEnds L m c).1 + 1) (mergeWorld I x y) =
      some (gl + κGO1, wl + κw ((pairEnds L m c).1 + 1)) := by
    rw [hE1.node_succ, hnl]; rfl
  have e4 : offerNode π L φ m c ((pairEnds L m c).2 - 1) (mergeWorld I x y) =
      some (gk + κGO2, wk + κw ((pairEnds L m c).2 - 1)) := by
    rw [hE2.node_pred, hnk]; rfl
  have hwl := offerNode_clock π L φ m c x hφ0 hφ1 hex hnl
  have hwk := offerNode_clock π L φ m c x hφ0 hφ1 hex hnk
  rw [offerBlockWalk_eq π L φ m c (mergeWorld I x y) e1 e2 e3 e4, offerBlockWalk_eq π L φ m c x hnt
    hnu hnl hnk,
    hcO, hE1.floor_shift, hE2.floor_shift]
  have ea : gt + κGP1 + (⌊longShift π L (.offer m c) (pairEnds L m c).1 x⌋ + κGO1 - κGP1) =
      (gt + ⌊longShift π L (.offer m c) (pairEnds L m c).1 x⌋) + κGO1 := by ring
  have eb : gu + κGP2 + (⌊longShift π L (.offer m c) (pairEnds L m c).2 x⌋ + κGO2 - κGP2) =
      (gu + ⌊longShift π L (.offer m c) (pairEnds L m c).2 x⌋) + κGO2 := by ring
  rw [ea, eb]
  exact offerBody_merge hD htu hE1.windowG hE2.windowG (hE1.occ_succ gt wt gl wl hnt hnl)
    (hE2.occ_pred gu wu gk wk hnu hnk) (by linarith [hwl.1]) hwk.2

end AhlbergHoffman.Strict.Improvement.OfferBlockWalkLocalAux
