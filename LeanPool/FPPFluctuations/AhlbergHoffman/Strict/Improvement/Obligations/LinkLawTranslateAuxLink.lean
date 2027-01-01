/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslateAuxWalk

/-!
# The link at corresponding copies (helpers for `link_law_translate`)

If the two walls of the link at the phase `φ`, column `j` and row `k` in the world `x` correspond
(`CopyCorr`) to the
two walls of the link at the phase `φ'`, column `j'` and row `k'` in the world `y` by one
translation `W`, with the
shifts of the wall centers matching and the band and the abscissa range of admissible crossings
moving along, then the
two links are equal (`link_eq_of_corr`): reindex the occurrences by the occurrence shifts and the
crossings by the
translation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

theorem link_eq_of_corr (π : RoadPair P g n) (φ φ' : ℝ) (j j' k k' : ℤ)
    (x y : World π.U (Bool × ℤ)) (W : ℤ × ℤ) (k0 k1 r : ℤ)
    (h0 : CopyCorr π (gridRoad g n φ (true, j)) (gridRoad g n φ' (true, j')) x y k0 r W)
    (h1 : CopyCorr π (gridRoad g n φ (true, j + 1)) (gridRoad g n φ' (true, j' + 1)) x y k1 r W)
    (hr0 : rowHeight g k - (j : ℝ) * (g.s : ℝ) - φ = (rowHeight g k' - (j' : ℝ) * (g.s : ℝ) - φ') +
      r)
    (hr1 : rowHeight g k - ((j + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ =
      (rowHeight g k' - ((j' + 1 : ℤ) : ℝ) * (g.s : ℝ) - φ') + r)
    (hj : (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - uyCoord g ((1 / (n : ℝ)) • toPlane W) 0 =
      (j' : ℝ) * (1 - (g.s : ℝ) ^ 2))
    (hk : rowHeight g k - uyCoord g ((1 / (n : ℝ)) • toPlane W) 1 = rowHeight g k') :
    link π φ j k x = link π φ' j' k' y := by
  have hwc0 : wallCenter π φ j k x = wallCenter π φ' j' k' y + k0 := by
    unfold wallCenter
    rw [hr0]
    exact copyCut_corr h0.toWalkCorr _
  have hwc1 : wallCenter π φ (j + 1) k x = wallCenter π φ' (j' + 1) k' y + k1 := by
    unfold wallCenter
    rw [hr1]
    exact copyCut_corr h1.toWalkCorr _
  have hF : ∀ a a' : ℤ,
      (⨅ (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 (a + k0))
          ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 (a' + k1)))
        (_ : IsAdmissibleCrossing g n φ j k γ), (linkCost π φ j k x (a + k0) (a' + k1) γ : EReal)) =
      ⨅ (γ : grid.Walk ((copyWalk π (gridRoad g n φ' (true, j')) y).val.1 a)
          ((copyWalk π (gridRoad g n φ' (true, j' + 1)) y).val.1 a'))
        (_ : IsAdmissibleCrossing g n φ' j' k' γ), (linkCost π φ' j' k' y a a' γ : EReal) := by
    intro a a'
    have hu : Bridge.shiftIso W ((copyWalk π (gridRoad g n φ' (true, j')) y).val.1 a) =
        (copyWalk π (gridRoad g n φ (true, j)) x).val.1 (a + k0) := (h0.walk.1 a).symm
    have hv : Bridge.shiftIso W ((copyWalk π (gridRoad g n φ' (true, j' + 1)) y).val.1 a') =
        (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 (a' + k1) := (h1.walk.1 a').symm
    refine iInf_shiftWalk W hu hv _ _ (fun γ => linkCost π φ j k x (a + k0) (a' + k1) γ)
      (fun γ => linkCost π φ' j' k' y a a' γ) (fun γ => ?_) (fun γ => ?_)
    · exact isAdmissibleCrossing_shiftWalk g n φ φ' j j' k k' W hu hv γ hj hk
    · unfold linkCost
      rw [walkExcess_shiftWalk, ← h0.weights, hwc0, hwc1, Int.cast_add, Int.cast_add,
        correctedCost_corr h0, correctedCost_corr h1, gaugeAt_corr h0, gaugeAt_corr h1]
  unfold link
  calc (⨅ (a : ℤ) (a' : ℤ)
        (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a)
          ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a'))
        (_ : IsAdmissibleCrossing g n φ j k γ), (linkCost π φ j k x a a' γ : EReal))
      = ⨅ (a : ℤ) (a' : ℤ),
        ⨅ (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 (a + k0))
          ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 (a' + k1)))
        (_ : IsAdmissibleCrossing g n φ j k γ), (linkCost π φ j k x (a + k0) (a' + k1) γ : EReal)
          := by
        refine ((Equiv.addRight k0).iInf_comp (g := fun a : ℤ => ⨅ (a' : ℤ)
          (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 a)
            ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a'))
          (_ : IsAdmissibleCrossing g n φ j k γ), (linkCost π φ j k x a a' γ : EReal))).symm.trans
            ?_
        refine iInf_congr fun a => ?_
        exact ((Equiv.addRight k1).iInf_comp (g := fun a' : ℤ =>
          ⨅ (γ : grid.Walk ((copyWalk π (gridRoad g n φ (true, j)) x).val.1 (a + k0))
            ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a'))
          (_ : IsAdmissibleCrossing g n φ j k γ), (linkCost π φ j k x (a + k0) a' γ : EReal))).symm
    _ = _ := by
        refine iInf_congr fun a => iInf_congr fun a' => ?_
        exact hF a a'

end AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
