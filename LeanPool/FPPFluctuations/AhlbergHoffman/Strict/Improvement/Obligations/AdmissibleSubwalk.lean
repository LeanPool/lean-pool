/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AdmissibleSubwalkAux

/-!
# A vertex-level slice of a walk is an admissible crossing

Source: Part V, Section 8.1 and (8.2) (the definition of an admissible crossing and of the link)
with Part V, Section 8.3 ("These are admissible links in `(links:definition)`").
Deterministic, for every world. The slice `γ[i, i']` of a lattice walk `γ` (vertex indices `i ≤ i'`)
whose end vertices are vertex occurrences `a` of the wall
`W_{j₀}` and `a'` of the wall `W_{j₀+1}` (phase `0`) is, after the (propositional) change of
endpoints, a walk `γ'` between the wall occurrences
(`copy` along `ha, ha'`) with support the slice, and it is an admissible crossing at row `kk` as
soon as its vertices satisfy the conditions of Part V, Section 8.1
(band `|y - y_k| ≤ b_band`, range `j₀ d - b_back ≤ u ≤ (j₀+1) d + b_back`, drawdown `u_{k'} ≥ u_k -
b_back`) — `IsAdmissibleCrossing` checks them at the vertices of its support
— and its tilted excess is `segmentExcess γ i i'` (a walk in a simple graph is determined by its
support; the cost and the displacement are those of the slice). The
conclusion is what `pieceCost_telescope` consumes. Also records the additivity `segmentExcess γ i
i'' = segmentExcess γ i i' + segmentExcess γ i' i''` used to sum the slices
of a piece (cost additivity over darts, linearity of `h`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- A slice of a walk with the stated vertex conditions is an admissible crossing between the wall
occurrences, with the excess of the slice
(Part V, (8.2) and Sections 8.1 and 8.3). -/
theorem admissibleSubwalk
    (P : Measure Config) [IsProbabilityMeasure P]
    (μ : PlaneNorm) (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n)
    (x : World π.U (Bool × ℤ)) (kk j₀ : ℤ) (a a' : ℤ) {s₁ : ℤ × ℤ} (γ : grid.Walk 0 s₁) (i i' : ℕ)
    (hii : i ≤ i') (hi' : i' < γ.support.length)
    (ha : (copyWalk π (gridRoad g n 0 (true, j₀)) x).val.1 a = γ.support.getD i 0)
    (ha' : (copyWalk π (gridRoad g n 0 (true, j₀ + 1)) x).val.1 a' = γ.support.getD i' 0)
    (hband : ∀ k, i ≤ k → k ≤ i' →
      |uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 1 - rowHeight g kk| ≤ bandWidth g ∧
      (j₀ : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤ uyCoord g ((1 / (n : ℝ)) • toPlane
      (γ.support.getD k 0)) 0 ∧
      uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 ≤
        ((j₀ : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance g)
    (hdraw : ∀ k k', i ≤ k → k ≤ k' → k' ≤ i' →
      uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k 0)) 0 - backAllowance g ≤
        uyCoord g ((1 / (n : ℝ)) • toPlane (γ.support.getD k' 0)) 0) :
    (∃ γ' : grid.Walk ((copyWalk π (gridRoad g n 0 (true, j₀)) x).val.1 a)
        ((copyWalk π (gridRoad g n 0 (true, j₀ + 1)) x).val.1 a'),
      γ'.support = (γ.support.drop i).take (i' - i + 1) ∧ IsAdmissibleCrossing g n 0 j₀ kk γ' ∧
        walkExcess f.h n x.1 γ' = segmentExcess f.h n x.1 γ i i') ∧
    (∀ i'', i' ≤ i'' → i'' < γ.support.length →
      segmentExcess f.h n x.1 γ i i'' = segmentExcess f.h n x.1 γ i i' + segmentExcess f.h n x.1 γ
      i' i'') := by
  refine ⟨?_, ?_⟩
  · obtain ⟨γ', hs, hd⟩ := AdmissibleSubwalkAux.slice_exists γ i i' hii hi' _ _ ha ha'
    refine ⟨γ', hs, AdmissibleSubwalkAux.isAdmissibleCrossing_of_support g n 0 j₀ kk γ γ' i i' hii
    hi' hs
      hband hdraw, ?_⟩
    unfold walkExcess segmentExcess
    rw [AdmissibleSubwalkAux.walkCost_eq_segmentCost x.1 γ i i' γ' hd, ha, ha']
  · intro i'' h1 _
    exact AdmissibleSubwalkAux.segmentExcess_add f.h n x.1 γ i i' i'' hii h1

end AhlbergHoffman.Strict.Improvement
