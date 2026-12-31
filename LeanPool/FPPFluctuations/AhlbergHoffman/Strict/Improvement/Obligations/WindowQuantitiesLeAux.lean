/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Network
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Defect
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectPathwise
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLeAuxAux

/-!
# Pathwise bound of the corrected costs and switch gauges by the auxiliary sum

Source: Part V, Section 4.3 ("For its expectation, compare with an auxiliary sum over the finitely
many relevant periods and
anchors: include `|C_i|`, the defects `D(i, i+1)`, and the absolute increment discrepancies in Part
V, (4.4). At a switch
the two values of the same potential `P` refer to the same physical vertex and cancel. Equations
Part V, (4.8) and
Part V, (4.9) therefore bound `U` by a constant times this auxiliary sum"). Fix finitely many copies
`S` with windows
`[lo c, hi c]`. Let `A x = 2 ∑_{c, i} (|C_{c,i}| + D_{c,i}) + ∑_{c, i, c', i'} |ψ_{c',i'} - ψ_{c,i}
- (P_{c',i'} - P_{c,i})|` over the marked levels
`i ∈ [⌊lo c⌋, ⌊hi c⌋]` (`C` the `periodSlope`, `D` the period defect `occurrenceDefect` from the cut
`i` to the cut `i + 1`, `P` the
potentials at the cuts, `toReal`). Almost surely: (1) `|correctedCost π c x u u'| ≤ A x` for all
occurrences `u, u'` of `c` with levels in its
window (the corrected cost is `∫_t^{t'} C_{⌊τ⌋} dτ` by `gauge_interpolation` (a), additivity of the
signed excess, so it is at most the
sum of the `|C_i|`); (2) `|gaugeAt c u - gaugeAt c' u'| ≤ A x` for occurrences with levels in the
windows and the same walk point (the
occurrence potentials agree at a common point of two edge occurrences, an affine interpolation, so
by `gauge_interpolation` (b) the difference is
`|Δ| + D + D' + |C| + |C'|`, with `0 ≤ D(cut i, u) ≤ D(cut i, cut (i + 1))` by
`coveringDefect_pathwise`).
Used by `costBounds`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Pathwise bounds of the corrected costs and of the gauge differences at common points by the
auxiliary sum (Part V, Section 4.3).
-/
theorem windowQuantities_le_aux
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) :
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type} (S : Finset (RoadCopy Λ))
      (lo hi : RoadCopy Λ → ℝ),
      letI := worldMeasurableSpace π.U Λ
      let A : World π.U Λ → ℝ≥0∞ := fun x =>
        2 * ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋,
            (ENNReal.ofReal |periodSlope π c x i| +
              ENNReal.ofReal (occurrenceDefect f.h n x.1 (copyWalk π c x) (copyCut π c x i)
                (copyCut π c x (i + 1)))) +
          ∑ c ∈ S, ∑ i ∈ Finset.Icc ⌊lo c⌋ ⌊hi c⌋, ∑ c' ∈ S, ∑ i' ∈ Finset.Icc ⌊lo c'⌋ ⌊hi c'⌋,
            ENNReal.ofReal |markedGauge π c' x i' - markedGauge π c x i -
              ((occurrencePotential f.h n x.1 (copyWalk π c' x) (copyCut π c' x i')).toReal -
                (occurrencePotential f.h n x.1 (copyWalk π c x) (copyCut π c x i)).toReal)|
      ∀ᵐ x ∂(worldLaw P π.U Λ),
        (∀ c ∈ S, ∀ u u' : ℝ,
          lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
          lo c ≤ (copyWalk π c x).val.2 u' → (copyWalk π c x).val.2 u' ≤ hi c →
          ENNReal.ofReal |correctedCost π c x u u'| ≤ A x) ∧
        (∀ c ∈ S, ∀ c' ∈ S, ∀ u u' : ℝ,
          lo c ≤ (copyWalk π c x).val.2 u → (copyWalk π c x).val.2 u ≤ hi c →
          lo c' ≤ (copyWalk π c' x).val.2 u' → (copyWalk π c' x).val.2 u' ≤ hi c' →
          walkPoint (copyWalk π c x) u = walkPoint (copyWalk π c' x) u' →
          ENNReal.ofReal |gaugeAt π c x u - gaugeAt π c' x u'| ≤ A x) := by
  refine ⟨1, fun n _ π Λ S lo hi => ?_⟩
  intro A
  have hcov := WindowQuantitiesLeAuxAux.ae_world P π.U Λ
    (Q := WindowQuantitiesLeAuxAux.Covering f.h n)
    (coveringDefect_pathwise P F hPF p hp hMoment hAtom μ hμ f n)
  filter_upwards [hcov] with x hx
  have hA : A x = ENNReal.ofReal (WindowQuantitiesLeAuxAux.Areal π S lo hi x) :=
    WindowQuantitiesLeAuxAux.ennreal_sum_eq S (fun c => Finset.Icc ⌊lo c⌋ ⌊hi c⌋)
      (fun c i => periodSlope π c x i) (fun c i => WindowQuantitiesLeAuxAux.periodDefect π c x i)
      (fun c i c' i' => WindowQuantitiesLeAuxAux.gaugeGap π c c' x i i')
      (fun c i => hx.defect_nonneg _ i)
  refine ⟨fun c hc u u' h1 h2 h3 h4 => ?_, fun c hc c' hc' u u' h1 h2 h3 h4 hpt => ?_⟩
  · rw [hA]
    exact ENNReal.ofReal_le_ofReal (WindowQuantitiesLeAuxAux.cost_le hx hc h1 h2 h3 h4)
  · rw [hA]
    exact ENNReal.ofReal_le_ofReal
      (WindowQuantitiesLeAuxAux.gauge_diff_le hx hc hc' h1 h2 h3 h4 hpt)

end AhlbergHoffman.Strict.Improvement
