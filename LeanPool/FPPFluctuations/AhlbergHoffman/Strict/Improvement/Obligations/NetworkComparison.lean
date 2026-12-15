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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Swap
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingVertexSpec
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectPathwise
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CoveringDefectMean
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.NetworkComparisonAux

/-!
# Signed trips through a crossing

Source: Part V, Lemma 4.1 (third sentence) and Part V, Section 4.1 (second half of the proof).
Marked cuts `i` of an `A`-copy and `i'`
of a `B`-copy at nominal distance at most `ρ` from the crossing `o` of their nominal lines are
joined by the signed
trip along the `A`-copy from its cut `i` to the canonical common vertex and then along the `B`-copy
to its cut `i'`.
Its `L¹` distance to the increment `P(Y) - P(X)` of the potential is at most `C β`, `C` depending on
`ρ` only (not on the
geometry in the initial neighborhood nor on `s`).
When `crossingVertex = none` the integrand uses the convention `0`; that event is null by
`crossingVertex_spec`.
The labels of the two copies are arbitrary (the proof only uses the defect bounds of each road
separately); the case
of equal labels is needed for the anchor offset `m_B` in `gaugeTail` (both anchors live in the
one-label world).
Uses `crossingVertex_spec`, `coveringDefect_pathwise`, `coveringDefect_mean`, and, through
them, `potential_integrable` and `prepare_law`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The signed trip through the canonical crossing vertex differs from the potential increment by
`O(β)` in `L¹`
(Part V, Lemma 4.1 and Section 4.1). Uniform over the initial direction neighborhoods (Part V,
  Section 3.2) and in `s` (Part V, Section 4: coordinate
conversions uniform for `0 < s < 1/4`; used by `periodSlope_mean`, Part V, Section 8.1,
  and by `costBounds`, `gaugeTail` for every `s`). -/
theorem networkComparison
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ρ : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ g : RoadGeometry f, NearFaceEndpoints δ₀ g →
    ∃ N : ℕ+, ∀ n : ℕ+, N ≤ n → ∀ π : RoadPair P g n, ∀ {Λ : Type}
      (cA cB : RoadCopy Λ) (o : Plane) (i i' : ℤ),
      cA.isB = false → cB.isB = true →
      (∃ t : ℝ, copyNominal g n cA t = o) → (∃ t : ℝ, copyNominal g n cB t = o) →
      |(i : ℝ) - copyParameterAt g n cA o| ≤ ρ → |(i' : ℝ) - copyParameterAt g n cB o| ≤ ρ →
      letI := worldMeasurableSpace π.U Λ
      ∫⁻ x, ENNReal.ofReal
          |(Option.elim (crossingVertex π cA cB o x) 0 fun k =>
              signedExcess f.h n x.1 (copyWalk π cA x) (copyCut π cA x i) (k.1 : ℝ) +
                signedExcess f.h n x.1 (copyWalk π cB x) (k.2 : ℝ) (copyCut π cB x i')) -
            ((occurrencePotential f.h n x.1 (copyWalk π cB x) (copyCut π cB x i')).toReal -
              (occurrencePotential f.h n x.1 (copyWalk π cA x) (copyCut π cA x i)).toReal)|
          ∂(worldLaw P π.U Λ) ≤
        ENNReal.ofReal (C * π.value) := by
  refine ⟨1, one_pos, fun ρ => ⟨4 * max ρ 0 + 8, by positivity, fun g _ => ?_⟩⟩
  obtain ⟨N, hN⟩ := crossingVertex_spec P F hPF p hp hMoment hAtom μ hμ f g
  refine ⟨N, fun n hn π Λ cA cB o i i' hcA hcB hoA hoB hiA hiB => ?_⟩
  let := worldMeasurableSpace π.U Λ
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hiA
  have hspec := hN n hn π cA cB o hcA hcB hoA hoB
  have hpath := coveringDefect_pathwise P F hPF p hp hMoment hAtom μ hμ f n
  refine (NetworkComparisonAux.main_bound π cA cB o i i' ρ (π.value - 1) hiA hiB hspec hpath
    (fun j => coveringDefect_mean P F hPF p hp hMoment hAtom μ hμ f g n π cA j (j + 1) (by omega))
    (fun j => coveringDefect_mean P F hPF p hp hMoment hAtom μ hμ f g n π cB j (j + 1)
      (by omega))).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [max_eq_left hρ]
  nlinarith only [hρ]

end AhlbergHoffman.Strict.Improvement
