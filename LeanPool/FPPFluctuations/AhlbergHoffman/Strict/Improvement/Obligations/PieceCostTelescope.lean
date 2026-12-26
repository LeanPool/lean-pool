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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Links
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.PieceCostTelescopeAux

/-!
# Telescoping piece costs against links

Source: Part V, Section 8.3: "For `i ∈ 𝒢`, let `γ_{i,ν}` be its consecutive physical subpaths from
the decomposition at first
meetings. Intermediate center arms cancel, including across the retained terminal subpath, and give
`β c_i^cost = ∑_{ν=0}^{q_i - 1} L_{v_i + ν, k_i}(γ_{i,ν}) ≥ ∑_{ν} X_{v_i+ν, k_i}`. This proves
(8.11)."
Deterministic, for EVERY world. Data: the first wall index `j₀` (= `v_i`), the row `k`, the number
`q ≥ 1` of subpaths, vertex occurrences
`a ν` (on `W_{j₀+ν}`) and `a' ν` (on `W_{j₀+ν+1}`) and walks `γ ν` between them, consecutive
subpaths sharing one wall occurrence
(`a (ν+1) = a' ν`, "at each intermediate meeting use one occurrence of that wall for both adjoining
subpaths"). With the datum for the
cut at `a 0` the row center `c_{j₀,k}` and for the final cut the row center `c_{j₀+q,k}`
(`wallCenter`) the sum of the link costs is
`C_{j₀}(c_{j₀,k}, a 0) + ∑_ν Q_n(γ ν) - ψ_{j₀+q}(a'(q-1)) + ψ_{j₀}(a 0) + C_{j₀+q}(a'(q-1),
c_{j₀+q,k})`, which is `β c_i^cost` of
(8.7) for the piece `γ_i = γ_{i,0} ⋯ γ_{i,q-1}` (cost additivity of `Q_n` over concatenation); this
is the first conclusion.
The second says that, when every `γ ν` is an admissible crossing at row `k` (the geometric content
of Part V, Section 8.3, a hypothesis here), the sum
of the `link`s is at most this number (`link_le_linkCost`).
Uses additivity of the signed excess (`signedExcess`, `forwardExcess`,
`Roads.fractionalOccurrenceCost` additive over consecutive intervals,
`h` linear) and `signedExcess u u = 0`; `link_le_linkCost` (`Core/Links.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The sum of the link costs of the subpaths of a piece telescopes to the corrected cost of the
piece, which dominates the sum
of its links (Part V, Section 8.3). -/
theorem pieceCost_telescope
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0)
    (_hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (n : ℕ+) (π : RoadPair P g n) (φ : ℝ) (k j₀ : ℤ) (q : ℕ)
    (hq : 1 ≤ q) (x : World π.U (Bool × ℤ)) (a a' : ℕ → ℤ)
    (γ : ∀ ν : ℕ, grid.Walk ((copyWalk π (gridRoad g n φ (true, j₀ + (ν : ℤ))) x).val.1 (a ν))
      ((copyWalk π (gridRoad g n φ (true, j₀ + (ν : ℤ) + 1)) x).val.1 (a' ν)))
    (hjoin : ∀ ν, ν + 1 < q → a (ν + 1) = a' ν) :
    (∑ ν ∈ Finset.range q, linkCost π φ (j₀ + (ν : ℤ)) k x (a ν) (a' ν) (γ ν) =
      correctedCost π (gridRoad g n φ (true, j₀)) x (wallCenter π φ j₀ k x) (a 0 : ℝ) +
        ∑ ν ∈ Finset.range q, walkExcess f.h n x.1 (γ ν) -
        gaugeAt π (gridRoad g n φ (true, j₀ + (q : ℤ))) x (a' (q - 1) : ℝ) +
        gaugeAt π (gridRoad g n φ (true, j₀)) x (a 0 : ℝ) +
        correctedCost π (gridRoad g n φ (true, j₀ + (q : ℤ))) x (a' (q - 1) : ℝ)
          (wallCenter π φ (j₀ + (q : ℤ)) k x)) ∧
    ((∀ ν < q, IsAdmissibleCrossing g n φ (j₀ + (ν : ℤ)) k (γ ν)) →
      (∑ ν ∈ Finset.range q, link π φ (j₀ + (ν : ℤ)) k x : EReal) ≤
        ((correctedCost π (gridRoad g n φ (true, j₀)) x (wallCenter π φ j₀ k x) (a 0 : ℝ) +
          ∑ ν ∈ Finset.range q, walkExcess f.h n x.1 (γ ν) -
          gaugeAt π (gridRoad g n φ (true, j₀ + (q : ℤ))) x (a' (q - 1) : ℝ) +
          gaugeAt π (gridRoad g n φ (true, j₀)) x (a 0 : ℝ) +
          correctedCost π (gridRoad g n φ (true, j₀ + (q : ℤ))) x (a' (q - 1) : ℝ)
            (wallCenter π φ (j₀ + (q : ℤ)) k x) : ℝ) : EReal)) := by
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hj : j₀ + ((m + 1 : ℕ) : ℤ) = j₀ + (m : ℤ) + 1 := by push_cast; ring
  have hm : m + 1 - 1 = m := by omega
  rw [hj, hm]
  have h1 : ∑ ν ∈ Finset.range (m + 1), linkCost π φ (j₀ + (ν : ℤ)) k x (a ν) (a' ν) (γ ν) =
      correctedCost π (gridRoad g n φ (true, j₀)) x (wallCenter π φ j₀ k x) (a 0 : ℝ) +
        ∑ ν ∈ Finset.range (m + 1), walkExcess f.h n x.1 (γ ν) -
        gaugeAt π (gridRoad g n φ (true, j₀ + (m : ℤ) + 1)) x (a' m : ℝ) +
        gaugeAt π (gridRoad g n φ (true, j₀)) x (a 0 : ℝ) +
        correctedCost π (gridRoad g n φ (true, j₀ + (m : ℤ) + 1)) x (a' m : ℝ)
          (wallCenter π φ (j₀ + (m : ℤ) + 1) k x) := by
    have hcancel : ∀ ν < m,
        PieceCostTelescopeAux.endTerm π φ (j₀ + (ν : ℤ) + 1) k x (a' ν) +
          PieceCostTelescopeAux.startTerm π φ (j₀ + ((ν + 1 : ℕ) : ℤ)) k x (a (ν + 1)) = 0 := by
      intro ν hν
      have hj' : j₀ + ((ν + 1 : ℕ) : ℤ) = j₀ + (ν : ℤ) + 1 := by push_cast; ring
      rw [hj', hjoin ν (by omega)]
      exact PieceCostTelescopeAux.endTerm_add_startTerm π φ _ k x _
    have hsum := PieceCostTelescopeAux.sum_telescope
      (fun ν => PieceCostTelescopeAux.startTerm π φ (j₀ + (ν : ℤ)) k x (a ν))
      (fun ν => PieceCostTelescopeAux.endTerm π φ (j₀ + (ν : ℤ) + 1) k x (a' ν)) m hcancel
    simp only [Nat.cast_zero, add_zero] at hsum
    have hlink : ∀ ν ∈ Finset.range (m + 1),
        linkCost π φ (j₀ + (ν : ℤ)) k x (a ν) (a' ν) (γ ν) =
          (PieceCostTelescopeAux.startTerm π φ (j₀ + (ν : ℤ)) k x (a ν) +
            PieceCostTelescopeAux.endTerm π φ (j₀ + (ν : ℤ) + 1) k x (a' ν)) +
            walkExcess f.h n x.1 (γ ν) := fun ν _ => by
      rw [PieceCostTelescopeAux.linkCost_eq]
      ring
    rw [Finset.sum_congr rfl hlink, Finset.sum_add_distrib, hsum,
      PieceCostTelescopeAux.correctedCost_center_left,
      PieceCostTelescopeAux.correctedCost_center_right]
    ring
  refine ⟨h1, fun hadm => ?_⟩
  calc (∑ ν ∈ Finset.range (m + 1), link π φ (j₀ + (ν : ℤ)) k x : EReal)
      ≤ ∑ ν ∈ Finset.range (m + 1),
          (linkCost π φ (j₀ + (ν : ℤ)) k x (a ν) (a' ν) (γ ν) : EReal) :=
        Finset.sum_le_sum fun ν hν =>
          link_le_linkCost π φ _ k x _ _ _ (hadm ν (Finset.mem_range.1 hν))
    _ = ((∑ ν ∈ Finset.range (m + 1), linkCost π φ (j₀ + (ν : ℤ)) k x (a ν) (a' ν) (γ ν) : ℝ) :
          EReal) := by
        exact (PieceCostTelescopeAux.coe_finset_sum _ _).symm
    _ = _ := by rw [h1]

end AhlbergHoffman.Strict.Improvement
