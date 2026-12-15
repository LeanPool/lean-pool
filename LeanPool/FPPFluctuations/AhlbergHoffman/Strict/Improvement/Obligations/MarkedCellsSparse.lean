/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsIIDWeights
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.IsShapeNorm
public import LeanPool.FPPLimitShape.AhlbergHoffman.Strict.Statements.WeightEssInf
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Marks
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedCellsSparseAux

/-!
# The marked-cell count `J_n` (`proof:links:extraction#p3–p4`)

Source: Part V, Section 8.3. "In the unit-cell lattice of the `(A,B)` coordinates mark a cell `z₀`
if, in its enlargement by a fixed
radius `C_K`, a vertex pair `x, y` has a walk confined to the enlargement with cost less than `n μ(y
- x) - n^ξ`, in scaled positions
(`ξ = 9/10`). This is a finite-range event. Its probability `p_n` is smaller than every inverse
power of `n` by Proposition
`model:metric`, since every witnessing walk also competes for unrestricted passage time. [...] `J_n
= C_K n³ max_{π ∈ 𝒫_{⌈A N⌉}}
∑_{z₀ ∈ π} 1_{z₀ marked}`. Sites in this sum are counted once. Lemma `probability:sparse` gives `E
J_n/N ≤ C_K n³ √p_n = o(1)`, uniformly in `N`."
`𝒫_L` is the set of lattice paths in the cell lattice from the origin with at most `L` steps (as in
`sparse_path`). The marked cells (`IsMarkedCell`) and the quantity
`J_n/(C_K n³) = max_{π ∈ 𝒫_{A N}} ∑_{z₀ ∈ π} 1_{z₀ marked}` (`maxMarkedCells`) are the objects of
`Core/Marks.lean` (enlargement of the cell by `C_K`, confined walks `restrictedPassage`,
`μ(toPlane y - toPlane x) - n^ξ` in lattice units, `ξ = 9/10`). Conclusion: for every `ε > 0` and
all `n` at least a threshold, uniformly in `N ≥ 1`,
`E maxMarkedCells g n C_K ω (A N) ≤ ε N / n³`; the radius `C_K` and the number `A` are binders. Only
a size threshold depends on `g` after it.
Proof: `P(marked) ≤ sup_a P(∃ x, y in a box of side C₁ n: T(x,y) < μ(y - x) - n^ξ)`
(`metric_lowerDeficit_prob`, since the restricted passage dominates `T`), which is `≤ n^{-k}` for
every `k` and
`n` large; marks of cells at `ℓ^∞` distance `> 2 C_K + 2` have disjoint enlargements, so are
independent: `q = (2 C_K + 3)²` classes; `sparse_path` with `L = A N` gives `C_q (A N + 1) √p_n`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- The expected largest number of marked cells met by a path of `A N` steps is `o(N / n³)` (Part V,
Section 8.3).
-/
theorem markedCells_sparse
    (P : Measure Config) [IsProbabilityMeasure P]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (hp : 1 < p)
    (hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (hμ : IsShapeNorm P μ)
    (f : FlatFace μ) (g : RoadGeometry f) (CK A : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ+, ∀ n : ℕ+, N₀ ≤ n → ∀ Nn : ℕ, 1 ≤ Nn →
      ∫⁻ ω, maxMarkedCells g n CK ω (A * Nn) ∂P ≤ ENNReal.ofReal (ε * (Nn : ℝ) / (n : ℝ) ^ 3) := by
  exact MarkedCellsSparseAux.markedCells_sparse_aux P F hPF p hp hMoment hAtom hμ g CK A

end AhlbergHoffman.Strict.Improvement
