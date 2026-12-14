/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Probability.HasLaw
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.Grid
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.SparsePathAuxMain

/-!
# Sparse marked sites along paths

Source: Part V, Lemma 6.1 and Section 6.1. Generic probability (no FPP carrier). Events `A z ⊆ Ω`
(`I_z = 1_{A z}`), `z ∈ ℤ²`,
with `P (A z) ≤ p` and a partition of `ℤ²` into `q` classes inside each of which the events are
mutually
independent. Then `E max_{π ∈ 𝒫_L} ∑_{z ∈ π} I_z ≤ C_q (L+1) √p` (paths counted once per visited
site), and the same
for lists of sites whose initial distance from the origin plus the sum of the successive distances
is at most a
budget `R` (the list version, which is the one used later; the paper's budget `c (L+1)` is the case
`R = ⌈c (L+1)⌉`, with the constant adjusted by `c + 2`). Sites repeated in a list are counted once,
which is
immaterial because deleting repeats does not increase the travel (triangle inequality). The constant
depends only
on `q` and not on the probability space, the events, `p`, `L` or `R`.
Proof uses `sparse_list_count`. The lattice version (Part V, Section 6.1) is not stated: the later
users work on `ℤ²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Sparse selected sites (Lemma 6.1): `E max_{π ∈ 𝒫_L} ∑_{z ∈ π} I_z ≤ C_q (L+1) √p`, and the list
version.
-/
theorem sparse_path.{v} (q : ℕ+) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (A : ℤ × ℤ → Set Ω), (∀ z, MeasurableSet (A z)) →
        ∀ col : ℤ × ℤ → Fin q,
          (∀ r : Fin q, iIndepSet (fun z : {z : ℤ × ℤ // col z = r} => A z) P) →
        ∀ p : ℝ, (∀ z, P (A z) ≤ ENNReal.ofReal p) →
          (∀ L : ℕ,
            ∫⁻ ω, ⨆ (y : ℤ × ℤ) (γ : grid.Walk 0 y) (_ : γ.length ≤ L),
                ∑ z ∈ γ.support.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω ∂P ≤
              ENNReal.ofReal (C * ((L : ℝ) + 1) * Real.sqrt p)) ∧
          (∀ R : ℕ,
            ∫⁻ ω, ⨆ (l : List (ℤ × ℤ))
                (_ : (List.zipWith (fun a b : ℤ × ℤ => |a.1 - b.1| + |a.2 - b.2|) l ((0,
                  0) :: l)).sum ≤ (R : ℤ)),
                ∑ z ∈ l.toFinset, (A z).indicator (1 : Ω → ℝ≥0∞) ω ∂P ≤
              ENNReal.ofReal (C * ((R : ℝ) + 1) * Real.sqrt p)) := by
  exact SparsePathAux.sparse_path_aux q

end AhlbergHoffman.Strict.Improvement
