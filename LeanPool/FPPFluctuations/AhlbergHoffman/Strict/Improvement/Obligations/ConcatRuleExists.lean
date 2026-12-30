/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleExistsAux

/-!
# Patch concatenation: existence of the rule (Part V, Proposition 3.4)

Source: Part V, Section 3.3. The patches of the proof of Proposition 3.4 (Part V, Section 3.3: "Join
each `kδd` to `(k+1)δd` ... Give each edge occurrence the
same fraction of this patch's nominal interval. The resulting rule is locally finite and covariant")
can be concatenated
into a parametrized walk: for every selection `γ` of walks from `0` to `z ≠ 0` and every `m ≥ 1`
there is a rule
`Config → ParametrizedWalk` with the description below. Deterministic (no measurability, no law).
Proof: define the labels `S k` by recursion on `ℤ` (positive lengths make `S` strictly increasing
and unbounded in both
directions), the vertex sequence and the piecewise affine clock from `S` and the patches; check
adjacency, monotonicity,
properness, local finiteness and the normalization `p.2 (-1) < 0 ≤ p.2 0` (`p.2 0 = 0`, `p.2 (-1) =
-1/(m L_{-1})`).

Description of the concatenated rule (`hrule`, common to all the pieces `concatRule_*`). `γ ω` is
the patch from `0` to
`z ≠ 0` read in the configuration `ω`; the patch `k ∈ ℤ` of the road in `ω` is the walk `γ (ω ∘
edgeShift (k z))`,
translated by `k z`, so that it runs from `k z` to `(k+1) z` and pays the weights of `ω`. Writing
`L_k` for its (positive)
length, the road has occurrence labels `S k` (`S 0 = 0`, `S (k+1) = S k + L_k`) at the start of
patch `k`, visits
`k z + (γ …).getVert j` at label `S k + j`, and gives each edge occurrence an equal share of the
nominal interval
`[k/m, (k+1)/m]` (nominal level `(k + (u - S k)/L_k)/m` at the occurrence coordinate `u`). These
conditions determine the
rule uniquely, so a piece quantified over every `rule` satisfying `hrule` is not vacuous
(`concatRule_exists`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement

/-- Patch concatenation: a parametrized walk with the described vertices and clock (Part V, Section
3.3).
-/
theorem concatRule_exists (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (γ : Config → grid.Walk 0 z)
    :
    ∃ rule : Config → ParametrizedWalk,
    ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m) := by
  choose rule hrule using fun ω : Config =>
    ConcatRuleExistsAux.exists_walk m z (fun k : ℤ => γ (ω ∘ Bridge.edgeShift (k • z))) hm hz
  exact ⟨rule, hrule⟩

end AhlbergHoffman.Strict.Improvement
