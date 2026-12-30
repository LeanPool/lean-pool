/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleRecordEqAux

/-!
# Patch concatenation: the record of a window depends only on the window patches

Source: Part V, Definition 3.2 and Section 3.3. Locality (field `locality` of `AdmissibleRoad`),
deterministic half. For a nominal window `[a, b]`, the record
`roadRecord p a b` of the concatenated road depends only on the patches whose nominal interval
`[k/m, (k+1)/m]` meets
`[a, b]`: if two configurations give the same patch walks `γ (ω ∘ edgeShift (k z))` for all such
`k`, the records agree.
Proof: by `concatRule_clock` the first hit `l` of level `a` and the end `r` of the sublevel set of
`b` are the coordinates
where the clock takes the values `a` and `b`; they lie in the window patches, and `l - S k₀`, `r - S
k₁` and
`S k₁ - S k₀` are determined by the window patches. So the two records differ by a relabeling of the
occurrence indices by an
integer; the listed vertex pairs, the fractions `u - i`, `v - i` and the clock samples on the edge
pieces do not change.
Uses: `concatRule_clock`.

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

/-- The record of a nominal window depends only on the patches meeting the window. -/
theorem concatRule_record_eq (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (γ : Config → grid.Walk 0 z)
    (rule : Config → ParametrizedWalk)
    (hrule : ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m))
    (a b : ℝ) (hab : a ≤ b) (ω ω' : Config)
    (hagree : ∀ k : ℤ, (k : ℝ) / m ≤ b → a ≤ ((k : ℝ) + 1) / m →
      γ (ω ∘ Bridge.edgeShift (k • z)) = γ (ω' ∘ Bridge.edgeShift (k • z))) :
    roadRecord (rule ω) a b hab = roadRecord (rule ω') a b hab := by
  exact ConcatRuleRecordEqAux.record_eq_main m hm z hz γ rule hrule a b hab ω ω' hagree

end AhlbergHoffman.Strict.Improvement
