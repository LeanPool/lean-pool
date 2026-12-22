/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleClockAux

/-!
# Patch concatenation: the clock is a strictly increasing bijection

Source: Part V, Section 3.3. The nominal clock of a concatenated rule is strictly increasing (each
patch has positive length, equal shares) and
continuous and unbounded in both directions, so the first-hit coordinate `cutParameter p t` and the
right end
`sSup {u | p.2 u ≤ t}` of the sublevel set both equal the unique coordinate at which the clock takes
the value `t`. Used by
`concatRule_period` and `concatRule_record_eq` to evaluate cuts and records.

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

/-- The clock is strictly increasing and the cut at level `t` is the point where it equals `t`. -/
theorem concatRule_clock (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (γ : Config → grid.Walk 0 z)
    (rule : Config → ParametrizedWalk)
    (hrule : ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m)) :
    ∀ ω : Config, StrictMono (rule ω).val.2 ∧ ∀ t : ℝ,
      (rule ω).val.2 (cutParameter (rule ω) t) = t ∧
        sSup {u : ℝ | (rule ω).val.2 u ≤ t} = cutParameter (rule ω) t := by
  intro ω
  obtain ⟨S, -, hSL, -, hc⟩ := hrule ω
  have hL : ∀ k : ℤ, 1 ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length := fun k =>
    ConcatRuleClockAux.one_le_length hz _
  have hsm : StrictMono (rule ω).val.2 :=
    ConcatRuleClockAux.strictMono_of_piecewise (m := m) (L := fun k : ℤ =>
      (γ (ω ∘ Bridge.edgeShift (k • z))).length) hm hL hSL hc
  refine ⟨hsm, fun t => ?_⟩
  exact ConcatRuleClockAux.clock_cut_eq (rule ω).val.2.continuous hsm (rule ω).property.2.2.1
    (rule ω).property.2.2.2.1 t

end AhlbergHoffman.Strict.Improvement
