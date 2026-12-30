/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRuleCovarianceAux

/-!
# Patch concatenation: covariance

Source: Part V, Definition 3.2 and Section 3.3. Field `covariance` of `AdmissibleRoad`, pathwise
(Part V, Section 3.3: "the resulting rule is locally finite and covariant").
If `m z = n d`, then for every integer `i` and lattice `z'` with `z' = n i d` (that is `z' = i m z`,
as `toPlane` is
injective), the concatenated rule at the shifted configuration `ω ∘ edgeShift z'` is the rule at `ω`
translated by `z'`,
with the occurrence labels shifted by `k = S (i m)` and the nominal clock by `i`. Proof: the patch
`k` of the shifted
configuration is the patch `k + i m` of `ω` (`edgeShift_add`), so `S' k = S (k + i m) - S (i m)`
(induction on `ℤ`) and the
vertices and clock agree by the description; `(i m)/m = i`.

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

/-- The concatenated rule is covariant under shifts by multiples of the period (field `covariance`).
-/
theorem concatRule_covariance (n : ℕ+) (d : Plane)
    (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (hzd : (m : ℝ) • toPlane z = (n : ℝ) • d)
    (γ : Config → grid.Walk 0 z)
    (rule : Config → ParametrizedWalk)
    (hrule : ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m)) :
    ∀ ω : Config, ∀ (i : ℤ) (z' : ℤ × ℤ), toPlane z' = (n : ℝ) • ((i : ℝ) • d) →
      ∃ k : ℤ, (∀ j : ℤ, (rule ω).val.1 (j + k) = (rule (ω ∘ Bridge.edgeShift z')).val.1 j + z') ∧
        ∀ t : ℝ, (rule ω).val.2 (t + k) = (rule (ω ∘ Bridge.edgeShift z')).val.2 t + i := by
  intro ω i z' hz'
  exact ConcatRuleCovarianceAux.covariance_main n d m hm z hz hzd γ rule hrule ω i z' hz'

end AhlbergHoffman.Strict.Improvement
