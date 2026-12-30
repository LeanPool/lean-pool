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
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.World
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ConcatRulePeriod

/-!
# Patch concatenation: integrable period costs

Source: Part V, Definition 3.2 and Section 3.3. Field `finite_period_mean` of `AdmissibleRoad` for
the road `q ↦ rule q.1` on an arbitrary private field `U`: if the patch
cost `ω ↦ walkCost ω (γ ω)` is integrable (Part V, Section 3.3: "its period has integrable raw
cost"), the cost of every period is
integrable under the joint law. Proof: by `concatRule_period` the period cost is a sum of the `m`
functions
`ω ↦ walkCost (ω ∘ edgeShift (j z)) (γ (ω ∘ edgeShift (j z)))`, each the integrable patch cost
composed with the
measure preserving shift (`Bridge.measurePreserving_edgeShift` from `hPF`); composing with the first
projection of the
product with a probability measure preserves integrability.
Uses: `concatRule_period`.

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

/-- The period costs of the concatenated road are integrable (field `finite_period_mean`). -/
theorem concatRule_periodCost_integrable
    (P : Measure Config)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hPF : IsIIDWeights P F) (p : ℝ) (_hp : 1 < p)
    (_hMoment : ∫⁻ t, (t : ℝ≥0∞) ^ p ∂F < ∞)
    (_hAtom : F {weightEssInf F} < (1 / 2 : ℝ≥0∞))
    (μ : PlaneNorm) (_hμ : IsShapeNorm P μ)
    (U : PrivateField)
    (m : ℕ) (hm : 1 ≤ m) (z : ℤ × ℤ) (hz : z ≠ 0)
    (γ : Config → grid.Walk 0 z)
    (hint : Integrable (fun ω : Config => ((walkCost ω (γ ω) : ℝ≥0) : ℝ)) P)
    (rule : Config → ParametrizedWalk)
    (hrule : ∀ ω : Config, ∃ S : ℤ → ℤ, S 0 = 0 ∧
      (∀ k : ℤ, S (k + 1) = S k + ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℤ)) ∧
      (∀ (k : ℤ) (j : ℕ), j ≤ (γ (ω ∘ Bridge.edgeShift (k • z))).length →
        (rule ω).val.1 (S k + j) = k • z + (γ (ω ∘ Bridge.edgeShift (k • z))).getVert j) ∧
      (∀ (k : ℤ) (u : ℝ), (S k : ℝ) ≤ u → u ≤ (S (k + 1) : ℝ) →
        (rule ω).val.2 u =
          ((k : ℝ) + (u - S k) / ((γ (ω ∘ Bridge.edgeShift (k • z))).length : ℝ)) / m)) :
    ∀ i : ℤ,
      letI := U.sampleMeasurable
      Integrable (fun q : Config × (U.Index → U.Sample) => roadPeriodCost q.1 (rule q.1) i)
        (P.prod (Measure.infinitePi U.law)) := by
  intro i
  let _ := U.sampleMeasurable
  have : ∀ j, IsProbabilityMeasure (U.law j) := U.probability
  have hfst : MeasurePreserving (Prod.fst : Config × (U.Index → U.Sample) → Config)
      (P.prod (Measure.infinitePi U.law)) P := measurePreserving_fst
  have hshift : ∀ j : ℤ, Integrable (fun ω : Config =>
      ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ)) P
        := by
    intro j
    have hmp : MeasurePreserving (fun ω : Config => ω ∘ ⇑(Bridge.edgeShift (j • z))) P P := by
      simpa only [coe_compEquiv] using Bridge.measurePreserving_edgeShift (j • z) hPF
    exact hmp.integrable_comp_of_integrable hint
  have hsum : Integrable (fun ω : Config =>
      ∑ j ∈ Finset.Ico (i * m) ((i + 1) * m),
        ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ)) P
          :=
    integrable_finsetSum _ fun j _ => hshift j
  have heq : (fun q : Config × (U.Index → U.Sample) => roadPeriodCost q.1 (rule q.1) i) =
      (fun ω : Config =>
        ∑ j ∈ Finset.Ico (i * m) ((i + 1) * m),
          ((walkCost (ω ∘ Bridge.edgeShift (j • z)) (γ (ω ∘ Bridge.edgeShift (j • z))) : ℝ≥0) : ℝ))
            ∘
        Prod.fst :=
    funext fun q => (concatRule_period 1 0 m hm z hz γ rule hrule q.1 i).1
  rw [heq]
  exact hfst.integrable_comp_of_integrable hsum

end AhlbergHoffman.Strict.Improvement
