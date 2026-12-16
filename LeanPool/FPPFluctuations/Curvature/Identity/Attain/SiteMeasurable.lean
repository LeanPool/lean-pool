/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Measurability of the first common cut contribution (pl:3466–3473). -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem fullWalk_countable (L m : ℕ) : Countable (FullWalk L m) := by
  let encode (W : FullWalk L m) :
      Σ y₀ : ℤ, Σ y₁ : ℤ, (latticeGraph 1).Walk (cutSite L 0 y₀) (cutSite L m y₁) :=
    ⟨W.y₀, W.y₁, W.walk⟩
  apply Function.Injective.countable (f := encode)
  rintro ⟨y₀, y₁, p, hp⟩ ⟨z₀, z₁, q, hq⟩ h
  change encode ⟨y₀, y₁, p, hp⟩ = encode ⟨z₀, z₁, q, hq⟩ at h
  dsimp only [encode] at h
  cases h
  rfl

private theorem measurable_fullValue_primary (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (J : Cls) (W : FullWalk L pr.m) :
    Measurable (fun ω : RSample => fullValue μ t L pr J (primaryField ω) W) := by
  have hc := (CurvatureVariance.Infra.FPP.measurable_walkCost W.walk).comp measurable_primaryField
  exact (((measurable_arrival μ t L pr J 0 W.y₀).comp measurable_primaryField).add
    (hc.coe_nnreal_real.sub_const _).coe_real_ereal).add_const _

private theorem measurableSet_isLexOptimal (μ : PtNorm 1) (t : ℝ) (L : ℕ)
    (pr : LayerProblem) (J : Cls) (W : FullWalk L pr.m) :
    MeasurableSet {ω : RSample | IsLexOptimal μ t L pr J ω W} := by
  let : Countable (FullWalk L pr.m) := fullWalk_countable L pr.m
  have hl := (measurable_levelMin μ t L pr J).comp measurable_primaryField
  have hprim (V : FullWalk L pr.m) : MeasurableSet
      {ω : RSample | fullValue μ t L pr J (primaryField ω) V =
        levelMin μ t L pr J (primaryField ω)} :=
    measurableSet_eq_fun (measurable_fullValue_primary μ t L pr J V) hl
  have hsec (V : FullWalk L pr.m) :=
    (CurvatureVariance.Infra.FPP.measurable_walkCost V.walk).comp measurable_secondaryField
  unfold IsLexOptimal
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (hprim W).inter (MeasurableSet.iInter fun V => ?_)
  rw [show {ω : RSample | fullValue μ t L pr J (primaryField ω) V =
      levelMin μ t L pr J (primaryField ω) → walkCost (secondaryField ω) W.walk ≤
        walkCost (secondaryField ω) V.walk} =
      {ω : RSample | fullValue μ t L pr J (primaryField ω) V =
        levelMin μ t L pr J (primaryField ω)}ᶜ ∪
      {ω : RSample | walkCost (secondaryField ω) W.walk ≤
        walkCost (secondaryField ω) V.walk} by
      ext ω
      exact imp_iff_not_or]
  exact (hprim V).compl.union (measurableSet_le (hsec W) (hsec V))

/-- (CG-ATTAIN) Measurability of `Y_o` in the sample (countably many full walks). -/
theorem measurable_siteY (μ : PtNorm 1) (t : ℝ) (L d : ℕ) (pr : LayerProblem) (o : Site) :
    Measurable (fun ω : RSample => siteY μ t L d pr ω o) := by
  classical
  let : Countable (FullWalk L pr.m) := fullWalk_countable L pr.m
  unfold siteY
  refine Measurable.ite ?_ measurable_const measurable_const
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun WA => ?_
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun WB =>
    ((measurableSet_isLexOptimal μ t L pr .A WA).inter
      ((measurableSet_isLexOptimal μ t L pr .B WB).inter (MeasurableSet.const _)))

end FPPCurvature
