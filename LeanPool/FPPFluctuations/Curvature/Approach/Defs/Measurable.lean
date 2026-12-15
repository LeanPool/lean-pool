/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Encounter
public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cylinder
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Measurability of the layered optimization problems and walk tests. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice CurvatureVariance.Infra.FPP MeasureTheory Set

private theorem approach_ms_forall {ι : Sort*} [Countable ι] {P : ι → Config 1 → Prop}
    (h : ∀ i, MeasurableSet {ω | P i ω}) : MeasurableSet {ω | ∀ i, P i ω} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

private theorem approach_ms_exists {ι : Sort*} [Countable ι] {P : ι → Config 1 → Prop}
    (h : ∀ i, MeasurableSet {ω | P i ω}) : MeasurableSet {ω | ∃ i, P i ω} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

private theorem approach_ms_and {P Q : Config 1 → Prop} (hp : MeasurableSet {ω | P ω})
    (hq : MeasurableSet {ω | Q ω}) : MeasurableSet {ω | P ω ∧ Q ω} :=
  hp.inter hq

private theorem approach_ms_not {P : Config 1 → Prop} (hp : MeasurableSet {ω | P ω}) :
    MeasurableSet {ω | ¬ P ω} := hp.compl

private theorem approach_ms_imp {P Q : Config 1 → Prop} (hp : MeasurableSet {ω | P ω})
    (hq : MeasurableSet {ω | Q ω}) : MeasurableSet {ω | P ω → Q ω} := by
  classical
  rw [show {ω : Config 1 | P ω → Q ω} = {ω | P ω}ᶜ ∪ {ω | Q ω} by
    ext ω
    exact imp_iff_not_or]
  exact hp.compl.union hq

private theorem approach_measurable_reducedCost (μ : PtNorm 1) (t : ℝ) {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) :
    Measurable fun ω => reducedCost μ t (deriv (slopeCost μ) t) ω p :=
  (measurable_walkCost p).coe_nnreal_real.sub_const _

private theorem approach_measurable_pricedCost (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : ℤ → EReal) {a b : ℤ}
    (π : (latticeGraph 1).Walk (cutSite L i₀ a) (cutSite L i₁ b)) :
    Measurable fun ω => pricedCost μ t L i₀ i₁ f g ω π :=
  (measurable_const.add (approach_measurable_reducedCost μ t π).coe_real_ereal).add_const _

theorem measurable_layeredValue (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : ℤ → EReal) : Measurable (layeredValue μ t L i₀ i₁ f g) := by
  unfold layeredValue
  exact Measurable.iInf fun a => Measurable.iInf fun b =>
    Measurable.iInf fun π => Measurable.iInf fun _ => approach_measurable_pricedCost μ t L i₀ i₁ f
      g π

theorem measurableSet_approachEvent (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (ρ : ℕ) (C₀ : ℝ) (κ y : ℤ) :
    MeasurableSet (approachEvent μ t L i₀ i₁ f g ρ C₀ κ y) := by
  unfold approachEvent
  repeat' first
    | exact MeasurableSet.const _
    | apply approach_ms_exists; intro _
    | apply approach_ms_and
    | apply approach_ms_imp
    | apply approach_ms_forall; intro _
    | exact measurableSet_le (approach_measurable_pricedCost ..)
        ((measurable_layeredValue ..).add_const _)
    | exact measurableSet_le (approach_measurable_reducedCost ..) measurable_const
    | exact measurableSet_le measurable_const (approach_measurable_reducedCost ..)

theorem measurableSet_forcedEvent (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (ρ : ℕ) (C₀ : ℝ) (κ y : ℤ) :
    MeasurableSet (forcedEvent μ t L i₀ i₁ f g ρ C₀ κ y) := by
  unfold forcedEvent
  repeat' first
    | exact MeasurableSet.const _
    | apply approach_ms_exists; intro _
    | apply approach_ms_and
    | apply approach_ms_imp
    | apply approach_ms_forall; intro _
    | exact measurableSet_le (approach_measurable_pricedCost ..)
        ((measurable_layeredValue ..).add_const _)

theorem measurableSet_makeGood (μ : PtNorm 1) (t : ℝ) (L ρ b : ℕ) (κ y : ℤ) (h Hmax M₀ : ℝ) :
    MeasurableSet {ω | MakeGood μ t L ρ b κ y h Hmax M₀ ω} := by
  unfold MakeGood
  repeat' first
    | exact MeasurableSet.const _
    | apply approach_ms_exists; intro _
    | apply approach_ms_and
    | apply approach_ms_not
    | apply approach_ms_imp
    | apply approach_ms_forall; intro _
    | exact measurableSet_le measurable_const (approach_measurable_reducedCost ..)
    | exact measurableSet_le (approach_measurable_reducedCost ..).neg measurable_const
    | exact measurableSet_le measurable_const (approach_measurable_reducedCost ..).neg

theorem measurableSet_isEncounter (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (Pstar Rstar : ℝ) (i h : ℤ) :
    MeasurableSet {ω | IsEncounter μ t L i₀ i₁ f g Pstar Rstar i h ω} := by
  unfold IsEncounter
  repeat' first
    | exact MeasurableSet.const _
    | apply approach_ms_exists; intro _
    | apply approach_ms_and
    | apply approach_ms_not
    | apply approach_ms_forall; intro _
    | exact measurableSet_le (approach_measurable_pricedCost ..)
        ((measurable_layeredValue ..).add_const _)
    | exact measurableSet_eq_fun (approach_measurable_pricedCost ..) measurable_const

theorem measurableSet_radiusDiameter (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (σ D₀ τ : ℝ) (T₀ ρ : ℕ) (o : Vertex 1) :
    MeasurableSet {ω | RadiusDiameter μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o ω} := by
  unfold RadiusDiameter IsPassTestWalk
  repeat' first
    | exact MeasurableSet.const _
    | apply approach_ms_and
    | apply approach_ms_not
    | apply approach_ms_imp
    | apply approach_ms_forall; intro _
    | exact measurableSet_le (approach_measurable_pricedCost ..)
        ((measurable_layeredValue ..).add_const _)
    | exact measurableSet_eq_fun (approach_measurable_pricedCost ..) measurable_const

theorem measurableSet_radiusSharesEdges (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (σ D₀ τ : ℝ) (T₀ ρ : ℕ) (o : Vertex 1) :
    MeasurableSet {ω | RadiusSharesEdges μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o ω} := by
  unfold RadiusSharesEdges IsPassTestWalk
  repeat' first
    | exact MeasurableSet.const _
    | apply approach_ms_and
    | apply approach_ms_not
    | apply approach_ms_imp
    | apply approach_ms_forall; intro _
    | exact measurableSet_le (approach_measurable_pricedCost ..)
        ((measurable_layeredValue ..).add_const _)
    | exact measurableSet_eq_fun (approach_measurable_pricedCost ..) measurable_const

theorem measurableSet_radiusPasses (μ : PtNorm 1) (t : ℝ) (L : ℕ) (i₀ i₁ : ℤ)
    (f g : Fin 2 → ℤ → EReal) (σ D₀ τ : ℝ) (T₀ ρ : ℕ) (o : Vertex 1) :
    MeasurableSet {ω | RadiusPasses μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o ω} := by
  exact (measurableSet_radiusDiameter μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o).inter
    (measurableSet_radiusSharesEdges μ t L i₀ i₁ f g σ D₀ τ T₀ ρ o)

private theorem approach_measurable_cylinderValue (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ)
    (h : ℝ) (D : EReal) (φ : ℤ → ℤ → EReal) :
    Measurable (cylinderValue μ t L m κ h D φ) := by
  unfold cylinderValue
  exact Measurable.iInf fun a => Measurable.iInf fun b => Measurable.iInf fun π =>
    Measurable.iInf fun _ => measurable_const.add (approach_measurable_reducedCost μ t
      π).coe_real_ereal

theorem measurableSet_cylinderTight (μ : PtNorm 1) (t : ℝ) (L m : ℕ) (κ : ℤ) (h : ℝ) (D : EReal)
    (φ : ℤ → ℤ → EReal) (H v : ℝ) :
    MeasurableSet {ω | CylinderTight μ t L m κ h D φ H v ω} := by
  unfold CylinderTight IsCylinderTestWalk
  repeat' first
    | exact MeasurableSet.const _
    | apply approach_ms_and
    | apply approach_ms_imp
    | apply approach_ms_forall; intro _
    | exact measurableSet_le (measurable_const.add (approach_measurable_reducedCost
      ..).coe_real_ereal)
        ((approach_measurable_cylinderValue ..).add_const _)
    | exact measurableSet_le (approach_measurable_reducedCost ..) measurable_const

end FPPCurvature
