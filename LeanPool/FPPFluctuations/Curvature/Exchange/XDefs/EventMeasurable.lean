/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.IntervalMeasurable
import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.SuccessMeasurable

/-! Measurability of the decision and opportunity events. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem xDefs_measurable_shellRestriction (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ c₁ uStar ε Cε lam Z D : ℝ)
    (hZ : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
      ∀ h : ℝ, Measurable (intervalZ μ t h (k ^ 19) a b c₁ uStar ε Cε))
    (o ō : Site) (r : ℕ) (p : ℤ × ℤ → Prop) :
    MeasurableSet {z | ∀ I ∈ centerShells k, p I →
      z ∈ intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I r} := by
  refine measurableSet_setOfPred.mpr (Measurable.forall fun I => ?_)
  by_cases hI : I ∈ centerShells k
  · exact measurable_const.imp (measurable_const.imp (measurableSet_setOfPred.mp
      (measurableSet_intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D hZ o ō hI r)))
  · simp only [hI, false_implies]
    exact measurable_const

private theorem xDefs_measurableSet_guardTest (μ : PtNorm 1) (t : ℝ) (k : ℕ)
    (h₀ c₁ uStar ε Cε lam Z D : ℝ) (B : ℕ) (o ō : Site) (r : ℕ) :
    MeasurableSet (guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r) := by
  apply measurableSet_setOfPred.mpr
  exact Measurable.forall fun s : ℕ => measurable_const.imp (measurable_const.imp
    (Measurable.forall fun I => measurable_const.imp (measurableSet_setOfPred.mp
      (xDefs_measurableSet_intervalTest μ t k h₀ c₁ uStar ε Cε lam Z D o ō I s))))

private theorem xDefs_measurable_arraysKept {α : Type*} [MeasurableSpace α] (μ : PtNorm 1) (t : ℝ)
    (k : ℕ) (h₀ : ℝ) (pr : LayerProblem) (h b : ℝ) (o ō : Site) (r : ℕ)
    {f g : α → PairSample} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => ArraysKept μ t k h₀ pr h b o ō r (f x) (g x) := by
  let _ : Countable Cls := Function.Injective.countable
    (f := fun J => match J with | .A => false | .B => true) (by
      intro J J' h
      cases J <;> cases J' <;> first | rfl | contradiction)
  unfold ArraysKept
  refine Measurable.forall fun e => Measurable.forall fun J => ?_
  have hprim (y : ℤ) := (measurable_arrival μ t (k ^ 19)
    (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
    ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
    (y + if e then (ō.2 - o.2) * respShift μ k t else 0)).comp measurable_primaryField
  have hsec (y : ℤ) := xDefs_measurable_secArrival μ t (k ^ 19)
    (pairProblem pr (refProblem μ t (h₀ / 100) k) e) J
    ((pairSite o ō e).1 - ⌊h * r / (k ^ 19 : ℕ)⌋₊)
    (y + if e then (ō.2 - o.2) * respShift μ k t else 0)
  have hcprim (y : ℤ) := (measurable_continuation μ t (k ^ 19)
    (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
    ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
    (y + if e then (ō.2 - o.2) * respShift μ k t else 0)).comp measurable_primaryField
  have hcsec (y : ℤ) := xDefs_measurable_secContinuation μ t (k ^ 19)
    (pairProblem pr (refProblem μ t (h₀ / 100) k) e)
    ((pairSite o ō e).1 + ⌊h * r / (k ^ 19 : ℕ)⌋₊)
    (y + if e then (ō.2 - o.2) * respShift μ k t else 0)
  have hm (W : Set ℤ) {A : RSample → ℤ → EReal} (hA : ∀ y, Measurable (fun z => A z y)) :
      Measurable (fun x => ArraysMatchOn W (A (sampleOf e (f x))) (A (sampleOf e (g x)))) :=
    xDefs_measurable_arraysMatchOn W (fun y => (hA y).comp ((measurable_sampleOf e).comp hf))
      (fun y => (hA y).comp ((measurable_sampleOf e).comp hg))
  exact (hm _ hprim).and ((hm _ hsec).and ((hm _ hcprim).and (hm _ hcsec)))

/-- `G_r` is an event (x:G). -/
theorem measurableSet_exchangeDecision (F : Measure ℝ≥0) [IsProbabilityMeasure F] (μ : PtNorm 1)
    (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z D h b : ℝ)
    (hZ : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
      ∀ h : ℝ, Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε))
    (o ō : Site) (r : ℕ) :
    MeasurableSet (exchangeDecision F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b o ō r) := by
  have hA : MeasurableSet (innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r) :=
    xDefs_measurable_shellRestriction μ t k h₀ c₁ uStar ε Cε lam Z D hZ o ō r _
  exact hA.inter (measurableSet_decisionExterior F _ hA (measurableSet_successTest μ t k h₀ B₀ pr D
    h b o ō r))

/-- `L_r` is an event (x:op): `P_T(K_r)` is measurable in the input (Tonelli). -/
theorem measurableSet_exchangeOpportunity (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : PtNorm 1) (t : ℝ) (k : ℕ) (h₀ B₀ : ℝ) (pr : LayerProblem) (c₁ uStar ε Cε lam Z D h b : ℝ)
    (B : ℕ) (pstar : ℝ)
    (hZ : ∀ a b : ℤ, a < b → ((b - a) * (k ^ 19) : ℝ) ≤ 2 * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
      ∀ h : ℝ, Measurable (intervalZ μ t h ((k ^ 19)) a b c₁ uStar ε Cε))
    (o ō : Site) (r : ℕ) {S : Set (Bool × RCoord)} {CT : ℝ≥0∞}
    (T : LocalChange (fun c : Bool × RCoord => coordLaw F c.2.1) S CT) :
    MeasurableSet (exchangeOpportunity F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B pstar o ō r T)
      := by
  have hA : MeasurableSet (innerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r) :=
    xDefs_measurable_shellRestriction μ t k h₀ c₁ uStar ε Cε lam Z D hZ o ō r _
  have hB : MeasurableSet (outerTest μ t k h₀ c₁ uStar ε Cε lam Z D h o ō r) :=
    xDefs_measurable_shellRestriction μ t k h₀ c₁ uStar ε Cε lam Z D hZ o ō r _
  have hP := xDefs_measurableSet_guardTest μ t k h₀ c₁ uStar ε Cε lam Z D B o ō r
  have hJ := measurableSet_successTest μ t k h₀ B₀ pr D h b o ō r
  have hExt := measurableSet_decisionExterior F (holeRegion μ t k D h o ō r) hA hJ
  have hK : MeasurableSet (changeSuccess F μ t k h₀ B₀ pr c₁ uStar ε Cε lam Z D h b B o ō r T) :=
    (T.measurable_toFun hExt).inter ((T.measurable_toFun hP).inter
      (measurableSet_setOfPred.mpr
        (xDefs_measurable_arraysKept μ t k h₀ pr h b o ō r measurable_fst T.measurable_toFun)))
  exact measurableSet_opportunity hA hB hP hK (ENNReal.ofReal pstar)

end FPPCurvature
