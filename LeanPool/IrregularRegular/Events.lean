/-
Copyright (c) 2026 Quanyu Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quanyu Tang
-/

/- Modified by Lean Pool for integration and the pinned toolchain. -/

module

public import LeanPool.IrregularRegular.Threshold
public import LeanPool.IrregularRegular.Dependency
public import LeanPool.IrregularRegular.LabelMeasure
import Mathlib.Tactic

/-! The signed candidate events are measurable and independent whenever their label
neighborhoods are disjoint. -/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace IrregularRegular

private theorem measurableSet_thresholdAdj {V : Type*} (G : SimpleGraph V) (u v : V) :
    MeasurableSet {x : V → ℝ | (thresholdGraph G x).Adj u v} := by
  classical
  change MeasurableSet {x : V → ℝ | G.Adj u v ∧ 1 ≤ x u + x v}
  by_cases h : G.Adj u v
  · simp only [h, true_and]
    exact measurableSet_le measurable_const ((measurable_pi_apply u).add (measurable_pi_apply v))
  · simp [h]

private theorem measurable_erased_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    Measurable fun x : V → ℝ => (((thresholdGraph G x).neighborFinset u).erase v).card := by
  classical
  have h (x : V → ℝ) : ((thresholdGraph G x).neighborFinset u).erase v =
      (univ.erase v).filter (fun w => (thresholdGraph G x).Adj u w) := by
    ext w
    simp only [mem_erase, SimpleGraph.mem_neighborFinset, mem_filter, mem_univ, and_true]
  simp_rw [h, card_eq_sum_ones, sum_filter]
  apply Finset.measurable_fun_sum _
  intro w _
  have hm := (measurable_const : Measurable (fun _ : V → ℝ => (1 : ℕ))).indicator
    (measurableSet_thresholdAdj G u w)
  convert hm using 1
  funext x
  simp only [Set.indicator, Set.mem_ofPred]

/-- The event of having the specified signed type. -/
def candidateEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (a b : ℕ) (present : Bool) :
    Set (V → ℝ) := {x | IsCandidate G (thresholdGraph G x) u v a b present}

/-- The signed candidate event is measurable in the real label space. -/
theorem measurableSet_candidateEvent {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (a b : ℕ) (present : Bool) :
    MeasurableSet (candidateEvent G u v a b present) := by
  classical
  have hh : MeasurableSet {x : V → ℝ | ((thresholdGraph G x).Adj u v ↔ present = true)} := by
    cases present
    · have he : {x : V → ℝ | (thresholdGraph G x).Adj u v ↔ false = true} =
          {x : V → ℝ | (thresholdGraph G x).Adj u v}ᶜ := by ext x; simp
      rw [he]
      exact (measurableSet_thresholdAdj G u v).compl
    · simpa using measurableSet_thresholdAdj G u v
  have hc (u v : V) (a : ℕ) : MeasurableSet {x : V → ℝ |
      (((thresholdGraph G x).neighborFinset u).erase v).card = a} :=
    (measurable_erased_degree G u v) (measurableSet_singleton a)
  have hm := (MeasurableSet.const (α := V → ℝ) (p := G.Adj u v)).inter (hh.inter
    (((hc u v a).inter (hc v u b)).union ((hc u v b).inter (hc v u a))))
  exact hm

private noncomputable def extendLabels {V : Type*} (S : Finset V) [DecidableEq V]
    (x : (↑S : Type _) → ℝ) (v : V) : ℝ := if h : v ∈ S then x ⟨v, h⟩ else 0

private theorem measurable_extendLabels {V : Type*} [DecidableEq V] (S : Finset V) :
    Measurable (extendLabels S) := by
  apply Measurable.of_eval
  intro v
  by_cases hv : v ∈ S
  · simpa [extendLabels, hv] using measurable_pi_apply (⟨v, hv⟩ : (↑S : Type _))
  · simp [extendLabels, hv]

private theorem candidateEvent_indicator_restrict {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (a b : ℕ) (p : Bool)
    (x : V → ℝ) :
    (candidateEvent G u v a b p).indicator (1 : (V → ℝ) → ℝ)
        (extendLabels (candidateLabels G u v) (fun w => x w)) =
      (candidateEvent G u v a b p).indicator (1 : (V → ℝ) → ℝ) x := by
  have h := threshold_candidate_congr G (extendLabels (candidateLabels G u v) (fun w => x w)) x u v
    (fun w hw => by
      have hw' : w ∈ candidateLabels G u v := by
        simp only [candidateLabels, closedNbr, mem_union, mem_insert,
          SimpleGraph.mem_neighborFinset]
        tauto
      simp [extendLabels, hw']) a b p
  classical
  simp only [Set.indicator, candidateEvent, Set.mem_ofPred, h, Pi.one_apply]

/-- Indicators of candidate events depending on disjoint vertex sets are independent. -/
theorem candidate_indep_of_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v w z : V) (a b c d : ℕ) (p q : Bool)
    (h : Disjoint (candidateLabels G u v) (candidateLabels G w z)) :
    (candidateEvent G u v a b p).indicator (1 : (V → ℝ) → ℝ) ⟂ᵢ[labelMeasure V]
      (candidateEvent G w z c d q).indicator (1 : (V → ℝ) → ℝ) := by
  let S := candidateLabels G u v
  let T := candidateLabels G w z
  let f := (candidateEvent G u v a b p).indicator (1 : (V → ℝ) → ℝ)
  let g := (candidateEvent G w z c d q).indicator (1 : (V → ℝ) → ℝ)
  have hf : Measurable (f ∘ extendLabels S) :=
    (measurable_const.indicator (measurableSet_candidateEvent G u v a b p)).comp
      (measurable_extendLabels S)
  have hg : Measurable (g ∘ extendLabels T) :=
    (measurable_const.indicator (measurableSet_candidateEvent G w z c d q)).comp
      (measurable_extendLabels T)
  have hi := ((label_indep V).indepFun_finset S T h (fun k => measurable_pi_apply k)).comp hf hg
  have heqf : (fun x : V → ℝ => f (extendLabels S (fun k => x k))) = f := by
    funext x
    exact candidateEvent_indicator_restrict G u v a b p x
  have heqg : (fun x : V → ℝ => g (extendLabels T (fun k => x k))) = g := by
    funext x
    exact candidateEvent_indicator_restrict G w z c d q x
  change (fun x : V → ℝ => f (extendLabels S (fun k => x k))) ⟂ᵢ[labelMeasure V]
    (fun x : V → ℝ => g (extendLabels T (fun k => x k))) at hi
  rwa [heqf, heqg] at hi

end IrregularRegular
