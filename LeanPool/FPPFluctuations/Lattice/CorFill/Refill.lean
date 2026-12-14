/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.CorChart.Refill
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.InfinitePi

/-! Conditional failure and independence of the fresh coordinates used for activation
(corridors.tex, line 332). -/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP

theorem corFill_measure_refill_failure_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (A : Set (Edge 1)) {E : Set (Config 1)} (hE : MeasurableSet E) :
    P {ω | P {ξ | corRefill A ω ξ ∈ E} < (99 / 100 : ℝ≥0∞)} ≤
      P Eᶜ / (1 / 100 : ℝ≥0∞) := by
  let B := (fun ω : Config 1 × Config 1 => corRefill A ω.1 ω.2) ⁻¹' Eᶜ
  have hB : MeasurableSet B := hE.compl.preimage (measurable_corRefill A)
  let f (ω : Config 1) := P (Prod.mk ω ⁻¹' B)
  have hf : Measurable f := measurable_measure_prodMk_left hB
  have hmean : ∫⁻ ω, f ω ∂P = P Eᶜ := by
    rw [← Measure.prod_apply hB, ← Measure.map_apply (measurable_corRefill A) hE.compl,
      (corRefill_map_prod F P hP A).2]
  have hsub : {ω | P {ξ | corRefill A ω ξ ∈ E} < (99 / 100 : ℝ≥0∞)} ⊆
      {ω | (1 / 100 : ℝ≥0∞) ≤ f ω} := by
    intro ω hω
    let V := (corRefill A ω) ⁻¹' E
    have hV : MeasurableSet V := hE.preimage ((measurable_corRefill A).comp
      (measurable_const.prodMk measurable_id))
    have hadd : P V + f ω = 1 := by
      exact (measure_add_measure_compl hV).trans (measure_univ (μ := P))
    change P V < _ at hω
    change _ ≤ f ω
    by_contra! hsmall
    have hsum : P V + f ω < (99 / 100 : ℝ≥0∞) + 1 / 100 :=
      ENNReal.add_lt_add hω hsmall
    rw [hadd] at hsum
    have heq : (99 / 100 : ℝ≥0∞) + 1 / 100 = 1 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, ← add_mul, show (99 + 1 : ℝ≥0∞) = 100 by norm_num]
      exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    rw [heq] at hsum
    exact (lt_irrefl _ hsum)
  refine (measure_mono hsub).trans ?_
  rw [← hmean]
  exact meas_ge_le_lintegral_div hf.aemeasurable (by norm_num) (by norm_num)

theorem corFill_measure_not_good_le_of_tests (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (k N : ℤ) (x : Vertex 1) (r s : ℕ) (h u : ℝ) :
    P {ω | ¬corGood P μ k N x r s h u ω} ≤
      P {ω | ¬corFineUpper μ k N x r u ω} +
      (P {ω | ¬corFineLower μ k N x r s h ∅ ω} +
        P {ω | ¬corFineLower μ k N x r s h ∅ ω} / (1 / 100 : ℝ≥0∞)) := by
  let E := {ω | corFineLower μ k N x r s h ∅ ω}
  let U := {ω | ¬corFineUpper μ k N x r u ω}
  let M := {ω | P {ξ | corRefill (corFillEdges k N x r) ω ξ ∈ E} < (99 / 100 : ℝ≥0∞)}
  have hsub : {ω | ¬corGood P μ k N x r s h u ω} ⊆ U ∪ (Eᶜ ∪ M) := by
    intro ω hω
    by_contra htests
    have hmem : ω ∉ U ∧ ω ∉ Eᶜ ∧ ω ∉ M := by
      simpa only [mem_union, not_or] using htests
    exact hω ⟨not_not.mp hmem.1, not_not.mp hmem.2.1, le_of_not_gt hmem.2.2⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right ?_ _))
  exact (measure_union_le _ _).trans (add_le_add_right
    (corFill_measure_refill_failure_le F P hP _ (measurableSet_corFineLower ..)) _)

theorem corGood_measure_avoidance_ge {P : Measure (Config 1)} {μ : PtNorm 1} {k N : ℤ}
    {x : Vertex 1} {r s : ℕ} {h u : ℝ} {ω : Config 1} {A : Set (Edge 1)}
    (hω : corGood P μ k N x r s h u ω) :
    (99 / 100 : ℝ≥0∞) ≤
      P {ξ | corFineLower μ k N x r s h A (corRefill (corFillEdges k N x r) ω ξ)} :=
  hω.2.2.trans (measure_mono (fun _ hξ => corFineLower_mono_avoidance (empty_subset _) hξ))

/-- The projections of the iid field onto pairwise disjoint fixed edge sets are independent. -/
theorem corFill_iIndepFun_restrict (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) {ι : Type*}
    (S : ι → Set (Edge 1)) (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    iIndepFun (fun i (ω : Config 1) (e : S i) => ω e) P := by
  let edge : (i : ι) × S i → Edge 1 := fun k => k.2
  have hinj : Function.Injective edge := by
    rintro ⟨i, e⟩ ⟨j, f⟩ heq
    have hval : e.val = f.val := heq
    by_cases hij : i = j
    · subst j
      exact congrArg (Sigma.mk i) (Subtype.ext hval)
    · exact False.elim (Set.disjoint_left.mp (hS hij) e.property (hval.symm ▸ f.property))
  have hflat : Measurable (fun ω : Config 1 => fun k => ω (edge k)) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hmeas (i : ι) : Measurable (fun ω : Config 1 => fun e : S i => ω e) :=
    measurable_pi_iff.mpr fun e => measurable_pi_apply e.val
  rw [IsIIDWeights.eq_infinitePi hP, iIndepFun_iff_map_fun_eq_infinitePi_map hmeas]
  change (Measure.infinitePi fun _ : Edge 1 => F).map
    ((MeasurableEquiv.piCurry (fun (i : ι) (_ : S i) => ℝ≥0)) ∘ (fun ω k => ω (edge k))) =
    Measure.infinitePi (fun i => (Measure.infinitePi fun _ : Edge 1 => F).map
      (fun (ω : Config 1) (e : S i) => ω e))
  rw [← Measure.map_map (MeasurableEquiv.measurable _) hflat,
    Measure.map_infinitePi_infinitePi_of_inj hinj,
    Measure.infinitePi_map_piCurry (fun (i : ι) (_ : S i) => F)]
  congr 1
  funext i
  exact (Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : Edge 1 => F) (f := fun e : S i => e.val) Subtype.val_injective).symm

end FPPLattice
