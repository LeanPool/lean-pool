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
import LeanPool.FPPFluctuations.Lattice.CorFill.Refill
public import Mathlib.Probability.Independence.Basic
import LeanPool.FPPFluctuations.Lattice.CorChart.Refill

/-! Independence of local events on disjoint coordinate sets, including the fresh
edge event and the avoidance test used for activation. -/

public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

theorem corFill_iIndepSet_of_local (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F) {ι : Type*}
    (S : ι → Set (Edge 1)) (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (E : ι → Set (Config 1)) (hE : ∀ i, MeasurableSet (E i))
    (hlocal : ∀ i ω ξ, (∀ e ∈ S i, ω e = ξ e) → (ω ∈ E i ↔ ξ ∈ E i)) :
    iIndepSet E P := by
  classical
  let extend (i : ι) (w : S i → ℝ≥0) : Config 1 :=
    fun e => if he : e ∈ S i then w ⟨e, he⟩ else 0
  have hext (i : ι) : Measurable (extend i) := by
    refine measurable_pi_iff.mpr fun e => ?_
    by_cases h : e ∈ S i
    · simpa only [extend, dite_eq_left h] using measurable_pi_apply (⟨e, h⟩ : S i)
    · simpa only [extend, dite_eq_right h] using (measurable_const (a := (0 : ℝ≥0)))
  let restrict (i : ι) (ω : Config 1) (e : S i) := ω e
  have heq (i : ι) : E i = restrict i ⁻¹' (extend i ⁻¹' E i) := by
    ext ω
    apply hlocal i
    intro e he
    simp [restrict, extend, he]
  refine (iIndepSet_iff_meas_biInter hE).mpr fun s => ?_
  rw [show E = (fun i => restrict i ⁻¹' (extend i ⁻¹' E i)) from funext heq]
  exact (corFill_iIndepFun_restrict F P hP S hS).measure_inter_preimage_eq_mul s
    (fun i _ => (hE i).preimage (hext i))

theorem corFill_indepSet_of_local (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {A B : Set (Edge 1)} (hAB : Disjoint A B) {E G : Set (Config 1)}
    (hE : MeasurableSet E) (hG : MeasurableSet G)
    (hEl : ∀ ω ξ, (∀ e ∈ A, ω e = ξ e) → (ω ∈ E ↔ ξ ∈ E))
    (hGl : ∀ ω ξ, (∀ e ∈ B, ω e = ξ e) → (ω ∈ G ↔ ξ ∈ G)) :
    IndepSet E G P := by
  let S : Bool → Set (Edge 1) := fun b => cond b B A
  let V : Bool → Set (Config 1) := fun b => cond b G E
  have hS : Pairwise fun i j => Disjoint (S i) (S j) := by
    intro i j hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hAB
    · exact hAB.symm
    · exact (hij rfl).elim
  have hVm (i : Bool) : MeasurableSet (V i) := by cases i; exacts [hE, hG]
  have hVl (i : Bool) : ∀ ω ξ, (∀ e ∈ S i, ω e = ξ e) → (ω ∈ V i ↔ ξ ∈ V i) := by
    cases i
    exacts [hEl, hGl]
  apply (indepSet_iff_measure_inter_eq_mul hE hG P).mpr
  have hf := (corFill_iIndepSet_of_local F P hP S hS V hVm hVl).meas_biInter {false, true}
  have hset : (⋂ i ∈ ({false, true} : Finset Bool), V i) = E ∩ G := by
    ext ω
    simp only [mem_iInter, mem_inter_iff]
    exact ⟨fun h => ⟨h false (by simp), h true (by simp)⟩,
      fun h i _ => by cases i; exacts [h.1, h.2]⟩
  rw [hset, Finset.prod_pair (by decide : false ≠ true)] at hf
  exact hf

theorem corFill_indepSet_avoidance (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1)
    (k N : ℤ) (x : Vertex 1) (r s : ℕ) (h : ℝ) (ω : Config 1)
    (A : Set (Edge 1)) {E : Set (Config 1)} (hE : MeasurableSet E)
    (hlocal : ∀ ξ ζ, (∀ e ∈ A, ξ e = ζ e) → (ξ ∈ E ↔ ζ ∈ E)) :
    IndepSet {ξ | corFineLower μ k N x r s h A (corRefill (corFillEdges k N x r) ω ξ)}
      E P := by
  have hmeas : Measurable (corRefill (corFillEdges k N x r) ω) :=
    (measurable_corRefill _).comp (measurable_const.prodMk measurable_id)
  refine corFill_indepSet_of_local F P hP (disjoint_sdiff_left : Disjoint (corFillEdges k N x s \
    A) A)
    ((measurableSet_corFineLower ..).preimage hmeas) hE ?_ hlocal
  intro ξ ζ hξ
  apply corFineLower_congr
  intro e he
  by_cases her : e ∈ corFillEdges k N x r
  · rw [corRefill_apply_mem ω ξ her, corRefill_apply_mem ω ζ her, hξ e he]
  · rw [corRefill_apply_notMem ω ξ her, corRefill_apply_notMem ω ζ her]

end FPPLattice
