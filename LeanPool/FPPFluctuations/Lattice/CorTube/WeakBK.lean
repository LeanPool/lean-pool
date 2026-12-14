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
public import LeanPool.FPPFluctuations.Lattice.BK.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Lattice.BK
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! Disjoint occurrence with weak thresholds for finite families of regional witnesses. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance

/-- Weak cheap-witness event for a finite collection of eligible edge sets. -/
def corTubeWeakWitness (T : Finset (Finset (Edge 1))) (t : ℝ) : Set (Config 1) :=
  {ω | ∃ S ∈ T, (∑ e ∈ S, (ω e : ℝ)) ≤ t}

/-- Simultaneous weak cheap-witness events with mutually disjoint eligible edge sets. -/
def corTubeDisjointWeakWitness {q : ℕ} (T : Fin q → Finset (Finset (Edge 1)))
    (t : Fin q → ℝ) : Set (Config 1) :=
  {ω | ∃ S : Fin q → Finset (Edge 1), (∀ i, S i ∈ T i) ∧
    Pairwise (fun i j => Disjoint (S i) (S j)) ∧ ∀ i, (∑ e ∈ S i, (ω e : ℝ)) ≤ t i}

private def corTubeStrictFamily (T : Finset (Finset (Edge 1))) (t : ℝ) :
    Set (Finset (Edge 1) × ℝ) :=
  {p | p.1 ∈ T ∧ p.2 = t}

private theorem corTube_mem_strictFamily (T : Finset (Finset (Edge 1)))
    (t : ℝ) (ω : Config 1) :
    ω ∈ witnessEvent (corTubeStrictFamily T t) ↔
      ∃ S ∈ T, (∑ e ∈ S, (ω e : ℝ)) < t := by
  constructor
  · rintro ⟨⟨S, b⟩, ⟨hS, rfl⟩, h⟩
    exact ⟨S, hS, h⟩
  · rintro ⟨S, hS, h⟩
    exact ⟨(S, t), ⟨hS, rfl⟩, h⟩

private theorem corTube_weak_eq_iInter (T : Finset (Finset (Edge 1))) (t : ℝ) :
    corTubeWeakWitness T t =
      ⋂ n : ℕ, witnessEvent (corTubeStrictFamily T (t + 1 / ((n : ℝ) + 1))) := by
  ext ω
  simp only [mem_iInter, corTube_mem_strictFamily]
  constructor
  · rintro ⟨S, hS, h⟩ n
    exact ⟨S, hS, h.trans_lt (lt_add_of_pos_right _ (by positivity))⟩
  · intro h
    obtain ⟨S, hS, hmin⟩ := T.exists_min_image (fun S => ∑ e ∈ S, (ω e : ℝ))
      (let ⟨U, hU, _⟩ := h 0; ⟨U, hU⟩)
    have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hz : (∑ e ∈ S, (ω e : ℝ)) - t ≤ 0 := ge_of_tendsto hlim <|
      Eventually.of_forall fun n => by
        obtain ⟨U, hU, hu⟩ := h n
        linarith only [hmin U hU, hu]
    exact ⟨S, hS, sub_nonpos.mp hz⟩

theorem measure_corTubeDisjointWeakWitness_le {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    {q : ℕ} (T : Fin q → Finset (Finset (Edge 1))) (t : Fin q → ℝ) :
    P (corTubeDisjointWeakWitness T t) ≤ ∏ i, P (corTubeWeakWitness (T i) (t i)) := by
  let W (n : ℕ) (i : Fin q) := corTubeStrictFamily (T i) (t i + 1 / ((n : ℝ) + 1))
  have hlimit (i : Fin q) :
      Tendsto (fun n => P (witnessEvent (W n i))) atTop
        (𝓝 (P (corTubeWeakWitness (T i) (t i)))) := by
    rw [corTube_weak_eq_iInter]
    refine tendsto_measure_iInter_atTop
      (fun n => (measurableSet_witnessEvent (W n i)).nullMeasurableSet) ?_
      ⟨0, measure_ne_top _ _⟩
    intro n m hnm ω hω
    obtain ⟨S, hS, hc⟩ := (corTube_mem_strictFamily _ _ _).mp hω
    apply (corTube_mem_strictFamily _ _ _).mpr
    refine ⟨S, hS, hc.trans_le (add_le_add_right ?_ _)⟩
    have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left hnm' _)
  apply ge_of_tendsto (ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
    (fun i _ => hlimit i) (fun _ _ => measure_ne_top _ _))
  apply Eventually.of_forall
  intro n
  exact (measure_mono (show corTubeDisjointWeakWitness T t ⊆ disjointWitnessEvent (W n) from by
    rintro ω ⟨S, hS, hd, hc⟩
    exact ⟨fun i => (S i, t i + 1 / ((n : ℝ) + 1)), fun i => ⟨hS i, rfl⟩, hd,
      fun i => (hc i).trans_lt (lt_add_of_pos_right _ (by positivity))⟩)).trans
        (measure_disjointWitnessEvent_le hP _)

end FPPLattice
