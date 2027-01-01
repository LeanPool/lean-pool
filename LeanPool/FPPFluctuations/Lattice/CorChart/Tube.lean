/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Tube events with literal weak cost thresholds and disjoint edge witnesses. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem continuous_corPointRadius (k : ℤ) : Continuous (corPointRadius k) := by
  have hj : Continuous (fun x : Pt 1 => x.snd 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp (WithLp.continuous_snd 2 ℝ
      (EuclideanSpace ℝ (Fin 1)))
  exact ((WithLp.continuous_fst 2 ℝ (EuclideanSpace ℝ (Fin 1))).add (continuous_const.mul
    hj)).abs.max hj.abs

/-- Each center on the chord determines a closed chart ball in the ambient point space. -/
theorem isClosed_corPointRadius_ball (k : ℤ) (x : Pt 1) (h : ℝ) :
    IsClosed {y : Pt 1 | corPointRadius k (y - x) ≤ h} :=
  isClosed_le ((continuous_corPointRadius k).comp (continuous_id.sub continuous_const))
    continuous_const

theorem corTube_eq_iUnion (k : ℤ) (z : Vertex 1) (h : ℝ) :
    corTube k z h = ⋃ t : Icc (0 : ℝ) 1,
      point ⁻¹' {y : Pt 1 | corPointRadius k (y - (t : ℝ) • point z) ≤ h} := by
  ext u
  simp only [corTube, mem_ofPred_eq, mem_iUnion, mem_preimage, Subtype.exists, exists_prop]

theorem corTube_mono (k : ℤ) (z : Vertex 1) {h h' : ℝ} (hh : h ≤ h') :
    corTube k z h ⊆ corTube k z h' := by
  rintro u ⟨t, ht, hu⟩
  exact ⟨t, ht, hu.trans hh⟩

private theorem cor_walkCost_mono {ω ξ : Config 1} {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v)
    (h : ∀ e : Edge 1, e.val ∈ γ.edges → ω e ≤ ξ e) : walkCost ω γ ≤ walkCost ξ γ := by
  induction γ with
  | nil => exact le_rfl
  | cons hadj p ih =>
    rw [walkCost_cons, walkCost_cons]
    refine add_le_add (h _ ?_) (ih fun e he => h e ?_)
    · rw [Walk.edges_cons]
      exact List.mem_cons_self
    · rw [Walk.edges_cons]
      exact List.mem_cons_of_mem _ he

private theorem cor_measurableSet_const (p : Prop) : MeasurableSet { _ω : Config 1 | p } := by
  classical
  by_cases hp : p
  · simp [hp]
  · simp [hp]

private theorem measurableSet_cor_walkCost_le {u v : Vertex 1}
    (γ : (latticeGraph 1).Walk u v) (s : ℝ) :
    MeasurableSet {ω : Config 1 | (walkCost ω γ : ℝ) ≤ s} :=
  measurableSet_le (measurable_walkCost γ).coe_nnreal_real measurable_const

theorem measurableSet_corCheapPath (A : Set (Edge 1)) (u v : Vertex 1) (s : ℝ) :
    MeasurableSet (corCheapPath A u v s) := by
  have heq : corCheapPath A u v s = ⋃ γ : (latticeGraph 1).Walk u v,
      {ω | γ.IsPath ∧ corWalkIn A γ ∧ (walkCost ω γ : ℝ) ≤ s} := by
    ext ω
    simp only [corCheapPath, mem_ofPred_eq, mem_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun γ => ?_
  exact (cor_measurableSet_const _).inter
    ((cor_measurableSet_const _).inter (measurableSet_cor_walkCost_le γ s))

theorem measurableSet_corCheapPair (μ : PtNorm 1) (A : Set (Edge 1)) (B : Set (Vertex 1))
    (saving : ℝ) : MeasurableSet (corCheapPair μ A B saving) := by
  let cost (u v : B) : ℝ := μ.val (point (v.val - u.val)) - saving
  have heq : corCheapPair μ A B saving = ⋃ u : B, ⋃ v : B, ⋃ u' : B, ⋃ v' : B,
      ⋃ γ : (latticeGraph 1).Walk u.val v.val, ⋃ γ' : (latticeGraph 1).Walk u'.val v'.val,
      {ω | (γ.IsPath ∧ γ'.IsPath ∧ corWalkIn A γ ∧ corWalkIn A γ' ∧
        List.Disjoint γ.edges γ'.edges) ∧
        (walkCost ω γ : ℝ) ≤ cost u v ∧ (walkCost ω γ' : ℝ) ≤ cost u' v'} := by
    ext ω
    simp only [corCheapPair, cost, mem_iUnion, mem_ofPred_eq, and_assoc]
  rw [heq]
  refine MeasurableSet.iUnion fun u => MeasurableSet.iUnion fun v =>
    MeasurableSet.iUnion fun u' => MeasurableSet.iUnion fun v' =>
    MeasurableSet.iUnion fun γ => MeasurableSet.iUnion fun γ' => ?_
  exact (cor_measurableSet_const _).inter
    ((measurableSet_cor_walkCost_le γ (cost u v)).inter
      (measurableSet_cor_walkCost_le γ' (cost u' v')))

private theorem corWalkIn.mem_edge {A : Set (Edge 1)} {u v : Vertex 1}
    {γ : (latticeGraph 1).Walk u v} (hγ : corWalkIn A γ) {e : Edge 1}
    (he : e.val ∈ γ.edges) : e ∈ A := by
  rw [Walk.edges, List.mem_map] at he
  obtain ⟨d, hd, heq⟩ := he
  have hedge : (⟨d.edge, d.edge_mem⟩ : Edge 1) = e := Subtype.ext heq
  exact hedge ▸ hγ d hd

theorem mem_corCheapPath_of_le {A : Set (Edge 1)} {u v : Vertex 1} {s : ℝ}
    {ω ξ : Config 1} (h : ∀ e ∈ A, ω e ≤ ξ e)
    (hξ : ξ ∈ corCheapPath A u v s) : ω ∈ corCheapPath A u v s := by
  obtain ⟨γ, hp, hγ, hc⟩ := hξ
  refine ⟨γ, hp, hγ, le_trans ?_ hc⟩
  exact_mod_cast cor_walkCost_mono γ (fun e he => h e (hγ.mem_edge he))

theorem mem_corCheapPair_of_le {μ : PtNorm 1} {A : Set (Edge 1)} {B : Set (Vertex 1)}
    {saving : ℝ} {ω ξ : Config 1} (h : ∀ e ∈ A, ω e ≤ ξ e)
    (hξ : ξ ∈ corCheapPair μ A B saving) : ω ∈ corCheapPair μ A B saving := by
  obtain ⟨u, v, u', v', γ, γ', hp, hp', hγ, hγ', hd, hc, hc'⟩ := hξ
  refine ⟨u, v, u', v', γ, γ', hp, hp', hγ, hγ', hd, le_trans ?_ hc, le_trans ?_ hc'⟩
  · exact_mod_cast cor_walkCost_mono γ (fun e he => h e (hγ.mem_edge he))
  · exact_mod_cast cor_walkCost_mono γ' (fun e he => h e (hγ'.mem_edge he))

end FPPLattice
