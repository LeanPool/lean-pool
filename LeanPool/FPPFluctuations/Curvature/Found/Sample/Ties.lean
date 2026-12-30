/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Sample
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.WalkCost
import LeanPool.FPPFluctuations.Curvature.Found.Sample.Laws
import LeanPool.FPPFluctuations.Curvature.Found.Cond.Split
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Connections
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! Distinct paths from the same start almost surely have distinct secondary costs (pl:312–315). -/

public section

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem found_ae_sum_secondaryField_ne_of_mem_notMem
    (A B : Finset (Edge 1)) (e : Edge 1) (heA : e ∈ A) (heB : e ∉ B) :
    ∀ᵐ σ ∂secondaryFieldLaw, ∑ j ∈ A, (σ j : ℝ) ≠ ∑ j ∈ B, (σ j : ℝ) := by
  classical
  let p (j : Edge 1) := j ≠ e
  let R := (Subtype p → ℝ≥0)
  let μ : Measure R := Measure.infinitePi fun _ : Subtype p => secondaryLaw
  let eval (x : {j // ¬ p j} → ℝ≥0) : ℝ≥0 := x ⟨e, not_not_intro rfl⟩
  have heval : MeasurePreserving eval (Measure.infinitePi fun _ : {j // ¬ p j} => secondaryLaw)
      secondaryLaw := ⟨measurable_pi_apply _, Measure.infinitePi_map_eval _ _⟩
  have hsplit : MeasurePreserving
      (fun σ : Config 1 => (fun j : Subtype p => σ j, σ e)) secondaryFieldLaw
      (μ.prod secondaryLaw) :=
    ((MeasurePreserving.id μ).prod heval).comp
      (measurePreserving_piEquivPiSubtypeProd_infinitePi (fun _ : Edge 1 => secondaryLaw) p)
  let w (j : Edge 1) (r : R) : ℝ := if h : p j then (r ⟨j, h⟩ : ℝ) else 0
  have hw (j : Edge 1) : Measurable (w j) := by
    by_cases hj : p j
    · simpa only [w, dite_eq_left hj] using
        (measurable_pi_apply (⟨j, hj⟩ : Subtype p)).coe_nnreal_real
    · simpa only [w, dite_eq_right hj] using (measurable_const : Measurable fun _ : R => (0 : ℝ))
  let g (r : R) : ℝ := (∑ j ∈ B, w j r) - ∑ j ∈ A.erase e, w j r
  have hg : Measurable g := (Finset.measurable_sum _ fun j _ => hw j).sub
    (Finset.measurable_sum _ fun j _ => hw j)
  have hnull : ∀ᵐ q ∂μ.prod secondaryLaw, (q.2 : ℝ) ≠ g q.1 := by
    apply (ae_prod_iff_ae_ae
      ((measurableSet_eq_fun measurable_snd.coe_nnreal_real (hg.comp measurable_fst)).compl)).mpr
    exact ae_of_all _ fun r => by
      change secondaryLaw {x | ¬ (x : ℝ) ≠ g r} = 0
      apply measure_mono_null _ (secondaryLaw_singleton (g r).toNNReal)
      intro x hx
      have h : (x : ℝ) = g r := not_not.mp hx
      simp only [mem_singleton_iff, ← h, Real.toNNReal_coe]
  filter_upwards [hsplit.quasiMeasurePreserving.ae hnull] with σ hσ
  intro heq
  apply hσ
  have hrest (s : Finset (Edge 1)) (hs : e ∉ s) :
      ∑ j ∈ s, w j (fun j : Subtype p => σ j) = ∑ j ∈ s, (σ j : ℝ) :=
    Finset.sum_congr rfl fun j hj => by
      have hje : p j := fun h => hs (h ▸ hj)
      simp only [w, dite_eq_left hje]
  change (σ e : ℝ) = g (fun j : Subtype p => σ j)
  rw [show A = insert e (A.erase e) from (Finset.insert_erase heA).symm,
    Finset.sum_insert (Finset.notMem_erase _ _)] at heq
  dsimp only [g]
  rw [hrest B heB, hrest (A.erase e) (Finset.notMem_erase _ _)]
  exact eq_sub_iff_add_eq.mpr heq

variable (F : Measure ℝ≥0) [IsProbabilityMeasure F]

theorem ae_sum_secondary_injective :
    ∀ᵐ ω ∂sampleLaw F, ∀ A B : Finset (Edge 1), A ≠ B →
      ∑ e ∈ A, (secondaryField ω e : ℝ) ≠ ∑ e ∈ B, (secondaryField ω e : ℝ) := by
  refine (measurePreserving_secondaryField F).quasiMeasurePreserving.ae
    (p := fun σ => ∀ A B : Finset (Edge 1), A ≠ B →
      ∑ e ∈ A, (σ e : ℝ) ≠ ∑ e ∈ B, (σ e : ℝ)) ?_
  simp only [ae_all_iff]
  intro A B hAB
  by_cases hab : A ⊆ B
  · obtain ⟨e, heB, heA⟩ := Finset.not_subset.mp (fun hba => hAB (Finset.Subset.antisymm hab hba))
    exact (found_ae_sum_secondaryField_ne_of_mem_notMem B A e heB heA).mono fun _ h => h.symm
  · obtain ⟨e, heA, heB⟩ := Finset.not_subset.mp hab
    exact found_ae_sum_secondaryField_ne_of_mem_notMem A B e heA heB

theorem walkCost_eq_sum_of_isPath (σ : Config 1) {u v : Vertex 1}
    {p : (latticeGraph 1).Walk u v} (hp : p.IsPath) :
    walkCost σ p = ∑ e ∈ (p.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1)).toFinset, σ e := by
  have hnd : (p.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1)).Nodup := by
    apply List.Nodup.of_map Subtype.val
    simpa only [List.map_map, Function.comp_def, SimpleGraph.Walk.edges] using
      hp.isTrail.edges_nodup
  rw [List.sum_toFinset _ hnd, List.map_map]
  rfl

open SimpleGraph in
private theorem found_sigma_walk_eq_of_edges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u v v' : V} (p : G.Walk u v) (q : G.Walk u v') (hp : p.IsPath) (hq : q.IsPath)
    (he : p.edges.toFinset = q.edges.toFinset) :
    (⟨v, p⟩ : Σ w, G.Walk u w) = ⟨v', q⟩ := by
  induction p generalizing v' with
  | nil =>
    cases q with
    | nil => rfl
    | cons h q =>
      simp only [Walk.edges_nil, List.toFinset_nil, Walk.edges_cons, List.toFinset_cons] at he
      exact ((Finset.insert_nonempty _ _).ne_empty he.symm).elim
  | @cons u a v h p ih =>
    cases q with
    | nil =>
      simp only [Walk.edges_nil, List.toFinset_nil, Walk.edges_cons, List.toFinset_cons] at he
      exact ((Finset.insert_nonempty _ _).ne_empty he).elim
    | @cons _ b v' k q =>
      have hm : s(u, a) ∈ (q.cons k).edges := by
        rw [← List.mem_toFinset, ← he, List.mem_toFinset, Walk.edges_cons]
        exact List.mem_cons_self
      have hab : a = b := by
        simpa only [Walk.snd_cons] using hq.eq_snd_of_mem_edges hm
      subst b
      have herase := congrArg (fun s : Finset (Sym2 V) => s.erase s(u, a)) he
      simp only [Walk.edges_cons, List.toFinset_cons] at herase
      have hnp := hp.isTrail.edges_nodup
      have hnq := hq.isTrail.edges_nodup
      rw [Walk.edges_cons, List.nodup_cons] at hnp hnq
      rw [Finset.erase_insert (fun hm => hnp.1 (List.mem_toFinset.mp hm)),
          Finset.erase_insert (fun hm => hnq.1 (List.mem_toFinset.mp hm))] at herase
      exact congrArg (fun r : Σ w, G.Walk a w => (⟨r.1, r.2.cons h⟩ : Σ w, G.Walk u w))
        (ih q hp.of_cons hq.of_cons herase)

theorem ae_walkCost_secondary_ne_of_isPath :
    ∀ᵐ ω ∂sampleLaw F, ∀ (u v v' : Vertex 1) (p : (latticeGraph 1).Walk u v)
      (q : (latticeGraph 1).Walk u v'), p.IsPath → q.IsPath →
      (⟨v, p⟩ : Σ w, (latticeGraph 1).Walk u w) ≠ ⟨v', q⟩ →
      walkCost (secondaryField ω) p ≠ walkCost (secondaryField ω) q := by
  filter_upwards [ae_sum_secondary_injective F] with ω hω u v v' p q hp hq hpq
  let A := (p.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1)).toFinset
  let B := (q.darts.map fun d => (⟨d.edge, d.edge_mem⟩ : Edge 1)).toFinset
  have hAB : A ≠ B := by
    intro he
    apply hpq (found_sigma_walk_eq_of_edges p q hp hq ?_)
    have h := congrArg (Finset.image (Subtype.val : Edge 1 → _)) he
    simpa only [A, B, List.toFinset, Finset.image_toFinset, Multiset.map_coe, List.map_map,
      Function.comp_def, SimpleGraph.Walk.edges] using h
  intro he
  rw [walkCost_eq_sum_of_isPath _ hp, walkCost_eq_sum_of_isPath _ hq] at he
  exact hω A B hAB (by exact_mod_cast he)

end FPPCurvature
