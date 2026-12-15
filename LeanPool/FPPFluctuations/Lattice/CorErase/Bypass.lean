/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.CorChart.PassageTime
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Comparing corridor passage times under a refill by cutting at visits to the resampled set. -/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP SimpleGraph

theorem corErase_walkCost_congr_of_darts {B : Set (Vertex 1)} {x y : Vertex 1}
    {old new : Config 1}
    (hout : ∀ e ∉ corInternalEdges B, old e = new e)
    (γ : (latticeGraph 1).Walk x y)
    (hγ : ∀ d ∈ γ.darts, d.fst ∉ B) :
    walkCost old γ = walkCost new γ := by
  apply walkCost_congr
  intro e he
  rw [Walk.edges, List.mem_map] at he
  obtain ⟨d, hd, heq⟩ := he
  apply hout
  intro he
  exact hγ d hd (he d.fst (heq ▸ Sym2.mem_mk_left _ _))

theorem corErase_exists_first_visit (S : Vertex 1 → Prop) {x y : Vertex 1}
    (γ : (latticeGraph 1).Walk x y) (h : ∃ z ∈ γ.support, S z) :
    ∃ z, S z ∧ ∃ (pre : (latticeGraph 1).Walk x z) (post : (latticeGraph 1).Walk z y),
      pre.append post = γ ∧ ∀ d ∈ pre.darts, ¬ S d.fst := by
  classical
  induction γ with
  | nil =>
    obtain ⟨z, hz, hzS⟩ := h
    simp only [Walk.support_nil, List.mem_singleton] at hz
    subst z
    exact ⟨_, hzS, .nil, .nil, rfl, by simp⟩
  | @cons x u y hadj tail ih =>
    by_cases hx : S x
    · exact ⟨x, hx, .nil, .cons hadj tail, rfl, by simp⟩
    · have htail : ∃ z ∈ tail.support, S z := by
        obtain ⟨z, hz, hzS⟩ := h
        rw [Walk.support_cons, List.mem_cons] at hz
        exact hz.elim (fun h => False.elim (hx (h ▸ hzS))) (fun h => ⟨z, h, hzS⟩)
      obtain ⟨z, hz, pre, post, heq, hpre⟩ := ih htail
      refine ⟨z, hz, .cons hadj pre, post, ?_, ?_⟩
      · rw [Walk.cons_append, heq]
      · intro d hd
        rw [Walk.darts_cons, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact hx
        · exact hpre d hd

theorem corErase_inStrip_of_mem_support {k N : ℤ} {x y z : Vertex 1}
    (hx : corInStrip k 0 N x) (γ : (latticeGraph 1).Walk x y) (hγ : corWalkIn (corStripEdges k 0 N)
      γ)
    (hz : z ∈ γ.support) : corInStrip k 0 N z := by
  induction γ with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ hx
  | @cons x u y hadj tail ih =>
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · have hu := (hγ ⟨(x, u), hadj⟩ (by rw [Walk.darts_cons]; exact List.mem_cons_self)).1 _
        (Sym2.mem_mk_right _ _)
      exact ih hu (fun d hd => hγ d (List.mem_cons_of_mem _ hd)) hz

/-- A uniform new-field cost for joining pairs inside the set bounds the increase
of every strip distance under replacement of the internal edges. -/
theorem corErase_time_le_add_of_exterior {B : Set (Vertex 1)} {k N : ℤ}
    {old new : Config 1} {M : ℝ≥0∞}
    (hout : ∀ e ∉ corInternalEdges B, old e = new e)
    (hnew : ∀ x y, corInStrip k 0 N x → corInStrip k 0 N y → x ∈ B →
      y ∈ B → corTime k 0 N new x y ≤ M)
    {x y : Vertex 1} (hx : corInStrip k 0 N x) :
    corTime k 0 N new x y ≤ corTime k 0 N old x y + M := by
  classical
  change _ ≤ (⨅ (γ : (latticeGraph 1).Walk x y) (_ : corWalkIn (corStripEdges k 0 N) γ),
    (walkCost old γ : ℝ≥0∞)) + M
  simp only [ENNReal.iInf_add]
  refine le_iInf₂ fun γ hγ => ?_
  by_cases hvis : ∃ z ∈ γ.support, z ∈ B
  · obtain ⟨a, ha, pre, rest, hγeq, hpre⟩ := corErase_exists_first_visit _ γ hvis
    have hrest : corWalkIn (corStripEdges k 0 N) rest := fun d hd =>
      hγ d (by rw [← hγeq, Walk.darts_append]; exact List.mem_append_right _ hd)
    have hpres : corWalkIn (corStripEdges k 0 N) pre := fun d hd =>
      hγ d (by rw [← hγeq, Walk.darts_append]; exact List.mem_append_left _ hd)
    have has := corErase_inStrip_of_mem_support hx pre hpres pre.end_mem_support
    have hvisit : ∃ z ∈ rest.reverse.support, z ∈ B :=
      ⟨a, rest.reverse.end_mem_support, ha⟩
    obtain ⟨b, hb, postRev, midRev, hreq, hpost⟩ :=
      corErase_exists_first_visit _ rest.reverse hvisit
    have hpostS : corWalkIn (corStripEdges k 0 N) postRev := fun d hd => hrest.reverse d
      (by rw [← hreq, Walk.darts_append]; exact List.mem_append_left _ hd)
    have hbrest : b ∈ rest.support := by
      have hb' : b ∈ rest.reverse.support := by
        rw [← hreq, Walk.mem_support_append_iff]
        exact Or.inr midRev.start_mem_support
      simpa only [Walk.support_reverse, List.mem_reverse] using hb'
    have hbs := corErase_inStrip_of_mem_support has rest hrest hbrest
    have hpreCost := corErase_walkCost_congr_of_darts hout pre hpre
    have hpostCost := corErase_walkCost_congr_of_darts hout postRev hpost
    have hcost : (walkCost old pre : ℝ≥0∞) + (walkCost old postRev : ℝ≥0∞) ≤
        (walkCost old γ : ℝ≥0∞) := by
      have hrestCost : walkCost old rest = walkCost old postRev + walkCost old midRev := by
        rw [← walkCost_reverse old rest, ← hreq, walkCost_append]
      rw [← hγeq, walkCost_append, hrestCost, ENNReal.coe_add, ENNReal.coe_add, ← add_assoc]
      exact le_self_add
    calc
      _ ≤ corTime k 0 N new x a + corTime k 0 N new a y := corTimeIn_triangle _ _ _ _ _
      _ ≤ (walkCost new pre : ℝ≥0∞) + (corTime k 0 N new a b + (walkCost new postRev : ℝ≥0∞)) :=
        add_le_add (corTimeIn_le_walkCost _ hpres)
          ((corTimeIn_triangle _ _ _ _ _).trans (add_le_add_right
            (by simpa only [walkCost_reverse] using (corTimeIn_le_walkCost new hpostS.reverse)) _))
      _ ≤ (walkCost old pre : ℝ≥0∞) + (M + (walkCost old postRev : ℝ≥0∞)) := by
        rw [← hpreCost, ← hpostCost]
        exact add_le_add_right (add_le_add_left (hnew a b has hbs ha hb) _) _
      _ ≤ _ := by
        rw [add_comm M, ← add_assoc]
        exact add_le_add_left hcost _
  · have hcost := corErase_walkCost_congr_of_darts hout γ fun d hd h =>
        hvis ⟨d.fst, γ.dart_fst_mem_support_of_mem_darts hd, h⟩
    exact (corTimeIn_le_walkCost new hγ).trans (by rw [← hcost]; exact le_self_add)

end FPPLattice
