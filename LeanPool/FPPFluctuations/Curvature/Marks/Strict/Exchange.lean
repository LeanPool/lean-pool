/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Cutoff
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Splice
import LeanPool.FPPFluctuations.Curvature.Approach.Effect.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Arrivals
import LeanPool.FPPFluctuations.Curvature.Identity.Options.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.Tactic.Linarith

/-! Prefix exchange at an edge in a common layer copy (pl:4301–4303). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem strict_split_edge_parts {L : ℕ} {i j : ℤ} {a b u v : Vertex 1}
    (q : (latticeGraph 1).Walk a u) (r : (latticeGraph 1).Walk v b)
    (h : (latticeGraph 1).Adj u v)
    (hp : IsLayeredWalk L i j (q.append (h.toWalk.append r))) :
    let l := layerOf L ⟨s(u, v), h⟩
    i ≤ l ∧ l < j ∧ IsLayeredWalk L i (l + 1) q ∧
      IsLayeredWalk L i (l + 1) (q.append h.toWalk) ∧
      IsLayeredWalk L l j r ∧ IsLayeredWalk L l j (h.toWalk.append r) := by
  let d : (latticeGraph 1).Dart := ⟨(u, v), h⟩
  let l := layerOf L ⟨d.edge, d.edge_mem⟩
  have hd : d ∈ (h.toWalk.append r).darts := by simp [d, SimpleGraph.Adj.toWalk]
  have hd' : d ∈ (q.append (h.toWalk.append r)).darts := by
    rw [Walk.darts_append]
    exact List.mem_append_right _ hd
  have hil := (hp.1 d hd').2.1
  have hlj := (hp.1 d hd').2.2
  have hfull : IsLayeredWalk L i j ((q.append h.toWalk).append r) := by
    rwa [← Walk.append_assoc]
  have hq : IsLayeredWalk L i (l + 1) q := by
    have hsub : IsLayeredWalk L i j q := approach_layered_sublist hp (by
      rw [Walk.darts_append]
      exact List.sublist_append_left _ _)
    refine ⟨fun e he => ⟨(hsub.1 e he).1, (hsub.1 e he).2.1, ?_⟩, hsub.2⟩
    exact Int.lt_add_one_iff.mpr (approach_dart_layers_ordered hp he hd)
  have hr : IsLayeredWalk L l j r := by
    have hsub : IsLayeredWalk L i j r := approach_layered_sublist hfull (by
      rw [Walk.darts_append]
      exact List.sublist_append_right _ _)
    have hdm : d ∈ (q.append h.toWalk).darts := by simp [d, SimpleGraph.Adj.toWalk]
    refine ⟨fun e he => ⟨(hsub.1 e he).1, approach_dart_layers_ordered hfull hdm he,
      (hsub.1 e he).2.2⟩, hsub.2⟩
  have hm : IsLayeredWalk L l (l + 1) h.toWalk := by
    have hdnon : ¬IsJoiningVertical L ⟨s(u, v), h⟩ := (hp.1 d hd').1
    have hD : h.toWalk.darts = [d] := rfl
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [hD, List.mem_singleton] at ha
      subst a
      exact ⟨hdnon, le_rfl, lt_add_one _⟩
    · rw [hD]
      exact List.pairwise_singleton _ _
  exact ⟨hil, hlj, hq, approach_append_overlapping_layer hil (lt_add_one _) hq hm,
    hr, approach_append_overlapping_layer le_rfl hlj hm hr⟩

private theorem strict_split_at_edge {L : ℕ} {i j : ℤ}
    {a b u v : Vertex 1} {p : (latticeGraph 1).Walk a b}
    (hp : IsLayeredWalk L i j p) (h : (latticeGraph 1).Adj u v) (he : s(u, v) ∈ p.edges) :
    let l := layerOf L ⟨s(u, v), h⟩
    i ≤ l ∧ l < j ∧
      ∃ (q : (latticeGraph 1).Walk a u) (r : (latticeGraph 1).Walk u b),
        p = q.append r ∧ IsLayeredWalk L i (l + 1) q ∧ IsLayeredWalk L l j r := by
  dsimp only
  rcases (Walk.isSubwalk_toWalk_iff_mem_edges h).mpr he with ⟨q, r, rfl⟩ | ⟨q, r, rfl⟩
  · rw [← Walk.append_assoc] at hp
    obtain ⟨hil, hlj, hq, _, _, hr⟩ := strict_split_edge_parts q r h hp
    exact ⟨hil, hlj, q, h.toWalk.append r, (Walk.append_assoc ..).symm, hq, hr⟩
  · rw [← Walk.append_assoc] at hp
    obtain ⟨hil, hlj, _, hq, hr, _⟩ := strict_split_edge_parts q r h.symm hp
    have hedge : (⟨s(v, u), h.symm⟩ : Edge 1) = ⟨s(u, v), h⟩ := Subtype.ext (Sym2.eq_swap ..)
    rw [hedge] at hil hlj hq hr
    exact ⟨hil, hlj, q.append h.symm.toWalk, r, rfl, hq, hr⟩

private theorem strict_arrival_le_prefix {μ : PtNorm 1} {t : ℝ} {L i : ℕ} {pr : LayerProblem}
    {J : Cls} {ω : Config 1} {a z : ℤ}
    {p : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L i z)} (hp : IsLayeredWalk L 0 i p) :
    arrival μ t L pr J ω i z ≤ arrival μ t L pr J ω 0 a + (kernelCost μ t ω p : EReal) := by
  rw [arrival_eq_iInf_layeredWalk]
  exact iInf_le_of_le a (iInf₂_le p hp)

/-- Any common edge gives a splice at its endpoint within the same layer copy for both prefixes. -/
theorem strict_exchange_of_common_edge (μ : PtNorm 1) (t : ℝ) (L i : ℕ)
    (pr : LayerProblem) (ω : Config 1) {a a' z z' : ℤ}
    (πA : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L i z))
    (πB : (latticeGraph 1).Walk (cutSite L 0 a') (cutSite L i z'))
    (hA : IsLayeredWalk L 0 i πA) (hB : IsLayeredWalk L 0 i πB)
    (hvA : arrival μ t L pr .A ω 0 a + (kernelCost μ t ω πA : EReal) = arrival μ t L pr .A ω i z)
    (hvB : arrival μ t L pr .B ω 0 a' + (kernelCost μ t ω πB : EReal) = arrival μ t L pr .B ω i z')
    {e : Sym2 (Vertex 1)} (heA : e ∈ πA.edges) (heB : e ∈ πB.edges) :
    arrival μ t L pr .A ω i z' + arrival μ t L pr .B ω i z ≤
      arrival μ t L pr .A ω i z + arrival μ t L pr .B ω i z' := by
  induction e using Sym2.ind with
  | mk u v =>
    have h := πA.adj_of_mem_edges heA
    obtain ⟨hil, hlj, qA, rA, rfl, hqA, hrA⟩ := strict_split_at_edge hA h heA
    obtain ⟨_, _, qB, rB, rfl, hqB, hrB⟩ := strict_split_at_edge hB h heB
    have hAB := strict_arrival_le_prefix (μ := μ) (t := t) (pr := pr) (ω := ω) (J := .A)
      (approach_append_overlapping_layer hil hlj hqA hrB)
    have hBA := strict_arrival_le_prefix (μ := μ) (t := t) (pr := pr) (ω := ω) (J := .B)
      (approach_append_overlapping_layer hil hlj hqB hrA)
    rw [← hvA, ← hvB]
    refine (add_le_add hAB hBA).trans_eq ?_
    simp only [options_kernelCost_append, EReal.coe_add]
    ac_rfl

/-- Opposite strict labels force every pair of minimizing prefixes to be edge-disjoint. -/
theorem strict_prefixes_edge_disjoint (μ : PtNorm 1) (t : ℝ) (L i : ℕ)
    (pr : LayerProblem) (ω : Config 1) (b : ℝ) {a a' z z' : ℤ}
    (hfin : ∀ (J : Cls) (y : ℤ), arrival μ t L pr J ω i y ≠ ⊥ ∧ arrival μ t L pr J ω i y ≠ ⊤)
    (hz : arrival μ t L pr .A ω i z < arrival μ t L pr .B ω i z + (b : EReal))
    (hz' : arrival μ t L pr .B ω i z' + (b : EReal) ≤ arrival μ t L pr .A ω i z')
    (πA : (latticeGraph 1).Walk (cutSite L 0 a) (cutSite L i z))
    (πB : (latticeGraph 1).Walk (cutSite L 0 a') (cutSite L i z'))
    (hA : IsLayeredWalk L 0 i πA) (hB : IsLayeredWalk L 0 i πB)
    (hvA : arrival μ t L pr .A ω 0 a + (kernelCost μ t ω πA : EReal) = arrival μ t L pr .A ω i z)
    (hvB : arrival μ t L pr .B ω 0 a' + (kernelCost μ t ω πB : EReal) = arrival μ t L pr .B ω i z')
      :
    ∀ e ∈ πA.edges, e ∉ πB.edges := by
  intro e heA heB
  have hex := strict_exchange_of_common_edge μ t L i pr ω πA πB hA hB hvA hvB heA heB
  have hr (J : Cls) (y : ℤ) := EReal.coe_toReal (hfin J y).2 (hfin J y).1
  rw [← hr .A z, ← hr .B z, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hz
  rw [← hr .A z', ← hr .B z', ← EReal.coe_add, EReal.coe_le_coe_iff] at hz'
  rw [← hr .A z, ← hr .B z, ← hr .A z', ← hr .B z',
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hex
  linarith only [hz, hz', hex]

end FPPCurvature
