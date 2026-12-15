/-
Copyright (c) 2026 Jason Cantarella and Seth Nelson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Cantarella and Seth Nelson
-/

/-
Modified from designbynumbers/samc-lean for Lean Pool.
The original MIT copyright and permission notice follows.

MIT License

Copyright (c) 2026 Jason Cantarella and Seth Nelson

Permission is hereby granted, free of charge, to any person obtaining a copy of this
software and associated documentation files (the "Software"), to deal in the Software
without restriction, including without limitation the rights to use, copy, modify, merge,
publish, distribute, sublicense, and/or sell copies of the Software, and to permit persons
to whom the Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED,
INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR
PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE
FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR
OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
-/

module

public import LeanPool.Samc.EdgeSwapsCyclePaths
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Covering an edge by a gap on a two-factor cycle -/

@[expose] public section
noncomputable section
namespace Samc
open SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable

omit [Fintype V] in
/-- Split a chosen cycle path at a gap edge. The prefix, reversed, is the
gap-to-target path required in the first paragraph of Lemma 2.7. -/
lemma split_walk_at_edge {F : SimpleGraph V} {a b : V} (P : F.Walk a b)
    {e : Sym2 V} (he : e ∈ P.edges) :
    ∃ (u v : V) (Q : F.Walk a u) (R : F.Walk v b) (huv : F.Adj u v),
      P = Q.append (R.cons huv) ∧ e = s(u, v) := by
  induction P with
  | nil => simp at he
  | @cons a x b hax P ih =>
    rcases List.mem_cons.mp he with he | he
    · exact ⟨a, x, Walk.nil, P, hax, rfl, he⟩
    · obtain ⟨u, v, Q, R, huv, hP, he⟩ := ih he
      exact ⟨u, v, Q.cons hax, R, huv, by simp [hP], he⟩

/-- Once a path begins with the target edge and reaches a gap, reverse its
prefix through that gap and apply 2.6, keeping its occupied neighbor as guard. -/
lemma cover_path_initial_edge {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    {a b : V} (P : F.Walk a b) (hp : P.IsPath)
    (f : Sym2 V) (hfirst : P.edges.head? = some f) (hf : Occupied Γ f)
    (e : Sym2 V) (he : e ∈ P.edges) (hgap : ¬ Occupied Γ e)
    (d : V) (hguard : Γ.Adj a d) (hguard_ne : s(a, d) ≠ f) :
    ∃ D', IsGapSet G F k D' ∧ f ∈ D' ∧ BySwapsWithin G k P.edgeSet Γ (removeEdges F D') := by
  obtain ⟨u, v, Q, R, huv, hsplit, heq⟩ := split_walk_at_edge P he
  have hQ : ¬ Q.Nil := by
    intro hn
    cases Q with
    | nil =>
      have hfEq : s(a, v) = f := by simpa [hsplit] using hfirst
      exact hgap (heq ▸ hfEq ▸ hf)
    | cons => exact Walk.not_nil_cons hn
  let A := Q.concat huv
  have hP : P = A.append R := by simpa [A, Walk.concat_append] using hsplit
  have hpA : A.IsPath := (hP ▸ hp).of_append_left
  have hheadA : A.edges.head? = some f := by
    cases Q with
    | nil => exact (hQ Walk.Nil.nil).elim
    | cons hadj Q => simpa [hsplit, A, Walk.concat_eq_append] using hfirst
  have hlastA : A.edges.getLast? = some e := by
    simp only [A, Walk.edges_concat, List.concat_eq_append]
    rw [List.getLast?_append_of_ne_nil _ (by simp)]
    simp [heq]
  obtain ⟨D', hD', hfD', hr⟩ := transport_on_factor_path hF hΓ hsub A.reverse hpA.reverse
    e f (by simpa [List.head?_reverse] using hlastA)
    (by simpa [List.getLast?_eq_head?_reverse] using hheadA)
    hgap hf d hguard hguard_ne
  refine ⟨D', hD', hfD', hr.mono ?_⟩
  rw [Walk.edgeSet_reverse, hP, Walk.edgeSet_append]
  exact Set.subset_union_left

/-- In a finite 2-factor the connected components are precisely cycles.
This converts the degree definition to Mathlib's cycle API. -/
lemma factor_isCycles {G F : SimpleGraph V} (hF : IsTwoFactor G F) : F.IsCycles := by
  intro v _
  rw [F.ncard_neighborSet v, hF.2 v]

/-- Choose the orientation of the F-cycle so its first edge is the target.
This is the cyclic path choice e,f,e1,... made in the first case of 2.7. -/
lemma factor_cycle_starting_with {G F : SimpleGraph V} (hF : IsTwoFactor G F)
    (C : F.ConnectedComponent) {a b : V} (ha : a ∈ C.supp) (hab : F.Adj a b) :
    ∃ W : F.Walk a a, W.IsCycle ∧ W.snd = b ∧ W.toSubgraph.verts = C.supp := by
  have hcycles := factor_isCycles hF
  obtain ⟨W, hW, hverts⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
    ha ⟨b, hab⟩
  have haW : a ∈ W.toSubgraph.verts := hverts ▸ ha
  have habW := (hW.adj_toSubgraph_iff_of_isCycles hcycles haW b).mpr hab
  obtain ⟨W', hW', hsnd, hverts'⟩ := hW.exists_isCycle_snd_verts_eq habW
  exact ⟨W', hW', hsnd, hverts'.trans hverts⟩

omit [Fintype V] in
/-- Every edge of a walk in F stays on the component of its first vertex. -/
lemma walk_edges_in_cycle {F : SimpleGraph V} (C : F.ConnectedComponent)
    {a b : V} (P : F.Walk a b) (ha : a ∈ C.supp) :
    ∀ e ∈ P.edgeSet, CycleEdge F C e := by
  have hs : ∀ v ∈ P.support, v ∈ C.supp := by
    intro v hv
    have heq : F.connectedComponentMk a = F.connectedComponentMk v :=
      ConnectedComponent.sound (P.reachable_of_mem_support P.start_mem_support hv)
    exact heq.symm.trans ha
  intro e he
  induction e using Sym2.inductionOn with
  | _ v w =>
    exact cycleEdge_of_adj C (hs v (P.fst_mem_support_of_mem_edges he))
      (P.edges_subset_edgeSet he)

/-- First case of Lemma 2.7: if the target has an occupied neighbor and its
F-cycle has a gap, use the cycle path from that neighbor through the target
to the gap, then apply 2.6 in reverse order. Only that cycle is touched. -/
lemma cover_cycle_edge_with_occupied_neighbor {G F Γ : SimpleGraph V} {k : ℕ}
    (hF : IsTwoFactor G F) (hΓ : IsState G k Γ) (hsub : Γ ≤ F)
    (C : F.ConnectedComponent) (hgap : ∃ e, CycleEdge F C e ∧ Gap G Γ e)
    {a b d : V} (ha : a ∈ C.supp) (hab : Γ.Adj a b) (had : Γ.Adj a d) (hbd : b ≠ d) :
    ∃ D', IsGapSet G F k D' ∧ s(a, b) ∈ D' ∧
      BySwapsWithin G k {e | CycleEdge F C e} Γ (removeEdges F D') := by
  obtain ⟨W, hW, hsnd, hverts⟩ := factor_cycle_starting_with hF C ha (hsub hab)
  have hcycles := factor_isCycles hF
  have hfull : ∀ v ∈ C.supp, ∀ w, F.Adj v w → W.toSubgraph.Adj v w := by
    intro v hv w hvw
    exact (hW.adj_toSubgraph_iff_of_isCycles hcycles (hverts ▸ hv) w).mpr hvw
  have hdW : d ∈ W.toSubgraph.neighborSet a := hfull a ha d (hsub had)
  rw [hW.neighborSet_toSubgraph_endpoint, Set.mem_insert_iff, Set.mem_singleton_iff,
    hsnd] at hdW
  have hpen : W.penultimate = d := (hdW.resolve_left hbd.symm).symm
  have hlastAdj : F.Adj W.penultimate a := by rw [hpen]; exact hsub had.symm
  let P := W.dropLast
  have hdecomp : W.edges = P.edges ++ [s(d, a)] := by
    have heq := congrArg (fun R => R.edges) (Walk.concat_dropLast hlastAdj)
    simpa only [Walk.edges_concat, List.concat_eq_append, hpen] using heq.symm
  have hkeep : ∀ e ∈ W.edges, e ≠ s(d, a) → e ∈ P.edges := by
    intro e he hne
    rw [hdecomp, List.mem_append, List.mem_singleton] at he
    exact he.resolve_right hne
  have htarget : s(a, b) ∈ P.edges := by
    apply hkeep _ (Walk.adj_toSubgraph_iff_mem_edges.mp (hfull a ha b (hsub hab)))
    simp [hbd, had.ne]
  have hp : P.IsPath := hW.isPath_dropLast
  have hfirst : P.edges.head? = some s(a, b) := by
    rw [List.head?_eq_some_head (List.ne_nil_of_mem htarget), Walk.head_edges_eq_mk_start_snd,
      ← hp.eq_snd_of_mem_edges htarget]
  obtain ⟨e, heC, hegap⟩ := hgap
  have heW : e ∈ W.edges := by
    induction e using Sym2.inductionOn with
    | _ v w =>
      exact Walk.adj_toSubgraph_iff_mem_edges.mp
        (hfull v (heC.2 v (Sym2.mem_mk_left v w)) w heC.1)
  have heP : e ∈ P.edges := hkeep e heW (by
    intro heq
    exact hegap.2 (heq ▸ (show Occupied Γ s(d, a) from had.symm)))
  obtain ⟨D', hD', hf, hr⟩ := cover_path_initial_edge hF hΓ hsub P hp s(a, b)
    hfirst hab e heP hegap.2 d had (by simp [hbd.symm, hab.ne])
  exact ⟨D', hD', hf, hr.mono (walk_edges_in_cycle C P ha)⟩

end Samc
