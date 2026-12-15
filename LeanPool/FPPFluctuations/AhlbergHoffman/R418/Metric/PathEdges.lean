/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Sort

/-!
# Paths are determined by their edge sets

For a simple graph, two paths with the same endpoints and the same set of edges are equal; and the
walks between two fixed vertices of a countable vertex type form a countable type.
-/

@[expose] public section

namespace AhlbergHoffman.R418

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

theorem eq_of_edges_toFinset_eq [DecidableEq V] :
    ∀ {u v : V} (p q : G.Walk u v), p.IsPath → q.IsPath →
      p.edges.toFinset = q.edges.toFinset → p = q
  | _, _, .nil, q, _, hq, _ => by
    cases q with
    | nil => rfl
    | cons h q' => exact absurd hq.support_nodup (by simp [Walk.support_cons])
  | u, v, .cons (v := w) h p', q, hp, hq, he => by
    cases q with
    | nil =>
      have := p'.end_mem_support
      have h2 := hp.support_nodup
      simp only [Walk.support_cons, List.nodup_cons] at h2
      exact absurd this h2.1
    | @cons _ w2 _ h2 q' =>
      have hpu : u ∉ p'.support := by
        have := hp.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at this
        exact this.1
      have hqu : u ∉ q'.support := by
        have := hq.support_nodup
        simp only [Walk.support_cons, List.nodup_cons] at this
        exact this.1
      have hmem : s(u, w) ∈ (Walk.cons h2 q').edges := by
        have : s(u, w) ∈ (Walk.cons h p').edges.toFinset := by simp
        rw [he] at this
        simpa using this
      have hw : w = w2 := by
        rw [Walk.edges_cons, List.mem_cons] at hmem
        rcases hmem with hm | hm
        · have := Sym2.congr_right.1 hm
          exact this
        · exact absurd (q'.fst_mem_support_of_mem_edges hm) hqu
      subst hw
      have hp1 : s(u, w) ∉ p'.edges := fun hm => hpu (p'.fst_mem_support_of_mem_edges hm)
      have hq1 : s(u, w) ∉ q'.edges := fun hm => hqu (q'.fst_mem_support_of_mem_edges hm)
      have he' : p'.edges.toFinset = q'.edges.toFinset := by
        have h1 := congrArg (fun s => s.erase s(u, w)) he
        simp only [Walk.edges_cons, List.toFinset_cons, Finset.erase_insert_eq_erase] at h1
        rwa [Finset.erase_eq_of_notMem (by simpa using hp1),
          Finset.erase_eq_of_notMem (by simpa using hq1)] at h1
      have := eq_of_edges_toFinset_eq p' q' hp.of_cons hq.of_cons he'
      rw [this]

instance instCountableWalk [Countable V] (u v : V) : Countable (G.Walk u v) :=
  (Function.Injective.countable (f := fun p : G.Walk u v => p.support)
    (fun _ _ h => Walk.ext_support h))

end AhlbergHoffman.R418
