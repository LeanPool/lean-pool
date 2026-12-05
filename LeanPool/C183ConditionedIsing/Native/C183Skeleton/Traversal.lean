/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Walls.EmptyTail
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! A bounded-alphabet certificate for a literal connected edge set:
insert a two-step detour at the first reached frontier point. -/

@[expose] public section

namespace C183Skeleton
noncomputable section

open Classical Finset SimpleGraph in
/-- Every nonempty proper subset of `E` has a graph edge to its complement within `E`. -/
def Frontier {V : Type*} (G : SimpleGraph V) (E : Finset V) : Prop :=
  ∀ A : Finset V, A.Nonempty → A ⊆ E → A.card < E.card →
    ∃ u∈A, ∃ v∈E, v∉A ∧ G.Adj u v

open Classical Finset SimpleGraph in
theorem detour_support {V : Type*} {G : SimpleGraph V} {r u v : V}
    (p : G.Walk r r) (hu : u ∈ p.support) (edge : G.Adj u v) :
    ∃ q : G.Walk r r, q.length=p.length+2 ∧
      q.support.toFinset=insert v p.support.toFinset := by
  let a := p.takeUntil u hu
  let b := p.dropUntil u hu
  let d := edge.toWalk.append edge.symm.toWalk
  let q := a.append (d.append b)
  have split : a.append b=p := p.take_spec hu
  refine ⟨q,?_,?_⟩
  · have sum := congrArg Walk.length split
    simp only [Walk.length_append] at sum
    change (a.append (d.append b)).length=p.length+2
    simp only [Walk.length_append,d,Adj.toWalk,Walk.length_cons,Walk.length_nil]
    omega
  · ext x
    have old : x∈p.support ↔ x∈a.support ∨ x∈b.support := by
      rw [←split,Walk.mem_support_append_iff]
    change x∈(a.append (d.append b)).support.toFinset ↔
      x∈insert v p.support.toFinset
    simp only [List.mem_toFinset,Walk.mem_support_append_iff,mem_insert,old]
    have ed : x∈d.support ↔ x=u ∨ x=v := by
      simp only [d,Walk.mem_support_append_iff,Adj.toWalk,Walk.support_cons,
        Walk.support_nil,List.mem_cons,List.not_mem_nil,or_false]
      tauto
    have eu : x=u → x∈a.support := fun h => h ▸ a.end_mem_support
    rw [ed]
    tauto

open Classical Finset SimpleGraph in
theorem frontier_traversal {V : Type*} {G : SimpleGraph V} {E : Finset V}
    (front : Frontier G E) {r : V} (hr : r ∈ E) :
    ∀ n : ℕ, n<E.card →
    ∃ p : G.Walk r r, p.support.toFinset ⊆ E ∧ p.support.toFinset.card=n+1 ∧
      p.length=2*n := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨Walk.nil,by simpa using hr,by simp,by simp⟩
  | succ n ih =>
    intro fit
    obtain ⟨p,hp,cp,lp⟩ := ih (by omega)
    have ne : p.support.toFinset.Nonempty := ⟨r,List.mem_toFinset.mpr p.start_mem_support⟩
    obtain ⟨u,hu,v,hv,miss,adj⟩ := front _ ne hp (by omega)
    obtain ⟨q,lq,sq⟩ := detour_support p (List.mem_toFinset.mp hu) adj
    refine ⟨q,?_,?_,by omega⟩
    · rw [sq]
      exact insert_subset hv hp
    · rw [sq,card_insert_of_notMem miss,cp]

open Classical Finset SimpleGraph in
theorem whole_connected_walk {V : Type*} {G : SimpleGraph V} {E : Finset V}
    (front : Frontier G E) {r : V} (hr : r ∈ E) :
    ∃ p : G.Walk r r, p.support.toFinset=E ∧ p.length=2*(E.card-1) := by
  have hp : 0<E.card := card_pos.mpr ⟨r,hr⟩
  obtain ⟨p,sub,size,len⟩ := frontier_traversal front hr (E.card-1) (by omega)
  exact ⟨p,eq_of_subset_of_card_le sub (by omega),len⟩

open Classical Finset SimpleGraph in
/-- The finite set of vertices visited from the start under the specified sequence of steps. -/
def scan {V A : Type*} (step : V → A → V) : (n : ℕ)→ V → (Fin n→A) →Finset V
  | 0,r,_ => {r}
  | n+1,r,c => insert r (scan step n (step r (c 0)) (fun i => c i.succ))

open Classical Finset SimpleGraph in
theorem walk_scan {V A : Type*} {G : SimpleGraph V} (step : V → A → V)
    (complete : ∀ {x y}, G.Adj x y → ∃ a, step x a = y) {r t : V}
    (p : G.Walk r t) :
    ∃ c : Fin p.length→A, scan step p.length r c=p.support.toFinset := by
  induction p with
  | nil =>
    exact ⟨Fin.elim0,by simp [scan]⟩
  | @cons u v w h p ih =>
    obtain ⟨a,ha⟩ := complete h
    obtain ⟨c,hc⟩ := ih
    refine ⟨Fin.cons a c,?_⟩
    change scan step (p.length+1) u (Fin.cons a c) = (Walk.cons h p).support.toFinset
    rw [scan,Fin.cons_zero,ha]
    simp only [Fin.cons_succ,hc,Walk.support_cons,List.toFinset_cons]

open Classical Finset SimpleGraph in
/-- The nonempty vertex sets of size `p` satisfying the frontier property in `G`. -/
def eligible {V : Type*} [Fintype V] (G : SimpleGraph V) (p : ℕ) : Finset (Finset V) :=
  univ.filter (fun E => E.card=p ∧ E.Nonempty ∧ Frontier G E)

open Classical Finset SimpleGraph in
theorem connected_code_bound {V A : Type*} [Fintype V] [Fintype A] {G : SimpleGraph V}
    (step : V → A → V) (complete : ∀ {x y}, G.Adj x y → ∃ a, step x a = y) (p : ℕ) :
    (eligible G p).card ≤ Fintype.card V * (Fintype.card A)^(2*(p-1)) := by
  let n := 2*(p-1)
  let decode : V × (Fin n→A) → Finset V := fun z => scan step n z.1 z.2
  have sub : eligible G p ⊆ univ.image decode := by
    intro E h
    obtain ⟨eq,⟨r,hr⟩,front⟩ := (mem_filter.mp h).2
    obtain ⟨w,wp,wl⟩ := whole_connected_walk front hr
    have len : w.length=n := wl.trans (by rw [eq])
    obtain ⟨c,sc⟩ : ∃ c : Fin n→A, scan step n r c=w.support.toFinset := by
      rw [←len]
      exact walk_scan step complete w
    exact mem_image.mpr ⟨(r,c),mem_univ _,sc.trans wp⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (by simp [n]))

end
end C183Skeleton
