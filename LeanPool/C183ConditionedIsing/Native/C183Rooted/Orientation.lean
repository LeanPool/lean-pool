/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.C183ConditionedIsing.Native.C183Penrose.Certification

/-! An actual parent code for an ordinary native spanning tree,
constructed by deleting a nonroot leaf, not assumed as an input. -/

@[expose] public section

namespace C183Rooted
noncomputable section
universe u

open Classical Finset C183Coeff C183Penrose in
/-- A parent and depth assignment encoding the edges of a graph rooted at `r`. -/
structure RootCode {V : Type u} (G : SimpleGraph V) (r : V) where
  /-- The parent of each vertex. -/
  parent : V→V
  /-- The depth assigned to each vertex. -/
  depth : V→ℕ
  /-- The root is its own parent. -/
  root : parent r=r
  /-- The parent of a nonroot vertex has strictly smaller depth. -/
  decreases : ∀ i,i≠r→depth (parent i)<depth i
  /-- The graph edges are exactly the parent edges of the nonroot vertices. -/
  exactAdj : ∀ i j,G.Adj i j ↔ (i≠r ∧ parent i=j) ∨ (j≠r ∧ parent j=i)

open Classical Finset C183Coeff C183Penrose in
theorem native_tree_parent_exists_aux (n : ℕ) :
    ∀ (V : Type u) [Fintype V], Fintype.card V=n →
      ∀ (G : SimpleGraph V),G.IsTree → ∀ r : V,Nonempty (RootCode G r) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V inst size G tr r
    by_cases ss : Subsingleton V
    · refine ⟨⟨fun _=>r,fun _=>0,rfl,?_,?_⟩⟩
      · intro i ni
        exact (ni (Subsingleton.elim i r)).elim
      · intro i j
        rw [Subsingleton.elim i r,Subsingleton.elim j r]
        simp
    · let : Nontrivial V := not_subsingleton_iff_nontrivial.mp ss
      obtain ⟨x,hx,dx⟩ : ∃ x : V,x≠r ∧ G.degree x=1 := by
        obtain ⟨v,w,ne,dv,dw⟩ := tr.exists_ne_and_degree_eq_one
        by_cases vr : v=r
        · exact ⟨w,fun wr=>ne (vr.trans wr.symm),dw⟩
        · exact ⟨v,vr,dv⟩
      obtain ⟨y,xy,yonly⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp dx
      let S : Set V := ({x} : Set V)ᶜ
      have notroot : r∈S := hx.symm
      have yn : y∈S := xy.ne.symm
      have treeS : (G.induce S).IsTree :=
        ⟨tr.connected.induce_compl_singleton_of_degree_eq_one dx,tr.isAcyclic.induce S⟩
      have sz : Fintype.card ↥S<n := by
        have eq := Fintype.card_compl_set ({x}:Set V)
        change Fintype.card ↥S=Fintype.card V-Fintype.card ↥({x}:Set V) at eq
        have one : Fintype.card ↥({x}:Set V)=1 := by simp
        rw [one,size] at eq
        have np : 0<n := size ▸ Fintype.card_pos_iff.mpr ⟨r⟩
        omega
      obtain ⟨old⟩ := ih (Fintype.card ↥S) sz ↥S rfl (G.induce S) treeS ⟨r,notroot⟩
      let par (i : V) : V := if h : i∈S then (old.parent ⟨i,h⟩).val else y
      let height (i : V) : ℕ := if h : i∈S then old.depth ⟨i,h⟩ else old.depth ⟨y,yn⟩+1
      have parS (i : V) (hi : i∈S) : par i=(old.parent ⟨i,hi⟩).val := dite_eq_left hi
      have heightS (i : V) (hi : i∈S) : height i=old.depth ⟨i,hi⟩ := dite_eq_left hi
      have nn : x∉S := by simp [S]
      have parX : par x=y := dite_eq_right nn
      have heightX : height x=old.depth ⟨y,yn⟩+1 := dite_eq_right nn
      refine ⟨⟨par,height,?_,?_,?_⟩⟩
      · rw [parS r notroot,old.root]
      · intro i ni
        by_cases ix : i=x
        · subst i
          rw [parX,heightX,heightS y yn]
          omega
        · rw [parS i ix,heightS i ix,heightS _ (old.parent ⟨i,ix⟩).property]
          exact old.decreases ⟨i,ix⟩ (fun e=>ni (congrArg Subtype.val e))
      · intro i j
        by_cases ix : i=x
        · subst i
          rw [parX]
          by_cases jx : j=x
          · subst j
            simp [parX,xy.ne.symm]
          · have ns : par j≠x := by
              rw [parS j jx]
              exact (old.parent ⟨j,jx⟩).property
            constructor
            · intro ad
              exact Or.inl ⟨hx,(yonly _ ad).symm⟩
            · rintro (⟨_,eq⟩|⟨_,eq⟩)
              · exact eq ▸ xy
              · exact (ns eq).elim
        · by_cases jx : j=x
          · subst j
            rw [parX]
            have ns : par i≠x := by
              rw [parS i ix]
              exact (old.parent ⟨i,ix⟩).property
            constructor
            · intro ad
              exact Or.inr ⟨hx,(yonly _ ad.symm).symm⟩
            · rintro (⟨_,eq⟩|⟨_,eq⟩)
              · exact (ns eq).elim
              · exact eq ▸ xy.symm
          · have eq := old.exactAdj ⟨i,ix⟩ ⟨j,jx⟩
            rw [parS i ix,parS j jx]
            simpa only [SimpleGraph.induce_adj,ne_eq,Subtype.mk.injEq,Subtype.ext_iff] using eq

open Classical Finset C183Coeff C183Penrose in
/-- Choose a parent and depth assignment for a finite tree and a specified root. -/
def rootedCode {V : Type u} [Fintype V] {G : SimpleGraph V} (tr : G.IsTree) (r : V) :
    RootCode G r :=
  Classical.choice (native_tree_parent_exists_aux (Fintype.card V) V rfl G tr r)

open Classical Finset C183Coeff C183Penrose in
/-- The rooted code of a native spanning tree with vertex zero as the root. -/
def nativeTreeCode {m : ℕ} (T : ↥(treeSets (m + 1))) : RootCode (edgeGraph T.val) (0 : Fin (m+1)) :=
  rootedCode (mem_filter.mp T.property).2 0

open Classical Finset C183Coeff C183Penrose in
/-- The parents of the nonroot vertices, indexed by their predecessors in `Fin m`. -/
def nativeTreeParents {m : ℕ} (T : ↥(treeSets (m + 1))) : Fin m→Fin (m+1) :=
  fun i=>(nativeTreeCode T).parent i.succ

open Classical Finset C183Coeff C183Penrose in
theorem increasing_tree_graph_determines_edges {n : ℕ} {T U : Edges n}
    (ht : T ⊆ indexEdges n) (hu : U ⊆ indexEdges n) (graph : edgeGraph T = edgeGraph U) : T=U := by
  ext e
  obtain ⟨i,j⟩ := e
  constructor
  · intro he
    have ij : i<j := (mem_filter.mp (ht he)).2
    have ad : (edgeGraph T).Adj i j := ⟨ne_of_lt ij,Or.inl he⟩
    rw [graph] at ad
    exact ad.2.elim id (fun h=>(lt_asymm ij (mem_filter.mp (hu h)).2).elim)
  · intro he
    have ij : i<j := (mem_filter.mp (hu he)).2
    have ad : (edgeGraph U).Adj i j := ⟨ne_of_lt ij,Or.inl he⟩
    rw [←graph] at ad
    exact ad.2.elim id (fun h=>(lt_asymm ij (mem_filter.mp (ht h)).2).elim)

open Classical Finset C183Coeff C183Penrose in
theorem native_parent_code_injective (m : ℕ) :
    Function.Injective (nativeTreeParents (m:=m)) := by
  intro T U e
  have parents (i : Fin (m+1)) : (nativeTreeCode T).parent i=(nativeTreeCode U).parent i := by
    refine Fin.cases ?_ (fun j=>congrFun e j) i
    rw [(nativeTreeCode T).root,(nativeTreeCode U).root]
  apply Subtype.ext
  apply increasing_tree_graph_determines_edges
    (mem_powerset.mp (mem_filter.mp T.property).1) (mem_powerset.mp (mem_filter.mp U.property).1)
  ext i j
  rw [(nativeTreeCode T).exactAdj,(nativeTreeCode U).exactAdj,parents,parents]

open Classical Finset C183Coeff C183Penrose in
theorem native_labeled_tree_count (m : ℕ) : (treeSets (m+1)).card≤(m+1)^m := by
  have h := Fintype.card_le_of_injective _ (native_parent_code_injective m)
  simpa [Fintype.card_fun] using h

end
end C183Rooted
