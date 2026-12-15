/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadProgramPaths
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

/-!
# Head Program Graphs
-/

@[expose] public section

namespace Agafonov.Holzer

open Relation

noncomputable section

/-- Internal control nodes are separated from the blocked return
labels. The internal node set is finite even if the result type is
not supplied with a Fintype instance (Holzer, Theorem 6). -/
structure HeadGraph (k : ℕ) (ρ : Type) where
  /-- Type of internal control nodes. -/
  Node : Type
  [finiteNode : Fintype Node]
  /-- First control node entered upon execution. -/
  entry : Node
  /-- Possible local moves and return values for each node and tape view. -/
  edges : Node → HolzerView Bool k → List ((Node ⊕ ρ) × BpMotion k)

attribute [instance] HeadGraph.finiteNode

/-- Branching-program table implementing the graph with explicit return states. -/
def HeadGraph.table {k : ℕ} {ρ : Type} (G : HeadGraph k ρ) :
    BpTable (G.Node ⊕ ρ) k
  | .inl x, v => G.edges x v
  | .inr _, _ => []

/-- Relational evaluation of a head graph from a given input position. -/
def HeadGraph.Eval {k : ℕ} {ρ : Type} (G : HeadGraph k ρ) (w : List Bool)
    (u : HeadPos k w.length) (r : ρ) (v : HeadPos k w.length) : Prop :=
  ReflTransGen (BpStep w G.table) (.inl G.entry,u) (.inr r,v)

theorem headGraph_return_blocked {k : ℕ} {ρ : Type} (G : HeadGraph k ρ)
    (w : List Bool) (r : ρ) (u : HeadPos k w.length)
    (z : BpConfiguration (G.Node ⊕ ρ) k w.length) :
    ¬ BpStep w G.table (.inr r,u) z := by
  rintro ⟨m,hm,_⟩
  change (z.1,m) ∈ ([] : List ((G.Node ⊕ ρ) × BpMotion k)) at hm
  exact List.not_mem_nil hm

/-- Redirect a component return to another component's entry or
to an external blocked return. The component's motion is retained. -/
def headNetDest {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (i : I) : (G i).Node ⊕ R i → (Sigma fun j => (G j).Node) ⊕ ρ
  | .inl x => .inl ⟨i,x⟩
  | .inr e => match route i e with
    | .inl j => .inl ⟨j,(G j).entry⟩
    | .inr r => .inr r

/-- Transitions within one component and routing between component graphs. -/
def headNetEdges {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ) :
    (Sigma fun j => (G j).Node) → HolzerView Bool k →
      List (((Sigma fun j => (G j).Node) ⊕ ρ) × BpMotion k)
  | ⟨i,x⟩, v => ((G i).edges x v).map
      (fun a => (headNetDest G route i a.1,a.2))

/-- Transition table for a routed family of head graphs. -/
def headNetTable {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ) :
    BpTable ((Sigma fun j => (G j).Node) ⊕ ρ) k
  | .inl x, v => headNetEdges G route x v
  | .inr _, _ => []

/-- Join a finite family of head graphs using a supplied return routing. -/
def headNetGraph {k : ℕ} {I ρ : Type} [Fintype I] {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ) (start : I) :
    HeadGraph k ρ where
  Node := Sigma fun j => (G j).Node
  finiteNode := by
    letI : ∀ j, Fintype (G j).Node := fun j => (G j).finiteNode
    infer_instance
  entry := ⟨start,(G start).entry⟩
  edges := headNetEdges G route

theorem headNet_functional {k : ℕ} {I ρ : Type} [Fintype I] {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ) (start : I)
    (h : ∀ i, BpFunctional (G i).table) :
    BpFunctional (headNetGraph G route start).table := by
  intro x v a b ha hb
  cases x with
  | inr r =>
      change a ∈ ([] : List _) at ha
      exact (List.not_mem_nil ha).elim
  | inl x =>
      obtain ⟨i,x⟩ := x
      change a ∈ ((G i).edges x v).map
        (fun c => (headNetDest G route i c.1,c.2)) at ha
      change b ∈ ((G i).edges x v).map
        (fun c => (headNetDest G route i c.1,c.2)) at hb
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hb
      have he := h i (.inl x) v c d hc hd
      rw [he]

/-- A finite sequence of completed component evaluations. An
infinite cycle cannot produce an inhabitant of this relation. -/
inductive HeadNetExec {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (w : List Bool) : I → HeadPos k w.length → ρ → HeadPos k w.length → Prop
  | done {i : I} {e : R i} {u v : HeadPos k w.length} {r : ρ} :
      (G i).Eval w u e v → route i e = .inr r →
      HeadNetExec G route w i u r v
  | again {i j : I} {e : R i} {u z v : HeadPos k w.length} {r : ρ} :
      (G i).Eval w u e z → route i e = .inl j →
      HeadNetExec G route w j z r v → HeadNetExec G route w i u r v

/-- Continue execution from an intermediate routed component. -/
def headNetTail {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (w : List Bool) (r : ρ) (v : HeadPos k w.length) :
    I ⊕ ρ → HeadPos k w.length → Prop
  | .inl j, z => HeadNetExec G route w j z r v
  | .inr a, z => a = r ∧ z = v

theorem headNetExec_unfold {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (w : List Bool) (i : I) (u : HeadPos k w.length) (r : ρ) (v : HeadPos k w.length) :
    HeadNetExec G route w i u r v ↔
      ∃ e z, (G i).Eval w u e z ∧ headNetTail G route w r v (route i e) z := by
  constructor
  · intro h
    cases h with
    | done hp he =>
        exact ⟨_,_,hp,by rw [he]; exact ⟨rfl,rfl⟩⟩
    | again hp he hn =>
        exact ⟨_,_,hp,by rw [he]; exact hn⟩
  · rintro ⟨e,z,hp,ht⟩
    cases he : route i e with
    | inl j =>
        rw [he] at ht
        exact .again hp he ht
    | inr a =>
        rw [he] at ht
        change a = r ∧ z = v at ht
        obtain ⟨rfl,rfl⟩ := ht
        exact .done hp he

/-- A local path lifts into the network, including its last edge
that returns from the component. Blocked component returns ensure
that no edge is incorrectly lifted out of a redirected return. -/
theorem headNet_lift {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (w : List Bool) (i : I)
    {x y : BpConfiguration ((G i).Node ⊕ R i) k w.length}
    (h : ReflTransGen (BpStep w (G i).table) x y) :
    ReflTransGen (BpStep w (headNetTable G route))
      (headNetDest G route i x.1,x.2) (headNetDest G route i y.1,y.2) := by
  apply headPath_map (fun c => (headNetDest G route i c.1,c.2)) _ h
  intro a b hs
  obtain ⟨s,u⟩ := a
  obtain ⟨t,v⟩ := b
  cases s with
  | inr e => exact (headGraph_return_blocked (G i) w e u (t,v) hs).elim
  | inl x =>
      obtain ⟨m,hm,hd⟩ := hs
      refine ⟨m,?_,hd⟩
      change (headNetDest G route i t,m) ∈
        ((G i).edges x (fun j => HolzerRead w (u j))).map
          (fun a => (headNetDest G route i a.1,a.2))
      exact List.mem_map.mpr ⟨(t,m),hm,rfl⟩

/-- Every finite component evaluation lifts to an actual path. -/
theorem headNetExec_path {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (w : List Bool) {i : I} {u v : HeadPos k w.length} {r : ρ}
    (h : HeadNetExec G route w i u r v) :
    ReflTransGen (BpStep w (headNetTable G route))
      (.inl ⟨i,(G i).entry⟩,u) (.inr r,v) := by
  induction h with
  | @done i e u v r hp he =>
      have hpath := headNet_lift G route w i hp
      change ReflTransGen (BpStep w (headNetTable G route))
        (.inl ⟨i,(G i).entry⟩,u) (headNetDest G route i (.inr e),v) at hpath
      simp only [headNetDest, he] at hpath
      exact hpath
  | @again i j e u z v r hp he hn ih =>
      have hpath := headNet_lift G route w i hp
      change ReflTransGen (BpStep w (headNetTable G route))
        (.inl ⟨i,(G i).entry⟩,u) (headNetDest G route i (.inr e),z) at hpath
      simp only [headNetDest, he] at hpath
      exact hpath.trans ih

/-- Backward path invariant: inside a component, reach some local
return and then complete the routed continuation. At an external
return the requested result and positions must already agree. -/
def headNetGoal {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (w : List Bool) (r : ρ) (v : HeadPos k w.length) :
    BpConfiguration ((Sigma fun j => (G j).Node) ⊕ ρ) k w.length → Prop
  | (.inr a,z) => a = r ∧ z = v
  | (.inl ⟨i,x⟩,u) => ∃ e z,
      ReflTransGen (BpStep w (G i).table) (.inl x,u) (.inr e,z) ∧
      headNetTail G route w r v (route i e) z

theorem headNetGoal_entry {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (w : List Bool) (i : I) (u : HeadPos k w.length) (r : ρ) (v : HeadPos k w.length) :
    headNetGoal G route w r v (.inl ⟨i,(G i).entry⟩,u) ↔
      HeadNetExec G route w i u r v :=
  (headNetExec_unfold G route w i u r v).symm

theorem headNetGoal_route {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (w : List Bool) (i : I) (e : R i)
    (z : HeadPos k w.length) (r : ρ) (v : HeadPos k w.length) :
    headNetGoal G route w r v (headNetDest G route i (.inr e),z) ↔
      headNetTail G route w r v (route i e) z := by
  cases he : route i e with
  | inl j =>
      simp only [headNetDest, he, headNetTail]
      exact headNetGoal_entry G route w j z r v
  | inr a => simp only [headNetDest, he, headNetTail, headNetGoal]

/-- Pull the backward invariant across one actual network edge.
This is the essential path-cut argument, including returns that
route back to the entry of the same component. -/
theorem headNetGoal_step {k : ℕ} {I ρ : Type} {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (w : List Bool) (r : ρ) (v : HeadPos k w.length)
    {x y : BpConfiguration ((Sigma fun j => (G j).Node) ⊕ ρ) k w.length}
    (hs : BpStep w (headNetTable G route) x y)
    (hy : headNetGoal G route w r v y) :
    headNetGoal G route w r v x := by
  obtain ⟨s,u⟩ := x
  obtain ⟨t,z⟩ := y
  cases s with
  | inr a =>
      obtain ⟨m,hm,_⟩ := hs
      change (t,m) ∈ ([] : List _) at hm
      exact (List.not_mem_nil hm).elim
  | inl s =>
      obtain ⟨i,x⟩ := s
      obtain ⟨m,hm,hd⟩ := hs
      change (t,m) ∈ ((G i).edges x (fun j => HolzerRead w (u j))).map
        (fun a => (headNetDest G route i a.1,a.2)) at hm
      obtain ⟨⟨a,b⟩,ha,he⟩ := List.mem_map.mp hm
      have ht : headNetDest G route i a = t := congrArg Prod.fst he
      have hb : b = m := congrArg Prod.snd he
      subst t
      subst b
      have hlocal : BpStep w (G i).table (.inl x,u) (a,z) := ⟨m,ha,hd⟩
      cases a with
      | inl y =>
          change ∃ e p, ReflTransGen (BpStep w (G i).table)
            (.inl y,z) (.inr e,p) ∧ headNetTail G route w r v (route i e) p at hy
          obtain ⟨e,p,hpath,htail⟩ := hy
          exact ⟨e,p,hpath.head hlocal,htail⟩
      | inr e =>
          exact ⟨e,z,.single hlocal,(headNetGoal_route G route w i e z r v).mp hy⟩

theorem headNetGraph_table {k : ℕ} {I ρ : Type} [Fintype I] {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ) (start : I) :
    (headNetGraph G route start).table = headNetTable G route := by
  funext s v
  cases s <;> rfl

/-- Exact network path decomposition, proved by induction from the
end of the finite path, not by an assumed termination of loops. -/
theorem headNetGraph_eval {k : ℕ} {I ρ : Type} [Fintype I] {R : I → Type}
    (G : ∀ i, HeadGraph k (R i)) (route : ∀ i, R i → I ⊕ ρ)
    (w : List Bool) (i : I) (u : HeadPos k w.length) (r : ρ) (v : HeadPos k w.length) :
    (headNetGraph G route i).Eval w u r v ↔ HeadNetExec G route w i u r v := by
  constructor
  · intro h
    unfold HeadGraph.Eval at h
    rw [headNetGraph_table] at h
    change ReflTransGen (BpStep w (headNetTable G route))
      (.inl ⟨i,(G i).entry⟩,u) (.inr r,v) at h
    have hgoal : ∀ {x}, ReflTransGen (BpStep w (headNetTable G route)) x (.inr r,v) →
        headNetGoal G route w r v x := by
      intro x hp
      induction hp using ReflTransGen.head_induction_on with
      | refl => exact ⟨rfl,rfl⟩
      | head hs _ ih => exact headNetGoal_step G route w r v hs ih
    exact (headNetGoal_entry G route w i u r v).mp (hgoal h)
  · intro h
    have hp := headNetExec_path G route w h
    unfold HeadGraph.Eval
    rw [headNetGraph_table]
    exact hp


end

end Agafonov.Holzer
