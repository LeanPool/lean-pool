/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Std

@[expose] public section

/-! C173 §5.2 / Appendix C. A rooted tree decomposition for any finite family
of independent positive-length walks after identification of the original centers.
Only Lean's stock library is needed. -/
namespace C173.Call04

/-- The endpoints and private-vertex counts of finite attached walks.
Parallel arms and coincident endpoints are deliberately allowed. -/
structure Diagram (c p : Nat) where
  /-- The original-center source of each arm. -/
  src : Fin p → Fin c
  /-- The original-center destination of each arm. -/
  dst : Fin p → Fin c
  /-- The number of private interior vertices in each arm. -/
  k : Fin p → Nat

/-- A private interior vertex of an arm, or the index of its corresponding bag. -/
structure Tip {c p : Nat} (D : Diagram c p) where
  /-- The arm containing this private vertex. -/
  e : Fin p
  /-- The index of the private vertex within its arm. -/
  i : Nat
  hi : i < D.k e
  deriving DecidableEq

/-- Quotiented original centers and all distinct private vertices. -/
abbrev Vtx {c p : Nat} (D : Diagram c p) := Sum (Fin c) (Tip D)
/-- The central bag (none) and the linear chains of arm bags. -/
abbrev Node {c p : Nat} (D : Diagram c p) := Option (Tip D)

variable {c p : Nat} (D : Diagram c p)

/-- Move one step towards the center of the decomposition; the root is fixed. -/
def parent : Node D → Node D
  | none => none
  | some ⟨_, 0, _⟩ => none
  | some ⟨e, i+1, h⟩ => some ⟨e, i, by omega⟩

/-- Rooted tree rank; attaching each rank-positive node by one edge to its
parent of lower rank presents a tree (one ray for each walk). -/
def depth : Node D → Nat
  | none => 0
  | some t => t.i + 1

theorem parent_decreases (t : Tip D) :
    depth D (parent D (some t)) < depth D (some t) := by
  rcases t with ⟨e, i, h⟩
  cases i <;> simp [parent, depth]

/-- The root lists *all* original surviving centers, including isolated ones.
The first arm bag holds both endpoints and x₀. Later bags keep the target
endpoint plus the preceding and current private vertices. -/
def bag : Node D → List (Vtx D)
  | none => (List.finRange c).map .inl
  | some ⟨e, 0, h⟩ => [.inl (D.dst e), .inl (D.src e), .inr ⟨e, 0, h⟩]
  | some ⟨e, i+1, h⟩ => [.inl (D.dst e), .inr ⟨e, i, by omega⟩, .inr ⟨e, i+1, h⟩]

/-- Using a list bound allows coincident endpoints without computing a quotient
of a bag. Its set of distinct vertices can only be smaller. -/
theorem bag_bound (b : Node D) : (bag D b).length ≤ max c 3 := by
  rcases b with _ | ⟨e, i, hi⟩
  · simp [bag]; omega
  · cases i <;> simp [bag] <;> omega

/-- Raw edge incidence before eliminating loops and collapsing repeated edges. -/
inductive Edge : Vtx D → Vtx D → Prop
  | direct (e) (h : D.k e = 0) : Edge (.inl (D.src e)) (.inl (D.dst e))
  | first (e) (h : 0 < D.k e) : Edge (.inl (D.src e)) (.inr ⟨e, 0, h⟩)
  | inside (e i) (h : i+1 < D.k e) : Edge (.inr ⟨e, i, by omega⟩) (.inr ⟨e, i+1, h⟩)
  | last (e i) (h : i+1 = D.k e) : Edge (.inr ⟨e, i, by omega⟩) (.inl (D.dst e))

/-- The loopless undirected simplification. A direct raw loop means the whole
term is zero; do not simply forget it and use this graph. -/
def Adj (a b : Vtx D) : Prop := a ≠ b ∧ (Edge D a b ∨ Edge D b a)

theorem center_at_root (u : Fin c) : (.inl u : Vtx D) ∈ bag D none := by
  simp [bag]

theorem aux_at_own_node (u : Tip D) : (.inr u : Vtx D) ∈ bag D (some u) := by
  rcases u with ⟨e,i,h⟩
  cases i <;> simp [bag]

theorem edge_bag {a b : Vtx D} (h : Edge D a b) :
    ∃ n, a ∈ bag D n ∧ b ∈ bag D n := by
  cases h with
  | direct e h => exact ⟨none, center_at_root .., center_at_root ..⟩
  | first e h => exact ⟨some ⟨e, 0, h⟩, by simp [bag], by simp [bag]⟩
  | inside e i h => exact ⟨some ⟨e, i+1, h⟩, by simp [bag], by simp [bag]⟩
  | last e i h =>
    refine ⟨some ⟨e, i, by omega⟩, aux_at_own_node .., ?_⟩
    cases i <;> simp [bag]

theorem adj_bag {a b : Vtx D} (h : Adj D a b) :
    ∃ n, a ∈ bag D n ∧ b ∈ bag D n := by
  rcases h.2 with h | h
  · exact edge_bag D h
  · obtain ⟨n, hb, ha⟩ := edge_bag D h
    exact ⟨n, ha, hb⟩

/-- The unique top bag selected for a vertex's nonempty occurrence subtree. -/
def top : Vtx D → Node D
  | .inl _ => none
  | .inr t => some t

theorem mem_top (x : Vtx D) : x ∈ bag D (top D x) := by
  cases x with
  | inl u => exact center_at_root D u
  | inr t => exact aux_at_own_node D t

theorem mem_parent {x : Vtx D} {b : Node D} (hx : x ∈ bag D b)
    (hne : b ≠ top D x) : x ∈ bag D (parent D b) := by
  rcases b with _ | ⟨e, i, hi⟩
  · exact hx
  · cases i with
    | zero =>
      simp [bag] at hx
      rcases hx with h | h | h <;> subst x
      · exact center_at_root ..
      · exact center_at_root ..
      · exact False.elim (hne rfl)
    | succ i =>
      simp [bag] at hx
      rcases hx with h | h | h <;> subst x
      · cases i <;> simp [parent, bag]
      · exact aux_at_own_node ..
      · exact False.elim (hne rfl)

/-- A chain of parent edges, all of whose bags contain x. Two chains to the
same top join any two occurrences inside the induced bag subtree. -/
inductive OccChain (x : Vtx D) : Node D → Node D → Prop
  | refl {b} (h : x ∈ bag D b) : OccChain x b b
  | step {b t} (h : x ∈ bag D b) (hn : b ≠ none)
        (tail : OccChain x (parent D b) t) : OccChain x b t

theorem root_member_center {x : Vtx D} (hx : x ∈ bag D none) : top D x = none := by
  cases x with
  | inl _ => rfl
  | inr t => simp [bag] at hx

/-- Running intersection for every original center and every private arm
vertex, not a certificate check on a sample of diagrams. -/
theorem running_intersection (x : Vtx D) (b : Node D) (hx : x ∈ bag D b) :
    OccChain D x b (top D x) := by
  by_cases he : b = top D x
  · simpa only [he] using (OccChain.refl (D := D) (x := x) hx)
  · have hn : b ≠ none := by
      intro ht
      subst b
      exact he (root_member_center D hx).symm
    apply OccChain.step hx hn
    exact running_intersection x (parent D b) (mem_parent D hx he)
termination_by depth D b
decreasing_by
  rcases b with _ | t
  · contradiction
  · exact parent_decreases D t

/-- Complete incidence and connectivity witnesses, with the treewidth bound
at the order threshold of Theorem 4. -/
theorem width_certificate (w : Nat) (hw : 2 ≤ w) (hc : c ≤ w+1) :
    (∀ b, (bag D b).length ≤ w+1) ∧
    (∀ x, x ∈ bag D (top D x)) ∧
    (∀ a b, Adj D a b → ∃ n, a ∈ bag D n ∧ b ∈ bag D n) ∧
    (∀ x b, x ∈ bag D b → OccChain D x b (top D x)) := by
  refine ⟨fun b => Nat.le_trans (bag_bound D b) (by omega), mem_top D,
    fun _ _ h => adj_bag D h, running_intersection D⟩

/-- There exists a direct adjacency loop exactly when a zero-interior arm
has equal endpoints. No subdivided loop triggers this test. -/
theorem raw_loop_iff : (∃ x, Edge D x x) ↔
    ∃ e, D.k e = 0 ∧ D.src e = D.dst e := by
  constructor
  · rintro ⟨x, hx⟩
    generalize he : x = y at hx
    have hre {a b : Vtx D} (h : Edge D a b) (heq : a = b) :
        ∃ e, D.k e = 0 ∧ D.src e = D.dst e := by
      cases h with
      | direct e h => exact ⟨e, h, Sum.inl.inj heq⟩
      | first _ _ => contradiction
      | last _ _ _ => contradiction
      | inside e i _ =>
        have heq' := congrArg Tip.i (Sum.inr.inj heq)
        simp at heq'
    exact hre hx rfl
  · rintro ⟨e,hk,he⟩
    exact ⟨_, he ▸ Edge.direct (D := D) e hk⟩

/-- For a loopless symmetric target, raw-loop-free preservation is exactly
ordinary homomorphism of the simple pattern, for each map (not injective maps). -/
theorem hom_raw_iff {B : Type} (r : B → B → Prop) (hs : ∀ a b, r a b → r b a)
    (loopfree : ¬∃ x, Edge D x x) (f : Vtx D → B) :
    (∀ a b, Edge D a b → r (f a) (f b)) ↔
    (∀ a b, Adj D a b → r (f a) (f b)) := by
  constructor
  · intro h a b ha
    rcases ha.2 with he | he
    · exact h _ _ he
    · exact hs _ _ (h _ _ he)
  · intro h a b he
    apply h
    exact ⟨fun hab => loopfree ⟨_, hab ▸ he⟩, Or.inl he⟩

theorem no_hom_of_loop {B : Type} (r : B → B → Prop) (hirr : ∀ a, ¬r a a)
    (hl : ∃ x, Edge D x x) (f : Vtx D → B) :
    ¬(∀ a b, Edge D a b → r (f a) (f b)) := by
  rintro h
  obtain ⟨x, he⟩ := hl
  exact hirr (f x) (h x x he)

end C173.Call04
