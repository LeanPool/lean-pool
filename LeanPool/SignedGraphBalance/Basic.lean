/-
Copyright (c) 2026 Takuya Nemoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Takuya Nemoto
-/
module

public import Mathlib.Init

-- The upstream MIT notice appears in LeanPool/SignedGraphBalance.lean.

/-!
# Structural balance of signed graphs

This development generalizes Harary's balance theorem for finite loopless
signed graphs. It equates two conditions for a signed undirected graph.

1. Every closed walk has positive sign product.
2. A Boolean labeling of the vertices places every positive edge within a part
   and every negative edge across the two parts.

The vertex type is arbitrary and may be empty or infinite. The graph can be
disconnected and can have loops. A part may be empty. The adjacency relation is
symmetric, and the sign is symmetric on adjacent pairs. The values assigned
to nonedges play no role.

The [upstream Lean theorem][upstream-balance] states this generalization.

[upstream-balance]: https://github.com/cpsbvbng26-dotcom/lean-all-papers/blob/078b8df12a93d07c38c15a04c83d1de4e530a8d8/LeanAllPapers/StructuralBalance.lean#L289

A walk may repeat vertices and edges, and it may have length zero.
`WalkParity G u v p` records the parity of the number of negative edges along
a walk from `u` to `v`. False represents positive sign product. True
represents negative sign product. The equation `Sign.parity_mul` identifies
sign multiplication with Boolean exclusive or. A negative loop is a closed
walk of length one and also has both endpoints in the same part, so it
violates both conditions. Positive loops are compatible with either.

The construction from balance chooses a representative vertex in each
component and a walk parity from the representative to each vertex.
Both choices use Lean's classical choice.
-/

@[expose] public section

namespace SignedGraphBalance

variable {V : Type}

/-- The sign of an edge. -/
inductive Sign where
  | pos : Sign
  | neg : Sign
deriving DecidableEq, Repr

namespace Sign

/-- The parity encoding of a sign, sending positive to false and negative to true.
-/
def parity : Sign → Bool
  | .pos => false
  | .neg => true

/-- The product of two signs. -/
def mul : Sign → Sign → Sign
  | .pos, s => s
  | .neg, .pos => .neg
  | .neg, .neg => .pos

/-- The parity of a sign product is the exclusive or of the parities.
-/
theorem parity_mul (s t : Sign) : (s.mul t).parity = (s.parity ^^ t.parity) := by
  cases s <;> cases t <;> rfl

theorem eq_pos_iff_parity (s : Sign) : s = .pos ↔ s.parity = false := by
  cases s <;> decide

theorem eq_neg_iff_parity (s : Sign) : s = .neg ↔ s.parity = true := by
  cases s <;> decide

end Sign

/-- An undirected signed graph whose adjacency relation can include self-loops.
Signs away from the adjacency relation are unconstrained.
-/
structure SignedGraph (V : Type) where
  /-- Symmetric adjacency, allowing loops. -/
  adj : V → V → Prop
  /-- The sign on each adjacent pair. -/
  sign : V → V → Sign
  adj_symm : ∀ {u v : V}, adj u v → adj v u
  sign_symm : ∀ {u v : V}, adj u v → sign v u = sign u v

namespace SignedGraph

/-- A walk from `u` to `v` whose sign product has parity `p`.
Repeated vertices and edges are allowed. The empty walk has positive product.
-/
inductive WalkParity (G : SignedGraph V) : V → V → Bool → Prop where
  | nil (v : V) : WalkParity G v v false
  | cons {u v w : V} {p : Bool} (h : G.adj u v) (rest : WalkParity G v w p) :
      WalkParity G u w ((G.sign u v).parity ^^ p)

/-- Reachability by a walk of either parity. -/
def Reach (G : SignedGraph V) (u v : V) : Prop :=
  ∃ p : Bool, WalkParity G u v p

/-- Every closed walk has positive sign product. -/
def Balanced (G : SignedGraph V) : Prop :=
  ∀ (v : V) (p : Bool), WalkParity G v v p → p = false

/-- A Boolean vertex labeling that places positive edges within the same part
and negative edges across parts. The labeling may be constant.
-/
def HasBalancedPartition (G : SignedGraph V) : Prop :=
  ∃ f : V → Bool, ∀ {u v : V}, G.adj u v →
    (G.sign u v = .pos ∧ f u = f v) ∨ (G.sign u v = .neg ∧ f u ≠ f v)

end SignedGraph

/-! ## Boolean parity identities -/

theorem boolXorAssoc (a b c : Bool) : ((a ^^ b) ^^ c) = (a ^^ (b ^^ c)) :=
  Bool.xor_assoc a b c

theorem boolXorComm (a b : Bool) : (a ^^ b) = (b ^^ a) :=
  Bool.xor_comm a b

theorem boolXorSelf (a : Bool) : (a ^^ a) = false :=
  Bool.xor_self a

theorem boolXorFalse (a : Bool) : (a ^^ false) = a :=
  Bool.xor_false a

theorem boolFalseXor (a : Bool) : (false ^^ a) = a :=
  Bool.false_xor a

theorem boolXorCancelMiddle (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Extract the middle parity from the vanishing parity of a closed walk.
-/
theorem eqXorOfXorXorEqFalse {a b c : Bool} (h : ((a ^^ b) ^^ c) = false) :
    b = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- The sign rule for a balanced partition is equivalent to a parity equation.
-/
theorem parityEqXorIff {s : Sign} {a b : Bool} :
    s.parity = (a ^^ b) ↔ (s = .pos ∧ a = b) ∨ (s = .neg ∧ a ≠ b) := by
  cases s <;> cases a <;> cases b <;> decide

/-! ## Walk operations -/

open SignedGraph in
/-- A single edge gives a walk, including when the edge is a loop. -/
theorem walkParitySingle (G : SignedGraph V) {u v : V} (h : G.adj u v) :
    WalkParity G u v (G.sign u v).parity := by
  have := WalkParity.cons h (WalkParity.nil v)
  rwa [boolXorFalse] at this

open SignedGraph in
/-- Concatenating walks adds their parities by exclusive or. -/
theorem walkParityAppend (G : SignedGraph V) {u v : V} {p : Bool}
    (h1 : WalkParity G u v p) :
    ∀ {w : V} {q : Bool}, WalkParity G v w q → WalkParity G u w (p ^^ q) := by
  induction h1 with
  | nil v =>
      intro w q h2
      rwa [boolFalseXor]
  | cons h rest ih =>
      intro w q h2
      rw [boolXorAssoc]
      exact WalkParity.cons h (ih h2)

open SignedGraph in
/-- Reversing a walk preserves parity by symmetry of the edge signs. -/
theorem walkParityReverse (G : SignedGraph V) {u v : V} {p : Bool}
    (h : WalkParity G u v p) : WalkParity G v u p := by
  induction h with
  | nil v => exact WalkParity.nil v
  | @cons u v w p hadj rest ih =>
      have hsingle := walkParitySingle G (G.adj_symm hadj)
      have happ := walkParityAppend G ih hsingle
      rw [G.sign_symm hadj, boolXorComm] at happ
      exact happ

/-! ## Reachability as an equivalence relation -/

theorem reachRefl (G : SignedGraph V) (v : V) : G.Reach v v :=
  ⟨false, SignedGraph.WalkParity.nil v⟩

theorem reachSymm (G : SignedGraph V) {u v : V} (h : G.Reach u v) : G.Reach v u :=
  let ⟨p, hp⟩ := h
  ⟨p, walkParityReverse G hp⟩

theorem reachTrans (G : SignedGraph V) {u v w : V}
    (h1 : G.Reach u v) (h2 : G.Reach v w) : G.Reach u w :=
  let ⟨p, hp⟩ := h1
  let ⟨q, hq⟩ := h2
  ⟨p ^^ q, walkParityAppend G hp hq⟩

/-- The setoid of vertices in the same connected component. -/
def reachSetoid (G : SignedGraph V) : Setoid V where
  r := G.Reach
  iseqv := ⟨reachRefl G, fun h => reachSymm G h, fun h1 h2 => reachTrans G h1 h2⟩

/-- Choose one representative vertex of each connected component using classical choice.
-/
noncomputable def quotientRep (G : SignedGraph V)
    (q : Quotient (reachSetoid G)) : V :=
  Classical.choose (Quotient.exists_rep q)

/-- The representative vertex of the component containing `v`. -/
noncomputable def componentRoot (G : SignedGraph V) (v : V) : V :=
  quotientRep G (Quotient.mk (reachSetoid G) v)

theorem componentRootMk (G : SignedGraph V) (v : V) :
    Quotient.mk (reachSetoid G) (componentRoot G v) = Quotient.mk (reachSetoid G) v :=
  Classical.choose_spec (Quotient.exists_rep (Quotient.mk (reachSetoid G) v))

/-- A vertex is reachable from the representative of its component. -/
theorem reachComponentRoot (G : SignedGraph V) (v : V) :
    G.Reach (componentRoot G v) v :=
  Quotient.exact (componentRootMk G v)

/-- Reachable vertices have the same component representative. -/
theorem componentRootEqOfReach (G : SignedGraph V) {u v : V} (h : G.Reach u v) :
    componentRoot G u = componentRoot G v := by
  have hmk : Quotient.mk (reachSetoid G) u = Quotient.mk (reachSetoid G) v :=
    Quotient.sound h
  exact congrArg (quotientRep G) hmk

/-! ## A balanced partition implies balance without choice -/

open SignedGraph in
/-- When a labeling satisfies the parity equation on every edge, the parity of
a walk depends only on the labels of its endpoints.
-/
theorem walkParityEqXorOfPartition (G : SignedGraph V) (f : V → Bool)
    (hf : ∀ {u v : V}, G.adj u v → (G.sign u v).parity = (f u ^^ f v))
    {u v : V} {p : Bool} (h : WalkParity G u v p) :
    p = (f u ^^ f v) := by
  induction h with
  | nil v => exact (boolXorSelf (f v)).symm
  | @cons u v w p hadj rest ih =>
      rw [hf hadj, ih, boolXorCancelMiddle]

theorem balancedOfPartition (G : SignedGraph V)
    (h : G.HasBalancedPartition) : G.Balanced := by
  obtain ⟨f, hf⟩ := h
  intro v p hwalk
  have hf' : ∀ {u v : V}, G.adj u v → (G.sign u v).parity = (f u ^^ f v) :=
    fun hadj => parityEqXorIff.mpr (hf hadj)
  have hEq := walkParityEqXorOfPartition G f hf' hwalk
  rw [hEq, boolXorSelf]

/-! ## Balance gives a partition by classical choice -/

/-- In each component choose a representative vertex and label every vertex by
the sign parity of a walk from that representative. The edge rule follows
from balance applied to the closed walk that joins the representative to one
endpoint, traverses the edge and returns via the other endpoint.
-/
theorem partitionOfBalanced (G : SignedGraph V)
    (hbal : G.Balanced) : G.HasBalancedPartition := by
  have hex : ∀ v : V, ∃ p : Bool,
      SignedGraph.WalkParity G (componentRoot G v) v p :=
    fun v => reachComponentRoot G v
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice hex
  refine ⟨f, ?_⟩
  intro u v hadj
  rw [← parityEqXorIff]
  have hroot : componentRoot G u = componentRoot G v :=
    componentRootEqOfReach G ⟨_, walkParitySingle G hadj⟩
  have hrev : SignedGraph.WalkParity G v (componentRoot G u) (f v) := by
    have h := walkParityReverse G (hf v)
    rwa [← hroot] at h
  have hclosed : SignedGraph.WalkParity G (componentRoot G u) (componentRoot G u)
      ((f u ^^ (G.sign u v).parity) ^^ f v) :=
    walkParityAppend G
      (walkParityAppend G (hf u) (walkParitySingle G hadj)) hrev
  have hzero := hbal _ _ hclosed
  exact eqXorOfXorXorEqFalse hzero

/-! ## The structural balance theorem -/

/-- A signed undirected graph is balanced exactly when it admits a balanced
partition. The result permits self-loops and arbitrary vertex types,
including empty and infinite types, with no connectedness assumption.
-/
theorem balancedIffPartition (G : SignedGraph V) :
    G.Balanced ↔ G.HasBalancedPartition :=
  ⟨partitionOfBalanced G, balancedOfPartition G⟩

/-- The balance equivalence also holds for a graph connected to the given vertex.
-/
theorem balancedIffPartitionOfConnected (G : SignedGraph V)
    (_hconn : ∀ u v : V, G.Reach u v) :
    G.Balanced ↔ G.HasBalancedPartition :=
  balancedIffPartition G

/-- A self-loop of a balanced graph is positive, since it is a closed walk of
length one.
-/
theorem balancedSelfLoopPos (G : SignedGraph V) (hbal : G.Balanced)
    {v : V} (h : G.adj v v) : G.sign v v = .pos := by
  have hzero := hbal v _ (walkParitySingle G h)
  exact (Sign.eq_pos_iff_parity _).mpr hzero

end SignedGraphBalance
