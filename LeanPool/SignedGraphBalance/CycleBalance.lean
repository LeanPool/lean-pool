/-
Copyright (c) 2026 Takuya Nemoto. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Takuya Nemoto
-/
module

public import LeanPool.SignedGraphBalance.Basic

-- The upstream MIT notice appears in LeanPool/SignedGraphBalance.lean.

/-!
# Simple cycles and uniqueness of balanced labelings

This module derives a simple-cycle criterion for balance and classifies the
balanced labelings of a signed undirected graph.

## The cycle criterion

For a list of vertices, take the edges between successive vertices and then
the edge returning to the first vertex. A simple cycle has at least three
vertices, all distinct, and all these edges exist. This convention includes
triangles.

The empty list has no edges and has positive sign product. A singleton list
describes a self-loop. A two-vertex list traverses an edge and immediately
traverses it in reverse, so its sign product is positive by symmetry. The
same symmetry applies when the two vertices coincide.

A one-vertex graph with a negative self-loop satisfies the simple-cycle
condition vacuously, yet it has no balanced labeling. Positivity of all
self-loops supplies the missing condition. Splitting a walk at a repeated
vertex gives two shorter closed walks and reduces the verification to the
simple cycles, loops and two-edge returns.

## Componentwise uniqueness

For a balanced labeling, the sign product on any walk is the exclusive or
of its endpoint labels. Two balanced labelings therefore have the same
relative labels on reachable pairs. The pointwise difference of the two
labelings is constant on each component. Conversely, flipping every label
of a component preserves the edge sign rule.
-/

@[expose] public section

namespace SignedGraphBalance

variable {V : Type}

/-!
## Representing walks by vertex lists

The chain predicates start at the given vertex and visit the vertices of
the list in order. The cyclic predicates include the edge from the final
vertex back to the initial vertex.
-/

/-- The last vertex of the list, with `d` as the default for the empty list.
-/
def lastOr : V → List V → V
  | d, [] => d
  | _, a :: rest => lastOr a rest

theorem lastOr_nil (d : V) : lastOr d ([] : List V) = d := rfl

theorem lastOr_cons (d a : V) (rest : List V) :
    lastOr d (a :: rest) = lastOr a rest := rfl

/-- The last element of a nonempty list is independent of the default. -/
theorem lastOr_eq_of_ne_nil {L : List V} (h : L ≠ []) (d e : V) :
    lastOr d L = lastOr e L := by
  cases L with
  | nil => exact absurd rfl h
  | cons a rest => rfl

/-- The last element of a concatenation, using the last element of the first
list as a default when the second list is empty.
-/
theorem lastOr_append (A B : List V) (d : V) :
    lastOr d (A ++ B) = lastOr (lastOr d A) B := by
  induction A generalizing d with
  | nil => rfl
  | cons a A ih => exact ih (d := a)

/-- The last vertex of `A ++ x :: C` is the last vertex of `x :: C`. -/
theorem lastOr_append_cons (A : List V) (x : V) (C : List V) (d : V) :
    lastOr d (A ++ x :: C) = lastOr x C := by
  rw [lastOr_append]
  rfl

/-- The sign parity of the walk from `prev` through the vertices of the list.
-/
def chainParityFrom (G : SignedGraph V) : V → List V → Bool
  | _, [] => false
  | prev, a :: rest => (G.sign prev a).parity ^^ chainParityFrom G a rest

/-- All the edges exist along the walk from `prev` through the list. -/
def chainAdjFrom (G : SignedGraph V) : V → List V → Prop
  | _, [] => True
  | prev, a :: rest => G.adj prev a ∧ chainAdjFrom G a rest

theorem chainParityFrom_nil (G : SignedGraph V) (prev : V) :
    chainParityFrom G prev [] = false := rfl

theorem chainParityFrom_cons (G : SignedGraph V) (prev a : V) (rest : List V) :
    chainParityFrom G prev (a :: rest)
      = ((G.sign prev a).parity ^^ chainParityFrom G a rest) := rfl

theorem chainAdjFrom_nil (G : SignedGraph V) (prev : V) :
    chainAdjFrom G prev [] = True := rfl

theorem chainAdjFrom_cons (G : SignedGraph V) (prev a : V) (rest : List V) :
    chainAdjFrom G prev (a :: rest)
      = (G.adj prev a ∧ chainAdjFrom G a rest) := rfl

/-- The sign parity of a concatenation is the exclusive or of the two parities. -/
theorem chainParityFrom_append (G : SignedGraph V) (A B : List V) (prev : V) :
    chainParityFrom G prev (A ++ B)
      = (chainParityFrom G prev A ^^ chainParityFrom G (lastOr prev A) B) := by
  induction A generalizing prev with
  | nil =>
      change chainParityFrom G prev B
        = (false ^^ chainParityFrom G prev B)
      rw [boolFalseXor]
  | cons a A ih =>
      change ((G.sign prev a).parity ^^ chainParityFrom G a (A ++ B))
        = (((G.sign prev a).parity ^^ chainParityFrom G a A)
            ^^ chainParityFrom G (lastOr a A) B)
      rw [ih (prev := a)]
      exact (boolXorAssoc _ _ _).symm

/-- Adjacency along a concatenation splits into adjacency along the two lists. -/
theorem chainAdjFrom_append (G : SignedGraph V) (A B : List V) (prev : V) :
    chainAdjFrom G prev (A ++ B)
      ↔ chainAdjFrom G prev A ∧ chainAdjFrom G (lastOr prev A) B := by
  induction A generalizing prev with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons a A ih =>
      constructor
      · intro h
        obtain ⟨hadj, hrest⟩ := h
        obtain ⟨h1, h2⟩ := (ih (prev := a)).mp hrest
        exact ⟨⟨hadj, h1⟩, h2⟩
      · intro h
        obtain ⟨⟨hadj, h1⟩, h2⟩ := h
        exact ⟨hadj, (ih (prev := a)).mpr ⟨h1, h2⟩⟩

/-- The sign parity of an open vertex-list walk. The empty and singleton lists
have positive product.
-/
def chainParity (G : SignedGraph V) : List V → Bool
  | [] => false
  | a :: rest => chainParityFrom G a rest

/-- The adjacency condition for an open walk given by a list of vertices. -/
def chainAdj (G : SignedGraph V) : List V → Prop
  | [] => True
  | a :: rest => chainAdjFrom G a rest

/-- The sign parity of a closed list walk, including the return edge. The
empty list has parity false. A singleton has the parity of its self-loop.
A pair has the parity of an edge and its reverse.
-/
def cyclicParity (G : SignedGraph V) : List V → Bool
  | [] => false
  | a :: rest => chainParityFrom G a rest ^^ (G.sign (lastOr a rest) a).parity

/-- All edges exist in a closed list walk, including the final return edge. -/
def cyclicAdj (G : SignedGraph V) : List V → Prop
  | [] => True
  | a :: rest => chainAdjFrom G a rest ∧ G.adj (lastOr a rest) a

theorem cyclicParity_nil (G : SignedGraph V) :
    cyclicParity G ([] : List V) = false := rfl

theorem cyclicParity_cons (G : SignedGraph V) (a : V) (rest : List V) :
    cyclicParity G (a :: rest)
      = (chainParityFrom G a rest ^^ (G.sign (lastOr a rest) a).parity) := rfl

theorem cyclicAdj_nil (G : SignedGraph V) :
    cyclicAdj G ([] : List V) = True := rfl

theorem cyclicAdj_cons (G : SignedGraph V) (a : V) (rest : List V) :
    cyclicAdj G (a :: rest)
      = (chainAdjFrom G a rest ∧ G.adj (lastOr a rest) a) := rfl

/-! ## Boolean parity identities -/

theorem boolXorCancelFlip (a b e : Bool) :
    ((a ^^ e) ^^ (b ^^ e)) = (a ^^ b) := by
  rw [Bool.xor_assoc a e, ← Bool.xor_assoc e b, Bool.xor_comm e b,
    Bool.xor_assoc b e, Bool.xor_self, Bool.xor_false]

theorem boolXorXorSelfLeft (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem boolEqOfXorEqFalse {a b : Bool} (h : (a ^^ b) = false) : a = b := by
  cases a <;> cases b <;> simp_all

theorem boolNotOfXorEqTrue {a b : Bool} (h : (a ^^ b) = true) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem boolEqOrNot (a b : Bool) : b = a ∨ b = !a := by
  cases a <;> cases b <;> simp

theorem boolEqIffOfXorEq {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) :
    (a = b) ↔ (c = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem boolFlipConstOfXorEq {a b c d : Bool} (h : (a ^^ b) = (c ^^ d)) :
    (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

theorem boolXorSplitRearrange (p q r s t u : Bool) :
    (((p ^^ q) ^^ ((r ^^ s) ^^ t)) ^^ u)
      = ((r ^^ s) ^^ (((p ^^ q) ^^ t) ^^ u)) := by
  rw [Bool.xor_left_comm (p ^^ q) (r ^^ s) t, Bool.xor_assoc]

/-! ## Simple cycles and positive loops -/

/-- A simple cycle is a closed list walk of length at least three with
distinct vertices. Thus it contains neither loops nor two-edge returns.
-/
def IsSimpleCycle (G : SignedGraph V) (L : List V) : Prop :=
  L.Nodup ∧ 3 ≤ L.length ∧ cyclicAdj G L

/-- The sign product of every simple cycle is positive.
-/
def SimpleCycleBalanced (G : SignedGraph V) : Prop :=
  ∀ L : List V, IsSimpleCycle G L → cyclicParity G L = false

/-- Every self-loop is positive. This handles closed list walks of length one.
-/
def SelfLoopPos (G : SignedGraph V) : Prop :=
  ∀ v : V, G.adj v v → G.sign v v = .pos

/-- The sign parity of a singleton cycle is the parity of its self-loop. -/
theorem cyclicParity_singleton (G : SignedGraph V) (v : V) :
    cyclicParity G [v] = (G.sign v v).parity := by
  change (false ^^ (G.sign v v).parity) = (G.sign v v).parity
  rw [boolFalseXor]

/-- The singleton list gives a closed walk exactly when its loop exists. -/
theorem cyclicAdj_singleton_iff (G : SignedGraph V) {v : V} :
    cyclicAdj G [v] ↔ G.adj v v :=
  ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩

/-- The sign parity of a singleton cycle is false when loops are positive. -/
theorem cyclicParity_singleton_eq_false (G : SignedGraph V)
    (hloop : SelfLoopPos G) {v : V} (hadj : cyclicAdj G [v]) :
    cyclicParity G [v] = false := by
  rw [cyclicParity_singleton, hloop v ((cyclicAdj_singleton_iff G).mp hadj)]
  rfl

/-- The sign parity of a two-vertex closed walk is false because opposite
orientations of the same edge have the same sign.
-/
theorem cyclicParity_pair (G : SignedGraph V) {u v : V}
    (hadj : cyclicAdj G [u, v]) : cyclicParity G [u, v] = false := by
  obtain ⟨⟨huv, -⟩, -⟩ := hadj
  change (((G.sign u v).parity ^^ false) ^^ (G.sign v u).parity) = false
  rw [G.sign_symm huv, boolXorFalse, boolXorSelf]

/-- Balance of all closed walks implies positivity of self-loops. -/
theorem selfLoopPos_of_balanced (G : SignedGraph V) (hbal : G.Balanced) :
    SelfLoopPos G :=
  fun _v h => balancedSelfLoopPos G hbal h

/-!
## Splitting at a repeated vertex

Repeating a vertex in a closed list walk allows it to be divided into two
shorter closed walks. Their edge occurrences partition those of the
original walk.
-/

/-- The walk's parity after decomposing at the vertex `x`. -/
theorem chainParityFrom_append_cons (G : SignedGraph V) (prev : V)
    (B : List V) (x : V) (C : List V) :
    chainParityFrom G prev (B ++ x :: C)
      = ((chainParityFrom G prev B ^^ (G.sign (lastOr prev B) x).parity)
          ^^ chainParityFrom G x C) := by
  rw [chainParityFrom_append]
  change (chainParityFrom G prev B
      ^^ ((G.sign (lastOr prev B) x).parity ^^ chainParityFrom G x C)) = _
  exact (boolXorAssoc _ _ _).symm

/-- The walk's adjacency condition after decomposing at the vertex `x`. -/
theorem chainAdjFrom_append_cons (G : SignedGraph V) (prev : V)
    (B : List V) (x : V) (C : List V) :
    chainAdjFrom G prev (B ++ x :: C)
      ↔ chainAdjFrom G prev B ∧ G.adj (lastOr prev B) x
          ∧ chainAdjFrom G x C :=
  chainAdjFrom_append G B (x :: C) prev

/-- Split a list at the occurrence of a member. -/
theorem exists_append_cons_of_mem {x : V} {L : List V} (h : x ∈ L) :
    ∃ B C : List V, L = B ++ x :: C := by
  induction L with
  | nil => cases h
  | cons a L ih =>
      cases List.mem_cons.mp h with
      | inl heq =>
          subst heq
          exact ⟨[], L, rfl⟩
      | inr hmem =>
          obtain ⟨B, C, hL⟩ := ih hmem
          exact ⟨a :: B, C, by rw [hL]; rfl⟩

/-- A list with a repeated vertex `x` can be written `A ++ x :: (B ++ x :: C)`.
-/
theorem exists_duplicate_decomp {L : List V} (h : ¬ L.Nodup) :
    ∃ (A : List V) (x : V) (B C : List V), L = A ++ x :: (B ++ x :: C) := by
  induction L with
  | nil => exact absurd List.nodup_nil h
  | cons a L ih =>
      by_cases hL : L.Nodup
      · by_cases ha : a ∈ L
        · obtain ⟨B, C, hsplit⟩ := exists_append_cons_of_mem ha
          exact ⟨[], a, B, C, by simp [hsplit]⟩
        · exact absurd (List.nodup_cons.mpr ⟨ha, hL⟩) h
      · obtain ⟨A, x, B, C, hdecomp⟩ := ih hL
        exact ⟨a :: A, x, B, C, by simp [hdecomp]⟩

/-- The parity of the original closed list walk is the exclusive or of the
parities of the two closed list walks cut at the repeated vertex.
This splitting also covers empty sublists and uses no sign symmetry.
-/
theorem cyclicParity_split_duplicate (G : SignedGraph V)
    (A : List V) (x : V) (B C : List V) :
    cyclicParity G (A ++ x :: (B ++ x :: C))
      = (cyclicParity G (x :: B) ^^ cyclicParity G (A ++ x :: C)) := by
  cases A with
  | nil =>
      change (chainParityFrom G x (B ++ x :: C)
          ^^ (G.sign (lastOr x (B ++ x :: C)) x).parity)
        = ((chainParityFrom G x B ^^ (G.sign (lastOr x B) x).parity)
            ^^ (chainParityFrom G x C ^^ (G.sign (lastOr x C) x).parity))
      rw [chainParityFrom_append_cons, lastOr_append_cons]
      exact boolXorAssoc _ _ _
  | cons a A' =>
      change (chainParityFrom G a (A' ++ x :: (B ++ x :: C))
          ^^ (G.sign (lastOr a (A' ++ x :: (B ++ x :: C))) a).parity)
        = ((chainParityFrom G x B ^^ (G.sign (lastOr x B) x).parity)
            ^^ (chainParityFrom G a (A' ++ x :: C)
                ^^ (G.sign (lastOr a (A' ++ x :: C)) a).parity))
      rw [chainParityFrom_append_cons G a A' x (B ++ x :: C),
        chainParityFrom_append_cons G x B x C,
        chainParityFrom_append_cons G a A' x C,
        lastOr_append_cons A' x (B ++ x :: C) a,
        lastOr_append_cons B x C x,
        lastOr_append_cons A' x C a]
      exact boolXorSplitRearrange _ _ _ _ _ _

/-- Restrict adjacency to the two closed walks formed at a duplicate vertex. -/
theorem cyclicAdj_split_duplicate (G : SignedGraph V)
    (A : List V) (x : V) (B C : List V)
    (hadj : cyclicAdj G (A ++ x :: (B ++ x :: C))) :
    cyclicAdj G (x :: B) ∧ cyclicAdj G (A ++ x :: C) := by
  cases A with
  | nil =>
      obtain ⟨hchain, hclose⟩ := hadj
      rw [lastOr_append_cons] at hclose
      obtain ⟨hB, hadjBx, hC⟩ :=
        (chainAdjFrom_append_cons G x B x C).mp hchain
      exact ⟨⟨hB, hadjBx⟩, ⟨hC, hclose⟩⟩
  | cons a A' =>
      have hadj' : cyclicAdj G (a :: (A' ++ x :: (B ++ x :: C))) := hadj
      obtain ⟨hchain, hclose⟩ := hadj'
      rw [lastOr_append_cons A' x (B ++ x :: C) a,
        lastOr_append_cons B x C x] at hclose
      obtain ⟨hA', hadjA'x, hrest⟩ :=
        (chainAdjFrom_append_cons G a A' x (B ++ x :: C)).mp hchain
      obtain ⟨hB, hadjBx, hC⟩ :=
        (chainAdjFrom_append_cons G x B x C).mp hrest
      refine ⟨⟨hB, hadjBx⟩, ⟨?_, ?_⟩⟩
      · exact (chainAdjFrom_append_cons G a A' x C).mpr ⟨hA', hadjA'x, hC⟩
      · change G.adj (lastOr a (A' ++ x :: C)) a
        rw [lastOr_append_cons]
        exact hclose

/-! ## Positive simple cycles and loops imply positive closed walks -/

/-- Under the cycle and loop conditions, every closed list walk has positive
sign product. Induction on the length treats the empty list, loops and
two-edge returns directly. Longer closed walks either give a simple cycle
or split at a repeated vertex into two shorter closed walks.
-/
theorem cyclicParity_eq_false_of_simpleCycleBalanced (G : SignedGraph V)
    (hcycle : SimpleCycleBalanced G) (hloop : SelfLoopPos G)
    (L : List V) (hadj : cyclicAdj G L) : cyclicParity G L = false := by
  have key : ∀ (n : Nat) (L : List V), L.length ≤ n →
      cyclicAdj G L → cyclicParity G L = false := by
    intro n
    induction n with
    | zero =>
        intro L hlen _hadj
        cases L with
        | nil => rfl
        | cons a rest => simp at hlen
    | succ n ih =>
        intro L hlen hadj
        cases L with
        | nil => rfl
        | cons a rest =>
            cases rest with
            | nil => exact cyclicParity_singleton_eq_false G hloop hadj
            | cons b rest =>
                cases rest with
                | nil => exact cyclicParity_pair G hadj
                | cons c rest =>
                    by_cases hnodup : (a :: b :: c :: rest).Nodup
                    · exact hcycle _ ⟨hnodup, by
                        change 3 ≤ rest.length + 3
                        omega, hadj⟩
                    · obtain ⟨A, x, B, C, hdecomp⟩ :=
                        exists_duplicate_decomp hnodup
                      rw [hdecomp] at hadj hlen
                      obtain ⟨hadj1, hadj2⟩ :=
                        cyclicAdj_split_duplicate G A x B C hadj
                      have hlen1 : (x :: B).length ≤ n := by
                        simp only [List.length_append, List.length_cons] at hlen ⊢
                        omega
                      have hlen2 : (A ++ x :: C).length ≤ n := by
                        simp only [List.length_append, List.length_cons] at hlen ⊢
                        omega
                      rw [hdecomp, cyclicParity_split_duplicate,
                        ih _ hlen1 hadj1, ih _ hlen2 hadj2]
                      rfl
  exact key L.length L (Nat.le_refl _) hadj

/-! ## Converting between list walks and the parity relation -/

/-- A walk `WalkParity G u w p` admits a corresponding list of vertices
visited after `u`, ending at `w` and recording sign parity `p`.
-/
theorem exists_chain_of_walkParity (G : SignedGraph V) {u w : V} {p : Bool}
    (h : SignedGraph.WalkParity G u w p) :
    ∃ rest : List V, chainAdjFrom G u rest ∧ lastOr u rest = w
      ∧ chainParityFrom G u rest = p := by
  induction h with
  | nil v => exact ⟨[], trivial, rfl, rfl⟩
  | @cons u v w p hadj _rest ih =>
      obtain ⟨rest, hchain, hlast, hpar⟩ := ih
      refine ⟨v :: rest, ⟨hadj, hchain⟩, hlast, ?_⟩
      change ((G.sign u v).parity ^^ chainParityFrom G v rest)
        = ((G.sign u v).parity ^^ p)
      rw [hpar]

/-- A nonempty list can be written as a prefix followed by its last element. -/
theorem exists_append_singleton_of_ne_nil :
    ∀ (L : List V), L ≠ [] →
      ∃ (M : List V) (x : V), L = M ++ [x] ∧ ∀ d : V, lastOr d L = x := by
  intro L
  induction L with
  | nil => intro h; exact absurd rfl h
  | cons a L ih =>
      intro _h
      cases L with
      | nil => exact ⟨[], a, rfl, fun _d => rfl⟩
      | cons b rest =>
          obtain ⟨M, x, hL, hlast⟩ := ih (by simp)
          refine ⟨a :: M, x, by simp [hL], fun d => ?_⟩
          change lastOr a (b :: rest) = x
          exact hlast a

/-- Convert a list presentation of an open walk to the parity relation. -/
theorem walkParity_of_chainAdjFrom (G : SignedGraph V) {prev : V}
    {L : List V} (hadj : chainAdjFrom G prev L) :
    SignedGraph.WalkParity G prev (lastOr prev L) (chainParityFrom G prev L) := by
  induction L generalizing prev with
  | nil => exact SignedGraph.WalkParity.nil prev
  | cons a rest ih =>
      obtain ⟨hadj1, hadjRest⟩ := hadj
      exact SignedGraph.WalkParity.cons hadj1 (ih (prev := a) hadjRest)

/-- A nonempty open list walk has the endpoints and parity of its list presentation. -/
theorem walkParity_of_chainAdj (G : SignedGraph V) {a : V} {rest : List V}
    (hadj : chainAdj G (a :: rest)) :
    SignedGraph.WalkParity G a (lastOr a rest) (chainParity G (a :: rest)) :=
  walkParity_of_chainAdjFrom G hadj

/-- Convert a closed list walk to the parity relation. -/
theorem walkParity_of_cyclicAdj (G : SignedGraph V) {a : V} {rest : List V}
    (hadj : cyclicAdj G (a :: rest)) :
    SignedGraph.WalkParity G a a (cyclicParity G (a :: rest)) := by
  obtain ⟨hchain, hclose⟩ := hadj
  exact walkParityAppend G (walkParity_of_chainAdjFrom G hchain)
    (walkParitySingle G hclose)

/-! ## Equivalence of the cycle criterion and structural balance -/

/-- Positivity of simple cycles and loops implies balance of all closed walks.
A closed walk represented by a list can drop the final repeated initial
vertex to obtain a cyclic list. The length-zero case is immediate.
-/
theorem balanced_of_simpleCycleBalanced (G : SignedGraph V)
    (hcycle : SimpleCycleBalanced G) (hloop : SelfLoopPos G) :
    G.Balanced := by
  intro v p hwalk
  obtain ⟨rest, hchain, hlast, hpar⟩ := exists_chain_of_walkParity G hwalk
  cases rest with
  | nil => exact hpar.symm
  | cons b rest' =>
      obtain ⟨M, x, hrest, hlastx⟩ :=
        exists_append_singleton_of_ne_nil (b :: rest') (by simp)
      have hx : x = v := (hlastx v).symm.trans hlast
      rw [hx] at hrest
      rw [hrest] at hchain hpar
      have hcycAdj : cyclicAdj G (v :: M) := by
        obtain ⟨hM, hadjMv, -⟩ :=
          (chainAdjFrom_append_cons G v M v []).mp hchain
        exact ⟨hM, hadjMv⟩
      have hcycPar : cyclicParity G (v :: M) = p := by
        change (chainParityFrom G v M ^^ (G.sign (lastOr v M) v).parity) = p
        rw [← hpar, chainParityFrom_append_cons]
        change _ = ((chainParityFrom G v M ^^ (G.sign (lastOr v M) v).parity)
          ^^ false)
        rw [boolXorFalse]
      have hzero := cyclicParity_eq_false_of_simpleCycleBalanced G
        hcycle hloop (v :: M) hcycAdj
      rw [hcycPar] at hzero
      exact hzero

/-- Balance of closed walks implies positivity of simple cycles. -/
theorem simpleCycleBalanced_of_balanced (G : SignedGraph V)
    (hbal : G.Balanced) : SimpleCycleBalanced G := by
  intro L hsimple
  obtain ⟨_, hlen, hadj⟩ := hsimple
  cases L with
  | nil => simp at hlen
  | cons a rest => exact hbal a _ (walkParity_of_cyclicAdj G hadj)

/-- The simple-cycle and self-loop conditions give a balanced partition via
the closed-walk balance criterion.
-/
theorem partition_of_simpleCycleBalanced (G : SignedGraph V)
    (hcycle : SimpleCycleBalanced G) (hloop : SelfLoopPos G) :
    G.HasBalancedPartition :=
  partitionOfBalanced G (balanced_of_simpleCycleBalanced G hcycle hloop)

/-- Positive simple cycles and self-loops are equivalent to balance.
-/
theorem simpleCycleBalanced_and_selfLoopPos_iff_balanced (G : SignedGraph V) :
    (SimpleCycleBalanced G ∧ SelfLoopPos G) ↔ G.Balanced :=
  ⟨fun h => balanced_of_simpleCycleBalanced G h.1 h.2,
   fun h => ⟨simpleCycleBalanced_of_balanced G h,
     selfLoopPos_of_balanced G h⟩⟩

/-- Positive simple cycles and self-loops are equivalent to existence of a
balanced partition.
-/
theorem simpleCycleBalanced_and_selfLoopPos_iff_partition (G : SignedGraph V) :
    (SimpleCycleBalanced G ∧ SelfLoopPos G) ↔ G.HasBalancedPartition :=
  ⟨fun h => partition_of_simpleCycleBalanced G h.1 h.2,
   fun h => (simpleCycleBalanced_and_selfLoopPos_iff_balanced G).mpr
     (balancedOfPartition G h)⟩

/-!
## A single negative loop

The graph below has no simple cycles and its self-loop prevents a
balanced partition.
-/

/-- The graph on `Unit` with a single negative loop. -/
def negSelfLoopGraph : SignedGraph Unit where
  adj _ _ := True
  sign _ _ := .neg
  adj_symm _ := trivial
  sign_symm _ := rfl

/-- The example satisfies the simple-cycle condition because it has no such cycles. -/
theorem simpleCycleBalanced_negSelfLoopGraph :
    SimpleCycleBalanced negSelfLoopGraph := by
  intro L hsimple
  obtain ⟨hnodup, hlen, -⟩ := hsimple
  cases L with
  | nil => simp at hlen
  | cons a rest =>
      cases rest with
      | nil => simp at hlen
      | cons b rest =>
          cases rest with
          | nil => simp at hlen
          | cons c rest =>
              obtain ⟨ha, -⟩ := List.nodup_cons.mp hnodup
              exact absurd (show a ∈ b :: c :: rest from by
                rw [show a = b from Subsingleton.elim a b]
                exact List.mem_cons_self) ha

/-- The example has a negative loop. -/
theorem not_selfLoopPos_negSelfLoopGraph :
    ¬ SelfLoopPos negSelfLoopGraph := by
  intro h
  have hsign := h () trivial
  change Sign.neg = Sign.pos at hsign
  cases hsign

/-- A graph with one negative loop has no balanced partition. -/
theorem not_hasBalancedPartition_negSelfLoopGraph :
    ¬ negSelfLoopGraph.HasBalancedPartition := by
  intro h
  obtain ⟨f, hf⟩ := h
  cases hf (u := ()) (v := ()) trivial with
  | inl hpos =>
      have hsign := hpos.1
      change Sign.neg = Sign.pos at hsign
      cases hsign
  | inr hneg => exact hneg.2 rfl

/-- The negative loop violates balance directly as a closed walk of length one.
-/
theorem not_balanced_negSelfLoopGraph :
    ¬ negSelfLoopGraph.Balanced := by
  intro hbal
  have hzero := hbal () true (walkParitySingle negSelfLoopGraph trivial)
  cases hzero

/-- The example satisfies the simple-cycle condition and violates loop
positivity, existence of a balanced partition and balance.
-/
theorem negSelfLoopGraph_counterexample :
    SimpleCycleBalanced negSelfLoopGraph
      ∧ ¬ SelfLoopPos negSelfLoopGraph
      ∧ ¬ negSelfLoopGraph.HasBalancedPartition
      ∧ ¬ negSelfLoopGraph.Balanced :=
  ⟨simpleCycleBalanced_negSelfLoopGraph,
   not_selfLoopPos_negSelfLoopGraph,
   not_hasBalancedPartition_negSelfLoopGraph,
   not_balanced_negSelfLoopGraph⟩

/-- The simple-cycle criterion alone is insufficient to imply a balanced partition.
-/
theorem simpleCycleBalanced_not_implies_partition :
    ¬ ∀ {W : Type} (G : SignedGraph W),
      SimpleCycleBalanced G → G.HasBalancedPartition := by
  intro h
  exact not_hasBalancedPartition_negSelfLoopGraph
    (h negSelfLoopGraph simpleCycleBalanced_negSelfLoopGraph)

/-! ## Uniqueness of partitions -/

/-- The labeling `f` is balanced if every edge within a label is positive
and every edge across labels is negative.
-/
def IsBalancedPartition (G : SignedGraph V) (f : V → Bool) : Prop :=
  ∀ {u v : V}, G.adj u v →
    (G.sign u v = .pos ∧ f u = f v) ∨ (G.sign u v = .neg ∧ f u ≠ f v)

theorem hasBalancedPartition_iff (G : SignedGraph V) :
    G.HasBalancedPartition ↔ ∃ f : V → Bool, IsBalancedPartition G f :=
  Iff.rfl

/-- The parity equation for the edge constraint of a balanced labeling. -/
theorem parity_eq_xor_of_isBalancedPartition (G : SignedGraph V)
    {f : V → Bool} (hf : IsBalancedPartition G f)
    {u v : V} (hadj : G.adj u v) :
    (G.sign u v).parity = (f u ^^ f v) :=
  parityEqXorIff.mpr (hf hadj)

/-- A walk has sign parity given by the exclusive or of its endpoint labels
for any balanced labeling.
-/
theorem walkParity_eq_xor_of_isBalancedPartition (G : SignedGraph V)
    {f : V → Bool} (hf : IsBalancedPartition G f)
    {u v : V} {p : Bool} (hwalk : SignedGraph.WalkParity G u v p) :
    p = (f u ^^ f v) :=
  walkParityEqXorOfPartition G f
    (fun hadj => parity_eq_xor_of_isBalancedPartition G hf hadj) hwalk

/-- Two balanced labelings agree on the relative labels along an edge.
-/
theorem xor_eq_xor_of_adj (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {u v : V} (hadj : G.adj u v) :
    (f u ^^ f v) = (g u ^^ g v) :=
  (parity_eq_xor_of_isBalancedPartition G hf hadj).symm.trans
    (parity_eq_xor_of_isBalancedPartition G hg hadj)

/-- Whether the endpoints of an edge have equal labels is independent of
the choice of balanced labeling.
-/
theorem eq_iff_eq_of_adj (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {u v : V} (hadj : G.adj u v) :
    (f u = f v) ↔ (g u = g v) :=
  boolEqIffOfXorEq (xor_eq_xor_of_adj G hf hg hadj)

/-- Whether the endpoints of an edge have different labels is independent of
the choice of balanced labeling.
-/
theorem ne_iff_ne_of_adj (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {u v : V} (hadj : G.adj u v) :
    (f u ≠ f v) ↔ (g u ≠ g v) :=
  ⟨fun h heq => h ((eq_iff_eq_of_adj G hf hg hadj).mpr heq),
   fun h heq => h ((eq_iff_eq_of_adj G hf hg hadj).mp heq)⟩

/-- Two balanced labelings agree on the relative labels at the endpoints of a walk. -/
theorem xor_eq_xor_of_walkParity (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g)
    {u v : V} {p : Bool} (hwalk : SignedGraph.WalkParity G u v p) :
    (f u ^^ f v) = (g u ^^ g v) :=
  (walkParity_eq_xor_of_isBalancedPartition G hf hwalk).symm.trans
    (walkParity_eq_xor_of_isBalancedPartition G hg hwalk)

/-- Any two reachable vertices have the same relative labels under any
two balanced labelings.
-/
theorem xor_eq_xor_of_reach (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {u v : V} (hreach : G.Reach u v) :
    (f u ^^ f v) = (g u ^^ g v) := by
  obtain ⟨_p, hwalk⟩ := hreach
  exact xor_eq_xor_of_walkParity G hf hg hwalk

/-- The pointwise difference of two balanced labelings is constant within
each connected component.
-/
theorem flip_eq_of_reach (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {u v : V} (hreach : G.Reach u v) :
    (f u ^^ g u) = (f v ^^ g v) :=
  boolFlipConstOfXorEq (xor_eq_xor_of_reach G hf hg hreach)

/-- One balanced labeling is obtained from another by flipping its labels
according to a componentwise-constant bit.
-/
theorem exists_componentwise_flip (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) :
    ∃ ε : V → Bool,
      (∀ u v : V, G.Reach u v → ε u = ε v)
        ∧ ∀ v : V, g v = (f v ^^ ε v) :=
  ⟨fun v => f v ^^ g v,
   fun _u _v hreach => flip_eq_of_reach G hf hg hreach,
   fun v => (boolXorXorSelfLeft (f v) (g v)).symm⟩

/-- Flipping labels by a bit that agrees at both endpoints of every edge
preserves the balanced-partition condition.
-/
theorem isBalancedPartition_flip (G : SignedGraph V)
    {f : V → Bool} (hf : IsBalancedPartition G f)
    {ε : V → Bool} (hε : ∀ {u v : V}, G.adj u v → ε u = ε v) :
    IsBalancedPartition G (fun v => f v ^^ ε v) := by
  intro u v hadj
  rw [← parityEqXorIff]
  change (G.sign u v).parity = ((f u ^^ ε u) ^^ (f v ^^ ε v))
  rw [hε hadj, boolXorCancelFlip]
  exact parity_eq_xor_of_isBalancedPartition G hf hadj

/-- Flipping an entire connected component preserves balance of the labeling. -/
theorem isBalancedPartition_flip_of_reach_const (G : SignedGraph V)
    {f : V → Bool} (hf : IsBalancedPartition G f)
    {ε : V → Bool} (hε : ∀ u v : V, G.Reach u v → ε u = ε v) :
    IsBalancedPartition G (fun v => f v ^^ ε v) :=
  isBalancedPartition_flip G hf
    (fun hadj => hε _ _ ⟨_, walkParitySingle G hadj⟩)

/-- Relative to a fixed balanced labeling, the balanced labelings are
exactly those obtained by independently flipping connected components.
-/
theorem isBalancedPartition_iff_exists_componentwise_flip (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f) :
    IsBalancedPartition G g
      ↔ ∃ ε : V → Bool,
          (∀ u v : V, G.Reach u v → ε u = ε v)
            ∧ ∀ v : V, g v = (f v ^^ ε v) := by
  constructor
  · intro hg
    exact exists_componentwise_flip G hf hg
  · intro h
    obtain ⟨ε, hε, hgEq⟩ := h
    have hfun : g = fun v => f v ^^ ε v := funext hgEq
    have hflip : IsBalancedPartition G (fun v => f v ^^ ε v) :=
      isBalancedPartition_flip_of_reach_const G hf hε
    rw [hfun]
    intro _u _v hadj
    exact hflip hadj

/-- Agreement at one vertex implies agreement throughout its component. -/
theorem eq_of_reach_of_eq_at_root (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {r v : V}
    (hroot : f r = g r) (hreach : G.Reach r v) : f v = g v := by
  have hflip := flip_eq_of_reach G hf hg hreach
  rw [hroot, boolXorSelf] at hflip
  exact boolEqOfXorEqFalse hflip.symm

theorem boolXorNotSelf (a : Bool) : (a ^^ !a) = true :=
  Bool.xor_not_self a

/-- Opposite labels at one vertex imply opposite labels throughout its component. -/
theorem eq_not_of_reach_of_eq_not_at_root (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {r v : V}
    (hroot : g r = !f r) (hreach : G.Reach r v) : g v = !f v := by
  have hflip := flip_eq_of_reach G hf hg hreach
  rw [hroot, boolXorNotSelf] at hflip
  exact boolNotOfXorEqTrue hflip.symm

/-- At any two reachable vertices, the two balanced labelings either agree at
both vertices or have opposite labels at both vertices.
-/
theorem eq_or_eq_not_of_reach (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {r v : V} (hreach : G.Reach r v) :
    (g v = f v ∧ g r = f r) ∨ (g v = !f v ∧ g r = !f r) := by
  cases boolEqOrNot (f r) (g r) with
  | inl hroot =>
      exact Or.inl ⟨(eq_of_reach_of_eq_at_root G hf hg hroot.symm hreach).symm,
        hroot⟩
  | inr hroot =>
      exact Or.inr ⟨eq_not_of_reach_of_eq_not_at_root G hf hg hroot hreach,
        hroot⟩

/-- On a graph connected to `r`, two balanced labelings either agree
everywhere or differ everywhere.
-/
theorem eq_or_eq_not_of_connected (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) (r : V)
    (hconn : ∀ v : V, G.Reach r v) :
    (∀ v : V, g v = f v) ∨ (∀ v : V, g v = !f v) := by
  cases boolEqOrNot (f r) (g r) with
  | inl hroot =>
      exact Or.inl fun v =>
        (eq_of_reach_of_eq_at_root G hf hg hroot.symm (hconn v)).symm
  | inr hroot =>
      exact Or.inr fun v =>
        eq_not_of_reach_of_eq_not_at_root G hf hg hroot (hconn v)

/-- In a connected graph a balanced labeling is unique once the label at a
single vertex is fixed.
-/
theorem eq_all_of_connected_of_eq_at_root (G : SignedGraph V)
    {f g : V → Bool} (hf : IsBalancedPartition G f)
    (hg : IsBalancedPartition G g) {r : V}
    (hconn : ∀ v : V, G.Reach r v) (hroot : f r = g r) :
    ∀ v : V, f v = g v :=
  fun v => eq_of_reach_of_eq_at_root G hf hg hroot (hconn v)

end SignedGraphBalance
