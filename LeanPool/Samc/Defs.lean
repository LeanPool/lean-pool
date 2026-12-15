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

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
Definitions for Section 2 of `samc_connected.tex`.

Graphs on the same vertex type encode spanning subgraphs. Edges are unordered
pairs (`Sym2 V`); all edge counts count each undirected edge once. Classical
decidability is supplied internally, never required of the host graph.
-/

@[expose] public section

noncomputable section

namespace Samc

open SimpleGraph

universe u
variable {V : Type u} [Fintype V]

attribute [local instance] Classical.propDecidable

/-- Definition 2.1: "We call F ⊆ G a 2-factor if it is a spanning subgraph
of G so that each vertex has degree 2." -/
def IsTwoFactor (G F : SimpleGraph V) : Prop :=
  F ≤ G ∧ ∀ v, F.degree v = 2

/-- An endpoint of a state is a vertex of degree one. -/
def Endpoint (Γ : SimpleGraph V) (v : V) : Prop := Γ.degree v = 1

/-- The introduction's degree characterization of a state with k chains.
There are no isolated vertices, including no single-vertex chains. -/
def IsState (G : SimpleGraph V) (k : ℕ) (Γ : SimpleGraph V) : Prop :=
  Γ ≤ G ∧
  (∀ v, Γ.degree v = 1 ∨ Γ.degree v = 2) ∧
  (Finset.univ.filter (Endpoint Γ)).card = 2 * k

/-- The paper's state space O_k(G), as a set of spanning graphs. -/
def stateSpace (G : SimpleGraph V) (k : ℕ) : Set (SimpleGraph V) :=
  {Γ | IsState G k Γ}

/-- The corresponding type of states, when a bundled state is convenient. -/
abbrev State (G : SimpleGraph V) (k : ℕ) := {Γ // IsState G k Γ}

/-- An occupied undirected edge. -/
def Occupied (Γ : SimpleGraph V) (e : Sym2 V) : Prop := e ∈ Γ.edgeSet

/-- An unoccupied edge must still be an edge of the host graph. -/
def Unoccupied (G Γ : SimpleGraph V) (e : Sym2 V) : Prop :=
  e ∈ G.edgeSet ∧ ¬ Occupied Γ e

/-- A single SAMC move +xy-yz. The acting endpoint is x, the pivot is y,
and the endpoint created by deletion is z. Both graphs must be states. -/
def SwapAt (G : SimpleGraph V) (k : ℕ) (Γ Γ' : SimpleGraph V)
    (x y z : V) : Prop :=
  IsState G k Γ ∧ IsState G k Γ' ∧ Endpoint Γ x ∧
  G.Adj x y ∧ ¬ Γ.Adj x y ∧ Γ.Adj y z ∧
  Γ'.edgeSet = (Γ.edgeSet \ {s(y, z)}) ∪ {s(x, y)}

/-- The swap relation; witnesses specify which endpoint acts. -/
def Swap (G : SimpleGraph V) (k : ℕ) (Γ Γ' : SimpleGraph V) : Prop :=
  ∃ x y z, SwapAt G k Γ Γ' x y z

/-- "By swaps" means reflexive-transitive closure through states, without
any restriction on intermediate overlap values. -/
def BySwaps (G : SimpleGraph V) (k : ℕ) :
    SimpleGraph V → SimpleGraph V → Prop :=
  Relation.ReflTransGen (Swap G k)

/-- Definition 2.2: "The edge overlap function q is q(Γ) := |Γ ∩ T|." -/
def q (T Γ : SimpleGraph V) : ℕ :=
  (Γ.edgeFinset ∩ T.edgeFinset).card

/-- A sequence is improving precisely when its final overlap is larger. -/
def Improving (G T : SimpleGraph V) (k : ℕ) (Γ Γ' : SimpleGraph V) : Prop :=
  BySwaps G k Γ Γ' ∧ q T Γ < q T Γ'

/-- The single-swap version of improving. -/
def ImprovingSwap (G T : SimpleGraph V) (k : ℕ) (Γ Γ' : SimpleGraph V) : Prop :=
  Swap G k Γ Γ' ∧ q T Γ < q T Γ'

/-- Definition 2.3: "Let Γ be a state in G. We define
N(Γ) := {Γ' ∈ O_k(G): q(Γ') ≤ q(Γ), and Γ → Γ' by swaps}.
This is known as the neighborhood of Γ."
Only the final state's q is bounded. -/
def neighborhood (G T : SimpleGraph V) (k : ℕ) (Γ : SimpleGraph V) :
    Set (SimpleGraph V) :=
  {Γ' | IsState G k Γ' ∧ q T Γ' ≤ q T Γ ∧ BySwaps G k Γ Γ'}

/-- Maximal under inclusion among the neighborhoods of states in O_k(G).
This does not mean merely a local maximum of q. -/
def IsMaximalNeighborhood (G T : SimpleGraph V) (k : ℕ)
    (N : Set (SimpleGraph V)) : Prop :=
  (∃ Γ, IsState G k Γ ∧ N = neighborhood G T k Γ) ∧
  ∀ Δ, IsState G k Δ → N ⊆ neighborhood G T k Δ →
    neighborhood G T k Δ ⊆ N

/-- The cycles of a finite 2-factor are its connected components. -/
def LongCycles (T : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ C : T.ConnectedComponent, 2 * k < Nat.card C.supp

/-- The standing setup of Section 2, including k ≥ 1 from the introduction.
Finiteness is supplied by the ambient `Fintype V`; simplicity by `SimpleGraph`. -/
structure StandingHypotheses (G T : SimpleGraph V) (k : ℕ) : Prop where
  positive : 1 ≤ k
  connected : G.Connected
  bipartite : G.IsBipartite
  factor : IsTwoFactor G T
  long_cycles : LongCycles T k

/-- Remove a finite set of unordered edges, retaining every vertex. -/
def removeEdges (F : SimpleGraph V) (D : Finset (Sym2 V)) : SimpleGraph V :=
  F.deleteEdges (D : Set (Sym2 V))

/-- "A state F \ D with k edges removed" includes that it really is a state.
For a 2-factor this excludes adjacent removed edges; that exclusion is not
silently inferred from the cardinality of D alone. -/
def IsGapSet (G F : SimpleGraph V) (k : ℕ) (D : Finset (Sym2 V)) : Prop :=
  (D : Set (Sym2 V)) ⊆ F.edgeSet ∧ D.card = k ∧
  IsState G k (removeEdges F D)

/-- Red edges are Γ-edges outside T. -/
def Red (T Γ : SimpleGraph V) (e : Sym2 V) : Prop :=
  Occupied Γ e ∧ ¬ Occupied T e

/-- Blue edges are T-edges outside Γ. -/
def Blue (T Γ : SimpleGraph V) (e : Sym2 V) : Prop :=
  Occupied T e ∧ ¬ Occupied Γ e

/-- Black edges belong to both Γ and T. -/
def Black (T Γ : SimpleGraph V) (e : Sym2 V) : Prop :=
  Occupied Γ e ∧ Occupied T e

/-- An edge of G crossing from an endpoint to a non-endpoint. -/
def Crossing (G Γ : SimpleGraph V) (e : Sym2 V) : Prop :=
  ∃ x y, e = s(x, y) ∧ G.Adj x y ∧ Endpoint Γ x ∧ ¬ Endpoint Γ y

/-- "A gap is an unoccupied location on a graph"; it covers/replaces e
exactly when e is an unoccupied host edge. -/
abbrev Gap (G Γ : SimpleGraph V) (e : Sym2 V) : Prop := Unoccupied G Γ e

/-- A slide along the consecutive edges ab, bc, cd: +ab-bc,
with bc and cd occupied. The swap condition supplies the acting endpoint a.
The four distinct vertices encode the illustrated three-edge path. -/
def SlideAt (G : SimpleGraph V) (k : ℕ) (Γ Γ' : SimpleGraph V)
    (a b c d : V) : Prop :=
  [a, b, c, d].Nodup ∧ SwapAt G k Γ Γ' a b c ∧ Γ.Adj c d

/-- A slide, with the three-edge path existentially quantified. -/
def Slide (G : SimpleGraph V) (k : ℕ) (Γ Γ' : SimpleGraph V) : Prop :=
  ∃ a b c d, SlideAt G k Γ Γ' a b c d

/-- A swap that changes only edges from the specified set. -/
def SwapWithin (G : SimpleGraph V) (k : ℕ) (E : Set (Sym2 V))
    (Γ Γ' : SimpleGraph V) : Prop :=
  ∃ x y z, SwapAt G k Γ Γ' x y z ∧ s(x, y) ∈ E ∧ s(y, z) ∈ E

/-- All swaps in the sequence touch only edges of E. -/
def BySwapsWithin (G : SimpleGraph V) (k : ℕ) (E : Set (Sym2 V)) :
    SimpleGraph V → SimpleGraph V → Prop :=
  Relation.ReflTransGen (SwapWithin G k E)

/-- Every occupied edge incident to an interior vertex belongs to the path.
For a simple path its interior vertices are precisely those other than its ends. -/
def InteriorEdgesContained (Γ : SimpleGraph V) {G : SimpleGraph V} {a b : V}
    (P : G.Walk a b) : Prop :=
  ∀ v ∈ P.support, v ≠ a → v ≠ b →
    ∀ w, Γ.Adj v w → s(v, w) ∈ P.edgeSet

/-- Edges of a specified cycle/component of F. -/
def CycleEdge (F : SimpleGraph V) (C : F.ConnectedComponent) (e : Sym2 V) : Prop :=
  e ∈ F.edgeSet ∧ ∀ v ∈ e, v ∈ C.supp

/-- A slide all three of whose displayed edges belong to the given F-cycle. -/
def SlideOnCycle (G F : SimpleGraph V) (k : ℕ) (C : F.ConnectedComponent)
    (Γ Γ' : SimpleGraph V) : Prop :=
  ∃ a b c d, SlideAt G k Γ Γ' a b c d ∧
    CycleEdge F C s(a, b) ∧ CycleEdge F C s(b, c) ∧ CycleEdge F C s(c, d)

/-- No slide is available on the cycle. This also holds on a fully occupied cycle. -/
def NoSlides (G F : SimpleGraph V) (k : ℕ) (Γ : SimpleGraph V)
    (C : F.ConnectedComponent) : Prop :=
  ¬ ∃ Γ', SlideOnCycle G F k C Γ Γ'

/-- The stuck-cycle condition in Cantarella and Nelson, Lemma 2.7. Every vertex of the
cycle is an endpoint. A fully occupied cycle is unstuck. The equivalence with
`NoSlides` assumes the cycle carries a gap. -/
def Stuck (_G F : SimpleGraph V) (_k : ℕ) (Γ : SimpleGraph V)
    (C : F.ConnectedComponent) : Prop :=
  ∀ v ∈ C.supp, Endpoint Γ v

/-- A cycle is unstuck when some vertex is not an endpoint. -/
def Unstuck (G F : SimpleGraph V) (k : ℕ) (Γ : SimpleGraph V)
    (C : F.ConnectedComponent) : Prop := ¬ Stuck G F k Γ C

/-- The auxiliary graph H: vertices are F-cycles; distinct cycles are
adjacent if some G-edge joins them. Used when F is a 2-factor. -/
def cycleGraph (G F : SimpleGraph V) : SimpleGraph F.ConnectedComponent where
  Adj C C' := C ≠ C' ∧ ∃ x ∈ C.supp, ∃ y ∈ C'.supp, G.Adj x y
  symm := ⟨by
    intro C C' h
    obtain ⟨hne, x, hx, y, hy, hxy⟩ := h
    exact ⟨Ne.symm hne, y, hy, x, hx, hxy.symm⟩⟩
  loopless := ⟨by
    intro C h
    exact h.1 rfl⟩

/-- A transfer edge joins different cycles of F. -/
def TransferEdge (G F : SimpleGraph V) (b d : V) : Prop :=
  G.Adj b d ∧ F.connectedComponentMk b ≠ F.connectedComponentMk d

/-- The transfer pictured in the paper: move gap ab to occupied cd,
using bd by the two swaps +bd-dc and +ab-bd. The intermediate graph is
a state, but may use an edge outside F. The initial/final graphs lie in F. -/
def TransferAt (G F : SimpleGraph V) (k : ℕ) (Γ Γ' : SimpleGraph V)
    (a b c d : V) : Prop :=
  Γ ≤ F ∧ Γ' ≤ F ∧ F.Adj a b ∧ F.Adj c d ∧ TransferEdge G F b d ∧
  Gap G Γ s(a, b) ∧ Occupied Γ s(c, d) ∧
  ∃ Ξ, SwapAt G k Γ Ξ b d c ∧ SwapAt G k Ξ Γ' a b d

/-- A complete two-swap transfer between F-cycles. -/
def Transfer (G F : SimpleGraph V) (k : ℕ) (Γ Γ' : SimpleGraph V) : Prop :=
  ∃ a b c d, TransferAt G F k Γ Γ' a b c d

end Samc
