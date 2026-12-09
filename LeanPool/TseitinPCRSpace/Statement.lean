/-
Copyright (c) 2026 Yuki Obuchi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuki Obuchi
-/
module

-- Upstream code is MIT-licensed. The entry module includes the license text.
-- Modified for Lean Pool.

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Tseitin formulas: monomial-space lower bound for PCR (statement file)

Definitions and top-level statements only. Imports Mathlib only.

Layer 1 (semantic core). A finite connected simple graph `G`, an odd charge `χ`,
and a sequence of sets `S 0, …, S len` of `F₂`-assignments to the edges with
`S 0 = univ`, `S len = ∅`, each step either enlarging the set or containing
`S t ∩ H_u` for some vertex `u` (`H_u` = assignments with the parity of `u` right),
each `S t` a union of cells of a dictionary of at most `s` monomials
(conjunctions of signed edge literals). If `G` is an `h`-edge-expander and every
edge set `B` satisfies `|B| ≤ K · r(B)` with `r(B) = |B| − c(G − B) + 1`, then
`N / 2 < (4K/h + 2) · s + 1`.

Layer 2 (PCR). Polynomial calculus with resolution over an arbitrary field, twin
variables `xbar_e`, the usual CNF encoding of the Tseitin formula, Boolean and
complementarity axioms, download / linear combination / multiplication by a
variable / erasure. Space = number of distinct monomials in a configuration.
-/

@[expose] public section

namespace TseitinPCRSpace

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## Graph notions -/

/-- Edges of `G` as a type: unordered pairs `s(a, b)` with `G.Adj a b`. -/
abbrev Edge (G : SimpleGraph V) : Type _ := G.edgeSet

/-- Boolean assignments to the edge variables, valued in `F₂`. -/
abbrev Assignment (G : SimpleGraph V) : Type _ := Edge G → ZMod 2

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edges incident to `u`. -/
def incidentEdges (u : V) : Finset (Edge G) :=
  Finset.univ.filter fun e => u ∈ (e : Sym2 V)

/-- `H_u`: assignments satisfying the parity constraint of the vertex `u`. -/
def parityAt (χ : V → ZMod 2) (u : V) : Set (Assignment G) :=
  {x | ∑ e ∈ incidentEdges G u, x e = χ u}

/-- The total charge is odd. -/
def IsOddCharge (χ : V → ZMod 2) : Prop := ∑ v, χ v = 1

/-- The edge boundary `δ(U)`: edges with exactly one endpoint in `U`. -/
def edgeBoundary (U : Set V) : Set (Edge G) :=
  {e | ∃ a b, (e : Sym2 V) = s(a, b) ∧ a ∈ U ∧ b ∉ U}

/-- `G` has edge expansion at least `h`: `|δ(U)| ≥ h · min(|U|, N − |U|)` for all `U`. -/
def IsEdgeExpander (h : ℝ) : Prop :=
  ∀ U : Set V, h * ((min U.ncard Uᶜ.ncard : ℕ) : ℝ) ≤ ((edgeBoundary G U).ncard : ℝ)

/-- `c(G − B)`: the number of connected components after deleting the edges `B`. -/
noncomputable def numComponentsDel (B : Set (Edge G)) : ℕ :=
  Nat.card (G.deleteEdges (Subtype.val '' B)).ConnectedComponent

/-- The cographic rank `r(B) = |B| − c(G − B) + 1` (rank of `B` in the dual of the
cycle matroid; equals `dim` of the projection of the `F₂` cycle space onto `B`). -/
noncomputable def cycleRank (B : Set (Edge G)) : ℤ :=
  (B.ncard : ℤ) - (numComponentsDel G B : ℤ) + 1

/-! ## Layer 1: monomial cells and semantic refutations -/

/-- A monomial (term): a finite set of literals `(e, b)`, read as the conjunction of
`x e = b`. Contradictory literal sets are allowed (they hold nowhere). -/
abbrev Monomial : Type _ := Finset (Edge G × ZMod 2)

/-- The monomial `m` evaluates to `1` at `x`. -/
def MonoHolds (m : Monomial G) (x : Assignment G) : Prop :=
  ∀ l ∈ m, x l.1 = l.2

/-- `x` and `y` lie in the same cell of the dictionary `M`. -/
def SameCell (M : Finset (Monomial G)) (x y : Assignment G) : Prop :=
  ∀ m ∈ M, (MonoHolds G m x ↔ MonoHolds G m y)

/-- `S` is a union of cells of the dictionary `M`. -/
def IsCellUnion (M : Finset (Monomial G)) (S : Set (Assignment G)) : Prop :=
  ∀ x y, SameCell G M x y → x ∈ S → y ∈ S

/-- A semantic refutation of `Ts(G, χ)` whose sets are unions of cells of
dictionaries of at most `s` monomials. -/
structure SemanticRefutation (χ : V → ZMod 2) (s : ℕ) where
  /-- The index of the final configuration. -/
  len : ℕ
  /-- The Boolean assignments surviving at each step. -/
  S : ℕ → Set (Assignment G)
  /-- The monomials whose truth values partition each configuration into cells. -/
  dict : ℕ → Finset (Monomial G)
  start : S 0 = Set.univ
  finish : S len = ∅
  step : ∀ t < len, S t ⊆ S (t + 1) ∨ ∃ u, S t ∩ parityAt G χ u ⊆ S (t + 1)
  dict_card : ∀ t ≤ len, (dict t).card ≤ s
  cellUnion : ∀ t ≤ len, IsCellUnion G (dict t) (S t)

/-- Layer 1 main statement (the semantic core). -/
def SemanticMainStatement : Prop :=
  ∀ (χ : V → ZMod 2) (h : ℝ) (K s : ℕ),
    G.Connected → IsOddCharge χ → 0 < h → IsEdgeExpander G h →
    (∀ B : Set (Edge G), (B.ncard : ℤ) ≤ (K : ℤ) * cycleRank G B) →
    SemanticRefutation G χ s →
    (Fintype.card V : ℝ) / 2 < (4 * (K : ℝ) / h + 2) * (s : ℝ) + 1

/-! ## Layer 2: polynomial calculus with resolution (PCR) -/

section PCR

variable (F : Type*) [Field F] [DecidableEq F]

/-- PCR variables: `Sum.inl e` is `x_e`, `Sum.inr e` is its twin `xbar_e`. -/
abbrev PCRVar : Type _ := Edge G ⊕ Edge G

/-- Polynomials over `F` in the PCR variables. -/
abbrev Poly : Type _ := MvPolynomial (PCRVar G) F

/-- `x_e` if `b = 1`, `xbar_e` if `b = 0`: at a Boolean point it is `1` iff `x e = b`. -/
noncomputable def litPoly (e : Edge G) (b : ZMod 2) : Poly G F :=
  if b = 1 then MvPolynomial.X (Sum.inl e) else MvPolynomial.X (Sum.inr e)

/-- The clause of `u` forbidding the pattern `α` on the edges at `u`, as the polynomial
`∏_{e ∋ u} lit(e, α e)` (it vanishes exactly where the clause is satisfied). -/
noncomputable def clausePoly (u : V) (α : Assignment G) : Poly G F :=
  ∏ e ∈ incidentEdges G u, litPoly G F e (α e)

/-- The axioms: the usual CNF encoding of `Ts(G, χ)` (one clause per vertex `u` and per
pattern on the edges at `u` with the wrong parity), the Boolean axioms `y² − y` for every
variable, and the complementarity axioms `x_e + xbar_e − 1`. -/
def tseitinAxioms (χ : V → ZMod 2) : Set (Poly G F) :=
  {p | ∃ (u : V) (α : Assignment G),
      ∑ e ∈ incidentEdges G u, α e ≠ χ u ∧ p = clausePoly G F u α} ∪
  {p | ∃ i : PCRVar G, p = MvPolynomial.X i ^ 2 - MvPolynomial.X i} ∪
  {p | ∃ e : Edge G,
      p = MvPolynomial.X (Sum.inl e) + MvPolynomial.X (Sum.inr e) - 1}

/-- One PCR step between configurations: axiom download, linear combination of two
polynomials in memory, multiplication by a variable, erasure. -/
inductive PCRStep (Ax : Set (Poly G F)) : Finset (Poly G F) → Finset (Poly G F) → Prop
  | download (C : Finset (Poly G F)) (p : Poly G F) (hp : p ∈ Ax) :
      PCRStep Ax C (insert p C)
  | lincomb (C : Finset (Poly G F)) (p q : Poly G F) (hp : p ∈ C) (hq : q ∈ C) (a b : F) :
      PCRStep Ax C (insert (a • p + b • q) C)
  | mulVar (C : Finset (Poly G F)) (p : Poly G F) (hp : p ∈ C) (i : PCRVar G) :
      PCRStep Ax C (insert (MvPolynomial.X i * p) C)
  | erase (C : Finset (Poly G F)) (p : Poly G F) :
      PCRStep Ax C (C.erase p)

/-- Monomial space of a configuration: the number of distinct monomials occurring in it. -/
def monomialSpace (C : Finset (Poly G F)) : ℕ :=
  (C.biUnion fun p => p.support).card

/-- A PCR refutation from the axioms `Ax` in monomial space at most `s`. -/
structure PCRRefutation (Ax : Set (Poly G F)) (s : ℕ) where
  /-- The index of the final configuration. -/
  len : ℕ
  /-- The polynomials in memory at each step. -/
  C : ℕ → Finset (Poly G F)
  start : C 0 = ∅
  finish : (1 : Poly G F) ∈ C len
  step : ∀ t < len, PCRStep G F Ax (C t) (C (t + 1))
  space : ∀ t ≤ len, monomialSpace G F (C t) ≤ s

/-- Layer 2 main statement: the same bound for PCR refutations of `Ts(G, χ)` over `F`. -/
def PCRMainStatement : Prop :=
  ∀ (χ : V → ZMod 2) (h : ℝ) (K s : ℕ),
    G.Connected → IsOddCharge χ → 0 < h → IsEdgeExpander G h →
    (∀ B : Set (Edge G), (B.ncard : ℤ) ≤ (K : ℤ) * cycleRank G B) →
    PCRRefutation G F (tseitinAxioms G F χ) s →
    (Fintype.card V : ℝ) / 2 < (4 * (K : ℝ) / h + 2) * (s : ℝ) + 1

/-- Layer 3, main form (part 1 of Corollary D for simple graphs): connected, maximum degree at
most 3, 3-edge-connected, edge expansion `h`, odd charge; then `N/2 < (12/h + 2) s + 1`. -/
def PCRThreeEdgeConnectedStatement : Prop :=
  ∀ (χ : V → ZMod 2) (h : ℝ) (s : ℕ),
    G.Connected → G.maxDegree ≤ 3 → G.IsEdgeConnected 3 → IsOddCharge χ → 0 < h →
    IsEdgeExpander G h →
    PCRRefutation G F (tseitinAxioms G F χ) s →
    (Fintype.card V : ℝ) / 2 < (12 / h + 2) * (s : ℝ) + 1

/-- Layer 3, strong form: the same without the bound on the maximum degree. -/
def PCRThreeEdgeConnectedStrongStatement : Prop :=
  ∀ (χ : V → ZMod 2) (h : ℝ) (s : ℕ),
    G.Connected → G.IsEdgeConnected 3 → IsOddCharge χ → 0 < h → IsEdgeExpander G h →
    PCRRefutation G F (tseitinAxioms G F χ) s →
    (Fintype.card V : ℝ) / 2 < (12 / h + 2) * (s : ℝ) + 1

end PCR

/-! ## Terminal separation and bridgeless graphs

* `BalancedTerminalCut G W Y`: every component of `G − Y` has at most `⌈|W|/2⌉` terminals.
* `TerminalStatement`: for connected `G`, any charge, any `W` with `|W| ≥ 2`, every PCR
  refutation of `Ts(G, χ)` over `F` in monomial space `s` yields a balanced cut `Y` with
  cographic rank `r(Y) ≤ 4 s` (Theorem A, stated without the minimum `ρ_W`).
* `connectivityExpansion G`: Bonacina's `e(G)`, the least `|δ(U)|` over vertex sets `U` with
  `N ≤ 3|U| ≤ 2N` (`0` if there is none, which happens only for `N = 1`).
* `BridgelessStatement`: for connected bridgeless `G` (`G.IsEdgeConnected 2`) with `N ≥ 2`,
  any charge, every PCR refutation in monomial space `s` has `e(G) ≤ 8 s` (Proposition E).
* `CubicBridgelessStatement`: the 3-regular case, `e(G)/8 ≤ s`.
-/
/-- Every component of `G − Y` contains at most `⌈|W|/2⌉` terminals, stated without the
component type: a set of terminals reachable from one vertex has at most `(|W| + 1)/2`
elements. -/
def BalancedTerminalCut (W : Finset V) (Y : Finset (Edge G)) : Prop :=
  ∀ (v : V) (A : Finset V), A ⊆ W →
    (∀ w ∈ A, (G.deleteEdges (Subtype.val '' (Y : Set (Edge G)))).Reachable v w) →
    A.card ≤ (W.card + 1) / 2

/-- Bonacina's connectivity expansion `e(G)`: the least edge boundary `|δ(U)|` over vertex
sets with `|U|/N ∈ [1/3, 2/3]` (`sInf ∅ = 0`). -/
noncomputable def connectivityExpansion : ℕ :=
  sInf {k | ∃ U : Finset V, Fintype.card V ≤ 3 * U.card ∧ 3 * U.card ≤ 2 * Fintype.card V ∧
    (edgeBoundary G (U : Set V)).ncard = k}

/-- Terminal separation, layer 1 (semantic refutations). -/
def SemanticTerminalStatement : Prop :=
  ∀ (χ : V → ZMod 2) (W : Finset V) (s : ℕ),
    G.Connected → 2 ≤ W.card → SemanticRefutation G χ s →
    ∃ Y : Finset (Edge G), BalancedTerminalCut G W Y ∧
      cycleRank G (Y : Set (Edge G)) ≤ 4 * (s : ℤ)

section PCR

variable (F : Type*) [Field F] [DecidableEq F]

/-- Terminal separation, layer 2 (PCR refutations over `F`). -/
def TerminalStatement : Prop :=
  ∀ (χ : V → ZMod 2) (W : Finset V) (s : ℕ),
    G.Connected → 2 ≤ W.card → PCRRefutation G F (tseitinAxioms G F χ) s →
    ∃ Y : Finset (Edge G), BalancedTerminalCut G W Y ∧
      cycleRank G (Y : Set (Edge G)) ≤ 4 * (s : ℤ)

/-- Bridgeless graphs: `e(G) ≤ 8 s`. -/
def BridgelessStatement : Prop :=
  ∀ (χ : V → ZMod 2) (s : ℕ),
    G.Connected → G.IsEdgeConnected 2 → 2 ≤ Fintype.card V →
    PCRRefutation G F (tseitinAxioms G F χ) s →
    (connectivityExpansion G : ℝ) ≤ 8 * (s : ℝ)

/-- 3-regular bridgeless graphs: `e(G)/8 ≤ s`. -/
def CubicBridgelessStatement : Prop :=
  ∀ (χ : V → ZMod 2) (s : ℕ),
    G.Connected → G.IsRegularOfDegree 3 → G.IsEdgeConnected 2 →
    PCRRefutation G F (tseitinAxioms G F χ) s →
    (connectivityExpansion G : ℝ) / 8 ≤ (s : ℝ)

end PCR

end TseitinPCRSpace
