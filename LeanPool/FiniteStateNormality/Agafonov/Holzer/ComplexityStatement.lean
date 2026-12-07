/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.CollapseStatement
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.BranchingProgram
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.Trajectory
public import Mathlib.Logic.Relation
public import Mathlib.Data.Nat.Log

/-!
# Nonuniform complexity classes behind the Holzer comparison results

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116, Theorem 5(2),
Theorem 13, Lemma 14, Corollaries 15 and 16 (pp. 102–108).

Mathlib has no complexity classes of this kind, so the classes are defined
here at the level of the objects that characterise them.

* Nonuniform NC¹ is the class of binary languages decided by a family of
  Boolean formulas over the input bits (negation, binary conjunction and
  disjunction, constants) of depth `O(log n)`. Formulas of logarithmic depth
  and circuits of logarithmic depth with fan-in two define the same class.
* Nonuniform L and NL (that is `L/poly` and `NL/poly`) are the classes of
  binary languages decided by polynomial-size acyclic branching programs,
  deterministic respectively with existential splits. The equivalence with
  logarithmic-space machines with polynomial advice is a textbook fact that
  is not formalised here.
* `HolzerGapLanguage` is a fixed encoding of the graph accessibility problems
  `1GAP` and `GAP` (monotone graphs given by their adjacency matrix). The
  paper does not fix the encoding.

Uniform statements (Theorems 8, 24, 26 and Corollaries 9, 25, 27) need
Turing machines with logarithmic space and are not part of this module.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- Boolean formulas over `n` input variables, fan-in two. -/
inductive HolzerFormula (n : ℕ) where
  | const (b : Bool)
  | var (i : Fin n)
  | neg (f : HolzerFormula n)
  | conj (f g : HolzerFormula n)
  | disj (f g : HolzerFormula n)

/-- Depth of a formula. -/
def HolzerFormula.depth {n : ℕ} : HolzerFormula n → ℕ
  | .const _ => 0
  | .var _ => 0
  | .neg f => f.depth + 1
  | .conj f g => max f.depth g.depth + 1
  | .disj f g => max f.depth g.depth + 1

/-- Value of a formula on an assignment. -/
def HolzerFormula.eval {n : ℕ} (x : Fin n → Bool) : HolzerFormula n → Bool
  | .const b => b
  | .var i => x i
  | .neg f => !f.eval x
  | .conj f g => f.eval x && g.eval x
  | .disj f g => f.eval x || g.eval x

/-- Nonuniform NC¹: formula families of depth `O(log n)`, one formula for
each input length. -/
def HolzerNCOneClass : HolzerBinaryClass :=
  {L | ∃ (F : (n : ℕ) → HolzerFormula n) (C : ℕ),
      (∀ n, (F n).depth ≤ C * (Nat.log 2 (n + 1) + 1)) ∧
      ∀ w, w ∈ L ↔ (F w.length).eval (HolzerBPInput w) = true}

/-- Nodes of a general (nonlayered) branching program with `b` nodes. -/
inductive HolzerDagNode (n b : ℕ) where
  | query (index : Fin n) (zero one : Fin b)
  | split (left right : Fin b)
  | relay (target : Fin b)
  | accept
  | reject

/-- A general branching program: a start node and a node table. -/
structure HolzerDagProgram (n : ℕ) where
  /-- Number of vertices of the directed acyclic branching program. -/
  size : ℕ
  /-- First vertex visited during evaluation. -/
  start : Fin size
  /-- Input query or terminal result at each vertex. -/
  nodes : Fin size → HolzerDagNode n size

/-- Possible edges, whatever the input. -/
def HolzerDagEdge {n : ℕ} (B : HolzerDagProgram n) (u v : Fin B.size) :
    Prop :=
  match B.nodes u with
  | .query _ l r => v = l ∨ v = r
  | .split l r => v = l ∨ v = r
  | .relay a => v = a
  | .accept => False
  | .reject => False

/-- Edge followed on the assignment `x`. -/
def HolzerDagStep {n : ℕ} (B : HolzerDagProgram n) (x : Fin n → Bool)
    (u v : Fin B.size) : Prop :=
  match B.nodes u with
  | .query i l r => v = (if x i then r else l)
  | .split l r => v = l ∨ v = r
  | .relay a => v = a
  | .accept => False
  | .reject => False

/-- Acyclicity, witnessed by the node numbering. -/
def HolzerDagOrdered {n : ℕ} (B : HolzerDagProgram n) : Prop :=
  ∀ u v, HolzerDagEdge B u v → u < v

/-- No split nodes. -/
def HolzerDagDeterministic {n : ℕ} (B : HolzerDagProgram n) : Prop :=
  ∀ u, match B.nodes u with
    | .split _ _ => False
    | _ => True

/-- Acceptance: an accepting node is reachable from the start node. -/
def HolzerDagAccepts {n : ℕ} (B : HolzerDagProgram n)
    (x : Fin n → Bool) : Prop :=
  ∃ v, Relation.ReflTransGen (HolzerDagStep B x) B.start v ∧
    B.nodes v = .accept

/-- Nonuniform L (`det = true`) and nonuniform NL (`det = false`):
polynomial-size acyclic branching programs. -/
def HolzerPolySizeBPClass (det : Bool) : HolzerBinaryClass :=
  {L | ∃ (B : (n : ℕ) → HolzerDagProgram n) (C e : ℕ),
      (∀ n, (B n).size ≤ C * (n + 2) ^ e ∧ HolzerDagOrdered (B n) ∧
        (det = true → HolzerDagDeterministic (B n))) ∧
      ∀ w, w ∈ L ↔ HolzerDagAccepts (B w.length) (HolzerBPInput w)}

/-- Edge `i → j` of the monotone graph on `m` vertices encoded by the bit
word `w` as an adjacency matrix read row by row. -/
def HolzerGapEdge (w : List Bool) (m : ℕ) (i j : ℕ) : Prop :=
  i < j ∧ j < m ∧ w.getD (i * m + j) false = true

/-- The accessibility language `GAP` (`det = false`) and the language `1GAP`
of out-degree-at-most-one monotone graphs (`det = true`): the word has
length `m * m` and vertex `m - 1` is reachable from vertex `0`. -/
def HolzerGapLanguage (det : Bool) : Set (List Bool) :=
  {w | ∃ m, 0 < m ∧ w.length = m * m ∧
    (det = true → ∀ i j j', HolzerGapEdge w m i j → HolzerGapEdge w m i j' →
      j = j') ∧
    Relation.ReflTransGen (HolzerGapEdge w m) 0 (m - 1)}

/-- Holzer, Theorem 5(2) (circuit side, through [2]): over binary words
nonuniform NC¹ equals the nonuniform data-independent class, for every
positive head count and trajectory convention. -/
def HolzerTheoremFiveTwoStatement : Prop :=
  ∀ k : ℕ, 0 < k → ∀ (det : Bool) (mode : HolzerTrajectory),
    HolzerNuDiClass Bool k det false mode = HolzerNCOneClass

/-- Barrington's theorem in the form used by Theorem 5(2): constant-width
polynomial-depth layered branching programs, deterministic or
nondeterministic, are exactly nonuniform NC¹. -/
def HolzerBarringtonStatement : Prop :=
  ∀ det : Bool, HolzerConstantWidthBPClass det = HolzerNCOneClass

/-- Holzer, Theorem 13: `L/poly = ⋃ₖ NuDFA(k)` (`det = true`) and
`NL/poly = ⋃ₖ NuNFA(k)` (`det = false`). -/
def HolzerTheoremThirteenStatement : Prop :=
  ∀ (det : Bool) (L : Set (List Bool)),
    L ∈ HolzerPolySizeBPClass det ↔
      ∃ k : ℕ, 0 < k ∧ L ∈ HolzerNuClass Bool k det false

/-- Holzer, Lemma 14: `1GAP ∈ NuDFA(1)` and `GAP ∈ NuNFA(1)`. -/
def HolzerLemmaFourteenStatement : Prop :=
  ∀ det : Bool, HolzerGapLanguage det ∈ HolzerNuClass Bool 1 det false

/-- Completeness of the accessibility language under projections
(Lemma 7, at the level of polynomial-size branching programs): if it is
recognised in constant width, so is every language of the class. -/
def HolzerGapReductionStatement : Prop :=
  ∀ det : Bool, HolzerGapLanguage det ∈ HolzerConstantWidthBPClass det →
    HolzerPolySizeBPClass det ⊆ HolzerConstantWidthBPClass det

/-- Holzer, Corollary 15: nonuniform NC¹ equals `L/poly` (`det = true`)
respectively `NL/poly` (`det = false`) exactly when
`NuDFA(1) ⊆ NuDiDFA(1)` respectively `NuNFA(1) ⊆ NuDiDFA(1)`. -/
def HolzerCorollaryFifteenStatement : Prop :=
  ∀ (det : Bool) (mode : HolzerTrajectory),
    HolzerNCOneClass = HolzerPolySizeBPClass det ↔
      HolzerNuClass Bool 1 det false ⊆ HolzerNuDiClass Bool 1 det false mode

/-- Holzer, Corollary 16, with the paper's equivalent conditions
(i) `L/poly = NL/poly`, (ii) `NuNFA(1) ⊆ ⋃ₖ NuDFA(k)`,
(iii) `1NFA(2) ⊆ ⋃ₖ NuDFA(k)`. Conditions (i) and (ii) are equivalent, (i)
implies (iii), and (iii) implies (i) provided the encoded `GAP` language
lies in `1NFA(2)` (the membership half of Lemma 7(2)). -/
def HolzerCorollarySixteenStatement : Prop :=
  let uNu : Set (Set (List Bool)) :=
    {L | ∃ k : ℕ, 0 < k ∧ L ∈ HolzerNuClass Bool k true false}
  (HolzerPolySizeBPClass true = HolzerPolySizeBPClass false ↔
      HolzerNuClass Bool 1 false false ⊆ uNu) ∧
  (HolzerPolySizeBPClass true = HolzerPolySizeBPClass false →
      HolzerUniformClass Bool 2 false true ⊆ uNu) ∧
  (HolzerGapLanguage false ∈ HolzerUniformClass Bool 2 false true →
      HolzerUniformClass Bool 2 false true ⊆ uNu →
      HolzerPolySizeBPClass true = HolzerPolySizeBPClass false)

/-- Barrington's theorem, forward half: every language decided by a
logarithmic-depth formula family has a deterministic constant-width
layered branching program family of polynomial depth. -/
def HolzerBarringtonForwardStatement : Prop :=
  HolzerNCOneClass ⊆ HolzerConstantWidthBPClass true

/-- Barrington's theorem, backward half: nondeterministic constant-width
polynomial-depth layered programs give logarithmic-depth formulas. -/
def HolzerBarringtonBackwardStatement : Prop :=
  HolzerConstantWidthBPClass false ⊆ HolzerNCOneClass

/-- A layered program family of polynomial width and depth is a
polynomial-size acyclic program family. -/
def HolzerLayeredToDagStatement : Prop :=
  ∀ (k : ℕ) (det : Bool), HolzerBPClass k det ⊆ HolzerPolySizeBPClass det

/-- A polynomial-size acyclic program family is a layered program family
of polynomial width and depth. -/
def HolzerDagToLayeredStatement : Prop :=
  ∀ (det : Bool) (L : Set (List Bool)), L ∈ HolzerPolySizeBPClass det →
    ∃ k : ℕ, 0 < k ∧ L ∈ HolzerBPClass k det

/-- The encoded accessibility languages have layered programs of width
`O(n)` (the branching-program form of Lemma 14). -/
def HolzerGapProgramStatement : Prop :=
  ∀ det : Bool, HolzerGapLanguage det ∈ HolzerBPClass 1 det

/-- Completeness of the accessibility language under projections, with
polynomial width: if the nondeterministic accessibility language has
layered programs of polynomial width of some determinism class, so does
every language of nonuniform NL. -/
def HolzerGapPolyReductionStatement : Prop :=
  ∀ (k : ℕ) (det : Bool), HolzerGapLanguage false ∈ HolzerBPClass k det →
    ∀ L ∈ HolzerPolySizeBPClass false,
      ∃ k' : ℕ, 0 < k' ∧ L ∈ HolzerBPClass k' det

/-- An ordinary uniform language class is contained in the nonuniform
class with the same flags. -/
def HolzerUniformToNonuniformStatement : Prop :=
  ∀ (k : ℕ) (det oneWay : Bool),
    HolzerUniformClass Bool k det oneWay ⊆ HolzerNuClass Bool k det oneWay

end Agafonov.Holzer
