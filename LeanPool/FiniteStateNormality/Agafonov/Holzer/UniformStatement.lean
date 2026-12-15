/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.ComplexityStatement
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.LogSpaceDefinitions

/-!
# Uniform complexity statements of Holzer's comparison

Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116: Theorem 6
(Hartmanis), Lemma 7, Theorem 8, Corollary 9, Theorem 24, Corollary 25,
Theorem 26 and Corollary 27.

`L` and `NL` are the logarithmic-space classes of the module
`LogSpaceDefinitions`; `A/poly` prefixes polynomially long advice that
depends only on the input length.  Theorem 6 is proved in this
development (its two halves are stated separately).  The results that are
only cited in the paper are named statements and enter the corollaries as
hypotheses:

* Lemma 7, in the form fixed by the cold audit: there are languages
  `G` in `1DFA(2)` (respectively `1NFA(2)`) to which every language of
  `L` (respectively `NL`) reduces by a reduction of the class `Red`.  The
  paper fixes no graph encoding, so the languages are existentially
  quantified; `Red` stands for the deterministic log-time reductions of
  polynomially bounded output length and is a parameter.
* Closure of a class under `Red`-reductions (standard for L-uniform `NC¹`,
  nonuniform `NC¹` and for the classes with advice).
* Theorem 8 (L-uniform `NC¹` equals the union of the data-independent
  deterministic classes) for a chosen trajectory convention; the L-uniform
  class is a parameter.
* Theorem 24 (two heads suffice with advice) and Theorem 26 (Petersen: five
  data-independent heads with advice give nonuniform `NC¹`).

Every hypothesis is a true statement about the intended classes under the
cited literature; none is an axiom of the development.
-/

@[expose] public section



namespace Agafonov.Holzer

open Logspace

/-- Advice classes (§2): `A/poly` consists of the languages `L` for which
some `S ∈ A` and polynomially long advice words `α n` satisfy
`w ∈ L ↔ α |w| ++ w ∈ S`. -/
def HolzerAdvicePoly (C : Set (Set (List Bool))) : Set (Set (List Bool)) :=
  {A | ∃ S ∈ C, ∃ (α : ℕ → List Bool) (D d : ℕ), 0 < D ∧
    (∀ n, (α n).length ≤ D * (n + 1) ^ d) ∧
    ∀ w : List Bool, w ∈ A ↔ α w.length ++ w ∈ S}

/-- Theorem 6, first half: multi-head automata are decided in logarithmic
space (`⋃ₖ DFA(k) ⊆ L` and `⋃ₖ NFA(k) ⊆ NL`). -/
def HolzerHeadsToLogspaceStatement : Prop :=
  (∀ k : ℕ, 0 < k → HolzerUniformClass Bool k true false ⊆ LogspaceL) ∧
  (∀ k : ℕ, 0 < k → HolzerUniformClass Bool k false false ⊆ LogspaceNL)

/-- Theorem 6, second half: logarithmic space is simulated by finitely
many heads (`L ⊆ ⋃ₖ DFA(k)` and `NL ⊆ ⋃ₖ NFA(k)`). -/
def HolzerLogspaceToHeadsStatement : Prop :=
  (∀ A ∈ LogspaceL, ∃ k : ℕ, 0 < k ∧ A ∈ HolzerUniformClass Bool k true false) ∧
  (∀ A ∈ LogspaceNL, ∃ k : ℕ, 0 < k ∧ A ∈ HolzerUniformClass Bool k false false)

/-- Holzer, Theorem 6 (Hartmanis). -/
def HolzerTheoremSixStatement : Prop :=
  HolzerHeadsToLogspaceStatement ∧ HolzerLogspaceToHeadsStatement

/-- Holzer, Lemma 7 (cited): complete languages inside `1DFA(2)` and
`1NFA(2)` for `L` and `NL` under the reductions `Red`. -/
def HolzerLemmaSevenStatement (Red : Set (List Bool → List Bool)) : Prop :=
  (∃ G : Set (List Bool), G ∈ HolzerUniformClass Bool 2 true true ∧
    ∀ A ∈ LogspaceL, ∃ f ∈ Red, ∀ w, w ∈ A ↔ f w ∈ G) ∧
  (∃ G : Set (List Bool), G ∈ HolzerUniformClass Bool 2 false true ∧
    ∀ A ∈ LogspaceNL, ∃ f ∈ Red, ∀ w, w ∈ A ↔ f w ∈ G)

/-- Holzer, Theorem 8 (cited): the L-uniform class `NC¹` is the union of
the data-independent deterministic classes, for the full or the
synchronized trajectory convention `mode` (the printed argument needs a
common schedule, so the defined-time convention is excluded). -/
def HolzerTheoremEightStatement (uNC : Set (Set (List Bool)))
    (mode : HolzerTrajectory) : Prop :=
  (mode = .full ∨ mode = .synchronized) ∧ uNC = HolzerDiUnion mode

/-- Holzer, Theorem 24 (cited): with polynomial advice two heads suffice
for logarithmic space, in both the deterministic and the nondeterministic
case. -/
def HolzerTheoremTwentyFourStatement : Prop :=
  HolzerAdvicePoly (HolzerUniformClass Bool 2 true false) =
      HolzerAdvicePoly LogspaceL ∧
    HolzerAdvicePoly (HolzerUniformClass Bool 2 false false) =
      HolzerAdvicePoly LogspaceNL

/-- Holzer, Theorem 26 (cited, Petersen): nonuniform `NC¹` is the union of
the data-independent deterministic classes with advice, and five heads
suffice. -/
def HolzerTheoremTwentySixStatement (mode : HolzerTrajectory) : Prop :=
  (mode = .full ∨ mode = .synchronized) ∧ HolzerNCOneClass =
      {A | ∃ k : ℕ, 0 < k ∧
        A ∈ HolzerAdvicePoly (HolzerUniformDiClass Bool k true false mode)} ∧
    HolzerNCOneClass =
      HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode)

/-- Holzer, Corollary 9: the L-uniform `NC¹` equals `L` exactly when
`1DFA(2)` is inside the data-independent classes, and equals `NL` exactly
when `1NFA(2)` is. Conditional on the cited results. -/
def HolzerCorollaryNineStatement (uNC : Set (Set (List Bool)))
    (Red : Set (List Bool → List Bool)) (mode : HolzerTrajectory) : Prop :=
  HolzerHeadsToLogspaceStatement → HolzerTheoremEightStatement uNC mode →
  HolzerLemmaSevenStatement Red → HolzerReductionClosed uNC Red →
    ((uNC = LogspaceL ↔ HolzerUniformClass Bool 2 true true ⊆ HolzerDiUnion mode) ∧
     (uNC = LogspaceNL ↔ HolzerUniformClass Bool 2 false true ⊆ HolzerDiUnion mode))

/-- Holzer, Corollary 25: `L/poly = NL/poly` exactly when `1NFA(2)` lies in
`DFA(2)/poly`. Conditional on the cited results. -/
def HolzerCorollaryTwentyFiveStatement
    (Red : Set (List Bool → List Bool)) : Prop :=
  HolzerHeadsToLogspaceStatement → HolzerTheoremTwentyFourStatement →
  HolzerLemmaSevenStatement Red →
  HolzerReductionClosed (HolzerAdvicePoly LogspaceL) Red →
    (HolzerAdvicePoly LogspaceL = HolzerAdvicePoly LogspaceNL ↔
      HolzerUniformClass Bool 2 false true ⊆
        HolzerAdvicePoly (HolzerUniformClass Bool 2 true false))

/-- Holzer, Corollary 27: nonuniform `NC¹` equals `L/poly` exactly when
`1DFA(2)` lies in `DiDFA(5)/poly`, and equals `NL/poly` exactly when
`1NFA(2)` does. Conditional on the cited results. -/
def HolzerCorollaryTwentySevenStatement
    (Red : Set (List Bool → List Bool)) (mode : HolzerTrajectory) : Prop :=
  HolzerHeadsToLogspaceStatement → HolzerTheoremTwentySixStatement mode →
  HolzerLemmaSevenStatement Red →
  HolzerReductionClosed HolzerNCOneClass Red →
    ((HolzerNCOneClass = HolzerAdvicePoly LogspaceL ↔
        HolzerUniformClass Bool 2 true true ⊆
          HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode)) ∧
     (HolzerNCOneClass = HolzerAdvicePoly LogspaceNL ↔
        HolzerUniformClass Bool 2 false true ⊆
          HolzerAdvicePoly (HolzerUniformDiClass Bool 5 true false mode)))

end Agafonov.Holzer
