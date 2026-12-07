/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

/-
Definitions of this file are adapted from the repository
https://github.com/EdouardBonnet/classical-complexity (Apache License 2.0,
credited to Édouard Bonnet and GPT-6 Astra in its manifest), from the modules
`SpaceMachines`, `SpaceBounds`, `LogarithmicSpace` and
`NondeterministicLogarithmicSpace`.  Names are changed to this project's
conventions; the mathematics is unchanged.  Licensed under the Apache
License, Version 2.0; a copy of the license is at
http://www.apache.org/licenses/LICENSE-2.0.
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sum

/-!
# Logarithmic-space Turing machines: the classes L and NL

Used for Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116, Theorem 6
(Hartmanis) and Corollaries 9, 25 and 27.

A machine has finitely many control states, a finite work alphabet with a
blank symbol, a read-only binary input tape between distinct endmarkers
and one initially blank, semi-infinite work tape.  Both heads start at
position zero (the left endmarker, respectively the leftmost work cell).
One transition reads the two scanned symbols, writes one work symbol,
changes state, and moves each head by at most one cell; an outward move
at the left boundary leaves the head in place, and the input head is
clipped at the right endmarker.

The finite transition table gives a finite set of possible actions for
each state and pair of scanned symbols.  A deterministic machine has at
most one action in each set.  A configuration without successor is
terminal, and its control state supplies an accept/reject bit.
Acceptance means that some branch reaches an accepting terminal
configuration.  A decider has a finite bound on the lengths of all
branches for each input and accepts exactly the strings in its language.

Only the work tape is charged as space: bounding the work head below `s`
at every reachable configuration bounds every visited cell by the prefix
`0, …, s - 1`.  The classes are `L` (deterministic deciders) and `NL`
(nondeterministic deciders) with a bound `c * ⌊log₂ (n + 2)⌋` for a
positive constant `c`, which is positive also at input length zero.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

/-- The input alphabet, with two distinct endmarkers. -/
inductive InputSymbol
  | leftEnd
  | bit (value : Bool)
  | rightEnd
  deriving DecidableEq, Fintype

/-- An elementary head movement, including staying in place. -/
inductive Move
  | left
  | stay
  | right
  deriving DecidableEq

instance : Fintype Move where
  elems := {.left, .stay, .right}
  complete := by intro x; cases x <;> simp

/-- Move a head on a semi-infinite tape, keeping it at zero on a leftward exit. -/
def Move.apply : Move → ℕ → ℕ
  | .left, i => i - 1
  | .stay, i => i
  | .right, i => i + 1

/-- Read the immutable input at a head position, including its endmarkers. -/
def readInput (w : List Bool) : ℕ → InputSymbol
  | 0 => .leftEnd
  | i + 1 => match w[i]? with
    | some b => .bit b
    | none => .rightEnd

/-- One local transition: change state, write a work symbol, and move the heads. -/
structure Action (Γ Q : Type) where
  /-- New control state after taking the work-tape action. -/
  state : Q
  /-- Symbol written at the current work-head position. -/
  write : Γ
  /-- Motion of the read-only input head. -/
  inputMove : Move
  /-- Motion of the work-tape head. -/
  workMove : Move

/-- The complete finite description of a possibly nondeterministic machine. -/
structure Machine where
  /-- Alphabet of the work tape. -/
  Γ : Type
  /-- Type of control states. -/
  Q : Type
  [alphabet : Fintype Γ]
  [control : Fintype Q]
  /-- Initial fill symbol of the work tape. -/
  blank : Γ
  /-- Control state before the computation begins. -/
  start : Q
  /-- Available actions for a state and the two symbols currently read. -/
  transition : Q → InputSymbol → Γ → Finset (Action Γ Q)
  /-- Predicate identifying the accepting control states. -/
  accept : Q → Bool

attribute [instance] Machine.alphabet Machine.control

/-- The two head positions, control state and work-tape contents. -/
structure Configuration (Γ Q : Type) where
  /-- Current control state of the machine. -/
  state : Q
  /-- Position of the read-only input head. -/
  inputHead : ℕ
  /-- Position of the work-tape head. -/
  workHead : ℕ
  /-- Current work-tape contents indexed by position. -/
  tape : ℕ → Γ

/-- Configurations of a fixed machine. -/
abbrev Machine.Config (M : Machine) := Configuration M.Γ M.Q

/-- The work tape is blank; the input is supplied separately to the step relation. -/
def Machine.initial (M : Machine) : M.Config :=
  ⟨M.start, 0, 0, fun _ => M.blank⟩

/-- Execute one action.  The input head is clipped to the two endmarkers. -/
def Machine.execute (M : Machine) (w : List Bool) (c : M.Config)
    (a : Action M.Γ M.Q) : M.Config :=
  ⟨a.state, min (a.inputMove.apply c.inputHead) (w.length + 1),
    a.workMove.apply c.workHead, Function.update c.tape c.workHead a.write⟩

/-- One legal transition consults only the state and the two scanned symbols. -/
def Machine.Step (M : Machine) (w : List Bool) (c d : M.Config) : Prop :=
  ∃ a ∈ M.transition c.state (readInput w c.inputHead) (c.tape c.workHead),
    d = M.execute w c a

/-- A computation prefix consisting of exactly the indicated number of transitions. -/
inductive Machine.Run (M : Machine) (w : List Bool) : ℕ → M.Config → Prop
  | zero : M.Run w 0 M.initial
  | succ {n : ℕ} {c d : M.Config} :
      M.Run w n c → M.Step w c d → M.Run w (n + 1) d

/-- No choice of action is available at a terminal configuration. -/
def Machine.Terminal (M : Machine) (w : List Bool) (c : M.Config) : Prop :=
  ∀ d : M.Config, ¬ M.Step w c d

/-- All computation branches on this input have bounded finite length. -/
def Machine.HaltsOn (M : Machine) (w : List Bool) : Prop :=
  ∃ t : ℕ, ∀ (n : ℕ) (c : M.Config), M.Run w n c → n ≤ t

/-- Existential acceptance at a terminal configuration. -/
def Machine.Accepts (M : Machine) (w : List Bool) : Prop :=
  ∃ (n : ℕ) (c : M.Config), M.Run w n c ∧ M.Terminal w c ∧ M.accept c.state = true

/-- A decider halts on every branch and accepts exactly its language. -/
def Machine.Decides (M : Machine) (A : Set (List Bool)) : Prop :=
  ∀ w : List Bool, M.HaltsOn w ∧ (M.Accepts w ↔ w ∈ A)

/-- The transition table has at most one action for each local observation. -/
def Machine.Deterministic (M : Machine) : Prop :=
  ∀ (q : M.Q) (i : InputSymbol) (b : M.Γ),
    ∀ a ∈ M.transition q i b, ∀ a' ∈ M.transition q i b, a = a'

/-- Every branch stays within the first `s` work cells, blank or not. -/
def Machine.UsesSpace (M : Machine) (w : List Bool) (s : ℕ) : Prop :=
  ∀ (n : ℕ) (c : M.Config), M.Run w n c → c.workHead < s

/-- Deterministic deciders using at most `s n` work cells on inputs of length `n`. -/
def DSpace (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {A | ∃ M : Machine, M.Deterministic ∧ M.Decides A ∧
    ∀ w : List Bool, M.UsesSpace w (s w.length)}

/-- Nondeterministic deciders using at most `s n` work cells on every branch. -/
def NSpace (s : ℕ → ℕ) : Set (Set (List Bool)) :=
  {A | ∃ M : Machine, M.Decides A ∧ ∀ w : List Bool, M.UsesSpace w (s w.length)}

/-- An integer logarithm that is positive even at input length zero. -/
def logBound (n : ℕ) : ℕ := Nat.log 2 (n + 2)

/-- Deterministic logarithmic work space: the class L. -/
def LogspaceL : Set (Set (List Bool)) :=
  {A | ∃ c : ℕ, 0 < c ∧ A ∈ DSpace (fun n => c * logBound n)}

/-- Nondeterministic logarithmic work space: the class NL. -/
def LogspaceNL : Set (Set (List Bool)) :=
  {A | ∃ c : ℕ, 0 < c ∧ A ∈ NSpace (fun n => c * logBound n)}

end Agafonov.Holzer.Logspace
