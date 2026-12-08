/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Basic

/-!
# Holzer's marked finite-word machines

M. Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116, §2, pp. 99–100.

A uniform machine iterates one fixed instruction. A nonuniform machine
executes a polynomial-length list of instructions exactly once in order.
Both use the same nonsensing local transition relation. Positions are
bounded by their types. Illegal outward moves are discarded, not saturated.
The public language contracts restrict alphabets to finite nonempty types
and head counts to positive integers.

The run predicate denotes legal prefixes starting at the initial
configuration, not arbitrary paths. A finite maximal prefix is blocked;
an infinite run has a legal step at every time.
-/

@[expose] public section



namespace Agafonov.Holzer

/-- Two distinct markers outside the ordinary alphabet (§2). -/
inductive HolzerTapeSym (α : Type) where
  | left
  | letter (a : α)
  | right
  deriving DecidableEq

/-- A signed unit movement (§2). -/
inductive HolzerDir where
  | left
  | stay
  | right
  deriving DecidableEq

/-- Signed displacement, without truncation at zero (§2). -/
def HolzerOffset : HolzerDir → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- The only observation is the tuple of symbols under the heads (§2). -/
abbrev HolzerView (α : Type) (k : ℕ) := Fin k → HolzerTapeSym α

/-- Next state and the simultaneous move of each head (§2). -/
abbrev HolzerAction (k q : ℕ) := Fin q × (Fin k → HolzerDir)

/-- Finite nondeterministic local table (§2). -/
abbrev HolzerInstruction (α : Type) (k q : ℕ) :=
  Fin q → HolzerView α k → Finset (HolzerAction k q)

/-- Outward movement from either marker is forbidden (§2). -/
def HolzerLegal {α : Type} {k : ℕ} (v : HolzerView α k)
    (m : Fin k → HolzerDir) : Prop :=
  ∀ i, (v i = .left → m i ≠ .left) ∧
    (v i = .right → m i ≠ .right)

/-- The effective table retains exactly the legal actions (§2). -/
def HolzerEnabled {α : Type} {k q : ℕ} (δ : HolzerInstruction α k q)
    (s : Fin q) (v : HolzerView α k) (a : HolzerAction k q) : Prop :=
  a ∈ δ s v ∧ HolzerLegal v a.2

/-- At most one effective action at every local entry, reachable or not (§2).
Illegal raw entries have no operational effect. -/
def HolzerDeterministic {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) : Prop :=
  ∀ s v a b, HolzerEnabled δ s v a → HolzerEnabled δ s v b → a = b

/-- Every effective action is stay/right; stationary steps are permitted (§2). -/
def HolzerOneWay {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) : Prop :=
  ∀ s v a, HolzerEnabled δ s v a → ∀ i, a.2 i ≠ .left

/-- Uniform machine. The start state forces a nonempty finite state set (§2). -/
structure HolzerMachine (α : Type) (k q : ℕ) where
  /-- Initial state of the uniform multihead machine. -/
  start : Fin q
  /-- Accepting states of the uniform multihead machine. -/
  final : Finset (Fin q)
  /-- Common transition instruction of the uniform machine. -/
  instruction : HolzerInstruction α k q

/-- Nonuniform machine with a single finite control and arbitrary
length-indexed polynomial instruction lists (§2). No computability
condition is imposed on the family. -/
structure HolzerNonuniformMachine (α : Type) (k q : ℕ) where
  /-- Initial state of the machine before its length-specific program runs. -/
  start : Fin q
  /-- Accepting states of the length-specific execution. -/
  final : Finset (Fin q)
  /-- Finite instruction sequence assigned to each input length. -/
  program : ℕ → List (HolzerInstruction α k q)
  polynomial : ∃ C d : ℕ, 0 < C ∧
    ∀ n, (program n).length ≤ C * (n + 1) ^ d

/-- On a word of length n, cells are exactly 0 through n+1 (§2). -/
structure HolzerConfig (k q n : ℕ) where
  /-- Current control state of a multihead configuration. -/
  state : Fin q
  /-- Current marker-delimited position of each input head. -/
  pos : Fin k → Fin (n + 2)

/-- Numerical positions allow comparison between equal-length words
without transports of dependent configuration types (Definition 1). -/
def HolzerPositions {k q n : ℕ} (c : HolzerConfig k q n) : Fin k → ℕ :=
  fun i => (c.pos i).val

/-- First-data start, including epsilon where cell 1 is Right.
Audit E2: the printed first-letter convention needs this zero-length case. -/
def HolzerInitial {k q n : ℕ} (s : Fin q) : HolzerConfig k q n :=
  ⟨s, fun _ => ⟨1, by omega⟩⟩

/-- Read a marked tape; there is no out-of-bounds default symbol (§2). -/
def HolzerRead {α : Type} (w : List α) (p : Fin (w.length + 2)) :
    HolzerTapeSym α :=
  if hleft : p.val = 0 then .left
  else if hright : p.val = w.length + 1 then .right
  else .letter (w[p.val - 1]'(by
    have hp := p.isLt
    omega))

/-- Local nonsensing observation (§2). -/
def HolzerObserve {α : Type} {k q : ℕ} (w : List α)
    (c : HolzerConfig k q w.length) : HolzerView α k :=
  fun i => HolzerRead w (c.pos i)

/-- Execute a particular legal action. Signed addition, rather than
saturating subtraction or addition, specifies the next cell (§2). -/
def HolzerLocalStep {α : Type} {k q : ℕ}
    (δ : HolzerInstruction α k q) (w : List α)
    (c : HolzerConfig k q w.length) (a : HolzerAction k q)
    (d : HolzerConfig k q w.length) : Prop :=
  HolzerEnabled δ c.state (HolzerObserve w c) a ∧
    d.state = a.1 ∧
    ∀ i, Int.ofNat (d.pos i).val =
      Int.ofNat (c.pos i).val + HolzerOffset (a.2 i)

/-- Common timed execution interface; absence of an instruction means
no step is possible. The public uniform and Nu adapters below fix the
admissible instruction schedules (§2). -/
structure HolzerExecution (α : Type) (k q : ℕ) where
  /-- State in which the time-indexed execution begins. -/
  start : Fin q
  /-- Optional instruction at a specified input length and time. -/
  instructionAt : ℕ → ℕ → Option (HolzerInstruction α k q)

/-- Audit E1: the uniform singleton instruction is iterated, not
executed once. A single one-head instruction cannot distinguish 00
from 01, despite the regular language of words ending in 1. -/
def HolzerUniformExecution {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) : HolzerExecution α k q :=
  ⟨M.start, fun _ _ => some M.instruction⟩

/-- The nonuniform program uses its actual absolute time slot (§2). -/
def HolzerNonuniformExecution {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) : HolzerExecution α k q :=
  ⟨M.start, fun n t => (M.program n)[t]?⟩

/-- A timed step with its action retained for the common-move contract
of Lemma 2. -/
def HolzerStepVia {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ)
    (c : HolzerConfig k q w.length) (a : HolzerAction k q)
    (d : HolzerConfig k q w.length) : Prop :=
  ∃ δ, E.instructionAt w.length t = some δ ∧
    HolzerLocalStep δ w c a d

/-- A timed step from any enabled action (§2). -/
def HolzerStep {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ)
    (c d : HolzerConfig k q w.length) : Prop :=
  ∃ a, HolzerStepVia E w t c a d

/-- A legal prefix of exactly t transitions, including its last
configuration. Time zero contains the initial configuration (§2,
audit M10). -/
def HolzerRun {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) :
    ℕ → HolzerConfig k q w.length → Prop
  | 0, c => c = HolzerInitial E.start
  | t + 1, c => ∃ d, HolzerRun E w t d ∧ HolzerStep E w t d c

/-- No legal successor exists at this time (§2). -/
def HolzerBlocked {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ)
    (c : HolzerConfig k q w.length) : Prop :=
  ∀ d, ¬ HolzerStep E w t c d

/-- Finite maximal run: a legal prefix ending at a deadlock or an
exhausted nonuniform program (§2, audit M10). -/
def HolzerMaximalFinite {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ)
    (c : HolzerConfig k q w.length) : Prop :=
  HolzerRun E w t c ∧ HolzerBlocked E w t c

/-- An infinite maximal computation has an initial configuration and
an actual transition at every time; padding is not a transition (§2). -/
def HolzerInfiniteRun {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α)
    (r : ℕ → HolzerConfig k q w.length) : Prop :=
  r 0 = HolzerInitial E.start ∧
    ∀ t, HolzerStep E w t (r t) (r (t + 1))

/-- Uniform acceptance is blocked-final acceptance (§2, audit M2).
An active final start with an always-stay step to a rejecting deadlock
distinguishes entry acceptance from this convention. -/
def HolzerUniformAccepts {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α) : Prop :=
  ∃ (t : ℕ) (c : HolzerConfig k q w.length),
    HolzerMaximalFinite (HolzerUniformExecution M) w t c ∧
      c.state ∈ M.final

/-- Nu acceptance requires all prescribed slots, even if an earlier
deadlock has a final state. Zero slots test just the start state (§2). -/
def HolzerNonuniformAccepts {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) (w : List α) : Prop :=
  ∃ c, HolzerRun (HolzerNonuniformExecution M) w
      (M.program w.length).length c ∧ c.state ∈ M.final

/-- Uniform recognized language (§2). -/
def HolzerUniformLanguage {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) : Set (List α) :=
  {w | HolzerUniformAccepts M w}

/-- Nonuniform recognized language (§2). -/
def HolzerNonuniformLanguage {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) : Set (List α) :=
  {w | HolzerNonuniformAccepts M w}

/-- Boundary sanity check (§2). -/
theorem HolzerRead_left {α : Type} (w : List α) :
    HolzerRead w ⟨0, by omega⟩ = .left := by
  simp [HolzerRead]

/-- The other marker is distinct and always readable (§2). -/
theorem HolzerRead_right {α : Type} (w : List α) :
    HolzerRead w ⟨w.length + 1, by omega⟩ = .right := by
  simp [HolzerRead]

/-- The empty-word initial observation is the right marker (§2). -/
theorem HolzerObserve_empty {α : Type} {k q : ℕ} (s : Fin q) (i : Fin k) :
    HolzerObserve ([] : List α) (HolzerInitial s) i = .right := by
  rfl

/-- Legal actions cannot move left at Left (§2). -/
theorem HolzerLegal_no_left {α : Type} {k : ℕ} {v : HolzerView α k}
    {m : Fin k → HolzerDir} (h : HolzerLegal v m) (i : Fin k)
    (hi : v i = .left) : m i ≠ .left :=
  (h i).1 hi

/-- Legal actions cannot move right at Right (§2). -/
theorem HolzerLegal_no_right {α : Type} {k : ℕ} {v : HolzerView α k}
    {m : Fin k → HolzerDir} (h : HolzerLegal v m) (i : Fin k)
    (hi : v i = .right) : m i ≠ .right :=
  (h i).2 hi

/-- A zero-transition prefix is precisely the initial configuration (§2). -/
theorem HolzerRun_zero {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α)
    (c : HolzerConfig k q w.length) :
    HolzerRun E w 0 c ↔ c = HolzerInitial E.start :=
  Iff.rfl

/-- A missing time slot cannot produce a transition (§2). -/
theorem HolzerNoInstruction_blocked {α : Type} {k q : ℕ}
    (E : HolzerExecution α k q) (w : List α) (t : ℕ)
    (c : HolzerConfig k q w.length)
    (h : E.instructionAt w.length t = none) :
    HolzerBlocked E w t c := by
  intro d hd
  obtain ⟨_, δ, hδ, _⟩ := hd
  cases h.symm.trans hδ

/-- A final initial configuration accepts if actually blocked (§2). -/
theorem HolzerUniformAccepts_initial {α : Type} {k q : ℕ}
    (M : HolzerMachine α k q) (w : List α)
    (hf : M.start ∈ M.final)
    (hb : HolzerBlocked (HolzerUniformExecution M) w 0
      (HolzerInitial M.start)) :
    HolzerUniformAccepts M w :=
  ⟨0, HolzerInitial M.start, ⟨rfl, hb⟩, hf⟩

/-- A program with no slots accepts exactly according to its start
state, irrespective of the uniform blocked-final rule (§2). -/
theorem HolzerNonuniformAccepts_zero {α : Type} {k q : ℕ}
    (M : HolzerNonuniformMachine α k q) (w : List α)
    (h : (M.program w.length).length = 0) :
    HolzerNonuniformAccepts M w ↔ M.start ∈ M.final := by
  unfold HolzerNonuniformAccepts
  rw [h]
  constructor
  · intro ha
    obtain ⟨c, hc, hf⟩ := ha
    change c = HolzerInitial M.start at hc
    subst c
    exact hf
  · intro hf
    exact ⟨HolzerInitial M.start, rfl, hf⟩


end Agafonov.Holzer
