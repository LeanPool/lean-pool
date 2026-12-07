/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.DeriveFintype
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.LogSpaceDefinitions

/-!
# Numeric track machines and their compilation to logarithmic-space machines

Auxiliary model for Holzer, *Multi-head finite automata: data-independent versus
data-dependent computations*, TCS 286 (2002), 97–116, Theorem 6 (Hartmanis),
the inclusion of the head classes into `L` and `NL`.

A numeric track machine has finitely many labels and finitely many named
registers (tracks).  Every register holds a natural number below `2 ^ width`,
where the common `width` is a part of the configuration; the machine can
increment and decrement a register with a carry or borrow flag, test it for
zero, copy a register, extend the width by one bit while setting that new top
bit of one register, and move the read-only input head.  The frozen statement
`TrackCompileStatement` says that such a machine is simulated by an ordinary
logarithmic-space machine whose work head never leaves the first `W + 2` cells
when the width never exceeds `W`: the compiled machine stores the registers as
parallel binary tracks, one row per bit.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

/-- The operations of a numeric track machine.  Flags are `true` on carry,
borrow, respectively zero. -/
inductive TrackOp (F Λ : Type)
  | halt (accept : Bool)
  | choose (targets : Finset Λ)
  | sense (next : InputSymbol → Move × Λ)
  | inc (track : F) (next : Bool → Λ)
  | dec (track : F) (next : Bool → Λ)
  | isZero (track : F) (next : Bool → Λ)
  | copy (source target : F) (next : Λ)
  | extend (track : F) (next : Λ)

/-- A numeric track machine: a start label and one operation per label. -/
structure TrackMachine (F Λ : Type) where
  /-- Initial control label of the track machine. -/
  start : Λ
  /-- Logical register operation assigned to each control label. -/
  op : Λ → TrackOp F Λ

/-- The label, the common register width, the registers and the input head. -/
structure TrackConfig (F Λ : Type) where
  /-- Current logical control label. -/
  label : Λ
  /-- Number of bits in each register track. -/
  width : ℕ
  /-- Natural-number contents of each register. -/
  reg : F → ℕ
  /-- Current position on the read-only input. -/
  input : ℕ

variable {F Λ : Type} [DecidableEq F]

/-- The initial configuration: width one, all registers zero, input head at the
left endmarker. -/
def TrackMachine.initial (P : TrackMachine F Λ) : TrackConfig F Λ :=
  ⟨P.start, 1, fun _ => 0, 0⟩

/-- One step of a numeric track machine on the input `w`.  Registers are
taken modulo `2 ^ width`; `extend` raises the width by one and sets the new
top bit of the chosen register. -/
def TrackMachine.Step (P : TrackMachine F Λ) (w : List Bool)
    (c d : TrackConfig F Λ) : Prop :=
  match P.op c.label with
  | .halt _ => False
  | .choose S => ∃ l ∈ S, d = { c with label := l }
  | .sense next =>
      d = { c with
        label := (next (readInput w c.input)).2
        input := min ((next (readInput w c.input)).1.apply c.input) (w.length + 1) }
  | .inc t next =>
      d = { c with
        label := next (decide (c.reg t + 1 = 2 ^ c.width))
        reg := Function.update c.reg t ((c.reg t + 1) % 2 ^ c.width) }
  | .dec t next =>
      d = { c with
        label := next (decide (c.reg t = 0))
        reg := Function.update c.reg t ((c.reg t + (2 ^ c.width - 1)) % 2 ^ c.width) }
  | .isZero t next => d = { c with label := next (decide (c.reg t = 0)) }
  | .copy s t next => d = { c with label := next, reg := Function.update c.reg t (c.reg s) }
  | .extend t next =>
      d = { c with
        label := next
        width := c.width + 1
        reg := Function.update c.reg t (c.reg t + 2 ^ c.width) }

/-- Computation prefixes with exactly the indicated number of steps. -/
inductive TrackMachine.Run (P : TrackMachine F Λ) (w : List Bool) :
    ℕ → TrackConfig F Λ → Prop
  | zero : P.Run w 0 P.initial
  | succ {n : ℕ} {c d : TrackConfig F Λ} :
      P.Run w n c → P.Step w c d → P.Run w (n + 1) d

/-- Acceptance: some run reaches a label whose operation is `halt true`. -/
def TrackMachine.Accepts (P : TrackMachine F Λ) (w : List Bool) : Prop :=
  ∃ (n : ℕ) (c : TrackConfig F Λ), P.Run w n c ∧ P.op c.label = .halt true

/-- All runs on `w` have bounded length. -/
def TrackMachine.HaltsOn (P : TrackMachine F Λ) (w : List Bool) : Prop :=
  ∃ t : ℕ, ∀ (n : ℕ) (c : TrackConfig F Λ), P.Run w n c → n ≤ t

/-- The width never exceeds `W` along any run on `w`. -/
def TrackMachine.WidthBound (P : TrackMachine F Λ) (w : List Bool) (W : ℕ) : Prop :=
  ∀ (n : ℕ) (c : TrackConfig F Λ), P.Run w n c → c.width ≤ W

/-- Every `choose` operation offers at most one target. -/
def TrackMachine.Deterministic (P : TrackMachine F Λ) : Prop :=
  ∀ (l : Λ) (S : Finset Λ), P.op l = .choose S → S.card ≤ 1

/-- Frozen contract of the compilation: a numeric track machine is simulated by
a logarithmic-space machine of the repository model.  The compiled machine
accepts the same words, halts on every word on which the source halts, is
deterministic when the source is, and its work head stays below `W + 2`
whenever the width stays at most `W`. -/
def TrackCompileStatement : Prop :=
  ∀ (F Λ : Type) [Fintype F] [DecidableEq F] [Fintype Λ] (P : TrackMachine F Λ),
    ∃ T : Machine,
      (P.Deterministic → T.Deterministic) ∧
      (∀ w, T.Accepts w ↔ P.Accepts w) ∧
      (∀ w, P.HaltsOn w → T.HaltsOn w) ∧
      (∀ (w : List Bool) (W : ℕ), P.WidthBound w W → T.UsesSpace w (W + 2))

end Agafonov.Holzer.Logspace
