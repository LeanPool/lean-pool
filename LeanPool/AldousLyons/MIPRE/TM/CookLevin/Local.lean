/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/

-- Modified for Lean Pool to use its module system and pinned dependencies.

module
public import LeanPool.AldousLyons.MIPRE.TM.MultiInput.Deterministic
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi
public import LeanPool.AldousLyons.MIPRE.Tactics

/-!
# The local check of the Cook–Levin tableau

The window of the tableau at a step `t` and a choice of a position on every tape
(`planning/succinct-cook-levin.md`, S1; `answer_reduction.tex` `def:local-check-circuit`):
for each tape the five cells and heads around the position at time `t`, the cell and head
at the position at time `t + 1`, the states at `t` and `t + 1` and the emission flags of
the step. Five cells rather than the paper's three, because the input heads of the
repository's machine model clamp at both ends of the input (`Turing.moveInputPos`), and
deciding whether a head one cell off the center moves or stays needs the cell beyond it.

The window's bits are one-hot: one variable per cell and cell value, per state. A window
is *locally consistent* (`LocallyConsistent`) if it is the encoding of a local
configuration in which, wherever the local information suffices, the time-`t + 1` values are
the transition of the time-`t` ones: if every tape has its head in the central three cells
the whole transition is checked, including the state and the emission; a tape whose head is
not near the center keeps its cell and has no head at the center; a tape with two heads in
the window is accepted unconditionally, an invariant of the tableau excluding it. The
predicate `checkPred` on window bits is what the check circuit computes.
-/

@[expose] public section

namespace MIPRE.TM.CookLevin

open Turing

/-- The value of a tableau cell: a symbol, the blank, or the boundary marker. -/
inductive CellVal (Symbol : Type*) where
  | sym (s : Symbol)
  | blank
  | bdry
  deriving DecidableEq

instance {Symbol : Type*} [Fintype Symbol] : Fintype (CellVal Symbol) :=
  Fintype.ofEquiv (Option (Option Symbol))
    { toFun := fun o => match o with
        | some (some s) => .sym s
        | some none => .blank
        | none => .bdry
      invFun := fun v => match v with
        | .sym s => some (some s)
        | .blank => some none
        | .bdry => none
      left_inv := by rintro (_ | _ | _) <;> rfl
      right_inv := by rintro (_ | _ | _) <;> rfl }

namespace CellVal

variable {Symbol : Type*}

/-- The cell value of a tape symbol (`none` the blank). -/
def ofOpt : Option Symbol → CellVal Symbol
  | some s => sym s
  | none => blank

/-- The tape symbol of a non-boundary cell value (the boundary reads as blank). -/
def toOpt : CellVal Symbol → Option Symbol
  | sym s => some s
  | blank => none
  | bdry => none

@[simp] theorem toOpt_ofOpt (o : Option Symbol) : (ofOpt o).toOpt = o := by cases o <;> rfl

end CellVal

/-- The tapes: `i` input tapes and `w` work tapes. -/
abbrev Tape (i w : ℕ) := Fin i ⊕ Fin w

/-- The variables of a window: for each tape, the five cells and heads at offsets `0..4`
around the position at time `t`, the cell and head at the position at time `t + 1`; the
states at `t` and `t + 1`; the emission flags of the step. -/
inductive WinVar (i w : ℕ) (Symbol State : Type*) where
  /-- A cell-symbol indicator before the transition at a window offset. -/
  | cellPre (d : Tape i w) (δ : Fin 5) (v : CellVal Symbol)
  /-- A head-position indicator before the transition. -/
  | headPre (d : Tape i w) (δ : Fin 5)
  /-- A cell-symbol indicator after the transition. -/
  | cellPost (d : Tape i w) (v : CellVal Symbol)
  /-- A head-position indicator after the transition. -/
  | headPost (d : Tape i w)
  /-- A control-state indicator before the transition. -/
  | statePre (q : Option State)
  /-- A control-state indicator after the transition. -/
  | statePost (q : Option State)
  /-- An indicator that the transition emits an acceptance bit. -/
  | emitOne
  /-- An indicator that the transition emits a disallowed output symbol. -/
  | emitBad
  deriving DecidableEq

instance {i w : ℕ} {Symbol State : Type*} [Fintype Symbol] [Fintype State] :
    Fintype (WinVar i w Symbol State) :=
  derive_fintype% (WinVar i w Symbol State)

/-- A local configuration: the decoded content of a window. -/
structure LocalCfg (i w : ℕ) (Symbol State : Type*) where
  /-- The symbol before the local transition, for each tape and position in its window. -/
  cellPre : Tape i w → Fin 5 → CellVal Symbol
  /-- Whether the head is present at a position before the transition. -/
  headPre : Tape i w → Fin 5 → Bool
  /-- The symbol after the local transition, for each tape and position in its window. -/
  cellPost : Tape i w → CellVal Symbol
  /-- Whether the head is present at a position after the transition. -/
  headPost : Tape i w → Bool
  /-- The optional machine state carried by the current window. -/
  statePre : Option State
  /-- The optional machine state carried by the next window. -/
  statePost : Option State
  /-- Whether this local transition emits the output bit one. -/
  emitOne : Bool
  /-- Whether the transition emits the bad-signal bit. -/
  emitBad : Bool

namespace LocalCfg

variable {i w : ℕ} {Symbol State : Type*} [DecidableEq Symbol] [DecidableEq State]

/-- The one-hot bits of a local configuration. -/
def encode (L : LocalCfg i w Symbol State) : WinVar i w Symbol State → Bool
  | .cellPre d δ v => decide (L.cellPre d δ = v)
  | .headPre d δ => L.headPre d δ
  | .cellPost d v => decide (L.cellPost d = v)
  | .headPost d => L.headPost d
  | .statePre q => decide (L.statePre = q)
  | .statePost q => decide (L.statePost = q)
  | .emitOne => L.emitOne
  | .emitBad => L.emitBad

/-- The head of tape `d` is at offset `δ` and nowhere else in the window. -/
def HeadAt (L : LocalCfg i w Symbol State) (d : Tape i w) (δ : Fin 5) : Prop :=
  ∀ δ', L.headPre d δ' = decide (δ' = δ)

/-- Two heads of tape `d` in the window. -/
def TwoHeads (L : LocalCfg i w Symbol State) (d : Tape i w) : Prop :=
  ∃ δ δ', δ ≠ δ' ∧ L.headPre d δ = true ∧ L.headPre d δ' = true

/-- No head of tape `d` in the central three cells. -/
def HeadFar (L : LocalCfg i w Symbol State) (d : Tape i w) : Prop :=
  L.headPre d 1 = false ∧ L.headPre d 2 = false ∧ L.headPre d 3 = false

end LocalCfg

/-- The new offset of a head at offset `δ ∈ {1, 2, 3}` after a move `m`, on an input tape
(clamped: a move left from the first position, whose left neighbor is the boundary, and a
move right from the position after the input, a blank whose left neighbor is not the
boundary, stay) or a work tape (never clamped). -/
def newOffset {Symbol : Type*} [DecidableEq Symbol] (isInput : Bool)
    (cells : Fin 5 → CellVal Symbol) (δ : Fin 5) (m : SignType) : ℕ :=
  match m with
  | .zero => δ
  | .neg => if isInput ∧ cells ⟨(δ : ℕ) - 1, by omega⟩ = .bdry then δ else (δ : ℕ) - 1
  | .pos =>
    if isInput ∧ cells δ = .blank ∧ cells ⟨(δ : ℕ) - 1, by omega⟩ ≠ .bdry then δ else δ + 1

section Consistent

variable {i w : ℕ} {Symbol State : Type*} [DecidableEq Symbol] [DecidableEq State]
  (M : MultiInputTM i w Symbol State) (acc : Symbol)

/-- The full transition check, when every tape has its head at the offset `δ d` of the
central three cells: the time-`t + 1` values are those of the machine's transition. -/
def FullStep (L : LocalCfg i w Symbol State) (δ : Tape i w → Fin 5) : Prop :=
  match L.statePre with
  | none =>
    (∀ d, L.cellPost d = L.cellPre d 2) ∧ (∀ d, L.headPost d = L.headPre d 2) ∧
      L.statePost = none ∧ L.emitOne = false ∧ L.emitBad = false
  | some q =>
    (∀ d, L.cellPre d (δ d) ≠ .bdry) ∧
    let out := M.tr q (fun j => (L.cellPre (.inl j) (δ (.inl j))).toOpt)
      (fun j => (L.cellPre (.inr j) (δ (.inr j))).toOpt)
    (∀ j, L.cellPost (.inl j) = L.cellPre (.inl j) 2) ∧
    (∀ j, L.cellPost (.inr j) =
      if δ (.inr j) = 2 then
        match (out.workActions j).1 with
        | none => L.cellPre (.inr j) 2
        | some s => CellVal.ofOpt s
      else L.cellPre (.inr j) 2) ∧
    (∀ j, L.headPost (.inl j) =
      decide (newOffset true (L.cellPre (.inl j)) (δ (.inl j)) (out.inputMoves j) = 2)) ∧
    (∀ j, L.headPost (.inr j) =
      decide (newOffset false (L.cellPre (.inr j)) (δ (.inr j)) (out.workActions j).2 = 2)) ∧
    L.statePost = out.q' ∧
    L.emitOne = decide (out.outS = some acc) ∧
    L.emitBad = decide (out.outS ≠ none ∧ out.outS ≠ some acc)

/-- Local consistency of a decoded window. -/
def LocallyConsistent (L : LocalCfg i w Symbol State) : Prop :=
  (∃ d, L.TwoHeads d) ∨
  ((∀ d, L.HeadFar d → L.cellPost d = L.cellPre d 2 ∧ L.headPost d = false) ∧
    ((∃ δ : Tape i w → Fin 5, (∀ d, 1 ≤ (δ d : ℕ) ∧ (δ d : ℕ) ≤ 3 ∧ L.HeadAt d (δ d)) ∧
        FullStep M acc L δ) ∨
      ¬ ∀ d, ∃ δ : Fin 5, 1 ≤ (δ : ℕ) ∧ (δ : ℕ) ≤ 3 ∧ L.HeadAt d δ))

/-- The check predicate on window bits: the bits encode a locally consistent local
configuration. -/
def checkPred (win : WinVar i w Symbol State → Bool) : Prop :=
  ∃ L : LocalCfg i w Symbol State, L.encode = win ∧ LocallyConsistent M acc L

end Consistent

end MIPRE.TM.CookLevin

end
