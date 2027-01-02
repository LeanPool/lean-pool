/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Deploy.Script
public import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Sort

/-!
# Block challenges for verifying execution

Compile `Dictionary` to one truth table (`keypad`) for validating
guessed traces at block granularity, via one challenge per block.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats

open Finset

namespace Scale

open Micro

variable (c : Scale)

open scoped Classical in
/-- The micro-block length `c.h / c.s`. -/
@[oom_hint] def microLen := c.h / c.s
open scoped Classical in
/-- The number of micro-blocks `64 * c.bankLen * c.q / c.microLen`. -/
@[oom_hint] def microCount := 64 * c.bankLen * c.q / c.microLen

open scoped Classical in
/-- The type `Fin c.microCount` of block identifiers. -/
@[oom_inline] abbrev BlockId := Fin c.microCount
open scoped Classical in
/-- The type `Fin c.microLen` of micro-block identifiers. -/
@[oom_inline] abbrev MicroId := Fin c.microLen

open scoped Classical in
/-- A key to look up in the table: what happened in one block. -/
@[ext] structure Challenge where
  /-- The script of the block in which the challenged event occurred. -/
  script : c.Script
  /-- The identifier of the block to which the challenge refers. -/
  block : c.BlockId
  /-- The saved state before the block. -/
  before : c.Saved
  /-- The saved state after the block. -/
  afterState : c.Saved
  /-- The read address queried at each microstep of the block. -/
  questions : c.MicroId → c.ReadAt
  /-- The bit answered at each microstep of the block. -/
  answers : c.MicroId → Bool

open scoped Classical in
/-- The type `c.Challenge → Bool` of keypads, truth tables on challenges. -/
@[oom_inline] abbrev Keypad := c.Challenge → Bool

-- Shortcuts for the large composite `Ready` instance below.
instance readyScript : Ready c.Script := inferInstance

instance readySaved : Ready c.Saved := inferInstance

instance readyQuestions : Ready (c.MicroId → c.ReadAt) := inferInstance

instance readyAnswers : Ready (c.MicroId → Bool) := inferInstance

derive_bus Challenge c

open scoped Classical in
/-- Trace; states at block boundaries plus read addresses. -/
@[ext] structure Sheet where
  /-- The saved machine states at the block boundaries of the trace. -/
  states : Fin (c.microCount + 1) → c.Saved
  /-- The read address at each block and microstep of the trace. -/
  queries : c.BlockId × c.MicroId → c.ReadAt

derive_bus Sheet c

open scoped Classical in
instance : Nonempty c.Challenge :=
  ⟨⟨fun _ => none, ⟨0, by oom⟩, clean, clean, fun _ => someRead, fun _ => false⟩⟩

open scoped Classical in
@[oom_hint] lemma challenge_card :
    Nat.card c.Challenge ≤ 2 ^ (c.h / 4) := by
  have h : width c.Challenge ≤ c.h / 4 := by oom
  exact le_trans (Nat.card_le_card_of_injective serial serial_injective) (by oom)

open scoped Classical in
lemma blockBudget : 10 * c.bankLen * c.q ≤ c.microCount * c.microLen := by oom

variable {c}

open scoped Classical in
/-- Generate challenges locally; bulk lookup (`batch`) within a bank. -/
def Sheet.play (s : c.Script) (x : c.Shelf) (t : c.Sheet) : c.BlockId → c.Challenge :=
  let answers := batch x t.queries
  fun i => ⟨s, i, t.states i.castSucc, t.states i.succ,
    fun j => t.queries (i, j), fun j => answers (i, j)⟩

open scoped Classical in
@[wire_rule] lemma play_gates :
    Gates (fun p : c.Script × c.Shelf × c.Sheet => Sheet.play p.1 p.2.1 p.2.2)
      (c.bankLen * c.q * c.s ^ 8) := by
  unfold Sheet.play
  wire; oom

open scoped Classical in
/-- The proposition that the sheet `t` is won: it starts in the clean state and the keypad `k`
accepts every challenge played along it. -/
def Sheet.Won (k : c.Keypad) (s : c.Script) (x : c.Shelf) (t : c.Sheet) : Prop :=
  t.states 0 = clean ∧ ∀ i, k (t.play s x i) = true

open scoped Classical in
/-- The sign `(t.states (Fin.last _)).2` stored in the final state of the sheet. -/
@[wire_rule] def Sheet.sign (t : c.Sheet) := (t.states (Fin.last _)).2

open scoped Classical in
/-- Correctness: unique winning sheet with right result for each fitting bank. -/
def Keypad.Opens (k : c.Keypad) (d : c.Dictionary) : Prop :=
  ∀ s : c.Script, s.fits → ∀ x, ∃ t : c.Sheet,
    (∀ t' : c.Sheet, t'.Won k s x ↔ t' = t) ∧ t.sign = s.value d x

namespace Micro

variable (b : c.Script → Program c)

open scoped Classical in
/-- The sheet recording the states of the script `s` on the shelf `x` at multiples of `c.microLen`
and the queries asked at every step. -/
def path (s : c.Script) (x : c.Shelf) : c.Sheet :=
  ⟨fun i => state (b s) x clean (i.val * c.microLen),
    fun ij =>
      let n := ij.1.val * c.microLen + ij.2.val
      (b s n).ask (state (b s) x clean n)⟩

open scoped Classical in
/-- Accept every challenge occurring on a true path. -/
def table : c.Keypad :=
  fun h => decide (∃ x, h = (path b h.script x).play h.script x h.block)

open scoped Classical in
lemma block_next (s : c.Script) (x : c.Shelf) (t : c.Sheet) (i : c.BlockId)
    (pass : table b (t.play s x i) = true)
    (at_i : t.states i.castSucc = (path b s x).states i.castSucc) :
    t.states i.succ = (path b s x).states i.succ ∧
      ∀ j, t.queries (i, j) = (path b s x).queries (i, j) := by
  -- Block events are possible for some input `y`; but under `x` with
  -- same starting state and answers, they must all happen just the same.
  obtain ⟨y, he⟩ := of_decide_eq_true pass
  let f := state (b s)
  let a := i.val * c.microLen
  have h0 : f x clean a = f y clean a := at_i.symm.trans (congrArg Challenge.before he)
  have hq (j : c.MicroId) : t.queries (i, j) =
      (b s (a + j.val)).ask (f y clean (a + j.val)) :=
    congrFun (congrArg Challenge.questions he) j
  have ha (j : c.MicroId) : x (t.queries (i, j)) =
      y ((b s (a + j.val)).ask (f y clean (a + j.val))) :=
    congrFun (congrArg Challenge.answers he) j
  have hst (j) (hj : j ≤ c.microLen) : f x clean (a + j) = f y clean (a + j) := by
    induction j with
    | zero => exact h0
    | succ j ih =>
      dsimp [f] at ih ⊢
      rw [← Nat.add_assoc, state, state, ih (by omega)]
      exact BitOp.congr _ x y _ (by simpa only [hq] using ha ⟨j, hj⟩)
  constructor
  · refine (congrArg Challenge.afterState he).trans ?_
    change f y clean ((i.val + 1) * _) = f x clean ((i.val + 1) * _)
    rw [Nat.succ_mul]
    exact (hst _ le_rfl).symm
  · intro j
    rw [hq, ← hst _ j.isLt.le]; rfl

open scoped Classical in
lemma won_iff (s : c.Script) (x : c.Shelf) (t : c.Sheet) :
    t.Won (table b) s x ↔ t = path b s x := by
  constructor
  · rintro ⟨ht, h⟩
    have e (j) : t.states j = (path b s x).states j := by
      induction j using Fin.induction with
      | zero => simp [ht, path, state]
      | succ i ih => exact (block_next b s x t i (h i) ih).1
    exact Sheet.ext (funext e) (funext fun ij =>
      (block_next b s x t ij.1 (h ij.1) (e _)).2 ij.2)
  · rintro rfl
    exact ⟨by simp [path, state], fun _ => decide_eq_true ⟨x, rfl⟩⟩

end Micro

open scoped Classical in
lemma keypad (d : c.Dictionary) : ∃ k : c.Keypad, k.Opens d := by
  obtain ⟨b, e⟩ := findProgram d c.blockBudget
  exact ⟨table b, fun s fs x => ⟨path b s x, won_iff b s x, e s fs x⟩⟩

end OAI.NumberTheory.HeckeWeil.Flats.Scale
