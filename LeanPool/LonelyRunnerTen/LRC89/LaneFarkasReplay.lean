/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import LeanPool.LonelyRunnerTen.LRC89.LaneFarkasVM

/-! # Split replay of a lane-packed certificate -/

@[expose] public section

namespace LonelyRunner.LaneFarkasVM

/-- The resumable input, accumulators, and search stacks of a certificate stream. -/
structure StreamState where
  /-- The unconsumed packed records from the current chunk. -/
  buffer : Nat
  /-- The number of records left in the current chunk. -/
  remaining : Nat
  /-- The certificate chunks that have yet to be loaded. -/
  chunks : List Nat
  /-- The packed gains from the weighted time constraints. -/
  gain : Nat
  /-- The sum of the current time-constraint weights. -/
  weight : Nat
  /-- The current dyadic lift coverage mask. -/
  coverage : Nat
  /-- The pending dyadic lift frames. -/
  dyadic : List DFrame
  /-- The pending residue-cover search frames. -/
  frames : List Frame
  deriving DecidableEq

/-- A checker result that either stops or can resume from a saved state. -/
inductive StreamResult where
  | stopped (accepted : Bool)
  | advanced (state : StreamState)
  deriving DecidableEq

/-- Returns the stopped verdict or resumes the check on advancement. -/
def StreamResult.recognize (resume : StreamState → Bool) : StreamResult → Bool
  | .stopped accepted => accepted
  | .advanced state => resume state

/-- Reads one stream record and returns a resumable result. -/
def stepResult (config : GateCfg) (finish : List Frame) (state : StreamState) : StreamResult :=
  stepStreamWith config finish .stopped
    (fun buffer remaining chunks gain weight coverage dyadic frames =>
      .advanced ⟨buffer, remaining, chunks, gain, weight, coverage, dyadic, frames⟩)
    state.buffer state.remaining state.chunks state.gain state.weight state.coverage state.dyadic
    state.frames

/-- Runs at most the indicated number of steps and retains any remaining state. -/
def runPrefix (config : GateCfg) (finish : List Frame) : Nat → StreamState → StreamResult
  | 0, state => .advanced state
  | fuel + 1, state =>
    match stepResult config finish state with
    | .stopped accepted => .stopped accepted
    | .advanced middle => runPrefix config finish fuel middle

private theorem letNat_apply {α : Type} (n : Nat) (f : Nat → α) :
    letNat n f = f n := by
  cases n <;> rfl

private theorem letList_apply {α : Type} (xs : List Nat) (f : List Nat → α) :
    letList xs f = f xs := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => simp [letList, letNat_apply, ih]

/-- A normal record can be interpreted with any final continuation. -/
private theorem stepNormal_map {α β : Type} (map : α → β)
    (config : GateCfg) (record gain weight : Nat) (top : Frame) (rest : List Frame)
    (next : Nat → Nat → Nat → List DFrame → List Frame → α) (failed : α) :
    map (stepNormalDisp config record gain weight top rest next failed) =
      stepNormalDisp config record gain weight top rest
        (fun gain weight coverage dyadic frames => map (next gain weight coverage dyadic frames))
        (map failed) := by
  unfold stepNormalDisp
  dsimp only
  split <;> split <;> split
  all_goals
    simp only [stepOp0, stepOp1, stepOp2, stepOp3, stepOp4, stepOp5, stepOp6, stepOp7,
      letNat_apply, letList_apply]
    repeat' first | rfl | split

private theorem stepStream_map {α β : Type} (map : α → β)
    (config : GateCfg) (finish : List Frame) (done : Bool → α)
    (next : Nat → Nat → List Nat → Nat → Nat → Nat → List DFrame → List Frame → α)
    (s : StreamState) :
    map (stepStreamWith config finish done next
        s.buffer s.remaining s.chunks s.gain s.weight s.coverage s.dyadic s.frames) =
      stepStreamWith config finish (fun accepted => map (done accepted))
        (fun buffer remaining chunks gain weight coverage dyadic frames =>
          map (next buffer remaining chunks gain weight coverage dyadic frames))
        s.buffer s.remaining s.chunks s.gain s.weight s.coverage s.dyadic s.frames := by
  unfold stepStreamWith
  simp only [letNat_apply]
  repeat' first | rfl | apply stepNormal_map | split

/-- Runs the Boolean stream checker from a saved certificate state. -/
def runFrom (config : GateCfg) (finish : List Frame) (fuel : Nat) (s : StreamState) : Bool :=
  runStreamCfg config finish fuel
    s.buffer s.remaining s.chunks s.gain s.weight s.coverage s.dyadic s.frames

private theorem runFrom_succ (config : GateCfg) (finish : List Frame)
    (fuel : Nat) (s : StreamState) :
    runFrom config finish (fuel + 1) s =
      (stepResult config finish s).recognize (runFrom config finish fuel) := by
  unfold stepResult
  rw [stepStream_map (StreamResult.recognize (runFrom config finish fuel))]
  rfl

theorem runFrom_split (config : GateCfg) (finish : List Frame)
    (count rest : Nat) (s : StreamState) :
    runFrom config finish (rest + count) s =
      (runPrefix config finish count s).recognize (runFrom config finish rest) := by
  induction count generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [Nat.add_succ, runFrom_succ]
    unfold runPrefix
    cases transition : stepResult config finish s with
    | stopped accepted => rfl
    | advanced middle => exact ih middle


/-- A complete replay from the supplied state certifies the original segment. -/
theorem verifySegment_of_run (config : GateCfg) (start finish : List Frame)
    (records : Nat) (chunks : List Nat)
    (wellFormed : checkStackWF config.nt config.covT config.fullTime config.fullSpread start = true)
    (checked : runFrom config finish (Nat.add (Nat.add records chunks.length) 16)
      ⟨0, 0, chunks, 0, 0, 0, [], start⟩ = true) :
    verifySegment config.allowTight config.K config.q config.nt config.spT config.covT config.invT
      config.rowMask config.maskEven config.fullTime config.fullSpread config.full2K config.patO
      start finish records chunks = true := by
  unfold verifySegment
  rw [wellFormed]
  simp only [letList_apply]
  cases config
  exact checked


/-- Join an accepted replay of the remainder to its checked initial execution. -/
theorem verifySegment_of_split (config : GateCfg) (start finish : List Frame)
    (records : Nat) (chunks : List Nat) (first remaining : Nat) (middle : StreamState)
    (wellFormed : checkStackWF config.nt config.covT config.fullTime config.fullSpread start = true)
    (fuel : Nat.add (Nat.add records chunks.length) 16 = remaining + first)
    (firstChecked : runPrefix config finish first ⟨0, 0, chunks, 0, 0, 0, [], start⟩ =
      .advanced middle)
    (restChecked : runFrom config finish remaining middle = true) :
    verifySegment config.allowTight config.K config.q config.nt config.spT config.covT config.invT
      config.rowMask config.maskEven config.fullTime config.fullSpread config.full2K config.patO
      start finish records chunks = true := by
  apply verifySegment_of_run config start finish records chunks wellFormed
  rw [fuel, runFrom_split, firstChecked]
  exact restChecked

end LonelyRunner.LaneFarkasVM
