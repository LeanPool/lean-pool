/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.TrackMachine
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sigma

/-!
# Compiling numeric track machines: the physical machine

Holzer, *Multi-head finite automata: data-independent versus data-dependent
computations*, TCS 286 (2002), Theorem 6 (Hartmanis), forward half.  This module
defines the validity invariant of a numeric track machine, the physical work
alphabet (origin, bit rows, end mark), the control phases and the finite
transition table of the compiled logarithmic-space machine.
-/

@[expose] public section



namespace Agafonov.Holzer.Logspace

variable {F Λ : Type} [DecidableEq F]

/-- Holzer, Theorem 6: the numeric registers fit their common
width, and the input address is within the marked tape. -/
def TrackValid (w : List Bool) (c : TrackConfig F Λ) : Prop :=
  0 < c.width ∧ c.input ≤ w.length + 1 ∧ ∀ t, c.reg t < 2 ^ c.width

omit [DecidableEq F] in
theorem track_initial_valid (P : TrackMachine F Λ) (w : List Bool) :
    TrackValid w P.initial := by
  exact ⟨Nat.one_pos, Nat.zero_le _, fun _ => Nat.two_pow_pos _⟩

theorem track_step_valid (P : TrackMachine F Λ) (w : List Bool)
    {c d : TrackConfig F Λ} (hc : TrackValid w c) (hs : P.Step w c d) :
    TrackValid w d := by
  obtain ⟨hw, hi, hr⟩ := hc
  have hp : 0 < (2 : ℕ) ^ c.width := Nat.two_pow_pos _
  cases he : P.op c.label with
  | halt b =>
      simp [TrackMachine.Step, he] at hs
  | choose S =>
      rw [TrackMachine.Step, he] at hs
      obtain ⟨l, _, rfl⟩ := hs
      exact ⟨hw, hi, hr⟩
  | sense next =>
      rw [TrackMachine.Step, he] at hs
      subst d
      exact ⟨hw, Nat.min_le_right _ _, hr⟩
  | inc t next =>
      rw [TrackMachine.Step, he] at hs
      subst d
      refine ⟨hw, hi, fun u => ?_⟩
      change Function.update c.reg t ((c.reg t + 1) % 2 ^ c.width) u <
        2 ^ c.width
      by_cases hu : u = t
      · subst u
        rw [Function.update_self]
        exact Nat.mod_lt _ hp
      · rw [Function.update_of_ne hu]
        exact hr u
  | dec t next =>
      rw [TrackMachine.Step, he] at hs
      subst d
      refine ⟨hw, hi, fun u => ?_⟩
      change Function.update c.reg t
        ((c.reg t + (2 ^ c.width - 1)) % 2 ^ c.width) u < 2 ^ c.width
      by_cases hu : u = t
      · subst u
        rw [Function.update_self]
        exact Nat.mod_lt _ hp
      · rw [Function.update_of_ne hu]
        exact hr u
  | isZero t next =>
      rw [TrackMachine.Step, he] at hs
      subst d
      exact ⟨hw, hi, hr⟩
  | copy s t next =>
      rw [TrackMachine.Step, he] at hs
      subst d
      refine ⟨hw, hi, fun u => ?_⟩
      change Function.update c.reg t (c.reg s) u < 2 ^ c.width
      by_cases hu : u = t
      · subst u
        rw [Function.update_self]
        exact hr s
      · rw [Function.update_of_ne hu]
        exact hr u
  | extend t next =>
      rw [TrackMachine.Step, he] at hs
      subst d
      refine ⟨Nat.succ_pos _, hi, fun u => ?_⟩
      change Function.update c.reg t (c.reg t + 2 ^ c.width) u <
        2 ^ (c.width + 1)
      rw [Nat.pow_succ]
      by_cases hu : u = t
      · subst u
        rw [Function.update_self]
        have h := hr t
        omega
      · rw [Function.update_of_ne hu]
        have h := hr u
        omega

theorem track_run_valid (P : TrackMachine F Λ) (w : List Bool)
    {n : ℕ} {c : TrackConfig F Λ} (h : P.Run w n c) :
    TrackValid w c := by
  induction h with
  | zero => exact track_initial_valid P w
  | succ _ hs ih => exact track_step_valid P w ih hs

theorem track_step_width (P : TrackMachine F Λ) (w : List Bool)
    {c d : TrackConfig F Λ} (h : P.Step w c d) :
    c.width ≤ d.width ∧ d.width ≤ c.width + 1 := by
  cases he : P.op c.label <;> rw [TrackMachine.Step, he] at h
  case halt b => exact h.elim
  case choose S =>
    obtain ⟨l, _, rfl⟩ := h
    exact ⟨le_rfl, Nat.le_succ _⟩
  all_goals subst d
  all_goals exact ⟨by simp, by simp⟩

theorem track_run_width (P : TrackMachine F Λ) (w : List Bool)
    {n : ℕ} {c : TrackConfig F Λ} (h : P.Run w n c) :
    c.width ≤ n + 1 := by
  induction h with
  | zero => exact le_rfl
  | succ _ hs ih =>
      have hb := (track_step_width P w hs).2
      omega

/-- One physical bit row; the marker symbols are distinct from rows. -/
inductive TrackTapeSymbol (F : Type)
  | blank
  | origin
  | endMark
  | row (bits : F → Bool)

noncomputable instance trackTapeFintype [Fintype F] :
    Fintype (TrackTapeSymbol F) :=
  derive_fintype% (TrackTapeSymbol F)

/-- The control never stores a width or a numerical tape position. -/
inductive TrackPhase (Λ : Type)
  | bootOrigin
  | bootRow
  | bootEnd
  | bootBack
  | ready (l : Λ)
  | scan (l : Λ) (flag : Bool)
  | returnTo (l : Λ)
  | growEnd (l : Λ)

noncomputable instance trackPhaseFintype [Fintype Λ] : Fintype (TrackPhase Λ) :=
  derive_fintype% (TrackPhase Λ)

/-- Physical tape configuration carrying a track-machine control phase. -/
abbrev TrackPhysical (F Λ : Type) :=
  Configuration (TrackTapeSymbol F) (TrackPhase Λ)

/-- Physical action on the tape encoding of the track machine. -/
abbrev TrackPhysicalAction (F Λ : Type) :=
  Action (TrackTapeSymbol F) (TrackPhase Λ)

/-- One row of the least-significant-first sweep. Its flag is carry,
borrow, or the conjunction of zero-bit tests. -/
def trackRowStep (op : TrackOp F Λ) (flag : Bool) (bits : F → Bool) :
    Bool × (F → Bool) :=
  match op with
  | .inc t _ => (bits t && flag, Function.update bits t (bits t ^^ flag))
  | .dec t _ => (!bits t && flag, Function.update bits t (bits t ^^ flag))
  | .isZero t _ => (flag && !bits t, bits)
  | .copy s t _ => (flag, Function.update bits t (bits s))
  | _ => (flag, bits)

/-- Next logical label after completing the sweep and reading its flag. -/
def trackSweepTarget (l : Λ) (op : TrackOp F Λ) (flag : Bool) : Λ :=
  match op with
  | .inc _ next => next flag
  | .dec _ next => next flag
  | .isZero _ next => next flag
  | .copy _ _ next => next
  | .extend _ next => next
  | _ => l

/-- Physical action that leaves the work head in place. -/
def trackStayAction (l : TrackPhase Λ) (b : TrackTapeSymbol F)
    (m : Move) : TrackPhysicalAction F Λ :=
  ⟨l, b, .stay, m⟩

/-- Available physical actions at the boundary of a register sweep. -/
noncomputable def trackBoundaryTable (P : TrackMachine F Λ) (l : Λ)
    (i : InputSymbol) (b : TrackTapeSymbol F) :
    Finset (TrackPhysicalAction F Λ) := by
  classical
  exact match P.op l with
  | .halt _ => ∅
  | .choose S => S.image (fun u => trackStayAction (.ready u) b .stay)
  | .sense next => {⟨.ready (next i).2, b, (next i).1, .stay⟩}
  | .inc _ _ => {trackStayAction (.scan l true) b .right}
  | .dec _ _ => {trackStayAction (.scan l true) b .right}
  | .isZero _ _ => {trackStayAction (.scan l true) b .right}
  | .copy _ _ _ => {trackStayAction (.scan l true) b .right}
  | .extend _ _ => {trackStayAction (.scan l true) b .right}

/-- Physical action at the last cell of a sweep. -/
def trackAtEnd (l : Λ) (op : TrackOp F Λ) (flag : Bool) :
    TrackPhysicalAction F Λ :=
  match op with
  | .extend t next =>
      trackStayAction (.growEnd next) (.row (fun u => decide (u = t))) .right
  | _ => trackStayAction (.returnTo (trackSweepTarget l op flag)) .endMark .left

/-- The finite transition table. Invalid work tags at internal phases
have no action. The only non-singleton table is a source choice. -/
noncomputable def trackPhysicalTable (P : TrackMachine F Λ) (q : TrackPhase Λ)
    (i : InputSymbol) (b : TrackTapeSymbol F) :
    Finset (TrackPhysicalAction F Λ) := by
  classical
  exact match q with
  | .bootOrigin => {trackStayAction .bootRow .origin .right}
  | .bootRow => {trackStayAction .bootEnd (.row (fun _ => false)) .right}
  | .bootEnd => {trackStayAction .bootBack .endMark .left}
  | .bootBack => {trackStayAction (.ready P.start) b .left}
  | .ready l => trackBoundaryTable P l i b
  | .scan l flag =>
      match b with
      | .row bits =>
          {trackStayAction (.scan l (trackRowStep (P.op l) flag bits).1)
            (.row (trackRowStep (P.op l) flag bits).2) .right}
      | .endMark => {trackAtEnd l (P.op l) flag}
      | _ => ∅
  | .returnTo l =>
      match b with
      | .origin => {trackStayAction (.ready l) .origin .stay}
      | .row _ => {trackStayAction (.returnTo l) b .left}
      | _ => ∅
  | .growEnd l => {trackStayAction (.returnTo l) .endMark .left}

/-- Acceptance predicate on the simulated physical control phases. -/
def trackPhysicalAccept (P : TrackMachine F Λ) : TrackPhase Λ → Bool
  | .ready l =>
      match P.op l with
      | .halt b => b
      | _ => false
  | _ => false

/-- Holzer, Theorem 6: a uniform one-work-tape implementation
of the numeric track operations. -/
noncomputable def trackCompile [Fintype F] [Fintype Λ]
    (P : TrackMachine F Λ) : Machine where
  Γ := TrackTapeSymbol F
  Q := TrackPhase Λ
  blank := .blank
  start := .bootOrigin
  transition := trackPhysicalTable P
  accept := trackPhysicalAccept P

omit [DecidableEq F] in
theorem track_accept_state (P : TrackMachine F Λ) (q : TrackPhase Λ) :
    trackPhysicalAccept P q = true ↔
      ∃ l, q = .ready l ∧ P.op l = .halt true := by
  cases q with
  | ready l =>
      cases he : P.op l <;> simp [trackPhysicalAccept, he]
  | _ => simp [trackPhysicalAccept]

theorem track_boundary_halt (P : TrackMachine F Λ) (l : Λ)
    (b : Bool) (h : P.op l = .halt b) (i : InputSymbol) (a : TrackTapeSymbol F) :
    trackPhysicalTable P (.ready l) i a = ∅ := by
  simp [trackPhysicalTable, trackBoundaryTable, h]

omit [DecidableEq F] in
private theorem track_boundary_det (P : TrackMachine F Λ)
    (hd : P.Deterministic) (l : Λ) (i : InputSymbol) (b : TrackTapeSymbol F)
    (a a' : TrackPhysicalAction F Λ)
    (ha : a ∈ trackBoundaryTable P l i b)
    (ha' : a' ∈ trackBoundaryTable P l i b) : a = a' := by
  classical
  cases he : P.op l with
  | choose S =>
      simp only [trackBoundaryTable, he] at ha ha'
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha'
      have huv := (Finset.card_le_one.mp (hd l S he)) u hu v hv
      rw [huv]
  | halt z => simp [trackBoundaryTable, he] at ha
  | sense next =>
      simp only [trackBoundaryTable, he, Finset.mem_singleton] at ha ha'
      exact ha.trans ha'.symm
  | inc t next =>
      simp only [trackBoundaryTable, he, Finset.mem_singleton] at ha ha'
      exact ha.trans ha'.symm
  | dec t next =>
      simp only [trackBoundaryTable, he, Finset.mem_singleton] at ha ha'
      exact ha.trans ha'.symm
  | isZero t next =>
      simp only [trackBoundaryTable, he, Finset.mem_singleton] at ha ha'
      exact ha.trans ha'.symm
  | copy s t next =>
      simp only [trackBoundaryTable, he, Finset.mem_singleton] at ha ha'
      exact ha.trans ha'.symm
  | extend t next =>
      simp only [trackBoundaryTable, he, Finset.mem_singleton] at ha ha'
      exact ha.trans ha'.symm

private theorem track_singleton_eq {α : Type} {x a a' : α}
    (ha : a ∈ ({x} : Finset α)) (ha' : a' ∈ ({x} : Finset α)) : a = a' := by
  rw [Finset.mem_singleton] at ha ha'
  exact ha.trans ha'.symm

theorem trackCompile_det [Fintype F] [Fintype Λ] (P : TrackMachine F Λ)
    (hd : P.Deterministic) : (trackCompile P).Deterministic := by
  classical
  intro q i b a ha a' ha'
  change a ∈ trackPhysicalTable P q i b at ha
  change a' ∈ trackPhysicalTable P q i b at ha'
  cases q with
  | ready l => exact track_boundary_det P hd l i b a a' ha ha'
  | scan l flag =>
      cases b <;> simp only [trackPhysicalTable] at ha ha' <;>
        first | exact track_singleton_eq ha ha' | (exact absurd ha (Finset.notMem_empty _))
  | returnTo l =>
      cases b <;> simp only [trackPhysicalTable] at ha ha' <;>
        first | exact track_singleton_eq ha ha' | (exact absurd ha (Finset.notMem_empty _))
  | _ =>
      simp only [trackPhysicalTable] at ha ha'
      exact track_singleton_eq ha ha'


end Agafonov.Holzer.Logspace
