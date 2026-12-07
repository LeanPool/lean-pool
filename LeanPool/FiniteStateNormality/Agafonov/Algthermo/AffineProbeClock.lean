/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.AffineGambling
public import LeanPool.FiniteStateNormality.Agafonov.MultiheadGamblerReindex

/-!
# Affine Probe Clock
-/

@[expose] public section

namespace Agafonov.Algthermo

open Multihead
open scoped BigOperators

noncomputable section

/-- A finite autonomous clock with a transient followed by a cycle.
Each probe advances in an initial interval of each cycle. -/
structure AffineProbeSchedule (k : ℕ) where
  /-- Number of clock ticks before periodic motion begins. -/
  warmup : ℕ
  /-- Positive length of each periodic cycle. -/
  period : ℕ
  period_pos : 0 < period
  /-- Initial advance count for each trailing head. -/
  offset : Fin k → ℕ
  offset_le : ∀ i, offset i ≤ warmup
  /-- Advances of each trailing head during a period. -/
  stride : Fin k → ℕ
  stride_le : ∀ i, stride i ≤ period

namespace AffineProbeSchedule

variable {k : ℕ} (S : AffineProbeSchedule k)

/-- Clock states for the initial segment and periodic cycle. -/
abbrev Clock := Fin (S.warmup + S.period)

/-- Advance the clock and return to the cycle start after its final tick. -/
def clockNext (s : S.Clock) : S.Clock :=
  if h : s.val + 1 < S.warmup + S.period then ⟨s.val + 1, h⟩
  else ⟨S.warmup, by have := S.period_pos; omega⟩

private theorem clockNext_val (s : S.Clock) :
    (S.clockNext s).val =
      if s.val + 1 < S.warmup + S.period then s.val + 1 else S.warmup := by
  by_cases h : s.val + 1 < S.warmup + S.period
  · simp [clockNext, h]
  · simp [clockNext, h]

/-- Whether a given trailing head advances at the current clock tick. -/
def move (s : S.Clock) (i : Fin k) : Bool :=
  if s.val < S.warmup then decide (s.val < S.offset i)
  else decide (s.val - S.warmup < S.stride i)

/-- The betting control contains an independent copy of the clock;
the transition can use that copy but never controls probe movement. -/
def machine {b : ℕ} (hb : 2 ≤ b) {R : Type*} [Fintype R]
    (initial : R)
    (advance : S.Clock → R → (Fin k → Fin b) → Fin b → R)
    (weights : S.Clock → R → Fin b → ℚ)
    (hnonneg : ∀ s r a, 0 ≤ weights s r a)
    (hfair : ∀ s r, ∑ a, weights s r a = 1) :
    MultiheadGambler (Fin b) S.Clock (S.Clock × R) k where
  alphabet_card := by simpa only [Fintype.card_fin] using hb
  nextPosition := S.clockNext
  nextBet q obs a := (S.clockNext q.1, advance q.1 q.2 obs a)
  move := S.move
  bet q a := weights q.1 q.2 a
  bet_nonneg q a := hnonneg q.1 q.2 a
  bet_sum q := hfair q.1 q.2
  startPosition := ⟨0, by have := S.period_pos; omega⟩
  startBet := (⟨0, by have := S.period_pos; omega⟩, initial)
  initialCapital := 1
  initialCapital_nonneg := zero_le_one

private theorem min_advance (u c : ℕ) :
    min u c + (decide (u < c)).toNat = min (u + 1) c := by
  by_cases h : u < c
  · rw [Nat.min_eq_left h.le, Nat.min_eq_left (by omega : u + 1 ≤ c)]
    simp only [h, decide_true, Bool.toNat_true]
  · have hc : c ≤ u := Nat.le_of_not_gt h
    rw [Nat.min_eq_right hc, Nat.min_eq_right (by omega : c ≤ u + 1)]
    simp only [h, decide_false, Bool.toNat_false, Nat.add_zero]

section Machine

variable {b : ℕ} (hb : 2 ≤ b) {R : Type*} [Fintype R]
variable (initial : R)
variable (advance : S.Clock → R → (Fin k → Fin b) → Fin b → R)
variable (weights : S.Clock → R → Fin b → ℚ)
variable (hnonneg : ∀ s r a, 0 ≤ weights s r a)
variable (hfair : ∀ s r, ∑ a, weights s r a = 1)

/-- The betting clock is synchronized even on inputs that do not
satisfy any statistical assumption. -/
theorem betClock_eq (x : ℕ → Fin b) (n : ℕ) :
    ((S.machine hb initial advance weights hnonneg hfair).betState x n).1 =
      (S.machine hb initial advance weights hnonneg hfair).positionState n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change S.clockNext ((S.machine hb initial advance weights hnonneg hfair).betState x n).1 =
        S.clockNext ((S.machine hb initial advance weights hnonneg hfair).positionState n)
      rw [ih]

/-- The transient places every probe at its stipulated initial cell. -/
theorem initial_clock_positions (n : ℕ) (hn : n ≤ S.warmup) :
    ((S.machine hb initial advance weights hnonneg hfair).positionState n).val = n ∧
      ∀ i, (S.machine hb initial advance weights hnonneg hfair).position n i =
        min n (S.offset i) := by
  induction n with
  | zero =>
      refine ⟨rfl, ?_⟩
      intro i
      change 0 = min 0 (S.offset i)
      simp
  | succ n ih =>
      obtain ⟨ht, hp⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · change (S.clockNext ((S.machine hb initial advance weights hnonneg hfair).positionState
        n)).val = n + 1
        have hstep : n + 1 < S.warmup + S.period := by
          have := S.period_pos
          omega
        rw [S.clockNext_val, ht, ite_eq_left hstep]
      · intro i
        change (S.machine hb initial advance weights hnonneg hfair).position n i +
          (S.move ((S.machine hb initial advance weights hnonneg hfair).positionState n)
            i).toNat = _
        rw [hp i, move, ht, ite_eq_left (by omega : n < S.warmup)]
        exact min_advance n (S.offset i)

private theorem phase_from (n u : ℕ)
    (hs : ((S.machine hb initial advance weights hnonneg hfair).positionState n).val =
      S.warmup) (hu : u < S.period) :
    ((S.machine hb initial advance weights hnonneg hfair).positionState (n + u)).val = S.warmup +
      u ∧
      ∀ i, (S.machine hb initial advance weights hnonneg hfair).position (n + u) i =
        (S.machine hb initial advance weights hnonneg hfair).position n i + min u (S.stride i) := by
  induction u with
  | zero =>
      constructor
      · simpa only [Nat.add_zero] using hs
      · intro i
        simp
  | succ u ih =>
      obtain ⟨ht, hp⟩ := ih (by omega)
      refine ⟨?_, ?_⟩
      · change (S.clockNext ((S.machine hb initial advance weights hnonneg hfair).positionState
        (n + u))).val = S.warmup + u + 1
        have hstep : S.warmup + u + 1 < S.warmup + S.period := by omega
        rw [S.clockNext_val, ht, ite_eq_left hstep]
      · intro i
        change (S.machine hb initial advance weights hnonneg hfair).position (n + u) i +
          (S.move ((S.machine hb initial advance weights hnonneg hfair).positionState (n +
            u)) i).toNat =
          (S.machine hb initial advance weights hnonneg hfair).position n i + min (u +
            1) (S.stride i)
        rw [hp i, move, ht, ite_eq_right (by omega : ¬ S.warmup + u < S.warmup)]
        rw [show S.warmup + u - S.warmup = u by omega, Nat.add_assoc, min_advance]

private theorem cycle_return (n : ℕ)
    (hs : ((S.machine hb initial advance weights hnonneg hfair).positionState n).val = S.warmup) :
    ((S.machine hb initial advance weights hnonneg hfair).positionState (n + S.period)).val =
      S.warmup ∧
      ∀ i, (S.machine hb initial advance weights hnonneg hfair).position (n + S.period) i =
        (S.machine hb initial advance weights hnonneg hfair).position n i + S.stride i := by
  let u := S.period - 1
  have hu : u < S.period := by
    dsimp [u]
    have := S.period_pos
    omega
  have he : u + 1 = S.period := by
    dsimp [u]
    have := S.period_pos
    omega
  obtain ⟨ht, hp⟩ := phase_from S hb initial advance weights hnonneg hfair n u hs hu
  have E : n + S.period = n + u + 1 := by omega
  rw [E]
  refine ⟨?_, ?_⟩
  · change (S.clockNext ((S.machine hb initial advance weights hnonneg hfair).positionState (n +
    u))).val = S.warmup
    have hstep : ¬ S.warmup + u + 1 < S.warmup + S.period := by omega
    rw [S.clockNext_val, ht, ite_eq_right hstep]
  · intro i
    change (S.machine hb initial advance weights hnonneg hfair).position (n + u) i +
      (S.move ((S.machine hb initial advance weights hnonneg hfair).positionState (n +
        u)) i).toNat =
      (S.machine hb initial advance weights hnonneg hfair).position n i + S.stride i
    rw [hp i, move, ht, ite_eq_right (by omega : ¬ S.warmup + u < S.warmup)]
    rw [show S.warmup + u - S.warmup = u by omega,
      Nat.add_assoc, min_advance, he, Nat.min_eq_right (S.stride_le i)]

/-- The start of the v-th cycle has the exact affine probe addresses. -/
theorem cycle_boundary (v : ℕ) :
    ((S.machine hb initial advance weights hnonneg hfair).positionState (S.warmup +
      v * S.period)).val = S.warmup ∧
      ∀ i, (S.machine hb initial advance weights hnonneg hfair).position (S.warmup +
        v * S.period) i =
        S.offset i + v * S.stride i := by
  induction v with
  | zero =>
      obtain ⟨ht, hp⟩ := S.initial_clock_positions hb initial advance weights
        hnonneg hfair S.warmup le_rfl
      constructor
      · simpa only [Nat.zero_mul, Nat.add_zero] using ht
      · intro i
        simpa only [Nat.zero_mul, Nat.add_zero, Nat.min_eq_right (S.offset_le i)] using hp i
  | succ v ih =>
      have H := cycle_return S hb initial advance weights hnonneg hfair
        (S.warmup + v * S.period) ih.1
      have E : S.warmup + (v + 1) * S.period =
          S.warmup + v * S.period + S.period := by ring
      rw [E]
      refine ⟨H.1, ?_⟩
      intro i
      rw [H.2 i, ih.2 i]
      ring

/-- Every intra-cycle read has an exact address before the step,
not just an eventual speed or an address after the step. -/
theorem cycle_phase (v u : ℕ) (hu : u < S.period) :
    ((S.machine hb initial advance weights hnonneg hfair).positionState (S.warmup + v * S.period +
      u)).val = S.warmup + u ∧
      ∀ i, (S.machine hb initial advance weights hnonneg hfair).position (S.warmup +
        v * S.period + u) i =
        S.offset i + v * S.stride i + min u (S.stride i) := by
  have B := S.cycle_boundary hb initial advance weights hnonneg hfair v
  have H := phase_from S hb initial advance weights hnonneg hfair
    (S.warmup + v * S.period) u B.1 hu
  refine ⟨H.1, ?_⟩
  intro i
  rw [H.2 i, B.2 i]

end Machine

/-- A rectangular probe buffer; each entry is overwritten at its
assigned read phase. Outside those phases it is unchanged. -/
abbrev ProbeBuffer (b k d : ℕ) := Fin k → Fin d → Fin b

/-- Update the observation buffer and auxiliary memory for one leader read. -/
def captureStep {b d : ℕ} {R : Type*}
    (advance : S.Clock → (ProbeBuffer b k d × R) →
      (Fin k → Fin b) → Fin b → R)
    (s : S.Clock) (m : ProbeBuffer b k d × R)
    (obs : Fin k → Fin b) (a : Fin b) : ProbeBuffer b k d × R :=
  (fun i j => if s.val = S.warmup + j.val then obs i else m.1 i j,
    advance s m obs a)

/-- Build a finite-state machine that captures observations and updates its wagers. -/
def captureMachine {b d : ℕ} (hb : 2 ≤ b) {R : Type*} [Fintype R]
    (initial : ProbeBuffer b k d × R)
    (advance : S.Clock → (ProbeBuffer b k d × R) →
      (Fin k → Fin b) → Fin b → R)
    (weights : S.Clock → (ProbeBuffer b k d × R) → Fin b → ℚ)
    (hnonneg : ∀ s r a, 0 ≤ weights s r a)
    (hfair : ∀ s r, ∑ a, weights s r a = 1) :
    MultiheadGambler (Fin b) S.Clock (S.Clock × (ProbeBuffer b k d × R)) k :=
  S.machine hb initial (S.captureStep advance) weights hnonneg hfair

section Capture

variable {b d : ℕ} (hb : 2 ≤ b) {R : Type*} [Fintype R]
variable (initial : ProbeBuffer b k d × R)
variable (advance : S.Clock → (ProbeBuffer b k d × R) →
  (Fin k → Fin b) → Fin b → R)
variable (weights : S.Clock → (ProbeBuffer b k d × R) → Fin b → ℚ)
variable (hnonneg : ∀ s r a, 0 ≤ weights s r a)
variable (hfair : ∀ s r, ∑ a, weights s r a = 1)

/-- At phase u, exactly the already captured entries are known to
agree with this cycle's probe words; entries from previous cycles
are not assumed correct before they have been overwritten. -/
theorem capture_correct (hstride : ∀ i, d ≤ S.stride i)
    (x : ℕ → Fin b) (v u : ℕ) (hu : u < S.period) :
    ∀ (i : Fin k) (j : Fin d), j.val < u →
      ((S.captureMachine hb initial advance weights hnonneg hfair).betState x (S.warmup +
        v * S.period + u)).2.1 i j =
        x (S.offset i + v * S.stride i + j.val) := by
  induction u with
  | zero =>
      intro i j hj
      omega
  | succ u ih =>
      intro i j hj
      have hu' : u < S.period := by omega
      have H : ((S.captureMachine hb initial advance weights hnonneg hfair).positionState
        (S.warmup + v * S.period + u)).val =
          S.warmup + u ∧
          ∀ i, (S.captureMachine hb initial advance weights hnonneg hfair).position (S.warmup +
            v * S.period + u) i =
            S.offset i + v * S.stride i + min u (S.stride i) :=
        S.cycle_phase hb initial (S.captureStep advance) weights hnonneg hfair v u hu'
      have ht : ((S.captureMachine hb initial advance weights hnonneg hfair).betState x
        (S.warmup + v * S.period + u)).1.val =
          S.warmup + u := by
        calc
          _ = ((S.captureMachine hb initial advance weights hnonneg hfair).positionState
            (S.warmup + v * S.period + u)).val :=
            congrArg Fin.val (S.betClock_eq hb initial (S.captureStep advance)
              weights hnonneg hfair x (S.warmup + v * S.period + u))
          _ = _ := H.1
      change (if ((S.captureMachine hb initial advance weights hnonneg hfair).betState x
        (S.warmup + v * S.period + u)).1.val =
          S.warmup + j.val then
        x ((S.captureMachine hb initial advance weights hnonneg hfair).position (S.warmup +
          v * S.period + u) i)
        else ((S.captureMachine hb initial advance weights hnonneg hfair).betState x (S.warmup +
          v * S.period + u)).2.1 i j) = _
      rw [ht]
      by_cases hj' : j.val = u
      · have hs : u ≤ S.stride i := by
          have := hstride i
          have := j.isLt
          omega
        have heq : S.warmup + u = S.warmup + j.val := by omega
        rw [ite_eq_left heq, H.2 i, Nat.min_eq_left hs, hj']
      · have hne : S.warmup + u ≠ S.warmup + j.val := by omega
        rw [ite_eq_right hne]
        exact ih hu' i j (by omega)

/-- The entire context is available before the first target wager
at phase d and remains frozen until the end of the cycle. -/
theorem captured_window (hstride : ∀ i, d ≤ S.stride i)
    (x : ℕ → Fin b) (v u : ℕ) (hdu : d ≤ u) (hu : u < S.period) :
    ((S.captureMachine hb initial advance weights hnonneg hfair).betState x (S.warmup +
      v * S.period + u)).2.1 =
      fun i j => x (S.offset i + v * S.stride i + j.val) := by
  funext i j
  exact S.capture_correct hb initial advance weights hnonneg hfair
    hstride x v u hu i j (j.isLt.trans_le hdu)

end Capture
end AffineProbeSchedule
end
end Agafonov.Algthermo
