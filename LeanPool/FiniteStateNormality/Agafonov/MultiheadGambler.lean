/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.SchnorrStimm

/-!
# The causal machine interface of arXiv:2509.22912v2

`k` counts trailing heads, so this is the paper's `(k + 1)`-head model.
The reading vector is written as a trailing vector plus the leading symbol.
The positional transition is data-independent, and the betting-state transition
cannot inspect the positional state. The latter is the precise Definition 3.1
factorization, rather than a more permissive multi-head automaton model.

The capital is normalized to one at time zero. `capital` restores the arbitrary
nonnegative initial capital. No multi-head hierarchy or preservation theorem is
asserted here.
-/

@[expose] public section



namespace Agafonov
open scoped BigOperators
noncomputable section

/-- A finite-state gambler with one leader and a fixed number of trailing heads. -/
structure MultiheadGambler (α : Type u) (T : Type v) (Q : Type w) (k : ℕ)
    [Fintype α] [Fintype T] [Fintype Q] where
  alphabet_card : 2 ≤ Fintype.card α
  /-- Update the position-control state independently of the input letters. -/
  nextPosition : T → T
  /-- Update the wager state using trailing symbols and the leader symbol. -/
  nextBet : Q → (Fin k → α) → α → Q
  /-- Choose trailing-head advances from the position-control state. -/
  move : T → Fin k → Bool
  /-- Nonnegative wager for a leader symbol in the current wager state. -/
  bet : Q → α → ℚ
  bet_nonneg : ∀ q a, 0 ≤ bet q a
  bet_sum : ∀ q, ∑ a, bet q a = 1
  /-- Initial state governing head movement. -/
  startPosition : T
  /-- Initial state governing bets. -/
  startBet : Q
  /-- Capital before the first wager. -/
  initialCapital : ℝ
  initialCapital_nonneg : 0 ≤ initialCapital

namespace MultiheadGambler
variable {α : Type u} {T : Type v} {Q : Type w} {k : ℕ}
variable [Fintype α] [Fintype T] [Fintype Q]

/-- The positional state has no input argument. -/
def positionState (G : MultiheadGambler α T Q k) : ℕ → T
  | 0 => G.startPosition
  | n + 1 => G.nextPosition (G.positionState n)

/-- Positions before step `n`; the leading head is at position `n`. -/
def position (G : MultiheadGambler α T Q k) : ℕ → Fin k → ℕ
  | 0, _ => 0
  | n + 1, i => G.position n i + (G.move (G.positionState n) i).toNat

theorem position_step (G : MultiheadGambler α T Q k) (n : ℕ) (i : Fin k) :
    G.position (n + 1) i = G.position n i ∨
      G.position (n + 1) i = G.position n i + 1 := by
  cases h : G.move (G.positionState n) i <;> simp [position, h]

theorem position_le (G : MultiheadGambler α T Q k) (n : ℕ) (i : Fin k) :
    G.position n i ≤ n := by
  induction n with
  | zero => simp [position]
  | succ n ih =>
    rcases G.position_step n i with h | h <;> omega

theorem position_mono (G : MultiheadGambler α T Q k) (i : Fin k) :
    Monotone (fun n => G.position n i) := by
  apply monotone_nat_of_le_succ
  intro n
  rcases G.position_step n i with h | h <;> omega

/-- `betState x n` is available before the leading head reads `x n`. -/
def betState (G : MultiheadGambler α T Q k) (x : ℕ → α) : ℕ → Q
  | 0 => G.startBet
  | n + 1 => G.nextBet (G.betState x n) (fun i => x (G.position n i)) (x n)

/-- No current or future symbol influences the wager at step `n`. -/
theorem betState_congr_prefix (G : MultiheadGambler α T Q k) (x y : ℕ → α)
    (n : ℕ) (h : ∀ m < n, x m = y m) : G.betState x n = G.betState y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hq := ih (fun m hm => h m (by omega))
    have ht : (fun i => x (G.position n i)) = (fun i => y (G.position n i)) := by
      funext i
      exact h _ (by have := G.position_le n i; omega)
    simp only [betState, hq, ht, h n (by omega)]

/-- Capital multiplier for the given wager under the fair uniform letter law. -/
def factor (G : MultiheadGambler α T Q k) (q : Q) (a : α) : ℝ :=
  Fintype.card α * (G.bet q a : ℝ)

theorem factor_nonneg (G : MultiheadGambler α T Q k) (q : Q) (a : α) :
    0 ≤ G.factor q a := by
  exact mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast G.bet_nonneg q a)

theorem factor_fair (G : MultiheadGambler α T Q k) (q : Q) :
    ∑ a, G.factor q a = (Fintype.card α : ℝ) := by
  have h : (∑ a, (G.bet q a : ℝ)) = 1 := by exact_mod_cast G.bet_sum q
  simp only [factor, ← Finset.mul_sum, h, mul_one]

/-- Capital relative to a unit initial stake after reading a prefix. -/
def normalizedCapital (G : MultiheadGambler α T Q k) (x : ℕ → α) : ℕ → ℝ
  | 0 => 1
  | n + 1 => G.normalizedCapital x n * G.factor (G.betState x n) (x n)

/-- Actual capital after reading a prefix, scaled by the initial stake. -/
def capital (G : MultiheadGambler α T Q k) (x : ℕ → α) (n : ℕ) : ℝ :=
  G.initialCapital * G.normalizedCapital x n

theorem normalizedCapital_nonneg (G : MultiheadGambler α T Q k) (x : ℕ → α)
    (n : ℕ) : 0 ≤ G.normalizedCapital x n := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih => exact mul_nonneg ih (G.factor_nonneg _ _)

theorem capital_nonneg (G : MultiheadGambler α T Q k) (x : ℕ → α) (n : ℕ) :
    0 ≤ G.capital x n := mul_nonneg G.initialCapital_nonneg (G.normalizedCapital_nonneg x n)

theorem normalizedCapital_congr_prefix (G : MultiheadGambler α T Q k) (x y : ℕ → α)
    (n : ℕ) (h : ∀ m < n, x m = y m) :
    G.normalizedCapital x n = G.normalizedCapital y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : ∀ m < n, x m = y m := fun m hm => h m (by omega)
    simp only [normalizedCapital, ih hp, G.betState_congr_prefix x y n hp, h n (by omega)]

/-- An alternative next symbol with all earlier symbols unchanged. -/
def withNext (x : ℕ → α) (n : ℕ) (a : α) : ℕ → α :=
  fun m => if m = n then a else x m

theorem normalizedCapital_fair_next (G : MultiheadGambler α T Q k)
    (x : ℕ → α) (n : ℕ) :
    (∑ a, G.normalizedCapital (withNext x n a) (n + 1)) =
      (Fintype.card α : ℝ) * G.normalizedCapital x n := by
  have hp (a : α) : ∀ m < n, withNext x n a m = x m := by
    intro m hm
    simp [withNext, Nat.ne_of_lt hm]
  simp only [normalizedCapital]
  simp_rw [G.normalizedCapital_congr_prefix _ x n (hp _),
    G.betState_congr_prefix _ x n (hp _)]
  simp only [withNext, ↓reduceIte, ← Finset.mul_sum, G.factor_fair]
  exact mul_comm _ _

/-- Add an ignored stationary head. This is a literal inclusion of machine models. -/
def addHead (G : MultiheadGambler α T Q k) : MultiheadGambler α T Q (k + 1) where
  alphabet_card := G.alphabet_card
  nextPosition := G.nextPosition
  nextBet q v a := G.nextBet q (fun i => v i.succ) a
  move t := Fin.cases false (G.move t)
  bet := G.bet
  bet_nonneg := G.bet_nonneg
  bet_sum := G.bet_sum
  startPosition := G.startPosition
  startBet := G.startBet
  initialCapital := G.initialCapital
  initialCapital_nonneg := G.initialCapital_nonneg

theorem addHead_positionState (G : MultiheadGambler α T Q k) (n : ℕ) :
    G.addHead.positionState n = G.positionState n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G.nextPosition (G.addHead.positionState n) = G.nextPosition (G.positionState n)
    rw [ih]

theorem addHead_position (G : MultiheadGambler α T Q k) (n : ℕ) (i : Fin k) :
    G.addHead.position n i.succ = G.position n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G.addHead.position n i.succ + (G.move (G.addHead.positionState n) i).toNat =
      G.position n i + (G.move (G.positionState n) i).toNat
    rw [ih, G.addHead_positionState]

theorem addHead_betState (G : MultiheadGambler α T Q k) (x : ℕ → α) (n : ℕ) :
    G.addHead.betState x n = G.betState x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G.nextBet (G.addHead.betState x n) (fun i => x (G.addHead.position n i.succ)) (x n) =
      G.nextBet (G.betState x n) (fun i => x (G.position n i)) (x n)
    simp only [ih, G.addHead_position]

theorem addHead_normalizedCapital (G : MultiheadGambler α T Q k)
    (x : ℕ → α) (n : ℕ) : G.addHead.normalizedCapital x n = G.normalizedCapital x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change G.addHead.normalizedCapital x n * G.factor (G.addHead.betState x n) (x n) =
      G.normalizedCapital x n * G.factor (G.betState x n) (x n)
    rw [ih, G.addHead_betState]

/-- A one-head paper machine induces an existing fair nonnegative gambler. -/
def toOneHead (G : MultiheadGambler α T Q 0) : NonnegativeGambler α Q where
  step q a := G.nextBet q Fin.elim0 a
  start := G.startBet
  factor := G.factor
  factor_nonneg := G.factor_nonneg
  fair := G.factor_fair

theorem oneHead_betState (G : MultiheadGambler α T Q 0) (x : ℕ → α) (n : ℕ) :
    G.betState x n = G.toOneHead.run G.toOneHead.start (prefixList x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [betState, ih, prefix_add]
    simp only [NonnegativeGambler.run, List.foldl_append]
    have he : (fun i : Fin 0 => x (G.position n i)) = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    simp [prefixList, toOneHead, he]

theorem oneHead_normalizedCapital (G : MultiheadGambler α T Q 0) (x : ℕ → α) (n : ℕ) :
    G.normalizedCapital x n =
      G.toOneHead.capital G.toOneHead.start (prefixList x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [normalizedCapital, ih, G.toOneHead.capital_prefix_succ, G.oneHead_betState]
    rfl

/-- Exact reuse of the already checked one-head Schnorr–Stimm theorem.
This does not claim a dichotomy for machines with trailing heads. -/
theorem oneHead_schnorr_stimm {b : ℕ} (G : MultiheadGambler (Fin b) T Q 0)
    (x : ℕ → Fin b) (hx : IsNormal x) :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → G.normalizedCapital x n = G.normalizedCapital x (n + 1)) ∨
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      G.normalizedCapital x n ≤ r ^ n) := by
  simpa only [G.oneHead_normalizedCapital] using
    G.toOneHead.schnorr_stimm_dichotomy (by simpa using G.alphabet_card) x hx

end MultiheadGambler
end
end Agafonov
