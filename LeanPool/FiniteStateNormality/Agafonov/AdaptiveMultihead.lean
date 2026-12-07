/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.MultiheadFiniteWord
public import LeanPool.FiniteStateNormality.Agafonov.MultiheadGales
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Adaptive multi-head finite-state gamblers

In the adaptive model the movement of the trailing heads is part of the
symbol-dependent transition: from the current state, the symbols under the
trailing heads and the new leader symbol, the machine computes the next state
and, for each trailing head, a bit saying whether it moves. The wager at time
`n` is placed from the state before the symbols are read. This is the model
of the adaptive Schnorr-Stimm notes (adaptive two-head and three-head
gamblers); it is not the oblivious model of `MultiheadGambler`, whose head
movement ignores the input. The finite-word capital, the s-gale and the
success predicates are defined here for the adaptive model; the oblivious
gamblers embed into it with the same capital (`MultiheadAdaptiveEmbedding`).
-/

@[expose] public section



namespace Agafonov

open scoped BigOperators

universe u v

/-- An adaptive multi-head finite-state gambler with `k` trailing heads and
one leading head. -/
structure AdaptiveMultiheadGambler (α : Type u) (Q : Type v) (k : ℕ)
    [Fintype α] [Fintype Q] where
  alphabet_card : 2 ≤ Fintype.card α
  /-- State before any leader or trailing head advances. -/
  start : Q
  /-- Next state and trailing-head advance flags from the current symbols. -/
  step : Q → (Fin k → α) → α → Q × (Fin k → Bool)
  /-- Nonnegative wager on a leader letter given the current state. -/
  bet : Q → α → ℚ
  bet_nonneg : ∀ q a, 0 ≤ bet q a
  bet_sum : ∀ q, ∑ a, bet q a = 1

namespace AdaptiveMultiheadGambler

variable {α : Type u} {Q : Type v} {k : ℕ} [Fintype α] [Fintype Q]

/-- The pre-read multiplicative factor of a wager. -/
def factor (G : AdaptiveMultiheadGambler α Q k) (q : Q) (a : α) : ℝ :=
  (Fintype.card α : ℝ) * (G.bet q a : ℝ)

theorem factor_nonneg (G : AdaptiveMultiheadGambler α Q k) (q : Q) (a : α) :
    0 ≤ G.factor q a :=
  mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast G.bet_nonneg q a)

theorem sum_factor (G : AdaptiveMultiheadGambler α Q k) (q : Q) :
    ∑ a, G.factor q a = Fintype.card α := by
  have hsum : ∑ a, (G.bet q a : ℝ) = 1 := by exact_mod_cast G.bet_sum q
  unfold factor
  rw [← Finset.mul_sum, hsum, mul_one]

/-! ### Execution on a stream -/

/-- State and positions of the trailing heads after reading `n` symbols
of a stream. -/
def run (G : AdaptiveMultiheadGambler α Q k) (S : ℕ → α) :
    ℕ → Q × (Fin k → ℕ)
  | 0 => (G.start, fun _ => 0)
  | n + 1 =>
      let st := run G S n
      let r := G.step st.1 (fun i => S (st.2 i)) (S n)
      (r.1, fun i => st.2 i + (r.2 i).toNat)

/-- The betting state before reading symbol `n` of the stream. -/
def betState (G : AdaptiveMultiheadGambler α Q k) (S : ℕ → α) (n : ℕ) : Q :=
  (G.run S n).1

/-- The position of a trailing head at time `n`. -/
def position (G : AdaptiveMultiheadGambler α Q k) (S : ℕ → α) (n : ℕ)
    (i : Fin k) : ℕ :=
  (G.run S n).2 i

theorem position_le (G : AdaptiveMultiheadGambler α Q k) (S : ℕ → α)
    (n : ℕ) (i : Fin k) : G.position S n i ≤ n := by
  induction n with
  | zero => simp [position, run]
  | succ n ih =>
    have h := ih
    have hm : ((G.step (G.run S n).1 (fun i => S ((G.run S n).2 i)) (S n)).2 i).toNat ≤ 1 := by
      cases ((G.step (G.run S n).1 (fun i => S ((G.run S n).2 i)) (S n)).2 i) <;> simp
    change (G.run S n).2 i + _ ≤ n + 1
    exact (Nat.add_le_add h hm)

/-! ### Finite words -/

/-- Observation of a trailing head at position `p` while the consumed word
is `w` and the new leader symbol is `a`: the head at the leading address
reads the new symbol. -/
def observe (w : List α) (a : α) (p : ℕ) : α :=
  if h : p < w.length then w.get ⟨p, h⟩ else a

/-- Trace of the machine on a finite word. -/
structure Trace (α : Type u) (Q : Type v) (k : ℕ) where
  /-- Leader letters read in the trace so far. -/
  consumed : List α
  /-- State after the recorded steps. -/
  state : Q
  /-- Number of symbols consumed by each trailing head. -/
  pos : Fin k → ℕ
  /-- Successive multipliers of the accumulated capital. -/
  factors : List ℝ

/-- One causal transition: the wager factor uses the pre-read state. -/
def traceStep (G : AdaptiveMultiheadGambler α Q k) (t : Trace α Q k) (a : α) :
    Trace α Q k :=
  let r := G.step t.state (fun i => observe t.consumed a (t.pos i)) a
  { consumed := t.consumed ++ [a]
    state := r.1
    pos := fun i => t.pos i + (r.2 i).toNat
    factors := t.factors ++ [G.factor t.state a] }

/-- The trace after reading a word. -/
def wordTrace (G : AdaptiveMultiheadGambler α Q k) (w : List α) :
    Trace α Q k :=
  w.foldl G.traceStep { consumed := [], state := G.start, pos := fun _ => 0, factors := [] }

theorem wordTrace_snoc (G : AdaptiveMultiheadGambler α Q k) (w : List α) (a : α) :
    G.wordTrace (w ++ [a]) = G.traceStep (G.wordTrace w) a := by
  simp [wordTrace, List.foldl_append]

theorem wordTrace_consumed (G : AdaptiveMultiheadGambler α Q k) (w : List α) :
    (G.wordTrace w).consumed = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [wordTrace_snoc]
    simp [traceStep, ih]

/-- The betting state after reading exactly `w`. -/
def finiteBetState (G : AdaptiveMultiheadGambler α Q k) (w : List α) : Q :=
  (G.wordTrace w).state

/-- Factors in reading order. -/
def finiteFactors (G : AdaptiveMultiheadGambler α Q k) (w : List α) : List ℝ :=
  (G.wordTrace w).factors

/-- Normalized capital: the product of the pre-read factors. -/
def finiteNormalizedCapital (G : AdaptiveMultiheadGambler α Q k) (w : List α) : ℝ :=
  (G.finiteFactors w).prod

/-- Capital with an arbitrary initial capital. -/
def finiteCapital (G : AdaptiveMultiheadGambler α Q k) (c₀ : ℝ) (w : List α) : ℝ :=
  c₀ * G.finiteNormalizedCapital w

theorem finiteNormalizedCapital_nil (G : AdaptiveMultiheadGambler α Q k) :
    G.finiteNormalizedCapital [] = 1 := rfl

theorem finiteNormalizedCapital_snoc (G : AdaptiveMultiheadGambler α Q k)
    (w : List α) (a : α) :
    G.finiteNormalizedCapital (w ++ [a]) =
      G.finiteNormalizedCapital w * G.factor (G.finiteBetState w) a := by
  unfold finiteNormalizedCapital finiteFactors finiteBetState
  rw [wordTrace_snoc]
  simp [traceStep]

theorem finiteCapital_snoc (G : AdaptiveMultiheadGambler α Q k) (c₀ : ℝ)
    (w : List α) (a : α) :
    G.finiteCapital c₀ (w ++ [a]) =
      G.finiteCapital c₀ w * G.factor (G.finiteBetState w) a := by
  unfold finiteCapital
  rw [finiteNormalizedCapital_snoc]
  ring

theorem finiteNormalizedCapital_nonneg (G : AdaptiveMultiheadGambler α Q k)
    (w : List α) : 0 ≤ G.finiteNormalizedCapital w := by
  induction w using List.reverseRecOn with
  | nil => simp [finiteNormalizedCapital_nil]
  | append_singleton w a ih =>
    rw [finiteNormalizedCapital_snoc]
    exact mul_nonneg ih (G.factor_nonneg _ _)

theorem finiteCapital_nonneg (G : AdaptiveMultiheadGambler α Q k) {c₀ : ℝ}
    (hc : 0 ≤ c₀) (w : List α) : 0 ≤ G.finiteCapital c₀ w :=
  mul_nonneg hc (G.finiteNormalizedCapital_nonneg w)

/-- Fairness: the capitals after the next letter average to the present
capital. -/
theorem finiteCapital_fair (G : AdaptiveMultiheadGambler α Q k) (c₀ : ℝ)
    (w : List α) :
    ∑ a, G.finiteCapital c₀ (w ++ [a]) =
      (Fintype.card α : ℝ) * G.finiteCapital c₀ w := by
  simp only [finiteCapital_snoc]
  rw [← Finset.mul_sum, G.sum_factor, mul_comm]

/-- Positions of the trailing heads never exceed the number of consumed
symbols. -/
theorem wordTrace_pos_le (G : AdaptiveMultiheadGambler α Q k) (w : List α)
    (i : Fin k) : (G.wordTrace w).pos i ≤ w.length := by
  induction w using List.reverseRecOn with
  | nil => simp [wordTrace]
  | append_singleton w a ih =>
    rw [wordTrace_snoc]
    have hm : ((G.step (G.wordTrace w).state
        (fun i => observe (G.wordTrace w).consumed a ((G.wordTrace w).pos i)) a).2 i).toNat ≤ 1 :=
          by
      cases ((G.step (G.wordTrace w).state
        (fun i => observe (G.wordTrace w).consumed a ((G.wordTrace w).pos i)) a).2 i) <;> simp
    change (G.wordTrace w).pos i + _ ≤ (w ++ [a]).length
    simp only [List.length_append, List.length_singleton]
    exact Nat.add_le_add ih hm

/-! ### Agreement of the stream and the finite-word execution -/

omit [Fintype α] [Fintype Q] in
/-- A stream prefix of length `n + 1` is the prefix of length `n` followed by
the symbol `n`. -/
theorem prefixList_snoc' (S : ℕ → α) (n : ℕ) :
    prefixList S (n + 1) = prefixList S n ++ [S n] := by
  unfold prefixList
  rw [List.ofFn_succ']
  simp only [List.concat_eq_append, Fin.val_castSucc, Fin.val_last]

/-- The finite-word execution on the prefix of length `n` reproduces the
stream state and positions. -/
theorem wordTrace_prefix (G : AdaptiveMultiheadGambler α Q k) (S : ℕ → α)
    (n : ℕ) :
    (G.wordTrace (prefixList S n)).state = (G.run S n).1 ∧
      (G.wordTrace (prefixList S n)).pos = (G.run S n).2 := by
  induction n with
  | zero => simp [wordTrace, prefixList, run]
  | succ n ih =>
    obtain ⟨hq, hp⟩ := ih
    have hcons := G.wordTrace_consumed (prefixList S n)
    have hobs : (fun i => observe (G.wordTrace (prefixList S n)).consumed (S n)
        ((G.run S n).2 i)) = fun i => S ((G.run S n).2 i) := by
      funext i
      rw [hcons]
      unfold observe
      have hle : (G.run S n).2 i ≤ n := G.position_le S n i
      by_cases hlt : (G.run S n).2 i < n
      · have hlt' : (G.run S n).2 i < (prefixList S n).length := by simpa using hlt
        rw [dite_eq_left hlt']
        simp [prefixList]
      · have heq : (G.run S n).2 i = n := le_antisymm hle (not_lt.mp hlt)
        have hlt' : ¬ (G.run S n).2 i < (prefixList S n).length := by simpa using hlt
        rw [dite_eq_right hlt', heq]
    rw [prefixList_snoc', wordTrace_snoc]
    simp only [traceStep, run]
    rw [hq, hp, hobs]
    exact ⟨rfl, rfl⟩

theorem finiteBetState_prefix (G : AdaptiveMultiheadGambler α Q k) (S : ℕ → α)
    (n : ℕ) : G.finiteBetState (prefixList S n) = G.betState S n :=
  (G.wordTrace_prefix S n).1

/-! ### Gales and success -/

/-- The s-gale of an adaptive gambler. -/
noncomputable def gale (G : AdaptiveMultiheadGambler α Q k) (c₀ s : ℝ)
    (w : List α) : ℝ :=
  (Fintype.card α : ℝ) ^ ((s - 1) * (w.length : ℝ)) * G.finiteCapital c₀ w

theorem gale_nonneg (G : AdaptiveMultiheadGambler α Q k) {c₀ : ℝ}
    (hc : 0 ≤ c₀) (s : ℝ) (w : List α) : 0 ≤ G.gale c₀ s w := by
  have hA : (0 : ℝ) < Fintype.card α := by
    have := G.alphabet_card
    exact_mod_cast (by omega : 0 < Fintype.card α)
  exact mul_nonneg (Real.rpow_nonneg hA.le _) (G.finiteCapital_nonneg hc w)

end AdaptiveMultiheadGambler

end Agafonov
