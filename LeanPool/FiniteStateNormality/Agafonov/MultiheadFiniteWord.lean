/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.MultiheadGambler
public import Mathlib.Tactic.Ring

/-!
# Finite-word capital for Multi-Head Finite-State Dimension

Huang, Li, Lutz, and Lutz, arXiv:2509.22912v2,
Definitions 3.1 and 4.1.

A gambler has k trailing heads and one leading head. The current wager
is made using the betting state before reading the leading letter.
When a trailing head coincides with the leading head, its observation
is the current letter, but this observation affects only the *next*
betting state. The positional dynamics are input independent.

The finite trace records the consumed prefix, the current betting
state, and the list of fair capital factors. Its capital starts from
an independent, explicitly supplied initial amount c0; the gambler's
stored initial amount is used only in the stream comparison theorem.
-/

@[expose] public section



namespace Agafonov
namespace MultiheadGambler

open scoped BigOperators

variable {α : Type u} {T : Type v} {Q : Type w} {k : ℕ}
variable [Fintype α] [Fintype T] [Fintype Q]

/-- The current trailing-head observation at the next step. A head
at the leading address reads the newly supplied letter, without
affecting the bet that has already been placed (Definition 3.1). -/
def wordObservation (G : MultiheadGambler α T Q k)
    (w : List α) (a : α) (i : Fin k) : α :=
  if h : G.position w.length i < w.length then
    w.get ⟨G.position w.length i, h⟩
  else a

/-- One causal trace step: advance the consumed prefix, update the
betting state after seeing the letter, and append the *pre-read*
wager factor (Definition 4.1). -/
def wordStep (G : MultiheadGambler α T Q k)
    (st : List α × (Q × List ℝ)) (a : α) :
    List α × (Q × List ℝ) :=
  (st.1 ++ [a],
    (G.nextBet st.2.1 (fun i => G.wordObservation st.1 a i) a,
      st.2.2 ++ [G.factor st.2.1 a]))

/-- The complete finite trace; its factor list is in reading order. -/
def wordTrace (G : MultiheadGambler α T Q k)
    (w : List α) : List α × (Q × List ℝ) :=
  w.foldl G.wordStep ([], (G.startBet, []))

/-- Appending a letter performs exactly one trace transition. -/
theorem wordTrace_snoc (G : MultiheadGambler α T Q k)
    (w : List α) (a : α) :
    G.wordTrace (w ++ [a]) = G.wordStep (G.wordTrace w) a := by
  simp [wordTrace, List.foldl_append]

/-- The trace remembers exactly the supplied finite word. -/
theorem wordTrace_letters (G : MultiheadGambler α T Q k)
    (w : List α) : (G.wordTrace w).1 = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [G.wordTrace_snoc]
      change (G.wordTrace w).1 ++ [a] = w ++ [a]
      rw [ih]

/-- Betting state after reading precisely the letters of a finite word. -/
def finiteBetState (G : MultiheadGambler α T Q k) (w : List α) : Q :=
  (G.wordTrace w).2.1

/-- The fair factors, evaluated at the betting states *before* reading
the respective letters. -/
def finiteFactors (G : MultiheadGambler α T Q k) (w : List α) : List ℝ :=
  (G.wordTrace w).2.2

theorem finiteBetState_nil (G : MultiheadGambler α T Q k) :
    G.finiteBetState [] = G.startBet := rfl

theorem finiteFactors_nil (G : MultiheadGambler α T Q k) :
    G.finiteFactors [] = [] := rfl

/-- The next state is updated after the wager, using the full current
tuple of observations. -/
theorem finiteBetState_snoc (G : MultiheadGambler α T Q k)
    (w : List α) (a : α) :
    G.finiteBetState (w ++ [a]) =
      G.nextBet (G.finiteBetState w)
        (fun i => G.wordObservation w a i) a := by
  simp [finiteBetState, wordTrace_snoc, wordStep, wordTrace_letters]

/-- The new factor uses the old, pre-read betting state. -/
theorem finiteFactors_snoc (G : MultiheadGambler α T Q k)
    (w : List α) (a : α) :
    G.finiteFactors (w ++ [a]) =
      G.finiteFactors w ++ [G.factor (G.finiteBetState w) a] := by
  simp [finiteFactors, finiteBetState, wordTrace_snoc, wordStep]

/-- Exactly one wager is placed per leading-head letter. -/
theorem finiteFactors_length (G : MultiheadGambler α T Q k)
    (w : List α) : (G.finiteFactors w).length = w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [G.finiteFactors_snoc]
      simp [ih]

/-- The Definition 4.1 product with unit initial capital. -/
def finiteNormalizedCapital (G : MultiheadGambler α T Q k)
    (w : List α) : ℝ :=
  (G.finiteFactors w).prod

/-- Definition 4.1 with a separate initial capital, independent of
the initial capital stored in the stream-oriented gambler. -/
def finiteCapital (G : MultiheadGambler α T Q k)
    (c0 : ℝ) (w : List α) : ℝ :=
  c0 * G.finiteNormalizedCapital w

/-- The product presentation of the normalized capital is literal. -/
theorem finiteNormalizedCapital_product (G : MultiheadGambler α T Q k)
    (w : List α) :
    G.finiteNormalizedCapital w = (G.finiteFactors w).prod := rfl

theorem finiteNormalizedCapital_nil (G : MultiheadGambler α T Q k) :
    G.finiteNormalizedCapital [] = 1 := rfl

theorem finiteCapital_nil (G : MultiheadGambler α T Q k) (c0 : ℝ) :
    G.finiteCapital c0 [] = c0 := by
  simp [finiteCapital, finiteNormalizedCapital_nil]

/-- The product presentation satisfies the recursive Definition 4.1
capital equation, with the correct pre-read betting state. -/
theorem finiteNormalizedCapital_snoc (G : MultiheadGambler α T Q k)
    (w : List α) (a : α) :
    G.finiteNormalizedCapital (w ++ [a]) =
      G.finiteNormalizedCapital w * G.factor (G.finiteBetState w) a := by
  simp [finiteNormalizedCapital, G.finiteFactors_snoc, List.prod_append]

/-- The recursive and product capital presentations agree, for every
initial capital, including zero. -/
theorem finiteCapital_snoc (G : MultiheadGambler α T Q k)
    (c0 : ℝ) (w : List α) (a : α) :
    G.finiteCapital c0 (w ++ [a]) =
      G.finiteCapital c0 w * G.factor (G.finiteBetState w) a := by
  rw [finiteCapital, G.finiteNormalizedCapital_snoc]
  change c0 * (G.finiteNormalizedCapital w *
    G.factor (G.finiteBetState w) a) =
      (c0 * G.finiteNormalizedCapital w) *
        G.factor (G.finiteBetState w) a
  rw [mul_assoc]

/-- The finite-word martingale fairness identity of Definition 4.1. -/
theorem finiteCapital_fair (G : MultiheadGambler α T Q k)
    (c0 : ℝ) (w : List α) :
    (∑ a : α, G.finiteCapital c0 (w ++ [a])) =
      (Fintype.card α : ℝ) * G.finiteCapital c0 w := by
  calc
    (∑ a : α, G.finiteCapital c0 (w ++ [a])) =
        ∑ a : α, (G.finiteCapital c0 w *
          G.factor (G.finiteBetState w) a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [G.finiteCapital_snoc]
    _ = G.finiteCapital c0 w *
          ∑ a : α, G.factor (G.finiteBetState w) a := by
      rw [Finset.mul_sum]
    _ = (Fintype.card α : ℝ) * G.finiteCapital c0 w := by
      rw [G.factor_fair]
      ring

/-- Product capital is nonnegative, including zero-probability bets. -/
theorem finiteNormalizedCapital_nonneg (G : MultiheadGambler α T Q k)
    (w : List α) : 0 ≤ G.finiteNormalizedCapital w := by
  induction w using List.reverseRecOn with
  | nil => simp [finiteNormalizedCapital_nil]
  | append_singleton w a ih =>
      rw [G.finiteNormalizedCapital_snoc]
      exact mul_nonneg ih (G.factor_nonneg _ _)

/-- Initial nonnegativity is the only extra hypothesis needed for
nonnegative finite-word capital. -/
theorem finiteCapital_nonneg (G : MultiheadGambler α T Q k)
    (c0 : ℝ) (hc0 : 0 ≤ c0) (w : List α) :
    0 ≤ G.finiteCapital c0 w :=
  mul_nonneg hc0 (G.finiteNormalizedCapital_nonneg w)

/-- Zero initial capital makes every finite-word capital zero. -/
theorem finiteCapital_zero (G : MultiheadGambler α T Q k)
    (w : List α) : G.finiteCapital 0 w = 0 := by
  simp [finiteCapital]

/-- Once capital becomes zero, no continuation restores it. -/
theorem finiteCapital_zero_continuation (G : MultiheadGambler α T Q k)
    (c0 : ℝ) (w v : List α) (h : G.finiteCapital c0 w = 0) :
    G.finiteCapital c0 (w ++ v) = 0 := by
  induction v using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton v a ih =>
      rw [← List.append_assoc, G.finiteCapital_snoc, ih, zero_mul]

/-- Scaling initial capital scales all word capitals; no division is
used, so the formula includes the zero-capital case. -/
theorem finiteCapital_scale (G : MultiheadGambler α T Q k)
    (c c0 : ℝ) (w : List α) :
    G.finiteCapital (c * c0) w = c * G.finiteCapital c0 w := by
  simp only [finiteCapital]
  ring

/-- Convert a finite indexed word to the canonical list representation. -/
def finiteWordFromFin {n : ℕ} (w : Fin n → α) : List α := List.ofFn w

/-- Convert a list to its length-indexed representation. -/
def finiteWordToFin (w : List α) : Fin w.length → α := w.get

omit [Fintype α] in
theorem finiteWord_from_to (w : List α) :
    finiteWordFromFin (finiteWordToFin w) = w := by
  simp [finiteWordFromFin, finiteWordToFin]

omit [Fintype α] in
theorem finiteWord_to_from {n : ℕ} (w : Fin n → α) (i : Fin n) :
    (finiteWordFromFin w).get
      ⟨i.val, by simp [finiteWordFromFin]⟩ = w i := by
  simp [finiteWordFromFin]

omit [Fintype α] in
theorem finiteWord_prefix (x : ℕ → α) (n : ℕ) :
    finiteWordFromFin (fun i : Fin n => x i) = prefixList x n := rfl

omit [Fintype α] in
/-- The first n+1 letters consist of the first n and the next letter. -/
private theorem finitePrefix_snoc (x : ℕ → α) (n : ℕ) :
    prefixList x (n + 1) = prefixList x n ++ [x n] := by
  rw [prefix_add]
  simp [prefixList]

/-- On a stream prefix, finite trailing observations are exactly the
stream observations at the input-independent trailing addresses. -/
theorem wordObservation_prefix (G : MultiheadGambler α T Q k)
    (x : ℕ → α) (n : ℕ) (i : Fin k) :
    G.wordObservation (prefixList x n) (x n) i =
      x (G.position n i) := by
  simp only [wordObservation, prefix_length]
  split_ifs with h
  · simp [prefixList]
  · have heq : G.position n i = n := by
      have hle := G.position_le n i
      omega
    rw [heq]

/-- The list trace and the committed stream trace have identical
pre-read betting states at each prefix. -/
theorem finiteBetState_prefix (G : MultiheadGambler α T Q k)
    (x : ℕ → α) (n : ℕ) :
    G.finiteBetState (prefixList x n) = G.betState x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hobs :
          (fun i : Fin k => G.wordObservation (prefixList x n) (x n) i) =
            (fun i : Fin k => x (G.position n i)) := by
        funext i
        exact G.wordObservation_prefix x n i
      rw [finitePrefix_snoc, G.finiteBetState_snoc, ih, hobs]
      rfl

/-- Equality of finite product capital and stream normalized capital
on every prefix, with no padding convention for arbitrary lists. -/
theorem finiteNormalizedCapital_prefix (G : MultiheadGambler α T Q k)
    (x : ℕ → α) (n : ℕ) :
    G.finiteNormalizedCapital (prefixList x n) =
      G.normalizedCapital x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [finitePrefix_snoc, G.finiteNormalizedCapital_snoc,
        ih, G.finiteBetState_prefix]
      rfl

/-- The arbitrary-initial-capital finite word equals the committed
stream capital when c0 is the gambler's stored initial capital. -/
theorem finiteCapital_prefix (G : MultiheadGambler α T Q k)
    (x : ℕ → α) (n : ℕ) :
    G.finiteCapital G.initialCapital (prefixList x n) =
      G.capital x n := by
  change G.initialCapital * G.finiteNormalizedCapital (prefixList x n) =
    G.initialCapital * G.normalizedCapital x n
  rw [G.finiteNormalizedCapital_prefix]

end MultiheadGambler
end Agafonov
