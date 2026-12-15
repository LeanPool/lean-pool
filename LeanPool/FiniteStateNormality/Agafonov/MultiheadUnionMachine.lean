/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.MultiheadFiniteWord

/-!
# The product machine for Theorem 7.1

For Huang, Li, Lutz, and Lutz, Multi-Head Finite-State Dimension
(arXiv:2509.22912v2), Theorem 7.1 and Appendix C.

Two causal gamblers share the leading head, and their trailing heads
occupy disjoint blocks of Fin (m₁ + m₂). Their positional controls run
independently. The betting control stores both expert states and a
finite rational weight index in Fin (D + 1). The next weight is supplied
by an abstract total update; no rounding or posterior arithmetic is
assumed here.

The wager uses the pre-read expert states. The transition receives
the two pulled-back trailing observation vectors and the shared
leading observation; it never receives the positional control.

This module proves positional, stream-state, and finite-word-state
synchronization. Capital domination requires separate arithmetic
hypotheses on the update and is not asserted here.
-/

@[expose] public section



namespace Agafonov
namespace MultiheadGambler

universe u v₁ v₂ w₁ w₂

variable {α : Type u} {T₁ : Type v₁} {T₂ : Type v₂}
variable {Q₁ : Type w₁} {Q₂ : Type w₂}
variable {m₁ m₂ : ℕ}
variable [Fintype α] [Fintype T₁] [Fintype T₂]
variable [Fintype Q₁] [Fintype Q₂]

/-- Rational bounds for an index in the finite allocation grid. -/
theorem unionWeight_bounds (D : ℕ) (hD : 0 < D)
    (j : Fin (D + 1)) :
    0 ≤ (j.val : ℚ) / (D : ℚ) ∧
      (j.val : ℚ) / (D : ℚ) ≤ 1 := by
  have hDr : (0 : ℚ) < (D : ℚ) := by
    exact_mod_cast hD
  have hj : (j.val : ℚ) ≤ (D : ℚ) := by
    exact_mod_cast (Nat.le_of_lt_succ j.isLt)
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hDr.le
  · apply (div_le_iff₀ hDr).2
    simpa only [one_mul] using hj

/-- A product of causal finite-state gamblers with a finite weight grid.
The first block has m₁ trailing heads and the second has m₂; the
leading head is shared. The update sees only the two pre-read bets
on the symbol just observed. -/
def unionMachine
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) :
    MultiheadGambler α (T₁ × T₂) (Q₁ × Q₂ × Fin (D + 1))
      (m₁ + m₂) where
  alphabet_card := G₁.alphabet_card
  nextPosition := fun t => (G₁.nextPosition t.1, G₂.nextPosition t.2)
  move := fun t => Fin.addCases (G₁.move t.1) (G₂.move t.2)
  nextBet := fun q v a =>
    (G₁.nextBet q.1 (fun i => v (Fin.castAdd m₂ i)) a,
      G₂.nextBet q.2.1 (fun i => v (Fin.natAdd m₁ i)) a,
      update q.2.2 (G₁.bet q.1 a) (G₂.bet q.2.1 a))
  bet := fun q a =>
    ((q.2.2.val : ℚ) / (D : ℚ)) * G₁.bet q.1 a +
      (1 - (q.2.2.val : ℚ) / (D : ℚ)) * G₂.bet q.2.1 a
  bet_nonneg := by
    intro q a
    have hweight := unionWeight_bounds D hD q.2.2
    exact add_nonneg
      (mul_nonneg hweight.1 (G₁.bet_nonneg q.1 a))
      (mul_nonneg (sub_nonneg.mpr hweight.2)
        (G₂.bet_nonneg q.2.1 a))
  bet_sum := by
    intro q
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, G₁.bet_sum, G₂.bet_sum]
    ring
  startPosition := (G₁.startPosition, G₂.startPosition)
  startBet := (G₁.startBet, G₂.startBet, j₀)
  initialCapital := 1
  initialCapital_nonneg := zero_le_one

/-- The first trailing-head block follows the first movement table. -/
@[simp] theorem union_move_castAdd
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (t : T₁ × T₂) (i : Fin m₁) :
    (unionMachine G₁ G₂ D hD update j₀).move t (Fin.castAdd m₂ i) =
      G₁.move t.1 i := by
  change Fin.addCases (G₁.move t.1) (G₂.move t.2)
    (Fin.castAdd m₂ i) = G₁.move t.1 i
  simp only [Fin.addCases_left]

/-- The second trailing-head block follows the second movement table. -/
@[simp] theorem union_move_natAdd
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (t : T₁ × T₂) (i : Fin m₂) :
    (unionMachine G₁ G₂ D hD update j₀).move t (Fin.natAdd m₁ i) =
      G₂.move t.2 i := by
  change Fin.addCases (G₁.move t.1) (G₂.move t.2)
    (Fin.natAdd m₁ i) = G₂.move t.2 i
  simp only [Fin.addCases_right]

/-- Product positional control equals the pair of expert controls. -/
theorem union_positionState
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (n : ℕ) :
    (unionMachine G₁ G₂ D hD update j₀).positionState n =
      (G₁.positionState n, G₂.positionState n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        (G₁.nextPosition
            ((unionMachine G₁ G₂ D hD update j₀).positionState n).1,
          G₂.nextPosition
            ((unionMachine G₁ G₂ D hD update j₀).positionState n).2) =
          (G₁.nextPosition (G₁.positionState n),
            G₂.nextPosition (G₂.positionState n))
      rw [ih]

/-- A left-block trailing position is exactly its original position. -/
theorem union_position_left
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (n : ℕ) (i : Fin m₁) :
    (unionMachine G₁ G₂ D hD update j₀).position n
        (Fin.castAdd m₂ i) = G₁.position n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        (unionMachine G₁ G₂ D hD update j₀).position n
            (Fin.castAdd m₂ i) +
          ((unionMachine G₁ G₂ D hD update j₀).move
            ((unionMachine G₁ G₂ D hD update j₀).positionState n)
            (Fin.castAdd m₂ i)).toNat =
          G₁.position n i + (G₁.move (G₁.positionState n) i).toNat
      rw [ih, union_move_castAdd, union_positionState]

/-- A right-block trailing position is exactly its original position. -/
theorem union_position_right
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (n : ℕ) (i : Fin m₂) :
    (unionMachine G₁ G₂ D hD update j₀).position n
        (Fin.natAdd m₁ i) = G₂.position n i := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        (unionMachine G₁ G₂ D hD update j₀).position n
            (Fin.natAdd m₁ i) +
          ((unionMachine G₁ G₂ D hD update j₀).move
            ((unionMachine G₁ G₂ D hD update j₀).positionState n)
            (Fin.natAdd m₁ i)).toNat =
          G₂.position n i + (G₂.move (G₂.positionState n) i).toNat
      rw [ih, union_move_natAdd, union_positionState]

/-- The stored allocation index, computed from the same pre-read
expert wagers as the product machine. -/
def unionWeightIndex
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    {D : ℕ}
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (x : ℕ → α) : ℕ → Fin (D + 1)
  | 0 => j₀
  | n + 1 =>
      update (unionWeightIndex G₁ G₂ update j₀ x n)
        (G₁.bet (G₁.betState x n) (x n))
        (G₂.bet (G₂.betState x n) (x n))

theorem unionWeightIndex_zero
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    {D : ℕ}
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (x : ℕ → α) :
    unionWeightIndex G₁ G₂ update j₀ x 0 = j₀ := rfl

theorem unionWeightIndex_succ
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    {D : ℕ}
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (x : ℕ → α) (n : ℕ) :
    unionWeightIndex G₁ G₂ update j₀ x (n + 1) =
      update (unionWeightIndex G₁ G₂ update j₀ x n)
        (G₁.bet (G₁.betState x n) (x n))
        (G₂.bet (G₂.betState x n) (x n)) := rfl

/-- The product betting state is exactly the two expert betting
states and the recursively computed weight index. No leading symbol
is consulted before its wager is placed. -/
theorem union_betState
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (x : ℕ → α) (n : ℕ) :
    (unionMachine G₁ G₂ D hD update j₀).betState x n =
      (G₁.betState x n, G₂.betState x n,
        unionWeightIndex G₁ G₂ update j₀ x n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        (unionMachine G₁ G₂ D hD update j₀).nextBet
          ((unionMachine G₁ G₂ D hD update j₀).betState x n)
          (fun i => x ((unionMachine G₁ G₂ D hD update j₀).position n i))
          (x n) =
          (G₁.nextBet (G₁.betState x n)
            (fun i => x (G₁.position n i)) (x n),
           G₂.nextBet (G₂.betState x n)
            (fun i => x (G₂.position n i)) (x n),
           update (unionWeightIndex G₁ G₂ update j₀ x n)
             (G₁.bet (G₁.betState x n) (x n))
             (G₂.bet (G₂.betState x n) (x n)))
      rw [ih]
      change
        (G₁.nextBet (G₁.betState x n)
          (fun i : Fin m₁ =>
            x ((unionMachine G₁ G₂ D hD update j₀).position n
              (Fin.castAdd m₂ i))) (x n),
         G₂.nextBet (G₂.betState x n)
          (fun i : Fin m₂ =>
            x ((unionMachine G₁ G₂ D hD update j₀).position n
              (Fin.natAdd m₁ i))) (x n),
         update (unionWeightIndex G₁ G₂ update j₀ x n)
           (G₁.bet (G₁.betState x n) (x n))
           (G₂.bet (G₂.betState x n) (x n))) = _
      have hleft :
          (fun i : Fin m₁ =>
            x ((unionMachine G₁ G₂ D hD update j₀).position n
              (Fin.castAdd m₂ i))) =
            (fun i : Fin m₁ => x (G₁.position n i)) := by
        funext i
        rw [union_position_left]
      have hright :
          (fun i : Fin m₂ =>
            x ((unionMachine G₁ G₂ D hD update j₀).position n
              (Fin.natAdd m₁ i))) =
            (fun i : Fin m₂ => x (G₂.position n i)) := by
        funext i
        rw [union_position_right]
      rw [hleft, hright]

/-- First pre-read betting-state projection. -/
theorem union_betState_left
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (x : ℕ → α) (n : ℕ) :
    ((unionMachine G₁ G₂ D hD update j₀).betState x n).1 =
      G₁.betState x n := by
  rw [union_betState]

/-- Second pre-read betting-state projection. -/
theorem union_betState_right
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (x : ℕ → α) (n : ℕ) :
    ((unionMachine G₁ G₂ D hD update j₀).betState x n).2.1 =
      G₂.betState x n := by
  rw [union_betState]

/-- The weight coordinate of the product betting state. -/
theorem union_betState_weight
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (x : ℕ → α) (n : ℕ) :
    ((unionMachine G₁ G₂ D hD update j₀).betState x n).2.2 =
      unionWeightIndex G₁ G₂ update j₀ x n := by
  rw [union_betState]

/-- The weight trace consumes one finite word letter at a time.
Its observations are exactly the two experts' pre-read wagers. -/
def unionWordWeightStep
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    {D : ℕ}
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (st : List α × Fin (D + 1)) (a : α) :
    List α × Fin (D + 1) :=
  (st.1 ++ [a],
    update st.2
      (G₁.bet (G₁.finiteBetState st.1) a)
      (G₂.bet (G₂.finiteBetState st.1) a))

/-- The finite trace records the consumed prefix and weight index. -/
def unionWordWeightTrace
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    {D : ℕ}
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) :
    List α × Fin (D + 1) :=
  w.foldl (unionWordWeightStep G₁ G₂ update) ([], j₀)

/-- Appending a letter performs precisely one weight-state update. -/
theorem unionWordWeightTrace_snoc
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    {D : ℕ}
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) (a : α) :
    unionWordWeightTrace G₁ G₂ update j₀ (w ++ [a]) =
      unionWordWeightStep G₁ G₂ update
        (unionWordWeightTrace G₁ G₂ update j₀ w) a := by
  simp [unionWordWeightTrace, List.foldl_append]

/-- The first component of the weight trace is the input word. -/
theorem unionWordWeightTrace_letters
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    {D : ℕ}
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) :
    (unionWordWeightTrace G₁ G₂ update j₀ w).1 = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [unionWordWeightTrace_snoc]
      change (unionWordWeightTrace G₁ G₂ update j₀ w).1 ++ [a] =
        w ++ [a]
      rw [ih]

/-- The weight index reached after reading a finite word. -/
def unionFiniteWeightIndex
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    {D : ℕ}
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) : Fin (D + 1) :=
  (unionWordWeightTrace G₁ G₂ update j₀ w).2

/-- The empty finite word leaves the allocation index at its start. -/
theorem unionFiniteWeightIndex_nil
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    {D : ℕ}
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) :
    unionFiniteWeightIndex G₁ G₂ update j₀ [] = j₀ := rfl

/-- The finite weight recursion uses bets from the old finite states. -/
theorem unionFiniteWeightIndex_snoc
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    {D : ℕ}
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) (a : α) :
    unionFiniteWeightIndex G₁ G₂ update j₀ (w ++ [a]) =
      update (unionFiniteWeightIndex G₁ G₂ update j₀ w)
        (G₁.bet (G₁.finiteBetState w) a)
        (G₂.bet (G₂.finiteBetState w) a) := by
  change
    (unionWordWeightTrace G₁ G₂ update j₀ (w ++ [a])).2 =
      update (unionWordWeightTrace G₁ G₂ update j₀ w).2
        (G₁.bet (G₁.finiteBetState w) a)
        (G₂.bet (G₂.finiteBetState w) a)
  rw [unionWordWeightTrace_snoc]
  change
    update (unionWordWeightTrace G₁ G₂ update j₀ w).2
      (G₁.bet
        (G₁.finiteBetState
          (unionWordWeightTrace G₁ G₂ update j₀ w).1) a)
      (G₂.bet
        (G₂.finiteBetState
          (unionWordWeightTrace G₁ G₂ update j₀ w).1) a) = _
  rw [unionWordWeightTrace_letters]

/-- The first finite observation vector agrees with the first expert. -/
theorem union_wordObservation_left
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) (a : α) (i : Fin m₁) :
    (unionMachine G₁ G₂ D hD update j₀).wordObservation w a
        (Fin.castAdd m₂ i) = G₁.wordObservation w a i := by
  simp only [wordObservation, union_position_left]

/-- The second finite observation vector agrees with the second expert. -/
theorem union_wordObservation_right
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) (a : α) (i : Fin m₂) :
    (unionMachine G₁ G₂ D hD update j₀).wordObservation w a
        (Fin.natAdd m₁ i) = G₂.wordObservation w a i := by
  simp only [wordObservation, union_position_right]

/-- The finite betting state of the product is the two finite expert
states together with the finite weight recursion. -/
theorem union_finiteBetState
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) :
    (unionMachine G₁ G₂ D hD update j₀).finiteBetState w =
      (G₁.finiteBetState w, G₂.finiteBetState w,
        unionFiniteWeightIndex G₁ G₂ update j₀ w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
      rw [(unionMachine G₁ G₂ D hD update j₀).finiteBetState_snoc,
        G₁.finiteBetState_snoc, G₂.finiteBetState_snoc,
        unionFiniteWeightIndex_snoc, ih]
      change
        (G₁.nextBet (G₁.finiteBetState w)
          (fun i : Fin m₁ =>
            (unionMachine G₁ G₂ D hD update j₀).wordObservation w a
              (Fin.castAdd m₂ i)) a,
         G₂.nextBet (G₂.finiteBetState w)
          (fun i : Fin m₂ =>
            (unionMachine G₁ G₂ D hD update j₀).wordObservation w a
              (Fin.natAdd m₁ i)) a,
         update (unionFiniteWeightIndex G₁ G₂ update j₀ w)
           (G₁.bet (G₁.finiteBetState w) a)
           (G₂.bet (G₂.finiteBetState w) a)) = _
      have hleft :
          (fun i : Fin m₁ =>
            (unionMachine G₁ G₂ D hD update j₀).wordObservation w a
              (Fin.castAdd m₂ i)) =
          (fun i : Fin m₁ => G₁.wordObservation w a i) := by
        funext i
        rw [union_wordObservation_left]
      have hright :
          (fun i : Fin m₂ =>
            (unionMachine G₁ G₂ D hD update j₀).wordObservation w a
              (Fin.natAdd m₁ i)) =
          (fun i : Fin m₂ => G₂.wordObservation w a i) := by
        funext i
        rw [union_wordObservation_right]
      rw [hleft, hright]

/-- The finite first-expert betting-state coordinate. -/
theorem union_finiteBetState_left
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) :
    ((unionMachine G₁ G₂ D hD update j₀).finiteBetState w).1 =
      G₁.finiteBetState w := by
  rw [union_finiteBetState]

/-- The finite second-expert betting-state coordinate. -/
theorem union_finiteBetState_right
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) :
    ((unionMachine G₁ G₂ D hD update j₀).finiteBetState w).2.1 =
      G₂.finiteBetState w := by
  rw [union_finiteBetState]

/-- The finite weight-state coordinate. -/
theorem union_finiteBetState_weight
    (G₁ : MultiheadGambler α T₁ Q₁ m₁)
    (G₂ : MultiheadGambler α T₂ Q₂ m₂)
    (D : ℕ) (hD : 0 < D)
    (update : Fin (D + 1) → ℚ → ℚ → Fin (D + 1))
    (j₀ : Fin (D + 1)) (w : List α) :
    ((unionMachine G₁ G₂ D hD update j₀).finiteBetState w).2.2 =
      unionFiniteWeightIndex G₁ G₂ update j₀ w := by
  rw [union_finiteBetState]

end MultiheadGambler
end Agafonov
