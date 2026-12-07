/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.BarringtonForward
public import LeanPool.FiniteStateNormality.Agafonov.Holzer.UniformFormulaLabels
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.Ring

/-!
# Explicit padded Barrington words
Barrington's five-permutation construction, in the execution-order
convention of Holzer (2002), Theorem 5(2). Fuel fixes the word length;
it is not the depth of the supplied subtree.
-/

@[expose] public section

namespace Agafonov.Holzer
/-- First conjugating permutation used by the uniform Barrington construction. -/
def uniformBarringtonConjugatorS : BarringtonPerm :=
  Equiv.swap 1 3 * Equiv.swap 3 4
/-- Second conjugating permutation used by the uniform Barrington construction. -/
def uniformBarringtonConjugatorT : BarringtonPerm :=
  Equiv.swap 1 4 * Equiv.swap 2 3
/-- The first conjugator sends the distinguished cycle to the first
commutator generator (Barrington, five-slot construction). -/
theorem uniformBarringtonConjugatorS_target :
    barringtonTarget uniformBarringtonConjugatorS = barringtonCycleS := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide
/-- The second conjugator sends the distinguished cycle to the second
commutator generator (Barrington, five-slot construction). -/
theorem uniformBarringtonConjugatorT_target :
    barringtonTarget uniformBarringtonConjugatorT = barringtonCycleT := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide
/-- Multiplication on the right inside the target conjugation. -/
theorem uniformBarringtonTarget_mul (a b : BarringtonPerm) :
    barringtonTarget (a * b) = a * barringtonTarget b * a⁻¹ := by
  unfold barringtonTarget
  group
/-- The public finite conjugators satisfy the commutator identity for
every conjugate target. -/
theorem uniformBarringtonTarget_comm (a : BarringtonPerm) :
    barringtonComm (barringtonTarget (a * uniformBarringtonConjugatorS))
      (barringtonTarget (a * uniformBarringtonConjugatorT)) =
        barringtonTarget a := by
  rw [uniformBarringtonTarget_mul, uniformBarringtonTarget_mul,
    uniformBarringtonConjugatorS_target, uniformBarringtonConjugatorT_target]
  simp only [barringtonTarget, barringtonCycle, barringtonComm]
  group
/-- Boolean exclusive-or, used to express the requested polarity. -/
def uniformBarringtonXor (b e : Bool) : Bool :=
  if e then !b else b
theorem uniformBarringtonXor_not (b e : Bool) :
    uniformBarringtonXor (!b) e = uniformBarringtonXor b (!e) := by
  cases b <;> cases e <;> rfl
theorem uniformBarringtonXor_and_false (b c : Bool) :
    uniformBarringtonXor (b && c) false =
      (uniformBarringtonXor b false && uniformBarringtonXor c false) := by
  cases b <;> cases c <;> rfl
theorem uniformBarringtonXor_or_true (b c : Bool) :
    uniformBarringtonXor (b || c) true =
      (uniformBarringtonXor b true && uniformBarringtonXor c true) := by
  cases b <;> cases c <;> rfl
theorem uniformBarringtonXor_and_true (b c : Bool) :
    uniformBarringtonXor (b && c) true =
      !(uniformBarringtonXor b false && uniformBarringtonXor c false) := by
  cases b <;> cases c <;> rfl
theorem uniformBarringtonXor_or_false (b c : Bool) :
    uniformBarringtonXor (b || c) false =
      !(uniformBarringtonXor b true && uniformBarringtonXor c true) := by
  cases b <;> cases c <;> rfl
/-- The identity instruction is the padding symbol. -/
def uniformBarringtonIdentity {n : ℕ} : BarringtonInstruction n :=
  .fixedPermutation 1
/-- One leaf instruction, with the requested polarity already applied. -/
def uniformBarringtonLeafInstruction {n : ℕ} :
    HolzerFormula n → BarringtonPerm → Bool → BarringtonInstruction n
  | .const b, a, e =>
      .fixedPermutation (if uniformBarringtonXor b e then barringtonTarget a else 1)
  | .var i, a, e =>
      .query i
        (if uniformBarringtonXor false e then barringtonTarget a else 1)
        (if uniformBarringtonXor true e then barringtonTarget a else 1)
  | _, _, _ => uniformBarringtonIdentity
/-- A length-L identity block. -/
def uniformBarringtonIdentityBlock {n : ℕ} (L : ℕ) :
    List (BarringtonInstruction n) :=
  List.replicate L uniformBarringtonIdentity
/-- A length-L block whose product is the target permutation. -/
def uniformBarringtonTargetBlock {n : ℕ} (a : BarringtonPerm) (L : ℕ) :
    List (BarringtonInstruction n) :=
  .fixedPermutation (barringtonTarget a) ::
    List.replicate (L - 1) uniformBarringtonIdentity
/-- Concatenate eight equal-sized blocks in execution order. -/
def uniformBarringtonEight {n : ℕ}
    (A B C D E F G H : List (BarringtonInstruction n)) :
    List (BarringtonInstruction n) :=
  A ++ B ++ C ++ D ++ E ++ F ++ G ++ H
/-- The negation template: one child block and seven identity blocks. -/
def uniformBarringtonNegBlock {n : ℕ}
    (P : List (BarringtonInstruction n)) (L : ℕ) :
    List (BarringtonInstruction n) :=
  uniformBarringtonEight P (uniformBarringtonIdentityBlock L)
    (uniformBarringtonIdentityBlock L) (uniformBarringtonIdentityBlock L)
    (uniformBarringtonIdentityBlock L) (uniformBarringtonIdentityBlock L)
    (uniformBarringtonIdentityBlock L) (uniformBarringtonIdentityBlock L)
/-- The effective conjunction template. -/
def uniformBarringtonAndBlock {n : ℕ}
    (P Q : List (BarringtonInstruction n)) (L : ℕ) :
    List (BarringtonInstruction n) :=
  uniformBarringtonEight P Q (barringtonInverse P) (barringtonInverse Q)
    (uniformBarringtonIdentityBlock L) (uniformBarringtonIdentityBlock L)
    (uniformBarringtonIdentityBlock L) (uniformBarringtonIdentityBlock L)
/-- The effective disjunction template. The first block explicitly
starts with the target permutation; it is not absorbed into a child. -/
def uniformBarringtonOrBlock {n : ℕ} (a : BarringtonPerm)
    (P Q : List (BarringtonInstruction n)) (L : ℕ) :
    List (BarringtonInstruction n) :=
  uniformBarringtonEight (uniformBarringtonTargetBlock a L) Q P
    (barringtonInverse Q) (barringtonInverse P)
    (uniformBarringtonIdentityBlock L) (uniformBarringtonIdentityBlock L)
    (uniformBarringtonIdentityBlock L)
/-- The negation template has eight blocks of length L. -/
theorem uniformBarringtonNegBlock_length {n : ℕ}
    (P : List (BarringtonInstruction n)) (L : ℕ) (hP : P.length = L) :
    (uniformBarringtonNegBlock P L).length = 8 * L := by
  simp [uniformBarringtonNegBlock, uniformBarringtonEight,
    uniformBarringtonIdentityBlock, List.length_append, hP]
  omega
/-- The conjunction template has eight blocks of length L. -/
theorem uniformBarringtonAndBlock_length {n : ℕ}
    (P Q : List (BarringtonInstruction n)) (L : ℕ)
    (hP : P.length = L) (hQ : Q.length = L) :
    (uniformBarringtonAndBlock P Q L).length = 8 * L := by
  simp [uniformBarringtonAndBlock, uniformBarringtonEight,
    uniformBarringtonIdentityBlock, List.length_append,
    barringtonInverse_length, hP, hQ]
  omega
/-- The disjunction template has eight blocks of length L. -/
theorem uniformBarringtonOrBlock_length {n : ℕ} (a : BarringtonPerm)
    (P Q : List (BarringtonInstruction n)) (L : ℕ)
    (hP : P.length = L) (hQ : Q.length = L) (hL : 0 < L) :
    (uniformBarringtonOrBlock a P Q L).length = 8 * L := by
  simp [uniformBarringtonOrBlock, uniformBarringtonEight,
    uniformBarringtonIdentityBlock, uniformBarringtonTargetBlock,
    List.length_append, barringtonInverse_length, hP, hQ]
  omega
/-- The padded word. At fuel zero an internal node has the identity
fallback; under the depth hypothesis that branch is unreachable. -/
def uniformBarringtonWord {n : ℕ} (f : HolzerFormula n) :
    ℕ → BarringtonPerm → Bool → List (BarringtonInstruction n)
  | 0, a, e =>
      match f with
      | .const _ => [uniformBarringtonLeafInstruction f a e]
      | .var _ => [uniformBarringtonLeafInstruction f a e]
      | _ => [uniformBarringtonIdentity]
  | h + 1, a, e =>
      match f with
      | .const _ =>
          uniformBarringtonLeafInstruction f a e ::
            List.replicate (8 ^ (h + 1) - 1) uniformBarringtonIdentity
      | .var _ =>
          uniformBarringtonLeafInstruction f a e ::
            List.replicate (8 ^ (h + 1) - 1) uniformBarringtonIdentity
      | .neg g =>
          uniformBarringtonNegBlock (uniformBarringtonWord g h a (!e)) (8 ^ h)
      | .conj g k =>
          if e then
            uniformBarringtonOrBlock a
              (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) (!e))
              (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) (!e))
              (8 ^ h)
          else
            uniformBarringtonAndBlock
              (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) e)
              (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) e)
              (8 ^ h)
      | .disj g k =>
          if e then
            uniformBarringtonAndBlock
              (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) e)
              (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) e)
              (8 ^ h)
          else
            uniformBarringtonOrBlock a
              (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) (!e))
              (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) (!e))
              (8 ^ h)
termination_by h _ _ => h
/-- The identity block has identity product. -/
theorem uniformBarringtonIdentityBlock_value {n : ℕ}
    (x : Fin n → Bool) (L : ℕ) :
    barringtonValue x (uniformBarringtonIdentityBlock L) = 1 := by
  induction L with
  | zero => rfl
  | succ L ih =>
      change barringtonValue x (List.replicate (L+1) uniformBarringtonIdentity) = 1
      rw [List.replicate_succ]
      change barringtonValue x (uniformBarringtonIdentityBlock L) * (1 : BarringtonPerm) = 1
      rw [ih, one_mul]
/-- The target block has target product whenever its length is positive. -/
theorem uniformBarringtonTargetBlock_value {n : ℕ}
    (x : Fin n → Bool) (a : BarringtonPerm) (L : ℕ) (hL : 0 < L) :
    barringtonValue x (uniformBarringtonTargetBlock a L) =
      barringtonTarget a := by
  cases L with
  | zero => omega
  | succ L =>
      change barringtonValue x (List.replicate L uniformBarringtonIdentity) *
        barringtonTarget a = barringtonTarget a
      have hrep : barringtonValue x (List.replicate L uniformBarringtonIdentity) = 1 := by
        change barringtonValue x (uniformBarringtonIdentityBlock L) = 1
        exact uniformBarringtonIdentityBlock_value x L
      rw [hrep]
      simp
/-- The value of eight concatenated blocks is the reverse product of
their individual values, in the fixed execution-order convention. -/
theorem uniformBarringtonEight_value {n : ℕ} (x : Fin n → Bool)
    (A B C D E F G H : List (BarringtonInstruction n)) :
    barringtonValue x (uniformBarringtonEight A B C D E F G H) =
      barringtonValue x H * barringtonValue x G * barringtonValue x F *
        barringtonValue x E * barringtonValue x D * barringtonValue x C *
        barringtonValue x B * barringtonValue x A := by
  simp only [uniformBarringtonEight, barringtonValue_append]
  group
/-- The eight-block conjunction has the required commutator product. -/
theorem uniformBarringtonAndBlock_value {n : ℕ} (x : Fin n → Bool)
    (P Q : List (BarringtonInstruction n)) (L : ℕ) :
    barringtonValue x (uniformBarringtonAndBlock P Q L) =
      barringtonComm (barringtonValue x P) (barringtonValue x Q) := by
  unfold uniformBarringtonAndBlock
  rw [uniformBarringtonEight_value]
  simp [uniformBarringtonIdentityBlock_value, barringtonValue_inverse,
    barringtonComm]
/-- The eight-block disjunction is the inverse commutator followed by
the explicit target block. -/
theorem uniformBarringtonOrBlock_value {n : ℕ} (x : Fin n → Bool)
    (a : BarringtonPerm) (P Q : List (BarringtonInstruction n))
    (L : ℕ) (hL : 0 < L) :
    barringtonValue x (uniformBarringtonOrBlock a P Q L) =
      (barringtonComm (barringtonValue x P) (barringtonValue x Q))⁻¹ *
        barringtonTarget a := by
  unfold uniformBarringtonOrBlock
  rw [uniformBarringtonEight_value]
  simp only [uniformBarringtonIdentityBlock_value, barringtonValue_inverse]
  rw [uniformBarringtonTargetBlock_value x a L hL]
  unfold barringtonComm
  group
/-- The conjunction template implements Boolean conjunction of two
target-or-identity words. -/
theorem uniformBarringtonAndBlock_correct {n : ℕ} (x : Fin n → Bool)
    (a : BarringtonPerm) (P Q : List (BarringtonInstruction n)) (L : ℕ)
    (f g : Bool)
    (hP : barringtonValue x P =
      if f then barringtonTarget (a * uniformBarringtonConjugatorS) else 1)
    (hQ : barringtonValue x Q =
      if g then barringtonTarget (a * uniformBarringtonConjugatorT) else 1) :
    barringtonValue x (uniformBarringtonAndBlock P Q L) =
      if f && g then barringtonTarget a else 1 := by
  rw [uniformBarringtonAndBlock_value, hP, hQ]
  cases f <;> cases g
  · simp [barringtonComm]
  · simp [barringtonComm]
  · simp [barringtonComm]
  · simp [uniformBarringtonTarget_comm]
/-- The disjunction template complements the conjunction of the two
child predicates, using the explicit target prefix. -/
theorem uniformBarringtonOrBlock_correct {n : ℕ} (x : Fin n → Bool)
    (a : BarringtonPerm) (P Q : List (BarringtonInstruction n)) (L : ℕ)
    (f g : Bool)
    (hP : barringtonValue x P =
      if f then barringtonTarget (a * uniformBarringtonConjugatorS) else 1)
    (hQ : barringtonValue x Q =
      if g then barringtonTarget (a * uniformBarringtonConjugatorT) else 1)
    (hL : 0 < L) :
    barringtonValue x (uniformBarringtonOrBlock a P Q L) =
      if !(f && g) then barringtonTarget a else 1 := by
  rw [uniformBarringtonOrBlock_value x a P Q L hL, hP, hQ]
  cases f <;> cases g
  · simp [barringtonComm]
  · simp [barringtonComm]
  · simp [barringtonComm]
  · simp [uniformBarringtonTarget_comm]
/-- The one-child template leaves the child's product unchanged. -/
theorem uniformBarringtonNegBlock_value {n : ℕ} (x : Fin n → Bool)
    (P : List (BarringtonInstruction n)) (L : ℕ) :
    barringtonValue x (uniformBarringtonNegBlock P L) =
      barringtonValue x P := by
  unfold uniformBarringtonNegBlock
  rw [uniformBarringtonEight_value]
  simp [uniformBarringtonIdentityBlock_value]
/-- Every leaf word has exactly one possibly nonidentity instruction. -/
theorem uniformBarringtonWord_const {n : ℕ} (b : Bool)
    (h : ℕ) (a : BarringtonPerm) (e : Bool) :
    uniformBarringtonWord (HolzerFormula.const b : HolzerFormula n) h a e =
      uniformBarringtonLeafInstruction (HolzerFormula.const b : HolzerFormula n) a e ::
        List.replicate (8 ^ h - 1) uniformBarringtonIdentity := by
  cases h <;> simp [uniformBarringtonWord]
/-- Variable leaves use one query and never require a dummy variable. -/
theorem uniformBarringtonWord_var {n : ℕ} (i : Fin n)
    (h : ℕ) (a : BarringtonPerm) (e : Bool) :
    uniformBarringtonWord (HolzerFormula.var i : HolzerFormula n) h a e =
      uniformBarringtonLeafInstruction (HolzerFormula.var i : HolzerFormula n) a e ::
        List.replicate (8 ^ h - 1) uniformBarringtonIdentity := by
  cases h <;> simp [uniformBarringtonWord]
/-- Padding by identity instructions does not change a product. -/
theorem uniformBarringtonLeafPadding_value {n : ℕ} (x : Fin n → Bool)
    (i : BarringtonInstruction n) (L : ℕ) :
    barringtonValue x (i :: List.replicate L uniformBarringtonIdentity) =
      barringtonInstructionValue x i := by
  change barringtonValue x ([i] ++ uniformBarringtonIdentityBlock L) = _
  rw [barringtonValue_append, uniformBarringtonIdentityBlock_value]
  simp [barringtonValue]
/-- The padded word has exactly eight-to-the-fuel instructions, for
every formula, including an internal formula at zero fuel. -/
theorem uniformBarringtonWord_length {n : ℕ} (f : HolzerFormula n)
    (h : ℕ) (a : BarringtonPerm) (e : Bool) :
    (uniformBarringtonWord f h a e).length = 8 ^ h := by
  induction h generalizing f a e with
  | zero =>
      cases f <;> simp [uniformBarringtonWord]
  | succ h ih =>
      cases f with
      | const b =>
          simp only [uniformBarringtonWord, List.length_cons, List.length_replicate]
          have hp : 0 < 8 ^ (h + 1) := Nat.pow_pos (by decide)
          omega
      | var i =>
          simp only [uniformBarringtonWord, List.length_cons, List.length_replicate]
          have hp : 0 < 8 ^ (h + 1) := Nat.pow_pos (by decide)
          omega
      | neg g =>
          simp only [uniformBarringtonWord]
          rw [uniformBarringtonNegBlock_length
            (uniformBarringtonWord g h a (!e)) (8 ^ h) (ih g a (!e))]
          rw [pow_succ, Nat.mul_comm]
      | conj g k =>
          by_cases he : e
          · simp only [uniformBarringtonWord, ite_eq_left he]
            rw [uniformBarringtonOrBlock_length a
              (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) (!e))
              (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) (!e))
              (8 ^ h)
              (ih g (a * uniformBarringtonConjugatorS) (!e))
              (ih k (a * uniformBarringtonConjugatorT) (!e))
              (Nat.pow_pos (by decide))]
            rw [pow_succ, Nat.mul_comm]
          · simp only [uniformBarringtonWord, ite_eq_right he]
            rw [uniformBarringtonAndBlock_length
              (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) e)
              (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) e)
              (8 ^ h)
              (ih g (a * uniformBarringtonConjugatorS) e)
              (ih k (a * uniformBarringtonConjugatorT) e)]
            rw [pow_succ, Nat.mul_comm]
      | disj g k =>
          by_cases he : e
          · simp only [uniformBarringtonWord, ite_eq_left he]
            rw [uniformBarringtonAndBlock_length
              (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) e)
              (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) e)
              (8 ^ h)
              (ih g (a * uniformBarringtonConjugatorS) e)
              (ih k (a * uniformBarringtonConjugatorT) e)]
            rw [pow_succ, Nat.mul_comm]
          · simp only [uniformBarringtonWord, ite_eq_right he]
            rw [uniformBarringtonOrBlock_length a
              (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) (!e))
              (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) (!e))
              (8 ^ h)
              (ih g (a * uniformBarringtonConjugatorS) (!e))
              (ih k (a * uniformBarringtonConjugatorT) (!e))
              (Nat.pow_pos (by decide))]
            rw [pow_succ, Nat.mul_comm]
/-- The leaf cases of the target-or-identity invariant hold at
every padding depth (Holzer, 2002, Theorem 5(2)). -/
private theorem uniformBarringtonLeaf_correct_all {n : ℕ} (x : Fin n → Bool)
    (h : ℕ) (a : BarringtonPerm) (e : Bool) :
    (∀ b, barringtonValue x
      (uniformBarringtonWord (HolzerFormula.const b : HolzerFormula n) h a e) =
        if uniformBarringtonXor b e then barringtonTarget a else 1) ∧
    (∀ i, barringtonValue x
      (uniformBarringtonWord (HolzerFormula.var i : HolzerFormula n) h a e) =
        if uniformBarringtonXor (x i) e then barringtonTarget a else 1) := by
  constructor
  · intro b
    (rw [uniformBarringtonWord_const, uniformBarringtonLeafPadding_value]; rfl)
  · intro i
    rw [uniformBarringtonWord_var, uniformBarringtonLeafPadding_value]
    change (if x i then
        (if uniformBarringtonXor true e then barringtonTarget a else 1)
      else (if uniformBarringtonXor false e then barringtonTarget a else 1)) =
      if uniformBarringtonXor (x i) e then barringtonTarget a else 1
    cases x i <;> rfl
/-- A leaf's target predicate is exactly its evaluation xor polarity. -/
theorem uniformBarringtonLeaf_correct {n : ℕ} (x : Fin n → Bool)
    (a : BarringtonPerm) (e : Bool) :
    (∀ b, barringtonValue x
      (uniformBarringtonWord (.const b) 0 a e) =
        if uniformBarringtonXor b e then barringtonTarget a else 1) ∧
    (∀ i, barringtonValue x
      (uniformBarringtonWord (.var i) 0 a e) =
        if uniformBarringtonXor (x i) e then barringtonTarget a else 1) := by
  exact uniformBarringtonLeaf_correct_all x 0 a e

/-- Target-or-identity correctness of the explicit padded word.
Fuel bounds the formula depth; polarity true requests complementation. -/
theorem uniformBarringtonWord_correct {n : ℕ} (f : HolzerFormula n)
    (h : ℕ) (a : BarringtonPerm) (e : Bool)
    (hd : f.depth ≤ h) (x : Fin n → Bool) :
    barringtonValue x (uniformBarringtonWord f h a e) =
      if uniformBarringtonXor (f.eval x) e then barringtonTarget a else 1 := by
  induction h generalizing f a e with
  | zero =>
      cases f with
      | const b =>
          change barringtonValue x (uniformBarringtonWord (.const b) 0 a e) =
            if uniformBarringtonXor b e then barringtonTarget a else 1
          exact (uniformBarringtonLeaf_correct_all x 0 a e).1 b
      | var i =>
          change barringtonValue x (uniformBarringtonWord (.var i) 0 a e) =
            if uniformBarringtonXor (x i) e then barringtonTarget a else 1
          exact (uniformBarringtonLeaf_correct_all x 0 a e).2 i
      | neg g => simp [HolzerFormula.depth] at hd
      | conj g k => simp [HolzerFormula.depth] at hd
      | disj g k => simp [HolzerFormula.depth] at hd
  | succ h ih =>
      cases f with
      | const b =>
          change barringtonValue x (uniformBarringtonWord (.const b) (h+1) a e) =
            if uniformBarringtonXor b e then barringtonTarget a else 1
          exact (uniformBarringtonLeaf_correct_all x (h+1) a e).1 b
      | var i =>
          change barringtonValue x (uniformBarringtonWord (.var i) (h+1) a e) =
            if uniformBarringtonXor (x i) e then barringtonTarget a else 1
          exact (uniformBarringtonLeaf_correct_all x (h+1) a e).2 i
      | neg g =>
          have hchild : g.depth ≤ h := by
            change g.depth+1≤h+1 at hd
            omega
          rw [uniformBarringtonWord, uniformBarringtonNegBlock_value,
            ih g a (!e) hchild]
          change (if uniformBarringtonXor (g.eval x) (!e) then barringtonTarget a else 1) =
            if uniformBarringtonXor (!(g.eval x)) e then barringtonTarget a else 1
          rw [uniformBarringtonXor_not]
      | conj g k =>
          have hmax : max g.depth k.depth + 1 ≤ h+1 := hd
          have hg : g.depth ≤ h := by
            have hle := Nat.le_max_left g.depth k.depth
            omega
          have hk : k.depth ≤ h := by
            have hle := Nat.le_max_right g.depth k.depth
            omega
          cases e with
          | false =>
              have hp := ih g (a * uniformBarringtonConjugatorS) false hg
              have hq := ih k (a * uniformBarringtonConjugatorT) false hk
              rw [uniformBarringtonWord]
              change barringtonValue x (uniformBarringtonAndBlock
                (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) false)
                (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) false) (8^h)) =
                if uniformBarringtonXor (g.eval x && k.eval x) false then barringtonTarget a else 1
              rw [uniformBarringtonAndBlock_correct x a _ _ _ _ _ hp hq,
                uniformBarringtonXor_and_false]
          | true =>
              have hp := ih g (a * uniformBarringtonConjugatorS) false hg
              have hq := ih k (a * uniformBarringtonConjugatorT) false hk
              rw [uniformBarringtonWord]
              change barringtonValue x (uniformBarringtonOrBlock a
                (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) false)
                (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) false) (8^h)) =
                if uniformBarringtonXor (g.eval x && k.eval x) true then barringtonTarget a else 1
              rw [uniformBarringtonOrBlock_correct x a _ _ _ _ _ hp hq (Nat.pow_pos (by decide)),
                uniformBarringtonXor_and_true]
      | disj g k =>
          have hmax : max g.depth k.depth + 1 ≤ h+1 := hd
          have hg : g.depth ≤ h := by
            have hle := Nat.le_max_left g.depth k.depth
            omega
          have hk : k.depth ≤ h := by
            have hle := Nat.le_max_right g.depth k.depth
            omega
          cases e with
          | false =>
              have hp := ih g (a * uniformBarringtonConjugatorS) true hg
              have hq := ih k (a * uniformBarringtonConjugatorT) true hk
              rw [uniformBarringtonWord]
              change barringtonValue x (uniformBarringtonOrBlock a
                (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) true)
                (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) true) (8^h)) =
                if uniformBarringtonXor (g.eval x || k.eval x) false then barringtonTarget a else 1
              rw [uniformBarringtonOrBlock_correct x a _ _ _ _ _ hp hq (Nat.pow_pos (by decide)),
                uniformBarringtonXor_or_false]
          | true =>
              have hp := ih g (a * uniformBarringtonConjugatorS) true hg
              have hq := ih k (a * uniformBarringtonConjugatorT) true hk
              rw [uniformBarringtonWord]
              change barringtonValue x (uniformBarringtonAndBlock
                (uniformBarringtonWord g h (a * uniformBarringtonConjugatorS) true)
                (uniformBarringtonWord k h (a * uniformBarringtonConjugatorT) true) (8^h)) =
                if uniformBarringtonXor (g.eval x || k.eval x) true then barringtonTarget a else 1
              rw [uniformBarringtonAndBlock_correct x a _ _ _ _ _ hp hq,
                uniformBarringtonXor_or_true]
/-- The logarithmic fuel selected for a uniform formula family. -/
def uniformBarringtonHeight (C n : ℕ) : ℕ :=
  C * (Nat.log 2 (n + 1) + 1)
/-- The explicit word for the formula at input length n. -/
def uniformBarringtonFamilyWord (F : (n : ℕ) → HolzerFormula n)
    (C n : ℕ) : List (BarringtonInstruction n) :=
  uniformBarringtonWord (F n) (uniformBarringtonHeight C n) 1 false
/-- Its five-slot layered stream, with start zero and the single
accepting slot selected by the distinguished target. -/
def uniformBarringtonFamilyProgram (F : (n : ℕ) → HolzerFormula n)
    (C n : ℕ) : HolzerLayeredProgram n :=
  barringtonLayered (uniformBarringtonFamilyWord F C n) (barringtonTarget 1)
/-- Exponential word length is exactly the padded fuel length. -/
theorem uniformBarringtonFamilyWord_length
    (F : (n : ℕ) → HolzerFormula n) (C n : ℕ) :
    (uniformBarringtonFamilyWord F C n).length =
      8 ^ uniformBarringtonHeight C n := by
  exact uniformBarringtonWord_length (F n) _ 1 false
/-- Eight-to-logarithmic-depth is bounded by a polynomial of degree 3C. -/
theorem uniformBarringtonHeight_polynomial (C n : ℕ) :
    8 ^ uniformBarringtonHeight C n ≤ 8 ^ C * (n + 1) ^ (3 * C) := by
  let t := Nat.log 2 (n + 1)
  change (8 : ℕ) ^ (C * (t + 1)) ≤ 8 ^ C * (n + 1) ^ (3 * C)
  have ht : (2 : ℕ) ^ t ≤ n + 1 :=
    Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have he : (8 : ℕ) ^ (t * C) = (2 ^ t) ^ (3 * C) := by
    calc
      (8 : ℕ) ^ (t * C) = (2 ^ 3) ^ (t * C) := rfl
      _ = 2 ^ (3 * (t * C)) := (pow_mul _ _ _).symm
      _ = 2 ^ (t * (3 * C)) := by (congr 1; ring)
      _ = (2 ^ t) ^ (3 * C) := pow_mul _ _ _
  calc
    (8 : ℕ) ^ (C * (t + 1)) = 8 ^ (C + t * C) := by (congr 1; ring)
    _ = 8 ^ C * 8 ^ (t * C) := pow_add _ _ _
    _ = 8 ^ C * (2 ^ t) ^ (3 * C) := by rw [he]
    _ ≤ 8 ^ C * (n + 1) ^ (3 * C) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _)
/-- The stream has width five and the exact padded depth. -/
theorem uniformBarringtonFamilyProgram_shape
    (F : (n : ℕ) → HolzerFormula n) (C n : ℕ) :
    (uniformBarringtonFamilyProgram F C n).width = 5 ∧
      (uniformBarringtonFamilyProgram F C n).depth =
        8 ^ uniformBarringtonHeight C n ∧
      (uniformBarringtonFamilyProgram F C n).start = (0 : Fin 5) ∧
      (uniformBarringtonFamilyProgram F C n).final =
        ({barringtonTarget 1 0} : Finset (Fin 5)) := by
  exact ⟨rfl, uniformBarringtonFamilyWord_length F C n, rfl, rfl⟩
/-- Exhaustion acceptance of the constant-width stream is formula
evaluation, by the target-or-identity invariant and the layered
correctness theorem. -/
theorem uniformBarringtonFamilyProgram_accepts
    (F : (n : ℕ) → HolzerFormula n) (C n : ℕ)
    (hF : (F n).depth ≤ uniformBarringtonHeight C n)
    (x : Fin n → Bool) :
    HolzerBPAccepts (uniformBarringtonFamilyProgram F C n) x ↔
      (F n).eval x = true := by
  exact barringtonLayered_correct
    (uniformBarringtonFamilyWord F C n) (barringtonTarget 1)
    (fun y => (F n).eval y) barringtonTarget_moves
    (by
      intro y
      change barringtonValue y (uniformBarringtonWord (F n)
        (uniformBarringtonHeight C n) 1 false) =
          if uniformBarringtonXor ((F n).eval y) false then barringtonTarget 1 else 1
      exact uniformBarringtonWord_correct (F n) (uniformBarringtonHeight C n) 1 false hF y)
    x
end Agafonov.Holzer
