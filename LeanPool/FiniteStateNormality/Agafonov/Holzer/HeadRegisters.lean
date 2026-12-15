/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.HeadProgram
public import Mathlib.Data.Fintype.BigOperators

/-!
# Head registers: digit arithmetic contracts

Holzer, TCS 286 (2002), Theorem 6 (Hartmanis), reverse half.  A register is an
embedding of `d` digits into the `k` heads, each head position a base `n + 2`
digit.  The contracts for modular increment and decrement, zero and full tests,
clearing, guarded transfer, copy and base-`g` push and pop.
-/

@[expose] public section



namespace Agafonov.Holzer

open scoped BigOperators

/-- Assign distinct input heads to the digits of a register. -/
abbrev HeadReg (k d : ℕ) := Fin d ↪ Fin k

/-- Number of values representable by the head register on this tape. -/
def headCap (n d : ℕ) : ℕ := (n+2)^d

/-- Interpret the selected head positions as digits of a natural number. -/
def headRegValue {k d n : ℕ} (R : HeadReg k d)
    (p : HeadPos k n) : ℕ :=
  ∑ j : Fin d, ((p (R j)).val * (n+2)^j.val)

/-- Set of input heads used by the register. -/
def headRegHeads {k d : ℕ} (R : HeadReg k d) : Set (Fin k) :=
  Set.range (fun j => R j)

/-- Disjointness of the two registers' assigned heads. -/
def HeadRegApart {k d e : ℕ} (R : HeadReg k d) (S : HeadReg k e) : Prop :=
  ∀ i j, R i ≠ S j

/-- Agreement of positions for all heads outside the specified set. -/
def HeadFrame {k n : ℕ} (U : Set (Fin k))
    (p p' : HeadPos k n) : Prop :=
  ∀ i, i ∉ U → p' i = p i

/-- Totality on valid entries, exact successful results in both
directions, and global syntactic determinism. No prefix/time bound
is asserted. Outside pre the program may block or return. -/
def HeadContract {k : ℕ} {ρ : Type} (P : HeadProg k ρ)
    (pre : (w : List Bool) → HeadPos k w.length → Prop)
    (post : (w : List Bool) → HeadPos k w.length → ρ →
      HeadPos k w.length → Prop) : Prop :=
  HeadDet P ∧
    ∀ (w : List Bool) (p : HeadPos k w.length), pre w p →
      (∃ r p', HeadExec w P p r p') ∧
      ∀ r p', HeadExec w P p r p' ↔ post w p r p'

/-- Increment modulo capacity; true denotes carry out of the register. -/
def HeadIncSpec {k d : ℕ} (R : HeadReg k d)
    (P : HeadProg k Bool) : Prop :=
  HeadContract P (fun _ _ => True) (fun w p f p' =>
    HeadFrame (headRegHeads R) p p' ∧
    f = decide (headRegValue R p + 1 = headCap w.length d) ∧
    headRegValue R p' = (headRegValue R p+1) % headCap w.length d)

/-- Decrement modulo capacity; true denotes borrow out of zero. -/
def HeadDecSpec {k d : ℕ} (R : HeadReg k d)
    (P : HeadProg k Bool) : Prop :=
  HeadContract P (fun _ _ => True) (fun w p f p' =>
    HeadFrame (headRegHeads R) p p' ∧
    f = decide (headRegValue R p = 0) ∧
    headRegValue R p' =
      (headRegValue R p + (headCap w.length d-1)) % headCap w.length d)

/-- Behavior of a register-zero test, including its frame condition. -/
def HeadZeroSpec {k d : ℕ} (R : HeadReg k d)
    (P : HeadProg k Bool) : Prop :=
  HeadContract P (fun _ _ => True) (fun _ p f p' =>
    p' = p ∧ f = decide (headRegValue R p = 0))

/-- Behavior of a register-capacity test, including its frame condition. -/
def HeadFullSpec {k d : ℕ} (R : HeadReg k d)
    (P : HeadProg k Bool) : Prop :=
  HeadContract P (fun _ _ => True) (fun w p f p' =>
    p' = p ∧ f = decide (headRegValue R p+1 = headCap w.length d))

/-- Behavior of a clearing operation on a head register. -/
def HeadClearSpec {k d : ℕ} (R : HeadReg k d)
    (P : HeadProg k Unit) : Prop :=
  HeadContract P (fun _ _ => True) (fun _ p _ p' =>
    HeadFrame (headRegHeads R) p p' ∧ headRegValue R p' = 0)

/-- Transfer by addition. The zero-target transfer is its special
case; equal capacities and disjoint physical head sets are explicit. -/
def HeadTransferSpec {k d : ℕ} (R S : HeadReg k d)
    (P : HeadProg k Unit) : Prop :=
  HeadRegApart R S ∧
  HeadContract P
    (fun w p => headRegValue R p + headRegValue S p < headCap w.length d)
    (fun _ p _ p' =>
      HeadFrame (headRegHeads R ∪ headRegHeads S) p p' ∧
      headRegValue R p' = 0 ∧
      headRegValue S p' = headRegValue R p + headRegValue S p)

/-- Copy with a disjoint zero scratch register, restoring the
source and overwriting the destination even if it was nonzero. -/
def HeadCopySpec {k d : ℕ} (R S T : HeadReg k d)
    (P : HeadProg k Unit) : Prop :=
  HeadRegApart R S ∧ HeadRegApart R T ∧ HeadRegApart S T ∧
  HeadContract P (fun _ p => headRegValue T p = 0)
    (fun _ p _ p' =>
      HeadFrame (headRegHeads S ∪ headRegHeads T) p p' ∧
      headRegValue R p' = headRegValue R p ∧
      headRegValue S p' = headRegValue R p ∧ headRegValue T p' = 0)

/-- Behavior of pushing one radix digit using the scratch register. -/
def HeadPushSpec {k d g : ℕ} (R T : HeadReg k d)
    (a : Fin g) (P : HeadProg k Unit) : Prop :=
  HeadRegApart R T ∧ 2 ≤ g ∧
  HeadContract P
    (fun w p => headRegValue T p = 0 ∧
      g*headRegValue R p+a.val < headCap w.length d)
    (fun _ p _ p' =>
      HeadFrame (headRegHeads R ∪ headRegHeads T) p p' ∧
      headRegValue R p' = g*headRegValue R p+a.val ∧ headRegValue T p' = 0)

/-- Behavior of popping one radix digit using the scratch register. -/
def HeadPopSpec {k d g : ℕ} (R T : HeadReg k d)
    (P : HeadProg k (Fin g)) : Prop :=
  HeadRegApart R T ∧ 2 ≤ g ∧
  HeadContract P (fun _ p => headRegValue T p = 0)
    (fun _ p r p' =>
      HeadFrame (headRegHeads R ∪ headRegHeads T) p p' ∧
      headRegValue R p' = headRegValue R p/g ∧
      r.val = headRegValue R p%g ∧ headRegValue T p' = 0)

/-- Existence of the basic tests and arithmetic operations on head registers. -/
def HeadDigitOpsStatement : Prop :=
  ∀ (k d : ℕ) (R : HeadReg k d),
    ∃ (inc dec zero full : HeadProg k Bool) (clear : HeadProg k Unit),
      HeadIncSpec R inc ∧ HeadDecSpec R dec ∧ HeadZeroSpec R zero ∧
      HeadFullSpec R full ∧ HeadClearSpec R clear

/-- Existence of a value transfer between disjoint head registers. -/
def HeadTransferStatement : Prop :=
  ∀ (k d : ℕ) (R S : HeadReg k d), HeadRegApart R S →
    ∃ P : HeadProg k Unit, HeadTransferSpec R S P

/-- Existence of radix-stack operations using disjoint main and scratch registers. -/
def HeadStackOpsStatement : Prop :=
  ∀ (k d g : ℕ) (R T : HeadReg k d), 2 ≤ g → HeadRegApart R T →
    ∃ (push : Fin g → HeadProg k Unit) (pop : HeadProg k (Fin g)),
      (∀ a, HeadPushSpec R T a (push a)) ∧ HeadPopSpec R T pop

/-- The input head is a digit of capacity n+2. For TM moves
use clipping rather than an illegal outward Holzer movement. -/
def headClippedDir : Logspace.Move → Logspace.InputSymbol → HolzerDir
  | .left, .leftEnd => .stay
  | .left, _ => .left
  | .right, .rightEnd => .stay
  | .right, _ => .right
  | .stay, _ => .stay

/-- Perform an ordinary input move with one selected head. -/
def headInputMove {k : ℕ} (i : Fin k) (m : Logspace.Move) :
    HeadProg k Unit :=
  headBind (.read i) (fun a => .act (headMoveAt i (headClippedDir m a)))

/-- Correctness of a head program implementing an input move. -/
def HeadInputMoveSpec {k : ℕ} (i : Fin k) (m : Logspace.Move)
    (P : HeadProg k Unit) : Prop :=
  HeadContract P (fun _ _ => True) (fun w p _ p' =>
    HeadFrame {i} p p' ∧
    (p' i).val = min (m.apply (p i).val) (w.length+1))

end Agafonov.Holzer
