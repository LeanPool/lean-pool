/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdRawPair

/-! # Bounded gates for the fixed arithmetic of a thermal parameter box
A small nonnegative straight-line algebra suffices, since signed input magnitudes
can be split without GCD or real-number branching. Width and work are functions of
the syntax and input bit height, not of hidden numerical conditioning. -/

@[expose] public section

namespace C200.Coding.InnerBits
/-- Native operations needed for cross-multiplying rectangular rational inputs.
`cut x y` is truncated natural subtraction. -/
inductive BXop where
  | plus
  | times
  | cut
  | max
  deriving DecidableEq
/-- An expression with named unsigned input tapes. -/
inductive BExpr (V : Type) where
  | zero
  | one
  | arg (j : V)
  | bin (op : BXop) (a c : BExpr V)
namespace BExpr
/-- Mathematical interpretation of the specified straight-line circuit. -/
def eval {V} (f : V → ℕ) : BExpr V → ℕ
  | .zero => 0
  | .one => 1
  | .arg j => f j
  | .bin op a b =>
    match op with
    | .plus => eval f a + eval f b
    | .times => eval f a * eval f b
    | .cut => eval f a - eval f b
    | .max => max (eval f a) (eval f b)
/-- Linear input-width envelope for the wires of a fixed syntax tree. -/
def width {V} (h : ℕ) : BExpr V → ℕ
  | .zero | .one => 1
  | .arg _ => h
  | .bin _ a b => 2 * width h a + width h b + 2
/-- Explicit quadratic cost per operation in its output bit-width envelope. -/
def stepPay (w : ℕ) : ℕ :=
  32 * (w + 1) ^ 2
/-- Sum of the actual subcircuits' conservative gate and routing caps. -/
def pay {V} (h : ℕ) : BExpr V → ℕ
  | .zero | .one => 1
  | .arg _ => h
  | .bin _ a b => pay h a + pay h b + stepPay (2 * width h a + width h b + 2)
/-- Evaluate one straight-line binary operation on bit tapes and record its fee. -/
def opTape (op : BXop) (w : ℕ) (a b : List Bool) : EndpointWord :=
  match op with
  | .plus =>
    let z := InnerBits.plus a b false;
    ⟨z.1, z.2 + 2 * w⟩
  | .times =>
    let z := InnerBits.times a b;
    ⟨z.1, z.2 + 2 * w⟩
  | .cut =>
    let z := clampTape w a b;
    ⟨z.1, z.2⟩
  | .max =>
    let c := compareWords a b true;
    ⟨if c.1 then b else a, c.2 + 2 * w⟩
/-- Fixed schedule evaluated on actual little-endian words; charge every subtree, even if
two syntactically identical subexpressions are evaluated independently. -/
def tape {V} (h : ℕ) (f : V → ℕ) : BExpr V → EndpointWord
  | .zero => ⟨[], 1⟩
  | .one => ⟨[true], 1⟩
  | .arg j => ⟨word h (f j), h⟩
  | .bin op a b =>
    let x := tape h f a;
    let y := tape h f b
    let z := opTape op (2 * width h a + width h b + 2) x.bits y.bits
    ⟨z.bits, x.pay + y.pay + z.pay⟩
private theorem op_ok (op : BXop) {a b : List Bool} {wa wb : ℕ} (aw : a.length ≤ wa)
    (bw : b.length ≤ wb) :
    let w := 2 * wa + wb + 2;
    let z := opTape op w a b
    value z.bits =
        (match op with
        | .plus => value a + value b
        | .times => value a * value b
        | .cut => value a - value b
        | .max => max (value a) (value b)) ∧
      z.bits.length ≤ w ∧ z.pay ≤ stepPay w :=
  by
  let w := 2 * wa + wb + 2
  have ax : a.length ≤ w := by dsimp [w]; omega
  have bx : b.length ≤ w := by dsimp [w]; omega
  have m : max a.length b.length ≤ w := max_le ax bx
  have linear : 16 * (w + 1) ≤ stepPay w := by unfold stepPay; nlinarith
  cases op
  · obtain ⟨v, l, c⟩ := plus_spec a b false
    refine
      ⟨by change value (plus a b false).1 = value a + value b; simpa using v, by
        change (plus a b false).1.length ≤ w; rw [l]; dsimp [w]; omega, ?_⟩
    change (plus a b false).2 + 2 * w ≤ stepPay w; rw [c]; omega
  · obtain ⟨v, l⟩ := times_value_width a b
    refine ⟨v, l.trans (by omega), ?_⟩
    have bnd : (times a b).2 ≤ w * (18 * w + 1) :=
      (times_gates a b).trans (Nat.mul_le_mul ax (by omega))
    change (times a b).2 + 2 * w ≤ stepPay w; unfold stepPay; nlinarith only [bnd]
  · obtain ⟨v, l, c⟩ := clampTape_ok ax bx
    exact ⟨v, l, c.trans linear⟩
  · have cc := compareWords_spec a b true
    have rate : (compareWords a b true).2 + 2 * w ≤ stepPay w := by rw [cc.2]; omega
    by_cases e : (compareWords a b true).1 = true
    · have le : value a ≤ value b := (cc.1.mp e).elim Nat.le_of_lt (fun v => v.1.le)
      simp only [opTape, e, ite_true, max_eq_right le]; exact ⟨True.intro, bx, rate⟩
    · have le : value b ≤ value a := le_of_not_gt (fun v => e (cc.1.mpr (Or.inl v)))
      simp only [opTape, e, max_eq_left le]; exact ⟨rfl, ax, rate⟩
/-- The actual compiled bit program computes the exact mathematical expression and returns
bounded width and total gates; h specifies only its original input words. -/
theorem tape_ok {V} {f : V → ℕ} {h : ℕ} (hf : ∀ j, f j < 2 ^ h) (e : BExpr V) :
    let z := tape h f e
    value z.bits = eval f e ∧ z.bits.length ≤ width h e ∧ z.pay ≤ pay h e :=
  by
  induction e with
  | zero => simp [tape, value, eval, pay, width]
  | one => simp [tape, value, eval, pay, width]
  | arg j => have s := word_spec h (f j) (hf j); exact ⟨s.1, s.2.le, le_rfl⟩
  | bin op a b ah bh =>
    obtain ⟨av, aw, ac⟩ := ah; obtain ⟨bv, bw, bc⟩ := bh
    obtain ⟨z, l, c⟩ := op_ok op aw bw
    refine ⟨?_, l, Nat.add_le_add (Nat.add_le_add ac bc) c⟩
    change value (opTape _ _ _ _).bits = _
    rw [z, av, bv]; cases op <;> rfl
end BExpr
end C200.Coding.InnerBits
