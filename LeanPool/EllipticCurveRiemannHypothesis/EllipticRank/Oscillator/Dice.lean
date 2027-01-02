/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.RAvg

/-! # Hyperfinite bit strings and XOR translations -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Butterfly
open NSA

/-- The internal hypercube of bit strings of length `n`. -/
@[internal] def Dice (n : ℕˢ) : Obj := ★(Fin n → Bool)

namespace Dice
variable {n : ℕˢ}

instance : HFinite (Dice n) := by standardize; infer_instance
instance : Nonempty (Dice n) := by standardize; infer_instance

theorem card (n : ℕˢ) : hcard (Dice n) = 2 ^ n := by
  standardize
  simp [Nat.card_eq_fintype_card]

/-- The all-false bit string. -/
@[internal] def blank : Dice n := ★(fun _ => false)
/-- The bitwise XOR translation by `x`. -/
@[internal] def turn (x : Dice n) : Dice n ⟶ᵢ Dice n :=
  ★(fun y i => x i ^^ y i)

@[simp] theorem turn_twice (x y : Dice n) : turn x (turn x y) = y := by
  standardize
  funext i
  simp

theorem turn_inv (x : Dice n) : Function.Involutive (turn x) := turn_twice x

theorem turn_comm (x y : Dice n) : turn x y = turn y x := by
  standardize
  funext i
  exact Bool.xor_comm ..

theorem turn_assoc (x y z : Dice n) :
    turn (turn x y) z = turn x (turn y z) := by
  standardize
  funext i
  exact Bool.xor_assoc ..

@[simp] theorem turn_blank (x : Dice n) : turn blank x = x := by standardize; simp
@[simp] theorem turn_self (x : Dice n) : turn x x = blank := by standardize; simp

/-- The bit of `x` at position `k` is false. -/
@[internal] def plain (x : Dice n) (k : ℕˢ) : Prop :=
  ★(∀ i : Fin n, i.val = k → x i = false)

/-- The bit string with a single true bit at position `k`. -/
@[internal] def single (k : ℕˢ) : Dice n := ★(fun i => decide (i.val = k))
/-- Translation flipping the bit at position `k`. -/
abbrev switch (k : ℕˢ) := turn (single (n:=n) k)

/-- The bit string keeping the bits of `x` below position `k` and false elsewhere. -/
@[internal] def fore (x : Dice n) (k : ℕˢ) : Dice n :=
  ★(fun i => if i.val < k then x i else false)

@[simp] theorem fore_zero (x : Dice n) : fore x 0 = blank := by standardize; simp
@[simp] theorem fore_end (x : Dice n) : fore x n = x := by standardize; simp

theorem fore_plain (x : Dice n) (k : ℕˢ) (h : plain x k) :
    fore x (k+1) = fore x k := by
  standardize with h
  funext i
  split_ifs <;> first | rfl | omega | exact h i (by omega)

theorem fore_busy (x : Dice n) (k : ℕˢ) (h : ¬ plain x k) :
    fore x (k+1) = switch k (fore x k) := by
  standardize with h
  push Not at h
  obtain ⟨j,rfl,h⟩ := h
  funext i
  by_cases e : i = j
  · simp [e,h]
  simp only [show (i.val = j.val) = False by exact eq_false (e <| Fin.ext ·)]
  simp [show i.val < j.val + 1 ↔ i.val < j.val by omega]

@[legal] theorem legal_turn : Legal (@turn n) := by legal
@[legal] theorem legal_fore : Legal (@fore n) := by legal

end Dice
end OAI.NumberTheory.RankCircuits.Butterfly
