/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CarrySetGates

/-! # Finite gated sums on bounded-width registers, including failed tests -/

@[expose] public section

namespace C200.Coding.InnerBits
open Finset

/-- Bounded natural-valued conditional accumulator. The choice bits come
from actual Boolean predicates and the actual multiply-adder folds them
against the table. No scalar addition occurs inside this evaluator. -/
def sumIfW (H n : ℕ) (a : Fin n → List Bool) (g : Fin n → Bool × ℕ) : List Bool × ℕ :=
  let q := dotBits H a (fun i => [(g i).1]) (List.finRange n)
  (pad H q.1, q.2 + (∑ i : Fin n, (g i).2) + 2 * H + 1)

/-- The same run returns the exact unwrapped natural sum when it fits, with
a single charge for evaluating each guard, even when its mass is zero. -/
theorem sumIfW_spec (H n : ℕ) (pos : 0 < H) (a : Fin n → List Bool) (g : Fin n → Bool × ℕ)
    (width : ∀ i, (a i).length ≤ H) (B : ℕ) (price : ∀ i, (g i).2 ≤ B)
    (fit : (∑ i : Fin n, if (g i).1 then value (a i) else 0) < 2 ^ H) :
    value (sumIfW H n a g).1 = (∑ i : Fin n, if (g i).1 then value (a i) else 0) ∧
      (sumIfW H n a g).1.length = H ∧ (sumIfW H n a g).2 ≤ n * (macPrice H + B) + 2 * H + 1 :=
  by
  have s :=
    dotBits_spec H a (fun i => [(g i).1]) width (fun _ => by simp; omega) (List.finRange n)
  have unit (i : Fin n) :
    value (a i) * value [(g i).1] = (if (g i).1 then value (a i) else 0) := by
    cases (g i).1 <;> simp [value]
  have sum :
    ((List.finRange n).map (fun x => value (a x) * value [(g x).1])).sum =
      ∑ i : Fin n, if (g i).1 then value (a i) else 0 :=
    by
    change ((List.ofFn (fun i : Fin n => i)).map _).sum = _
    simp [unit, Fin.sum_ofFn, Function.comp_def]
  have q := s.1
  rw [sum] at q
  have v :=
    q.eq_of_lt_of_lt
      ((value_fits _).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) s.2.1)) fit
  refine
    ⟨by simp only [sumIfW, (pad_spec ..).2, v, Nat.mod_eq_of_lt fit], (pad_spec ..).1, ?_⟩
  have p := sum_le_sum (s := univ) (fun (i : Fin n) _ => price i)
  have p' : (∑ i : Fin n, (g i).2) ≤ n * B := by simpa using p
  have c := s.2.2; rw [List.length_finRange] at c
  unfold sumIfW; dsimp only; rw [Nat.mul_add]; omega

end C200.Coding.InnerBits
