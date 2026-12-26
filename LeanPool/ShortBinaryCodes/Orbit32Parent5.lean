/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.ShortBinaryCodes.Orbit32Weight
import Mathlib.Tactic.FinCases

/-! The coordinate forms for the last ten rows of the power-5 parent.
Equality with those rows and the weights on all messages are checked in Lean. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32.Orbit32
open LeanPool.ShortBinaryCodes.General.Sep32
noncomputable section

/-- The explicit ten-input encoder for the noninitial rows of D5. -/
private def encode5 (x : Point) : Output :=
  ![0,
    x 0 + x 5,
    x 1 + x 5 + x 7,
    x 0 + x 1 + x 6 + x 7 + x 9,
    x 2 + x 5 + x 9,
    x 0 + x 2 + x 5 + x 8 + x 9,
    x 1 + x 2 + x 7,
    x 0 + x 1 + x 2 + x 6 + x 7 + x 8 + x 9,
    x 3 + x 5 + x 6 + x 7 + x 8 + x 9,
    x 0 + x 3 + x 8 + x 9,
    x 1 + x 3 + x 6 + x 9,
    x 0 + x 1 + x 3 + x 5 + x 6 + x 7,
    x 2 + x 3 + x 7 + x 9,
    x 0 + x 2 + x 3 + x 6 + x 8 + x 9,
    x 1 + x 2 + x 3 + x 5 + x 8,
    x 0 + x 1 + x 2 + x 3 + x 5 + x 7 + x 9,
    x 4 + x 7 + x 8,
    x 0 + x 4 + x 6 + x 7,
    x 1 + x 4 + x 5 + x 6 + x 7 + x 9,
    x 0 + x 1 + x 4 + x 5 + x 6 + x 7 + x 8,
    x 2 + x 4 + x 9,
    x 0 + x 2 + x 4 + x 5 + x 6 + x 9,
    x 1 + x 2 + x 4 + x 5 + x 6 + x 8 + x 9,
    x 0 + x 1 + x 2 + x 4 + x 6 + x 8,
    x 3 + x 4 + x 6 + x 7 + x 8,
    x 0 + x 3 + x 4 + x 6,
    x 1 + x 3 + x 4 + x 5 + x 7 + x 8 + x 9,
    x 0 + x 1 + x 3 + x 4 + x 5 + x 6,
    x 2 + x 3 + x 4 + x 8,
    x 0 + x 2 + x 3 + x 4 + x 5 + x 7 + x 8,
    x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 8,
    x 0 + x 1 + x 2 + x 3 + x 4 + x 7 + x 8 + x 9]

/-- The encoder for D5 as a binary linear map. -/
private def generator5 : Point →ₗ[B] Output where
  toFun := encode5
  map_add' x y := by
    funext r
    fin_cases r <;> simp [encode5] <;> ac_rfl
  map_smul' a x := by
    funext r
    fin_cases r <;> simp [encode5, smul_eq_mul, mul_add]

/-- Sum the 32 encoded bits for D5 as natural numbers. -/
private def total5 (a b c d e f g h i j : B) : ℕ :=
  Nat.add (bit (0)) (
  Nat.add (bit (a + f)) (
  Nat.add (bit (b + f + h)) (
  Nat.add (bit (a + b + g + h + j)) (
  Nat.add (bit (c + f + j)) (
  Nat.add (bit (a + c + f + i + j)) (
  Nat.add (bit (b + c + h)) (
  Nat.add (bit (a + b + c + g + h + i + j)) (
  Nat.add (bit (d + f + g + h + i + j)) (
  Nat.add (bit (a + d + i + j)) (
  Nat.add (bit (b + d + g + j)) (
  Nat.add (bit (a + b + d + f + g + h)) (
  Nat.add (bit (c + d + h + j)) (
  Nat.add (bit (a + c + d + g + i + j)) (
  Nat.add (bit (b + c + d + f + i)) (
  Nat.add (bit (a + b + c + d + f + h + j)) (
  Nat.add (bit (e + h + i)) (
  Nat.add (bit (a + e + g + h)) (
  Nat.add (bit (b + e + f + g + h + j)) (
  Nat.add (bit (a + b + e + f + g + h + i)) (
  Nat.add (bit (c + e + j)) (
  Nat.add (bit (a + c + e + f + g + j)) (
  Nat.add (bit (b + c + e + f + g + i + j)) (
  Nat.add (bit (a + b + c + e + g + i)) (
  Nat.add (bit (d + e + g + h + i)) (
  Nat.add (bit (a + d + e + g)) (
  Nat.add (bit (b + d + e + f + h + i + j)) (
  Nat.add (bit (a + b + d + e + f + g)) (
  Nat.add (bit (c + d + e + i)) (
  Nat.add (bit (a + c + d + e + f + h + i)) (
  Nat.add (bit (b + c + d + e + f + g + i))
    (bit (a + b + c + d + e + h + i + j))))))))))))))))))))))))))))))))

private theorem count5 (x : Point) :
    wt (generator5 x) = total5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) := by
  rw [countBits_eq]
  rfl

/-- Test a single message against the prescribed weight condition. -/
private def valid5 (a b c d e f g h i j : B) : Bool :=
  decide (
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 ∧ j = 0) ∨
    total5 a b c d e f g h i j = 12 ∨ total5 a b c d e f g h i j = 16 ∨
    total5 a b c d e f g h i j = 20)

/-- Kernel reduction on ten scalar variables covers all 1024 messages. -/
private theorem values5 : ∀ a b c d e f g h i j : B,
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 ∧ j = 0) ∨
    total5 a b c d e f g h i j = 12 ∨ total5 a b c d e f g h i j = 16 ∨
    total5 a b c d e f g h i j = 20 := by
  have checked :
      (both fun a => both fun b => both fun c => both fun d =>
       both fun e => both fun f => both fun g => both fun h => both fun i => both fun j =>
       valid5 a b c d e f g h i j) = true := by
    decide +kernel
  intro a b c d e f g h i j
  have first := both_at (both_at (both_at (both_at (both_at checked a) b) c) d) e
  have last := both_at (both_at (both_at (both_at (both_at first f) g) h) i) j
  exact of_decide_eq_true last

theorem good5 : Good rows5 := by
  apply good_of_encoder rows5 generator5 (by decide +kernel) (by decide +kernel)
  intro x hx
  rw [count5]
  rcases values5 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) with h|h
  · exfalso
    apply hx
    funext r
    rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    fin_cases r <;> simp_all
  · exact h

end
end LeanPool.ShortBinaryCodes.General.Sharp32.Orbit32
