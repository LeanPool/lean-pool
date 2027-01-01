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

public import LeanPool.ShortBinaryCodes.Universal
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-! An extremal length-32 binary code. The restricted coordinate maps of
the attaining code are nonzero and pairwise distinct. -/

@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sharp32

/-- All nonzero words have weight 12, 16 or 20. -/
def Allowed (C : Space 32) : Prop :=
  ∀ x : C, x ≠ 0 → wt x.val = 12 ∨ wt x.val = 16 ∨ wt x.val = 20

/-- The coordinate functionals are nonzero and pairwise distinct. -/
def Projective (C : Space 32) : Prop :=
  (∀ i : Fin 32, ∃ x : C, x.val i ≠ 0) ∧
  (∀ i j : Fin 32, i ≠ j → ∃ x : C, x.val i ≠ x.val j)

/-- The code contains a word of each of the three specified weights. -/
def AllThree (C : Space 32) : Prop :=
  (∃ x : C, wt x.val = 12) ∧ (∃ x : C, wt x.val = 16) ∧ (∃ x : C, wt x.val = 20)

/-- The ten input bits of the encoder. -/
private abbrev Input := Fin 10 → ZMod 2
/-- The 32 output bits of the encoder. -/
private abbrev Output := Fin 32 → ZMod 2

/-- One displayed coordinate per column, numbered from zero. -/
private def encode (x : Input) : Output :=
  ![x 0,
    x 5,
    x 0 + x 1 + x 8,
    x 1 + x 5 + x 6 + x 7 + x 8,
    x 0 + x 2 + x 6 + x 8,
    x 2 + x 5 + x 6 + x 7 + x 8 + x 9,
    x 0 + x 1 + x 2 + x 5 + x 6 + x 7 + x 9,
    x 1 + x 2 + x 7,
    x 0 + x 3 + x 6 + x 8 + x 9,
    x 3 + x 5 + x 8 + x 9,
    x 0 + x 1 + x 3 + x 5 + x 6,
    x 1 + x 3 + x 6 + x 7,
    x 0 + x 2 + x 3 + x 5 + x 8,
    x 2 + x 3 + x 6 + x 7 + x 8 + x 9,
    x 0 + x 1 + x 2 + x 3 + x 5 + x 7,
    x 1 + x 2 + x 3 + x 7 + x 9,
    x 0 + x 4 + x 6 + x 7 + x 8,
    x 4 + x 6 + x 9,
    x 0 + x 1 + x 4 + x 6 + x 7 + x 9,
    x 1 + x 4 + x 7 + x 8,
    x 0 + x 2 + x 4 + x 8 + x 9,
    x 2 + x 4 + x 9,
    x 0 + x 1 + x 2 + x 4 + x 5 + x 7 + x 9,
    x 1 + x 2 + x 4 + x 5 + x 6 + x 8 + x 9,
    x 0 + x 3 + x 4 + x 6,
    x 3 + x 4 + x 7 + x 8 + x 9,
    x 0 + x 1 + x 3 + x 4 + x 5 + x 6 + x 8,
    x 1 + x 3 + x 4 + x 5 + x 6 + x 9,
    x 0 + x 2 + x 3 + x 4 + x 5 + x 7 + x 8,
    x 2 + x 3 + x 4 + x 5 + x 6 + x 7,
    x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 9,
    x 1 + x 2 + x 3 + x 4 + x 5 + x 7 + x 8 + x 9]

/-- The linear map given by the explicit encoder. -/
private def generator : Input →ₗ[ZMod 2] Output where
  toFun := encode
  map_add' x y := by
    funext r
    fin_cases r <;> simp [encode] <;> ac_rfl
  map_smul' a x := by
    funext r
    fin_cases r <;> simp [encode, smul_eq_mul, mul_add]

/-- Natural number indicator of a nonzero digit. -/
private def bit (x : ZMod 2) : ℕ := if x ≠ 0 then 1 else 0

/-- Expanded Hamming weight for ten input bits. The lemma count connects
this arithmetic expression to the weight of the actual linear map. -/
private def total (a b c d e f g h i j : ZMod 2) : ℕ :=
  Nat.add (bit (a)) (
  Nat.add (bit (f)) (
  Nat.add (bit (a + b + i)) (
  Nat.add (bit (b + f + g + h + i)) (
  Nat.add (bit (a + c + g + i)) (
  Nat.add (bit (c + f + g + h + i + j)) (
  Nat.add (bit (a + b + c + f + g + h + j)) (
  Nat.add (bit (b + c + h)) (
  Nat.add (bit (a + d + g + i + j)) (
  Nat.add (bit (d + f + i + j)) (
  Nat.add (bit (a + b + d + f + g)) (
  Nat.add (bit (b + d + g + h)) (
  Nat.add (bit (a + c + d + f + i)) (
  Nat.add (bit (c + d + g + h + i + j)) (
  Nat.add (bit (a + b + c + d + f + h)) (
  Nat.add (bit (b + c + d + h + j)) (
  Nat.add (bit (a + e + g + h + i)) (
  Nat.add (bit (e + g + j)) (
  Nat.add (bit (a + b + e + g + h + j)) (
  Nat.add (bit (b + e + h + i)) (
  Nat.add (bit (a + c + e + i + j)) (
  Nat.add (bit (c + e + j)) (
  Nat.add (bit (a + b + c + e + f + h + j)) (
  Nat.add (bit (b + c + e + f + g + i + j)) (
  Nat.add (bit (a + d + e + g)) (
  Nat.add (bit (d + e + h + i + j)) (
  Nat.add (bit (a + b + d + e + f + g + i)) (
  Nat.add (bit (b + d + e + f + g + j)) (
  Nat.add (bit (a + c + d + e + f + h + i)) (
  Nat.add (bit (c + d + e + f + g + h)) (
  Nat.add (bit (a + b + c + d + e + f + j))
    (bit (b + c + d + e + f + h + i + j))))))))))))))))))))))))))))))))

/-- Count the nonzero digits recursively. -/
private def countBits : (n : ℕ) → (Fin n → ZMod 2) → ℕ
  | 0, _ => 0
  | n+1, w => bit (w 0) + countBits n (fun r => w r.succ)

private theorem countBits_eq (n : ℕ) (w : Fin n → ZMod 2) :
    wt w = countBits n w := by
  induction n with
  | zero => simp [wt, countBits]
  | succ n ih =>
    rw [countBits, ← ih, wt, wt, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    rfl

private theorem count (x : Input) :
    wt (encode x) = total (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) := by
  rw [countBits_eq]
  rfl

/-- Check both elements of the binary field without synthesizing nested decision instances. -/
private def both (f : ZMod 2 → Bool) : Bool := f 0 && f 1

private theorem both_at {f : ZMod 2 → Bool} (h : both f = true) (x : ZMod 2) : f x = true := by
  have casesBit : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide +kernel
  obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
  rcases casesBit x with rfl | rfl
  · exact h0
  · exact h1

/-- Test a single message against the prescribed weight condition. -/
private def valid (a b c d e f g h i j : ZMod 2) : Bool :=
  decide (
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 ∧ j = 0) ∨
    total a b c d e f g h i j = 12 ∨ total a b c d e f g h i j = 16 ∨
    total a b c d e f g h i j = 20)

/-- Kernel reduction on ten scalar variables covers all 1024 messages. -/
private theorem values : ∀ a b c d e f g h i j : ZMod 2,
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0 ∧ j = 0) ∨
    total a b c d e f g h i j = 12 ∨ total a b c d e f g h i j = 16 ∨
    total a b c d e f g h i j = 20 := by
  have checked :
      (both fun a => both fun b => both fun c => both fun d =>
       both fun e => both fun f => both fun g => both fun h => both fun i => both fun j =>
       valid a b c d e f g h i j) = true := by
    decide +kernel
  intro a b c d e f g h i j
  have first := both_at (both_at (both_at (both_at (both_at checked a) b) c) d) e
  have last := both_at (both_at (both_at (both_at (both_at first f) g) h) i) j
  exact of_decide_eq_true last

private theorem weights (x : Input) (hx : x ≠ 0) :
    wt (encode x) = 12 ∨ wt (encode x) = 16 ∨ wt (encode x) = 20 := by
  rw [count]
  rcases values (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) (x 8) (x 9) with h|h
  · exfalso
    apply hx
    funext r
    rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    fin_cases r <;> simp_all
  · exact h

private theorem inj : Function.Injective generator := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have w := weights x h
  change encode x = 0 at hx
  simp [hx, wt] at w

/-- Coordinate basis vector in the input space. -/
private def unit (r : Fin 10) : Input := fun i => if i = r then 1 else 0

/-- Images of the coordinate basis vectors under the encoder. -/
private def rows (r : Fin 10) := encode (unit r)

private theorem row_mem (r : Fin 10) : rows r ∈ generator.range :=
  ⟨unit r, rfl⟩

private theorem separates : Projective generator.range := by
  constructor
  · have h : ∀ i : Fin 32, ∃ r : Fin 10, rows r i ≠ 0 := by decide +kernel
    intro i
    obtain ⟨r, hr⟩ := h i
    exact ⟨⟨_, row_mem r⟩, hr⟩
  · have h : ∀ i j : Fin 32, i ≠ j → ∃ r : Fin 10, rows r i ≠ rows r j := by
      decide +kernel
    intro i j hij
    obtain ⟨r, hr⟩ := h i j hij
    exact ⟨⟨_, row_mem r⟩, hr⟩

private theorem realizes (w : ℕ) (x : Input) (h : wt (encode x) = w) :
    ∃ y : generator.range, wt y.val = w :=
  ⟨⟨encode x, x, rfl⟩, h⟩

private theorem occurs : AllThree generator.range :=
  ⟨realizes 12 ![0,1,0,0,0,1,0,0,0,0] (by rw [count]; decide +kernel),
   realizes 16 ![1,0,0,0,0,0,0,0,0,0] (by rw [count]; decide +kernel),
   realizes 20 ![1,1,0,0,0,1,0,0,0,0] (by rw [count]; decide +kernel)⟩

/-- Maximum dimension ten even with zero or repeated coordinates permitted.
The maximum is attained with distinct nonzero coordinates and all three weights. -/
theorem optimal :
    (∀ C : Space 32, Allowed C → Module.finrank (ZMod 2) C ≤ 10) ∧
    ∃ C : Space 32, Allowed C ∧ Module.finrank (ZMod 2) C = 10 ∧
      Projective C ∧ AllThree C := by
  refine ⟨fun C h => length32 C h, generator.range, ?_, ?_, separates, occurs⟩
  · rintro ⟨_, x, rfl⟩ h
    exact weights x (by intro he; subst x; exact h (Subtype.ext (map_zero _)))
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]

end LeanPool.ShortBinaryCodes.General.Sharp32
