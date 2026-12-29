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

public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check32
public import LeanPool.ShortBinaryCodes.Hit32Mask

/-!
Compute the weight-20 transversal count directly from the marked word tables.
The mask uses the same coefficient-pair numbering as `Hit32.cell`.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Edge32.Y3
open Hit32 (bitSpec bits cell)
open Odd32 (I idx pop)
open Rebuild32.Q2.Check32 (linear quadratic words)
noncomputable section

private def packBits (bit : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if bit n then 2 ^ n else 0) ||| packBits bit n

private theorem testBit_packBits (bit : ℕ → Bool) (n j : ℕ) :
    (packBits bit n).testBit j = (decide (j < n) && bit j) := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    rw [packBits, Nat.testBit_or, ih]
    by_cases h : j = n
    · subst j
      cases bit n <;> simp
    · have bound : j < n + 1 ↔ j < n := ⟨by omega, by omega⟩
      cases bit n
      · simp [bound]
      · simp [bound, Ne.symm h]

/-- Pack the marked words of weight 20 that vanish at coordinate `i`.
Bit `cell a b` refers to the word at the pair of table indices `a, b`. -/
private def missedMask (l q : ℕ) (i : I) : ℕ :=
  packBits (fun j =>
    let w := bits l q (idx (j / 32)) (idx j)
    decide (pop w = 20) && !w.testBit i.val) 1024

private theorem missedMask_spec (l q : ℕ) : bitSpec (missedMask l q) l q := by
  intro a b i
  have ha := a.isLt
  have hb := b.isLt
  have hcell : cell a b < 1024 := by unfold cell; omega
  have row : idx (cell a b / 32) = a := by
    apply Fin.ext
    simp only [idx, cell]
    omega
  have column : idx (cell a b) = b := by
    apply Fin.ext
    simp only [idx, cell]
    omega
  simp [missedMask, testBit_packBits, hcell, row, column]

/-- Count four-sets hitting all weight-20 supports of this marked representative. -/
theorem hits_four : Hit32.transversals (Mark32.rep (false,2)) = 10085 := by
  rw [Hit32.compute words (missedMask_spec linear quadratic)]
  decide +kernel

end
end LeanPool.ShortBinaryCodes.General.Edge32.Y3
