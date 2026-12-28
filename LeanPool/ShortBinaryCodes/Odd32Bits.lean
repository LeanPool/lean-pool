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

public import LeanPool.ShortBinaryCodes.Mass32Defs
public import Mathlib.Data.Nat.Bits

/-! Checked arithmetic on 32-bit vectors. No native evaluation. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Odd32
open Finset Sep32 Sharp32 Mass32
open Class32 (supp cancelFun)
noncomputable section

/-- Coordinate labels from 0 to 31. -/
abbrev I := Fin 32

open scoped Classical in
/-- Read the low 32 bits of a natural number as a binary word. -/
def digits (x : ℕ) : W := fun i => if x.testBit i.val then 1 else 0

open scoped Classical in
theorem xor_add (a b : ℕ) : digits (a ^^^ b) = digits a + digits b := by
  funext i
  simp only [digits, Nat.testBit_xor, Pi.add_apply]
  exact (by decide : ∀ u v : Bool, (if u ^^ v then (1:ZMod 2) else 0) =
      (if u then 1 else 0) + (if v then 1 else 0)) _ _

/-- The word with a single nonzero coordinate at the indicated position. -/
def unit (a : I) : W := digits (1 <<< a.val)

open scoped Classical in
theorem unit_value (a i : I) : unit a i = if i = a then 1 else 0 :=
  (by decide +kernel : ∀ a i : I, unit a i = if i = a then 1 else 0) a i

theorem unit_pull (p : P) (i : I) : pull p (unit (p i)) = unit i := by
  funext j
  change unit (p i) (p j) = unit i j
  simp only [unit_value,p.injective.eq_iff]

open scoped Classical in
/-- Number of set bits among the lowest n positions. -/
private def countBits (n r : ℕ) := ∑ i ∈ range n, if r.testBit i then 1 else (0:ℕ)

private theorem halves (n m r : ℕ) :
    countBits (n+m) r = countBits n r + countBits m (r >>> n) := by
  simp only [countBits, sum_range_add, Nat.testBit_shiftRight]

/-- Population count of the low byte, read from a table of four-bit entries. -/
def pop8 (r : ℕ) : ℕ :=
  (((0x8776766576656554766565546554544376656554655454436554544354434332 <<< 768) +
    (0x7665655465545443655454435443433265545443544343325443433243323221 <<< 512) +
    (0x7665655465545443655454435443433265545443544343325443433243323221 <<< 256) +
    0x6554544354434332544343324332322154434332433232214332322132212110)
    >>> (4 * (r % 256))) % 16

private theorem pop8_eq (r : ℕ) : pop8 r = countBits 8 r := by
  have h : ∀ u : Fin 256, pop8 u.val = countBits 8 u.val := by decide +kernel
  have h' := h ⟨r % 256,Nat.mod_lt _ (by decide)⟩
  simp only [pop8,Nat.mod_mod] at h'
  refine h'.trans ?_
  apply sum_congr rfl
  intro i hi
  rw [show 256 = (2:ℕ)^8 from rfl,Nat.testBit_mod_two_pow]
  simp [mem_range.mp hi]

/-- Population count of the low 32 bits, evaluated one byte at a time. -/
def pop (r : ℕ) := pop8 r + pop8 (r >>> 8) + pop8 (r >>> 16) + pop8 (r >>> 24)

open scoped Classical in
theorem pop_eq (x : ℕ) : pop x = wt (digits x) := by
  have h : wt (digits x) = countBits 32 x := by
    unfold wt countBits
    rw [card_filter,← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    cases e : x.testBit i.val <;> simp [digits,e]
  rw [h,halves 24 8,halves 16 8,halves 8 8]
  simp only [pop,pop8_eq]

/-- Each table consists of 32 words packed in little-endian order. -/
def load (tab : ℕ) (i : I) := (tab >>> (32*i.val)) % 4294967296

/-- Reduce a natural number modulo 32 to obtain a coordinate label. -/
def idx (x : ℕ) : I := ⟨x % 32,Nat.mod_lt _ (by decide)⟩

/-- Bitwise exclusive or of five-bit labels. -/
def join (a b : I) := idx (a.val ^^^ b.val)

/-- Exclusive or of labels corresponds to exclusive or of packed table entries. -/
abbrev addTable (tab : ℕ) :=
  ∀ i j : I, load tab (join i j) = load tab i ^^^ load tab j

theorem digits_add {t : ℕ} (h : addTable t) (a b : I) :
    digits (load t (join a b)) = digits (load t a) + digits (load t b) := by
  rw [h a b,xor_add]

end
end LeanPool.ShortBinaryCodes.General.Odd32
