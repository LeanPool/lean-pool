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

public import LeanPool.ShortBinaryCodes.Tail32Spec
public import LeanPool.ShortBinaryCodes.Odd32

/-! No-carry arithmetic for 186 parallel intersection tests. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Sieve32
open Finset Mark32 Sharp32 Sharp32.Orbit32 Sep32 Pin32
noncomputable section

/-- A four-bit position in the parallel test for the 186 weight-twenty words. -/
abbrev Lane := Fin 186

/-- A packed one in each four-bit lane. -/
def one : ℕ :=
  ((0x0000001111111111111111111111111111111111111111111111111111111111 <<< 512) +
    ((0x1111111111111111111111111111111111111111111111111111111111111111 <<< 256) +
    0x1111111111111111111111111111111111111111111111111111111111111111))
/-- A mask with the highest bit of each four-bit lane set. -/
def high : ℕ :=
  ((0x0000008888888888888888888888888888888888888888888888888888888888 <<< 512) +
    ((0x8888888888888888888888888888888888888888888888888888888888888888 <<< 256) +
    0x8888888888888888888888888888888888888888888888888888888888888888))
/-- At least one of the four-bit counters has reached eight. -/
def hit (x : ℕ) := (x &&& high) != 0

/-- The positional weight of the specified base-sixteen digit. -/
def place (j : Lane) := 2 ^ (4*j.val)

/-- The specified lane holds z, with a bound on z and the packed lower lanes. -/
def pack (x b z : ℕ) (j : Lane) : Prop :=
  15 * (x % place j) ≤ b * place j ∧ x / place j % 16 = z ∧ z ≤ b

instance (x b z : ℕ) (j : Lane) : Decidable (pack x b z j) := by
  unfold pack
  infer_instance

open scoped Classical in
theorem add_pack {a b x y z t : ℕ} {j : Lane}
    (h : pack x a z j) (g : pack y b t j) (w : a + b < 15) :
    pack (x + y) (a + b) (z + t) j := by
  have pos : 0 < place j := Nat.two_pow_pos _
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨g1,g2,g3⟩ := g
  have s := Nat.mul_lt_mul_of_pos_right w pos
  rw [Nat.add_mul] at s
  have nd : x % place j + y % place j < place j := by omega
  refine ⟨?_,?_,by omega⟩
  · rw [Nat.add_mod, Nat.mod_eq_of_lt nd,Nat.add_mul]
    omega
  · rw [Nat.add_div pos,ite_eq_right (not_le.mpr nd),add_zero,Nat.add_mod,h2,g2,
      Nat.mod_eq_of_lt (by omega : z+t < 16)]

open scoped Classical in
private theorem mask (n : ℕ) (h : high.testBit n) :
    ∃ j : Lane, n = 3 + 4 * j.val := by
  have hn : n < 744 := by
    by_contra! c
    -- Beyond the last lane, read the bit from the empty upper part.
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le c
    have empty : high >>> 744 = 0 := by decide +kernel
    rw [← Nat.testBit_shiftRight, empty, Nat.zero_testBit] at h
    contradiction
  have p : ∀ i : Fin 744, high.testBit i.val = true → i.val % 4 = 3 := by decide +kernel
  have q : n % 4 = 3 := p ⟨n,hn⟩ h
  exact ⟨⟨n/4,by omega⟩,by simp; omega⟩

open scoped Classical in
theorem exists_high {x : ℕ} (h : hit x) :
    ∃ j : Lane, 8 ≤ x / place j % 16 := by
  obtain ⟨n,w⟩ : ∃ n, (x &&& high).testBit n = true := by
    by_contra! q
    have z : x &&& high = 0 := Nat.eq_of_testBit_eq (fun n => by
      have p := q n
      simp_all only [Nat.zero_testBit, Bool.not_eq_true])
    simp [hit,z] at h
  rw [Nat.testBit_and,Bool.and_eq_true] at w
  obtain ⟨j,rfl⟩ := mask _ w.2
  have a := w.1
  rw [← Nat.testBit_div_two_pow,Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at a
  refine ⟨j,?_⟩
  unfold place
  norm_num at a
  omega

end
end LeanPool.ShortBinaryCodes.General.Sieve32
