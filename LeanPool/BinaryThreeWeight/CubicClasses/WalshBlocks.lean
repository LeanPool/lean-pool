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

public import LeanPool.BinaryThreeWeight.CubicClasses.FastWalsh
import Mathlib.Tactic.Ring

/-! Cache only the low five bits. Each of the 512 cached values is certified. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Twist Bias Finset

/-- Decode one signed coefficient from the packed seven-bit fields. -/
def block (c t a : ℕ) : ℤ :=
  ((c >>> (7*(a+t))) % 128 : ℕ) - (32 : ℤ)

/-- Each stored field agrees with the corresponding five-bit computation. -/
def ValidBlocks (p c : ℕ) : Prop :=
  ∀ a : Fin 16, ∀ t : Fin 32, block c t.val (32*a.val)=coeff p t.val 5 (32*a.val)

/-- Compute the remaining Walsh stages using the packed five-bit coefficients. -/
def upper (c t : ℕ) : ℕ → ℕ → ℤ
  | 0, a => block c (t%32) a
  | n+1, a =>
    let f := upper c t n a
    let g := upper c t n (a + 2^(n+5))
    if t.testBit (n+5) then f-g else f+g

theorem low (p t a n : ℕ) (h : n ≤ 5) : coeff p (t%32) n a = coeff p t n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have k : (t%32).testBit n = t.testBit n := by
      rw [show 32=2^5 from rfl,Nat.testBit_mod_two_pow]
      simp [show n<5 by omega]
    conv => rhs; rw [coeff]
    rw [coeff,k,ih _ (by omega),ih _ (by omega)]

theorem upper_correct {p c : ℕ} (h : ValidBlocks p c) (t n a : ℕ)
    (b : a + 2 ^ n ≤ 16) : upper c t n (32*a) = coeff p t (n+5) (32*a) := by
  induction n generalizing a with
  | zero => exact (h ⟨a,by simp at b; omega⟩ ⟨t%32,by omega⟩).trans (low _ _ _ _ (by decide))
  | succ n ih =>
    rw [pow_succ] at b
    rw [upper,show n+1+5=n+5+1 by omega,coeff,ih a (by omega)]
    have e : 32*a + 2^(n+5)=32*(a+2^n) := by rw [pow_add]; ring
    rw [e,ih _ (by omega)]

/-- Count coefficients of magnitude eight using the four remaining Walsh stages. -/
def shortHits (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => shortHits c n + mark8 (upper c n 4 0)

theorem short_correct {p c : ℕ} (h : ValidBlocks p c) (n : ℕ) :
    hits p n=shortHits c n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hits,shortHits,ih]
    exact congrArg (fun v => shortHits c n + mark8 v) (upper_correct h n 4 0 (by decide)).symm

end LeanPool.BinaryThreeWeight.Unrestricted.Four
