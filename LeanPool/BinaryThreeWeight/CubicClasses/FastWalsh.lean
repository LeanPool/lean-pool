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

public import LeanPool.BinaryThreeWeight.CubicClasses.FullCoverage

/-! An exact integer Walsh computation on a bit vector, indexed in binary order. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Twist Bias Finset

/-- Read a sign from a bit mask, with a set bit denoting −1. -/
def signAt (p i : ℕ) : ℤ := if p.testBit i then -1 else 1

/-- Recursive integer Walsh coefficient on a block of consecutive inputs. -/
def coeff (p t : ℕ) : ℕ → ℕ → ℤ
  | 0, a => signAt p a
  | n+1, a =>
    let f := coeff p t n a
    let g := coeff p t n (a+2^n)
    if t.testBit n then f-g else f+g

/-- Indicator that an integer coefficient has absolute value eight. -/
def mark8 (v : ℤ) : ℕ := if v=8 ∨ v= -8 then 1 else 0

/-- Count coefficients of absolute value eight in an initial range of frequencies. -/
def hits (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => hits p n + mark8 (coeff p n 9 0)

/-- Read the low n bits into the cube, most significant of those bits first. -/
def readCube (n i : ℕ) : Cube n := fun j => if i.testBit (n-1-j.val) then 1 else 0

/-- Encode a binary vector with its first coordinate as the most significant bit. -/
def address : (n : ℕ) → Cube n → ℕ
  | 0, _ => 0
  | n+1, x => (x 0).val * 2^n + address n (Fin.tail x)

end LeanPool.BinaryThreeWeight.Unrestricted.Four
