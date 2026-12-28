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

public import LeanPool.BinaryThreeWeight.CubicClasses.WalshBlocks
public import LeanPool.BinaryThreeWeight.CubicClasses.WalshProof

/-! Independent finite data for representative 0. Every entry is checked. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Twist Bias

/-- Sign mask for representative 0 in the order used by readCube. -/
def signs0 : ℕ :=
  0xffffffaaffffffaaffffffaacccccc99ffffffaaff00ff55ffffffaacc33cc66 * 2 ^ 256 +
    0xffffffaaffffffaaffff0055cccc3366f0f0f0a5f00ff05af0f00f5ac33c3c96

/-- Packed five-bit Walsh coefficients for representative 0. -/
def cache0 : ℕ :=
  0x4081020408142840810204081428408102040814284081020408140840810204 * 2 ^ 3328 +
    0x0814284081020408142840810204081428408102040814084081020408142840 * 2 ^ 3072 +
    0x8102040814284081020408142840810204081408408102030610204081020306 * 2 ^ 2816 +
    0x102040810203061020408102030e102040810204081428408102040814284081 * 2 ^ 2560 +
    0x02040814284081020408140840810204080c1840810204080c1840810204080c * 2 ^ 2304 +
    0x3840810204080c18408102040814284081020408142840810204081428408102 * 2 ^ 2048 +
    0x04081408408102050a1020408102050a102040810205021020408102050a1020 * 2 ^ 1792 +
    0x4081020408142840810204081428408102040814284081020408140840810204 * 2 ^ 1536 +
    0x08142840810204081428408102040814284081020408140840810204080c1840 * 2 ^ 1280 +
    0x810204080c3840810204080c1840810204080c18408102050a10204081020502 * 2 ^ 1024 +
    0x1020408102050a1020408102050a10204080c1840810204080c1840810204080 * 2 ^ 768 +
    0xc1840810204080c3840810204081428408102040814284081020408140840810 * 2 ^ 512 +
    0x2040814284081020408142840810204081408408102040814284081020408142 * 2 ^ 256 +
    0x840810205021020408102050a1020408102050a1020408102050a10204081020

theorem input0 : ∀ t : Fin 512,
    signAt signs0 t.val = representative 0 (readCube 9 t.val) := by decide +kernel

theorem blocks0 : ValidBlocks signs0 cache0 := by
  unfold ValidBlocks
  decide +kernel

theorem count0 : hits signs0 512=303 := by
  rw [short_correct blocks0]
  decide +kernel

theorem total0 : coeff signs0 0 9 0= -184 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Four
