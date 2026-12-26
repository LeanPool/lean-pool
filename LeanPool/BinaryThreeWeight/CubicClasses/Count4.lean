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

/-! Independent finite data for representative 4. Every entry is checked. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Twist Bias

/-- Sign mask for representative 4 in the order used by readCube. -/
def signs4 : ℕ :=
  0xc39633660f5affaa3c69cc995a0faaff0f69ff99c3a533550f69ff99690f99ff * 2 ^ 256 +
    0xffffffffffffffffffffffff55555555ccffccffccffccffccffccff66556655

/-- Packed five-bit Walsh coefficients for representative 4. -/
def cache4 : ℕ :=
  0x306102050a102030a1020506102050a102050a1020506102050610204080c184 * 2 ^ 3328 +
    0x0814284080c284081418408142840814284081418408141850a1020306102050 * 2 ^ 3072 +
    0x6102030a10203061020306102030a102030a102040814284080c184080c28408 * 2 ^ 2816 +
    0x14184080c184080c184081418408141850810183081028508102830810183081 * 2 ^ 2560 +
    0x028308102830810183081018406142040a0c2040a14204060c2040a0c2040a0c * 2 ^ 2304 +
    0x204060c204060c20508101830810285081028308101830810283081028308101 * 2 ^ 2048 +
    0x8308101830810285081018508102830810185081018508101830810183081018 * 2 ^ 1792 +
    0x4081020408102040810204081020408102040810204081020408100040810204 * 2 ^ 1536 +
    0x0810204081020408102040810204081020408102040810004081020408102040 * 2 ^ 1280 +
    0x8102040810204081020408102040810204081000408102040810204081020408 * 2 ^ 1024 +
    0x1020408102040810204081020408002040810204081020408102040810204081 * 2 ^ 768 +
    0x0204041010408102040c10104081020408102040810204081020408102040410 * 2 ^ 512 +
    0x10408102040c1010408102040810204081020408102040810204041010408102 * 2 ^ 256 +
    0x040c101040810204081020408102040810204081020208082040810206080820

theorem input4 : ∀ t : Fin 512,
    signAt signs4 t.val = representative 4 (readCube 9 t.val) := by decide +kernel

theorem blocks4 : ValidBlocks signs4 cache4 := by
  unfold ValidBlocks
  decide +kernel

theorem count4 : hits signs4 512=301 := by
  rw [short_correct blocks4]
  decide +kernel

theorem total4 : coeff signs4 0 9 0= -184 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Four
