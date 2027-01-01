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

/-! Independent finite data for representative 1. Every entry is checked. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Twist Bias

/-- Sign mask for representative 1 in the order used by readCube. -/
def signs1 : ℕ :=
  0x87870f0f7777ffff7887f00f887700ffdd7755ffdd7755ff2277aaff2277aaff * 2 ^ 256 +
    0x87870f0f7777ffff87870f0f7777ffffdd7755ffdd7755ffdd7755ffdd7755ff

/-- Packed five-bit Walsh coefficients for representative 1. -/
def cache1 : ℕ :=
  0x4081020408102030a14184081020408102040810205060c08408102040810204 * 2 ^ 3328 +
    0x081020408102030a14184081020408102040810205060c0830a1418408102040 * 2 ^ 3072 +
    0x8102040810205060c08408102040810204081020408102030a14184081020408 * 2 ^ 2816 +
    0x102040810205060c0840810204081020408102030a1418408102040810204081 * 2 ^ 2560 +
    0x020506141840810204080810408102030a141840810204081020408102050614 * 2 ^ 2304 +
    0x184081020408081040810204081020408102030a141840810204080810408102 * 2 ^ 2048 +
    0x0506141840810204081020408102030a14184081020408081040810205061418 * 2 ^ 1792 +
    0x4081020408102030a14184081020408102040810205060c08408102040810204 * 2 ^ 1536 +
    0x081020408102030a14184081020408102040810205060c084081020408102030 * 2 ^ 1280 +
    0xa14184081020408102040810205060c08408102040810204081020408102030a * 2 ^ 1024 +
    0x14184081020408102040810205060c08408102030a1418408102040810204081 * 2 ^ 768 +
    0x020506141840810204080810408102030a141840810204081020408102050614 * 2 ^ 512 +
    0x1840810204080810408102030a14184081020408102040810205061418408102 * 2 ^ 256 +
    0x04080810408102030a1418408102040810204081020506141840810204080810

theorem input1 : ∀ t : Fin 512,
    signAt signs1 t.val = representative 1 (readCube 9 t.val) := by decide +kernel

theorem blocks1 : ValidBlocks signs1 cache1 := by
  unfold ValidBlocks
  decide +kernel

theorem count1 : hits signs1 512=343 := by
  rw [short_correct blocks1]
  decide +kernel

theorem total1 : coeff signs1 0 9 0= -184 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Four
