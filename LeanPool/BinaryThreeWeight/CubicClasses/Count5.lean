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

/-! Independent finite data for representative 5. Every entry is checked. -/

@[expose] public section
namespace LeanPool.BinaryThreeWeight.Unrestricted.Four
open Twist Bias

/-- Sign mask for representative 5 in the order used by readCube. -/
def signs5 : ℕ :=
  0x3f956ac03f95953f6a6a3f3f95953f3fc06a6ac03f95953f95953f3f95953f3f * 2 ^ 256 +
    0xaa0055ff55ff55ff0000ffffffffffff55ff55ff55ff55ffffffffffffffffff

/-- Packed five-bit Walsh coefficients for representative 5. -/
def cache5 : ℕ :=
  0x40810204081020306142850a14285060c2830a0c284081020408102030a14185 * 2 ^ 3328 +
    0x061418408102040810204081020408102050a0c183060c184081020408102050 * 2 ^ 3072 +
    0xa0c183060c184081020408102030a141850614184081020408102030a1418506 * 2 ^ 2816 +
    0x14184081020408102050a0c183060c185060c2830a0c28408102040810204081 * 2 ^ 2560 +
    0x0204081020306142850a142830a1418506141840810204081020408102040810 * 2 ^ 2304 +
    0x2050a0c183060c184081020408102030a141850614184081020408102050a0c1 * 2 ^ 2048 +
    0x83060c184081020408102030a141850614184081020408102050a0c183060c18 * 2 ^ 1792 +
    0x4081020408181040810204080810408102040810204081020408102040810204 * 2 ^ 1536 +
    0x0810204081020408102040810204081810408102040808104081020408102040 * 2 ^ 1280 +
    0x8102040810004081020408102040810204081020408102040810204081020408 * 2 ^ 1024 +
    0x1020408102040810204081020408100040810204081020408102040810204081 * 2 ^ 768 +
    0x0204081810408102040808104081020408102040810204081020408102040818 * 2 ^ 512 +
    0x1040810204080810408102040810204081020408102040810204081020408102 * 2 ^ 256 +
    0x0408100040810204081020408102040810204081020408102040810204081000

theorem input5 : ∀ t : Fin 512,
    signAt signs5 t.val = representative 5 (readCube 9 t.val) := by decide +kernel

theorem blocks5 : ValidBlocks signs5 cache5 := by
  unfold ValidBlocks
  decide +kernel

theorem count5 : hits signs5 512=323 := by
  rw [short_correct blocks5]
  decide +kernel

theorem total5 : coeff signs5 0 9 0= -184 := by decide +kernel

end LeanPool.BinaryThreeWeight.Unrestricted.Four
