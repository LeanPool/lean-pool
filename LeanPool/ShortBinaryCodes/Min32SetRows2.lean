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

public import LeanPool.ShortBinaryCodes.Min32SetRows

/-! Two rank certificates for representative 2. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Seeds

/-- Packed table of a five-dimensional seed for representative 2 with weight-twelve rank 1. -/
def tableJ2R1 : ℕ :=
  (((0xdd87441e1d84de477be2b821bbe122784b2de1878b2e7bdeed481db82d4b87e1 <<< 768) +
    (0x03fc956ac3ff0f33a5996955659af30c955630f35555aaaa3333ccccf3305695 <<< 512)) +
    ((0x2eb7128beeb488d288d2eeb448d174edb81db712781e2d4b1e784b2dde7bd174 <<< 256) +
    0xf0ccc3ff30cf59a656a93fc096aaa59966666666a665fc3fc0039a5900000000))

theorem seedJ2R1 : Checked (parent false true) 1 tableJ2R1 where
  rank := by decide
  add := by decide +kernel
  inside := rows false true 994 993 292 648 1008 tableJ2R1 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

/-- Packed table of a five-dimensional seed for representative 2 with weight-twelve rank 2. -/
def tableJ2R2 : ℕ :=
  (((0x1ed288bbded112e2f6ca09ca36c99393b8b7748478b4eedd50aff5f590ac6fac <<< 768) +
    (0x717e1817b17d824e996699665965033fd71be42817187e713f036559ff00ff00 <<< 512)) +
    ((0xe1d277bb21d1ede209caf6cac9c96c9347b78b8487b411ddafaf0af56fac90ac <<< 256) +
    0x8e7ee7174e7d7d4e66666666a665fc3f281b1b28e8188171c0039a5900000000))

theorem seedJ2R2 : Checked (parent false true) 2 tableJ2R2 where
  rank := by decide
  add := by decide +kernel
  inside := rows false true 994 560 993 964 8 tableJ2R2 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

end Seeds

end
end LeanPool.ShortBinaryCodes.General.Min32
