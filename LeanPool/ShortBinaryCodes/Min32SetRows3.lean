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

/-! Two rank certificates for representative 3. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Seeds

/-- Packed table of a five-dimensional seed for representative 3 with weight-twelve rank 2. -/
def tableJ3R2 : ℕ :=
  (((0xdd87441e841d47de9c5f0a36c5c509f6e27b21b8bbe12278a3a36f90fa396c50 <<< 768) +
    (0x9350fac6cacaf906d288b4ee8b12b72eacac9f60f5369ca0ed74d148b4eed288 <<< 512)) +
    ((0x6969969630f3955628b1d8be712bdb7e5695f3300f0ff0f0174dbd184ed7bed8 <<< 256) +
    0x27be284e7e242b8e666666663ffc65a618424de841d84e28599a03c000000000))

theorem seedJ3R2 : Checked (parent true true) 2 tableJ3R2 where
  rank := by decide
  add := by decide +kernel
  inside := rows true true 993 336 994 324 72 tableJ3R2 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

/-- Packed table of a five-dimensional seed for representative 3 with weight-twelve rank 3. -/
def tableJ3R3 : ℕ :=
  (((0x5695f3300f0ff0f09c36fa50c5acf990cc99f05a9503f39a063af93a5fa0fafa <<< 768) +
    (0x6969969630f39556a3ca9ff6fa509c36f36595fcaaff963c39c69c9c605c9f5c <<< 512)) +
    ((0x36c96c6c6f536facfc6a650ca5f066ccacc56f06f55f6cc6666666663ffc65a6 <<< 256) +
    0x093509ca50af0a0ac39600aa9a0c036a93390aa0caa30960599a03c000000000))

theorem seedJ3R3 : Checked (parent true true) 3 tableJ3R3 where
  rank := by decide
  add := by decide +kernel
  inside := rows true true 993 836 890 994 968 tableJ3R3 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

end Seeds

end
end LeanPool.ShortBinaryCodes.General.Min32
