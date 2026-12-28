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

/-! Two rank certificates for representative 0. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Seeds

/-- Packed table of a five-dimensional seed for representative 0 with weight-twelve rank 1. -/
def tableJ0R1 : ℕ :=
  (((0x271b28eb2b4d187e4d2b7e18417d4e8d88bbe1d284edd147e28bb721eedd87b4 <<< 768) +
    (0x1bbe822717e8b2b2718ed4d47dd8e441b41e4b1eb8487b8bde2e1dedd2782d78 <<< 512)) +
    ((0xf5630593f93535069f535360930563f55ac3ccaa5695fc3f30f39a593ca5aacc <<< 256) +
    0xc9c6af5fc5909fcaa3f6f9acafa0c939666666666a3056f30c56309500000000))

theorem seedJ0R1 : Checked (parent false false) 1 tableJ0R1 where
  rank := by decide
  add := by decide +kernel
  inside := rows false false 994 993 804 968 80 tableJ0R1 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

/-- Packed table of a five-dimensional seed for representative 0 with weight-twelve rank 2. -/
def tableJ0R2 : ℕ :=
  (((0x966969969a3f590388bbe1d284edd147fc593f65f00f0ff0e28bb721eedd87b4 <<< 768) +
    (0x6305c9af6f53f93a7dd741eb7181717e09359f5c0563afc917e717181bb1278d <<< 512)) +
    ((0x8dd84e1b818e7e8e930ac65f9f5cf6cae7e818e8ebbe287df93a90acf56ca039 <<< 256) +
    0x78b4ee2274e2deb7666666666a3056f31284b8d11ed288440c56309500000000))

theorem seedJ0R2 : Checked (parent false false) 2 tableJ0R2 where
  rank := by decide
  add := by decide +kernel
  inside := rows false false 994 900 993 488 624 tableJ0R2 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

end Seeds

end
end LeanPool.ShortBinaryCodes.General.Min32
