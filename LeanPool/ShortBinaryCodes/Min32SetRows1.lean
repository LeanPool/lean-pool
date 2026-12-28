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

/-! Two rank certificates for representative 1. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Min32
open Finset Sharp32 Sharp32.Orbit32
open Odd32 (digits load idx pop xor_add addTable digits_add pop_eq)
open Odd32.Tables (in_table five)
noncomputable section

namespace Seeds

/-- Packed table of a five-dimensional seed for representative 1 with weight-twelve rank 2. -/
def tableJ1R2 : ℕ :=
  (((0x7b122eb8d2782d78b2d47e181bbe7dd8eedd87b447b78474271bd7148e71d4d4 <<< 768) +
    (0xa53cccaa0c56cf6a6cfa9c0ac5909fca30f365a699996666f9353506505f36c6 <<< 512)) +
    ((0x2b4d187e82271bbee28b48de4be14b1ebe82b17217e8b2b27744e1d2de2ee212 <<< 256) +
    0xf563fa6c5c09f9ac3ca5aacc95cfa90c60ac5360c9c650a0a96a03c000000000))

theorem seedJ1R2 : Checked (parent true false) 2 tableJ1R2 where
  rank := by decide
  add := by decide +kernel
  inside := rows true false 41 823 993 930 804 tableJ1R2 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

/-- Packed table of a five-dimensional seed for representative 1 with weight-twelve rank 3. -/
def tableJ1R3 : ℕ :=
  (((0x27721b4e1e22d2ee3f036a560653a3f64747dede7e17177e5f36afc666666666 <<< 768) +
    (0xb2bdb2428bed7be2aaccc35a939c0afad28877d2ebd8be72caf906caf3a9cf6a <<< 512)) +
    ((0xd4dbd424ed8b1d84ccaaa53cf5fa6c9cb4ee11b48dbed814ac9f60ac95cfa90c <<< 256) +
    0x41147d287844b48859650c306035c5902121b8b8187171183950c9a000000000))

theorem seedJ1R3 : Checked (parent true false) 3 tableJ1R3 where
  rank := by decide
  add := by decide +kernel
  inside := rows true false 229 584 208 993 994 tableJ1R3 (by decide +kernel)
  zero := by decide +kernel
  low := by decide +kernel

end Seeds

end
end LeanPool.ShortBinaryCodes.General.Min32
