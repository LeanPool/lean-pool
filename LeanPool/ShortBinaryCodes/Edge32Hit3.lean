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

public import LeanPool.ShortBinaryCodes.Rebuild32Q2Check32
public import LeanPool.ShortBinaryCodes.Hit32Mask
import all LeanPool.ShortBinaryCodes.Hit32Check1

/-!
Weight-20 transversals for exponent 3, mark 2. In the packed coefficient order
`32 * a + b` the alternating mask keeps the even slots. This compact expression
supplies the certificate data from the old table. We check every slot against
the marked words before counting. The weight-12 masks have a different meaning.
-/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Edge32.Y3
open Rebuild32.Q2.Check32 (linear quadratic words)
noncomputable section

/-- Candidate bits for weight-20 words that vanish at the given coordinate. -/
private def missed (i : Odd32.I) : ℕ :=
  Hit32.Check1.mask i &&& ((2 ^ 1024 - 1) / 3)

private theorem correct : Hit32.bitSpec missed linear quadratic := by decide +kernel

/-- Count four-sets hitting all weight-20 supports of this marked representative. -/
theorem hits_four : Hit32.transversals (Mark32.rep (false,2)) = 10085 := by
  rw [Hit32.compute words correct]
  decide +kernel

end
end LeanPool.ShortBinaryCodes.General.Edge32.Y3
