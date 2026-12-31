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

public import LeanPool.ShortBinaryCodes.Peer32Overlap

/-! The four noncentral two-step orbit representatives. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer
open Sep32 Metric
noncomputable section

variable {E : Space 32}

/-- Vertices represented by a row of the two-step table. -/
def pairRow (i : ℕ) := image 2 (cell stage2 i)

theorem overlap_0 (e : E ∈ pairRow 0) : overlap D3 E = 2 := by
  have g : ClosedRow 2 (cell stage2 0) stage3 54
      ((0x0000000000a1d8450210602302302c69029174490290c4940130308a0231503e <<< 768) +
       (0x0241807c03420c6401b1c86c02914c8f011248420270dc3501619c4600813419 <<< 512) +
       (0x00613c0d0012542500f0f83001c0ac82009164290071b048010190340191506b <<< 256) +
       0x0170507b006094140092209c00a0b43e0021e00602c15c0101512c940270248e) := by
    decide +kernel
  exact (hit_count (area2_0_5.1 0 (by decide) (by decide)).1 g e).trans (by decide +kernel)

theorem overlap_1 (e : E ∈ pairRow 1) : overlap D3 E = 1 := by
  have g : ClosedRow 2 (cell stage2 1) stage3 54
      ((0x0000000002d2208d0101782d0001900202b0f4720142583d01d0bc410161c49c <<< 768) +
       (0x00b16c7b0031c4850021e04301f26c3000b0b065031118870300541402e12c57 <<< 512) +
       (0x00613c1e026268740121280f01b0a072020024750082406e02b20c7e01f1f843 <<< 256) +
       0x02f08c8003501032010184160151ec0b0011cc9500700c3d00f274240300a467) := by
    decide +kernel
  exact (hit_count (area2_0_5.1 1 (by decide) (by decide)).1 g e).trans (by decide +kernel)

theorem overlap_2 (e : E ∈ pairRow 2) : overlap D3 E = 2 := by
  have g : ClosedRow 2 (cell stage2 2) stage3 54
      ((0x000000000110303c0310ac8d00a0f43101c0b4950232508400410c1202215408 <<< 768) +
       (0x02a1a00b0271a898006044070350a4490000d4410220cc940051c80201917016 <<< 512) +
       (0x0061801103323c410182387401f0748f01d0c49301f10c6501c1306e01012811 <<< 256) +
       0x0212184a00f09c45004230470190682402211c3a01e1304f01301c7801b0d083) := by
    decide +kernel
  exact (hit_count (area2_0_5.1 2 (by decide) (by decide)).1 g e).trans (by decide +kernel)

theorem overlap_3 (e : E ∈ pairRow 3) : overlap D3 E = 1 := by
  have g : ClosedRow 2 (cell stage2 3) stage3 54
      ((0x0000000001e0b4950130e4740021cc8d01e1302400f138520131580602d1f80a <<< 768) +
       (0x0150f49703424c320091186a00c24010001190440250e0300321cc9300618008 <<< 512) +
       (0x00e2749500d1343602402c2e00b068770090a87d01a12c5801a068320281901d <<< 256) +
       0x02c2046601b08c2d0000481803306c4d014038490030c0820261888000b0e054) := by
    decide +kernel
  exact (hit_count (area2_0_5.1 3 (by decide) (by decide)).1 g e).trans (by decide +kernel)

end
end LeanPool.ShortBinaryCodes.General.Peer32.Layer
