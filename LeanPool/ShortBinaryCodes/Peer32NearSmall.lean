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

public import LeanPool.ShortBinaryCodes.Peer32NearData

/-! Orbit and edge checks for steps zero, one and two. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem area0_0_1 : Area 0 stage0 0 1 0 32769 1 :=
  (scan_ok 0 stage0 1 0 0 32769 1 (by decide +kernel)).1

theorem done0_0_1 : Done 0 stage0 stage1 1 0 1 :=
  Done.single 0 stage0 stage1 1 0
    ((0x00000000000084000000880000008c0000009000000094000000980000009c00 <<< 768) +
     (0x0000a0000000a4000000a8000000ac000000b0000000b4000000b8000000bc00 <<< 512) +
     (0x0000c0000000c4000000c8000000cc000000d0000000d4000000d8000000dc00 <<< 256) +
     0x0000e0000000e4000000e8000000ec000000f0000000f4000000f80000008000)
    (by decide +kernel)

theorem area1_0_1 : Area 1 stage1 0 1 0 1024 31 :=
  (scan_ok 1 stage1 1 0 0 1024 31 (by decide +kernel)).1

theorem done1_0_1 : Done 1 stage1 stage2 5 0 1 :=
  Done.single 1 stage1 stage2 5 0
    ((0x000000000032006f0030004f002180900030802f00012c59002200700020380a <<< 768) +
     (0x0031000f000068990001d8390000845000200050000190100020f08a00110830 <<< 512) +
     (0x0031808f002100100000d47900221c2a00023419000040700001083000108450 <<< 256) +
     0x002080300021cc4a00022090001040700021646a001220900011901000400080)
    (by decide +kernel)

theorem area2_0_1 : Area 2 stage2 0 1 0 1420 155 :=
  (scan_ok 2 stage2 1 0 0 1420 155 (by decide +kernel)).1

theorem area2_1_2 : Area 2 stage2 1 2 1420 1434 155 :=
  (scan_ok 2 stage2 1 1 1420 1434 155 (by decide +kernel)).1

theorem area2_0_2 : Area 2 stage2 0 2 0 1434 310 :=
  area2_0_1.join area2_1_2
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area2_2_3 : Area 2 stage2 2 3 1434 2003 155 :=
  (scan_ok 2 stage2 1 2 1434 2003 155 (by decide +kernel)).1

theorem area2_0_3 : Area 2 stage2 0 3 0 2003 465 :=
  area2_0_2.join area2_2_3
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area2_3_4 : Area 2 stage2 3 4 2003 3326 155 :=
  (scan_ok 2 stage2 1 3 2003 3326 155 (by decide +kernel)).1

theorem area2_0_4 : Area 2 stage2 0 4 0 3326 620 :=
  area2_0_3.join area2_3_4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem area2_4_5 : Area 2 stage2 4 5 3326 32769 1 :=
  (scan_ok 2 stage2 1 4 3326 32769 1 (by decide +kernel)).1

theorem area2_0_5 : Area 2 stage2 0 5 0 32769 621 :=
  area2_0_4.join area2_4_5
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem done2_0_1 : Done 2 stage2 stage3 54 0 1 :=
  Done.single 2 stage2 stage3 54 0
    ((0x0000000000a1d8450210602302302c69029174490290c4940130308a0231503e <<< 768) +
     (0x0241807c03420c6401b1c86c02914c8f011248420270dc3501619c4600813419 <<< 512) +
     (0x00613c0d0012542500f0f83001c0ac82009164290071b048010190340191506b <<< 256) +
     0x0170507b006094140092209c00a0b43e0021e00602c15c0101512c940270248e)
    (by decide +kernel)

theorem done2_1_2 : Done 2 stage2 stage3 54 1 2 :=
  Done.single 2 stage2 stage3 54 1
    ((0x0000000002d2208d0101782d0001900202b0f4720142583d01d0bc410161c49c <<< 768) +
     (0x00b16c7b0031c4850021e04301f26c3000b0b065031118870300541402e12c57 <<< 512) +
     (0x00613c1e026268740121280f01b0a072020024750082406e02b20c7e01f1f843 <<< 256) +
     0x02f08c8003501032010184160151ec0b0011cc9500700c3d00f274240300a467)
    (by decide +kernel)

theorem done2_0_2 : Done 2 stage2 stage3 54 0 2 :=
  done2_0_1.join done2_1_2

theorem done2_2_3 : Done 2 stage2 stage3 54 2 3 :=
  Done.single 2 stage2 stage3 54 2
    ((0x000000000110303c0310ac8d00a0f43101c0b4950232508400410c1202215408 <<< 768) +
     (0x02a1a00b0271a898006044070350a4490000d4410220cc940051c80201917016 <<< 512) +
     (0x0061801103323c410182387401f0748f01d0c49301f10c6501c1306e01012811 <<< 256) +
     0x0212184a00f09c45004230470190682402211c3a01e1304f01301c7801b0d083)
    (by decide +kernel)

theorem done2_0_3 : Done 2 stage2 stage3 54 0 3 :=
  done2_0_2.join done2_2_3

theorem done2_3_4 : Done 2 stage2 stage3 54 3 4 :=
  Done.single 2 stage2 stage3 54 3
    ((0x0000000001e0b4950130e4740021cc8d01e1302400f138520131580602d1f80a <<< 768) +
     (0x0150f49703424c320091186a00c24010001190440250e0300321cc9300618008 <<< 512) +
     (0x00e2749500d1343602402c2e00b068770090a87d01a12c5801a068320281901d <<< 256) +
     0x02c2046601b08c2d0000481803306c4d014038490030c0820261888000b0e054)
    (by decide +kernel)

theorem done2_0_4 : Done 2 stage2 stage3 54 0 4 :=
  done2_0_3.join done2_3_4

theorem done2_4_5 : Done 2 stage2 stage3 54 4 5 :=
  Done.single 2 stage2 stage3 54 4
    ((0x00000000006084000060880000608c0000609000006094000060980000609c00 <<< 768) +
     (0x0060a0000060a4000060a8000060ac000060b0000060b4000060b8000060bc00 <<< 512) +
     (0x0060c0000060c4000060c8000060cc000060d0000060d4000060d8000060dc00 <<< 256) +
     0x0060e0000060e4000060e8000060ec000060f0000060f4000060f80000608000)
    (by decide +kernel)

theorem done2_0_5 : Done 2 stage2 stage3 54 0 5 :=
  done2_0_4.join done2_4_5

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
