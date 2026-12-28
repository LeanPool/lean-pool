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

/-! One-step transition witnesses out of rows 9 to 17 at length 3. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem done3_9_10 : Done 3 stage3 stage4 304 9 10 :=
  Done.single 3 stage3 stage4 304 9
    ((0x000000000ae18c2812a120130b01d8410b32604c0a80284d0510d06f08e0f88f <<< 768) +
     (0x10909c6e05f1c4940d61b84a0dc09c96067074770ac13c9904b00c3704a1b898 <<< 512) +
     (0x02d0f03c08b1685d1271049601f1d09304a268730890404404c158310a20343d <<< 256) +
     0x12c2544e12002c340b30d84507f23c8905f0bc3a0d6268540de09c3e03200c54)
    (by decide +kernel)

theorem done3_10_11 : Done 3 stage3 stage4 304 10 11 :=
  Done.single 3 stage3 stage4 304 10
    ((0x000000000941e05e127060311040bc0507c0dc9405f114610dc040660ac03043 <<< 768) +
     (0x1292706e0a12186509124c531131cc360cf2749808f254600720b0690131083e <<< 512) +
     (0x07b160430ad204830b8024810030687c02e1081904d1cc250c402c450f50f09e <<< 256) +
     0x06722c1410021c990031c4320f31807e09c0f00b1151e85d05f2249b00b22c1e)
    (by decide +kernel)

theorem done3_9_11 : Done 3 stage3 stage4 304 9 11 :=
  done3_9_10.join done3_10_11

theorem done3_11_12 : Done 3 stage3 stage4 304 11 12 :=
  Done.single 3 stage3 stage4 304 11
    ((0x0000000011026c8a0e20305803a060660e10c02d0622644c0a6128470ae27071 <<< 768) +
     (0x0e10240a0200548f029068470361e0110022381e02a1b44a0201785b01112839 <<< 512) +
     (0x01318c7904d13c6f0de1a00c10219c9b0d624c60002088320991e49c0d601453 <<< 256) +
     0x09e1f4610dc0802b0dd14c790621844800b1ac2a06b0807b1031f01408612c58)
    (by decide +kernel)

theorem done3_9_12 : Done 3 stage3 stage4 304 9 12 :=
  done3_9_11.join done3_11_12

theorem done3_12_13 : Done 3 stage3 stage4 304 12 13 :=
  Done.single 3 stage3 stage4 304 12
    ((0x000000000342245910b0903012c0a83804e2246404822419024024090981e43e <<< 768) +
     (0x0021881103c1e89a0d81240606b058110d50bc780450bc880ae0a4380f92084a <<< 512) +
     (0x0d60f80b11f1a84c0d41e8320930a8870b51e82d07003c6f01e0481e1220d413 <<< 256) +
     0x0f12608d03604c6610d05c510b416c080c51507910902c8d04d0c85c02024454)
    (by decide +kernel)

theorem done3_9_13 : Done 3 stage3 stage4 304 9 13 :=
  done3_9_12.join done3_12_13

theorem done3_13_14 : Done 3 stage3 stage4 304 13 14 :=
  Done.single 3 stage3 stage4 304 13
    ((0x000000001152047a0541e091095030141161302f0ab1949c07d000250181f82b <<< 768) +
     (0x11c1e01b03e014090a610c2f0ce0447a0c805c2c03d0b077020154970a227401 <<< 512) +
     (0x11421c1004e1b4090f51145703c010290880b818075028790d61d09104e17086 <<< 256) +
     0x1140088d01d1304a0bd2681602c2643212c26c2002a1443d0450401e0f007497)
    (by decide +kernel)

theorem done3_9_14 : Done 3 stage3 stage4 304 9 14 :=
  done3_9_13.join done3_13_14

theorem done3_14_15 : Done 3 stage3 stage4 304 14 15 :=
  Done.single 3 stage3 stage4 304 14
    ((0x000000001131e00103f1b85d0ef0107a06a11c6608c1bc091120b49b06124c8e <<< 768) +
     (0x079084410960381c09924c380730046410d0705e02610c4e03b1bc3907e0f403 <<< 512) +
     (0x077034240f71205a0970783b1260f837075074770d6090300381944302f19846 <<< 256) +
     0x06504c030dd2785800c2188804d1e09b02d25c6b0641846807003c0b0e92240e)
    (by decide +kernel)

theorem done3_9_15 : Done 3 stage3 stage4 304 9 15 :=
  done3_9_14.join done3_14_15

theorem done3_15_16 : Done 3 stage3 stage4 304 15 16 :=
  Done.single 3 stage3 stage4 304 15
    ((0x000000000201c06c00123c3b036068320620909e0ad23079101044770be0806b <<< 768) +
     (0x06b048470990a8460be010941120bc311011b4380240147b0890dc8712922073 <<< 512) +
     (0x05f24092020260710d61b0650ce258910ce1208104d1e84e0680d08111501c31 <<< 256) +
     0x114278220a61646311d0908e0890388d12c0085c0281201701016c9e11406073)
    (by decide +kernel)

theorem done3_9_16 : Done 3 stage3 stage4 304 9 16 :=
  done3_9_15.join done3_15_16

theorem done3_16_17 : Done 3 stage3 stage4 304 16 17 :=
  Done.single 3 stage3 stage4 304 16
    ((0x000000000cc160430a904829071214231060a02f0ca1b44c0e50000207c06082 <<< 768) +
     (0x12605c161001780311a0dc700650f8050bc240940621a0821150f43900e22007 <<< 512) +
     (0x05e070010ad1b4170550044705e0a83205f13c961171188d06216c1a0062086c <<< 256) +
     0x1112048706a1409d0d20e82012c100100e21c05b07b10c8c011144000db25850)
    (by decide +kernel)

theorem done3_9_17 : Done 3 stage3 stage4 304 9 17 :=
  done3_9_16.join done3_16_17

theorem done3_17_18 : Done 3 stage3 stage4 304 17 18 :=
  Done.single 3 stage3 stage4 304 17
    ((0x000000000021d80f05f0e86c1012548510c05c570241348209b244090f312084 <<< 768) +
     (0x0c615c1b1080205c0d52508c0c71f4110e500060020114010ed0549805a09c31 <<< 512) +
     (0x032038430160783a1080586c1061f88511a078790fe0c84e02f160990ea12471 <<< 256) +
     0x03c04c34070234911102083711e0004d0ad04c810cf200190640686607814877)
    (by decide +kernel)

theorem done3_9_18 : Done 3 stage3 stage4 304 9 18 :=
  done3_9_17.join done3_17_18

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
