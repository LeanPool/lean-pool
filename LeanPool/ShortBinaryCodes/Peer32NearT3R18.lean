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

/-! One-step transition witnesses out of rows 18 to 26 at length 3. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem done3_18_19 : Done 3 stage3 stage4 304 18 19 :=
  Done.single 3 stage3 stage4 304 18
    ((0x000000000282746902e21c280d000c6a0142503c1290c82708705c0102d0844c <<< 768) +
     (0x105178790ae1cc661102202505d110260770ec0d0860706f0b51946a0621b412 <<< 512) +
     (0x0af1c40d09f12c6100e044080871781e027044380050a0330d01cc020dd0780e <<< 256) +
     0x01b00428037140530c71cc7c04404c2d09b25c330361703808d0304a0021b094)
    (by decide +kernel)

theorem done3_19_20 : Done 3 stage3 stage4 304 19 20 :=
  Done.single 3 stage3 stage4 304 19
    ((0x000000000722341407f0307a0be0e86d08913c5d0dd204490d61a80610711894 <<< 768) +
     (0x009164350b40287205f04c2612102c5e04c1f0920fd108490ed104500c41e821 <<< 512) +
     (0x10916c020651f89610c1b42d0ec218200d620c4209011c8811e2185312906899 <<< 256) +
     0x0ad0605e04a110150ef1286503e068041101002101f1f0060a22484307901c22)
    (by decide +kernel)

theorem done3_18_20 : Done 3 stage3 stage4 304 18 20 :=
  done3_18_19.join done3_19_20

theorem done3_20_21 : Done 3 stage3 stage4 304 20 21 :=
  Done.single 3 stage3 stage4 304 20
    ((0x000000000180244a0aa1f4990480e89701f0288a0700204004206c3d01021c16 <<< 768) +
     (0x049048600d60447c0a71a8410271cc840e51c07e0da03442054008960520248f <<< 512) +
     (0x03f0309906b1ac630790e4760650107b1221d4300e30c4910022681501e22c26 <<< 256) +
     0x080100590c02483104d1a4150252542303b11c330620c88501004c4011f0a069)
    (by decide +kernel)

theorem done3_18_21 : Done 3 stage3 stage4 304 18 21 :=
  done3_18_20.join done3_20_21

theorem done3_21_22 : Done 3 stage3 stage4 304 21 22 :=
  Done.single 3 stage3 stage4 304 21
    ((0x0000000003d1403c1271500d0ce1a08b11a020360691bc660b916c9004121880 <<< 768) +
     (0x0f50788d07625c580160202c0621401b11f0304e0a90e0740460d88d09a0a404 <<< 512) +
     (0x0a80406603e1f87d0e2250060c61300b05f1943e0ee06c0702e1b41d0d620428 <<< 256) +
     0x0281a0850bb1b81b0000ac5a0a30249503a23077122258790ef1201e02f27025)
    (by decide +kernel)

theorem done3_18_22 : Done 3 stage3 stage4 304 18 22 :=
  done3_18_21.join done3_21_22

theorem done3_22_23 : Done 3 stage3 stage4 304 22 23 :=
  Done.single 3 stage3 stage4 304 22
    ((0x000000000a1128200130906c0531648f09a0a0460581cc6505f10c6e00716877 <<< 768) +
     (0x12c0f054051050950c71808a126054900dc1487c0610380d08823c7112411484 <<< 512) +
     (0x0290046503d164670310202f0a9278560050d07804e00c0000316c8701b24c23 <<< 256) +
     0x1231d4760b10348300b224310de18c8d062164270ed05c3208c174230c91c457)
    (by decide +kernel)

theorem done3_18_23 : Done 3 stage3 stage4 304 18 23 :=
  done3_18_22.join done3_22_23

theorem done3_23_24 : Done 3 stage3 stage4 304 23 24 :=
  Done.single 3 stage3 stage4 304 23
    ((0x0000000009d01c160a316c580c60e4430ae000830df0649602823c5311c08078 <<< 768) +
     (0x0b7198690e921852104278980861f02c08c0741200b1743712326c350010244f <<< 512) +
     (0x00d1ac7611015c361230802d11b100900070282b0182607a06325c9202f06031 <<< 256) +
     0x0a2124070f11dc231191f85305f02c580871407908a0809908f010630e127034)
    (by decide +kernel)

theorem done3_18_24 : Done 3 stage3 stage4 304 18 24 :=
  done3_18_23.join done3_23_24

theorem done3_24_25 : Done 3 stage3 stage4 304 24 25 :=
  Done.single 3 stage3 stage4 304 24
    ((0x000000000790806e05b1bc900200d0050c51480f0871482210302c2201101069 <<< 768) +
     (0x02c1d86502b08c301021309e0fb26c6f1080009a03b2448f03a2441b0460ac9c <<< 512) +
     (0x0ee2506f1080b07605221c1d012278860ad08c520641801104d2107010320c59 <<< 256) +
     0x0021807b06d1cc9007a16c8007b1b80d0241e46f05c1508f0fe274010490d84a)
    (by decide +kernel)

theorem done3_18_25 : Done 3 stage3 stage4 304 18 25 :=
  done3_18_24.join done3_24_25

theorem done3_25_26 : Done 3 stage3 stage4 304 25 26 :=
  Done.single 3 stage3 stage4 304 25
    ((0x000000000d12188e09d2106803a0c80d0ad0149b12a144300290d8200cd15c59 <<< 768) +
     (0x0fd0383710b0482a02a1245205f1e8570252540b06e1488c02d1c08303709c92 <<< 512) +
     (0x11c040920981c46e0e41b01702e0a48d08f1882103c1743d0ad1e00f0f517052 <<< 256) +
     0x0ea168860b91446d02b0145d0630401310c1e4100fd16c6b081124930b808c95)
    (by decide +kernel)

theorem done3_18_26 : Done 3 stage3 stage4 304 18 26 :=
  done3_18_25.join done3_25_26

theorem done3_26_27 : Done 3 stage3 stage4 304 26 27 :=
  Done.single 3 stage3 stage4 304 26
    ((0x000000000dd14c760c624c8f070188100480b8500242280e02e054150381f82f <<< 768) +
     (0x0811ac7b0e4180330b2198100860846204c2182e0ce1605000c0b40303f12877 <<< 512) +
     (0x0961e4880b61988f0d6014960531ec10066144170ef0740e0d50a43c0e20d89d <<< 256) +
     0x0d6194751121c40b0a02342b0011bc490fc000190a20107003e2046a0e321458)
    (by decide +kernel)

theorem done3_18_27 : Done 3 stage3 stage4 304 18 27 :=
  done3_18_26.join done3_26_27

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
