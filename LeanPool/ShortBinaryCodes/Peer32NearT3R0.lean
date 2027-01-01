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

/-! One-step transition witnesses out of rows 0 to 8 at length 3. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem done3_0_1 : Done 3 stage3 stage4 304 0 1 :=
  Done.single 3 stage3 stage4 304 0
    ((0x000000000ad2146c06213c030290ec1b02c0883d0691b8120c609c060b302469 <<< 768) +
     (0x06e030070840242e0ca25c2d0ec174170ae1b444028270620c403c1b0160ec82 <<< 512) +
     (0x03d0a44f12e1e4790fd1ac7c0e91807908606c230ed0a48503c04c240d21007a <<< 256) +
     0x0d60341a0d31d4180691ec130a61485812b2442c09d1143b0410600602f2248a)
    (by decide +kernel)

theorem done3_1_2 : Done 3 stage3 stage4 304 1 2 :=
  Done.single 3 stage3 stage4 304 1
    ((0x0000000012d0801b03d0ac010141942a0d613c6c05f0d09112012c2b01a03815 <<< 768) +
     (0x0b82189c0380e8511271186901301c4110a12c6a04e16c1b02e25c3e04a05c0b <<< 512) +
     (0x0a60981404f1a8320411702d01b1f0160351d06b0621443c081020650dd03c33 <<< 256) +
     0x0070c82500e184391262246906c1d48508c240130a21cc760c1120880c71dc1e)
    (by decide +kernel)

theorem done3_0_2 : Done 3 stage3 stage4 304 0 2 :=
  done3_0_1.join done3_1_2

theorem done3_2_3 : Done 3 stage3 stage4 304 2 3 :=
  Done.single 3 stage3 stage4 304 2
    ((0x000000000a601c6e021184220621706a0c10a08e0460347d05f1701c09523403 <<< 768) +
     (0x12901466017254450b015494099044960050b85b0d6144230e4224630a61005e <<< 512) +
     (0x0b32406804007853046278170fd0b4020e50349b0820548704f1b00512d0ac66 <<< 256) +
     0x07912c2c0f605c7d08501c280ef1500210201c280042741b0990c80505317083)
    (by decide +kernel)

theorem done3_0_3 : Done 3 stage3 stage4 304 0 3 :=
  done3_0_2.join done3_2_3

theorem done3_3_4 : Done 3 stage3 stage4 304 3 4 :=
  Done.single 3 stage3 stage4 304 3
    ((0x0000000006612c310d625c3d0830c8990f81904406216429081000180c11c818 <<< 768) +
     (0x11a0d42908813c100000188f1030c826069198900701ec7c0c71700f00b16895 <<< 512) +
     (0x01d19c580e01542e0240ec8702e200981130f02b069120810cc0882f12717442 <<< 256) +
     0x0e62045e0c52405d08b1c07608c0ec300a403c50068130420101d80612e11c7e)
    (by decide +kernel)

theorem done3_0_4 : Done 3 stage3 stage4 304 0 4 :=
  done3_0_3.join done3_3_4

theorem done3_4_5 : Done 3 stage3 stage4 304 4 5 :=
  Done.single 3 stage3 stage4 304 4
    ((0x0000000006a148530d115c520f40408907b0501309d2489a00e2288c0ad09c7a <<< 768) +
     (0x0e80b80e1240d47c0700681d069148850251389006e048830da1a47111206020 <<< 512) +
     (0x04e250470402304f0ad19c0610a1f80102309c3a1070489a0101688109a15082 <<< 256) +
     0x0ca19c980911c0270140649410f1f41c0041582410f0f04a01c0086f01618828)
    (by decide +kernel)

theorem done3_0_5 : Done 3 stage3 stage4 304 0 5 :=
  done3_0_4.join done3_4_5

theorem done3_5_6 : Done 3 stage3 stage4 304 5 6 :=
  Done.single 3 stage3 stage4 304 5
    ((0x0000000008616c9a0ad1540e02f2009000d13c4f00315c9310a1a0800d50e421 <<< 768) +
     (0x020244350da0781809403c8409c250551071107d0df2288f0e826c8f0dd0c068 <<< 512) +
     (0x05802c830960c4500870880d0140e8660e211c650000b8250db1c02c0be1cc0f <<< 256) +
     0x02d00c9804c1e84d0550704f049010540572185311213c680b10245c12e1c028)
    (by decide +kernel)

theorem done3_0_6 : Done 3 stage3 stage4 304 0 6 :=
  done3_0_5.join done3_5_6

theorem done3_6_7 : Done 3 stage3 stage4 304 6 7 :=
  Done.single 3 stage3 stage4 304 6
    ((0x000000000d62006f0d60004f0ad180900d60802f05f12c590ad200700ad0380a <<< 768) +
     (0x0d61000f05f0689905f1d83905f084500ad0005005f190100ad0f08a06210830 <<< 512) +
     (0x0d61808f0ad1001005f0d4790ad21c2a05f2341905f0407005f1083006208450 <<< 256) +
     0x0ad080300ad1cc4a05f22090062040700ad1646a062220900621901012f00080)
    (by decide +kernel)

theorem done3_0_7 : Done 3 stage3 stage4 304 0 7 :=
  done3_0_6.join done3_6_7

theorem done3_7_8 : Done 3 stage3 stage4 304 7 8 :=
  Done.single 3 stage3 stage4 304 7
    ((0x0000000004f0e0680950247e0311c0191001d8160992709904720c2e0de06461 <<< 768) +
     (0x05f138750c514898033118040f30908507111c6004e164310ac2547d01721c73 <<< 512) +
     (0x1291c43101f2605d016200960c10205c061064530e50e05a08e1dc2c0b821026 <<< 256) +
     0x0fb19020018090271071a4550c200c25089174350620709d0912702a04d21027)
    (by decide +kernel)

theorem done3_0_8 : Done 3 stage3 stage4 304 0 8 :=
  done3_0_7.join done3_7_8

theorem done3_8_9 : Done 3 stage3 stage4 304 8 9 :=
  Done.single 3 stage3 stage4 304 8
    ((0x00000000106014820220b87411d0f8780b326c960ec1249a0100a8450201f05c <<< 768) +
     (0x0441c02a0dc1dc181250046b0671d46606315c7b11d1dc090620f85508b20818 <<< 512) +
     (0x0990f47106b264590950a84b0d212c0e0bb174880680a0350ba0a44504d04898 <<< 256) +
     0x0f62306305f1d00f07c18c9a0fa2183e01a2348f07e1445303122c2d00308040)
    (by decide +kernel)

theorem done3_0_9 : Done 3 stage3 stage4 304 0 9 :=
  done3_0_8.join done3_8_9

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
