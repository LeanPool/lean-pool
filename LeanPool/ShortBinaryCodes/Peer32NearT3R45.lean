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

/-! One-step transition witnesses out of rows 45 to 53 at length 3. -/
@[expose] public section
namespace LeanPool.ShortBinaryCodes.General.Peer32.Layer

theorem done3_45_46 : Done 3 stage3 stage4 304 45 46 :=
  Done.single 3 stage3 stage4 304 45
    ((0x0000000008e214260fa25831052270990ee214120250d0580de178140ca0b481 <<< 768) +
     (0x01124490124080550d61100705b1808d1180285e0620bc2103a1a06201321c08 <<< 512) +
     (0x0d01f02312e0b43400e110320db2041400e1d484103268810b31a45210707022 <<< 256) +
     0x0800a02f09a0589e0670b06210300c1a0730f46d0b61509d0c82547602d18847)
    (by decide +kernel)

theorem done3_46_47 : Done 3 stage3 stage4 304 46 47 :=
  Done.single 3 stage3 stage4 304 46
    ((0x0000000008a16c9a06d1180f0100dc64029078180d20a86a03303c520cb1e03a <<< 768) +
     (0x0e410c120d01ac080a11cc5c0e9218880d20dc32005120310db0688609e22c4d <<< 512) +
     (0x0ca1f0790e01f02b0b80380a00f1702d0e12709d09a098321032245b0621946f <<< 256) +
     0x0ce1945c0151e03d02218c2d0e61708403b1b0520f5088990601101611225879)
    (by decide +kernel)

theorem done3_45_47 : Done 3 stage3 stage4 304 45 47 :=
  done3_45_46.join done3_46_47

theorem done3_47_48 : Done 3 stage3 stage4 304 47 48 :=
  Done.single 3 stage3 stage4 304 47
    ((0x000000000202701807a198690401584511420c0e0fb108850e20f86c1051c441 <<< 768) +
     (0x0e821c231061389812b0d8710502009a0200c4520e11181b04d1100304916c01 <<< 512) +
     (0x08700c8007e058660492348d06b114880c323c7306d1c05a0421406612821471 <<< 256) +
     0x01e150090c90340610e2080a0c203026048044210be16c6503e2249b06223838)
    (by decide +kernel)

theorem done3_45_48 : Done 3 stage3 stage4 304 45 48 :=
  done3_45_47.join done3_47_48

theorem done3_48_49 : Done 3 stage3 stage4 304 48 49 :=
  Done.single 3 stage3 stage4 304 48
    ((0x0000000006c06c780001b44a0e215c7508d1c42209e1a07b05e2746406222c40 <<< 768) +
     (0x0072486c0e11e4050841481a0a81a8530e40f07505511c46020124700600ac68 <<< 512) +
     (0x0870807505e170940cc27870002200450620280e088088400121986c0b119c0f <<< 256) +
     0x11e0c8170800582408d2583308b018000f20f87e0d2038840dc2444a04803892)
    (by decide +kernel)

theorem done3_45_49 : Done 3 stage3 stage4 304 45 49 :=
  done3_45_48.join done3_48_49

theorem done3_49_50 : Done 3 stage3 stage4 304 49 50 :=
  Done.single 3 stage3 stage4 304 49
    ((0x0000000003e22c570c31f84906f158660c31040c00b008520b1160000621b82d <<< 768) +
     (0x068038530af1c0131121ec1d00b2486109b260660ad228220510905c0ff1e816 <<< 512) +
     (0x08b0246909c1148412c1d8060421a80103c0d8310de230710430ac580ae1c82d <<< 256) +
     0x0630e4090f2020680e50bc1811121c4c00813063020130070da0e8630920682a)
    (by decide +kernel)

theorem done3_45_50 : Done 3 stage3 stage4 304 45 50 :=
  done3_45_49.join done3_49_50

theorem done3_50_51 : Done 3 stage3 stage4 304 50 51 :=
  Done.single 3 stage3 stage4 304 50
    ((0x000000000f725c9407211043103234241191d4650ee248640c720c520c51f04d <<< 768) +
     (0x1290149a12c2308a0640cc170870ac0b0ed184510aa00c08068174440b215420 <<< 512) +
     (0x0241903c0f90587208c0508c0d61442e0c20f47a0781b82c03a1e86903020474 <<< 256) +
     0x03a100780ab1646311a1ac930641f4870f815c680ea1c0780181bc6208b0446a)
    (by decide +kernel)

theorem done3_45_51 : Done 3 stage3 stage4 304 45 51 :=
  done3_45_50.join done3_50_51

theorem done3_51_52 : Done 3 stage3 stage4 304 51 52 :=
  Done.single 3 stage3 stage4 304 51
    ((0x000000000ad084710180cc340381f49c0db12c420e01ec4a0e82689300103417 <<< 768) +
     (0x0bf0e87a00d0e8940d90e4090230844d0d71248b0d60107b001154550420e089 <<< 512) +
     (0x0091c49b09e14c05077260890b91e4760992301e08114c2f0ca0ac081141549d <<< 256) +
     0x0f01244e0670a83a0922241207f0a066060014830e8190160e0228630720c087)
    (by decide +kernel)

theorem done3_45_52 : Done 3 stage3 stage4 304 45 52 :=
  done3_45_51.join done3_51_52

theorem done3_52_53 : Done 3 stage3 stage4 304 52 53 :=
  Done.single 3 stage3 stage4 304 52
    ((0x0000000010c0c46a0240480a0c30787805f0e4490a415c3a0612200b0640648c <<< 768) +
     (0x08906c73103074000440e00312d004740520a0630cf0b06d0ab22c270f626c91 <<< 512) +
     (0x0c22104b07f124360d60e0891100d0290930609804c104940de1648005c18403 <<< 256) +
     0x0be1dc500110e84b0ef0480a0201b00e0bf1180f1091a8890ae260700fc0b885)
    (by decide +kernel)

theorem done3_45_53 : Done 3 stage3 stage4 304 45 53 :=
  done3_45_52.join done3_52_53

theorem done3_53_54 : Done 3 stage3 stage4 304 53 54 :=
  Done.single 3 stage3 stage4 304 53
    ((0x0000000010e21886003230660060009008d04819084110000c81f8850100dc08 <<< 768) +
     (0x0a1054480ad22c6b07025c610382185d092134440e70386f0dc1942c1151302b <<< 512) +
     (0x03b1787d0d02006406206c9900826c1009b1a8760a1148820430b06e02811c74 <<< 256) +
     0x0ae0509202a034510da1401e010278220dd1bc2303f260670041a87a12405831)
    (by decide +kernel)

theorem done3_45_54 : Done 3 stage3 stage4 304 45 54 :=
  done3_45_53.join done3_53_54

end LeanPool.ShortBinaryCodes.General.Peer32.Layer
