/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R10Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R10.PosX
/-- Packed bitset 0 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask0 : Nat := sunMask% [
  "f5f984g13/cff89fefdceffffc4fcf98cfff98cfcffccf4ffe0f4fde4f4fff0f6fba2fcf988f4ffaff6ff8",
  "2fffffff5fdc4aaafaaffffffb88f8fa88f8844cfcc46efc4faefff0cff86ccdfdef2efe244cfe4f08ff42",
  "2afb2aaafeaf08faf408f82fffffff4ffffe3a3a2ffffff828188fffffff7ddd7d6e5c59ac18f86f1a4eef",
  "dccfff1cf8af1a8b3f3f1a3a3e2afebaa828fafa28982fffffff6fde4488f88ffffff808ff811ff9954cff",
  "cffffff13df9dffffffccdfccf0efc8048ff8aaaffa22bfaf88cf88108fa8008ffefffffff6ffcc4fd5fff",
  "fffff8fc3ffffffffdfddff6fe7ff1fd1ff2ff1ffcffdffffc1ff8f89ffffffffafabffafabff4fcfff4fc",
  "5g11/dfff2afa2ffffff80cf8000fff044cfc444efc410cf808cffacccffecf0cfc0f08fa0218ff8aaeffa",
  "898f88018fa002ff82fffffff4ffc4g12/888989g12/cccdcf98c98f8cf98dccddcdf8d9e9888bf9a88ff9",
  "aaabab8f9f89889fa9888f8bfffffffcfdcd4fc5f4ffffffefcde44fcfe66fc5e4cfc5efffc5e4cff5e4ff",
  "ddecffc5e44fc5f4ffffff7fe7e6dffdec4fcfef5fd5f7fffffffffde60ff18fffffff8f83a00f8fc04fc5",
  "f4cfcdcf1fc1800ff984ffffffffc5c0ff81a02f8ff06fb3a28f8d8f4fcff40f8182fffffffffdd5g12/c1",
  "f1afffffff77f7ff4ff7ef31f1ff0df3afcdfdeff1f1ef11bfbfffffff23f3afabbbaf01ffff45f5eg13/8",
  "081ffffffffc4cff4008ff044f5f454c5f410d1f044f1f4ccddfcf1dff10083f120f3f326a3f29889ff0cc",
  "ff00081f3fffffffcfdf444d5c4ffffff91f99104cff044d5c44cf5cc10c18004ff86ccddcef0c1c0f191b",
  "52083f0ffffff8f8b8f009fa022a3aafffffffeffe60f81f4ffffffff87f40f9ff4ffe7fe4fc5f51fd1f72",
  "ff3f6dfddfdffe3f6ff81f42f83f4ffa3fe9f99fd2f8fff2fa3g11/df4f2a3a2fffffffaa3a2f2afe2f6f7",
  "e6f6e7e6fef3a2f7ffa6feffeeffe7e2f2a3a2f6eff6f2bff2faabaaffafaaf3f3b2fffffff6ffe70f81e0",
  "ffffffd5d5fff08fa44fc5ef64e5e410f1a014f1afccddecf0c1e354c7e42f83f02aa3a2aaabaa018fa044",
  "c7e6fffffffeffe6b08186fffffff089c0e28f80e6d5c4ffcfc4f4c5c4a4f195ecddecf0c1c0ac8fa8a0c3",
  "f0aafbaaa8f9a8a88fa1a08382fffffff4fdc4648581ffffffa4818f148fc1ffffff55d5d51fc19715f3f5",
  "eeffeff5f1d90481a32483f526a3a79d999904afa104c593fffffff4fdc50ff990ffffff8f81908f8f984f",
  "c5d64fc5d41fef90fff3b6cfdddeffcfd08f89b02f83ff2fa3b2ffffff2faff22fa3f2fffffffffdd4028f",
  "cfffffff9391df228fcf46c5df46c7ef1ac1cf06f1cfdfddffffcfcf028fef26cbff2fa3efaef9cf8f8fef",
  "4ff1effffffffeg16/8b81acf99fb5fddff5edd5e4ffffff9df3a6cdfdeef9c5e49991b5a98bfceff7e689",
  "c9ac8fcfac9f81a6fffffffdfdec"]

/-- Packed bitset 1 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask1 : Nat := sunMask% [
  "f5f980g13/cff89fefdceffffc4fcf988fff98cfcffccf4ffe0f4fde4f4fff0f6fba2fcf988f4ffaff6ff8",
  "2fffffff5fdc4aaafaaffffff908f8fa88f8844cfc446efc4faefff04ff86ccdfdef2efe244cfe4f08ff02",
  "2afb2aaafaaf08faf008f82fffffff4ffffa3a3a2ffffff828180fffffff7d5d7d6e5c592c18f86f1a4eef",
  "dccfff1cf82f1a0b3f3f1a3a3a2afabaa828fafa28182fffffff6fde4008f88ffffff808ff811ff9954cff",
  "cffffff13df99ffffffccdfccf0efc8008ff8aaaffa22bfaf888f88108fa8008ffafffffff6ffcc4fd5fff",
  "fffff8f83ffffffffdfddff6fe7ff1fd1ff2ff1ffcffdffffc1ff8f89ffffffffafabffafabff4fcfff4fc",
  "5g11/dfff2afa2ffffff808f8000fff044cfc444efc410cf808cffacccffecf0cfc0f08fa0218ff0aaaffa",
  "898f88018fa002ff82fffffff4ffc4g12/888989g12/cccdcf98c98f8cf98dccddcdf8d9e9888bf9a88bf9",
  "aaabab8f9f89889fa9888f8bfffffffcfdcd4fc5f4ffffffcfc5e44fcfe66fc5e44fc5efffc5e44ff5e4ff",
  "ddecffc5e44fc5f4ffffff7fe7e6dffdec4fcfef5fd5f7fffffffffde60ff18fffffff8f83a00f8f804fc5",
  "f4cfcdcf1fc1800ff184ffffffffc1c0ff81a02f8ff02fb3a28f898f4fcff40f8182fffffffffdd5g12/81",
  "b1afffffff77f7ff4ff7ef31f1bf05f3afcdfdeff1f1ef11bfbfffffff23b3afabbbaf01ffff45f5eg13/0",
  "081ffffffffc4cff4008ff044f5f454c5f410d1f004f1f4ccddfcf1dff10083f120f3f322a3f29889ff008",
  "ff00081f3fffffff4fdf444d5c4ffffff91f191008ff044d5c444f5c410c18004ff86ccddcef0c1c0f191b",
  "12083f0ffffff8f8b8f009fa022a3a2fffffff6ffe60f81f4ffffffff83f40f9ff4ffe7f64fc5f51fd1f72",
  "ff3f6dfddfdffe3f6ff81f42f83f4ffa3f69f99fd2f8fff2fa3g11/df4f2a3a2fffffff2a3a2f2afa2f6f7",
  "e6f6e7e6f2f3a2f7ffa6feffeeffe3e2f2a3a2f6eff6f2bff2faabaaffafa2f3f3b2fffffff6ffe70f81a0",
  "ffffffd5d5fff08fa04fc5ef64e5e410f1a014f1afccddecf0c1e354c7e42f83f022a3a2aaabaa018fa044",
  "c7e6fffffff6ffe6b08182fffffff08180a28f80e6d5c4ffc7c4f4c5c4a4f195ecddecf0c1c0a88fa8a083",
  "f0aafbaaa8f9a8a08fa1a08382fffffff4fdc4048181ffffffa4818f148f81ffffff55d5d51fc19315f3f5",
  "eeffeff5f1d10481a32483f126a3a39d999904afa1048193fffffff4fdc50ff190ffffff8f81908f8f984f",
  "c5d64fc5d41fef90fff3b6cfdddeffcfd00f81b02f83ff2fa3b2ffffff2fafb22fa3f2fffffffffdd4028f",
  "cfffffff9391df228fcf46c5df46c7ef12c1cf06f1cfdfddfffbcfcf028fef2283ff2fa3efaaf9cf8f8fef",
  "0ff1effffffffeg16/8b81a4f99fb5fddff5edd5e4ffffff9df3a6cdfdeef9c1e49991b5a98bfceff7e689",
  "89ac8f8fac9b81a6fffffffdfde4"]

/-- Packed bitset 2 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask2 : Nat := sunMask% [
  "g23/bg47/bg23/3fffffff7fff5fbfffbg17/bffdfffd7fff7g25/5g16/bffffffdffffdfdg16/7fff7g19",
  "/7ddffd7fff5fffbg27/bfbffffffffbg11/bffff7g11/dfffffbg19/7g34/b7ffffbbbffbffffffbffffb",
  "ffffffffbg10/7g28/dfdg29/dg27/7fffffdfdg33/7ffffbf7fffdd5fff5g23/df9fffffbfffbffffffdd",
  "fff97ffff57ffff3fffffffdfffdg30/dfddfffffbg20/dfdg15/9g11/9f9g141/9f9fffffdfffdfdg23/d",
  "fffffdg15/bfdffffffff5ffdff7g37/7ffffdg29/11bg21/7dffffdg18/1f9g20/d7fdfdd5ddfdg20/dff",
  "d119bffbbfffbffffff9fdfff7dfffd1ffffbfffffffdfffffffdf5g12/1fdffbg38/9bg14/bg10/d7fbg1",
  "4/7g219/df1g20/ddfff5fdf5fffbg16/ddfff5dfffffbffbg11/bfdfffdfffff7g13/dg18/9ffffffffdf",
  "fdffdg24/bd9fffbg11/bffffdfdfffdbf9g10/dg115/bg16/bffbg44/bg21/7ffff3g13/bg16/7ffffff7",
  "g64/7g125/"]

/-- Packed bitset 3 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask3 : Nat := sunMask% [
  "g95/3g17/bg17/bg54/bg34/7g19/7ddffdffffffffbg38/bg34/bg19/7g34/b7g16/bffffbffffffffbg3",
  "9/dfdg63/dfdg33/7ffffff7fffdddg29/dg16/dfffff7ffff77g47/dfddg26/dfdg27/df9g141/bfbg57/",
  "bg10/7g43/7ffffdg30/1bg27/dg18/bfbg20/d7g33/d99g16/9g11/1ffffbg17/7g12/3ffffbg38/9g15/",
  "bg11/7g238/7g50/dffff7g33/7g32/bg39/bd9g15/bg11/bf9g126/bg122/7ffffff7g64/7g125/"]

/-- Packed bitset 4 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask4 : Nat := sunMask% [
  "g113/bg17/bg54/bg34/7g20/dfffdffffffffbg38/bg89/bg31/bg39/dfdg63/dfdg33/7ffffbg59/97ff",
  "ff77g77/dfdg27/9f9g141/bg59/bg10/7g48/dg29/5g23/7fffffdg20/bg26/dfdg27/9g17/9fdfff7fff",
  "ff1g20/df5g12/1ffffbg38/9g15/bg11/7g361/bg11/dg27/bf9g15/bg11/bf9g126/bg19/bg300/"]

/-- Packed bitset 5 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask5 : Nat := sunMask% [
  "g103/7fffdfffffbg17/bfffffff7g46/bg30/7fff7g19/7fdffdffffffffbg38/bg28/dfffffbg19/7g34",
  "/b7g16/bffffbffffffffbg10/7g28/dfdg29/dg69/7ffffbf7g35/9g16/dfffff7ffff77g12/dfffdg30/",
  "dfddfffffbg20/dfdg27/df9g141/bfbg57/bg10/7g48/dg29/31bg27/dg18/3fbg27/7g24/dffdbb9g15/",
  "bfdfff7fffff3g22/7g12/5fdg69/7g290/dfff7g66/9g39/bf9g27/bf9g126/bg19/bg85/bg23/7g190/"]

/-- Packed bitset 6 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask6 : Nat := sunMask% [
  "g138/dg54/dffffdfdg20/7g19/7ffffdg138/7g70/dg65/dfdg46/5fff5g43/dfffffffff5g96/dg11/df",
  "dg141/dg11/dfdg23/dg32/5ffdg40/7ffffdg30/7g23/dffffdg18/dg22/d7ffffddg28/77g16/dffffff",
  "dffff5g22/7g12/7g71/7g342/dg27/dffdg50/dffffffffdg213/7g42/7g190/"]

/-- Packed bitset 7 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask7 : Nat := sunMask% [
  "fffb85g16/89g10/e6fffbbffffb8cg16/e5fffff3fffba6fffb88ffffafffff8g15/afabg16/885ffffc7",
  "feff6ffffff1fff86ffffffffeffa5fffe6ffdff5ffffffbfefefff8faf5f8f8g15/a3f3g24/dff7f5bfeb",
  "ff9ff3fcfffffffff3g11/3f3bfa3ffbfebfbffffffbf8g17/8f8g13/1fff9g13/bg19/efc81ffff8bffff",
  "b3fbfffdfcfcc7fafab1f8g141/1ffff07ffffe5fffc53fefef9fffedg16/ef3fbffbffffff9fdfc8fffff",
  "f3fffeg367/5fffefffffff1fffag11/ef5g11/7fffafbfffaf3fffffffffeg16/bg14/1ffff4ffffff5fc",
  "ff4ffffff7ffbf6g12/1ffbf13ffbf37fabfe9ffbff1fcff01fbg17/d7c7g12/5ffff47ff7fe7ff7feffe3",
  "ag15/e3c8fff3b53f93f1ffffff9fcbafffffff3fa7bg15/c7fdg12/5ffffdfff7fe5fe7fd7ff7ff7ff7fe",
  "g11/effffff7fd7fdffe7fedfdffd7fdfff7fe7g17/7f7g17/6fff7ffffe7fefff7fffffff6g17/efffff7",
  "g11/effeffefff7g16/b3eg25/7fe7e6fff3ef3ff3afffffffffebeb7ff7e67fb3fb3fa3a6bfebaa3fbfaa",
  "7fe7eg16/3c7g16/9g12/5fff7efbffb9dfffffffff3fbbfffebbff3f1fffbafbffba9ffffbfbfff8g15/9",
  "7c9g12/1fffc9ffffff5fd7dd3fe3bf1ff3fdfffffffff3fb1ffbab3ffbff3fa3af9fdb993fafab3fcf9g1",
  "6/bb3g16/bafffffeffe7ffffeffffff3f6ffffffffeffffffbbefff7ffffa3b6g14/a7g16/9fcg17/dfff",
  "f7ffffd7ffffffeffff7g10/cfffffffeg17/efff9ffffff7eg46/7g11/3g10/d7ff9ff3ffbf9bfffff7ff",
  "ffcbff9fcfffdfc7g14/"]

/-- Packed bitset 8 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask8 : Nat := sunMask% [
  "fffb9g30/7ffffbfffffddg23/3fffbb7g16/bg17/bbg16/bbg35/bg11/7ffffffbg34/7g24/dffff5fffb",
  "ffdffffdfffffffffbg11/bffbfbfffbg89/bfffffbfffff7fbg15/3fbg146/3g10/ddg11/dg23/bg10/dd",
  "g378/dg11/dg17/5g11/7fffbfbfffbf7g41/7g11/dfdg27/9g11/7fbfff9fffff7fffff5fbg19/d7g12/5",
  "ffff5g16/bg23/bffffff7ffffff9fdfbfffffff7fbfbg342/7g16/bg12/5g24/bfffffbffff7ffffbfbff",
  "fbfffffffbg22/9g12/dfffddffffffdfdfddffffbfdg16/b9fffbfffffffbfbfbf9fdf9dffffffffdg18/",
  "bb3g16/bbg88/dg17/dg193/"]

/-- Packed bitset 9 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask9 : Nat := sunMask% [
  "fffb87g33/bbfffffccg16/e7g10/affffb8cffffag21/afabg16/bbg18/7ffff7g11/b7fffe7g14/efeff",
  "fafafffag17/e7f7g32/effffffffdg21/3ffffa3ffffebg28/efeg13/1fffdg35/cf9fffffbfffff7fbff",
  "fffcfffffafef1f8g141/3ffff6g12/3fffffffffedg16/ef3fbg11/dfccffffff3g383/5fffeg11/ef7g1",
  "1/7fffefffffef3g41/3g23/7ffff6g12/1ffff3ffffff7faffeg11/35g20/7cg13/5ffffffff7g10/e3ag",
  "16/3efffffb53fb3g10/cbafffffff3fa7g16/effdg12/5ffffdg18/7ffffeg18/7g16/dg27/7f7g17/6ff",
  "f7g11/7fffffff6g17/eg17/effeffefff7g125/3f7g16/bg24/dfffffffff3fbfffffbfff3fffffbbffff",
  "bbfffffbg21/bfcg13/1fffd9g12/3fefbf5ffffdg11/b3fffab3fffff3fffafffdf9d3fafff3fcg18/bb3",
  "g16/bbg23/7g16/bg10/7f7g32/bfcg17/dffff7g12/eg45/bffffff7g70/d7ff9fffffbffbfffff7fffff",
  "bffbfefffdg17/"]

/-- Packed bitset 10 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask10 : Nat := sunMask% [
  "fffb9g34/bbfffffdcg17/5g28/9g17/abg16/bbg18/7fffe7g12/7fffe7g14/efefffbfafffefag16/7f7",
  "g32/ebfffffffdfffffffff7g22/ebg84/ee9ffff8g14/cfecffefab9f9g141/1ffff6g22/edg16/eg15/d",
  "fc8ffffff3fffeg379/5fffeg11/ef5g23/3fffffffffeg16/bg14/7g41/9ffff9g15/bff3fffff1g20/7c",
  "g13/5g19/efeg24/dg14/cbefffffff7fag126/7g35/7g46/eg24/7g35/7efffffeg16/7e6g14/efeeffff",
  "efffefeg16/3g35/7g17/7g23/bg30/c9g12/5fffddg14/efbf5g17/1fffabg14/df993fafff7fcg18/bb3",
  "g16/bbg23/7g64/cg17/dg33/dg25/efffbfffffffeg121/"]

/-- Packed bitset 11 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask11 : Nat := sunMask% [
  "fffb8g17/d9g15/bbfffff8cg16/e7fffff7ffffa7g52/98dfffffffeffeffffff9fff8eg32/efefff8faf",
  "ffdg18/7f3g27/7ffffeffffff7fcg21/7f7ffa7ffffeg31/eg13/1g17/bg21/efbfffffbfffff7fbfffff",
  "cfff7fefef1f9g146/0g10/cdffffefffffedg16/eg17/cdg378/dfffefffffff1fffag11/ef7g11/7fffa",
  "fffffef3g41/3g11/dfcfffffffff7g17/3fffff3fffff7fafffffffff7fcfff5fbg18/7e7g12/7fffff7f",
  "f7g10/efbg15/efeffff7f7ffb3f7g18/7fbg126/7g23/7g11/7g46/effffff7g127/7g16/bg12/dg10/bd",
  "g11/bbffffbbffff7ffffbffffffdffffffbg35/7g17/3fefbfbg16/b3fffab7fffff3fafbfffffff3fafe",
  "b3g20/bb3g16/bg10/7g11/7f6g17/effffffffb3bg15/b7g18/cg17/dffff7fffff7g11/7g18/eg28/7g4",
  "7/7g11/7g10/dfffbff3ffbfbbg10/cfffbfcfffdfdg15/"]

/-- Packed bitset 12 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask12 : Nat := sunMask% [
  "g27/dg12/bffffddfffffddfffffff5fdg27/7ff9ffffffff5ffdfffffbbffffffbfffffffffbbg23/7fff",
  "ffff7fff7f7g16/bffffbg25/7fff7fffffffffbfffffffff7fdg11/bffd7fffdfffffffffdff9bg16/bg2",
  "4/7fffffbfffbffffffbg12/7g34/b7g16/bffffbffffffb3bg10/7g129/31ffff3f7g17/dfffdfdfffdff",
  "fffff99g15/9f9ff9ffffff13g11/dg16/bffbbg22/bbffffffffddddfffffffdfdg27/999f9ffffffffdg",
  "22/dg23/dg16/55g17/dffffd7g40/b3fbff3g12/7ffff77ffff7g11/7ffbg15/bfbfff7ffff77g59/5dff",
  "fffdfffffdffff19bg15/bfffbfffffffddg19/9g32/7g13/ddfdffdffd9f9g15/9f9fff7fffff1f9g18/d",
  "d5ffffffbffbf35fdff5g17/b7ffff7fffddg27/9fdfffffff7fbg124/7g23/7g17/7g47/7g19/dg37/7f7",
  "fdffffddfdfffdfff7dg27/d7dg18/9dg15/9f9ffffdg17/dffffddfffffddfbf9fbg17/bfffffffbf9g13",
  "/dffffff9ffffffbfffff5fdfd5g16/bf5g17/1f9fbg13/bf9f997fffff5g20/bb3g10/bbffffbbg17/3g4",
  "7/7g19/3g13/bfffffffff7g17/7g17/7g31/bg122/"]

/-- Packed bitset 13 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask13 : Nat := sunMask% [
  "g61/dg41/5fffffffffbg17/bg37/7g16/bg30/7fff7g19/7fdg11/bg38/bg34/bg19/7g34/b7g16/bffff",
  "bg19/7g130/1ffffff7g35/9g16/9ffffdffffff3g12/dg43/bg20/dg29/dg143/bffffbg17/7g36/bg10/",
  "7g78/1dg28/dg53/7g22/dbg17/bfffff7fffff3g20/df5g12/5g22/bg48/7g236/dg53/dfff7g106/bg29",
  "/bg22/dg12/dg41/9g17/bffff9ffffffdg22/3g17/bg17/3g282/"]

/-- Packed bitset 14 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask14 : Nat := sunMask% [
  "g40/bffffddg14/dg32/9ffffffff5ffdfffffbbg16/bbg31/7fff7f7g16/bffffbg25/7fff7g19/7fdg11",
  "/bfffffffdfffffffffdfffbg41/7g64/bg17/bffffbffffffbfbg141/1ffff7g23/dg13/9g16/9fdffdff",
  "ffff3g12/dg130/dg23/dg16/d5g23/7g173/ddg11/dffff19g16/bg85/dffdbg17/bfffff7fffff3g20/d",
  "g14/5ffff5g56/dfffffffff7fbg124/7g23/7g65/7g77/7g29/7g19/dg18/dg34/ddg33/9g13/dffffff9",
  "g12/5fffddg16/bfdg17/1fffbg13/bfdf997fffff5g21/b3g16/bbg85/7g59/7g154/"]

/-- Packed bitset 15 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask15 : Nat := sunMask% [
  "g27/dg25/dfffffffdfdg39/5fffffffffbg55/7g16/bg30/7fff7g19/7fdg11/bg20/bbg16/bg24/7g64/",
  "bg17/bffffbg150/1g30/dfffdfffffff9g16/9ffffdffffff9g12/dg130/dg41/5g17/dffffdg187/dfff",
  "f1dg82/7g14/dfdfffffdbg17/bfffff7fffffbg35/5g22/bfffffffffdg165/7g23/7g143/7g49/dg23/d",
  "g23/dfffffdg55/dg12/dg41/9g17/bffff9ffffffdg22/3g35/3g47/7g234/"]

/-- Packed bitset 16 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask16 : Nat := sunMask% [
  "g40/bg53/bg11/dfffffbbg16/bbg54/bg34/7g21/dg11/bg17/dg20/bg89/bg17/bffffbffffffffbg141",
  "/1ffffbg38/9g15/9fdff9ffffff3g56/bbg19/dfdg27/9f9f9g289/5g17/bfffbg28/dg52/dffd9f9g15/",
  "9fffff7fffff1g20/df5g12/5fdg59/dfffffffff7fbg343/dg15/9f9g35/dfbf9g19/bfffffffbf9g13/d",
  "ffffff9g12/dfdfdg17/bg19/9f9fbg13/bfdf99ffffffdg21/b3g16/bbg300/"]

/-- Packed bitset 17 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask17 : Nat := sunMask% [
  "fffb8g17/cbffffceg10/affffb8cg10/efffffeffffff3fffba7ffffcg11/8g15/efbbg12/bfff8adfcfc",
  "fffeffeffefffffff8effffffffeffeffffefffffffffefbfffefffffcfafdfdfcg15/a3f3g20/dffffff7",
  "f5bfebff9ffbf5g21/bf3bfa7ffffefffbf9fffbg19/8feg13/1g17/3g21/efbfffffbfbfff7fbfeffffff",
  "fffcfef3fbg17/dg21/dfdg35/eg11/efffffefffffcfffdfdg38/2g10/c5ffffaaffffag17/affffffbg1",
  "0/ddffffa0ffffag45/efefffffff9fffbdg10/effffbffffffffbffbafdfdffdbf9fad9f9f8g124/38g13",
  "/9fffc3ffc7fedfcfdfbfe3a2bffbbfffffffffc7deffefefffffffffbbb7ffefefffcff4bf978g43/dfff",
  "efbfffff1fffeg11/ef7fbfbfffffff3fffafffffef3fffff5fffeg31/1fffff5fffffdfcfff7fffff7g17",
  "/3fffff3fffff7fbfffdfffff3fcfff5fbg19/e7g12/3ffff2fff7feffffffbfefba3fffag16/7fffffbf7",
  "ffffffffefefffbfaa7fbfbg123/e7g23/7ffffe7fffff7g16/e7ffffeg17/efffffeffffff7g126/ag17/",
  "bafffffcfffffcg10/bg11/eebfffefbffffbffffafffffedbffffbbg128/bbg15/bfbaffeffeffe7ffffe",
  "ff2fff3g10/effeffefffffbfffffa3bg15/b7g16/afcg17/cfffe7fffff7fffff7fffff7g10/efffffbfe",
  "g11/efffffdg10/7eg39/dffdffdfecffffffdff7g10/c7ecfff7g14/dfcfedffefecdfdg15/"]

/-- Packed bitset 18 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask18 : Nat := sunMask% [
  "ffffdg17/dg107/dfdg65/dfdfdg18/7g174/7g17/7g41/dg65/dfdg50/5g53/5g96/dfdfffffffffdfdg1",
  "27/dg13/dfffdg33/dfdg18/7g11/5ffdg45/dg29/7g11/7g11/7fffff5g35/5fffff5fffffdg29/7g17/d",
  "g11/5g22/7g12/7g71/7g370/dg53/dg456/"]

/-- Packed bitset 19 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask19 : Nat := sunMask% [
  "fffb8g17/cbffffcg11/bffffb8cg16/eg11/afffffcg11/ag35/aadfffcfffeffeg10/8eg32/efffffcfa",
  "fdfdg18/7f3g27/7ffbfefff9ffffdg23/3bfa7ffffefffbf9fffbg21/eg13/3g17/bg21/efbfffffbfbff",
  "f7fbg11/efef3fbg146/2g10/cdffffeaffffeg17/effffffbg10/dffffff2ffffeg45/efeg41/efffdfff",
  "bf9fafdf9f8g125/eg13/dffff7fffffeg11/6g16/deffffeg17/efffdff4ffdfeg43/dfffefbfffff1fff",
  "eg11/ef7g11/7fffafffffef3fffff5fffeg31/3g11/dfcfff7fffff7g17/3fffff3fffffffbg11/cfff5f",
  "bg20/7g21/7g10/efbg22/7fffffff7g18/7fbfbg124/7g23/7g11/7g16/eg23/efffffeffffff7g126/bg",
  "17/bffffffdfffffdg10/bg13/bfffffbffffbffffbffffffdffffffbg128/bbg17/bffffffeffe7ffffef",
  "fbfff3g10/effeffffffffbfffffa3bg15/b7g18/cg17/dffff7fffff7fffff7fffff7g18/eg17/dg10/7e",
  "g55/dff7g10/cffffff7g16/cfffffefffdfdg15/"]

/-- Packed bitset 20 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask20 : Nat := sunMask% [
  "fffb9g17/dbg16/bfffffdg28/bb7g16/bg17/bbg16/9bdg21/dg39/dfffdfdfdg18/7g29/5fffbg29/bff",
  "bfbg15/bg77/bfffffbfbfff7fbg15/3fbg146/bg10/ddg35/bg10/ddfffff5g104/dfff9f9f9g139/bg55",
  "/bff7g11/7g48/dg11/dg17/7g11/7fffbfffffff7fffffdg35/5fffff5fffffdfdg27/3fffffbfffff7fb",
  "fffdfffff7fdfff5g22/7g12/3ffffbg16/bbg48/7fbfbg341/bg17/bg12/dg24/bfffffbfffffffffbfff",
  "fffdffffffbg128/bbg17/bbg17/bg282/"]

/-- Packed bitset 21 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask21 : Nat := sunMask% [
  "ffffdg17/dfffffdeg17/eg83/edfffdffffffeg10/deg26/efffffefffffcfffdfdfdg15/e7f7g32/eg35",
  "/e7ffffefffffdg23/eg83/eg95/eg11/eg44/eg10/dg47/dffffff4g96/dfdfffffffffdfdg126/7dg13/",
  "dffffffff7feffffffffeg17/cfdeg20/efffffcff4ffd7dg43/dg11/5g17/7g11/7g11/7fffff5g47/dg2",
  "9/7fffff7g23/7g22/7g17/efff7feffffffffeg24/7g26/7g127/e7g23/7g28/eg23/eg12/7g205/dg161",
  "/effffffffeg17/effeg14/e7g17/7g18/dg17/dffff7g17/7g47/7g56/dff7g10/dffffff7g14/dfdffff",
  "fffffdfdg15/"]

/-- Packed bitset 22 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask22 : Nat := sunMask% [
  "ffff01ffffff6ffefb1ff2118ff4d1fff1390ff00f2fff018ffc9b4ff0f1ffffff8ff0f71ff02ffff0050f",
  "f8058ff011fff44f4ff4f5ffb1038f98014f98ffdfb819ff9f591fb1190f900f1f9f910f941f0f90f1ffff",
  "ff8f90c5ffffffff90818f99059f9431dfd44d4fd445ff89995f4c675f0ff11f281f5f1d511f59991f0f0f",
  "1f0f01g18/bf2a679f0821ffaaf31f38059ffd11ff6e6f5f4d45ff454f0f0f014f4cf51f215f3f3f731f11",
  "f99ff99f4f4f45ff04190f00f1ffffff8ff065ffffffffc4650f08058f0211cff44dffffffff23f32f2ef3",
  "7f2af37f22f32f26f3bfbbfbff26ffffffff6f26fb6f26f3ffffffaf23f73fa2f3fffaf32f2af7afaaf3ef",
  "6fff7f67f7ff4d45cfcc45df5dffdffcd5ef6e77df5d5ddf5d5fcfcf45cf4d5fcffff5ffffffdf5d55df4c",
  "65ffee77ffffffcf4c75ffcc4dcf4ec5g218/01019f1b135f48f1ff20150f84513f11190f000fff1f010f0",
  "5590f40f3ffffffaf226f1f0021ff8c81ff888daf0215ffffffff4445ff0f438f89c94f08f1ffffff4f44f",
  "55f11592f044f0f0f412f64594f45f5ffffffff23673f2263ff80cf0f4845g12/4fc445ff45454f4d554f4",
  "cf57f76ffffffff5f555d4f544f6f6f67effcfd4f44ffffffffefeeef5ff477fff445ff4c45cff455cf444",
  "f4f4f45ff01515f08455f28f11f2053g14/004f1f0f511f44599f00f5ffffff9f0045ff0061fff051fffff",
  "f9f0051df555dffefefff0121ff193f4f08f11f20312f26733f113d9f1f3f0f2f210f14392f22ffffffff9",
  "f1575ff00a1ff80210f0825ffffffef446dffffffff11f5ff19f1ff08f1ff2ff1ff15f1ff39fdfff0ffff0",
  "ff1ff26fbff0ff1ffffffff00f5ff00f1fff0f1ff0af5ff80f1ff4cfdff44f5ff030fffffff4f0eff3f261",
  "1ffffff3f333bff020f0f0f0f0f0719afaafbffffffff0a451f8621ff93f10f0a0f8f0231cf664d4ff645f",
  "ffdf57f7f77ffffff5f755fdfdddd5f55fd5f575f5f7f555f555d7ff7f7ffffffff7777dffdfdffffff5f5",
  "d55df5555df55df5f5fd5ffff21ffffff4f0ff11f2f11ff0f511f1f1d0f0f1f0f0ff10f0f190f0ffffffff",
  "faf2f679f9fa9ff8f010f0ff7af0f11cf4f4d5f5f75fff109ffffffff98fd5f3019cf9cdd5f555d4f100f4",
  "f1f094f14f9cf10f9g12/5f3029ff92094f184dcf1019cf544d4f7f4dff11210f09216f2bf31f39310f057",
  "33f51392f3f2f2f8ff12f25390f01f1ffffffcf67651f0121ff89210f29258f01f1cf45ed4f4565ff0f018",
  "f0f21fffff39f3f119f4f559f1f19af3fffaf2f238f4f59cffff1ffffff8f8fcdbf0f2bffffffaf0ff58ff",
  "f99df4fcdcf4f4f"]

/-- Packed bitset 23 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask23 : Nat := sunMask% [
  "ffff01ffffff6ffefb1ff2110ff4d1fff1390ff00f2fff018ffc9b4ff0f1ffffff8ff0f71ff02ffff0050f",
  "f8058ff011fff44f4ff4f5ffb1030f98014f98ff5fb819ff9f591fb1190f900f1f9f910f941f0f90f1ffff",
  "ff8f90c5ffffffff90810f99059f9431dfd44d4fd445ff89995f4c675f0ff11f281f5f1d511f59991f0f0f",
  "1f0f01g18/bf2a671f0821ffaaf31f38059ffd11ff6e6f5f4d45ff454f0f0f014f4cf51f215f3f3f731f11",
  "f99ff99f4f4f45ff04190f00f1ffffff8ff065ffffffffc4650f08058f0211cff44dffffffff23f32f2ef3",
  "7f2af37f22f32f26f3bfbbfbff26ffffffff6f26fb6f26f3ffffffaf23f73fa2f3fffaf32f2af7afaaf3ef",
  "6fff7f67f7ff4d45cf4c45df5dffdffcd5ef6e77df5d5ddf5d5fcfcf45cf4d5fcffff5ffffffdf5d55df4c",
  "65ffee77ffffffcf4c75ffcc4dcf4ec5g218/01011f1b135f48f1ff20150f84513f11190f000fff1f010f0",
  "5590f40f3ffffffaf226f1f0021ff8c81ff888daf0215ffffffff4445ff0f438f89c94f08f1ffffff4f44f",
  "55f11592f044f0f0f412f64594f45f5ffffffff23673f2263ff80cf0f4845g12/4fc445ff45454f4d554f4",
  "cf57f76ffffffff5f555d4f544f6f6f67effcfd4f44ffffffffefeeef5ff477fff445ff4c45cff455cf444",
  "f4f4f45ff01515f08455f28f11f2053g14/004f1f0f511f44591f00f5ffffff9f0045ff0061fff051fffff",
  "f9f0051df555dffefefff0121ff193f4f08f11f20312f26733f113d1f1f3f0f2f210f14392f22ffffffff9",
  "f1575ff00a1ff80210f0825ffffffef446dffffffff11f5ff19f1ff08f1ff2ff1ff15f1ff39fdfff0ffff0",
  "ff1ff26fbff0ff1ffffffff00f5ff00f1fff0f1ff0af5ff80f1ff4cfdff44f5ff030fffffff4f0eff3f261",
  "1ffffff3f333bff020f0f0f0f0f0719afaafbffffffff0a451f8621ff93f10f0a0f8f0231cf664d4ff645f",
  "ffdf57f7f77ffffff5f755fdfdddd5f55fd5f575f5f7f555f555d7ff7f7ffffffff7777dffdfdffffff5f5",
  "d55df5555df55df5f5fd5ffff21ffffff4f0ff11f2f11ff0f511f1f1d0f0f1f0f0ff10f0f190f0ffffffff",
  "faf2f679f9fa9ff8f010f0ff7af0f11cf4f4d5f5f75fff109ffffffff18fd5f3019cf9cdd5f555d4f100f4",
  "f1f094f14f94f10f9g12/5f3029ff92094f184dcf1019cf544d4f7f4dff11210f09216f2bf31f39310f057",
  "33f51392f3f2f2f8ff12f25390f01f1ffffffcf67651f0121ff89210f29258f01f1cf45ed4f4565ff0f018",
  "f0f21fffff39f3f119f4f559f1f19af3fffaf2f238f4f59cffff1ffffff8f8fcdbf0f2bffffffaf0ff58ff",
  "f99df4fcdcf4f4f"]

/-- Packed bitset 24 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask24 : Nat := sunMask% [
  "ffff81g12/1ff791ffffdbfff3fb1ff38f2fff85ffffff6g14/3f7fff3affffb8d3fffb79fff9ffff7dfff",
  "ffffffbb8bg16/99ffffdb1fbbfdffffff1f9f95ffffff6fdg11/9bcfffffffff9b8fafbfafff9fbfdfdfc",
  "g15/5feg11/9fffffdbff5b99ff8fcfff1f85g21/be7ff2baffffbf3ffbfa7ffff9fffefefffffffffefef",
  "4f5fcfffffff1fffdfffffffff1bfd9ffbdg13/0f0bg11/bedffffffffcffdffafe78f0fdfcfffcg121/df",
  "dfdfffffffdfffd5g12/dfdfdfdfcfcdg20/5fddg11/7g14/cfcdg332/afeb9g23/5f3ff9ffffff0f2fe7f",
  "fffff4g25/afef2fffe7g23/75fdfdfffffff7g11/5f5fddffffff6fefe7ffffffcg17/7ffff7ffffc5ffe",
  "ff7cfffdfcfcfcfffffffffe7df5f5fcfffffff5ff7dg15/03cg13/bf23g10/03c5fffffffffbf1ffffff9",
  "f07ffdf57ddffffffffe7e5g21/7ff7ffffddfffffefefefffffff6g13/d7f5ffe7e7ffffe5g14/d7fdfff",
  "ffffff3f5ff5g14/3fff7fbff7bfdfff3ffff4ff5ffffffff4g11/cbf5ff63fffffbf3ffeffffff7ffffcf",
  "fdffffffffe3ag16/7bbffffff3f37bbff63af2f6fag21/abefffefafffbbfb2fafafffffffff77g134/1f",
  "fff9fffffb3f3fff1f0fff8f8ffdffffff0f0g11/2fffbfffffffdfff2fafffaf0fffff7g12/399g15/799",
  "ffffffffd7fdff1f9fff1ffdffffffff13g17/3bg15/3g17/bfa1ff5fafffffffbfffb1fff7fbff57b9bf3",
  "fafbf9ff5ffffff8f0g11/67edffffffffcfe5afafa78ff7ffdf57fdg12/8fdfffffffff9ffffbffffffbf",
  "bffbffffffffafffffffffcg13/cfffbfbfffffffffafaff79fffffdfcfffffffff"]

/-- Packed bitset 25 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask25 : Nat := sunMask% [
  "ffff85g12/5fffd5g12/9ffb9f2fff85ffffff6g16/7ffffaffffb8d3fffbf9g19/bfabg16/b9g44/dfcg1",
  "1/efafbfafff9g53/8fffff1ffdg23/7ffaffffffffbg26/efeg13/1fffdg13/9g17/bfdg13/efffffffff",
  "cffdffafef8f0g141/dffff7g12/dfdfdfdfcfcdg20/5fddg362/afeg37/0f6fefffffff4g27/ef2fffeg1",
  "29/e7dg33/03cg13/bf33g10/1fc5fffffffffbf9ffffffff07g16/eff5g30/dfffffefefffffffff6g13/",
  "dff5ffeffffffffdg27/7f7g17/7fff7g11/7ffff6ff7g20/eff7fff7g10/effffff7g17/7g35/7g194/1f",
  "fff9g12/1f0fff9f9ffdffffff3g13/2fffbfffffffdfff2fafffaf0g18/3bbg16/bbg14/3fbfff3g11/3g",
  "18/3bg15/3g17/bfe1g17/5fff7g10/bfefff9ff5ffffffff9g11/efeg15/afe7fff7g58/ag23/dg15/afe",
  "fff9g17/"]

/-- Packed bitset 26 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask26 : Nat := sunMask% [
  "fffff7g12/dfffddg15/79f3fff95g23/7fffffffffb9dffffb7g20/bbbbg16/b9g44/dfdfffffffffdfdf",
  "afbfbfff9fffffdfdg29/bg15/8fffff3fa5g26/afeffffffbffffa7ffffffffefefffffffffeg15/dg35/",
  "afdg23/cffdffeff7ef4g141/dfffddg14/dfdfffefedg20/dfddg26/cfcdg335/bg48/4g25/bfefffffe7",
  "g128/eg35/0fcg13/bg15/c5g11/9ffffffff0fffffdfddffffffffe7e7g21/7g16/eg23/dff5ffeffffff",
  "feg28/3f7g21/7g11/7ffff6ff5ffffffff5g11/dff5g14/effffff7ffffcffdffffffffe3ag17/bbg14/7",
  "7bfafffag23/efffefafffffffafffag165/0fff8faffdffffff0f1g11/7g11/dfffafffffaf0g53/7ffff",
  "f7g47/7g20/3g12/bffff9fff7g12/eg13/ag15/eg13/effff7eff7g37/bg20/ag23/dg17/eff7g18/"]

/-- Packed bitset 27 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask27 : Nat := sunMask% [
  "fffff5g30/1fff9f7fffd5g23/7g10/9fffffb79fff9g15/bfabg16/99g30/6fdg11/dfcg11/efafbfafff",
  "9fbfffdfdg45/8fffff7g26/7ffag23/eg11/eg15/dg17/9g17/9f9g14/dffffffffcfffffeff7ff0fffeg",
  "125/dfdfdfffffffdg17/dfdfdfffefcdg20/dfddg26/dfddg334/ef9g47/4g33/e7g24/dfffdg31/6feff",
  "fffffffdg17/7g17/dfffdfefcfdg13/5fffcg27/0fcg13/bg15/c5g20/0g17/efe7g30/dfffffefefffff",
  "ffff6g13/dff5ffeff7ffffeg30/7g17/bg20/6ff5g20/dff5g14/eg11/cffdffffffffefag17/bg17/bff",
  "f6feg23/efffefafffffffafbfag150/9g14/0fffdffffdffffff3f3g23/dfff2fafffaf0g53/7fffff7g1",
  "1/7g35/7g17/bff1ff5g14/9g14/bffffffff7ffffffff1g23/efffffaff7g36/9g25/efffffffffcg13/d",
  "fffbg11/afbfff9fffffffdfffffffff"]

/-- Packed bitset 28 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask28 : Nat := sunMask% [
  "ffffa3g12/3ff7b3fffffffff3fbbffbaf2fffa7ffffff6g16/7fff7afffffefbfffb7fffffffff7g10/bb",
  "ag27/bfffffffffbfbfbg23/eg11/efafbfafffbfffffffeg39/7ffbffafffff3g26/7ff2ffffffff7ffbf",
  "f7ffffffffeg27/3g14/bffbg17/ag15/eg17/e7ag169/efeg51/efeg333/efeg27/7fffffffff6f6fefff",
  "ffff6g25/efefffffeg129/eg35/2feg13/bg15/e7g11/7ffffffbf2fffff7g11/e7eg22/7g14/efefefff",
  "ffff6g19/e7eg22/7g11/7f7g17/7fff7ffff7ffffff7ffff6ff7ffffffff6g11/eff7g21/7ffffeg11/e3",
  "ag16/7bbg14/63af3fffag21/efefffefafffffff2fffag145/3g13/3fff3fafffbfbfffffffff2g13/6g1",
  "5/afafffaf2fffff7g13/bbg16/bbg14/3fbfff3g11/bg19/bg15/3g19/a3g16/b3fff7fffff7bbffffag2",
  "9/eg17/b7fff7fffff7g40/bg11/ag29/bg11/eff7g18/"]

/-- Packed bitset 29 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask29 : Nat := sunMask% [
  "fffff7ffffff7fffffbfffbdg16/bf7fffb5bfffff7g16/7g11/dffffb7ffffbg16/7fffffcg28/96g28/d",
  "5fdffffffffd4fdaf9ffdff95ffffffff6ff6fdffffffff6ce7ff6ffbfffbbg15/6fffff7fa1g26/ebafff",
  "fafbffffa5fffdb9ffeeefffffffffeg11/5cfdfffdg17/dg11/df93f5g12/7g10/ccfd6f4fffef4ffffff",
  "ffdg20/bbfffffbg16/eg11/eeffffbg11/7g12/affbf2fffbfafffffeffffff7g16/ddfffffffdg14/ddf",
  "fffeffdffcg17/ddfdffeeeffffeg16/ceefeffeedg221/7fffff77f5ffdffffbdg14/5fafffffffaffffd",
  "3g13/7fefbfffbfffdfedffdfadaf7fbg11/edfffffffffdff7f5dfdg20/9dg14/7f5g11/77f7ffffffff9",
  "9g20/7ff5fdffffffff6ffdffcffdg24/6fefefffffff7g31/4fedeffffdefcfefefffedffeff77fffe57f",
  "2ff9g20/0fef7f2ff9ffeffbbg15/e5g11/9ffffffbf0ff1fffffdffffeffff7efffffffff1g23/9fffff3",
  "g11/3g11/57ffffbaffffb3efff1g11/dg23/1ff9g26/3ff9ffefffff3g14/dg14/8ffdfffff9ffeg11/e7",
  "efffffff6f4efffffff9g14/57ff6f6fffefcffdg14/dfedffbfffffffff3f1g15/6ff6eg121/7ffffdg20",
  "/cfffefeffdffffff7fdg23/dfffeffff7efcff5ffcffdfffffdg111/7f7ffffff6f6ffbbffdb9g14/7fef",
  "6fefffaffdbb3f5g11/77efbfefafffffff6f7ff5ef65f5ffffffefffedffefffffeff7fffffbffffb9g20",
  "/afbffffff9g14/dffdffffbfffffffffeff7ffffbfffdffdffffff"]

/-- Packed bitset 30 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask30 : Nat := sunMask% [
  "fffff7ffffff7fffffbffffdg18/7fffb5g23/7g16/b7ffffbg51/9eg28/dffdffffffffdefdaf9fffff9g",
  "23/7ffffffffbffffbg15/7fffff7fb1g27/bg12/bfffffb9g14/eg51/3f5g23/dffdffcfffef4g71/bg11",
  "/7g12/affbfbfffbfbg38/dg14/dfffffeffdg20/dffdffeeg22/deeg235/7g41/7g13/7g21/ef7g27/7g2",
  "09/7fffed7ffffbg20/0fef7f2ffbffffffbg16/5g11/9ffffffff0ff9fffffdfffffffff7eg33/dg29/df",
  "fffffeffffffeg15/dg26/bg26/3ff9ffffffff3g14/dg14/8ffdfffff9ffeg11/e7ffffffffeffeffffff",
  "fbg15/7ffef6g39/bg143/7g25/cfffefeffdffffff7fdg23/dfffefffffefcfffffcg122/7g11/bbffff9",
  "g30/bg14/7ffbg11/effff5effffdg14/eg14/bfffffbg20/ag23/dg17/eff7g18/"]

/-- Packed bitset 31 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask31 : Nat := sunMask% [
  "g12/7g10/dg18/7ffff5g41/7g21/7fffffeg28/9eg28/d7fdffffffffd7fdbfbfffff9g12/7g112/eg11/",
  "5ffdg62/dffd7f4fffef4g29/bg23/eg29/7g12/affbf2fffbfefffffeffffff7g16/dffffffffdg14/dff",
  "fffeffdg20/dffdffeeg22/ceeffffffdg228/7f5ffdg20/dg29/7feg19/ef7g14/dg12/7f5ffdg50/77f7",
  "ffffffffdbg23/7fdg14/cg27/7g43/4fefefffffffdg15/7ffffd7f2ff9g20/4fefff2ff9g23/5g11/9ff",
  "ffffff8ff9fffffdfffffffff7efffffffffbg23/9fffff3g23/5fffffbaffffb3ffff1g11/dg53/3ff9g3",
  "8/8ffdfffffbffeg11/eg11/4efffffff9g20/6g23/dffdffbfffffffffbf1g141/7g25/efffefeffdg41/",
  "7efefffffcffdfffffdg120/6ffffbg24/6g29/bg11/7ffff5effff5g11/dffeg14/bffffbbg20/ag31/bf",
  "ffffffffeff7g18/"]

/-- Packed bitset 32 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask32 : Nat := sunMask% [
  "g47/5g98/bg32/dg12/bfbfffffbg23/7fffff7fffffffbg21/7fbg28/bbg16/dg16/eg11/7ffffffdg29/",
  "dg34/efffef6g29/bg41/bg11/7g15/bfbfffbfbg12/7g25/dg15/dffffeffdg21/dfdffeeg23/efffffff",
  "dg227/77f7fffffffbg17/bfffffffafffff7g13/7fefbfffbg11/afaf7fbg22/dff7f7g53/77f7g35/dg1",
  "4/eg27/7g11/7g31/efefefffffefefeg13/7fffff7f2g23/2fef7f2fffffefffbg37/ag19/efffffffffb",
  "g23/bfffff3g11/3g11/7fffffbag10/bg65/3ff9ffefffff3g29/affdffffffffeg11/efefffffffff6ef",
  "ffffffbg15/7ffff6fffffeg19/eg13/bfbg18/7g122/7g25/efffefeffdg42/efeff5ffeffffffffdg120",
  "/7f7ffbbffdf9g14/7fff6fefffaffdff3f7g11/7fffbfeg14/deffff5g11/dffeg14/bffffb9g20/afbg2",
  "4/dffffbfffffffffefffffffbffffffdffffff"]

/-- Packed bitset 33 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask33 : Nat := sunMask% [
  "g12/7fffffbfffbg19/7ffff7ffffff7g33/b7g21/7fffffeg28/beg41/effafbfffffbg23/7g35/7ff7g4",
  "1/7g20/eg51/3f7g23/efffffefffff6g53/eg17/bg24/effbfag11/effffff7g46/eg29/eeg22/eeeg235",
  "/7g41/7g13/7g23/7g27/7g41/7f7g45/7ff7g116/7fffef7g25/efefff6g25/e7g20/eg18/7eg33/bffff",
  "f3g11/bg11/7fffffbag76/3g11/7g29/ag11/eg11/e7ffffffff6ffefffffffbg18/6g41/3g17/7ff7g12",
  "2/7g25/efffefefffffffff7g29/efffffffefffffeg129/6ffffbg22/ef7g11/3g15/efbfffafffffff6f",
  "fff7g20/eg14/bfffffbg20/ag41/eff7g18/"]

/-- Packed bitset 34 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask34 : Nat := sunMask% [
  "fffff5ffffff7fffff9ffbffdfffdfffffff1ff59f7fff95fffddfdg14/7f7g16/b7bff99g15/bffbfffff",
  "f7fbfffdffff9g12/8f9g11/dfff5fdg11/dffdg12/afbfffff9fffffdffdg14/6eefff2fffffbfbfff5dd",
  "fffffffff2fffff3fag21/7eefffa9ag11/affffddfffeeefffffffffe7g10/7ff7dffdg14/9g13/75ff9f",
  "9g12/5f5g14/6fffef03ffeffdg14/6f7effffbfffffffff6f76g10/77g11/7ffffbg11/7fff3fb2ffffff",
  "ffafbfffafbfffeg13/edffdfddddg10/ddfffeffffffffdfdddfffefcdffcddg15/ddddffeeg22/decdg2",
  "24/b3f3fffbf37f7bfbffbbff7ff7f3ffffffefbfffff7ff7ffffff7f7g11/77ffbffbg10/bfffaf33f7g1",
  "7/3dfcfe96f6ff7ffffff4f7ff5g20/6fff5g13/7fe77f6fe7ffffffafffeg25/df7ddf7g29/6fefefffff",
  "ff5f5g15/7ffeg10/6feffffddfefcfcg13/5fffc57f2ff3dfffdg15/0fcf7f2ff3ff6fffbf3g13/d5ff2f",
  "eg15/0fd1g14/bbe7ffffffffbg11/7ef7ffffffff9fffff3fffff7fffff3g11/5df5ff3cf5ffffffff7ff",
  "7g21/1f7fff9f9ff7af3ffffffffd5f1fffffffff4ffff7ff1ff66ffff5g11/dff5fffdfdffffffffeffff",
  "feff1ffccfdffffffffa3afffffffef6effffbfbbg15/7bfef2fffffeg18/eefbfeeafffffffaf2fag139/",
  "7ffff7ffbff9ff7ff3ffffffff0fffcfbff9ffffff3f1g11/7g15/2ffff7af0ff5ffcg12/7g34/7fffff7f",
  "ffff7g41/7g17/bff16f4df57f3bf39fb9f97f77f3ffffffafbfff6faff5ff77ff1f1g11/77ff1f35f5fff",
  "fff2f3ff7affff1efeg11/eff5g11/3dfbff9dfdff5ffffffafbfffffaff3g20/dffdbg11/afbff7bfffff",
  "ffdffdffffff"]

/-- Packed bitset 35 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask35 : Nat := sunMask% [
  "fffff5g34/9f7fffd5ffffdg18/7g16/b7bfff9g15/bffbg17/9g60/efffffff9fffffdg17/efeg11/bg15",
  "/afffff7g29/afag11/afffffdfffefefffffffffeg15/dg52/dg14/efffff0fffeg125/dfdfdg11/dg15/",
  "dfdfffefcdg20/dfddg26/dfcdg335/bdg43/6g20/77f6fe7ffffffafffeg25/df7fdg31/6feg27/7g13/e",
  "fffffffdfefcfdg25/dfffdg15/0fcfffffffffeg19/dfff2feg15/0fdg17/e7g62/dff5fffffdg11/7g23",
  "/7g38/7ffdff6g17/dff5g14/eg11/cffdffffffffefag17/bg17/bfef6fffffeg19/efbfefafffffffafe",
  "fag147/bff9g14/0fffcffffdg42/af0fffffcg47/7fffff7fffff7g41/7g17/bff1g14/bff9g14/bg11/7",
  "g35/bff7g23/7g12/dffffbg14/bfffffeff7g20/dfffbg13/bff7bfffffffdfffffffff"]

/-- Packed bitset 36 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask36 : Nat := sunMask% [
  "fffffdg33/5fffffff5fffdg41/dg52/bg45/efffffffbg23/7fffff7fffffffbg21/7g30/9bg11/bffffd",
  "g16/eg11/7ffffffdg29/dg34/efffef6fffeffdg35/eg40/7fffbfb2ffffffffbfbfffbfbg38/dfffeg11",
  "/dffffefedg21/dfdffeeg23/efdg233/77g59/bg17/ag28/bff7g53/7ff7g78/6fefeg25/7g13/effffff",
  "fffefefeg13/7fffff7f7g23/2fef7f6fffffeg23/ag17/ag19/eg22/eg10/bg29/7dffffbcg46/7g29/7f",
  "fdffeg35/effffffff5ffeg11/efefffffffff6effffffbbg15/7bfff6fffffeg19/efffffbfffffffbfff",
  "bg139/7g25/afffeffffdg36/afffffafaff5ffeg122/dffffff7f7fffbffff9g14/bfff6feg23/7fffbfb",
  "fffffffffefbfffaffff1efeg11/effdg17/9g20/eff7g23/dg14/bg14/dffffff"]

/-- Packed bitset 37 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask37 : Nat := sunMask% [
  "g36/dfffdfffffd5ffffdg78/9g12/8f9g11/dg41/9fffffdffdg14/6feg11/bg15/efffff7g29/efag17/",
  "dfffefeg25/dg17/9g49/efffff4fffeg125/dfdffdg10/dg13/dfdfdfffefcdg26/eg23/dfcdg359/7g12",
  "0/6fefeg25/7g13/efefffffdfefcfcg29/dg15/0fcfffffffffeg23/afeg15/0fdg17/eg132/3g17/dg53",
  "/dg10/eg35/bfef6fffffeg25/bg11/bg156/3ffffffff0fffcffffdg42/af0ff7ffcg47/7fffff7g47/7g",
  "20/dg17/9fffff3ffffffffbfffffeg29/bff7ffffffffbffffffff3ffeg14/dg17/bg12/afbfffffeff7g",
  "24/bg13/bfffbfffffffdfffffffff"]

/-- Packed bitset 38 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask38 : Nat := sunMask% [
  "fffff5g12/bffbg17/7bf7fffb5g21/7f7g16/b7bfffbg15/bffbg32/9g29/dffdg12/afbfffff9fffffdg",
  "17/6feg11/bg15/efffff7fag27/ebag11/afffffffffeeefffffffffeg51/bfdg12/7f7g14/efffef4fff",
  "eg38/eg10/77g16/bg11/7g15/bfbfffbfbg38/dfffeg10/dfffffefedg20/dffdffeeg22/deedg335/bg6",
  "2/7ff7g78/6fefeg25/7g13/efffffffffefcfeg13/7fffeg27/0feg13/bg16/5g20/0ff9g16/eg22/eg10",
  "/dg29/dffffffeg35/3f7g33/effff7ff1ffffffff5g11/dff5g14/effffffff9ffeeg10/e3ag17/bbg15/",
  "7bfef6g25/efffffbfffffffbfbfbg165/0fffefbffdffffff3f1g11/7g15/afffffaf0fffffcg122/1g12",
  "/bffff9g30/bf5g11/7g15/effff7affff9g14/eg20/bg20/ag23/dg20/7ffffffffdfffffffff"]

/-- Packed bitset 39 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask39 : Nat := sunMask% [
  "ffff33ffffff7ffffbbfffbbg10/3bffffff3fff33ffffff7g16/7bfffbg11/b7g10/7fffffffffb3bg27/",
  "b7fbffb23fbfbfbbg35/7afbf3fbfb7g26/7ffffbbg13/7bfbffafffbf2f63g22/67bfabefffffff3fbf67",
  "bfffffffeeeg19/7ffeg17/bfbfffbffeg11/2g16/7g17/7ag167/efefeg27/eeg22/eeeg225/e7fffffff",
  "f7ffeg11/7ffff77ffff66g14/6g13/6fffffeefffffeffffffffef66g11/7ffffefefffffff6g19/3f7ff",
  "fafef6f6f6fffffff6f6g23/efefffef6g17/7g111/ef77ffffff7g25/6f6fffeg25/67g10/77ffffffff6",
  "fffff7g11/e7e7g21/77ffff7g10/eg11/eg13/77ffeeefffff67g15/7g10/bbf7fffffffffbfbffffffff",
  "f7ffff3bfffff3ffff2ff3ffffffff6g11/6ff7g17/7fff7ffffeffffff7ffffe77fffffff6ffeffbffffb",
  "g14/227f2g25/efffffeeffffffff2fff7fffb7ffffff7ffff7fffffff7g27/7fffff77f7fff77ffffff7g",
  "15/77g21/7g26/7fffffbfffffffff7fff3f7fff2f7fafafffffffff2f2g11/6f7g11/7fafffffaf2fffff",
  "7g13/7g29/7fff7f7f6f7fffffffffeg21/efffffefffff6fff7g13/7ffff733ffffffeffffbbfffbbfff7",
  "fffff73bffff2g13/ag15/6g13/efff27eff7fffff7g10/eg14/bfffffbffffffff3g11/2g23/efffffag1",
  "1/eff7g18/"]

/-- Packed bitset 40 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask40 : Nat := sunMask% [
  "ffffb3ffffff7ffffbbffffbg10/bbffffff3fffb3ffffff7g16/7ffffbg33/bbbg37/bfbfbbg36/afbfbf",
  "ffbg47/7fffffefffff7fe7g22/e7ffeg13/e7ffffffffeeeg19/7ffeg17/bfbfffbg14/ag16/7g17/7g45",
  "2/e7ffffffff7ffeg11/7g10/66g28/6fffffeffffffeg10/6g17/efefffffff7g19/3fffffafef7f6feff",
  "fffff7g25/efefffefeg129/efffffffff7g25/6fefffeg25/eg12/7ffffffff6fffff7g11/e7eg22/7g46",
  "/eg24/7g35/7ffff7ffffff7ffff6g11/6g11/6g24/7ffffeg11/e7ffffffff6ffefffffffbg14/22ff3g2",
  "5/efffffeeffffffff2fffffffb7g19/7g36/7ffff7ffffff7g16/7g48/7g19/7fffffefffefefffffffff",
  "6g13/6g15/efffffff6g53/7g53/7g19/b3g11/bffffbbfff7fffff7bbffffag29/eg17/a7fff7fffff7g1",
  "0/eg14/bg14/3g11/2g29/ag11/eff7g18/"]

/-- Packed bitset 41 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask41 : Nat := sunMask% [
  "g12/7ffffbbfffbbg10/bbffffff7ffff3ffffff7g16/7bg27/7g10/7g28/b7fbffb6ffffbffbg36/afbff",
  "fffb7g46/7fffffefffff7ff7g26/eg14/7ffffffffeeeg22/eg17/bfbg18/2g205/eg29/eeg22/eeeg225",
  "/efffffffff7g19/7g21/7g13/7fffffeg17/6g27/7g19/7g21/7f7g49/7g111/ef7fffffff7g25/ef6fff",
  "eg25/6g11/7fffffffff6fffff7g12/7eg28/7g37/7fffeg47/bg11/7ffff3bg10/2g11/6g36/7ffffefff",
  "fff7ffffe77fffffff6ffefffffffbg14/a67f6g31/eeffffffff2g20/7g35/7ffffffff7ffff7ffffff7g",
  "16/7g21/7g26/7g25/efffefefffffffff6feg11/7g15/efffffff6g126/7ffffffffeffffbfffffffff7f",
  "ffff7bbffff2g13/ag15/6g13/effff7fff7fffff7g10/eg14/bfffffbg20/ag41/eff7g18/"]

/-- Packed bitset 42 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask42 : Nat := sunMask% [
  "fffff7ffffff7fffffbfffbg19/3ffff7ffffff7g16/7g16/b7g20/bbbg37/bfbffbg36/afbfbfffbg32/b",
  "g20/efffff7ff3g26/ebeg11/e7ffffffffeeeg19/7ffeg38/2g16/7g17/7g170/eg29/eeg22/eeeg225/e",
  "fffffffff7g25/6g15/6g13/7fffffeg17/6g27/7g41/7g163/efffffffff7g25/6fefffeg25/e7g20/6ff",
  "fff7g11/e7e7g21/7g16/eg11/eg14/7ffeeffffffeg28/bf7fffffffffbfbfffffffff7g16/2ff3ffffff",
  "ff6g14/7g21/7ffffeg11/e7ffffffff6ffefffffffbg14/77ff2g31/eeffffffff2g143/7g25/6fffefef",
  "ffffffff6f6g11/7g15/efffffff6fffff7g121/b3g11/bbfffbbfff7g12/ag13/ag15/eg13/effff7fff7",
  "fffff7g25/bfffffbg20/ag41/eff7g18/"]

/-- Packed bitset 43 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask43 : Nat := sunMask% [
  "ffffb3ffffff7ffffbbfffbbg10/bbffffff3ffff3ffffff7g16/7bg27/7g10/7g38/bfbg39/afbfffffb7",
  "g26/7g25/efffffeff7g23/7ffefffffffff7fff7fffffffffeeeg22/eg17/bfbfffbffeg11/2g16/7g17/",
  "7g452/efffffffff7g25/eg29/6fffffeg17/6g17/efefffffff7g19/3fffffafeg13/7f6g23/efeg135/e",
  "ff7ffffff7g25/ef6fffeg25/6g11/7fffffffffefffff7g12/7eg51/eg13/7g28/7g10/bg12/bg11/7fff",
  "f3bfffff3ffff2g11/6g11/6g24/7ffffeg11/e7ffffffff6ffeffbffffbg14/b27f3g25/efffffeefffff",
  "fff2fffffffb7g19/7g27/7ffffffff7ffff7ffffff7g15/77g48/7g19/7fffffefffefefffffffff6feg1",
  "1/6g13/7fefffffffeg57/eg11/eg21/eg11/eg22/7b3g11/bffffbbfff7fffff7bbffff2g29/6g17/27ff",
  "f7fffff7g10/eg14/bg26/2g29/ag11/eff7g18/"]

/-- Packed bitset 44 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask44 : Nat := sunMask% [
  "20a9f50f2f00g12/806dffffffff0f2b1f4f6f44dc6f440039f0083d02f229f1ffffff99a988336f220929",
  "0fffffff40290222bf2bg12/201f01805ff1g18/545f4f081f01545f47f65fc5ffffff989fc9a33f231f1f",
  "0f9b9fdd001f0b008107222f26ffffff400d1681fdf6ffffff4f0307555f57ffffff801106801f06f3012f",
  "01230fbfabeeffffff01214f88898e44f5466fef670f2f20ffffff0f1f229f5ff1ffffff9f0fa3ffff6fcf",
  "fffc9f9faa8fff30ffffa9ff3f359fcfa8ff2f230f0f2f8f8fa81f5fb3g109/4cdf755555dffffff544546",
  "fc45f4ffffff5f4746544f445cc54cfffffff4554cf6454d556744ddcdccffffff554d4ffdcdcd54f746f0",
  "f101300118ffffff300500b04ff0ffffffff8382746f4474654430110f301581fa8989312304baffaabfbf",
  "aaffffffb98fac3001821f91911f1913ffffff0f05008fcdffffffff0f03024fff4f4f55478f19000f35f0",
  "ff01010f2f04bf9f9f2f2f2a0f010f9f999f1f1113g108/0b81e19901f0ffffff09f56f8965f8g12/4d4f6",
  "6fdcded0991604915f0ff41732f23649f89e82bff62f9036fffffff0dff62cfc1110ff110ffffff2ff51g1",
  "5/df124f6f544f45f49f5f108fddf9ff41110f63149fd9982fff321ff19f8fc9da4fc5f6f0914g13/44454",
  "6a267f2ffffffff0342ffffff4445442f336288ffc8f201414123cf9889c8676f66f1014fffffff0201624",
  "4cd45444d44ffffff555f55e66ff6ffffff4fff46666f6e444d44667f664c5d44fe4d45557f5ddfdfdd676",
  "f66ffffffeeefee44ff4614f111154188ffffff144d029445f0ffffff1f4312544f64744546145180147f0",
  "0f6cf11ffffff9cc988ffefaaf5511f9cc9889c51f2a1836f800322fffffff00724g12/8ff322c44fe5c44",
  "7e48f9321819720f28329adafac988ba8a72f2a81032f999bb9800b22g108/0f95010f0500ffffff0f0500",
  "af6ff2ffffff4f07124f5f446f65463f373f0f1502ff05010f270f9f8d882f2ff20f0f1fffffff0f0502f3",
  "f3a3g14/afaafb6g11/2323f77ff7f76ff7f3332fffbfaefffffff32726fbfbaaf32f22f32f2ffbfbeff32",
  "323f09f41f00340fffffff11d51f955f1ffffffff0b42f44f67f66766f01f42f55557f22141f33375f889c",
  "cf3af62f1134ff889ccfffffff3fff30f8fffffffff018ff089efffffffff0f8ff2f5cff4ffeff60f9ff21",
  "19ff5fb8ff923fff699fff823aff211cfff999fff01cffa"]

/-- Packed bitset 45 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask45 : Nat := sunMask% [
  "20a9f50f2f00g12/806dffffffff0f2b1f4f6f44546f440039f0003d02f229f1ffffff99a988336f220129",
  "0fffffff40290222bf23g12/201f01805ff1g18/545f4f001f01545f47f65f45ffffff989fc9233f231f1f",
  "0f9b9fdd001f0b008107222f26ffffff40051681f5f6ffffff4f0307555f57ffffff001106001f06f3012f",
  "01230fbfabeeffffff01214f88898e44f5466fef670f2f20ffffff0f1f229f5ff1ffffff1f0f23ffff6fcf",
  "fffc9f9faa0fff30ffffa9ff3f359fcfa8ff2f230f0f2f8f8fa81f5f33g109/4c5f7555555ffffff544546",
  "f445f4ffffff5f4746544f4454454cfffffff4554cf6454d556744ddcdccffffff55454ffdcdcd54f746f0",
  "f101300110ffffff300500b04ff0ffffffff0302746f4474654430110f301501fa8989312304baffaabfbf",
  "aaffffffb98fac3001021f91111f1113ffffff0f05008fcdffffffff0f03024fff4f4f55470f11000f35f0",
  "ff01010f2f04bf9f9f2f2f2a0f010f9f999f1f1113g108/0b8161190170ffffff09f56f8965f0g12/4d4f6",
  "6fdcded0911604915f0ff41732f23649f89e82bff62f9036fffffff0dff624fc1110ff110ffffff2ff51g1",
  "5/5f124f6f544f45f41f5f108fddf9ff41110f63149fd9982fff321ff11f8fc9da4f45f6f0914g13/44454",
  "6a267f2ffffffff0342ffffff4445442f336288ffc8f2014141234f9889c8676f66f1014fffffff0201624",
  "4cd45444d44ffffff555f55e66ff6ffffff4fff46666f6e444d44667f66445d44f64d45557f5ddfdfdd676",
  "f66ffffffeeefee44ff4614f111154100ffffff1445029445f0ffffff1f4312544f64744546145100147f0",
  "0f64f11ffffff9cc988ffefaaf5511f9cc9881451f2a1836f800322fffffff00724g12/8ff322c44f65c44",
  "7648f1321811720f20329adafac988ba8a72f2a81032f999bb9800322g108/0f95010f0500ffffff0f0500",
  "af6ff2ffffff4f07124f5f446f65463f373f0f1502ff05010f270f9f8d882f2ff20f0f1fffffff0f0502f3",
  "f323g14/afaaf367g10/2323f77ff7f767f7f3332fffbfaefffffff32726fbfbaaf32f22f32f2ffbfbeff3",
  "2323f09f41f00340fffffff11551f155f1ffffffff0342f44f67f66766f01f42f55557f22141f33375f889",
  "ccf32f62f1134ff889ccfffffff3fff30f8fffffffff018ff081efffffffff0f8ff2f5cff4f7eff60f9ff2",
  "119ff5f38ff923fff699fff823aff211cfff999fff01cffa"]

/-- Packed bitset 46 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask46 : Nat := sunMask% [
  "g24/d7g10/bfffbfdfffd5ffffdff7fffda9ff93g12/99ffbcf3ffbf9bff9ffffffff1ff9bafffabg16/ab",
  "f77g22/77fefffffff777ff7g12/bfffefe7ffafbfffafffffff77fffb67eg22/7g10/6fefff57g16/ag17",
  "/bfbg21/47ffff6feg23/7ffdffffffff3feg19/afffb8g12/9fdfedffbfabffcfefffffffdfffbg127/5f",
  "ffd6ff7fffffffff7f7feefdfffdfdg11/d5fdcg12/dfdfccffffffdfffcfffffff5dffceg126/0fff82g1",
  "2/6fffaf5fffdfffffcffffff72ffff0g12/bfffbf6fffaf9fff9fffffff5fff9g133/dg17/ddg11/ddfff",
  "6d3g15/9fffffebfffffddfeg15/df91g34/bf7fffffffdfffff5fd5efdff9g12/bfdf9e6fffbfbfffdfff",
  "ffff6ffffeg18/4f4ff7ff7g11/affbg14/7ff7bffffdg14/9fffefffffff8g14/bg109/7g16/7ffffff7g",
  "10/7fffff77fffff7g58/e7cfeg36/6f7ffffffdffffffff5f7dff4g16/eeg18/d7g114/9f89g12/0f4f88",
  "g14/afba5fffffff7fefffffff3f1f93g12/bf9f9dffffffcfcfdg14/3ffb3g16/bbg17/3f7fff7f7g29/b",
  "ffbffffff3g13/3fffbg216/"]

/-- Packed bitset 47 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask47 : Nat := sunMask% [
  "g25/7g14/bg20/dg32/bffffffff5ffbfbfffbbg16/bg37/77g16/bg11/bfffbg55/dg17/bg17/bg58/dg3",
  "0/bg17/bffffdg22/bg127/7g24/dfffdfdg11/dg16/dffffdffffffdg12/dg130/dg17/7fffffdg16/77g",
  "23/7g173/ddg11/dffff7dg29/dg20/9g35/bg17/ddg18/bfffdf7fffffbfffdg31/5g22/bg192/7ffffff",
  "7g16/77g105/7f7g15/df7g158/99g12/dfffdg17/bfdg17/bfff9g13/bfff9dffffffdg18/bffbbg16/bg",
  "18/3f7g45/7g13/3g220/"]

/-- Packed bitset 48 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask48 : Nat := sunMask% [
  "g24/dg11/bfffbffffff5ffffdg11/d7g16/bcffffbf9fff9g13/afffag17/abg26/7feg12/7g16/efefff",
  "afffffag51/eg69/eg39/eg24/cg14/dfedffffabffcfeg139/7fffd6g23/dg16/dcg14/dfcdffffffdfff",
  "cg361/dg59/efffffffffeg17/9g37/7g39/9fefffbfbfffdg31/df4g17/eg26/dg26/cg141/7g17/7ffff",
  "f7g65/efffeg36/7g23/6g16/eeg150/5f6ff8g14/effa5fffffff7g14/7g17/dffffffcfeg19/bg17/bbg",
  "17/3fffff7g34/bg241/"]

/-- Packed bitset 49 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask49 : Nat := sunMask% [
  "g24/dg11/bfffbg20/dffbg20/7ffff9fffbg13/bfffbg17/bg26/7g11/7g16/bg11/bfffbg49/7fffff5g",
  "35/bg107/bffffdg150/7fffdg20/dfffdfdg11/dffdg13/dfffddffffffdfffdg139/dfff9g13/7fffbf5",
  "fffffffffdffffff7g18/bfffbf7fffff9g149/dg17/ddg47/dg20/9g53/d5g18/bfff9fffffffbfffdg31",
  "/dg40/7g174/7g23/77g105/7f7g17/7g172/dg22/bdg35/bffffdffffffdg18/bffbg17/bg18/3f7fffff",
  "7g29/bffbffffff7g234/"]

/-- Packed bitset 50 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask50 : Nat := sunMask% [
  "g40/bfffffd5ffffdg35/bfffff9g17/bbg16/bbg36/7g17/bfffffffffbfffffbg181/bffff9g12/9ffff",
  "dffffbbg144/5ffff7g23/dg17/dg12/dfffddffffffdfffdg139/dg23/dg16/77ffffdg18/7g173/dg17/",
  "7g17/bg88/5fffff9g12/bg11/bg35/5g22/bg23/dg299/7g179/9g12/5ffffdg18/5g17/3ffffbg12/bff",
  "ffdffffffdg21/b3g16/bbg17/3fffff7g276/"]

/-- Packed bitset 51 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask51 : Nat := sunMask% [
  "bg23/dg15/9f7fffd5ffffdg12/7g18/3fffb79fff9g15/bfabg12/bfffb9g26/5g13/e7g18/ef7fe7ff1f",
  "bfdfdffdffffffff8f8fff6feg11/9g15/8f8fff5g19/cfffffffffafag21/efefffffffefffffefefefff",
  "ffff5f5g15/9fffbg23/b8g20/6fffff0fbfcfefedg116/efffdfdfddffffffdfffdg13/dfdfdfffcfcdff",
  "ffdg12/cffffffffeffeg12/dfdfdfffdfcdg330/dfffe9dfdffdg12/df7ff9g20/eg21/6f6fe6ffffffaf",
  "ffe6g22/9f7fffdfffffff3g23/6fefdg25/2f7fbg11/bfbfff9fefcfdg25/df5fdg15/0fcfffffffff4fd",
  "g21/2fefffffff7f7fffff0fdg15/cfcdg20/7ff7ffffffdfffdfefefefff7fdg19/df7ffdffffffef6fe6",
  "g23/bffcffdffffffffdff3ffdff1ffffffffcff2ffcffdffeg14/1g20/efffffdfffffcffcffffffefefe",
  "g18/7g16/b3ef6fefffeg13/a6ffffffefefaeffffffef6faeg126/8f9fff4f4ff5ffffffff1ff1ff7ff3f",
  "fffffff0ff2cf5ff5ff6g14/7g24/af0g19/bbg14/bfbbg14/bfb3ff7ff7ff7g41/3fbg15/9ff9g14/1ff1",
  "ff7ff3ffffffff9ffeff4ff7ff7g14/7ffffffff3ff5ffffffffaff6ffffffffcffcg24/dfdffdg12/efef",
  "ffffeg20/5ffffffeg17/dfffffdfdfffffffff"]

/-- Packed bitset 52 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask52 : Nat := sunMask% [
  "g24/dg15/bffffff5ffffdg12/7g22/b79fff9g17/ag45/7g14/7g18/efffefffffbg51/afffff7g29/ag2",
  "3/eg45/bfffbg24/cg20/efffffcfbfcfefeg162/dffffdg12/cg24/dfdfdfffdfddg335/dg18/dg47/6f6",
  "fefffffffefffe6g22/dg37/7g51/dfefcfdg45/ag11/5g23/ag17/cg17/dfcg47/dg19/df7g11/efeeg10",
  "4/efffffdfffffcg13/eg60/6ffffffefefeg141/9g35/afffdf7fffff7g39/efcg19/bg39/7ff7g276/"]

/-- Packed bitset 53 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask53 : Nat := sunMask% [
  "g24/dg15/9ffffff5g40/bfbfffbg15/bffbg86/dfffffdffdg14/6feg27/efffff7g29/efeg21/efeg93/",
  "efffffcfffeg125/dfdffdg24/dfdfdfffefedg26/eg23/dfcdg335/bg18/df7g87/7g35/6feg49/dfefcf",
  "dg45/8feg33/2feg15/cg19/eg39/eg74/dg17/7g17/dg64/eg35/b7ef6g29/efag141/bg23/7ff7ffffff",
  "ff0ff7cg47/efcg19/bbg32/bfbfff7g49/bg15/bff9g20/7ff7ffffffffbfffffeff7g26/3ff7ffffffff",
  "ag57/efefffffeg53/dfffffffff"]

/-- Packed bitset 54 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask54 : Nat := sunMask% [
  "bg23/dg15/bffffff5g17/7g22/bfbfffbg15/bg107/dg35/afffff7g29/eg23/eg49/bg24/dg20/efffff",
  "cfbfefefedg161/dg26/eg17/dfdfffdfddg354/df7g123/7g51/dfefcfdg45/afeg33/afeg15/cg17/dfc",
  "g81/efeg127/efffeg35/b3g22/b7ffffffefefag139/8f9g35/aff7dg22/7g24/efcg19/bg35/bbff7g49",
  "/bg229/"]

/-- Packed bitset 55 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask55 : Nat := sunMask% [
  "g24/dg15/9f7fffd5ffffdg35/bf9fff9g15/bffbg17/9g26/dg41/9fffffdffdg44/afffff7g29/ag23/e",
  "g27/5f7g15/9g49/efffff0fffeg137/dfffdg13/dfdfdfffefcdffffdg37/dfdfdfffdfddg334/ebg18/d",
  "g25/eg21/7f6fe7g10/eg23/dg13/7g23/6feg27/7g21/dfefcfdg25/df7fdg15/0fcfffffffff6g23/2fe",
  "g15/0fdg17/edg30/dfffffefeg32/dg53/bfffffbg17/dffeg35/efffffdfffffcffdg10/eg18/7g16/bf",
  "ef6fefffeg23/efag11/ag147/bff9fffffbffffffff0fffdffffdff6g39/af0g19/bbg14/bfbbg14/bfbf",
  "ff7fffff7g41/3fbg15/bff9g14/3ff1fffffbffffffffbffffffff7ff7g35/ag11/cffdg42/efffffffeg",
  "45/dfffffffdfffffffff"]

/-- Packed bitset 56 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask56 : Nat := sunMask% [
  "abg22/dg11/bfff3fffff75g13/9ff33g12/b9ffbff3ff339fffbg17/ag43/777feffffffff7fff7g12/bf",
  "ffeff7ffbfbfffbg15/dffff7eg27/7fefff5f7g27/dfefffbg17/bfdfffffffffefffffefefeeg24/bf7f",
  "abffff7ffffffdg10/7cffffffff7f3fffdfefffefafffcfffbfdfb9g115/ddfffdddfdg15/dg20/dffffc",
  "cg20/efefdfdfcfffffffdfffdffddfddg12/7fcg17/5g11/efff7f7fff7f7g27/bg29/9fffffdfffdg13/",
  "dg11/3fff2f5fff7f6fff47g11/4ffffff5fffffbfffbf6fff2e8g126/bdfffdddg15/dg17/ddg28/6f6f6",
  "fffffffebfffffddg19/df7g33/7f7f7f7g25/6fffffffdfdf6fff7fffffdfffdfdg33/7g11/efffffffff",
  "7f5g10/bg10/4fefffbbffffefeffffbcg16/ddfcg31/7fff7677ff7f7dffdffffffffdffdfffffff5f7f5",
  "fffffffefefeg19/bfffbf57eg15/dfdfffffffff3fefbf55ff7f77ffeg11/dg21/efaffddf9f9ddf9ffff",
  "fffefffeg35/77f7ffffeffffefffffff7ff76ffffffefefefffffeg133/afffff4f6ff4g14/7g11/effa5",
  "f7fffef7ff6g11/7g12/9g11/cfeg16/bffbg35/73ff7ff7f7fff7g25/bffbff3ff73fffffffbg226/"]

/-- Packed bitset 57 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask57 : Nat := sunMask% [
  "g24/dg11/bg24/9ffb3g12/bbffbff3ffb39fffbg17/ag56/7fff7g12/bfffefffffbfbfffbg49/7fffff5",
  "g35/bg17/bg11/eg64/cg22/efffffffbfffbg197/eg133/9g23/dg11/3fffff5g22/4g12/bfffbf6fffaf",
  "9g126/bg22/dg17/ddg40/ebfffffdg20/dg77/dfefffffffffdg74/bg17/bffffeffffffbg148/dg11/7f",
  "ffff55g20/dg32/dffdfffffffefffeg36/7f7g17/7fff6g16/eg175/5g22/7g12/bg11/cg18/bffbg36/3",
  "g37/bffbff7fff3fffffffbg226/"]

/-- Packed bitset 58 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask58 : Nat := sunMask% [
  "bg87/bfbfffbg17/ag89/bg51/efffff7g29/eg74/bg23/eg20/efffffeg197/eg59/7g11/efff7g523/7g",
  "11/eg33/6feg17/eg19/eg37/7g29/7f7g11/efeg23/bg33/eg47/efafffffbg13/efffeg60/effffffefe",
  "feg139/ag37/eg51/efeg19/bg36/bff7g279/"]

/-- Packed bitset 59 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask59 : Nat := sunMask% [
  "g61/bffbbg19/3ffbg23/ag139/7fffff7g53/bg76/eg30/bfffbbg823/bg10/6g11/eg27/eg31/7ffffe7",
  "7g28/7g39/bg38/7g44/bg19/efffeg38/7g17/7fffeffffffefffeg229/eg18/bffbg36/bg43/3g11/bg2",
  "26/"]

/-- Packed bitset 60 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask60 : Nat := sunMask% [
  "g24/dg11/bfffbffffff5g17/7g22/bf9fffbg17/ag45/7feg12/7g28/bg57/7g29/eg23/dg49/ag24/cg2",
  "6/cfffbfdfbg162/dffffcg37/dfffdfffdfddg354/dg47/6fefefffffffeg27/dg37/7g29/6g21/dfffdg",
  "47/eg33/4g19/cg17/dfcg31/7ffff77fffffffffdg11/dfffffff5f7fdg11/eg23/bg35/bg23/dg23/bff",
  "fdf9fffdf9fffffffefffeg36/7g23/6ffffffefefeg177/effa5f7fffff7g14/7g24/cfeg19/bg36/3ff7",
  "ff7g276/"]

/-- Packed bitset 61 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask61 : Nat := sunMask% [
  "2ff9f5g18/cffdffffffff0ffb9fefffc5ffffcf6ffffa4ffff7fffbg11/9883fffa21fff8g13/afbfabg1",
  "4/bfbbg26/7fef2f3ffb7ffff7ffffefffffffffbfebafbfafff3fafbfbg11/e7f7g21/dg10/0fffff5g11",
  "/11fffffffefff3ffffabffffbbfeg14/c9feffffff6fefeg13/1f1fbg13/9fffag13/9f9fea8fffb8ffff",
  "efff3fffffdfe8ffafab0f0faf8f8fag133/5f4fd6fffffeffffff5f5fdfffcfcdfffdcg12/cffdfdfffff",
  "ffffddcdffffff5f4dcfffdfddg330/0fafe5g18/cffffcg12/4f4fefffdfef4fffec6ffff6ffcfff6f2fe",
  "6ffffed2fffe6ff6feg15/e995g12/3g23/6feff7fffdff9f5fdddffffdffffff0f6bb6fff99cafffb61ff",
  "99fcfcfdeffffffffb1cg13/5f45dfeff7g10/03cfffffffff55cfaf33eb8ffffdff83cfff77efff99d9ff",
  "ffffff01cg13/4fedf5g12/5f5ff5effffeffffff5fffff6f6ffffffdff6ffffe4ffff6ffdfff5f7ffdfff",
  "ffd6feff6g21/7f7g12/7f6ff6fff7feffffff7f77ff7f6ff7ff77g13/effeg14/effeffefff7ffffeffef",
  "fffffefe7eg15/e7f6g15/7ffff6fefffffeg12/6ffefefefefeeffffeeefffeeg128/bg15/1fcff8effff",
  "effffff4f0fff5f5ffdff7fff3f3fff0ffffaffafff0fffffff9ff92fafff6f0g18/3b3g14/bfbbg14/37b",
  "fff7ff7ff7fffff33ffffffbg16/bbbffffffff3g17/bfc1g14/1dd1fff5fdffffffff1bcfffdff7ff77ef",
  "ff5fcafffff7ffe7cg11/eeffafe2fff3dfff89cg25/bf8g23/efffffffff8f9fff9fffffffdfffeg13/af",
  "ff9fffff9f9fffffffff"]

/-- Packed bitset 62 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask62 : Nat := sunMask% [
  "fffff5g34/bfffffd5g17/7g16/b8ffffbfffff9g17/abg16/bbg36/7ffff7g16/ebffffafffffag15/eff",
  "7g32/eg26/eg17/eg26/eg55/ee8ffff8g14/dfe9ffafabff8g141/5ffff6g22/edg17/cg14/dfcdffffff",
  "7fffeg397/7g23/efffffffffeg18/5g36/6ffff7g17/dg18/efffff3g35/5fcg17/eg26/dg14/9g11/ag1",
  "7/eg15/5fdff5g12/7fffff6g16/ecffffeg18/6feff6g104/eg23/efeg41/eg18/6g16/eeefffeeg128/b",
  "g15/1feff8g14/efff5g17/1ffffbg14/9ff9ffffff6f8g19/b3g16/bbg23/7g64/cg15/dfdg17/eg15/df",
  "cg23/efffeg129/"]

/-- Packed bitset 63 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask63 : Nat := sunMask% [
  "fffff5g18/dg11/1fff9fffffd5ffffdg12/7g16/bf3fffb79fff9g15/bfabg16/bbg41/7g16/efafbfaff",
  "fbfbg51/8fffff5g29/ag23/eg11/eg15/1f3fbg13/9fffbg23/b8g14/dfefffafbbff0fbfcfdfeg133/df",
  "fff6g12/df5fdfffcfcdffffdg12/cg26/7fffffdfddg334/eg19/cffffdg42/6f6fe7ffffff2fffe7g22/",
  "9g13/3g23/6feg27/0fffbfffffbfffffbfdfffdfcfcfdg25/5f6fdfeg13/0fcfffffffff5fdg12/dg26/0",
  "fdg15/effdg18/eg11/dfffff6feg20/6g11/dffffff7ffff7g23/7g14/6ff6g20/6fffff7g35/eg11/eff",
  "effffffffefeg15/eff6g20/6feg18/6ffffffefefeeffffffefffeeg146/eff8g14/0fffdfdffdff7g14/",
  "bg14/dfffffffffef0g19/b3g14/bfbbg14/bfbfff7ff7ff7g41/3g17/bff1g14/3ff1g14/bfffffdff7ff",
  "7g14/7g20/aff2ffffffffdg27/bfbg23/eg27/eg13/bfff9fffffdfdfffffffff"]

/-- Packed bitset 64 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask64 : Nat := sunMask% [
  "effffdg18/dg11/bfffbfffffd5ffffdg12/7g16/bfffffbf9fff9g17/abg16/bbg26/7feg12/7g16/efef",
  "ffafffffbg51/2fffff7g35/bg27/eg35/bfffeg23/b8g14/dfefffbfabffcfbg139/5fffd6g12/7f7ffff",
  "ffffdffffcg12/cg16/efffffffdfdfdg339/bg21/dg59/eg27/9g37/7g39/9fffffbfbfff9g31/5f4g17/",
  "ag11/dg29/bg11/cg51/7fffff7g22/eg18/6ffff6g126/efffeg60/6g18/efffeeg128/bg17/eff8g14/a",
  "fff5f7fffff7g29/bfffffffffefeg19/bbg16/bbg20/7ff7g34/bg30/dg14/5ff5g23/7ff7g14/7g150/"]

/-- Packed bitset 65 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask65 : Nat := sunMask% [
  "fffbf5g30/bffbbfefffc5g17/7g15/b8c3fffbf9g19/bfabg16/bbg32/7fff7ffff7ffffeg11/efafbfaf",
  "ff3g17/eg35/efffff5g20/efffbffffabfffffbfeg26/efeg13/1fffbg13/bg19/dfff8ffff8ffffeffff",
  "fffffdffcffafab8f0g146/6fffffeffffffff7fffffcfedg17/cg14/dfddffffffff6g341/afeg37/4f6f",
  "eg13/7ffff7ffffff6f6fe7ffffef2ffff6g21/bf5g12/3g23/6feff7g12/dffffdffffff6f6bf6fffbfff",
  "ffff69g20/7cg13/5ff7dg15/63eg15/73ff9ffffdff83cfffffffffdbg10/07g16/eff5g23/eg12/6feg1",
  "5/4ffff6ffdg14/dg27/7f7g17/6g15/7ffff6ff7g17/effeg14/effeffefff7g16/e7eg34/7ffffffeg18",
  "/6ffefefefefeefffffeefffeeg144/1ffff8g12/7f6fffdfdffdg12/3ffffbffffffafffffffdff92faff",
  "fef4g18/3b3g16/bbg14/7fffff7ff7ffffffff7fffffffbg27/3g17/bfc1g16/d5g16/efffdff7fffffff",
  "fdffffffff7fff7cg11/eeffafe2fff7g58/eg11/dfff9fffffffdfffeg13/efffdg17/"]

/-- Packed bitset 66 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask66 : Nat := sunMask% [
  "1fea82ffffff6ffa2a0ffa004ffe440f1a289fca8f0f8a00ff8af80f8e082ffe23af2ff32f6e22ffcf4c0f",
  "0f800f0aff8f0a00ffffff1fb280ffffff4ffa0a0ff2204ffe442fb2faffffff9f9a88ffbafag14/9f0f6f",
  "f666ffde4f0f9f0f0f93ff8f9a40ffffff1f26f0ffffff4ffef8ffffff5ff7f5ff76fa9fcefc0f06f0ff8e",
  "f80f86faffffff4f8ff12f27f2ff4ef70f0ff02f4fff8f06f0ffffff3f2ac1ffffff5ffa481ffb515ffec4",
  "ff1af81f4f448f4a40ff8ac8affac82ffa622f2f632f3af2ff4f44ff0f410f0ag122/3f22a2ffffff4ffa0",
  "00ff2006ff7660f12091fc2041f0220ff8aa8ffffff2ff62f0f0f012fe2faff4e44ffffff2f22ff8f0201f",
  "fffff1fff81fffffffffb00fff2024ff6440f12891f42041f1311ffaaaa0f02083ff33b0f0f016f6666ff4",
  "ef40f1f00ffffffcf0204g114/5f66ffffffff4ffef44ff6f4fff6f4ffffff5f46f45f57ffffceffff4efe",
  "7ff6f64f4fff6f66ffff6ef7ff4ff44f46ffef46ffffffffdfefcfffffffcffa0f2ff22ffff65f1f3a0f1f",
  "620f0f220fffaaff0fe60fffffff0f2f0f2f222fff6e4f2f2f0f0f2fffaf222fffffff1fff80ffffff4fff",
  "400fff00ffff444f5fcc1f4f040f0f00ff8f8affffff3fff221f0f016fff3aff4f4c4f0fff4f0fffcf0f40",
  "ffffff9f2383ffffff5ffbb18ffa8b4ff6f7ffffff1f42858faa89ff8b898f028d7ff6e70f1f81ffffffff",
  "6ee74f1faf4f02ff8f0289ffffff5fe6ccffffff4ffe4c4ff64c4ff64c6fdffc5fc64c6fe66effcecc6ff6",
  "6e6ff66f4fdf4d6ff76effff5dffffff4fd6ffefc6cdffffff7f66e6ffffff7ffee66ffff67ff7f77f7fff",
  "7f66e66f66e6ffeeee6f66eeeffeeeff6fe7fff6e6ff6ee66f6fe67ff7ffefeeeeffffff5f3399ffffff5f",
  "ffdd1ff319ffffff1f131bff531f1ff39fff9b9b1f1319fff37f9f9fd93f333bff5f5d1fff1f5f93ff9f13",
  "19ffffff1ff395ffffff5ffb513fff115ff7551ff3f9ffffff1ff311ffff9f7ff3bbbffbbb1fff13fff333",
  "fffff59fff9f1ff3ff9ff311ffffff1f2280ffffff4ffa810ff2004ff6440f12081fc2140f0200fffb990f",
  "f2482ff2a32f2ff12f2722ff4e442f2f222f02ff8fba88ffffff1f2ba0ffffff4ffe200ff2204ffe664f76",
  "6c1f4ffc0f03f0ffdeec0f0f282ff22a0f0f212f2223ff4eff0f0f602f02g17/680fffffffffe20fff600f",
  "ff6f4fff608fff604fff640fffff8fff6fafffe62ffff57fffffffffe44ffff00fff6fffff711ffffff5f6",
  "6cfffffff6ffa21fff3155ff7d50f1209ffffff1f020fff8b89ff464d3ff3b30f0f092f2233ff4e450f0ff",
  "10f02ff8f0a01ffffff"]

/-- Packed bitset 67 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask67 : Nat := sunMask% [
  "fffbabg12/bfffebffffeeffffffbffbbfbffbaeffffff3fff2fffff7fffffffbfff2bffffeeffffff3g39",
  "/aaffffeg13/bfffaeg28/eg11/afffffffbg13/a7f3g21/7ffffffffbfefffbffff7g23/7afa7ffffefff",
  "efbffaag19/afeg13/bfffffffffefffffff3fff7fafffeg11/efafffff6fffff2fbfffffefffffefef2fb",
  "g146/effff6fffff6fffff66ffff67g16/eg17/eg48/affffffbfffafffffff3ff777ffffff3ffb2f3ff33",
  "bffffff7fe767fffffe7fbf22ffffffffa3g119/7g14/effffffff7feffffff7fe7fe7ff7g10/effefff7f",
  "6ffffff6fffffffefffffeff66ff7ffeff7g36/7fbfff2f3fff7f2fff2fffffff7fff6g13/2fffafffffef",
  "6fffff6fffffefbg45/7fffff2g17/3g11/7g11/efffff6fbfffefag11/a3a7g12/efffab6ff7g10/efbfe",
  "ffbafffffffffefaffff7f7g20/bfaf6fb7ffefabg11/7eg17/ee6fff6efffffefff76e6ff76effffff7ff",
  "f6effffff6fffff7ff7g14/6ff7ffeff7g10/e7g23/7g11/7g16/eg29/effffff7ffffeg121/bg17/bbg22",
  "/bg11/bbfffffbg10/bbg140/bbbbg12/afffbfefffffffff7fbfeffffffbffffffff3fef3b2ffb3f7ffff",
  "fffa33g13/2fb7g18/eg17/affff7ffffff3ffff76ffff76g17/eg28/7fffff7g10/e7eg17/bfffffffbff",
  "f2fffffffbff32fffffffffefefbff3bg19/efefffbfb7ffafafffffffff"]

/-- Packed bitset 68 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask68 : Nat := sunMask% [
  "ffffeg17/efffffeeg17/eg10/6g17/6g53/eeffffeg59/eg21/e7f7g32/effffffff7g26/e7ffffeg31/e",
  "g53/eg29/eg150/eg10/7g107/eg41/eg11/efffffffffeg120/7g23/7feffffffffeg17/effeg20/effff",
  "feffefff7fffff7g36/7fffff6g23/6g23/eg123/eg14/7g21/7g10/eg24/7g24/effff7ffffeg120/7g23",
  "/7g65/7g372/7fffeg17/eg17/e77g16/7g18/eg17/effff7ffffff7fffffeffff7g18/eg28/7g18/eg29/",
  "6g10/7g10/efeffff7g22/effffff7ffffefffffffff"]

/-- Packed bitset 69 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask69 : Nat := sunMask% [
  "ffffabg36/bfffaeffffff3fffeg13/bfff2fffffeeg66/bfffbg29/eg11/afffffffbg13/e7g23/7g10/e",
  "ffffffff7g23/7efe7ffffffffeffffeeg19/bg15/bg17/bfffffafffeg11/efefffffeg23/afbg289/eg1",
  "5/efeffffffeffffeeffffffffeg253/7fffff2f7fff7f7fff2fffffff7fffeg13/6fffffffffef6g59/7f",
  "ffffag29/7g11/efffff6fffffefeg11/e7e7g21/7g10/efffeg13/efeg37/eg14/7g31/efff7ff6ffffef",
  "fffff7ffffeffffff7g23/6ff7fffff7g35/7g11/7g53/7g126/bg17/bbg22/bg12/bg16/bg141/bbfbg32",
  "/effffffbg10/effbffffff7fffffffa3g14/6fb7g18/eg17/bffff7ffffff3fffff6g52/7g17/7g41/bg1",
  "0/eg29/efffffbfffffefffffffff"]

/-- Packed bitset 70 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask70 : Nat := sunMask% [
  "ffffag13/bffffbg12/bffbbfbffbaeffffff7fffeg13/bfffafffffeeffffff3g39/bbg18/bfffbg41/ag",
  "21/a7f3g32/effffffff7g26/a7g10/bg23/afeg13/bg17/bg21/efbg11/3fbfffffefffffefef3fbg157/",
  "efffffefffffeg17/eg17/eg59/eg23/eg17/eg11/efffffffffeg255/bfffafbfffff3fffefffffff7fff",
  "eg13/7fffafffffef7fffff7g53/7g23/3g11/7g17/7fbfffffeg14/7g21/7g10/efbg15/efeffff7g26/7",
  "fb7ffffeg12/7g35/7ff7ff7feg11/effffff7ffffffff7g14/7ff7fffff7g11/7g23/7g11/7g53/7g126/",
  "bg17/bg23/bg12/bg16/bg142/bbbg16/bg15/effffffbg10/effbfffbbfffffffffa3bg15/b7g18/eg22/",
  "7g11/7effff7g18/eg28/7fffff7g38/bg11/bff3g10/efffbff3g22/efffbfb7ffffefffffffff"]

/-- Packed bitset 71 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask71 : Nat := sunMask% [
  "g83/eg134/e7g23/7g10/effffffff7g26/e7g379/eg50/eg14/effffffffeg120/7g23/7g10/e7fffff7g",
  "10/effeg20/efffffeffefff7fffff7g226/eff7g21/7g10/eg17/effffff7g34/eg32/eg11/eg11/eg11/",
  "eg51/7g23/7g11/7g53/7g376/eg35/e7g17/7g41/7g11/7fffff7g47/7g59/7g10/eg29/effffff7ffffe",
  "fffffffff"]

/-- Packed bitset 72 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask72 : Nat := sunMask% [
  "ffefa3ffffff6fff2bbfff7bffff7f7f3f3bbfefff2fef63ffffff2fbffbffffffef6ff7bfef2fffefefaf",
  "afefffafffaf6f2g10/3afffffff7ffb2bg10/7g13/bfbfbbg22/eg11/6f2fbf2f6fb7g16/67ffffffff7g",
  "19/7fffffefffef6ff7g18/effff77f67f7ffffff6fefff7fffffefeg14/7ffffff7fff6fbfff7bfffffff",
  "ffbfb3fff6fefff67ffffffaffbfbffffffefff67g17/76g249/eg21/efeg27/efefffefefffefffffffef",
  "ffffffffeg119/67ffffffff7ffffffff7fffff7ffffffff7f67ff7f7g21/ef6fff7ff7g10/efffef6g17/",
  "efeg10/b6g13/7f3b7fbfefef3f2f6fffffff7feg15/bfabffffefefffaf6fffffffbf6b6g117/6ff7ffff",
  "ff7g25/efffefeg25/eg19/6f6fffef7g12/7efffffffefff6ffff77ffff77fffffffffef7fefef6ffffff",
  "feg15/7ffff7eg16/7fffff7g10/7fefffffff7g14/7ffff7fff7ff7efef6fefffffff6f6g11/6feg17/ef",
  "7ff7ffefefeg25/bffffbg15/bffbg32/bffffffffbg26/7f7ffffff7fff7fffff7fffffff7g11/7fff77f",
  "fffff7g20/777g42/6fffeg15/7f7f7fef7f6f6fe7ffffff6g11/ef6ff77f6f6fffff7fffeff76f6g17/2b",
  "f3ffffff6ffffffff7fbffffff7f7fff7f6fff6ffff3ffffffeffffbffffffef6ff77f63f7ffefffffbff7",
  "ff2g18/7a3g10/6bffff3bfff7fffff73bffff2ffffff3g11/bg10/77g16/27fff7fffff7g10/67g11/bff",
  "fff7fffff7fffff3g10/2g29/23g10/effffff7g14/"]

/-- Packed bitset 73 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask73 : Nat := sunMask% [
  "ffefabg24/7f3f3bffefffafefefffffff3ffffbffffffef7fffffef2fffefefbfbfffffafffaf6f6g23/2",
  "bg10/7g13/bfbg37/ef3fbf2fffbg17/67g28/7fffffefffff7ff7g23/7ff67f7ffffffeg39/6fbfff7g13",
  "/bfffffefffefffffffbffbffffffffeg23/6g249/eg53/efffefeg11/efffffffffeg119/67g17/7fffff",
  "7ffffffff7f67ff7f7g27/7ff7g10/efffff6g17/efeg11/6g13/7fff7fbfffef3f2f6fffffff7g19/efff",
  "ffefefffaf6fffffffff6f6g117/6ff7g32/efffefeg25/eg25/eg14/7efffffffefffeffff77fffff7g11",
  "/7fefef6g23/7ffff7eg22/7g10/7g24/7ffff7ffffff7ffff6g11/6g11/7g24/7ffffeg120/7f7g10/7ff",
  "fff7fffffff7g11/7fff77ffffff7g20/777g140/bbfbg15/7g16/efffeg16/bg14/e3g16/ag19/a3g10/6",
  "fffffbbfff7ffffff3bffff6ffffff7g11/bg10/77g21/7g17/7g17/7fffff7fffffbg10/6g41/eg21/"]

/-- Packed bitset 74 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask74 : Nat := sunMask% [
  "ffffa3ffffff6ffffbbfff7bffffffff3fbbffffff2ffff3ffffff6fbffbffffffef7ff7ffffafffffefff",
  "bfefffbfffff7f6g10/7ffffffff7g29/bfbg39/2fbfffffb7g26/7g25/effffffff7g23/7ffefffffffff",
  "7g28/7g12/bg14/bfbffffffeg11/affffbffffffeffff7g17/7g272/efeg27/efefffefefffefffffffef",
  "ffffffffeg119/efffffffff7g25/efffff7g21/ef6g23/6g17/efeg27/3fffffefeg13/7feg23/efefffe",
  "f6g129/eff7ffffff7g25/efffffeg25/eg21/6g18/7eg65/7fffffeg22/7g12/eg22/7ffff7ffffff7efe",
  "f6g11/6g11/6g19/effff7ffefefeg25/bffffbg15/bffbg32/bffffffffbg26/7f7ffffff7fffffffff7g",
  "19/7ffff7ffffff7g85/7fffffef7fffeg23/6ff7g10/7ffffff7ffeg53/efff6g11/eg11/ef6g11/eg11/",
  "6g18/7a3g16/bbfff7fffff7bbffff2ffffff7g11/bg10/77g16/27fff7g16/e7g17/7g11/7g10/2g29/ag",
  "11/eg21/"]

/-- Packed bitset 75 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask75 : Nat := sunMask% [
  "ffffa3ffffff6ffffbbfff7bffffff7fff3bbfffffafffefffffff6ffffbffffffeffff7ffffafffffefbg",
  "15/7g11/bfffffff7ffffbg24/bfbfbg23/eg11/efafbf2fffbg27/7g19/7fffffefffff6ff7g23/7ffeff",
  "fffffff7g13/eg21/7fffffbfff7g10/bfbbfffffefffe7ffffffaffffbffffffefff67g17/7eg451/e7ff",
  "ffffff7ffffffff7fffff7ffffffff7f67ffff7g21/ef6g17/efffef6g17/efeg25/7f7f7fbfefef3f2f6f",
  "ffffff7g25/efefffaf6g129/eff7ffffff7g25/efffffeg25/eg21/6g18/7eg22/77g15/ef6g23/7fffff",
  "eg22/7g35/7ffff7ffffff7ffff6g11/6g11/6g24/7ffffeg120/7f7ffffff7fffffffff7fffffff7g11/7",
  "fff77ffffff7g65/6g19/7f7f7fef7fefefffffffff6g11/ef6fffffefefffff7fffefffef6g20/bg17/bg",
  "14/7fff6g11/effffbffffffff7g23/3g19/a3g11/bffff3bfff7fffff73bffff2ffffff7g11/bg10/77g1",
  "6/27fff7g16/e7g17/7g11/7g10/2g29/ag11/eg21/"]

/-- Packed bitset 76 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask76 : Nat := sunMask% [
  "ffefabffffffefff2bffff7fffffff7f3fbbffefffafefebffffff3fbffbffffffef6fffffefafffefefaf",
  "afefffafffaf6f6g49/bfbg39/3fbfffffbg53/effffffff7g18/effff7ffefffffffff6g28/7g10/6fbff",
  "f7bg12/3fff6fefff6fffffffbffbfbffffffeffff7g17/7g250/eg53/efffefeg11/efffffffffeg120/7",
  "g17/7fffff7ffffffff7f6fff7f7g47/6g17/efeg10/b6g13/7fffffbfffeg13/7feg23/efefffaf6fffff",
  "ffffeb6g117/eff7g32/efffefeg25/eg25/eg14/7eg11/effff77g15/efffffff6g23/7fffffeg22/7g12",
  "/eg22/7ffff7ffffff7efef6g11/6g11/6g19/effff7ffefefeg118/7f7g10/7fffff7fffffff7g11/7fff",
  "77ffffff7g69/eg15/7fffffef7fff6fe7g20/6ff7g10/7ffffff7ff6g17/efffffffffeg25/efffeg25/e",
  "ff7ffeg14/7ffeg19/a3g17/bfff7ffffffbbffff6ffffff3g11/bg10/77g16/27fff7g17/7g17/7fffff7",
  "g16/6g41/effffff7g14/"]

/-- Packed bitset 77 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask77 : Nat := sunMask% [
  "ffffa3g12/2ffff2ffffff3ffbbbbffbafaffbaeffffff2fffeaffffefaffff72fffa7ffffee2fffa23g19",
  "/bfb3g16/baffffff3fbffbffffffbfbfbg21/bfeg11/efafbfafffbfffafffefffffffff27f3g21/7ffff",
  "77fbffefffff27f7g23/7ff27fffffff7ffbffaffffffffeffaffffffff6feg13/3g13/bfffbfffffafffe",
  "fffffffafffefafffff2fffff3f3fffffefffffafef2f2g146/2ffffffff7ffbffefefffefeeg20/7ff7g1",
  "0/efffffffff6ffffffff3g36/7f77ff7f67ef7f77f7ffffff6fffeeffffffefefef6f67e6fffff66fffe6",
  "ffffffef67f6g224/efeg13/afffbfffffff7f7fbf3f6fef2f2fafffffff2fffeg13/6f6fafffefef2fffa",
  "fffffffff6fag12/3g12/2ffffaffffff7f7fff3f7fff2faffeg12/bffffa3ffff76ffffefffffe6fefff6",
  "f2fffef6ff6ffffffff67e7g21/7g10/e3ffafabffffffffaf2befffffff3f3fe7g18/6f27ffafebebffff",
  "ffffe7eg13/6ffffefff7ff7ffffffff7ff6fe7eeffffff6fffeeefffff7ffffffff7eeg12/6ff7fffff7g",
  "10/77f7g17/6fff7ffff7ffffff7ffff67f6ffffffff6ffefffffeffeff7g14/effefff7ffffeffeg117/3",
  "f7g12/bfffbfffffff3ffbffffffff3ff3b7ffffff7ffbfbbffbfb3ffff7fffbbffffff7ffffbf7ff7ffbf",
  "f3bg25/3ffffaffffff3f3bbf3febbf3f3bbfffffff2ffbfaaffbab2f2fff2f2faeffffff2fafea2f2fffa",
  "fffaaffffffff3bb3g16/baffffffff77ffff6fffff23f6ffffffff2ffafffbbeff2fffffa3b7g14/27g18",
  "/a3g16/b2fff7fffff7bbffffaffff7f7g11/afffffefffff7g11/7ffffa2fff7fffff7f3g29/7ffffffbf",
  "33fbffffffbf23g10/6fffbffbfbbfbfffaf23f7ffffffafeff3bfafffaf6ff3ffffff"]

/-- Packed bitset 78 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask78 : Nat := sunMask% [
  "ffffag13/bffffbffffffbffbbbbffbbfbfffaeffffff7g21/afffffee3fffff3g39/bag18/bfffbg35/ef",
  "ffbfag21/a7f3g29/bffeg32/7ffa7g34/efeg13/3g17/bg21/efbg11/3fbfffffefffffefef3fbg146/2g",
  "11/bffffefffffeg35/eg383/bf3fffff3fffafffffff7fffeg13/7fffafffffef3g41/3g23/3g17/bffff",
  "f7fffff7g11/7fefff7fbg18/7e7g21/7g10/ebg16/efeg31/7fb7g17/7g19/efff7g11/7ff7ff7fefffff",
  "f7ffffeffffff7ffffffff7g14/7ff7g17/7g23/7g11/7g16/eg29/effffff7g125/3f7g16/bfffffffbff",
  "bg12/bfffffff7ffbfbbffffb7ffff7fffbbg49/3ffffbffffffbfbbbf3febbfbg11/7ffbfbbffbab7ffff",
  "f3fafffffffff3fafeb7g19/bbf3g27/7ffffeffffffffeffffffffeffafffbfeffffffffa3g16/b7g18/e",
  "g22/7fffff7ffffffeffff7g47/7g44/bfbfffffffffbff7g10/efffbffbg10/e7g10/efffbfbg15/"]

/-- Packed bitset 79 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask79 : Nat := sunMask% [
  "ffffa3g12/3ffff3fffffffffbbbbffbffafffafffffff2ffffbffffffeffff7ffffafffffefbg27/bg37/",
  "bfbfbg23/eg11/efafbfafffbfffffffeg39/7ffbffefffff3g26/7ff2ffffffff7g14/eg11/6g15/3g13/",
  "bfffbg17/ag11/eg13/efffffafefef2g557/efeg25/7f7fffbfefef3f2fefffffff7g25/efefffffeg129",
  "/67f7g32/e7g16/7g13/eg21/67g17/7eg13/7ffffffff7ff7g11/efefefffffff6g20/7eg22/7g10/77g2",
  "3/7ffff7ffffff7ffff6g11/6g11/eg24/7ffffeg120/7f7g24/7g11/7ffff7ffffff7g16/7g27/7g26/3g",
  "11/bf3fff3fefff3f3fffffffff2g11/ef6fff3f2fefffffffafafffef2g18/bfbg17/bfffffffff7ffff7",
  "g20/bg15/3g16/3g19/a3g16/b3fff7fffff7bbffffaffffff7g11/bg11/7g16/a7fff7fffff7g31/7ffff",
  "ffff37g10/2g29/27g10/eff7g18/"]

/-- Packed bitset 80 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask80 : Nat := sunMask% [
  "ffffa7g12/bffffbfffffffffbbbbffbafafffafffffff6ffffbffffefaffff7ffffafffffef2fffaf3g19",
  "/bfbbg16/bbffffff3fbfffffffffbfbfbg35/efffbfafffbg17/affbg27/7fbffefffffbg26/7ffa7g34/",
  "efeg13/3g17/bg23/afffffafffff3fbfffffefffffafef2fag146/2g11/bffffffffefeg24/7g10/effff",
  "fffffeg369/7fffff3fffff2fefefffffff6g17/7fefefffefef2fffeg24/3g12/3ffffaffffff7g11/2ff",
  "ffeg12/bffffbffffff7ffffeffffffffefff6g19/e7g23/7g10/e3g16/ebffffffffbfbff7g18/6fa7g16",
  "/e7g14/7ffffffff7ff7ffffffff7ff6feffeffffff6fffffeg14/7feg33/7f7g17/6fff7g11/7ffffeff6",
  "ffffffffeffefffffefffff7g14/effefff7g125/3f7g16/bfffffff3ffbffffffffbfffbfffffff7ffbfb",
  "bffffbbffff7fffbbg11/bf7g35/3ffffbffffff3fbfbf3fefbf3g11/7ffffbbfffabbfbfff3fffaffffff",
  "f3faffb3feg18/bb3g16/bbfffffffff7g10/bff7g16/bfffffffffb3b7g14/bg19/e3g17/2fff7fffff7f",
  "bffffeffffff7g11/afffffefffff7g16/e2fff7g44/bfb3g10/ag15/bfffffbffffffff7ffffffffafeff",
  "fbg17/"]

/-- Packed bitset 81 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask81 : Nat := sunMask% [
  "ffffabg12/bffffbffffff3ffbbbbffbffafffafffffff3ffffbffffffefffffbfffafffffef3fffffbg59",
  "/bfbfbg35/efffbfafffffffbg13/e7g23/7g10/effffffff7g23/7ffe7g13/eg20/eg15/3g17/bfffffaf",
  "ffeg19/efffff7fffffffefffffefff2fag305/efeffffffeffffeeffffffffeg255/7fffffbfffff2fbfe",
  "fffffff7g17/7fffffffffef2fffeg129/e7f7g21/7g10/efffefeg11/eg33/6ff7ffeg14/7g14/7ffffff",
  "ff7ff7ffffffff7ff6feffeffffff7ffffeg15/7feg12/6ff7fffff7g35/7g11/7ffffeg11/eg36/7ffffe",
  "g120/7f7g24/7g11/7ffff7ffffff7g163/bbfbg32/efffffag14/bg14/a3g16/a7g18/abg16/b3fff7fff",
  "fffbbffffeffffff7g11/ag11/7g21/7g46/bg11/eg41/efffffag15/"]

/-- Packed bitset 82 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask82 : Nat := sunMask% [
  "ffefaaffffffefff2ag12/bfff2affefffafefeaffafffbfff6affffffefffffefef2fffefeeafafeaefff",
  "ffafeg25/aag24/bfbffbg28/eeffffefbfbfag21/e7feg21/7f7fffffeffeffffffff7ffeg20/7efe7f6f",
  "fffffeffffeeg19/bbg12/6fbfff7g13/bfff6faffbefffbfffbffbefefffffefffffeg13/bfffbfbg235/",
  "ebfffffffffbaafffffbffffffbg11/bfbffbffefffffffeg11/efffefeffffffeffffaaffffffffebg119",
  "/7ffffffffeffffffff7fffff7f7ffffffffe7g10/efffffeffefff7ffffffffeff7ffffefffffeffeeg19",
  "/efeg10/b6g11/7fffff2ffffbafffbf6ffffbffffef6g15/abffffefefffaf2fffffffffebg118/efe7g2",
  "3/7ffffffffefffefefffffefffffefefffffffefffeg25/eg14/7eeffffffefffeefff77fffff7ffffffe",
  "ffe7ffefef6effefffffff6efff77fffff7ffff7eeg12/eff7fffff7g35/7g11/7ffefefffffefffffefff",
  "eg32/7ffefeg133/7bffff33g11/bg10/77ffffbffffffbg15/737g10/bg129/efffffffffeffffffff7g1",
  "6/efffeg13/effffff7fffffff7ffe7g14/eff7g18/abg10/6fffffbffff7ffffff2bffff6ffffffbg11/b",
  "ffffefffff7g22/7g17/7g23/7g16/ebg10/eg29/effffff7ffffefffffffff"]

/-- Packed bitset 83 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask83 : Nat := sunMask% [
  "fffffeg32/eg35/efffffeffeg134/e7feg21/7fffffffeffeffffffff7g23/7efe7ffffffffeffffeeg59",
  "/eg23/efffffeg325/eg14/effffffffeg120/7g23/7g10/e7g16/effeg12/efffffffeffffffffeg236/e",
  "ff7g32/efffeg13/eg39/eg146/7g11/7g53/7g169/7g170/eg35/eg35/e7g14/eff7g41/7g65/7g17/7g2",
  "3/7g28/eg36/7ffffefffffffff"]

/-- Packed bitset 84 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask84 : Nat := sunMask% [
  "ffefabffffffefff2bg16/bbffffffbffffbffffffbffffbffffffefffffffef2fffefefefefefffffffaf",
  "eg51/bfbffbg36/bfbg23/e7g34/effffffff7g23/7ffe7f7ffffffeg39/6g23/6fefffeg19/eg273/eg53",
  "/efffefeg11/efffffffffeg120/7g17/7fffff7g10/eg36/7g34/efeg10/b6g17/bfffffafffbf6ffffff",
  "fffeg17/abffffefefffaf2fffffffffebg118/eff7g32/efffefeg25/eg25/eg14/7efffffffefffeffff",
  "77fffff7fffffffffe7ffefef6g23/7fffffeg22/7g35/7g11/7ffefeg11/eg36/7ffefeg133/7fffff7g2",
  "3/77g27/7f7g140/efffffffffeffffffff7g16/efffeg28/7ffe7g36/abg21/7ffffffbbffff6ffffffbg",
  "11/bg10/7g22/7g17/7g23/7g16/eg41/effffff7g14/"]

/-- Packed bitset 85 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask85 : Nat := sunMask% [
  "ffeffbg24/bffffbffefffag11/bffffbffffffefffffefefffffefffffbffbg60/bg67/e7g23/7g10/eff",
  "ffffff7g23/7efe7ffffffffeg26/bg14/bg17/bfffffag11/bffbffffffffeg23/bg307/eg23/eg120/7g",
  "23/7g10/e7g32/efffffffefffffeg107/bg131/eff7g32/efffeg13/eg39/eg14/7g35/7ffeg47/eff7ff",
  "fff7g35/7g11/7g53/7g169/7g170/eg35/efffeg31/e7g14/eff7g19/bg21/7fffffffbg23/bg33/7g17/",
  "7g23/7g58/effffff7g14/"]

/-- Packed bitset 86 in the quad geo1r10pos x certificate. -/
noncomputable def certificateQuadGeo1R10PosXMask86 : Nat := sunMask% [
  "g74/efffffeg137/e7g34/effffffff7g23/7efe7f7ffffffeg65/eg23/eg331/eg23/eg120/7ffffffffe",
  "g14/7g10/eg17/eg15/eg253/eff7g32/efffeg23/eg29/eg146/7g11/7ffeg50/7ffeg166/7g170/effff",
  "fffffeg25/efffeg28/7ffe7g17/7g41/7g65/7g17/7g23/7g65/7g14/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R10PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R10PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R10PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R10PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R10PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R10PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R10PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R10PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R10PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R10PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R10PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R10PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R10PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R10PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R10PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R10PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R10PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R10PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R10PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R10PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R10PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R10PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R10PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo1R10PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo1R10PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo1R10PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo1R10PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo1R10PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo1R10PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo1R10PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo1R10PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo1R10PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo1R10PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo1R10PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo1R10PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo1R10PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo1R10PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo1R10PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo1R10PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo1R10PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo1R10PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo1R10PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo1R10PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo1R10PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo1R10PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo1R10PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo1R10PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo1R10PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo1R10PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo1R10PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo1R10PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo1R10PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo1R10PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo1R10PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo1R10PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo1R10PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo1R10PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo1R10PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo1R10PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo1R10PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo1R10PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo1R10PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo1R10PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo1R10PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo1R10PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo1R10PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo1R10PosXMask66
private noncomputable def m65 : Nat := certificateQuadGeo1R10PosXMask67
private noncomputable def m66 : Nat := certificateQuadGeo1R10PosXMask68
private noncomputable def m67 : Nat := certificateQuadGeo1R10PosXMask69
private noncomputable def m68 : Nat := certificateQuadGeo1R10PosXMask70
private noncomputable def m69 : Nat := certificateQuadGeo1R10PosXMask71
private noncomputable def m70 : Nat := certificateQuadGeo1R10PosXMask72
private noncomputable def m71 : Nat := certificateQuadGeo1R10PosXMask73
private noncomputable def m72 : Nat := certificateQuadGeo1R10PosXMask74
private noncomputable def m73 : Nat := certificateQuadGeo1R10PosXMask75
private noncomputable def m74 : Nat := certificateQuadGeo1R10PosXMask76
private noncomputable def m75 : Nat := certificateQuadGeo1R10PosXMask77
private noncomputable def m76 : Nat := certificateQuadGeo1R10PosXMask78
private noncomputable def m77 : Nat := certificateQuadGeo1R10PosXMask79
private noncomputable def m78 : Nat := certificateQuadGeo1R10PosXMask80
private noncomputable def m79 : Nat := certificateQuadGeo1R10PosXMask81
private noncomputable def m80 : Nat := certificateQuadGeo1R10PosXMask82
private noncomputable def m81 : Nat := certificateQuadGeo1R10PosXMask83
private noncomputable def m82 : Nat := certificateQuadGeo1R10PosXMask84
private noncomputable def m83 : Nat := certificateQuadGeo1R10PosXMask85
private noncomputable def m84 : Nat := certificateQuadGeo1R10PosXMask86

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [49192, 13565, 13609, 25399, 18678, 118845, 5599, 31459, 76450, 126, 46216, 17412, 33726,
    110163, 153175, 187366, 21537, 213, 31254, 17306, 65897, 50894, 55723, 31267, 29770, 5739,
    84976, 61025, 159352, 90626, 59555, 19501, 31728, 134245, 136070, 31677, 5773, 55778, 17447,
    34752, 80528, 14308, 15527, 86587, 25879, 49696, 79173, 185978, 97422, 101499, 90522, 87279,
    76893, 127927, 120817, 25666, 19972, 6182, 14149, 46324, 17609, 150231, 49719, 6924, 49318,
    59642, 39340, 127765, 150205, 34318, 62628, 39020, 30808, 62693, 46670, 111528, 96733, 101448,
    62417, 81832, 171062, 175539, 47181, 52515, 46652, 72323, 126894, 6943, 111488, 168448, 23976,
    55965, 25961, 19923, 1067, 164675, 1309, 189701, 79322, 104774, 19092, 2511, 20109, 56575,
    46801, 128259, 128436, 40477, 92419, 147878, 103388, 87414, 102100, 8325, 61426, 52623,
    128383, 164744, 136136, 102151, 97681, 87294, 47185, 19997, 95496, 92644, 40048, 178180,
    131176, 70843, 79229, 145972, 54393, 47777, 62113, 90503, 158733, 15240, 112189, 141848,
    115747, 91352, 22972, 109219, 87536, 36450, 68583, 80587, 97846, 159571, 47136, 22179, 171525,
    22764, 47246, 119716, 7019, 101686, 1711, 135772, 24536, 56213, 56392, 149868, 103836, 118854,
    166514, 34845, 62159, 175754, 105343, 17848, 7800, 15095, 63051, 153918, 113873, 40293, 40329,
    20263, 125325, 41071, 153802, 81728, 82371, 109020, 148695, 71612, 60723, 41130, 73743, 20027,
    69226, 66425, 79400, 41237, 119925, 173552, 122968, 119945, 8657, 2170, 99119, 131802, 157535,
    127937, 40770, 121379, 119231, 18253, 49915, 25356, 82456, 14878, 155665, 121395, 155846,
    98385, 69349, 174882, 166660, 50524, 24743, 183499, 2948, 191980, 15501, 153389, 97041, 14966,
    149528, 148366, 155488, 68741, 66103, 91328, 7069, 63187, 29972, 98678, 32959, 105391, 15674,
    145631, 30029, 35336, 144850, 59973, 7970, 128141, 15791, 9103, 91759, 26691, 22978, 159512,
    150613, 41136, 51370, 66399, 128472, 144801, 73344, 36511, 162612, 23074, 53519, 66444, 64032,
    55570, 54797, 141180, 92728, 111277, 64113, 124788, 105930, 150861, 137216, 101626, 154409,
    131529, 51925, 66522, 73895, 73102, 136203, 85203, 51536, 71059, 143669, 96795, 136154, 30917,
    26460, 122673, 98178, 113983, 47081, 77374, 59804, 20822, 9206, 17880, 54256, 98763, 135590,
    157550, 186451, 35662, 69394, 198845, 94891, 198779, 214992, 106088, 137661, 164913, 196761,
    203898, 215468, 198053, 190932, 118809, 110380, 199098, 183536, 198547, 19193, 42721, 197319,
    151199, 18395, 187620, 189962, 93396, 146389, 187667, 142308, 21867, 88209, 196488, 211771,
    99456, 194460, 202334, 103566, 70057, 202811, 204569, 168824, 48251, 116472, 164941, 214467,
    93477, 106596, 27960, 175842, 184780, 43231, 203952, 189041, 123285, 64962, 205606, 202069,
    206125, 106699, 172342, 142406, 156237, 186794, 163522, 95008, 190799, 139457, 165543, 191488,
    174221, 209259, 146581, 43385, 151444, 142461, 202833, 90286, 170765, 43468, 3983, 88530,
    128231, 158287, 118307, 160063, 191542, 203199, 191039, 192639, 116740, 55325, 144770, 96144,
    28325, 33461, 136450, 179894, 144591, 179651, 158995, 129702, 83430, 194603, 128854, 116885,
    138445, 187794, 126635, 187246, 175041, 142696, 132921, 127199, 198612, 184122, 146792,
    178893, 187196, 148388, 54323, 94022, 202596, 210005, 185349, 133008, 168661, 37067, 4711,
    130073, 142737, 44157, 91289, 215984, 179907, 80928, 156536, 207897, 91427, 37142, 115066]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [74891, 58367, 112959, 62750, 144332, 218355, 196112, 207524, 189551, 37381, 107376, 156608,
    109798, 75115, 160571, 139595, 37550, 170883, 167407, 122125, 177101, 161647, 177808, 135924,
    190866, 172777, 172798, 180070, 120498, 37862, 182477, 84141, 170016, 164139, 134663, 174269,
    189242, 160694, 105063, 123776, 5200, 133456, 189273, 206844, 100401, 115437, 164224, 90442,
    156809, 172940, 173020, 44880, 216031, 188631, 159260, 145354, 95205, 113216, 23250, 38049,
    100765, 12413, 16759, 80488, 59010, 197110, 216104, 123965, 180822, 50214, 218261, 189405,
    183042, 211895, 216118, 207569, 45401, 45409, 147570, 143466, 186356, 29355, 164485, 65525,
    139854, 192958, 191698, 134026, 185898, 216188, 16900, 181331, 45725, 104596, 197671, 141493,
    67199, 152980, 193137, 175496, 84855, 148335, 221554, 192085, 45892, 221777]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [24148, 13530, 38715, 17147, 134130, 19380, 21528, 31497, 5540, 81761, 30717, 46004, 103307,
    33807, 100, 101328, 13797, 38772, 25199, 23724, 31056, 18728, 153583, 46156, 124671, 13761,
    13744, 19604, 38841, 49463, 46080, 327, 55915, 121749, 59571, 148470, 162894, 19656, 25226,
    80163, 183312, 86117, 71989, 140085, 101270, 39712, 199048, 141525, 86538, 25552, 34520,
    60549, 50907, 141061, 61070, 145332, 55853, 72315, 46587, 6526, 86151, 92079, 154488, 39371,
    665, 21584, 25280, 97743, 50835, 54804, 34579, 23556, 49403, 150300, 153228, 53148, 7722,
    50581, 40613, 25492, 150189, 14119, 39748, 50375, 34594, 54059, 54665, 103289, 78129, 195614,
    40141, 7707, 72432, 102125, 24441, 102183, 14770, 73144, 47047, 94812, 40765, 36231, 46442,
    34333, 38921, 18929, 20117, 143687, 8251, 32860, 26322, 31370, 144100, 32033, 164842, 35835,
    14755, 101799, 15189, 166679, 111954, 56693, 7932, 77340, 78211, 110839, 103998, 30202, 51410,
    36121, 87583, 63636, 183828, 47888, 71775, 104829, 78987, 31123, 27245, 32199, 171176, 8814,
    26911, 153332, 70908, 154627, 49980, 80376, 87781, 222325, 93563, 128764, 60319, 4725, 220446,
    50166, 221185, 138716, 165293, 18475, 37892, 44694, 129203, 107926, 50771, 208980, 114538,
    100957, 214249, 32432, 171516, 182918]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [52479, 38757, 17100, 25454, 78259, 134169, 21561, 122216, 71918, 14398, 61309, 22328, 2420,
    134783, 130741, 70919, 53099, 22119, 135060, 101250, 103634, 61888, 150441, 25325, 32604,
    62900, 67674, 72500, 80183, 19863, 52915, 130983, 97532, 150267, 215543, 131652, 8107, 146045,
    106790, 83190, 99790, 188134, 205833, 135944, 200215, 143197, 38171, 79816, 65831]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [43, 19373, 52479, 25454, 38825, 78259, 17100, 38757, 21561, 137020, 76814, 130741, 153191,
    61119, 53099, 26081, 135060, 101250, 19859, 104625, 8107, 17727, 70919, 1192, 72500, 55811,
    80699, 150267, 125847, 30167, 25325, 72998, 54973, 192431, 191203, 135944, 143197]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [52479, 38757, 38825, 25454, 78259, 134169, 21561, 25279, 134783, 62928, 137020, 72258, 130741,
    150018, 61119, 53099, 67674, 101250, 60453, 18839, 178462, 2420, 20563, 25325, 131652, 87669,
    17727, 70919, 72500, 80183, 80699, 130983, 97532, 150441, 97963, 26553, 125847, 110853, 2878,
    64271, 146045, 101956, 47134, 66576, 14918, 188134, 116993, 205833, 135944, 84871, 105150]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [54010, 19373, 53199, 17100, 25154, 38817, 136422, 76480, 343, 61001, 32604, 14398, 61119, 6737,
    135060, 103634, 61888, 76814, 82395, 1192, 150267, 98547, 125847, 131652, 54973, 101956,
    139426, 207847, 153022, 29553, 65831]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 38715, 144114, 18689, 25154, 46004, 52, 30717, 17100, 13546, 81775, 62767, 38825, 17347,
    61119, 46156, 62530, 141531, 59614, 21601, 17727, 33752, 46287, 343, 180220, 18728, 153739,
    153583, 50835, 87162, 17378, 54575, 6413, 162894, 72188, 62794, 34176, 29864, 76866, 72338,
    145332, 1192, 53200, 55853, 148470, 39712, 183056, 72315, 81497, 14119, 130943, 6048, 78913,
    137020, 34391, 54059, 191056, 67067, 18830, 19742, 71563, 26081, 5928, 86610, 126988, 85874,
    30167, 137459, 92706, 94860, 105937, 67672, 40020, 8251, 199086, 7622, 7663, 53114, 167944,
    87396, 102076, 25280, 125845, 150352, 20162, 20573, 35230, 178196, 7932, 20667, 111799,
    131705, 178149, 110853, 47069, 51759, 165391, 92879, 67305, 137395, 141957, 91721, 137577,
    96589, 155729, 23928, 1314, 39880, 59694, 135252, 181345, 92546, 40086, 137253, 125822, 46839,
    32033, 59745, 178475, 73161, 121547, 68859, 111816, 135722, 67268, 57090, 57104, 119885,
    192105, 62030, 79384, 15820, 20366, 68078, 142020, 190700, 66503, 30365, 2216, 49980, 186172,
    87781, 216419, 48139, 212408, 64382, 200962, 197198, 195873, 203909, 209739, 137762, 60930,
    158789, 169254, 27846, 10125, 137956, 208347, 30482, 211053, 3741, 70035, 197876, 187742,
    10631, 190039, 166965, 4437, 211291, 4546, 210712, 99953, 160378, 176626, 83798, 146984,
    146994, 11846, 89140, 44613, 216997, 133638, 48920, 37973, 138852, 38014, 176582, 143197,
    38184, 152464, 216949, 154577, 195645, 196303, 84613, 84628, 207368, 216156]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [24148, 134130, 19373, 31497, 103370, 103307, 136422, 5540, 101328, 21561, 61001, 56105, 33807,
    19604, 76427, 13744, 13825, 166029, 71989, 134229, 54804, 72500, 183312, 72250, 97743, 38757,
    38780, 141061, 70919, 39748, 23556, 55915, 78129, 40569, 153191, 86538, 25214, 101250, 144730,
    92075, 154488, 31370, 24568, 8006, 56790, 19656, 778, 80699, 1412, 14663, 131378, 72432,
    137292, 32050, 25325, 193187, 20625, 68892, 40722, 3065, 49878, 87583, 154631, 20990, 10592,
    213897, 216708, 112929, 164047, 165289, 89436, 107926, 95173, 45008, 182918]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [19373, 5529, 23533, 103370, 5792, 17436, 21561, 13824, 30776, 153191, 38757, 194037, 5687, 138,
    72500, 6230, 166029, 22750, 183766, 134229, 50314, 119520, 94623, 38780, 355, 81178, 72250,
    778, 40569, 32050, 8474, 110805, 40767, 25598, 25214, 38919, 150158, 104625, 31847, 68789,
    165348, 56227, 159598, 47440, 63475, 67999, 80047, 31104, 131494, 113847, 105213, 96548, 6479,
    135046, 144730, 80699, 1632, 97889, 59653, 158501, 14663, 191299, 59893, 96981, 153873, 26639,
    73203, 20715, 68035, 32796, 94811, 95582, 81697, 36245, 154631, 175971, 95374, 131907, 216716,
    218710, 104233, 112929, 121065, 11688, 176449, 190671, 95173, 84234, 45022, 65824, 182918,
    173508]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [5529, 21528, 52479, 31497, 103370, 5540, 17436, 19604, 100, 21561, 134783, 141061, 30776,
    13825, 39748, 54804, 127913, 130, 130747, 23556, 6175, 22750, 38757, 183766, 70919, 67002,
    72500, 119520, 72250, 746, 766, 21584, 33417, 13741, 101250, 19656, 637, 8474, 94621, 81178,
    50314, 67785, 150158, 154488, 24568, 7838, 200943, 110805, 8006, 56790, 63475, 212980, 87583,
    61309, 13938, 134344, 31847, 22800, 1342, 97889, 59653, 72432, 137292, 32050, 25325, 102197,
    73203, 20715, 176077, 95582, 36245, 154631, 57292, 175971, 193455, 163251, 186207, 204456,
    184081, 10592, 216716, 112929, 11688, 136349, 102975, 89436, 107926, 75782, 170545, 182918]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [19373, 31497, 22556, 55412, 61001, 136422, 5792, 13825, 76480, 19604, 153191, 32604, 71989,
    110467, 53199, 50314, 6451, 14360, 138, 134229, 144171, 130132, 94623, 38772, 39748, 56011,
    183312, 96755, 637, 6546, 86538, 31723, 150158, 30756, 127888, 6479, 72250, 778, 17436, 13938,
    18865, 150048, 34594, 6867, 80163, 72432, 97744, 24568, 41037, 8457, 8006, 87583, 40767,
    20990, 34579, 2360, 86754, 31370, 131378, 180199, 26639, 167957, 20625, 78211, 8474, 109267,
    67999, 49878, 41818, 71854, 41262, 71022, 36245, 32240, 219831, 213423, 9797, 186207, 3445,
    3469, 112931, 121065, 91500, 167423, 176449, 102975, 107926, 95173, 84234, 45022, 183707,
    182918, 108793]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [24148, 134130, 52479, 21528, 5529, 5540, 81761, 33684, 31497, 103307, 38757, 13546, 101328,
    103370, 25454, 33799, 46156, 100, 153583, 55741, 21561, 13761, 38825, 150018, 38841, 18728,
    130741, 134783, 130764, 19604, 13744, 130513, 31056, 59571, 61119, 60453, 21601, 55915, 19656,
    136957, 13825, 61154, 53099, 25226, 60549, 39712, 17727, 70919, 199048, 141061, 33914, 25507,
    1192, 76571, 39286, 101250, 78913, 50907, 50835, 39748, 54804, 67785, 67596, 18839, 766,
    33417, 25280, 125847, 327, 23556, 72500, 72315, 21584, 54106, 40141, 67002, 67674, 137020,
    54059, 72355, 154488, 80699, 150300, 130983, 78129, 40613, 24568, 180220, 86117, 87162, 23584,
    14501, 53114, 32860, 141745, 53148, 50581, 20573, 32050, 14770, 102197, 24477, 57062, 70969,
    110853, 56790, 3065, 49878, 103998, 87669, 101882, 14918, 150189, 61309, 24330, 18929, 31362,
    72432, 121830, 102117, 22471, 7452, 24441, 35230, 25325, 121648, 72670, 130571, 70785, 73203,
    36371, 92716, 125994, 66301, 7963, 90144, 68905, 60001, 56778, 80024, 135722, 9199, 171696,
    212980, 15820, 41818, 27484, 64066, 87583, 2766, 9257, 63655, 104829, 31123, 2878, 119204,
    27245, 114225, 98334, 111855, 173901, 153332, 154631, 66576, 2263, 98508, 96589, 155729,
    175971, 87781, 8220, 22387, 216716, 163687, 43735, 116993, 83558, 211304, 104965, 88979,
    28753, 144344, 89140, 58602, 107566, 216997, 165289, 89436, 107926, 152438, 195645, 184320,
    141020, 218000, 100957, 129805, 157324, 220753, 32432, 108686, 170545, 84871, 182918]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [33663, 13530, 19380, 38715, 30717, 13797, 46004, 55380, 71989, 46587, 56105, 153228, 145332,
    25279, 124671, 61070, 140085, 589, 162894, 22329, 25552, 14119, 34333, 38921, 54665, 97532,
    143687, 8251, 180199, 102183, 101799, 128421, 7932, 183828, 70908, 36231, 91953, 109891]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [52, 18689, 30717, 38715, 62767, 76427, 55745, 33752, 141531, 17347, 50314, 148470, 589, 25279,
    746, 13842, 19484, 81178, 22329, 51208, 20715, 134465, 14119, 5928, 54665, 31847, 22800,
    72338, 8251, 153873, 27028, 111790, 36063, 135183, 20366, 183828, 67305, 8832, 139426, 91953,
    4437, 11324, 173793, 208265, 16933]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [33663, 13530, 19380, 38715, 18689, 52, 54252, 49260, 55380, 55745, 154536, 589, 51087, 25279,
    56105, 81178, 31724, 159479, 150095, 34333, 38921, 55471, 22329, 8258, 161818, 180199, 153873,
    128421, 7932, 15259, 82440, 134465, 137395, 87043, 91953, 109891, 208265, 16948]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 19380, 38715, 30717, 18689, 46004, 19373, 71989, 148470, 56105, 141531, 46587, 19484,
    145332, 140085, 589, 94812, 14119, 5928, 54665, 55853, 162894, 8251, 1412, 7932, 47069,
    183828, 67305, 72998, 137395, 36231, 146994, 143197]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [43, 38715, 144114, 19373, 17147, 25154, 31497, 46004, 30717, 22556, 17100, 33807, 81775, 38817,
    76480, 61001, 61119, 46287, 46156, 136422, 153583, 21601, 86538, 31518, 153191, 53199, 46080,
    134229, 100, 18728, 38772, 32604, 6451, 25492, 72188, 50835, 110467, 6413, 6546, 6867, 80163,
    53200, 153228, 14119, 62794, 54575, 6778, 72250, 14526, 140085, 55853, 162894, 39712, 144730,
    150300, 39371, 137074, 141708, 62900, 34594, 778, 150267, 71989, 46453, 1192, 34579, 34391,
    135060, 637, 191056, 39596, 18850, 50375, 145332, 119497, 124734, 98547, 40499, 76814, 85874,
    72432, 97744, 198137, 56299, 105937, 13938, 96548, 183312, 54624, 15032, 8996, 167928, 40141,
    125845, 14774, 92706, 66293, 63898, 131705, 78211, 47047, 63460, 8006, 109267, 143759, 51759,
    165391, 125859, 40765, 67305, 131483, 109321, 8107, 150834, 104829, 54973, 154627, 20990,
    93039, 26081, 38921, 34472, 155469, 59652, 135254, 8251, 167944, 87396, 31370, 164842, 102125,
    167957, 124682, 7845, 121547, 68859, 20625, 20667, 53378, 8377, 131695, 41741, 67999, 57314,
    67268, 57104, 119885, 92879, 62030, 25338, 20774, 23045, 41818, 66249, 41262, 87583, 77425,
    2832, 71022, 66503, 141915, 192431, 20035, 118209, 49980, 32240, 2286, 8930, 186172, 200962,
    197198, 60199, 215021, 203909, 213423, 177391, 42425, 194337, 69677, 132054, 186207, 3445,
    60930, 106191, 158789, 3469, 210573, 174983, 27866, 3637, 30482, 78505, 10545, 93561, 213897,
    210281, 48426, 176717, 4437, 99745, 60319, 50166, 95092, 11612, 95126, 146994, 177788, 167423,
    164047, 138716, 177838, 165289, 102961, 107926, 95173, 138852, 45022, 130240, 143197, 212122,
    178280, 160942, 108321, 59324, 100887, 190473, 182918, 129528]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [24148, 54010, 134130, 19380, 5540, 121749, 25199, 23724, 343, 13761, 38987, 46587, 19604,
    86117, 23556, 25658, 72355, 82395, 39748, 80214, 14398, 125774, 1412, 31880, 131652, 207847,
    151523, 65831]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [78099, 13546, 138, 19604, 343, 59615, 130913, 327, 17378, 78913, 62767, 153739, 76866, 67596,
    14360, 17436, 38987, 6479, 40593, 101328, 86117, 18865, 29866, 31723, 56011, 127888, 30791,
    125774, 41037, 23666, 8457, 114216, 98532, 23746, 17347, 144171, 6048, 150048, 68692, 23928,
    130962, 2360, 181345, 1412, 101721, 46839, 86754, 108996, 40613, 20573, 31880, 73161, 137459,
    131652, 35920, 111816, 94860, 23826, 57090, 24684, 126153, 87781, 137678, 57593, 64479,
    142166, 137760, 151523, 200524, 88598, 197398, 112931, 195308, 176449, 205061, 133638, 84234,
    38014, 195645, 121952, 183707, 65831]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [24148, 134130, 103370, 103307, 5540, 25454, 13546, 55915, 25199, 76427, 23724, 19604, 13761,
    86117, 327, 61315, 23556, 46587, 78913, 53148, 40569, 62767, 343, 53099, 17549, 25658, 92075,
    154480, 121830, 101328, 17347, 130943, 39748, 29864, 67596, 67002, 1412, 20162, 97743, 108996,
    40613, 137292, 51315, 193187, 7963, 110839, 114187, 47888, 94812, 87781, 10631, 204014, 37892,
    38014, 32432]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [54010, 153141, 134838, 343, 59615, 23724, 130724, 134217, 138, 225, 62767, 14303, 101328,
    86117, 17549, 108901, 127888, 95440, 59542, 144171, 31723, 38987, 56011, 95577, 98532, 18865,
    983, 31780, 39750, 76866, 67596, 23928, 22640, 148444, 14528, 80214, 125774, 1412, 86754,
    96338, 31880, 46994, 131652, 35920, 72899, 8457, 66306, 114216, 72963, 48110, 99337, 207847,
    181478, 213082, 112931, 65831, 171845]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 17112, 46004, 52, 50274, 5599, 97283, 134217, 25172, 92138, 18754, 54188, 46259, 139286,
    183774, 17436, 18730, 134253, 29785, 13824, 138, 72188, 31677, 141531, 31728, 25598, 46542,
    17378, 34566, 29866, 105213, 23584, 67674, 147821, 39020, 70820, 67770, 108887, 56011, 39704,
    14107, 168987, 6588, 17497, 38919, 35031, 130822, 30830, 154610, 135068, 139298, 30845, 39203,
    137051, 65998, 95227, 46288, 34579, 137020, 22461, 150158, 49332, 165796, 130132, 191279,
    71819, 96755, 51087, 197014, 87162, 71516, 72130, 78118, 56029, 148457, 31640, 25237, 136443,
    177210, 25961, 161581, 101396, 19696, 6734, 19876, 51018, 134318, 94693, 39370, 766, 31847,
    25844, 97544, 23575, 79225, 60900, 191946, 18973, 130261, 92567, 137253, 125845, 201386,
    54764, 86015, 193275, 17849, 113952, 167863, 108984, 155488, 165348, 92644, 119614, 68865,
    7611, 147878, 40108, 7622, 167944, 103836, 98613, 87396, 26553, 62113, 98002, 125475, 30167,
    27361, 72407, 35816, 153873, 17817, 72797, 191747, 178475, 30005, 73161, 68859, 40316, 181371,
    63475, 32101, 51370, 82535, 125078, 30034, 80047, 40767, 142020, 188302, 120979, 158305,
    51473, 23114, 41584, 137577, 61588, 55087, 60880, 145286, 97700, 173541, 92377, 97971, 56421,
    129569, 7711, 72486, 26430, 63187, 14791, 63061, 52855, 40713, 159598, 67950, 109020, 178149,
    122701, 15791, 109218, 82238, 110859, 82268, 9542, 137474, 143724, 165387, 47466, 81538,
    56865, 8620, 32796, 73423, 71756, 35570, 2802, 207770, 153840, 175608, 94811, 128482, 17919,
    30316, 63691, 119231, 51243, 8191, 112112, 183499, 145079, 98475, 96579, 137434, 168345, 3000,
    118140, 78471, 29947, 158501, 166551, 135267, 59917, 26639, 41654, 137589, 140284, 150395,
    36402, 94860, 9069, 47069, 60743, 92879, 187430, 36063, 68971, 57125, 137519, 8025, 67305,
    196826, 26848, 98789, 121383, 15374, 112109, 2919, 105598, 7522, 131180, 109168, 144491,
    86624, 9031, 112220, 174869, 105899, 9242, 64113, 116135, 177380, 145497, 9865, 183536,
    112409, 199124, 223124, 9915, 128013, 177420, 193317, 128244, 221386, 174965, 55152, 53697,
    208328, 99305, 211963, 10039, 197292, 120250, 210573, 211881, 158261, 151219, 88192, 196469,
    146389, 126391, 122715, 91845, 128639, 211053, 210986, 192216, 95594, 180443, 10310, 203975,
    196029, 145720, 85685, 184522, 62234, 16251, 212945, 93563, 109572, 43361, 116608, 151479,
    215812, 78519, 188344, 151508, 43484, 119385, 200524, 148512, 178751, 221775, 91925, 85281,
    62587, 188376, 192230, 200848, 125522, 4194, 10795, 16349, 202548, 213043, 211743, 178844,
    132824, 138454, 107084, 211291, 4571, 88782, 145251, 116944, 135487, 146792, 28498, 128865,
    142733, 99953, 60318, 179973, 58315, 94062, 151875, 100078, 88969, 187333, 91289, 100110,
    185468, 74806, 94118, 176326, 91126, 121065, 218606, 44289, 62300, 107402, 210063, 157893,
    119405, 44354, 206615, 160569, 168152, 79019, 62611, 218758, 5025, 190866, 176777, 190885,
    94375, 75395, 12003, 16538, 178971, 185620, 37881, 206825, 107715, 107740, 117345, 100352,
    184266, 170087, 179034, 5321, 218473, 94553, 136534, 118615, 187967, 171418, 138900, 144309,
    55362, 154855, 211895, 12613, 108062, 38318, 115186, 179115, 185706, 201274, 66814, 214395,
    84478, 206895, 154523, 198440, 113527, 154248, 221696, 199442, 200491, 66878, 193980, 135654,
    38403, 12809, 183705, 31013, 29363, 215278, 81430, 200351, 139065, 118687, 194003, 213799,
    185866, 216559, 89837, 139887]
private theorem eq22c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [117798, 189529, 124456, 202829, 104546, 211631, 173508, 29669, 124507, 188105, 170964]
private theorem eq22c450 : m22c0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [18689, 30717, 25399, 25154, 38715, 17100, 13609, 13546, 49169, 62530, 38757, 38825, 343, 17347,
    155351, 118837, 33820, 134738, 355, 153731, 33752, 72013, 17727, 50314, 50835, 6048, 76866,
    23928, 188877, 30808, 6230, 39712, 24237, 62628, 59678, 19644, 120821, 90115, 34176, 150091,
    14157, 55448, 135078, 14189, 97398, 120871, 131048, 5928, 134956, 34030, 34196, 50972, 30776,
    53200, 55853, 72338, 140072, 130833, 32811, 113847, 62417, 134344, 62942, 15504, 80528, 72315,
    24281, 52551, 72323, 126894, 191056, 18830, 185978, 139275, 778, 76713, 2170, 687, 70863,
    14977, 56535, 154682, 144100, 35764, 2511, 7932, 124788, 110491, 154631, 158090, 2290, 254,
    25214, 34752, 96774, 1375, 56227, 118852, 46839, 166441, 20573, 15131, 94799, 112197, 47440,
    20715, 47081, 57104, 62030, 64032, 119945, 92730, 81697, 80324, 150829, 92252, 153361, 36245,
    188173, 141763, 91721, 171533, 14119, 34391, 6021, 92501, 47185, 7238, 105431, 19059, 97963,
    32860, 102076, 96981, 67028, 9498, 134761, 32083, 81962, 129943, 63051, 121547, 15674, 59771,
    41669, 162796, 7919, 53378, 8474, 119676, 35430, 67999, 154694, 112048, 68035, 41237, 85789,
    8665, 98763, 131494, 190700, 164789, 169092, 87781, 126286, 207967, 198227, 137956, 209769,
    210607, 222690, 214477, 175011, 43282, 148101, 141599, 166965, 172466, 138421, 210712, 133062,
    91437, 58469, 152029, 75220, 149041, 94388, 215782, 154468, 190671, 12075, 117362, 75493,
    216068, 170366, 68279, 152464, 160788, 133735, 180822, 210293, 75982, 140229, 207354, 206904,
    173319, 207368, 89754, 12982, 70543, 139131, 162821, 108470, 203685, 216199]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [5527, 49192, 13555, 38735, 134783, 21601, 17318, 61119, 23746, 153583, 5856, 46156, 17412,
    46216, 124, 119520, 5792, 59555, 147789, 6943, 50894, 31723, 194037, 168448, 39505, 40982,
    139355, 157550, 180220, 59614, 55778, 130943, 31080, 14360, 33417, 1632, 101686, 40086,
    103388, 128383, 32922, 119925, 15846, 9435, 51536, 17447, 71563, 54059, 148470, 34318, 105835,
    47246, 149868, 53114, 61426, 32033, 102117, 30928, 32959, 145623, 141848, 47844, 20027, 96372,
    150861, 137762, 197869, 136246, 201448, 216716, 179965, 88598, 4835, 75115, 176449, 170016,
    148261, 89307, 123965, 195645]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [5527, 13555, 38735, 144171, 160, 130735, 110619, 134195, 141138, 134168, 314, 155404, 5856,
    76648, 60445, 33696, 29748, 153583, 126, 17412, 5792, 6410, 39621, 153590, 119520, 139255,
    34054, 6122, 568, 6943, 23746, 130783, 39048, 31723, 125626, 40982, 139355, 87759, 157467,
    55800, 17973, 5809, 51174, 944, 77168, 147789, 14360, 33417, 103521, 26257, 32922, 182985,
    2655, 169065, 64103, 2840, 135093, 96372, 134541, 55701, 33897, 59843, 39106, 49369, 86604,
    144980, 79244, 56605, 26161, 149868, 102049, 8298, 80318, 98046, 98085, 131401, 102128, 30959,
    121649, 32774, 163128, 22834, 22799, 24489, 95796, 77401, 112276, 51465, 135590, 79496, 9435,
    3266, 57288, 216339, 197871, 160063, 191538, 88598, 4835, 37542, 125591, 133626, 108703]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [45984, 5527, 103370, 65881, 21601, 79102, 61119, 76648, 130735, 153583, 160, 29748, 155404,
    17518, 5856, 72500, 6410, 78150, 150068, 119520, 139255, 110619, 61006, 39075, 34054, 39777,
    60445, 34333, 96541, 36231, 87759, 57429, 180220, 59614, 17973, 130943, 945, 71563, 147789,
    154536, 33417, 92484, 101686, 103521, 79244, 103388, 53114, 40982, 32922, 112276, 135093,
    20908, 51882, 79496, 9435, 134541, 24828, 59843, 39048, 77168, 131098, 46685, 86604, 101665,
    1314, 47246, 40086, 26161, 126994, 177273, 61426, 114089, 102128, 30928, 32774, 35878, 22834,
    24489, 20027, 95582, 135590, 150861, 57292, 94940, 31173, 169254, 189026, 201448, 203952,
    163538, 216716, 36768, 88483, 130350, 109656, 156608, 89474, 195645, 117836, 13492]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [23493, 38735, 13555, 22556, 144171, 21601, 5791, 110619, 134184, 306, 61119, 33897, 126,
    141138, 46156, 38956, 50894, 81497, 55701, 23746, 944, 157550, 135093, 87759, 5792, 31917,
    62411, 5809, 31723, 54072, 14360, 101686, 54870, 26685, 32959, 64103, 2840, 96372, 157467,
    55800, 51174, 147789, 34276, 22764, 98046, 121649, 32922, 182985, 147953, 212981, 101832,
    20395, 3266, 219587, 128597, 203952, 196984, 83833, 176449, 180050, 147193, 78659, 89474,
    195645, 216839, 108703, 29611]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [25399, 32687, 22429, 5527, 5571, 49169, 314, 326, 71921, 97312, 71977, 130735, 153159, 77910,
    188, 33696, 342, 134168, 155351, 17518, 25410, 33726, 136072, 134235, 110619, 134195, 118845,
    17347, 355, 14061, 209, 60445, 157467, 21583, 29748, 55723, 130783, 141138, 150091, 55701,
    51092, 76648, 139255, 130716, 24237, 50314, 6410, 60453, 125402, 5809, 5972, 53200, 158181,
    130913, 134738, 155404, 134296, 5965, 196635, 6612, 72276, 130853, 185997, 88, 32809, 39097,
    39048, 30808, 5860, 72214, 150068, 24177, 790, 6546, 72013, 31917, 51197, 47699, 39147, 86604,
    17648, 21591, 19807, 67913, 31723, 54673, 62829, 76583, 101231, 61887, 191056, 140072, 150267,
    94623, 919, 14149, 55448, 5928, 568, 162224, 125626, 70849, 2349, 14560, 103521, 79244, 40982,
    1551, 9529, 182985, 2680, 92730, 135093, 34639, 983, 944, 77168, 134336, 5834, 15504, 6029,
    18026, 72315, 24353, 144980, 59727, 180226, 57006, 96131, 126925, 34799, 56605, 149868, 61996,
    155560, 2462, 80318, 35781, 101759, 20563, 102128, 136154, 129943, 30959, 15131, 67051, 7089,
    81283, 168535, 148039, 40700, 47844, 53388, 115926, 163128, 2655, 9229, 96285, 21666, 8054,
    169065, 135590, 69014, 2840, 110491, 126153, 41939, 51882, 134541, 8207, 27526, 71074, 25214,
    34752, 153590, 134956, 174795, 47185, 115603, 127797, 125376, 32751, 98635, 129547, 8298,
    135786, 98046, 114089, 97774, 131401, 19092, 7054, 32083, 77265, 81962, 23938, 103974, 59771,
    15208, 9516, 94799, 206269, 150601, 109238, 63431, 47440, 69162, 22834, 22799, 148711, 60040,
    24489, 22851, 2002, 9202, 163012, 126088, 71728, 125103, 51810, 51465, 78022, 80324, 41349,
    144526, 20908, 2889, 153361, 36245, 188173, 36302, 161597, 57288, 171525, 35711, 194346,
    216339, 110924, 186417, 195920, 128557, 94940, 181407, 126358, 210607, 142332, 166937, 55244,
    143885, 213533, 79605, 141599, 163592, 43626, 215555, 151659, 127586, 190565, 194597, 179693,
    132806, 194654, 4587, 91088, 91194, 37862, 12073, 117362, 89324, 125591, 37952, 133626, 70192,
    133744, 120566, 135577, 124416, 222552, 70543, 143556, 200668, 223279, 108703]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [17100, 136949, 30717, 38735, 25154, 61860, 33914, 144171, 62530, 25454, 33684, 33752, 79098,
    34196, 153731, 153771, 188877, 136902, 50972, 78109, 62417, 65922, 139275, 126894, 131048,
    33417, 130811, 154536, 34030, 158169, 25977, 149275, 15240, 154631, 50835, 55800, 62403,
    113847, 39075, 19644, 54580, 52551, 72338, 120871, 110637, 1375, 70843, 15599, 141745, 32774,
    115661, 41669, 59939, 112189, 36450, 73327, 8526, 35491, 164779, 8657, 64103, 92252, 150861,
    9435, 69628, 120217, 27787, 37542, 214340, 154468, 157379]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [158130, 30717, 5505, 25154, 126845, 144171, 78109, 101210, 61006, 79098, 22032, 17698, 167701,
    33417, 24347, 14136, 153256, 153771, 139275, 14444, 149516, 7541, 59678, 167896, 158169,
    25977, 134258, 91248, 188889, 128418, 59939, 162583, 32482, 46143, 50826, 55800, 62411, 49662,
    96937, 1075, 39075, 154536, 54580, 34030, 149275, 67809, 110637, 114045, 162601, 7592, 15060,
    15599, 98566, 131316, 98024, 115657, 153916, 105501, 188274, 150557, 110844, 164773, 150861,
    9435, 69628, 42517, 120217, 43728, 175079, 214340, 218864, 118549, 216776, 212905]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [46030, 19393, 126844, 121219, 77859, 61860, 17447, 33684, 71945, 101210, 22315, 79098, 136902,
    61006, 167701, 25454, 17698, 29898, 22032, 167896, 134258, 14444, 186097, 7541, 33752, 59678,
    39075, 194037, 33417, 70843, 2018, 2170, 162583, 96937, 1075, 13982, 1309, 154536, 25977,
    110637, 162601, 7592, 91248, 126994, 145422, 135837, 188889, 115661, 105501, 188274, 41669,
    150557, 105867, 35491, 101833, 79457, 92252, 150861, 9435, 68155, 146163, 69628, 142166,
    42517, 128101, 27787, 151347, 120377, 195765, 214340, 154468, 197616, 157379]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [23493, 136949, 30717, 38735, 126845, 61860, 52503, 55642, 33914, 144171, 46079, 22556, 23756,
    17698, 153731, 153771, 188877, 165142, 141060, 153256, 65922, 78109, 50826, 150189, 62417,
    52551, 158169, 25977, 86774, 96374, 154631, 5792, 46143, 113847, 1067, 1075, 131075, 34030,
    149275, 72338, 14444, 1375, 122653, 121623, 188889, 128418, 153916, 73327, 64103, 69628,
    120217, 196489, 214340, 154468, 147679, 212905]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25399, 5527, 17100, 19393, 49169, 38757, 130735, 153583, 13623, 33684, 157467, 25454, 314,
    110619, 31459, 155351, 17447, 160, 25418, 33752, 29748, 21583, 30776, 130783, 209, 71945,
    153731, 50314, 60445, 76648, 50835, 88, 55701, 134736, 55723, 72013, 33914, 79098, 155404,
    61006, 150091, 150068, 6410, 24237, 5928, 39075, 6230, 136902, 90115, 59678, 53200, 30808,
    5860, 19644, 125646, 6122, 46758, 130913, 22315, 77168, 34054, 6612, 72276, 32811, 154536,
    134956, 139255, 24281, 76583, 46566, 68684, 86604, 140072, 17973, 15504, 18026, 159371, 568,
    25977, 194037, 17727, 31917, 39106, 34391, 6029, 114798, 81832, 19807, 33417, 105431, 118872,
    175592, 2170, 57429, 78150, 54673, 49369, 72323, 103521, 67835, 79244, 165365, 141745, 129547,
    20563, 102128, 72639, 98113, 15131, 115661, 9531, 47440, 2655, 35491, 17880, 8657, 169065,
    144526, 51882, 154631, 59843, 72297, 25214, 134344, 5834, 1309, 687, 34190, 1314, 97868,
    70843, 7238, 26257, 73124, 56237, 61996, 211908, 8298, 126994, 177277, 50493, 35764, 55565,
    1551, 178174, 32083, 31866, 40258, 129943, 32922, 18120, 15662, 35878, 15674, 105501, 103974,
    81283, 168535, 9014, 47844, 60040, 8526, 125859, 112276, 2037, 96285, 21666, 120971, 51810,
    51465, 135590, 2832, 92252, 41939, 150861, 20908, 134541, 24828, 27526, 1196, 174795, 164816,
    110637, 59727, 115603, 2377, 49760, 180226, 125376, 57022, 98588, 150452, 118852, 98635,
    96981, 114089, 56247, 135837, 166720, 30928, 32774, 23938, 153916, 41669, 148039, 111816,
    105867, 63460, 22834, 24489, 68035, 119949, 101833, 79457, 24703, 79496, 2889, 9435, 36245,
    91721, 57288, 171525, 95859, 69628, 195920, 128107, 128557, 94940, 27787, 31173, 181407,
    191447, 126358, 186121, 210607, 200031, 142332, 213873, 214467, 43282, 151347, 143885, 141599,
    36768, 191538, 215555, 163672, 10888, 161308, 88719, 194654, 4587, 74383, 109656, 62720,
    83739, 107297, 91088, 107348, 37405, 44348, 195765, 129076, 173700, 37862, 75417, 189228,
    154468, 160712, 89324, 44780, 152288, 125591, 140939, 84317, 133744, 75982, 108068, 122512,
    221508, 135577, 143401, 12982, 65647, 222552, 139097, 70543, 23406, 143556, 200668, 193011,
    13492]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [45984, 38715, 5505, 18689, 13546, 61119, 103370, 17518, 38825, 134195, 33820, 343, 355, 188877,
    39777, 1243, 6048, 76866, 79125, 139275, 62530, 13982, 5978, 96541, 52537, 131048, 180221,
    77859, 23928, 72500, 111742, 174406, 182985, 90987, 96921, 945, 18830, 47699, 72315, 70863,
    141786, 1375, 59653, 105369, 29972, 144449, 121547, 59771, 7919, 22799, 164789, 3210, 109135,
    36231, 87781, 165236, 126286, 216716, 156608, 5283, 50235, 30655, 117836]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [5505, 46030, 5571, 32687, 71977, 61860, 17518, 103370, 111218, 153159, 121219, 97312, 33726,
    134195, 77859, 326, 101210, 80194, 53288, 342, 17347, 5972, 125402, 355, 22429, 14061, 141138,
    96937, 39147, 67418, 39529, 134235, 134258, 61887, 17648, 185997, 14560, 55449, 1075, 13982,
    153590, 72214, 790, 186097, 2349, 174406, 124682, 7089, 150557, 182985, 115926, 150601, 2680,
    39097, 945, 134296, 34752, 5965, 62829, 101231, 162224, 52537, 125626, 150267, 128437, 96131,
    140749, 111742, 102100, 188889, 30959, 188274, 7919, 9516, 35430, 71728, 92730, 162583,
    188173, 8207, 146163, 204252, 42517, 210623, 163592, 120377, 133626, 50235, 124416, 157219,
    197616, 188092]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [45984, 38715, 5505, 52479, 18689, 61119, 13546, 103370, 121219, 187350, 153159, 342, 97312,
    62769, 71877, 101210, 77859, 39823, 17347, 5978, 79125, 50936, 22735, 67418, 14061, 13982,
    76866, 90522, 14188, 95636, 62530, 180221, 130943, 55449, 153590, 78163, 790, 186097, 2349,
    14560, 96323, 182985, 150601, 945, 72500, 19656, 25279, 52537, 125626, 6814, 131048, 59653,
    1413, 140749, 135292, 174406, 122271, 47435, 51407, 164789, 162583, 36231, 87781, 216716,
    192137, 120377, 156622, 75934, 50235, 197616]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [38715, 18689, 25154, 32687, 5571, 30717, 17518, 33820, 343, 134195, 97312, 6048, 62530, 14061,
    76866, 130853, 5972, 188877, 61887, 22429, 17347, 141138, 65922, 139275, 131048, 50972, 254,
    80194, 55448, 790, 150267, 2349, 14560, 98063, 31723, 153590, 62829, 55853, 101231, 125626,
    70863, 105406, 1375, 96131, 53388, 182985, 115926, 135093, 110491, 355, 134235, 944, 34752,
    72214, 39147, 72315, 67418, 126894, 34276, 72338, 149868, 98046, 72531, 30959, 153890, 121547,
    59771, 7919, 59939, 63431, 35430, 22799, 2680, 92730, 87759, 188173, 127328, 12075, 75493,
    133626, 174594, 124416, 108470, 108703, 203685, 157379]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [23493, 30717, 13555, 13546, 38735, 130735, 78109, 33696, 62530, 126845, 160, 144171, 55642,
    71921, 55701, 134195, 136949, 23746, 22556, 38817, 157467, 5791, 94623, 134184, 155351, 17518,
    5792, 88, 209, 153731, 76650, 33914, 110619, 29748, 33897, 50835, 50894, 141138, 306, 130783,
    187366, 60453, 125402, 188877, 355, 131048, 136072, 38956, 158169, 31956, 17347, 46287, 53200,
    24237, 39621, 67424, 24177, 191056, 134738, 52551, 68644, 6692, 72338, 126, 130833, 113847,
    55448, 62417, 134344, 31723, 5965, 134956, 34276, 120871, 50972, 18146, 67913, 32809, 5809,
    130811, 6048, 39106, 944, 55853, 34030, 56535, 1608, 31382, 129943, 96372, 87759, 154631,
    150189, 55800, 62403, 14157, 34752, 72315, 70849, 47185, 98085, 54870, 20202, 178160, 77242,
    136154, 9498, 137117, 15131, 15150, 26685, 67049, 121547, 53388, 7988, 47860, 57104, 24489,
    73327, 62030, 49885, 14811, 41312, 92730, 169065, 64103, 20395, 2840, 124788, 135093, 126153,
    20431, 134541, 919, 24347, 39048, 51174, 1196, 49371, 1375, 180226, 125376, 189677, 80318,
    98046, 121623, 131401, 102128, 7054, 18100, 67028, 51341, 81962, 121649, 23938, 59771, 112189,
    112197, 182985, 147953, 63431, 36450, 2655, 114192, 25336, 95796, 2684, 82551, 81697, 137203,
    153361, 64327, 3266, 188173, 69628, 112334, 170736, 216339, 110924, 186417, 120217, 153993,
    195920, 198227, 69916, 137956, 95408, 106674, 180050, 154468, 78659, 117532, 133626, 133735,
    75982, 23891, 167552, 187999, 59150, 191618, 114595, 180886, 147566, 199940, 196388, 170451,
    108703, 153092, 175435]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [25399, 52503, 178, 46156, 33676, 46079, 30776, 61119, 23928, 141060, 17100, 61205, 186151,
    81497, 50314, 38987, 34196, 41831, 157550, 92252, 60143, 17727, 80274, 81815, 134284, 30808,
    115299, 32922, 7502, 7932, 150568, 20715, 22834, 66334, 85789, 8657, 190700, 66492, 15358,
    141763, 171533, 31158, 130443, 128597, 210607, 203952, 196984, 149033, 167423, 186356, 216839]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [22429, 97320, 52503, 326, 188, 153159, 46143, 17698, 46079, 141060, 72013, 6410, 21583, 568,
    165142, 6612, 153256, 76583, 130716, 124166, 163128, 50314, 150091, 155404, 207113, 25905,
    149275, 119050, 7488, 135590, 80274, 39097, 30808, 131075, 140072, 114045, 115299, 30959,
    153890, 150568, 206269, 70990, 22834, 66334, 115789, 68004, 22785, 112276, 9229, 69014, 78934,
    57288, 171533, 27526, 112317, 210607, 142361, 149033, 193860, 167598, 108142, 202118, 124055,
    65656]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [25399, 5527, 97312, 326, 22429, 188, 49169, 46079, 50314, 23928, 6410, 46143, 86604, 790, 568,
    130716, 17100, 150091, 155404, 34196, 103521, 163128, 135590, 30808, 59678, 80528, 687,
    140072, 70843, 32083, 30959, 153890, 20715, 22834, 115789, 22799, 112276, 9229, 8657, 92252,
    2218, 141763, 171533, 210607, 117362, 12982]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [52503, 326, 188, 13691, 46143, 33676, 46079, 141060, 23928, 61119, 155404, 124166, 60506,
    165142, 17100, 21583, 39097, 134284, 61205, 25905, 130716, 186151, 81497, 53296, 41037, 7488,
    22785, 26879, 60143, 80274, 81815, 38987, 115299, 150568, 70990, 57074, 22834, 66334, 115789,
    51729, 90597, 153821, 85789, 15303, 144500, 15358, 69031, 27526, 112317, 31158, 128597,
    102645, 203952, 107365, 196984, 149033, 48960, 167598, 108371, 173343, 65656]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [5527, 38715, 49169, 18689, 13546, 13609, 38757, 31459, 103370, 60445, 17412, 153583, 62530,
    18754, 38817, 180220, 59571, 134736, 153731, 130764, 55741, 90626, 55745, 61119, 29785, 55788,
    17447, 17727, 183766, 213, 945, 77168, 72500, 79125, 29864, 19644, 805, 63098, 59678, 67672,
    78150, 78118, 59843, 1192, 23584, 62794, 54575, 124988, 24237, 23928, 119520, 130943, 76866,
    5856, 137020, 196787, 76571, 96541, 127765, 136926, 80275, 25598, 118962, 49719, 46670, 637,
    70820, 125646, 46758, 19656, 19678, 51108, 687, 51087, 34147, 22800, 140072, 54106, 105213,
    149843, 53214, 101250, 72323, 33426, 6943, 90115, 39866, 33417, 18907, 34030, 131098, 154488,
    766, 31847, 194037, 61094, 101396, 39203, 168448, 87154, 22750, 72148, 39236, 166489, 18886,
    131200, 103826, 56237, 7838, 14977, 59653, 92546, 35085, 147878, 53114, 150452, 118852, 62113,
    25280, 126994, 61426, 86547, 164744, 32083, 119590, 40258, 115241, 59745, 25325, 52647,
    145623, 61253, 104661, 61396, 22764, 68789, 59694, 181345, 66161, 105431, 35108, 211910,
    79251, 193400, 20156, 32033, 20573, 153873, 32922, 144449, 119813, 47434, 68905, 111816,
    110805, 56758, 91728, 90168, 137474, 77360, 57090, 112276, 197938, 142020, 150861, 171002,
    41518, 102501, 9435, 137395, 96589, 176091, 36331, 101665, 164816, 97889, 47246, 39920, 2377,
    97700, 56368, 26148, 96981, 50581, 122271, 111790, 213380, 9014, 111797, 70969, 146055,
    131687, 78428, 110853, 20715, 63475, 125859, 2018, 17880, 41237, 173552, 8665, 176129, 159629,
    99103, 94811, 98763, 31104, 104819, 87467, 98302, 164789, 178510, 141909, 162583, 69050,
    114225, 27264, 27503, 69351, 90229, 140847, 154631, 174105, 91721, 73913, 171525, 169002,
    141786, 95496, 29972, 201365, 35902, 73188, 20667, 67950, 36402, 168852, 35445, 135722,
    143724, 174869, 126055, 68035, 79384, 140364, 64000, 66251, 27484, 2766, 53418, 35591, 125884,
    3163, 95582, 8714, 71775, 135590, 87671, 115894, 109135, 119231, 2218, 98334, 66520, 22179,
    80060, 54443, 60146, 77523, 97041, 1314, 68884, 57104, 183485, 162612, 41876, 51942, 112109,
    131866, 188950, 216419, 214994, 211922, 106088, 145106, 142103, 220631, 53680, 55115, 137678,
    206286, 180331, 215464, 69614, 126261, 165236, 3357, 48204, 183550, 69692, 137762, 82870,
    126286, 87965, 57715, 169233, 94940, 214197, 42735, 106294, 71215, 165978, 186121, 146389,
    209164, 211053, 3741, 196488, 207185, 88226, 70057, 99532, 176014, 106423, 199241, 66746,
    128299, 95594, 214467, 10310, 216985, 156180, 189026, 201448, 23150, 53870, 173931, 43282,
    182080, 128746, 142423, 156237, 187742, 171309, 55263, 151408, 184081, 48410, 36697, 16287,
    163538, 148097, 141599, 116608, 216716, 148134, 187295, 151492, 125515, 170623, 79616, 52110,
    36895, 203392, 112687, 188376, 166230, 160106, 28293, 163687, 33461, 175862, 185206, 195184,
    211291, 4519, 223298, 170867, 43840, 161982, 88784, 28472, 74383, 162526, 202571, 190158,
    169703, 43982, 188710, 118448, 11324, 109711, 176911, 4859, 162144, 133082, 112929, 37142,
    48624, 48641, 83745, 196089, 197462, 37287, 74995, 176630, 156608, 75115, 107424, 142920,
    44392, 195765, 142952, 139595, 177808, 120475, 176777, 129092, 190311, 100310, 164145, 174269,
    48821, 188595, 147328, 113096, 175266, 172960, 94474, 176932, 91166, 86661, 37995, 143197,
    75782, 75811, 81090, 5467, 59020, 220679, 38184, 193845, 123965, 181152, 154577, 180822,
    198425, 182740, 75982]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [180841, 122512, 143271, 120621, 207354, 113469, 12635, 200067, 190430, 198440, 126707, 164347,
    155007, 180886, 120655, 175695, 200100, 196358, 133854, 62657, 153672, 216783, 65382, 168226,
    143401, 216156, 152701, 29355, 31015, 200263, 119138, 108338, 220699, 171455, 65542, 133965,
    12982, 198490, 164541, 70511, 141462, 195092, 199542, 126799, 173793, 201145, 176020, 182888,
    208265, 124107, 200703, 23437, 139144, 201183, 16933, 140486, 16948, 127699, 124456, 182918,
    108746, 203685, 162850, 203711, 139231, 162714, 38678, 221785]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [45984, 13565, 52, 52479, 21528, 55380, 31497, 5540, 25399, 49192, 17196, 100, 46216, 21561,
    134783, 25507, 141061, 18785, 54252, 136070, 50894, 25418, 81761, 22315, 13623, 124, 134253,
    30776, 21601, 38841, 94621, 19484, 46156, 17306, 110163, 31058, 71945, 23556, 39692, 1243,
    49696, 90469, 14501, 60549, 54582, 60453, 70919, 54059, 15527, 14308, 166026, 18839, 97681,
    24330, 21653, 6478, 150205, 79997, 150095, 25226, 39020, 72315, 17476, 39712, 127913, 25279,
    80699, 150300, 186097, 81785, 188877, 46626, 130983, 34318, 49628, 38921, 55471, 30751, 49403,
    161107, 53052, 92419, 72691, 161818, 32050, 63051, 102197, 40293, 200943, 141848, 90144,
    73253, 40770, 98932, 61309, 31724, 154536, 61192, 87294, 47185, 91607, 108921, 87392, 125847,
    14770, 35230, 56298, 40329, 41071, 112189, 57062, 109016, 91759, 131433, 63655, 119204,
    121379, 186749, 36231, 14918, 87781, 71563, 49318, 17646, 52515, 49733, 111256, 55550, 189701,
    72432, 40284, 40683, 20254, 176107, 153802, 26691, 24639, 51370, 212980, 99119, 157550, 2878,
    8734, 173852, 153961, 118126, 131846, 134465, 101882, 103350, 173901, 136109, 2263, 98508,
    57292, 57429, 175971, 82497, 73638, 55088, 8237, 215490, 64378, 64530, 95916, 93396, 158588,
    104587, 175011, 16185, 193618, 180467, 191475, 202837, 74102, 146652, 160063, 83456, 187794,
    161342, 88843, 54323, 222899, 104965, 156536, 212058, 207524, 37381, 161377, 121102, 160571,
    28753, 144344, 89140, 185634, 123811, 136558, 147289, 109891, 86977, 221501, 160805, 198081,
    177959, 147516, 218000, 65646, 170934, 197617, 201839, 100957, 45725, 157299, 200324, 84871]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [24148, 33663, 33799, 153175, 187366, 103307, 71877, 159352, 49260, 90054, 72355, 78859, 126866,
    39748, 33726, 5756, 111488, 56107, 34333, 199048, 23978, 131374, 24568, 7963, 87536, 46442,
    150181, 54804, 67785, 67002, 56155, 21584, 32860, 34845, 175758, 24477, 66301, 56790, 41136,
    153332, 191980, 169078, 211304, 123622, 189551, 212593, 223033, 220753, 192085]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [41, 46004, 17100, 49306, 72013, 5505, 23504, 17436, 17698, 62767, 50314, 343, 67002, 85760,
    33752, 61006, 22735, 14119, 154610, 47796, 175758, 71877, 17378, 155404, 5928, 34391, 113782,
    53132, 103535, 51208, 8474, 67305, 26848, 98789, 105936, 36245, 219824, 136717, 187333,
    123622, 107342, 173190, 65824, 193037]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [24148, 33663, 17100, 33799, 49306, 72013, 103307, 71877, 49260, 17698, 39748, 17369, 78859,
    34333, 134344, 6260, 111488, 56107, 183457, 7963, 27107, 5756, 34501, 1261, 134406, 67002,
    34391, 113782, 56155, 53132, 47796, 164843, 24477, 92716, 66301, 105583, 187333, 123622,
    183725, 182932, 193037]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [24148, 33663, 41, 17100, 153183, 72013, 19501, 159352, 50314, 24256, 111528, 31677, 87536,
    33752, 18728, 14119, 39748, 76893, 175758, 24568, 24477, 62628, 134344, 54804, 67785, 67002,
    34391, 56213, 34845, 92716, 8474, 41136, 20027, 36245, 191980, 136203, 211304, 189551, 65824,
    192085]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [41, 45984, 46004, 17100, 5505, 19393, 25399, 52, 52479, 49306, 88, 77912, 22315, 50314, 62767,
    29748, 61006, 94621, 13623, 72013, 72188, 55701, 97283, 71877, 33752, 30776, 79102, 31677,
    31518, 77859, 6029, 134245, 71945, 1243, 155404, 165798, 150091, 39106, 34391, 49369, 15518,
    79997, 5978, 67770, 71516, 22461, 30845, 25279, 34318, 39075, 130830, 62802, 72130, 46614,
    17973, 46542, 70919, 14119, 72297, 34566, 34501, 154536, 177196, 46566, 52537, 6814, 25961,
    81509, 102128, 98789, 5834, 5928, 39020, 150214, 154669, 103521, 155488, 165348, 174406,
    40293, 60707, 2174, 3210, 79496, 36231, 8191, 145075, 57429, 139978, 24828, 60900, 165367,
    98613, 135267, 129547, 125847, 8308, 114089, 50493, 35878, 40316, 67875, 47440, 105686,
    145049, 145440, 105899, 80047, 173852, 32204, 105936, 36245, 168952, 42066, 30808, 34550,
    86604, 91607, 148362, 92644, 7238, 92657, 40108, 59893, 97971, 155560, 199069, 135292, 30917,
    30928, 18120, 191294, 23938, 148017, 109016, 73670, 51407, 212980, 41939, 41387, 121383,
    96921, 57292, 166718, 8237, 177317, 64360, 189811, 69628, 27787, 137943, 31173, 174988,
    126358, 196469, 71284, 204803, 191538, 4408, 194654, 217866, 99953, 187333, 107342, 75010,
    154077, 37381, 161751, 4924, 223220, 29204, 154855, 50235, 140229, 157219, 70543, 108451,
    197616, 162474, 84871, 108792, 193037]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [60429, 55380, 13565, 18785, 81761, 141061, 21601, 5540, 141531, 18730, 92138, 24328, 54252,
    21561, 46187, 14308, 25928, 343, 19484, 22735, 139257, 188877, 134783, 33281, 113782, 39324,
    72338, 124, 134956, 21653, 17476, 186097, 47796, 17378, 18830, 14188, 39712, 150300, 111256,
    92484, 72691, 166570, 102197, 56298, 162796, 112189, 57062, 118168, 27169, 8734, 143803,
    153961, 142042, 93396, 175139, 144344, 65583]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [60429, 17112, 30710, 50274, 121219, 62769, 35031, 18730, 92138, 187350, 55449, 134956, 54252,
    25928, 124, 76648, 21583, 139255, 86129, 14061, 130783, 32811, 24328, 33281, 50936, 22735,
    113782, 6230, 34054, 2655, 150068, 49332, 14188, 78163, 6122, 177210, 119075, 790, 19696,
    174795, 79244, 15131, 175970, 19812, 18026, 186097, 31992, 26257, 1413, 140749, 56421, 98635,
    72691, 98065, 105369, 153900, 56298, 57062, 60040, 24489, 175608, 22882, 82939, 151347, 78519,
    206615, 216559]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [60429, 55380, 13565, 30710, 18785, 81761, 141061, 121219, 50274, 21601, 5540, 62769, 92138,
    187350, 55449, 54252, 17698, 21583, 25928, 21561, 22735, 24328, 33281, 113782, 139257, 185987,
    124, 6122, 39712, 19696, 47796, 57062, 46187, 22436, 18026, 21653, 14188, 34054, 119075,
    78859, 80699, 19807, 111256, 186097, 92484, 31992, 26257, 72691, 98065, 32050, 105369, 56298,
    22882, 175970, 40947, 24143, 174559, 189540, 65583]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [13565, 17112, 50274, 121219, 21601, 141531, 92138, 18730, 187350, 135068, 343, 21583, 139255,
    6048, 22735, 49332, 6230, 39712, 76648, 34054, 177210, 30113, 14188, 72338, 131048, 65998,
    174795, 61992, 120979, 18830, 134956, 19696, 92484, 1375, 101686, 115603, 87396, 56421, 98635,
    72486, 15131, 40015, 162796, 24489, 30316, 51473, 183499, 87781, 161943, 169254, 88192, 78519,
    206615, 216559, 204753]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [45984, 60429, 17100, 5505, 52479, 55380, 5540, 23504, 17196, 71877, 49306, 54252, 65881, 18785,
    77912, 33752, 81761, 94621, 72013, 55701, 86126, 38863, 21601, 124, 134783, 61006, 21561,
    141061, 23795, 25554, 50894, 19484, 25507, 30776, 62767, 6029, 134245, 77859, 92138, 50855,
    17369, 46187, 130830, 14308, 17698, 1243, 67770, 54582, 25279, 71945, 24328, 71516, 22735,
    70919, 39106, 21653, 39287, 34391, 139257, 17476, 188877, 78859, 6795, 79997, 850, 34333,
    61315, 22436, 5834, 94693, 85760, 150205, 56155, 130983, 34318, 19059, 166570, 23015, 72297,
    55471, 113782, 39712, 127913, 90537, 49733, 6717, 186097, 148362, 103521, 165348, 56605,
    97971, 199069, 18120, 40284, 102197, 67242, 67875, 60707, 135863, 40947, 61309, 150095, 34501,
    154536, 139920, 101998, 59727, 165367, 161818, 1810, 30167, 47796, 30928, 35230, 112191,
    61458, 57062, 73253, 27107, 26691, 115938, 24663, 63521, 20817, 30315, 143803, 166132, 168952,
    42066, 34550, 49369, 14188, 111256, 1628, 96774, 91607, 161833, 7238, 92657, 26257, 8308,
    135292, 40975, 72691, 52623, 50493, 72432, 7380, 32050, 14770, 122990, 68540, 14791, 56298,
    40683, 40316, 125322, 148039, 109016, 71630, 24639, 212980, 8734, 173852, 153961, 22882,
    105936, 101882, 139412, 173901, 8832, 134480, 79574, 36231, 57292, 57429, 8237, 64378, 112351,
    137943, 158588, 175015, 175842, 33363, 64938, 180467, 91034, 74102, 213940, 198313, 136717,
    11128, 148389, 209994, 21233, 77627, 158857, 11340, 187333, 207897, 112959, 212058, 107342,
    160571, 144344, 192253, 89502, 213639, 23301, 143324, 143341, 65583, 157219, 197616, 194082,
    117826, 124600, 218326, 84871, 201945, 153560]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [33663, 30710, 13565, 25395, 21528, 31497, 17285, 46156, 33843, 60549, 52, 183457, 7592, 162796,
    7963, 73246, 49628, 34056, 46626, 87294, 15599, 41071, 66301, 15774, 145032, 67988, 14918,
    175971, 104965, 44407, 103036, 183725]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [23492, 30710, 41, 25399, 46004, 13565, 19393, 13586, 97283, 55449, 33843, 31677, 183457, 50314,
    34566, 165798, 185987, 154669, 73246, 29748, 33281, 86604, 145779, 31992, 155488, 114089,
    174406, 23938, 73161, 54990, 36245, 142042, 175970, 139978, 24143, 189811, 69628, 223220,
    70543, 108792]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [23492, 33663, 46004, 25399, 30710, 19393, 13565, 13586, 5614, 31677, 33843, 55449, 60549,
    183457, 113840, 165798, 80231, 73246, 49628, 154934, 19812, 33281, 34566, 46626, 183418,
    145779, 31984, 114089, 174406, 20609, 15774, 175970, 139978, 189811, 69628, 183725, 108792]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [41, 46004, 13565, 19393, 25399, 31677, 52, 22315, 13623, 50314, 343, 30751, 14119, 18830,
    34566, 60549, 46626, 86604, 162796, 119204, 8191, 49628, 46542, 155404, 72315, 154669, 155488,
    114089, 174406, 141848, 145032, 98789, 8137, 79496, 36245, 175970, 24143, 189811, 172176,
    93396, 192536, 88843, 37381, 223220, 197092, 70543]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [41, 46004, 13565, 17100, 52, 25399, 46216, 134783, 46156, 50314, 21561, 22315, 141531, 23533,
    72013, 21601, 33752, 134253, 30776, 59614, 50835, 62767, 343, 13623, 17436, 59555, 13824, 124,
    18830, 14308, 162894, 54582, 39712, 39777, 5687, 72188, 6230, 17378, 25214, 34752, 15527,
    62802, 154610, 70919, 6048, 150158, 127927, 188877, 120852, 25961, 150091, 72297, 21653, 6479,
    46685, 72338, 34318, 34176, 197014, 14119, 71563, 76893, 25666, 40086, 98789, 49628, 134344,
    5928, 39020, 72315, 56535, 32860, 87396, 175758, 63051, 40293, 162796, 2170, 131494, 124788,
    145075, 34391, 72130, 92484, 108984, 1375, 165348, 191299, 125847, 98002, 20014, 144100,
    72531, 7711, 27361, 32050, 30928, 35230, 18120, 72850, 73203, 112189, 178149, 47440, 36497,
    32796, 80047, 63655, 143803, 26848, 36245, 96921, 8237, 130833, 30808, 31640, 47185, 105835,
    167863, 119716, 101686, 155488, 178180, 56575, 51208, 40108, 7622, 8325, 52623, 128383,
    129943, 68540, 40329, 144850, 91352, 109016, 8474, 47081, 23826, 67268, 105899, 64032, 81697,
    67305, 190700, 92252, 2259, 57292, 137577, 55073, 87781, 203866, 219824, 64382, 204849,
    116135, 64540, 169254, 172176, 196469, 93396, 175011, 10375, 203952, 16251, 153425, 144558,
    215555, 161308, 187246, 28442, 99953, 187333, 80928, 110412, 207524, 28753, 75382, 161439,
    190671, 107678, 136558, 89436, 38014, 86977, 136534, 65114, 195645, 139065, 216559, 70543,
    204753, 162474, 65824, 211631, 195156, 191732]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [45984, 18678, 49192, 21528, 52479, 110163, 159352, 65897, 5540, 81761, 30717, 18728, 17306,
    50894, 100, 94621, 19484, 19501, 141061, 23556, 1243, 97422, 150300, 155404, 127913, 36231,
    13842, 31677, 54059, 49696, 17476, 8251, 141848, 191980, 62628, 26081, 25226, 161107, 25279,
    80699, 91607, 122990, 200943, 153802, 81728, 118168, 41130, 1261, 67002, 154536, 185970,
    52515, 55550, 149528, 92644, 40477, 56605, 34845, 72432, 102197, 92706, 163120, 26691, 41136,
    20027, 212980, 105930, 131846, 121379, 105937, 97846, 175971, 215490, 10592, 43468, 146652,
    160063, 187794, 102821, 144344, 89140, 189242, 84871]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [45984, 5505, 49306, 52479, 65881, 18730, 79102, 29748, 61006, 97283, 155404, 135068, 1243,
    15518, 60871, 71516, 22461, 30845, 39106, 71945, 31677, 154536, 149951, 174795, 8251, 36231,
    57429, 24828, 46542, 14157, 34566, 131048, 65998, 19876, 7611, 72719, 15131, 17919, 30316,
    121383, 79496, 8191, 183499, 62628, 34333, 34501, 134956, 126894, 86604, 70863, 91607, 92644,
    131180, 60900, 56421, 129547, 40982, 50493, 35878, 23938, 121547, 169052, 59763, 148017,
    32101, 20027, 212980, 120979, 32204, 51473, 105936, 61588, 64360, 189811, 177380, 161943,
    137943, 31173, 78519, 166965, 88483, 146652, 161751, 215782, 189242, 50235, 108451]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [45984, 5505, 21528, 49192, 49306, 52479, 65881, 18785, 81761, 54252, 71877, 94621, 19484, 5540,
    79102, 13842, 23556, 50894, 15518, 22735, 141061, 61006, 1243, 71516, 139257, 25928, 30751,
    17476, 150300, 79997, 31677, 155404, 54059, 127913, 85760, 141848, 121379, 36231, 24828,
    40947, 55471, 25226, 80699, 186097, 7611, 102197, 168952, 42066, 77859, 71945, 46542, 34333,
    154536, 94675, 25279, 111256, 91607, 129547, 72432, 77263, 26460, 122990, 35886, 56298, 57062,
    118168, 26691, 32101, 24639, 27169, 212980, 8734, 153961, 131846, 8191, 57429, 137943, 180467,
    146652, 160063, 136717, 107342, 144344, 89140, 30655, 157219, 84871]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [49192, 30717, 17347, 110163, 25154, 5792, 18730, 81775, 155351, 355, 19501, 25879, 46259,
    113847, 97422, 30845, 118845, 38919, 15518, 148470, 13741, 31677, 62628, 14157, 54059, 55853,
    141848, 35642, 46542, 34566, 62417, 26081, 185970, 104625, 6734, 39505, 131048, 19876, 149528,
    7663, 2511, 15131, 153802, 81728, 119925, 68078, 96372, 8191, 49318, 126894, 191056, 96774,
    20109, 92644, 166551, 68741, 8251, 34845, 150352, 30167, 40982, 50493, 102117, 72797, 121547,
    32959, 59763, 52855, 40713, 26691, 32101, 67999, 41140, 20027, 54256, 119945, 51831, 157550,
    120979, 51473, 105937, 183499, 51536, 42297, 116003, 177380, 185101, 43361, 78519, 166965,
    160063, 104233, 91126, 144344, 89140, 84141, 170016, 138852, 173508]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [43, 17100, 13555, 46004, 13546, 25154, 22556, 126, 33726, 138, 17318, 118845, 53199, 46156,
    62530, 78099, 38817, 5792, 17347, 136957, 61119, 50894, 21603, 46216, 343, 213, 23746, 62767,
    17436, 13623, 144171, 33914, 134229, 46287, 130833, 62411, 1192, 31723, 34752, 23928, 34579,
    52551, 6588, 87154, 26081, 56011, 60506, 14157, 62794, 54533, 6230, 168981, 92319, 191279,
    162894, 185978, 150214, 67011, 113847, 150048, 86129, 6479, 111557, 778, 191056, 14360, 76713,
    63098, 97408, 81497, 62892, 168448, 96548, 15527, 126894, 120871, 131048, 34501, 38987, 39203,
    65998, 6048, 145332, 67672, 155461, 40593, 155587, 167997, 35816, 178160, 22764, 145855,
    40435, 54624, 2360, 166551, 46801, 199086, 149868, 125822, 103836, 118852, 85874, 97744,
    124621, 26384, 149977, 7757, 15095, 18146, 26685, 121547, 32959, 200936, 112189, 181363,
    35430, 51729, 51759, 157550, 71022, 154631, 2948, 158090, 2286, 51536, 144208, 70849, 141786,
    95498, 178180, 56573, 128436, 195606, 167944, 143661, 186412, 125845, 129583, 102100, 19092,
    67028, 31382, 129943, 35230, 23666, 59771, 41054, 143736, 109083, 7932, 112197, 67067, 53388,
    36450, 143759, 159512, 137474, 59794, 27164, 148711, 57104, 119885, 92879, 114192, 47466,
    62030, 25336, 162264, 119925, 119945, 119707, 64103, 30316, 96372, 105937, 69050, 112112,
    134553, 60143, 137577, 98532, 186164, 20472, 27359, 131180, 80289, 8251, 98547, 86754, 34862,
    7711, 32922, 137459, 137589, 35920, 9031, 47029, 78197, 109020, 8377, 131695, 63431, 57074,
    92862, 23826, 95785, 23045, 30202, 101832, 85789, 154399, 30044, 15846, 77126, 118223, 15967,
    18339, 2259, 60712, 122993, 122956, 2802, 92728, 81697, 144500, 190700, 190716, 188950,
    216419, 196832, 48139, 150965, 116003, 64382, 155965, 197198, 181772, 220475, 180354, 42425,
    145497, 203527, 183550, 137786, 110924, 192436, 137829, 165317, 31158, 195920, 88087, 104090,
    217489, 216901, 219947, 3523, 125429, 198227, 151167, 19193, 42735, 187620, 136225, 136246,
    204207, 19227, 16178, 10375, 33030, 43227, 10412, 99706, 64955, 205606, 199311, 106674, 23180,
    223244, 174192, 151408, 93563, 124830, 114415, 186813, 213308, 208727, 43387, 36740, 116608,
    148780, 74022, 190039, 218710, 3939, 118307, 160063, 221771, 88598, 212626, 176748, 126566,
    172466, 169625, 196060, 197919, 142735, 104952, 182270, 99957, 37067, 160378, 4757, 4835,
    185468, 154803, 58327, 37194, 196089, 75017, 121065, 196984, 109798, 142920, 44392, 160569,
    11839, 190845, 37568, 53951, 123700, 161647, 28831, 37764, 176449, 84030, 165272, 165586,
    89219, 11964, 194860, 133370, 105063, 48794, 139691, 160749, 170087, 220541, 143165, 189308,
    117532, 107926, 95173, 161442, 84234, 138852, 152410, 104368, 129288, 59035, 68261, 68279,
    216949, 184314, 181152, 110025, 156922, 121952, 199016, 207569, 84411, 38318, 187999, 191618,
    183195, 144687, 220356, 180886, 84550, 171015, 203270, 108229, 138980, 170703, 89657, 16789,
    144718, 122009, 183707, 183202, 152701, 200442, 192958, 170451, 129420, 77763, 220546, 70511,
    161498, 65672, 68437, 216839, 139131, 181626, 59431, 211631, 153092, 188092, 18663]
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (2, -1, 1) (0, 1, 1) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [23493, 17147, 13609, 18678, 38715, 19373, 30717, 130724, 110619, 18755, 46080, 65897, 19442,
    153191, 61001, 19501, 18728, 17306, 21537, 141060, 32604, 136422, 59589, 134245, 17412, 225,
    31677, 50835, 936, 137035, 14119, 62900, 6413, 110467, 72188, 5773, 38919, 39712, 119472,
    31254, 71989, 13938, 34594, 120817, 150231, 52515, 51108, 54375, 6987, 25965, 55778, 6867,
    127888, 23976, 134838, 59615, 86538, 130799, 19742, 47181, 54575, 97444, 55853, 17475, 183312,
    30791, 125774, 39020, 79173, 155379, 33988, 150300, 17447, 18850, 25881, 175754, 46994, 56299,
    26691, 111887, 59843, 18865, 62417, 46453, 61205, 128506, 68789, 59652, 92644, 52623, 27361,
    41037, 115241, 98178, 68859, 15674, 20625, 20667, 119810, 92706, 41140, 145934, 95577, 20990,
    15501, 24053, 62628, 51174, 983, 49696, 105835, 19997, 20109, 101709, 143669, 31370, 98046,
    164842, 40644, 14774, 120883, 73144, 98160, 155486, 15189, 131652, 115747, 150568, 22972,
    78211, 8457, 63460, 109267, 67999, 57314, 20027, 125859, 99045, 41262, 64073, 54797, 98763,
    41929, 120979, 164789, 69039, 18253, 158069, 191980, 47136, 35642, 26974, 104035, 200962,
    196761, 214882, 60199, 203898, 213423, 223205, 3445, 137760, 60930, 3469, 69901, 194406,
    210573, 197319, 18395, 32297, 214477, 3785, 24090, 181029, 88420, 176626, 11765, 146994,
    175170, 91185, 170883, 167423, 183444, 177838, 122484, 102975, 160694, 195785, 144305, 180824,
    201751, 65192, 213639, 154523, 59160, 198453, 182815, 216384, 160942, 147570, 195033, 152704,
    65831, 89937, 182918, 122038]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [54010, 161521, 144114, 31497, 46143, 61025, 23724, 119164, 51005, 33807, 39340, 119561, 39750,
    14303, 124734, 5996, 68692, 34391, 81652, 108901, 121648, 63051, 15240, 2567, 77386, 73743,
    24684, 35475, 109321, 109134, 42359, 118809, 196488, 12722, 108321, 143466, 29355, 29404,
    190473]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [18689, 61024, 49239, 33676, 55642, 88, 153731, 94623, 52503, 77925, 59555, 49220, 25463,
    141138, 59542, 51005, 39370, 55505, 71921, 25892, 86700, 140697, 119561, 46542, 17525, 54072,
    53214, 25667, 34137, 19657, 158501, 119619, 139344, 2567, 165387, 141531, 130811, 56535,
    154669, 59694, 167863, 72719, 90942, 26639, 134761, 121649, 121326, 2614, 73327, 212981,
    35475, 8025, 15303, 109134, 47648, 104735, 151061, 128193, 3577, 3859, 140947, 207940, 171845]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [144114, 25399, 18689, 49239, 61025, 88, 153739, 94623, 97282, 39371, 59555, 50314, 25666,
    51005, 141708, 141531, 17378, 76866, 2511, 33807, 30808, 147789, 80528, 53200, 19657, 39340,
    6943, 158501, 15240, 34000, 108901, 1375, 1526, 29972, 63051, 73161, 94860, 8002, 24684,
    80324, 109321, 119231, 183499, 69092, 164913, 118809, 196488, 177788, 28888, 38014, 29355,
    190473, 171845, 129528]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [54010, 13530, 161521, 144114, 61024, 194036, 33676, 51005, 94623, 33807, 119561, 14303, 38735,
    25892, 130811, 153203, 49473, 54072, 81652, 108901, 158501, 137121, 15240, 35475, 109134,
    82663, 207940, 108335, 29404, 190473]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [23493, 13609, 50274, 33676, 38735, 17112, 30717, 178, 61024, 49239, 55642, 29710, 25172,
    110619, 153731, 52503, 77925, 141138, 5791, 88, 183774, 355, 46259, 18728, 17518, 54188,
    59589, 49332, 46588, 72016, 130716, 127888, 188877, 17497, 125402, 14107, 24177, 31847, 13824,
    71921, 186151, 39370, 81509, 94623, 141531, 59615, 67913, 61205, 54072, 141060, 46542, 34566,
    29866, 55853, 34030, 87221, 76597, 55800, 56029, 62417, 134344, 155038, 165796, 51108, 145827,
    31919, 17378, 38919, 53214, 508, 56535, 77242, 51634, 67049, 80047, 47945, 66492, 80274, 1217,
    81815, 5809, 51174, 18865, 944, 31080, 22640, 39016, 86700, 25800, 47185, 167863, 124725,
    72407, 26430, 153873, 9498, 134761, 115299, 187453, 56299, 7988, 63475, 121326, 67999, 165387,
    73327, 40767, 126153, 120979, 26879, 64327, 20431, 137414, 87759, 51018, 134284, 130811,
    79173, 158501, 127797, 131138, 79322, 98046, 27361, 17817, 63187, 121649, 159598, 150568,
    2567, 2614, 153821, 187430, 113915, 212981, 68035, 41831, 8025, 8620, 71728, 15303, 20395,
    2840, 124788, 41929, 69039, 51892, 3266, 86268, 159733, 69568, 112351, 3445, 199124, 3577,
    178602, 69916, 18395, 128597, 221948, 210986, 209219, 30536, 55613, 10361, 196029, 206117,
    119405, 206811, 149033, 211401, 167423, 83933, 75395, 139670, 154468, 12110, 144018, 48960,
    184294, 207940, 201274, 214395, 108158, 154523, 198440, 191644, 70380, 186356, 207817, 31013,
    18624, 190507, 30639, 13388, 108703, 89937, 89988, 175439, 78825]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [17147, 101499, 153191, 19373, 72188, 31677, 131135, 936, 59642, 6413, 50835, 17447, 25892,
    18850, 97444, 120817, 125774, 23976, 96776, 14119, 46453, 62900, 76619, 55867, 54375, 63325,
    59652, 139344, 46994, 98178, 73161, 60024, 86826, 109134, 17412, 62693, 31617, 25680, 25881,
    92644, 114828, 41037, 40644, 26639, 7788, 15674, 30029, 105500, 20625, 115747, 8457, 97016,
    163139, 8665, 8714, 92252, 164789, 92740, 47648, 81526, 36245, 111887, 49980, 155856, 118140,
    3469, 210573, 197319, 32297, 181029, 37429, 91185, 160694, 105083, 140947, 65192, 199919,
    85502, 217029, 122038]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [33696, 139286, 46143, 46079, 160, 21583, 694, 134195, 76524, 78118, 24237, 76650, 155404,
    134184, 326, 55448, 124166, 94693, 19696, 130783, 178426, 97283, 50835, 39106, 25905, 15504,
    134956, 165142, 134318, 53296, 31299, 124522, 15131, 134541, 118140, 157467, 33897, 25598,
    24347, 66095, 76619, 63325, 59652, 155488, 76939, 98085, 41037, 40644, 26639, 23938, 146057,
    178149, 77401, 54796, 150819, 15358, 137203, 119231, 2919, 51955, 41584, 126260, 189914,
    210573, 107365, 136534, 85502, 217029, 108371, 84948]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [33696, 139286, 134253, 52, 31677, 19373, 72188, 78118, 24237, 96755, 30845, 17447, 55448,
    120817, 94693, 19696, 33897, 130783, 134318, 178426, 72338, 98178, 97283, 50835, 15504,
    134956, 92501, 96774, 15131, 73161, 118140, 157467, 25598, 14119, 49371, 92644, 26639, 23938,
    15674, 178149, 47069, 51370, 8665, 92252, 164789, 137203, 119231, 36245, 141763, 41584,
    102516, 155856, 3469, 210573, 181029, 147193, 136534, 206895, 199919, 217029, 38450, 29434,
    124458]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [33696, 21583, 46079, 101499, 160, 76524, 155404, 19373, 24237, 225, 97444, 17447, 55448,
    124166, 131135, 936, 46453, 66095, 125774, 130783, 25892, 39106, 62900, 25905, 53296, 31299,
    63325, 59652, 139344, 46994, 98178, 60024, 20791, 86826, 33897, 24347, 62693, 31617, 76619,
    54375, 6720, 7279, 194023, 114828, 124522, 40644, 7788, 105500, 146057, 47047, 140414, 1923,
    77401, 35475, 8714, 15358, 92740, 109134, 47648, 102516, 155856, 126260, 189914, 210573,
    197319, 180399, 16049, 181029, 107365, 91185, 105083, 29327, 29419, 205443]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [23493, 13609, 25399, 38715, 30717, 19373, 18689, 49239, 17727, 136422, 153191, 54188, 94623,
    134253, 50314, 25463, 31254, 18728, 141531, 19501, 5773, 31677, 153731, 39712, 50835, 14107,
    72188, 155038, 150158, 120821, 188877, 355, 17447, 54575, 130132, 127888, 59843, 62417, 53200,
    86700, 766, 78913, 55778, 46542, 14119, 72315, 55853, 72338, 77903, 25961, 29866, 150231,
    17378, 38919, 25666, 193413, 101686, 51174, 18865, 147789, 80528, 31640, 56535, 47185, 175758,
    2511, 9498, 115241, 7919, 127937, 142020, 36245, 87781, 51018, 18830, 46324, 79173, 92484,
    1632, 105835, 167863, 108984, 1375, 158501, 92644, 40644, 26639, 63051, 98178, 73161, 7857,
    202130, 131652, 20667, 40767, 98763, 124788, 41929, 98302, 120979, 47648, 183499, 96589,
    62628, 59694, 20109, 101709, 20014, 153873, 120883, 63187, 98214, 103412, 78003, 40293,
    115747, 94860, 67999, 60024, 105686, 145440, 41140, 2614, 8025, 54797, 20366, 8665, 207770,
    67305, 80324, 92252, 164789, 35642, 212408, 172020, 48151, 69572, 151061, 146225, 112351,
    3445, 3469, 210573, 197319, 137956, 32297, 210986, 214477, 175011, 10361, 202069, 194739,
    176626, 218606, 114490, 206811, 91500, 146994, 170883, 167407, 167423, 216997, 110978, 217891,
    170016, 164139, 160694, 147193, 152399, 133638, 38014, 187967, 216096, 217207, 152464, 198086,
    108045, 12613, 100830, 216398, 186356, 200351, 45537, 12982, 70543, 139112, 124458, 173508]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [49192, 18678, 144114, 52, 17306, 65897, 110619, 61001, 141060, 110467, 183312, 59615, 30756,
    34000, 6943, 125774, 59555, 6182, 52515, 19777, 130943, 61205, 6413, 128383, 41037, 178196,
    17412, 21537, 30808, 5928, 39020, 25881, 96776, 72690, 80781, 46994, 92706, 8457, 26691,
    35968, 141763, 32604, 86538, 18850, 76866, 62693, 49696, 6867, 143669, 31370, 98046, 29972,
    56299, 30029, 141848, 20625, 150568, 57090, 51370, 66444, 41262, 55570, 64073, 97846, 20990,
    200962, 203898, 223205, 137760, 27880, 196488, 75115, 197497, 149033, 138726, 102975, 113270,
    38049, 180824, 195645, 100887, 207817, 29355, 108793, 13461]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [50274, 38735, 52, 25172, 17112, 33676, 55642, 183774, 141138, 97283, 110619, 55448, 134956,
    30845, 96755, 46259, 165796, 17501, 141060, 34566, 61205, 134318, 186151, 6694, 31847, 13824,
    55800, 78118, 30808, 508, 19777, 19696, 6734, 141763, 88, 80274, 25598, 31080, 54072, 34278,
    178426, 96774, 115299, 67049, 73327, 80047, 47945, 66492, 119231, 87759, 168345, 59589, 81815,
    130943, 5809, 97544, 105213, 76866, 147821, 39020, 49332, 124725, 27361, 159598, 150568,
    147953, 63475, 212981, 68035, 8620, 20395, 150829, 2840, 137203, 51892, 159733, 199124, 3577,
    210607, 27880, 180443, 83833, 149033, 154855, 195645, 207354, 108703, 216199, 78825]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [49192, 18678, 52, 183774, 30776, 59614, 17497, 167843, 46259, 34000, 170719, 6943, 31847, 5687,
    76866, 49332, 154610, 6182, 17412, 59555, 13824, 25598, 130943, 30808, 128383, 21537, 25214,
    5928, 49696, 6413, 25881, 143669, 165348, 178196, 30029, 52855, 141848, 80047, 94811, 131494,
    105539, 8191, 97846, 141763, 168345, 105213, 31080, 62693, 39020, 22750, 92546, 32033, 40329,
    81728, 159598, 111799, 20715, 63475, 51370, 68035, 15820, 71728, 119231, 40923, 91721, 214992,
    131907, 200962, 199124, 209769, 210607, 201448, 152029, 75115, 84141, 190671, 16577, 89307,
    38049, 195645]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [17147, 18678, 38735, 25172, 61024, 33676, 55642, 17112, 183774, 141138, 88, 52503, 141060,
    59615, 46259, 97444, 52515, 31847, 110619, 18850, 125774, 59589, 936, 61205, 55867, 17497,
    170719, 51108, 17412, 19442, 21537, 59555, 6413, 19777, 41037, 81815, 62900, 54072, 49332,
    119472, 54375, 96776, 119619, 73327, 47945, 32604, 55800, 1217, 130799, 31080, 62693, 39016,
    49696, 165796, 59652, 143669, 31370, 27361, 134761, 187453, 46994, 56299, 67049, 30029, 15189,
    20625, 130581, 150568, 119810, 8457, 121326, 2567, 212981, 15303, 20395, 69039, 199124, 3577,
    82970, 149033, 91185, 138726, 102975, 105083, 138841, 100716, 65192, 207940, 217029, 89937]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [23493, 161521, 13609, 17147, 33676, 18678, 38735, 19373, 55642, 160, 61024, 153191, 153731,
    52503, 88, 141060, 110619, 94623, 32604, 77925, 49220, 19442, 59589, 141138, 22315, 225,
    17412, 72188, 59615, 141531, 6413, 97444, 140697, 55505, 71921, 110467, 127888, 94675, 19682,
    125774, 17447, 119472, 186151, 17774, 6987, 134838, 314, 119561, 54375, 62900, 25680, 86700,
    51108, 76597, 56629, 18728, 18850, 936, 22461, 34030, 125402, 56029, 61205, 22640, 54072,
    155379, 25667, 81652, 59652, 119619, 56479, 139344, 41037, 2567, 18865, 62417, 38919, 39016,
    53214, 55853, 24256, 56535, 63325, 154669, 167863, 141725, 158501, 131138, 22058, 31370,
    90942, 187453, 178313, 121326, 60024, 41140, 77386, 165387, 1923, 73327, 149546, 30321, 41939,
    119191, 1217, 67913, 81815, 25892, 46542, 51018, 51174, 130811, 944, 46453, 153203, 47699,
    76619, 1632, 20109, 98046, 114828, 26430, 9498, 73144, 46994, 98178, 67049, 68859, 141544,
    30029, 105500, 15189, 20625, 130581, 159598, 150568, 20274, 119810, 113983, 8457, 110844,
    47047, 67999, 97016, 77403, 145926, 36063, 212981, 99045, 35475, 41839, 26814, 41274, 8025,
    163139, 15303, 80047, 20395, 72963, 8714, 41929, 66482, 120977, 92740, 109134, 69039, 18253,
    20431, 137414, 111887, 49980, 104735, 35642, 60212, 9865, 3445, 3577, 178602, 210573, 197319,
    18395, 109478, 210986, 206496, 3816, 181029, 44267, 170651, 37429, 149033, 91185, 83923,
    83947, 178292, 75357, 177838, 105083, 12110, 75716, 140947, 207940, 154523, 199919, 85502,
    31015]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [13530, 54010, 94638, 159352, 194036, 30717, 52515, 38715, 17112, 17310, 130724, 30743, 39712,
    6867, 39426, 51005, 19678, 71991, 59843, 13938, 49473, 34594, 137121, 81526, 20990, 15501,
    82663, 131924, 186513, 65052, 160942]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [50274, 49239, 76475, 30717, 46259, 17112, 25172, 21583, 46079, 49332, 54188, 17518, 124166,
    137121, 32878, 66095, 183774, 55800, 24347, 31080, 33592, 79173, 25800, 46588, 124725, 124522,
    7788, 187430, 20787, 153825, 47945, 126153, 199124, 69916, 10361, 196029, 75395, 133822,
    215918, 152624, 29327, 29354]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [13530, 50274, 30717, 38715, 49239, 17306, 52515, 17112, 130724, 25172, 17518, 50835, 5791,
    59843, 120817, 183774, 17475, 51005, 19678, 96776, 71991, 55800, 17525, 31080, 150300, 59694,
    20667, 47945, 126153, 164789, 81526, 30536, 175011, 10361, 160694, 217207, 65052, 160942]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [13530, 54010, 50274, 30717, 159352, 194036, 31530, 94638, 17112, 17306, 130724, 17518, 46079,
    30743, 51005, 71991, 55800, 59843, 31080, 49473, 33592, 59694, 124725, 69916, 186513, 217207,
    160942, 29327, 29354]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 2, 5) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,3,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,1,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,3,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,1,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,1,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (5,2,5) (2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-1,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-3,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-1,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-3,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,-1,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-5,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-7,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-5,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-7,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,-3,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-1,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-3,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-1,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-3,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,-1,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-5,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-7,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-5,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-7,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,-3,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (5,2,5) (2,-1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,7,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,5,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,7,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,5,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,3,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,3,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,1,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,3,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,1,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,1,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,7,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,5,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,7,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,5,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,3,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,3,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,1,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,3,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,1,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,1,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (5,2,5) (2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-1,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-3,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-1,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-3,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,-1,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-5,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-7,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-5,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-7,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,-3,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-1,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-3,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-1,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-3,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,-1,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-5,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-7,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-5,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (5,2,5) (8,-7,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (5,2,5) (4,-3,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (5,2,5) (2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo1.R10.PosX
