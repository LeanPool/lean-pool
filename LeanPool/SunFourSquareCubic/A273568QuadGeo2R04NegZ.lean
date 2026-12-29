/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R04Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R04.NegZ
/-- Packed bitset 0 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask0 : Nat := sunMask% [
  "998ecffffffff1029f55c6cf5f56cf15238f1502fff102afffffff1992fffb828fffffff5566dffffffff1",
  "9a8fb1029f110b8f5557df9fca89fffffff1f3915546c75f46c51f468f3662fff14aa1ffffff305af1f8ca",
  "8dffffff7546cdfffffff04a83bf4391994781f676f7df8e8cffffffff02947ffee6ffffff5f1b975f0bf4",
  "g12/df9afcff939fffffff7f22eeff33bfff0b86ff8294ff138fdfdeddf88a88fffffff5139ff44fccff66",
  "eff222faf403f9f003a9fffffff012fff09a88fffffff18288f232aff00a8af133b9f00788f476dd9f8f88",
  "fffffff21f905c4fc4ffffff911f93142ff090ffa1ffffff5f5ff4ff9f91ffffff554fcff22faff04f8238",
  "cf92308f80dcdfdd9f8ec8fffffff80fd05e4fe45f46c57c46c71d56f09f16a1g13/8a7c0ffffff1d0788f",
  "ffffff80ef2380e90g120/98fa88fffffff4029fd446d5df46e5b22af29432f09042a1ffffffd432f0f88a",
  "f9ffffff910289b222aff0fa82fc2291b00398d656f59f8a8effffffff8ab07fc6c4dfc6c75fc382ffffff",
  "9f9fb1ffffff3fb2f2ff8284ffffffff8388ffffffff8afabf8a98ff83805fd7d5d88ac8fffffff88b98ff",
  "ffffffcfcd988a8adc8af8999bb9ffffff989af8f98a88ffffff998a88bbbbbff89a8eb88a98999ffbdcde",
  "fdg217/8fa8afffffffcfb9cfefefedffecfbffa8affffff99fbbfffffffb8fbf8fcffceffffff99fa88bb",
  "faaff8faaaf9ff99dfffccdcfedffaffaafffffff0269f5446c47f46c5f322a2140ff0baf6a3ffffff1016",
  "f0f08380ffffff134388baabaff40a8f3422901103845456f5bfbafaffffffff9ed87f77f65f76df1f12d2",
  "3f32fag12/1f1ff1ff92d0ffffffff52d8bfbaffff1ad33f32f21f13d05f57d59c8f98fffffff12f90545f",
  "d65f4fd5108f9a1f0ff0920ff1ffffff101ff1f98fb8ffffff33afbab33fbff00fd2744fdc100f905f5fd7",
  "988ae8fffffff002f05577d55f46c55446c69f02f4f88ae9fffffff012f0f19393ffffff110288b223aff1",
  "0a8f362ab23003845557d598aa88fffffff0c290d446c4ff4fc5d00283d402f09002a5fffffff012f0f4f6",
  "cffffffffd57ddf222aff00ac2b1029090f380d577d598ffccg12/5cf6ccfff6cd18f68a7cf6fcbcf2adg2",
  "4/19f2c8bef2affafaaf38f2d8ffffff5cf6ddg13/2139f7666effff6cf340f8f3402ffb222afffffffb05",
  "2fff88e8fffffff71228fbf22aff00a8f30429f32038f7456dg109/988e88fffffff00698544ec45f57d51",
  "226821406f09206afffffff1016f0f08f80ffffff110688b33ffff00e823117915007805456d5f8caf8fff",
  "ffffff2f2f446f5ff46fff20af2f402f0f002f7fffffff012f4fdd7f5fffffff32afaf2f2fff00ff2fff6f",
  "6f003f0f4f6f5988f8cffffffff22b2fc46ccdf46c5dcc6f69c02f0980ab1ffffff9a52f2f88680ffffff9",
  "90288bb73bff88fa2b8f3f0f80380dc56d5"]

/-- Packed bitset 1 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask1 : Nat := sunMask% [
  "998ecffffffff1029f5546cf5f56cf11238f1502fff102afffffff1112fff3828fffffff5566dffffffff1",
  "1a8f31029f11038f5557df9fca89fffffff1f3915546c75f46c51f468f3662fff142a1ffffff3052f1f8ca",
  "8dffffff7546cdfffffff04a833f4391114781f676f7df8e8cffffffff02947ff6e6ffffff5f13975f03f4",
  "g12/df9afcff939fffffff7f22eeff33bfff0b86ff0294ff138fdfdeddf88a88fffffff1139ff44fccff66",
  "eff222faf403f9f003a9fffffff012fff09288fffffff10288f232aff00a8af133b9f00788f476dd9f8f88",
  "fffffff21f90544fc4ffffff111f93142ff090ffa1ffffff5f5ff4ff9f91ffffff554fcff22faff04f8230",
  "4f92300f80dcdfdd9f8ec8fffffff80fd05e4fe45f46c57c46c71d16f09f16a1g13/8a7c0ffffff190788f",
  "ffffff80ef2380690g120/98fa88fffffff0029fd446d5df46e5b222f29432f09002a1ffffff9032f0f88a",
  "f9ffffff910289b222aff0fa82f02291b00390d656f59f8a8effffffff82b07fc6c45fc6c71f8382ffffff",
  "9f9fb1ffffff3fb2f2ff8284ffffffff8388ffffffff8afabf8a98ff83805fd7d5988ac8fffffff88b98ff",
  "ffffffcfcd988a8a9c8af8999bb9ffffff989af8f98a88ffffff998a88bbbbbff89a8eb88a98999ffbdcde",
  "fdg217/8fa8afffffff8fb9cfefefedffecfbffa8affffff99fbbfffffffb8fbf8fcffceffffff99fa88bb",
  "faaff8faaab9ff99dfffccdcfedffaffaafffffff0269f5446c47f46c53322a2140ff0b2f6a3ffffff1016",
  "f0f08380ffffff130388baabaff00a8f3022901103845456f5bfbafaffffffff9ed87f77f65f76df1f12d2",
  "3f32f2g12/1f1ff1ff92d0ffffffff12d8bfbaffff1ad33f32f21f13d05f57d5988f98fffffff12f90545f",
  "d65f4fd5100f921f0ff0920ff1ffffff101ff1f98fb8ffffff332fbab33fbff00fd2744fd4100f905f5fd7",
  "988ae8fffffff002f05577d55f46c55446c61f02f4f88ae9fffffff012f0f19393ffffff110288b223aff1",
  "0a8f3222b23003845557d598aa88fffffff00290d446c4ff4fc59002839402f09002a5fffffff012f0f4f6",
  "cffffffff557ddb222aff00ac2b1029090f380d577d598ffccg12/5cf6ccfff6cd18f68a7cf6fcb8f2adg2",
  "4/19f2c8baf2affafaaf38f2d8ffffff5cf6ddg13/2139f7666effff6cf300f8f3402ffb222afffffff301",
  "2fff88e8fffffff31228fbf22aff00a8f30429f32038f7456dg109/988e88fffffff006905446c45f57d51",
  "226821406f09206afffffff1016f0f08f80ffffff110688b33ffff00e823117911007805456d5f88af8fff",
  "ffffff2f2f446f5ff46fff202f2f402f0f002f7fffffff012f4f5d7f5fffffff322faf2f2fff00ff2fff6f",
  "6f003f0f4f6f5988f8cffffffff22b2fc46c4df46c5dc46f69c02f09802b1ffffff9a12f2f88680ffffff9",
  "90288bb73bff80fa2b8f3f0f80380dc56d5"]

/-- Packed bitset 2 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask2 : Nat := sunMask% [
  "g14/cg11/dfffffffffbfafffffcg11/9g17/eg11/dfffbfafffffffffdfffffffffddg11/dffffffdg11/",
  "bg27/9dg24/bfffdfbfff9g117/dg35/bffbff4feg15/bfbbffffffffafbeffffffffcffeffbfbffffffbg",
  "128/6g11/efffffffff7f7fffff7g29/7g11/eg133/dg17/dddg16/bdfffeg18/9g10/ebg11/eg10/99fff",
  "ffdffdfdfffffffffdff5ffffffdfdg15/dfdg17/bf9g12/bffffffffdfffff9fffffff91ffffffffdfddg",
  "11/dffffffffdg11/bffbffdg11/bfffffbfbbffffffffbfbbbfbfbfffffffbf9f9fffffffffdffdg220/e",
  "g12/cg60/bfffeg18/dg236/7ff7ffffff5f5g15/df5g11/9g15/7fbfbbbfffbfffdfffffdfffbfffbf5fd",
  "fffffdg35/2fffffdg17/bg11/ag11/cfffbfafffbg25/eff4fffffdff6fefffffffff2ff2ffffefffffff",
  "ff7fffffffdfffffffff7fffff3fffffeff6g10/91ffffddffffeg71/eebfffbfffffffbg31/5g29/6feg1",
  "5/bf9fffffffff2fefffffffffcg17/dg175/bg11/bg17/9f7fff9f5fffdg111/dg19/dfffffeg47/bfbff",
  "fbfffdfffbfffffffffdfffdfdf"]

/-- Packed bitset 3 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask3 : Nat := sunMask% [
  "g90/bg11/dg101/bg160/bg59/bg150/7g183/dg17/dddg16/bg58/d9g10/dg12/5ffffffdg39/dg12/bg2",
  "2/d5g10/ddg11/dg23/bg23/bg24/bfffdg12/dg220/eg12/eg64/eg18/dg294/7ffffbg24/7g95/bfffff",
  "bg28/4fffffdg17/3ffffeg17/dg35/d1ffffdfffffeg72/eg76/eg17/dg251/df5fffdg131/dg77/dffff",
  "fdf"]

/-- Packed bitset 4 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask4 : Nat := sunMask% [
  "g198/bg166/bg22/bbg28/bg147/eg11/7fffff7g41/eg133/dg17/dddg40/dg35/dffffffffdfdfffffff",
  "ffdff5ffffffdfdg37/9g12/bg22/d5ffffffffdfddg11/dg23/bg22/bbg24/bfdf9fffffffffdffdg233/",
  "cg60/bfffeg18/dg299/bbfffbg27/dg83/efffffeg32/4fffffdff6g14/7ffffefffffffff7g17/7fffff",
  "7fffffeg13/d5ffffddffffeg72/effffbg39/5g29/6feg17/9g39/dg175/bg29/9fffffffdfffdg191/bf",
  "ffffffbfffffffffdfffdfdf"]

/-- Packed bitset 5 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask5 : Nat := sunMask% [
  "g90/bg11/dg262/bffffeg205/7g183/dg17/dfdg16/bdg33/eg23/d9g10/dg12/5ffffffdg17/dg21/dg1",
  "2/bg22/d5g431/dg239/7g84/7g95/bfffffbg28/4g23/2ffffeg17/dg35/d1ffffdfffffeg71/eebg11/b",
  "g81/dg245/dfffffff5fffdg131/dg55/bg21/dfffffdf"]

/-- Packed bitset 6 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask6 : Nat := sunMask% [
  "g112/ddg18/dg11/bg28/dg24/bfffdfbfff9g156/bff4feg17/bbffffffffeffeg23/bg334/dg17/dddg1",
  "6/bdg33/ebg11/eg11/9ffffffffdfdfffffffffdff5ffffffdfdg15/dfdg19/9g12/bg22/91g334/eg12/",
  "eg64/eg18/dg239/7ffffffdfdg15/dfdg29/bfbfbfffbfffdfffffdfffffffffdfdfffffdg35/3fffffdg",
  "17/bg11/bg11/cfffffefffbg25/eff4fffffdff6fefffffffff6ff6ffffefffffffff7fffffffdfffffff",
  "ff7fffff7fffffeff7g10/91ffffdfffffeg71/eeffffbg39/5g29/efeg15/bfdfffffffff2fefffffffff",
  "dg17/dg205/9fffffbfffffdg137/eg49/bfffbfffdg13/dfffdfdf"]

/-- Packed bitset 7 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask7 : Nat := sunMask% [
  "g112/9dg18/dg40/dg10/ddg16/bg126/ag35/bffffeg17/bbg11/effffag11/bfffffeeg128/7g11/efff",
  "ff7fffff7fffff7g29/6g11/eg133/9g17/dfdg17/dfffeg25/dfff8g33/dfdfffffffff9ff0ffffdddfcf",
  "ffdfcff6ffffffdfdg17/bf95ffffffff8ffbg14/afbeffcfe4fffff7ffdfddg11/9g20/bffbffdg17/bfb",
  "bffffffbfbf99bfbfbfffffffbfbfbfffffffffdg236/cg12/bg11/dg35/bfffeg18/cg119/ag11/8fffff",
  "fdfffffbffff6bffffag23/3g12/bg11/bffffeffffffdffff5ffdfbaffffffffbff2ffffffdfcfff9f8ff",
  "edfaffadfdg17/bffbffffffbfafbabfffbfffeffeg12/dffff7ffdg11/9g11/cfffdfcfffffafffffcg17",
  "/bg23/efffffefffffdfffdfdfffffff9bg11/2ffffffff6fcfff2fffdffff6dfffeg27/7fdfff3fffffef",
  "ffbfaffeffffe6ffffdfffffeeg29/efffffeg34/eeffffag39/1g13/dfff3g11/6feg15/bf9fffffffff3",
  "fdfff2fag21/5g115/bbffffffffbffbffffffdfdfdfffbff7dfbffbffdg17/bf9bg26/bfbffffff7dfffd",
  "7g136/cfffcg11/dg19/9fffffffffcf9fbfffbfffefffbfffffffcfffffdfdf"]

/-- Packed bitset 8 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask8 : Nat := sunMask% [
  "g112/9dg18/dg69/bg162/bffffeg17/bbg11/eg16/bg147/eg11/7fffff7g41/eg133/dg19/dg21/eg65/",
  "dg12/7ffffffdg39/9g27/bffffffff5ffffffffdfddg32/bffbg22/bbg24/bfbfbfffffffffdg236/eg64",
  "/eg18/dg332/dg35/bg47/efffffeg19/bg12/6ffffffff6g19/eg27/7fffff3fffffeg14/7ffffdfffffe",
  "g77/bg69/6feg17/9g15/7fag21/dg115/bg36/bg22/bg29/bffffff7dfffdg191/bfffefffbg13/dfdf"]

/-- Packed bitset 9 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask9 : Nat := sunMask% [
  "g112/9dg18/dg69/bg167/eg17/bg29/bfffffeg201/eg133/dg19/dg21/eg65/dfffffffffbff2ffffffd",
  "feg37/95ffffffffeg17/afbeffffe4fffff7ffdfddg11/bg20/bg25/bbg28/bfffffffffdg236/eg64/eg",
  "18/cg119/bg11/ag18/bffffeg23/bg29/effffffdffffdg220/9bg11/2ffffffff6g19/eg33/7fffffeff",
  "fffafffffffe6ffffdfffffeg72/effffbg105/7fag157/dg39/9g36/7g196/bfffeg17/dfdf"]

/-- Packed bitset 10 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask10 : Nat := sunMask% [
  "g112/9dg18/dg40/dg28/bg185/bg12/eg16/bg135/7g11/eg11/7fffff7g29/7g11/eg133/9g17/dfdg17",
  "/dg33/eg33/dfdfffffffffdff5ffffdfdfdfffdg11/dfdg17/bf9fffffffffbffbg14/bffffffff5fffff",
  "fffdfddg11/dg26/dg59/dg236/cg64/eg18/dg239/7ffffffdfdfffdfffffdfbffbdfdg29/bfbbbfffbg1",
  "9/dfffffffdg35/efffffdg41/efffffeg19/bg12/6ffffffff6fefff6fffdffff6g38/7fffffefffffeff",
  "ffffff7ffffdfffffeg36/eg40/bg39/5g29/7g17/bfdfffffffff3fffffffeg21/5g135/dg16/bg20/bfb",
  "bg26/bfbffffff7ffffdg137/efffeg43/bfbfffbfffefffbg13/dfdf"]

/-- Packed bitset 11 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask11 : Nat := sunMask% [
  "g112/bg19/dg40/dg11/dg184/eg17/bg17/ag207/eg11/eg133/dg19/dg21/eg25/dfffcg35/dg19/dfff",
  "ffdfefffffffffdg19/bf9fffffffffeg23/efefffffffffdffdg38/dg59/dg236/eg12/bg11/dg39/eg18",
  "/cg224/dffbg11/7g14/8ffeffbffbg32/effeffffbfffeffeg130/bbg11/eg10/efff6g13/eg33/7fffff",
  "eg13/e6g10/eeg29/efffffeg40/bg39/7g59/7fffff6feg157/dfffdfffbff7dfffffffdg17/bf9g36/7g",
  "142/cfffcg11/dg29/cfdfffffbfffeg11/cfffffdfdf"]

/-- Packed bitset 12 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask12 : Nat := sunMask% [
  "g13/7g10/5fffff7fffff3g53/bfffff73ffff57ffffffffdffffffff5fffdffffdf5fffddffffff37ffff",
  "ffffbdg11/9g16/ddg12/bfffffbdff99f7g125/5ffdff5ffdffffffff7fffff5fffbffffbbfffffff9fff",
  "fffffdcg10/8cfbfffffffffafbfffff1fffff5ffddg132/7fffff7fffff3fffffbfffbg44/bffbg121/dd",
  "ffdg14/dffdfdfffedg11/adffffdg11/9g16/cdg11/afffffff9ff99fffffdffffdg19/dfffff5g11/dff",
  "fbbg16/dg11/9bg11/bg347/eg11/cg10/eg13/bg12/bfffag29/ag11/ddg21/dfffffdfffffddffffff3f",
  "fffabfffbbg11/8ffffdcg10/babg11/bfffdf3fffbdfffffdg125/effffffdfffddddg10/9ffff9ffffff",
  "f9fff9g16/bfbg12/dffdf7dffdddfffdfdg12/7fffff7g10/57g23/bg34/bfffffbbg15/efffffff5ffdc",
  "ffffeffffffdf5fffff5fffag17/cffffdg11/ddg11/afbff9ff1ff99f5ffdfffffeeg40/bg31/bg11/bbg",
  "29/7ffdff7g22/bg12/bffffffffdg11/dg14/bg11/7g113/dfffdfffffff7g10/5ffffdf7ffff7ffffbg1",
  "3/9fff9g16/ddg11/bf9ff9f73ffbb75ffddfdg17/5g11/7fffff5g17/9g23/bg17/3g27/effffcg13/bff",
  "ffabfffbbg11/bg17/abg10/ag10/9bffffdf"]

/-- Packed bitset 13 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask13 : Nat := sunMask% [
  "g13/7g10/dg11/bg53/bffffff7ffffd7g233/dg27/bg37/bg11/bg11/dfffdg132/7g11/7g203/dg16/ad",
  "g16/bg41/9g30/dfffffdg11/dg34/bg371/dg37/bfffbg41/ddg251/ddg10/dg12/9fffbg42/dg95/bfff",
  "ffbg28/cg23/ag59/9g11/eg72/bg11/bbg233/dfffdfffffff7g27/bg13/9fffbg37/bfffb75fffdg149/",
  "bg17/bg17/bbg29/"]

/-- Packed bitset 14 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask14 : Nat := sunMask% [
  "g112/dg19/dg11/bg22/dg16/ddg18/bdff9g128/7fffff7g11/7fffff7g17/dg20/bffbg356/dg17/dfdf",
  "ffeg12/adg16/dg16/cdg11/efffffffdfff9fffffdffffdg19/dfffffdg11/dg21/dg12/bg371/cg71/eg",
  "11/dg246/dfffffddg10/dg12/dg20/bg19/7fffffdg18/7fffff7g76/bg123/eeg115/7ffdff7g44/dg15",
  "2/dfffdfffffff7g10/5ffffff7g23/dfffdg36/73ffbb7dffddg130/dg55/bg21/dfffffdf"]

/-- Packed bitset 15 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask15 : Nat := sunMask% [
  "g36/bg328/bg198/7g11/3fffffbg214/ag47/bg492/bg12/bg33/bg438/bg124/eg575/eg66/"]

/-- Packed bitset 16 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask16 : Nat := sunMask% [
  "g36/bg130/bg197/bg34/eg163/7fffff7fffffbg220/ag17/bg16/eg61/7g406/eg11/eg41/ag84/bffff",
  "bg35/eg216/bg17/7g24/7fffff7g10/77g189/eg72/bg304/bg67/7g11/7fffff7g41/bg45/eg41/bg17/",
  "eg30/"]

/-- Packed bitset 17 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask17 : Nat := sunMask% [
  "g108/9fcf8bfffffffdffdfdffeffdfeecfffffffbeebfff9fbbfffffffbddff9ffcbbdffffffffdecdfff",
  "ffffffabfffffffbdcfffffffffdfeg15/7ffeffffffff5f1bff5f1bg14/df9bg16/22ffff33fffffbg10/",
  "13ffdfdfffffcf8cfffffff5d7dff6g11/222fef403fdf667fffffffff513ffff9a9cffffffff82fcf232g",
  "15/c0ffcffffffffdf99fffffff75fdd5fffdfffffff991fff153ff991ffbfffffff7ffffdff9f99g13/bb",
  "fffffffbfffffff3f9fd9dddfdd9fdfd9fffffffc4fd45effff5f4edf7fdef7bd57f09f16bg15/a7d0ffff",
  "ffff0ff8ffffffffbefeg126/dcff8ffffffff656dff6f6dfdfd6eff63affd533fff456ffffffffd733fff",
  "f9ag10/5fcg10/bbffffffffc13fff75fffdfcfdfffffffffcff5fffecfdfdfff5fcff7ffffff9f9ffffff",
  "fff3fbbf3ff8a95ffffffff8ff9g20/8f895fdffdg325/cffeafffffffefffcg15/afeffffffd9fbffffff",
  "fffdfbf9g15/af8fffefffffafeg10/ecddffffffffbaffffffffefdfdfffdfff4fffff2fff1ffff0bfffb",
  "fffffff3f3ff7ff9f90ffffffffcf9abfbfffffbfbfffffff3fffb45f5ffdg108/9ccff9fffffff5eff4de",
  "ffdfdfcfff108ffe5f9ff3929fffffffff15fff1g14/afbfbbffffffbffeffffff3dff945fffdfdceffdff",
  "fffff4cef457f7ff5ff6ff5456f6df47f6fddefffffffff557f5ffdff7ffffffff57fdfefffffffeffffff",
  "fffccffcdddffdg108/bfffeeg12/7ff6fffff7fffff7ff7ff7fefff6g29/3fbbff2fffffabg13/7ff7g15",
  "/677fff6f6effffffffeag22/7f3ffffeeg10/22efffbeffffbafffffffffe2beff777g110/9ccff9fffff",
  "ffc46dcfefeef5f57ff3226f61527ff9206bfffffff9f9ff9ff8f9affffffff26fab33fffffffbfffffff7",
  "e47a075ffddfccg14/effffffff4ffff20ff6f5dff7f10g11/1ff5ffdff5ffffffff2ffef2ffffffbffeff",
  "fffffc0ff4fffffdg14/6ff6fff7ffff76cfdec6f69ff3f29a4abfffffffdf57f7g14/468abb73ffffffbe",
  "fffffffe4f82df57df"]

/-- Packed bitset 18 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask18 : Nat := sunMask% [
  "g112/9g11/dfffffffdg11/bg18/dfffdfffffdg10/ddg19/dg131/7fffff7g11/7fffff5g17/dg21/ef7g",
  "150/7g15/7fffffff7fffff7g29/7g145/9g17/dfdfffeg47/cg20/dg12/dfdfffffffffdffdffffffdfdf",
  "ff5fdfffffffffdfdg17/dfddffffffff9ff9g358/eg12/cg83/dg32/4fffffffff1g28/dffffffffcfffb",
  "fbg15/7ffffdff5ffdg109/ddg11/effeffffffdfcfff55cfffffffffdfdg10/5g18/afbfbbg17/dffffdf",
  "fffffdg11/7fffff7g18/5fffffdg17/dg11/dg22/ddg121/eeg35/eg79/77ffff7ffefffffffffag22/7g",
  "18/2feg26/77g112/dfffdffffffff7fffffffff5f7ffff73fff5f7fffff7g29/7ffbg18/7f7fff7dffddg",
  "134/7fcfffcg11/5g29/4fffbf7g17/5fdfff5fdf"]

/-- Packed bitset 19 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask19 : Nat := sunMask% [
  "g108/9fffbg60/dg11/dg169/bfffffdg26/bg151/9fdff9g11/eg14/dfffbffffadg19/bfd9ffffffff8f",
  "f9g11/eg126/ddff9g27/bfffddbffffddg17/9g11/dfcg33/cfdfffffffffeg15/dfcfffffffffdg19/9f",
  "9fffffffff8g23/cfffdfdg344/eg24/dg58/cg42/9ffffbg20/9ffbffffffffcffbbfbg23/dg111/9ddff",
  "bffffffffeg15/998fffdfbffbg32/afbfbbfffffffffeg12/dg225/eeg35/eg140/efeg21/eg149/bfffd",
  "fbfffffdg17/9f9bg35/dg146/cg11/dg29/cfffbbg24/dfff"]

/-- Packed bitset 20 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask20 : Nat := sunMask% [
  "g167/bg84/7f7g35/6g71/bfffff7g11/3g23/3g17/6g117/bg17/7g17/bffffbg178/bg14/7g17/7bg17/",
  "bg19/eg26/7g78/bffbg358/eeg11/eg41/bg29/eg32/eg21/3ffffbg14/3ffffffffeffffffffefbaffbf",
  "ffffbfffffffff7g174/7g18/bfbfbbffffffbfffffffff7g24/7fffef7g21/eg13/77g41/eg117/bffffe",
  "g35/eg36/bg245/bfeg11/effeffffeg13/bfeg17/bffbg14/affabfbg17/efeg44/7g18/bg17/bffff3ff",
  "ffffbg129/"]

/-- Packed bitset 21 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask21 : Nat := sunMask% [
  "g108/9fffbbg12/dg36/dfffffffffdg11/dg32/eg29/bfffffbg41/bg31/8g59/dg151/9fdff9g10/ddg1",
  "4/dfffbdfff9dg21/ddffffffff9g11/bg129/dfff9fffffffffdfdffeffdffffffffebfffdfbfffffdfff",
  "ffffffdfffffffdg11/dfcg21/dfffffdfffdfdfdfffffffffdfffffffdg19/dg19/dfdfffffffffbg27/d",
  "fdg328/dffeag11/cg37/dfffdg17/9g23/cfdg36/afffbffffdg23/cffffffffcffaffbfffffbg14/cffd",
  "ffdg108/9fdff9ffffffffeffffeffdfffffffdacfffdfbg15/dg19/afbfffffffffbg14/cdfffdg221/ee",
  "g35/eg35/bg246/9fcff9ffffffffdfdcffffeg13/bfbfffdfdg29/affabfbg17/eg10/dcg28/e8ffffdff",
  "ffffdg11/dfffffdg16/effffffbg11/eg23/eg15/deg10/dfdfffffffffdg19/cfffbg23/dfdfff"]

/-- Packed bitset 22 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask22 : Nat := sunMask% [
  "g108/99f9bbfdfff999f9b9ddfdfdffffffd9f9f9d9f9bdffffff99f9b99dfffb99f9f9fdfdffddfdfdbbf",
  "bbbg12/99f9bd99f9b9aaaaaaaffbfaaaefaaeeefefffffffaaaeaaaaaaaeaefaffeafbaaaeaaaeaeaaaab",
  "aaaaabbbbaaaeabaabaabfefffffffaebaeaaaeba8888ff8df8ff88888fcfcdcfffffffaaeaaf88a88fccc",
  "cff98998f8c888f98888faaaaaf9889ff8caa8fbaaafffffffff8c88faff89f888888fdfff8888888ceedc",
  "cffffff888888c8a88f9d99bffcddcc8c88c8a8888888888affffff88aa88bafafaffffff88c98dc898989",
  "99d99bffffadcfcccfccdfcffffff989c8898bc8c9f8caf9a9d889d9ff998ac89988c8a9a8d9fffffffbaa",
  "efag14/afbafdffccffffffd98888ddcdccffffffd988c8ddeccfffeaaff999f8dd8888d98888fffffffba",
  "baed9aaf8fbaafaffffffd9c8bcd98f9898f88fadf8ff889f8ffddddfffffff88988f99b99fecdceff8998",
  "f8f988ff89c8ffc988f98998f88ba8fbafaffffffff88d8ff88989ffceedcffffff88aaa8ccefccffffff8",
  "8ab8888afff8caaaf88fb888caa88a8be8898aa8af8af89g19/9ea8c99bbf98888a88df8f888a8a8ccdded",
  "g12/c8a8ac9d9bff8899a88c88ab88aca88888fb9889a898aaa8baaafag12/8acaf9cccccfcffcffefefef",
  "fccdcfffffffccfccfcffccfccccefffddcfcecccfcccccfcfcccfdccdcfceeecffeefffffffffeeeeefcc",
  "ccdff9f8888ff8f889fca8cdfdccffffffc9f8c88ff88c8df8afabfbaf8df8888ff88889f8aa9fffa889fa",
  "89bffafafffffffffaee89f898888f88bffafeceeeccg12/a88f88ffffff8c88afa899888c9888ccccccaf",
  "aafa99999988ea8fbbbbfbffffff9ac88cf88cf8ffffff8df8fa8a88ffcccdfeffffff8888ff88b8fe8ef8",
  "fff89bfaafaafaf888faf8f8fa9889fa88aafafeaafaffffff88f8fe9a8afa898ff8adf8fa8988f8ddfdfd",
  "ffffff8d89f889a8fcfd89ffa999f8ddccfdf988f889c8fed989f8abaef8fbaafafffffffbeafe8d8ff888",
  "88889df8fa8888a9fcddceffffff98888899b99d8cb8af88998c8cf888c88888988c8a98898898ee89baaa",
  "faffffff89c88cc8f998g108/999f9bffffff999bbfdddfffffffff9f9b9bddffdf9f9bbf999b9f9d9b9ff",
  "9fb9b999b9b999b9bddffdfbbbbfbffffffb9db9ff99b9bfabfaeaffafffabfaaeeffeeffffffbabeaaaab",
  "affeefeefeabbeag12/aafaaabafbaafabeaababafaffffffaafaaeg114/888989affbfa898998cccdccff",
  "ffffa889a8g12/c899888c89c89d999bffffffb8f98899bb99bffbfaffffff88e98f888d98fffffffff8fa",
  "cfdccecfcdceffffff8f8f8acfecce8fc8af9f998a8f88fa8f888f8ff88abfabaa8fbabaffaafeffffff8f",
  "f88e8f8f9a88c8888dfcf8ffffffcfcfccffffff88888888a88c8c88af88f9f88c8f8ecccccc8888aabae9",
  "88b8aaf8babafaffffff88c88cg12/affffaaeebeaeeefeeffffffeeefeebbfbbfaeebafeeffeeeeefeeaa",
  "ffaaabebaafaebaaaaebaabfeffaffffffaaeffeaaebba"]

/-- Packed bitset 23 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask23 : Nat := sunMask% [
  "g108/99f9bbfdfff999f9b9ddfdfdffffff99f9f999f9bdffffff99f9b99dfffb99f9f9fdfdffddfdfdbbf",
  "bbbg12/99f9bd99f9b9aaaaaaaffbfaaaafaaeeefefffffffaaaeaaaaaaaeaefaffaafbaaaeaaaeaaaaaab",
  "aaaaabbbbaaaaabaabaabfefffffffaebaeaaaeba8888ff8df8ff88888fcfcdcfffffffaaaaaf88a88fccc",
  "cff98998f8c888f98888faaaaaf9889ff88aa8fbaaafffffffff8c88faff89f888888fdfff8888888ceedc",
  "cffffff88888888a88f9d99bffcddcc8c88c8a8888888888affffff88aa88bafafaffffff88c98d8898989",
  "99d99bffffadcfcccfccdfcffffff989c8898bc8c9f8caf9a9d889d9ff998ac89988c8a9a8d9fffffffbaa",
  "efag14/afbafdffccffffffd98888ddcdccffffffd988c8ddeccfffaaaff999f8dd8888d98888fffffffba",
  "baed9aaf8fbaafaffffffd9c8bcd98f9898f88fadf8ff889f8ffddddfffffff88988f99b99fecdceff8998",
  "f8f988ff89c8ff8988f98998f88ba8fbafaffffffff88d8ff88989ffceedcffffff88aaa8ccefccffffff8",
  "8ab8888afff8caaaf88bb888caa88a8be8898aa8af8af89g19/9ea8c99bbf98888a88df8f888a8a8ccdded",
  "g12/88a8ac9d9bff8899a88c88ab88aca88888fb9889a898aaa8baaafag12/8acaf9cccccfcffcffefefef",
  "fccdcfffffffccfccfcffccfccccefffddcfcecccfcccccfcfcccfdccdcfceeecffeefffffffffeeeeefcc",
  "ccdff9f8888ff8f889fca8cdfdccffffff89f8c88bf88c8df8afabfbaf8df8888ff88889f8aa9fffa889fa",
  "89bffafafffffffbfaee89f898888f88bffafeceeeccg12/a88f88ffffff8c88afa899888c9888ccccccaf",
  "aafa99999988aa8fbbbbfbffffff9ac88cf88cf8ffffff8df8fa8a88ffcccdfeffffff8888ff88b8fe8ef8",
  "fff89bfaafaafaf888faf8f8fa9889fa88aafabaaafaffffff88f8fe9a8afa898ff8adf8fa8988f8ddfdfd",
  "ffffff8989f889a8fcfd89ffa999f8ddccfdf988f88988fe9989f8abaef8bbaafafffffffbeafe898ff888",
  "88889df8fa8888a9fcddceffffff98888899b99d8cb8af88998c8cf888888888988c8a98898898ee89baaa",
  "faffffff89c88c88f998g108/999f9bffffff999bbfdddfffffffff9f9b9bddffdf9f9bbf999b9f9d9b9ff",
  "9fb9b999b9b999b9bddffdfbbbbfbffffffb9db9ff99b9bfabfaeaffafffabfaaeeffeeffffffbabeaaaab",
  "affeefeefaabbeag12/aabaaababbaafabeaababafaffffffaafaaeg114/888989affbfa898998cccdccff",
  "ffffa889a8g12/8899888c89c899999bffffffb8f98899bb99bffbfaffffff88e98f888d98fffffffff8fa",
  "cfdccecfcdceffffff8f8f8acfecce8f88af9f998a8f88fa8f888f8ff88abfabaa8fbabaffaafeffffff8f",
  "f88e8f8f9a8888888dfcf8ffffffcfcfccffffff88888888a88c8c88af88f9f88c8f8ecccccc8888aabaa9",
  "88b8aaf8babafaffffff88c88cg12/affffaaaebeaeeefeeffffffeeefeebbfbbfaeebafeeffeeeeefeeaa",
  "ffaaabebaafaebaaaaebaabfeffaffffffaaeffeaaebba"]

/-- Packed bitset 24 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask24 : Nat := sunMask% [
  "g111/bbfffffffbffbbg13/dffdfffffbbfffffffbfffbg19/dffffdg150/bfffbg13/bfffffbfffafdfff",
  "ffbfffafffffffbfffbfffffefdfffffffff8g17/efffffdfffcef8ffffffbfbaaag12/bfbfbbg16/eefff",
  "fffbf9b99fffeeeg15/efeffffffffcfedffbbf9ffdff9g11/eg14/9f9affffbeffbeffffbfbeffffffffb",
  "ffbffffffffcg11/aefeg64/bg15/bfbbg36/dfdfddfffccg11/eg16/eg10/dfeg15/dddffffeefdfdfcg2",
  "2/cg10/eedeffffffbfbaaag12/dffb8effffff9fbfefbffbeeffffffbfbf99ffffffffeffdg20/efecdfb",
  "bf9ffccecg32/abafbf9bffffbbafffffffffbfbbffffffffcfefffffffffabfeg12/bfdbf9ffdddg11/eg",
  "16/ccfffffefffcfeg15/dddffffeffffdfdfffffdfffeg11/eeefffdfdg114/8g10/eeg12/bfffabfffff",
  "f9ff8afbffbbg19/dfffddfffe8ffffbg11/eecfffdf9g110/affaffffffbfbefag12/bfbbfaffffffff9f",
  "ffffbbfeffffffff99f9fffffefffffffffeffffaafeg12/9f9ff9fff8aefffffffffaabg15/dbafffbfff",
  "ff8fffffbaefffffffffdfbg10/eefffffffffafefffffffffceffff9bbg110/bfbbfffffffffbbg15/bb9",
  "fffffffdfbbbfbfbbbg19/dfffdg28/b9fffbfeeffffffffbfaag15/eaafffffffffeffffbfeeg16/eefff",
  "ffffffeafffbeg11/eeeg116/efeg27/dfeg17/efffffffffdddg11/cg21/edffffdddg31/bfffaaffefff",
  "bfc9afbffbaeffffffffd99g22/bg11/dg128/bffbg23/bffffebg28/eg11/eg11/efffbffbff"]

/-- Packed bitset 25 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask25 : Nat := sunMask% [
  "g185/dg210/dfffffffffeg17/eg201/eg175/eg25/dfdfcg35/dfffffffffbffag28/eg17/d9ffffffffe",
  "g25/ecdffffdg38/bg26/bg38/dg236/eg64/cg17/eeg131/ag47/9g46/eg12/bg47/bg10/eeg11/eg10/e",
  "g120/bg106/eg95/eeg118/eg59/dg11/cg95/dg225/eg11/eg21/"]

/-- Packed bitset 26 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask26 : Nat := sunMask% [
  "g123/bg17/dfffffbg37/dg186/bg61/cg27/bffffbg29/dg32/effffffbffffdg29/dg53/eg203/dg35/e",
  "g11/bbg17/bg14/bg25/eg29/bbg40/bg26/bffffffffeg11/eg15/bffffbffddg29/dg29/dg182/bffffb",
  "g12/bg58/bg141/bg17/bg11/9f9g41/bg15/bg17/dg17/bg11/dg23/bg11/dg164/bfbg59/bg47/bg167/",
  "eg60/dg34/edg38/bffffbffefffffefffbg14/dg23/bg11/dg131/bg23/bg34/eg11/eg15/bffbff"]

/-- Packed bitset 27 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask27 : Nat := sunMask% [
  "g111/bbg10/bg14/dffffffffbg37/dg180/dg21/bfffffffdfffffffffbg135/dffdg26/dfdg10/eg28/c",
  "g11/eg133/dg28/eg12/eg25/dfdfcg33/efdg10/eg14/dffb8fffffffdg21/9fffffffffeg23/efffdg49",
  "/dg59/dg249/bfffabffffffdg38/eag18/dfffffdg113/bg24/bffbfbg27/bf9g36/dffffdfffbbg10/ag",
  "18/bbfffbfffffeg172/bfbbg26/bfbg77/eg28/eabg45/eag275/bbffffffffdg19/9g190/bffffeg29/e",
  "g11/eg11/efffffffff"]

/-- Packed bitset 28 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask28 : Nat := sunMask% [
  "g111/bbg10/bbg16/dfffffbg37/dg180/dg27/efdfffffffffdg27/dffdffffffbfbbbg81/dffdfffbfbf",
  "fdffdg26/dfdg10/effffbfbfffffffffbffbffffffffcg11/ag83/bfbbg45/dg12/eg16/eg12/eg15/ddd",
  "ffffeffdfdfcg22/dg10/eg12/eeg13/dfffcfffffffdfffefbg13/bf9fffffffffeg29/bbg40/bfffffdg",
  "19/bbffffffffefefffffffffag24/ddg11/eg16/ccg11/eg16/ddffffeg12/dg138/dg10/eg17/effffff",
  "fdffdffbffbbg19/dffffdfffe9g18/dfffffbg110/bg41/dffffffbg10/dbf9g36/bfbffbg15/ag17/dg1",
  "1/cfffffbbg10/dg12/eg10/ag11/dfffffbbbg123/bg32/bfbbg53/bffffbfefffffffffbfeg16/eeg35/",
  "eg10/ebfffbeg162/eg27/dddg33/edg52/cdefffffbfffffffffd99g22/bg11/dg131/bg23/bffffeg29/",
  "eg11/eg15/bffbff"]

/-- Packed bitset 29 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask29 : Nat := sunMask% [
  "g111/bbg10/bg17/dfffffbg37/dfffbfbg180/bg11/bfffffeg11/afffffbg23/bfddbfffffffaffbg16/",
  "ddg10/dfffffddg17/9bfffffffafffffbg14/dfffffbffff9g29/dfffffbfffffafbfffbfbfffffffffae",
  "ffff9g17/ag17/afbg45/efbfff9dfeffffffff8dfbffffffffeffefffefeffeefefffffffffeffffeffef",
  "ffcffffffffeg20/cg10/dfffffdg11/dcfffffcffffdg12/effffffffefdcffefffffffeeffffffffbfbb",
  "g22/afffffffffag11/bfbfffbfbbbfffeg71/bfbfbf9fffffddfdffffffffeefbaf9cfbffcfffffffffbf",
  "ag15/afeefbffdcg29/cg28/ddffffdcg29/efffffeg110/bg11/effffeg30/bff9bg25/bffabfbg14/eff",
  "fffffag108/bf9g32/eg14/9g11/dff9ffdfffffffffaffffeg18/bfbffag15/ag17/dffffffbg10/dbg10",
  "/cfffffeg17/bg11/dfffffbg152/bfbfffbfbg15/bfbffbg12/bg22/bffbfbfffffffffbffag15/efeffb",
  "g11/bffeg17/efffffffffebaffbefeffffffeffeg166/ddg10/ddg13/eg11/effffffffedg20/effefeg2",
  "6/cfbfbfddbeffffffbfd9ffaff8bfffffffaffabafffbffffffffeffdffffffffbffbbg30/effbbbfbfaf",
  "bg13/efeeffafbfbafffffebffafabffaffffffffeffeg23/bfag17/efffbbfffefbg27/efffaffbbaffef",
  "feg12/afebbe"]

/-- Packed bitset 30 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask30 : Nat := sunMask% [
  "g123/bg23/bg37/dfffffbg180/bg11/bg59/eg37/dg59/dg29/dfffffbfffffafffffbfbfffffffffbfff",
  "ffdg17/ag17/bfbg47/bg18/bg45/dffffffffeg50/dfffffdg26/effdg10/eg11/bg23/afffffffffbg25",
  "/eg71/bfbfbf9fffffddg13/bffdfffffcfffffffffbfag15/bffffbffddg29/dg29/dffffddg158/eg38/",
  "dg30/bfbg22/bg110/bg47/9g14/bg38/bffbg51/dbg34/bg11/dg158/bfbfffbfbg33/bg22/bffbg47/bg",
  "31/bfffbg179/ddg11/dg34/edg52/cfbfbfddbfffffffbffdfffffdg17/bffffffffeffdg11/bbg33/bbb",
  "g42/bg39/bg23/bffffeg29/eg11/eg15/bffbff"]

/-- Packed bitset 31 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask31 : Nat := sunMask% [
  "g123/bg23/bg37/dfffffbg180/bg11/bg17/ag107/eg31/9g29/dfffffbfffffafbfffffbfffffffffbg4",
  "1/afbg47/bg157/efffffefffffffefffffffffbfbg23/afffffffffeg25/eg71/bfbfbf9fffffdg14/bff",
  "ffffffcg11/eg15/afeffbg62/dg170/eg60/bfffffbg22/ag110/bg47/dg14/bg38/bffag40/bg46/bg17",
  "0/bfbfffbg35/bg22/bffbg79/bfffbg179/dg11/dg26/effffffffeg53/cfbfffdfbfffffffffdg15/eff",
  "fbag12/eg14/bbg33/bbbg42/afffbg35/bfag21/bbfffffbg27/efffafffbfffeffeg12/efeffe"]

/-- Packed bitset 32 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask32 : Nat := sunMask% [
  "g123/bg17/dfffffbg37/dfffbfbg180/bg11/bg50/dbfffffffbffbg68/bg25/dg29/dfffffbfffffafbf",
  "ffbfbfffffffffbfffffbg35/bfbg47/bg15/bg78/cg29/dg32/effcg10/eeg34/ag21/bfbfffffbbbfffe",
  "g71/bfbfbf9g20/bffbffbffcfffffffffbfag15/bfffffffddg29/cg28/dg234/bbg16/efffffffbg110/",
  "bg59/dff9g38/bffbg15/bg17/dg29/dg23/bg11/dg160/bfffbfbg17/bffbg12/bg25/bg11/bg18/eg47/",
  "ebbffbeg190/ddg34/edg52/cfbfbfffbfffffffffddfffffbbfffffffaffbfbfffbffffffffeffdg11/bb",
  "g33/bbbg27/bfbbffffffbffffbbffaffffffffeffeg23/bg23/bg34/eg11/eg15/bffbff"]

/-- Packed bitset 33 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask33 : Nat := sunMask% [
  "g123/bg23/bg41/bg182/bg11/bg51/bfffffffbg65/afffffbg25/dg29/dg11/afbfffbfbg10/eg40/afb",
  "g45/efffff9g11/8g11/effffffeffffeeg11/effffeg66/eg32/effeffefffffffeeg34/afffffffffeg1",
  "1/bfbg11/eg71/bfbfbf9fffffdg11/eg11/cg11/eg15/afeg300/bg17/eg118/9g47/dg11/dg41/bg43/b",
  "g22/eg23/bg170/bfbfffbfbg33/bg25/bfbfffffffffbg66/ebfffbeg11/eg166/dg11/dg35/eg24/eg34",
  "/dfbfffffffffdg15/effebg13/eg49/bbbg19/efeeg17/afffffag11/eg23/bg23/bg34/eg11/eg15/efe",
  "fff"]

/-- Packed bitset 34 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask34 : Nat := sunMask% [
  "g108/99f9bbfdfffd9df9bfdg11/d9f9fbfbfbg20/9ff9f9fffffffdfdfdbffbfbg12/bffbffffffffbfeb",
  "g26/bfeeffbfebg11/bg14/bfeaffbfffffbffbg17/bffffffff9b89ffdffdff9f99dffffdg14/baa9ffdf",
  "cdffbbfbbfffffff9f889fbaaaaf9f89g22/cfffffffffb99999ffffffbf999dfffddfffffffb99999f9b9",
  "ffbfb9bg20/bbbbbg11/bfffbg10/ddfdfddddd99dff9ffffffdcfecdfeg10/dfdecdbffffd9faeaffbbfb",
  "fffffffbfaffbbfafab9f8g11/aeg21/dffedffffffffaaafdffdcfffffffd98fd9fdffffffeeaffbfbfff",
  "fffffdf8899fffffffbabafddfaf9ffaeg11/9fdffffff99f99ffdfcfffc9f8ffffddfffffffbabaefb9b9",
  "ffffdceg15/9c9ffebaff98998ffcfafffffbffffffffbfd9ffdddddfffefdfffffffdfefefdfffcffffff",
  "fdfeb8fbfafff9ffaefbffbbfffffffbfbe9fbfaaafffag23/efffdfffffd98defffffffdeededdefdeg14",
  "/9adfd9f9ffffbbfbfffffffbfbfbbbaaefb988fa99cfefbffaeg14/dfdfffddfddfdffdg11/dcfffffffd",
  "cfccfffffffdffeeg13/dffcdffffeefddfdcffeg23/dffdg109/d9ff89fffeffdefecdg12/bfff89fffff",
  "f9ffbbfbbfbbg13/bffffb99fff99ffafffffbffffffffbff9fdfdfdfdffffffddfdff9ea9ffdefdffffff",
  "ff9889ffb8bdff9ffdfffbbg11/9ffbfafbff98c9fbdcffffffabffffffffbff9ffdfdfff999ff9fdffff9",
  "d9ffdg12/9dbbf9bbbbffff9bffbbfbg10/9bfbg12/bg23/dddffd9d9999fdfcffbc88bdfefddfffffff98",
  "8899bbb9ffffb8g26/baabbbfcfef9ffaaffffffffbff9fdddfddg109/bbbffbffffffbffbbg13/bfbbbbf",
  "fffffffbbbfbbbbg14/bfbfbbbbbbbbfffffffffbg22/bfeffffeg22/beabbfbbg29/aabfffffffffefbff",
  "bg129/dbcba9ffffffddf9fdfefdeg10/dedg13/bbbbfffffffdf99bbfffffff8f9a9ddfffbfffbg10/e9f",
  "fddddfdfffffffffcffdfdccfdffdcg16/dffffc8afffbbbg19/bfabab9ffbfbffbbg11/9ffffffff9bef8",
  "bdffffdffffffdfffcfffffffffaff9bbbfffbfafaffbg12/efddbeaffbbfff9dbefff9ffbfffffffffbfe",
  "ffdg18/bfebg15/efffffffbffbfebg14/bffffbffeffbfaeffbbffbfbffeg21/"]

/-- Packed bitset 35 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask35 : Nat := sunMask% [
  "g108/9fffbfffffffbffbbg46/bfdfffffffdfffdg138/dg14/bg21/efbffdg20/bbfffffffdg35/bf9f99",
  "ffffffbfbfbg13/b99f9ffdg60/dffdfddfdd99dff9fffffffeg18/dfdfbffffddffeg16/bffbffffffdfc",
  "g12/eg128/ddffdg11/eg14/efefffdffffffdeeg15/dfffffffffdddfcg33/efdg11/eg13/dffb8ffffff",
  "fdg19/bf9fffffffffeg23/efffdg329/d9fffbfffffffeffeg13/bfff8bffffffdg30/dfffdfffefffffb",
  "g13/dfdfffdg12/bfbg15/bfffffbg25/9ffbffffffffdg27/dfdg112/d9f99fffffffebbg15/c9f9bffbb",
  "g34/eg12/bg13/dffffdg109/bbfffbfffffffffbbg15/bbbg52/bg24/eg29/bbg45/eg257/eeg27/ceeg3",
  "1/bg168/efffffffbffffeg29/efffbffbg26/"]

/-- Packed bitset 36 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask36 : Nat := sunMask% [
  "g108/99f9bfffffffbffbbg13/dffdfffffbg20/bffbfffffffffdffffbffbg14/bg119/9bfdg32/bfffff",
  "dffdffbbg10/bg11/dg35/bf999fffffffbfbbbg13/bd9b9g63/ddfffffffff9dg29/dfdfffffffffaebff",
  "bbfbfffffffffafffffbfffffcg11/ag65/efag15/ag11/efeffdfaffffeeg33/effeg14/efeg12/eg16/c",
  "fffefeffdeffcg22/dg10/eg13/eg13/dffb8fbfafff9ffaeg13/bfbeffbfbbafffeg71/afff9f9fffffbf",
  "bg13/bfbfffdfcfefffffffffbg21/ddfdg27/cfcffffffffdg26/effddfffffeg137/bg11/effeg17/8g1",
  "4/bfbbg28/ag17/dg20/bg17/bfffffbg35/ddffffddg28/bb9g27/bfbg11/9ffffbg12/9g15/bg30/d999",
  "g27/9c9fffbbffffb9g27/eeffffdfffffffag11/9g131/bg16/bbg10/bbffbbbbg14/bfbg18/bg22/bfeg",
  "28/eag35/ag10/effffbg163/eg27/ddg12/eg21/edg23/eeg27/d8affffbbg25/9ffbfffffbg11/9g128/",
  "bffbg15/efffffffbffffebg27/eeg11/eg21/"]

/-- Packed bitset 37 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask37 : Nat := sunMask% [
  "g108/99ffbfffffffbfffbg43/bg12/dg34/bfeg215/9f9fffffffbfffbg13/bb9f9ffdg65/ddfdf99dg29",
  "/dfdfbfffffbfbfbg15/eg11/8g49/bg13/dffffffdg38/ag45/bfbg13/bebffffdbfffffdg17/9g10/c9f",
  "8g33/efdfffffffffefeg13/dfff8fffffff9g17/bfbg11/ag27/dg330/9ff8ffffffffeffeg17/8g11/bg",
  "26/dg29/dg16/bebg15/babfffbeffffbg19/bg10/eeffffeffffffbg15/dg113/9f9f9fffffffbeafbg13",
  "/9a9f9fffbg47/bg15/dfffdg219/bfeg27/bfbg51/bg253/eg27/dg29/bfffbg149/bfeg16/eg10/bfeg2",
  "8/eeg33/"]

/-- Packed bitset 38 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask38 : Nat := sunMask% [
  "g108/99ffbffdffffbffbg17/bfffffbg20/9ffbfffffffffdffffbffbg134/9fffffdfffffbg47/bffeff",
  "ffffff9g36/99f9fffffffbfffbfffffdfffffffbf9f9fffffffbfbfbg61/99dg16/eg10/dfdecfffffffb",
  "fafag15/efffffffef9f8g34/dffeg10/abfffffeg22/eeg26/bffaffdfafffffeg29/efffeffag14/efef",
  "ffbfbfffffeeg16/efffefeff9aff8ffffbfffffbg22/efdg17/dfffffffdffb8fffffff9ffaeg13/bfbff",
  "ffffeffffag55/eg15/eg35/efeg37/dg15/efffffffdefeefffffffdffeeg13/dffffffffeefddffeffeg",
  "145/efffefeeg17/8g10/bbg34/bg32/ddffffbfbbfffeg10/9efffffbbg23/bfffffffff9aefffdcfffff",
  "fabg130/9f9ffffeg12/dfffffffff9e9fffbbg47/ag238/bfeffffeg24/bfffbg30/eg11/effffbg144/b",
  "g18/eg25/df9bfffffffffeffag10/bg29/efffffeefffffdg21/daeg31/dffbfffffbg140/bffbg15/eff",
  "fffffbffbffbg27/eeg11/eg21/"]

/-- Packed bitset 39 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask39 : Nat := sunMask% [
  "g109/9f9bffdfffffffbg17/dfffbfbg21/df9fffdfffffdfffffffbbg16/bfffbfbbg109/afecffeffeff",
  "fffefffffdeg15/afefefcdffbf9dffffffffbg11/bf8g23/cdffffffffb9f9bfffffffbffbfffffdfffff",
  "fffbdf9bfffffffbffbbffdfdg15/dfdffffffffbffbffbg11/bff9fffffffff9ddg15/cfdg10/9fefffff",
  "efffaeaffb9dg10/aeafff9caffa8g37/efffffffffbafffdfdeg21/eaeffb9dfffffffffd8cefffffffff",
  "afeffdfeffffeeg11/efffbafffffffffeffcg23/cg11/ceg16/ceffffcffffffeg19/effcffeffeffffee",
  "g26/bfbbbfffafffeffag14/bfbfbfbfbabfffag29/bbffaffeag13/edffeg15/afafbf9fffbd9dfffffff",
  "ffdbfaffd9dffbf8faffdfeffbfbg15/afeeg11/dfffffffffefdfffffffffcfcg10/ceffffddfffffffff",
  "defffffdcfffccg11/eg11/eeffffeffff9f9afffffffbfffffeffdeffffffffdf9efffffafaffdaffbg10",
  "/aff9afa9f9afbfffafeg20/bfffbfbbfff8ffffffefffeg17/dffbfffffffffeceff99bg10/ccefffffff",
  "fb9ffffcfbbfffbg11/c8fffbag111/ab8fffedg11/dg10/bfbg11/dffff9dg10/d9g15/afffffffeg17/a",
  "fffff99bffffcg11/defffffffffbcafffbbbg10/dg11/eefffffffffcfeg10/bg10/c8fffffbg124/bbg1",
  "4/bffbffffffffbfbbffbbbbg14/bbbfffbbbfffffffffbffbg16/bbfffbbfafeffeffffbfffeg14/eaffb",
  "g29/bfeag10/ebfbfbfffffffffbg134/bfffffdeg10/bbg14/999fffffffffd99bffffffffaffag21/e9f",
  "ffbafbg10/cfffffefffffdg22/c8bfffdg11/d9bfeffabfffffbfeffabfffeaffffffffeff9g14/effeg1",
  "2/efffffffffbbfffbbbbfefbaag13/efeeefaebaffbaffbfbefaffbfbaffffffffeffag20/bffbffeeg11",
  "/efffffffbffeffbg20/bffbfffeefffffffffbfeg15/efefff"]

/-- Packed bitset 40 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask40 : Nat := sunMask% [
  "g109/9f9bg10/bg17/dfffbfbg23/bfffffffffdfffffffbbg133/bg47/bg11/bg47/b9fdbfffffffbffbg",
  "15/dfdffffffffbffbbg52/dfffffffff9dg29/dfefffffefffaeaffbbg11/aeffffbfffffcg37/eg39/ee",
  "efff9dfffffffffd8dg10/efeffdfeffffeeg11/eg41/cg12/eg16/cg12/eg22/cg10/eeg34/affffffag1",
  "4/bfbfffbfbbbfffeg29/bbg40/bfbfbf9fffff9dg16/bfffffcfefffffffffbg52/cfcg27/dg37/eg129/",
  "eg17/dg17/bfbg29/bbg16/8fffbg112/bb9g46/bdg10/d9g15/bg25/bg36/cffffffbg10/dg11/eg12/eg",
  "10/bg11/9fffffbg125/bg28/bbffbbbbg14/bbbg36/bffffbfefffffffffbg18/eeg35/ag10/ebfffbg17",
  "9/ddfffffffffdddfffffffffeg24/edg23/eg28/c8bfffdg18/bbg10/bfffffbg11/9g131/bg15/efffff",
  "ffbfffffbg27/eeg11/eg21/"]

/-- Packed bitset 41 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask41 : Nat := sunMask% [
  "g109/dg13/bg21/bfbg23/bfffdfffffdfffffffbbg181/bg11/bg47/b9ffbfffffffbg18/dg10/bfffbg3",
  "1/bg31/dg29/dg11/afbfffbg12/effffffbg51/bffffdg24/efffff9g10/d8g11/effffdfeffffeeg11/e",
  "fffbeg99/effeffefffffffeeg34/eg35/eg52/dg18/bfbfbf9fffffdg16/ddfffffcg11/bg15/afeg22/e",
  "g11/dg29/dffffffdffffeg25/eg332/bb9g46/bdg10/d9g15/ag25/bg43/bg22/eg23/bg170/bfbfffbbb",
  "g15/bbg42/bfbfffffffffbfffeg62/ebfffbg179/dg10/ddg10/eg30/eg18/eg46/dfffefffbfffffffef",
  "febffffeffffffffeg48/bbbbg19/efeeffaefbfffefffffefafffffaffffffffeffeg23/bg23/bg33/eeg",
  "11/eg15/efefff"]

/-- Packed bitset 42 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask42 : Nat := sunMask% [
  "g109/9f9bffdfffffffbg23/bg23/9fffdfffffdffffffffbg133/bfedg11/efffffdg18/efffcdffbffdg",
  "20/bf8g34/9f9bfffffffbffbfffffdg11/dffffffffbffbbg62/9dg16/eg12/dfefffffefffafafffbg11",
  "/afffffffafffcg37/eg16/dg23/eeffbfdg11/dg12/effdfefffffeg15/bg13/cg23/cg11/cg17/dfffff",
  "eg35/effffeg42/eg23/effffeg37/eg37/bf9fffbd9dg15/dffffbfffaffdffffffbg17/eg12/dg11/dff",
  "fffffffefcg10/deg16/effffffefffdcg11/eg22/9ffafffffffbg21/efffffefbfffaffbg10/bffffff9",
  "ffafbfffag26/bffffff8ffffffefffeg35/9bg30/bffffbg16/bag221/9bfffffeg23/effffbbg47/bg17",
  "/bg220/bfbffffeg60/bg10/ebfffbg144/bfffffdg27/999g10/99fffffffffaffbg26/bbg12/cfffffef",
  "ffffdg54/bffffabffffbg140/bffbg15/efffffffbfffffbg27/eeg11/eg17/efff"]

/-- Packed bitset 43 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask43 : Nat := sunMask% [
  "g109/dg13/bg21/bfbg23/bfffffffffdffffffffbg135/eeg40/cfffbf9g23/8g45/bffbg26/bffbbg31/",
  "bffbg27/dg17/dg20/efffffag23/bg51/bffffdg24/eeffffbg10/dag11/affffdfeffffeeg15/bag48/e",
  "g59/efffffeg41/eg66/eg14/dg22/bf9fffbfbg10/dg14/effdffffffbg17/eg22/eg11/dg13/effffdg1",
  "0/deg10/ccg34/dffefffffffbg27/efbfffaffbg10/bffbffffffefffffeg26/bfbg220/dffffdg11/dg2",
  "9/9dg11/9g41/bg42/bg47/bg17/bg124/bbg26/bfbbffbbbbg14/bg37/bbg39/bg32/eg10/ebfffbg144/",
  "bg33/99bfffffffffd9bfffffffffag29/bbg18/eg46/dg18/ebffffeg143/bfffeg19/bfffffbg27/eeg1",
  "1/eg17/efff"]

/-- Packed bitset 44 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask44 : Nat := sunMask% [
  "aaaabfabaabffaffbfaaeag15/aeaffffffffbbbbffaaaebfaaeaffeffeffaaffbfbeaabfffbbbfaaeabff",
  "fffffaaaabf88f88fa9f88f8ff98f88f8cfffffff8ef88ff8f8ff8ff88ff9f9ffabfeff88f88fccfccfa8f",
  "fcf8ef88ffffeafcffccfffffff88f88f8888cfc988cf88c8cf88f8eg25/99bbffabaeef8888cfccdfcfa8",
  "8fcf8c89cffffcff8888cfffffff9999df8f88cf8f88cf8f88ff8fc8g16/88cfefcccf9f99ffefeeef8f88",
  "cfcfdccf8f8fcfffdddfffffffafa8efffffff9ff9dfc8988fffffff88988f98f9cfffffff8e888ff8f8ff",
  "bfaaaf9f9dffaaaeaf88888fccdccfffffffae88ffffaaaf88889fffffffcccccf88c8ff89ca8f88f88f88",
  "c8cfffffffeecccff888cfafafaffb99ffaaaeffe8888fefdccf8f8g11/cfcf88888g13/88a88f89a88faa",
  "aaafa8e8cfffffff8fb88ff8a8dfcfecef99b9ffaeaebf88a98fccfccf88af8f8ce88fffa88fafbfafffff",
  "ff89afafffffff89888fffffffc8c8cfffffff8e888ff888cfffc88fffffffaaaeaf98888fccdcdf888f8f",
  "fc898ffff88fdf888fffffff88988ffc888f9ff99fcccfaf9cc9cfffffffafa88fffffff8fa88fdd99ffae",
  "aeafbd999fdfdccf8c8f8g13/8c888fffffffcc88afafaeafcd8c8f8d8c8f8dcccfffffff8f8e8ffdfcdf8",
  "f8daf9d9dffbfaeaf8dff8fdddddf8d8f8f9d9d9fff9d8fddcecfffffffcd8e8ffaaaafddddffffffff88c",
  "8efffffff8e88afffffff9f99bf9db9ffeeeeef8988afdcdcefc88fafaeaaafff88af88a8afffffff8899a",
  "f88af8f89af8f8faf8f88efcfffffff8eaf8ffcefcf8faf8f99bfffaaafaf8caf8fffffffa8ff8fffefcff",
  "faf8f8cff8ffffffff8af8ff8a88ffbaa8ffaaaaffaeg10/e8c8ffa89cfffca9ff99ffffaaeafff888ffef",
  "fefffffffffc88fff8f8ff99b9ffffffff88cffccdccf8fc8cf8888cff8efdfffffff8e8fcffccccf8ff8c",
  "g13/889fefccdccf8f8fcf8c98efff88cg13/8888cf888f8f898f8fcccfcf88efcfffffff8e8f8ff88fcfa",
  "f8f8ff99fffeeefefa88f8g21/8fcf888f8fffffff8f8f8f888a8f89faffaaaaaf88cacfffffff8e8a8ffb",
  "9acfffffff999bffaaafefffffffeefefffffffffccecfff8aff88fa8fffffff88ab8g109/88c8dfa989cf",
  "8888cf8ac8cfffffffaf88dffccccfcf88ff9999ffafaeef8888cfccdfcfa98fcg10/8cg13/8989cfaf8a8",
  "f8f888f8f888f8fcfcfffffffff999fff88ff8f888fdf99ffefaeafffffffefdcdfdfcfcf8f8c8fff8f8f9",
  "f999fffffff8f88cg109/88c8aff988af88c8af8ac9efffffff8f88affcccefcfcceff999fffabeaf8888a",
  "fcedcefc88faf8c88afff88ff8888afffffff8a9caf999fdf89888f8888cf88c8cg19/8f888ff99bffffff",
  "fffbbbbfffffff88bf8f8c8a9fffd99f88888g121/eeafffafaaffbfbbffaaeaffffffffeefafffeaaffaf",
  "eaffbfbbffabaeffeaaaffeefefffeefffaeaaffffaaffeefeffffffffaaafff"]

/-- Packed bitset 45 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask45 : Nat := sunMask% [
  "g108/99ffbffdffff9fffbf99g10/bfffbg11/bfffffffbfffff9fffffddg10/dfffffffffbg13/99ffff9",
  "a8fffdfdfffffffffbbg34/bfafffffffffdedfffffffffdeg22/9bdfff9f8fcfdfdfff9f8fff9fcg17/8f",
  "ffffcg11/efef9f8fffffffeg37/d99f9fffffff9b9f9f99ffdfffffff9fbf9ff9ffffbfbfbg41/bg13/dd",
  "dfdf99dfffffefff9affcf99cg11/efcff89fffbfafbg15/cfffffdfcg15/efeg19/d8ff8ffffffffbffbf",
  "f9ffcfffffffdfff8ff9ffffdg12/effbfdfffffdcffcfffffffdeffffffffag14/bg113/dcf9fdfffffdf",
  "cfeffdcfcfffffffffaf8fffffff9fffdfffffffbfbfafbf9fffdfdg33/dd9g112/effefdg15/efffffffd",
  "eg23/effefdfffffffffeffffffffeffffffffeg14/dffff99ffbfdfffff9fff9f99ffdg19/9fffdffffff",
  "fbfffbf9g27/bg14/9ffdff8af8fffffeffeefeg15/ef8fffffffffcf9ffffffffeafafffcffffeg18/bfb",
  "g14/99fffffffffdfefef9aafcff9efdfffffff9eafcffcefff9fffdg15/bffffcffcg15/afeg13/99bfdg",
  "109/9b9f9fdfffffbaafbffbcfdfffffffdeaffffb9g15/beg11/eg11/effffffag15/9bffdg111/eg11/e",
  "fefffefefffffffffefffffefffffeg11/eg13/eg17/eg19/bf9fafdfdfffffffff9fdg11/bfbfff9fffff",
  "dg11/bfag19/dfffffffbfag13/dfdg111/9acfaffdcfff9bcfag27/dg15/9f9g15/9dg22/dfdfff99dfff",
  "ddcfefdedfcfdddfdg19/dfdfdg31/9cg144/efffbfbfffbbeg10/eg10/bfeg11/efffffag23/ag15/bfbf",
  "ff"]

/-- Packed bitset 46 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask46 : Nat := sunMask% [
  "g115/dffffbfffffdg35/bfffff9ffffffdg160/bfafffffcg23/cg15/df8g57/bfffbfdfffdfffffffdff",
  "fdfffffffbfbfbg74/effeg17/cg11/bg23/cg53/bfffffeg11/dg53/ag14/bg134/dfffffffffefcfffff",
  "ffdg59/dg143/deg28/dfffffffffeg17/eg14/dg16/bfffbfdfffdg19/9g11/bfffff9g42/9g17/effeg1",
  "7/8fffffffffdfbfffffffffbg10/eg18/bfbg14/9bg15/bfafffffefffffffffbeafffffffffbg19/bfff",
  "feg18/ag15/b9bg131/dfdfffffffffafffffbg15/bg31/ag15/dg253/bfbfffbg47/bfag205/ddg22/dg2",
  "1/efffdfdg19/dfdg33/dg149/bfbg16/eg54/ag15/bfbfff"]

/-- Packed bitset 47 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask47 : Nat := sunMask% [
  "g115/dfdff9ff9ffddg10/dff9fffffbffdffdffffffffbfffff9df9ffddfdffbdffff9ffdbg19/b9f9g12",
  "2/bf8cfffffcg18/efefcdff9f9dffffffffcfcdffffffff8f8fcfffffdg37/9b99ffdffdg11/ddfffffff",
  "bfbbbf9f9dffbfffbfffffffdfdddfffffffbffbfffffbg39/cfcfffffffffefccfffffefffffaffffdfff",
  "eg13/ccg50/baafffdecg10/bf9ffbfbffffeceffbf9fffeaebffdadfffcfcfffeafaffcfcffffaa8g14/b",
  "ag130/dg10/efeecfffffffcffeeffffffffeeeeffdg10/cceg27/edeeg14/9dacffcdefffffffff8fae8f",
  "ffffff9fbfbf9dbdffffaeaf8dffffddfddf8fffaf9dfd9fffbg15/edeeg11/dffffffffeeccffffffffce",
  "ecefffffffdfdffffffdffeeeeefffffffdfdcefcccfefeefeg20/edg10/cfffff9fffffceg10/8fffffff",
  "ffef8fffafbbffffafffaf8g11/a8ff8fffffdfffff8g14/9g12/eefffefeg15/eaf8g11/bff99ffffebea",
  "fffcdfffeffeg10/9dfff9f9g14/9afffffffffefedffbfa9fffcg10/aeafcfffefefbff9eg15/bg11/bfd",
  "fecfdffffabdg13/bbabffffffffcdefffffffffddg10/8faf8fffffffff9fbff9dfffffffefff9g23/efc",
  "g15/afffffffffdffeg10/deffffffff9faacfffbbffffffffdfffffbfbfeg10/eg11/effffbbg14/bfabg",
  "123/bbbg14/bffbg10/bbffbbbfffbfbg30/bg16/bbffffffffcffcffffffffeg13/bd9fffffffcg14/eaf",
  "ffffffffdcdg10/c9fffbfag13/ag125/d9e8ffefcdffffffffeffbafffffffcfcceff999ffffffffdd99f",
  "fffffffeaafafddfdbffffag14/ebbcg10/efffdfdfffffcg51/cfff9fcfffbfffffbg133/efefffbfbbff",
  "eeefffffffffeefffffffbffefffffbfbbffffffffeffbfffffffffeeg11/abg14/efefff"]

/-- Packed bitset 48 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask48 : Nat := sunMask% [
  "g115/dffffbg41/bfffffbg12/dffffbg149/bfbg25/efffcfffbf9g11/cfffffffffbf8g45/bg21/dffff",
  "fffbfffbfffffffbfffbg83/cfffffefffffag23/cg51/bg19/dfffffffffefeffbffffffafbfffag11/af",
  "affdffffffafag14/bag145/cg11/effffffffeefeg14/ceg28/dg46/bfbfffbfbfffffafafbg11/bfffaf",
  "bfffffffbg17/eg34/effefffffffffdg10/effeg11/effdcfeg26/dg16/bg29/bfffffbbffffbfffbfbg1",
  "1/bfffbg11/bg14/9g17/eg20/8g11/bff9bffffebfafffcg40/9ag15/bfbg15/bebg29/bg11/bg11/ag15",
  "/bbbg143/bfdfffbg317/bfbg51/bfag161/ag27/9g10/aafaffdg23/bbg231/bfbg16/eg41/eeg11/ag17",
  "/efff"]

/-- Packed bitset 49 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask49 : Nat := sunMask% [
  "g115/dfffffffbg23/bfffffdg15/df9g18/bg20/bfbg125/eg28/cdffff9dg10/cdg10/9g45/bffbg29/b",
  "bg31/bffbfffffbg39/dg20/efffffaffffffffeg66/bafffdg29/bfdffffaefffdadfffffffffeag28/ba",
  "g130/dg25/eg15/dg11/cg78/bfffbfbfffffbfag27/bg17/eg12/dfffffffffeg24/dffffffdfffeeeg15",
  "/ccg45/bg27/efffffaffbffffbfffafbg12/9g14/eg14/bg227/dg11/dg26/bff9dfffffffefff9g41/ag",
  "12/eg29/bg47/bg17/bg124/bbg28/bbffbbbfffbg49/bbg11/eg71/ebfffbfag13/bg128/ag33/bbbffff",
  "fffffd99fffffffffaaffffdfdfffffeg15/bbeg84/bfffffbg139/bfbbfffeg19/bg33/eeg11/ag17/eff",
  "f"]

/-- Packed bitset 50 in the quad geo2r04neg z certificate. -/
noncomputable def certificateQuadGeo2R04NegZMask50 : Nat := sunMask% [
  "g115/dg11/dg53/dg29/9g160/dg11/cg11/dfffdg43/9bg32/bf9g17/dfffdg56/dg26/bffffffffeg14/",
  "dg50/beffffdeg28/bffffffafffffag10/eg12/bg17/ag166/eg16/cg29/edg23/dg29/dg29/dg23/dg48",
  "/dfffffffffeg11/dfffffcfdg82/bffffffffbg14/8ff9g11/dg14/9g120/efffbfeg15/bfbg29/bg11/b",
  "g11/ag15/bbbg10/dg11/dg26/bff9dg11/9g41/ag23/dg27/dfffffbg47/bfeg141/bg17/bfffffbg85/b",
  "fbg47/9fffbfbg140/bg20/bg37/eabfbg25/ebbg17/dfffffcg51/cfffdfefffbfffffbg135/efffbffff",
  "fffeg27/bfbg22/eeg11/ag17/efff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R04NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R04NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R04NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R04NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R04NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R04NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R04NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R04NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R04NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R04NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R04NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R04NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R04NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R04NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R04NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R04NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R04NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R04NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R04NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R04NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R04NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R04NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R04NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R04NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R04NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R04NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R04NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R04NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R04NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R04NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R04NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R04NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R04NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R04NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R04NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R04NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R04NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R04NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R04NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R04NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R04NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R04NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R04NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R04NegZMask43
private noncomputable def m43 : Nat := (sunMask% ["g2592/"])
private noncomputable def m44 : Nat := certificateQuadGeo2R04NegZMask44
private noncomputable def m45 : Nat := certificateQuadGeo2R04NegZMask45
private noncomputable def m46 : Nat := (sunMask% ["g2592/"])
private noncomputable def m47 : Nat := certificateQuadGeo2R04NegZMask46
private noncomputable def m48 : Nat := (sunMask% ["g2592/"])
private noncomputable def m49 : Nat := (sunMask% ["g2592/"])
private noncomputable def m50 : Nat := certificateQuadGeo2R04NegZMask47
private noncomputable def m51 : Nat := certificateQuadGeo2R04NegZMask48
private noncomputable def m52 : Nat := certificateQuadGeo2R04NegZMask49
private noncomputable def m53 : Nat := (sunMask% ["g2592/"])
private noncomputable def m54 : Nat := certificateQuadGeo2R04NegZMask50
private noncomputable def m55 : Nat := (sunMask% ["g2592/"])
private noncomputable def m56 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [67967, 39798, 16817, 39786, 25038, 39811, 29125, 179085, 33523, 33939, 6878, 140, 28416, 22296,
    91493, 31893, 17302, 59219, 44317, 30889, 22505, 225222, 63930, 137418, 164008, 67994, 59341,
    40515, 38552, 59238, 50487, 72667, 7088, 7156, 63848, 22611, 51100, 164047, 90876, 149218,
    140294, 136264, 225603, 81368, 78301, 118232, 141800, 137682, 7322, 184703, 147488, 24238,
    113160, 59558, 128747, 50801, 172736, 7445, 218949, 33749, 41002, 91858, 112338, 45167, 25699,
    7848, 207079, 134073, 66258, 1082, 22939, 102128, 167282, 207246, 59737, 86063, 65176, 167861,
    95931, 65328, 59711, 8059, 170066, 7669, 28103, 189788, 65093, 72999, 69184, 31473, 51217,
    40293, 251631, 95986, 230382, 29516, 155820, 164565, 192363, 189230, 127745, 46405, 157258,
    92056, 9746, 38965, 183070, 46480, 150535, 26505, 106041, 18940, 183774, 119344, 41091, 89754,
    66673, 69156, 1427, 119964, 102325, 204026, 220863, 51499, 136782, 227342, 25773, 179487,
    2865, 198861, 222631, 9717, 60904, 151933, 136611, 43648, 60967, 26526, 200903, 198749, 52166,
    46049, 46681, 189604, 185299, 81998, 225289, 87947, 125359, 54050, 28588, 114241, 125362,
    217191, 203934, 189208, 51932, 9656, 227396, 60368, 162302, 19673, 219124, 134230, 19085,
    60887, 193656, 114359, 188672, 179163, 84682, 77102, 85706, 42652, 61558, 25838, 66422,
    114395, 129950, 88075, 96567, 100425, 93202, 147409, 141959, 109393, 105992, 40157, 35105,
    2547, 102917, 73637, 10516, 53232, 90129, 35644, 113667, 107600, 79509, 138255, 128894, 4040,
    2607, 4055, 138291, 73263, 8472, 23030, 61442, 173759, 126949, 86416, 113639, 80023, 65465,
    52214, 46157, 82238, 175610, 78066, 26638, 61696, 102537, 87892, 130279, 152046, 134601,
    66938, 53803, 214742, 72536, 176880, 32608, 117896, 86586, 152064, 130205, 10301, 155893,
    69340, 237276, 163786, 11488, 201790, 102606, 122145, 3552, 3632, 24811, 86800, 118358, 35240,
    213019, 168961, 71411, 98016, 165014, 92666, 154726, 66476, 215975, 71513, 92454, 174066,
    183326, 71337, 73459, 118349, 81096, 195453, 108091, 140388, 82148, 222545, 247065, 188900,
    103209, 165108, 253183, 190385, 70830, 152202, 257478, 54781, 147008, 138676, 221276, 62321,
    254870, 242044, 88488, 251805, 177072, 209645, 190522, 224024, 200314, 36078, 252573, 219450,
    128029, 193839, 249424, 192737, 142625, 181181, 36150, 165282, 130771, 247489, 156003, 55249,
    218741, 229164, 118009, 168127, 258563, 244244, 260899, 180588, 142854, 137037, 236757, 62367,
    250490, 222732, 248776, 247086, 91157, 85314, 241060, 86910, 183884, 210250, 207134, 83322,
    116445, 251205, 234966, 212151, 75009, 101757, 171335, 30324, 187503, 174766, 20966, 183719,
    257802, 199294, 219648, 194186, 152967, 114773, 231948, 181474, 55851, 157899, 80192, 157911,
    198394, 158071, 211427, 5409, 165787, 14094, 93931, 43045, 104048, 228431, 244332, 256206,
    167549, 110933, 255101, 123010, 239961, 181547, 108689, 104071, 261274, 163639, 75281, 191145,
    169806, 213740, 192918, 37261, 259207, 78262, 165972, 123281, 223115, 245997, 144110, 14438,
    111144, 261817, 30538, 197895, 111167, 171748, 222133, 81016, 230029, 194143, 111223, 148439,
    94232, 191280, 14692, 235011, 231493, 131969, 230529, 250975, 246666, 80486, 188612, 247528,
    5787, 252139, 63018, 150748, 194680, 191354, 30570, 27564, 189337, 198420, 153628, 258733,
    240011, 151430, 15070, 104593, 257597, 111469, 257209, 230571, 174166, 191414, 255688, 94628,
    39519, 166366, 6277, 100260, 249716, 37582]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [232813, 163956, 169928, 244733, 250134, 197250, 228037, 191502, 221850, 139588, 189388, 104865,
    233683, 37676, 246769, 215445, 208376, 161700, 166458, 15443, 75991, 124058, 108005, 43284,
    136501, 220015, 57528, 216995, 218976, 161714, 243383, 117501, 193196, 154220, 49400, 199736,
    133158, 174196, 252875, 163897, 191877, 173548, 105406, 16091, 179926, 87225, 67817, 252918,
    240979, 261827, 210634, 191917, 201707, 21792, 259443, 249355, 166816, 58300, 112079, 101585,
    133649, 199968, 39657, 196732, 145160, 21941, 38163, 192071, 38229, 126633, 228815, 133765,
    124506, 201559, 261853, 149134, 101612, 76748, 112252, 241163, 251733, 178243, 124762, 220326]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 59088, 6825, 22337, 22383, 63804, 97477, 100706, 114167, 126890, 187732, 187316, 50377,
    6989, 189681, 25159, 137396, 17149, 102075, 184573, 102063, 59416, 63912, 98, 188241, 189638,
    135875, 59163, 31251, 17257, 29142, 40500, 78664, 70620, 70992, 193039, 44459, 22663, 188273,
    22690, 24036, 97911, 172726, 34170, 96016, 146631, 17064, 59366, 184161, 17292, 44486, 201254,
    66050, 60179, 84613, 63958, 227388, 44998, 70943, 29503, 7872, 34433, 60104, 44892, 167271,
    40969, 59760, 202, 40857, 164027, 172815, 42092, 137773, 158515, 24089, 64998, 78743, 84505,
    184576, 120796, 38632, 45236, 160023, 168826, 78011, 137749, 169398, 200213, 20356, 17966,
    41336, 60037, 30972, 59659, 18279, 102173, 112943, 807, 145616, 26487, 169485, 81532, 30014,
    176839, 198828, 46868, 102780, 178457, 152060, 66230, 96865, 99664, 66589, 180005, 180991,
    26348, 84598, 120759, 7654, 89689, 60076, 170132, 10833, 184916, 1495, 157243, 60835, 164361,
    34640, 45355, 118329, 184995, 189945, 45456, 38835, 134516, 220611, 81803, 205567, 78969,
    101170, 46858, 3125, 194239, 26177, 238686, 46969, 11349, 125735, 149442, 193714, 78120,
    216321, 88031, 77119, 209311, 77447, 93055, 142048, 130145, 42136, 231895, 116150, 243673,
    4320, 177189, 165362, 146596, 108243, 241781, 55866, 203377, 36844, 239246, 168872, 196186,
    158821, 226710, 30515, 144150, 234711, 225982, 239988, 132126, 249604, 56870, 254026, 136238,
    67763, 256318, 38113]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [44111, 72366, 68327, 188724, 31762, 70606, 28439, 70578, 217308, 8414, 61584, 24499, 1012,
    31505, 91644, 164134, 81649, 121163, 91933, 147868, 99411, 52082, 113376, 19777, 19893,
    170567, 2572, 117992, 257852, 108317, 62788, 154148, 133221]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [30864, 25047, 120483, 70578, 68327, 70606, 59406, 197486, 31762, 50309, 188724, 7025, 90735,
    28439, 217308, 1012, 24127, 34071, 180722, 17131, 7769, 70323, 50568, 41011, 29776, 121163,
    91933, 35324, 194223, 114468, 89869, 216076, 86081, 185147, 183802, 173106, 173174, 2572,
    113495, 117992, 143360, 225078, 175411, 154148, 133221]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [44111, 72366, 68778, 24006, 188724, 63875, 70578, 63777, 64012, 65062, 167151, 24499, 164134,
    81649, 91933, 42575, 147868, 52082, 113376, 19777, 19893, 26087, 19959, 130187, 61584, 82321,
    185327, 170567, 117992, 257852, 62788]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [24006, 25047, 97831, 197486, 18161, 24306, 90735, 198269, 42355, 147868, 35324, 61584, 216076,
    86081, 130239, 1779, 7465, 41011, 42079, 34545, 29776, 73294, 91933, 42575, 52082, 136852,
    114468, 19893, 19959, 11019, 46905, 200125, 185147, 170567, 113495, 239851, 117992, 142768,
    257852, 225078, 107129, 204918, 175411, 248234]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 59088, 22345, 22383, 6807, 25047, 97477, 100706, 197486, 126890, 59406, 120483, 102075,
    17149, 17257, 25159, 239, 59416, 189638, 80692, 127374, 24089, 28063, 172726, 24036, 63912,
    98, 188241, 40500, 188273, 29142, 22663, 149827, 17292, 34225, 70620, 44459, 22690, 23180,
    119012, 44652, 50309, 146631, 17131, 172815, 201254, 97911, 33677, 184161, 680, 44486, 29602,
    129380, 44791, 7872, 90735, 59163, 180722, 29503, 59544, 137749, 202, 7769, 137773, 44892,
    167271, 18279, 327, 59366, 17966, 41011, 42092, 34433, 112943, 169398, 807, 158515, 17064,
    183031, 164027, 43473, 45236, 98970, 59659, 102173, 194239, 173174, 101947, 1779, 84505,
    50568, 34613, 145616, 2720, 60835, 64387, 107205, 9731, 35324, 184995, 11019, 134539, 200125,
    86081, 96626, 183802, 189256, 180005, 26869, 142048, 169109, 41336, 60037, 24306, 22912,
    70323, 65316, 160023, 146668, 170132, 34594, 61343, 29776, 10833, 2750, 91933, 121247, 168832,
    179731, 77039, 114468, 9222, 102272, 169485, 87763, 30014, 19895, 10918, 176839, 192567,
    101170, 183285, 53696, 35746, 26177, 238686, 146956, 86726, 69569, 185147, 228164, 46969,
    107800, 183341, 92878, 118733, 96865, 3994, 53349, 113495, 42056, 77447, 93087, 175355, 26348,
    217507, 239851, 258095, 247711, 154804, 192681, 42136, 116150, 4320, 236744, 177189, 169601,
    169860, 90383, 181294, 232459, 13759, 69917, 204528, 206600, 233502, 196186, 32971, 30515,
    225968, 199499, 261866, 56870, 175411, 124100, 105064, 154148, 99195, 49524]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [44133, 6825, 63804, 114167, 31251, 31762, 6904, 137396, 44152, 217308, 193039, 70319, 60179,
    77889, 6989, 22604, 19588, 98941, 50668, 72431, 70606, 78743, 1012, 184576, 78011, 167311,
    198828, 178457, 173106, 7025, 24127, 164271, 30972, 174446, 70943, 71030, 34071, 233213,
    184916, 182233, 26487, 89869, 176861, 102780, 200213, 93055, 129018, 241781, 23770, 95486]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [44133, 6825, 33550, 114167, 6904, 31762, 44152, 44370, 59327, 6989, 70319, 22604, 34170, 500,
    77889, 113631, 29534, 19588, 107173, 167311, 166, 70606, 1012, 184577, 60019, 70943, 184265,
    98941, 32025, 219117, 178459, 7025, 164187, 24127, 7799, 164271, 78636, 71030, 233213, 184918,
    2776, 3694, 192350, 88062, 176861, 173106, 93051, 260883, 129018, 6322, 95486, 112138, 147303]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [63804, 63985, 114167, 70992, 193039, 137396, 31251, 24053, 95830, 34170, 106541, 50668, 98115,
    6989, 78011, 31412, 78743, 184576, 29225, 73142, 70943, 8361, 211173, 34545, 198269, 218670,
    198828, 178457, 200213, 50377, 64012, 167151, 71030, 184916, 26487, 23322, 174009, 52082,
    189980, 138397, 102780, 142308, 195423, 193714, 20356, 93055, 129018, 165362, 241781, 107129,
    144150, 234711, 254026, 23770, 104788, 112138, 200601]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [63804, 33550, 22260, 63861, 63985, 6904, 438, 137396, 17090, 50392, 44370, 233213, 166, 59327,
    113631, 29534, 32025, 77889, 44152, 22604, 184576, 29225, 19588, 60019, 106395, 69093, 34545,
    198269, 218670, 157220, 92176, 7025, 78011, 184916, 138397, 225307, 176861, 46858, 195423,
    251399, 256008, 228358, 110912, 180669, 188204, 95486, 112138]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [44111, 59088, 22252, 16844, 22383, 24006, 63804, 97477, 187316, 149847, 95830, 50377, 25158,
    65779, 29360, 137396, 63777, 167151, 188241, 188273, 31251, 135875, 239, 78330, 64012, 41994,
    59163, 189638, 50442, 78664, 16953, 70620, 24093, 29142, 193039, 28167, 86151, 22427, 34250,
    78777, 168430, 60104, 24053, 40857, 98115, 27989, 34084, 105883, 146668, 44486, 129302, 51310,
    172815, 89689, 42079, 8171, 78701, 137749, 202, 17249, 84613, 184225, 34545, 169398, 147868,
    64998, 78743, 95975, 60037, 45236, 125070, 65062, 42575, 77035, 35283, 26487, 61001, 46909,
    84505, 184576, 7465, 29225, 38724, 34345, 102165, 41175, 170132, 218670, 158515, 73163, 45355,
    52082, 136852, 113376, 189945, 45456, 137890, 26087, 220619, 19959, 78969, 46858, 102780,
    157451, 82321, 185327, 152060, 129726, 93338, 24792, 65281, 31089, 11671, 118840, 54334,
    26348, 22912, 44998, 79720, 120759, 45063, 7654, 168826, 29918, 60076, 179436, 216109, 170279,
    125494, 121247, 102216, 71176, 184995, 40668, 19893, 117814, 61584, 81803, 226599, 84938,
    61677, 46868, 32531, 46937, 96626, 28236, 11195, 165066, 190140, 194806, 53255, 182336,
    127148, 152100, 216321, 88031, 170567, 47221, 11729, 194261, 109544, 176922, 82628, 69257,
    231312, 257883, 151298, 77630, 152359, 4320, 178671, 205854, 116621, 5138, 48021, 229419,
    203377, 215260, 36844, 161102, 171613, 107129, 30515, 234711, 252672, 14648, 225982, 117117,
    261712, 204918, 132151, 132687, 111598, 237996, 76003, 238045, 156135, 258446, 172158, 205424,
    187168, 38287, 140206, 221004, 178283]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16811, 22345, 68778, 17184, 100706, 126890, 201254, 34410, 120520, 87396, 22639, 59760, 114167,
    59592, 17532, 63875, 220832, 86232, 17292, 44459, 24036, 91644, 38632, 30972, 120609, 225276,
    19777, 185393, 200231, 33962, 102063, 70992, 51472, 24499, 73142, 81649, 137773, 60835,
    169485, 130187, 164655, 82075, 77447, 93055, 143976, 216587, 229578, 212779]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [95805, 22337, 22260, 126890, 120, 25047, 100706, 102075, 17064, 201254, 44892, 22690, 44459,
    51336, 73142, 34433, 200231, 24036, 91644, 225276, 156713, 220832, 137773, 176839, 130187,
    216076, 194239, 33962, 102063, 70992, 17292, 24306, 24499, 59659, 211173, 154604, 41154,
    151135, 30014, 194737, 11019, 134539, 193697, 69569, 46969, 82075, 113495, 77447, 93055,
    231895, 237363, 110528, 143976, 32971, 132126, 252326, 27843, 189067]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [30846, 16811, 62, 95805, 22345, 68778, 25366, 196872, 100706, 22260, 30853, 87396, 27920,
    63875, 44633, 119669, 6825, 102081, 22639, 77906, 70992, 127422, 41124, 1779, 24306, 18310,
    24499, 91644, 17596, 137830, 92589, 185393, 216587, 227243, 229578]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [30846, 120481, 126890, 95805, 22260, 50361, 196872, 25366, 6899, 201254, 151798, 17064, 22639,
    30853, 117527, 102081, 59574, 29426, 190161, 70992, 24531, 79895, 151135, 130187, 115688,
    194737, 192642, 227475, 55023, 234637, 245047, 189067]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [22260, 95805, 25047, 24006, 63804, 137396, 149847, 31412, 17064, 16953, 22663, 80692, 33962,
    64012, 239, 65779, 97891, 167151, 78330, 50342, 44459, 50315, 44359, 188273, 158444, 149827,
    166, 41994, 22690, 25133, 28035, 95950, 41011, 29142, 184576, 29534, 39998, 59366, 84505,
    201254, 7544, 225276, 44652, 137726, 31917, 45236, 27989, 151798, 7376, 73100, 90735, 29225,
    134212, 162913, 29602, 78011, 179228, 120346, 60104, 51336, 68043, 24306, 38724, 160023,
    120801, 44486, 100734, 184225, 162279, 211173, 112943, 807, 198800, 45025, 42092, 168430,
    187376, 34549, 102165, 156435, 115248, 160267, 45456, 194737, 82010, 4005, 1779, 45107, 45063,
    59659, 71030, 218670, 73294, 108869, 182360, 151135, 129580, 69426, 121007, 217339, 61001,
    138103, 46858, 79808, 194239, 200125, 142308, 79052, 118733, 3994, 200213, 175266, 184457,
    243709, 157220, 159454, 60800, 198343, 125494, 45355, 52082, 102272, 189980, 125624, 138397,
    40668, 52558, 176839, 19959, 69504, 216076, 193697, 47541, 46969, 195423, 216906, 86766,
    107800, 130239, 67031, 129726, 114435, 69682, 121636, 93087, 10819, 65316, 41154, 1495, 73314,
    168832, 209314, 129889, 65118, 195352, 182267, 164579, 96448, 128944, 11019, 78993, 35823,
    93230, 96626, 185147, 212520, 120447, 40081, 179526, 127654, 150000, 102879, 20289, 96865,
    218405, 125805, 88031, 65600, 176914, 99763, 185486, 130466, 106816, 256008, 148034, 120467,
    55044, 213427, 85272, 27157, 36271, 146596, 169860, 142789, 90383, 181294, 206529, 171213,
    255901, 162441, 20761, 169665, 178671, 99088, 47830, 141531, 93548, 241574, 228358, 143360,
    5138, 80149, 231953, 229419, 131432, 143848, 196186, 14173, 43167, 261876, 184345, 153320,
    111016, 14392, 229433, 107129, 230006, 180669, 128234, 227046, 234637, 75594, 254026, 132151,
    111367, 43183, 212266, 208218, 161585, 27613, 243370, 105064, 249300, 76344, 160313, 124295,
    197710, 76428, 135770, 261893, 31669, 200601, 16486, 240100, 237358, 172541, 156301, 203619,
    240132, 189067, 178283, 38464]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [59088, 22383, 100706, 22252, 16844, 97477, 59406, 188241, 126890, 17149, 31251, 120481, 120,
    63777, 24089, 24036, 28167, 189638, 59416, 29360, 135875, 59163, 102075, 29570, 8361, 193039,
    17292, 40857, 73142, 25159, 22912, 84613, 42079, 156713, 50668, 120796, 51061, 137773, 7872,
    137749, 202, 98115, 78743, 95975, 172815, 97911, 106622, 34433, 78701, 158515, 46905, 122026,
    63912, 64998, 137830, 29503, 44892, 200856, 169398, 121247, 77039, 30014, 149442, 20356,
    24792, 11671, 26348, 24053, 86151, 17966, 168826, 34345, 146668, 10833, 42575, 157271, 170279,
    184995, 169485, 81532, 220619, 134539, 69569, 42765, 200231, 152100, 216321, 113495, 77447,
    142048, 54334, 4320, 142782, 208921, 241781, 107464, 32971, 30515, 234711, 23770, 132572,
    104788, 206678, 128713, 163274, 40371, 252326, 228840, 221004]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8, 59088, 22383, 22252, 6807, 100706, 33550, 23976, 44152, 126890, 59406, 97477, 24089, 120483,
    77889, 44370, 102075, 59416, 25089, 25159, 60019, 63912, 63861, 29570, 31437, 140248, 22532,
    97911, 51061, 51295, 137749, 172815, 78701, 32025, 189256, 202, 113631, 41216, 22912, 23180,
    680, 137773, 69093, 170299, 134539, 122026, 17626, 24531, 137830, 29914, 146668, 34433, 10833,
    2750, 8715, 137995, 91933, 180813, 184995, 86081, 183802, 26192, 92878, 92896, 43838, 20374,
    122099, 11671, 78120, 113495, 77447, 54334, 71717, 82628, 12099, 195612, 103247, 247711,
    251399, 169601, 208921, 261909, 30515, 199499, 128713, 49258]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [30846, 59088, 22252, 16844, 22383, 167735, 126890, 30853, 50361, 120481, 23976, 63777, 38493,
    39901, 97831, 135875, 102075, 25366, 70992, 193039, 146627, 34462, 202, 25158, 50668, 28167,
    44370, 168356, 28524, 66050, 59950, 64998, 98115, 29360, 84613, 42079, 106622, 24053, 102081,
    172815, 1091, 7465, 120759, 29918, 46905, 35873, 86151, 41216, 24531, 34345, 63958, 194711,
    157243, 184995, 127570, 81532, 81618, 188846, 115688, 53696, 215859, 20356, 224376, 100311,
    152100, 11671, 216321, 192642, 54334, 102992, 69257, 227475, 55023, 4320, 104788, 163274,
    15605, 208574, 38113, 221004, 222595]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [8, 59088, 22383, 33550, 23976, 126890, 59406, 30853, 120, 120481, 63777, 22532, 25366, 28167,
    22410, 44370, 50442, 59416, 193039, 102075, 31437, 29374, 140248, 29570, 63861, 25089, 25159,
    7465, 91792, 134190, 24273, 24053, 202, 66132, 680, 124919, 69093, 98115, 59289, 113631,
    41216, 17596, 29918, 156713, 78651, 42575, 122263, 188846, 29002, 125764, 77447, 95975, 24531,
    180747, 10833, 9622, 119549, 9071, 8715, 137995, 179436, 9158, 113895, 35283, 175058, 220619,
    115688, 113217, 134757, 26192, 42755, 149442, 43838, 20374, 11671, 113495, 192642, 146454,
    71717, 20507, 227475, 251399, 90292, 142866, 208921, 47814, 137124, 261911, 194427, 120267,
    14773, 188539, 206678, 195021, 163274]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [8, 22260, 23976, 30853, 33550, 25047, 50315, 28420, 28454, 202, 70701, 188273, 22410, 17222,
    44459, 44322, 318, 22532, 80692, 44370, 327, 29570, 22460, 25159, 59447, 59416, 622, 34059,
    72399, 203013, 64038, 151798, 22551, 137728, 78218, 41336, 51100, 95986, 1082, 1308, 59995,
    112369, 170066, 98970, 129364, 17463, 207341, 45107, 164047, 140294, 179182, 81136, 107173,
    107932, 60019, 29914, 125006, 72943, 91522, 680, 183733, 120346, 128791, 44791, 739, 752,
    64101, 1122, 194024, 17678, 129380, 51295, 69093, 72999, 112939, 17868, 233213, 33749, 175266,
    106395, 41002, 41011, 44513, 108817, 1789, 84814, 25457, 17626, 157220, 176692, 65222, 72492,
    192350, 60967, 26518, 214369, 26037, 102272, 91692, 168961, 121730, 170247, 178311, 204026,
    127741, 81519, 198343, 96244, 23289, 198067, 206447, 200721, 188810, 60895, 2912, 46488,
    24405, 170320, 114470, 164565, 170448, 163727, 2331, 248577, 10833, 9622, 1495, 129580, 69426,
    23296, 178335, 32412, 169560, 19151, 121007, 46512, 217339, 61001, 115248, 92176, 73794,
    170417, 180466, 2811, 140463, 188842, 216076, 87856, 30050, 200125, 174560, 77391, 25863,
    202016, 189256, 212520, 184294, 93260, 39042, 202039, 193267, 175339, 115609, 93292, 176742,
    102879, 158583, 18671, 68664, 31030, 130239, 40157, 159611, 78120, 4040, 10658, 46319, 86103,
    173223, 108076, 32734, 96916, 216336, 195599, 32377, 125408, 88313, 25817, 176861, 78947,
    112487, 82178, 46136, 69504, 189604, 81825, 183285, 35334, 120065, 183264, 150382, 84984,
    210110, 52261, 92790, 127654, 168069, 175317, 150571, 101827, 130205, 214442, 92878, 82010,
    160466, 98215, 69340, 53055, 85059, 34911, 20374, 2547, 90119, 54125, 121031, 11562, 53153,
    87455, 30220, 175955, 194802, 19487, 90129, 93369, 70474, 71220, 147832, 53349, 4017, 90171,
    3552, 113495, 4055, 170645, 29030, 3648, 146454, 147851, 11797, 93471, 71717, 82624, 73839,
    77315, 165010, 86081, 234094, 179757, 11840, 141340, 228164, 47055, 216906, 66938, 121486,
    11329, 130324, 3891, 125359, 2494, 53063, 30173, 54068, 180840, 152121, 32695, 88236, 96376,
    29737, 42056, 127970, 99763, 29771, 205584, 115835, 190345, 229484, 258095, 142462, 204136,
    253179, 205615, 260883, 205833, 251399, 218729, 243880, 256769, 254264, 103458, 55044, 125879,
    4411, 190480, 148133, 209645, 255467, 4528, 213544, 181181, 88546, 178579, 261935, 222709,
    4675, 261943, 90292, 137016, 135119, 169860, 83081, 260899, 90383, 142854, 217636, 142866,
    206529, 135161, 248813, 246459, 193158, 150147, 238748, 83363, 20808, 83438, 20827, 83483,
    260926, 13429, 230474, 202330, 165594, 13449, 36696, 156643, 128678, 177369, 160035, 64746,
    171355, 141489, 47814, 20966, 201378, 250093, 228358, 216763, 225897, 203363, 239299, 157870,
    204457, 225928, 103846, 131432, 77709, 157909, 114823, 56027, 101337, 244821, 143699, 177512,
    21223, 122882, 104048, 110912, 143932, 253080, 158817, 247630, 207992, 234616, 21378, 176323,
    153270, 78458, 123152, 216533, 111026, 24880, 223943, 176076, 201453, 14392, 155567, 223097,
    161296, 75390, 242626, 242093, 194655, 123414, 104190, 5684, 256928, 180669, 240648, 111167,
    120267, 240656, 123606, 154857, 101873, 131912, 75469, 235011, 150686, 250208, 48776, 205638,
    139578, 188612, 153491, 242978, 156972, 261965, 132199, 248455, 187578, 5948, 6079, 226820,
    153632, 261973, 94559, 208182, 208218, 171917, 257597, 111479, 221772, 37494, 174166, 260570,
    257908, 114955, 228100, 118408]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [113802, 211881, 132581, 244714, 197204, 242582, 191448, 6362, 132645, 237983, 221850, 202634,
    225507, 233683, 128713, 245815, 153914, 250629, 57372, 184387, 37737, 75972, 247182, 155602,
    118199, 139745, 244762, 70155, 154965, 177911, 97262, 161714, 261997, 154156, 225582, 95005]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [41, 6807, 179075, 100706, 25038, 22345, 97477, 77889, 16817, 22489, 6904, 107137, 44152, 63912,
    44195, 102062, 50332, 120483, 59256, 7025, 383, 59406, 158444, 30889, 24036, 22739, 22604,
    7088, 140248, 17090, 299, 102075, 42035, 67981, 31277, 178339, 201254, 187752, 38900, 34225,
    225222, 113631, 101971, 149928, 162913, 7562, 137682, 44486, 118305, 164271, 115135, 180722,
    42092, 34433, 167271, 43473, 45256, 175846, 137773, 28692, 174284, 173008, 70323, 65316,
    129257, 17875, 18279, 167311, 91933, 222631, 9222, 66258, 183031, 1008, 84505, 23180, 7175,
    192271, 2672, 45167, 78636, 18289, 184457, 220863, 218363, 91937, 168832, 179731, 159780,
    176802, 68468, 101185, 183802, 105959, 22912, 50542, 44898, 24152, 22856, 28189, 8472, 81751,
    9639, 107205, 179803, 180813, 43648, 180876, 2981, 188672, 34985, 225307, 26670, 194239,
    154726, 152046, 26192, 115737, 112521, 72536, 10205, 107402, 175355, 50967, 79720, 184577,
    24525, 7638, 164148, 119975, 136782, 1668, 19895, 176839, 194737, 73412, 192567, 11019,
    193232, 41438, 26177, 238686, 73856, 10087, 174035, 130279, 47032, 40081, 81906, 147801,
    174716, 221392, 168013, 30123, 113655, 46283, 183341, 92896, 168732, 175896, 77429, 29902,
    157394, 77447, 93087, 20507, 12099, 170769, 74455, 205804, 247711, 193783, 4211, 180232,
    219356, 219390, 213427, 256641, 219404, 136430, 194295, 248741, 247489, 154841, 36338, 258563,
    219648, 80149, 252341, 256278, 157965, 93740, 235606, 131467, 30515, 220397, 144304, 199499,
    94436, 183942, 191354, 63071, 111367, 189337, 173382, 183451, 173839, 171938, 258007, 255688,
    115084, 197250, 228037, 191502, 218004, 108640, 206389, 246188, 15542, 193196, 211119]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [59088, 72366, 6825, 22383, 39798, 39811, 28063, 6878, 40500, 126890, 31762, 70319, 17257,
    67967, 29125, 172726, 137418, 70943, 140331, 24089, 6989, 25699, 97911, 188241, 63930, 120326,
    7740, 172815, 59807, 29503, 29602, 44892, 108535, 134779, 44317, 184672, 184918, 9656, 10918,
    155352, 134539, 93202, 173106, 193714, 232459, 206600, 144110, 14438, 14836]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [187310, 72366, 64934, 16859, 6851, 136247, 126890, 31762, 70319, 22584, 28063, 42319, 63861,
    229775, 17292, 50458, 8382, 207351, 59438, 63930, 59807, 188288, 19747, 167822, 135889, 89682,
    97911, 140331, 195337, 25651, 173116, 29125, 167187, 28552, 95975, 87665, 25699, 18053, 18398,
    244159, 102339, 134302, 34967, 107277, 32445, 195475, 30976, 46108, 101090, 52857, 66533,
    193714, 88153, 196091, 206600, 202560, 166270, 215393, 235119, 172162]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [39798, 22383, 64934, 39811, 33523, 126890, 6878, 39786, 172726, 28063, 245, 40500, 17292,
    29125, 63985, 63861, 50392, 25089, 137418, 67967, 24089, 128747, 44317, 70319, 172815, 39858,
    234021, 141835, 184672, 108758, 59807, 140261, 59711, 8382, 9656, 79801, 134539, 63930, 51336,
    29225, 137830, 167282, 169398, 118783, 115465, 227396, 137995, 10918, 93202, 173146, 206600,
    14438]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [64934, 95837, 136247, 126890, 50342, 18041, 184552, 44317, 40871, 25089, 63861, 120326, 59807,
    108758, 89682, 128747, 50667, 28552, 234021, 8273, 207351, 184672, 79801, 164067, 50392,
    18053, 50999, 39858, 9656, 32445, 195475, 92729, 134779, 63930, 95975, 125110, 91792, 18398,
    8023, 244159, 115465, 119549, 102339, 70859, 134302, 34967, 176435, 1716, 10918, 72498, 81933,
    52857, 66533, 173146, 65585, 138640, 77562, 151347, 5258, 206600, 166215, 215393, 235119,
    98888, 229381, 255612, 196363, 257224]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 6807, 42319, 187310, 6851, 25038, 97477, 22337, 16817, 95837, 77889, 6904, 120483, 221318,
    44195, 44152, 7025, 22584, 136247, 383, 59406, 22739, 7088, 134055, 50458, 17278, 25185,
    167187, 63861, 17249, 299, 17090, 102062, 189699, 102129, 28398, 172726, 59807, 31364, 189808,
    115151, 67981, 178339, 201254, 187752, 50392, 113631, 1008, 41151, 18041, 28523, 162917,
    115135, 70961, 42035, 28552, 44898, 129257, 59575, 22980, 8382, 51048, 120326, 38900, 18053,
    7562, 140331, 17875, 8273, 207351, 164271, 64277, 125110, 89682, 180722, 28017, 119806, 18289,
    101971, 43473, 184577, 65316, 175846, 50999, 137682, 167311, 184457, 184872, 154658, 68468,
    141929, 195475, 7740, 51336, 95975, 23180, 24521, 45260, 91792, 18398, 209175, 244159, 184936,
    136571, 9639, 108877, 119549, 102339, 127786, 71241, 91937, 1926, 107205, 34967, 2981, 34667,
    46548, 174650, 1760, 225307, 129924, 33792, 30996, 19347, 173116, 248982, 43838, 147999,
    62059, 77429, 29902, 121701, 50967, 50542, 70323, 43488, 128634, 77121, 9033, 8474, 19622,
    207103, 81579, 136782, 99352, 70859, 134302, 26002, 1668, 179731, 45725, 32445, 24620, 38774,
    91917, 200935, 155352, 26096, 53631, 172941, 11019, 87850, 26670, 193252, 101193, 102808,
    154722, 183802, 26192, 253389, 81933, 147801, 174716, 44027, 52857, 121492, 46287, 115437,
    61786, 168732, 29002, 61931, 68194, 54283, 29010, 157394, 73743, 74167, 91388, 205804, 221491,
    219356, 177059, 219390, 151347, 256641, 136430, 253031, 181150, 159858, 248741, 247489, 4623,
    238728, 127039, 152725, 171268, 237672, 157965, 196091, 225331, 224605, 234216, 153229,
    111192, 179601, 183942, 63071, 111363, 114982, 212985, 173382, 183451, 173837, 215393, 211803,
    214344, 235119, 115084, 218961, 98888, 229381, 257338, 246188, 169372]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [16859, 64934, 107137, 22604, 158444, 167179, 184161, 63912, 118305, 28692, 167680, 140248,
    50732, 175829, 59256, 24036, 24152, 98002, 102075, 167822, 22912, 7982, 30976, 6926, 7745,
    24306, 149928, 78636, 18408, 229775, 108853, 195337, 92132, 173008, 92238, 222631, 159780,
    43648, 188672, 20019, 73856, 174035, 53803, 221392, 92478, 172971, 150002, 197780, 196988,
    134845, 55631, 241849, 189337, 166270, 161643, 218004]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [67956, 16859, 33528, 59256, 167179, 167822, 17142, 118305, 193221, 63912, 347, 59270, 50732,
    78187, 70572, 108853, 169405, 210896, 98002, 174491, 7982, 167285, 92132, 112367, 30976,
    174501, 196988, 6926, 24036, 7745, 24316, 68424, 24152, 78636, 17744, 201122, 213254, 43648,
    19153, 45856, 188672, 20019, 172971, 150002, 134845, 232138, 169610, 139462, 258236, 189337,
    161643]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [64934, 22489, 63912, 158444, 50332, 167680, 59256, 59289, 60214, 81379, 17142, 24036, 140248,
    347, 78187, 184910, 79801, 184703, 174491, 18065, 234021, 195337, 173008, 203978, 98002,
    30976, 42499, 81096, 108758, 65167, 61279, 24316, 24152, 78636, 118783, 102684, 218363,
    159780, 43648, 45794, 1716, 19153, 45856, 188672, 19895, 10918, 92666, 174035, 164798, 11275,
    109336, 107402, 213427, 82933, 88497, 169610, 4744, 55631, 139462, 189337, 166270, 255612,
    218004, 15542]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 67956, 33528, 17142, 59289, 59438, 140248, 347, 108853, 60214, 50848, 78187, 167285,
    169405, 195337, 79801, 70572, 193209, 72668, 174491, 7247, 60331, 210896, 112367, 98002,
    184910, 30976, 35840, 24042, 24316, 17744, 18065, 188736, 201122, 118783, 45794, 1716, 19153,
    45856, 142281, 164798, 134845, 213427, 88497, 169610, 4744, 103605, 5437, 258236, 255612,
    113570, 218004]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [6807, 64934, 179075, 25038, 22489, 6878, 50332, 16953, 50342, 31437, 97494, 25089, 50392,
    41994, 97891, 158444, 44317, 184552, 299, 149847, 22659, 38552, 7088, 29374, 108758, 31917,
    63861, 28035, 59238, 34085, 225222, 40871, 201254, 28896, 29225, 124919, 140248, 7465, 175792,
    128747, 225276, 44486, 234021, 43473, 192271, 18041, 91792, 27989, 162917, 207351, 64012,
    164213, 134190, 193572, 17875, 39858, 8023, 164148, 70988, 170117, 95950, 7175, 59709, 129392,
    71061, 157262, 92030, 50542, 65316, 84626, 24264, 201971, 60848, 222631, 19153, 105894,
    106041, 101971, 24316, 45025, 7638, 125110, 136782, 79801, 113631, 70323, 112338, 25699,
    107205, 179803, 2865, 99487, 19690, 45433, 194239, 176876, 170535, 122337, 122099, 107600,
    51336, 41216, 184703, 91711, 184457, 118783, 9656, 108869, 52005, 19085, 214384, 32445, 45794,
    1724, 224423, 72498, 52231, 147649, 47541, 26192, 179526, 106055, 96750, 125702, 109315,
    118733, 115433, 43838, 243630, 18688, 26880, 190275, 60596, 136353, 54200, 69682, 163122,
    73725, 73743, 2647, 53461, 164682, 183031, 108783, 25907, 41091, 119549, 189904, 151135,
    125244, 151596, 8715, 218363, 137995, 99344, 9717, 10918, 176839, 113217, 11019, 238684,
    154726, 136657, 52803, 47032, 86743, 40081, 147801, 109306, 24703, 180960, 196886, 66206,
    150000, 168732, 20289, 29002, 173124, 146930, 74052, 77419, 102606, 64580, 77119, 39233,
    81096, 41587, 54283, 62059, 65585, 157394, 4091, 93087, 47247, 9605, 64634, 77562, 138760,
    120467, 213427, 82933, 256641, 136430, 128029, 137446, 249424, 156003, 55249, 36271, 204277,
    83106, 122649, 255506, 199214, 116445, 139071, 110408, 13759, 47830, 228337, 241574, 215837,
    93740, 194197, 209851, 67385, 153147, 224564, 261911, 116827, 56320, 181547, 113091, 62698,
    141556, 165972, 236884, 14436, 223144, 244369, 37360, 219740, 179601, 224872, 186413, 242535,
    191354, 37405, 111367, 211748, 48954, 189337, 153628, 171892, 41711, 249664, 212266, 126302,
    230571, 208238, 15141, 255688, 163956, 255612, 201268, 197250, 228037, 191502, 215409, 218004,
    156081, 161693, 114178, 108005, 43284, 124125, 98644, 15542, 172141, 193196, 49369, 29332,
    154210]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [33523, 67967, 29125, 24006, 39786, 100706, 63804, 6904, 44152, 39811, 39798, 126890, 7025,
    59406, 77889, 16817, 97477, 120483, 178, 22296, 63930, 17090, 30889, 72667, 97911, 113164,
    146916, 63912, 137682, 91933, 25133, 44359, 45167, 137830, 39998, 24238, 42092, 141835,
    184672, 198861, 183802, 84505, 22939, 23180, 115135, 180722, 167282, 227396, 159454, 35275,
    52082, 188672, 138255, 128894, 102075, 24531, 8297, 8472, 180813, 179487, 19168, 192567,
    82238, 93202, 130279, 92729, 46283, 86586, 92896, 4005, 122026, 102917, 217191, 11650, 121636,
    157500, 175355, 247489, 258563, 199294, 163639, 75318, 253165, 171748, 14692, 132055, 199499,
    171938, 191414, 230185, 199718, 211119]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [21, 6904, 77889, 44152, 100704, 136247, 7025, 16817, 97477, 59406, 44195, 102062, 178, 59289,
    28384, 44359, 42035, 59807, 17090, 1188, 38900, 113164, 7247, 129257, 197524, 67981, 25185,
    1008, 149928, 8399, 120326, 17142, 50999, 18065, 7562, 106617, 51245, 42092, 203978, 178339,
    18398, 203960, 91811, 173008, 45856, 188672, 183802, 60214, 50967, 23180, 24152, 45260,
    175846, 18053, 77121, 22856, 115135, 180722, 29683, 78645, 167311, 59906, 8474, 184936,
    180813, 73164, 179731, 198861, 46548, 174716, 109336, 10205, 167393, 217459, 90784, 138255,
    82606, 68379, 95975, 80740, 184577, 159076, 28189, 8273, 125445, 117754, 91937, 34967, 9746,
    2981, 91917, 102808, 130279, 81933, 221392, 112521, 30123, 46287, 256247, 175896, 217191,
    212929, 77429, 29902, 175355, 219390, 151347, 236731, 181150, 247489, 218741, 254907, 5258,
    197081, 140785, 193531, 216838, 104129, 153385, 106467, 6137, 15070, 173382, 173837, 171938,
    191414, 201611, 144716, 246188, 211119]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [59088, 21, 24006, 67967, 100704, 39786, 63804, 39811, 44152, 39798, 77889, 59406, 95805,
    167151, 22367, 63767, 22296, 28384, 22611, 18065, 201868, 113160, 16817, 59289, 134212, 91559,
    973, 39998, 115135, 91811, 91933, 149928, 45167, 25366, 113173, 38724, 22856, 112837, 42092,
    24273, 59727, 9071, 120977, 188672, 138255, 60214, 84505, 22939, 17596, 41154, 8472, 159454,
    150924, 1906, 179487, 1670, 198861, 217127, 228177, 193697, 130279, 52751, 4005, 119929,
    53287, 54298, 10819, 181243, 254907, 258563, 208921, 163647, 75318, 171748, 27615, 230605,
    106295, 105064, 172158, 141599]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [21, 33523, 39798, 100704, 63804, 107146, 44152, 136247, 63767, 145440, 63985, 59406, 97477,
    22367, 59385, 127422, 28384, 17142, 59289, 67981, 167187, 50999, 18065, 72667, 17090, 7247,
    91559, 106617, 29683, 102062, 25366, 68379, 7562, 180722, 203960, 8399, 174491, 973, 17596,
    115135, 91815, 78645, 1906, 183802, 25133, 60214, 50967, 172808, 1188, 45167, 175846, 59838,
    59805, 59727, 167311, 169405, 184937, 159454, 52017, 120977, 45898, 167393, 93038, 82606,
    38900, 1275, 65050, 178339, 159076, 18289, 8474, 66673, 163688, 136563, 1446, 213156, 127786,
    70859, 180813, 1668, 35275, 2256, 228177, 193697, 102545, 130279, 81933, 109336, 10216,
    203456, 175896, 203201, 54298, 69383, 54867, 248161, 90210, 219390, 88497, 218741, 181243,
    169610, 254907, 36381, 48083, 163647, 219726, 196224, 230025, 80587, 173837, 171938, 37641,
    230605, 211960, 226915, 63408]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 6807, 42319, 6851, 22337, 97477, 7025, 50342, 127422, 184552, 44152, 136247, 25366, 25185,
    38552, 134053, 172726, 31437, 25089, 17338, 67981, 97494, 22659, 102062, 299, 167187, 17090,
    59289, 347, 50392, 149847, 140248, 50999, 162774, 78284, 29374, 124919, 8399, 7562, 115135,
    180722, 189699, 78187, 60331, 106617, 175792, 51245, 29683, 207351, 169405, 42035, 162917,
    99323, 210070, 22980, 170117, 120326, 17142, 28552, 38900, 164067, 85667, 192271, 1188, 17588,
    17744, 59817, 167311, 59906, 43473, 70745, 18041, 141776, 8273, 18289, 24316, 60214, 50542,
    125110, 84626, 247332, 28017, 188736, 203978, 113631, 66258, 65167, 51336, 41216, 95975,
    174491, 50967, 64277, 31350, 45260, 175846, 164213, 7247, 178339, 18398, 18065, 184876,
    125445, 108877, 8715, 34967, 210896, 92084, 176435, 46548, 142281, 79801, 185212, 136353,
    93038, 184577, 17737, 43488, 91792, 65050, 18053, 77121, 84449, 117674, 9033, 120908, 184936,
    118783, 163688, 136563, 207103, 81579, 91937, 179803, 180813, 1668, 179731, 2981, 32463,
    206024, 19153, 45856, 91917, 147649, 176876, 183802, 125702, 109336, 180960, 46287, 125734,
    43838, 92932, 69682, 113945, 26958, 81274, 54283, 77429, 183031, 41241, 1275, 91711, 159076,
    8474, 86362, 90917, 119971, 213156, 84542, 127786, 125244, 52005, 70859, 164516, 125478,
    108551, 183042, 32445, 34667, 45794, 2256, 87850, 101193, 72498, 194239, 52231, 190092,
    130279, 26192, 253389, 47036, 86743, 106055, 81933, 41478, 24703, 81959, 121492, 52891,
    115437, 168732, 167393, 29002, 61844, 243630, 175896, 82021, 122341, 11986, 19459, 74052,
    170554, 54200, 217193, 239717, 77119, 211297, 29902, 73743, 53461, 93087, 47247, 64634, 77562,
    120467, 219356, 203644, 219390, 213427, 88497, 249424, 159858, 247489, 4623, 218741, 181243,
    204277, 169610, 4744, 232917, 138999, 237684, 157835, 93740, 236214, 241847, 110706, 56105,
    67389, 30356, 5437, 43126, 237854, 159316, 56417, 140785, 193531, 215331, 162543, 224747,
    216838, 75343, 94436, 111367, 63075, 94501, 173382, 173837, 215393, 135505, 214344, 15129,
    94605, 171938, 191416, 186507, 255612, 250121, 113570, 218004, 166409, 153893, 156081, 114178,
    206389, 156430, 139799, 260874, 246188, 218545, 260580, 211119]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [25038, 100704, 77889, 179075, 95837, 6904, 7088, 16817, 50332, 44195, 59406, 28384, 158444,
    22739, 383, 81379, 225222, 118994, 115151, 59807, 31917, 101971, 7465, 129257, 89682, 108758,
    1008, 41151, 65316, 24521, 17875, 184457, 9656, 102339, 134302, 73164, 68468, 214384, 102808,
    10205, 18688, 184703, 107205, 92666, 130016, 81906, 147801, 3824, 112521, 256247, 248982,
    61931, 190275, 70463, 81096, 157394, 138640, 180232, 177059, 82933, 181150, 122649, 209851,
    234216, 189337, 15070, 208238, 235119, 115084, 218961, 191502, 196363, 15542, 257224]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [33528, 187310, 66, 25038, 95837, 6904, 221318, 16817, 44195, 59406, 219, 120483, 22739, 81379,
    70572, 225222, 17028, 115151, 59807, 31364, 118994, 125045, 167285, 8382, 28398, 72668, 31917,
    101971, 50848, 102129, 30976, 193209, 383, 41151, 89682, 70961, 151135, 134302, 195475,
    184910, 231875, 173116, 35840, 1008, 136731, 24521, 135972, 102339, 107205, 73164, 9717,
    141929, 164798, 196964, 61786, 256247, 248982, 61931, 18739, 70463, 190224, 26987, 221491,
    177059, 181148, 171089, 158108, 234216, 235119, 218961, 181735, 191502, 257224, 169372]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [100704, 63767, 179075, 145440, 63804, 219, 28384, 22367, 95837, 72653, 50848, 184604, 16967,
    16953, 119828, 108832, 225222, 65316, 91559, 44298, 31917, 973, 172808, 7175, 7465, 39858,
    225276, 72678, 17875, 9656, 64524, 101971, 41151, 24521, 27981, 115052, 38650, 184457, 159454,
    231875, 173124, 163380, 156804, 18688, 190275, 45016, 29225, 136731, 45167, 25699, 164166,
    135972, 151135, 151596, 237586, 9200, 228177, 174716, 67018, 10216, 256247, 77419, 81096,
    138640, 54867, 177031, 180232, 136430, 181148, 128029, 253045, 71877, 227587, 122649, 209851,
    103942, 180077, 234216, 258236, 153628, 49050, 123647, 67622, 57396, 226915, 196363, 144737,
    154210, 63408]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [33528, 100704, 66, 179075, 187327, 63767, 95837, 97831, 219, 28384, 70572, 31228, 25083, 426,
    225222, 50848, 90897, 16967, 96075, 96023, 44298, 41107, 973, 72678, 38650, 102129, 18110,
    192244, 167285, 64524, 68078, 101971, 167256, 115052, 24143, 102339, 19056, 127205, 231875,
    156804, 190275, 40458, 7175, 29225, 136731, 65964, 89682, 214774, 135972, 127765, 237586,
    73164, 53526, 52065, 141929, 9200, 228177, 107715, 130016, 184064, 66569, 256247, 248982,
    65566, 70463, 108181, 138640, 181148, 253045, 71877, 227587, 235368, 200440, 123647, 176371,
    161644, 57396, 124125, 257224]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat := [6797]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, 1, -2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [8, 21, 63767, 23976, 100704, 30853, 33550, 184552, 135849, 107146, 70701, 50430, 67981, 149847,
    29374, 225222, 167187, 59416, 25185, 72653, 78284, 31917, 25366, 59289, 140248, 7566, 72678,
    40959, 197498, 207341, 155318, 124919, 106617, 91559, 113623, 66258, 60180, 200700, 29225,
    25907, 34345, 18065, 164233, 174243, 24143, 79720, 95986, 1082, 91711, 129392, 91792, 98986,
    203960, 108832, 207351, 973, 43473, 45107, 33749, 112338, 164213, 29683, 86038, 17596, 41241,
    45167, 113175, 51196, 8273, 59906, 108783, 25507, 59898, 64148, 1789, 172808, 7175, 66132,
    24316, 60060, 18322, 7638, 98161, 70745, 118418, 22832, 51633, 184876, 136571, 29161, 78846,
    78914, 112851, 195405, 18427, 61343, 189208, 66673, 118783, 34695, 159454, 84542, 125244,
    81725, 45665, 184487, 26006, 206447, 1670, 125478, 60904, 35283, 26471, 92030, 52017, 60933,
    99410, 175058, 46512, 125566, 219143, 228177, 106041, 29995, 80879, 184457, 163688, 198793,
    179866, 217127, 92084, 45794, 2256, 184995, 115262, 2301, 114468, 179498, 183285, 241800,
    101193, 52231, 248436, 26192, 93260, 106055, 81933, 109315, 203456, 119914, 74002, 150000,
    99642, 168732, 125357, 20289, 256247, 40157, 163380, 119929, 20374, 92949, 69650, 82466,
    64544, 190275, 170554, 121100, 90159, 81272, 73725, 121688, 69383, 141115, 82624, 1831, 28763,
    68118, 138540, 61129, 3110, 150382, 234080, 46937, 210110, 114565, 190092, 47541, 134757,
    157321, 42485, 35500, 24703, 9476, 180962, 67018, 10216, 227268, 74327, 152064, 168469,
    158583, 52977, 61826, 11397, 125764, 101253, 237276, 240249, 92989, 125809, 125372, 18688,
    19459, 10472, 136353, 210809, 157383, 66602, 163122, 66613, 65585, 127459, 29898, 4095, 47657,
    93087, 246341, 84797, 120061, 66476, 125702, 115570, 225289, 159154, 70474, 53287, 102606,
    71652, 41595, 42048, 107406, 240146, 256769, 54867, 77562, 262000, 251051, 177031, 242410,
    74710, 118602, 77625, 254870, 125877, 169424, 219390, 228858, 255467, 181148, 262018, 86850,
    258885, 155979, 213570, 163460, 12768, 253045, 71877, 106872, 235567, 218741, 67209, 181243,
    36271, 177229, 235339, 260732, 236757, 231912, 103596, 62367, 185764, 185790, 86885, 257307,
    88718, 244179, 74761, 127243, 199214, 181350, 74885, 4859, 85930, 217719, 222813, 42840,
    260926, 136439, 210272, 122795, 127067, 27285, 216763, 143346, 114773, 36730, 204469, 262037,
    225910, 162494, 157909, 56027, 116690, 179597, 36922, 110706, 119762, 209851, 158036, 207891,
    262059, 262064, 204528, 175174, 14094, 245926, 5472, 207954, 165825, 97025, 37063, 37078,
    211549, 131573, 161050, 167562, 169789, 163196, 216533, 113091, 181653, 236867, 183437,
    206634, 258519, 171662, 194634, 144110, 177577, 212871, 14436, 14472, 48508, 32982, 123412,
    108708, 123461, 219726, 162601, 5768, 171748, 173298, 244572, 123627, 33013, 163323, 106222,
    183962, 243000, 132170, 41649, 248363, 6079, 226828, 41711, 132361, 261973, 97737, 117320,
    218326, 27615, 113802, 67608, 252785, 254069, 99157, 250134, 210524, 206689, 199635, 237983,
    252194, 206713, 215409, 230185, 218004, 63276, 243962, 186670, 262087, 114178, 212049, 243969,
    196363, 206389, 238063, 231584, 257016, 111663, 197466, 247308, 177911, 232616, 15540, 212099,
    230233, 257414, 111727, 57621, 144772, 63408]
private theorem eq44 : m0 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -1, -2) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [59088, 179075, 22260, 27920, 63804, 24006, 22396, 39798, 97494, 25047, 50392, 158444, 28384,
    16953, 303, 41994, 38532, 50342, 17222, 145440, 22367, 50315, 202, 44307, 40871, 208753,
    28035, 97843, 151798, 22460, 25699, 134212, 91815, 64101, 120801, 183733, 69093, 59838,
    106538, 156713, 179112, 184247, 236645, 45025, 170066, 29914, 59709, 24273, 17184, 44941,
    1308, 45016, 18041, 193597, 136264, 112369, 1222, 167311, 51336, 25457, 41011, 51148, 200721,
    169560, 217365, 200903, 217339, 105892, 26037, 60214, 24531, 175266, 91682, 59727, 10847,
    81519, 114267, 151596, 8715, 198343, 60852, 72492, 121007, 34675, 170448, 102545, 141421,
    52261, 160466, 130239, 43838, 30220, 108066, 86800, 146454, 39296, 70323, 7185, 121738,
    170247, 218597, 189904, 66295, 129855, 34967, 35275, 151933, 192501, 120977, 8547, 79801,
    120065, 66909, 11840, 35457, 182280, 118527, 142308, 102879, 98215, 3986, 243630, 92961,
    74052, 107600, 69682, 77419, 32695, 88236, 64580, 81096, 46315, 120467, 90210, 262107, 148111,
    55044, 195809, 254907, 260899, 142866, 150147, 250947, 78254, 123126, 223943, 236884, 123391,
    186330, 30536, 204830, 14924, 111367, 27564, 254729, 94761, 117367, 258166, 181809, 208440,
    106295, 163278, 193196]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -1, -4) (1, 1, 0) c45
  = m45 := by decide +kernel
private noncomputable def c46 : List Nat := [6797]
private theorem eq46 : m45 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -1, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [169376, 44152, 28420, 97477, 33962, 97831, 29570, 28454, 188273, 219, 225276, 318, 127422,
    102062, 68379, 175792, 59219, 22532, 65167, 101971, 1115, 7247, 140294, 233213, 176622, 42035,
    127855, 44298, 44322, 64028, 65316, 159076, 183711, 128791, 170117, 213156, 127784, 2829,
    2494, 156804, 38552, 118267, 174491, 1188, 41002, 1122, 175846, 7258, 84814, 169405, 120908,
    9656, 151135, 2811, 212132, 108551, 19151, 142356, 99237, 73794, 142281, 31313, 141340, 92932,
    122337, 203201, 60708, 47247, 32377, 9605, 109184, 138760, 219342, 169610, 83081, 142856,
    235669, 48083, 239450, 194655, 196224, 227969, 67549, 187578, 80587, 230605, 247182, 175747,
    95005]
private theorem eq47 : m45 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -3, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [6797]
private theorem eq48 : m45 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -1, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat := [6797]
private theorem eq49 : m45 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -3, -8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 24 m49 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [169376, 22260, 22396, 97477, 25047, 97494, 50392, 28454, 28420, 50342, 202, 102062, 28384,
    172726, 17222, 68379, 44298, 303, 426, 97831, 219, 22460, 127422, 42035, 22815, 22532, 97843,
    189100, 64136, 78187, 194024, 105859, 80748, 50848, 99323, 183733, 164067, 162917, 159076,
    140294, 183711, 106538, 760, 1308, 1188, 44975, 18041, 25699, 247332, 141776, 65870, 151798,
    176622, 77121, 84626, 193578, 51026, 233213, 40458, 193597, 17737, 170066, 7247, 18055, 8399,
    170117, 60214, 50542, 2683, 125110, 45260, 7258, 25457, 34039, 197505, 69093, 91815, 192244,
    18289, 167311, 164368, 127855, 167256, 125006, 72999, 169405, 121738, 60786, 119971, 204026,
    151596, 70859, 210896, 19153, 217339, 99237, 26037, 3079, 187952, 170535, 160466, 203201,
    113495, 51336, 174491, 112369, 175846, 175266, 9033, 10833, 86362, 170247, 90917, 192273,
    9654, 170417, 213156, 127784, 71400, 33739, 65222, 179803, 188810, 8770, 34967, 2141, 108551,
    99473, 34667, 26518, 9200, 121007, 142356, 194239, 31313, 226639, 253389, 32597, 193267,
    52891, 64524, 2494, 3994, 156804, 243630, 53131, 30220, 26958, 108076, 47247, 32377, 65167,
    136731, 84814, 85667, 164166, 157220, 189904, 60848, 66723, 52005, 169560, 53526, 32445,
    19151, 142281, 164565, 30050, 238684, 11840, 141340, 47036, 81959, 121486, 28977, 74282,
    66206, 98215, 69340, 169905, 67031, 231782, 43838, 82021, 70419, 11986, 65566, 175955, 115661,
    19487, 74081, 113945, 32695, 88236, 53349, 54283, 170645, 173223, 82112, 211322, 39981, 29030,
    195599, 146454, 237062, 109184, 247756, 138760, 88497, 249424, 221520, 178579, 90340, 135119,
    169610, 142856, 142866, 235669, 55554, 150147, 250947, 238748, 202328, 74948, 237684, 231468,
    203363, 157845, 99846, 67389, 244821, 104000, 110822, 97700, 43126, 21274, 237854, 21340,
    193531, 204723, 215331, 162543, 224747, 126270, 197920, 196224, 37360, 204830, 230025, 153411,
    67549, 258236, 249664, 123647, 173837, 63135, 260983, 255612, 113570, 245684, 153893, 63319,
    57396, 226915, 6573, 95005, 211115]
private theorem eq50 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -3, -4) (1, 1, 0) c50
  = m50 := by decide +kernel
private noncomputable def c51 : List Nat :=
  [59088, 42319, 179075, 63804, 59385, 145440, 22659, 41994, 38532, 29570, 347, 115135, 180722,
    225276, 50315, 318, 25083, 16953, 72434, 98970, 208753, 44152, 188273, 17090, 101971, 1122,
    175792, 128791, 26378, 44941, 41002, 178339, 59709, 59727, 170320, 200125, 102879, 53153,
    16967, 45016, 27981, 43488, 1222, 168961, 120908, 178311, 129580, 72492, 46488, 120065, 32556,
    179757, 130239, 61878, 92932, 2522, 69682, 81096, 82606, 165335, 83081, 122649, 192801,
    239299, 180077, 187578, 236339]
private theorem eq51 : m50 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -5, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [42319, 179075, 22337, 66, 6851, 70572, 95837, 31228, 44152, 22659, 59385, 136247, 41107, 28552,
    68307, 64956, 347, 1122, 150491, 72399, 173968, 178339, 96075, 175792, 125010, 188273, 318,
    25083, 44424, 41002, 60753, 180722, 96023, 18110, 188792, 170320, 17090, 17727, 43488, 51245,
    59817, 38650, 72943, 184679, 109045, 120908, 2981, 32461, 200902, 248982, 16967, 68078, 17980,
    184577, 65050, 168961, 8474, 214774, 127765, 2811, 100805, 52065, 150515, 73185, 91917,
    147774, 179757, 130016, 66938, 101827, 102879, 35860, 86780, 77429, 3648, 169348, 136999,
    224334, 130906, 94501, 214344, 260874]
private theorem eq52 : m50 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-1, -7, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [6797]
private theorem eq53 : m50 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -5, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [59088, 187310, 66, 29209, 33605, 70572, 64956, 158, 59401, 28552, 63985, 44428, 25067, 59152,
    347, 24107, 41107, 198269, 125010, 29389, 25083, 16953, 17324, 208757, 120733, 17538, 115144,
    18110, 184679, 106546, 16967, 17184, 17727, 44941, 173968, 45091, 72434, 43516, 106395, 39936,
    248982, 211243, 91513, 1113, 60753, 43488, 38900, 178339, 109045, 120908, 18464, 136804,
    119987, 51998, 66084, 129855, 176790, 150515, 192501, 136852, 134286, 11129, 150061, 81096,
    60708, 165335, 250513, 157783, 221031, 217829, 123218, 230060, 153776, 247643]
private theorem eq54 : m50 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -7, -8) (1, 1, 0) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 24 m54 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [6797]
private theorem eq55 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -1, -4) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat := [6797]
private theorem eq56 : m44 ||| fastAccum 5865 maskTab 15 pool (2, 1, 4) (-3, -3, -4) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,7,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,5,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,7,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,5,-8) (1,1,0) R04.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,3,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,3,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,1,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,3,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,1,-8) (1,1,0) R04.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,1,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,7,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,5,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,7,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,5,-8) (1,1,0) R04.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,3,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,3,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,1,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,3,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,1,-8) (1,1,0) R04.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,1,-4) (1,1,0) R04.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,1,-2) (1,1,0) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-1,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-3,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-1,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-3,-8) (1,1,0) R04.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-1,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-5,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (2,1,4) (7,-7,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-5,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (2,1,4) (5,-7,-8) (1,1,0) R04.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-3,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-1,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-3,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-1,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-3,-8) (1,1,0) R04.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-1,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-5,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (2,1,4) (3,-7,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-5,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-7,-8) (1,1,0) R04.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-3,-4) (1,1,0) R04.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (2,1,4) (1,-1,-2) (1,1,0) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done43 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,1,-2) (1,1,0) R04.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq43
    sp43
private theorem done46 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-1,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-3,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-1,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-3,-8) (1,1,0) R04.union m45 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq49
    sp49
private theorem done45 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-1,-4) (1,1,0) R04.union m44 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq45 done46 done47
    done48 done49
private theorem done51 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-5,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-7,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-5,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-7,-8) (1,1,0) R04.union m50 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq54
    sp54
private theorem done50 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-3,-4) (1,1,0) R04.union m44 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq50 done51 done52
    done53 done54
private theorem done55 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-1,-4) (1,1,0) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (2,1,4) (-3,-3,-4) (1,1,0) R04.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done44 : Certified 17 23 dirs17 dirs23 (2,1,4) (-1,-1,-2) (1,1,0) R04.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done50
    done55 done56
private theorem done0 : Certified 17 23 dirs17 dirs23 (2,1,4) (0,0,-1) (1,1,0) R04.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done44

theorem complete : Certified 17 23 dirs17 dirs23 (2,1,4) (0,0,-1) (1,1,0) R04.union 0 :=
  done0

end Sun273568.Quad.Geo2.R04.NegZ
