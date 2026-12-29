/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R10Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R10Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R10.PosX
/-- Packed bitset 0 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask0 : Nat := sunMask% [
  "g19/09f81feefeefcc5c4f0c1cff4f5c4fcddccf0c1f0f0f1a2f0c3f0fffffffaabeaf18fa8f1a182g12/0",
  "f8180ffffff8889a8088f8044e5c444c5c41fe18004f19ffcddcef8c1d0a6a3a26083f023abaa88f9ca8f8",
  "fa808a183fffffff4fdc6g216/44cfe4ffffff808fa0008fa0cccdeccccdec10c1af06f1affffffff0c1e0",
  "44c5f4ffffffaaabaa888ff80fcfb0008ff2fffffff4fde4g110/9999fffffffa898ffffffffecdccfeefe",
  "efac988fefbaffffdddfaf9c8fb89a8facbf8fbffaaff9988fa8fa8faabeffffffffeffee23afffffffff8",
  "39ff1ffffff55ffff67eff755cff58ffff5cddffff1cff1998ff9219ff9fbaffba98ff9018ff1018ff3fff",
  "ffff5fff5408180fffffff0c180g13/4c7c450c19054f985ccddfcf1d1f3ffffff6fa3f267e7efc88f88c0",
  "8fa040f182g12/66f5dfffffffa689c0228fc066c5c4e6c5c432c1cff6f1d4fffdccfbf9d9a281f1228bf0",
  "2fa7e2eecdec2a8fe0f289f2fffffff6fdc40f8fc0ffffff8f9f800fcf804fcfc6ffcfc49fcf804fff94cf",
  "ffccffcfc81fafa07ffff4afbfaa8fff880f8fafff9f93g10/c444e5c4ffffff91b191ffffffeeefee44e5",
  "c4f4e5f406f1c4cdfdccf0f5c410a1a0ffffff22a3a2g25/4fdcc0c818g13/26ffe2eeefee44edc414c180",
  "44f5c4ccdddcffffff04a1a03483f0f6f3a2ffffff048fa0048182fffffff4fdcce3f7aaffffffeaa7af66",
  "efee66efee66e7ee72f7aa66f7affefffefae7ea62a7aa62a7fa62efaaffffff62ffaa66e7eefffffff7ff",
  "feg108/95adc4ffffff9dab8c14ef85ffffffdfedcc14e984ffffffdcfdccf4ebcf14a9a434fbf4b6afaf9",
  "cfd8cffffffb4f99eg12/cfc5c5ffffffcfc5cfffdfd5dfc5c5efe5c5ffffffeff5d5dffdcdffffffffcff",
  "5ffc7f7efefffefffefefefe5ffc5c7g10/cd008980fffffff88988018f8f76efe646cfdcf1d98015f995c",
  "cdfccf8c9c822aba2308bf066efee88f988258fa4008982fffffff5ffc621919ffffffff4919f64dfff66f",
  "fff76f7ff7ff5df64f39fecdddfffd1df6091bf28f3ff22b3bfb8fb9fb99fbg14/5fddf88899fffffff98a",
  "b9fffffffcccddfdccddf98c99fccfdffccddfff8c9ff8889ffa88bffafabbf8f89bf888fbf888d9ffffff",
  "ffefddfa499acffffff9081a880cfa8fccdecc4c5ec98e1a884f1acccfdecf8c1e9c0c1a8b08bf8a2a3baa",
  "a89a8848faf8081aafffffff4fdec93919fffffffbf9191939f9157d5f55fd5d513dfd117ff9ddffddff3d",
  "1df1391f177d7f533b3b39b999bf7dfff139193fffffff7fdd5g12/a0838033ffb364c5c464c5f430c1802",
  "6f3a6ecddccf0f1d03085a12183f0a2a3a2ffffffb99fb9eccfcefffffffcfdcf40818fffffff808180008",
  "f8045c5fccccdcc11d59f04f194dcddccf2f3e20081af2083f0e2a3a2eaabab0f8faf88899afffffff4fdc",
  "45991d1ffffff8893c0088fc06ee7ef4cc5c4dcfdcc0ef3c4g13/ccff42883f13aa3e2888fefffffff0a81",
  "c2fffffffeffe646c5cfffffffc6cdcfcecfcff6c5cf46c7cf57d5df56f5cffffffff6c5cf46cfef66c7ff",
  "e6e7efcecdcfc6efef46c5cffffffff6fdff0f8984ffffff88898c00df864cc5c44fc5c454f5c41df195cc",
  "ddccf4f5e4ffffff2f8bfc22a3a68f898c008fa4088f86g13/1a1f0fffffff5a184f1ef88f7f5c4f5e7c4f",
  "1e190f5f1a4fdfdfcf5e5c4f1a1a0ffffffffa3a2ffa98bffafa0f5a196fffffff5fdc6g108/cccdddffff",
  "ff808594888f9c44c5d444c5d454c5d426f7b6ccdddcg12/20a7f422a7bfbaafbef88fff208f96fffffff4",
  "fff4"]

/-- Packed bitset 1 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask1 : Nat := sunMask% [
  "g19/09f81feefeef4c5c4f0c18ff4f5c4fcddccf0c1f0f0f1a0f083f0fffffffaabaaf18fa0f18182g12/0",
  "f8180ffffff888988008f8044c5c444c5c41fc18004f19ffcddccf0c1d022a3a22083f023a3a288f9888f8",
  "fa8008183fffffff4fdc4g216/44cfe4ffffff808fa0008fa0cccdeccccdec10c1af04f1affffffff0c1e0",
  "44c5f4ffffffaaabaa8889f80f8fb0008fb2fffffff4fde4g110/9999fffffffa898ffffffffecdccfeefe",
  "efac988fefbaffffdddfaf9c8fb89a8fa8bf8fbffaaff9988fa8fa8faabaffffffffeffee23afffffffff8",
  "19ff1ffffff45ffff67eff755cff50ffff5cddffdf1cff1898ff9219ff1fbaffb898ff9018ff1018ff3fff",
  "ffff5fff5408180fffffff08180g13/4c5c450c19044f185ccddfcf1d1f1ffffff6fa3f267e7efc88f8840",
  "8fa040f182g12/66f5dfffffffa281c0228fc066c5c466c5c432c1cff6f1d4effdccfbf9d92281f12283f0",
  "2fa3e2eecdcc228fe0f281d2fffffff6fdc40f8f80ffffff8f9f800f8f804fcfc4ffcfc41fcf800fff94cf",
  "dfccffcfc00f8fa06ffff4afbfaa8fff880f8fafff9f93g10/c444e5c4ffffff91b191ffffffeeefee44e5",
  "c4f4e5f404f184cdfdccf0f1c000a1a0ffffff22a3a2g25/4fdc404818g13/26ffa2eeefee44c5c414c180",
  "44f5c4ccdddcffffff0481a02483f0f6f3a2ffffff048fa0048182fffffff4fdc463f7aaffffffe2a7af66",
  "efee66efee66e7ee72f7aa66f7afeefffef2e7ea62a7aa62a7fa62afaaffffff62ffaa66e7eefffffff7ff",
  "feg108/15a984ffffff9da98c14af85ffffffdfedcc14e984ffffffdcfdccf4e9cf14a9a434fbf436afaf9",
  "cf98cffffff14f996g12/cfc5c5ffffffcfc5cfffdfd5cfc5c5cfc5c5ffffffcff5d5cffdcdffffffffcff",
  "5ffc7f5efeff7efffefcfcfe5ffc5c7g10/cd008980fffffff88988018f8f66efe644cdd4f1d98015f995c",
  "cdfccf8c9c822aba2208bf066efe688f988018fa0008982fffffff5ffc421919ffffffff0919f64dfff66f",
  "7ff66f7ff7fd5df24f19fecdddfffd1df2091bf20f3ff22b3bfa8f99fb99fbg14/5fddf88899fffffff888",
  "99fffffffcccddfcccddf98c99fccfdffccddfff8c9df8889ffa88bffafabbf8f899f888fbf88899ffffff",
  "ffcfddf8091a8ffffff8081a8808fa8fccdecc4c5ec90c1a884f1acccfdecf0c1e98081a8a083f8a2a3ba8",
  "889a8808faf8081aafffffff4fdec13919fffffff9f9191139f9157d5d55fd5d513df9117ff95dffddff3d",
  "1df1391b177d7f533b3b39b9999f7dfff139193fffffff7fdd5g12/a0818033ffb364c5c464c5f430c1802",
  "6f3a6ecddccf0f1d02081a12183f022a3a2ffffffb99fb9eccfcefffffffcfdcf00818fffffff808180008",
  "f8045c5f4cccdcc11d19f04f194ccddccf2f3e20081af2083f022a3a2aaabab0f8faf88899afffffff4fdc",
  "41991d1ffffff8891c0088fc06ee7ef4cc5c4dcfdcc0cf1c4g13/ccff42883f12aa3e28889cfffffff0881",
  "c2fffffffeffe646c5cfffffffc6c5cfcecfcff6c5cf46c5cf57d5df46f5cffffffff6c5cf46cfef66c7ff",
  "66e7efcecdcf46cfef46c5cffffffff6fdff0f8184ffffff88898c009f8444c5c44fc5c454f5c415f195cc",
  "ddccf4f5c4ffffff2f83f422a3a68f898c008fa4008f86g13/1a1f0fffffff1a180f1af80f5f5c4f5e5c4f",
  "1e190f5f184fdfdfcf5e5c4f1a1a0ffffffffa3a2ffa989ffafa0f1a192fffffff5fdc4g108/cccdddffff",
  "ff808594888f9c44c5d444c5d454c5d426f7b6ccdddcg12/2087f422a7bfaaafbef88fbf008f96fffffff4",
  "fdf4"]

/-- Packed bitset 2 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask2 : Nat := sunMask% [
  "g39/bg21/3fbfffbfbg13/bffffffffbffbg15/bf7g12/3fbg18/bg20/bfbbffffbbfbg11/bffffff3fbff",
  "7g233/5g14/9ffbdfddfdffdffffffbg20/5g23/7ffff5g17/dg111/bg22/dg12/bg19/dff9bfffffbfbff",
  "ffffffdff9fffffdg19/3g54/dfff9b9fffbbbg10/ddffffdfff5ffbff7fffffff5fff5f1g29/5dg23/dg1",
  "1/bfffffffffdfdffffdg40/bffffbg36/bbg33/3g17/5g12/dfdfffdfdffffffff7g42/dg28/dfffffdg2",
  "9/dg23/dg161/bg12/7g12/7g28/77bg154/5fdfdg27/dfdfffbg71/df7g14/dfffffddfdfffff7g26/dg4",
  "4/df7g88/7g18/1g60/dffffbfbffffffffbdfffffdg23/bfbg20/dfffffddg28/99bfffbfbbffffffffbf",
  "fffffdffffdg18/5g16/dfdfffffdfffd5dg26/ddfdg15/bg24/5fffdg139/7dg29/bg29/dg124/9fff9g6",
  "0/bbbbfbg18/bfbdg125/dg14/bfdfffffddg29/dg10/bbffffffffbg11/bg42/7fffdg29/df1bg26/dffb",
  "g10/5g130/dfdfffffffffdffdg32/bg11/bg11/3fbff7g11/5"]

/-- Packed bitset 3 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask3 : Nat := sunMask% [
  "g83/bffffffffbg20/7g54/bfbg20/bffffffbfbg236/7g18/dfddfdffdg27/dg23/7ffff7g129/bg55/df",
  "f9g17/dff9g25/bg54/dfff9b9g26/7fffff7g43/ddg23/dg69/bg76/3g17/7g12/dg59/dg88/dg161/bg5",
  "6/bg192/bg73/7g20/ddfdg32/dg215/dg15/bg30/bfbg56/bbbg63/dfffffffdfffdddg26/ddfdg15/bg1",
  "69/dg59/dg124/bfffbg84/bfbdg140/bffffffffdg50/bg11/bg42/7fffdg29/dg174/dg11/dffdg44/bg",
  "11/bg17/"]

/-- Packed bitset 4 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask4 : Nat := sunMask% [
  "g39/bg43/bffffffffbg344/5g18/dffffdfffffffffbg20/dg23/7ffff7g152/dg32/dff9g17/dff9g80/",
  "dfff9f9g17/dffffffff7ffbg47/dg23/dg23/dg45/bg41/bg52/5g12/dfffffdfdg51/dg34/dg53/dg218",
  "/bg156/dfdg33/bg73/7g20/dffdg32/dg215/dg15/bg32/bg56/bfbg15/bg47/dfffffffdfffdfdg26/dd",
  "fdg15/bg169/dg59/dg128/9g84/bfbg260/dg29/dg32/bg141/dg11/dffdg44/bg11/3fbg15/"]

/-- Packed bitset 5 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask5 : Nat := sunMask% [
  "g437/7g14/9ffbdfddfdffdffffffbg20/dg23/7ffff7g17/dg167/dff9g17/dff9g25/3g54/dfff9bg18/",
  "dffffffff7g17/df7g29/ddg23/dg21/dg47/bffffbg89/7g12/dfffffdg53/dg88/dg217/7bg154/7g37/",
  "bg73/7g14/dfffffddfdg32/dg44/dg109/bg60/dg15/bg30/bfbg27/dg28/b9bg15/bg30/7g16/dfdffff",
  "fdfffd5dg26/ddfdg15/bg24/7g143/7dg59/dg124/bfffbg84/bfbdg140/bffffffffdg50/bg11/bg42/7",
  "fffdg29/dffbg29/bg10/5g130/dfdfffffffffdffdg44/bg11/bfbg14/d"]

/-- Packed bitset 6 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask6 : Nat := sunMask% [
  "g113/7g12/7g71/7g257/dg35/7g23/7ffff7g185/dg20/dffdfffffdg74/dg28/dfff5g19/dg29/5g24/d",
  "g23/dffffdg135/5g18/dg10/7g42/dg34/dg29/dg23/dg373/dg33/dg77/7g29/7g259/dg137/dg16/dg1",
  "1/d5dg26/dg187/7dg59/dg472/7fffdg29/df7g172/dg11/dg77/"]

/-- Packed bitset 7 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask7 : Nat := sunMask% [
  "g22/d1fffffeffcfd4ffebffffffd4ffffffffcbf8fffbf2fffbf1fffffffffbfaffaff8ffafdg342/5g18",
  "/dffffcfffffcbfffff3g17/5ffff4ffffffbffffe9ffff8ffffff1g154/cffffeeffebag16/be8fffbaaf",
  "ffbf9ffffffffdbc8ff8fa8ffefeg123/8fadg26/cfec7fefff5fffadffffffffdffbffffff7fbffb7fefe",
  "fdfcfb8dfcffcffffag16/7g19/c7fffffffe7ff7fe3fffff3f5g11/dfffffb3f9bff3fa7f6ffcffcff9ff",
  "8ff8g17/aff9g16/a2fffffeffeff4ffffffdfff9fffffffffeff8bfffb3fffff7bfbfae9fff999fafafff",
  "ff9g15/e7g25/e7feffeffffff3ff3g11/7fefff3fbffffffffag35/c7cg17/e6fffffedfefc4ffffffdff",
  "7d4g15/7efffd7f5fff7eg16/7g17/7ag28/7fffff7bffff7ag10/7ebfff7abfff7ffffffag11/affff7eg",
  "126/5g12/bffffdffffffdfeffd3febg25/53ffbfdffefff9g11/bg19/dff5g17/7dff7fdffe7f5g11/dg2",
  "0/d7f7ffeg17/c7g16/cg19/cf7fffff7fefffffffff5g13/cfdf7fffef7fdg13/cf7fcfeg23/9g25/7ff7",
  "fffff7ff7ff3bfffffffffdfdf7ffbffbffbff3ff3ffbfffffbf9fbg21/bb9g27/efdfbfebbg15/ebffbff",
  "bffbffbffbfabbfbfebbfbfafbfffafdg17/eg13/9fffacfffffcffffeeg22/eddffbacbffbfdbffbbefff",
  "bffffffffdfffeg15/939g17/957ff7ff7fd7d53fffff1fff9dffffffffd3df1ff3f97fd7f57ff7ff9fdb9",
  "bffdfff3fbfbg36/7fffffcffcffcffe3effff3e6fffffffff3fcfff7f5ff97ffffebfeffffffff9fffffc",
  "fcg15/e7eg13/7fffff5ff7fdffffff7fffff5ff7g11/7fe5fffef7fd7f5ffe7e6ffefefffffffdfcfdg15",
  "/93f1g12/5ffff67ff7ff5fd7f5ffffff9ff3fcg17/43fbbf33fe3f79fcfffffffff1g19/d7g18/effff7f",
  "f5fdfcf7ff7ff5ff7cfffffffffd7cf7fffef7ff7fffff7efffffffdfffef5fd7cg148/7fffff7f5fffbbf",
  "fff3b5fffffffff7ddfff7f5fffffffff7f7ffffdfffbfb7ffbg125/cfddg12/dfffdc7ff7ff5fc7f47fe7",
  "g26/3ff7f5bfafffbfeffeffeg21/"]

/-- Packed bitset 8 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask8 : Nat := sunMask% [
  "g46/dfffffffffdff9fffffffffbf7g20/bfdg342/dg18/dffffdg30/dg17/dffffdffffff1g154/dg10/b",
  "g18/dffffbffffbfbffffffffdffdg137/dg26/dffdffffffdffffdffffffffdffbffffffffbffbffffffd",
  "fdffdg96/3ffff7g35/9g29/7ffffffdfffdg12/9g12/bfbfbfdfffdg99/bg145/bg54/bffffbg11/bg144",
  "/dg29/d7ffbg26/7g11/dg34/7g17/7fffffdfffff7g11/dg82/dg19/dg13/dfdg53/dg53/dg13/7fffffb",
  "g32/bbg52/bffbfffffbffbffffffffbg13/bg33/dffffdg35/ddffffffffbffbffbbg35/9g18/5fffffff",
  "fdfd57fffffdfffddg12/1fffff7ffff77fffffdfdf9fffffff3fbfbg36/7ffffffffdffdg21/bfdg15/bg",
  "16/dg128/3g12/7ffff7g42/3fbbf33ffbf7g12/3g47/dfdfff7fffffdfffdfffffffffdfdf7g29/5fdfdg",
  "156/dffffbffffffdg10/ddg22/dfffffffffbg141/dffffdffffffdfdfff7g29/3ffff7ffffffbg29/"]

/-- Packed bitset 9 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask9 : Nat := sunMask% [
  "g23/3g14/efffffffdcffffffffdffcfffff2fffbg16/bffaffeg344/dg23/dg30/dffffcg11/efffffdff",
  "ffffbg343/bffdg40/efffffffffdffbffffffffbfffffefffffcffcg62/e3g25/b3fbbff3fa7f6ffcffef",
  "fbfffff8g17/effdg16/bag18/dfffdg25/bfbffeffff9fffafag21/e7g38/7g22/bffffffffeg35/e7cg1",
  "8/7g40/eg46/7g35/7ffffffeg10/7efffffeffff7ffffffeg16/7g127/5g17/dg12/3feg26/53g23/bg22",
  "/7g17/7fffffdg17/dg44/dg37/dg19/5g13/dfdfffffeg19/7g27/dg51/dfdf7g51/dg107/eg13/dffffc",
  "g34/eddffffcbffbfffffffefffbg48/95g12/7fffff5fffddffffffffdfdffffff97fffff7fffffffdfbf",
  "ffffff3g40/7fffffdfffffffff3ffffffe6g21/7fffffbfeg14/dg17/e7g32/7g20/7fe5fffff7ff7ffff",
  "eff6ffefefffffffdg20/7f5g17/6fff7g37/5fffbfffff3g59/7g11/7ffdfffdfffffffffd7df7g29/7ff",
  "7g161/bbg16/7ddfffff5fffffffff7f7ffffdfffffffffbg127/ddg30/7g29/3g41/"]

/-- Packed bitset 10 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask10 : Nat := sunMask% [
  "g23/7g14/efffffffdcffffffffdffcfffff6g20/effeffefdg342/5g18/dffffdg12/7g22/cg17/8fffff",
  "f3g154/dg10/ag17/ecffffaag14/dbc8ffffeaffefeg157/7fffff7g13/dg23/dg50/cg12/7feg20/dfff",
  "ffbg14/effcffbffbffag20/9g16/bag18/dfffdg35/9bg27/7g38/7g177/eg41/eg11/efffffeg23/efff",
  "ffeg126/5g12/bffffdg12/3febg25/7g24/bg22/7g17/7dffffdg17/dg82/dg19/5g13/dfdfffffeg19/7",
  "fffeg23/dg34/7g16/dfdg25/bfbfbg57/eg41/efffffeg25/eg13/9ffffcfffffdg28/eddfffacg15/bg3",
  "0/9g17/95g18/5fffddg12/5ffff9g14/dfbbffffff3fbfbg36/7fffffdfffffffff3ffffffeg12/eg32/d",
  "feg124/3f5g12/5ffff6g41/5g14/dfffffffff1g53/7ff7ff5g13/d7cf7fffeg23/ef5fdfcg161/bfffff",
  "fdfffffffff7ddfff7f5g16/dfffbfb7ffbg161/e7g43/eg24/"]

/-- Packed bitset 11 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask11 : Nat := sunMask% [
  "g22/d7g15/bffffffd4ffffffffcffcfffbf2fffbf7g11/effaff8g366/dg11/bfffff3g17/7ffff6fffff",
  "fbg10/effffff1g345/adg26/cffcffefffdffffdffffffffdffbffffffffbfffffefffffcffcffdffdg50",
  "/efffffeffffffff7g17/b3fffff3ffff7ffeffeg29/dg17/6ffffffffeffdg10/9fffffffffeff8g11/7f",
  "fbfafffffdfffafag51/effeg38/ag180/7g23/7fffff7g23/7g158/7g28/77g46/7g26/e7g13/dg21/7f7",
  "ffeg55/df7fffffffefffffffff5g13/cfdfffffff7g15/cfffdg25/9g81/9fbg22/bg53/bffbffbffbffb",
  "g14/bfffbg23/eg13/dffffcfffffdffffeeg22/edfffffebffbg41/bg19/5ffffffffdfdd3fffff5fffdd",
  "ffffffffdbdffff3fb7ff7f77fffffffdfdfffffff3g40/7fffffdffcffcffe7eg22/7f7ffb7fffffbg10/",
  "dfffffdg146/eg45/bfffffbg59/7ffdfdfcfffffffdfffcfffffffffdfdf7fffeg10/7eg11/ef5fd7g157",
  "/dffffbfffffbg11/ddg22/dfffffffffbg153/dffffd7g29/3ffff7g36/"]

/-- Packed bitset 12 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask12 : Nat := sunMask% [
  "g23/7g19/5fdd5fdddddf5ddf5f5fdg27/5fddg342/5g10/bf1fdfb1dfdffdg10/bf5g17/dfdg15/9f9ff9",
  "ffffff5g140/bbg23/bbfffffffffdddfffdfdfb9dbg15/9f99g25/3g10/bffff3g23/7dffff5ffdffffdd",
  "fff9bdg15/b9dff9fffff791dg16/1f9g12/bg19/7ffbbf77fffffdddfff5ddg20/db9fffffffffddfdg31",
  "/7bffff9g12/7g16/dfffffdbbg21/dfffff7f3g21/1g11/3bfffbbdg17/dg16/dg18/9fffb9g25/5fdd5f",
  "ffffffffbb7g25/7fdd5fdfdfdf5ffd5g43/dffdg113/bg11/bg26/7g17/3ffbg26/7g125/7fdf5ffffffb",
  "fffff9ffffdg15/bf7fffffffffdfdfffffffffdg14/9g11/b7g21/7g14/dff5ffddfdg15/dfdfffdg10/d",
  "g46/1f9g11/bbfff9f9ff7g14/bf55fddffddfdfffdddg19/b9g10/1999g15/bffdg10/bbg19/7ffffffdf",
  "fdg10/ddfffbdbg13/b9ffbg20/dffdff9f99g22/dg15/dfdg11/dffb9bg15/bfbfbffffffff9bd9g14/5f",
  "fbfffffffbfffff9ffffdg18/dffffdfdfffffffffddfffbg17/bg20/7ffffffff9fffffffbfffb3ffbfb5",
  "g12/7ffff35fffddffffdfffffff1f9g15/9fdf9bffffff3fbfbg11/dg16/bfb7ffff3f7g10/7ffbf3ffff",
  "fffdddfdf5fff5ff9dg27/ddg10/dg113/9f9f5fffffffffbf77fdff7g54/bf9fffffffff3b99g231/3fbf",
  "7fffffffffbbfffff9df7fdfdfffffffffbb7fdfdf5fdfdfff5fdddfdbdg18/dffffff7ffb9fffffffff5f",
  "fdg121/bfffbf9f9fbdg18/7ffff7ffddg26/bfffbfffffff3fbfbg13/"]

/-- Packed bitset 13 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask13 : Nat := sunMask% [
  "g437/5g17/bdffffdg30/dg29/7g184/dg23/9g25/3g39/7g18/9bg27/7g19/5g34/7g41/dg47/bffffbg1",
  "2/7g22/dg23/dg48/dg53/dg34/7g53/dg217/3g155/7fdf5g12/9g20/bf7g36/bg11/bg22/7g21/dfdg79",
  "/7g88/7g53/7g41/bg30/bg58/b9g16/bg30/5g16/dg40/ddg42/7g64/1g17/dffffbffffff3g42/7g191/",
  "bg16/7g59/bg11/3g258/7fffdfffffffffbf7g17/dg43/5g130/dg59/bg11/3g17/"]

/-- Packed bitset 14 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask14 : Nat := sunMask% [
  "g23/7g31/5ddf5f5g29/5fddg342/5g18/dffffdg48/9ffff9ffffff5g165/bg16/dfdfbffbg15/dfd9g13",
  "3/5g34/7fffbg14/5dg21/dfdg45/bffffdg12/7g22/dfbg21/dfffffff3g21/9g12/bfffbbg18/dg35/9f",
  "ffb9g69/dfffffffff5fff5g43/dg173/7g157/df5g12/9ffffdg15/bg38/9g11/bg22/7g17/7fffdfdg15",
  "/dfdg61/dfdg18/dg19/ddfdg10/dddg20/dg10/7fddg18/dg52/ddg19/bdg23/dffdffbfddg22/dg15/df",
  "dg14/bbg16/bfffbg10/ddg14/dg16/dffffdg35/ddg51/9g17/b5g18/dfffdg13/1g17/9fdf9bffffff3f",
  "bfbg31/7ffff3g12/7ffbg15/dfff7g31/ddg124/9fdg14/7g59/bfdfffffffff3bg271/bbffdfdfdfffff",
  "ff7fdfdg22/dg20/5ffdg187/bfffbg11/bg13/"]

/-- Packed bitset 15 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask15 : Nat := sunMask% [
  "g437/5g23/dg48/bffff9g173/bfffffffffdfdfffdfdfffdg19/9g25/3g39/7g13/dffff9bg17/dffffff",
  "fff79dg17/5g37/bfffffffffdfdfffdfdg33/dfdg32/bg17/7g16/dfffffdg31/bg34/bfffffdg53/9fff",
  "fdg73/dfffdf5g47/dg173/7g157/df5g12/9g22/7fffffffffdfdg24/9g11/bg22/7g21/dfdg21/dg59/d",
  "g45/dfffffffdg20/bbg10/dffdg50/7g20/dfffffdg14/b9g31/dg105/5g16/dg30/dfffffffffddg42/7",
  "g64/1g17/9ffffbffffffbg42/7g13/bfbfffffffdfffdf5fff5g31/dg125/bg16/7g59/bg11/bbg499/dg",
  "26/bg29/"]

/-- Packed bitset 16 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask16 : Nat := sunMask% [
  "g56/ddfdg33/ddg342/5g18/dffffdg30/dg17/dffff9ffffff7g182/dfdff9g17/dfd9g80/dfff9fdg17/",
  "dffffffff7g54/7fffbg15/dg21/dfdg45/bg40/dbg22/dg29/1g72/dg32/dddg52/ddg46/dg113/bg59/b",
  "g154/df5g12/bg20/bg38/bg11/bg22/7g20/ddfdg32/dg135/7g53/7g25/bg15/bg33/bg55/bfbg15/bg1",
  "3/bg33/dg40/ddfffbg47/9g15/bg15/7g23/1f9g15/dfdf9bffffff3fbfbg11/dg63/bg29/dg128/5g12/",
  "7fdg57/bfdfffffffff3ffdg257/dfdg10/bg17/ddffbg19/dffffff7ffbdg12/dg127/df9fbg55/bfffbf",
  "ffffff3fbfbg13/"]

/-- Packed bitset 17 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask17 : Nat := sunMask% [
  "g22/d7ffeg12/bffffffdfffffffffcffcfffbfffffbg10/efffffaffaffffdg16/381g12/3fbfcfffe7cd",
  "ffffff3fffa3g15/7dfbfa3afffbbf33fabafffffcfffefa93fbfag233/eg19/dfffeedfffffbff3ef5ff7",
  "ag10/7ef7ff7ffffffffbffbafdfffff7ffff61g127/9b9g21/cfecffefeeffebaffffbeg11/ccffabafff",
  "fbfbffffffffdfedff8fa8ffbfeg15/bg21/5g11/7ffff79g13/dfffbfbfff3fbfffffbfffffffff3f9ffd",
  "ffbg17/8fa1g26/cff4ffeff2dffff5ffffffffdg11/bff3ffefefffcffdffcff5ffffeg31/bg13/eg14/7",
  "g14/efffffffff3ffff7ffefff7feg23/cfc9g16/ce5fffcfffdfd5ffefa2ffff95g11/c7fbfbffffff7ff",
  "bfafdfffcf7f8fafffffbg15/efeg21/efeeffeffeffeffeffffeeg11/eg14/abag143/ag13/7fffefffef",
  "eefff7effff7aag14/e7ee7fb7affffffb7fffag13/7g143/7ffff7g11/d7ffbf7g24/7fffffffbg35/c7f",
  "7g26/e7f5g11/dg23/7ffeg14/5g20/cg15/dfffcf7fffeg13/5g13/cfdf7fffff7fffff7fffefffffcfff",
  "cfeg23/dg41/bg15/bfbfbg15/dfbf9fbg22/bbg55/bffbffbffbg18/bfbg19/dfedg12/dfffeeffcfecff",
  "e7eebff3bbg14/cfedffe3ffbfbbffbfa3bfffdfffbf8fag150/7ffffffffcff4ffefaefff7e6g15/7bfff",
  "bff7fff3f7ffffffffdfbdffdg125/bffbg17/effeg13/eebffbeg19/bfbbfbbfabeg13/bfbfeg16/7g14/",
  "dfffcfffdfcfdfdfcf7ff7ffdfffcfffffffffd7cf7fffeg10/7eg11/ef5fd7cg150/dfffffdffffbbffff",
  "bdg10/ddg16/bfffffdfffffffffbfbg139/dfbfdfffffffdff7f77ff7ff3ff7f7g18/3fbff7g18/7g17/"]

/-- Packed bitset 18 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask18 : Nat := sunMask% [
  "g113/7g12/7g53/7g17/7g257/dg35/7g23/7ffff7g184/ddg20/dffdfffffdg42/dg31/dg32/dg74/dg23",
  "/dg99/7ffff7g34/ddg16/dfdfffffffdff5g42/dfffdg259/7g41/7g11/7g17/7g160/dg77/7g29/7g53/",
  "5g36/dfffdf7g47/7fffffffffdg259/dg40/dg20/dg167/dg59/dg253/dfffffffdfdfdg21/dfff7g29/7",
  "fdfdg150/dg28/ddg22/dg151/dg11/dg77/"]

/-- Packed bitset 19 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask19 : Nat := sunMask% [
  "g22/dg16/bffffffdg16/bg22/bffbffffdg16/3g14/3ffffffff7ffffffff7g31/bfff3fabg10/efff3fb",
  "g255/dffffeffffffbff3ff7g17/7g11/bffbg14/bg345/b5g26/dffdfffff3dffff5ffffffffdg11/bff3",
  "ffffffffdffdffdff5g50/eg14/7g24/3ffff7ffeg32/9g16/ceffffcfffdffdg10/9g12/c7g10/7ffffaf",
  "ffffcf7f8fffffffbg17/eg23/eefffffeg38/bfag157/7g10/efffffffff7g20/7ff7fffffffb7g17/7g1",
  "60/dg30/7fffffffbg38/7g26/e7g13/dg23/7ffeg55/cf7fffeg13/5g15/dfffffff7g15/cg29/dg79/bf",
  "9fbg22/bg56/bffbffbg21/bfbg21/edg12/dfffeeg10/eeg22/edfffbffbg172/7ffffffffcffcffefeg2",
  "7/bff7fffbg10/dfbdffdg234/7g24/cfdfdfcfffffffdfffcfffffffffdfcf7g14/7eg11/ef5fd7cg156/",
  "dffffbfffffbdg10/ddg22/dg11/bg139/dfffdfffffffdfffff7g29/3ffff7g36/"]

/-- Packed bitset 20 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask20 : Nat := sunMask% [
  "g22/dg16/bffffffdg16/bfffffbg24/dg361/dg14/bg20/7g11/bffbbfdfffff7ffff77g164/bbg17/ddf",
  "ffbbffffbfbffffffffdffdffdffdg130/bg27/dfffffffffdg13/dg11/bg11/dfffffdg93/3ffff7g35/9",
  "g16/dg12/7g10/dg27/bfbfdfffdg11/bg87/bfbg143/bg35/bbg22/bg11/bg174/dfffbg34/bg38/7g29/",
  "7g11/dg41/5g40/df7g17/dg39/dg91/bg19/dg24/bbg55/bfffffbffbg56/dg40/dg20/dg167/dg42/bg1",
  "0/dfffffdg128/bg60/bfbbfbbfbbg14/bg39/dfffffffdfdfffffffffdfffdfffffffffdfdf7g29/5fdfd",
  "g156/dffffbffffffdg10/ddg22/dfffffffffbfbg139/dg11/dffff7g30/bg23/7g17/"]

/-- Packed bitset 21 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask21 : Nat := sunMask% [
  "g22/dg23/dg47/dg16/7d5g16/dffff7fdg28/dg13/7fefffffffdfffeffd7g257/dffffedg11/5g17/7g1",
  "7/dg355/dff5g29/dffffffdffff7ffffffffdg23/dffdffdff5g65/7g24/7ffff7ffffffffeg23/dffdg1",
  "6/de5fffdfffffddg10/dg13/7g17/dfffdf7g268/eg30/7g11/7g17/7g160/dg30/7g43/dg86/5g36/dff",
  "fdf7g17/5g23/7fffff7fffffffffdg111/dg131/dg32/eg20/cffdg26/dg167/eg36/7g10/dfffffdg259",
  "/dfdfffdfffffffdfffdg43/dfdfdg179/ddg22/dg151/dfffdfffffffdg77/"]

/-- Packed bitset 22 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask22 : Nat := sunMask% [
  "ff0901ff8811ff08f1ff2813ff8cd9ffbbbbff080ffffff1ff4c1bff08f1ffffffff0845ff082fffb821ff",
  "0f05ff0811ffffffff4f45g110/8981ff8881ff88f1ffecd5ffcfd1ff9999ff888fff8f89fffc99ff8ff3f",
  "fffffffc8c5fff8a1ffcf85ff8895ff8891ffcccdffcccfff15115f1d115f1ff15f37111f1f511f15191f1",
  "55fff1f111f15199f9df9ffffffbf37779f15f1ffffffff1d5f9f1511dff75fdfddddff61ff2f28ff6f28f",
  "fffaaffffffff3fb1ffbff9ff3f2fff3f26ff2f2fffffffffbf3fff3f24ffffb1ff6ffcffaf22ffff64ffe",
  "fecffffe76f6f4c456f4cf77f75556f4455ff755d6f44df6fff4d6f445dg12/ef4467ffffffffc4457f5d5",
  "5ef4455eff44d6f4445ffcdcd4f4d555f4ff57ff4554f44555f555d4f444f6f6f6f4f64fd4f44f5g12/5f5",
  "575ffd555cf4c65ff6455cf564d4fc665fffff1fffff1fffff11fffff1ffff11ffff95fffffdffff15ffff",
  "97ffff5ffffff9ffff51ffff3fffff13fffff9ffff1dffffddffff5ff05812f2a274f08f1g12/1f11395f4",
  "f4f0f0f011f1dfb9f00f1ffffff8f00459ff8f9ff80011f1d558f2011g15/14fffffff4f28f15f2f590f04",
  "511f115f4f0f4f1f1f511f24598f40f9ffffff8f4045bf2263ff80414f08c58f0fd1ff444d4f4445ffcdcd",
  "8ff889df19f1ff20119fa455bf333f8f802f8f0f818f04398ff0f1ffffff8f00459f00f1ffb3338f0805ff",
  "0015cf444dcf44f5ff05014f4c454f0ff1ff30112f26f31f131f0f014f1f0f414f04992f22f3ffffff8f00",
  "651f0461fff0114f4805ffffffff4f4f4f444dffcb8d8fc889cfc8f9bffbfb8fccd9bff999g12/dfdd99af",
  "fafbg21/8e9afeaef8fc899efeeefcfcfedff5f55dfdddd5f5df55f7df55f5d5f5f5d5f5f7d5fffffff5f7",
  "d7d5f5df5ffffffdfdd555f5d75fffd55ffffffff7f77df5f5d5f5d55ffffff8f88eb4f0ff31fb5d70f047",
  "31f115b2f044f0f0f430ff45f0f02f3ffffff8f00479f0063ffa04b0f2847cf44d7df644f4f444fff1f158",
  "f0f05ff2ff7ff2f95ff4f551f3f1f1f9f1f0f0f050f0f5fffaff7ffffff8f0f4dffffffffaf45ffffff8f0",
  "f15cf4f4f4f4fc5ff45454f4c4dcfccfdff64554fc455ff555dcfcccfdfcfcd5f55fd4f44f5ffffffdf7f5",
  "5ffffffffc4455f5d55cf4c55cf44cdcfcccffff1030f09f9cf8cf91fa0118f8cd91f93190f040f0f0f813",
  "f241f4f00f3ffffff8f0055fff02fffa2f30f08f58ff411ffffff4f44f5g111/7c54f4cc54f4cf5ffffff6",
  "f45d5dfddddcfdccfcf4fc54f45fd4f44f5ffffffcf64c55f44e5ffc4c54fccf5cfcfd5cfffcfef6feffff",
  "56f4ffcf54ff8f11ff9314ff47g10/02f0fff210ff5f90ff2f1ffffff9ff065fffffffff223ffffff8ff03",
  "1eff66f4ff465ffc9cd8fc8014f48f1fff1510f44513f733bcf400f0f6f010f65198f40f1g20/c8010f480",
  "58f6015cf44cfffffffff01f19f89e95f1bf11f2051ffffffbfbbffffffff0f4f410f04594f0ff1ffffff9",
  "f404f1ff861ffff41ff484f8f0071cf444d4f454ffff3330ff8216ffaf3ffffff1ff4d1fff11d4ff81ffff",
  "fff0ff419fff0f1ffffff9ff4f5ffff65fff0010fff058ff899cff64f7ff667ffd5550f88014f9cf11ff01",
  "10f8f513f91190f808fff9f998f8e99ff80f1ffffff9f88551ff029ff80010f98058f8f11dfc44dcfcccdf",
  "f11f30f09014f08f1dffcff0f14519f13190f000f0f2f01ff041f0f04f3g12/1f0021ffffff5f5915bfaa3",
  "7cf444d4f5445ff23f3ff3bf3ff2af3ff23f7ff26f3fff3fbff22ffff6fffff26fbfff2f3fffffffff2fff",
  "f33f3ffa2f3ff3bf7ff22f7ffeeffff66f7fff309ff0a11ff5bf1ff26f1ff0671ff1319ff122fff0f0fff0",
  "6f9fff2f1ffffffff2267ff4261ffcf03ff0a05ff0a11ff5f5dff4645ff4f5fffffff4f4fff5f6f5f4f4f5",
  "f5fff5fffffff5f5fff4fcfdf4f4fffffffffcf4f4f5f5fffffdf5f4f4f4fffffffcf4f5f4f5f4fff050ff",
  "f1d1fcf0cff5fa41f0f0c5f1f15ff0ff40f0fff0f4f54ff4f04ffffffffcff44f1f953fffa62f0ffc2fff3",
  "63fef444fef46cf"]

/-- Packed bitset 23 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask23 : Nat := sunMask% [
  "ff0901ff0811ff08f1ff2811ff8cd9ffbbbbff080ffffff1ff0c19ff08f1ffffffff0845ff082fff9801ff",
  "0f05ff0811ffffffff4f45g110/8981ff8881ff88f1ffecd5ff8fd1ff9999ff888fff8f81fffc99ff8ff1f",
  "fffffff88c5fff8a1ff8f81ff8895ff8891ffcccdffcccfff15111f1d115f1df11f35111f1f511f15191f1",
  "51fff1f111f15199f9df9ffffffbf37771f15f1ffffffff1d1f9f1511dff55fdfddddff21ff2f28ff6f28f",
  "fffa8ffffffff3f31ffbff9ff2f2fff3f26ff2f2fffffffffbf3fff3f20ffffb1ff6ffcffaf22ffff64ffe",
  "fecffff676f6f4c456f4cf57f75556f44557f555d6f445f6fff456f445dg12/ef4445ffffffffc4457f5d5",
  "5ef4455eff44d6f4445ffcdcd4f4d554f4ff55ff4554f44555f555d4f444f6f6f674f44fd4f44f5g12/5f5",
  "575ffd5554f4c45ff4455cf544d4f4445fffff1fffff1fffff11fffff1ffff11ffff91fffff1ffff11ffff",
  "95ffff5ffffff9ffff51ffff1fffff11fffff9ffff1dffffd5ffff5ff01012f2a234f08f1g12/1f11194f4",
  "f4f0f0f011f15f91f00f1ffffff8f00459ff8f9ff80011f19158f0011g15/14fffffff4f08f11f2f510f04",
  "511f115f0f0f4f1f1f511f04590f00f1ffffff8f00453f2263ff80410f08458f0f51ff444d4f4445ffcdcd",
  "8ff889df19f1ff20118f0451bf333f8f000f8f0f018f04198ff0f1ffffff8f00459f00f1ffb3338f0805ff",
  "0011cf444dcf44f5ff01014f4c454f0ff1ff30112f26731f111f0f010f0f0f010f04192f22f3ffffff8f00",
  "451f0021fff0110f0805ffffffff4f4f4f4445ffc9898fc889cfc8f9bffbfb8fccd99ff999g12/9fdd99af",
  "fafbg21/889afeaaf8fc899efeeefcfcfcdff5f55dfdddd5f5df55f7d555f5d5f5f5d5f5f5d5fffffff5f5",
  "d5d5f5df5ffffffdf5d555f5d75fffd55ffffffff7f77df5f5d5f5d55ffffff8f88cb4f0ff31f31530f045",
  "31f115b0f004f0f0f430ff45b0f00f3ffffff8f00471f0063ff80430f0847cf4457df444f4f4447ff1f150",
  "f0f05ff2ff7ff2f15ff4f551f1f1f1f1f1f0f0f050f0f1fff2ff7ffffff8f0f45ffffffff8f05ffffff8f0",
  "f15cf4f4d4f4f45ff45454f4c45cfccfdff64554f4455ff555dcfcccfdfcfcd5f55fd4f44f5ffffffdf5f5",
  "5ffffffffc4455f5d55cf4455cf444dcfcccffff1010f09f1cf88f91f20118f8cd91f11190f000f0f0f011",
  "f041f0f00f1ffffff8f0055fff02fffa2f30f08f58ff011ffffff4f44f5g111/5c54f4cc54f4cf5ffffff4",
  "f45d5dfddddcfdccf4f4fc54f45fd4f44f5ffffffcf44c55f44e5ffc4c54f4cf5cf4fd5cfffcf6f6fe7fff",
  "56f4ffcf54ff8f11ff1314ff47g10/02f0fff210ff5f90ff0f1ffffff9ff065fffffffff223ffffff8ff03",
  "1eff66f4ff465ffc9890f48014f48f1fff1110f44513f733b0f400f0f4f010f45190f40f1g20/c0010f480",
  "58f4011cf444fffffffff01f18f89c95f19f11f2051ffffffbfbbffffffff0f0f410f04590f0ff1ffffff9",
  "f004f1ff061ffff41ff084f8f0051cf444d4f454ffff3330ff8016ffaf3ffffff0ff451fff1190ff01ffff",
  "fff0ff419fff0f1ffffff9ff0f5ffff65fff0010fff058ff899cff44d7ff667ffd5550f88014f98f11ff01",
  "10f8f511f91190f800fff9f998f8c99ff80f1ffffff9f80551ff021ff80010f98058f8f11dfc44dcfcccdf",
  "f11f10f09014f08f1dffcfd0f14511f11190f000f0f0f01ff041f0f00f1g12/1f0021ffffff1f1915bf223",
  "3cf444d4f5445ff23f3ff3bf3ff2af3ff23f3ff26f3fff3fbff22ffff2fffff26fbfff2f3fffffffff2f7f",
  "f33f3ffa2f3ff3bf7ff22f3ffeeffff66f7fff301ff0a11ff1bf1ff22f1ff0651ff1319ff120fff0f0fff0",
  "6f9fff2f1ffffffff2267ff0221ff8f01ff0a05ff0211ff5f5dff4645ff4f5fffffff4f4fff5f6f5f4f4f5",
  "f5fff5fffffff5f5fff4f4f5f4f4fffffffffcf4f4f5f5fffffdf5f4f4f4fffffffcf4f5f4f5f4fff050ff",
  "f1d1f4f0cff1f241f0f045f1f15ff0ff40f0fff0f4f54ff0f04ffffffffcff44f1f153fffa62f0ffc0fff3",
  "63fcf444f4f444f"]

/-- Packed bitset 24 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask24 : Nat := sunMask% [
  "ffabffffdf9g11/93ffffdbffbbbbff0b9ffffff5ffffffffcg11/4bf5ff2bbffffff9ffbfbfff0f9g131/",
  "eg11/dg15/cfffffcfcdffffffffeg11/efefffffefffcfcdffffffffcfdfffefcdfffffffff7d55f5fdff",
  "fffff7ff7f7ffffdf7f77ff1f17dfff9fddffffffff9g11/37f7g14/bfffdf57dfdff7dfffffffffefff2f",
  "7g21/bfffffbfffff3g11/2f2g11/3g11/bfffffffffaf3fffff6g338/5ffffag19/1f1fb95f4fef0f0fa5",
  "ffffff9f0g11/0fe5bfffffff8ff1fffff7af2fbg43/1f33ff5f0fffff1ff7ffffffff5g11/4bf7bf23f7f",
  "f8ffbffafffff0fffff47g14/8fff8g11/bbffffffbf33bfdfefef8f2f87ffffff8ff3g10/23c5bf23f7ff",
  "bbb3ffafa7ff279fcff7cdffffffffa7ff6f7g12/7fffff7fb3f3fffffffff7f7g11/77g10/23ff3f27fff",
  "ffbfb7g13/6g11/efcdefdfcg23/ddg46/edffffffdfdfdfefffeg13/dfffdfffffff5ffff7ffffdf7ffff",
  "f5fffdg13/5g15/df7ffff7fffff7g12/dfffddg12/ag14/7f7fffffb3f33fb3f6fff2f2g23/23ffff2bff",
  "fffffb2faff7eff7g16/bf958f5fbg12/5ffffdf9fbf9f1f9f9fff0ff5g20/8ffdffffffffbfd7ffffffaf",
  "2f9fdfdfdg11/d7cfdfcg12/7ffffdfffffffdfcfcfffefcdg22/d7ffffffffefcfffffffcfcfdfffefeg1",
  "0/3c35f5g12/7d9ffffdb7fb3fb5f0fcf4f2fc5ffffffcfcg11/03ddfff3efffabf36ffff7cff7g126/cg2",
  "3/dfdfdfdddfdfcfcfcfcfffffffdf4g13/e7ff6fe7ffcfc5efeff7dfffdfcfffcg11/efcg11/9fffb9g15",
  "/baf8fffafffffffdg15/edg18/afffbfffffeg10/bdd8fff9g10/7d5fff7db3f7bffdf4f9f1f6f9dfffff",
  "f9f53g22/cbb1ffefb7bf7fbfcf47dg10/3f3ffffeg10/7d1fffffffffbg10/5fe5g20/57fffffbefffffe",
  "3ffffffffd7ffff5fcg10/7f7g27/7df5fffdg16/7g11/7f5ffffe7ffffef7ffff7cfffdfdff7dg10/7d5f",
  "fdfafffffff1ff791ffffdb3f939bdf8b8fff9f9dffffffff8g11/abf7fff3afff8b813fffa79fff9fffd7",
  "ddg33/7df9f1f9f1f139f0f2f8fffffffff17g14/3ff7afffffff7fffbfbfafbg124/bf9ff5g12/7fffff7",
  "fbff53d9ff13ffff0fcg10/3g10/63e7ff67e7ffffc3ffbff7ff2g125/b7ffffdg21/1ff7ff1ff7g14/df9",
  "g12/7ffbfbfffffbfff3g14/7ffffffff"]

/-- Packed bitset 25 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask25 : Nat := sunMask% [
  "g22/d3g14/0ffffffff5ffffffffdg14/5g11/bffbfffff0g234/7dg16/7g34/bg11/3g41/eg33/bfffffb",
  "g25/3g21/af3g375/df4fffbf2fafffffff9f1g11/8fefbfffffffcfffffffffeg53/7f0g29/4fffbff7f7",
  "ffcffbffbfffff0g37/bbg18/cf3f9fffffff8ff3g14/bf33fffffbbbffafafff37g16/e7g23/7g14/7f7g",
  "23/6fff3f6ffffffbg28/efcg78/dffffffdfdg33/dffff7g12/dfffdg13/dg22/7g143/5g17/dg20/4ff5",
  "g23/dg18/bg40/7g20/eg26/7g20/eg18/7c7g15/7ddg12/df5fdf4ffff5ffffffcfdg11/4fddg12/6ffff",
  "ffff7g126/cg31/dfffcfffffcfffffffdg15/e7fffff7ffffcdfffff7dg35/9ffff9g15/bg14/dg16/dg1",
  "8/ag22/dg15/7d5g12/df4fdf5f6fddffffffff57g22/cffdffffffff7g36/7d5g20/5ff5g20/5ffffffbg",
  "16/d7g50/5fffdg30/5ffffe7ffffefffffffcg20/7f5g15/7f1g15/bfffffffdg23/7fff3fffffbg62/9f",
  "bb9fdfefdfffffffff9g15/bfffbg13/bfag126/bf9g15/7g16/bbffffffdg10/3g16/77f7ffffdbffbff7",
  "g128/b7g32/5ff7g32/bfbfffffffffbg23/"]

/-- Packed bitset 26 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask26 : Nat := sunMask% [
  "g38/0g17/dg11/dffdffabfffffff9ffffffff0g161/cfffffefeg33/cfefffffffffcfffffffeg10/7f7g",
  "33/7dfffffdfffffffffbg11/7ff7g28/dfffffffffeg53/bg23/bg11/3g377/cfffffag11/1g11/7g11/8",
  "g65/0g29/7g11/cfffffafffff0fffffcg120/7g23/7g14/7f7g11/7g11/7fffffeffffffbff7g105/edff",
  "ffffffdfffefffeg61/5g46/dg48/3f7g23/7g15/bffff7g20/bg20/dg14/9fffff2ff5g20/dffdg18/ag2",
  "2/7g32/cfcfffefeg33/efcfffffffffeg18/be3g17/dg14/7fffdf6fcdffffffcfdg11/5ffdfffbfffffb",
  "fbeffff7fff7g160/dg15/df5g17/efffffeffdffeff7g41/9g18/8g47/ag128/7g18/ddg23/5g20/5ffff",
  "fffefffffeg10/7ffffffeg12/7g76/ef7ffff7g23/7g16/99ffffdg11/8fffff9dg23/7ffffafffff89ff",
  "ffa7g10/ddg34/dfffffffffbf9fffeg11/9g15/bfffbg13/bfag128/bg32/9fffffafcg23/e7ffeffffff",
  "fcbffbff7g128/bg36/7g14/df9g15/bfbfffffbfff3g23/"]

/-- Packed bitset 27 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask27 : Nat := sunMask% [
  "ffffffffdg14/bg14/0g17/dg14/dg14/bfffff0g235/dfdf5fdg25/bf3fffffffdfffffffffbg29/bg13/",
  "dg87/bg11/3g377/efff7f6fffffffff9f9g11/dfffbfffffff8fffffffffag53/7f0g41/cfffffbfffff0",
  "g25/dg35/dg47/dfffffddg12/ef7g63/7f6g37/efefffcg79/dfffdfefffeg13/dfffdg25/dfffdg13/dg",
  "15/dg29/ddg42/3fffff6f7g29/bfffffffff6ffff7eg19/bfffff5g14/dg12/1f9fffff6ff5g23/dfffff",
  "fffbfffffffffafafffffdg14/7g38/effdg23/7ffffffffeg11/cg19/c3g16/d9g12/df0fcfdf6fc5ffff",
  "ffcfdg11/dfddffffffffafffefffffcg161/dfdg15/df5g14/7ff6ff7ffefffffeff7dg21/efcg11/9fff",
  "b9g16/afcfffefffffffdg15/edg18/afffbfffffeg125/eg11/d9g22/e5g20/dfffffffeg15/dfffffdfc",
  "g12/7g30/5fffdg30/dffffefffffef7ffff7g23/5g12/bffff9g12/dfdffffffffdffffffffbg14/7g12/",
  "3fffff9fffffffdffdg42/1f3f9f6f6g11/9g15/bfffbfffffff7fffffbfafbg126/9ffdg29/9fffffffdg",
  "24/7fffff7ffffdfffbff7g128/bfffffdg27/5g35/bfbfffffbfffbg23/"]

/-- Packed bitset 28 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask28 : Nat := sunMask% [
  "g32/bbfbff2bfffffff7ffffffffeg11/6ff7ff3bg16/6g234/7g17/7g10/7fffbff7g16/bg11/7g30/7g4",
  "4/bfffff3g11/2f2g11/7g21/af3g344/7g26/3ffbffffffaf3ff7ffffffbf3g14/7bg10/7fffff7af3g47",
  "/3bff7f2fffff3ff7g20/6g11/efffffafffff2fffffeg31/bbfffffffffbbg11/bg24/7fff3f7fffff7ff",
  "ffbffff7g17/7g17/7fffff7ffff7fffffffff7f7g23/6fff3f67ffffffff7g119/efffeg30/7g53/7g51/",
  "7f7ffffffff73fb3f6fff2f6g23/6ffffffbffffffffafeff7g50/bg11/2g23/eg21/ag40/7g20/eg47/eg",
  "19/e7g27/7ff7f7fffff6fffffffffefeg11/effffff7effffff76ffffffff7g248/bffffbg15/bg50/ag2",
  "0/bg17/7f7ffffffff7bffff6fbf3f6fbfffffffff7g26/7ffffb7bf7fffef6g12/7g17/7f7g20/7ff7g20",
  "/7g13/e7fffffffff7ffff7feg12/7g30/7g45/efffffffeg20/7f7g15/7f3g11/bg35/7fff7effffff7ff",
  "ffeg10/7g40/bfbfbfbbbfffeg11/bg15/bfffbg11/bfbfeg126/bfbg15/7fffff7ffff73fbff33g28/7ff",
  "7ff77f7fffff7ffffffff3g125/bg33/3g35/bfbg33/"]

/-- Packed bitset 29 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask29 : Nat := sunMask% [
  "ffeff7fffcfdfff9f9g20/0dg10/ccfbffdg11/ddfdffabffffbg11/0cf1g125/7ffecfdff8af9fffdg16/",
  "8cffffeffffffcf9ffdg18/affffcfffffbfffff8cg11/dfffffff7ff7fff7f3ffbffffbbg14/9dffffffb",
  "3ffffffff9g11/7ff7bfbg11/1g35/7g41/3g11/7fffffbfffffbg11/3g127/effffffdg28/efffffffeff",
  "ffdg47/deffffdg110/eff7fffef7fffeg22/cfffffefffffddg16/7ff7fffeffffccffff5ff7ff6cg17/7",
  "ffffffff6f2afbfffffffffdg10/0fffffffffbffcfbg14/77g16/0ff7bfaff3ffccg122/ef6eef6f6ffff",
  "fffbbg14/7fff7fffebefffbbbf7g11/7ffffffeeffffaff6fffag13/6fffefffffffeffefdfffffdbffbg",
  "30/bfbg28/dffffffbffdbdeffeffeg10/7ffffff7ffdfdg35/d7g16/5g11/dg17/d7ffdfdg12/7f7g27/7",
  "ffff3bg19/7g15/bffff7g15/7g16/6g23/dfffff6fffffcg39/eg11/7ffffffff7f77fecfdffecfdfffdf",
  "dfffdg10/cdefffefefffddff7fdg14/dffffffffcced7fdff5ffecf5fffffdfffcefffffe7fffffffffcf",
  "9g26/7fafbfffffff5g11/ddfdfffbaffff2fbaf5ff5aff4b3ffffffeff4g124/eeg22/ddg10/cdfdff5g2",
  "3/e4fdfffff5ffcff5g15/7ffeffff5fff8f9fff9b9g15/4bfefffb1fffdf9bg35/aff4b9ffffffeffffdg",
  "12/7ffffbfffbfbg14/77bfff7fb3bfffbbg27/bfb3f7fb7bf77b7g15/7ffffffed7f5ffdfffdfdg18/6f7",
  "fe5ffddfd7g13/75effffeg12/efeff6f7ffdced6ff5effff7f7ffffff6ffeg11/dg11/cg41/cef6fffe5f",
  "fffffeffeef7ff6efffffff7fffe57ffff9ffffb9g16/afffffb9bfffbbg17/5bfffafffffe93fffa5bfff",
  "b1ffffedfffffdg219/7efffeeffff5g23/56g10/ceg16/7fefffeeefffcfefff6feg16/eg14/6f4g29/7f",
  "ffffffff7f5g11/dfefffffffffdfffff4feg13/6fffeg52/eg28/efff3ffffffffeg11/eff"]

/-- Packed bitset 30 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask30 : Nat := sunMask% [
  "ffeff7fffefdg26/0g17/dg11/dffdffabffffbg11/0eg130/eefdfffag22/8effffeg30/affffdfffffbf",
  "ffff9eg19/7ff7fff7g34/7ffffffffbg11/7ff7g14/bg77/bg17/bfffffbg11/3g344/7g32/cfffffeg23",
  "/7ff7ffffffffdfffffdff7ffeg18/7ffffffff7ffbfbg20/0g29/7g17/cfffbfaffbffdg125/7fff7g10/",
  "bg14/7g15/bf7g11/7g12/bff7g29/effefdg71/dg12/effeg79/5g11/dg17/dg18/7g29/7ffff3g20/7g1",
  "5/bffff7g56/dfffff6g68/7ffeefffffeg22/cfefffefefffffffffdg23/deefffdfffffeeg18/e7g11/b",
  "g28/eg28/bfffffbfbeffff5eff6fbg135/eg22/dg17/5g24/efdfffff5fffffdg15/7ffeffffdfffafbff",
  "fff9g15/6ffeg47/aff6g132/ef7g10/dg18/7f7fffffffff7g13/7feg19/efffffffffeg12/7ffffff6g7",
  "1/7ffff5ffffffefffeg17/edfffffbffffb9g16/afffffb9g23/5ffffafffffe9ffffa7ffffbdfffffdg5",
  "22/3g23/"]

/-- Packed bitset 31 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask31 : Nat := sunMask% [
  "ffeffffffefffffbf9g20/4g53/cg134/dff8ffdg20/cfffffeg35/dg11/9g23/7fff7f3ffbfffffbg23/3",
  "g20/7ff7bfbg11/1g35/7g65/bg11/3g341/effffffefffffeg22/cfffffeg30/effffdg11/eg18/7fffff",
  "fff6f6afbg20/4g29/77g20/bfeff3ffdeg124/7fff7f7fffffffbbg14/7g29/7g12/bff7fffbg28/efdff",
  "fffdg65/dg11/dfffeg25/dg53/5g11/dg17/dfffffdg12/7f7g27/7ffff3g41/7g15/7g16/eg23/dfffff",
  "eg74/dfffffdfffffdg65/5fffff5fffffdg10/eg12/9g63/bfbbffff5afffb3fffffffff7g125/eg22/dg",
  "44/dfffff5g21/7ffeffffdfffaf9g21/effeffff1g42/bfffb9g11/dg120/7f5ffdfffffdg18/7f7g23/7",
  "g21/effff7g24/eg76/5ffffffefffeffff7g14/7fffffffffbg17/ag30/7bfffafffffff3fffb7g10/eg3",
  "43/7feg29/7g25/efffffffffdfffff4feg127/"]

/-- Packed bitset 32 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask32 : Nat := sunMask% [
  "ffeffffffeg28/6dg10/ecg17/dfdg20/6cf7g129/cfdffbafbfffdg16/ecffffeffffffcg23/ag16/bcg2",
  "2/7fff7f3ffbffffbbg14/bdffffffbbffffffffbg11/7ff7g14/bg35/7g77/3g134/dg28/eg66/dg117/e",
  "f7g26/efffffeffffffdg16/7ff7fffeg16/ecg17/7ffffffff6f2ag22/2fffffffffbffcg16/77g20/bfa",
  "ffffffcg124/7fff7f7ffffffffbg14/7g15/bf7g11/7g45/effefdffffffbffbg30/bg37/bffdbfeffeg7",
  "9/dg29/dfffdfdg12/7f7g27/7ffffbbg56/7g16/6g29/6fffffeg63/7ffdg29/dg11/dff7g16/dg17/dff",
  "fdf7fffffffffdffffffeg12/bg28/eg42/deff6b3fffffffff5g125/eg34/eg38/dg21/7ffeffff5fffaf",
  "bfff9b9g15/4ffeffffffffdg38/bff6b9g11/dg118/ed7f7ffffffffdg30/7g13/7feg19/effff7ffffeg",
  "19/eg26/dg49/dffffffefffeffff7ffffffff7g15/bg17/afffffbfbfffbg18/7bfffafffffffbfffbfff",
  "ffb7ffffeg343/7feg29/7fffffffff7f7g13/eg15/efeg70/eg56/"]

/-- Packed bitset 33 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask33 : Nat := sunMask% [
  "ffeffffffeg28/ag53/2g161/efffffeg35/eg11/ag23/7fff7ffffbfffffbg23/3ffffffffbg11/7ff7bf",
  "bg89/3g17/bg17/3g348/efffffeg59/efffffefffffff7ff7g18/7ffffffff7ffafbg20/eg29/7g23/eff",
  "bffeeg124/7fff7fffffffffbbg18/7ffffbffffffbf7g11/7g15/7fffbg13/7g11/effeg110/7g41/7g16",
  "/7g48/7g29/7ffff3g20/7g15/bffff7g15/7g118/eeg30/efffeg44/7ffeg19/eg12/bg26/7g30/baffff",
  "effeffff7fffffbfffffffff7g125/eg64/effffffff7g21/7ffeffffffffafbg21/effeffff3g47/bg29/",
  "bg29/bg36/bfffbg22/7ffffffff7g29/6f7fffffffff7g13/7ffffffeg23/eeffff7g14/6g71/7ffff7ff",
  "ffffefffef7g27/bbg16/affffffbg28/ag11/b7g534/3g23/"]

/-- Packed bitset 34 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask34 : Nat := sunMask% [
  "ffab81ffc8d1ffffffffbbbbg14/0d8fffffffffccdfff1g11/ddddffa9afffffffff3fffff08bg124/dfd",
  "ffccfdfffefffffdffffdffdffffffffccffffeffffffcg23/eg16/dcfdfffcfdfffffffff5955f5dd57f3",
  "ff7g18/1f95dfffff9dffffffbfbg11/77f7g14/3fffff77ffffffdg21/3fffffbg35/bg11/7g23/3g21/7",
  "f5ffd7f7g23/5ffffffffdffdg17/7g15/7f7fffff5ffffffffdg14/7dddfffffffffddf6f76f7ffffffef",
  "cccf6f6fefff65ff7f5g15/5f75f5ffffffff6ff7ff6fd5ffdfdg120/7fffff76g23/dfcfffffefffff5dg",
  "16/54f7g12/7f7ff7eff4g17/1ffffffff6f2bffffbg15/4f0g11/65ffdg13/7g17/efffaf0fffffdg119/",
  "bdf37f5ff77f3ff3ffbffb7f7ff3ffffffff1dffff7ff7ff5fff3f3g11/5dff5f7dffffffff7f7ff7g24/c",
  "ffacdeffeffbffbffdffcddg21/ddg31/bfffefbff99fefffeg12/7dffdddfffff7ffffffdffddfffffffd",
  "fffdg13/dg14/dddg28/ddg15/bfbffffffbfbg15/2fbfff6f3ffbfff7ffbfbg12/7ffff3fffffffff7fff",
  "f7ef77f7g14/bg11/2ff7ffbffdff5ff5ffffff1f9fff4f2ff5ffcg20/dg23/5g15/dd76feeffefeefffff",
  "fff6ffef7ffffffcfcdcfdfefcdfffdg18/ddg12/7ffff7efccd5effeeg10/1c3ffffffffbffbffb9f9dfd",
  "cd9ffffffdf1fdfdf2fc1ffefffdf1g18/1ffffffffef3ff7eff4f1g132/effef7ffffffef57f5ffffffcf",
  "deg10/47ffdf5g12/7f5ff66f7ffffffefeff7fffff5eg14/5ef4ffcf56ffaf3dff9b9g15/4efcfffeffff",
  "5ff5g14/cedg18/aff2bg126/dffdfedff7ff7ffffddg22/c5ff5fdg15/5fcg24/7ffdfcg12/7ffffffeff",
  "ef7g18/cffcdg10/cdg16/5fdg17/7ffffffeffeeg10/dd55ffce57fbef39ff999ffdfd1ffffffffdc8fff",
  "bf99fffeg16/dcd51ff8adffffff3fffa7bfff91ffdfcdg12/4f49df6faaffdfffff7f77ffffffff3fb7bf",
  "6f2fbfff46df9f9g15/9ff8bfffffff7fffffbfaabg126/dffdff5fffff7ffbffffffff5ffffffff9g11/c",
  "g19/e7ffffe5ffffffffafe7ffffffffdg11/efffffffff7f6fffdg35/5f5g13/efff7fffffffff6f7feff",
  "fffffffcg36/effffffff6ff6ffeffffffff6g20/3ff7ffffffff3g13/efffffffff"]

/-- Packed bitset 35 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask35 : Nat := sunMask% [
  "ffffffffcfdfffffffffbffbg14/0fefffffffffcfdg18/dg14/bfffff0g131/eg29/cfffffeg47/dfffff",
  "fffdg10/9fff5fdg27/bg47/bfffff7fffffffdg99/3g131/7fdg11/dg27/6g21/5f7ff5ffffffffeff7ff",
  "6fffffdfdg153/eg11/5g17/dg15/7fffffeg37/bg17/0g11/7g39/af0g129/7f7g11/bffbg14/3g11/7g2",
  "1/7f7fffffffff7ffff7g24/efffcfffffffbg33/dg31/bfffefffff9fefffeg47/dg29/dg29/ddg24/bfb",
  "g17/bfff6f7g29/3fffffffff7fffffeg19/bg17/bffdg14/9fffff7ff5ffeg20/dg41/76g35/dffffdg36",
  "/7fffffeg21/dbg14/bff9g14/1fdfdf6fc5g36/efbfffeg163/dg11/4g20/7g12/efeff7ffffffeg15/ef",
  "cg11/dfffb9g16/efcfffeg23/edg18/afffbg129/dfeg11/ddg22/c5ff5fdg17/cg27/dfcg12/7g34/dg1",
  "1/dg18/dg17/7g36/bg19/dg33/1g11/3fffffbg23/ef6fffffffffdg23/6f6fffff4g21/dg11/7fffffff",
  "eg128/dg64/e7ffffe7g10/e7g20/eg67/efff7fffffffff7g13/cg81/bg11/3g13/efffffffff"]

/-- Packed bitset 36 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask36 : Nat := sunMask% [
  "ffefedffeafbfffffffffbbbg14/6dafffffffffecg17/dfdffebag15/68bg130/cfffffefffffdg16/ecf",
  "fffeffffffcg23/eg17/dg17/dffff7fff7f7g23/bg29/7ff7g14/bg35/7g77/3g134/dg30/6fffeg48/5g",
  "131/7g26/efffffeffffffdg16/7ff7g21/cg17/5ffffffff6f6g23/2g11/edg16/7g21/bf2g131/7ff77f",
  "7ffffffffbg14/7dg32/7ffdg38/effefdffffffbffbfffffcg23/dg38/bff9bfeg82/dg29/dg17/bg30/7",
  "g26/7g52/6g23/bfffff7fffffeg60/dff7g32/dfffffffdfffdg19/dg21/df5g15/deg22/eg18/e5g36/e",
  "fffffeff6f3g170/eg35/effffffff5g15/5ffeffff5fffefffff9b9g15/4ffeffffffffdg38/bff2bg131",
  "/edff7ffffffffdg44/7feg24/7ffffeg19/eg26/dg11/dg17/5fdg24/efffeg13/7ffcg12/bg16/cag28/",
  "dff7ffdbfffffffbfffafffffbfffffeg343/7feg55/eg17/eg70/eg56/"]

/-- Packed bitset 37 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask37 : Nat := sunMask% [
  "ffffefffeff7g11/bg14/0fefffffffffcfdg33/bfffff0g161/cfffffeg47/dg19/ddff7g29/bg47/bg13",
  "/dg99/3g23/5ffdg26/5ffffffffdg44/5ffffffffdg14/7g13/dffffff7g14/7g27/7ffff7g14/7ff7ffd",
  "fdg153/efffffefffffdg39/eg53/4f8g51/af0g129/7f5g14/bfffff7ffffffff5g11/dg21/5g41/cffff",
  "dffffffbg33/dg41/bfeg47/dfffdg59/ddg17/bffffffbg17/afffff6g101/9f9fff5f7fffffcg63/6g17",
  "/effff7g12/dffffdg42/effff7eg34/bg12/df1fffdf6fc5g38/bfffeffff3g144/effff7ffffffcfdg11",
  "/eg35/eg25/efcffffdffffffdffffdg18/cfffeg177/dfedg10/ddg22/c7ffdfdg42/7ffdfcg43/cfffdg",
  "11/dg43/efffeg13/5g11/bg19/dg33/5g17/bg23/df4fffffffffdg17/7fffff6f6fffffcg41/eg249/dg",
  "187/efffffffff"]

/-- Packed bitset 38 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask38 : Nat := sunMask% [
  "ffabffffcg12/bfbg14/0g17/dg11/dffdffabg16/0eg130/eg29/ceffffeg30/eg16/defdfffeg13/7ff5",
  "g47/bg11/7ff7g14/bg77/bg11/7g23/3g377/cfffffeg23/7g77/0g29/7g17/efffbf0fffffdg125/7g14",
  "/bg14/7g15/bf7g11/7fff7g11/7g29/eg20/eg68/eg82/dg29/dg48/7g26/7g19/7g20/bg35/9fffff2g6",
  "8/77feg29/cfffffefeg37/7fffffffeeg17/be3g17/dfffeg16/2fe9ffffffffdg18/3ffffffffeffff7e",
  "ff6f9g158/dg17/5g20/7ffffffffeff7fffffdg18/eg14/bb9g15/effeg47/afffbg129/dfeg12/dg22/e",
  "5g20/7feg29/eg12/7g33/eg49/7ffffffeffeeg17/eg11/b9g16/afffffbbg23/53fffadffffff3fffa7b",
  "fffbdfffffdg12/efeg33/efeg11/dg35/eeg284/7f5g13/eg17/efffffffffcg36/eg11/eg32/7ff7ffff",
  "ffff3g23/"]

/-- Packed bitset 39 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask39 : Nat := sunMask% [
  "ffabf3g26/bbfbffaafffffff3ffffffff6g11/6ff7ffaag16/2eg137/ag16/bbfbffaaffffafbffffffff",
  "fag18/abfffefffffafb7ffaefffffeg10/bf73ffffff7ffffbfffffbffffffff7f7bffff7fffff73fffff",
  "fffbg11/7f77bg15/7g11/7g10/7ffffffff6ffbg17/bffffffff3g11/2f2g17/aeg14/af36fffff7g296/",
  "bg11/bfffffbg21/e7g11/bg14/3f3bffffefff3f23ffffffff3g13/6g11/efffbf77ff3g27/7ffafbffff",
  "fffff7ffff3bffff2fff3f3ff3g20/6g11/eef76fafffbfafffffeeg119/73fffffff6fffffffffbbfff7f",
  "fff73ffff67ef7f7fffffffffaf6g11/6f7ffffeefffffff6fff2g16/7g17/eg65/eg31/7ffffff7g19/7f",
  "ffff7g15/7g16/7g20/7fffff7g21/7ffffbg10/7fff737bff777f3f7f7g21/7f7g13/bffff7ffffffff77",
  "7ffff77g113/7g10/eg16/777fffffffffefefffffffff6g11/7g11/ee6fffff7fff6effff77g12/67g38/",
  "6fefffffffefeg11/eff7fffeeffffef76feff7eff6g11/7g125/eg38/7g26/ef7fffff7g21/7ffffffff7",
  "ffbfbg21/2ff2ffff3g23/7g18/aff7g17/bffffffff6ffffbg14/7b3fff6f2faf6f2bffffffef6g33/af6",
  "6ffef6feg10/7ffffffff7g29/6f7fffffffff6g13/7g13/e7ffff6feff7ffff7feffff77fffff77ffffff",
  "6ffeg18/7ffffe7g40/eef6fff67effeffeffe6g11/77g11/bffffbbffff7fffffbbffffafffffbbg22/77",
  "ffffafffff6fffff27g30/effag16/bfbfffaabfffeg11/bg15/bfeebg11/bfbfaeffffeeg119/b6bfffff",
  "ffffbfbfffffbfff77fff33fbff326fffbf6g21/7fe7fffaffffff67ffffffff3g12/7g112/bg25/7g25/7",
  "f7g15/bfbfffffff7f3g23/"]

/-- Packed bitset 40 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask40 : Nat := sunMask% [
  "g32/bbfbffabfffffff3ffffffffeg11/6ff7ffbbg16/6eg155/bfbfffbffffffbg28/bbg36/bffffff7ff",
  "ffbfffffbg23/bffffffffbg11/7ff7g48/eg29/3g11/2f2g17/aeg16/b6fffff7g337/7g26/3fbfffffff",
  "ff3fb3ffffffff3g29/bff7ff3g27/7ffbfbg14/3bffff2fff3f3ff3g20/6g11/efffefafffffafffffeg1",
  "20/7ffffffff6g10/bfff7ffff73ffffffff7f7g23/6g15/7g38/eg65/eg38/7g41/7g16/7g48/7g19/73f",
  "bff7fff3f7g23/7g15/bffff7g141/eg17/7g10/eg47/eefffff7g12/e7g38/6fffffffffefeg11/efffff",
  "feeffffef7effff7fff6g137/eg65/eg41/bg23/affbg68/bffffffffeffffbg14/7bffff6fbfbf7fbbfff",
  "fffef6g35/7fffef6g12/7g64/7g13/e7fffffffff7ffff7feg12/7ffffffeffeg23/eg41/eeg10/eg19/7",
  "g65/7ffffefffffefffffeg31/effag16/bfbfffaabfffeg11/bg15/bffebg11/bfffeeg125/bebfffffff",
  "ffbfbfffffffff7ffff73fbff32efffbfeg21/7feffffeffffffefffffffff3g125/bg51/7f7g27/7g23/"]

/-- Packed bitset 41 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask41 : Nat := sunMask% [
  "ffeg29/bbfbffaffffffffbffffffffeg35/6eg157/bg84/7ffffbfffffbg16/7ffffff3ffffffffbg11/7",
  "f77bg15/7g11/7g10/7ffffffff6ffbg26/7g11/2f2g17/ag17/bffffff7g364/7g56/7ff7g27/7ffafbff",
  "fffffff7fffffbffffefff7f7ff3g20/7g15/6fffffffefffffeeg119/77fffffff7fffffffffbbfff7fff",
  "f73ffffe7ef7g25/7f7g13/6fff2g139/7g41/7g16/7g48/7g20/7fffff7ff7g25/7g15/bffff7g15/7g11",
  "4/7g27/7g11/eg11/6g11/7g19/7fff6effff77g12/6g39/6fffffffffefeg18/eeffffeffeffff7fff6g1",
  "1/7g125/eg95/7g11/bg23/6g53/7g26/7ffffbg14/7fbfffff7fff7ffbg44/77ffff7g12/7g38/6f7ffff",
  "fffff6g13/7g19/6ffff7ffff7feffff7ffffff7fffffff6g27/7g43/7ffff7ffffffefff6g11/7g17/bbg",
  "10/bbg11/bg22/77ffffafffff7fffff37g30/effag16/bfbfffaebfffeg11/bg15/bffebg15/eeffffeeg",
  "120/6g22/77ffff7fffff67g29/e7g10/7g22/7g166/7g15/bfffffffff7f7g23/"]

/-- Packed bitset 42 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask42 : Nat := sunMask% [
  "g38/ag17/eg17/abg16/2eg137/eg22/aeffffeg11/eg18/affffefffffbfffffaefffffeg13/7ffffff7g",
  "43/bg11/7ff7g48/6g29/3g11/2f2g17/ag17/3g303/bg11/bg28/7g83/7ff7g27/7ffbfbg20/2g29/7g17",
  "/bfffffafffffeg120/7ffffffff6g10/bfff7g10/77ff7g25/7ffffffeffffffff6g38/eg163/7g48/7g2",
  "9/3g25/7g15/bffff7g141/eg28/eg35/eeefffffffffeeg18/e7g38/6fffffffffefeg18/eefffffffeff",
  "ff7fff6g137/eg65/efffffff7g33/bfbg21/effaffffbg63/bffffffff7ffffbg20/7fbfff7ffbg44/7ff",
  "fff7g12/7g40/7g23/7g13/eg10/7ffff7feg12/7ffffff6ffeg23/eg41/eef7ffff7ffffffeffeeg12/7g",
  "11/bffffbbg16/affffffbg23/7ffffafffffefffffa7g30/effag22/aebfffeg11/bg15/bffebg15/aeg1",
  "25/bebfffffffffbfbfffffbfff7g10/b6ffffbg25/e7fffaffffffeg205/bg11/3g23/"]

/-- Packed bitset 43 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask43 : Nat := sunMask% [
  "g32/bbfbffabfffffff3g26/bag16/6eg137/bg17/bfbfffbg35/bg13/7g20/bffbffffff7ffffbfffffbg",
  "23/3ffffffffbg11/7f77bg15/7g11/7g19/eg29/3g11/2f2g17/ag24/7g337/7g26/7g23/7g31/77ff7g2",
  "7/7ffbfbfffffffff7fffffbffffefff3f7ff3g20/6g11/efffefffffffefffffeg120/7ffffffff7fffff",
  "ffffbbfff7ffff77ffffffff7f7g23/6g15/7fffag34/eg65/eg31/7ffffff7g19/7g21/7g16/7g20/7fff",
  "ff7g21/7ffffbg14/73fbfff7ff3g25/7g15/bffff7ffffffff77g148/77g10/eg11/6g11/7g23/6eg18/e",
  "7g38/6fffffffffefeg11/eff7fffeeffffeffefeff7fff6g137/eg107/bg23/effbg82/bg14/7fbfffef2",
  "fbf7ffbffffffef6g36/7ffef6feg10/7g50/6g13/7g13/efffff6ffff7ffff7feg12/7ffffffeffeg23/e",
  "7g40/eeg10/effeffe6g127/effag16/bfbfffaabfffeg11/bg15/bffebg11/bfffeeffffeeg131/bfbfff",
  "ffbfff77fff33ffffb26g27/7feffffeffffff6fffffffff7g177/7f7g25/7f7g23/"]

/-- Packed bitset 44 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask44 : Nat := sunMask% [
  "8081418f4141ffffffa805f390c5f1ffffff8f036bffffffc545459091439015f1f2f161ffffff9f99dda3",
  "2f6381014f9999d982f1c3g110/ddddffcddcffffffffcddfffcffcffffffffcfceffcfccfffdccffffeef",
  "ffdceffcdcfffefccffefeeffefeeffcdcfffcdccffcdcef0f10df0010cfffffff4554eff45fcffffffff2",
  "32efffffffccdcdf2333ef037fcf2010df9fb9cfffffff32ffff141fff8898cf0098ea1c781a10540fffff",
  "ff14500a145f0ffffffff9f9fe5ff46f54544ffffffa11504f31f11edefccb98d98ffffffa3272fa9adfaa",
  "f850246cf4f474ffcffffff464f4ee64ffcffffffdf5f5ff64f4c6e6f6eefff6e465f4cf64f4f577ffffec",
  "fec6fff6f476fcfcecfcc6f6f6effffff880100ffffff00050f8045f0ffffff0f0303f44f6f45f54420f12",
  "0001500fa8989112304baabaa236f6267676f99999f00010311f113115115ffffff915d119155f1ffffff5",
  "f5313555f5555555533733399ddfbf75311517315b9f9993b7f3333733f9fd9d99151f701910ff1010ffff",
  "fffabafaf9145ffffffff0f431f776f6f45454f05910f01350ff7474f01af0f998bff232f6f01f10f89898",
  "g13/55f151ffffff050540955fffffffff2f0342ffffff5555550c9154441540f6096f072344fccdccffbf",
  "ea05014fffffff8c81c69f9f19959f11ffffffa50f28944ff0g12/c44f4fc44f448f1f1fc45f4cf60f0185",
  "2f049dff99ffafaaf51f0f8eff8c844f02048121240120fffffff51531aecdf8ffffffff0363444f66444f",
  "e4041122fffffff70121052f2cbeabaa272f220f0f2fffffff0403220481050f0101ffffff2415038cedf9",
  "g12/464f45555d55f41f03841501f6232345a3059f89c93f2f6f67232f8c8989051ff344c547454544ffff",
  "ff4445f4c645ffffffff4f475e4c4f4effffff4f554f6677eff6454f456fc4ddcdccf76f66ffffffdddfdd",
  "ffffff22f3afa22322ffffff222722a267faffffff2f2722667fe6666766223326fffffff7333f232336ba",
  "abaa232fa22323ffaabbee22232a1391f94645f4ffffff8a8df8b267f2ffffff0f83f2ffffff4645ff2233",
  "f23a15f0f2f1f1ffffff9a89f8ffffff830fff8f89fcaa89fa4099f3401df0ffffff411df1c05df0ffffff",
  "cf9bfa4c5ff44c5dg15/319f1f13bfcd899fa7f7fff7f1fffeafbfa6059f2048111g12/000500804df0fff",
  "fff0f0702444f4455df558219108c9f8aff0101ffffff988988233f2f41010fffffff0031028f9bcdg12/0",
  "0150fa277g10/574666fff6445544001104103504f2110503f3049899fc333f37ffffff88998d001107e8d",
  "94d806904g12/804df4ffffff8f4b0ed44f44cc4df4905904825f0cf26905836b049fc98daf6f26df4d0f8",
  "8c98c80492ef4898f0f2100ffffff000500f045f1ffffff6ff74f4ccf44444df40ff100001500f24101093",
  "304faabaaafafaf03010f8f89c92223221fd1991f1191ffffff9f15919f5ff1ffffff1f1bd35f5fdd5f55d",
  "53ff3b35f1599ff15935f33959f9999ffffff1f199fffffff3f33b7f09141f899a8fffffff11511f075f0f",
  "fffffff13f2f47f44fc5545f59f02f3373ff2150ff9fb8efffffff37f32f1130ff89f8af0112244c745f45",
  "544g12/cccdfcffffff4f5f56ffffff4447444cd554445544f75555456744feefee777ff745454fffffff4",
  "c45464181f144f5f4ffffff0007f0e667f6ffffff0f03facf4ffc444ff4a23ff20015f0f221f11333fd998",
  "9f9232ff209f5ff888ff80025f2139111820111ffffff820d01f255f1ffffff1f3713474fe5f645f502150",
  "326772bf201018bab8d9a8989f76f6703010fffffff220103g108/0289411111f5ffffff088520g14/8b12",
  "4c4f445465f544554cf01540fff10145674598fd892faf22ffffff88898f00f1022881f1080100ffffff88",
  "4500a845ffffffff0f0302ffffff4cf5462a33223b373bfac9890d33849c89883b3f3309ff0f8889880823",
  "02898989010111g24/4f474645cf66455554899988455544f3f10189abfc9fa988232f22f3f10f89898923",
  "23f2"]

/-- Packed bitset 45 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask45 : Nat := sunMask% [
  "8081418f0141ffffff8005f18045f1ffffff8f0343ffffffc445458011418015f1f2f141ffffff9f99d9a3",
  "2f6381014f9999d980f143g110/ddddffcddcffffffffcddfffcffcffffffffcfceffcfccfffdccffffeef",
  "fddccffcdcfffefccffefeeffefeeffcdcfffcdccffcdcef0f10df0010cfffffff4454cff45fcffffffff2",
  "32efffffffccdcdf2333ef015fcf2010df9fb9cfffffff32ffff101fff8898cf0010ea18501a10500fffff",
  "ff10500a145f0ffffffff9f9fe5ff44e54544ffffffa11500f31f11edefccb98d98ffffffa3272fa98df8a",
  "f050246cf4f464ffcffffff464f4cc64ffcffffff5f5f5ff64f4c666f6e6fff6e465f4cf64f4f577fffdec",
  "fcc6fff6f474f4fcecfcc6f6f6effffff000100ffffff00050f8045f0ffffff0f0303f44f4f44f54400f10",
  "0001500fa8989012304baabaa232f2267676f99999f00010311f111115111ffffff1155119155f1ffffff1",
  "f5313555f5555555533733399ddf9f3511111731599f999337f3333733f9fd9991151f301810ff1010ffff",
  "fffabafaf8145ffffffff0f031f676f6f45454f01110f01150ff7454f012f0f9989ff232f2f01f10f89898",
  "g13/15f151ffffff040540955fffffffff0f0342ffffff555555041150041540f6014f052344dccdccffaf",
  "ea05014fffffff0401429f9f11951f11ffffff840f00844ff0g12/c44f4fc44f448f1f1fc45f44f60f0185",
  "2f049dff99ffafaaf50f0f8cff88840f02048121040120fffffff515318ccdf8ffffffff0323444f64444f",
  "64041120fffffff60121052f24beabaa272f220f0f2fffffff0401220481010f0101ffffff0405018ccdf9",
  "g12/444f45555555f41f01041501f623230523059f89892f2f2f27232f8c8989040ff344c545444544ffff",
  "ff4445f4c445ffffffff4f4756444f44ffffff4f554f66776ff6454f456f44dccdccf76f66ffffffdddfdd",
  "ffffff22f32f222322ffffff222722a267f2ffffff2f2322666f66666766223322fffffff3333f232336ba",
  "abaa232f222323ffaaabaa2223221391f14645f4ffffff8a8df8a267f2ffffff0f03f2ffffff4645ff2233",
  "f20215f0f2f1f1ffffff9a89f8ffffff030fff8f89f88a89fa4099f14019f0ffffff401df1c05df0ffffff",
  "cf9bfa445ff4445dg15/219f1f13bf4d899f86f3fff4f1fffeafbfa4019f2008111g12/0005008045f0fff",
  "fff0f0302444f44555f55001110889d88ff0101ffffff988988232f2f01010fffffff0001028f998dg12/0",
  "0150fa277g10/574666fff6445544001104001504f2110501f3049899fc333f37ffffff88998d00110780c",
  "905804904g12/804df4ffffff8f4b06c44f44c44df4805904805f04f24905816b049fc98daf6f268f490f8",
  "8c98c804906f0810f0f0100ffffff000500f045f1ffffff4ff74f444f444445f40ff100001500f20101012",
  "304baabaaafafaf01010f8f89892223221f91911f1191ffffff1f15919f5ff1ffffff1f13935f5fd55f55d",
  "53ff3b31f1591ff11911f33959f9999ffffff1f119fffffff3f33b3f09101f89988fffffff11511f055f0f",
  "fffffff13f2f45f44f45545f01f00f3373ff2110ff9fb8cfffffff33f32f1110ff89f88f0110244c545f44",
  "544g12/cccdfcffffff4f4756ffffff444544445554445544f75555456744feefee777ff745454fffffff4",
  "445460081f144f5f4ffffff0005f0e667f6ffffff0f03f24f4ff4444ff4223ff20015f0f201f11133f5988",
  "9f9232ff201f1ff888ff80001f2139111020111ffffff020501f245f1ffffff1f1313464f45f645f502110",
  "1223723f201018bab8d9a8989f76f6703010fffffff020103g108/0081011111f1ffffff000500g14/0312",
  "444f444445f5445544f01500fff10145674598f9892f2f22ffffff88898f00f1020881f1080100ffffff08",
  "05008845ffffffff0f0302ffffff4cf5442a33223b3733fa89890923049889883b3f3309ff0f8889880801",
  "02898989010111g24/4f4746454f44454554899988455544f3f10189abfc9f8988232f22f1f10f89898923",
  "23f2"]

/-- Packed bitset 46 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask46 : Nat := sunMask% [
  "g20/6ff7g14/6g10/55fdff5dff7f55ff5g19/7fffffdefdffffffff7ffdg329/e7g20/5ffdffffffffbfb",
  "fffffffff5fefffffffffdffdg14/9fbdg22/ebg160/cffffffdab9f98g12/bbbfaeefffeaffefeg14/3ff",
  "f3g35/3dffff5f57ffff77ff7bbfffbg12/b9fffdfffff3bbg11/1ffff01dg15/afafafdg11/2fffbf77ff",
  "fff55feffdg22/9f9fffe3ffef99ffag31/2f6ff3g12/2f2ff2fffffff5fffffffff5edfffdg13/dfffeff",
  "bffafdafffffffffcffffeffbff9g12/af6fa8d77ffdg13/5ffdff77fffff7fdg19/9dff9fffffffffbfff",
  "ffffffc5ff8ag42/55fff7ffffeff5g34/cg11/4dffaaafag15/afffa3g23/7ff7fffffffffaf3fb7g14/b",
  "fffffffffefafafffffffeffffbffffc7g12/cfffffdg35/eg24/7ffeg19/27ffag13/2fffaaf7g10/2f2f",
  "ae77ffffffffeff77ff7g18/bfffaf67bfa2g12/77ffbbdfdffdg12/9f8ffdg12/bfaff6ffffffffdfffff",
  "7fff7f5ff6g12/9ffffdffffffbfag14/e5fdff7g12/7f3ff3df5ffdg11/b7ffffdg30/dffffe7fffffffb",
  "fffffffffeffffe858g17/2f8ff77g11/3faf55ffdffddfdfffdfdfad9f9g13/9dbfffffffffcd8fag13/a",
  "fbfeg20/77g11/7fe6fffff7ffffffff7ff77f3fb6g12/bbfffefbbfbg20/ddfcg38/dfffffdg10/eg19/d",
  "fefffffefffdfcfffffffefffeffdffeg13/cffffefffffdg12/dffffdfdfffffffffdeffffcg17/efffff",
  "fefffeg144/3f7g12/bffbfffff7fddfeff5dff7f3bg22/3fff2fddfeffffffff9fffag108/73bg15/2f1f",
  "fff77g22/5g10/713g15/b99fffffffffabg10/63ffffdfdfdg13/afaf9fffdg11/bfbfdg13/dfdg19/9f9",
  "f8fffffffdb9f9ffffffffbg113/3ffd7g16/b5g16/b7fdfff5fdfffff7fffdfffff5g13/9ffddffffbg14",
  "/1ff9fb99ff9g20/dfffffffffafffaafffffffdffdfffffffbbffbbg20/bfbb99ff8fffffffc9ff8effff",
  "b9g32/6ff75ffff7ff5g27/9fffbcg10/bfffffff6ffffe"]

/-- Packed bitset 47 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask47 : Nat := sunMask% [
  "g52/dffdfffffdg29/dffdg11/dg365/bg41/bg185/dffffffdffffdg44/bg39/3dffff5fdfffffffff7bb",
  "g16/bdfffdfffff7bg12/1fffffdg41/7fffffdfffffdg35/dg34/3g107/bfffbfdffffdg48/9fffbg23/b",
  "g56/5g394/bg22/7g18/7g17/bg29/dg23/dffffdg17/dg60/dg21/dg19/57ffdffdffdg37/dg42/7g38/b",
  "g13/bbg71/dg50/dg14/dg16/dg23/dffffdfdfffffffffdg181/7g15/bfffffffdfffff5fff7g29/7g127",
  "/bg76/bg11/bbg11/bg478/7ffff7g30/bfffbg25/"]

/-- Packed bitset 48 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask48 : Nat := sunMask% [
  "g20/6ff7g14/6g11/dfdg12/5g26/efdg387/7g29/dg199/9cg16/eeffffeeffffeg121/9fdg15/bfeg29/",
  "5g29/dfffefffff9g35/3f6ff3g14/effag41/effffffffeg35/6feefffffdg52/dg133/bg17/bg45/bg25",
  "/efefag17/cg13/dfffffdg63/eg37/3ffffag12/2f6ffe7g41/7ffffbg20/dg15/bfcffdg12/bfeff6fff",
  "fffffdg14/6g42/dg17/7ffff3dffffdg11/b7ffffdg36/7g23/cfdg17/6fdg15/7fff5fffffffdfdg11/d",
  "g25/cfcg53/7feg47/bg21/dfcg75/dfefffffefffffdg17/eg13/dffffefffffdg12/dg22/cg17/efffff",
  "fefffeg144/7g23/7ffffeg36/6ffffeg139/bg71/bg37/eg19/bfdg39/9g11/bg265/afffaag22/bbg22/",
  "bb9fffag54/77ffff7ff5g32/eg24/"]

/-- Packed bitset 49 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask49 : Nat := sunMask% [
  "g52/dff5fff7f5g23/7fffffdffdg605/dffffffdffffdg13/bg138/dg41/7fffff5fffffdg29/7fffff9g",
  "52/bffffbg90/dffffdg48/dg137/bg46/7g16/bg128/7g22/bg17/7g17/bg18/7g88/bffff7g36/bg29/d",
  "g23/dffffdg11/b7ffffdg36/7g23/dg21/dg19/77fffffdffdfffffdfffffdg25/ddg57/7fffff7g11/7g",
  "18/bbg71/dg50/dg14/dg16/dg10/dg12/dffffffdfffffffffdg205/dfffffffff7f3g23/7fff7g187/3g",
  "17/9g10/bbg389/dg40/ddg58/7ffff7g30/9ffffdg24/"]

/-- Packed bitset 50 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask50 : Nat := sunMask% [
  "g23/7g28/dffffff7g34/dg605/dffffffdffffb9g23/bg148/bg13/7fffbf7g35/dg11/dfffbg31/3ffff",
  "7g12/7ffff3g17/dfffffdg23/bg23/9g12/bfffbbfffffdg48/9fffbg67/5ffff7g389/dg12/9ffffdg17",
  "/7g18/7g17/9g34/7g17/3dffffdg11/bfffffdg82/dg19/5fffdfffffdfffffdg31/dg95/bfffffffffbg",
  "23/dg89/dg31/dg10/dg29/dfffffdg173/7g23/7g11/7g29/7g204/bg11/bg255/bg17/b7g46/bg169/7f",
  "fff7g30/bg29/"]

/-- Packed bitset 51 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask51 : Nat := sunMask% [
  "ffafebffcfd5ffffffff3ff3ffdff9ffffffff0febffffffffcfdg12/1g20/2fffff0fdfffdfddg116/dff",
  "fffdg17/dg11/cfffffcg47/dg19/8dff4fcfffffffff7g17/3g13/dg12/cg20/2g11/cfcg12/bg14/7ff1",
  "ff7ff1g17/7ff7g14/5g26/3g15/efffff6f4ffdffffff7f5fffffdffdffffffff5ffffffffdg17/cg18/7",
  "fffffff7fffffcffcg12/df7fddffffff3fff9fdf5ff5g14/6feg17/c4ffffff1f2fa4ffffff6f6fe6ff6f",
  "ffdfdfdg115/cfdg23/5fffffffff6f6fff7fefffffdg21/bfafffffffff6f6fff9g23/5g13/9g15/6f0g1",
  "1/5g21/8fag15/8f0g25/d5ffffffff7ffffffffdg35/cffffffcf6ff5g14/7g21/6f4g11/9ff9ffdff9ff",
  "ffffff1ff3ffdfffff5g21/6f6fffffffff6f6ffeff0g15/9f8f8dcfcfcdffffffbfbffbdffff9g20/dfdg",
  "11/abffffffefafafffffffbfffefefafbfdfdfddg10/cfdfffddffffffdfffffdg11/dfffdfefffeg17/e",
  "g36/dffffffafffffffefffffffff3f3ff7g12/afaffa6f7fffff7g21/6f2ff6ffffff7f3fffeg10/effff",
  "ffbfbffbg12/9f9ff9ff7ff3ffffff9f9ff3ffffffffcg14/0g30/dfdffdffffffcffffb6ffff7ffffff7f",
  "fff3fffff7g11/adfdffdg36/7fffffffbfffeffffeffffff8ffffbg14/bfbbdf5ff5ffffff9f5f93df4fc",
  "5ffdfdg11/cbg18/afbfafcf0fbg121/efdfcg35/ceffffc7ff6g14/effffffefffeeffffffef6fe6dfffd",
  "fcfefeg11/cf4ffff5ffffff5ffff7g16/cfcfffcg17/c4ffffff6fffe6g10/efefffffefffeg123/dfedf",
  "fffffff5fd1ff7ff1g16/c5ff5fdg24/effffffff7fffff7fffffdffeffffffffdfddg30/cf5fd6fffffff",
  "fcfdg11/c6g20/7ff7g24/5g11/bf9g15/9fdfffdfdg27/5fbfffffffff3fffff9g23/cf4fd7ffffff9f5f",
  "ffff5ff3ffffff7fbfb36f6ff7ff4g13/bbffffff9g13/6ff7bfafbg121/8fffffdg11/bg21/beefffeg17",
  "/ecffffffefffefffffffafffaeffffffcfffefffffffefcffdg12/9f5fbdff7fffffffff2f2faag22/bbf",
  "fffffff3fffffffff3f3fbfffffffefefecffffffaf8ff9g36/4fffffffdg14/cffffff9fbfffffffff7f3",
  "g11/cfffffffff"]

/-- Packed bitset 52 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask52 : Nat := sunMask% [
  "g38/6fefffffffffdfdg12/5g20/efffffcfdfffdfddg226/8g33/3g13/dg33/bg11/dfeg54/7g17/dg214",
  "/dcg10/afffffffefffeeffffffdfffdg151/6f6fff7fffffffdg21/bfafffffffff6fefff9g53/7f2g35/",
  "ag15/dfeg87/cg107/6feg17/eg17/9fcg19/dg25/dfdg11/bg25/efefbfdfdfdg11/cg19/dg76/dg42/af",
  "afff7f7g27/7f3fffffffff7fbg23/bg33/bfbg26/4g84/dffffdg36/7g11/eg49/7fffff7g19/dg19/efb",
  "fffcfcg125/dfcg35/effffff7ff7g14/effffffefffefffffffffefe6ffffdfefffeg11/eg37/dg22/cff",
  "ffffeg17/efffffefffeg162/5ff5fdg45/dg11/dfddg30/ef7g11/dfdg11/d6g78/bfffffdg29/5fbffff",
  "fffff7fffff9g55/bfbfff7ff7ffdg13/bbffffff9g13/eff7ffffbg161/bg24/dg22/bg55/afafag23/bb",
  "ffffffffbg11/bfbfffffffefefeeg11/dg36/5fffffffdg14/cffffff9fbg23/cfffffffff"]

/-- Packed bitset 53 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask53 : Nat := sunMask% [
  "ffffffffeg17/dg11/0feg45/bfffffcg149/dg11/cfffffeg47/dg19/8dff6feg27/bg47/ag11/efcg12/",
  "bg20/7g87/7f5g17/dg11/5ffffffffdg53/dg14/7g17/5ff7g14/7g27/7f3fb5g20/dfdg141/5ffffffff",
  "f6f6fffffeg29/eg69/6fcg51/afcg26/5g60/df6ff5g36/7f5g29/1ff7g32/7g37/bfcfffedg12/dg63/e",
  "fefffbg19/dffffdg24/dfffdg60/dg42/afffff6f7g27/7f7ff7g12/eg19/bffbg20/7ff7ffffffbfbff7",
  "g72/6g22/7g12/dffffdg48/eg16/bg18/df5ff7ffffff9f5ff7df6ff5g40/bfefffbg207/eg25/efcffff",
  "5g30/cfffeg29/e7g10/eg135/dfedg14/7g19/e7g50/dg13/ddg30/cfffd7g72/5g29/bfdg33/5g17/bg2",
  "3/df4g17/5fffffffff7fffff6f6g27/dg401/6g29/bg25/efffffffff"]

/-- Packed bitset 54 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask54 : Nat := sunMask% [
  "g38/6feg24/5g20/efffffcfffffdfddg226/cg33/3g47/bg13/cg33/7g20/7g17/dg68/dg11/7ffffffff",
  "dg17/dg35/dg70/d5g10/ag11/eg11/dg115/eg25/dfffffffffefeg33/bfag15/bg53/7feg51/bfeg87/c",
  "feg71/bff3g30/7g19/dg15/9fff9g19/dg39/bbffffffefffeg11/efefffbfffffdg11/cg96/dffffffag",
  "35/afbfff7f7g27/7f3g33/bfbg38/7g23/1g42/cg40/bdffffdg48/eg11/cg37/7fffff7g19/dg25/efcg",
  "123/efdfdg42/7g24/eg13/efffffffdfffeg13/eg37/dg22/5ffffff6g15/eg239/dg31/effff7g102/bf",
  "ffffdg29/5fbg15/bg43/dg13/b3ff7ff7g16/bbffffffdg13/efffffffbg121/bg39/bg24/dg22/bg55/3",
  "f3fbbg22/bbffffffff3g11/bfbg61/5g22/dffffff9g25/cfffffffff"]

/-- Packed bitset 55 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask55 : Nat := sunMask% [
  "g20/3ff3fffffbffffffff0fefffffffffcfdg33/afffff0g235/9g15/7g17/3g47/bg11/dfdg12/bg17/9",
  "g23/7g44/3g33/7f7g17/5ffffffffdg44/7fffffcffdg24/7fff9g49/5f7fb5ffffffffefefff6fffffdf",
  "dg151/6f6g11/dg21/bfag15/bg37/bg15/6f0g11/7g39/8f0g35/7g51/dfeffdg50/bff9fffffbg20/5g2",
  "1/7f7g37/bg13/bffffbdffffbg22/dg35/efefffbg17/dg19/dg11/dfffdg60/dg24/3fbff7g12/afbfff",
  "6f7g27/7f3ff7g12/eg19/bffbg14/bff9g12/9f9g11/eg47/dffdg29/7g18/dffffdg48/eg16/bg14/bff",
  "bdg11/df5fffdf7fc5g38/bfefcg175/6g35/efffdfffffeg15/eg13/dg21/efcfffeg43/eg147/d1fffff",
  "bg16/e5ff5fdg39/7fffffdg45/cfffdg11/dg73/bg17/9fdfffdg29/5g17/9g35/bf7g15/7fbfbf7f7fff",
  "ff4g21/9g17/bfafbg161/bg47/bg37/df7g53/7g23/eg51/4g29/9fbg23/cfffffffff"]

/-- Packed bitset 56 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask56 : Nat := sunMask% [
  "ffffffffcf45g26/6f6ffffffffddfcffffffff5fff5g19/7eff7ffcfdfffdfddg337/55f45g14/5g20/7f",
  "55f45g10/ddg13/9dfdg18/bg120/dfffdg37/efff55g10/14g10/afbfffafefff76ffffff9fffbg115/ab",
  "fffffdcfcg15/dg11/efbffffffffddfdg11/dfffffffbfefef99dfffebefef99ff9fbdff9g14/7fff7g26",
  "/effag23/effffffffeg17/eg22/dff55g12/df7g22/77f77g18/cfffcfddffdg31/7feg39/7ffff5g18/6",
  "fefffbfffff67effe8feg15/9fdfffdfdfddg12/dg17/dffffdfddfddfffffffdffbfffffffcfffcf9fdfc",
  "fffefefefefbf9fdf9bfffffffddfcfcddfddg14/5g15/dd7f7g25/cfffcfffffeff7ffe7ffffffddg10/a",
  "fffeg31/afefea777fff677f66g18/7f7fffffffef77fffbg18/bg35/afeff2ffffffeg16/0g12/bg17/bg",
  "11/cffffff7fff6g12/dg16/afffffd6fdg27/dfdfff7g16/bffffffcddg33/7f7f7f7f7f7ff5df5ffffff",
  "ffdffdg19/efffffcdcg15/afffeg21/7g11/7fef7g29/2fffag11/bg19/eddfcfe5ff45g31/5ff75ed7ff",
  "4fffffff7ff5cffffffefffefffdfcfffef66ffdfdffddfddfffffffdffef4ffff4g30/dfffff65fff5g11",
  "/cffffff6fffffffffefffffffeg126/9fffffdffecg31/dff75fdff65fffffff3g23/7fff6fffffff9fff",
  "bffffffcfdfcff55f44g12/dfdg11/7ff7fffffff55f64fffffff7ff56ffffffcfffcg13/cfdfdg19/57g3",
  "4/dg18/3g10/5ffffff9ffff7fffff99g22/c7cffdg14/dg14/bd7fff7f7dff5fffffff7fffbffffffcfef",
  "ff9fffffffeff7fbg239/dffecg14/5fffffffff2f6f2affffff6dffe6fffffffbff3bffffffff7fffffff",
  "af7fff33ffffff99ffb9g48/5ffff7ff5ff6g11/cffffff8fffff9g19/dfffffffff"]

/-- Packed bitset 57 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask57 : Nat := sunMask% [
  "g61/5fff5g19/7fff7ffffdfffffddg394/dg17/dg197/dcg12/bfffefeffffeffffffbg198/9fffffbfff",
  "ff9fffffdg51/bg90/dg53/ddffdg103/bg11/ag17/bg89/eg10/bg10/cg37/ddg41/7g11/dg10/afffeg3",
  "1/affffeg40/ef7ffffbg18/bg35/affff2g23/2g12/bg17/bg11/cg23/dg16/bfffffdg30/dg22/bfffff",
  "fcg41/7g18/dffdg25/cdg125/dffcg38/dg44/efffffdfffffdffffffffdffeg37/dg22/cg24/eg172/7g",
  "13/3g23/7fff6fffffff9fffbg175/3g17/9g10/bbg58/dg35/9g281/bffffbg19/bfffbg23/3ffffffb9f",
  "ffbg48/5ffff7g17/cg12/9g29/"]

/-- Packed bitset 58 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask58 : Nat := sunMask% [
  "g38/6g47/efffffeg365/7g253/beg10/ag12/eg272/eg35/eg17/eg41/7g45/eg107/6feg15/afeg15/bg",
  "63/bfffffffefffeg11/efefffbg17/eg103/ag35/afefff7f7g27/7f7g33/bg64/ag42/eg40/ag66/eg37",
  "/7fffff7g39/efffffefeg123/efffeg60/effffffefffefffffffffefeeg22/eg60/effffff6g17/eg271",
  "/7g26/eg114/7g17/bg58/bg23/bg294/3f7ffbg22/bbffffffff7g13/bg61/7g22/effffffbg35/"]

/-- Packed bitset 59 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask59 : Nat := sunMask% [
  "g61/7g23/7g626/beg10/ag12/eg414/efffeg103/6g17/eg17/bg63/bfffffffeg17/efffffbfffbbg10/",
  "eg67/eg12/7ffeg19/afffeg31/ag48/7g22/bg64/ag30/bg11/eg40/bg59/bffffffeg83/eg23/afffeg1",
  "07/eg67/efffeg11/eg84/effffff6g17/eg126/bg59/3g35/bfffbg10/eg60/eg103/3g10/7g78/7g17/7",
  "g10/eg287/3g24/bg88/7g22/effffffeg35/"]

/-- Packed bitset 60 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask60 : Nat := sunMask% [
  "g38/6fefffffffffdfcg12/5g26/efdfffdfddg380/7feg227/9cg10/afffffffeffffeg10/bg115/eg49/",
  "dg21/bg11/efffff9fffffbg49/effag32/eg17/eg39/dg47/cfffdg103/6feg15/ag17/9fdg21/dg17/df",
  "fffdffdfdg11/bfffffffefffeg13/efefbf9fdf9bg10/cg67/cg15/efffffffdg11/ag35/afeffa7f7g39",
  "/7ffffbg18/bg35/efeff6g23/4g30/bg11/cg23/dg16/bfffffdg36/7g16/bffffffcg37/7g11/dfdg11/",
  "dg19/efffffcfcg15/afffeg33/7feg31/3fffbg11/bg21/dfcg67/efffeg11/efffffdfffdfdg11/eg37/",
  "dg22/cffffffeg17/eg172/5ffffeg36/6g11/bg186/5g11/7fffff9g59/dg317/bfffbbg22/bbg22/bbff",
  "ffffbfffbbg48/5ffff7ff5g14/cffffff8g25/dfffffffff"]

/-- Packed bitset 61 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask61 : Nat := sunMask% [
  "g20/0ff3fffdfdffffffff0fefffffffff5dcfff99ebfffff3fffbeg10/bffffafebff09cfff99d9g225/b",
  "9g15/5fdg15/2bbg10/ddfff3g11/8bdg15/ag11/899fffffffefeff3g18/effffcg17/7ff7fffffffffaf",
  "fff4ffbg11/bff9ffffffaf2fffafaffbg132/9ffdbfcffdfcffffffbf9b9g10/dffbff9eccfffbcg10/ac",
  "fffbeebfefeeffefefff9b9g115/1fb1g14/bfafbffff5ffffffff4f4fbf7fffefff5dff1f95ef0fffbfff",
  "c7ef2fafffff9bff7fffff0ff1af8ffbag25/5f45f4dg11/2f03g11/5ff2ffffcfffff9ff8bff0f23f4ffd",
  "dfcffbffa0f09g16/bff9g12/bf2fbafffffcg12/cf6fcfffffff8f3fdg13/8fbffcffff9bffafaaff3f9f",
  "ffff8cffffff4fe5f5g18/effffeg12/5f7ff7ffffffaff3faffffffffa3ff0f2fffffbbfeg24/9fa18g13",
  "/bff7f3dffdfdg12/ef6ff7ffdddg11/bg16/9f9ffffffef23af9fd99bfffffffff7cg13/dff5ffcff5fff",
  "fffffcff7dfefffefffffffcfffcfeffffffff7cfcfffe4ffffccffffefffffffdfffddg24/3fa7f2fff7f",
  "fffffff2f2fff6f7fffff77ff2f3ffeffffffffb3ffafabfefffbff2faff26ff7ffbfbbfeffffff9fb9f9g",
  "14/8df9g12/1f8bg10/5dg13/4fffbg11/dfbffffffbf2fff9f99fdffffff5ffff7g17/7dffdfdg12/4fdf",
  "f5fffdg16/dg12/dff7fffffffdfffeg11/cff1dg15/85dfcffdffffffffcf1fcf4fffcfffffffcf99dfef",
  "ffffff83cfffffffff99ff6fbfef4f01eg13/efffcg19/eff7g10/77cfffffffff77efef77ef7fffffffff",
  "cf6ff7ffffdg15/efddcfffffffeffdcg19/effdfcffffffefcfcfff4ff7ff5dffff5dcceffffeffffcfef",
  "6fe4ffddcdefefe7fffddfefddcg10/deg13/9ffdf8fffdffffffffefffefcfffeffffdffdffde8cffffcf",
  "ffbef8ffbbcfffbaaffffff8ff9af8ff9ebffffff1ff1d9g14/15d5g14/1bdf5f5fddfff5df3ff3fbfffff",
  "9ffd7df7f33bfff99b9ffffff3f3bbg33/b7f3fffdfcffffffff37ffff7fe5ff55cfff9ffaffffffff97cf",
  "fffbeeg14/13efff9fcaffffff4fe7dg31/4f5fdfffffffff77cfffd5fe4ffff6ffd7dfff6fe4ffffeefff",
  "fff4f45cg13/5fe5f5g12/1ff7f0fff7ffffffff9ffbffdfdffdffffffbfbffafffff0ffabff1fb7fdff9b",
  "f93fffff1ff5ff9fdff9g26/4dfffff5fdffffff5f379f5f5ff5ff5dff0f15db2fffbbfff3df8fabbdff9f",
  "9fffeff73f23bg126/dg16/bg17/9fffffddg10/ddfffff5g11/5ffffddffffb7g10/9fffffffefedfdg12",
  "/dfcdfceffdffffffffafabeg10/dffefbbeabfffbbffefef9fbbffffbbaabfbfbbffffaf9f99b9fffffff",
  "ff9f9g30/5f47g10/55g17/3ff8fabffffbbfa2g11/8f89f9ffffff"]

/-- Packed bitset 62 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask62 : Nat := sunMask% [
  "g23/7g14/eg17/dffffffff7g20/efffffefdg233/9g15/dfdg90/7g23/dg35/dg14/bff9ffffffffag163",
  "/bg17/ecffffbcg16/eeffffeeffefeg141/afbg13/7fffbf7fffefffffffffdg23/9g13/ag31/7feff4g1",
  "2/7feg20/dfffff9g17/cffbffaffag17/bff9g12/bfefbafffffdg12/cfffdg11/dg23/9bffffffffbg57",
  "/5g16/eg50/eg20/7g23/7g35/dg28/eg37/efffeg13/eg27/eg132/dg14/8ffdg12/3feg26/5g47/7g17/",
  "7dffffdg12/effffdg80/afdg17/ef5g13/dfdfeg23/6fbfef4fafeg17/dg107/cg33/efeg15/dfffeg19/",
  "dfefffefefffffdg17/eg13/dffffcg34/eccffffcg24/efffeg144/3fffffdg16/e7g11/eg32/dfeg139/",
  "5g23/dg37/9fffffffff1g37/eg15/7fffbf5g13/dfdf6g19/9f9fffefff3fbfbg126/dg34/bffffffdg10",
  "/ddfffff5g16/ddffffb7g131/dg32/eg44/eg24/"]

/-- Packed bitset 63 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask63 : Nat := sunMask% [
  "g20/2ff3fffffdffffffff0g11/5fdg12/3g20/afffff0fdg233/9g15/7fdg15/3g47/bg13/dg12/3g41/7",
  "ff7g14/5g14/bg11/3g188/cg11/dffffffffefefffefffffdfdg151/6f6fff7fffffff5g21/afafffff9f",
  "ffffffffbg37/effcg12/6f0g26/9ffffffafaffeffdfffffbffbff0g35/6ffefffffdg12/cfefcg25/cff",
  "ffdg54/eg47/6f6g35/efeg13/bffffbdffffdg20/dfdg11/bg29/bg17/dg13/dfffffdg11/dfffdg41/dg",
  "17/ddg24/3fbff7g12/2f2fff6f7g27/efaffeffffff7ffffbeg10/eg26/aff9g12/1f9g11/7g14/5g30/d",
  "fdffdg11/7g17/7g23/dg44/dfffeg15/dg15/afdfdg11/df1fcf4fffcg33/bfff6fffffcg129/cg31/eff",
  "fcffffff7ff7g14/effffffefffe7ffdfcfefeff7ffffdfefffcg11/eg13/9ffff9g16/efcfffeg18/cfff",
  "fffeffffeffffafffffffafffbfefffeg138/3fffffdg16/e5ff5fdg23/eeg14/5fffffdffeg42/cfffdg1",
  "1/dg12/6g10/ecffffefffffffcfffdg31/bg23/dfdg27/1g11/3fffff9g53/5f3f9f7f7fffffdg13/bfff",
  "ffff9fffffffdf9fffefffbfafbg126/dg34/bfffffdg18/5g11/5ffffdfffffbg11/dg120/9g30/5g35/9",
  "fbfffffbg17/cfffffffff"]

/-- Packed bitset 64 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask64 : Nat := sunMask% [
  "g20/6ff7g14/6fefffffffffdfcg12/7g26/cfdg233/9g15/dfdg15/bg13/dg84/dg17/7ff7g14/dg14/bg",
  "153/bfffbg41/bcg16/efffffeg127/dg17/bfag15/6fffff7fffffff5g29/9fffffffff9g35/7f6ff7g12",
  "/6f2g26/dg20/bffaffeg35/6ffefffffdg52/dg133/9fbfcg13/bffffbfffffdg20/dfdg11/bg25/efefb",
  "g17/cg13/dfffffdg57/cfffffeg37/3ffff7g12/2f6fff7f7g39/7fbffbg18/bfbffbg14/8ff9g12/bfag",
  "11/dg14/4g42/dg22/7dffffdg17/dg36/7g23/cg19/afdg15/3fef5fffdg33/bfffefbfefcfcg123/efff",
  "cg35/efffffffff7g29/dfcfffffefffffdg17/eg13/dffffeg18/dg22/cg16/efffffffeg148/3fffffdg",
  "17/7ff5feg55/efffdg33/7g11/7fcg12/6g16/efffffffcfcfdg31/bg23/dg41/7fffff9g37/6g15/7f3f",
  "bf5f7g35/df9g11/bg126/dg34/bg24/5g16/dfffffbg55/afafeg23/bbg14/bfafffbfbbg23/9g44/5g57",
  "/"]

/-- Packed bitset 65 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask65 : Nat := sunMask% [
  "g23/3g14/6g17/dffffffff3fffbg16/bfffff2g235/9g33/7g17/7g11/bg41/eg26/cg35/dg17/9ffffff",
  "af2g375/7fffff7fffefffffffffdfff3fffffffefefafafffffdg45/7ff7fcg12/7f63g25/bff8bffaf27",
  "f6ffdffcffbffbff0g37/bafffffcg12/cf7fdfffffffff7g15/afbffeffff9bffafabff3g17/e7g25/eg1",
  "2/7g14/7g10/abffffag35/efcg78/dg28/dg13/dff7g17/7ffefffeg13/effffffff7dfefffeeg143/dg1",
  "7/dg12/3feg26/5g47/7g17/7fffffdg12/efdffdg44/dg18/bg18/dg15/7fff5g13/dfffefffffff8bcg1",
  "0/bff6fbg133/cg35/eg19/efffffffffcfefffffffffcfefffeg23/eg13/9ffffcg16/eg19/cffffcfffb",
  "efeffffefffbffffffff8g21/ddg16/d5g18/5f7fddg17/dg14/dffdffffffff7g36/7f7fffffcg16/e7g2",
  "0/d7fffffbeeg14/dg17/e7g32/7f7g18/7ff4ffff6ffd7dfff6fe6ffffefffffffcg19/e7f5g12/1ff7f0",
  "g18/dfdffdg17/0ffbbff3ff7ffffdbff3fffff9g53/7f77bg15/57ff2fffbfffffffafabbfffffffffeff",
  "fbf27g127/dg34/bfffffdg18/5g11/7ffffdfffffb7g162/7ff7g29/7ffbfbg33/"]

/-- Packed bitset 66 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask66 : Nat := sunMask% [
  "g12/4ffa104ffe54cffedc0f1a181f4a1f0f1a30ffcedc4fcefc2ffa320f0f112f3a32ff6f760f2f106f4e",
  "ffaf2a32ffffff1f2288ffffff5ffa080ff2004ff6440f130cff42040f0220ff8af81f131b2ff2221f1f11",
  "2f2262ff4ec40f0f000f0fffef2a22g18/5ffb111ff311ffffff5f13f91fd3151f9311ff9b9b3f3f3b3ff3",
  "371f1f913f3b33ff5fd51f1f113f13ff9f131fffffff1f3391ffffff5ffb117ff3337ff7571f531f1ff315",
  "ffffffff9f991f1319ffffff1f1f11bfff33ffffff9fff119f9bffdff311ffffffdffecfffffffcffa9fff",
  "ffff4ff6458f9a9b9f42050f0f01ffaafb0f02092ffa230f0f032faa2bff5f45ffffff0f02ff8f0201ffff",
  "ff1f2fa4ffffff4fff02ffff104ffff40f5f089fcf8d0f0f88ff8fc80f0f282ffff20f0f092f2f22ff5f55",
  "0f0f404f6fff8f0f81g224/2fa0ffffffcfffaf8fff20ffffffff1ff89f4f248f0f20ffdfaa9f1f39bfff3",
  "38f0f21afff22ff4f64cf4f758f0fff8f0f3g19/6ffbf2ffffff6ff7f62f33ff3f6ffe3f33f3fffffbffbf",
  "fbfff3f22f6ff32ff7f2ffeff6efafff3f2fffbf23f2ffffff9fea8cffffff4ffa00fffa00cffecc0f1209",
  "5fc64fff0200fffb880f02183ff373ff0f012f232fff4e440f0f010f46ff8f0210ffffff3f22aaffffff6f",
  "ffaa6ff2aa6ff6ef2f32faffffff7f7ffffffbfbffffff2ff2fa2f2fab2f22aaff6eee2fafaag18/bfea88",
  "fffffffffa88affa8aeffeee8fda889fda8c8fca88ffca888ffa8fffffff9fdf9dafeaafffeefcffffffdf",
  "dbff8fda89ffffff5f66f4ffffff4ffff44ff6f44ffff44f5eff5f46f44f46f4ffcefc4f46fc6ff6ff4f4f",
  "f56f66f6ff4ef45f5ff54f46ffcf5ff4ffffff9fff8fffffff4ffa88fff6006ff6663f13391f42840f428f",
  "ff8a8afffffffff2220f0f09afaaaafffe440f0f800f02ff8f0200ffffff1f2f85g10/04ffff24ffffccff",
  "1f0cffffffff0f24ff9fceffffffefff260f4f05g10/44ffff8c0fffff9f1f17ffffff9f22f8fffffffffa",
  "f89ff2f4ffffffaf32faffffffaf02f0fffbf9af22faffffff8f0ff1af2ff2ffffff8f0fff8f02ffcf02f0",
  "ffffff5f66c5ffffff4ffecd4fff45ffffff6f766f5f5f554f46f5ffcefdcfcedd6ff6674f4f4d6fe667ff",
  "fec7cf4ff5fff6g14/1f2f90g10/540fff50cfffdf0f1f1a1f4f342fafbfffafbaffffff2fff334f6f55ff",
  "ffffffcf569f8f98ff0fffbf2f32ffffff9ffac8fffffffffa889ffaf8dffecc9ffa889ffa8c9ffa88fffa",
  "889fffa8bffaea9fff8bffffeefffecc9ffff99ffaff9ffa88ffffffffeeccffffffcffa888ffa88cfffec",
  "afbaaa9fca8effffffff8a889f8f88effefe8f8f8daffabaffffff8f8f88afabffbfaaaaffffff1f62f0ff",
  "ffff4ffa800ff281ffffff0f5ac81f4f940f6288ffffff8f428f3ff2a20f5f836f66e6ff4ec64f4ff40f42",
  "ffcf4280ffffff3f23ffffffff4ffb151ff315cffffc0f131c1f6304ffffffff8f8c2f232f2ff3361f1f15",
  "2ff336ff4f4fff8f0c4f47ffaf2f26ffffff3fe6f2ffffff4ffa400ff2404ff6442ff2fa5fc64f0fc24fff",
  "cafc2fe26a2ff2f2ffffff2fe2e2ffee478fcfc8ffffff8fc240ffffff7ff791ffffff7fff112ff2106ff6",
  "463ff319bffafcfffa98fffa88fff20cffffff3fff73fff222fffe462fff002ffaffbff200ffffffdffefc",
  "ffffffeffeeecffefccffeccdfdecddfceccdfeeccffceccffdfddeffeeeffffffeffeeeffffffffcfcccf",
  "ceffffdeccffffffff2aag10/a2f2ff22f6ff66f2f322fffffffff9bbfff8eaf2f022f3ff73fafffbfffff",
  "ffff4e6f2f0f2f2f0fffef022g19/4ffa0c0ff2286ff66f4f1288ff520c8f1209ff9f882ff2086ff66eafb",
  "fab6f766fff5e4fffffff0f1aff8f9a88ffffff1f3b91ffffff4ffa004fff44ffffff0f1a1a1f6a04fffff",
  "ffffa888ffa882ffb320f0f052f2aa2ff5f55ff0f02ffffff8f0a10ffffff3f3fd1ffffff5fff511fffd15",
  "fff5f1f3f591f5ff5ffffffff9fdf1f1f597fff731f1f55bfbffbff7f771f1ff13f3fff9fffd1ffffff"]

/-- Packed bitset 67 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask67 : Nat := sunMask% [
  "g12/4ffa104ffe54cffedc0f1a181f4a1f0f1a10ffcedc4f4efc2ffa320f0f112f3a32ff6f760f0f104f4e",
  "ffaf2a32ffffff1f2280ffffff5ffa000ff2004ff6440f1308ff42040f0200ff8af81f13192ff2221f1f11",
  "2f2222ff4e440f0f000f0fffaf2222g18/5ffb111ff311ffffff1f13f91f53151f1311ff9b993f3f3b3ff3",
  "331f1f113f3333ff5f551f1f111f13ff9f131fffffff1f3391ffffff5ffb113ff3335ff7551f13191ff315",
  "ffffffff9f991f1319ffffff1f1f113fff33ffffff1fff119f9bff9ff311ffffffdffecfffffffcffa9fff",
  "ffff4ff6458f9a991f42050f0f01ffaafb0f02092ff2230f0f012f2223ff5f45ffffff0f02ff8f0201ffff",
  "ff1f2f80ffffff4fff00ffff104ffff40f1f089fcf8d0f0f00ff8f880f0f082ffff20f0f012f2f22ff5f55",
  "0f0f004f4fff8f0f01g224/2fa0ffffffcfffaf8fff20ffffffff1ff89f4f248f0f20ff9fa89f1f39bfff3",
  "38f0f21afff22ff4f64cf4f758f0fff8f0f3g19/6ffbf2ffffff6ff7f62f33ff3f6ff63f33f3fffbfbffbf",
  "fbfff3f22f2ff32ff3f2ff6ff6afafff3f2fffbf23f2ffffff9faa88ffffff4ffa00fff200cffecc0f1209",
  "5f464fff0200fffb880f02183ff333ff0f012f232fff4e440f0f010f02ff8f0210ffffff3f22aaffffff6f",
  "ffaa2ff2aa6ff6ef2f32faffffff7f77fffffbfbffffff2ff2fa2f2fab2f22aaff6eee2f2faag18/9fea88",
  "fffffffffa888ffa88effeee8fda889fda8c8fca88ffca888ffa8fffffff9fdf99afeaafffcefcffffff9f",
  "dbff8fda89ffffff5f66f4ffffff4ffff44ff6f44ffff44f56ff5f46f44f46f4ffcefc4f46fc6ff6ff4f4f",
  "f56f66f6ff4ef45f5ff54f46ffcf5ff4ffffff9fff8fffffff4ffa00fff2006ff6661f13191f42040f020f",
  "ff8a88fffffffff2220f0f01afaaaafffe440f0f000f02ff8f0200ffffff1f2f85g10/04ffff04ffffccff",
  "1f0cffffffff0f04ff9f8cffffff2fff260f0f05g10/44ffff8c0fffff9f1f17ffffff9f22f0fffffffffa",
  "f09ff2f0ffffffaf32faffffff8f02f0fffbf9af22faffffff8f0ff1af2ff2ffffff8f0fff8f02ff8f02f0",
  "ffffff5f66c5ffffff4ffe454fff45ffffff6f766f5f5f554f46f5ffcefdcfcedd6ff6674f4f456f6667ff",
  "fe454f4ff5fff6g14/1f2f90g10/540fff10cfffdf0f1f181f4f142f2f3fffafbaffffff2fff334f4f55ff",
  "ffffff4f549f8f98ff0fffbf2f32ffffff9ffa88fffffffffa889ffaf8dffecc9ffa889ffa8c9ffa88fffa",
  "889fff88bffaaa9fff89ffffeefffecc9ffff99ffaff9ffa88ffffffdfeeccffffffcffa888ffa88cfffcc",
  "afbaaa9fca8cffffffff8a889f8f88effefe8f8f89affabaffffff8f8f88afabffbfaaaaffffff1f62f0ff",
  "ffff4ffa800ff281ffffff0f52881f4f940f4280ffffff0f428f3ff2a20f5f816f66e6ff4ec40f4ff00f42",
  "ff8f4280ffffff3f23ffffffff4ffb151ff315cffffc0f131c1f4304ffffffff8b8c2f232f2ff3361f1f15",
  "2ff336ff4f4fff0f044f47ffaf2f26ffffff3fe2f2ffffff4ffa400ff2404ff6442ff27a1fc24f0fc24fff",
  "caf82fe26a2ff2f2ffffff2fe262ffce458fcfc8ffffff8fc240ffffff3ff391ffffff7ffb112ff2106ff6",
  "443ff319bffafcfffa98fffa88fff208ffffff3fff33fff222fffe442fff002ff2ffbff200ffffffdffefc",
  "ffffffeffeeecffefccffeccdfdecddfceccdfceccffceccffdfddeffeeeffffffeffeeeffffffffcfcccf",
  "ceffffdeccffffffff22ag10/a2f2ff22f6ff66f2f122fffffffbf9bbfff8aaf2f022f3ff33fafffbfffff",
  "ffff4e6f2f0f2f2f0fffaf022g19/4ffa080ff2086ff66f0f1208ff520c0f1209ff9f880ff2086ff66eafb",
  "fab6f766fff5e4dffffff0f12ff8f9a88ffffff1f3b91ffffff4ffa004fff44ffffff0f1a181f4a04fffff",
  "ffffa888ffa882ffb320f0f012f2a22ff5f55ff0f00ffffff8f0a10ffffff1f3fd1ffffff5fff511fff515",
  "fff5f1f1f591f5ff5ffffffff9fdf1f1f593fff731f1f51bfbffbff7f771f1ff13f3fff9fff51ffffff"]

/-- Packed bitset 68 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask68 : Nat := sunMask% [
  "g36/3ffbbf3g17/bffbbb7ffff7g12/7fbfb3ffffffbfbbg10/b3ag13/afffaf7ff7g12/a7g12/7fffbbff",
  "f7e7fffff72fabefffffefffafa32fbfffffbbg26/bfffbg13/3ff7377fff77ffffff3fff3b3ffb377ffff",
  "7ffbb33ffffff7fbff3ffbfffbfb3g120/eg19/efffefbfffffbff3272fff27ffffff3fff2b6fff67effff",
  "faffbabg12/aff7g16/ag20/a6g10/ebfefff2ffffeffffffbfffff3ffff3eg17/6faff26fffffbfbg227/",
  "bfa3g29/effff76efff37g11/bffffffeffff7efff6ffffffeefff77efffffefbg33/6ff7febfffffffeff",
  "ebff3f7g11/bfff3f26fffff2ff7f7ffeffeefag11/ag13/ag17/eeefffefffff7f7fef6fffffbeg10/ba7",
  "ff773fffff76fe7afffefff6faff37ff7g16/efeg23/efbffffeg38/abag35/eg13/efffeeefffeeffffee",
  "ffffeeffffeeg10/eg52/7g20/7ffffefffffffff7fe7ff7feg12/7ff7g11/7g14/7ff7g18/bg17/bbffff",
  "7fffff7g11/bg29/bbg11/3fffffffff3g74/7g31/bg11/eg39/effffeg18/effff7g18/eff7ffffe7g10/",
  "e7eg13/efffeg11/7fffff7f7ff7g10/efff6ff76f7fffff6fe76fffffefffeffffff7g19/7g17/eg11/ef",
  "fff37g22/b3g17/effbfbaffbg18/bg19/afffffeg12/bffbbfffffffbfffffbffbfag17/efffffbbfffff",
  "bg15/eg25/bfffeebffbfeg12/bfefebeffffeg18/efbfeaag20/7g32/7fffbf6g11/bfffbf3ff3ff6ffff",
  "f6ff7g14/2fffffeg33/bg12/effef26g21/b37fffff7fff337ffffffffbfbffff7ffffag11/eg15/afffe",
  "eg14/efffaffbffffffffbffbeaeffbfaffffffbffbfbffffeg16/bg134/effffeefffeeffffeg11/eeg12",
  "/effffeffffffefffeg11/eeeg19/eg15/afffbf6ff77fbg14/bffffffff3feb3f3ff73feg13/efff6fafb",
  "fbfbg33/bfffff7fff7g11/3fbfff3fffffff3fff7b7fff7fffffff7g17/3fffffbfbg119/bg27/bfffff3",
  "ffff7g24/7ffff7g14/bfff7fffffbg11/"]

/-- Packed bitset 69 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask69 : Nat := sunMask% [
  "g111/7eg17/effff7g35/7efffffffffefefffffefffefeg345/eg20/eg11/eg11/eg41/eg238/e7g29/eg",
  "11/7g28/eg11/7g96/7ffefffffeg25/eg17/eg11/7g29/7fffffffffefefffefffffeg25/eg23/effffff",
  "eg40/eg168/eg33/7g11/7g17/7g232/eg90/7g18/eg17/eg11/7g29/6g11/6fffffeg245/eg29/eeg20/e",
  "feg29/eg162/effefeg23/7g10/7f7g68/eg19/eeg184/efffffeg53/eg46/7g52/efffffeg49/7g29/7ff",
  "fff7g259/"]

/-- Packed bitset 70 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask70 : Nat := sunMask% [
  "g36/3ffbbf3g28/7g12/7fbfbbg144/bfffbg36/bg15/bbg178/7g35/bg17/7g340/bfa7g29/effff7feff",
  "f37g11/bffffffeffff7efff6ffffffeefff7feg44/7ffbfffffffefffbffff7g11/bffffff6fffffaff7f",
  "7ffefffefag11/eg13/eg29/7g11/beg11/ag11/77fe7afffefffffefff7ff7g18/eg25/bffffeg38/ebag",
  "35/eg41/eeg102/7ffffeg82/bbffff7fffff7g11/bg29/bg12/bfffffffff3g74/7g88/eg23/7g21/7fff",
  "feg13/eg29/7g25/efffef7fffff6ff76fffffeg10/7g19/7g29/effff3g42/effbfbaffbg57/bffbbffff",
  "fffbg83/bffffebffbg14/bffffbeffffeg18/efffffag53/7fffbf6g11/bg11/efffff6g17/afffffeg33",
  "/bg48/7fff33fffffffffbfbffff7ffffeg11/eg15/bg23/bffbffffffffbffbeaeffffeg16/eg16/bg150",
  "/eg11/eeg12/effffeg24/eg19/eg24/7g17/bg11/bg22/efffffafffffbg43/7g17/3g12/bg158/bg33/3",
  "g29/7g19/bg21/"]

/-- Packed bitset 71 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask71 : Nat := sunMask% [
  "g39/bg23/bg22/bffbg378/bff3ff7g17/7g11/bg17/bg343/bfa7g29/eg11/7g11/bg16/effffffefffff",
  "7g48/bfffffffeffffffff7g11/bffffff7fffff3ffff7ffeffeffeg11/eg13/eg41/bg12/ag14/efaffff",
  "fff7fafff7g19/efeg25/bffffeg38/abag35/eg29/eeg10/eeg99/7g20/7ff7g11/7g17/7g188/7g134/7",
  "fffff7g50/7g17/7fffef7fffff7fffefffffeg111/bfbfffbg18/bg59/bg48/eg25/bfffeebffbg18/ebg",
  "178/bg12/effefag22/bbg10/3b7ffffffffbfbg21/eg39/bffbg11/beag190/eg11/eg41/eg21/eg19/bf",
  "fff7g17/bffffffff7g25/efff7fafbg65/bg12/bg186/bfffff7g29/7g41/"]

/-- Packed bitset 72 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask72 : Nat := sunMask% [
  "g111/7g23/7g35/7g22/eg60/7fffffff7g51/7g155/7fffffff7g62/eg32/effeffffffffeg38/effeg23",
  "9/7g29/efffff7fffff7g140/efffffeg59/eg20/eg14/efffffeg12/7g49/eg38/eg180/7g23/7g11/7g1",
  "7/7g232/eg90/7ffffeg54/7g29/7g55/eg11/eg47/efffffeg41/eg119/eg20/eg234/7g17/7g73/eg179",
  "/eg23/eg62/eg24/7g28/effffff7g16/efffffeg278/7g66/"]

/-- Packed bitset 73 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask73 : Nat := sunMask% [
  "g36/bfebff3ffff3ffffff7g13/6ff73f3bffffffff3fbff7ff6g138/b3ffff73bfffffffff3fbfff3ffff",
  "ff3g12/bg15/b37g10/77fff7g16/3ff3ffffff7ffbfbfff77bffffff7f777fbff37g15/bffbg10/77bfff",
  "77g10/77ffbffffff37g11/efffffffeffbg16/bbffffffff2g11/2f3bffffffffef7f6f3ffb6g13/efb7f",
  "fbg337/7fe7ffffffefffafffff7fffffffff3fffffff6faf3f23ffffffbf3ffbffffffefff67bfffbffff",
  "fefffff77ef3g27/7ffbfbfffffffff7ff7f33ffff6fff3f3ff7g11/bffffffef6fffbff7f7ffefffefaff",
  "f7fafffffebg11/bbg10/bbbffff3g11/7g11/bbfffffffffbfbg10/77fff33g11/37fff7ffffff3g11/eg",
  "11/effffffbfffffffffbg38/bffbbg11/ag35/eg93/7ff7ffffff7g17/7f7fff7f7g15/7f7g14/7ff7ff7",
  "g14/7fffff7g24/bebfffffbffff7f7f737b7f63ef6f6feg21/ef6ffffbefffffefeffff77f67ffff636g1",
  "17/7g29/77g10/eg11/6g11/6ff7g20/67ffffeg13/e7ffffff7fffffffff7g13/7f7fffff6fffffffffef",
  "efffffffffefefffffe767ffffefefeff7fff7g137/babg18/bffbafbfffbbffffffbffffbg16/efffffef",
  "bg38/bfbg14/bbfbbg19/bffbg24/efffffefbfffbg23/efffbfbff7g10/7fff7f6fbf3f7fbfffffffaf6g",
  "15/7f7g15/6f67ffef6g11/73g14/bff73fffffff7f3b3g19/6g13/7ff7bffb3fffff6fffbf2f6ff7ffaf7",
  "fafffffffffefffffffffeg43/eg23/efefefefefffffffefefeg127/efffeg21/efefffefeg29/eg13/ef",
  "efffffffefffffffffeg24/7ffff33g23/bg22/efffffefffff3fffff63g23/b7ffff7fbfff77fff33fbff",
  "736fffff6g10/bfbg10/efff77ffffff6g135/3g13/7g11/7fffffff3g17/7f7g11/7f7g11/7f7fbg21/"]

/-- Packed bitset 74 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask74 : Nat := sunMask% [
  "g39/bg31/7fffbg13/7g142/bfffffbg10/bfbfffbg19/bg15/bbg52/77fffffff7f7f7g35/77ffff7g11/",
  "77fffffffff77g11/eg65/6fffff6g16/7g340/7fe7g26/3fffffff6faf3f67ffffffbf7ffbffffffefff6",
  "7ffffbfffffefffff77ef3g42/7ff7f3bffff6fffbf3ff7g11/bffffffef7ffffff7f7ffefffefafffffaf",
  "ffffeg12/bbg10/bbbffff3g11/7g22/bfbg10/77fff3bg11/77fff7ffffff7g11/eg28/bg54/ag35/eg12",
  "1/7f7g21/7f7g17/7g23/7g25/ebfffffbffff7ffffb7bfff3ffffffeg23/6ffffbefffffeffffff7fff7f",
  "ffff36g117/7g29/7g11/eg11/6g11/7ff7g20/67ffffeg13/e7g16/7g15/7fffff7g30/767ffffefeffff",
  "7fff7g162/eg35/efffffeg40/bfbg15/bfbg23/bg30/efffffbg23/efffbffff7g10/7fff7f7fbf7f7fff",
  "ffffffbf6g15/7f7g21/ef6g30/73fffffffff3b3g36/7fffb3fffffefffbf2ffff7ffff7g11/effffffff",
  "feg67/efeg171/efefffeg31/eg13/efeg17/eg24/7ffff3bg23/bg22/eg11/3g31/7g11/7fff3fffff7f7",
  "g18/bg14/7g143/7g13/7g19/3g31/7f7g15/bg21/"]

/-- Packed bitset 75 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask75 : Nat := sunMask% [
  "g38/ebfffffff3g20/6ff7ffbbg16/6g138/bffffff7bfffffffffbfbfffbg19/bg15/bbg11/77g30/7fff",
  "fbffff7bg32/bffbg10/77g16/7g11/7g11/eg27/bg23/3g13/efffffeg359/e7g26/3fffffff6fff3ff3f",
  "fffffff3ffbg10/6fffffbfffffefffff77ff3g27/7ffbfbfffffffff7ffff7bffffefff3f7ff7g11/bfff",
  "fffef6g11/efffefffffffefffffeg140/bfffffffffbg54/ag132/7ffffff7g19/7g21/7f7g14/7g26/7g",
  "26/bg10/7ffff3fbfff7ff7g27/7ffffbg13/7fffffffff77g147/77g10/eg11/6g11/7ff7g20/6g19/e7f",
  "fffff7fffffffff7g21/7fffffffffeg11/efffffffffefffffefeffff7fff7g245/bg110/bff7g10/7fff",
  "ffefbfff7fffffffffef6g39/ef6g12/7g17/77fffffffff7g21/6g13/7g13/6fffff6ffff7ffff7feg19/",
  "eg69/efeg11/efffeg153/efffffeg47/eg17/eg24/7fffff7g46/eg11/3fffff67g31/bffff7fff3fffff",
  "ff6g29/eg11/6g161/7g25/7f7g25/7f7g23/"]

/-- Packed bitset 76 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask76 : Nat := sunMask% [
  "g38/ebfffffff7g20/6ff7ffbbg16/6g156/bfbfffbffffffbg12/bg15/bbg43/7ffffffff77g17/7g29/7",
  "7g16/7g10/77g39/bg23/3g35/b7g342/e7g26/3fffffff6faf3f27ffffffbf3fffffffffefff6g11/efff",
  "ff77ef3g27/7g14/7ff7f3bffff6fffbf3ff7g11/bffffffef6fffbfffffffefffefafffffafffffeg24/b",
  "fbffff3g11/7g11/bg12/bg10/77fffbg12/37fff7ffffff7g30/bfffffffffbg38/bg15/bg139/7g17/7f",
  "7g21/7f7g35/7fffff7g26/bg10/7f7ff37b7fffff7g27/7ffffbg13/7fffffffff77g148/7g10/eg26/7g",
  "20/efffffeg13/e7g16/7g13/7f7fffff6fffffffffefefffffffffefefffffffefffffefefeff7fff7g24",
  "5/bfbg41/bg30/eg29/effffffff7g10/7fffff6fbfbf7fbfffffffef6g39/ef6g12/7g17/77g45/7g13/e",
  "fffff6ffff7ffff7feg19/eg69/eg145/eg25/efffffeg45/efeg17/eg24/7fffff7g46/eg11/3fffff67g",
  "23/bfffff7fffff77fff33fbff736fffff6g12/bg10/eg11/6g135/bg25/7fffffff3g45/7f7g23/"]

/-- Packed bitset 77 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask77 : Nat := sunMask% [
  "g36/bffbff3g32/bffffffff3ffff7g141/b7ffff77bg11/bfff3ffffff7g12/bg15/bbg11/77g48/7f7g3",
  "7/77g16/77g10/7g11/eg10/bg16/bg23/3bg12/6ffffbeg359/e7ffffffeg19/3fffffff6fbf3f73fffff",
  "fbf3ffbffffffefff67ffffbg11/77ff3g30/bfbfffffffff7ff7f7fffff7fffbf7g14/bffffffef6g11/e",
  "fffefffffffefffffeg133/eg71/ag35/eg121/7f7g21/7f7g14/7g26/7g25/ebfffffbffff7ffffffbfff",
  "3ffffffeg23/6ffffbefffffeffffff7fffffffff36g147/7g11/eg11/6g11/6ff7g20/67ffffeg13/e7g3",
  "0/7fffffff7g21/eg15/efeffff7fff7g245/bg20/bg47/eg11/bg27/bfbff7g10/7fff7f7fbg13/bf6g35",
  "/efffef6g30/77fffffffff7g21/7g16/7g10/6fffff6ffff7ffef7g21/eg67/efeg13/efefeg153/efeff",
  "feg31/eg15/eg17/eg24/7ffff7g47/efffffefffff3g31/7g11/7fff7fffffffeg29/eg11/6g169/3g45/",
  "7f7fbg21/"]

/-- Packed bitset 78 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask78 : Nat := sunMask% [
  "g18/6g17/3febbf2fffb6ffffff6feffeaffbba2faff7g11/e2fbfba6feg145/bfffffffffbbfbfffbbfff",
  "bbbfffffffffbffbfffbffffbffffffbbfffffffffbfbbffbffffffbbg145/bfffffbff7ff3g17/efffff2",
  "fffff2g17/2ff7ffbff7g334/2fa7g12/bfffb3ffffffff3ffbff6fefaf2fa7ffffffbf3ffbbffffbafafe",
  "7efffeeffefe6fffff7ef2g42/7ff3f33ffff6fffff37f7g11/bfffbfa2f6fff2ff7f6ffeffeefafffff2f",
  "ffbfeffeffffffffebag17/b2ffffffbf33bbffffffff3bb6ffffffaf2bfabffbfbff6fe7af63ffffeff7a",
  "fafa3af67ffffffb2ffffffff7feg25/3f73fbffffff7f7g18/bfa6f6fff2f6bafffffff3fffbbg20/efeg",
  "37/efeffeg35/eg16/eg10/7g14/6ffff7ffffff7f7ffffff7ff6f77f6ffffff6f7ffeefffff6ffff76f77",
  "f6fffff6ffffffef77ffef7ff6g116/7ff7g17/7ffffffffbg11/6ff7g18/3f6g14/7ffffffbg50/7fffff",
  "fffefeg21/efeff7g18/efe7ffffe7f7fffffffff7e7g24/7f77ff7f7fffff67ffffffffefefffefffef7f",
  "6feffff7e7ffffe7efeff7fff7g16/3fbg27/3fbfff7fbfffbfbg39/bfbfff7fffff7fbg10/bebg17/efff",
  "fffbffbbbbffbafbffbaeffffffbffffabffbfabfffefffffeeffffefbffffbbfffffbffbag11/eg25/bff",
  "bbbfffbag13/bfffeaeffffebfffeg19/afffffbfffaaffffffffebg18/bfffffff3f7bfb7f6fbf2f63bff",
  "fffffaf6bfffffbfb6f7fff6f6fffffefffffefff3f7fffef6fbbffffffff23g18/b7ffffffffbbg29/bbf",
  "ff7ff7fff3b6ffffffffafbeff67ffff6ff6ffffffffe7g14/2ffffeg12/7fe7ff3ff3ffffffff3ffbeaaf",
  "fffaffffffffe3f6ffefeg16/3f3fffffffff7f7g17/2fff7fffff3fbfffbfffffffeg10/eeg11/7fff3e7",
  "g10/e2fffffffff3f3g24/effffeg20/efeeg12/efffeeffffffefffeeffffffffefeeefeg17/ag24/7fff",
  "ff3g10/bbg11/bg22/efffffbfffff3g42/7ffff33bbff73bffff3bg10/bfbg14/77g16/3g125/3g27/3f3",
  "fff3g29/3f7g17/bfffffffffbg11/"]

/-- Packed bitset 79 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask79 : Nat := sunMask% [
  "g38/ebfffffff6ffffffffeffefffbfafffff7g11/effbffag378/bfffff3g29/bg17/bg343/afa7g26/bf",
  "fbffefffffffa7g11/bg11/7ffffffffeffefffff7g45/7ffbfb3ffffeffffff7f7g11/bfffbfb7fffff3f",
  "f7f7ffeffeffbg23/eg19/b2ffffffffb7fbg10/beg11/afffffbfffff7ffe7g10/affffff7g18/eg25/bf",
  "fbfbg38/ebag35/eg106/7g14/7g20/7ff7ff7feffffff7ffffeg12/7ff7g17/7g145/7ffffffffbg33/7g",
  "74/7g37/7g21/7g70/efffffffef7g15/efffeg25/bg27/bg13/bg39/bfbg22/bg32/bffbbg19/bffbg20/",
  "bfffffbg21/eg25/bffbfbg22/ebfffffeg44/ebg29/bff7fefff7ff7g10/ebfffffbffffffff7feg11/ef",
  "ff3g40/7ffffffffbbg29/bg11/bg10/bg23/eg15/bffffeg18/bg15/eabffffag196/eg17/eg11/eg11/e",
  "g159/bffbffffbfffffbg12/bg32/bg153/bfffff7g29/7g19/bg21/"]

/-- Packed bitset 80 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask80 : Nat := sunMask% [
  "g38/ebfffffff7ffffffffeg11/eff7g14/bfffffeg369/bfffffbfffff3g29/3g17/eg343/7fe7g26/3ff",
  "fffffefaf3fa7ffffffbf3ffbffffffefffe7g11/7fffff7ef3g45/3f33ffff6fffff3ff7g11/bffffffef",
  "6fffbff7f7ffefffffafffff2fffffeg12/bag17/b3fffffffff7g12/bg10/bfbg10/e7fff3fffffff7fff",
  "fa7fff7g44/bffbg38/bfeg35/efeg121/7ffff7ffffff7g23/7g22/7g140/7g20/7ffffffffbg11/7g23/",
  "7g14/7g57/7g10/eg26/7g20/e7ffffe7g12/e7g24/7f77ff7f7fffff6fffffffffefeg11/effffff7e7ff",
  "fff7effff7fff7g162/efffffeg29/efffffeg17/eg46/bg19/bg30/eg20/bg28/7bfbff6fbf2f6fbfffff",
  "ffef6g29/efffff7fffef6g11/73g19/7ffffffffbbg34/7ffffffbg10/bffffff7ffff7g45/7g45/eg28/",
  "7f7g21/7g43/7fff7eg22/7g52/eg45/efeg17/ag24/7fffff7g46/efffffbfffff3g42/7ffff33fbff73g",
  "17/bfbg14/77g16/bg125/3g27/3fffff3g71/"]

/-- Packed bitset 81 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask81 : Nat := sunMask% [
  "g38/effffffff6ffffffffeffefffffbfffff7g14/bffaffeg375/bfffff3g29/bg17/2g343/efe7g26/bf",
  "fbffefffbfafa7g11/bbffffbafbff7ffffffffeffefffff7eg47/3fb3ffffefffffbff7g11/bfffffbaff",
  "fffbff7f6ffeffeffbfffffag17/ebg18/b2ffffffbfb3g10/bfbfffffffefebfabffffbfffff7bff3g10/",
  "afa3fff7g44/3g11/7g22/befffff3febg34/efeg324/7g17/7ffffffffbg11/eff7g18/bg23/bg59/efeg",
  "26/7g20/eg19/eg25/7g23/efefffefffeg19/eg135/eg35/eg41/eg64/bg19/aeffffebg23/ag20/bg18/",
  "bg10/bfb7fefff3fefbfffffffefebfffffffbffffff7fefffffefffffefff3g40/7fffffffffbg41/bfeg",
  "32/eg33/7g22/eeffffeffffffffeff6ffefeg28/7f7g17/2fff7fffff3fbg11/eg11/eg11/7fff3eg12/3",
  "g62/efeg13/efffeg11/efffffffffefefefeg150/7ffffb3bbfffbbfffffbg10/bfbg15/7g16/bg153/3f",
  "ffff7g71/"]

/-- Packed bitset 82 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask82 : Nat := sunMask% [
  "g36/3febbf2ffffeg11/effffffeffff7g12/2fbfbeffeg145/bg10/bfbg23/bg15/bbg178/7g53/7g342/",
  "e7g26/bfffffffffafbfa7ffffffbffffbffffffeffff7ffffeefffffefffff7efbg42/7ff3fbbffffefff",
  "ffbff7g11/bffffffefffffbff7f6ffeffeefag11/eg31/b3g22/bg12/bg11/7fff7g13/7fff7g18/eg25/",
  "bffbfbg39/bbg33/efeg121/7g11/7g11/7g11/7g184/7ffffffffbg119/eg26/7g20/e7ffffeg13/eg25/",
  "7g44/7efffffefeffffffff7g16/bfbg27/bfffffffbg45/bfbg55/bffbafbfffbfffffffbg21/efffffef",
  "bg53/bffbfbfffbg14/bffffbg30/afffffbg14/bg29/bff7fffbf6fefffffffffbfeg15/7feg11/efffbf",
  "ffffefeg31/b7ffffffffbbg37/7fff3bfffffffffbfbefff7g16/eg15/bg35/bffbfag20/efeg16/bg160",
  "/efeeg28/eeg12/efeg17/eg24/7fffffbg10/bg12/bg22/efffffbfffffbg47/bffbffffbfffffbg12/bg",
  "158/bg33/3g49/bg21/"]

/-- Packed bitset 83 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask83 : Nat := sunMask% [
  "g15/bg20/bffbbfbffbg29/bbfffffffbfffbbg20/b3ag10/bag10/7g10/efag22/7eeg14/efefefaffaaf",
  "bffffffbg23/b7fbff733g11/bbff3ffffff77fffbbfffff7bffff7g10/b37g12/bff7g30/7ffff777fff7",
  "7fffff7g41/7g11/7g10/7g12/eg10/bbg10/77fffffbffff73ffffff3fffbfffffb6bg10/6ffffb2g16/7",
  "g16/efefffffffefffefffff7g12/effefefefefeeffefffffffffeffffeffffeg17/7feg235/bfa2fffff",
  "fefffffbg21/6fafbf73ffffbfbffffbffffffefff67efff2g11/7fefbg42/7f7ffffffffefffffbg14/bf",
  "ff7ffefffffeff7f7ffefffefafffffbfffffeg12/bbg10/bbbffff37g10/7fffff7ffffbfbfffffffffb7",
  "bg10/77fff33g16/7fffff7g12/eeg10/bbg12/bffffag48/bfffag36/ebfffbbg12/bfffffbfefeaffffb",
  "g46/bg10/eg41/effeffeg72/baaffffbbffff77ffff3bfff3fffffbeffffbbg11/6fffff6ffffbaeffffe",
  "efffffbfff7fffff3g24/3fffff77g10/3g15/bg19/7g39/ag14/eg17/bffffffffaff2ffffffffeffag11",
  "/7ffbg11/afffffb7ffffeg13/eg55/efffefffffffeff7f7ffffefeffffffff7g16/eff6g11/efffff3g1",
  "1/affef3fffefffffafbg11/7g18/effafbaffbg38/bg12/bffbafbffbfbffffbfbffffbfffffeffffefff",
  "ffeeffffeg27/effefffffffffbfbg12/bffffabg14/bffbfeffbeffffeeg17/afafffafffffbg27/bfbff",
  "7g12/efffffbg13/bfffeffff7ffefffefffffeg13/afffffeg27/7fbff737ffffffbfff3g15/efbffffb6",
  "g12/7eff33fffefefffafaeeff7ffafeg11/effaffffffeffbeabffffbg18/efebffffffffbffbeafffffe",
  "g14/efeg13/afebg150/efffefefffefeeg12/effffeg24/eg19/eg12/bffbffffffff7ffbg13/bbffffaf",
  "ffbfebfffff7ffeg13/efffafefffbfbg31/7g11/7g11/7fffff7g11/7fffff7g167/7fbg17/bg13/bg35/",
  "bg21/"]

/-- Packed bitset 84 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask84 : Nat := sunMask% [
  "g111/7g23/7g52/efffffffffeg56/7fffffff7g45/7g113/7g35/7g11/7g53/7g16/eg32/effefffeffff",
  "eg42/eg238/6g36/effff7g18/effff7eg17/eg83/efffffeff7ffffffffeg13/eg80/7fff7g17/7g19/eg",
  "29/eg119/eg62/eg44/eg278/eg44/effffffffeg14/7g21/7ffffeg81/eff7g34/eff6g29/effeg44/eff",
  "fffeg128/effeg29/eg20/efffffffffeg17/efffffeg83/eg23/efffffeg86/7g17/7ffffeg14/eg36/eg",
  "16/eg38/eg164/eg42/eg19/eg24/7g28/eg23/eg351/"]

/-- Packed bitset 85 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask85 : Nat := sunMask% [
  "g15/bg20/bffbffbg32/bffffffffbg146/b7fbff77bg11/bbff3ffffff77g11/bg15/bb7g106/7g11/7g2",
  "3/eg10/bg11/77g28/bg12/6ffffb6g16/7g342/e7ffffffefffffbg21/6fbfbf73g11/bffffffefff67ff",
  "ff2g11/7fffbg42/7g31/bffffffeffffffff7f7ffefffefag11/eg121/eg83/ag251/abffffbbffff7fff",
  "fffbfff3ffffffeg23/6ffffbafffffeg16/3g118/ag32/bffffffffaffbffffffffeffbg11/7ffbg11/af",
  "fffff7ffffeg13/eg70/7f7ffffefeffffffff7g145/bg12/bffbafbffffbffffffbg27/eg40/bfbg17/bb",
  "g22/bffffffeg17/eg11/bg27/bfbg21/bg13/bg41/eg29/bff73g11/bg22/bg17/33fffefefffafaffff7",
  "ffafeg11/efffffffffefffeg63/efeg13/efeg155/efefffeg65/eg24/7g16/bg11/ebg22/efffffeffff",
  "fbg31/7g11/7g223/bg49/bg21/"]

/-- Packed bitset 86 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask86 : Nat := sunMask% [
  "g36/bfffffbg46/bg149/bg11/bg23/bg15/bg131/7g35/7g11/7g35/bg17/7g343/7g36/effff7g11/bff",
  "ffffeffff7eg17/efbg42/7g10/eg20/bffffffefffffeff7f7ffefffefag11/eg12/bg53/bfbg11/7fff3",
  "g17/7g44/bffffbg311/bg11/bfffbg35/bg13/bfff7fffff3g172/eg14/7g21/7ffffeg84/7f7g15/7g19",
  "/7g17/bg11/bg50/bffbffbg38/bg12/bffbffbg11/bg83/bffffbbg22/bg24/efffffafffffbg65/bg11/",
  "eg23/afffffeg68/bg13/7fff3ffffefffffbffffff7ffffeg11/effbg12/bg23/eg11/bffbfbg36/bffbg",
  "154/eg51/eg19/eg24/7g28/ebg22/efffffefffffbg267/bg49/bg21/"]

/-- Packed bitset 87 in the quad geo3r10pos x certificate. -/
noncomputable def certificateQuadGeo3R10PosXMask87 : Nat := sunMask% [
  "g111/7g34/eg41/eg66/7fffffff7g45/7g113/7g35/7g11/7g53/7g16/efffffffffeg25/efffeg286/7g",
  "41/7g18/effff7eg62/7g38/efffffeff7f7ffffffeg13/eg534/7g124/eg44/7ffffffffeg14/7g21/7ff",
  "ffeg81/eff7g37/7g212/eg53/efffffffffeg17/eg89/eg29/eg83/efffffffeg15/efeg11/efffffffff",
  "eg29/eg53/efeg155/eg71/eg24/7g28/eg23/eg351/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R10PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R10PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R10PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R10PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R10PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R10PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R10PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R10PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R10PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R10PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R10PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R10PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R10PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R10PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R10PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R10PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R10PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R10PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R10PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R10PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R10PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R10PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R10PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R10PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R10PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R10PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R10PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R10PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R10PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R10PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R10PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R10PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R10PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R10PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R10PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R10PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R10PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R10PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R10PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R10PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R10PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R10PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R10PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R10PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R10PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R10PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R10PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R10PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R10PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R10PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R10PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R10PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R10PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R10PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R10PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R10PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R10PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R10PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R10PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R10PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R10PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R10PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R10PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R10PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R10PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R10PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R10PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R10PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R10PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R10PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R10PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R10PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R10PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R10PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R10PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R10PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R10PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R10PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R10PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R10PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R10PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R10PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R10PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R10PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R10PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R10PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R10PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R10PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [74552, 20109, 20137, 39159, 27238, 8150, 115849, 20193, 51563, 69953, 136957, 8191, 48291,
    115810, 142, 25764, 51614, 165411, 118951, 76931, 165, 47958, 31665, 25386, 277974, 115826,
    20525, 102565, 70119, 102368, 48368, 153978, 26038, 206550, 74709, 26021, 198541, 198505,
    51937, 28471, 20641, 20772, 130991, 115949, 39447, 145198, 144407, 39330, 25721, 275738,
    135850, 130379, 144161, 28532, 150923, 22191, 59839, 85504, 151168, 75993, 39798, 151074,
    75074, 92401, 1386, 50027, 70887, 50899, 26331, 52806, 9108, 20862, 232075, 25639, 39546,
    70469, 96000, 48085, 207808, 46176, 49980, 165704, 151206, 52350, 766, 70745, 75954, 203234,
    27473, 31934, 273754, 221588, 22165, 95960, 241240, 244784, 218650, 228240, 60204, 168754,
    91375, 21118, 52692, 21281, 9166, 196334, 154637, 21477, 228870, 137046, 70789, 174732,
    207955, 163237, 70494, 131093, 151007, 9874, 52788, 36567, 9951, 151055, 71685, 207300, 9579,
    948, 178944, 166049, 287157, 70913, 203276, 180755, 85491, 213646, 204462, 207186, 180653,
    168953, 29529, 61370, 154921, 123888, 63076, 11207, 208011, 60581, 91273, 10881, 221692,
    252211, 53255, 276483, 53300, 22329, 10387, 280456, 206722, 288976, 2272, 83067, 48778, 76047,
    2410, 85919, 124146, 283531, 272211, 83445, 3194, 144091, 242125, 10896, 33697, 128290,
    207354, 241260, 116850, 313911, 61313, 48119, 144497, 136602, 271715, 146878, 259572, 21919,
    231477, 146200, 23160, 231339, 116298, 171905, 152219, 61599, 61138, 199499, 11939, 111404,
    124891, 102085, 34156, 237788, 223693, 222642, 12560, 120620, 12597, 260784, 40343, 271912,
    222976, 184609, 100709, 21634, 185825, 85683, 147425, 110450, 244590, 237514, 30087, 48635,
    165525, 54466, 173840, 151507, 154947, 82302, 199227, 232115, 208168, 116180, 53104, 116931,
    214298, 191252, 11868, 166722, 116527, 119174, 299145, 213579, 97053, 80670, 105001, 12053,
    102940, 72035, 158591, 144538, 55145, 2791, 131912, 217197, 123658, 117297, 77668, 120567,
    105282, 146461, 11501, 12621, 147227, 199714, 249909, 4462, 111211, 94723, 22902, 112028,
    152715, 146646, 41612, 120863, 5154, 129883, 51355, 278119, 169004, 253984, 29608, 224349,
    116498, 22493, 123979, 157880, 217298, 214409, 13063, 97003, 230930, 232214, 63125, 181532,
    105041, 37001, 93642, 34194, 54980, 111504, 13871, 4911, 124726, 13887, 167340, 86995, 232444,
    2750, 41747, 199099, 111658, 119249, 108865, 62567, 242202, 146402, 63396, 4242, 152375,
    274233, 158425, 63448, 193513, 22730, 100960, 118791, 77327, 111823, 158700, 12654, 14012,
    259326, 154755, 155345, 41062, 259641, 2937, 169138, 50323, 63672, 11603, 116738, 30664,
    188413, 206717, 276508, 271516, 33723, 62102, 222739, 30328, 13206, 107802, 232399, 168480,
    163665, 123199, 83171, 101776, 30398, 63812, 216444, 40634, 77573, 111573, 97306, 191276,
    30503, 4049, 77653, 4276, 168410, 63435, 151638, 116687, 79471, 63906, 180977, 39032, 12478,
    72302, 97656, 235601, 5126, 289911, 290329, 284284, 14133, 230302, 214602, 240602, 139203,
    205138, 141783, 64354, 254172, 304348, 312384, 105733, 299666, 314653, 185229, 82121, 75642,
    168209, 274324, 175984, 232713, 168224, 244620, 42006, 318115, 200166, 189996, 105849, 318141,
    194127, 81304, 98407, 250114, 314227, 155434, 281760, 325415, 176357, 109218, 5729, 159601,
    281816, 159666, 176424, 297771, 273416, 188609, 258837, 271787, 200519, 299081, 27962, 98653,
    325425, 266915, 24058, 304585, 65717, 159860, 257992, 93952, 49688, 172820]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [65867, 254562, 272586, 144777, 76371, 318907, 253722, 125452, 15184, 31007, 301802, 34582,
    31033, 15222, 235903, 238185, 310972, 46596, 200738, 144244, 65999, 170136, 284760, 302810,
    321012, 186628, 305363, 250301, 289273, 88254, 172942, 286640, 166988, 24255, 242700, 310259,
    176650, 312246, 240709, 113002, 229814, 82358, 262138, 307495, 172974, 261266, 320503, 56548,
    213185, 325254, 283761, 319876, 205458, 254730, 140182, 319524, 136388, 216650, 239988, 36277,
    191109, 294183, 80084, 279126, 201151, 300827, 217753, 130117, 148617, 258129, 201202, 28075,
    187130, 274107, 24474, 279201, 280107, 272795, 325470, 173048, 220655, 318255, 191085, 120980,
    177353, 92115, 295390, 198304, 250891, 267287, 266137, 67316, 117686, 177390, 272915, 133915,
    317663, 67605, 231621, 327965, 314965, 67782, 278617, 283458, 308910, 324690, 57313, 136036,
    140759, 307983, 289540, 328196, 201642, 138076, 213026, 134301, 155847, 261441, 293550, 89708,
    260625, 288733, 179811, 34792, 313733, 44362, 155914, 260245, 234106, 220948, 149499, 201932,
    149532, 256216, 308986, 309193, 46708, 300978, 280178, 221110, 323370, 251327, 141038, 68486,
    129272, 165012, 301454, 44878, 267709, 321789, 262674, 289638, 185251, 300081, 238973, 262713,
    196756, 68660, 103817, 109525, 252602, 18179, 241516, 202616, 45054, 291256, 313460, 149991,
    78981, 99536, 245664, 45167, 115313, 316344, 244715, 19411, 210843, 282448, 306192, 285990,
    210881, 255955, 285798, 222587, 171649, 19665, 157459, 282518, 49418, 107353, 267963, 285191,
    228033, 118093, 69688, 289841, 178800, 91066, 228081, 183535, 318419, 79129, 298368, 203110,
    297567]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [36308, 20090, 58939, 28292, 31656, 203122, 58960, 25434, 49, 123713, 47085, 154027, 25358, 116,
    20341, 59012, 51631, 35516, 38719, 47600, 27288, 185594, 109777, 28436, 115914, 141188,
    189183, 236043, 20272, 70159, 214118, 118184, 184421, 28453, 8491, 222358, 28568, 115935,
    20502, 271488, 91123, 224116, 212069, 85179, 70395, 47140, 121667, 150886, 59392, 293032,
    21651, 52315, 213925, 27445, 32870, 85149, 38811, 130386, 740, 82873, 74683, 241822, 50895,
    102897, 59752, 75094, 82673, 76747, 74600, 1401, 107495, 116131, 21048, 52327, 294281, 36632,
    39667, 102731, 21122, 33968, 122339, 191002, 36749, 189867, 70603, 47232, 230818, 52286,
    146771, 297689, 131552, 186001, 141686, 14058, 92392, 138215, 33234, 46206, 47435, 131126,
    151188, 85455, 237028, 52768, 33263, 231971, 70855, 3309, 53352, 236573, 71421, 232032,
    247970, 53656, 111373, 185179, 29352, 13434, 112364, 259625, 61657, 246275, 311608, 86665,
    207739, 87141, 20388, 121685, 9224, 31913, 9183, 52764, 211202, 75978, 261141, 10993, 92834,
    75246, 27612, 199452, 29190, 72593, 280330, 1831, 168976, 152127, 86255, 10539, 120516,
    199207, 23182, 45914, 123431, 318441, 100561, 31841, 95501, 84989, 172406, 78025, 172471,
    169575, 116552, 307458, 237106, 296907, 152236, 40683, 236959, 131505, 87311, 40739, 23561,
    121540, 72848, 232476, 40304, 206666, 92775, 122181, 138802, 81165, 242238, 46175, 12826,
    252518, 112661, 246191, 101036, 71617, 14018, 41825, 222255, 66332, 75673, 313545, 249015,
    205502, 193400, 194042, 246874, 92066, 302447, 126344, 160896, 149140, 89055, 289424, 270010,
    16541, 247170, 319055, 155873, 290710, 49269, 161750, 303252, 328055, 255497, 114730, 218152,
    260342, 294740, 178032, 319304, 82163, 253228, 127939, 298997, 123057, 49887, 319744]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [79167, 25260, 203145, 58997, 59108, 204548, 154514, 118931, 185048, 28427, 150850, 112477,
    121703, 71672, 116341, 70708, 138200, 70641, 102626, 110800, 23135, 94364, 82267, 211193,
    206346, 27588, 1567, 146041, 237051, 71866, 137805, 228340, 93621, 95544, 232232, 120765,
    96585, 22711, 224894, 72305, 126125, 126421, 67992, 287986]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [43, 79167, 25471, 25260, 20174, 59033, 204548, 58997, 118931, 59108, 464, 85203, 150850, 70641,
    93295, 1678, 52896, 228340, 232232, 229377, 203631, 107680, 22711, 120827, 66693, 126421,
    287986]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [79167, 25471, 203145, 58997, 212484, 59033, 118931, 110089, 112477, 94364, 121703, 92469,
    71672, 31826, 110103, 70641, 230431, 143096, 150850, 82427, 8966, 52896, 189852, 146041,
    237051, 137805, 23135, 228340, 274126, 203631, 96585, 144562, 190794, 120942, 126125, 325607,
    287986, 69551]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [81882, 25260, 80367, 38690, 343, 204548, 154514, 59108, 59025, 110145, 59102, 211193, 206346,
    70641, 85118, 464, 21671, 28683, 116341, 85357, 1567, 29311, 124306, 120827, 172653, 160554,
    126421]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [43, 58939, 217010, 38690, 25471, 20174, 47085, 27271, 25260, 123727, 81919, 59033, 20553,
    109777, 213931, 27288, 25539, 343, 33217, 197999, 266588, 74600, 50740, 231896, 464, 736,
    8685, 47140, 51447, 31882, 70277, 95850, 91172, 80384, 94435, 70655, 33273, 224071, 85149,
    222358, 82925, 71216, 283221, 181880, 241822, 59392, 52363, 29428, 45966, 1678, 52896, 76873,
    130390, 110089, 185062, 156442, 70064, 82815, 203356, 38811, 28947, 52286, 8451, 163322,
    95722, 31826, 110400, 189867, 38748, 60320, 121685, 155080, 91340, 1199, 231971, 28918, 77492,
    27676, 47727, 154364, 35637, 95989, 213078, 40025, 60957, 203538, 53414, 21903, 199045, 53477,
    54697, 11987, 199526, 254092, 219655, 22695, 87141, 1520, 85532, 20832, 10819, 1725, 157743,
    190711, 229484, 29190, 3324, 41200, 85809, 206042, 3417, 2307, 186001, 173939, 204736, 204179,
    26215, 247993, 10198, 199215, 35317, 175303, 123431, 318441, 111373, 208442, 29668, 26768,
    237094, 86048, 158262, 208510, 185896, 138664, 122116, 124360, 55095, 72117, 29883, 151605,
    112364, 62486, 175712, 120827, 211983, 96891, 79745, 23710, 237028, 156506, 1995, 168901,
    77864, 3200, 96081, 33777, 92834, 136234, 256619, 60604, 26508, 207386, 2218, 235012, 71421,
    135334, 71893, 284268, 45914, 222421, 169565, 23338, 169337, 172511, 296907, 229377, 3640,
    4879, 3714, 188467, 169403, 263790, 169101, 2733, 146348, 55286, 107861, 214467, 96531,
    211277, 40739, 54052, 83754, 107680, 77695, 179137, 232476, 96608, 229609, 50276, 13479,
    252518, 94395, 13678, 101049, 22116, 41825, 172653, 256655, 312419, 174034, 290801, 169695,
    314540, 98043, 242368, 301051, 142399, 216524, 236653, 250015, 186316, 78407, 264128, 237419,
    164348, 276414, 235325, 31073, 225913, 197266, 42714, 269694, 283721, 140053, 321819, 310511,
    177082, 279194, 67257, 7114, 7131, 128639, 160940, 160963, 314939, 243008, 16611, 217623,
    122862, 7234, 317743, 293526, 7497, 222051, 187656, 136718, 136497, 68093, 218152, 90220,
    17808, 294740, 297372, 104357, 171292, 34850, 289701, 74212, 167899, 211790, 24871, 119686,
    104004, 115282, 123057, 91086]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [36308, 203122, 51631, 154027, 58960, 154042, 49, 58997, 28436, 59020, 115787, 59102, 150850,
    271488, 141188, 245629, 20272, 28568, 82673, 39600, 205052, 59108, 85179, 294281, 230818,
    48425, 20811, 94164, 36632, 31793, 9183, 52768, 151993, 223510, 2271, 151459, 138358, 168976,
    2438, 185179, 72067, 76285, 14018, 50895, 39667, 70899, 102731, 76100, 33234, 47355, 59752,
    52531, 222635, 36681, 53352, 236573, 72593, 244442, 50011, 168972, 116431, 280330, 232032,
    53656, 228340, 29311, 172406, 130437, 34119, 169575, 97171, 213371, 93472, 55964, 203631,
    246116, 13434, 274258, 101036, 71617, 30595, 158487, 88338, 139869, 75673, 278358, 160459,
    254798, 160896, 149140, 16541, 118846, 307623, 190194, 89723, 177919, 28234, 18259, 328708,
    319304]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [8121, 69941, 8392, 35149, 154042, 8496, 25404, 58997, 8231, 31698, 272310, 355, 313, 20811,
    8918, 141167, 59020, 145161, 59066, 45749, 168038, 107463, 245629, 145422, 224110, 31793,
    95203, 48425, 31902, 181792, 21671, 1645, 129317, 52181, 21097, 61071, 185840, 232327, 94164,
    85127, 47328, 70907, 52834, 8981, 21694, 84774, 84896, 33618, 269259, 206025, 77089, 151459,
    237597, 168976, 169548, 84989, 11979, 172060, 23406, 97171, 62192, 93472, 128355, 55964,
    40682, 152305, 145640, 166092, 53130, 52652, 26364, 141225, 52823, 76848, 166601, 180795,
    279288, 224501, 280414, 93570, 11698, 122094, 137836, 116431, 222712, 306267, 246248, 212588,
    10690, 60646, 307465, 169365, 213371, 224632, 230753, 158330, 83690, 217182, 302785, 12260,
    246116, 175705, 26928, 206807, 30595, 120845, 158487, 3016, 139072, 30752, 132186, 307860,
    222469, 327759, 147903, 303860, 14904, 250308, 309918, 262060, 75677, 261173, 16604, 206289,
    202195, 294792, 18259, 228096]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [8121, 79167, 31656, 58960, 28436, 49, 154042, 8392, 58997, 25404, 212484, 272310, 203203,
    20811, 141165, 116, 20301, 59066, 79609, 28568, 25941, 70159, 224110, 181792, 150850, 31793,
    1645, 36632, 59108, 8607, 50895, 224116, 53130, 1484, 52768, 129317, 277475, 151993, 223510,
    228340, 11979, 185840, 23406, 72067, 97171, 152346, 1508, 52823, 20893, 9558, 84774, 222635,
    136584, 36681, 280414, 91218, 22284, 11698, 77089, 244442, 137836, 53656, 212588, 96166,
    60646, 213371, 158330, 80705, 55964, 40682, 203631, 131936, 61667, 229443, 37771, 120845,
    55624, 3016, 214555, 30752, 36252, 147903, 250308, 250339, 309918, 75677, 261173, 160429,
    31178, 252310, 307623, 270461, 328342, 18259, 325529, 78940]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [69941, 58960, 49, 33420, 28436, 27445, 8496, 70330, 59102, 59012, 45749, 80367, 145161, 141188,
    115935, 94172, 36632, 32684, 141167, 32870, 85323, 25404, 8739, 102829, 39600, 31902, 31698,
    224110, 166067, 193968, 271488, 31793, 110145, 294281, 82673, 230818, 48425, 70102, 107463,
    121667, 197444, 212081, 85357, 1645, 61057, 205052, 174927, 59108, 85127, 47172, 39667, 21671,
    93344, 70907, 224116, 46206, 102836, 52768, 47232, 231312, 237597, 116450, 168980, 2438,
    169548, 10690, 10712, 84989, 124306, 208642, 76285, 128355, 232327, 9667, 31913, 52834, 84875,
    116131, 52764, 118173, 141225, 52823, 84896, 60793, 263726, 93570, 53356, 72593, 122094,
    189320, 223070, 232040, 212588, 38840, 29311, 172406, 80894, 172060, 23406, 194458, 169575,
    169365, 224632, 93472, 3788, 92604, 158604, 72882, 249816, 274256, 2981, 158487, 218296,
    319780, 147903, 182476, 148098, 262060, 75677, 193400, 160896, 16604, 226922, 89723, 7666,
    247692, 305916, 264992]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [36308, 79167, 8121, 31656, 58960, 25471, 20174, 203122, 123713, 51572, 49, 154027, 25358,
    58997, 51623, 116, 154042, 47600, 27288, 91123, 28436, 59033, 198001, 207901, 20272, 74600,
    8491, 212484, 70159, 118184, 231896, 36632, 36546, 20811, 20502, 59462, 28568, 224116, 115979,
    128233, 50740, 85179, 92469, 266588, 59392, 33234, 76747, 94435, 91174, 293032, 50895, 52896,
    130386, 39697, 70641, 224071, 150850, 31793, 277475, 110089, 31882, 74683, 1551, 116131,
    52531, 222635, 95720, 31826, 33263, 231971, 189867, 28947, 20388, 154364, 53130, 1199, 8966,
    94468, 136584, 294281, 110103, 239918, 52286, 75978, 40025, 77089, 85809, 223510, 173915,
    244442, 2218, 96166, 311608, 137280, 122181, 87141, 23710, 39667, 29430, 31913, 9183, 47355,
    52764, 85455, 237028, 52768, 151993, 194410, 21903, 169237, 186001, 1865, 248288, 123431,
    318441, 23392, 254092, 86048, 181012, 97171, 55095, 3909, 112364, 172586, 143096, 253564,
    151710, 168887, 207739, 79745, 8451, 9224, 91340, 20832, 76848, 70855, 230431, 261149, 3309,
    196385, 71421, 146911, 247968, 53656, 199215, 228340, 284268, 23256, 36916, 274126, 111373,
    304471, 143627, 111420, 277951, 296907, 163626, 72067, 213371, 158560, 80705, 55964, 152236,
    236959, 203631, 54052, 13360, 179301, 107680, 61657, 40852, 61667, 47807, 224859, 92775,
    86665, 246159, 252518, 37771, 120844, 55624, 249717, 235317, 222255, 265630, 88338, 139869,
    197266, 75677, 281870, 222501, 283721, 236891, 248434, 317804, 24386, 254798, 43581, 246874,
    302447, 67160, 292159, 223774, 262330, 67257, 149140, 243008, 95037, 228645, 325607, 122848,
    238800, 247255, 307623, 275383, 177576, 74057, 155945, 218152, 90220, 258534, 270558, 58227,
    212831, 106718, 18259, 298265, 107207, 99812, 312840, 90923, 247822, 268468, 153825, 150439,
    127939, 123057, 101650, 269023]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20090, 51551, 28292, 47085, 58939, 20341, 189183, 212069, 115914, 109777, 28453, 82873, 47140,
    70395, 236043, 102897, 38811, 52315, 150886, 1484, 145658, 204570, 33352, 38971, 14058, 740,
    121703, 85149, 589, 241822, 71672, 52327, 78025, 141686, 95485, 91163, 192725, 46206, 47435,
    1567, 122339, 21048, 36749, 189852, 92834, 146771, 2271, 2438, 137805, 136783, 84989, 172406,
    12023, 123206, 131505, 112477, 282860, 112661, 126344, 209786, 114730, 177919, 294740, 253230]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47085, 58939, 27271, 115787, 81919, 109777, 1678, 213931, 25539, 82873, 145681, 47140, 222358,
    95485, 116793, 1645, 38811, 59066, 91163, 33273, 52652, 343, 70064, 104136, 85149, 589,
    150886, 71216, 9467, 70521, 92834, 206385, 122116, 22695, 147198, 158477, 70277, 424, 464,
    47397, 165497, 1484, 39826, 118988, 207386, 204179, 185840, 199550, 172511, 208510, 3714,
    169403, 2733, 123206, 131705, 143075, 80013, 112477, 103531, 22116, 309918, 170351, 140019,
    262271, 276923, 126344, 323873, 31178, 7114, 128639, 170958, 217623, 7234, 226922, 222310,
    294402, 18016, 74212]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [20090, 51551, 28292, 58958, 58939, 74620, 82236, 236043, 8394, 145681, 144324, 102344, 589,
    1484, 145658, 33352, 203557, 48697, 740, 1645, 1678, 137998, 189852, 152068, 78025, 166740,
    123206, 95485, 59066, 91163, 104136, 192725, 165497, 103086, 1567, 52327, 52946, 137805,
    204179, 166710, 185840, 40262, 23506, 36005, 143075, 147198, 80013, 213603, 158477, 112661,
    73514, 274846, 262271, 126344, 287951, 195820, 297322, 114730, 99049, 228752, 253230]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 28292, 58939, 47085, 115914, 213931, 109777, 212069, 1678, 59108, 82873, 95813, 47140,
    222358, 70395, 28453, 464, 589, 119781, 2271, 2438, 32870, 740, 85149, 75246, 78025, 122116,
    22695, 241822, 46206, 47435, 38811, 36681, 92834, 146771, 199452, 207386, 72593, 168976,
    204736, 204179, 172406, 158262, 76285, 46326, 13434, 141686, 112661, 158487, 209786, 128639,
    170958, 217623, 118846, 16870, 89723, 177919, 28234, 294740]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [43, 58939, 217010, 38690, 58974, 20174, 49, 25434, 47085, 25260, 123727, 33420, 51631, 59025,
    27288, 109777, 197999, 45749, 59012, 464, 116, 74600, 70102, 59102, 141188, 27445, 145161,
    32870, 80367, 115935, 740, 94164, 94435, 36632, 47140, 166067, 8685, 80384, 231896, 59108,
    51447, 8739, 151188, 95850, 212069, 204548, 181880, 76873, 145174, 20606, 50895, 71216, 33968,
    1678, 230822, 21077, 91174, 82815, 8714, 121667, 181817, 234908, 39600, 116131, 241822,
    224116, 85357, 110145, 294281, 82673, 85149, 271488, 198711, 93344, 168366, 95720, 47232,
    185062, 48425, 21671, 155080, 212081, 84875, 52764, 168386, 110400, 28918, 21371, 75046,
    59752, 52768, 38811, 213550, 213078, 207177, 204971, 3324, 203538, 199045, 146098, 205052,
    174927, 186001, 168980, 204736, 84989, 34127, 232232, 141686, 59392, 39667, 1508, 1401,
    206346, 47727, 46206, 70603, 108813, 60793, 1725, 261141, 269292, 146771, 94626, 2307, 40099,
    223070, 2438, 232032, 10690, 35317, 55800, 54697, 163612, 12023, 219663, 237106, 124306,
    29352, 180291, 181012, 131662, 93472, 185896, 208642, 122116, 124360, 55095, 4035, 61657,
    72882, 236185, 199338, 175712, 120827, 14018, 2981, 158487, 172653, 70899, 31913, 1520,
    118173, 156506, 181990, 288997, 77864, 3200, 151251, 60544, 92834, 75246, 72593, 244442,
    122094, 280330, 71893, 96225, 318441, 158219, 29311, 208442, 172406, 218120, 23406, 169575,
    180994, 172511, 229377, 72731, 158262, 63197, 169403, 103252, 263790, 169101, 87239, 92604,
    96467, 101803, 143150, 248825, 211277, 87311, 55358, 13434, 62486, 21985, 206589, 4349,
    124505, 249928, 61748, 12814, 274256, 11589, 211983, 37757, 4553, 91739, 101049, 83920, 41162,
    218296, 93892, 320902, 252796, 125155, 290801, 314540, 301051, 75654, 73296, 209044, 78417,
    325982, 309421, 148098, 272539, 222255, 66208, 262032, 75673, 176699, 42728, 94313, 278358,
    140053, 160465, 193400, 67257, 126421, 160896, 126598, 16541, 122876, 16870, 309439, 307623,
    7497, 114443, 89723, 7666, 287955, 198326, 287986, 206289, 221071, 294232, 260967, 294740,
    308416, 104357, 243514, 106718, 74171, 18259, 44936, 264992, 25195, 256595, 319758]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [36308, 81882, 203122, 28292, 38719, 35516, 184421, 185594, 70159, 28436, 28453, 236043, 343,
    52286, 85118, 95813, 39258, 70395, 21651, 75978, 70454, 102897, 33234, 47435, 107495, 52531,
    53356, 128414, 123431, 296907, 138664, 32083, 206666, 252518, 41825, 139869, 312548, 81482,
    160554, 43841, 160940]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [69941, 35869, 27271, 59225, 50740, 70330, 203203, 8427, 28436, 70277, 81919, 25513, 1199,
    85323, 91340, 35538, 343, 70454, 193968, 203356, 102829, 70064, 198594, 121685, 29428, 1356,
    59647, 28778, 61057, 25539, 25404, 31902, 27676, 235698, 168901, 146051, 166219, 247993,
    10712, 123431, 111373, 254092, 105014, 13803, 179105, 72117, 52363, 33234, 52834, 20832,
    141225, 231971, 53356, 26508, 53477, 271892, 54459, 204179, 23182, 54608, 26715, 11418,
    169365, 208510, 138664, 63263, 29883, 83737, 107680, 120757, 41825, 23710, 317030, 78407,
    209786, 7114, 128639, 160940, 16611, 134206, 114546, 189558, 58008, 325528, 213971, 305916,
    162917]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [36308, 25471, 203122, 27271, 154027, 70159, 28436, 154042, 38719, 115787, 35516, 28453, 81919,
    118184, 70641, 343, 95813, 91340, 52286, 236573, 61057, 70454, 39258, 70395, 1199, 28947,
    146051, 48803, 25539, 85179, 121685, 27676, 102731, 21122, 33234, 31793, 47435, 141225, 52531,
    231971, 53352, 26508, 169237, 53477, 204179, 123431, 254092, 296907, 72117, 32083, 29883,
    152236, 22695, 121540, 232476, 40304, 206666, 101036, 41825, 23710, 139869, 66332, 81482,
    160459, 259900, 209786, 7114, 128639, 160940, 218152]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [81882, 228149, 69941, 35516, 204294, 28453, 27271, 343, 85118, 203203, 115862, 70454, 198468,
    25513, 20893, 20608, 163157, 35869, 177, 81919, 85323, 193968, 29428, 28778, 70064, 95813,
    20767, 21651, 173761, 47435, 59647, 118247, 156890, 146051, 79609, 79209, 33234, 102829, 1199,
    107495, 84853, 33777, 53356, 26508, 204179, 23182, 55780, 107824, 179105, 83737, 107680,
    79455, 225556, 147912, 23819, 250147, 242774, 81482, 6331, 259900, 160940, 74194, 325528,
    213971]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [41, 25272, 75778, 32234, 25457, 8191, 145123, 82188, 70131, 211142, 272318, 25404, 27290,
    213931, 192637, 20400, 142205, 8392, 20525, 59066, 51715, 224034, 198525, 50740, 25449, 85127,
    20641, 95806, 25594, 198541, 70277, 153978, 393, 26036, 480, 31755, 32724, 79300, 75850,
    51884, 109922, 204556, 163143, 59384, 85323, 211154, 8620, 206987, 20699, 108764, 33309,
    222345, 224110, 47198, 249739, 47277, 25929, 74788, 230866, 245076, 197444, 38757, 150932,
    48360, 240077, 283519, 154820, 59839, 102607, 70899, 54246, 198681, 33968, 52350, 75075,
    131011, 204561, 21029, 178974, 243903, 257320, 144324, 32455, 166527, 33688, 9208, 9947,
    50027, 155082, 228244, 92528, 145640, 48059, 26364, 21430, 84896, 80221, 217146, 185062,
    145176, 33289, 245996, 121685, 208097, 180759, 51468, 52286, 47328, 93043, 166088, 8981,
    21165, 70494, 27553, 71093, 145422, 203368, 21281, 28955, 9835, 131095, 217667, 198711,
    100423, 52511, 156817, 39592, 21585, 172184, 206023, 77929, 252766, 36757, 147475, 116833,
    236573, 10387, 138327, 163808, 37249, 271516, 271267, 48836, 288703, 22493, 155095, 156506,
    269259, 77183, 22217, 171879, 285292, 261149, 52947, 77058, 86181, 236121, 158203, 310462,
    237514, 152002, 206722, 11769, 71305, 175432, 135334, 10497, 119124, 169548, 22387, 104583,
    219455, 35323, 47679, 11295, 175303, 240253, 205957, 181897, 38840, 158219, 179244, 169367,
    211391, 138940, 124360, 123206, 276538, 63833, 221765, 40682, 55306, 4020, 263695, 62494,
    12406, 72892, 21987, 232468, 197113, 236184, 193495, 4294, 295223, 102116, 61739, 26912,
    26928, 111819, 54126, 55591, 194394, 62959, 147400, 37760, 2999, 83908, 165815, 236108, 83429,
    91392, 131804, 206001, 142527, 77427, 151862, 77868, 274193, 151153, 171966, 198959, 228895,
    204462, 38944, 199167, 3363, 206042, 146108, 246228, 204736, 10539, 231477, 163516, 175291,
    284268, 146952, 53104, 10788, 123979, 289885, 172435, 63119, 172060, 307465, 13167, 72035,
    163618, 124326, 97171, 62192, 97186, 111518, 13871, 263791, 122116, 4924, 26797, 12249, 40269,
    117186, 97266, 53997, 83698, 12260, 182293, 13338, 109466, 37586, 13921, 50241, 240282, 72188,
    21968, 294584, 96592, 4221, 50105, 274233, 208306, 4318, 304319, 4462, 141439, 55543, 13690,
    54191, 79745, 139072, 55664, 122663, 116756, 84921, 204440, 224501, 151385, 60736, 35680,
    146725, 218735, 86144, 183687, 242110, 10107, 10881, 39992, 3309, 196383, 79893, 146190,
    71956, 53093, 30250, 11868, 216403, 222421, 179250, 29325, 26768, 91588, 217711, 108636,
    107784, 219663, 55913, 296907, 120556, 224632, 163652, 186035, 55006, 29821, 165869, 41374,
    224644, 156799, 155018, 23463, 80912, 232572, 83194, 40781, 48992, 122156, 225040, 81094,
    108996, 281632, 23600, 40920, 265569, 158452, 158477, 104947, 96872, 4663, 5126, 172653,
    224705, 55684, 84935, 268536, 11698, 123451, 189716, 236576, 80621, 163548, 278030, 26741,
    268553, 116964, 118745, 163447, 194456, 97073, 71137, 119872, 158055, 123191, 179105, 186062,
    22578, 2713, 179316, 112376, 218139, 34344, 236613, 14052, 174961, 159096, 236826, 186279,
    314679, 318842, 159202, 225366, 216940, 166851, 291697, 222465, 14510, 165928, 176145, 317056,
    159453, 42142, 217335, 317084, 193565, 132600, 257442, 152876, 65060, 144357, 241041, 208994,
    282616, 65151, 308591, 222493, 289944, 176336, 139592, 290390, 109218, 143286, 306836, 286630,
    283642, 258006, 256983, 94810, 125433, 144777, 139728, 73460, 235903, 209243, 250266]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [179558, 209278, 276273, 143703, 268676, 284606, 148486, 296153, 194737, 250301, 81451, 300714,
    271341, 160257, 318467, 142631, 88292, 220218, 262060, 180699, 312898, 230549, 125713, 125729,
    238205, 324758, 112961, 281912, 252476, 306930, 179617, 235373, 274698, 298941, 238276, 43029,
    238291, 92929, 246762, 140081, 250503, 321924, 320503, 133409, 233452, 230569, 186928, 308795,
    56668, 316199, 140182, 319524, 215188, 176995, 244145, 239990, 43427, 324634, 318956, 195011,
    24358, 272737, 194003, 318091, 177088, 294192, 195063, 179670, 15929, 254830, 193776, 291633,
    279729, 177222, 286760, 43528, 214111, 233577, 240360, 153150, 238470, 320567, 266113, 226418,
    317956, 38101, 136462, 226513, 217354, 284432, 293459, 195368, 306353, 135923, 197347, 307091,
    244661, 247123, 236857, 294685, 325388, 174494, 126706, 307132, 315001, 134154, 119942,
    229937, 270140, 315010, 57177, 7333, 57313, 279820, 130202, 226854, 263327, 134239, 114292,
    243104, 314105, 283933, 270194, 275379, 89731, 270285, 211613, 264578, 39057, 307278, 325266,
    17068, 7666, 281196, 308954, 315076, 198334, 284022, 291605, 320636, 323216, 264666, 201815,
    17168, 210205, 227000, 264749, 47888, 180732, 294232, 134744, 161900, 50627, 157365, 318997,
    295081, 114931, 114947, 202195, 17808, 156066, 294740, 216764, 142791, 301753, 324002, 58106,
    262682, 288271, 294792, 196762, 104359, 167088, 18139, 253732, 115131, 239761, 134858, 309718,
    300131, 318357, 306552, 296426, 271177, 90584, 312788, 18372, 315177, 189116, 215941, 173342,
    217887, 18563, 127526, 297589, 285248, 18628, 296632, 296647, 157403, 69036, 217648, 213436,
    302511, 24871, 80177, 115282, 227582, 197184, 329574, 268119, 24959, 123536, 69329, 313219,
    99680, 196164, 288150, 239218, 227759, 162720, 27215, 81823, 276624, 319025, 313255, 162752,
    135141, 244382, 31605, 268175, 320055, 33160, 251809, 102023, 306248, 198391, 163035, 234791,
    297548, 228081, 183508, 45582, 247929, 211111, 171788, 100179]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [47085, 38690, 39159, 58939, 25260, 20137, 69941, 20193, 20174, 58997, 355, 343, 231879, 59033,
    8150, 51644, 27271, 204098, 136949, 25539, 115886, 51447, 8316, 33217, 20553, 736, 91172,
    145161, 70064, 204534, 20669, 8918, 59392, 33273, 47140, 224071, 144165, 280365, 8451, 36521,
    74708, 275738, 145254, 79255, 36413, 100592, 80384, 213078, 206, 32333, 52014, 47203, 145549,
    52530, 283444, 85149, 70917, 20832, 28877, 60044, 129317, 129687, 29451, 38748, 59052, 181880,
    95722, 219236, 102356, 47283, 775, 95203, 31826, 76803, 52181, 70509, 29416, 79209, 28579,
    145658, 28740, 168732, 221522, 128326, 203538, 110894, 207398, 78274, 37788, 12973, 52363,
    82925, 203356, 1645, 141225, 52823, 39761, 229484, 158183, 53356, 171969, 232111, 131315,
    137804, 107593, 224349, 172511, 242045, 22695, 158412, 13489, 232260, 111211, 2937, 235099,
    112028, 228364, 29428, 85532, 21694, 76848, 26107, 137046, 198859, 31972, 131351, 10801,
    10819, 3128, 269240, 206593, 308517, 85683, 33777, 204976, 40025, 207186, 204476, 110573,
    10363, 53363, 207386, 21903, 110429, 2233, 199045, 46300, 237597, 223070, 51214, 204179,
    26215, 61579, 289018, 208168, 116180, 112133, 36953, 135452, 229377, 213371, 175654, 3792,
    3836, 80720, 158591, 55123, 107670, 214467, 131912, 211277, 40739, 199119, 268766, 131936,
    40840, 47807, 34324, 229609, 158425, 206807, 13647, 23710, 27005, 165704, 1892, 263726,
    168901, 77896, 92834, 52985, 29529, 239417, 53477, 2429, 157845, 230347, 247993, 10248,
    116298, 54608, 60661, 104689, 111373, 71999, 230895, 229350, 12013, 105028, 237094, 13776,
    117120, 229397, 55964, 96506, 302785, 63841, 107861, 111612, 259084, 83754, 13947, 77695,
    40333, 223413, 120779, 175366, 252518, 83887, 223932, 105849, 323291, 287612, 256460, 147903,
    98374, 303860, 108184, 328899, 14904, 320290, 139650, 319205, 15092, 240668, 305356, 153065,
    317890, 235325, 172942, 233320, 139809, 283683, 233356, 242730, 135994, 75677, 42714, 261173,
    42816, 170431, 142474, 197954, 298136, 325368, 264268, 140252, 238405, 295942, 213401, 24422,
    279194, 240966, 318541, 295390, 209808, 67316, 160940, 56906, 236411, 243008, 304046, 308910,
    327904, 89562, 283082, 244207, 7497, 226961, 313741, 17235, 273105, 256809, 266009, 286955,
    281507, 136732, 210337, 326637, 255780, 109525, 291351, 18259, 211790, 230129, 149989, 247692,
    90779, 90829, 300213, 287487, 265045, 196134, 196153, 285191, 239290]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [8119, 20099, 74552, 115849, 69953, 31882, 8496, 35538, 107463, 8370, 109777, 115862, 45749,
    25764, 266588, 70159, 197999, 94435, 31698, 413, 76100, 1348, 222358, 154364, 80401, 244784,
    140, 249178, 53130, 22191, 70655, 231896, 181792, 46176, 71216, 988, 207300, 1199, 20848,
    28918, 180795, 11084, 142902, 111658, 123658, 249816, 4240, 13479, 155285, 45814, 163322,
    9667, 50899, 27676, 52692, 52834, 168038, 102588, 21313, 48425, 9502, 3200, 77089, 119174,
    169403, 63435, 167346, 152440, 120827, 259641, 70887, 52652, 102836, 151074, 174732, 241240,
    156670, 168754, 110400, 21097, 124146, 72526, 252209, 2111, 163336, 223916, 77231, 173840,
    71893, 30207, 123431, 22512, 129935, 54697, 254092, 223693, 222642, 199844, 128355, 29883,
    246116, 123678, 117297, 77653, 208254, 98043, 73219, 318115, 318141, 78407, 250114, 5651,
    238185, 310972, 133353, 311522, 319238, 268566, 155847, 273080, 46789, 301454, 127219, 253088,
    74194, 104004, 247662, 221407, 135056, 295896, 163080]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8119, 49818, 20099, 25425, 203187, 51584, 198479, 129787, 8496, 203144, 107463, 29082, 92365,
    70159, 102345, 8682, 35538, 115862, 413, 211175, 25764, 292, 35649, 32762, 8810, 142, 231897,
    115924, 181792, 31741, 31698, 52022, 70330, 118538, 568, 1151, 143728, 194206, 249179, 1060,
    53130, 20848, 145439, 224195, 142902, 111658, 123658, 152440, 234891, 45814, 47421, 116793,
    28620, 168036, 102588, 116092, 180795, 150986, 143600, 3200, 110483, 40054, 223916, 86199,
    2272, 154107, 63434, 77795, 70090, 1111, 48553, 96240, 145385, 1131, 30013, 25684, 8956,
    85357, 151229, 218178, 31942, 52170, 21313, 214262, 72526, 205782, 54271, 53176, 204992,
    158147, 11044, 129884, 163336, 11724, 77231, 156744, 189897, 29631, 157866, 169055, 10263,
    94583, 122587, 54701, 172065, 157984, 54913, 29363, 40653, 206372, 105264, 40298, 123678,
    117311, 62567, 103009, 120827, 206693, 225295, 169717, 238185, 91960, 245716, 248455, 6738,
    295638, 148543, 311522, 113809, 68648, 287030, 319299, 18953, 310385, 49370, 48278]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [69872, 8119, 25425, 69953, 35129, 154042, 31882, 75893, 118522, 29082, 94435, 198479, 35649,
    59489, 231896, 32762, 8682, 129787, 211175, 197999, 70159, 25790, 118538, 181792, 52022, 1151,
    194206, 92365, 266588, 80401, 48043, 249178, 116367, 203394, 203218, 25422, 48553, 244784,
    76100, 46176, 102588, 150986, 70655, 11084, 123652, 78223, 83366, 36381, 1020, 154364, 116793,
    22191, 20862, 168038, 143037, 9502, 40054, 54322, 83529, 22339, 156746, 23206, 10263, 63435,
    103474, 135495, 1107, 45814, 70887, 50899, 27676, 35623, 53130, 9558, 143600, 145759, 205782,
    54271, 11044, 254038, 163336, 77089, 11724, 173929, 77231, 2272, 173840, 63076, 30207, 306267,
    29051, 154107, 224241, 55780, 22512, 129935, 199844, 204903, 4240, 13479, 168410, 208334,
    136342, 185411, 208254, 54171, 78407, 164434, 91960, 310972, 148543, 311522, 6982, 288459,
    275170, 290594, 79779, 273842, 253088, 216773, 319299, 79556, 275659, 310385, 49370, 295896,
    240546]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [35093, 20099, 33420, 203176, 129787, 25422, 217037, 115862, 109777, 35538, 413, 234891, 197999,
    75893, 107463, 8496, 29082, 45749, 1151, 142, 79924, 948, 31741, 118538, 35649, 31698, 198505,
    94435, 1348, 224195, 76915, 9900, 70655, 80401, 48043, 20848, 102588, 116092, 180795, 21313,
    142902, 111658, 231896, 1111, 96240, 249179, 21671, 163322, 1131, 71216, 218178, 28620,
    168036, 48425, 9502, 3200, 101761, 105264, 155285, 152440, 12888, 70090, 145385, 21118, 47421,
    46190, 52834, 988, 207300, 102836, 143600, 1944, 83089, 72526, 205782, 122094, 71893, 29051,
    232115, 55780, 116273, 54598, 22514, 129935, 54697, 224572, 157984, 120729, 172522, 199844,
    169403, 259587, 166238, 167321, 26833, 123678, 117297, 120827, 98043, 299303, 109664, 220021,
    176384, 238185, 201752, 319326, 134767, 127323, 68648, 275560, 288099, 18953, 183331, 221407,
    99745, 295896, 48278]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8131, 49903, 39159, 8119, 49816, 25359, 20193, 20174, 118150, 234891, 342, 51614, 198479,
    231879, 203144, 206552, 51584, 25790, 292, 228167, 161, 355, 136957, 129787, 76931, 27267,
    203187, 39170, 150786, 77119, 107459, 48375, 79224, 51447, 224071, 25539, 92365, 20538, 31741,
    8316, 20553, 28508, 217464, 35215, 32762, 198428, 190698, 183659, 36341, 35649, 32435, 31689,
    228199, 95885, 8682, 211175, 76820, 36413, 141167, 249179, 141253, 29082, 203218, 102345,
    150831, 198808, 102578, 95203, 104, 8451, 143037, 91172, 115959, 26346, 28579, 28877, 70847,
    129317, 25886, 224195, 231897, 118538, 80384, 92469, 145385, 38883, 116367, 287527, 26107,
    116159, 145439, 180795, 9900, 204098, 85149, 568, 151125, 79213, 1151, 30013, 53124, 80536,
    50816, 31942, 189014, 961, 38744, 118317, 70501, 228871, 45814, 48553, 47421, 25684, 109996,
    1060, 39657, 150986, 182332, 36497, 48731, 96240, 154795, 1319, 116793, 218178, 122334, 59854,
    39761, 143600, 53176, 204992, 86218, 10217, 104966, 224564, 144676, 204317, 302784, 35353,
    111659, 111769, 235685, 93386, 1111, 82925, 50899, 116232, 70656, 39890, 59682, 28882, 131351,
    108898, 10819, 60818, 141495, 173815, 91232, 33777, 205782, 118580, 158147, 11044, 129884,
    85767, 11724, 102784, 154107, 107593, 184338, 169053, 23303, 172065, 30502, 117279, 135461,
    147125, 4240, 63434, 152411, 13489, 103009, 163719, 62889, 252520, 190635, 37780, 21230,
    151055, 29416, 1131, 203356, 59647, 103077, 8956, 85372, 123104, 141225, 9166, 21559, 29118,
    52660, 151792, 173791, 96216, 302945, 204157, 131287, 10930, 77442, 136235, 221709, 252209,
    189281, 85720, 223916, 268738, 224444, 168101, 156744, 237597, 27814, 241368, 157845, 110861,
    54545, 26674, 288798, 10263, 23256, 173981, 96328, 30262, 95341, 217298, 94583, 122587, 54701,
    13776, 266666, 245451, 157985, 131653, 251922, 2679, 124920, 199253, 49630, 55249, 203600,
    23506, 290747, 259084, 179292, 26848, 103434, 204332, 199119, 62470, 40298, 131705, 204903,
    62563, 116659, 63906, 5024, 204932, 22747, 29946, 12776, 5090, 235099, 55607, 224680, 271924,
    77795, 27005, 12945, 203476, 245820, 293047, 78297, 105849, 64682, 42068, 324269, 280581,
    292897, 321300, 321517, 98374, 299338, 236675, 280722, 214934, 91960, 284761, 148474, 310244,
    88234, 259741, 56520, 137895, 193032, 276907, 192165, 206257, 6738, 295638, 212679, 148543,
    310061, 279231, 16019, 113809, 182740, 95037, 89562, 322132, 24684, 277964, 281507, 204043,
    303381, 288489, 118863, 31433, 171428, 188854, 121296, 329431, 18809, 18953, 265045, 202803,
    239198, 216135, 49370, 222145, 127792, 216190, 268136, 48278, 239290, 211057, 240556]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [38690, 47085, 25260, 25425, 207893, 58958, 8150, 27426, 51572, 100242, 116013, 70449, 31698,
    33217, 47140, 82836, 69941, 413, 165782, 70090, 229179, 280365, 168732, 129687, 169060, 33273,
    79255, 47283, 9108, 80518, 219236, 29451, 70641, 33771, 110483, 246370, 111373, 23419, 131936,
    152440, 145161, 52014, 101682, 198780, 28740, 52181, 198859, 214262, 11648, 128326, 197554,
    163336, 52985, 207386, 223070, 29631, 157866, 84979, 112129, 13187, 112208, 229377, 172535,
    13616, 206693, 37830, 223932, 132430, 296519, 109199, 14904, 294357, 5973, 112770, 24178,
    279573, 172942, 189405, 187060, 89055, 308856, 300956, 149989, 196103, 328954]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [38690, 47085, 25425, 58958, 8097, 192621, 35908, 27426, 76666, 59102, 25794, 70015, 45739,
    248216, 69941, 116013, 184478, 136584, 33217, 70406, 70449, 82836, 118249, 165782, 79951, 454,
    229179, 70757, 27676, 294286, 49442, 70090, 32739, 247941, 244795, 222672, 180374, 35185,
    110483, 120527, 129969, 23419, 131936, 152440, 21641, 198638, 198780, 277491, 219236, 52181,
    70641, 33771, 93453, 122486, 116423, 123915, 121479, 29631, 154388, 94670, 55874, 112208,
    75490, 172545, 194322, 26886, 236166, 37658, 13616, 4500, 37830, 73204, 238033, 132430,
    235150, 296519, 109197, 280697, 142425, 294357, 170154, 279573, 172942, 148552, 308856,
    123311, 295421, 134693, 123385, 101400, 196103, 328954, 221407, 107108]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [69918, 28273, 25425, 58958, 184035, 192620, 51572, 32699, 27426, 116013, 35908, 25794, 85545,
    248216, 102822, 136584, 36381, 33273, 27676, 244795, 165782, 29451, 169060, 70449, 247941,
    184478, 47283, 198780, 154364, 9108, 52304, 79951, 70641, 207386, 122486, 129969, 52363,
    102356, 52764, 52181, 35185, 33771, 11648, 116380, 128326, 51195, 118339, 245104, 223070,
    123915, 75394, 172315, 172545, 179301, 131936, 26886, 236166, 165758, 37658, 13616, 21641,
    199387, 180312, 37830, 73204, 223932, 14451, 296519, 109199, 166962, 14904, 142425, 170154,
    317890, 56185, 112770, 24178, 279573, 189405, 285488, 308856, 326738, 275275, 295421, 134693,
    79783, 286955, 313414, 18148, 306530, 196103, 328954, 216117, 107108, 290507]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [35093, 47085, 58958, 207893, 192621, 76666, 27426, 8150, 69983, 51754, 33420, 25794, 70015,
    100242, 45739, 8496, 31698, 79924, 280365, 165782, 20179, 33217, 70090, 198563, 229179,
    244406, 244795, 118249, 294286, 69941, 35548, 79255, 198638, 9108, 21313, 219311, 145161, 413,
    52014, 144449, 277491, 219236, 52181, 198859, 11648, 155152, 224302, 239417, 146142, 123915,
    29631, 172315, 224349, 84979, 55874, 23419, 95362, 117120, 175654, 172547, 13353, 131936,
    123678, 26886, 152440, 37658, 54097, 206693, 73204, 223932, 238033, 78400, 242495, 15098,
    5973, 308856, 243008, 101400, 221407, 295887]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [39159, 25260, 8119, 28273, 49818, 25425, 58997, 20174, 51572, 20247, 234891, 198479, 231879,
    27271, 204096, 27426, 48291, 8316, 31689, 115886, 39178, 8288, 150786, 116013, 92365, 115924,
    224071, 36381, 231897, 104, 20553, 74708, 736, 28508, 129787, 161, 32762, 29082, 91172, 8451,
    32699, 217464, 36391, 237467, 31741, 211175, 8918, 8682, 116367, 8810, 36413, 33273, 118538,
    203218, 52022, 70230, 47283, 28877, 194206, 36521, 70342, 59052, 79675, 115959, 45814, 198780,
    21694, 52764, 151229, 28579, 122334, 77141, 203394, 143037, 32333, 190990, 47203, 1151, 9108,
    129317, 59486, 1060, 52625, 59647, 38867, 123104, 154805, 26107, 32415, 231971, 168732,
    129687, 975, 36533, 118317, 70509, 568, 48553, 35623, 26346, 1319, 28620, 52896, 9558, 116159,
    82991, 52304, 189014, 39761, 245104, 128414, 83529, 173678, 25684, 53124, 82241, 21559, 52823,
    168038, 80518, 29451, 150990, 70641, 3201, 128326, 50205, 193462, 3343, 111659, 80384, 93386,
    52363, 1131, 70917, 59682, 1304, 116793, 120034, 283444, 52170, 52181, 35185, 108898, 85681,
    91232, 11648, 207386, 11724, 232111, 2233, 306267, 169055, 221740, 246370, 95542, 169060,
    122626, 30503, 54144, 11603, 122052, 102356, 49980, 52779, 131351, 10819, 33771, 1919, 214270,
    76169, 85710, 33777, 204992, 25889, 75289, 154884, 11044, 163336, 85720, 40054, 223510,
    156744, 223070, 229533, 217514, 204179, 102784, 154107, 107593, 224241, 184338, 289018, 10263,
    23303, 23481, 40653, 111612, 26848, 36014, 40298, 22695, 131936, 123658, 204903, 158412, 4240,
    63434, 152411, 13489, 165758, 111769, 163717, 13616, 55534, 37830, 112039, 218267, 228364,
    1111, 47403, 219321, 206612, 204147, 100497, 54271, 189281, 52985, 191435, 77089, 53404,
    173929, 77231, 247993, 10643, 54545, 26674, 157866, 39006, 243954, 100329, 23256, 60661,
    116202, 216416, 123128, 71999, 230895, 23338, 229350, 29684, 172065, 290724, 167219, 13776,
    163864, 135452, 97160, 72746, 131653, 2679, 158591, 11471, 158369, 229417, 23506, 259084,
    179292, 78139, 179301, 62470, 13947, 135463, 111119, 229609, 236166, 77703, 193350, 103009,
    136342, 13519, 232183, 142577, 252520, 27645, 83887, 199387, 132033, 23710, 199439, 135495,
    223932, 105849, 42068, 280581, 302301, 186378, 261891, 191662, 321300, 321517, 225517, 296519,
    109199, 98323, 147903, 98374, 166966, 14904, 319205, 170042, 156589, 91960, 310974, 144240,
    139773, 170154, 300664, 317890, 56185, 24178, 223234, 75677, 135537, 42714, 141961, 66494,
    248455, 298136, 264268, 285488, 6553, 206257, 265734, 318522, 6738, 148552, 195112, 264373,
    300865, 113392, 321421, 294370, 283827, 326738, 295421, 243178, 300956, 290594, 79779, 286955,
    195888, 268964, 68531, 288489, 216773, 101878, 313414, 251427, 229047, 319299, 149991, 196103,
    265045, 276468, 27191, 239198, 213883, 265100, 252636, 19266, 310385, 302537, 49370, 222145,
    19296, 311591, 100093, 100102]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [69872, 58939, 8097, 203187, 51644, 31882, 59033, 25790, 20193, 91163, 343, 355, 154042, 424,
    94435, 20862, 115833, 280365, 454, 59489, 51447, 35637, 80401, 244784, 27589, 266589, 70159,
    145695, 28918, 131235, 37788, 104157, 28882, 31972, 218680, 11084, 10159, 23206, 12973, 70064,
    1020, 184478, 988, 22191, 28740, 143600, 208117, 169504, 223603, 151241, 244590, 21850, 10363,
    85751, 54322, 146808, 110429, 26215, 182034, 129935, 111373, 36953, 229377, 75516, 40840,
    146387, 13479, 72933, 64605, 172942, 170431, 133353, 258952, 195089, 310061, 275170, 56906,
    74057, 217436, 281268, 153963]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [69918, 8131, 25359, 49903, 184035, 91163, 8097, 35908, 58958, 203187, 168002, 51614, 25790,
    228167, 20193, 35215, 32435, 154042, 190698, 80376, 25539, 228199, 79315, 70449, 355, 59259,
    102330, 96240, 38883, 70847, 165782, 79951, 59854, 342, 102345, 95885, 27676, 102822, 287527,
    102578, 31942, 116232, 30013, 28882, 224195, 9900, 39657, 228871, 249269, 151241, 51195,
    158147, 122486, 310019, 23206, 199253, 111639, 117279, 292, 48731, 249179, 82925, 184478,
    70785, 203348, 27589, 116131, 70823, 52660, 145695, 28740, 180795, 109561, 151892, 131287,
    61906, 11038, 1791, 129884, 168946, 260777, 26215, 166559, 96328, 182034, 157985, 172545,
    55249, 290747, 47510, 35353, 204332, 199119, 5038, 37658, 21641, 62889, 27005, 12945, 203476,
    142429, 214934, 284761, 275306, 183051, 134693, 277964, 277467, 204043, 171428, 216117,
    107108, 115723, 290507, 240556]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [69872, 58939, 79167, 8097, 184035, 58958, 31882, 91163, 342, 20628, 115833, 228167, 109765,
    154042, 25539, 228199, 94435, 59535, 277654, 454, 118547, 59259, 104157, 102330, 95485,
    135850, 28568, 244784, 266589, 20668, 142804, 96240, 287527, 28918, 70064, 33519, 48731,
    39559, 988, 1333, 27589, 28882, 39645, 224195, 151241, 61906, 54322, 122486, 146855, 55095,
    37658, 54171, 70159, 521, 224151, 1020, 249179, 184478, 145607, 91340, 22191, 25886, 180795,
    32926, 218680, 208117, 169504, 60957, 244590, 11084, 82435, 199197, 223377, 122377, 26215,
    10159, 184076, 129974, 228974, 75516, 41728, 146387, 299862, 5038, 280499, 142429, 106556,
    170310, 242736, 37953, 133353, 258952, 256766, 275170, 217436, 277960, 277467, 302937, 269009,
    153963]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [58939, 38690, 8131, 69941, 49903, 47085, 58958, 51644, 203187, 25790, 115833, 20193, 206, 343,
    115862, 35649, 25539, 100242, 33217, 280365, 70064, 228199, 77119, 355, 47140, 107459, 102330,
    70847, 224195, 59854, 51447, 70159, 96240, 30013, 198808, 287527, 50816, 180795, 38744,
    242045, 102345, 85149, 47421, 52660, 76848, 102578, 31942, 219236, 76803, 143600, 100466,
    189897, 152440, 62889, 37788, 292, 95885, 249179, 145385, 145607, 145549, 203348, 28740,
    198859, 72546, 131287, 110483, 53176, 158147, 129884, 223916, 131235, 110429, 239417, 46300,
    237597, 224349, 288798, 35974, 111373, 12013, 157985, 229377, 199119, 5024, 27005, 12973,
    203476, 14344, 137455, 292897, 214942, 112770, 172942, 222256, 295638, 310061, 89055, 304046,
    277960, 281507, 204043, 287030, 18953, 216135, 48278, 239290, 240556]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [35093, 20099, 47085, 49818, 69941, 20174, 20193, 20179, 192621, 51584, 198479, 33420, 207893,
    234891, 141167, 115862, 35538, 8150, 142, 109777, 231879, 203187, 59025, 292, 203176, 145161,
    8496, 31741, 161, 104, 129787, 35649, 413, 91174, 190698, 33217, 77119, 355, 20553, 25790,
    47140, 107463, 45749, 102345, 280365, 80384, 79255, 206552, 31698, 36413, 25539, 277974,
    70330, 92469, 104452, 9665, 29082, 85149, 28740, 129317, 79924, 102588, 76693, 70090, 21671,
    198808, 850, 213078, 224195, 180795, 9900, 52014, 116770, 1151, 123797, 38744, 21313, 59854,
    74708, 1111, 168036, 70603, 283444, 219236, 219311, 204098, 249179, 82925, 145385, 145549,
    203356, 207300, 9108, 102678, 143600, 10819, 142902, 137804, 131912, 13489, 206693, 29416,
    52363, 96240, 29428, 79213, 25684, 52729, 52491, 102836, 85357, 118249, 52823, 28620, 76848,
    207373, 263726, 283531, 3230, 11648, 33777, 205782, 223070, 157845, 152152, 224349, 10263,
    23303, 12013, 175654, 172535, 34252, 87239, 166238, 103434, 105264, 103009, 152440, 12888,
    151127, 21118, 1131, 47421, 30013, 165704, 1060, 59647, 103077, 141225, 218178, 198859,
    198073, 280412, 100466, 156744, 189307, 237597, 2410, 122367, 11207, 116271, 110861, 10643,
    29631, 232113, 47380, 116273, 116298, 111373, 84979, 112129, 122587, 229350, 54701, 55874,
    23419, 224572, 172065, 13187, 157984, 120729, 222438, 231306, 199845, 87225, 105072, 54913,
    29373, 232159, 3836, 55036, 111530, 128355, 144676, 96506, 2733, 40653, 211277, 55373, 199119,
    40298, 147125, 123678, 117311, 116659, 4988, 158425, 40325, 175366, 169497, 12776, 83887,
    22871, 78274, 235099, 27005, 4697, 12945, 98043, 78301, 5310, 137455, 292897, 320004, 256460,
    236675, 176384, 214942, 238185, 5973, 236411, 243008, 95037, 304046, 244207, 157212, 236762,
    256809, 134767, 281507, 128779, 326637, 68648, 109525, 234352, 251467, 296802, 259446, 101304,
    262827, 278974, 99346, 127489, 18603, 295544, 115237, 247692, 275564, 300213, 18953, 322267,
    304907, 265045, 202803, 183331, 221407, 245867, 46914, 118499, 48278, 239290, 276290]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39159, 69983, 82783, 8358, 70064, 33273, 25260, 217037, 736, 20848, 9333, 70509, 8451, 52834,
    198505, 198638, 20832, 60044, 80518, 31972, 27271, 217498, 47203, 93344, 151318, 33588,
    230818, 10801, 39969, 51214, 181740, 59052, 94435, 47283, 70917, 102829, 269240, 75186,
    221606, 85865, 122080, 212120, 53477, 204179, 230347, 289018, 147021, 36916, 29311, 26726,
    22514, 172483, 172511, 266666, 163864, 229377, 117120, 169403, 259587, 259084, 83754, 158412,
    223932, 280581, 321517, 147903, 220021, 15092, 327904, 189094, 273105, 266009, 319326, 255780,
    211790, 213321, 196153, 162939, 217940]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [70015, 76931, 183659, 82783, 69983, 25794, 150786, 45739, 118538, 228167, 32333, 244406,
    198563, 115959, 198428, 165782, 294286, 217498, 8682, 188278, 244795, 52834, 8451, 568,
    198638, 194204, 27267, 198505, 141253, 1272, 222672, 151318, 84880, 228870, 40141, 51214,
    217274, 169053, 117120, 259587, 59682, 85618, 81921, 222693, 961, 131055, 150986, 85865,
    122080, 77231, 212120, 146142, 4856, 288798, 26726, 95362, 266666, 63764, 93667, 124920,
    204317, 13353, 35353, 158412, 5024, 132078, 56035, 73204, 105849, 238033, 196438, 321517,
    147903, 78400, 15098, 276024, 319326, 118863, 255780, 174634, 213285, 259048, 99669, 216135,
    196207]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [39159, 8119, 76931, 69983, 70015, 70064, 150786, 33273, 224071, 53130, 25260, 736, 568, 198428,
    20848, 118538, 8682, 52834, 168732, 70509, 8451, 80518, 194204, 28508, 47203, 222672, 116793,
    961, 70641, 51214, 107593, 169053, 252520, 59052, 45814, 48553, 141253, 47283, 39890, 70917,
    59682, 52181, 39761, 150986, 173815, 77231, 288798, 289018, 266666, 229377, 117120, 204317,
    259084, 83754, 158412, 5024, 271924, 223932, 105849, 132430, 280581, 321517, 147903, 78400,
    98374, 15092, 189094, 322132, 24684, 266009, 255780, 211790, 216135, 49370]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [35869, 70015, 69983, 82783, 150786, 25260, 70064, 188278, 92378, 244406, 217037, 198428, 20848,
    294286, 32333, 198638, 52834, 9333, 222672, 102829, 20832, 38811, 80518, 181740, 27271,
    198505, 217498, 93344, 1272, 151318, 84880, 222693, 33588, 52448, 10801, 39969, 120478,
    217274, 169053, 12938, 94435, 1319, 21390, 85618, 81921, 961, 230818, 150986, 120406, 85865,
    169246, 122080, 212120, 53477, 259142, 63076, 204179, 36916, 26726, 117122, 63764, 103330,
    13353, 5024, 132078, 321517, 78400, 109202, 220021, 301671, 15092, 5814, 276024, 266467,
    258992, 319326, 188074, 213285, 218949, 178355, 196153, 217940]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [8119, 58939, 20137, 20174, 25471, 58997, 48291, 154042, 92365, 25764, 59025, 266588, 91123,
    204096, 8316, 20553, 59066, 224034, 115886, 59052, 76931, 145176, 70159, 31882, 94435, 231896,
    736, 104157, 272310, 165, 36546, 28471, 29095, 393, 190990, 36413, 36391, 189804, 181792,
    115979, 180594, 95850, 82815, 59412, 245961, 27510, 93302, 27355, 223811, 28568, 70230,
    290291, 80398, 150850, 150932, 52014, 100618, 116367, 154364, 1645, 21281, 224116, 76848,
    52896, 9951, 27676, 244784, 45814, 92401, 70917, 47203, 33289, 1107, 1020, 1520, 25956, 21157,
    26364, 59809, 116131, 52652, 145640, 70684, 1304, 8981, 53130, 116793, 1199, 29428, 50899,
    27567, 84774, 47397, 129317, 110269, 144324, 110103, 85491, 120320, 36533, 32926, 104168,
    39546, 92726, 166601, 218648, 82611, 70747, 28918, 39826, 93085, 50027, 988, 157606, 47730,
    137150, 39697, 197468, 59928, 168732, 131095, 36704, 276703, 891, 76803, 39761, 52286, 100403,
    33649, 52181, 21097, 181865, 33588, 9667, 54271, 207186, 3309, 221709, 110603, 218215, 191302,
    76235, 48635, 26215, 306267, 212588, 199227, 107593, 31972, 218247, 108898, 208123, 169504,
    83468, 206612, 3271, 145764, 95288, 230431, 128326, 60957, 75246, 244590, 2071, 256619,
    199454, 254046, 151995, 163336, 206385, 180653, 116850, 223978, 2218, 77231, 53477, 30096,
    173840, 110527, 217514, 251893, 194254, 189930, 204179, 247993, 23160, 54574, 123431, 217995,
    240243, 61138, 274126, 141300, 218680, 33771, 236108, 3152, 205946, 142519, 137212, 151153,
    173734, 268536, 189049, 118988, 11698, 172207, 253967, 196375, 203530, 52985, 95216, 77089,
    3356, 2272, 116431, 11161, 1831, 271715, 30207, 111264, 54545, 196938, 284268, 222414, 171905,
    152219, 185840, 173991, 290724, 137320, 92876, 41355, 158330, 169617, 151620, 22673, 131705,
    206442, 22695, 123658, 232476, 152363, 4240, 13479, 172615, 158814, 246175, 182231, 158477,
    22094, 199387, 54132, 11603, 228364, 124116, 259502, 280414, 249269, 261616, 181974, 108815,
    85681, 60581, 39992, 304511, 122431, 229533, 11295, 230746, 129935, 111373, 26768, 54697,
    136992, 111420, 118745, 254092, 222739, 55913, 237094, 86437, 296907, 30328, 230480, 54907,
    53805, 96454, 208510, 213371, 163643, 297987, 111504, 75516, 55006, 123199, 62262, 83690,
    229397, 248713, 155018, 101810, 3909, 53945, 40682, 214485, 268766, 47807, 206666, 63448,
    152409, 180977, 13489, 97402, 136342, 104857, 13519, 137359, 221778, 147198, 246302, 12623,
    86647, 33951, 62784, 223468, 292568, 203462, 103531, 4462, 111230, 147404, 280499, 132033,
    22116, 120855, 116738, 55664, 323969, 35680, 100497, 11084, 131606, 116527, 214311, 229350,
    36953, 11979, 80894, 112150, 111466, 13776, 29337, 79980, 117136, 3788, 23481, 96506, 3893,
    29883, 229417, 221765, 107670, 23494, 30503, 23506, 152249, 83754, 184206, 77664, 179137,
    4988, 138985, 208314, 204949, 124795, 105335, 37669, 135481, 146463, 111854, 283246, 147202,
    40975, 266695, 249939, 93516, 121828, 12826, 206807, 252518, 14052, 94672, 157936, 248806,
    102085, 119886, 117120, 2715, 97306, 152236, 83194, 62470, 72204, 72892, 62591, 205821,
    139008, 219519, 12588, 136355, 3016, 271090, 64033, 253711, 296912, 268773, 300536, 285332,
    290329, 84015, 318829, 298492, 254122, 315240, 164125, 175885, 139291, 218764, 221838, 284301,
    223932, 143239, 218777, 221858, 242368, 301049, 105821, 232696, 208827, 316518, 105849,
    318836, 216524, 318141, 218815, 132340, 167436, 125292, 64605]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [132653, 266824, 323291, 311716, 147903, 78407, 104317, 239592, 308587, 214914, 139553, 176340,
    225674, 322475, 310212, 164344, 14904, 228451, 42450, 65546, 319642, 24009, 245517, 15010,
    148268, 148281, 200615, 272557, 65733, 65770, 228466, 194715, 319205, 164434, 138057, 156589,
    159999, 274083, 125484, 269603, 305356, 88024, 307940, 209243, 98850, 310974, 82555, 268676,
    101863, 66003, 317890, 200821, 325832, 223232, 130041, 73533, 128480, 305384, 271341, 309918,
    306001, 181245, 310480, 174284, 220199, 214056, 170351, 34612, 56312, 78497, 305417, 262060,
    75677, 135537, 262073, 265224, 281868, 285481, 56441, 170431, 283721, 6199, 160429, 42916,
    133353, 170478, 209481, 250511, 291566, 242880, 265427, 200943, 254696, 318202, 235405, 6498,
    6572, 201055, 325396, 311024, 137675, 157127, 130095, 312940, 201115, 192232, 206458, 195089,
    179670, 24386, 177181, 113389, 264360, 177213, 212699, 311522, 39054, 38014, 167613, 324794,
    309611, 153259, 187198, 245840, 94049, 286174, 275027, 324520, 262271, 292159, 16163, 67172,
    235440, 316256, 67236, 165588, 329369, 6982, 302091, 266137, 302105, 327374, 321421, 195329,
    288459, 129221, 143568, 293440, 272029, 209836, 238609, 283827, 308228, 89020, 226582, 226614,
    255033, 135817, 133884, 188931, 182741, 283018, 137690, 314939, 277021, 67701, 307132, 134098,
    322717, 16712, 315001, 134154, 252310, 270140, 117737, 136036, 279820, 307215, 297200, 278733,
    226922, 307623, 257257, 144032, 201642, 317743, 7497, 306105, 270204, 89688, 275379, 89731,
    321769, 236443, 222823, 241283, 7666, 326913, 24618, 189573, 197386, 244250, 210172, 313096,
    74057, 130235, 128750, 264749, 305725, 279973, 292340, 17518, 285110, 17530, 153535, 48234,
    221110, 127164, 218152, 57858, 217436, 90220, 319947, 215716, 114904, 270461, 294402, 156066,
    171189, 44878, 177986, 324002, 58106, 294792, 238973, 243484, 68673, 202365, 171292, 188009,
    90445, 58227, 34850, 109527, 227301, 329143, 90468, 213257, 262742, 115175, 18259, 299525,
    329002, 319299, 74218, 165160, 18345, 181556, 293763, 326641, 218929, 287446, 222866, 189106,
    298431, 319578, 227457, 251556, 264945, 284117, 211790, 149989, 243703, 230156, 150061,
    104004, 115282, 153730, 284987, 216050, 294834, 300215, 244715, 79005, 162648, 319086, 35026,
    115410, 294888, 239198, 227659, 275659, 196153, 213883, 69363, 227695, 135056, 288150, 210803,
    19329, 273761, 316370, 193946, 90879, 310645, 309441, 309068, 301661, 193957, 315757, 25090,
    263065, 245421, 268468, 288179, 227933, 46965, 157455, 171665, 204072, 188269, 128019, 320055,
    107353, 293969, 288236, 165383, 315992, 91086, 100102, 319586, 45602, 79129, 234859, 153963,
    298363, 184836]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [69872, 20109, 31656, 79167, 74552, 39159, 25292, 58960, 25425, 20193, 116, 51563, 206550,
    27313, 32699, 47602, 20247, 39178, 123713, 140, 82236, 141165, 69953, 82747, 115857, 25386,
    144390, 95485, 212484, 165411, 91163, 74600, 48368, 197999, 70064, 189161, 123753, 8451,
    198505, 8491, 82838, 91174, 20500, 153978, 145681, 8394, 245626, 424, 26021, 26036, 31765,
    47311, 92469, 280365, 198541, 20772, 74683, 25620, 75993, 59606, 74709, 102565, 76835, 1678,
    22191, 50740, 104136, 135781, 74800, 70887, 9166, 32762, 116220, 1508, 85504, 31793, 20862,
    59392, 9224, 27589, 237028, 151074, 22165, 277475, 192725, 21118, 27700, 20832, 228240, 60204,
    31826, 33263, 231971, 29144, 96247, 1386, 25941, 52806, 85455, 181880, 52531, 222635, 110089,
    70494, 28947, 131003, 70641, 156442, 21651, 95960, 174732, 95720, 203276, 27473, 33323, 75978,
    51483, 199215, 23710, 165497, 1551, 9183, 52764, 8966, 283221, 313930, 168146, 145957, 46014,
    252211, 310462, 207386, 136092, 169004, 93642, 72067, 97171, 4364, 204931, 112477, 111203,
    152715, 261251, 121685, 82925, 46176, 49980, 91340, 9558, 156697, 75130, 20941, 131280, 10993,
    196385, 33697, 168953, 280456, 313911, 60621, 33350, 61313, 163496, 61370, 53504, 71421,
    152068, 123888, 84960, 71895, 11207, 228340, 224349, 45890, 29071, 184183, 55095, 102963,
    72117, 55964, 77653, 62567, 111710, 79457, 184097, 175705, 222373, 118791, 213603, 122181,
    168873, 154755, 55624, 22138, 11640, 184086, 173770, 213646, 47355, 103086, 151206, 145938,
    10280, 142529, 145710, 147425, 33777, 10896, 93571, 22284, 10387, 223510, 276508, 271506,
    166710, 40590, 169565, 34093, 213579, 166740, 12003, 97053, 222642, 119195, 158560, 232385,
    54980, 278032, 101776, 80705, 61667, 108865, 63906, 103474, 12455, 12478, 83293, 120588,
    121805, 143488, 137280, 311393, 62816, 168887, 83857, 253405, 104947, 130885, 120844, 2978,
    54171, 12985, 287456, 214602, 290363, 132228, 141783, 320457, 41901, 105763, 218785, 281694,
    206214, 316551, 314740, 155434, 65829, 166317, 85051, 98921, 250308, 73514, 250339, 88338,
    66376, 56353, 42714, 113002, 140019, 80084, 213016, 177154, 277705, 166320, 256766, 313400,
    318032, 280107, 94023, 272795, 313481, 302447, 276923, 283177, 76409, 67316, 160940, 301360,
    229913, 56949, 161158, 312982, 134091, 122848, 149329, 204408, 255355, 149499, 149515, 161707,
    149624, 142152, 309014, 44757, 129272, 8015, 74118, 18016, 185251, 212831, 228752, 227320,
    315916, 279029, 107207, 298347, 301552, 267935, 162844, 153825, 127939, 203038, 285193,
    269009, 268179, 203118]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [51551, 36308, 8150, 58958, 115849, 25358, 74620, 102344, 51623, 109765, 49, 154027, 109776,
    102368, 277974, 51614, 49935, 141189, 39559, 192658, 293032, 31913, 128233, 118949, 70119,
    118532, 52768, 189852, 137046, 32723, 51937, 85179, 59999, 33234, 145658, 119787, 91375,
    204462, 52946, 147490, 100391, 143075, 151710, 311608, 20525, 203341, 59839, 198630, 70785,
    1567, 204992, 194410, 22329, 244442, 186001, 137805, 53656, 232113, 71972, 124891, 307458,
    37001, 131647, 80013, 12654, 48697, 81482, 177299, 203933, 195820, 297322, 114730, 99049,
    251403, 106718, 197905, 253230]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [41, 25260, 35104, 8097, 25404, 74586, 58958, 27271, 32333, 25794, 81919, 343, 230866, 118532,
    70119, 109776, 109765, 118522, 20400, 70277, 32723, 217464, 39559, 52823, 1567, 180359,
    206025, 100387, 182352, 20364, 33519, 171830, 203341, 59831, 184478, 84847, 21430, 82991,
    77829, 279483, 219321, 163808, 71972, 165859, 186062, 102116, 33273, 198681, 70469, 168038,
    26107, 207134, 95202, 70509, 48430, 204462, 123451, 22329, 21903, 137836, 61117, 26689,
    169060, 3724, 131936, 78223, 214522, 117420, 63700, 261823, 106067, 285279, 225886, 125560,
    235325, 321819, 288660, 148767, 128639, 243024, 7234, 17808, 281268]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [51551, 36308, 25260, 27271, 58958, 25358, 142198, 74620, 102344, 109765, 51623, 154027, 109776,
    25794, 25481, 8852, 74586, 141189, 39559, 49935, 102368, 9835, 118949, 118522, 217464, 118532,
    128233, 36210, 190592, 32723, 59272, 70785, 82991, 119787, 52147, 52946, 147490, 257682,
    100391, 86687, 62812, 203341, 59839, 198630, 198681, 141230, 84847, 52656, 1567, 204992,
    194410, 22321, 240988, 137805, 232113, 229325, 26689, 184076, 71972, 169060, 3724, 72257,
    48697, 77774, 5126, 174794, 177299, 277056, 307982, 247455, 251403, 106718]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [51551, 41, 36308, 25260, 115849, 8150, 25358, 27271, 27288, 49, 118661, 70119, 32723, 129687,
    166049, 118949, 217464, 36432, 128233, 137046, 70277, 51937, 115949, 85179, 71216, 52768,
    29451, 204462, 203341, 59839, 198630, 221588, 22329, 21903, 137836, 186001, 61117, 53656,
    232115, 71972, 11418, 172511, 3714, 22902, 63700, 235325, 286640, 67257, 128639, 170958, 7234,
    328342, 106718, 300131]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [41, 69872, 25260, 8097, 79167, 28273, 39159, 25425, 27271, 32234, 104, 118152, 74586, 32699,
    81919, 20247, 141165, 145123, 109765, 50740, 91163, 118538, 424, 70277, 8451, 118522, 28508,
    20400, 36381, 217464, 26036, 261484, 79675, 95485, 33273, 95858, 109922, 47277, 27589, 93268,
    32333, 108764, 59259, 70342, 91172, 156817, 1131, 8392, 32762, 245078, 1333, 36492, 28877,
    122320, 52823, 145681, 70509, 33309, 203341, 35623, 59572, 26107, 257320, 178974, 60015,
    48553, 198681, 28579, 22191, 9558, 143037, 31826, 21029, 39592, 103086, 272334, 120034, 28955,
    245996, 168038, 82991, 231971, 131027, 150990, 70641, 3201, 33797, 82435, 55534, 198711,
    25941, 208097, 47283, 21694, 52764, 151229, 29104, 52656, 145658, 313930, 35677, 131351,
    219300, 301025, 219321, 91392, 223405, 274201, 178998, 204147, 46023, 228891, 206025, 245104,
    207386, 83529, 173929, 146855, 155231, 23206, 184076, 131936, 40840, 123244, 208334, 4318,
    232505, 40920, 163717, 26928, 208381, 199439, 93043, 38867, 75075, 279483, 221522, 35185,
    75169, 151385, 168901, 230363, 204992, 93571, 21850, 157900, 25889, 277426, 40054, 310462,
    135368, 193462, 54322, 53404, 206722, 232111, 53471, 199045, 156746, 137804, 10159, 167187,
    100329, 35323, 54608, 230475, 205957, 26741, 116964, 222421, 23338, 307465, 184183, 228974,
    103203, 232399, 199863, 179105, 224644, 55095, 40298, 225035, 158412, 214522, 299862, 175563,
    4294, 103474, 117420, 77340, 232183, 2999, 213376, 54171, 22138, 184478, 102356, 70785,
    142223, 109561, 143119, 40402, 77431, 173815, 100626, 75289, 237518, 21903, 223510, 163498,
    71305, 290789, 32523, 199197, 237524, 48836, 39006, 166185, 26689, 208172, 71972, 318434,
    181897, 265558, 71999, 172060, 169060, 12003, 105014, 135872, 86449, 135452, 265396, 72067,
    72746, 158055, 131653, 62192, 165859, 122116, 80705, 186062, 158591, 13947, 146387, 4221,
    117358, 34336, 49642, 241268, 51046, 12793, 96855, 104947, 208252, 37830, 63700, 135495,
    191507, 166851, 98374, 258006, 166317, 78472, 183819, 319065, 148397, 91960, 250266, 191910,
    225886, 312520, 200863, 94827, 229719, 242644, 139809, 66376, 37953, 230549, 119315, 42714,
    236516, 274698, 126021, 258952, 43471, 295639, 256766, 264373, 286770, 113392, 43831, 177374,
    272858, 128639, 275170, 293459, 126480, 177407, 195348, 113920, 161225, 241124, 325388, 89317,
    270162, 130202, 290594, 257311, 311978, 204003, 319321, 79779, 277467, 306507, 8015, 17808,
    259388, 50653, 281268, 162022, 38433, 18252, 291351, 251427, 268119, 320685, 265100, 227717,
    302537, 234639, 319025, 135141, 269009]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [92301, 20109, 27290, 123713, 213931, 27313, 343, 280365, 20193, 70027, 197999, 82236, 20668,
    39432, 140, 48368, 31765, 59564, 59392, 35208, 20772, 211177, 25620, 47328, 212484, 189161,
    33519, 171830, 70887, 69953, 74600, 80401, 207134, 129687, 20941, 70064, 1508, 31793, 84847,
    9735, 228240, 196329, 203276, 277475, 110089, 81961, 26433, 53320, 204931, 146562, 292832,
    32768, 121685, 82925, 91340, 20832, 8966, 20862, 70469, 180359, 110167, 77829, 29451, 46014,
    46248, 110477, 36210, 172231, 2198, 71421, 29608, 228340, 229325, 10673, 120709, 199499,
    11987, 222642, 228420, 193495, 54221, 158865, 179466, 250114, 85051, 56165, 143300, 57424,
    142152, 320703]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [92301, 25272, 47078, 8145, 184035, 27290, 75778, 58958, 29082, 203218, 82236, 20668, 277654,
    115833, 20628, 74788, 118547, 140, 129809, 39432, 27426, 31689, 211175, 8810, 74708, 8918,
    52022, 1151, 20862, 95806, 8288, 150786, 171830, 217667, 52779, 203394, 28784, 224195, 198525,
    93386, 224151, 47328, 91340, 154820, 180359, 196329, 39645, 975, 228871, 172184, 122486,
    22339, 41728, 62486, 20525, 70757, 1060, 70823, 91358, 228244, 77829, 145438, 252450, 46014,
    155095, 1919, 104188, 208029, 151492, 169055, 120709, 97050, 71545, 129987, 240282, 294584,
    37658, 142429, 106556, 170310, 242736, 283698, 141961, 264268, 272867, 197322, 313140, 309718,
    302937, 222145, 323435]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [92301, 20109, 75778, 47078, 184035, 123713, 27313, 25794, 277654, 35208, 109776, 20668, 82236,
    48327, 203218, 140, 197999, 59392, 70027, 212484, 31765, 69953, 51946, 8810, 39432, 1151,
    52779, 757, 27426, 33448, 171830, 211177, 52022, 74600, 8951, 243948, 8288, 198525, 20364,
    20862, 203394, 9735, 207134, 228244, 975, 173699, 20941, 81961, 207373, 172231, 23408, 59160,
    80401, 70757, 31793, 91340, 151206, 70823, 91358, 84847, 180359, 196329, 277475, 39645,
    110167, 122289, 46014, 46248, 26433, 104180, 110477, 141373, 36214, 280456, 151492, 29608,
    29637, 228340, 104665, 120709, 228420, 240282, 204903, 4416, 142429, 56165, 141961, 205528,
    7443, 302937, 299635]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [20109, 25272, 184035, 75778, 27290, 343, 213931, 277654, 29082, 203218, 20668, 142205, 74788,
    204556, 59392, 69953, 197999, 198525, 52022, 100423, 52779, 25594, 70064, 211175, 59831, 1151,
    20862, 129687, 62486, 95806, 20525, 51884, 8918, 217667, 35637, 20832, 228244, 27426, 74708,
    93386, 47328, 203394, 252450, 131804, 91218, 172184, 53318, 206042, 22339, 29608, 10788,
    139072, 80401, 153978, 33519, 1508, 121685, 92528, 26346, 151206, 52511, 29451, 155095,
    269259, 104180, 85751, 11724, 249631, 10673, 169055, 33811, 53789, 41728, 204903, 294584,
    193350, 193495, 72933, 281632, 142577, 5126, 179466, 139521, 141961, 142474, 279729, 92133,
    180333, 160940, 311956, 118916, 313255]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [69872, 92301, 25260, 8097, 79167, 35104, 25292, 27271, 58958, 20193, 25425, 51563, 82236,
    27313, 74586, 109765, 69953, 118152, 25481, 123713, 35129, 70027, 35587, 141165, 76679, 81919,
    140, 25794, 217464, 141189, 33448, 20400, 144390, 49540, 91163, 26036, 33273, 82838, 95485,
    8394, 109776, 50740, 35208, 20500, 59463, 280365, 59272, 108764, 20668, 31765, 118522, 20772,
    59392, 33519, 211177, 122320, 212484, 91174, 20364, 25620, 70119, 59179, 32762, 171830, 27589,
    36492, 76972, 74600, 39592, 110089, 203341, 1508, 31793, 70785, 39559, 1333, 9183, 47355,
    228244, 59572, 84847, 52656, 145681, 82991, 222635, 31826, 83006, 28947, 9835, 52147, 33323,
    74839, 70509, 181897, 104136, 91340, 20832, 52823, 20862, 26107, 196329, 203276, 178974,
    35185, 219321, 52946, 110572, 172231, 229325, 26689, 184076, 230918, 55534, 60015, 25941,
    102356, 198681, 313930, 180359, 185692, 207134, 77829, 20941, 27754, 35296, 157748, 204147,
    53229, 196385, 83529, 163496, 237524, 204760, 228340, 26237, 100329, 100387, 228974, 102963,
    261251, 96184, 21651, 121685, 184478, 103086, 145658, 283221, 9558, 269120, 279483, 81961,
    70641, 46014, 46248, 26433, 40402, 77431, 144091, 3201, 228891, 206025, 252211, 75289, 36210,
    137836, 40510, 181740, 169004, 163392, 10159, 29608, 167187, 199215, 40590, 35323, 55838,
    265558, 72746, 228420, 3724, 224644, 55964, 249935, 130814, 78226, 246134, 63490, 168877,
    249831, 147686, 232183, 241268, 77774, 292832, 259662, 54155, 182352, 83079, 37851, 22138,
    32768, 39667, 35637, 151206, 38867, 52764, 8966, 168054, 143037, 151385, 93571, 157900, 25889,
    280456, 71305, 2198, 53471, 240988, 156746, 152068, 123888, 84960, 190731, 310024, 109575,
    120709, 86309, 169060, 12003, 117078, 265396, 72067, 131653, 4879, 182149, 4926, 55095,
    122131, 78223, 146387, 208334, 204931, 117420, 111825, 147653, 244033, 79714, 155326, 120588,
    143488, 137280, 311393, 168887, 253829, 5062, 41120, 111986, 146562, 216377, 152693, 54221,
    83920, 63700, 119072, 239537, 253583, 289135, 316809, 301857, 238010, 269478, 290847, 34521,
    316551, 108675, 250114, 166317, 299132, 85051, 148397, 34582, 319145, 170174, 225886, 56165,
    94827, 242644, 265630, 88292, 223744, 242750, 240849, 42714, 165967, 236516, 226184, 126021,
    258952, 130920, 288660, 256766, 142980, 220517, 311078, 174794, 143563, 135802, 291335,
    160700, 160722, 238505, 177374, 67316, 126480, 161158, 233851, 205528, 299448, 136513, 188795,
    171013, 282255, 142152, 313116, 277467, 306507, 8015, 17808, 281268, 162022, 184130, 300117,
    134838, 310333, 238985, 183214, 34906, 315177, 262915, 312716, 135141, 303457, 162846, 99916,
    183473, 269009]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [47078, 20109, 51551, 31656, 39155, 58960, 82741, 102344, 102565, 141207, 118532, 39223, 115857,
    70887, 51667, 32723, 52024, 1567, 119787, 48327, 198505, 48368, 74709, 8491, 22191, 33263,
    102696, 33697, 257682, 1386, 9224, 21118, 291324, 137805, 169565, 232385, 72218, 47682, 48697,
    120844, 152715, 12985, 214602, 132228, 298676, 184159, 105763, 225273, 125568, 250339, 113002,
    179702, 272795, 283177, 312962, 312982, 284083, 309014, 45482]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [35092, 47078, 20109, 41, 20114, 28273, 39159, 66, 32234, 145123, 79623, 51667, 48327, 59160,
    36381, 70887, 274201, 20424, 8451, 203218, 1131, 35623, 150990, 46023, 243948, 32333, 51946,
    245078, 198711, 91392, 104665, 222421, 13615, 30790, 319065]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [35092, 47078, 20109, 51551, 28273, 20114, 39159, 66, 8206, 51667, 51883, 79623, 21371, 59160,
    36381, 141207, 95149, 70887, 198505, 74709, 102565, 51946, 287527, 150990, 274193, 229499,
    243948, 257682, 48327, 32723, 188996, 115984, 1131, 70663, 74745, 157689, 22378, 291324,
    222421, 32954, 34356, 120844, 12985, 132228]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [20109, 41, 28273, 58960, 32699, 39159, 20247, 343, 118538, 102565, 47311, 48327, 189161, 74709,
    32723, 32333, 70887, 48368, 8451, 70663, 150990, 277426, 123451, 243948, 32954, 224970, 70064,
    198505, 82925, 213646, 196911, 276058, 50059, 310462, 71421, 137804, 29071, 169565, 71999,
    232385, 168480, 165859, 131936, 158412, 96603, 214522, 167346, 175705, 26928, 12985, 214602,
    132228, 318793, 30790, 314740, 319065, 301995, 125568, 80084, 264375, 312962, 320446]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [41, 20109, 25260, 39159, 27271, 20193, 69953, 343, 81919, 35149, 32699, 20247, 213931, 25404,
    8231, 197999, 140, 50740, 313, 217464, 48368, 189161, 70277, 8451, 8392, 74600, 70064, 26038,
    144407, 8918, 33273, 20525, 32333, 59489, 70119, 91172, 153978, 115924, 82838, 230866, 109922,
    280365, 424, 20772, 241822, 52823, 80401, 31765, 115949, 48360, 39330, 47328, 224071, 95858,
    224110, 59392, 46176, 20862, 85532, 22191, 26107, 59831, 70887, 151074, 228240, 110089,
    237028, 1678, 168038, 82991, 95722, 129687, 59845, 185062, 70655, 48059, 85504, 165704,
    203356, 20832, 31826, 28947, 29451, 178974, 249178, 82925, 166092, 21694, 21430, 85417,
    154637, 231971, 287157, 70509, 121685, 102356, 76100, 31793, 70469, 203276, 21029, 279483,
    156442, 61866, 206025, 40025, 252211, 33797, 313911, 207386, 163808, 155231, 63076, 29051,
    52363, 35637, 174732, 219300, 269259, 151387, 145743, 53225, 193450, 179224, 206722, 71305,
    231312, 217251, 173939, 169548, 166722, 22512, 222421, 11987, 184183, 214467, 122131, 131936,
    96612, 167346, 22730, 281632, 40920, 116713, 86766, 96872, 22902, 13678, 101051, 194394,
    41807, 261251, 163322, 47283, 198859, 131351, 91218, 168901, 92749, 10993, 204448, 158203,
    53318, 310462, 135368, 85809, 10387, 199045, 71421, 204736, 29608, 208168, 26741, 169565,
    194441, 34093, 13063, 13088, 23338, 172511, 124653, 223693, 222642, 97171, 199844, 62192,
    224632, 165859, 101776, 72117, 55964, 55180, 78101, 280482, 13338, 40840, 13947, 62567,
    225040, 146402, 168410, 63435, 63906, 72933, 118791, 204931, 26928, 224970, 292832, 232327,
    120845, 54171, 79745, 23710, 139072, 22138, 11640, 208097, 70789, 151206, 124146, 224501,
    77431, 146725, 33777, 53255, 196385, 80864, 21903, 163498, 71354, 48778, 169004, 10198,
    199215, 224341, 175291, 12003, 232214, 307465, 135452, 229377, 158055, 3640, 179105, 80705,
    158591, 214449, 12260, 191276, 111612, 259084, 246116, 107680, 77653, 34324, 77695, 229609,
    63396, 79471, 214522, 175563, 103474, 34344, 259641, 104947, 63700, 5126, 103556, 168192,
    287456, 214602, 141783, 261823, 82121, 175984, 218785, 281694, 142399, 222465, 179466, 42167,
    250114, 155434, 286630, 258006, 285279, 240668, 139728, 249244, 209278, 98866, 65999, 139773,
    225886, 125560, 112721, 56165, 235325, 250308, 200855, 94827, 229719, 286644, 160254, 233320,
    139809, 238207, 42714, 261173, 306909, 326199, 269694, 283742, 142474, 181283, 316168, 230569,
    56548, 213185, 244145, 177020, 195005, 289350, 148552, 6801, 254830, 212705, 201202, 16314,
    324548, 321045, 294380, 128639, 160940, 268566, 243008, 122862, 7234, 324690, 247210, 226854,
    307983, 263327, 213026, 275306, 57642, 48221, 295432, 89724, 44301, 140896, 187656, 17079,
    301619, 215762, 286955, 8015, 259388, 44893, 185251, 328342, 300131, 202616, 24871, 230639,
    80177, 221324, 45280, 123023, 244344, 118916, 319039, 313255, 38676, 45547, 239290, 163080,
    268179, 203110]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [69872, 31656, 74552, 27238, 79167, 25425, 8150, 115849, 58960, 165411, 123713, 27288, 47085,
    91163, 141165, 116, 33217, 145198, 25386, 102565, 51937, 118949, 95485, 212484, 275730, 25941,
    74709, 75993, 32762, 181880, 111211, 203341, 1508, 71216, 145681, 31934, 277475, 70494, 10819,
    1386, 21118, 52806, 21390, 168754, 9579, 166049, 137046, 3194, 29529, 53504, 72067, 204863,
    102963, 117297, 173770, 27700, 91340, 8966, 9166, 95989, 313930, 9558, 9735, 38748, 46014,
    283525, 272211, 223405, 93571, 22284, 92834, 33697, 168953, 280456, 223510, 61370, 186001,
    71893, 11207, 53656, 228340, 35323, 208442, 97053, 158262, 169403, 122116, 55095, 152346,
    61667, 108865, 158425, 175705, 12478, 83293, 55624, 318115, 176357, 166317, 85051, 113002,
    307495, 197973, 80084, 313400, 318032, 67316, 313618, 149499, 161707, 17808, 123057, 285191]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [69872, 8097, 79167, 25425, 8150, 145123, 27290, 35129, 74586, 32234, 118522, 91163, 95806,
    198525, 51715, 108764, 47277, 74708, 118538, 93015, 204556, 20400, 32762, 60015, 203341,
    62494, 25594, 51447, 51937, 33309, 217667, 1508, 25941, 35623, 75075, 143037, 221522, 219321,
    172184, 167187, 23206, 318434, 208334, 102116, 111211, 245996, 145422, 27700, 27589, 103086,
    145681, 181880, 32455, 137046, 10819, 91392, 131804, 218735, 157900, 86181, 40054, 54322,
    245104, 61071, 156746, 71893, 103203, 78223, 158412, 146387, 193350, 232505, 232183, 26346,
    198681, 52764, 8966, 52511, 52656, 145658, 95989, 313930, 35185, 83429, 274201, 84935, 228891,
    93571, 52947, 77058, 25889, 85751, 206042, 173929, 22339, 239417, 137804, 249631, 48836,
    231837, 35323, 55780, 22493, 71972, 265554, 71999, 172060, 120556, 169365, 122116, 48992,
    204903, 21968, 294584, 193495, 241268, 12793, 2999, 199439, 214553, 299231, 87408, 191507,
    139592, 166317, 319065, 250266, 269115, 144240, 42729, 298941, 258952, 43467, 256766, 24422,
    92133, 67316, 275170, 325388, 89317, 130202, 57424, 207759, 79779, 306511, 17808, 18030,
    281268, 273842, 268119, 310385, 285191]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [69872, 31656, 8097, 74552, 79167, 25425, 123713, 35129, 74586, 82236, 27313, 141165, 118522,
    91163, 108764, 32234, 109765, 39432, 47311, 212484, 33519, 95485, 74709, 25620, 59606, 102565,
    118538, 211177, 39559, 20400, 32762, 59572, 27589, 145681, 277475, 111203, 228184, 203341,
    1508, 25941, 213646, 198681, 91340, 8966, 84847, 219321, 218735, 60621, 173929, 137804, 35323,
    78223, 102116, 175705, 39592, 96247, 52806, 27700, 47355, 52764, 52656, 145658, 313930,
    143037, 9735, 222635, 221522, 35185, 46014, 144091, 204992, 93571, 22284, 52947, 33697,
    168953, 280456, 223510, 53504, 152068, 11207, 237524, 228340, 40590, 29071, 26689, 71972,
    172060, 72067, 72746, 122116, 55095, 61667, 117358, 208334, 232505, 4364, 55624, 213376,
    152715, 299231, 320457, 106067, 166317, 85051, 66376, 307495, 256766, 313400, 318032, 67316,
    284683, 275170, 293459, 195344, 325388, 130202, 57424, 313618, 207759, 17245, 142152, 17808,
    18030, 281268, 285191, 269009]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [74552, 38690, 115849, 8150, 69941, 47085, 25539, 123727, 27290, 165411, 231879, 32234, 136957,
    8496, 8370, 70131, 355, 33217, 45749, 102565, 47140, 39447, 20400, 275730, 222358, 145198,
    47277, 85149, 145161, 74709, 20811, 203341, 21118, 180755, 21477, 62494, 20301, 25594, 31755,
    85127, 155080, 70907, 71216, 145658, 181880, 70494, 51468, 33618, 131003, 61071, 152305,
    111211, 211983, 51447, 52806, 102607, 54246, 145422, 27700, 75075, 189867, 221522, 38748,
    20941, 137046, 10819, 41629, 3194, 36757, 40054, 10690, 119174, 158262, 175654, 175705,
    120827, 21634, 25639, 1484, 95989, 168754, 110400, 279288, 60525, 265270, 3200, 92834, 52947,
    129883, 60604, 33697, 29529, 232111, 206042, 123888, 46300, 131315, 237597, 135334, 71893,
    137804, 11207, 231477, 48836, 166557, 35317, 55795, 71999, 208442, 172060, 169365, 103231,
    169403, 122116, 55095, 40634, 302785, 179316, 294584, 4276, 158425, 172653, 319601, 214553,
    284284, 73219, 205207, 318115, 327759, 303860, 5651, 166317, 250301, 308709, 80086, 15929,
    43528, 326233, 67316, 130202, 155847, 313618, 46789, 17808, 243465, 239761, 167899, 279406,
    285191, 102023]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 25260, 20099, 38690, 27271, 69941, 33420, 142, 51614, 136957, 80367, 59025, 8496, 25539,
    207901, 165, 35538, 81919, 343, 25404, 20247, 145161, 25594, 217037, 115862, 70064, 198505,
    20400, 115826, 109777, 59066, 214120, 94435, 91172, 51447, 107463, 70330, 94164, 85127, 47140,
    36387, 141188, 45749, 31902, 275738, 82821, 283519, 95850, 8918, 129809, 249733, 138143,
    145184, 241822, 85323, 92378, 79255, 8620, 1304, 102829, 145549, 21671, 29428, 38811, 20848,
    47421, 46206, 85532, 1678, 1107, 52834, 71216, 988, 142223, 31934, 181880, 80518, 1459, 1348,
    102678, 95720, 213078, 104168, 137046, 48425, 33289, 82925, 9242, 145640, 31913, 20832, 28740,
    313930, 102588, 165687, 33256, 110330, 39592, 48546, 21371, 217968, 203356, 207300, 52625,
    75094, 110400, 102836, 8956, 76848, 70494, 230818, 38748, 52448, 185062, 59839, 123797, 84896,
    32455, 47988, 1520, 22949, 21526, 141225, 257651, 110030, 155080, 79209, 198630, 70899, 85357,
    52350, 1892, 27553, 263726, 181990, 168901, 53477, 237597, 223070, 204736, 11207, 29051,
    131351, 204442, 1725, 272211, 40402, 83445, 157743, 198920, 151892, 131287, 110483, 228895,
    40000, 146756, 116819, 38944, 53300, 189281, 52985, 206387, 120093, 3324, 203538, 199045,
    77492, 205052, 271892, 2307, 231312, 245536, 217251, 232040, 169004, 119017, 26215, 224349,
    47368, 71956, 208168, 102077, 116298, 85946, 54608, 199017, 158219, 29311, 142270, 111373,
    199526, 12013, 163864, 111658, 50105, 279305, 147367, 62889, 54126, 4553, 37780, 2981, 81196,
    139072, 27005, 172653, 165552, 10819, 279288, 61213, 138471, 32509, 138510, 224237, 265270,
    283531, 206001, 77864, 3200, 60581, 10881, 204448, 252209, 248281, 179226, 123449, 53356,
    26508, 158499, 29529, 232111, 263747, 206042, 11744, 61370, 122094, 207398, 154733, 271523,
    181740, 204179, 172029, 232115, 45914, 245427, 53104, 36916, 103130, 71490, 13115, 299145,
    103196, 104979, 105001, 229572, 34156, 29337, 314203, 120556, 169365, 119065, 12156, 169403,
    259587, 92604, 55036, 53884, 72798, 128355, 144542, 248825, 77573, 83737, 131912, 199111,
    48992, 62486, 37609, 123678, 117297, 62567, 34326, 72882, 249816, 96592, 197117, 152409,
    214522, 120827, 37125, 13647, 23671, 101049, 55591, 54132, 169179, 41604, 30666, 224705,
    60525, 169504, 261141, 93570, 229484, 280426, 146157, 46082, 219560, 84989, 29668, 80894,
    116528, 97073, 219663, 169337, 111466, 211261, 157984, 222438, 199844, 230753, 86942, 54980,
    29798, 251922, 33831, 232157, 87239, 53869, 179105, 124360, 4924, 96506, 2713, 276538, 239436,
    107861, 48678, 182295, 194082, 4028, 4057, 26833, 13921, 105245, 79455, 4988, 218139, 79457,
    152440, 204949, 169497, 121829, 37760, 83908, 5144, 218988, 12953, 261381, 135383, 102813,
    83597, 112226, 93472, 29836, 118366, 302785, 82304, 214467, 27902, 111612, 197657, 138676,
    158413, 136846, 63906, 61748, 78274, 235099, 4697, 32124, 283107, 168192, 319601, 218296,
    290329, 284284, 298488, 208696, 132186, 318448, 280518, 208776, 319780, 199995, 254151,
    105628, 261783, 174961, 274274, 159069, 290801, 98043, 82121, 325540, 139369, 236846, 301051,
    105811, 87761, 246426, 98074, 109086, 172656, 276112, 73296, 182405, 102464, 317372, 222469,
    137455, 319493, 64793, 314691, 325582, 308556, 65078, 238115, 287612, 326074, 220021, 49166,
    42315, 232912, 84195, 264128, 176384, 306836, 320290, 139643, 141883, 214934, 172820, 302014,
    240668, 238185, 248944, 133125, 91992, 194737]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [222992, 250301, 125600, 88228, 289273, 221934, 229669, 130039, 129510, 318917, 66208, 139793,
    298439, 142631, 170293, 197263, 282969, 186680, 125678, 233368, 142460, 66358, 56312, 180703,
    262138, 209447, 238244, 298743, 328022, 271569, 220343, 117518, 170478, 318011, 230782,
    192232, 177082, 319551, 140259, 307511, 286760, 43528, 260550, 212705, 193400, 194042, 122830,
    272845, 226485, 67316, 226550, 16451, 272029, 177406, 272915, 201544, 244986, 251007, 226649,
    126598, 326950, 270047, 281527, 251025, 318556, 76495, 299957, 231621, 16604, 57085, 119417,
    275247, 302134, 7280, 122268, 7333, 7356, 327904, 57373, 226922, 323086, 155847, 317422,
    313026, 259370, 7560, 89708, 211613, 264578, 89866, 319558, 222051, 74017, 291605, 291185,
    201836, 300278, 256809, 206289, 46729, 266024, 286938, 46765, 46779, 217436, 258483, 294232,
    57956, 177939, 168635, 114957, 114981, 301461, 273218, 142791, 44874, 161996, 324155, 255780,
    31433, 179924, 109527, 253732, 18165, 58337, 106759, 38461, 313650, 74194, 267765, 259446,
    202490, 326641, 162296, 180015, 101333, 218929, 229059, 102261, 312071, 319578, 173350,
    247535, 127489, 58511, 38496, 58545, 299573, 165311, 157403, 167899, 69106, 221262, 213971,
    18884, 247692, 305916, 90829, 316344, 309788, 265086, 285977, 79572, 289763, 19109, 196153,
    227706, 216152, 239218, 135102, 162939, 100005, 306248, 38676, 198391, 107377, 256595]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [35093, 20137, 27238, 58939, 47085, 8150, 35869, 129787, 51563, 198468, 91141, 28322, 303,
    25764, 177, 25386, 25513, 33217, 20525, 197999, 47127, 740, 31665, 27288, 70102, 70050, 79675,
    32684, 204294, 51830, 166067, 231907, 52116, 82815, 271488, 115935, 8739, 8685, 39449, 25619,
    234908, 47958, 32870, 145268, 231896, 144161, 766, 193968, 244784, 92419, 166049, 432, 464,
    70887, 93043, 168366, 60138, 60044, 221596, 94176, 74600, 85149, 60015, 70684, 118247, 9579,
    59392, 997, 163322, 92542, 224116, 212081, 151074, 75074, 218650, 79924, 138180, 47232,
    168803, 74655, 75993, 35892, 22191, 116034, 123888, 166219, 63076, 52806, 47328, 85504, 46176,
    173761, 76132, 151194, 59647, 208011, 102850, 85683, 96081, 116450, 301214, 174927, 53568,
    85894, 55780, 61599, 13803, 50899, 21118, 26331, 93344, 70913, 45966, 39600, 116131, 82673,
    31972, 141340, 96268, 156506, 168461, 60802, 83149, 94626, 83067, 2438, 22400, 23160, 29624,
    278074, 62024, 35317, 278080, 204772, 163665, 124726, 208539, 166238, 276747, 131505, 4035,
    121768, 116735, 111211, 2937, 11589, 211983, 63972, 158487, 79759, 96247, 198711, 102897,
    232075, 75046, 33968, 118173, 76873, 219311, 124144, 108813, 3194, 244442, 54459, 146878,
    71893, 101761, 154947, 10198, 124626, 61138, 172406, 230940, 54697, 137944, 37367, 34127,
    180994, 172511, 13776, 223693, 135453, 124306, 119872, 62165, 231310, 48874, 105072, 204855,
    188467, 263790, 169103, 96467, 107824, 122116, 76285, 26790, 40650, 55309, 63323, 2791, 55373,
    107680, 120757, 208581, 107949, 120567, 4276, 236185, 97405, 186070, 4349, 77327, 63543,
    158452, 86775, 21634, 274256, 37759, 91739, 152713, 13712, 240602, 14146, 205138, 139271,
    327163, 269421, 125129, 252796, 314540, 317030, 318115, 214756, 318842, 159190, 318141,
    194127, 125245, 225556, 264052, 78417, 281816, 290951, 250147, 272543, 139650, 139693, 144777,
    76379, 160004, 209258, 42657, 266956, 67559, 182755, 183933, 94993, 277418, 324690, 283201,
    16803, 320612, 296663, 195528, 228661, 211562, 306077, 89544, 281101, 38263, 183012, 185475,
    215634, 325809, 114546, 315131, 260915, 273215, 289629, 202195, 119571, 318758, 294740, 68621,
    238963, 104357, 195998, 284711, 239006, 127463, 293801, 211790, 45054, 325528, 295773, 78960,
    257368, 184299, 298997, 107353, 162917, 298884, 91066, 315992, 295584, 239301, 25195]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [81882, 240033, 217010, 35516, 51631, 53, 70277, 69953, 163157, 123604, 70119, 20767, 21477,
    74709, 36632, 70454, 25434, 115849, 70015, 102565, 79301, 28471, 20606, 84875, 1199, 26365,
    28778, 145671, 21651, 145606, 151168, 48462, 47435, 70708, 52764, 70469, 288997, 151251,
    137212, 120478, 146200, 116527, 97036, 97053, 131662, 34275, 62470, 97362, 184206, 62649,
    237125, 301857, 310696, 165206, 264992]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [25457, 20193, 39191, 74564, 141167, 59052, 104, 70277, 32765, 213931, 153978, 75850, 130476,
    79300, 80221, 413, 80398, 123604, 198681, 1199, 80536, 82783, 70094, 39331, 32724, 50740,
    213065, 28569, 21355, 217665, 184087, 145606, 1131, 52614, 163302, 221569, 61419, 116526,
    41705, 206806, 31755, 52073, 224151, 245988, 52363, 27652, 165704, 52729, 1362, 180795,
    141478, 33777, 212120, 40174, 120478, 152140, 100544, 38840, 96984, 163447, 41735, 185918,
    158604, 274233, 232183, 218572, 146605, 269319, 12888, 257197, 139552, 23916, 302693, 16611,
    140751, 187519, 328196, 114403, 157212, 18953, 312158, 102023]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [217010, 69953, 25457, 39159, 20193, 51631, 25434, 145122, 213931, 70277, 104, 115849, 141167,
    153978, 26038, 36632, 163157, 70119, 52032, 21477, 121685, 151168, 80536, 102565, 28471,
    28569, 1131, 84875, 1199, 28918, 279991, 165525, 74709, 39330, 154364, 11939, 50740, 80384,
    145671, 52363, 1508, 145606, 165704, 26365, 52768, 70469, 294281, 288997, 144091, 33777, 3417,
    51355, 173840, 271715, 29610, 55770, 97053, 3714, 208642, 41705, 185918, 55095, 40634, 55145,
    146348, 62470, 259627, 77668, 274233, 218572, 29962, 112028, 301857, 16611, 328196, 314105,
    260967, 277915, 185251, 264992, 312158]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [81882, 20090, 240033, 217010, 51631, 163157, 123604, 20767, 141167, 36632, 80536, 53, 20800,
    59362, 84875, 198681, 145671, 184087, 25940, 71057, 9695, 27574, 26365, 1567, 70469, 221569,
    80492, 288997, 151251, 120478, 217274, 29610, 116526, 97036, 163447, 167219, 97362, 318829,
    237125, 139552, 310688, 23916, 102507, 103867, 121288, 270791, 150007, 293829, 18953, 264992]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [35093, 75778, 20137, 25272, 25457, 20193, 8150, 35869, 47085, 32234, 129787, 20179, 33217,
    47127, 20525, 70131, 75895, 141167, 91141, 82188, 104, 20553, 32870, 79300, 153978, 272318,
    393, 35649, 75850, 25408, 82783, 74788, 27288, 31755, 70050, 413, 48041, 39416, 52014, 70396,
    25929, 198681, 32724, 130476, 668, 193968, 280365, 20699, 9835, 245076, 80398, 85149, 198428,
    185692, 79924, 219236, 190698, 109840, 82934, 143030, 181841, 213931, 355, 70090, 60044,
    129317, 92419, 283444, 52147, 245996, 39600, 85618, 222693, 31966, 80221, 25790, 224151,
    21355, 217665, 52729, 52491, 224195, 180795, 52363, 9665, 208097, 8981, 145422, 76138, 9108,
    1362, 71255, 40528, 110796, 63076, 137804, 47679, 284268, 274233, 29416, 198711, 52806,
    102897, 93344, 1131, 92528, 47328, 54246, 52511, 118249, 21281, 28620, 219311, 155095, 75186,
    39969, 11648, 305205, 189307, 135334, 53568, 120478, 101761, 48836, 219453, 35323, 55780,
    10248, 47380, 111302, 38840, 172065, 54907, 105072, 54913, 182148, 3836, 276747, 4964, 158425,
    13489, 295223, 26932, 12888, 32578, 116770, 30013, 165704, 1645, 118173, 21430, 156506,
    269259, 1911, 280412, 61897, 172145, 151153, 242110, 3230, 33777, 229518, 212120, 3510,
    110861, 152152, 147021, 23281, 96984, 63119, 54701, 248807, 172060, 224572, 107784, 172483,
    13187, 231306, 48874, 175654, 41735, 185918, 122116, 76285, 95653, 166224, 158604, 40682,
    87314, 55373, 232572, 194426, 107680, 147125, 225048, 63434, 102116, 175366, 232183, 158452,
    86775, 141439, 55543, 224979, 206693, 3023, 41808, 41934, 318842, 200224, 225534, 257087,
    109664, 301671, 139552, 23916, 286630, 283642, 190080, 5814, 144777, 207229, 276024, 5973,
    312598, 185373, 95037, 44019, 306077, 27100, 295432, 258992, 157212, 311949, 134424, 7649,
    179837, 267501, 201815, 117814, 319326, 180732, 161900, 281507, 202195, 17808, 101304, 18603,
    173416, 156114, 302503, 258650, 18953, 207875, 269219, 265045, 202813, 213321, 183331, 19121,
    313219, 221407, 239870, 46914, 99745, 251662, 312158, 162917, 48276, 69688, 298884, 102023,
    271016, 276267, 211111]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [8392, 59086, 32765, 59052, 74655, 115935, 736, 115890, 26036, 51830, 464, 85243, 80536, 197999,
    39344, 150923, 997, 33588, 25764, 50740, 144161, 115995, 163322, 22191, 221588, 31972, 152140,
    8685, 145268, 48337, 1272, 46190, 21390, 120649, 10801, 151874, 1857, 55087, 39449, 47203,
    121685, 1319, 151074, 94468, 84921, 157721, 91273, 61419, 116450, 219469, 34127, 172511,
    103201, 34261, 76301, 37586, 206170, 186070, 111211, 21634, 2999, 79759, 188403, 223632,
    235214, 76379, 266467, 276995, 89544, 189090, 38312, 239006, 213294, 322321, 245780, 239301,
    163082, 25195]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [49816, 51584, 292, 31741, 211142, 8392, 32765, 70015, 69983, 203187, 115935, 102345, 26036,
    244406, 36413, 145123, 203176, 198525, 80536, 74655, 33588, 294286, 59854, 217146, 217498,
    29082, 50740, 115995, 188278, 120649, 168036, 145385, 1272, 59775, 21390, 1227, 961, 152140,
    29631, 108996, 271924, 96240, 249179, 121685, 203368, 151318, 75075, 51468, 143600, 10801,
    84921, 22217, 151874, 205782, 169246, 48624, 217274, 29325, 26768, 55874, 117122, 37586,
    206170, 12776, 12938, 78400, 266467, 325388, 294719, 89731, 134767, 217648, 275564]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [51584, 211142, 292, 31741, 59086, 8392, 32765, 59052, 26036, 736, 36413, 145123, 198525, 74655,
    234891, 70277, 151318, 168036, 70509, 29082, 50740, 144161, 47277, 33588, 163322, 145385,
    46190, 203368, 31972, 10801, 10497, 1857, 22387, 152140, 10643, 175303, 259084, 108996, 96240,
    121685, 70913, 75075, 1227, 84921, 269240, 22217, 205782, 123979, 26726, 29325, 26768, 36953,
    55874, 185144, 172511, 229377, 62192, 224632, 37586, 12406, 21987, 186070, 2999, 79745,
    188403, 325388, 57177, 243104, 189094, 215743, 134767, 262827, 217648, 247662, 275564, 216114,
    276290, 239301, 183508, 25195]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [49816, 51584, 177, 31741, 8394, 59086, 32765, 74655, 69983, 183659, 115890, 36413, 51830,
    80536, 29082, 115995, 150923, 997, 294286, 217498, 115935, 145268, 39344, 188278, 163322,
    239370, 59854, 1272, 59775, 46190, 1319, 72534, 151874, 152140, 27867, 34127, 55087, 271924,
    47203, 52408, 71057, 21390, 151074, 36653, 22191, 120649, 1227, 95948, 157721, 46023, 205782,
    94512, 169246, 240995, 217274, 22541, 97036, 229377, 103201, 34261, 76301, 34297, 206170,
    302868, 186070, 87403, 12938, 82137, 223632, 78400, 235200, 256363, 294719, 288335, 44266,
    273123, 38312, 213294, 322321, 284560, 284177, 295584, 239301, 25195]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [35093, 20137, 39159, 58939, 25457, 115849, 20193, 8150, 47085, 51563, 82188, 141167, 39191,
    20525, 33217, 59052, 197999, 736, 464, 47958, 213931, 75850, 32684, 70277, 31698, 70119,
    79300, 231896, 27288, 31755, 50740, 32724, 153978, 82815, 393, 197444, 48360, 130476, 193968,
    20699, 244784, 144165, 39330, 280365, 217665, 224110, 218648, 185692, 70509, 80384, 85149,
    39600, 60044, 948, 136749, 355, 163322, 121685, 198681, 123785, 33588, 52286, 245988, 92528,
    45966, 151074, 70469, 95989, 180795, 59392, 997, 52363, 46176, 175186, 31972, 269240, 29416,
    208097, 47328, 154364, 1199, 174732, 198073, 141478, 168976, 63076, 101761, 274233, 158425,
    96872, 79759, 47203, 50899, 93344, 70917, 165704, 1645, 198859, 10801, 156506, 269259, 85683,
    84935, 86144, 190568, 83067, 135334, 40174, 35323, 175303, 38840, 26741, 119174, 37404,
    223693, 103201, 62192, 166238, 167321, 268766, 155285, 108996, 26928, 116713, 111211, 21634,
    2937, 55543, 96891, 112028, 158487, 23710, 52692, 21694, 118173, 84921, 33777, 122498, 48778,
    123888, 169548, 71893, 157845, 230347, 48836, 10198, 116180, 61599, 120718, 169565, 23338,
    54697, 224572, 172511, 229377, 172522, 232385, 3714, 103231, 204855, 185918, 124726, 122116,
    158604, 146348, 107670, 40682, 108957, 107680, 23561, 225048, 77695, 21987, 4221, 295223,
    102116, 186070, 77327, 63558, 232327, 2999, 318819, 256655, 312419, 230302, 205138, 252796,
    223932, 169695, 307860, 78297, 175984, 142399, 318115, 318842, 225534, 303860, 235214, 5651,
    276414, 23916, 139650, 283642, 144777, 76379, 207229, 91961, 209278, 288803, 183933, 243008,
    276995, 126706, 16611, 324690, 305616, 306077, 89544, 114403, 183008, 319055, 114546, 189558,
    284022, 260168, 323216, 273082, 315131, 271836, 46789, 266271, 202195, 185251, 326637, 104357,
    289701, 291351, 211790, 313685, 90750, 90796, 287487, 313219, 221407, 251662, 107353, 312158,
    185509, 268014, 25195]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [27238, 217010, 74552, 35869, 69953, 25386, 26038, 20174, 102565, 129787, 47127, 115935, 8685,
    166067, 32870, 8739, 52032, 766, 138180, 25764, 271488, 47232, 21477, 31665, 74709, 75074,
    22191, 28947, 28918, 221588, 74600, 47172, 70887, 224116, 91340, 208079, 70050, 224071, 39449,
    1131, 75993, 208011, 116450, 165525, 247993, 11939, 13803, 72117, 21118, 26331, 27676, 54246,
    25639, 145422, 76873, 116034, 203294, 82673, 166049, 1942, 144091, 3417, 173840, 271715,
    21919, 23160, 55780, 26768, 37367, 124306, 224632, 169103, 208539, 138664, 76285, 55095,
    40634, 107949, 123658, 77668, 236185, 175712, 211983, 152713, 41825, 214602, 240602, 301857,
    314540, 318141, 78407, 264052, 290951, 136036, 273098, 119571, 162917, 45508]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [75778, 25272, 8392, 69953, 25408, 26036, 32234, 145123, 272318, 32870, 48041, 129787, 95806,
    413, 25933, 91141, 8358, 20553, 8451, 74788, 79924, 33273, 198525, 668, 75075, 129317, 21313,
    80221, 35649, 224071, 70090, 245076, 102607, 203368, 168036, 283444, 28955, 40528, 104, 70131,
    70102, 47277, 54246, 145422, 1227, 71255, 137804, 47679, 232260, 41808, 21118, 1131, 30013,
    8981, 26364, 1362, 219311, 155095, 50165, 1944, 22217, 35680, 53471, 55780, 116273, 22514,
    96984, 26768, 36953, 37367, 107784, 124306, 97171, 224632, 54913, 76285, 83754, 12406, 232468,
    175366, 252518, 194394, 206693, 314536, 147903, 191132, 243104, 281101, 201815, 117814,
    134767, 294792, 278914, 302511, 18953, 269219, 265045, 183331, 99745, 298884, 102023, 183508]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [27238, 74552, 8392, 69953, 26036, 20174, 95806, 272318, 313, 20553, 8685, 25929, 74788, 8231,
    413, 25764, 74709, 102565, 70655, 31665, 33273, 52032, 75075, 22191, 28955, 28918, 221588,
    21477, 80221, 74600, 70887, 145422, 203368, 26364, 21313, 70131, 224071, 39449, 25639, 129317,
    221522, 52181, 124144, 50165, 137804, 247993, 254092, 72117, 40739, 123658, 206807, 41808,
    230866, 27676, 54246, 8981, 166601, 280414, 1995, 41629, 3194, 144091, 189716, 173840, 136602,
    21919, 23160, 222421, 230930, 26768, 71137, 97171, 224632, 101776, 138664, 40634, 246116,
    83754, 12406, 77668, 13479, 232260, 175366, 259641, 4462, 252518, 235601, 194394, 41825,
    214602, 257050, 314540, 73219, 318141, 147903, 78407, 250114, 153065, 310972, 76471, 136036,
    294792, 104004, 102023, 163080]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [27238, 25272, 35869, 75895, 32765, 91141, 272318, 95806, 129787, 28322, 47127, 25929, 115935,
    8685, 104, 413, 85243, 25764, 82783, 48041, 74788, 245076, 79924, 32870, 25408, 76138, 75074,
    22191, 138180, 221588, 80221, 31665, 74600, 70090, 145268, 1131, 145422, 52729, 1362, 163302,
    129317, 80536, 155095, 224151, 70887, 75186, 116450, 54459, 40528, 137804, 96984, 107949,
    86775, 41808, 70131, 70102, 70050, 39449, 21355, 26331, 54246, 8981, 218178, 82673, 1944,
    280412, 71255, 157721, 61419, 212120, 301214, 53568, 120478, 152140, 55780, 37367, 124306,
    169103, 208539, 76285, 276747, 236076, 232183, 158452, 218572, 211975, 240602, 314540, 205223,
    318133, 301671, 139552, 204369, 307118, 191132, 320612, 140751, 328196, 185475, 134424,
    252184, 18953, 298884, 102023, 295584, 163082]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [35093, 20137, 240033, 27238, 8150, 35869, 129787, 74564, 91141, 141167, 104, 28322, 59086,
    75895, 224034, 177, 25764, 32699, 183659, 25513, 213931, 197999, 79300, 70102, 47127, 70050,
    204294, 413, 70094, 32765, 51830, 464, 36432, 74655, 231907, 31755, 166067, 39344, 52014,
    130476, 115995, 27288, 80398, 234908, 39449, 123604, 190698, 193968, 94176, 32684, 8685,
    39331, 213065, 168803, 432, 145268, 85149, 1272, 9695, 33309, 198681, 92419, 163322, 28612,
    80536, 79924, 36135, 221596, 95948, 80221, 115935, 82783, 48041, 1131, 47328, 76132, 52614,
    27712, 94468, 222693, 237497, 32870, 997, 25940, 71093, 151194, 22191, 1362, 221569, 77183,
    3152, 63076, 115890, 21355, 184087, 52806, 145606, 92528, 165704, 48465, 76126, 45966, 39600,
    151874, 91273, 212120, 301214, 85894, 111302, 25408, 224151, 245988, 217665, 27652, 21118,
    26331, 71057, 224116, 46190, 173761, 109996, 21390, 52729, 118249, 118173, 151074, 21426,
    120649, 82673, 80492, 141340, 96268, 219314, 168461, 71255, 108813, 39969, 172145, 3230,
    11648, 94626, 35921, 40528, 151565, 1857, 53568, 71893, 131592, 10198, 10664, 55780, 116526,
    26765, 96988, 230940, 97036, 34127, 172483, 158241, 167200, 120729, 119886, 62165, 313490,
    168482, 182148, 34261, 185918, 3836, 208539, 216901, 76301, 34315, 55087, 276747, 4035,
    116685, 63558, 9665, 50031, 116770, 102897, 93344, 59775, 85504, 75046, 75993, 213646, 110374,
    52489, 218178, 168774, 52823, 180795, 207373, 72408, 269259, 101709, 142527, 171958, 116450,
    54459, 40176, 154709, 120478, 101761, 152140, 154947, 27839, 124626, 219453, 23281, 147541,
    38840, 213562, 212600, 219469, 54701, 240561, 248807, 22541, 224572, 37367, 163447, 214320,
    167219, 13180, 13187, 124306, 229377, 231306, 105072, 175654, 54913, 4878, 232385, 204855,
    163665, 76285, 30398, 91674, 166224, 158604, 87019, 30494, 96535, 55373, 194426, 107680,
    208581, 108865, 4278, 158425, 97405, 186070, 232183, 218572, 287536, 51084, 269319, 12888,
    182353, 41808, 13712, 12938, 318829, 282566, 240602, 181069, 205138, 269421, 82137, 317030,
    244620, 214756, 318842, 144131, 129488, 98367, 78417, 139552, 23916, 272543, 139693, 5814,
    102244, 76379, 160004, 209258, 5973, 231615, 185373, 243057, 252019, 296663, 288335, 306077,
    27100, 89544, 283436, 217405, 114403, 258992, 157212, 243182, 7649, 149418, 273082, 38312,
    46789, 319326, 215696, 161900, 121206, 202195, 238963, 104359, 270622, 108391, 291351, 251452,
    284711, 127486, 106809, 213294, 189129, 127583, 325528, 150007, 293829, 295773, 184299, 18953]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [81882, 20090, 25272, 198468, 58939, 25390, 47303, 47085, 736, 59362, 303, 75850, 59392, 32724,
    8739, 60015, 50899, 168366, 76873, 102610, 208011, 35317, 184075, 23245, 138567, 263466,
    83757, 4349, 184627, 274256, 11589, 264052, 139466, 256363, 310688, 121288, 270791]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [75778, 25457, 49816, 47085, 32234, 20193, 25272, 20553, 69983, 70131, 20179, 33217, 75850,
    272318, 74788, 52147, 32724, 35649, 39416, 70396, 188278, 60044, 82934, 59854, 137804, 25790,
    245076, 8981, 145422, 185688, 305205, 284268, 82188, 20800, 52408, 54246, 30013, 1319, 204617,
    1645, 36653, 85618, 102610, 72534, 110678, 240995, 35323, 27867, 23245, 204772, 48894, 34297,
    107949, 141634, 206693, 223632, 256363, 95037, 228661, 294719, 44019, 311949, 44266, 180732,
    235677, 270701, 173416]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [20090, 75778, 58939, 25457, 47085, 25386, 198468, 25272, 20525, 75850, 272318, 33217, 736,
    20193, 59052, 144161, 393, 25619, 82934, 218648, 166049, 25790, 32724, 82267, 31972, 137804,
    60015, 185688, 208011, 156506, 33777, 305205, 35323, 184075, 204772, 55309, 232572, 107949,
    274256, 55543, 206693, 79759, 264052, 144777, 183933, 185475, 294740]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R10.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [81882, 20090, 75778, 198468, 25272, 25386, 69983, 47303, 47085, 49816, 25790, 116010, 75850,
    218648, 32724, 185688, 107504, 102610, 72534, 184075, 23245, 172440, 214217, 274256, 188403,
    264052, 139466, 256363, 121288, 270791, 196831]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 2, 5) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R10.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,7,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,5,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,7,5) (0,1,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,5,7) (0,1,1) R10.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,3,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,3,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,1,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,3,1) (0,1,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,1,3) (0,1,1) R10.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,1,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,7,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,5,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,7,1) (0,1,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,5,3) (0,1,1) R10.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,3,1) (0,1,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,3,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,1,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,3,5) (0,1,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,1,7) (0,1,1) R10.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,1,3) (0,1,1) R10.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,2,5) (2,1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-1,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-3,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-1,-3) (0,1,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-3,-1) (0,1,1) R10.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,-1,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-5,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-7,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-5,-7) (0,1,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-7,-5) (0,1,1) R10.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,-3,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-1,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-3,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-1,-7) (0,1,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-3,-5) (0,1,1) R10.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,-1,-3) (0,1,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-5,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-7,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-5,-3) (0,1,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-7,-1) (0,1,1) R10.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,-3,-1) (0,1,1) R10.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,2,5) (2,-1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,7,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,5,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,7,-3) (0,1,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,5,-1) (0,1,1) R10.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,3,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,3,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,1,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,3,-7) (0,1,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,1,-5) (0,1,1) R10.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,1,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,7,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,5,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,7,-7) (0,1,1) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,5,-5) (0,1,1) R10.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,3,-3) (0,1,1) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,3,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,1,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,3,-3) (0,1,1) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,1,-1) (0,1,1) R10.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,1,-1) (0,1,1) R10.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (5,2,5) (2,1,-1) (0,1,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-1,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-3,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-1,5) (0,1,1) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-3,7) (0,1,1) R10.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,-1,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-5,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-7,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-5,1) (0,1,1) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-7,3) (0,1,1) R10.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,-3,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-1,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-3,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-1,1) (0,1,1) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-3,3) (0,1,1) R10.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,-1,1) (0,1,1) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-5,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-7,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-5,5) (0,1,1) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (5,2,5) (8,-7,7) (0,1,1) R10.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R10.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (5,2,5) (4,-3,3) (0,1,1) R10.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (5,2,5) (2,-1,1) (0,1,1) R10.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (5,2,5) (1,0,0) (0,1,1) R10.union 0 :=
  done0

end Sun273568.Quad.Geo3.R10.PosX
