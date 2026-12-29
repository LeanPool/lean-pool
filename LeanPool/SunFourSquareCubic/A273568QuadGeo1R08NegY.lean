/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R08Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R08.NegY
/-- Packed bitset 0 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask0 : Nat := sunMask% [
  "ffffff2f2222a32262ffffff22a3af26222262222a7fe666ffffff22fa22faf62a2a223a333333bfbbbfff",
  "ffff3f222fabaaaa23266233bfff37ff3f33b77fbfb7bfbbbfffffffffb3b7ff77f77fffffff3fff3ffbff",
  "3f3ff7bg23/bf33bf3f73b77ff262f2f62232f322f2ff66f6faa2b2feaabaf2223bf66676fffffff3fa32f",
  "af632fa22b2f222f2faaabfffffffff233af3fa32f2267f2a22f226fa222f22632f22aa66e6f6262222222",
  "a2a766666ffffff27fa23fafeaa2a36f2ffffffafaaffffffff3ff222ffffff2a2662bafafabeaaaag12/e",
  "eefffaeaaaaaaaaaefeeeeeffffffabfaaafafeaeaaaabaaeafaaabaaafffffffffeeeebbbbbbaaaeea222",
  "2f72626f32363f32f3ff766e6f76623f33222fb7666f7ffffff22faf3fbfef32a2ff32a22f3abaafffffff",
  "f3f22f3ffffff2226f3f6f6f6ff6666f76676ff77f7feeeeff66666fffffff66667fffffffffe66fef666f",
  "ff776f66667feeeg10/6666f76e66f66ee66666f7efeeeeffffff6f66e666e6f66666f6ffffff76ee67fff",
  "ffff6fe66fef6667f777f6e6666g12/7f6666776e66777f7ffaaefaffffbbfbaeeaffaeaafeffeeffbfbbf",
  "afeaafeffeefffffffbffbbfefeeefabebafaafabffaeafffffffffafaafbaeaafaaefe2336f6a63fae233",
  "6662f36b633ffb72736262236fe767667ffffff22fe2efaf6263af7b6f23e26efbeg14/efbeaf22366e33f",
  "ff2273f2f232f622fafa22fbfa2272f62272f2affefeeffffff23ffa2fbfff22b2fb2abeffaabafaffffff",
  "f3f2f22232f22232f62g108/e2fff266222263a66f6f2fa262a2a26e632f62222af66666fffffff2ff22fa",
  "f6226a223273337feaaaafffffff7fa222633a266226622222ff27222a2f226a3f22a322a2a63e22223222",
  "3a766666ffffff2ffa32faf62a2e223f222226aaaaafffffff3f2262776e66222662bbfbfbaeebaffffbfb",
  "afefaaaaefaaaeebaaaaebfaffefeeffffffeafbaafaffaabfffbaaafbbaaaebafffffffffefeeabebaaff",
  "ffffa2f3ffa6f222a3f263aff2a2a2f6aab6fa26b3f3bbf6f666ffffffb3ff33feff22aaff72a2f223fafa",
  "ag10/222abffaaa2ff6g110/3f3f337f3bfbbfffb3ff3b33bfbb377f7f733f3bb77f7f7ffffff33fbf3fbf",
  "7f33bf3f3fbfbbbbbfbbg10/7f733fbb3b3f7ff3222f2373333332272g12/3627f2g18/36fa36faf6323a2",
  "ff2322272baaabfffffff7f66763f2a3272267633f3f22ff3222bf3622ff3a6a2fba2a6f32f33f33b7fff6",
  "6fffffff2fb22fbf73b2ff33afffffffafbafffffff3ff32ag12/"]

/-- Packed bitset 1 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask1 : Nat := sunMask% [
  "ffffffafefaaabeafbffffffaeffafaeeaaeeaeaaffffeefffffffaafbaeffffffeeeefffbfbbbbffbbfff",
  "ffffbffbbffbeeaag19/bg10/bg11/b3f7ff77f77fffffffbg42/3ff7ffffffff666fff66f3bfbeafbg13/",
  "eeabbff62bffe667g10/efffffffffa66bff672fbfaeebfffffffff773bf7fe7fffffff6f76ffafffaabfe",
  "aebffffff67ffff2f6223236a2g13/affaafffffffab76fbg18/3ff333g120/6667ff366ffffbeffbg13/6",
  "e3fb3267fffeefffffffffaafbffffffffee6ff76f7ff3bbfbffffffff3f73g17/7ffff6f66ffeefffffff",
  "ffeffeff6ff66fffffff67667fffffffffeg12/7ff6766ffeeeg10/7ff7g12/6676g20/66fffffe66f6g32",
  "/7f7g19/7f7f77f7ee66fffffffeeeffffffbbfbeeeafffffffeffefffffbbfaffaffeffeeg10/bfffffff",
  "faffbbfbffbbfffeeg11/bbfbffaag18/effeeeg13/77737e276fff77777fffffffefeaefffffffaf7f7f3",
  "ff27fffeg17/eafffffff77fffff77fag13/3fffbf376fe6ffffffffefeg19/bfefb7g10/ag11/b7fbeff6",
  "g336/aeefag13/aeffafffffffaaebg14/efffeeffffffbfffbbeeffffabffag15/effafffffff7f7ffaff",
  "ffaabfefbffffffaffffff7faf6f3f3fff7f7f6ffffffbbg10/abfff3f3f7fffffeg11/3fbfffffeg115/7",
  "ffff37ffffbbg16/77f7f7f3f3bf77f7f7ffffffbbfbffffffffbbf3f7fbfbbffbfbbg10/7f7f3ffb7ffff",
  "ff7f66ff3f7f77g18/3f67f6g18/bffabeffffffbf6ff77f7f7fbfeaffffffff7f7f7g13/77f7ffafff22a",
  "fffeaffffffe6ffefa6f32f37f33fffff66fffffffefbaeffffffaff33bg10/efffffffbfffbbg12/"]

/-- Packed bitset 2 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask2 : Nat := sunMask% [
  "g153/77g62/667fff6ff3ffbebg22/77bffe677g20/a6fbffffffffaeg11/7f3g229/7777ff77g28/b377g",
  "17/bg20/bbg10/3f7g26/7ffeg65/eg11/7ff7g12/e6f7g66/7g23/77ffffeefffffffeg11/beg13/effff",
  "ffffbffbffeg14/bffffffffbg26/bfffffag24/eg20/7fffff7f77g10/bffffffffafff7g28/afffffff7",
  "ffffff7ffag13/bfffbg15/efeg19/bfeff7g22/b7fffffeg336/aeffag13/aeffag49/ag22/afffffff7f",
  "7fffffffbaffffbffffffag12/3f7fff7f7f6ffffffbg11/abfff3g145/7ffffbfffffbg24/7f7bf7ffff7",
  "ffffffbffbffffffffbffff7g28/bfffffff7fffff3fff77g42/bffbg20/bg15/7g13/77f7ffbfff73afff",
  "eg19/b7f77fffff66fffffffffbffffffffafff7g19/bffffbg12/"]

/-- Packed bitset 3 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask3 : Nat := sunMask% [
  "ffffffefefaag12/eaffafffffffeaffafffffeeg13/affbeeeeffeg20/efffffffbag27/7ffbg17/7ff77",
  "fffffffbg54/6e7fff7ef3ffbebffffe7fffffbg10/e7bffeef7g16/7fffae7bffffffffbfbbfffffffffe",
  "f3g129/eg34/eeffeg17/eg12/eg13/eg16/777f7f77ff3fbfffbff7ff7g13/377g21/bfff3g13/bg12/7g",
  "23/6f66ffeffeff7ff7feffeg14/ef767g13/ef7f7ffff7efffffffeeg11/7ff7g12/e677f7efefeefffff",
  "fff67e7eefffeg31/ef7f6ff777g21/effffffffefffffffeffffffffbffbefefffefeefeffeefffffffaf",
  "faffeg14/bffefffffbffbg21/efbfffffaeg12/efffaefffffeg18/ea7fff777f77g13/af7f6fefff6fff",
  "fffeg21/ag13/a77fag13/affffeg14/efeg14/bffffaf6fb6ffffffebffbfffffff3fffb7fffffeg338/e",
  "fafffffffafefaaabffag32/afffag12/abfbafffffffffefffbffbaafffffff6fffff7fff3abfbfbaff3f",
  "6g13/3f7fff6f7f6ffffffbffffffefff6aafff2fffffffeg15/7bffffag117/7ffbfffffbfffffbff3fff",
  "ffbg11/7ff7g11/bffbffffffffbff3g29/bffffffff7ef7f73fff37g42/bffbfffaf7b7g12/bag15/7g12",
  "/77f7f73fff22affbeebff3bfaefbaafffffff7f73fffffeefffffffffbbfffffffaff33g10/bafffffffb",
  "fffbbg12/"]

/-- Packed bitset 4 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask4 : Nat := sunMask% [
  "ffffffffefeeg13/eg10/eaffefffffeeg17/eeeeffeg20/eg39/bg17/7fff7fffffffbg277/eg56/eg12/",
  "eg13/eg133/67g11/7g19/ef767g17/7fffffefffffffeg146/bffbefefffefeffefffefffffffaffag17/",
  "bg33/efbg23/eeg31/77ff7g17/6fefff6ffffffeg36/7ffbg13/affffeg36/ef6ff6fffffffbg10/3fffb",
  "g458/bfbfbfffbfeg13/bfffffefffeg17/efffffag262/bg67/bag38/aebffbeffffbbfeefffeg36/ag41",
  "/"]

/-- Packed bitset 5 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask5 : Nat := sunMask% [
  "ffffffefffaag12/eeffaffffffffbffbfffffeeg52/bag51/77g62/6f7fff7ff7ffbfbfffff7g17/7fffe",
  "ff7g20/ag11/bg14/7g230/777fff7g12/7ff7g13/377g52/7g25/67ffeffeff7ff7ffffeg16/767g22/7f",
  "ffffffffeg11/7ff7g12/e677ffefffefffffffff77f7g44/7f7g30/efffffffeg11/befffffeffffeffef",
  "fffffffbffbffeg14/bffffffffbffbg23/bfffffag13/efffaefffffeg19/b7ffff77ff7g19/efff7ffff",
  "ffeg21/ag13/a7ffbg13/ag19/efeg19/afeff7g22/b7fffffeg439/6fffff7fff3abfbfbfff3f6g13/3f7",
  "fff6f7f6ffffffbg11/aafff3fffffffeg16/bffffbg120/bfffffbffffffff3g17/7ff7g11/bg11/bg32/",
  "bffffffff7ef7ff3fff37g42/bffbg20/bag28/77f7ffbfff22bfffeffff7g15/7f73fffffeefffffffffb",
  "bfffffffafff3g19/bfffbbg12/"]

/-- Packed bitset 6 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask6 : Nat := sunMask% [
  "ffffffefffeeg12/eag11/bffffffffeeg81/7ffbg17/7fff7fffffffbg54/6f7fff7ff7ffbfffffff7g17",
  "/7fffeff7g20/ag26/7g186/eg12/eg30/777fff7fff7ffffffff7ff7g13/377g25/3g26/7g25/66ffeffe",
  "ff7ff7g22/eg18/7ffff7eg23/7g13/77fffffffeeffffffff7ff7fefffeg38/7f7g57/effffeg11/bffbf",
  "feg14/bg35/bg19/efffeefffffeg20/7ffff77ff7g19/efff6ffffffeg36/7ffbg18/eg14/efeg21/eff6",
  "g10/bg11/bg446/6fffff7fff7fbfbfbfff3f6g13/3f7fff6f7f6g17/6fafff2g253/effff3fff37g52/b7",
  "g12/bag15/7g12/77f7ff3fff2ebffbeffff7ffbffbbbfffffff7f73g16/bbfffffffafff3g11/ag11/bbg",
  "12/"]

/-- Packed bitset 7 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask7 : Nat := sunMask% [
  "g109/48020fffffff48030fffffff0802ffc8facf4c0f8f5d46cf28067fffffffff4e4g19/39335f88ff9f",
  "88ca8f6c464640ff0ffffff75g11/2af3fe88ff8644f3065ff74600ffdeafff8f4fff4f19f3f680f30ffff",
  "ffffdfbd600ff1e88fb8e00f3ff53175ffffffef2034ffffffe0203fefbcadffffffed6664e82265eaf8ac",
  "f4fff4f93135eaf824fffffff13135fffffff8acacffffff6fff21g18/60ff2fe8ffadfaff2377ff6f66ff",
  "67eaffabf4ffe573ffb96cff65ffffff73ff37f0fff1ecffa968ff3f77f333ffffff75f139ffffff71ff3f",
  "fff9b97ff1b175f5757ff175fbf9b9f5f5f571f331g12/73f3377ff1f5f9ffb975ff317408f8fffffffc08",
  "f8ffffffe88bffe889f8704ff8654cfc6088ffeafffaf4fcfc7119f96808f8ffffff7119fdf108f9e98cf8",
  "680ff8644120g18/62632fffffff604120ffffff6051e5faf9a8f7f5e4715135g13/9dbbd624ff1e8cdac6",
  "041a0fd99ffffffffec88bfffffffebafeff889afeaefeffdccefe88ceffffffffcfceff9d9ffe888affff",
  "ffffd99bffbbbffe88fafef88af6602f0ffffff6f0030ffffff6a00affa8aa8e262a27f4664620465eaf8f",
  "8f7f5f57311316e0024fffffffb1f3562fff1ea8caa6204287e802fffffff74883fffffff70803ffa89eff",
  "fffff7dc46f7f806ffbf9bff5f5ff71913g13/71913f7080fff88daf70842f7400a0g18/7021aff889a971",
  "51b9f766e6f988edfaf8a8f4f4ff7371b5f810f0ffffff7111b57454f5f88cac7222a2g108/6f1429fffff",
  "fff0031ffffff62022fea88f9e8c8a9f5557f6f0065eaf8aff4f4fd733333680029ffffff711535ef98f9e",
  "a8cf9654475751531ffffffff0431g12/ef8caf795531654564610465eeffacffffff711531680620fffff",
  "f7515356024f1ffffff622622ecc0fffffffffcc8b8ffffffe8c9afe8d8b8ec4020edc4f4f95175eaf8b9f",
  "cf4e4f95f39fbf131fffffff9f135e840f9g12/7444f4fffffff404f0fffffff0f02ff89aaff27222f5446",
  "470007dfafaaaffffff733f33780020ffffff7111357222f3f89ca8700f30ef9fe8ffffffec8fb8ffffffe",
  "88fafe88ff8f8cfafedcfeeef8fefeaffa9ffffecf99ff9e8ffa8fffffffddfbde88fffe88fa8e88fa8ef8",
  "abfffffffef8abfffffff6f02bfefdebfffffffef47f46f46f5effafafffff47f13b1g14/9fbf6f46f5ef8",
  "eb86f02b06cf4e4ffffff6fff74fffffffcf02fefffaf6cf1246dfc666cf06deef8a9fffcef7df1316cf22",
  "0g12/6ef3ffecfca8ffffff"]

/-- Packed bitset 8 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask8 : Nat := sunMask% [
  "g109/48020fffffff48030fffffff0802ffc8facf4c0f8f5d46cf28067fffffffff4e4g19/39335f88ff9f",
  "88ca8f6c464640ff0ffffff75g11/2af3fe88ff8644f3065ff74600ffdeafff8f4fff4719f3f680f30ffff",
  "ffffdfbd600ff1e88fb8e00f3ff53175ffffffef2034ffffffe0203fefbcadffffffed6664e82265eaf8ac",
  "f4fff4f93135eaf824fffffff13135fffffff8acacffffff6fff21g18/60ff2fe8ffadfaff2377ff6f66ff",
  "67eaffabf4ffe573ffb96cff65ffffff73ff37f0fff1ecffa968ff3f77f333ffffff75f139ffffff71ff3f",
  "fff9b97ff1b175f5757ff175fbf9b9f5f5f571f331g12/73f3377ff1f5f9ffb975ff317408f8fffffffc08",
  "f8ffffffe88bffe889f8704ff8654cfc6088ffeafffaf4fcfc7119f96808f8ffffff7119fdf108f9e98cf8",
  "680ff8644120g18/62632fffffff604120ffffff6051e5faf9a8f7f5e4715135g13/9dbbd624ff1e8cdac6",
  "041a0fd99ffffffffec88bfffffffebafeff889afeaefeffdccefe88ceffffffffcfceff9d9ffe888affff",
  "ffffd99bffbbbffe88fafef88af6602f0ffffff6f0030ffffff6a00affa8aa86262a27f4664620465eaf8f",
  "8f7f5f57311316e0024fffffffb1f3562fff1ea8caa6204287e802fffffff74883fffffff70803ffa89eff",
  "fffff7dc46f7f806ffbf9bff5f5ff71913g13/71913f7080fff88daf70842f7400a0g18/7021aff889a971",
  "51b9f766e6f988edfaf8a8f4f4ff7371b5f810f0ffffff7111b57454f5f88cac7222a2g108/6f1429fffff",
  "fff0031ffffff62022fea88f9e8c8a9f5557f6f0065eaf8aff4f4fd733333680029ffffff711535ef98f9e",
  "a8cf9654475751531ffffffff0431g12/ef8caf795531654564610465eeffacffffff711531680620fffff",
  "f7515356024f1ffffff622622ecc0fffffffffcc8b8ffffffe8c9afe8d8b8ec4020edc4f4f95175eaf8b9f",
  "cf4e4f95f39fbf131fffffff9f135e840f9g12/7444f4fffffff404f0fffffff0f02ff89aaf72722275446",
  "470007dfafaaaffffff733f33780020ffffff7111357222f3f89ca8700f30ef9fe8ffffffec8fb8ffffffe",
  "88fafe88ff8f8cfafedcfeeef8fefeaffa9ffffecf99ff9e8ffa8fffffffddfbde88fffe88fa8e88fa8ef8",
  "abfffffffef8abfffffff6f02bfefdebfffffff6f47f46f46f5effafafffff47f13b1g14/9fbf6f46f5ef8",
  "eb86f02b06cf4e4ffffff6fff74fffffffcf02fefffaf6cf1246dfc666cf06deef8a9fffcef7df1316cf22",
  "0g12/6ef3ffecfca8ffffff"]

/-- Packed bitset 9 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask9 : Nat := sunMask% [
  "g109/ddg10/59fbg14/d9ffffdddfff5d5fdff97f7g31/b9f37ffdg15/6cg10/75g16/e89ff9ecdfbfedff",
  "f5ff1ffdeafffdfffffff19f3f6f1f31ffffffffdfbffffffbecfffdffffffff7g27/effeg17/3f7ebffaf",
  "fffffffbfbbg14/bfbbg10/eaeg114/7fff7ffffffff7ff3bg15/9f9fff9ff75f5f5fff1f5fff9bg25/7bf",
  "3377ff5f7f9fff9fffffffddg11/98f8g12/ebfff8f9dfffefdcfdffdfffeffffefffffffdddfde9f8ffff",
  "fffff9b9ffffddfbg12/effd7g32/dfdg11/5f5g13/7ff77g13/dfffffffff7eeg11/dfdffffffffeefabg",
  "14/999bfeaffeffddfefff9dg15/9ddfff999bffffffffd99bfffffffe89fag19/ef3732g13/bbbbbeefba",
  "fff77f7ff37f7g13/333fbefb327fffffffbffbfffffffeabfaaffffff7ffcffffffff76feg15/a99effff",
  "ffffdfcefff91g14/7f91bg15/dfffffd5fff89dafffffff7c5ceg26/999f9fdd9bff77ee6ffb9fffffaae",
  "fffffff3ffb5f899f9ffffff7b1db77f5df7f8bcacg222/7d5dg10/54b1g19/9ddbf6d55e4ff35f7ffffec",
  "ffffff7d55f56c56e5ffffff7d55b77f7ffbg13/ddefffffffffddaf8g12/e9dafceddag14/ebfafdg13/b",
  "f7f1fffffffdf7ffff57g15/c5cfffffffffd55f5g13/ddffffeffeffd54e4ff5dfdfefeefffffffff7f77",
  "fe7e67fffffffd557ffffffffeffeeffffffefffefffffffedfffcg13/dfffff8ffafedffeeffffffeaffb",
  "g13/e8ffag11/bfffffffe8ffaeffffffffdg11/9bbg13/efdeffffffffef5fffffffffeffafeffffffff1",
  "3f9g14/9fbfff5ff7fffeb8fffffffcfceg12/4g16/effef9fffdfce6fff3fdfef8edfffffffdf1f9fff3f",
  "1g15/7fffcfce8ffffff"]

/-- Packed bitset 10 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask10 : Nat := sunMask% [
  "g151/7f7g42/bg50/bbffbffffbffffff7g26/bfbbg10/bffffffbg14/7g27/eg24/bffag29/bg11/eg115",
  "/7fff7g12/bg15/bfbg21/bbg29/bf7ffff7fbfffbg21/bg15/bfffeg23/eg13/bfbg32/eg70/7g23/7eg2",
  "6/bg15/bbbbffag35/bbbbg10/bbg11/ag21/bffbg14/bfbbeeffafff77f7g21/7ffffbfag11/bfffffffe",
  "fbfaaffffff7g30/bbg64/bbfffffffff7f7g29/bg11/7ffeg11/eg14/bg15/7ffff7ffbffeg259/bg20/e",
  "eg12/eeffeg11/bg36/bg15/bfffffbg33/bg19/7g159/bffbg14/bg20/bg11/bffffffffbffbg21/bbg28",
  "/7g12/bfeffffffff7g19/bffffff7ffffbag10/eg12/eg16/effffbfffffff6fffffffffbg11/7g23/7g1",
  "4/"]

/-- Packed bitset 11 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask11 : Nat := sunMask% [
  "g193/bbfbg51/bffbg11/7fffffffbg20/bbg10/bg21/7g52/bffbg26/bffbg11/bg115/7fff7g11/3bg15",
  "/bfbg11/7fffffffffbbg31/7ffff7fbfffbg20/bg22/bg35/bfbg103/7g52/bg15/bfbffbg49/bbffffff",
  "ffbbfbg21/bffbg14/bbfbfffbg34/bbg21/bbffbg38/bbg63/bbfbfffffff7f7g87/7f7ff7g265/bffbg4",
  "7/bg36/bg15/bg39/bg179/bffbg14/bffbg14/bffbg11/bffffffffbffbg21/bfbg27/7g23/7g17/bfbff",
  "f7ff7ffffbbg45/bfffffff7fffffffffbg17/bg32/"]

/-- Packed bitset 12 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask12 : Nat := sunMask% [
  "g146/ddfffdddffffbff7g32/9fbg50/d9ff9g11/dfffffdfffffdffffffffdf7fffdffdg10/bffffffffd",
  "g12/7g30/eg24/eg40/eeg131/3bg15/9f9fff9fff5fdf5fff9fdg39/df7g13/ddg11/99g19/dffffffffd",
  "dffffdg24/dfffffffffdbdfffffdfbg15/d7g32/dfdg30/7g14/dg25/dfffffffffefabg15/99fffeffff",
  "ffdfffff9dg16/ddg17/dbffffffffeg24/bffbg14/bbfbfefbg57/ebg22/eg17/effeg62/cbfeg11/eg27",
  "/9ff9fddfbfffffffffbfffffffaeg11/5ffdffdg10/bffffffffcffeg225/7dg10/7cf5g21/dfffffdf4f",
  "f3dfffffffcfffffffffdf5fffefdfffffffffdg23/eg13/bg15/afffffeg69/cfcfffffffffdfdf5g25/d",
  "fdf4fffdfffefeeg11/77fefeeffffffffdfdfffffffffeffeg20/dfffdg19/dffbffdg14/bg38/dg25/bb",
  "g16/eg23/bfeg28/bffffff7fffefffffffffcfceg29/effef9fffdfcf6fffbfdffffedfffffffffdfdfff",
  "ffdg19/cfcefffffff"]

/-- Packed bitset 13 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask13 : Nat := sunMask% [
  "g122/bg94/eg11/7g41/eg11/7ffffff7f77g10/bffffffbg14/7g52/bffag29/bg11/eg203/77fffff7g1",
  "24/7g62/7ff7g50/efbg21/bg49/bbg11/bg21/3ff2g21/bbfff7ff7g19/7ffffffff77g10/bffffffffbb",
  "fbg104/bbfag46/bg17/bfeg29/7ffffffffbg262/bg21/eg13/eg21/bg29/ag39/bg19/7g175/bffbffff",
  "feffffffffag20/eg20/bffag22/bg41/bfeg28/bffffff7ffffbg11/eg12/6g21/bffffffe6fffffffeff",
  "eg18/7g30/"]

/-- Packed bitset 14 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask14 : Nat := sunMask% [
  "g147/9fcfdfffffff767g10/eg20/3f335fffffffbffbffefdeg32/d9ff9fffffff5ff75fffffffbfffdfd",
  "ffffffdf7fffdffbg10/bdff7ffffddfffff9g35/beag15/baefffffaeg28/bg10/eag131/3bg15/df9fff",
  "9bdf5ff75fff175fbf9b9fdf5fffffff5g21/5fffbffbffdfffffeg11/e8g16/a8dfffacfffffcfffffccf",
  "ffafffffffcfffffffffbf9fffffffffbb9ffffecfffb9efffedffffffdg53/dfffffdffffff75g31/dfdf",
  "fffddg10/8g16/a8deffeefffffcfffff8ceffffffffefcffffddg16/99ffffbffffa9fffff98eg15/9ffb",
  "g13/bdff9ffffffffdfffff9dfdfffffffffdffffdffdff99g21/b9dg10/eceffffffffcdg16/abfeg15/d",
  "ceg15/ddg22/acfff89daffddcfffcffeg26/88ff9f9dfbdffffffffafeffaffaaffffffff7ff7f99ffbff",
  "fffff11fb5ff7ffff8ffaffbafag231/6fbbg14/eeefffffbdffeff5ff26efffffecfffffffff7f5ffffbb",
  "fffffffff7b7ff77g28/efbbg13/bffbffeeeafffffffff7377fefffffef6effffffffbfbbffffffffbf73",
  "7ffeeg15/dddg10/0ff2g19/afaaefd4f77ff007ffbffabffffffff7f77fbfbbbfffffffb1577fffffffaf",
  "eag20/d8ffeg19/ccfaffdcg10/affafffffeffffffff9ffbffffffffdffbfffaffff8dfeff89fag15/9fb",
  "g15/deg10/cfffff66f7fffffaffffffffd7fdg14/9fbfff6fffffdebfff8fbffcfceg29/effef9fcfffff",
  "7fffbfdfefaebfffceffff5fdfdfbg17/7fffcfcefffffff"]

/-- Packed bitset 15 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask15 : Nat := sunMask% [
  "g147/9fffdfffffff77g32/bffbffffffffbffbg38/d9ff9fffffffdfff5fffffffbg12/df7fffdffbg10/",
  "bffffffffddg41/bfbg23/bg29/bg11/bg131/bbg15/df9fff9fffdfffdfffdfdfbf9bg34/dfffbffbg21/",
  "9g17/9dfffbdg12/dfffbg17/bf9g17/dfffb9g79/75g39/dg28/9g11/dfffffddg17/dg16/99ffffbffff",
  "b9g23/9ffbg14/dff9ffffffffdfffffddfdg14/dfffff99g21/b9g12/dg46/ddg16/ddg23/dfffdffbfff",
  "fffffdg29/ddffdfddg32/7fddg11/dg253/bbg22/bffffff5ff77fffffffdfffffffff7f5g16/bfff7g32",
  "/bg32/7ff7g31/bg23/dddg10/5ff7g26/7ff7ff5d7g15/7f77g14/ddg33/d9g22/ddfbffddg28/9ffbg11",
  "/bfffbffff9dg23/9fbg15/dg11/dg23/d7fdg14/9fbfff7fffffdfbffffffffdfdg35/9fffffff7fffffd",
  "fffbg11/7fffffbg17/7fffffdffffffff"]

/-- Packed bitset 16 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask16 : Nat := sunMask% [
  "g160/7g32/3ff37fffffffbffbg347/bbg17/9fffffdfffffdfffffdfffffffdfffffffffdg28/bg80/bg1",
  "1/bg93/5g133/bg27/bg17/bg17/dg67/dg165/7g268/bbg23/dg17/dg11/5g16/bg72/7g31/bfff7g19/d",
  "g15/3g25/dff77ffff7g17/77fbffbffffffffbff77fffffffbffbg20/dg23/dfffffdg29/9g23/9g63/7g",
  "101/7g60/"]

/-- Packed bitset 17 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask17 : Nat := sunMask% [
  "g149/eg11/7g31/7ff37g53/dg11/dg13/dg26/bffffffffdg69/eg172/bg18/9fffffdfdfffdfffbfdfff",
  "ffffdfffffffffdg31/dg79/bg102/75g31/dg165/dg67/eg89/dfffffcg33/9fdfffdg29/7fffffbg287/",
  "dg17/dg11/5g17/7g34/bg17/bg16/bfffefffffeg13/bbg11/37g19/dg15/6g19/efffefdfffffffbg19/",
  "7g49/dfffeg19/cfffffdg29/dffbg20/cg63/7g55/dg39/dfffff7fffbfdg21/bg21/dg10/"]

/-- Packed bitset 18 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask18 : Nat := sunMask% [
  "g147/dfffdfffffffff7g31/7ff37g49/d9ff9g11/dg11/dfdffffffdf7fffdg13/bffffffffddg42/eg17",
  "/effffffeg40/eeg131/3bg15/df9fff9fdf5fff5fff9fdfffffffdfdg29/dg28/9g17/9dffffdg11/ddg1",
  "1/dg11/dg10/bdfffffdg17/dg66/7g39/ddg27/e9defffffffffdfffff9cfffffffffefcffffddg17/dff",
  "fffffffe9g23/9g29/dfffff9dfdfffffffffdffffdffdffddg22/9dg21/eg17/effeg15/dg46/cbfeffff",
  "ffffcffeg26/d9ff9fddfbfffffffffbfffffffeeg11/7fddg13/bffffffffdg243/bg15/efffffffdffff",
  "f5ff3efffffffcg11/5g53/bg21/eg11/bg11/eg25/7fffeg15/dddg10/5ff7g19/efffefd5ff7ff5cg16/",
  "7f77g14/5d7g32/dg23/dffbffdg29/dg23/dg26/bg16/eg17/ef7fffffeg28/bg10/efffffffffcfceg29",
  "/effef9fcfffff7fffbfdfeffeg14/dg23/cfcefffffff"]

/-- Packed bitset 19 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask19 : Nat := sunMask% [
  "g111/dfdg33/dfffffdfffffff7g35/dfffffffffdfffffd7g33/9ff8ffdffcfffffdff1ffdfffffcfffff",
  "fffdf7fff7f76ffffffffdfbdfffffdff9g42/eg17/effffffeeffffffff7f77g27/eeg11/bbg29/dffffa",
  "g17/eg12/dffffeg18/dffffefffffbg17/3g16/9f9fff9fdfffdf5fff9fdfffffffffdfffffff5g17/7ff",
  "f9f5g10/bg34/bg17/dg11/dg29/dg17/9b9g44/5ff5g14/5d75g14/dfbdfffff1ffddffff5bbfffddg10/",
  "bfbg15/99g10/ddefff9cg11/cefffddg18/bfffffffff9fffff98afffdff9ffffffff9ffdg23/effdffff",
  "f9dfdfffffffffdffffdffdg26/9dg10/dg47/dg49/efffdfffffffedg26/9ff9ffdfb9ffffffffbffdfff",
  "fecffffffff7ff7g16/bdfffffdffffffffbfag220/dfdg11/5g14/bcfffffdf9ff7df5ff7cfffffffcfff",
  "ffffffdf5ff7ff6ffffffff7ff5fffff1g15/bg12/bg22/eeg10/bg11/eg12/77g10/37fffafbg15/dfdff",
  "ffffff7ffcg21/bbbff7dedff39ffffffefffffffff7f7fff7f6effffffff3f3g33/9ffcg20/dfafffdfef",
  "ff9fffffffefffffffffdfffffffeeg20/9feg23/bg16/eg13/dfffef7fffffeg28/bffffff5fffeg11/ce",
  "dg33/9acfffee7fffbfdffffedfffffffffdfdffffeg16/bfffffcefffffff"]

/-- Packed bitset 20 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask20 : Nat := sunMask% [
  "g111/dg41/dfffffff7g51/dg34/9ff9g11/dfffffdfffffdffffffffdf7g17/bfffffffff9g42/eg17/ef",
  "fffffeg40/eeg148/9f9fff9fdfffdf5fff9fdg39/9g107/dg17/9bg65/7g34/bbfffddg12/bg15/99g10/",
  "ddefff9cg16/ddg18/bfffffffff9fffff98ag15/9g26/effdg23/dffdg26/9dg10/dg101/dfffffffeg27",
  "/9ff9ffdff9ffffffffbfffffffeeffffffff7ff7g32/bfeg250/efffffff9ff7ff5ff7efffffffcg11/5f",
  "ffff7ffffffff7ff7fffffbg15/bg35/eg11/bg25/7g11/7fffag17/dg35/bbffffdedfff9ffffffeg11/7",
  "fffff7g11/7g33/dg23/dfafffdfeg11/eg39/dfeg23/bg16/eg17/ef7g34/bg22/ceg34/9fcffffe7fffb",
  "fdffffeg10/dfdg21/bfffffcefffffff"]

/-- Packed bitset 21 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask21 : Nat := sunMask% [
  "g161/7g52/7g33/9ffdg11/dg20/dg19/bffffffdff9g42/eg17/effffffeeg40/eg131/3g16/bfdfffffd",
  "fffffdfffbfdg17/5g21/bfdg45/bg144/75g38/dg11/bg29/dfefff9eg16/dg35/9fefffdg11/dg29/dff",
  "ffffffdg14/dffdg86/dg53/dfffffffeg27/9ffdffdffdffffffffbg20/7g23/dg10/eg234/7g15/effff",
  "fffdfffff5fffefffffffcg11/5g17/7fffff9g15/bg12/bg34/bg36/37g35/eg32/bbg34/bg35/9ffeg20",
  "/dfffffdg23/dg29/dg56/dfffef7g41/dfffeg49/dfffff7fffbfdg39/bg14/"]

/-- Packed bitset 22 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask22 : Nat := sunMask% [
  "g248/dffdg14/dffdfffffdffffffffdg19/bffffffdffdg42/eg17/effffffeeg40/eg148/bfdfffbfdff",
  "fffdfffbfdg17/5g21/bfdg10/bg34/bg124/dg19/7g33/dbbfffdg11/bfbg27/dfefff9eg16/dg19/bg15",
  "/9fafffdg11/dg29/dg23/dffdg26/dg11/dg101/dfffffffeg27/9ffdffdff9ffffffffbffdfffffdg35/",
  "dffffffffbfeg249/befffffff9fffffffffefffffffcg11/dg23/9g15/bg12/bg34/bg24/77g10/37ffff",
  "fbg62/bbg34/bg35/dg23/dfbfffffefffdg17/dg55/bg30/dfffef7g34/bffffffdfffeg47/bbdfffff7f",
  "ffbfdg39/bg14/"]

/-- Packed bitset 23 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask23 : Nat := sunMask% [
  "g248/dff9ffdffdffffffff5ffdfffffcffffffffdf7fff7f77ffffffffdfbdfffffdffdg42/eg17/effff",
  "ffeg41/eg11/bbg34/bg17/eg12/dffffeg23/efffffbg34/9f9fffdfdfffdf5fffdfdg39/9f7g124/bg45",
  "/5g17/7f7g15/dfbfffffffffddffff5bbfffddg12/bg15/d9g10/ddefffdcg16/ddg18/bg15/d8afffdff",
  "9ffffffffdg29/dg23/dffdg26/ddg10/dg101/dfffffffedg26/9ff9ffdfb9ffffffffbffdffffecfffff",
  "fff7g26/dffffffffbfag220/dfdg27/cfffffdf9ff7ff7fffcfffffffcfffffffffdf5ff7ff6ffffffff7",
  "ff7fffff3g15/bg72/77g10/77fffbg17/dg36/bffffdeg11/eg11/7fffff6g11/3g33/dg23/dfbfffdfff",
  "ffdfffffffeg17/eeg46/bg34/ef7g34/bffffff5g15/cfdg33/dfdfffee7fffffdffffedfffffffffdfdg",
  "21/bfffffeefffffff"]

/-- Packed bitset 24 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask24 : Nat := sunMask% [
  "g221/1g32/dffdfffffdff1ffdfffffdffffffffdf7fff5f75ffffffffdfbdfffff9ff9fbg10/dg47/efdf",
  "ffdeg10/dfdffff6fffffffff7d77fffffffffceg11/33g52/eg12/dffff65g10/37fffff1ffffafffffbg",
  "40/dfdfffdf5fff9fdg34/77fff9f5g124/3g34/dg11/9g18/7g16/bbg10/dbffffbbfffddg10/bag28/dc",
  "ffff9cg16/ddg17/9bg11/bfff99bfff5bf5ffffffff1g25/b6ff5g23/5d7dff5d74ffffffff1f35fffff9",
  "ff9dbfffffffffdg55/bg41/afffdfffffdfedg32/dfb9ffffffff9fffffffa8ffffffff7ffdffdff5ffff",
  "ffff5fb5fffffdff9fafffbfbg219/7df1ffffffff3cg23/df1ff7df4ff3cf5fffffcffffffff7df5ff7ff",
  "6ffffffff7df5fffff3ffffffff3ffffff8g10/dbg22/dcf6ffdcf4ffd9fdfff9f9g15/df5g15/9g17/cg1",
  "1/cg24/3ffffceffff8ffffffag11/7fffff6g10/93ffffbfffffcafffffbg15/dfbg21/dfafffdfefffdf",
  "ffffffag17/eeg11/dg10/afffffbfffffbg10/bbg30/6fffef5fffbfag28/bffffff5ffffbg10/cedg33/",
  "d75fffce6fffafdffffedfffffffffd7dffff75g15/bfffffcefffffff"]

/-- Packed bitset 25 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask25 : Nat := sunMask% [
  "g221/7g32/dg11/1g17/dfffff5f77ffffffffdfbffffffbffdg67/eg40/eeg11/77g52/eg12/dffff65g1",
  "0/77fffff1ffffag46/dfdfffdf5fff9fdg34/77fff9f7g124/3g34/dg11/bg18/7g16/bbg10/dbfffffff",
  "ffddg11/ag28/dcffff9dg16/ddg17/9bg11/bg21/3g25/bfff7g29/7f76ffffffff3f37ffffffffbfbfff",
  "ffffffdg97/ag11/eg35/bbffffffffbfffffffaeg17/7g10/bfffffffffbg227/7df5ffffffff7cg23/df",
  "dff7dffff3df5fffffeffffffff7ffdff7g11/7df5fffffbg15/bg11/bg31/6fffffffffbg35/bg17/cg11",
  "/eg24/bffffceffff9ffffffag11/7fffff6g10/9bffffbfffffdag21/dfbg21/dfbfffdfefffdg25/eeg2",
  "2/ag11/bg10/bbg30/6fffff5fffbfeg28/bffffff5g15/eeg40/ee6fffbffffffeg11/7fffff77g15/bg1",
  "4/"]

/-- Packed bitset 26 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask26 : Nat := sunMask% [
  "g254/dffdfffffdff1ffdfffffdffffffffdf7fff7f75ffffffffdfbffffffdffdg67/eg40/eeg154/dfdf",
  "ffdf5fff9fdg35/7fff9f5g124/3g65/7g17/bg10/dfffffbbfffddg11/bg28/ddffff9dg16/ddg18/bg15",
  "/99bg15/9g25/beffdg23/dffdfffdfcg20/9dg10/dg55/bg41/efffdfffffffeg33/dfbbffffffffbffff",
  "fffaag11/dfffffdg10/b7fffffdffffffffbfbg219/7dg10/7dg23/df9ff7df5ff3dfffffffcfffffffff",
  "df5ff7ff6ffffffff7ff7fffffbg15/ag11/bg23/eg11/bg25/7g15/bg17/cg11/dg24/bffffdeffff9fff",
  "fffag11/7fffff6g11/7g33/dg23/dfafffdfefffdfffffffbg17/eeg22/eg23/bg36/7fffffag28/bffff",
  "ff5g15/cg35/dfdfffce7fffbfdffffedfffffffffdfdg21/bfffffcefffffff"]

/-- Packed bitset 27 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask27 : Nat := sunMask% [
  "g254/dg11/5g17/df7fff7f77ffffffffdfbffffffbffdg67/eg53/bbg52/eg12/dffffedg17/dffffefff",
  "ffbg40/dfdfffdf5fffdfdg35/7fff9f7g124/3g65/7g17/bg16/bbfffddg11/bg28/ddffffddg16/ddg18",
  "/bg15/d9bfff5ff5ffffffff5g25/bfff5g23/5f7dg26/ddg10/dg55/bg41/efffdfffffffeg35/bbfffff",
  "fffbfffffffaeg17/7g10/bg15/bfbg219/7df5ffffffff3dg23/df9ff7ffffffdfffffffcfffffffffdf5",
  "ff7ff6ffffffff7ff5fffff3ffffffff3ffffffbg11/bg77/bg17/cg36/bffffdeg11/ag11/7fffff6g11/",
  "3g10/dg22/dg23/dfbfffdfefffdfffffffag17/eeg22/eg23/bg42/eg28/bffffff5g15/eg41/ee7g22/7",
  "fffff7g16/bfffffeefffffff"]

/-- Packed bitset 28 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask28 : Nat := sunMask% [
  "g221/bg70/7g11/bffffffbffffbg60/dffffeg10/dfdffff6g12/7g22/33g52/eg12/dffff65g10/77fff",
  "ff1ffffafffffbg52/dfdg35/7fffbf7g124/bg65/7g17/bg10/dbffffbffffdg12/ag34/ddg16/ddg18/b",
  "g11/bffff9bg15/5g25/b7g26/5d7dff7f74ffffffff5f37ffffffffddbfffffffffdg97/afffdfffffffe",
  "g35/bfffffffffbfffffffag29/bfffffffffbfffffbfbg219/7ff5ffffffff3cg25/bfffffffffdf5g14/",
  "7dfdff7ff6ffffffff7ff5fffff3ffffffff3ffffffbg11/bg25/7g51/bg17/eg11/eg24/3g17/ag11/7ff",
  "fff7g11/3ffffbfffffcag21/dfbg21/dfbfffffffffdg25/eeg11/dg10/ag11/bg10/bbg36/dg34/bffff",
  "ff5g15/eeg65/7fffff7g16/bg14/"]

/-- Packed bitset 29 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask29 : Nat := sunMask% [
  "22222626ff22eeeeeeff2fffaaaaaaffffff62f622a3fe26ffffffaaafeag12/7333336f6226232b32fff7",
  "772a2a22fffffffa2f72fffff2fabffefffff6fbbffbfffffffe6f7afe7776fffffffaaffafffffffae773",
  "ffff72fa6776g10/7bfa27f7ffffff62a23266ff23eaaaabff66faeaaaaaffffff6226a26a262fffffffea",
  "abaafffffff227b366222262222fef63227ff733662222ffffff22722226ffaaaaeeaaff72ffaaeeaaffff",
  "ff337733g13/aebaeffffffa263f36262a6ffffff33773f3ff33b226262ffffff6f627266ff22ffffffff7",
  "3f3eaeaaeg12/62f726ffffffefefeeffffffe26333676666ffffff636322fff733636322ffffff2622222",
  "6ffa2fffffffff2f2aeaaaaffffff3337b3aaaeaeffffffaffbaag12/62222222a2262367323ffb33222f6",
  "2g12/27ff22abeabaff22f2abfaaag12/236666ffffffefefeeffffffa32b3bf3622223223f23232a3ff33",
  "33f3333ffffffa22722efff22aaabffff23f3bbbbbbffffffaf372g14/aabaaffffffa22f33f2ff23bbb33",
  "7ababaabfff33a22322ffffff62a2af6fffefaaaaafffa2ffeeefefffffff62afaf32a6ffffffffaaabaff",
  "fffffa2a3bf62a2af33b3ff2fa3af3fffbf66f2ag13/eeffaaeaaaaaff22f6fbbbbbffffff622e266f2627",
  "fffffffaabaafffffff2f3336623226ff2266327227ff333eaaaabffffff2faff3afff23eeefefffaff3ae",
  "efabg12/22af2ffffffffeefefffffffafff33ffffff66af37abaf23ffff3322bf33ffffff3f22a636ffaf",
  "feeeeeff66ffbaaafeffffff3737b7f227a6fffffffeabaeffffffff67f772bba63262a63323a63ff3b732",
  "22eg116/affeffeffaafaffaafffffafafffafffffffaffaafaffaefffffffbffaafffffffafffffaffaff",
  "affaefbffaaffffbbfaffaaffffffbbbbbbaeffaaffffffffbafaaafaafffffffaaaebebbbfbfffffffefe",
  "feeffffffaaabbbeaaaafaaaaaeababaebfffbbg12/32222267fff2aaabaaff22f6aaaaaafffffff226222",
  "22766ffffffaaabbaffffffa2333362f622f26227ffffff3ff33f222222g115/233623fffa2bbbfabff33f",
  "2bafbaaffffff323726323f26ffffffbabffaffffffb6f3337f3b2a3b33b7373322ffffffbaf326ffffff3",
  "23f2637ff37bbfaaeff3af7bbbbbfffffff3236f6323726ffffffbabbaeffffffba3337ffffff3236e6fbb",
  "3267ff777g12/67f766b6ff22aaffaafff7ffbbfbbbffffff33f7332af726ffffffaafbaaffffffaff33b7",
  "3f3372ff72623f322bfffbbg12/"]

/-- Packed bitset 30 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask30 : Nat := sunMask% [
  "ffffff67ff6g13/eaffabffffff73ff3ff7ff66g25/b7f3b7f7f3f6ffff2ffff7f7f7f33fffffffeeg10/b",
  "g11/bg17/ef77g21/ef7ffffffffaf77g11/7g14/6e7fff6ff7ffbebfbff67fefffbfaffffffff77fffe67",
  "7g20/a6ff3feeffafe677ffffff2ffff7ff77777g116/6ffefeg66/6f76ffffffefff76ffff7fff7f77fff",
  "ffff777f7f7g15/3g13/377g33/b7f33g10/73fffff3f7ff73g12/6fff6fffeffeff7ff7efffeg15/eg21/",
  "ef7f7fff6f6767677f6fff6e7ffff7g13/777ffefffafbbfbffff73f3bbffbbffffffff773g16/bbffffff",
  "fab7f3ffaff23fbf33fbffffabfffbbbffbbbfffffff6ffefffffefffffffffeffffeffeffffffff3ffbff",
  "6eg13/bffffffffbffbfffffbff3g14/bff7ffbg13/efffaffffffeg18/737fff7f7f77fffffffffbbffff",
  "ffffafff7fe7f266ff3ff7fff77fffffffffbbfffffff7ffff7afffbfffffffffefffag17/7fefeg19/aff",
  "ff7ffffff67ffbfafffffffffb777fff7fffffffff7g23/bg11/7fffff7g11/bg23/7g17/7g332/76ffff7",
  "7ffffbbebfbffe7f6g13/3f7ff76f776ffffffbffbffffffffaafff3faff7ff6ef7fffffff7fff7f37fff3",
  "g116/77f7bfffbffffffbff73f3ffffbbffffff7f773f7f7f77ffffffbg11/bffff3ff7f3bff77ff3ffff3",
  "fffffffff337ffffff76fff637ff3fbbfbfefffbfffbfbbfffffff73f7g14/bffbg20/baffffffff767fff",
  "f7g12/77f7ffbeff3fbffffafff7ffbffbbbffffff77f73ffff776ffffffbffbbfffffffafff7fffff372f",
  "f73f2fff72bfffbbg12/"]

/-- Packed bitset 31 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask31 : Nat := sunMask% [
  "ffffffe7ff6g13/eaffabfffffff7ff3ff7ff67g46/7fffffbbffffffffeg40/ef77g21/ef7ffffffffeff",
  "7g11/7g14/6f7fff7ff7g10/7fffffbg11/7g27/ag14/7g11/7ff7f77g209/7fffff77fffffff777f7f7g1",
  "5/7g13/377g55/3g22/6fffeffffffff7ffffeg41/7fffffffffef7g12/7g13/777ffefffafffffffff73f",
  "7bbffbg28/bbfffffffbf7f3ffffffffbff3fffffffbfffbfbffbbffffffff7g18/efffffffeffffffff3f",
  "fbff7g14/bffffffffbffbg23/bff7ffbg13/efffag35/77g10/bffffffffefff7ffffffeg21/bg17/bg33",
  "/efeg24/7g10/bg11/b7f7fff7fffffffff7g23/bg11/7fffff7g11/bg41/7g333/6fffff7fffffffbfbff",
  "f7f7g13/3f7fff6f7f7g19/afff3g29/bg117/7f7bg10/bfff3f3ffffbbg24/bg11/bffff3g27/337fffff",
  "ffeffff37ff3fbffbg20/73f7g38/bag10/7ffff7g12/77f7ffbfff3fbffffffff7ffbffbfbffffff77f73",
  "g16/bbfffffffafff7g11/3fffffffbfffbbg12/"]

/-- Packed bitset 32 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask32 : Nat := sunMask% [
  "ffffff6fff6g25/73ff3ff7ff66g25/b7fbf7f7f3g11/7fffffbbfffffffeg41/ef77g32/ef77g26/6f7ff",
  "f7ff7ffffbffff77g16/77fffe777g20/afffffeffffff777g11/7ff7f77g189/7f77g16/7fff7f77fffff",
  "ff777f7f7g15/7g13/377g34/7ff7g17/7g22/effffffeg91/7f7ffefffag10/bg44/bbff3ffffffffbf33",
  "fffffffbfffbfbffbbffffffffeffffffffeg26/bffbffeg14/bffffffffbffffffffbg17/bfffffbg13/e",
  "g10/eg18/737fff7f7f77g10/bffffffffefff7feff276ff7g18/bfffffff7ffff7afffbg35/eg19/affff",
  "7ffffff67ffbg11/b777fff7fffffffff7g35/7fffff7g11/bg23/7g17/7g333/7fffff7ffffbffbfbfff7",
  "f6g13/3f7fff7f7f6ffffffbg11/abfff3fbfffff7g16/bffffbg117/7f7bg14/3f7g12/7ff73f7fff77ff",
  "ffffbg11/bffff7ffffbg22/337g11/7b7ff3g43/bffbg20/bbg15/7g12/77f7ffbfff7fbffffafff7g14/",
  "77f77ffff776fffffffffbffffffffafff7g10/77fffffffbffffbg12/"]

/-- Packed bitset 33 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask33 : Nat := sunMask% [
  "g43/7fff6g26/7f3bg11/2ffff7fffffbg52/7g24/7ffffffffbg14/7g14/6g21/eg14/7g28/afffbfefff",
  "ag11/afffffff77f7g117/7g73/76g10/76ffff7fff7f7ffffffff777f7g17/bg13/377g33/b7ff3g10/73",
  "fffff7f7ff7g136/bg17/7g26/abff3ffffffffbffbfbfffffbfffbfbffbbffffffff6ffeg32/3ffbff7g1",
  "4/bffffffffbffffffffbg20/7ffbg24/eg18/7bffff7ffff7g10/bffffffffafff7feff66g10/77g10/bg",
  "53/eg24/7g10/bg12/7f7g13/7g35/7fffff7g53/7g332/7g11/bffbfbg21/7ff7ff7f7ffffffbffbg175/",
  "bfffbfbg30/bg11/bffff3ffff7bffffff3ffff3fffffffff37ffffffff7g10/bffbfefffbg15/bg16/bff",
  "bg20/bbfffffffff6fffff7g12/77f7ffffffffbffffag18/77f77ffff7f6g18/afff7fffff77ffffff6ff",
  "f7fbffffbg12/"]

/-- Packed bitset 34 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask34 : Nat := sunMask% [
  "g43/7ff67g34/bg11/7fff7f3fffffffffeg42/77g21/ef7ffffffffeg14/7g14/6f7g17/7g17/7g27/aff",
  "fffeg20/7ff7f77g117/7g85/77ffff7fff7f7ffffffff777f7g17/3g13/377g33/bg14/77fffff3f7ff7g",
  "136/7f7g15/73g16/bbfffffffafff3ffffffffbffbfbfffffbfffbfbffbbffffffff7g18/eg16/3ffbff7",
  "eg13/bg20/bg17/7ffbg49/7fff77g10/bffffffffefff7feffefeffbff7fff77fffffffffbbg51/efeg35",
  "/bg14/7g442/76g10/bffbfbfff7f7g13/3f7fff7f7f7ffffffbffbffffffffaefff3fffffffeg16/37g12",
  "1/7f7g17/7g47/7g12/7g14/77ffffffffeg10/bbfbg21/3f7g14/bffbg20/bag15/7g12/77f7ffffffffb",
  "ffffbfff7g14/77f73g25/afff7fffffffafffbf2fff73bfffbbg12/"]

/-- Packed bitset 35 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask35 : Nat := sunMask% [
  "6fff7f6fff22efffeg25/e7g10/eaffeeg12/73ff3b7fff376fff36ffff7febffbag51/7g33/bf77g11/7g",
  "13/66f7f766ff33effbfbfffffbg12/e277bfee77ffffffffeg12/affbf66737373f73feffbbf7ff7b3eg1",
  "1/677767afffaebfffeffffbg14/33773g16/bafffffffabg16/3ff73fffffffaffbeeffffffff7f77feff",
  "b3g31/efff6g19/affbbff7f77g10/36ffff77fbffbbffffff77777737ffbg10/bg14/3377g17/bbg13/73",
  "737377f7ff3fff373ffb37bbfffbg17/efffffefffffeg35/eg29/eg18/e6f767efff26fffbfffffbg14/e",
  "ff72g25/abff3fffffffbbf337affbafbfff37abffaeffffffeeffefefffefaffffffffbg14/eaffaffeg1",
  "0/bffbbfffffffaafffffbfbbfbffbffaffbafffffbfeffbag13/effffaefffeafffbg14/627faf7f7ff7g",
  "19/afff3f6f323fff337ffff36fffffffffbbbffffff7ffff7ffff2fffffeg29/eg19/bfff37ffffff77ff",
  "3fbfffafffff77bbg10/7f77f73g10/eg18/bf77ffff77f6fffffffffbfeffffffff7fff7ffbf73f73f7ff",
  "f3f63ff3f7bg120/effefffffeeffffeeg19/effeffeffeg12/efffffffefffffeffeg12/eg11/eg29/ag1",
  "2/aaffbg13/efffeeffffffafffbbeaffafbbffbfefffaebfffbbg12/77f7ff67fff2affbfafffbfeg13/3",
  "77ff67f7f6ffffffabfbffffffffabfffb73fff3fff7f7fffffffff3g123/eff673ffff7bfffeffffbfeg1",
  "2/3af73f7effe6ffffffbag10/befff77ffb2ffbf3b73ffb26fffffffbfbaffffffff77fffb7ffb7bffbfe",
  "fffbg32/bffbbfffffffbb7fbfffffffbbf7f7fff7b6fffff7g12/77f767b6ff62afffeag18/37f77f7ff7",
  "e6ffffffaefbeeffffffafff7b7ff3777ff7776ff76fbg17/"]

/-- Packed bitset 36 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask36 : Nat := sunMask% [
  "ffffff6fff6ag30/e7g29/3ff3bffffbg11/7fffffbbg51/7g63/6f7g11/bg21/377bffe77g21/affbffef",
  "bg17/7bg128/eg59/effffffff77g16/7g14/777fff7g28/b377g34/7f73g12/bffff7g23/efffffeg90/e",
  "6f7ffffffe6g54/efff7g38/eg35/bffbffeg23/afffffbffbg17/bfffffbg19/effffeg19/37fffff7ff7",
  "g19/afff7f6ff27g22/bfffffff7fffffffffag35/eg19/bffff7g10/bg12/7bg50/7fffff7g11/bg17/bf",
  "ffffbg11/7g253/ag12/bbg35/effefbbffbfffffffbfffbbg13/7f7fff7fff3affbfbfffbfeg13/3f7ffe",
  "7f7f6ffffffbffbffffffffabfffbg21/7g128/3ffff7bffffffffbg17/73f7ffff7ffffffbg11/bffff7f",
  "ffbbg23/bffffffff7ffffb7ffb7g42/bffbg20/bbg15/7g12/77f7ffbfff73afffeag18/37f77fffffe6f",
  "ffffffffbffffffffafff7g19/bg17/"]

/-- Packed bitset 37 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask37 : Nat := sunMask% [
  "g153/7g63/6f7g11/bg23/7bffff7g21/bffbfff7b73g17/bg12/6777g54/affffffffbg148/77f77g31/3",
  "3f7g17/bbg31/3ffff7g120/e6f77g90/7ffffeeg43/bffbg26/bfffffbffbg23/ag19/effffag19/7ffff",
  "ff7ff7g19/bfff3fff727g22/bbffffff7g45/eg19/bfffb7g23/7fbg10/7f77g13/eg18/bfffffff77f6f",
  "ffffffffbfeg15/bg14/7ff7f7bg263/bbg16/efffeeg12/eeffeg34/7ffffffffaffffbg21/7g14/bbfbg",
  "35/7g126/7fffffffbg24/bff3f7ffff7ffffffbbg10/bffff7ffffbg20/bffbfffffffff7fffffffffbff",
  "bg38/bffbffffffffbf7g26/7g12/77f7efffffffaffffag18/37f7ffffffe6ffffffbffbffffffffbffff",
  "bg18/bg17/"]

/-- Packed bitset 38 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask38 : Nat := sunMask% [
  "g153/7g62/66g40/eg11/eg17/eg15/bffffffbeg12/777g53/bag25/bff7bg11/eg11/7g71/77g10/77ff",
  "fff7g13/7f77g32/3f7g48/77fffff7fbg118/e6ff6g10/bg54/7g13/bffbbfbfffffabffag19/eg24/bff",
  "bg46/bbfffffffefffag19/effffag19/7ffbfff7ff7g23/7fff767g10/37g10/bg53/eg37/bfffbg21/77",
  "g40/77g11/bg29/3g132/eg68/effeg67/bbffbg17/eg13/eeffeg13/bffffbg15/7ffffffffaffffag21/",
  "7ffeff7f6ffffffaffbg170/bg24/bff3f7fffefffffffbag16/7fffefffffff3fff77fffffffbffag19/b",
  "ffbg38/bffbg30/bffffff7g13/7f7g13/ag19/7f77ffffff6fffffffeg14/7ffff777g30/"]

/-- Packed bitset 39 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask39 : Nat := sunMask% [
  "g16/eg26/7g29/3ff3bg11/7ffff7fffffbg52/7g33/bg14/7g14/6g21/bg13/7g29/afffffefffbg17/bg",
  "12/6777e7g10/eg19/77f77g25/eg43/7ff7g61/effffff7f77g10/77ffff7g14/777f7g31/3f7g33/37f7",
  "3g10/77fffff7g120/e6ffeg10/bfffffbg17/7g26/abff3fffffffbbffbfbfffffbfffbfbfffbffffffff",
  "effeg32/bffbg26/bffffffffbg23/bg19/effffeg18/73ffff7f7ff7g19/afff7f6ff67ffffbfffff77g1",
  "0/bg53/eg19/bg15/bfbg25/77g35/7ffff77g386/7ff7ffffffffaffbfafffffeg15/7ff6ff7f6ffffffb",
  "ffbg35/7g126/eg11/effffbfeg12/7ff73f7fffe6ffffffbg11/bffff7ffff2fffffffbfff77fffffffff",
  "bbffffffff7g10/bffbfefffbg32/bffbg20/bbfffffffff7fffff7g12/77f7ffffffffaffffag18/37f77",
  "ffff7f6g18/afff7bffff77g10/7fbg17/"]

/-- Packed bitset 40 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask40 : Nat := sunMask% [
  "f6ff76fffffffefffeg25/7g29/7ff7g11/77g127/6ff7eg31/7ffffefffeg20/6ffffeeffeeg10/bbffff",
  "fbf73f3ffffffffeffeefffffffefffeg49/effff66f6effffffff777g22/7f77g61/67ffff77f67ffffff",
  "f77f77fffff7f7ff6ffffffff7f777g31/3f7f7g43/3f733fffbf7f3ff7g116/6ff6ffffffffefbg50/e6f",
  "f7g13/bbfbbfbfffffa3fb2ffffffffef6efffffffeebag20/7bbfbffff6g26/7ff7g11/3bfffffff6fffb",
  "g19/effefag18/73ff37ff76e7g19/6ff7f667766fffffff37f337ff3fffbfbbg20/eg32/eg37/bfffbfff",
  "fffffbbfbfffffffff7feffffffffeg23/7bfbfff7feg11/bg14/7g11/37fbffffffff3bg261/bbbfbg25/",
  "eeffffeeg16/bffffbg15/7ffffffffafbbg23/7f76ff7f6ffffffbffbg35/3g139/bg19/bff37ffffefff",
  "fffffbg11/effffffff6eg10/73g10/ag11/efffffffbffag20/bff7f7fff7e6ffffffbffbg29/bbffffff",
  "7g13/7f7eg31/b7f777fff7e6g18/efff7ff7f777g12/bg17/"]

/-- Packed bitset 41 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask41 : Nat := sunMask% [
  "g13/eg62/7g12/7g127/6fffeg31/7g29/6fffffefffeg17/bf77f7g11/eeg67/7ffeg10/7g22/7g64/eff",
  "ffffff77g10/77g10/7ffffffff7f7f7g31/3f7g48/77fffff7f7ff7g116/6ffeffffffffefbg50/e7ff7g",
  "13/bffbffbfffffbfffbffffffffef7eg31/7bffbffff7g41/3ffffffff7fffbg19/effffag18/7fffbfff",
  "fff7g28/66g10/777ff7fffffbbg53/eg63/7feffffffffeg23/7ffbfff7feg11/bg14/7g23/7g337/7fff",
  "fffffaffbg23/7ff6ff7f7ffffffbffbg35/7g139/bg22/7g35/6eg11/7g30/bffbg20/bg17/bffbg37/7g",
  "13/7f7g32/b7f77ffff7f6g18/efff7fffff77g12/bg17/"]

/-- Packed bitset 42 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask42 : Nat := sunMask% [
  "g217/6g35/7g35/eg14/bffffffbg99/7g24/77g67/7ff67g10/77fffff7g13/7f777g31/3f7g48/77fffb",
  "f7g121/6ff7ffffffffefbg54/7g16/bbffffffffbffbg20/efbg21/bbg48/bbg11/bg44/3ffbfff7ff7g2",
  "6/7776g10/37fffffffbffbg95/bfffffffffbfbfffffffff7feffffffffeg23/7ffbg17/bg14/7g14/bff",
  "ffffffbbg262/bg35/eg21/bg15/7g11/bg23/7fffff7f6fffffffffbg35/bg159/bff3fffffeffffffffb",
  "g20/eeg10/77g10/ag22/bg31/6fffffffffbg30/bffffff7g13/7f7g33/7f77ffffff6g22/7ffff777g30",
  "/"]

/-- Packed bitset 43 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask43 : Nat := sunMask% [
  "g304/bg11/bg83/eg35/7g71/67g10/77fffff7ffffeg95/77fffbf7g135/bg54/7g17/bg11/bg95/bg11/",
  "bg47/b7g28/7fffff76g10/37g10/bg107/bg454/bg77/bg198/eeg22/eg22/bg72/bffffff7g16/eg65/7",
  "fffff77g30/"]

/-- Packed bitset 44 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask44 : Nat := sunMask% [
  "fffff7fffffffefffeg58/7g140/6fffeg31/7g59/7ff7g80/6ffeg107/67g10/77g10/7ffffffff7f7f7g",
  "31/3f7g48/77fffff7ffff7g128/efbg50/efff7g13/bffbffbfffffbffbbffffffffef7g32/7bg49/3g12",
  "/bg24/eg22/3g35/66g10/77fffffffffbg551/7ffffffffbffbg23/7g14/bffbg234/eeg42/bffbg20/bf",
  "f7g14/bffbg29/bfffffff7g13/7f7g32/b7f77g25/efff7fffff77g12/bg17/"]

/-- Packed bitset 45 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask45 : Nat := sunMask% [
  "f67ff6fffffffefffeg25/7fff6g28/73g11/3ffff7fff7f3g20/bg24/7f7fff77g24/77fffffffbg14/7b",
  "g12/66g21/ag13/77g28/2fffbfefffaeeffeffffffbfffffff77f7fffffff6677f6fffffffefffeg18/77",
  "777g26/efffff6ffeg31/7f77g62/eeffffffff76ffffff7ff777ffff7f7f7f7ffffffff777f7g31/377bg",
  "32/3fff3g10/73fffff3f7ff7g128/ag22/bff7g17/bbfffffffa3ff3ff7ff7ffbffbfbffbffbfffffbffb",
  "bfffffff77g19/bg14/73ffbf77g10/bfffbffffffffbfffff6ffffbbfbg14/77fbbg22/bfag18/7fff3f7",
  "ffff7g10/bg12/3ffff66effbaf7ff773fffffffffbbg53/eg24/7g10/bg14/7g442/7ff7ffffffffbffbf",
  "bg20/777f7f77f7ffffffbffbg38/3g142/eg47/7ffff6efffffffff7f7fffffffff7fffffffff6fff7fff",
  "fffbbfbfffffbg14/bbf7g14/bffbg13/7ffffffbaffeg12/7g12/77f7ffffffffbffffbg18/37f77ffff7",
  "f6g18/efff7fffff77afffff3ff373bffffbg12/"]

/-- Packed bitset 46 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask46 : Nat := sunMask% [
  "f7fff7g88/7fff7f3g20/bg24/7g31/7ffffffffbg14/7g14/6g35/77g28/afffbfefffbg11/bfffffff77",
  "f7g115/7ff7g62/eeg20/77ffff7f7fff7ffffffff777f7g31/377g33/bfffbg10/73fffff3ffff7g154/7",
  "g17/bbfffffffafff3ffffffffbffbfbfffffbfffffbffbbffffffff7g19/bg15/bffbg17/bg20/bfbg15/",
  "7fbbg43/7fffbg17/bg12/7ffffefffffff7fff77g100/bg14/7g442/7ff7ffffffffbffbfbg21/7g14/bf",
  "fbg38/3g190/7g17/7fffffffff7fffffffffeg10/bbfbfffffbg15/bf7g14/bffbg20/bag15/7g12/77f7",
  "g13/bg18/77f7g26/efff7fffffffafffff3fff73bffffbg12/"]

/-- Packed bitset 47 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask47 : Nat := sunMask% [
  "ff7g10/efffeg25/7fff6g28/7g12/3ffff7fff7fbg116/6g35/77g28/2fffbfefffeg11/bfffffff77f7f",
  "fffffffefffefffffffefffeg18/77777g26/efffffeffeg33/7g64/effffffff77g10/77ffff7fff7f7ff",
  "ffffff777f7g31/377g37/7g10/73fffff7f7ff7g128/eg25/7g26/afff3ffffffffbffbfbffbffbfffffb",
  "ffbbffffffff7g35/3ffbff7g23/bg11/bfbg15/7fbbg24/ag18/7fff3f7ffff7g10/bg12/3ffff66ffffb",
  "fffff73fffffffffbbg53/eg24/7g10/bg14/7g445/7ffffffffbffbfbg21/7ff7ff7f7ffffffbffbg229/",
  "7ffff6eg11/7fffffffff7fffffffff7g10/bffbg23/7g14/bffbg20/bbg15/7g13/7f7g33/7f77ffff7f7",
  "g18/efff7fffff77bg11/bffffbg12/"]

/-- Packed bitset 48 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask48 : Nat := sunMask% [
  "fefff6fffffffefffeg58/77g20/7g118/6g35/77g58/77f7ffffffffefffefffffffefffeg18/77777g32",
  "/6ffeg34/7g62/efffffffff77g10/77ffff7f7fff7ffffffff777f7g31/377g48/77fffff7ffff7g128/e",
  "g52/efff7g16/bg11/bbg43/73g35/7ffffbbfbg14/77fbbg24/eg22/3g35/66g10/77g115/7g454/bffbg",
  "22/77g14/bffbg234/eeg42/bffbg20/bff7g14/bffbg20/bg16/7g13/7f7g32/b7f77g25/efff7fffff77",
  "bg11/bg17/"]

/-- Packed bitset 49 in the quad geo1r08neg y certificate. -/
noncomputable def certificateQuadGeo1R08NegYMask49 : Nat := sunMask% [
  "fefff7fffffffeg63/7g16/7fff7f3g116/6g35/77g28/2fffffeffffeeg17/77f7ffffffffeg11/eg22/7",
  "777g27/efffffeffeg34/7g62/eeffffffff77g10/77ffff7f7fff7ffffffff777f7g31/377g48/77fffff",
  "7ffff7g128/ag25/7g17/bbfffffffefff3fffff7g10/bg11/bbg43/73g35/effffbbfbg14/77fbbg47/bg",
  "17/bg17/67efffffffff77g100/bg14/7g454/bffbg23/7g14/bffbg267/eg10/bbfbg23/7g14/bffbg20/",
  "bag15/7g13/7f7g33/7f7g26/efff7fffff77afffffbfffffbg17/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R08NegYMask0
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R08NegYMask1
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := (sunMask% ["g2160/"])
private noncomputable def m7 : Nat := (sunMask% ["g2160/"])
private noncomputable def m8 : Nat := certificateQuadGeo1R08NegYMask2
private noncomputable def m9 : Nat := certificateQuadGeo1R08NegYMask3
private noncomputable def m10 : Nat := certificateQuadGeo1R08NegYMask4
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R08NegYMask5
private noncomputable def m13 : Nat := certificateQuadGeo1R08NegYMask6
private noncomputable def m14 : Nat := (sunMask% ["g2160/"])
private noncomputable def m15 : Nat := certificateQuadGeo1R08NegYMask7
private noncomputable def m15c0 : Nat := certificateQuadGeo1R08NegYMask8
private noncomputable def m16 : Nat := certificateQuadGeo1R08NegYMask9
private noncomputable def m17 : Nat := certificateQuadGeo1R08NegYMask10
private noncomputable def m18 : Nat := certificateQuadGeo1R08NegYMask11
private noncomputable def m19 : Nat := certificateQuadGeo1R08NegYMask12
private noncomputable def m20 : Nat := certificateQuadGeo1R08NegYMask13
private noncomputable def m21 : Nat := certificateQuadGeo1R08NegYMask14
private noncomputable def m22 : Nat := certificateQuadGeo1R08NegYMask15
private noncomputable def m23 : Nat := certificateQuadGeo1R08NegYMask16
private noncomputable def m24 : Nat := certificateQuadGeo1R08NegYMask17
private noncomputable def m25 : Nat := certificateQuadGeo1R08NegYMask18
private noncomputable def m26 : Nat := certificateQuadGeo1R08NegYMask19
private noncomputable def m27 : Nat := certificateQuadGeo1R08NegYMask20
private noncomputable def m28 : Nat := certificateQuadGeo1R08NegYMask21
private noncomputable def m29 : Nat := certificateQuadGeo1R08NegYMask22
private noncomputable def m30 : Nat := certificateQuadGeo1R08NegYMask23
private noncomputable def m31 : Nat := certificateQuadGeo1R08NegYMask24
private noncomputable def m32 : Nat := certificateQuadGeo1R08NegYMask25
private noncomputable def m33 : Nat := certificateQuadGeo1R08NegYMask26
private noncomputable def m34 : Nat := certificateQuadGeo1R08NegYMask27
private noncomputable def m35 : Nat := certificateQuadGeo1R08NegYMask28
private noncomputable def m36 : Nat := certificateQuadGeo1R08NegYMask29
private noncomputable def m37 : Nat := certificateQuadGeo1R08NegYMask30
private noncomputable def m38 : Nat := certificateQuadGeo1R08NegYMask31
private noncomputable def m39 : Nat := certificateQuadGeo1R08NegYMask32
private noncomputable def m40 : Nat := certificateQuadGeo1R08NegYMask33
private noncomputable def m41 : Nat := certificateQuadGeo1R08NegYMask34
private noncomputable def m42 : Nat := certificateQuadGeo1R08NegYMask35
private noncomputable def m43 : Nat := certificateQuadGeo1R08NegYMask36
private noncomputable def m44 : Nat := certificateQuadGeo1R08NegYMask37
private noncomputable def m45 : Nat := certificateQuadGeo1R08NegYMask38
private noncomputable def m46 : Nat := certificateQuadGeo1R08NegYMask39
private noncomputable def m47 : Nat := certificateQuadGeo1R08NegYMask40
private noncomputable def m48 : Nat := certificateQuadGeo1R08NegYMask41
private noncomputable def m49 : Nat := certificateQuadGeo1R08NegYMask42
private noncomputable def m50 : Nat := certificateQuadGeo1R08NegYMask43
private noncomputable def m51 : Nat := certificateQuadGeo1R08NegYMask44
private noncomputable def m52 : Nat := certificateQuadGeo1R08NegYMask45
private noncomputable def m53 : Nat := certificateQuadGeo1R08NegYMask46
private noncomputable def m54 : Nat := certificateQuadGeo1R08NegYMask47
private noncomputable def m55 : Nat := certificateQuadGeo1R08NegYMask48
private noncomputable def m56 : Nat := certificateQuadGeo1R08NegYMask49

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [23503, 49164, 30719, 17143, 50291, 103373, 17422, 30777, 49646, 153179, 49245, 29706, 61023,
    38791, 23743, 62765, 67582, 13792, 31065, 49297, 134237, 76551, 50304, 46384, 46273, 65878,
    46096, 68666, 154929, 19561, 62409, 34570, 18938, 34339, 55884, 85831, 111434, 31820, 67226,
    68768, 46538, 153252, 72509, 60556, 144158, 144135, 119512, 81915, 101253, 24252, 61129,
    55802, 932, 127896, 23609, 610, 23788, 62871, 175544, 127220, 23822, 72066, 52514, 46677,
    110343, 193257, 52528, 65994, 101528, 175517, 19769, 23628, 144409, 5840, 962, 19591, 55945,
    65908, 1302, 60687, 68640, 19847, 23644, 62906, 46447, 29871, 61215, 61260, 68793, 59708,
    26206, 34904, 145883, 67241, 67701, 111906, 63113, 39907, 68713, 118157, 26140, 68739, 68879,
    80312, 62148, 145011, 34912, 34940, 31881, 63032, 68821, 1678, 63275, 56981, 128260, 63331,
    51278, 62132, 79316, 40978, 35808, 159397, 183751, 105357, 72667, 95490, 198131, 18098, 67440,
    63210, 103416, 29915, 166686, 35295, 168541, 150548, 147959, 59990, 111814, 186695, 85933,
    20296, 63448, 35449, 66357, 53488, 2715, 57353, 8629, 125097, 189732, 69263, 91220, 82343,
    69027, 105947, 155842, 139960, 134559, 69116, 22940, 20679, 73278, 66218, 67987, 115937,
    66330, 53472, 60016, 69189, 66394, 68959, 131718, 68963, 26722, 61510, 66442, 174845, 68997,
    64137, 67321, 69292, 69052, 2887, 122302, 98331, 69327, 111844, 54426, 68587, 98834, 69071,
    47593, 69347, 69369, 19164, 115735, 90238, 67353, 102507, 141961, 66585, 69103, 41583, 24079,
    20242, 41700, 77348, 69146, 69173, 143761, 69210, 9586, 41829, 51415, 30967, 51436, 53551,
    126084, 9254, 30853, 51852, 95709, 69308, 91378, 64176, 68108, 131812, 126193, 134321, 64323,
    36241, 111873, 174926, 32980, 184477, 69411, 69430, 184728, 69484, 204539, 174423, 165220,
    180321, 64409, 171247, 69500, 69525, 69558, 64503, 145569, 68201, 69685, 137806, 64556,
    210493, 120190, 66686, 195908, 130447, 128240, 127294, 159917, 69839, 126333, 205597, 161931,
    198885, 137908, 106276, 69891, 67500, 213851, 69929, 151223, 66732, 95950, 221405, 99463,
    70063, 43000, 64839, 71298, 210923, 88273, 158456, 171629, 66739, 126440, 192523, 48305,
    174183, 106609, 203940, 116536, 57875, 189054, 57900, 207479, 128699, 53075, 218926, 212242,
    128976, 165258, 177737, 190987, 142869, 48658, 203599, 114492, 152045, 196976, 11694, 117221,
    37475, 186308, 122467, 44479, 161755, 217572, 5072, 100259, 204505, 184207, 16530, 37858,
    173738, 136348, 123762, 123795, 152277, 206846, 44800, 187068, 195403, 170145, 12212, 173019,
    216023, 182527, 125743, 204665, 136364, 195781, 152387, 104342, 205950, 140957, 174293, 70185,
    65000, 70198, 181153, 189358, 210143, 148904, 213627, 70250, 183095, 177991, 68316, 122524,
    211524, 113463, 59179, 213358, 143291, 198446, 222516, 208650, 157052, 196362, 70335, 203425,
    66892, 193988, 70359, 117700, 186362, 38448, 152695, 76158, 70406, 111361, 70554, 68447,
    161065, 117812, 13096, 23416, 198971, 70572, 164609, 140487, 59394, 220928, 148331, 162690,
    70662, 62515, 221573, 124497, 216968, 38673, 22404]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [5498]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5498]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [25142, 31500, 17091, 60420, 13540, 17106, 23515, 17266, 38809, 153163, 46238, 30720, 46203,
    17512, 241, 17706, 13634, 141533, 13732, 31596, 17394, 30803, 62793, 33974, 14936, 5935,
    38946, 17489, 62038, 13966, 50934, 6246, 31838, 32624, 159362, 62963, 66093, 34777, 49703,
    118109, 76609, 70741, 119570, 55517, 97591, 26085, 120851, 31983, 6199, 109000, 63043, 31048,
    70726, 6092, 6865, 144847, 144423, 113765, 90037, 108861, 61903, 56366, 105447, 67872, 63254,
    92785, 46884, 163061, 144372, 120935, 26638, 70892, 2702, 56936, 34491, 66016, 17738, 65955,
    87320, 70940, 63173, 148492, 97714, 114103, 110642, 70803, 40322, 183798, 70956, 105873,
    70986, 145037, 68572, 63631, 53594, 64217, 15459, 102518, 155747, 30438, 111894, 22384, 71084,
    33290, 63387, 130583, 68895, 7956, 67467, 66313, 135700, 36000, 112054, 150774, 63952, 35493,
    93076, 53513, 3144, 195262, 2773, 176805, 26816, 94814, 32965, 137522, 155661, 14886, 41505,
    166154, 92987, 105783, 61810, 35625, 32229, 52865, 40936, 30419, 27505, 137236, 222235, 57500,
    209847, 64449, 220977, 71104, 9922, 88020, 27724, 71171, 218847, 106288, 69918, 94987, 71279,
    71291, 185066, 16075, 171615, 151325, 106686, 71325, 106690, 176365, 146963, 147038, 187007,
    218764, 100216, 37779, 133259, 164085, 221666, 147095, 75547, 205396, 167467, 173105, 200463,
    38143, 198407, 184622, 210294, 108009, 38340, 23313, 164432, 164457, 65423, 197093, 12999,
    77820, 173439, 65759, 117936, 149367, 157415, 168941]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [5498]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [5498]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [5498]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [5534, 17134, 17155, 21531, 13601, 31567, 25413, 60443, 18783, 32483, 281, 134996, 67587, 50817,
    23744, 144167, 6975, 561, 139912, 50339, 38862, 25510, 18751, 71944, 92353, 23934, 97675,
    111423, 122641, 34435, 31923, 35023, 62959, 71391, 122787, 136989, 171858, 32618, 63157,
    145007, 66176, 195240, 1216, 61304, 79172, 130987, 31744, 53317, 51624, 85650, 63848, 161841,
    9166, 141870, 51745, 27468, 8551, 64058, 32144, 32165, 8656, 18241, 63769, 40906, 71436,
    187517, 66671, 190004, 121117, 32563, 102952, 172915, 175948, 22287, 134703, 218768, 218334,
    104595, 59366]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [25138, 31500, 17155, 5534, 21531, 17091, 13601, 23515, 17266, 153163, 46238, 25413, 25498,
    60443, 38809, 71944, 46202, 136430, 50339, 31567, 141533, 241, 50817, 21934, 31269, 144167,
    5935, 25217, 71530, 122787, 39022, 59632, 71515, 155358, 34435, 13966, 34777, 49703, 21658,
    561, 111423, 6155, 31983, 26051, 53308, 77931, 22648, 54564, 71391, 159362, 55904, 17489,
    162226, 14936, 66093, 171934, 467, 120851, 34175, 90037, 55517, 92353, 31923, 1071, 35023,
    79172, 39828, 130987, 31744, 63310, 63043, 136989, 72020, 63254, 96797, 131171, 109000,
    191293, 15699, 56938, 62038, 38917, 66016, 17738, 144423, 108861, 39611, 7161, 53317, 92785,
    66102, 145007, 20005, 46884, 114103, 26595, 103791, 144372, 103948, 26638, 40315, 70892,
    183796, 161841, 71605, 27128, 23071, 94814, 54984, 105783, 2306, 39758, 23934, 32618, 94824,
    90928, 32032, 47329, 159437, 59747, 66176, 40322, 8381, 161171, 145037, 60742, 27379, 66313,
    135700, 73308, 135725, 51745, 27468, 64017, 35516, 64058, 32144, 64077, 32165, 2773, 32965,
    67301, 196822, 137522, 14477, 18241, 64169, 14886, 63785, 42002, 79581, 40906, 35625, 32271,
    71436, 137236, 35700, 219798, 131876, 211928, 57500, 155972, 60214, 210320, 71642, 145160,
    32278, 66671, 128584, 69918, 71279, 16075, 67104, 199173, 206238, 64981, 106690, 169929,
    11653, 168693, 122442, 149205, 221312, 147038, 177102, 121117, 32563, 102952, 133259, 172972,
    173105, 208179, 181327, 144319, 218768, 184622, 213607, 23313, 162641, 65423, 38486, 215271,
    175412, 65759, 59366, 13490]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [19367, 158135, 46002, 33674, 22420, 80631, 46090, 49188, 13660, 46255, 81169, 19424, 21547,
    59679, 148455, 39570, 110642, 32483, 5716, 25853, 19838, 54092, 5680, 31072, 52842, 56042,
    67789, 34682, 47990, 55663, 23758, 46051, 46451, 134299, 34766, 47171, 56177, 60668, 6246,
    178414, 55953, 61903, 97714, 50585, 40299, 82051, 195240, 41731, 71760, 32229, 60207, 187517,
    112414, 126409, 132288, 132510, 160767, 180007, 59071, 67151, 52396]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5498]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (3, -8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [17106, 19367, 18783, 281, 23744, 13701, 17512, 62793, 31962, 30720, 17706, 46050, 32483, 368,
    13732, 18751, 1087, 25853, 171858, 178177, 134996, 62959, 63157, 110642, 105873, 15459, 31570,
    6246, 81886, 166418, 61903, 190527, 97714, 135122, 51624, 63846, 195240, 82253, 9166, 8551,
    176805, 32229, 187517, 112414, 193653, 100216, 31420, 133298, 221666, 75547, 38143, 67151,
    29366, 168941]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [19367, 22420, 13660, 90775, 18783, 281, 81169, 23804, 13701, 97288, 5680, 31962, 30720, 23744,
    148455, 19838, 53281, 39570, 96881, 368, 61046, 25853, 24513, 171858, 178177, 47387, 55663,
    13748, 134996, 61158, 46451, 34510, 14249, 52842, 56042, 62959, 15199, 46051, 103768, 136014,
    60668, 81886, 39594, 166418, 56373, 135122, 7359, 51624, 63846, 82051, 195240, 9166, 71740,
    71753, 47534, 71760, 112414, 132288, 133298, 75547, 160767, 67151, 52396, 67402]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [5498]
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (1, -2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [19403, 60420, 13562, 31500, 17134, 5581, 32673, 31242, 21918, 79, 60437, 46238, 29723, 49224,
    103363, 31567, 13683, 61023, 17512, 67582, 84962, 33256, 31596, 5803, 62765, 61000, 46384,
    68521, 33903, 134996, 86539, 38862, 49297, 18751, 34701, 46296, 17394, 1132, 5938, 19591,
    29867, 30102, 101528, 6049, 33290, 18938, 5935, 67679, 159047, 22006, 80557, 13966, 165792,
    153755, 1216, 31909, 62976, 20067, 165641, 141188, 6155, 34491, 71530, 120837, 101413, 144847,
    51141, 18831, 97413, 167851, 110756, 81632, 60687, 31351, 614, 134314, 97653, 143619, 111507,
    33535, 31717, 6454, 32624, 91209, 19045, 175544, 147800, 19847, 62995, 101475, 90037, 62891,
    166416, 65994, 101441, 38903, 78092, 65977, 155421, 62567, 39890, 103527, 51264, 105286,
    18978, 153894, 135213, 101556, 191322, 87089, 124214, 67866, 120895, 18140, 7505, 149527,
    115611, 131149, 1710, 79230, 165215, 7623, 1427, 141750, 131326, 79290, 180194, 26463, 99007,
    15166, 15198, 35294, 20296, 109289, 162256, 32669, 110677, 161872, 85081, 55005, 73825, 94824,
    119723, 96304, 126924, 101717, 56443, 15614, 80258, 7313, 102111, 80316, 98059, 178170,
    113958, 103418, 90108, 68895, 80004, 115860, 114849, 147959, 120068, 77317, 135345, 158406,
    63924, 35383, 66394, 36048, 27176, 81316, 95821, 120911, 173572, 2715, 101808, 26798, 119956,
    35526, 36172, 163024, 150831, 145957, 97245, 3235, 60756, 127431, 134478, 64256, 111584,
    102425, 15416, 146036, 92987, 126193, 19164, 115735, 87084, 63785, 203503, 53117, 155512,
    51592, 158709, 56611, 101573, 114821, 67440, 81289, 8347, 51672, 141243, 1872, 159012, 9190,
    154703, 40736, 60620, 36040, 49881, 60518, 122163, 36542, 66422, 30237, 195262, 36181, 30063,
    64118, 32538, 95848, 97801, 114266, 110508, 104697, 96100, 98950, 68134, 137436, 166705,
    73645, 32980, 103812, 27344, 102063, 53329, 111977, 69175, 141856, 145053, 110826, 2010,
    57332, 64300, 87745, 41583, 24798, 51531, 41592, 102518, 61584, 60533, 106071, 131890, 198127,
    145372, 209847, 69510, 181800, 166173, 159094, 204240, 193075, 3348, 209732, 216444, 82854,
    220977, 210493, 222954, 188980, 218032, 191436, 88132, 42648, 71194, 127039, 69844, 198695,
    158536, 146288, 198228, 172152, 82961, 172177, 165983, 217796, 99373, 30483, 211974, 163411,
    201009, 32288, 210988, 102659, 207192, 207675, 169365, 16101, 102710, 184482, 190004, 83042,
    3871, 142382, 156198, 64944, 208563, 109561, 70163, 198595, 36628, 194571, 55272, 57974,
    139460, 165536, 106805, 132643, 28281, 219887, 142550, 217547, 174700, 144588, 177005, 74249,
    129699, 128841, 222824, 142631, 126613, 130338, 206792, 117035, 28553, 212265, 178897, 168096,
    117083, 151794, 217313, 202173, 112809, 187203, 136772, 168121, 99900, 146959, 183014, 183082,
    196559, 162345, 11615, 11628, 115131, 210433, 210039, 152020, 44439, 194197, 75191, 217580,
    201670, 155194, 222163, 212732, 5004, 149986, 212092, 125361, 194098, 123739, 100259, 215708,
    185607, 221684, 175246, 218888, 188502, 188524, 184260, 147268, 197726, 103039, 147343,
    208849, 175269, 103062, 192827, 221056, 195485, 208922, 100513, 70185, 198403, 152476, 195006,
    144060, 148904, 84377, 195549, 126695, 113404, 120576, 184327, 65120, 195011, 216132, 216538,
    155292, 138971, 192396, 68377, 65305, 113551, 45367, 223119, 100837, 209425, 220549, 108413,
    191679, 13063, 117848, 103165, 167819, 103180, 152893, 147752, 157342, 19339, 202269, 153528,
    147763, 210905, 211608, 214697, 49124]
private theorem eq15c0 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat := [103251,108782,108796,188071,129521]
private theorem eq15c450 : m15c0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [17091, 18706, 25142, 46036, 17106, 13540, 23727, 150004, 17706, 180, 13792, 153163, 60688,
    141533, 85630, 101331, 49646, 153179, 61026, 19561, 141144, 30720, 46203, 25510, 31923,
    103701, 62038, 34570, 1203, 39663, 90513, 115476, 33974, 23775, 103637, 60857, 13629, 67909,
    17464, 6865, 105193, 30803, 38946, 199049, 6073, 134790, 55845, 25923, 171858, 139912, 61903,
    1260, 31048, 34734, 31838, 113765, 125627, 61361, 87223, 56108, 26085, 62963, 193257, 108860,
    70940, 35727, 159067, 46884, 96637, 105447, 32019, 148677, 31760, 29979, 34709, 49703, 155444,
    60572, 61237, 32618, 47201, 122859, 40057, 56366, 180232, 32845, 105624, 57310, 162918,
    102144, 98660, 72625, 182979, 109220, 2773, 150893, 14886, 46538, 119570, 155332, 50971,
    92785, 68728, 105419, 26140, 70840, 115618, 56225, 56474, 23650, 22778, 63032, 130583, 135700,
    47469, 119894, 166084, 53551, 63617, 119696, 2115, 109326, 53592, 40859, 27500, 66574, 31361,
    144372, 56635, 40322, 63848, 73206, 111804, 67961, 131710, 40733, 53472, 68934, 68959, 192103,
    62028, 60074, 36077, 212983, 35493, 109308, 73751, 3144, 51220, 8656, 30853, 69263, 98752,
    2846, 105536, 149590, 73819, 47093, 41519, 64286, 63769, 158775, 15459, 109043, 22384, 24846,
    109403, 198042, 165220, 187582, 181877, 99191, 128529, 193088, 125124, 106698, 21207, 36652,
    106792, 114409, 190798, 188669, 83392, 208062, 139513, 167147, 179691, 195186, 218529, 33477,
    139552, 190137, 43949, 163819, 190962, 192687, 188421, 208748, 205575, 83579, 197988, 114492,
    205100, 138642, 133243, 192356, 37779, 107661, 172754, 120528, 19281, 152302, 5324, 172906,
    208881, 195711, 175948, 58893, 217664, 45191, 181153, 133739, 167527, 68400, 168205, 141032,
    30610, 183228, 197093, 200120, 65759, 59414, 175431]
private theorem eq16 : m15 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [23503, 17143, 30719, 13601, 29706, 110616, 30777, 17266, 61868, 33702, 121222, 38837, 19481,
    119512, 121750, 121238, 127220, 312, 154929, 108928, 63043, 29820, 134237, 68666, 55802,
    24252, 23644, 150126, 144409, 932, 55884, 34117, 183064, 53133, 115599, 63254, 71726, 82136,
    104791, 145037, 50304, 34405, 62906, 61215, 17738, 5959, 17489, 197012, 68713, 63267, 118157,
    79316, 120935, 162795, 70956, 150570, 67467, 143761, 69189, 207836, 87563, 53488, 140831,
    26816, 64137, 64192, 166657, 153601, 139960, 27505, 201447, 122096, 121930, 164085, 117419,
    195403, 29005, 152378, 120564, 153676]
private theorem eq17 : m16 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [23495, 24149, 134141, 30719, 110616, 55644, 29698, 33770, 78898, 121222, 33702, 85831, 31853,
    97359, 13916, 76848, 19517, 86114, 76867, 5959, 166611, 86065, 17730, 61138, 34117, 173969,
    104791, 39099, 61215, 1055, 134948, 79316, 135799, 49576, 136141, 90951, 80780, 26680, 122256,
    70956, 150570, 87563, 18233, 57294, 169940, 164085, 37845, 157963, 59052, 153676]
private theorem eq18 : m16 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [134820, 32479, 134141, 5631, 110616, 59586, 312, 33737, 135037, 134237, 144167, 33702, 30777,
    121222, 78898, 19517, 29820, 31626, 101308, 25472, 300, 29853, 97471, 61868, 76867, 5959,
    76465, 68500, 108928, 31853, 50374, 1187, 61215, 1055, 14092, 97401, 101285, 597, 135729,
    106021, 76848, 5835, 62906, 148439, 183064, 1398, 98633, 67467, 140831, 26816, 2189, 18233,
    126184, 3253, 27308, 97647, 87165, 25213, 55464, 1576, 79026, 61138, 72306, 134948, 105394,
    82136, 26174, 186414, 135799, 104791, 136141, 90951, 72474, 19093, 27058, 144462, 49837,
    26680, 36355, 131825, 15260, 207836, 42181, 51457, 51851, 14903, 98417, 85191, 27552, 69809,
    156052, 3489, 185054, 106443, 219676, 174222, 33064, 93820, 112755, 102885, 160560, 152161,
    197117, 220205]
private theorem eq19 : m16 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [23503, 134820, 5532, 17143, 134141, 13601, 5631, 30719, 110616, 29706, 63, 59586, 18783, 19481,
    127220, 300, 121750, 121238, 119512, 144167, 76867, 34420, 62959, 29820, 68500, 1187, 597,
    31744, 63043, 97359, 150027, 55802, 17730, 81719, 72306, 23618, 101434, 105394, 63254, 167988,
    120935, 136141, 90951, 49837, 217047, 150570, 66298, 143761, 27468, 171707, 26816, 64137,
    64192, 102375, 27308, 146141, 27552, 163275, 126440, 122096, 160560, 11782, 121930, 32339,
    164085, 147095, 29005, 217909, 197117, 143291]
private theorem eq20 : m16 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [134820, 18706, 25142, 13540, 110616, 71875, 97318, 33737, 153163, 22301, 23727, 13792, 55435,
    60692, 13916, 312, 59586, 78898, 86114, 183762, 76506, 101331, 33702, 126869, 33792, 61868,
    153179, 19517, 25510, 17706, 97359, 29853, 97483, 1576, 79026, 5959, 62813, 108928, 101308,
    61026, 34709, 90513, 86141, 97471, 39683, 97647, 87165, 1203, 71384, 105232, 155444, 51076,
    31853, 76848, 61215, 55993, 33577, 55845, 115513, 65933, 110296, 46445, 1260, 962, 61131,
    139912, 46379, 61361, 31760, 97686, 39099, 96931, 26085, 23539, 34745, 76867, 30803, 148439,
    90905, 60572, 104791, 144462, 49693, 101285, 183064, 119570, 110304, 113765, 179465, 111696,
    35727, 159067, 98633, 193407, 46884, 106021, 72094, 34570, 6073, 50374, 46467, 820, 17464,
    1055, 81719, 134948, 191063, 61237, 101673, 54829, 114053, 32845, 154306, 115618, 98576,
    150450, 2431, 113948, 135799, 1509, 56474, 35798, 145837, 102144, 80780, 169032, 26680,
    159474, 15260, 192103, 35493, 3144, 42149, 131770, 166084, 119696, 42181, 64111, 109326,
    105536, 3253, 50499, 150893, 98417, 66574, 46538, 61138, 70840, 81685, 19073, 56225, 186414,
    98615, 26590, 80760, 81206, 31361, 144372, 90951, 20219, 72646, 63848, 36355, 135143, 70956,
    111804, 182977, 109027, 73683, 68923, 207836, 68959, 60074, 87563, 105973, 57358, 30967,
    69247, 175610, 51457, 105733, 51851, 98364, 103438, 14903, 131594, 57419, 63769, 198042,
    114288, 27552, 132017, 181873, 102537, 174451, 69809, 3543, 190772, 82918, 52052, 200993,
    169290, 191001, 71473, 64815, 196728, 132284, 99445, 116372, 185054, 210654, 125124, 197355,
    16222, 190798, 10577, 174222, 216651, 208062, 132847, 218529, 139552, 190137, 107093, 179422,
    208748, 172625, 169940, 89089, 114492, 211366, 107430, 91496, 37543, 138642, 107621, 133243,
    219981, 133282, 178991, 48781, 52226, 102970, 171381, 157963, 147198, 152302, 103082, 212563,
    156846, 181153, 133739, 38297, 206453, 220205]
private theorem eq21 : m15 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [24149, 17091, 180, 55644, 121222, 17106, 55703, 31468, 46203, 141533, 85831, 34734, 115476,
    33974, 22814, 166611, 23775, 98562, 155570, 57310, 105447, 190529, 78154, 31923, 31048,
    101390, 155435, 26158, 162918, 98660, 68934, 2035, 119894, 189751, 73751, 2846, 41918, 79473,
    54984, 98316, 128744, 106792, 124817, 127162, 138413, 88690, 93820, 43949, 117049, 163819,
    190962, 37779, 5324, 159202, 12569, 141032, 173333, 65755]
private theorem eq22 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [24149, 33648, 45996, 109, 55644, 76483, 46171, 17091, 18811, 55703, 46203, 85831, 13848, 76465,
    14229, 139265, 49837, 38761, 1027, 105447, 14771, 78114, 130939, 1022, 23573, 80530, 97504,
    111546, 26158, 26174, 97962, 147992, 14762, 30945, 82388, 2531, 153307, 97817, 128744, 166948,
    117049, 103468, 144327, 162738, 159202, 12569]
private theorem eq23 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [33648, 25161, 153138, 32479, 13603, 134141, 109, 18811, 55703, 31626, 171862, 97311, 72001,
    17385, 195207, 19420, 13848, 76465, 22024, 97401, 24182, 49837, 78152, 14229, 1027, 38971,
    115482, 72047, 25248, 124731, 195811, 55451, 1022, 49474, 207642, 94678, 150317, 753, 110336,
    94745, 118159, 22818, 98572, 26174, 97962, 57310, 30945, 7487, 73206, 57070, 2531, 31890,
    97817, 73886, 206364, 128744, 124817, 166948, 163819, 102885, 142813, 44327]
private theorem eq24 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [17091, 32479, 46036, 134141, 5631, 109, 60857, 144167, 25472, 30777, 180, 134237, 46203, 76465,
    29820, 300, 19561, 31626, 157469, 153211, 38971, 115476, 97401, 23775, 137070, 31838, 14771,
    49646, 68500, 62038, 31923, 94745, 145282, 98562, 57310, 7487, 49837, 2189, 18233, 25213,
    14249, 1114, 193257, 105419, 180232, 26174, 97962, 149111, 162918, 14762, 27058, 73206, 67961,
    2531, 68934, 47469, 36077, 2846, 126184, 98316, 27500, 193088, 207228, 166948, 93820, 163819,
    190962, 102885, 109790, 5324]
private theorem eq25 : m21 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 134820, 25142, 46036, 134141, 18706, 110616, 109, 126869, 59586, 5631, 33737, 141669,
    13916, 33792, 313, 71875, 23727, 198, 118846, 78898, 29820, 134237, 60857, 86114, 13780,
    144167, 49646, 300, 101331, 31626, 76465, 218, 157469, 62813, 76506, 38791, 963, 105193,
    85761, 101308, 25472, 54564, 22593, 23775, 38971, 195207, 72337, 97686, 924, 34570, 1576,
    155444, 97359, 22024, 39099, 30803, 1055, 1203, 81719, 534, 597, 810, 46445, 34709, 97647,
    153211, 76867, 79026, 5959, 49693, 72306, 134948, 183064, 1398, 136141, 35798, 31760, 2189,
    46538, 6073, 1260, 31048, 17464, 67782, 60572, 94745, 207592, 193407, 90951, 102144, 17831,
    22778, 7487, 144462, 147845, 15260, 95467, 36077, 119894, 42181, 2131, 18233, 126184, 98316,
    55451, 76848, 25213, 1187, 1114, 61215, 31853, 145282, 105394, 7198, 54829, 114053, 82136,
    179465, 111696, 35727, 76787, 26174, 19073, 176733, 1727, 150450, 186414, 98623, 149111,
    76809, 57310, 162918, 26588, 109194, 147889, 81206, 62148, 135799, 135819, 1509, 14732, 56474,
    51314, 114129, 193274, 24438, 98660, 14771, 27058, 169032, 49837, 135143, 73206, 115744,
    131825, 109027, 168849, 2531, 68923, 3103, 68934, 60074, 35493, 41828, 105973, 184890, 42149,
    2804, 69243, 51851, 3253, 179518, 198042, 27552, 137725, 159766, 64630, 181926, 3489, 106260,
    143880, 174222, 166948, 164971, 208062, 33064, 132847, 139552, 114474, 203599, 114492, 167360,
    11770, 148251, 44627, 175230, 147175, 211447, 197117, 181153, 133739, 113430, 78254]
private theorem eq26 : m15 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [13540, 68500, 135037, 25510, 17106, 55435, 70717, 17706, 51076, 46203, 90513, 55464, 115476,
    61868, 65933, 753, 80690, 30932, 29979, 106021, 31923, 62959, 98633, 67909, 72094, 87165,
    23539, 5835, 51053, 19747, 94678, 34274, 139912, 70855, 32845, 115618, 105624, 98576, 56225,
    80760, 145837, 72474, 63848, 67961, 51220, 51457, 105733, 27541, 181873, 190798, 163537,
    190563, 211366, 91496, 5324]
private theorem eq27 : m26 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [25161, 18681, 13540, 18811, 97311, 17706, 72001, 153179, 55435, 18781, 33702, 25510, 115482,
    55993, 65933, 33997, 46379, 149277, 61868, 13848, 56020, 96931, 23539, 34745, 25705, 753,
    110336, 124731, 98633, 106021, 82420, 14229, 78114, 87165, 49474, 94678, 26001, 110304, 14635,
    98572, 98576, 56225, 145837, 30945, 63848, 121868, 57106, 98716, 2054, 51457, 119184, 132017,
    159910, 124817, 190798, 10577, 190137, 211366, 31406, 133354, 48781, 173257]
private theorem eq28 : m26 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [25161, 18681, 13540, 97311, 68500, 72001, 70717, 17706, 55435, 18781, 76716, 115482, 55464,
    33997, 753, 80690, 796, 140018, 54254, 133, 61868, 56020, 72094, 1022, 96931, 91315, 62959,
    14496, 110336, 149277, 124731, 98633, 82420, 14229, 87165, 49474, 5835, 21652, 25705, 94678,
    110304, 98572, 105624, 98576, 7678, 1466, 30945, 121868, 98716, 2054, 3164, 51457, 66485,
    159910, 86907, 31406, 50200, 173257]
private theorem eq29 : m26 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [68500, 140018, 18781, 135037, 17106, 70717, 17649, 13928, 55464, 25234, 63, 569, 80690, 796,
    29979, 17385, 31923, 62959, 751, 149277, 105624, 7678, 24511, 30720, 56020, 34381, 5835,
    94678, 139912, 70855, 47201, 18064, 39927, 135253, 143686, 47771, 1466, 145837, 19006, 63848,
    67961, 82194, 121868, 2054, 2741, 3164, 9312, 41332, 27541, 132109, 159910, 88440, 16214,
    4144, 211366, 50200]
private theorem eq30 : m26 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 134820, 25142, 46036, 140018, 63, 134141, 5532, 18706, 17106, 110616, 13928, 5631, 68500,
    135037, 313, 59586, 134237, 70717, 300, 126869, 144167, 60857, 29820, 76465, 25510, 126837,
    46203, 23775, 105193, 101308, 22593, 97684, 55464, 30803, 569, 97359, 924, 1260, 1187, 62927,
    81719, 72306, 534, 62847, 165150, 62963, 30720, 6750, 31048, 76867, 62959, 1203, 597, 80690,
    97647, 76848, 6073, 31923, 54564, 19747, 155444, 139912, 29979, 7889, 144857, 109027, 5835,
    47201, 63275, 1398, 143686, 115618, 162918, 193407, 167988, 46941, 90951, 102144, 7487,
    144462, 217047, 63848, 111804, 67961, 66380, 171707, 36077, 8656, 24511, 2131, 26816, 18233,
    40859, 25213, 1055, 70855, 105394, 114041, 70840, 32005, 145867, 159067, 51287, 105601, 26174,
    105624, 57310, 147889, 135819, 120935, 136141, 193274, 98660, 27058, 49837, 66298, 9100,
    27468, 68934, 2649, 8551, 9209, 3164, 105536, 15373, 27552, 163275, 159766, 111313, 191816,
    36652, 190798, 163537, 157732, 209930, 164971, 37011, 208062, 23190, 161319, 132847, 216334,
    114474, 11770, 208812, 211366, 205100, 160560, 11782, 44627, 75310, 121930, 118512, 120528,
    133329, 164122, 197117, 120548, 181167, 133739, 50200, 167527, 213142, 177956, 60381, 59115,
    65580]
private theorem eq31 : m15 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [17091, 33737, 85630, 76488, 33403, 131089, 101331, 150004, 23727, 18783, 49703, 33975, 39321,
    109015, 55802, 34570, 26003, 46884, 14781, 41689, 9116, 143761, 5776, 14936, 46538, 76834,
    134790, 46337, 103948, 19093, 148034, 135700, 51415, 2847, 64137, 99191, 88440, 140141, 33065,
    142621, 198336, 148251, 83953, 5324, 217664, 154576, 211012, 213636, 143291]
private theorem eq32 : m31 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [13540, 33737, 78898, 17706, 31626, 101331, 150004, 218, 23727, 115476, 62813, 39099, 554,
    125645, 31760, 157469, 46445, 46538, 34570, 17464, 60572, 94745, 147845, 15260, 42181, 2189,
    22024, 39683, 34709, 963, 49693, 183064, 191063, 145282, 35727, 56225, 150450, 80760, 46884,
    135799, 104791, 14732, 19093, 22778, 169032, 95467, 60074, 105973, 2804, 51851, 2847, 3253,
    187582, 132109, 3489, 106262, 207228, 33064, 139552, 91496, 5324, 217664]
private theorem eq33 : m31 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [33737, 76488, 33403, 31626, 131089, 101331, 38791, 39099, 55451, 23727, 218, 25722, 133, 25234,
    62813, 554, 33975, 17649, 31760, 18781, 157469, 62408, 34570, 134948, 149277, 796, 94745,
    7678, 14781, 35345, 15260, 41332, 22024, 853, 76834, 31083, 17464, 963, 49693, 125645, 191063,
    145282, 207584, 62148, 15114, 169032, 135143, 147845, 109015, 95467, 60074, 105973, 2741,
    2804, 42181, 51851, 2847, 132109, 3491, 106262, 88440, 79601, 33065, 142621, 167360, 148251,
    135931]
private theorem eq34 : m31 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [19384, 76488, 33737, 33403, 13701, 155358, 218, 150004, 131089, 49703, 25234, 18783, 39152,
    33880, 77860, 62408, 149277, 17649, 55802, 124700, 6198, 8240, 32943, 35345, 9116, 143761,
    41332, 133, 5776, 22024, 14936, 76834, 31083, 125645, 108902, 34824, 2407, 103948, 14781,
    15114, 27087, 147845, 22954, 56781, 114169, 95467, 2741, 161221, 2847, 9804, 165521, 28319,
    33065, 142621, 167360, 148251, 147460, 213636, 143291]
private theorem eq35 : m31 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [23503, 17091, 17106, 30719, 5534, 17143, 31500, 30720, 46238, 50337, 17266, 29706, 13713, 368,
    245, 281, 31063, 46050, 134996, 134237, 46384, 18751, 13806, 29820, 71976, 31676, 62777,
    14936, 6750, 31776, 97591, 6049, 31923, 1087, 13966, 30803, 62906, 62927, 49703, 79172,
    111434, 166488, 144158, 62847, 55806, 33282, 5935, 62793, 31604, 166021, 120816, 62825, 30764,
    561, 76609, 34420, 17489, 31909, 17738, 62959, 60687, 96756, 62559, 134312, 53133, 31983,
    158689, 55517, 6673, 39629, 39453, 23644, 144423, 193257, 125627, 62889, 113817, 31942,
    110296, 171858, 158352, 131008, 39532, 61304, 31820, 62995, 31744, 32618, 166418, 59698,
    63254, 165351, 92653, 68749, 51264, 144372, 56635, 1552, 34914, 63043, 56556, 40413, 111906,
    101556, 63157, 97742, 103948, 159397, 103851, 102144, 178170, 18988, 63013, 47201, 63267,
    178177, 2374, 90928, 98059, 46941, 26638, 40315, 14996, 18083, 122245, 63331, 73252, 161171,
    178146, 105870, 63509, 131739, 36077, 57332, 36551, 8656, 63648, 64118, 145940, 63676, 64137,
    137522, 14477, 121376, 32207, 64169, 98331, 64176, 64192, 54420, 14886, 64300, 134397, 27308,
    63769, 63785, 66587, 30419, 20568, 51624, 47406, 63846, 148034, 67931, 96641, 41689, 20645,
    8401, 71605, 8470, 24621, 120116, 63446, 60016, 143761, 27468, 140116, 23040, 24653, 41829,
    120911, 64003, 3148, 195262, 3164, 26816, 9312, 127938, 63692, 63708, 64149, 41393, 153307,
    90221, 32538, 101888, 102375, 64272, 103858, 66539, 41565, 134321, 15459, 15483, 63807, 41583,
    26973, 51531, 24079, 150548, 27103, 27128, 63952, 119894, 32669, 53352, 64044, 64058, 19141,
    36181, 110683, 9254, 30853, 41505, 60093, 143812, 49982, 40920, 40936, 184477, 42260, 202298,
    135366, 204539, 170598, 155972, 146141, 137699, 196943, 27550, 64464, 64495, 32278, 64503,
    209732, 64533, 66686, 64630, 223120, 64655, 128529, 27724, 218040, 218847, 10007, 220598,
    111313, 126342, 172177, 180369, 217796, 64761, 42862, 209167, 64822, 71291, 10138, 102698,
    99554, 57768, 10242, 125120, 114926, 205239, 126440, 203940, 189025, 208015, 64981, 106690,
    120364, 197465, 196100, 169936, 160511, 187130, 121084, 198336, 216334, 181099, 168693,
    182320, 160533, 209353, 75108, 196179, 205100, 122096, 170670, 211382, 94283, 221312, 152146,
    175168, 222163, 94333, 83953, 75282, 120448, 218764, 207600, 121930, 32339, 143048, 121117,
    37779, 133259, 31420, 184589, 133298, 216744, 121442, 58755, 96238, 218890, 138765, 119128,
    138780, 220613, 111351, 123795, 81061, 133449, 184843, 12132, 165079, 157985, 174286, 117419,
    29005, 107778, 103039, 75547, 175265, 205396, 208881, 159219, 114505, 195711, 208922, 170250,
    187072, 29129, 215380, 145359, 208179, 84267, 140938, 140957, 218768, 143242, 152458, 59085,
    208979, 114523, 205963, 181167, 184622, 198082, 65120, 121974, 65162, 170414, 114607, 65279,
    143291, 65305, 23313, 21475, 168782, 65343, 65359, 65375, 65385, 162429, 67154, 65392, 65423,
    211554, 164468, 31020, 29366, 65545, 65557, 208315, 65580, 186606, 173422, 45643, 174359,
    114654, 16901, 117885, 66971, 100930, 29545, 65759, 66983, 171508, 76349, 65833, 103243,
    195153, 168941, 13490]
private theorem eq36 : m0 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -2, 1) (1, 0, 1) c36 =
  m36 := by decide +kernel
private noncomputable def c37 : List Nat :=
  [17165, 23515, 19367, 25138, 13601, 25413, 23804, 49245, 153163, 31567, 18783, 33812, 103363,
    68666, 25498, 46096, 221, 38837, 30777, 52484, 121750, 23744, 136430, 50304, 65878, 62849,
    141533, 121238, 19481, 50817, 77860, 60556, 31962, 31269, 22650, 31344, 134152, 5840, 25855,
    55874, 524, 122787, 60496, 155358, 751, 34435, 1071, 60668, 111423, 610, 119539, 46677,
    108861, 39229, 24119, 1180, 39022, 23822, 24252, 196631, 120851, 47387, 71933, 62038, 24513,
    159362, 94658, 26059, 80664, 65994, 56373, 72573, 144167, 46539, 119512, 55904, 19847, 39828,
    110343, 90045, 150269, 84962, 66016, 59632, 52514, 81886, 23628, 31987, 63113, 70940, 66102,
    145011, 52628, 30931, 70957, 66218, 1197, 1302, 72509, 53325, 56981, 67828, 46884, 114103,
    7359, 63310, 66147, 35365, 41700, 63428, 20300, 20727, 119852, 69173, 135700, 66357, 23071,
    26722, 125097, 131812, 56938, 105783, 35625, 24343, 29871, 92785, 145007, 119754, 120935,
    183751, 85650, 23650, 23674, 66176, 122275, 168541, 161841, 77348, 8434, 110802, 145037,
    60742, 27379, 2531, 112244, 174854, 57078, 9166, 68934, 66394, 19123, 32144, 30266, 159550,
    33610, 47919, 105947, 18241, 47597, 14908, 66556, 67355, 42002, 30412, 91720, 118133, 184728,
    165220, 217217, 69500, 120175, 200980, 66671, 112414, 106289, 180385, 197075, 200039, 149184,
    219176, 138145, 128693, 53075, 218926, 212242, 139619, 194197, 220521, 133227, 32563, 16519,
    120528, 133540, 173105, 143162, 152397, 45150, 181327, 65038, 205992, 66792, 66812, 114576,
    148648, 208650, 210319, 194114, 38486, 215271, 170493, 103511, 222004]
private theorem eq37 : m36 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21531, 49164, 50275, 13701, 90775, 13748, 81169, 154929, 71944, 19561, 68768, 39758, 962,
    105181, 90528, 34940, 46202, 46273, 56042, 70769, 17551, 34339, 19591, 171934, 130987, 54092,
    66049, 15199, 141961, 31520, 52842, 61138, 144409, 186100, 191313, 18098, 2887, 153252, 72199,
    6288, 54111, 7161, 39907, 15699, 119887, 150774, 30967, 82327, 54984, 69327, 134559, 151221,
    91841, 132288, 146478, 190004, 61644, 11694, 122442, 152185, 172972, 18550, 175947, 139999,
    85428, 22287, 67402, 129530]
private theorem eq38 : m37 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [49164, 18706, 46036, 61026, 71944, 17394, 19561, 139912, 61023, 141188, 31838, 175544, 46203,
    25510, 68768, 18938, 113765, 34940, 154929, 962, 66093, 171934, 90529, 144409, 50971, 141961,
    76551, 932, 31048, 19591, 6865, 54564, 53202, 53242, 18098, 24478, 187138, 23743, 34491,
    130987, 7161, 39907, 102123, 67440, 62437, 105357, 63032, 27414, 141870, 150774, 30967, 69263,
    2887, 69327, 64217, 102507, 134559, 196559, 11694, 172972, 12666, 197093, 220549, 221117]
private theorem eq39 : m37 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [13562, 18710, 17423, 63, 46036, 150027, 130727, 59586, 90775, 17394, 23775, 55668, 33584,
    139912, 68500, 19561, 6073, 141188, 6726, 31520, 25510, 159357, 165641, 19786, 144409, 50971,
    66049, 179530, 46203, 1216, 31083, 31048, 70769, 61138, 14496, 183059, 6198, 34940, 35885,
    20237, 66380, 49646, 31570, 17551, 53242, 65977, 54111, 32005, 98036, 97714, 50494, 98660,
    113987, 141870, 41256, 9311, 69327, 8831, 134520, 68165, 123063, 57648, 196559, 121089,
    122179, 201086, 32355, 23200, 203617, 67527, 121143, 220549, 84866]
private theorem eq40 : m37 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [13562, 18706, 17423, 63, 50275, 33697, 161, 13701, 59586, 90775, 71944, 120912, 50290, 33584,
    25510, 13936, 70769, 165641, 90528, 66049, 46273, 31083, 56042, 19591, 50971, 46203, 31520,
    18854, 76834, 17551, 61138, 14496, 53202, 136909, 130987, 131120, 63245, 191313, 7718, 15199,
    31570, 159357, 25213, 54111, 7161, 72718, 86065, 102123, 26438, 135143, 26774, 8831, 134520,
    91841, 61644, 122179, 32355, 133326, 212526, 182509, 172972, 18550, 175947, 22287, 67527,
    144070, 65842, 129530]
private theorem eq41 : m37 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [18706, 46036, 23515, 13601, 60437, 153163, 49245, 55668, 61026, 103373, 130727, 141533, 31567,
    46153, 46203, 61023, 23744, 121238, 46096, 19481, 38837, 31570, 34570, 127220, 55874, 54564,
    141188, 71933, 5840, 165792, 139912, 121750, 84962, 17394, 33584, 33974, 23775, 614, 46538,
    30102, 18938, 67763, 6865, 24252, 32624, 154929, 1216, 1260, 31048, 119512, 39828, 31838,
    49646, 38862, 19561, 113765, 120851, 90529, 65977, 62963, 19847, 119570, 62567, 97653, 26059,
    65994, 50971, 135122, 25510, 53242, 90037, 193047, 67616, 67801, 70940, 1678, 46884, 120935,
    120895, 67654, 34491, 23628, 26240, 92785, 62148, 98036, 114103, 23650, 29979, 63032, 67872,
    179530, 68895, 7956, 105873, 69173, 135700, 150774, 187138, 68587, 102507, 67894, 134520,
    20033, 87745, 35625, 139960, 68165, 67909, 29867, 31717, 1302, 67701, 39890, 119723, 67724,
    47281, 97714, 40322, 81289, 168541, 131649, 150570, 53159, 111804, 67961, 141243, 56755,
    85933, 20296, 8013, 1872, 145037, 8486, 141870, 68934, 66394, 8551, 60518, 173572, 32144,
    176805, 157532, 149590, 69313, 31893, 50619, 166154, 98395, 66556, 42002, 81524, 52865, 71084,
    169118, 64336, 198127, 165220, 69525, 64449, 110693, 210320, 145160, 218314, 215641, 68201,
    57648, 170746, 130317, 149184, 199204, 66739, 43224, 106686, 53075, 196559, 11694, 121089,
    201086, 37548, 133227, 143030, 212092, 100216, 120528, 188477, 195403, 182527, 143183, 134703,
    221494, 68259, 65038, 133739, 195006, 155259, 203617, 115206, 68377, 209614, 29251, 193954,
    189432, 100823, 66940, 52413, 197093, 66953, 220549, 191679, 117848, 170503, 199572, 175431,
    214188, 220224]
private theorem eq42 : m36 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [49164, 17165, 17422, 25413, 153179, 18783, 25142, 30777, 50308, 23743, 71944, 62849, 68666,
    25498, 17706, 23804, 134152, 77860, 46677, 110343, 31269, 932, 76834, 34435, 92353, 50955,
    144409, 24119, 19885, 30931, 68768, 25855, 66093, 55851, 108861, 175544, 122641, 68521, 1197,
    962, 59632, 50934, 60556, 111423, 122787, 161563, 61903, 145007, 7359, 105447, 85650, 63310,
    119852, 64217, 102518, 144167, 46273, 38903, 34777, 144847, 130987, 56981, 68879, 102123,
    67440, 105357, 66147, 122275, 161841, 57078, 66218, 9166, 69189, 66357, 68572, 51436, 125097,
    35609, 90238, 134559, 91720, 82115, 69500, 66671, 194197, 220521, 32563, 65181, 210319]
private theorem eq43 : m42 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [13562, 49164, 19403, 17134, 13540, 18783, 60420, 25142, 79, 153179, 30777, 50304, 18831, 17706,
    5803, 1132, 68666, 17464, 62409, 932, 76834, 165150, 120837, 115599, 33899, 68768, 6073,
    55845, 34117, 110343, 32019, 31596, 962, 165641, 144409, 60572, 19045, 61903, 191322, 79316,
    105447, 98660, 105357, 22778, 212991, 47093, 150893, 56936, 102518, 86539, 38903, 1203,
    175544, 68713, 70840, 79290, 56291, 67467, 63924, 53472, 69189, 66357, 51436, 2846, 97245,
    155726, 222235, 69500, 64612, 174183, 162345, 194197, 92295, 147095, 221056, 175948, 182619,
    199486, 157415]
private theorem eq44 : m42 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [13562, 19403, 17134, 110616, 21918, 5631, 18783, 60420, 79, 141144, 5803, 17706, 136430, 1132,
    77860, 33256, 59586, 150027, 62849, 120837, 18831, 165641, 165150, 30931, 97359, 155358,
    144847, 25498, 38903, 81719, 55845, 196631, 175544, 191322, 33903, 144167, 68521, 81646, 1197,
    61138, 6160, 6993, 61903, 155421, 105286, 90951, 98660, 26463, 66298, 141609, 66380, 47093,
    36583, 102518, 63, 68500, 86539, 31596, 76834, 1203, 6454, 115611, 70840, 135819, 167988,
    46989, 49837, 56291, 212983, 2847, 150893, 56936, 87084, 112113, 109043, 160560, 11782,
    194197, 147095, 28982, 175948, 143162, 38084, 213636, 168176, 45367, 100837]
private theorem eq45 : m42 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [13562, 17423, 19367, 21918, 25413, 23804, 18783, 76465, 52484, 524, 25138, 221, 136430, 150027,
    68666, 134152, 77860, 31269, 60496, 25498, 97359, 62849, 165150, 33256, 50304, 159357, 111423,
    46677, 31962, 110343, 30931, 6073, 25855, 55851, 52824, 196631, 144409, 7704, 63, 59586,
    68500, 144167, 76834, 31083, 1197, 165641, 6198, 119852, 66380, 25898, 18874, 38903, 61138,
    122787, 53325, 67828, 7359, 50494, 90951, 149892, 63310, 49837, 20237, 122275, 63428, 112021,
    174854, 57078, 113987, 9166, 66357, 171707, 41256, 24511, 2847, 91720, 118133, 194197, 32563,
    32355, 16519, 133540, 143162, 177113, 213636]
private theorem eq46 : m42 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [19403, 18710, 13562, 46036, 63, 60420, 153163, 110616, 25413, 5631, 103373, 18783, 140018,
    21918, 25138, 59586, 5803, 76465, 18723, 101204, 31567, 33256, 150027, 46203, 313, 97359,
    77860, 84962, 31596, 136430, 81646, 120837, 25510, 17722, 62849, 62408, 68500, 71933, 31570,
    1216, 81719, 127220, 165150, 23744, 67582, 159357, 1055, 165641, 108902, 23775, 25498, 155358,
    86539, 76834, 61138, 85012, 33899, 144167, 1132, 6198, 135819, 7889, 17394, 18831, 31083,
    38903, 25855, 119512, 141188, 32624, 149277, 193047, 67616, 70940, 90951, 30931, 1260, 31048,
    33584, 80690, 65977, 6993, 131120, 25958, 50971, 26240, 122163, 30102, 6073, 1197, 147800,
    120851, 105394, 53325, 120935, 136141, 26463, 120895, 29979, 49837, 35345, 144857, 66298,
    7956, 139377, 63428, 35383, 20300, 66380, 2898, 134520, 81524, 112113, 110519, 68165, 33264,
    158167, 26003, 139912, 90045, 98660, 46989, 81289, 158406, 9116, 68934, 173572, 27221, 18233,
    145957, 2847, 15373, 9359, 73819, 114759, 104697, 87745, 41592, 27525, 27552, 127238, 145160,
    57648, 130317, 9956, 189022, 83108, 43224, 196559, 210433, 114474, 160560, 194197, 120528,
    164122, 164142, 143162, 221494, 38084, 65038, 170921, 170679, 213636, 155292, 45367, 29251,
    29429, 210842, 220549, 191679, 209038, 101096, 220224]
private theorem eq47 : m36 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [19367, 121238, 524, 13601, 23515, 25520, 141533, 134152, 23804, 60496, 52484, 121750, 5840,
    165792, 111423, 119570, 31269, 24513, 55851, 125782, 31520, 196631, 610, 19786, 72573, 67654,
    8013, 90775, 70769, 183059, 19847, 39828, 23628, 31962, 92785, 59648, 35885, 178132, 145037,
    2531, 174854, 135700, 32144, 9311, 31893, 26918, 67894, 69525, 64449, 149184, 143030, 212092,
    189337, 68377, 189432, 170493]
private theorem eq48 : m47 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [134820, 17134, 19517, 60437, 121238, 13601, 141533, 61023, 70717, 121750, 34570, 165792, 68521,
    105286, 76867, 144847, 6160, 62963, 196631, 19847, 597, 155444, 614, 191322, 46884, 47093,
    300, 18938, 1203, 23618, 101475, 52528, 67701, 52616, 135700, 60518, 158215, 32144, 31893,
    163275, 11782, 75191, 212092, 118545, 5324, 28982, 217909, 168176, 68377, 189432, 100837]
private theorem eq49 : m47 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 20 m49 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [32, 134820, 19384, 134141, 18681, 13568, 17134, 50290, 13601, 13683, 60437, 218, 161, 134772,
    70717, 1114, 24513, 72306, 54564, 144847, 124700, 155444, 32943, 13701, 18930, 62963, 19847,
    597, 614, 101475, 191322, 105286, 96637, 27087, 22954, 178132, 60518, 162256, 2131, 11782,
    222443, 68377]
private theorem eq50 : m47 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [19384, 50290, 19517, 23743, 19367, 18681, 13568, 121238, 524, 141533, 134152, 13601, 23513,
    23804, 25520, 161, 13683, 52484, 46539, 24513, 111423, 18064, 1203, 14496, 60668, 55851,
    125782, 105286, 15579, 72573, 90775, 6160, 23628, 31962, 25310, 31767, 141853, 178132, 145037,
    114865, 174854, 135700, 8776, 98831, 31893, 26918, 155742, 75191, 189337, 189432]
private theorem eq51 : m47 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [18710, 13562, 50290, 63, 23513, 46036, 19367, 25138, 17423, 13601, 25413, 153163, 23804, 161,
    76465, 130727, 21918, 18783, 103373, 23743, 150027, 59586, 134152, 23744, 31567, 141533,
    52484, 121238, 25498, 49646, 68500, 33256, 25520, 90775, 136430, 159357, 120837, 23775, 50817,
    524, 5840, 25855, 120912, 155358, 121750, 32517, 31269, 6073, 60668, 122787, 31962, 139912,
    751, 71933, 62408, 46539, 76834, 70769, 17551, 24513, 14496, 111423, 6198, 65878, 24343,
    33584, 81719, 183059, 120851, 108861, 72573, 67655, 144167, 1180, 29871, 61138, 165641, 23822,
    90045, 65977, 80664, 50971, 7704, 31767, 29979, 31520, 25510, 17722, 67909, 30102, 31083,
    1197, 119512, 196631, 94658, 23628, 63245, 53325, 109171, 191313, 32005, 1488, 32032, 149892,
    98660, 26463, 30931, 40322, 144857, 63428, 27110, 119852, 113987, 135700, 66380, 26726, 8831,
    134520, 81524, 39828, 131120, 92785, 72718, 114103, 7359, 50494, 90951, 26401, 26438, 23654,
    120895, 115639, 63032, 168541, 56755, 158406, 20300, 178132, 20727, 145037, 2531, 174854,
    66330, 69173, 9166, 141870, 119873, 57134, 26774, 32144, 119944, 30282, 33610, 15373, 31893,
    26918, 171117, 2898, 30412, 162312, 91720, 19173, 68165, 123063, 194349, 57648, 149184, 83108,
    53075, 120396, 122179, 194197, 212092, 32355, 120501, 16517, 133326, 23200, 133540, 212526,
    189337, 120576, 67527, 170921, 66812, 113474, 121143, 189432, 220549, 170493, 141490]
private theorem eq52 : m36 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [17165, 19384, 33697, 50275, 221, 68666, 125303, 50836, 50304, 55904, 46677, 46096, 68514,
    13936, 55874, 24252, 7161, 15199, 66218, 30777, 34435, 25213, 86601, 39229, 70940, 15573,
    7718, 183751, 114865, 66313, 8776, 56910, 42040, 32311, 4939, 18593, 216052, 181627, 206052]
private theorem eq53 : m52 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [140018, 55668, 18723, 60420, 68666, 5631, 31344, 30914, 7889, 31570, 55904, 98036, 84962, 1216,
    31048, 1055, 141188, 39229, 8013, 56910, 67894, 46203, 17394, 34435, 53242, 25958, 70940,
    135828, 35383, 68934, 173572, 2064, 30381, 127972, 177342, 196559, 120528, 65038, 170679,
    193954, 84866]
private theorem eq54 : m52 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [19384, 13568, 55668, 19517, 18723, 140018, 13683, 31596, 39389, 60420, 50836, 30914, 7893,
    32484, 108902, 68514, 1216, 17394, 31048, 61892, 18064, 98036, 135828, 7795, 5631, 110616,
    101204, 46203, 33264, 1055, 136014, 141188, 6993, 125782, 25958, 70940, 18923, 27370, 141853,
    35383, 114865, 68934, 8776, 42040, 127972, 75191, 170679, 189448, 215269, 181627]
private theorem eq55 : m52 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [19384, 13568, 50275, 18723, 140018, 13683, 39389, 50836, 125303, 31344, 30914, 7893, 131079,
    108902, 60420, 68514, 1216, 55904, 61892, 18923, 135828, 15199, 56910, 5631, 30777, 13936,
    1055, 136014, 39229, 125782, 25958, 7718, 7795, 114865, 207831, 68934, 119910, 8776, 30381,
    42040, 78591, 12666, 189448, 215269, 181627]
private theorem eq56 : m52 ||| fastAccum 4845 maskTab 14 pool (4, 0, 4) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R08.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-4,3) (1,0,1) R08.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-4,1) (1,0,1) R08.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-8,1) (1,0,1) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-8,3) (1,0,1) R08.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-4,1) (1,0,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (4,0,4) (3,-8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-8,5) (1,0,1) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-8,7) (1,0,1) R08.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-4,3) (1,0,1) R08.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 19 dirs17 dirs19 (4,0,4) (1,-2,-1) (1,0,1) R08.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-8,-3) (1,0,1) R08.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-8,-1) (1,0,1) R08.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-8,-7) (1,0,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-8,-5) (1,0,1) R08.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-8,-7) (1,0,1) R08.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-8,-5) (1,0,1) R08.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-4,-3) (1,0,1) R08.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-8,-3) (1,0,1) R08.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-8,-1) (1,0,1) R08.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-4,-1) (1,0,1) R08.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-2,-1) (1,0,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-8,5) (1,0,1) R08.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-8,7) (1,0,1) R08.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-8,1) (1,0,1) R08.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-8,3) (1,0,1) R08.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-8,1) (1,0,1) R08.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-8,3) (1,0,1) R08.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-4,1) (1,0,1) R08.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 19 dirs17 dirs19 (4,0,4) (-5,-8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-8,5) (1,0,1) R08.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (4,0,4) (-7,-8,7) (1,0,1) R08.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 19 dirs17 dirs19 (4,0,4) (-3,-4,3) (1,0,1) R08.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 19 dirs17 dirs19 (4,0,4) (-1,-2,1) (1,0,1) R08.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 19 dirs17 dirs19 (4,0,4) (0,-1,0) (1,0,1) R08.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 19 dirs17 dirs19 (4,0,4) (0,-1,0) (1,0,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo1.R08.NegY
