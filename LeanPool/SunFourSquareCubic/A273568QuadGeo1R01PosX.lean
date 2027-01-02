/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R01Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R01.PosX
/-- Packed bitset 0 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask0 : Nat := sunMask% [
  "464ffffff040464ffffff10042444cf6f888cfff88cacf0fc248facadff8cee402f240b24f42ff5f53115f",
  "515557f00042562263617137f060f2g19/27af2f8ef8fffecfaf06f82fafe8afff106f4f202f260f2ff611",
  "3f3711ff1f117f46446f0e003f0100660ff02ff111378988af010827019ff689b8fef9ccaf01f82f8f98ae",
  "ff446645242603f426g12/55513fffffff010036g108/60f0f47151f7ffffffe88fffffffff608ff4fffff",
  "ffc8efc74fcf4effafcff01f664f0f4f204f46f11f5f111f77511ffe000f56222f6ffffff0020260120248",
  "8a8ff2020260faf24fffffff8acbc22faf68fa8acffa8eed0242f02f424f43f3f3133f715313f466465002",
  "034g109/00ff4100066108074988def1f1175108ff49888fcf889ec10f96f9faafcff2266502f64322464f",
  "fffff3313f5ffffff100065ffffff47156472312642ff6fce99af42fff6429f24ea99fcfa99ac42f924cf9",
  "9acff9977623f2446f524771135g12/4f1335f25135008fe4ffffff00ff24d99fbf999fbd1fff35898ffdf",
  "88fac11ff35ffafaeff0f664f2f24020f2f241ff5ffffff9d9fbf001f35000f34ffffff00f82e99f9bd98f",
  "8bf00ff2411ff359bf9fdfffcecf1ff358ff8acfff06640f0f4f2f42424f13fb9f9fdffffff00f02500f13",
  "5208a6404c82600f8af89c8ff008ffcffffff988afff8f8acffffff8f8facff886640af2402fc24ff99353",
  "199f515993f908e2509e834f4f464f4f666f4c465feefeff4c464f6cf64fccdfcfcceecf4fc64ffccedffc",
  "666f4e464f6ccfff4d575fdd5fdffd57fffe767f4c475f11f75f55577f9d9fdfdfdfff11175f59ff5f999f",
  "df9f9fff3f9f5ff99fdff11f7f13f75fb37f7f73b77f391f5f5117ff11175f5117f2f6f662f2f262f2a26a",
  "fbaaf2f2a362faf26effefeffaabe6ffa26afeaaeff6a666faaff2f2e262f3b37ff3bf7bf3bbf2f2a37ff7",
  "e76f5ff7f0ffaff1ff23ffefabf04f23fffffff8dfefffefabf06faff8ffebffff27f44ff3f46f7ff25ffb",
  "ff5f7ff17f73f04f23f44fa7f3f33771ff1371f11379f99bf9f9bbf5f9f3fbfbfffff99bf3ff93f9f9ffff",
  "f117fdf757f1ff5377fd5773f11f75f193f3f11f71f1137f080eff08027f08024f898eff2a226f19f3ff9b",
  "9fdf888acf7fd75ff98afff8066f0a224fa8cacf4d57ff1bff5g13/084b5f0cfff3ffff7204ff5b8effff1",
  "4ff560cfffefcffdf8effdffffffefcffdff4ff7627fff22fff534fffd717ff53f7fff22cff7204ff50f08",
  "740f08fe4f4c649f9dbf0f08247fbf378f89feff89fc1ff9f58f88acff0866cfa8ac0f4c242f3bf7ffffff",
  "1ffd3f0f283dffffff"]

/-- Packed bitset 1 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask1 : Nat := sunMask% [
  "464ffffff000464ffffff10042444cf6f888cfff88cacf0fc248facadff8cee402f240324f42ff5f53115f",
  "515157f00042522263617137f060f2g19/27af2f8ef8fffe8faf06f82fafa8afff106f4f202f260f2ff611",
  "3f3711ff1f117f46446f06003f0100660ff02ff111378988af010027019ff689b8fef988af01f82f8f98ae",
  "ff446641202603f426g12/15113fffffff010036g108/60f0f47111f7ffffffe88fffffffff608ff4fffff",
  "ff88afc74fcf4effafcff01f660f0f4f204f46f11f5f111f77511ff6000f56222f6ffffff0020260120248",
  "8a8ff2020260faf24fffffff8a8bc22faf68fa8acffa8ee50202f02f424f43f3f3133f715313f466465002",
  "034g109/00ff41000661000749889ef1f1175108ff49888fcf889ec10f96f9faafcff2266502f64322464f",
  "fffff3313f5ffffff100065ffffff43116472312642ff6fca99af42fff6429f24ea99fcfa99ac42f924cf9",
  "9acff1177623f2442f524771135g12/4f1335f21135000f64ffffff00ff24999fbf999fbd1fff35898ffdf",
  "88fac11ff35ffafaeff0f664f2f24020f2f241ff5ffffff9d9fbf001f35000f34ffffff00f02699f9bd98f",
  "8bf00ff2411ff359bf9fdfffcecf1ff358ff8acfff06640f0f4f2f42424f13fb9f9fdffffff00f02500f13",
  "5208a6400882600f82f8988ff008ff4ffffff988afff8f8acffffff8f8facff886640af2402fc24ff99353",
  "199f515993f108a2501a834f4f464f4f666f4c465feefeff4c464f6cf64fccdfcfcceecf4fc64ffccedffc",
  "666f4e464f6c4fff4d575f5d5f5ffd57fffe767f4c475f11f75f55577f999fdfdfdfff11175f19ff5f999f",
  "df9f9fff3f9f5ff99fdff1177f13f75f33777f73377f311f5f5117ff11175f1117f2f2f662f2f262f2a26a",
  "fbaaf2f2a362faf26effefeffaabe2ffa26afaaaeff2a666f2aff2f2e262f3b37ff3bf73f3b3f2f2a37ff7",
  "e76f5ff7f0ff2ff1ff23ffefabf04f23fffffff8dfafffefabf06faff8ffabffff27f44ff3f46f77f25ff3",
  "f35f3ff17f33f04f23f04f27f3f33771ff1371f11379f99bf9f9bbf1f9f3fbfbfffff99bf3ff93f9f9ffff",
  "f11775f75771ff5377f55773f11f71f113f3f11f71f1137f0806ff08027f08024f898eff2a226f19f3ff9b",
  "9fdf888acf7fd75ff98afff8066f0a224fa8cacf4d57ff1bff5g13/08435f04fff3ffff7204ff5b8effff1",
  "4ff520cfffafcffdf8effdffffffafcffdff4ff7627ff722fff534fff5317ff5377fff224ff7204ff50f08",
  "740f08f64f4c649f99bf0f08243fbf378f89feff89fc1ff9f58f88acff0866cfa8ac0f0c242f3bf7ffffff",
  "1ff93f0f2835ffffff"]

/-- Packed bitset 2 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask2 : Nat := sunMask% [
  "7g38/dfffffdg20/7g18/5fdff37g22/7feg23/effffffdffffdfffeffefffffdffffffff6ffeffffeffff",
  "fddfffffdg21/7g18/dg10/dfffffdffffffdfffbfffffffdfffffffff7ffffff7g143/7feg16/bg10/eeg",
  "11/bffffffefffffbg11/efff6efffffbbg10/bg22/7g12/bg35/bg16/7g10/75ffff3fbg129/7g11/bg12",
  "/dfffffffbfffffbffbffffffffbffffffff7ffffff7g35/7ffff7g11/efbg10/edffffefdffffffffeffb",
  "g26/7799g27/eg71/6fffff6g34/eg59/6g11/6g31/affffffcg10/dg18/bg40/99fffdddffbfbbg15/7fe",
  "fffffeg22/cffffdfdg16/ddg11/eg16/ddg22/bffffdfdg21/ddffffffbfffffbg10/bg29/dg23/efff7f",
  "efffffffffbfbg23/bbfffffag22/eg17/bbg59/bffeffeffbg24/dg28/bfbffffffdg10/dg24/dffbffbf",
  "fffdg36/bg17/eg27/dfffffffbfffffdg27/efffff4fffff5g53/eeg10/dg12/dg21/bg37/eg11/dg27/b",
  "fffffffbfffffffffeg11/2g11/3g17/"]

/-- Packed bitset 3 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask3 : Nat := sunMask% [
  "7g84/5ffffbg23/7g318/7g113/7g77/dffff3g234/7ffff7g24/eg16/eg1008/5g220/3g17/"]

/-- Packed bitset 4 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask4 : Nat := sunMask% [
  "g39/dfffffdg101/dg29/effffeg269/bg48/effffeg53/bg35/bg347/bdg244/effffffeg70/bdfffffdf",
  "fffbg18/eg65/eg40/bffffffdg46/bg59/eg65/eg143/bffffffdg35/dg65/eg41/dg178/eg47/bg51/"]

/-- Packed bitset 5 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask5 : Nat := sunMask% [
  "7g38/dg50/bg23/7g32/dg47/dg68/bg170/eg47/eg17/eg272/bg95/7g32/dffffffffeg173/eg110/cg7",
  "1/dfffffdg23/eg35/dg29/eg17/dg134/7g44/eg104/eg68/dg101/eg260/bg29/2g11/3g17/"]

/-- Packed bitset 6 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask6 : Nat := sunMask% [
  "g116/eg23/eg41/eg70/dg179/7g18/bg71/bg22/7g12/bg64/dg161/dg77/7g18/bg10/eg77/eg216/ag7",
  "7/bg11/bg16/7g30/eg77/bg113/eg11/bg53/eg17/bg262/dg47/4fffff5g53/eg84/eg99/"]

/-- Packed bitset 7 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask7 : Nat := sunMask% [
  "g39/dfffffdfdfffdfdfffffffffdfffffffdg21/dg16/53ffff1g23/afeffffcffffcfefffffefffefeff",
  "f98effff66fffef6fff13g10/117g15/0g17/afafffffffff9ffffffffeffcfafffffafff9ffeff4fe6fff",
  "fbeffffeeg14/dfbg124/1ffff53g10/ag14/efffffffffefefffcfefffafeff89fefffef6ff6ff6ff51ff",
  "ff11f7g38/bg11/bfbg21/bfbfffbg13/bfffffffffbg138/0g12/eg12/cfffcfcfff9effff9fffffafcff",
  "f26effffeeffffedfffffffffbfdg20/b5ffff3dg10/bg11/9ffffffdffff9bfffff9ffffd9g22/11g28/a",
  "g17/bg14/dfffffdffaffcfffffdffffffff2f66ffff64ff6fffffbg11/bg24/cg12/bg11/bffffdg12/bf",
  "fffcaffff466fff6ffffff26fffdfffffdg22/ebffffdeg10/eg18/effffffeeg10/eeg10/66ffff66ff99",
  "ffff99ffff99g34/efeg11/ecfffffcffefecfffffcffdffdffcfeefffffcffffffffdffdffdffdffdg17/",
  "bfffff5g23/bffdfffffdg11/dffbfffff1ff7ffff75ff7ff7ffffffff9ff5ff1f7g35/ag11/affffefeff",
  "fbbfffffaefffeaefffaeeg10/affffbbffffbfffffbbg22/ag29/eg23/ag47/3fffffdg12/bg11/bg10/d",
  "fffffdbg10/17ffff77fffff37fffffffff1f7fff93g15/85ffffdg23/9g11/8efcfffdfdff9cffff9dfff",
  "ff7f5ffeg11/bg23/cg17/eg41/cg48/bffff38g22/bfbfffffffffa9fffff9ffffe8afffb9fffffeffff7",
  "f3g16/dg14/"]

/-- Packed bitset 8 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask8 : Nat := sunMask% [
  "g39/dfffffdg47/dg16/77ffff7g30/dffffdg24/6ffffeg17/9dg16/eg17/eg23/dg11/dg35/dg126/7ff",
  "ff77g10/bg36/bg11/effff6g11/b9g40/bg35/bg29/bg138/eg29/efffffbg11/bg29/bg23/7ffff7g71/",
  "99g244/effffffeg10/eg18/eg40/99ffffb9ffff9dg70/dg35/dg17/bg53/bg29/bfffff9g60/bg41/bg2",
  "9/eg29/eg77/dg35/dg41/9fffffdg17/7g106/eg17/eg95/7g99/"]

/-- Packed bitset 9 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask9 : Nat := sunMask% [
  "g71/dg38/73ffff1g35/dg17/99ffffff6fffff6g15/99g16/3g19/eg21/dfffffffafffbfffff4fefffff",
  "beg20/dg126/1ffff57g47/bffff99fffffff6fffff6ffffffff99g96/bg148/5g25/cfffffefffdg11/bf",
  "ffff2feg10/edfffffffffbg23/7ffff7g71/99g28/bg32/dffffffffbffdfffffdffffffff2ff6g26/bg2",
  "4/dg24/bg17/bffffdbffff46g22/dg23/bffffdg62/6ffff6fffdbffff9bffffd9g36/eg12/cfffffefff",
  "ffdfffffdffdffdffdfeefffffcffffffffdffdffdffdg20/bfffff5g47/bfffff1ff7ffff75fffff7ffff",
  "ffffbffdff9g37/eg11/bffffffefffbbfffffafffffbffffbeeg10/affffbbg10/bbg76/ag47/3fffffdg",
  "35/dg17/17fffff7fffff37fffffffff9fffffdbg16/5ffffdg38/dfffffdff9fffff9dg106/cg48/bffff",
  "3g25/bg10/9g12/bfffb9g44/"]

/-- Packed bitset 10 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask10 : Nat := sunMask% [
  "g39/dg70/73ffff7g30/dg29/6ffffeg17/71g16/5g41/dg11/dg35/dg126/5ffff53g47/ag22/51ffffd9",
  "g245/ag29/eg11/bfffffag29/bg23/7g47/9fffffbg23/1g250/deg70/dfffffdbffffd9g70/dg29/dg29",
  "/5g65/7g11/dfffff5g54/efffffbg35/bfffffbfffffbg53/eg71/3fffffdg35/dfffffdg41/9g17/5g47",
  "/dg17/7g40/dg113/78g35/9fffff9ffffeg51/"]

/-- Packed bitset 11 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask11 : Nat := sunMask% [
  "g110/53ffff3g35/cg35/13g10/9bg16/cg17/eg11/dg11/cg47/dg126/7ffff57g10/bg48/effff6g11/1",
  "7g40/bg204/3g35/bg11/bg29/bg28/7g23/9g11/dg35/1g245/ebg77/bffff9bffffdbg34/eg35/dg23/d",
  "fffffdfffffdg17/bfffff5g23/bg23/bg29/9g66/bg47/bg23/bg101/3g65/7g17/3fffffbg16/87g28/9",
  "g12/eg10/9g71/eg95/3g23/bg41/7g33/"]

/-- Packed bitset 12 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask12 : Nat := sunMask% [
  "6ff6g26/efffffaffcfffffdffffffffaffeg26/bfffffbffdg11/6ff3fb3ff2f2g21/effffffffdffffff",
  "ffaffaffeg13/27ffff2fffffffffbfb9ffbff9ffffffff6ff0ff3f7g17/efffffffffeg17/bg41/7f7fff",
  "ffffff6g113/6ff7ff7f73g10/ag23/bffffffeffeffag11/6ffffffff7f73ffffbbg14/6ff2g22/bg33/b",
  "fbg11/bg11/bfffffbg15/bg131/bfeg18/afffffbffbffbffffeag10/6fffff6fffffffffbffbg20/6ff7",
  "g26/efffffeffdffffb9ffeffbg16/3fffffffff7fb1g23/bffffag17/bg23/bg23/6g11/7g11/bg125/ef",
  "ff7fecg10/eag14/bffbg14/bfeg11/bg11/bdffbfb9ffffb9ffffffff7ffcfffffeg16/eg18/dg11/efff",
  "ffdg11/eg17/dfffffdg11/cg110/3fffff3g11/bffag23/bfffffafffffbg11/effffffffbffffffffbff",
  "fffbg11/eg23/bg14/effeffffffffaffeg26/ag23/efffffbf33ffbffdffffffffbfbbg14/bffffffffdg",
  "35/dffffffff7f79ffffffffbffffffff6g17/cg47/6g11/7g44/bfeg15/eg17/efeg21/bg11/3f7ffffff",
  "fffag11/2f28ffffffffbffdg23/dffbffbffffe8g10/aeffffffff2f7fffffffff3ffdg14/"]

/-- Packed bitset 13 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask13 : Nat := sunMask% [
  "fff7g35/dg74/7g32/dffffffffaffeffeg29/bffdg68/bg218/efffffeg23/7g260/bg38/eg26/bg26/7g",
  "35/dffffffffeg284/cg71/dffbffdg23/eg35/dg29/eg17/dg128/7fffff7g44/eg104/eg59/bff7fffff",
  "dffffffffbg92/6g77/7g44/bg35/eg62/eg38/bffffffffeg11/effffffff3g29/"]

/-- Packed bitset 14 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask14 : Nat := sunMask% [
  "g39/cfffffdg65/7g35/dg11/bg17/7g23/bg233/7fffffbg47/ag23/3fffffbg275/eg11/bfffffag29/b",
  "g23/7g35/dfffff9fffffbg29/1g251/eg77/9fffffbg71/dg11/eg17/dg173/bfffffag35/bfffffbg53/",
  "eg71/7fffffdg35/dg47/bg17/7g65/7g155/8g41/bg56/"]

/-- Packed bitset 15 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask15 : Nat := sunMask% [
  "g30/eg23/eg29/bg29/6g32/dffffffffbfffffeg47/7g35/eg17/bg53/7g119/7g47/effeg20/7ff7g20/",
  "7ff6g257/effffffffbffffffffeg26/bg53/effffffffdffffffffeg284/cg44/bg29/bffdg17/eg71/eg",
  "17/dg17/eg116/7g14/eg29/eg17/eg35/eg41/effffffffag68/dg179/7g44/bg35/eg47/bg11/7g11/bf",
  "fdg26/bg59/"]

/-- Packed bitset 16 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask16 : Nat := sunMask% [
  "g39/dfffffdg101/dg11/ag22/eg252/7fffff7g10/bg30/efffffbg11/6g11/3ffffbbg40/bg35/bg29/b",
  "g174/bg11/bg29/bg23/7g47/bg28/b9g244/effffffeg70/bdffffb9ffffbbg17/eg35/dg17/dg11/eg17",
  "/dg173/bg41/bfffffbg65/eg58/bffffffdg35/dg47/bg17/6g77/7g142/ecg35/dfffffbfffffbg11/eg",
  "38/"]

/-- Packed bitset 17 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask17 : Nat := sunMask% [
  "g39/dfffdfdg29/dfffffdg11/dfffdg11/757fff67g23/effffffcfffecg12/dg16/6ffff757g10/ddfff",
  "64g29/cg10/ddffffdfeffffceg10/dg12/6fffff6g15/ddg124/4f4fff55dg10/bg10/ccg10/efffffeg1",
  "9/4ffff74fffffffffd9ffffd9dfff60g16/66g10/cag22/ceffffeffffffbg28/dbffffdffffff6g124/5",
  "f7g21/dfffffffefffffffffeg35/7f7fffffffff6g17/67g10/ebg10/edg16/effffff9dg17/5fff71dg1",
  "6/dg126/cg29/dg17/dg17/6fffff7fffffdg21/7aefffffefffffffffddg17/cefffdfeg29/dffffbdfff",
  "f9dfffd9dfff7ag10/5fffff5g24/cffffdcfffffdg11/dg17/effffdffffffdfffffdfffffeg10/dbffff",
  "d55fffffffffdg17/dddg16/bg23/bffff797fffffffffdg18/eg11/bg11/effffffeffffbg29/eg11/bff",
  "fffbfffffag28/eg17/dfefffefeg33/dfffff5f7fffffffffcg119/484g27/ddffffdbfffff8eg10/bg17",
  "/ecfff4f7fff5bg40/eeg10/cefffffdg40/cg17/eg18/6g29/ag35/6fffff7g27/"]

/-- Packed bitset 18 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask18 : Nat := sunMask% [
  "g140/eg11/eg35/7g64/dffffffeg46/dg125/7g18/bg10/ceg10/eg47/dbg23/7g11/bg226/dg84/7g11/",
  "bg10/eg294/ag77/bg10/dbg16/7fffff7g24/eg77/bffffd7g28/dg78/eg11/bg53/eg17/bg52/dfffffe",
  "g174/eg28/dg12/eg29/effff5g59/eg84/6g71/7g27/"]

/-- Packed bitset 19 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask19 : Nat := sunMask% [
  "g110/dfffff7g35/cg35/5g11/dg35/eg11/dg11/cg47/dg131/7g11/bg11/dg41/7g11/dg41/ag35/bg27",
  "5/7g11/bg11/dg23/9g23/1g245/eg83/dfffff9g47/cg23/dg29/dfffffdg17/bfffff7g47/bg29/dg65/",
  "bg29/eg17/bg233/8g29/dg95/eg95/7g65/7g33/"]

/-- Packed bitset 20 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask20 : Nat := sunMask% [
  "g39/dfffffdg47/dg16/7fffff7g23/effffffdffffdg29/6fffff5g11/ddg58/dg11/dg35/dg143/bg11/",
  "cg36/eg58/bg35/bg275/7g23/dg47/9dg244/effffffeg70/bdffffddffff9dg70/dg29/dfffffdg17/bf",
  "fffffdg46/bg29/dg29/eg11/bg23/bg29/eg17/bg233/aeg28/dg11/dg11/bg17/eg65/eg83/6g71/7g27",
  "/"]

/-- Packed bitset 21 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask21 : Nat := sunMask% [
  "g109/7g41/eeg34/77g16/76g29/eg10/dg12/eg46/dg125/6g18/bg10/dg11/eg53/7g53/efffffeg41/d",
  "g155/dg17/eg47/7g30/bg10/eg17/eg276/ag40/dg47/dbfffffeg10/7g30/efffffeg35/eg23/eg11/bg",
  "179/eg17/bfffffeg46/dfffffeg53/dg119/7g29/dfffffdbg89/eg10/cg156/7g27/"]

/-- Packed bitset 22 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask22 : Nat := sunMask% [
  "g12/99fc8858fc40143f00100410900f1f53f511980403500f00f005f2f9fdf9ffffffb88d883227f21404",
  "0g26/8f4000ff04000af0033fb33f38f02f2800040a001428904119153f9f999ff9f9900c0047f91f10480",
  "4g25/1ff4031ff242182f0218001abb3f331a80021800037a3af2180042fbfbbf9f9f9b9808023820f21d0",
  "00g133/00fc005ff8408f2f00020c10f00f0242982055df554f0800111953fff9999f9f99000a202008f2f",
  "7191g25/21f50009f0f199af8889205083af0203f000012001533f110f304fffffff9fbf9f8db8882120f0",
  "45744g133/81f440ddf555f12f50810050f14f42c7c54f8100c1c10840810042f9f9d9dfdffd898040b100",
  "f085044g25/00f40f0cf040002ff0080210a00f0202f000804001400f00000042g12/1100002100f014000",
  "g31/c8ffc889afd8a8ffd8aabfefaaafcc8fffc9c8afcf8aafcafbffd99fbfdbffffffafaff8fcbfcg25/9",
  "8fc8bccfdfefffffff8ff9a8aff8a8afcfa8cff8bccfcaac8fccaf9fddbdfff9bffffffaffdfafcfc8g25/",
  "88fcff08f8ff88afff00f0ff808fff0280ff000fff4008ff0000fff9f9ff9f9fff00ffff2f0ffff4f0g26/",
  "ccfffccfffccdcffcffdcffecccfcececffccccfcdcfcffdcfcfdefdffdddfdfddffffcceccffceeeg27/8",
  "8fd8d08f0450d3f0d08101f9f1f1f0a940519f11549182f081047f9f99dbfbfbf081065f810f50f940g25/",
  "abfffaaafaeaaaffafaafabafaffaafafabfbffaefeafaaffafaebfbfbbbbfffbbffffaaeefeffaefaag25",
  "/22f6762af6f6f66f76f22276a22f7f2fa277aaaaffffffff222a76fffbffffffff2262762f22ff26f27g2",
  "5/b0f5b0f9f1f188bfb8911f31800f329281f48001f1c02930800172fdfdfd9f9fb9800136f029f08f013g",
  "26/0f518f8f14af02f08f8f118f01f0bf2c10ff8a989f2fb2af999daf9fd9bff9f99fffffff44ffcff210g",
  "25/6ff6674cf4f7446f67ccccffc46f6fffffff4f4467f44c7744c467ffffffffdfff444667644ff7f444g",
  "26/0ff4800ff1d00f3f818f9c988f1fc24fdfc48f1f814f1af09f99cbfff9999fbfd9ffffffff14f02ff2a",
  "g13/"]

/-- Packed bitset 23 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask23 : Nat := sunMask% [
  "g15/dfddffdfdffffbfffffffdbffbg10/dffffffbdfffffffbfdfdg22/bg28/7f75ff1f77fbfff7ffb37f",
  "f9f3fffb9bdfff7f7ffbfbf5f9177ffffbfffffbd7fd3fdffffff7fd17g25/5ffff75ffff7ffbfbf7f3f3f",
  "fffffffbbfbfffff77ffbfff7f5ffffbffbfff9fffff1fbfffffffff9fbg134/7fdfffff9f5ff7f7fff7f7",
  "ff31f7ffffdfdf7df75ff9dbdf31977ffffbdfffffdf75bbff71bf7g35/ddbfffdffbfbfffbffffbbfbfff",
  "ffbdg24/dfbfbg12/dg141/dfdfffffff3ff7fffff77f3ff7ffffdfff7f5f5dffdfdf7f3fffff9ffdffffd",
  "fff1fdfff9fdg31/7fdff5ff1ff7fbfff7f3ffff31ffffbfbfff7f5ffdfdfffdbg16/7799fff719ff7f91g",
  "33/bfffdfbbg10/bbffffbbffdfffffddg12/bfffddg13/bffdffbg27/dffdffdffdg12/bfdfffbffbg10/",
  "dffdbffffffffbffffdfffbg10/dfffffdbg25/dffdff5bfbfffbbfff7ff7ffd3dffffbbffff77fffdffdf",
  "f5311fffbffffdg11/7f1ffff7f1g26/dffffdg20/dffffffffdffdffddfdffddfdffffffffdg11/dffdff",
  "dg33/dfdfbf1f5ff3f3fff333fff1f3ffbffbffff775ffbfbfff11f7ffffbdffbfbfff11fdff39f5ff953g",
  "34/bfffbffbffffbbffffffffbfbbg11/bffbfbg12/bfffffbg10/bbg25/7ff7ff7bf7fff7ff7ffffbfffb",
  "g22/73ff77g12/77f3ff7ffbff77fb7g28/5f5fff1f5ffbfbfff7f37df1f3ffffdfdff55f5dffffdff117f",
  "fffdfdffffbdff11bfff39f5ff953g26/7fdfdfff7fff33f7ffff37ff33f7ffbfbfffffdfdfffffffbd9g1",
  "0/dg10/77ffdffb1g26/7ffff7dffffff77fffffffffd77g11/dfffffffff57ff77g12/775fff77dff7f7d",
  "g27/5ff5f75ff5f77fbfbfffbfbfff7g11/5ff7dfdfffdf9bfffffbg16/1dff7ff7bg13/"]

/-- Packed bitset 24 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask24 : Nat := sunMask% [
  "g17/ddfffffffffbg29/bdfffffffbfffdg60/7g20/bfdg14/d377g11/d7fd3fdffffff7fd37g30/75g43/",
  "5g11/dfffff5g11/dg136/7g42/dfbfff5b77ffffbffffffff75bbff75bf7g35/dg10/bffffffffbffffff",
  "ffbdg24/dfffbg167/7ffffffff3g25/3fffffbg11/3fffffbg38/5g18/3fffffbfbffffffffdfdg21/77d",
  "bg45/bfffffbg11/bfffffbfffdfffffdg17/dg17/dg30/dfffffdg15/bfdg17/dfffbg17/bg17/bg25/df",
  "ffffdbfffffbg10/dbfffffbg10/dfffffff77fffbffffdg13/5ffffff3g26/dffffdg29/dfffffddfdffd",
  "ffdffffffffdg11/dffdffdg35/dffffffff7f3fffffbg11/bg11/bfff5ff7ffffbdffffbfff5ffdfffff5",
  "ffdf3g38/bffbfffffbffffffffbfbbg11/bffffbg12/bfffffbg10/bbg25/7ff7g48/77g18/7ffbff7ffb",
  "7g28/7f5g10/bg18/dfffffdfffffdfff37ffffffdffffbdfff3bffffbf5ffff3g26/7g11/3g11/3fffffb",
  "g18/dg11/dg10/7g47/77g37/77g19/7dff7f7dg27/5fffff5fffff7g29/dffffffffbfffffbg20/7g17/"]

/-- Packed bitset 25 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask25 : Nat := sunMask% [
  "g233/7fffff7g10/7g27/5g17/5g11/dg475/7g11/7g12/7fffffffff3g17/3fffffbg41/7g16/7g47/7ff",
  "ffff7g67/dg17/dg17/dg52/bg41/bg17/bg138/dg20/dg23/dg23/dffdg35/dfffff7ff7fffffff7fff7f",
  "7g11/7fffffffff5ffffffffdffffffff5ffdff7ff5ffdg36/bffffffbg34/bg29/bbg28/7fffff7g59/3f",
  "ffffbg35/7fffff7f7ffffbffffff7ffff7g12/7fffffffff3g12/bffff3bffffbfffff73g30/dffffffff",
  "7f7fffffffff7g14/dffffffffdbg10/dg11/7ffffffbg40/7g11/7g41/5g11/dg30/7f7fff7ffffffbfff",
  "ffbg27/dbfffffbg16/dffffff7g14/"]

/-- Packed bitset 26 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask26 : Nat := sunMask% [
  "g28/bg11/bg17/bg35/bg28/7f75ff1ff7ffffffffbg11/9g12/bf7ff177ffffbfffffbdg12/7ff17g30/7",
  "g44/5g11/dg267/dg53/dg171/7g34/3fffffbg11/3fffffbg38/5g26/bfffffdg26/7ff9g11/1g67/dg17",
  "/ddg16/dg33/dfffffdg12/bfffffbg16/dbg17/bg10/dffffffbg133/dffffdg36/dfdfffffdffffffffd",
  "g14/dffdg35/dffffffff7f7fffffbfffff3fffffbffffffdffffbfff5ff7ffffbdffffbfff5ffffffffdf",
  "fdf3g34/bffffffbg16/bg12/bffffbg29/bbg25/7ff7ff7ff7ffffff7ffffbg30/7g16/3fffffbg35/5ff",
  "fff1ffffffbg11/3g10/dfdffffffff517ffffdfdffffbdffd1bffff9fdffd53g28/dfffff7ffff7f7g11/",
  "7g10/dg10/ddg10/dg18/dg40/7g33/7fff7g15/dg11/dg30/dff5ffdff7fffbfffffbg28/bfffffbg17/d",
  "ff7fffbg13/"]

/-- Packed bitset 27 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask27 : Nat := sunMask% [
  "g37/bg29/bg165/7g44/5g11/dfffff5g11/dg136/7g12/7f7ffffffff31ffffffffdffdfffff9ffff71f7",
  "7ffffbdfffffdfffffff71ff7g35/dfffffdg23/dg41/dg154/7g34/3fffffbg70/bffff3g18/dg22/79ff",
  "fff1g44/dffbg11/bfffffbffdfffffdg17/dg17/dffbg49/bg32/bffffffffbg17/bg138/dg20/dffffff",
  "ffdffffffffdfffffdg23/dffdg35/dfffff5ff3fffffbfbfff1g23/13f7ffffbdffbfbfff1bfdff3bf5ff",
  "9fbg38/bffbg14/bfbg17/bg12/bg16/bbg28/7g45/7fff7g15/bfffffbg35/7f7fffff5ffffbfffffbg12",
  "/dfffffdfffffdfff37ffffffdffffbdfff3fffffbf5ffffbg26/7fffdffffffffbg10/3bg14/dffffffff",
  "dg11/dg10/7fffdffbg32/7fffffff77g10/77g11/dg14/7g14/5g11/dg30/7f7fffff7ffbfffffbfffff7",
  "g23/bbfffffbg16/bg21/"]

/-- Packed bitset 28 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask28 : Nat := sunMask% [
  "g23/7g14/7g14/7fffff7g33/7g138/77fff777g10/7fff7f77ffd7f7g14/77g16/5f7ffffff7ffd77g250",
  "/7g12/7fffff7fffff7g39/7g150/777ffff77ffffffff7f77g11/7ff7b7fff77g17/3f7ff7bf7ffff7g29",
  "/7ffff777fffff7fffb77ff7f77fff7f7ffdf77ff7f7fffdbg16/53ffff5bf7ffd37g354/dg20/dfffffff",
  "fdg14/dg23/dffdg47/dfffbg13/dfffffffffbfffffbg17/bfdfffbfdg39/bffffffbg29/bffffbg29/bb",
  "g34/7f7fffffffffbf7g11/7g33/3f7fffbg36/bg27/dfffffdfffffffbfffdg17/dfbfffffffffdfbg29/",
  "7dfffb7fffff7dfffb7fffdg14/dfffb7fffdbg22/7ffffffb7g51/7f7fffffffffdf7fffff7g21/5f7fff",
  "ffffffdg31/b7fffbffffffb7ffffbfffdff7ffdff7ffdff7ffffffffdbg22/dff7fff7g14/"]

/-- Packed bitset 29 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask29 : Nat := sunMask% [
  "g232/7fffff7g11/7g47/7g11/7g474/7g11/7g11/7g29/7fffff7g467/dg71/dg107/dg46/bg65/bg36/7",
  "g59/7g118/bg29/7dffff7fffff7fffff7g18/dg40/7g53/7g41/7g42/7g10/b7ffffbffffff7g11/7g35/",
  "7g18/"]

/-- Packed bitset 30 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask30 : Nat := sunMask% [
  "g1313/dg71/dg47/dg59/dg46/bg65/bg137/bg77/bg30/dg11/dg23/dg178/bg11/bfffffbg73/"]

/-- Packed bitset 31 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask31 : Nat := sunMask% [
  "g260/dg35/dg1016/dg44/dg26/dg47/dg59/dg46/bg65/bg165/dfffffdg11/dg17/dfbfffffffffdfbg7",
  "5/dg137/dg43/bfffffbfffffffffdfffffdg11/dg23/dg21/"]

/-- Packed bitset 32 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask32 : Nat := sunMask% [
  "g813/bg23/bg475/dg71/dg51/bg23/bfffffbg17/bfdfffbfdg46/bg34/bg30/bg100/bg36/bg77/bg30/",
  "dg15/bg19/dfffbfffffbg29/bg185/bg44/"]

/-- Packed bitset 33 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask33 : Nat := sunMask% [
  "g18/7fff7fffffbf3fffffffff3g11/77ffffbg31/3f7f3g30/dbfffffbfffbfbfffbg23/bdbfffffffffb",
  "ffffffdg12/bg34/7fff37fffff7ffff57fffff77ffd9fffff577ffffffff55fffffbg10/5977ff79f7fff",
  "37g247/dg11/dg202/7g10/77g10/7fffff7ffff7f7ffffffbff3fffffbg11/3f7bffbf7g36/1ff1ff7fff",
  "f77ff3f7fffff73ffbfffff5f7g24/3ff3ffbf7ff7ff71g38/bg11/bg35/bg11/bg38/dfffffdg12/bffff",
  "fbg16/dbffffdfffffdg17/dffffffbg133/dffffddg17/dg25/dffffffffdg14/dffdg30/dffdffdfffff",
  "bffffd9fffffdfffbffffdbfffffffdffdbffff9fffff9bdffffffbffbfffff9fdfffdbg133/7fffffbff7",
  "fffffff7fff3ffbfffff3ffbg35/3f77ffbg35/5fffff1ffffffbffffff7ffff37ffdfffffddf7fffdffff",
  "51g16/5137ff79f7ff513g28/dfffff77fffff3fffff3fffff3g10/dffffffbfffd9fffffdg16/7fffff71",
  "3g31/dfffff7fffffdffdffdg20/dff7ff5g14/7f577fffffffff55g29/5ff1ff1ff7fffbf9fffbf9fffff",
  "ffdfffffdfffffffffbfdbfffff9ffbg13/ddff3ff3bg13/"]

/-- Packed bitset 34 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask34 : Nat := sunMask% [
  "g28/bfbfffffffffbg17/bg31/bfffbg31/bfffffbfffffbfffbg23/bfbg16/dg12/bg34/7fff7g11/77ff",
  "fff7fffddfffff777ffffffff5dg18/7ffffdg254/dg214/7g10/77g10/7fffff7ffff7f7ffffffbff3fff",
  "ffbg11/3ffbffbg38/1fffff7fffff7g11/3ffbfffffdg26/3ffbg10/71g38/bg11/bg35/bg56/dg12/bff",
  "fffbg16/dbffffdfffffdg17/dffffffbg133/dg23/dg25/dg23/dg61/bfffffbg11/bg11/bg23/bg133/7",
  "fffffbff7g11/bffffffff3g38/3fffffbg35/5fffff1g13/7ffff7fffdfffffddg10/51g16/733ffff9ff",
  "ff513g41/7g33/dg69/7g35/7g31/5g30/dff1ff9ff7fffbfbfffbfbfffffffdfffffdfffffffffbfdbfff",
  "ff9ffbg13/ddff3ffbbg13/"]

/-- Packed bitset 35 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask35 : Nat := sunMask% [
  "g260/dg853/bfffffbg17/bg35/bg138/dg44/dg26/dg370/bg15/dfffffdg11/dg19/bfffffffffdfbg47",
  "/bg23/bfffdg31/bg105/dg43/bfffffbfffffffffdfffffdg11/dg23/dg21/"]

/-- Packed bitset 36 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask36 : Nat := sunMask% [
  "g30/bg59/bg34/dbfffffbfffffbfffbg25/bg16/dg63/dg10/ddfffffdg11/dg23/dg254/dg11/dg245/b",
  "ffbg17/bffbffbg53/bg17/dg29/bg11/9g38/bg11/bg35/bg56/dg12/bfffffbg17/bffffdfffffdg17/d",
  "ffffffbg133/dffffddg17/dg25/dg26/dg252/bg14/bg47/bg41/dfffff9g22/dfffffddg10/d9g18/bff",
  "ff9ffffd9g72/bfffdg31/bg76/dg28/ddg29/dfffff9ffffffbfffffbfffffffffdfffffdg11/dbfffffd",
  "g16/ddg20/"]

/-- Packed bitset 37 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask37 : Nat := sunMask% [
  "g233/7fff77g11/7fffffffffddg16/7dg16/5d77fffdf7fff77g473/77g10/7g12/7fffffffff3g17/3f7",
  "fffbf7g39/1g23/bfffffdg29/bffff7ffffff1g137/dfffffdg12/bg52/dffffffbg138/dg44/dg23/dff",
  "dg47/dg41/dg17/dg147/7fffffff7fffbg47/3f7fffbg48/bffffff7ffff77ffdfffffdg11/5g17/5f37f",
  "f7fffffdf3g35/7fffff3fffff3g27/dg23/7fffffff3g93/5f7fffffffffdg30/5fffff5ffffffbfffffb",
  "fffffffffdfffffdg11/dbfffffbg16/ddfffff7g14/"]

/-- Packed bitset 38 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask38 : Nat := sunMask% [
  "g37/bg11/bg182/77fffff7ffff7fff7f7g24/7fd5g11/dfffff5f7ffffffffddf7g134/dfffdg10/bffff",
  "ffffdffffffffbdfdfffdfffffffdffffffffbffffffdfffffffdg39/dfffff5g10/77f7fff7fffffdf5g3",
  "5/5f7f5g143/7ffff77ffff7fff3f77ff5ff7ffffffff3ff7ff9bffff33g10/dfffff9377ff5ff7ff977g2",
  "6/7ff7fffff7fffffffff3f7ff11g10/75f7ff5dg22/55fffff17fffdf77g36/dffbg11/bfffffbffdffff",
  "fdffffffffbg11/bg14/dffbg28/dfffffdg47/dg23/dg249/dffff75ff3fffffbb7fff1fffffbfffffff7",
  "ffffbffff13g16/1375ff13f5ff977g32/bfffffbffbffffffffbg25/bg12/bg16/bbg26/7fffffbg17/bf",
  "fffffbffffbbg10/73g16/773f7ff33g33/dffbffbfffdfbbg10/bfffffbbffdf9ffffffbffdff9g11/9fb",
  "dfddfffffbffdff9fbg26/7fffdf9ffffff3ffffffbfff11g10/9fffdfffbfffddbfffdffffff9g10/55ff",
  "dffbbg30/7ffdfffff7g11/d7g11/5ffff5dg23/5f7ffffffff7dg32/5fffff5ffbfffffbfffff7ff7ffff",
  "fdfffff5ffffffff9bg10/bg11/17f5fff7g14/"]

/-- Packed bitset 39 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask39 : Nat := sunMask% [
  "g37/bg194/77fffff7ffff7fff7f7g24/7fd5g11/dfffff5g10/ddg136/dg23/dfffffffffdfdfffdfffff",
  "ffdffffffffbg14/dg39/dfffffdg23/dfdg35/dfffdg149/7ffff7fff7f77ff7g11/7ff7ffbbffffb3g19",
  "/7ffffffffbg28/7g18/bffff1g11/7fffff5dg22/5dfffff17g43/dg14/bfffffbffdfffffdffffffffbg",
  "11/bg14/dffbg28/dfffffdg47/dg279/7ff3fffffbbffff1g13/7ffffbffff13g16/57f5ff13f5ff9g34/",
  "bfffffbg37/bg29/bg27/7g47/7g25/3g43/dg23/dg11/dg17/dg11/dg31/7fffdfdffffffbffffffbfff1",
  "9g10/dfffdfffbfffddbfffdffffff9g10/5dffdffbbg39/7g11/d7g11/dffff5g24/5g11/dg32/7g45/bg",
  "44/"]

/-- Packed bitset 40 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask40 : Nat := sunMask% [
  "g813/bg181/dg23/dfffffdg35/dg359/dg15/bg23/bfffffbg19/dfffbfdg46/bg34/bg30/bg100/bg145",
  "/dg15/bg19/dfffbfffffbg29/bg169/dfffffdfffffffffbg25/dg18/"]

/-- Packed bitset 41 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask41 : Nat := sunMask% [
  "g232/77fffff7g10/7g27/5g17/5f7fffffffffdf7g473/7fffffffff7ff7g11/7ffbbffffb7g16/b377ff",
  "7ff7ffbf7g45/bfffff1g17/dg23/dfffff1ffffff7g40/bg11/bg14/dg35/dffbg356/dffff77ffffffff",
  "fbg18/7ffffbfffff3g17/375fffbf5fff7g42/bg34/bg29/bbg94/3f7fffbg36/bg59/bg17/bg30/dffff",
  "ffff3ffffffbffff3g14/dfffbffffdbg10/dg11/7fffffbbg30/7g21/7g11/dg29/5f7fffffffffdg32/5",
  "g23/7g11/5fffffffffbg25/5fff7g14/"]

/-- Packed bitset 42 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask42 : Nat := sunMask% [
  "g37/bg11/bg227/ddg17/dg10/ddg136/dg14/bffffffffdg11/dfffdfffffffdffffffffbg86/dg35/dg1",
  "62/bg17/bfffffbbffffbg29/bg47/bg17/dg29/dfffff9g44/dg14/bffffffffdfffffdffffffffbg11/b",
  "g14/dffbg28/dfffffdg47/dg282/bfffffbbffff9g18/bffff9bg19/dff9bffff9g34/bfffffbffbfffff",
  "fffbg25/bg30/bg75/bg23/bbg145/dffffffffbffffffbffff9g14/dfffbffffdbg10/bg17/bbg51/dg12",
  "/dg29/dg74/dg15/bg25/dg18/"]

/-- Packed bitset 43 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask43 : Nat := sunMask% [
  "ff55ff4f4f20ff44f44f446f8fcdaa0ffc208ff4220f4428ff442f8fcca8ffffffff6420ff4520ffffffaf",
  "cfff2f4624afcca9cffca9ff57ff0f50204ff4f40fc02f0fc1f00ff020cff122ff40681f51bfefefaa2f50",
  "24ff50202f4620ffffff8fc9f80f4020ffffff8ff8a9ff55g10/dff61f442f8fcdaf8ff4228ff4226f446f",
  "2f64228fccfa2f4ca2ff4fb20f442f1f57738fcdfa8fccaa8ffdff8ffcaaff5fffffcfa8ff5ff4ff4f3fff",
  "4f20ffff64ffff2fffffffff4f24ffcfafff5f31ffff75ff4f20ff5f75ffcff8ff4f20ffcfadffffa8ff51",
  "ff4f42224ff4f60f4f2fffffff0ff02fcff4663f62fa1f55338fccaabfd9bfff4f220ff4261f5133afcbfa",
  "ffffff8fcfab8ff8aaffdfffcfcfeccfcffc8fcfaf8fcfb88fffa8affffa9fdfb99fdff98fcfa8afcfa8ff",
  "cfa89fdfbd9fdfbd8fcffcdfcffc8fcfa98fffaffff1ff1ff1397ff7f71ff13f1ff533bff3339ff1331ff1",
  "3f1ff131fffdf93ff135ffff37fff5311ff1319ff9ff1ff1319ff9f99ffbb9ffffffdff060fff4f6ffffff",
  "fff970dffcfcfff062dff46fbff2f29ffcf8bff0f4fff8e89ff4609ff1719ff9f8ffffff9ffcf9ffffffff",
  "71g14/0fe12fffffff2ff3268ff1322f6b2a8ff9ac9feda87fff31ff61f0ffffff1ff133ffffff0f6d208f",
  "fbe98ff9a8ffdbff6f4060ffffff2f417f2f41702ff0e0aff0622f40683f4061ffffff6fc0f0ff4f602ff4",
  "6fff5171efcdfc3f5171bfd9f9affaeaff55ffafcce9dfcff4fff46f0ff5a00ffc208ffc230f44280f4620",
  "8fcca93f5420ff44220f442fffffffafedf8ff6622cfccedcffca9ffd9ff8fc8afcfccfc8fc8ff8fcda88f",
  "f8a88ff8aabfffaaffffff8fcca8afeaabffcfba8fccaf9fdfb98fcbf8ffc8a98fc8a9cff9a8fff5ff5f55",
  "754ff4f44f45ef4f45f44ff6e4cff4664f446cff66e6cfccec7f577dff44644f446f7f7777ffcdfcef44f5",
  "efceedcffcecff5fffff4ff8ff4ff4ff4fafff4f28ffff20ffffb3ffff2bff5fb1ffefaaff4f20ff4f20ff",
  "6f22ff5f71ffcff8ffdf31ffdfb9ffffe8fff5ff0ff4285ff5f60ff86f0ff1301ff02fcff2221ff9390ff0",
  "208fffa82ff020fff0f00ff7241ff131cff9f88ff0208ff8b98ffaa8ff51ff2f582f6f44ff3f733f6f556f",
  "aff02feff46f2f482f2f49afffddbf2f622fffffff3f553f7f513fefe9ff3f622fafc8ffbfffbfff73ffff",
  "f420ff56f4ff512fff5120fff3f1fff022ff54f8ff50f0ffdcefff502fff5020fff420ff5131ffd9f8ff50",
  "2fffffa9fffca8ff55ff8f4422cf4cf69f466faf7722ffffffbfff338f462a8f4c269fddbfafccaaff4422",
  "cfccee9f553b8fedfaffffff8fceab8ffcaaff51ffffffff7f55fd3f41ff3f61297ff131aff1f3g14/cdb9",
  "6f4567fff323ff4521bffbb9ffcdfd2f41ffbfcfa9aff9a9fffbff1f483f5f4cff1ff82f1f493f1ffa2f9f",
  "f82f5f482f9fc8ff9fcfafbfd93fff48ff9ffc2fff5d3fffcdff1ff83fdffdefdfffff"]

/-- Packed bitset 44 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask44 : Nat := sunMask% [
  "ff55ff0f4f20ff44f44f446f8fcdaa0ff4208ff4220f4428ff442f8fcca8ffffffff6420ff4520ffffffaf",
  "cfff2f4624afcca98ffca9ff57ff0f50204ff4f40f402f0f41f00ff0208ff122ff40681f513fafefaa2f50",
  "24ff50202f4620ffffff8fc9f80f4020ffffff8ff8a9ff55g10/5ff61f442f8fcdaf0ff4228ff4226f446f",
  "2f64228fccfa2f4422ff4f320f442f1f57738fcdfa8fccaa8ffdff8ffcaaff5fffffcfa8ff5ff4ff4f3fff",
  "4f20ffff64ffff2fffffffff4f24ffcfafff5f31ffff75ff4f20ff5f75ffcff8ff4f20ffcfadffffa8ff51",
  "ff0f42224ff4f60f4f2fffffff0ff02fcff4663f62fa1f55338fccaabfd9bfff4f220ff4261f5133afcbfa",
  "ffffff8fcfab8ff8aaffdfffcfcfeccfcffc8fcfaf8fcfb88fffa8affffa9fdfb99fdff98fcfa8afcfa8ff",
  "cfa89fdfbd9fdfbd8fcffcdfcffc8fcfa98fffaffff1ff1ff1317ff7f71ff13f1ff5333ff3339ff1331ff1",
  "3f1ff131fffdf93ff135ffff37fff5311ff1319ff9ff1ff1319ff9f99ffbb9ffffff9ff060fff4f6ffffff",
  "fff170dffcfcfff062dff46fbff2f29ffcf8bff0f4fff8e89ff4609ff1719ff9f8ffffff9ffcf9ffffffff",
  "71g14/0f612fffffff2ff3268ff1322f632a8ff9ac9feda83f7f31ff61f0ffffff1f7133ffffff0f65208f",
  "fbe98ff9a8ffdbff2f4060ffffff2f417f2f41702ff060aff0622f40683f4061ffffff2f40f0ff4f602ff4",
  "6fff5171efcdfc3f5171bfd9f9affaeaff55ffafcce95f4ff4fff46f0ff5200ff4208ff4230f44280f4620",
  "8fcca93f5420ff44220f442fffffffafedf8ff66228fcced8ffca9ffd9ff8fc8afcfccfc8fc8ff8fcda88f",
  "f8a88ff8aabfffaaffffff8fcca8afeaabffcfba8fccaf9fdfb98fcbf8ffc8a98fc8a98ff9a8fff5ff5f55",
  "754ff4f44f456f4f45f44ff664cff4664f446cff6666cfccec7f5775ff44644f446f7f7777ffcdfc6f44f5",
  "efceedcffcecff5fffff4ff0ff4ff4ff4f2fff4f20ffff20ffff33ffff2bff5f31ffefaaff4f20ff4f20ff",
  "6f22ff5f71ffcff8ff5f31ffdfb9ffffe8fff1ff0ff4205ff5f60ff06f0ff1301ff02f8ff2221ff1390ff0",
  "208fffa82ff020fff0f00ff7241ff1318ff9f80ff0208ff8b98ffaa8ff51ff2f502f6f44ff3f733f6f556f",
  "2ff02feff46f2f402f2f412fbfddbf2f622fffffff3f553f3f513fafe9ff3f622fafc8ffbfffbfff73ffff",
  "f420ff56f4ff512fff5120fff3f1fff022ff54f8ff50f0ffdcefff502fff5020fff420ff5131ffd9f8ff50",
  "2fffffa9fffca8ff55ff8f4422cf44f69f466faf7722ffffffbfff338f462a8f44269fddbfafccaaff4422",
  "cfccee9f55338fedfaffffff8fceab8ffcaaff51ffffffff7f55f53f41ff3f61213ff131aff1f3g14/cdb9",
  "6f4567fff323ff4521bffbb9ffcdfd2f41ffbfcfa9aff9a9fffbff1f483f5f4cff1ff82f1f493f1ffa2f9f",
  "f82f1f482f1f48ff9fcfaf3f593fff48ff1ffc2fff5d3fffcdff1ff83fdffdefdfffff"]

/-- Packed bitset 45 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask45 : Nat := sunMask% [
  "g15/4f4g12/efffff8ffcaffffdbdffffffaffeag11/acfffff2ffffffbfffffbfffbdfffffffffcadffff",
  "ff4f7f74fff5f50fe1ffffffffeffffefffdbeffffffbf79bfefefbfffffffff73f6ff6ff4g12/dff9ffff",
  "ffffdffdfdg18/7f6fafffffffefffeg13/bf6fafafeg13/bf3g29/bfffag115/7f7bf3ffffff7f7g24/bf",
  "bff7ff3g23/77f73fbfffbfbg15/bg24/bg18/bg11/bffffbbg10/bg11/bg31/9ffd79fff7ff3ff73g13/b",
  "ffffbffffbfbfff7bg23/95ff5f9ffffff3ff7ffffffff9fffbdg15/efeg12/dffffcfffefaffffffbffbf",
  "fdffef8fffffffffbeefffff9dffffd9ffbf9g48/efffffcff9fffffbffcff9ffdffdg10/7fffffffff5ff",
  "1ffffffff7f7g21/efefefffffffff7f7g13/bg11/bg19/6f6f2fffffff7fffffffff3f7g24/eedfffffdf",
  "ff46g12/dfffcaffffdfdfffe64fffeeg10/426g15/dfdfff7b7fffffffffdadffffffcfecefffffff8fea",
  "g32/8fedfcg11/ebg10/d9ffffffff9fdffffffdff9ecg15/cffffefeg11/efffffeg10/eeffffdg10/ecg",
  "17/dfffffdg11/ceg115/0fff6ffffdff4ffc6fffffffdfffefcfffaffff9bf8ff82f8fffag10/8ff6ffff",
  "fdffdfffffbfffffbbg10/bag22/bg14/effcefffffffaffdeg37/bg31/77f7fff1g23/dfffffdfffffdg1",
  "1/9fffffffbfff9bbffffffff79g11/dbg11/eefffcf6fffe6g17/bg12/7g15/4fffffffefff7fffffdg18",
  "/ag15/7ffd3f6g20/bg14/efb9g10/67ff6ff1ffffb9fffffd3f7fffffffffbfffadffffff3f6f7fffffff",
  "1ffd3fffffffdfffefbfffafffffff9ff9g16/e9ffbfffffff7fbffffdff1fffbfffffffdfffff"]

/-- Packed bitset 46 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask46 : Nat := sunMask% [
  "g30/efffff8fffefffffbfffffffafffbg47/bfffffff5fff7g37/bfffbfefffbg43/dg27/ag25/bfffbfa",
  "g47/bfffbg115/7g71/7g111/bg163/dg17/bg35/bg53/efffffeg11/cg177/eg41/7g61/dfffefffffffd",
  "g35/dg29/bg17/dg27/eg199/5g11/dfffefffffffdfffffdg15/7g25/dg65/eg11/ag165/bg107/bg19/b",
  "g83/bfffbfffffff3g11/9fffbg17/efffffff9g45/bg13/"]

/-- Packed bitset 47 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask47 : Nat := sunMask% [
  "g15/cf5g18/9ffcbg16/eag11/bffffff2ffffffbfffffbfffbdfffffffffcedffffff5ffff6fffdf55ff9",
  "g13/efffdbeg10/bfffffbg10/bfffffff4g12/dff9ffffffffdffdfdg52/eg216/7g23/7ff73fbfffbfbg",
  "71/bffffbbg10/bg11/bg31/dffffbg29/bffffbfffff7g24/9fffffdg18/dffffdg15/eg14/dffffcfffe",
  "fag15/ef8fffffffffbfffffff9fffffdbffbf9g54/dffdg38/7ff7g10/7g51/bg33/7fbg17/3f7g55/ag1",
  "1/efffffeg11/bg23/bg19/dffeffffffff9ffag37/cg12/bg10/dbg10/dfffffffffbeeg34/efffffeg11",
  "/eg53/eg115/9ffffffffdffdffcffffffffdfffffdffffffffbg23/9g23/bg53/ceg11/eg37/bg31/77f7",
  "fff3g47/9fffffffbfffbbbffffffff79g11/dg13/efffcg24/bg28/dfffffffeg28/eg19/3g22/bg16/b9",
  "g10/7ffffff1fffffdfffffd3g11/bfffefffffff7f7fffffffff1ffdffffffffdfffffbfffag28/9ffbff",
  "fffffffbffffdff3fffbfffffffdfffff"]

/-- Packed bitset 48 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask48 : Nat := sunMask% [
  "g17/5g18/9fffag17/ag18/2g12/bg15/efffffff5fff7efffffdg22/beg10/bfffffbg18/cg24/dffffdg",
  "34/eg228/bfffff3g23/7fffffbfffffbg59/bg16/bbg22/bg31/dfff7bg29/bffffbg30/97ffff9g18/df",
  "fffdg30/dffffcfffffag17/8g17/9fffffdg222/3g27/eg29/eg73/dfffefffffffdg40/cg23/dbg21/ee",
  "g106/eg115/5g11/dg11/dfffffdg111/eg49/bg34/7g64/bbg34/eeg65/eg48/bg22/bg17/dg17/9fffff",
  "dfffffd3g11/bfffefffffff7fff7fffffff9g11/dfffefffffag41/bfffffff3fffbg13/"]

/-- Packed bitset 49 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask49 : Nat := sunMask% [
  "g30/efffff8ffcag16/ebg25/bfffffbg14/effffffff4f7g21/effffffffdbg10/9bfffffbg10/3ffffeg",
  "15/dff9ffffffffdffdg54/eg171/7bg68/7f73fffffbg17/bg84/bg163/dffffffffeg11/bfffffeg26/b",
  "ffbg50/efffffeff9fffffbfffff9g26/7ff1g106/7g67/bg73/cfeeffffffffcffbg62/bffffffff9g54/",
  "eg11/eg169/1g11/dffdffffffffdfffefdffffffff9fffff82g16/bg17/bfffffbbg34/bg14/effeg89/b",
  "g23/dfffffdg17/bg22/79g11/dg42/bg28/7g56/bg63/bfffffff3f7fffffffffbg11/3f6fffffffff9ff",
  "dffffffffdfffffffffag10/9g17/bg20/1fffbg13/"]

/-- Packed bitset 50 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask50 : Nat := sunMask% [
  "g15/dfd5ffdffbfffbf1ffdf59fff3fffffffffdf7fffdfb9fffffffffdbfffddfbg12/3f5fbdffffbbg23",
  "/51fffffbfffff1fff35fffffbg16/bb3fff77g11/9g12/7fffb5g29/7fff7g11/577ffff7bffddfffff5f",
  "7fffffbff5ff3ffffffffdffffff7fbffddfbffddfffffdg22/7ff7ffffffff7f33fffff7ffff7ffffffff",
  "fdfffffffbfff5f7bg11/bg11/bff5fb7g24/7ffff73g21/7f7ffbffffff77ffffbfbffbffffffbfbfffff",
  "ff7bbbbffbfbg10/bbg23/ddg11/dg11/dg10/dfffffdg29/dfffffdfffffdg131/7g10/73g10/7bffffff",
  "fff7f7fffffbbff3f7fffbffbffffbfff3ffbffbfbg11/bg24/9g11/3ff3ff9fffff3ffbfffffdg17/9g11",
  "/3g10/7dfffffbg26/bffdffbg11/bfffffffdfffffddg16/dfffbffdg10/ddffbfddfffffffbg23/dfffd",
  "g12/bfbfffbfbg10/dfffdb9bffdfbfffdbfbffdg11/dfdffffbg133/dfffffdg17/dfffffdg13/dfffffd",
  "fffffdg17/dg144/7f7dffdffffffffdg11/dffffffff5f5fffffffff5f7g11/dg11/dfff5f5fffdfdg18/",
  "7ff7ffbff7ff7fff7ffff37fffff7f3ffb7g13/3ffb7g16/3fffffbff3ff3fffffbg23/7f5fff1g11/3f7f",
  "fff7fffdfffffddfdffdfffff51ffffd9bffffdf9ff73bbfff9f9ff51ffffffb9g20/7dg10/7f7bg10/3bf",
  "fdf3fffdd7fffffbfffddfbffddffffddg24/bbg24/3ff1ff3f7fbffffdbdbg20/dbd7f5d77fffbffffddf",
  "dffffffffdffdff51ffffffbdg21/dff1ff9ff7fffbf9fffbf9fffbfffdfffffdfffffffffbfdbfffff9ff",
  "bg13/ddff3fffbffffdffffffff"]

/-- Packed bitset 51 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask51 : Nat := sunMask% [
  "g15/dfd5ffdffbg11/9fffbg15/dfb9fffffffffdbg19/bfdfbdg29/51g11/9ffffdfffffbg16/bb7fff77",
  "g11/9g16/bdg56/dg17/5g23/dfffffdg141/7g34/7ffffbg11/bfffffffff7bbbfffbfbg35/dg41/dg29/",
  "dg155/bg11/bg17/bfffffffffbg11/bffbffbfbg54/dg32/dg11/7g47/dffbg11/bfffffffdg27/bg13/d",
  "dffbfddg35/dg12/bfffffbg16/dfffffdfffffdbg16/dffffffbg133/dg23/dg19/dfffffdg23/dg144/7",
  "ffdffdffffffffdg22/7fffffffff7f7g27/7g29/7fffff7g11/bg12/7g13/7fff7g25/3ff3g29/7f5fff1",
  "g11/bg10/dfffffdffdffdfffff7g14/9fffbbbfffff9ff51g29/dg13/bg10/bbffdf7g15/ddfffffdffff",
  "dg51/3ff1ffffffbfffffffbg20/dbdff7d77fffbg19/dff71g32/9ff9ffffffffdfffbfbfffbfffdfffff",
  "dg11/dffffffdffbg13/ddffbfffbg13/"]

/-- Packed bitset 52 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask52 : Nat := sunMask% [
  "g18/dfffffbfffbfbfffff9fffbg17/b9g30/bfffbg30/d9fffffbfffff9fffbdfffffbg18/bg16/9g16/b",
  "g57/dg92/bg32/dg14/bg11/bffdg141/dg11/dg214/bg11/bg17/bbffbfffffbg11/bffbffbfbg51/bffd",
  "g32/bg11/bg50/bg11/bfffffffdfffffdg35/dfffffdg49/bg59/bg133/dfffffdg17/dg25/dg279/bg14",
  "/bg56/bffbg35/bg11/bg10/dfffffdg11/dbg13/9fffbbffffff9ffdbg43/bg10/bbg16/bfffdg69/bfff",
  "bfffffbfbg21/bg10/bg23/bg32/9ffbffffffbf9fffbf9fffbfffdfffffdfffffffffbfdbffffffffbg13",
  "/dfffbfffbg13/"]

/-- Packed bitset 53 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask53 : Nat := sunMask% [
  "g17/ddfffffbfffffbfffff9fffbg17/b9g10/bffffffbg12/bfffbfffffbbg23/d9fffffbfffff9fffbdf",
  "ffffbg35/9g16/bg57/dg17/dg103/bg30/bffffbg31/bg53/bffffffffbfbbffbfbg11/bg23/dg41/dg29",
  "/dg11/dg155/bg17/bfffffffffbg11/bffbffffbg11/bg42/dg89/bfffffbg11/bfffffffdfffffdg17/d",
  "g21/bfdg49/bfffffbg29/bg23/bg133/dfffffdg17/dg25/dfffffdg165/dg11/dg22/dg23/dg11/dg11/",
  "dg39/bg56/bffbg31/dfffbg11/bg10/dfffffdffdffdg20/9fffbbbfffff9ffdbffffffb9g35/bg10/bbf",
  "fdg17/dg37/bg25/bfffffffffbfffffbdbg21/bdfffffffffbg23/bffffffbdg24/9ffbffffffff9fffff",
  "9fffbfffdfffffdg11/dg27/bfffbg13/"]

/-- Packed bitset 54 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask54 : Nat := sunMask% [
  "g18/5ffdffffffbfffffff9fff3fffffffffdf7fffdfb9fffffffffdg20/3f5fbg30/51fffffbfffffbg10",
  "/bg16/bf3fff7g12/9g12/7fffbg57/dg17/5g11/dg266/ddg11/dg22/dfffffdg29/dg143/7g10/73g10/",
  "7bfffffffff7f7fffffbbff3fffffbg11/3ffbffbfbg36/9g17/9fffff3ffbfffffdg17/9g11/3g10/7dg3",
  "5/dffbg11/bg14/dg20/bg14/dffbffdg35/dg12/bfbfffbg16/dbbfffdfffffdffbg14/dffffffbg133/d",
  "g23/dg19/dfffffdg23/dg249/7ff7ffbff7ff7fff7ffffbffffff7f3fff7g13/3fff7g16/3fffffbff3ff",
  "3g29/7fffff1g18/7fffdfffffddfdffffffff51g13/9fff3bffff9f9ff51g40/7f7bg10/bbffdf3fffdf7",
  "fffffffffdg69/3f7fbffffdbfbg20/dbf7fdd7ffffbffffdg11/dfffff51g29/dff1ff9ff7fffbfdfffbf",
  "bfffbfffdfffffdfffffffffbfdbfffff9ffbg13/ddff3fffbg13/"]

/-- Packed bitset 55 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask55 : Nat := sunMask% [
  "g11/afffff55fffffbfffffbffffe9fffabg16/a9g10/bffffff0g12/bfffacfffffbffffedffffffdfffe",
  "efffff51fffffbffffe9fffecffffebg16/aa7fff75ffffffbffff0ffffff9ffff8dfffacffffffdffffdg",
  "28/efffffefffffffffdg11/dfffff5fefffdg23/dfeg23/eag16/bffffffeg16/efffffafffff7fffff7f",
  "ffffffff7ff7fffffaff7fa6g11/ag18/3g34/7g14/7fffbffff7ff7ff3bffffbg11/bg16/eefffffdg16/",
  "bffffffag16/a8ffffecffffbg11/bffffffcfffffeffffe9g12/dffffbffffff7fffffffffbfffffbffff",
  "ffbffff7g12/9g10/3ffffff9ffffffdg16/9fffff9g35/efffffag17/ag17/bfffffbbffffag11/bg41/e",
  "dffffeg11/eg14/7g14/7g17/dfffffdffffffffdfefffffff3fffffbfffffbfffefbfffffffdfffffdg11",
  "/dfffffdf7g19/3f5fffffdfffbg13/dfeg23/bfffffafffdfffffdfefffdfefffdfffff7fbfffdg17/7fa",
  "fffdg15/9fffefffffff9fffffffffae9fffacg23/cg10/bg11/bf9ffffcffffadffffedffffeeffffffff",
  "dg25/efffffefffdfffffffefffdfefffdfffffdg23/dg13/eg115/dg11/dg11/dg53/dg17/dg11/bg21/e",
  "fbfffafffffefffff7fffffefffffff7f7f6fffffffbfdg15/3fffbfffdg23/7ff5g26/dfffffdfffffdff",
  "fff7fffffdffffffff9ffffbbfffff9ff5ffffffff9fffffbg10/eeff7g14/eg10/bbffdf7fffffffffdff",
  "fffdfeeff5fffffdffeff7g19/ebffffeag18/3fffffffffag12/bg16/b9ffff67ffff7ffffff9g11/d3g1",
  "0/9bffffbffffffffdfffffffff9g11/9fffef9fffafffdfffffdg11/dfffffffffbfffffffffbfffffffb",
  "fffbfffffefdfffff"]

/-- Packed bitset 56 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask56 : Nat := sunMask% [
  "g17/5ffffffbg11/bfffag36/2g16/bg11/edffffffdg10/51g58/4ffffff9ffffdffffbfffffffdffffdg",
  "28/efffffeg59/eg24/bg23/eg44/7ff7fffffbff7g33/7g34/7g23/7ff7ff3fffffbg59/bg16/bbg22/bg",
  "31/dffffbffffff7fffffffffbg12/bffff7g12/bg17/dg29/dg35/efffffag17/ag17/bffffffbffffbg5",
  "3/edffffeg11/eg14/7g14/7g48/bg11/bg53/7f7g55/ag11/eg39/7fag19/dg11/dg40/cg24/9ffffffff",
  "feg11/eeg34/eg17/eg53/eg115/dg11/dg11/dg117/eg11/eg69/7ff7g64/bbffffffff7g55/bfffff7g3",
  "0/eg22/efffffeg19/3fffffffffag12/bg17/dg10/7ffffff9g11/d7g11/bg23/9g11/dfffefbfffag41/",
  "bg11/bfffffefdfffff"]

/-- Packed bitset 57 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask57 : Nat := sunMask% [
  "g17/ddfffffbg11/bfffbg17/bbg10/bffffff9g12/bfffbffffffbg12/dg10/d9fffffbfffff9ffffdg36",
  "/bffffdg16/bg105/dg26/bg16/bg29/bg30/bffffbg31/bg53/bg10/bbffffbg11/bg23/dg41/dg29/dg1",
  "1/dg34/bfffffbffffffbg17/9g10/bffffffdffffffdg16/9g47/bg17/bg24/bffffbg11/bg42/dg64/dg",
  "14/dfffffffffbfffffbg11/bfffffffdfffffdg17/dg21/bfdg49/bfffffbg29/bg23/bg129/dg35/dg17",
  "/dfffffdg153/dg11/dg11/dg53/dg29/bg83/bg34/dg26/dfffffdfffffdg20/9ffffbbfffff9ffdfffff",
  "fff9g46/bbffdg11/dfffffdfffffdfffffdg51/bfffffffffbg30/dg29/dg11/dg24/9g11/9fffff9fffb",
  "fffdfffffdg11/dg19/bfffffffbfffbg13/"]

/-- Packed bitset 58 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask58 : Nat := sunMask% [
  "g17/5ffffffbg11/bfffbbg28/bffffff2g16/bffffffbg12/dg10/51g11/dffffcg41/4g12/dfffbg41/e",
  "fffffeg57/dfeg24/bg16/bffffffeg16/efffffeg11/7g12/7fffffbff7fag31/3g34/7g14/7ffffffff7",
  "ff7ff3fffffbg11/bg120/dffffbffffff7fffffffffbg12/bffff7g12/bg17/dffffffdg16/9g41/effff",
  "fag17/ag23/bbffffbg11/bg42/dffffeg26/7g14/7g17/dg14/dfffffffff3fffffbfffffffffefbfffff",
  "ffdfffffdg17/dg21/7f5g55/bfffdfffffdg17/7fbfffdg17/7fbg19/dg11/dfffffffffbfdfffedg23/d",
  "g10/bg11/bfdfffffffffag21/dg25/efffffefffdfffffffefffdfefffffffffdg23/dg129/dg11/dg11/",
  "dg105/eg11/eg11/eg45/dg23/7ff5g26/dfffffdfffffdg20/9ffffbbfffff9ff5ffffffff9g46/bbffff",
  "7g30/eg22/eg25/3fffffffffag12/bg17/9g10/7ffffff9g11/d7g10/9g14/dfffffffffdg11/dfffef9f",
  "ffafffdfffffdg31/bg11/bfffffefffffff"]

/-- Packed bitset 59 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask59 : Nat := sunMask% [
  "g17/5ffffffbg11/9fffbg17/ag11/bffffff2g12/bfffacg18/dfffeefffff51g11/9ffffcffffeg17/ag",
  "18/4g12/dfffbeg40/eg15/dg47/dfeg23/eag16/bffffffeg16/efffffeg11/7g18/bff7faeg30/3g34/7",
  "g14/7ffffffff7ff7ffbfffffbg154/bfffffbffffffbffff7g12/bg17/dg65/efffffag17/ag17/bfffff",
  "fbffffbg54/dg79/dfeg13/bg11/bfffffffdg23/df7g19/3f5g25/eg23/bfffffag11/efffffeg11/bg23",
  "/ag129/dg31/efffdfffffffefffdg11/dg153/dg11/dg11/dg117/eg11/eg37/bg31/7ff5g26/dfffffdf",
  "ffffdg11/dffffffff9ffffbbfffff9ff5g25/eeg28/bbffff7g30/eg48/3fffffffffag12/bg17/9g10/7",
  "ffffff9g11/d3g35/9g11/9fffffbfffafffdfffffdg31/bfffffffbfffbg13/"]

/-- Packed bitset 60 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask60 : Nat := sunMask% [
  "fffdg11/cfccffdffffdfaedfffff8fffbeffffffffdcafcfdcacfffffffffdfcffdfaeffffffafffffbfd",
  "fbdg15/7ff0fdff6fff4f45ff1ff0fcff49ffffdffff2effd9fdffd1bfefefae3fd177fff336ffcf24g12/",
  "1fd17dg14/7g14/71fffef8fcfef9g13/dfffffff67cfdffe6f4fe6fffffe9fcf6fff5fffefcffedfdg125",
  "/71ffff4ef66fffff7fffefffffffefffffefffeeffffffffd5f7efccaeffd9ffffffb6ffffe67f51bfefc",
  "bg26/cfeffeeffffc8fffff8fefbc9fffbcafffff9fffbdffffffcfefacafeffefffffc9fffbfbfffbfaff",
  "fffdffffdg129/cf6fff4feg10/75dffffcfffffedffdfffff3f7dffefcbff2fefff9fe9fff65bff1fdbff",
  "9fcg21/5g14/0ff1ffffffffafffff8fffffbffbfffff9ffdffdg20/3ff1ffffffff1f7dg20/6f4g15/afc",
  "ffcbffffdafff6fbfdffdffff65ffffffefcff6ffff75afffefffdfffefcffcbfdffdg15/dffaffcffdfff",
  "f5fffdff1fffb59fffbf8fffaf9ffdbfffffa5cffcad3ffce6fffdfe8fffbfffffffaffdfcffffbg16/bff",
  "cfceffcffcfe8ffbff8fcfeeffffff8fffefbg11/cfdceeafeaeffffffe8fffefffdfffafcbfefff9g20/d",
  "fffffdffffdffffefdfcffcdffffcdfffeedfdffdffefefdfdffdffdffffffffcdfdg11/cffcg26/4fffff",
  "fff5ffffefff4f2dffffbdffffbfffffbffffff5ffefafff4fe7ffff35ffef27ff5ffdffeffdffdf3dg18/",
  "0ffcfeffffff0ff9ef0fff369fffbfffff6e9ff9bffff827cfffaf6ffa66fff9f78fff26bff9bffffbffff",
  "fb3g19/2ffcff6ff4fffff3ff7fff7fffffffefff6fbffffffff9ffffffff2ffa6g11/7f7ff5ffeff9ff3f",
  "f37g15/73g11/7f5fff1g13/dffff3fffddfdff55f5ffdfffff517ffff175ffff35ffd1bdffd9fdff513g1",
  "5/75ffaf4cfeeffcfefff7efaf7f2effffffbfff3fbfdfbfff5d7fffddffbfddfffff53eefcfeeffffffef",
  "edfeg20/79ffffffff7ff7ff3ff1ff3f6f2dffffbdag20/dbd6f4567fff337ffcf25bffbbdffcdfdff51g1",
  "7/bff3f6effdffdff1ff9ff5f4fbfdfffbfbfffafdfd9ffffcfffdfcfafbfdbfffff9ff9g13/cdff3ffbbg",
  "13/"]

/-- Packed bitset 61 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask61 : Nat := sunMask% [
  "fffdg11/cg20/8g17/effeag25/bfffffbfffbg16/7ff0g23/bg20/9bfefffag10/3ffffef6g13/dff9g16",
  "/7g19/eg21/dfffffffefffdg35/dg126/5ffff5g21/eg23/effeg20/7f51ffffdbg50/bfffbfbg45/bfbg",
  "140/efffff6g14/dg20/bffdffeg20/bff3ffbffbg23/5g26/efffffeffffffffbfffff9g26/7ff1g32/eg",
  "23/bfffffbg39/eg13/bg26/eg24/bg22/eag35/bg19/cfdeffcffcff8g35/cfffeg17/efffdfffbfdbfff",
  "ff9g36/eg21/dg11/dg17/dg11/dg135/0g11/8fffefffffff9fffbg10/9bffff92fefffag10/bffffff7f",
  "bff9bffffbfffffbbg28/eg20/eg53/bg19/73g11/7g29/dfffffdg17/9ffffff7ffff9bfffffffff79g17",
  "/5fffffcfffffcg35/dg17/7g40/7g33/ag21/bg17/6fbfffbfffffffff5g18/bff3f7effffffffdg15/bf",
  "bffffffffbg23/9g17/dff3fffbg13/"]

/-- Packed bitset 62 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask62 : Nat := sunMask% [
  "g15/dfddffdffffffbfffffff9fffbfffffffffdfffdfdfbdfffffffffdfdg12/bfffffbfffbg30/75ffff",
  "f5ffff5bfffffffffbg17/bf3fff77g11/dg12/7g34/7ffffffffdg17/dfffffff77ffffffff5ff7ffffff",
  "ffdg17/dg135/7fffff7g34/7ffffbffffbffffffbfffffff7f7bbffffbg37/ddfffffdffffdg214/77g21",
  "/7f7ffffffbff3fffffbffffffffbff3ffbffbg38/9g11/bfffffbfffffbffbfffffdg26/3ff1g10/7dg38",
  "/bg11/bg35/bg17/bg38/dg12/bfbfffbfbg14/dbffffdfffffdg17/dffffffbg133/dg11/dfdg27/dfdff",
  "fffdg23/dg150/bffbfffffbg14/bg17/bffffffffbg20/bg26/7ff7fffff7ff7fff7g11/7fbg17/3fff7g",
  "16/7fffffbff3ff3g29/7fffff1g18/7g10/dfdffffffff717ffffdfdfffffdfff1bffff9fdff71bg28/dg",
  "10/7f7g11/7fffdfffffddg10/ddfffffdffffdg57/3f7f3fffffbfbg21/bf7fdf77ffffbfffdg11/dffff",
  "f5g30/dff5ffdff5fffbfffffbfbfffbg19/bffbfffff9ffbg14/dff3ffbbg13/"]

/-- Packed bitset 63 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask63 : Nat := sunMask% [
  "g15/cfcg10/afffffff9fffbg16/eag25/bfffffbfdfbdg27/cf45ff9ffeffffebfffffffffaefffffffff",
  "dffffffaefffd77fffbfffffff4g15/9g40/efeg15/dg11/dfffff5g29/dg141/7g34/7ffffbg18/77f7bf",
  "ffffbg44/bfffbfbfffffbg21/bg13/bfffffffffbfbg146/efeg17/efffffeg15/efefffffffffbg11/bf",
  "fbffbg50/afffff8ffffffffbfffffdfffffdg20/7ff3g10/7dg38/afefffffffffbfffffffdg25/7fag13",
  "/dfffbfdg32/5fffdg12/bfffffag11/e5fffcedfffdfffffdg17/dfdffffbg147/eg13/efffffffffefef",
  "ffdfffffdg23/dg147/cff9ffafffff9g20/df7g11/7ffffffeffff6g15/bg26/effeg20/efffeg10/dg35",
  "/dffbffbg29/7f5fff1g29/dfdffffffff7f7ffff9fffffffdfffbbfffffffff79g29/cfeg10/eeg10/bff",
  "fdfffffff7fffffffffddfffff5ffffdffeg48/3fffffffefafffffffag21/bdff5f77ffff7ffffff5ffff",
  "ffffdffdff5g33/1ff9ffffffffdfffbfbfffafffdg17/dffffff9ffbg13/ddff3fffbg13/"]

/-- Packed bitset 64 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask64 : Nat := sunMask% [
  "g15/cfcg18/9g14/ceg18/dg12/bfffffbfffbg54/effd9fdffffffefefeeffd177fffb76ffff64g12/7fd",
  "17g30/71fffefffffffbg13/dfffffffffeffffeff5ff7fffffeffffffff5g11/dg141/7fffeg31/efceae",
  "ffd9ffffffb6ffffe67f5bbfffdbg37/ddg11/bfffffbg34/d9fffbfffffffbg146/4feg23/edffdffffff",
  "ffdffefcfff3fffff9ffffffedbff1fdbffbfdg36/0g11/afffffafffffbffbfffffdg26/3ff1g56/bffff",
  "fafffffbffffdfffffdg16/75afffeg12/dbg29/dg21/bf8g17/cffcaffffdf7fffdfeffffbg10/dffffff",
  "bg138/dffffeg12/efffffefffffdffffffffdffdffdffffffffcffdg11/dffdg35/dg44/5ff7ffff75fff",
  "ff7ff7ffffffffdffdf7g31/afffefffffffbfffbffffffefffbbfffffefefffaffffbffffffffafffafff",
  "ffbg10/bbg28/eg20/efffffbg44/bffbffbg29/7f7g27/dfffffdg11/17ffffd7fffff37fff9bffff9fff",
  "ff93g28/cfeg33/dfffffdffffddg10/cffeg66/eg25/dg13/efffffffffdfffffdg33/5g15/bfbg17/dff",
  "ffffffbfffff9ffbg14/dff3fffbg13/"]

/-- Packed bitset 65 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask65 : Nat := sunMask% [
  "fafaaefffbfff8fa8dfcffcffafaaff9fb9ff8fafcf8fa8cf8ff8cf9fb9dfcfa8cf9fbbdfffa8cf9fbbdfb",
  "faaff8faaff8fffcf8fa9cf24244ff13fffffffffa2f66f22f6ff13355f0f2f4f8aaccf00ff4f546cffd9b",
  "fdf02f64fff244f11355fffffffcdacff88fccf8fadcfb0f06ffffffff9f07ff0f46ff2f6ffd4f4fffffff",
  "f9af8ffbafaffb2ff6fd0f2ff92f06ff8f8ef91f17fffffff99f8ffffffff9af9ff11f95ff1ffff13f55f9",
  "1f55f77f7ff11f15f11ff5ffbf9ffd5f55f11ff5f51f35ff3f15ffff75f11f15f11f15f99ffff9df9df99f",
  "9ff00304ff73fff01a0ffa1f44f22f2ff113fdf00af4fefeccf00f04ff0286f40324f46204ff0304ffffff",
  "f00204f89a8ff88f9cfffffff2f204ff33fff8baccf82f44ff222fff22f4f222f6f8aa8cf0af04f02284ff",
  "ffffff3204ff2604fffffff46224fcfafffaaf9cfcaa9cfffa8cfff3fffff204fffff4fff32ffff224fff2",
  "f5fffafcffff26fffffffff315fff204ffff37fff337fff204fffa8fffff8cfffabcffffffff33fff8bafc",
  "f82f44fffb6ff42644f122f4f8aacff82f44f622f6f4a24cf022f4fff24df17357f8aaccf8bacff8afccf8",
  "bg11/17fffffffff81f45fffffff89facf01ef4f9be8cf45f64f4d6c4f7ff15ffffffff160ff11f55f0b60",
  "4fffffff89f8cf8df9efcaa9eff33fff03f0cf8af54fbfa2ff06204ff2ff6f8aa9cf0af04f02284f52304f",
  "022f4ff2244ffffffff6644fcbe8ffaaf9cfaaabef60206ffdbfff41207fc0f46fffffff50216f412f7fff",
  "ffff40f0ef40286f60a0ff42ff6fff206ff1317f51317febaaffccfcefd9b9ff88afcff9bfff8ba8cf88fc",
  "cfaaaaffffffff88afff8aa8cf88f8cfdffccfccedcf8aafcfffacdf9fb9dff8a9cf8da8ffa9f8cf88a9cf",
  "02f84ff3ffff01f05fa4f44f33f6ff00f04f08ff6f8ff8cf10ff4f19f95f40f04f07f24ff0f0ff11f15f80",
  "f04fa9f8ff8cf8cf88f9dff2f04ff57ffff1304ff0f44ff632fff030fff13f4ffabfeff5f1fff238fff03f",
  "4ff2f04ff0304ff1315ff03f4ff9b8fffaf8cffff9cf33337ff3ffff2322ffa2f66f22f2fff666ef232fef",
  "aaaaef26f2ef222a6f773b7f222f6ff2226f77777fe223fffbaaffaafaefeeabeffffffff13fff51694fc1",
  "f5ff733bffffffff512ffffba9df71f15fffffff63276ff3214ff5f54fddf9df412ffffbabffc9f9cfdfa9",
  "cfff28ffff3fffff284ffff5dfff22ffff31dfff2fcfffeccffff04ffffd4fff204fff644fff204fff317f",
  "ffb15fffa8fffff8efffb9df182f5ffdffff192f5f98ff4f3a2fff98afff18ff4f9fafcf1cff4f382f4fd9",
  "bf5f9aff4ff82ffffb3f5f18ff5ffbafffbfffffbbffef483f4ff13fff633f6fe2ff6f622fff492fcf557f",
  "5ffbbfdfc0ff4f482f4f446f4f533f5fffffff713f5f546f4fe9efffdfffdfc8afff82244ff33fffc7744f",
  "dff55faa26ff8a264f962f6f9bbfdfffffff862c4fcaaccfaaaeeff2244f933d5fffffff8becff8afccf8e",
  "adc"]

/-- Packed bitset 66 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask66 : Nat := sunMask% [
  "fafaaefffbfff8fa8df8ffcffafaaff9fb9ff8fafcf8fa8cf8ff8cf9fb9dfcfa8cf9fbbdfffa8cf9fbbdfb",
  "faaff8faaff8fffcf8fa9cf20244ff13fffffffffa2f66f22f6ff13355f0f2f4f8aaccf00ff4f546cffd9b",
  "fdf02f64fff244f11355fffffff8dacff88fccf8fadcfb0f06ffffffff1f07ff0f46ff2f6ffd4f4fffffff",
  "f9af8ffbafaffb2ff6fd0f2ff92f06ff8f8ef91f17fffffff99f8ffffffff9af9ff11f15ff1ffff13f55f9",
  "1f55f77f7ff11f15f11ff5ffbf9ff55f55f11ff5f51f35ff3f15ffff75f11f15f11f15f99ffff9df9df99f",
  "9ff00304ff33fff0120ffa1f44f22f2ff113f5f002f4fefeccf00f04ff0286f40324f06204ff0304ffffff",
  "f00204f89a8ff88f9cfffffff2f204ff33fff8baccf82f44ff222fff22f4f222f6f8aa8cf02f04f02284ff",
  "ffffff3204ff2604fffffff06224f8fafffaaf9cf8aa9cfffa8cfff3fffff204fffff4fff32ffff224fff2",
  "f5fffafcffff26fffffffff315fff204ffff37fff337fff204fffa8fffff8cfffabcffffffff33fff8bafc",
  "f82f44fff36ff02644f122f4f8aacff02f44f222f6f42244f022f4fff245f17357f8aaccf8bacff8afccf8",
  "bg11/17fffffffff81f45fffffff89facf016f4f9be8cf45f64f456c4f7f715ffffffff160ff11755f0360",
  "4fffffff89f8cf8df9ef8aa9eff33fff03f04f82f54f3f22ff02204ff2ff6f8aa9cf02f04f02284f52304f",
  "022f4ff2244ffffffff6644f8be8ffaaf9cfaaabef60206ff9bfff41207fc0f46fffffff50216f412f7fff",
  "ffff40f06f40286f6020ff42ff6fff206ff1317f51317febaaffccfcefd9b9ff88afcff9bfff8ba8cf88fc",
  "cfaaaaffffffff88afff8aa8cf88f8cfdffccfccedcf8aafcfffacdf9fb9dff8a9cf8da8ffa9f8cf88a9cf",
  "02f04ff3ffff01f05fa0f44f33f6ff00f04f00ff6f8ff8cf10ff4f11f95f40f04f07f24ff0f0ff11f15f00",
  "f04fa9f8ff8cf8cf88f9dff2f04ff57ffff1304ff0f44ff232fff030fff13f4ffabfeff1f1fff238fff03f",
  "4ff2f04ff0304ff1315ff03f4ff9b8fffaf8cffff9cf33337ff3ffff2322ffa2f66f22f2fff6666f232f6f",
  "aaaaef26f26f222a6f77337f222f6ff2226f77777f2223fffbaaffaafaefaeabeffffffff13fff51614fc1",
  "f5ff7333ffffffff512ffffba9df71f15fffffff63276ff3214ff5f54fddf9df412ffffbabffc9f9cfdfa9",
  "cfff20ffff3fffff204ffff55fff22ffff315fff2f4fffeccffff04ffffd4fff204fff644fff204fff317f",
  "ff315fffa8fffff8efffb9df182f5ffdffff192f5f98ff4f3a2fff182fff18ff4f9fafcf1cff4f382f4f59",
  "3f5f1aff4ff82ffffb3f5f18ff5ffbafffbfffffbbffef403f4ff13fff633f6fe2ff6f622fff412f4f557f",
  "5ffbbfdf40ff4f402f4f446f4f533f5fffffff713f5f546f4fe9efffdfffdfc8afff82244ff33fffc7744f",
  "dff55fa226ff82264f922f6f9bbfdfffffff862c4fcaaccfaaaeeff2244f93355fffffff8becff8afccf8e",
  "adc"]

/-- Packed bitset 67 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask67 : Nat := sunMask% [
  "g22/dg11/dffffffdffffddg29/dfffffdg25/7d75g28/75ff7f7g16/dfdg11/7ffffffff757dfffffffff",
  "dfdfffdg29/efcfffefeffddg10/bef8ffbffag17/9fffdfeefbffbffffffff9df9g14/9bf97g13/dffdff",
  "f7ffffdffd7f57ff5g17/dg10/9ffffffff33f9ff57g10/9ffbdfffffff2f727g14/bfedff3f3ffd97fdf0",
  "1efffefefdfeffeg16/62fff576ffffffffb9g10/bbfbg26/8affcff2f2g14/ceffcfeffffffbfbdg10/4f",
  "ffffacfffffffdffbdfdffffffafbcg145/df6fcf7f6fcfcfefffefffeg13/5fffffffffdg19/dfffcg25/",
  "a9g10/a9g10/bbffffeffffffdg18/7fff31ffff7f7g22/efbeg14/affcffffbfffef26ff2ff6ffeffefff",
  "fbfffbfbg15/2f64ffffffff7f7dffbfbfffbfbcfffffffefefeg13/dg11/dfffffff7f7g25/4fffffff6f",
  "6fff7fff5f7g21/aaefeg31/8cefff8beag20/dffffffffefffffbfff9fbff9fffffb9faefffffff0fff6g",
  "13/afffcffbffff88ff4f2aff6f8fffcfbfffeff9ffdfffffff6ffffff8ffffbbfffffdffdffdfffffdffc",
  "g32/777fffbfffff1fffffbg11/bg13/dfff9fffff9fddff97g10/bffdg29/effafffffeffefffefeffbff",
  "ffffffeg20/aeg10/bfffffbfffffaffeg28/dffff7bffffffff5f6fffffe9dg21/61fffff76ffff9df5f7",
  "ffffffbffdffbcg115/5f6f7g13/dfffcfffffff99ffff1bff5fffffffbfffeg13/dffffff9efffff7fdf1",
  "fffdffbffffbg29/eaffefffffffcbffeffdg46/dg26/eeg17/dffaf6fffff7fffeff6g28/efff2fffff7g",
  "11/bffffffffcffffff"]

/-- Packed bitset 68 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask68 : Nat := sunMask% [
  "g83/dg25/7g77/7g59/dg17/bg41/dg125/3fff7g25/dfffdfffffffefffdg49/bg29/8fffeg19/cfffdfe",
  "fffffffffdg41/dg145/dfffdfffffcfcg53/dfffdg25/eg11/ag17/eg63/eg29/7g181/bfffeg31/bffff",
  "fbg47/dfffffbg11/3g17/bg15/7fbfffefffffffbg29/bg129/dg47/eg103/dg59/dfffdg115/5g21/eff",
  "fffff9fffff9fffdg47/dg37/eg11/cg177/dffffff"]

/-- Packed bitset 69 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask69 : Nat := sunMask% [
  "g34/dg11/ddg29/dfffffdg58/7g35/7fffffffff57dfffffffffdfdg33/efcfffeg17/ef8ffbffag17/9f",
  "ffdfffffffbffffffffddf9g14/bffdg17/dg12/7g23/dg10/9g11/bg14/bffbffffffff3ff6g15/bfedff",
  "bf3ffffffdf39ffffffffdffffeg17/2fffdg10/b9g10/bbfbg26/9affdffaf3g15/effcg22/4ffffffdff",
  "fffffdffbdfdffffffafbeg149/eg91/bbg58/77ffffff7g43/cg11/eg11/eg29/dg11/dg37/dg47/dffff",
  "fffff7fffffff5f7g21/beg34/9cfffffffag20/dg14/bfffffbffdffffffdfeefffffff9g17/bffffffbg",
  "10/bag10/bffffffdg17/9g11/dg47/777fffffffff5g31/dfff9fffffdfddff97g10/bg32/eg11/eg17/e",
  "g47/eg28/dg14/5ffffffff9dg22/1ffffff7ffffbff5ffffffffbffdfffeg115/7f7g15/dfffcg13/1bg1",
  "0/bg17/dffffff9ffffffffdf5fffdffbffffbg30/affeg11/eg49/dg26/eg18/dffag43/efffbg26/efff",
  "fff"]

/-- Packed bitset 70 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask70 : Nat := sunMask% [
  "g83/dg26/d7g75/757g10/dfffffdg29/eg11/dg11/effffbg41/ddg124/2f7g16/bffdffffffff9ffdg11",
  "/dfeg19/effff5g10/b9g10/bbg28/8affcg20/effdfeg35/dfffffdffffffeg152/eg91/e9g11/9g16/ef",
  "fffffdg22/71g50/dg165/7g27/aeeg33/adg47/9ffffdg17/1g17/bg12/8ff4fbbg10/bfffeff9g17/dg1",
  "1/dffdffdg47/bfffffdg17/bg17/dg11/97g10/bg32/eg11/eg109/dg45/df5f7fffffffffdg119/5f6g1",
  "9/cffffffff9ffff9bg10/bg24/dg10/1fffdg37/eeg17/dg92/dg50/7g33/"]

/-- Packed bitset 71 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask71 : Nat := sunMask% [
  "g22/dg23/ddg35/dg58/5g23/dg11/7g11/dg11/dg35/cg23/8ffbffag17/9g11/bg26/bffd7g16/dg36/d",
  "g10/9ffffffff7ff9g14/bffbffffffff3ffe7g16/edffffbffffffdg11/dg22/ag26/bffbg26/9fffcfff",
  "f3g18/cg22/4g14/dg15/eg167/eg167/eg17/eg169/5g23/bfffeg31/bffffffffag35/bffffffffdffff",
  "ffffeefffffff3g17/bg17/bg11/bg86/7g53/ddg125/eg28/dg14/dffffffffbg23/9g11/bff5ffffffff",
  "bffdfffeg115/7fff7g17/cg13/9g11/bfffeg29/df5fffdg41/eg61/dg26/eeg64/eg37/"]

/-- Packed bitset 72 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask72 : Nat := sunMask% [
  "g28/bfffffbffbffffffffbffbfffffbg32/bfffffbg11/bg24/7f7ff7fffff77f5fffffffffdfffffff7d",
  "ffffddffffdfffffffffdffd7ddfffffffddfdg11/ddg16/57ffffd7ffff7fff7f7g11/dg14/d5f7ffdffd",
  "fffdfffff5g10/ddfdg11/dg122/dffffffffdfffff3ffffffff1ffffffffddf1ff35fffffff5ff77ffff9",
  "g14/7ff3dg31/dfffdf9fff5ffbfbffffbf7f3bffffffb9df1bf3g15/bbdfffbffdfffffff5f3bdg16/ddg",
  "15/755fffff7fff77ffffbg13/dffff7g10/3d7ffffdg16/37dffffdg35/d7ffff7fff3f7fff7fffffffdf",
  "ff3f77ffbbfffff35ffffbg10/7fdfffbbffffbbdfffffffffbg22/9g12/bffff9g11/55ffff5dg17/9fff",
  "ff5fffffb7g16/dg22/dfffdffffbfffffbfffbfffffbf9dfffffdfdfffffdbfdffdbfffffbffdg11/dffb",
  "fbg26/dfffffdg12/bbfffdbg18/bfffffffffdbffffffbfffffffffdbbffffbbg12/dg135/7f7fff3f3ff",
  "bbg10/bfffffbffffff3f7fffffbg15/3f3fffffbfffffffffbfbg24/7ff7f3fffbbbfff1ffffffbffff5f",
  "7ffffbffff13ffffbf9fff9bfdff57ddff13ffff9f9g11/9dg19/bfffffbg11/bfffffffbfffffffffbfff",
  "ffffbg11/bg17/bg27/5f7fdfdg17/51fffffbfbdffbfbdfffffff7b377ffbbbfffdg11/13fffffbbg11/b",
  "dg121/7fffdf9fffdffbffffffbfff19g10/9fffdfffbfffddbfffdffffff9g10/5fffdffbbg10/bg16/7f",
  "ff7fffff7f77g10/d7g11/5ff7f5dff7f5dff7g14/5ffff55fffffdg11/dg18/7d7ffffd5ffb7ffffbbf7g",
  "11/dfffffffffbf5ffbbdfffbbffffbbg30/dd"]

/-- Packed bitset 73 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask73 : Nat := sunMask% [
  "g28/bg17/bg47/bg47/7ff7fffffffffdg29/dffd7ddffffffffdfdg29/dfffffdg23/dg27/dfffffdg10/",
  "ddfdg143/dfffff3ffffffff1ffffffffddf9ffbffffffff7ff77ffff9g17/bdg31/dfffff9fffdffbfbff",
  "ffffff3bffffffb9dg26/bffdfffffffdfbbdg183/bfffff3g23/bfffffbg33/bg54/bfffff7g50/dg14/b",
  "fffffbffffffffdffffffffbg11/bffdg11/dffbg28/dfffffdg18/bg18/bfffffffffdg17/dbbffffbbg1",
  "48/7fffffff7ffbbg10/bg12/7f7g21/7g47/7f3ffffbbfff1ffffffbffffdffffffbfffff7ffffff9ffff",
  "fffffdfddff13ffffff9g32/bfffffbg19/bg17/bg29/bg31/dfdg17/51fffffbfbdg14/b777ffffffffdg",
  "11/17ffffffbg140/dfffdfffffffffbfff99g10/bfffdfffbfffffbfffdffffffbg10/dfffdffbbg40/7g",
  "11/7g11/dffffffff7f7fff7g19/55g37/dfffffddffbg30/bf7ffbbfffffbffffbg33/"]

/-- Packed bitset 74 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask74 : Nat := sunMask% [
  "g37/bg11/bg182/dfffffdg23/dg14/ddg11/dfffffdg10/ddfdg134/dffffffffdfffffbffffffff9g11/",
  "9ffbdfffffffdffffffff9g18/dg31/dfffdf9fffdg13/bffffffff9dfdg35/dfffdg34/dg46/bffffffdg",
  "16/bffffffdg70/bg69/bg30/dg23/dfffffdg80/dg35/dg31/dfffffdg13/bg23/bg29/bfffffbg263/bf",
  "fffdg11/dffffffbffffdbffffff9fffffffffdffdffdbffffff9g32/bfffffbg11/bg25/bg57/dfffdfdg",
  "27/dfffffdg20/dg11/dg146/df9fffdfffffffffbfff9dg10/9fffdfffbfffddbfffdg17/dfffdfffbg51",
  "/dg12/dg34/ddg37/dfffffddg23/dg15/bg44/"]

/-- Packed bitset 75 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask75 : Nat := sunMask% [
  "g28/bfffffbffbffffffffbffbg44/bg137/57ffffd7ffff7fff7f7g11/dg14/d5g11/dfffff5g10/ddfdg",
  "134/dffffffffdfffff3ffffffff1fffffffffdfdg11/5fff7ffff9g14/7fffdg35/df9fff5fffffffffbf",
  "7f3bffffffb9dg26/bg10/5f3fdg183/bfffff3fffffbg57/9g12/bffff9g17/5dg17/9fffff5fffffb7g3",
  "9/dfffdg14/bfffffbfddfffffdffffffffbffffdffffffbg14/dffbg28/dfffffdg12/bfffffbg28/dg17",
  "/dbfffffbg254/7ff7fffffbbbfff1g18/bffff13ffffff9fffffffff5ffdff13ffff9f9g32/bfffffbg19",
  "/bg17/bg29/bg27/5f7fdfdg24/bffdffbffdfffffff7bbf7fffbffffdg11/13fffffbg135/7fffdfdfffd",
  "ffbffffffbfff19g10/bfffdfffbfffddbfffdffffff9g10/5fffdffbbg27/7fff7fffff7f77g10/d7g11/",
  "dffff5fff7f5fff7g14/5ffff55fffffdg30/7d7ffffddfffffffffbf7g21/bf5fffbg44/"]

/-- Packed bitset 76 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask76 : Nat := sunMask% [
  "g28/bg17/bg47/bg11/bg38/dg29/dg12/dfdffffffffddfdg11/dg23/dg23/dg27/dfffffdg10/dffdg11",
  "/dg122/dffffffffdfffffbffffffff9g11/9ffbdg16/9g18/dg31/dfffff9fffdffffbffffffffbffffff",
  "ff9dfdg20/dffffffdfffffffdfffdg16/ddg47/dg41/dffffdg70/bfffffbg63/bg111/dg29/dg23/dg11",
  "/dg31/dfffffdg13/bfffdg19/bg17/bfffffffffdfbg162/bffbg11/bg20/bg23/bg11/bg29/bffffbbff",
  "fdffffffbffffdffffffbg12/9fffffffffdfddffdbffffff9g11/9dg19/bfffffbg11/bg25/bg11/bg49/",
  "dfdg17/dffffffffbdffffbdg20/dg11/dg19/bdg127/9fffdfffffffffbfff9dg10/9fffffffbfffffbg2",
  "1/dfffdg68/dg34/ddg37/dfffffddg33/bfffffbg43/d"]

/-- Packed bitset 77 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask77 : Nat := sunMask% [
  "fafeeffffffff8feadfcfffffeffaffffffff8fffffafeacf9ffadf9ffbdfcfeeff9fffdffffaffdfffdfb",
  "ffbffcg18/e26fff17fffffffffeffeef6ffffff3b7ff7fffefeaaecfeg12/9bffffff6effff6df713fdff",
  "fffffedag16/af6g11/37ffffefff2fefff5f7ffffffffbefaffbffaffbbffffd4feff9ff36ff9feffd1fb",
  "ffffffffd9fag122/0fb6fff7ffff0fa2fffffe4ff2f2fff1bfdf31ffffefeecf9ffbfff9bbff51b77fffa",
  "24ff5f65fffffff11bb7g26/bffffffbecf8ffedffafafffabfcfabffffaabacfbg19/becffbfaffffffff",
  "dfbbdfcg133/7fff8fafeg10/7fffff76f1fffefafbeff9fffffffbfff6f26ef9faf6ffffeffff3fffbfbf",
  "ffefaeg21/3g10/8g12/9ffff01ffffbbffffcfffffddg22/51ffff1b7g21/cafffffbffff1ff3df8fffcf",
  "bff3fffff3cffbffffaafbcf9fffdf9bffdf5af6ef8fffdffbfeg12/dfcbfag14/6f2fffffffffcfaaffcf",
  "ff6g10/36g13/dffbffdfbbffefa6ffcfffeffff37fffbfffdfbbffefaag14/aeaffffdffff8faeef8fffe",
  "faafeffffffff8dffffaabeefffffffdfffffccefef8fffeffffeffffbffff9ffffcdaeg14/0afefffffff",
  "f0ff65ffffe6ffffffff8f74f09ffefafffcf9fffdf99ffdf6cf66f8ff64ff9f7ffd9ffdffdff5ffdg23/5",
  "7g13/5ff7f3fff333fff1ffffffbffffffbfffbbbfff13f7ffff35ff1f37ff1bbdff13f5ff9bbg14/bg11/",
  "bfaaffbffeefbffbffffefefffffefbfbbffbffaffbfbbffffbfffbfbffffffag16/aag21/97fff5f6b4fc",
  "fffff77g10/51fffffbfbdffffbdfffffff63276fffa34ff5f75fddfbdff13ffffbabg16/2g11/2b4fffff",
  "dffff3fffff3ffffffefffefcffffbdfffffdfff27efffe74ffff35fff3bffffbb5fffebg14/5e6ffffdff",
  "ff3f2fdfdfffcfbbffffffafff19ffffbfafcfbfffdfb9bfffddbfff9ffffff9g10/5dffdffbag15/4ag10",
  "/7fff7fefff6f62fffff9fffff5g16/dfffff4cff6fffff7fffffff73ffff55ff7fe9g16/ca2efff37fffc",
  "f7e4fdfff5feafefffb3f7ff7ffeffbbfffffffffdfbfdfdbbfffefaeeff3fe5g13/ebeeg13/"]

/-- Packed bitset 78 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask78 : Nat := sunMask% [
  "g19/dg29/dfffdg29/dfffffffdg19/3ffff3g34/eeffffeg29/713g10/dbg16/eg23/6fffffdg10/befff",
  "fbg29/d5g10/ddg124/0ffffff7g23/9ffdfffffffefffcfdg19/ef6ff5g10/b9g29/bg10/8ffffffag16/",
  "eeffcg37/dfffdfdg133/7g25/efffffefffbg11/bg29/bg28/3g10/eg12/9g16/effffffdg22/71g29/eg",
  "41/effcfffffdg35/dg19/eg17/dg29/dg21/eg13/dg23/aebg21/aag10/8fffffafffeg23/efffffffffb",
  "ffff9ffffddbg15/0g30/9ff4f8fffefefffcf9fffdff9ffdg11/7ffdffffd9ffdffdffdffdg23/57g16/7",
  "fffffbg23/bg14/7ff9fffff9ffdff97g61/efffbg11/bg11/bg23/bg23/7fffffffffcg27/dg23/6fffff",
  "ffdfffdfff3g129/5e7ffffdg10/dg17/bg15/dffdg17/9g10/5fffdffbg34/effffffeg58/dg24/afffff",
  "3g17/afffffbg41/7g33/"]

/-- Packed bitset 79 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask79 : Nat := sunMask% [
  "g13/bffbg11/bffffffffbg95/7ffffffff7ff7fffffffffdg14/dg14/df7d7fdffffffffdg31/77g14/7f",
  "7g26/d5g11/dffffd5g10/ddg136/3ff3ffffffdffff7ffffffff3fffffffffdfdg11/5ff77ffffbg14/7g",
  "39/df9fffdffbfbffffbfffbbffffbfbbdg26/bfbffffffffdfffdfdg139/bg12/7fffff77g21/bfffff37",
  "ffffbg17/bg39/dg12/bffff9g11/dfffffddg22/51fffffb7g39/dfffdg14/bfffffbffdfffffdfdfffff",
  "fbg11/bg14/dffbg28/dfffffdg47/dg17/dg143/dg24/dg10/dffffffdfffffdffffdg18/dg44/7ff7fff",
  "ffbfbfff1g23/17f7ffffbfffbfbfff1ffdff17fdff9fbg26/bfbfffffffffbg17/bfbg17/bg29/bg27/5f",
  "7f5fdg27/dfffffdfffffff7fb77fffbfffffffdfffffffff3fffffbg135/3fffdfdfffdffbg10/3bg14/d",
  "fffffffddffffdffffff9g10/5dffdffbg28/7fff7fffff7f77g11/7g16/dfffff5fff7g14/7ffff55ffff",
  "fdg30/7f7fffff7ffbfffffbbg23/bffffbbfffffbffffbg33/"]

/-- Packed bitset 80 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask80 : Nat := sunMask% [
  "g19/dffffffffbffffffffbg11/dg17/9fffdffffbg14/dg53/7fffefeeaecg14/9bffffff6effff6df7d3",
  "fdffffffffdbg36/efff2feg14/befaffffffffbbfffff5fffffffbeff9ffffd1fbffffffffddfbg143/eg",
  "20/efeeeffffffff9bbfff1b77ffff26ffdf67fffffff71bf7g37/9ffffffafafffaffeg40/bffffffffdf",
  "ffdfdg152/7ffffffff1fffefeffeffdfffffffbfffff37g11/effff3fffffbg39/cg12/bffff0g11/cfff",
  "ffddg22/51g46/8fffffbg17/aaffcfffffdffffffffbf7ffffffdffbfeg12/dffbg34/cg14/bg14/dffff",
  "fdffbffffffffcfffeffff37fffffffdffffffffbg143/eg12/efcfffefefffcfdfffdffdffdffdffffcff",
  "fcg11/dffdffdg44/7f7fffbg23/bfffff1ff7ffff75ffbff7ff9ffdff9ff5ff9g37/efffffbg12/efffbb",
  "fffffefffffbffffbfffffbffffffag16/bbg32/eg43/bfffffffeg15/bfffffbg42/bg34/37fffff7ffff",
  "f37fff7fffffbf7ffffbg32/dg17/3fffffbfffffffffdffffffffdffffdffffff9g10/5fffdffbg34/eff",
  "ffffeg28/dg29/ddfffffdg41/afefffbg11/bg17/bbfffffaeg37/"]

/-- Packed bitset 81 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask81 : Nat := sunMask% [
  "g13/dfffdfdg27/dfdg17/dg15/dfffffffdg50/7ff7fffffffffdg22/7ffffffff7d7g10/dg37/efffefe",
  "g15/efefffffeg21/dfffffdg10/ddg136/effefffffecffaf2fffbffff39fffffffecfdg12/bf77ffff2f",
  "ffdg11/9g38/cf9fffdffafag15/effcg37/dfbbdfdg139/efeg27/bg11/bfffff3g23/bg39/8g12/bg11/",
  "bffffcffffffdg22/75fffffb7g43/cffff3fffff3effbfffffafbefffffdffffffffbg11/bg14/dffbfbg",
  "26/cfefffdg37/bfffffffffcfffffffff7fffffffdfbfffffbg135/cg18/bf7ffa9g10/9g14/7ffeff6g1",
  "5/dg47/7f3fffbfbfff1g24/7f7ffffbfff9fffffdffdff97g35/efffffffefffffffffefefffffffffbg1",
  "7/bg29/bg29/efcfcg17/5ffffffffbdg15/377ffff3ffffff7fffffffff3fffffbbg140/dfffcg13/19g1",
  "0/bfffdfffbfffffbfffdffffff9g10/5fffdffbbg33/efffefeefffffbg52/ddfffffbg31/eefffffdffa",
  "feffffff7g21/bffffbbfffffbefff3g33/"]

/-- Packed bitset 82 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask82 : Nat := sunMask% [
  "ffffeeg16/cfffffbg17/8cfffffdg10/aeg11/dfffffdffffefffffag11/9eg34/7ff5g29/dff7ffff7ff",
  "fff75ffffffffdffdg11/dg23/cg23/cfffffeg17/dg11/dffffffffdffcg11/dffbffdg12/dffffdg14/7",
  "ffffffff9ffffffdfffff7g10/9ffffff5g13/bffffffff9fffff9ffbffeefffffffdffefffffdeffff3ff",
  "ffffff1ffffffffccf9ffaefffffff7ff37fdff0g14/bffacf9ff8ffbffbg11/cffffffffdfffff9ffdcff",
  "ff3ffffffff3ffffffff9cfdffeg17/0ffffffdfffffffdffacg10/beffffdfffffceg11/dg17/eg11/cff",
  "ffeg12/7g11/7fff77ffff76cffffcfffffcg24/eg27/bfffffffefffbfffff3fefffffffffbg11/bfeg37",
  "/bffeg11/eg17/eg22/7ffffff7g17/bfffffbffffbfeg17/cfffffffffbfefffffffffbfefffffdfffbff",
  "fffbfffffbfffff7fdfffffffff7fcg15/bfffffbfefffffffdfffffdg13/bfff5g11/dfffefffbfffffbg",
  "11/bf7fffffff5f3fffffffffdfffffffbfff9fffeg10/ecg19/9ffffffffaff9ffacg23/dfffffdffffbc",
  "f9ffafffffeeffffbefbg35/bg11/bg41/bfffffbg37/73ffffbg11/bg11/bfffff7ffffff9ffffbffffff",
  "ddfff3ffffff9fffffdfffff9ffffbg19/eg11/efffffffffbfefffffefffbfffffbg11/bg11/bg13/eg23",
  "/cffffdg14/5ffffffff9dg16/76ffff9ffffff7fffffff5ffffffffbffdffdfffff9g112/bg15/9fffcff",
  "fffffffbfff9g11/9fffefffbfffffbfffdg15/dfdfffdfffffffbfffffffffefdg15/efffffeg11/eg13/",
  "dfffcfffff7f7f7f6fdfbg15/5fffdg15/bffffffeeg10/efffffddfff7g17/bg11/bf7fffbeefffbeffff",
  "3fffff7g18/ceffffde"]

/-- Packed bitset 83 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask83 : Nat := sunMask% [
  "g22/dg23/ddg35/dg58/7ff7g32/7g10/75g11/dg35/cg23/cfffffeg17/dg20/dffdg14/bffdg12/dffff",
  "dg14/7ffffffffdg12/7g10/bg29/bffffffffbg26/3ffffffff1g32/2g18/df9ffbffbffbg20/dfffffdf",
  "ffcffff3g41/4g18/dg10/beg10/dg47/eg28/77ffff7ffffffdg30/eg35/eg35/eg37/bffeg11/eg17/eg",
  "22/7ffffff7g48/cg11/eg51/7fcg31/dfffffdg65/7f7g21/bg35/bffffffffag42/ef9ffffffffeeffff",
  "fffbg35/bg11/bg85/77g53/ddfff7g55/eg17/eg47/eg23/cffffdg14/5ffffffffbg23/9ffffff7fffff",
  "ff7ffffffffbffdg137/dfffcg13/9g11/bfffeg29/dfffffdfffffffbfffffffffeg23/eg11/eg95/dg35",
  "/7g10/eg30/efffffe"]

/-- Packed bitset 84 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask84 : Nat := sunMask% [
  "g28/bg17/bg47/bg11/bg38/dg29/dg14/dffffffffdffdg11/dg23/dg23/dg44/dffdg11/dg18/dffffdg",
  "23/9ffffffdg16/bffffffdg13/bg14/9ffbg11/dg14/bffffffff9g11/9ffbg14/dffbg18/dg31/dfffff",
  "dfffdffffbffffffffbffffffffddg22/9ffffffdfffffffdfffdg16/dfffffdg12/dg29/dg41/dffffdg1",
  "00/bg39/bg86/bg24/dg29/dg23/dg11/dg21/bfffffffffdfffffdg13/bfffdg19/bg17/bfffffffffdfb",
  "g129/bg35/bg11/bg41/bg44/bffffbg11/bg11/bg12/9g11/ddfffbffffff9g11/9ffffbg53/bfffffbg1",
  "1/bg49/dg19/dffffffffbg47/bg11/bg128/9fffdfffffffffbfff9g11/9fffffffbfffffbg19/dfdfffd",
  "g19/dg83/dg44/ddg21/bg11/bfffffbfffffbfffffbg32/"]

/-- Packed bitset 85 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask85 : Nat := sunMask% [
  "g142/7ff5g32/7ffff7fffff7dg11/dg35/cg23/cfffffeg17/dg20/dffdg30/dffffdg23/dffffffdffff",
  "f7g10/bg38/bffeeg17/effff3ffffffff1fffffffffcf9ffag17/2g14/bffedg31/dfffff9fffdffff3g1",
  "8/cg22/4ffffffdfffffffdffacg22/ceg11/dg17/eg11/effffeg24/7fffffffff7ecffffdg30/eg39/bg",
  "29/bfeg37/bg93/eg17/cg11/eg11/efffffdg23/dg11/cg21/bfefffffffdfffffdg37/bg17/bf7ffffff",
  "f5f3g129/bg35/bg11/bg85/73ffffbg11/bg11/bg12/9ffffbffffffddfff3ffffff9g16/bg19/eg11/ef",
  "ffffffffbg11/bg17/bg49/cffffdg14/5ffffffff9g23/9ffffff7fffffff5ffffffffbg140/dfffcffff",
  "fffffbfff9g11/9fffffffbg25/dfdfffdg41/eg11/eg49/dg26/eeg16/ddg35/7g10/eg37/"]

/-- Packed bitset 86 in the quad geo1r01pos x certificate. -/
noncomputable def certificateQuadGeo1R01PosXMask86 : Nat := sunMask% [
  "g142/7ff5g32/7ffff7fffff75g11/dg11/dg23/cg23/cfffffeg29/dffffffffdffdg11/dffbffdg12/df",
  "fffdg14/7ffffffffdg12/7g10/bg20/bg14/9ffbg26/3ffffffff1g11/bffag17/2g14/bfffdg31/dffff",
  "fdffddffff3g41/4ffffffdg11/dg16/dfffffdg12/dg17/eg11/effffeg24/7ffff7ffff7fcffffdg30/e",
  "g35/eg33/bfeg37/bffeg52/7ffffff7g23/bg24/dfffffffffbg23/bg11/bfffff7fdfffffffff7fdg21/",
  "bfffffffffdfffffdg13/bfff5g15/efffbg17/bfffffffff7f3g21/bg15/dg19/bffffffffbffbffbeg23",
  "/dfffffdfffffcfbg17/bg35/bg11/bg85/73ffffbg11/bg11/bg12/9g11/ddfff3ffffff9g11/9ffffbg1",
  "9/eg11/efffffffffbfefffffefffbg17/bg11/bg37/cffffdg14/5ffffffff9g23/9ffffff7fffffff7ff",
  "ffffffbg11/9g112/bg15/9fffcfffffffffbfffbg11/bfffefffbg25/dfffffdg17/eg17/efffffeg11/e",
  "g69/bg24/ddg35/7g10/eg36/e"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R01PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R01PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo1R01PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo1R01PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo1R01PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo1R01PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo1R01PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo1R01PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo1R01PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo1R01PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo1R01PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo1R01PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo1R01PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo1R01PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo1R01PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo1R01PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo1R01PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo1R01PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo1R01PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo1R01PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo1R01PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo1R01PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo1R01PosXMask22
private noncomputable def m23 : Nat := certificateQuadGeo1R01PosXMask23
private noncomputable def m24 : Nat := certificateQuadGeo1R01PosXMask24
private noncomputable def m25 : Nat := certificateQuadGeo1R01PosXMask25
private noncomputable def m26 : Nat := certificateQuadGeo1R01PosXMask26
private noncomputable def m27 : Nat := certificateQuadGeo1R01PosXMask27
private noncomputable def m28 : Nat := certificateQuadGeo1R01PosXMask28
private noncomputable def m29 : Nat := certificateQuadGeo1R01PosXMask29
private noncomputable def m30 : Nat := certificateQuadGeo1R01PosXMask30
private noncomputable def m31 : Nat := certificateQuadGeo1R01PosXMask31
private noncomputable def m32 : Nat := certificateQuadGeo1R01PosXMask32
private noncomputable def m33 : Nat := certificateQuadGeo1R01PosXMask33
private noncomputable def m34 : Nat := certificateQuadGeo1R01PosXMask34
private noncomputable def m35 : Nat := certificateQuadGeo1R01PosXMask35
private noncomputable def m36 : Nat := certificateQuadGeo1R01PosXMask36
private noncomputable def m37 : Nat := certificateQuadGeo1R01PosXMask37
private noncomputable def m38 : Nat := certificateQuadGeo1R01PosXMask38
private noncomputable def m39 : Nat := certificateQuadGeo1R01PosXMask39
private noncomputable def m40 : Nat := certificateQuadGeo1R01PosXMask40
private noncomputable def m41 : Nat := certificateQuadGeo1R01PosXMask41
private noncomputable def m42 : Nat := certificateQuadGeo1R01PosXMask42
private noncomputable def m43 : Nat := certificateQuadGeo1R01PosXMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo1R01PosXMask44
private noncomputable def m44 : Nat := certificateQuadGeo1R01PosXMask45
private noncomputable def m45 : Nat := certificateQuadGeo1R01PosXMask46
private noncomputable def m46 : Nat := certificateQuadGeo1R01PosXMask47
private noncomputable def m47 : Nat := certificateQuadGeo1R01PosXMask48
private noncomputable def m48 : Nat := certificateQuadGeo1R01PosXMask49
private noncomputable def m49 : Nat := certificateQuadGeo1R01PosXMask50
private noncomputable def m50 : Nat := certificateQuadGeo1R01PosXMask51
private noncomputable def m51 : Nat := certificateQuadGeo1R01PosXMask52
private noncomputable def m52 : Nat := certificateQuadGeo1R01PosXMask53
private noncomputable def m53 : Nat := certificateQuadGeo1R01PosXMask54
private noncomputable def m54 : Nat := certificateQuadGeo1R01PosXMask55
private noncomputable def m55 : Nat := certificateQuadGeo1R01PosXMask56
private noncomputable def m56 : Nat := certificateQuadGeo1R01PosXMask57
private noncomputable def m57 : Nat := certificateQuadGeo1R01PosXMask58
private noncomputable def m58 : Nat := certificateQuadGeo1R01PosXMask59
private noncomputable def m59 : Nat := certificateQuadGeo1R01PosXMask60
private noncomputable def m60 : Nat := certificateQuadGeo1R01PosXMask61
private noncomputable def m61 : Nat := certificateQuadGeo1R01PosXMask62
private noncomputable def m62 : Nat := certificateQuadGeo1R01PosXMask63
private noncomputable def m63 : Nat := certificateQuadGeo1R01PosXMask64
private noncomputable def m64 : Nat := certificateQuadGeo1R01PosXMask65
private noncomputable def m64c0 : Nat := certificateQuadGeo1R01PosXMask66
private noncomputable def m65 : Nat := certificateQuadGeo1R01PosXMask67
private noncomputable def m66 : Nat := certificateQuadGeo1R01PosXMask68
private noncomputable def m67 : Nat := certificateQuadGeo1R01PosXMask69
private noncomputable def m68 : Nat := certificateQuadGeo1R01PosXMask70
private noncomputable def m69 : Nat := certificateQuadGeo1R01PosXMask71
private noncomputable def m70 : Nat := certificateQuadGeo1R01PosXMask72
private noncomputable def m71 : Nat := certificateQuadGeo1R01PosXMask73
private noncomputable def m72 : Nat := certificateQuadGeo1R01PosXMask74
private noncomputable def m73 : Nat := certificateQuadGeo1R01PosXMask75
private noncomputable def m74 : Nat := certificateQuadGeo1R01PosXMask76
private noncomputable def m75 : Nat := certificateQuadGeo1R01PosXMask77
private noncomputable def m76 : Nat := certificateQuadGeo1R01PosXMask78
private noncomputable def m77 : Nat := certificateQuadGeo1R01PosXMask79
private noncomputable def m78 : Nat := certificateQuadGeo1R01PosXMask80
private noncomputable def m79 : Nat := certificateQuadGeo1R01PosXMask81
private noncomputable def m80 : Nat := certificateQuadGeo1R01PosXMask82
private noncomputable def m81 : Nat := certificateQuadGeo1R01PosXMask83
private noncomputable def m82 : Nat := certificateQuadGeo1R01PosXMask84
private noncomputable def m83 : Nat := certificateQuadGeo1R01PosXMask85
private noncomputable def m84 : Nat := certificateQuadGeo1R01PosXMask86

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [60, 17159, 5569, 13571, 30735, 21917, 46231, 76421, 23726, 130720, 13678, 13897, 33758, 62540,
    228, 17334, 13656, 49302, 80206, 50843, 46277, 19548, 29742, 17717, 130739, 46102, 79089,
    31732, 124665, 33943, 130754, 31669, 29854, 130768, 38831, 19581, 49248, 33842, 14492, 130791,
    1005, 130810, 130826, 72305, 46317, 49368, 60682, 5967, 101533, 130847, 39062, 34589, 50931,
    18029, 39648, 130862, 110307, 130878, 97468, 130893, 19901, 34165, 103281, 22174, 130908,
    46594, 94677, 94667, 68686, 130917, 871, 130933, 62918, 54068, 130958, 22628, 14087, 130960,
    121718, 6133, 67000, 72506, 6356, 130991, 81186, 24336, 54619, 6101, 61175, 130997, 18043,
    131017, 131033, 87222, 131042, 24125, 61303, 80674, 81637, 39088, 22142, 14524, 131056,
    131074, 33232, 54590, 131094, 6952, 46354, 101264, 131115, 131125, 34732, 76750, 80161, 25939,
    94839, 56361, 68737, 63156, 67827, 131142, 63284, 22063, 102029, 131167, 7118, 40677, 35004,
    122866, 54828, 49547, 52598, 1381, 101699, 30128, 122850, 71713, 131170, 59729, 131188,
    131214, 19069, 125935, 131224, 54860, 131247, 24399, 27021, 114822, 131254, 23661, 105359,
    63197, 20603, 101801, 3145, 20369, 131271, 24508, 99131, 131283, 118254, 2885, 57192, 114271,
    85259, 110790, 48081, 17932, 131297, 40493, 114078, 131325, 46833, 131328, 131358, 131370,
    131382, 124611, 1520, 119659, 131402, 2492, 22938, 120951, 109206, 125996, 111985, 120109,
    131415, 47043, 115780, 32116, 9161, 131427, 50606, 23055, 128464, 1953, 121346, 131453, 53353,
    2714, 17884, 102253, 53515, 54264, 41252, 79440, 57375, 36188, 51806, 131468, 18217, 15305,
    80037, 87599, 131485, 131502, 41903, 131516, 124634, 47927, 54971, 80831, 86236, 69310,
    131533, 8750, 131547, 131563, 73527, 14876, 131572, 64191, 30372, 73893, 102465, 131588,
    131615, 131631, 51241, 14914, 131633, 51519, 36594, 55059, 82527, 21695, 24845, 8973, 26167,
    39987, 85884, 40588, 103780, 35166, 90085, 109079, 81730, 131654, 131671, 61480, 87638,
    131681, 120075, 131711, 85942, 35384, 47870, 79360, 66220, 113992, 22837, 41165, 93068,
    131727, 73729, 20019, 131738, 20820, 131744, 131761, 30250, 131778, 129964, 131794, 73460,
    86824, 73486, 69033, 79518, 120010, 131813, 14910, 24773, 51492, 130297, 40937, 63330, 111701,
    131828, 77316, 2598, 40751, 73405, 131850, 114231, 42041, 131868, 9645, 87854, 9648, 131886,
    131899, 131905, 131922, 48147, 131949, 131964, 131977, 110700, 131986, 132010, 71440, 27563,
    132016, 132045, 132048, 132079, 3429, 96485, 132083, 121426, 132098, 132114, 132131, 88029,
    132155, 110530, 132165, 132186, 88141, 132203, 132213, 132234, 128209, 3589, 132250, 3641,
    3655, 88177, 102647, 132264, 69977, 42842, 42857, 132275, 132290, 132304, 132324, 132351,
    132365, 132382, 132385, 132405, 132418, 127082, 43156, 132441, 132457, 132470, 43212, 132487,
    132496, 21188, 132527, 109562, 132536, 83173, 132548, 132574, 132582, 132607, 132609, 48430,
    95038, 127253, 132636, 132640, 132661, 18451, 132676, 4256, 4273, 132692, 132716, 132726,
    132737, 132759, 91393, 132772, 52117, 132792, 132813, 132825, 132844, 88745, 132859, 88761,
    132873, 132887, 132905, 132913, 132937, 28480, 11136, 102850, 112754, 132951, 55336, 124854,
    132961, 19263, 16393, 112784, 117113, 132981, 132997, 133016, 133035, 4740, 133044, 4799,
    133068, 4857, 11446, 133086, 24848, 133091, 133118, 133129, 133151, 53937, 133156, 133174,
    133196, 107573, 133215]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [133223, 33118, 31403, 133242, 120485, 133250, 110427, 133276, 120514, 5147, 133289, 133299,
    133323, 133330, 133355, 96215, 133374, 133387, 133400, 133411, 110250, 133426, 79746, 133446,
    133464, 133482, 133503, 133514, 75497, 133532, 133537, 133559, 133574, 58862, 133595, 29092,
    16700, 124369, 84210, 133605, 91152, 89428, 123923, 133622, 133632, 133662, 78231, 92170,
    113309, 133666, 45090, 133687, 133709, 23279, 133715, 133730, 133746, 60339, 133767, 133782,
    119412, 133807, 113492, 65233, 133813, 45264, 66836, 133824, 133844, 62671, 133868, 133880,
    133901, 133909, 108323, 29353, 133928, 120696, 133947, 23364, 111162, 133963, 133981, 133998,
    84742, 134006, 134024, 60391, 13114, 13181, 134044, 134053, 23450, 134069, 129507, 134088,
    134107, 134126]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 13528, 17092, 49190, 18705, 38707, 17113, 32676, 32470, 134134, 18680, 19518, 134144,
    25417, 18795, 134175, 77917, 60703, 134185, 103671, 103301, 31250, 71888, 52485, 13819, 31070,
    134192, 134223, 13789, 29790, 33263, 19564, 25517, 134228, 31526, 31560, 29747, 33718, 29716,
    50812, 55737, 76530, 46249, 46094, 22099, 31581, 17262, 76460, 5765, 134247, 113795, 134257,
    33760, 13714, 70816, 80542, 129906, 6768, 39041, 134275, 38898, 134297, 51099, 585, 91598,
    134313, 1179, 39756, 54814, 76876, 127933, 125634, 92348, 483, 90561, 101418, 799, 15544,
    134330, 9464, 47165, 1247, 51032, 51171, 76863, 46461, 134347, 34662, 101545, 14957, 1593,
    50956, 49694, 14503, 32750, 134359, 90916, 87371, 35148, 56640, 134368, 24566, 98667, 18985,
    119933, 109343, 134390, 79562, 41566, 96099, 23128, 90817, 54456, 3013, 31340, 6743, 6062,
    6076, 134400, 13981, 79035, 34598, 1638, 40388, 47202, 39895, 68791, 111637, 7168, 115541,
    66164, 7270, 98579, 96966, 134422, 134444, 56484, 121828, 51313, 77259, 32076, 17838, 72843,
    66151, 59769, 40325, 125075, 21669, 134462, 35610, 73444, 104007, 40796, 51885, 134475, 25348,
    15383, 8791, 55021, 134481, 134500, 73571, 8888, 134527, 9420, 36249, 134540, 134547, 41578,
    22378, 95860, 36335, 134564, 134576, 134599, 16166, 123275, 134620, 125525, 4196, 134635,
    125542, 103589, 11271, 11287, 134651, 90720, 120449, 84139, 134659, 134677, 109991, 89541,
    134700, 29189, 78066, 134710, 134720, 45873, 67563]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [45993, 33659, 50852, 134746, 31321, 17431, 72044, 21630, 5746, 61052, 134752, 19003, 5506,
    19376, 159, 49645, 5674, 134769, 134792, 1117, 38938, 6006, 19618, 49708, 97386, 23992, 35063,
    79285, 134807, 2316]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47, 134817, 46021, 21959, 33959, 134837, 5674, 134769, 34380, 34423, 31778, 134848, 1117, 6006,
    78286, 96812, 2735, 63709, 134876, 134892, 134910, 70039, 129902, 134917]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [33659, 47, 21959, 134746, 5506, 19376, 49645, 55705, 989, 14131, 25137, 134769, 134848, 6006,
    6093, 23992, 79285, 96812, 24401, 134752, 101593, 104718, 73099, 134876, 134934]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [45993, 134817, 46021, 50852, 5506, 19376, 159, 38811, 34335, 14129, 17139, 5674, 31778, 1117,
    134947, 97386, 35063, 78286, 86570, 19003, 134962, 8800, 101957, 70039, 134989]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 134817, 17092, 49190, 18705, 38707, 33263, 25517, 17700, 33862, 52485, 13819, 31560, 29747,
    134997, 33906, 31250, 71888, 135009, 17238, 33718, 29716, 71975, 135029, 33818, 23736, 5765,
    134247, 59610, 77933, 55705, 38811, 46464, 135042, 31845, 29702, 97332, 135058, 560, 85004,
    31975, 46249, 46094, 34380, 34423, 125634, 92348, 85095, 49430, 748, 760, 127933, 483, 130712,
    55930, 87196, 126886, 14414, 80513, 1255, 67781, 30816, 135074, 108962, 39580, 51016, 62634,
    95488, 92615, 98672, 20610, 2735, 24030, 122970, 125043, 135089, 63709, 85180, 109121, 51032,
    51171, 34662, 14957, 47202, 7168, 135106, 63253, 78286, 15587, 32750, 134359, 96812, 135128,
    56640, 134368, 98667, 18985, 77039, 30940, 7467, 30957, 53342, 59753, 135150, 20639, 92693,
    70971, 41733, 2562, 135153, 110825, 36135, 53029, 135173, 135184, 3175, 93106, 66074, 5848,
    68791, 115541, 135201, 135220, 135247, 135258, 135275, 87371, 79261, 20139, 135283, 35148,
    121801, 119798, 135296, 85649, 135314, 77269, 135334, 7876, 40705, 41695, 135344, 95750, 2577,
    61943, 135363, 87875, 135389, 135405, 135416, 135438, 36964, 135453, 93728, 129902, 135471,
    116952, 135477, 43920, 43951, 37536, 83903, 32378, 135495, 135506, 124360, 96602, 135526,
    107723, 134917, 33169, 89606, 135551, 45220, 135553, 135573, 12922, 118731, 129457]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 13528, 17113, 29790, 19564, 33959, 134837, 134228, 31526, 25417, 18795, 134175, 77917,
    31778, 134848, 6219, 51099, 55849, 585, 54247, 121221, 38898, 134297, 90561, 799, 33760,
    13714, 39041, 134275, 1117, 6006, 1724, 134422, 32887, 51313, 67246, 52857, 71852, 135598,
    135604, 135618, 88211, 135641, 135660, 12971]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [25417, 18795, 33959, 134837, 33887, 17357, 54247, 121221, 19530, 92216, 31778, 134848, 62817,
    118099, 118970, 6226, 31652, 95648, 119500, 67410, 20069, 114807, 59956, 115939, 1186, 885,
    18079, 39917, 7193, 135678, 103933, 55558, 9016, 63883, 66201, 15754, 135686, 135696, 135726,
    77368, 135732, 66486, 989, 34335, 22437, 103767, 31804, 14167, 67230, 6620, 19706, 60568,
    135744, 61783, 96306, 135760, 15051, 108922, 130421, 40509, 135788, 134422, 35749, 135792,
    35129, 135810, 135839, 135854, 40209, 51623, 20590, 51313, 135865, 71599, 135885, 126027,
    36507, 17897, 135898, 36695, 86648, 55313, 135912, 123442, 122457, 48745, 135920, 135939,
    119135, 105082, 135660, 12971]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 13528, 23506, 17113, 134228, 18795, 19564, 17357, 135959, 92216, 90561, 22487, 121221,
    134848, 135732, 134837, 1247, 1593, 72200, 51766, 72979, 9306, 54035, 885, 1117, 80542, 47229,
    54707, 101553, 96306, 135760, 56595, 1724, 103933, 35749, 55558, 135854, 105335, 7080, 67246,
    36507, 53528, 30229, 35610, 135598, 69268, 135981, 135618, 86648, 135989, 12971]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26, 13528, 25164, 17113, 31526, 25417, 29790, 33887, 97621, 19530, 110341, 799, 54247, 31778,
    66486, 33959, 47165, 49694, 136006, 36120, 64029, 17905, 1186, 62929, 6006, 70816, 26109,
    128333, 47754, 103933, 130421, 91525, 35129, 135810, 136017, 32887, 55558, 51623, 98122,
    52857, 71852, 136038, 17897, 63674, 15346, 51885, 136063, 135641, 135939, 85726, 135660]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [47, 26, 13528, 46021, 32676, 49190, 38707, 18705, 17113, 25137, 134144, 33263, 52485, 136066,
    5765, 134228, 134746, 121221, 17238, 18795, 134247, 76460, 90776, 76530, 71888, 19564, 29716,
    31560, 136080, 17262, 6093, 80542, 134257, 55705, 14414, 78095, 134223, 97332, 72200, 46094,
    134837, 34380, 134848, 39756, 134313, 134175, 1247, 38898, 6006, 1593, 127933, 92348, 799,
    22017, 70816, 50956, 90561, 67443, 109280, 2721, 72979, 9306, 1255, 76876, 31805, 5976, 14499,
    68709, 135106, 7270, 42096, 96812, 91514, 32887, 56640, 135296, 85649, 134752, 85025, 7080,
    135334, 68969, 102274, 35610, 135598, 136099, 9437, 134547, 136112, 33314, 35660, 23128,
    36335, 134275, 13981, 54035, 14957, 38938, 34470, 49694, 68791, 47229, 101553, 111695, 1724,
    32858, 134359, 97003, 136138, 121828, 51313, 105335, 77259, 136146, 136169, 52635, 30957,
    115808, 93083, 135173, 136187, 51827, 69268, 32188, 134527, 9420, 30875, 109048, 41578,
    136205, 95860, 82362, 136217, 55147, 135618, 134876, 134892, 136233, 136245, 136262, 136284,
    123275, 128829, 134934, 4196, 135453, 136297, 96661, 136310, 135495, 11960, 136326, 135506,
    84139, 136345, 134659, 96602, 48831, 135526, 110258, 134917, 52277, 136363, 79786, 136379,
    136391, 78066, 12971, 129456, 136404, 85523, 38600, 118080]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [33659, 21959, 17092, 46076, 29747, 103669, 134192, 31250, 31581, 19376, 77917, 134769, 134185,
    14131, 55677, 129906, 80649, 34192, 71852, 53528, 90817, 3013, 9464, 42073, 50812, 136421,
    51032, 34535, 54814, 34662, 136447, 115541, 35148, 134368, 26483, 101593, 21669, 134540,
    104718, 73099, 54496, 134620, 109991]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [134817, 33659, 17092, 31250, 103669, 92216, 31074, 34423, 560, 585, 53528, 38811, 62634, 51032,
    34662, 136447, 7168, 115541, 54707, 135744, 135854, 51766, 30229, 101593, 21669, 135981,
    136462, 136479, 129902]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [33659, 21959, 136487, 46076, 134192, 71922, 103669, 21996, 77917, 72048, 19376, 110454, 14131,
    55677, 50812, 76517, 136421, 34423, 31074, 110295, 34192, 71852, 53528, 136505, 134769, 51016,
    34535, 61212, 14167, 136447, 95261, 54707, 135744, 47754, 15059, 51766, 101593, 21669, 135981,
    136521, 136479, 33077, 136541]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [134817, 18680, 17092, 31250, 13819, 25417, 103671, 6768, 31526, 77917, 34423, 134297, 129906,
    560, 585, 34192, 71852, 53029, 29747, 33760, 38811, 25517, 51032, 1117, 483, 115541, 98579,
    135128, 21669, 134462, 63709, 51885, 134910, 129902, 5032, 32378, 136546, 33169, 135660]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [134817, 26, 13528, 21959, 32470, 17092, 18705, 38707, 17113, 17139, 19518, 25517, 13819, 38864,
    134247, 31526, 50852, 54247, 135009, 25417, 5765, 17262, 55737, 25535, 31260, 29790, 33718,
    29747, 122210, 76460, 70816, 134947, 113795, 38811, 61336, 87196, 13789, 29702, 136006, 46249,
    33959, 34423, 1179, 31778, 91598, 77917, 47165, 134297, 1117, 49694, 125634, 483, 90561,
    55798, 80542, 14503, 799, 31857, 36120, 64029, 30290, 63709, 54814, 67781, 14166, 50952,
    136574, 1367, 63253, 66164, 22507, 78286, 1724, 32750, 136577, 20139, 135283, 19003, 101779,
    98122, 7876, 71852, 2114, 47545, 51885, 8781, 31147, 55021, 24734, 134390, 101641, 136594,
    8888, 39041, 34662, 134792, 47709, 62929, 34598, 1593, 115541, 26111, 14605, 47754, 73116,
    102088, 96966, 134422, 134444, 91525, 32887, 7396, 134368, 18096, 25307, 72761, 77039, 20856,
    136038, 119947, 8706, 81696, 3175, 9337, 25348, 15383, 136620, 98870, 134481, 98420, 73571,
    40867, 9963, 128535, 136628, 136651, 136665, 135641, 134910, 70039, 10206, 134576, 125525,
    136674, 4196, 36964, 16321, 135453, 136700, 129902, 136708, 85322, 135477, 136724, 43920,
    28574, 136745, 54333, 136761, 90720, 136773, 44643, 134989, 134659, 135526, 136791, 118546,
    135660, 12923, 70387, 104488, 136806, 136818]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [45993, 46021, 49190, 121234, 31560, 103301, 31070, 71888, 22099, 5506, 134175, 5674, 60703,
    14129, 55679, 6768, 80702, 87243, 135598, 63674, 41566, 134330, 136843, 96099, 50814, 25547,
    51171, 1024, 76876, 14957, 24225, 68791, 134359, 87371, 70884, 134962, 104007, 134475, 8800,
    101957, 63746, 134599, 103589]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47, 45993, 49190, 71888, 103303, 19530, 70768, 34380, 135056, 51099, 63674, 55705, 51016,
    51171, 14957, 24225, 47202, 68791, 61783, 128333, 130421, 17905, 15346, 134962, 104007,
    136063, 136853, 81076, 134917]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [47, 134134, 49190, 52485, 71888, 18795, 103301, 129906, 134228, 134175, 34380, 38898, 6768,
    135058, 51099, 87243, 135598, 93106, 31560, 13714, 55705, 33263, 51171, 6006, 127933, 68791,
    15587, 56484, 2735, 35610, 104007, 40796, 134892, 136876, 135471, 136890, 116952, 134917,
    12971]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45993, 46021, 13561, 121234, 31070, 86528, 103301, 127230, 134175, 80178, 5506, 97284, 14129,
    55679, 50814, 61067, 25547, 34380, 70768, 136901, 87243, 135598, 63674, 119227, 5674, 62634,
    46487, 1024, 31804, 24225, 136918, 101553, 61783, 128333, 1809, 17905, 134962, 104007, 136063,
    88203, 103471, 136939, 81076]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [17092, 49190, 13561, 136487, 60, 17159, 55433, 75, 33700, 25190, 33739, 33758, 13840, 62540,
    29702, 97332, 97349, 78910, 38831, 19581, 33887, 13733, 17357, 136951, 29742, 17717, 77871,
    19485, 50843, 19548, 52485, 13819, 50852, 134746, 135017, 17246, 51016, 62634, 66074, 5848,
    20069, 114807, 989, 34335, 130958, 118970, 127883, 80175, 130960, 31652, 136969, 25949, 39278,
    34012, 127894, 31288, 6443, 136985, 49491, 136996, 137010, 56181, 67692, 14266, 94695, 137032,
    137043, 92072, 131094, 6952, 22661, 103722, 56098, 32621, 6463, 137057, 6493, 51007, 85095,
    130864, 748, 34165, 19706, 60568, 94677, 94667, 31948, 95447, 135042, 126886, 31845, 80513,
    137079, 65984, 76863, 77178, 46461, 31921, 7185, 135670, 85884, 35166, 137095, 137109, 7478,
    85041, 92525, 101985, 87332, 54707, 137126, 128333, 1726, 130421, 32889, 135854, 137151,
    72829, 137156, 96265, 40058, 121250, 96306, 135760, 78286, 40493, 98637, 96812, 35129, 135810,
    131382, 137183, 53342, 59753, 77849, 137198, 7114, 35000, 131415, 128464, 63970, 51766, 26811,
    102268, 8688, 17905, 137209, 137230, 31139, 60087, 55038, 9437, 93024, 137232, 91659, 40064,
    137259, 56440, 125485, 56265, 137270, 137290, 24312, 35242, 67069, 137304, 66294, 70971,
    131681, 77391, 129857, 110825, 119871, 20019, 85150, 137316, 51424, 42166, 9269, 47947, 8116,
    98774, 137338, 51915, 26502, 73813, 137357, 19012, 137363, 57201, 48043, 137377, 136598,
    40875, 101654, 63736, 40904, 15462, 137403, 68138, 96913, 137420, 35636, 98495, 136205,
    137432, 35656, 27517, 137445, 105796, 26167, 40588, 137469, 63393, 36372, 51667, 109012,
    87444, 120049, 71599, 71606, 118233, 60751, 137482, 118886, 135885, 51368, 24495, 20790,
    105891, 126043, 137492, 121356, 93072, 137505, 64046, 30250, 63613, 80039, 81703, 119199,
    95356, 137523, 86824, 127427, 103342, 79531, 137536, 69330, 118787, 103347, 73856, 92995,
    137560, 93021, 115317, 15941, 18334, 2265, 98509, 137581, 62452, 20998, 24830, 137591, 137604,
    112229, 20806, 47998, 49961, 137620, 137633, 131905, 137649, 137670, 137683, 116066, 64445,
    137708, 137722, 137734, 137754, 132079, 137772, 137782, 137802, 137816, 21853, 119271, 42541,
    137831, 116195, 137854, 137858, 132186, 137876, 10023, 120233, 137897, 137906, 137925, 137951,
    137952, 137969, 69948, 88177, 137989, 138006, 3696, 138027, 138043, 54272, 138057, 138078,
    132318, 138093, 99557, 70067, 122374, 102756, 138107, 138119, 138130, 53836, 138155, 132457,
    138163, 127092, 68247, 138181, 138201, 138212, 60982, 138224, 132574, 138253, 138269, 135898,
    109568, 138273, 138292, 138311, 93660, 138328, 138346, 126539, 43535, 138367, 138369, 138393,
    37019, 135989, 138405, 130483, 138423, 138441, 138450, 74341, 138475, 138490, 138511, 10985,
    83538, 138519, 74534, 138542, 123515, 132981, 138555, 138561, 28635, 11342, 90367, 11446,
    87145, 115064, 58344, 89056, 91111, 138587, 138605, 115149, 138609, 138636, 133129, 11811,
    122457, 58550, 62319, 107514, 138654, 138658, 138681, 138697, 138715, 89241, 138733, 138740,
    16526, 138767, 138782, 107744, 12057, 138792, 85726, 75564, 100509, 109915, 138815, 138819,
    29092, 138844, 138860, 86989, 138864, 138880, 45084, 133687, 138902, 138924, 60358, 138933,
    138945, 138974, 12740, 138982, 138993, 52336, 139019, 139027, 139042, 16824, 139071, 65566,
    139077, 139101, 139113, 139135, 66970, 139138, 139161, 139176, 139186, 84854, 139204, 84930,
    76394, 139225, 139237, 113700]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (2, -1, -1) (0, 1, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [24157, 5569, 13571, 61760, 31234, 46231, 76421, 50363, 31465, 55705, 38811, 114676, 111226,
    33263, 25517, 29799, 13625, 134997, 33906, 5765, 134247, 130754, 31669, 22098, 31580, 80206,
    46277, 14342, 122788, 139263, 124701, 34380, 34423, 46354, 101264, 130712, 55930, 139269,
    19787, 17504, 139282, 6120, 17578, 31804, 14167, 72077, 55951, 139306, 52900, 871, 130933,
    1186, 885, 54399, 40193, 24460, 1179, 39756, 17531, 92352, 831, 34509, 15119, 34957, 22437,
    103767, 39987, 32750, 135269, 131332, 126960, 103780, 56640, 119663, 34907, 121801, 98667,
    18985, 7498, 139316, 139332, 69215, 17874, 102243, 53528, 64029, 36135, 122970, 105718, 78451,
    131488, 41889, 9306, 63674, 135184, 135089, 41348, 106017, 6062, 6076, 26152, 125935, 134359,
    92445, 20170, 27021, 134368, 139359, 139367, 15754, 82201, 94850, 139380, 139397, 77368,
    95787, 63513, 25334, 36507, 71852, 36120, 131775, 135173, 17897, 135598, 72979, 3175, 73460,
    41969, 14876, 56907, 139420, 8834, 87731, 139434, 105785, 97824, 131588, 112118, 14914, 36272,
    63810, 2972, 104043, 55059, 3288, 68162, 3300, 91470, 36646, 135438, 139443, 139471, 132607,
    139481, 136677, 36964, 127572, 139490, 10837, 139517, 135453, 134635, 139533, 93728, 33077,
    96661, 132844, 123442, 139544, 139567, 139580, 37119, 105021, 139593, 139613, 37536, 139624,
    53937, 139639, 107524, 33118, 135920, 28863, 139661, 136338, 96602, 139667, 102985, 135526,
    134677, 139683, 107723, 136939, 118550, 139707, 139715, 12222, 139741, 139759, 79829, 135551,
    139775, 139778, 135553, 139805, 139814, 135660, 139838, 129391, 139851, 65544, 12971, 139861,
    139873, 13061, 59387, 68479, 113716, 139897]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [25164, 23506, 33718, 29716, 31250, 71888, 49248, 33842, 13658, 49300, 55690, 52497, 71975,
    135029, 85004, 31975, 228, 17334, 81186, 24336, 21634, 87196, 139916, 14414, 52635, 72761,
    61065, 76519, 46317, 5967, 130893, 103295, 131115, 131125, 139930, 76680, 127448, 102465,
    87791, 21695, 59610, 77933, 1255, 67781, 95478, 24516, 78837, 97758, 47345, 30915, 15227,
    35417, 90195, 14881, 57192, 30372, 139939, 101982, 15476, 110790, 139962, 139968, 82527,
    21012, 36695, 107064, 123617, 48745, 92035, 139994, 140004, 24998, 133882, 23364]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47, 134817, 25164, 23506, 13542, 140029, 50297, 71975, 135029, 110312, 19894, 55690, 52497,
    22487, 110341, 76436, 18756, 140042, 25576, 33798, 21940, 33959, 134837, 140050, 140076,
    33923, 46257, 65902, 46201, 34528, 59866, 1035, 38952, 140095, 55889, 52669, 76831, 73222,
    140100, 81819, 18857, 39050, 134280, 34732, 76750, 98580, 56495, 72650, 114744, 60721, 140115,
    3150, 64093, 99132, 41951, 140131, 140158, 140175, 140189, 50185, 140205, 140222, 140237,
    65228, 140255]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47, 23506, 13542, 50297, 29716, 71975, 55690, 33718, 71888, 121221, 76436, 49248, 31957, 33923,
    50312, 134848, 90467, 25271, 18756, 17334, 22487, 14414, 81819, 21634, 87196, 131115, 57384,
    65902, 140042, 76510, 76519, 24336, 38952, 61927, 130893, 52635, 60721, 66384, 80321, 59608,
    18857, 39050, 1255, 59866, 95478, 66086, 24516, 6540, 95507, 140261, 98580, 103935, 47345,
    67944, 140280, 60042, 67096, 66377, 140100, 51778, 81525, 66578, 27313, 58323, 50185, 28798,
    140297, 111162, 140311]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [134817, 25164, 140029, 50299, 33718, 135029, 52497, 29716, 31260, 54247, 18758, 33842, 140331,
    46257, 90630, 31778, 79153, 80224, 76436, 228, 87196, 110341, 18857, 139916, 14414, 131125,
    69290, 46201, 25576, 84972, 61065, 81186, 59866, 24361, 103295, 72761, 140348, 140115, 140355,
    77933, 81819, 134280, 67781, 38952, 22644, 95478, 24516, 65982, 76929, 140370, 56495, 55560,
    30915, 140280, 140394, 73220, 122699, 60042, 140404, 140421, 90219, 140444, 48031, 140158,
    140457, 10654, 140472, 133901, 140485]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [24157, 47, 134817, 5569, 13571, 25164, 23506, 13542, 140029, 33768, 13722, 50297, 55690, 52497,
    140042, 25576, 76436, 18756, 50363, 31465, 139271, 110312, 19785, 19894, 13904, 338, 65902,
    46201, 13832, 62783, 139306, 55871, 52900, 39809, 6307, 46381, 50892, 19499, 130903, 46601,
    33798, 21940, 80206, 46277, 31074, 70768, 81819, 32801, 18857, 13939, 17531, 92352, 22437,
    103767, 34528, 1186, 59866, 1035, 885, 38952, 34041, 140095, 120919, 55889, 140050, 140076,
    61420, 1495, 24460, 27051, 52669, 63225, 76831, 140506, 70792, 135173, 3175, 39050, 134280,
    6062, 6076, 19945, 19726, 103935, 131318, 55560, 131405, 113954, 15676, 98997, 99019, 135141,
    96653, 73222, 139380, 41730, 66227, 140100, 25334, 120901, 17884, 3150, 30229, 78451, 51463,
    131502, 99132, 106017, 15346, 116634, 132844, 85954, 140514, 140532, 33118, 75337, 140544,
    140571, 140589, 140597, 140620, 140237, 84476, 140638, 140655, 59214, 140255, 140670, 52759,
    65664, 108453]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [45998, 33660, 114676, 111226, 55705, 38811, 33923, 46257, 134997, 71951, 33906, 90061, 51039,
    51176, 34732, 31804, 76750, 14167]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [12,45998,33660,33933,46257,51039,51176]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [14, 45998, 111226, 33923, 46271, 71902, 51176, 34732, 21634, 22487, 140261, 140676, 107071]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [12, 33660, 114676, 33933, 46257, 31260, 51039, 76750, 139916, 110341, 140370, 30979, 92040]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [24157, 47, 13542, 5569, 13571, 23506, 50297, 55690, 13714, 32599, 55705, 76436, 50312, 31465,
    46231, 18756, 134769, 17449, 76519, 59608, 111226, 71902, 33906, 49248, 134837, 33923, 90776,
    13625, 5765, 338, 46201, 90467, 95642, 110312, 31957, 33798, 140042, 76510, 140691, 39809,
    62783, 124701, 139306, 21634, 6307, 22487, 54200, 65902, 70768, 46354, 14342, 53363, 21940,
    139282, 81819, 871, 13939, 19726, 34732, 24516, 6120, 39189, 18857, 134848, 34528, 885, 24462,
    76831, 15676, 64093, 46277, 25517, 39756, 17531, 103767, 59866, 14167, 61927, 654, 140708,
    140261, 98580, 140727, 131405, 139316, 98997, 140100, 114012, 96359, 36135, 51778, 68979,
    71746, 81525, 66578, 34421, 96838, 6076, 34509, 140076, 95507, 19069, 140743, 61420, 111740,
    103935, 40509, 85117, 20170, 103780, 120047, 121799, 36412, 140756, 140779, 78218, 60721,
    139380, 66227, 140792, 67096, 63513, 66384, 36507, 140808, 35534, 36208, 30038, 140825,
    131502, 99132, 3175, 106017, 15346, 140837, 30407, 57269, 91713, 110524, 77507, 36693, 116634,
    140857, 139490, 10837, 139533, 33077, 132844, 139544, 88997, 58323, 139624, 140877, 140297,
    140886, 133632, 140908, 124923, 140918, 75762, 113288, 140937, 140959, 140974, 140977, 140995,
    140571, 141012, 140620, 59214, 45323, 141039, 141044, 139824, 139851, 12959, 12971, 110605,
    120804, 140311]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [71975, 121221, 38811, 33893, 31675, 80206, 14352, 17226, 19787, 50363, 134997, 130712, 141059,
    56119, 131115, 52635, 57384, 369, 72077, 130893, 47345, 98667, 105718, 24336, 1579, 49322,
    6540, 54399, 51308, 135275, 131332, 126960, 76928, 103962, 136138, 98156, 15648, 66052, 34957,
    97015, 69215, 131775, 135173, 80321, 141073, 139805, 135660, 141091]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [14, 45998, 134817, 140029, 17226, 23531, 141059, 25576, 5881, 19894, 41730, 140676, 85954,
    141115, 141120]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [14, 25137, 141146, 33893, 14352, 17226, 103364, 6006, 39575, 125744, 130893, 23531, 24336,
    5881, 1579, 49322, 72048, 54399, 30151, 76928, 1495, 103962, 136138, 41730, 97015, 67271,
    69215, 36524, 3150, 141156, 141170, 140676, 85954, 50728, 141120, 33116, 95204]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [134817, 13832, 71975, 33893, 25576, 140029, 80206, 52497, 134997, 52900, 19894, 55889, 130903,
    55871, 46257, 31804, 52669, 50363, 38811, 831, 125745, 51308, 134368, 63225, 140506, 70792,
    131829, 41730, 36120, 3150, 135173, 105718, 51463, 140158, 127572, 85954, 33118, 140222,
    140255, 135660, 141091]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [24157, 134817, 140029, 13571, 5569, 25164, 50299, 52497, 33760, 38789, 38811, 18758, 90630,
    50363, 76421, 76436, 5674, 68523, 61065, 77933, 114676, 31260, 134997, 33842, 33959, 46257,
    25535, 29799, 134247, 13904, 65902, 79153, 141192, 140331, 19894, 21940, 25576, 84972, 55871,
    39805, 13832, 139263, 52900, 139916, 46381, 110341, 23530, 46201, 31074, 101264, 122788,
    86500, 33798, 17504, 32801, 18857, 130933, 19945, 76750, 95478, 17578, 46423, 81819, 31778,
    1186, 1035, 24460, 52669, 99017, 41951, 80206, 33263, 1179, 92352, 22437, 31804, 38952, 24361,
    101388, 90806, 51308, 131318, 140370, 56495, 7498, 113954, 73220, 112222, 15317, 135184,
    140421, 77124, 141200, 90219, 140444, 34370, 6062, 948, 831, 140050, 26152, 39987, 56408,
    135269, 76929, 24399, 98055, 1495, 141228, 135839, 125503, 55560, 96653, 140394, 141235,
    94850, 140348, 59798, 63950, 25334, 140115, 24649, 141261, 17884, 3150, 30229, 135173, 78451,
    17897, 8732, 141268, 97026, 30367, 141282, 105554, 66521, 120138, 101920, 69355, 98456, 36646,
    48406, 10654, 141300, 132951, 141314, 141328, 79684, 52944, 141356, 141370, 48546, 88904,
    102915, 141380, 48747, 140532, 33118, 28863, 141399, 102985, 139683, 136939, 139707, 140472,
    141410, 140597, 141424, 84476, 140638, 23350, 141441, 135660, 141466, 141476, 139861, 13061,
    113599, 141494, 140485]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [135029, 54247, 55705, 46398, 130752, 46277, 141506, 22552, 139269, 31465, 33906, 55930, 72008,
    24185, 131125, 72761, 69290, 141523, 55951, 103295, 30915, 18985, 41348, 81186, 47680, 22033,
    65982, 95506, 102088, 113864, 40193, 119663, 140727, 34907, 121801, 15119, 47022, 113879,
    141546, 53468, 139332, 140355, 3175, 73460, 141567, 139775, 12971, 141581]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [12, 33660, 47, 13542, 22552, 54201, 140042, 72008, 30123, 110312, 135141, 141589, 111340,
    30979, 75337]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [47, 62783, 135029, 46398, 140042, 13542, 46277, 55690, 33906, 139306, 110312, 140095, 39809,
    46601, 33923, 14167, 76831, 31465, 55705, 34509, 46499, 134359, 140727, 27051, 140506, 70792,
    135141, 40750, 120901, 72979, 99132, 3175, 41348, 132844, 50185, 75337, 139667, 140237, 65228,
    12971, 141581]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 17139, 31268, 46398, 141504, 22552, 110154, 1117, 108969, 46498, 103295, 54201, 81186,
    47680, 30123, 22033, 80178, 56197, 95506, 61420, 102088, 113864, 40193, 135141, 53468, 141605,
    139332, 128494, 99132, 3199, 95705, 141630, 111340, 132846, 141647, 30979, 75337]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [47, 5569, 23506, 55677, 92216, 22299, 60441, 121221, 46231, 111226, 25475, 49248, 134746,
    50812, 55705, 62540, 71975, 55784, 59608, 130739, 76519, 31675, 141656, 71888, 134837, 17700,
    5765, 18732, 17238, 25517, 19581, 139282, 23736, 136066, 141674, 61303, 34380, 76863, 103767,
    34732, 5848, 95478, 46317, 5976, 72200, 50956, 118970, 22142, 80513, 31611, 90467, 14414,
    14352, 34165, 871, 141695, 136985, 95261, 96723, 654, 31845, 1579, 54214, 130997, 131092,
    6952, 131115, 134848, 39062, 39468, 21634, 85004, 67914, 989, 39756, 24516, 124701, 130893,
    56181, 121718, 94677, 71809, 68686, 22487, 6076, 1255, 32621, 14492, 24336, 30810, 141698,
    14167, 1624, 141724, 7185, 47229, 54707, 135744, 119606, 98667, 52635, 98672, 15648, 140507,
    15666, 72843, 26243, 39895, 104561, 1663, 68709, 96945, 63253, 114690, 1381, 111695, 95507,
    56595, 54399, 141738, 141759, 50583, 128399, 105359, 59753, 59943, 63883, 120951, 139367,
    135865, 135344, 105977, 53528, 51806, 141771, 48085, 93024, 24054, 14499, 92238, 141784,
    26528, 95488, 141807, 137156, 40058, 26167, 78837, 110208, 40509, 51591, 85117, 76802, 131224,
    141823, 90494, 141834, 96812, 40541, 76928, 40561, 135854, 40209, 136138, 140727, 137270,
    85649, 7467, 76831, 67881, 92679, 59931, 141854, 22938, 9016, 20671, 67942, 67958, 36412,
    15766, 82201, 120113, 60751, 135153, 32116, 141871, 41165, 135885, 51368, 141878, 63513,
    69215, 20790, 24671, 36481, 57131, 102253, 141900, 42141, 36135, 141170, 71746, 125874, 80037,
    135598, 72979, 9306, 73462, 101624, 32188, 141905, 141929, 141937, 85900, 9429, 15462, 141959,
    49961, 63806, 21695, 3300, 71572, 91659, 135247, 70835, 78946, 79307, 40493, 54725, 32750,
    134359, 54738, 79261, 131358, 98033, 30173, 124962, 119771, 139359, 59767, 141983, 70975,
    141988, 140779, 95728, 61912, 112225, 135726, 77368, 110825, 20760, 68943, 140102, 20326,
    73729, 142014, 68969, 35482, 51766, 135732, 30229, 122970, 2110, 69254, 131502, 51827, 142028,
    131563, 69033, 142046, 52873, 98495, 53056, 20450, 136205, 105796, 136577, 91514, 41035,
    111795, 8404, 129819, 77083, 119849, 121343, 36010, 131427, 131727, 2735, 119947, 69232,
    26827, 131794, 41344, 80831, 109121, 96913, 15476, 68172, 87852, 142054, 142075, 60916,
    142081, 42315, 87883, 142105, 50013, 142125, 66633, 132002, 142128, 142152, 135389, 137754,
    142174, 142183, 96487, 137782, 137794, 57683, 120183, 142205, 82882, 9907, 142209, 142236,
    9963, 32999, 42622, 135618, 142250, 132213, 142270, 120233, 142282, 93337, 3641, 142297,
    142306, 142328, 69993, 142351, 134910, 94996, 106559, 122396, 10377, 142355, 54300, 110949,
    142379, 127112, 83136, 21188, 116579, 55231, 114968, 138224, 91905, 142392, 142412, 106761,
    142431, 142436, 142453, 142479, 142494, 142511, 43605, 142513, 142541, 132636, 127348, 86648,
    136677, 134934, 138377, 116755, 142559, 142572, 132676, 142581, 135453, 142606, 43666, 74241,
    116848, 33077, 142612, 135471, 142628, 132772, 132844, 142652, 142657, 142681, 142702, 142711,
    142721, 130055, 4676, 44092, 86090, 130374, 74728, 133044, 142751, 142761, 88997, 37155,
    37211, 142778, 21271, 37263, 115115, 142799, 142801, 121904, 142821, 142834, 21308, 142860,
    142870, 142887, 21332, 142900, 115395, 120415, 86943, 142922, 83843, 142932, 11811, 142954,
    142967, 133174, 44605, 142980, 142995, 143017, 143034, 75307, 143043, 143064, 143087, 143103,
    143117, 135506, 24889]
private theorem eq43c0 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [18476, 143134, 143150, 91152, 143155, 133632, 143181, 109991, 143187, 140918, 104382, 136379,
    143213, 100745, 143218, 133666, 5443, 143237, 84331, 75912, 111044, 12515, 76012, 138945,
    140004, 143255, 122526, 143267, 143280, 135553, 143308, 23305, 143314, 129314, 143333, 84539,
    143347, 143375, 84562, 84579, 143391, 141091, 143403, 143408, 143434, 143454, 143462, 143475,
    76089, 141044, 143493, 143515, 139824, 133928, 139071, 12971, 79896, 143526, 133981, 143544,
    16889, 29489, 13076, 143560, 143579, 129507, 81468, 50270, 104532, 84930, 104611, 29651,
    143584, 143604]
private theorem eq43c450 : m43c0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [18705, 17115, 46021, 49190, 25137, 17159, 18795, 76460, 76421, 136487, 30735, 23726, 29716,
    54200, 52485, 21917, 17965, 152, 97332, 136421, 50843, 50892, 17713, 90776, 46094, 134997,
    13678, 228, 71949, 31560, 80206, 134223, 14056, 33906, 33263, 130768, 134249, 33943, 111240,
    31732, 19564, 33785, 108962, 19548, 5905, 130820, 130136, 110307, 39309, 51165, 80704, 6006,
    72506, 6093, 21996, 39770, 72048, 118976, 55930, 130908, 39630, 90561, 120854, 92195, 748,
    1593, 136447, 136080, 760, 131017, 143624, 34423, 31074, 54035, 34589, 5943, 110295, 53128,
    22174, 31805, 1046, 35027, 39189, 131033, 67443, 7080, 1247, 34411, 68696, 5870, 135106,
    49547, 143644, 32858, 143650, 124209, 103962, 134754, 85025, 29984, 40318, 69182, 53515,
    102274, 136505, 18332, 3288, 46277, 97687, 6743, 130810, 14957, 76750, 60682, 130917, 119046,
    105401, 18079, 54828, 52598, 135220, 143671, 71713, 56361, 131170, 143685, 126921, 111740,
    34815, 87348, 85884, 102078, 143708, 135792, 131370, 136022, 18914, 24401, 32887, 56484,
    79349, 135296, 121845, 98156, 115746, 92718, 131681, 68020, 97015, 143720, 113912, 35467,
    81548, 98718, 63955, 131744, 54264, 135173, 136187, 140830, 125042, 131782, 24773, 90612,
    35660, 34702, 130933, 38938, 130712, 68791, 19993, 59729, 67827, 1724, 72516, 135275, 131325,
    131332, 56459, 1514, 56640, 72789, 63197, 30957, 122866, 69109, 62708, 135150, 143743, 36387,
    125996, 114850, 111985, 56788, 27388, 143744, 2577, 143764, 143786, 27155, 119870, 66377,
    114002, 63970, 115808, 30974, 131271, 99131, 47927, 143793, 119185, 14819, 136099, 9420,
    14914, 143809, 130297, 82527, 135363, 143828, 9893, 132114, 135981, 143852, 143857, 132203,
    136245, 123275, 143879, 135416, 135438, 143890, 4196, 136462, 132692, 143919, 136479, 96661,
    132759, 143930, 143942, 117136, 95057, 100200, 122419, 143956, 11704, 133129, 44449, 48716,
    143973, 143992, 144005, 31407, 11960, 122506, 136326, 133299, 95204, 37971, 144025, 144037,
    81092, 144055, 76035, 21478, 133882, 144078, 38600, 68487]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [45998, 26, 33659, 60, 21551, 130720, 46076, 134769, 134144, 131056, 22454, 55889, 134257,
    76530, 54068, 39562, 134313, 14131, 86511, 135258, 121875, 144085, 101533, 51016, 1005, 38898,
    61212, 70816, 94667, 101699, 30128, 63141, 21717, 15051, 92378, 46833, 144106, 24399, 49577,
    67263, 69195, 1928, 114194, 22339, 20019, 1953, 41578, 42050, 33314, 134620, 16457, 11446,
    133151, 86685, 104398, 78066]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [144121, 46037, 292, 134228, 369, 33952, 60992, 13625, 135017, 110169, 23531, 33862, 144132,
    81671, 39148, 144145, 97529, 17357, 76508, 50312, 46354, 14036, 78106, 144162, 885, 6909,
    144176, 34192, 33409, 62817, 54619, 144197, 80175, 39809, 31957, 19706, 108858, 140051, 79217,
    144106, 40193, 92323, 63090, 66086, 62386, 92465, 49517, 135258, 7556, 35166, 92408, 77269,
    46969, 22949, 15276, 121356, 52679, 31118, 41906, 81525, 103889, 144212, 82362, 137772,
    128526, 136520, 144229, 144249, 136297, 144265, 144282, 144289, 105032, 16526, 144313, 29390,
    129426]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [45998, 33659, 144121, 292, 369, 21551, 60992, 13625, 110169, 130720, 23531, 134144, 144132,
    97529, 103669, 72082, 22454, 46354, 39148, 6909, 19800, 49665, 885, 54068, 54619, 86511,
    19706, 79217, 144106, 49577, 134769, 144085, 50312, 101533, 81187, 63090, 14131, 13981, 61212,
    66086, 80175, 31957, 108858, 46798, 92465, 49517, 7556, 102029, 32869, 35807, 92408, 66346,
    1928, 114194, 103889, 33314, 11446, 144324, 133151, 144338, 78066, 144354]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26, 60, 130720, 33827, 38707, 134228, 110169, 13625, 21551, 134144, 369, 33862, 135017, 13819,
    54068, 17334, 17357, 76530, 127933, 39562, 55485, 46354, 134257, 50312, 81186, 51016, 885,
    62817, 80175, 67410, 94667, 39648, 79217, 24399, 69195, 101533, 80674, 62634, 38898, 50941,
    31957, 108858, 94839, 101699, 30128, 135258, 102029, 15059, 54860, 42096, 49577, 144369,
    131254, 67263, 60033, 114194, 119912, 121346, 3145, 131761, 41252, 136038, 131485, 3175,
    69268, 134527, 33314, 87501, 109469, 88177, 144397, 136297, 129902, 11446, 133151, 78066]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [24159, 13561, 60, 50297, 25137, 17092, 136487, 33700, 134769, 25190, 114677, 78908, 97332,
    31465, 17226, 33887, 18756, 97349, 17449, 50312, 55690, 134223, 23531, 369, 17357, 134997,
    17713, 33923, 33739, 110169, 33906, 13644, 76508, 54200, 13733, 13625, 130864, 885, 130961,
    72077, 55930, 135017, 19548, 76774, 292, 46277, 414, 33992, 56119, 144413, 33409, 34470,
    80503, 130712, 118984, 39809, 31288, 53363, 144420, 49322, 66086, 6120, 39189, 96050, 140691,
    748, 31957, 60568, 34421, 62634, 130958, 72048, 25271, 85041, 34509, 137010, 19706, 137079,
    140076, 72829, 57384, 13939, 31074, 80175, 144433, 1726, 96626, 144104, 32889, 103962, 98156,
    144463, 29914, 66384, 114012, 63955, 140808, 126071, 40904, 81525, 91713, 137232, 39050,
    34335, 76839, 92352, 140051, 135760, 86620, 26154, 105606, 137257, 103935, 2408, 35129, 97726,
    20170, 120047, 24462, 137198, 7123, 144476, 144493, 63393, 36372, 90158, 120049, 72906, 78218,
    111808, 3051, 97015, 9176, 119870, 67096, 47470, 36507, 85146, 121356, 52679, 77422, 27482,
    26811, 51424, 51778, 35534, 63613, 35551, 80321, 144499, 3175, 71017, 105929, 15346, 144522,
    66578, 103889, 18334, 110524, 35656, 27517, 62452, 32986, 135416, 43350, 144543, 144548,
    127164, 139490, 144229, 116810, 28361, 144563, 139533, 144581, 130483, 144596, 138441, 144622,
    58323, 58346, 89081, 122419, 107390, 144624, 50720, 44451, 89144, 141120, 100263, 16526,
    95204, 138880, 85457, 140977, 144653, 144665, 144676, 144689, 59214, 45323, 144713, 139019,
    16824, 139851, 70492, 49114, 120804, 140311]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [17159, 49190, 49227, 29716, 50338, 33952, 33943, 23726, 78106, 71949, 52485, 33263, 33785,
    60992, 13819, 72237, 144733, 103364, 96836, 38938, 131017, 102078, 80630, 90776, 136421,
    81187, 97540, 77178, 54035, 65932, 101502, 56265, 134754, 85025, 144740, 73380, 136951, 97664,
    6006, 1046, 66043, 143685, 33442, 72516, 135275, 131332, 30151, 1495, 27021, 20183, 67443,
    15777, 139332, 143764, 77392, 119185, 87487, 55059, 82527, 3288, 88447, 112563, 144761,
    144780, 80896, 143973, 28798, 113309, 144791]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [14, 25165, 49190, 13542, 33758, 103364, 60992, 140042, 71949, 13819, 65902, 134249, 144733,
    90776, 38829, 33798, 17403, 96836, 19726, 6006, 14342, 102078, 97540, 77178, 70768, 59647,
    140261, 61420, 33442, 103830, 72516, 30151, 1495, 125067, 131829, 60721, 41124, 137482, 66346,
    67271, 144803, 144740, 36208, 51463, 137403, 139963, 140676, 85954, 138475, 4585, 89056,
    138605, 58550, 125158, 140937, 140974, 144826, 133687]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [14, 25165, 49227, 78106, 103364, 121757, 60992, 38829, 71949, 31732, 134249, 33943, 144162,
    96836, 91212, 90776, 136421, 17403, 102078, 50892, 97540, 105201, 97664, 6006, 144843, 140261,
    61420, 33442, 103830, 72516, 30151, 1495, 35890, 144856, 143764, 66346, 67271, 144803, 77392,
    144740, 85165, 36208, 139963, 55059, 82527, 36638, 112563, 144761, 80896, 138605, 144875,
    113035, 144894, 144903]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [13542, 17159, 49190, 29716, 33758, 29702, 71949, 33263, 52485, 33798, 126886, 38829, 65902,
    33893, 96836, 135042, 102078, 36208, 13819, 77178, 59647, 14342, 85884, 56265, 60721, 136951,
    31805, 140261, 61420, 135275, 131332, 27021, 66052, 139316, 137482, 143764, 135173, 42166,
    105718, 77507, 3288, 138450, 138475, 89056, 138605, 58550, 28798, 28863, 86989, 23261, 113309,
    140974, 144826, 111162, 139077]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [45998, 144121, 46037, 25137, 23531, 54200, 17955, 50864, 60992, 369, 50892, 50338, 49227,
    29716, 33943, 31465, 114677, 23726, 17226, 50312, 136487, 14056, 292, 78106, 17357, 13645,
    110169, 71949, 18795, 13678, 111240, 31732, 13625, 103364, 97332, 134249, 136421, 76508,
    134223, 17713, 90776, 144132, 55690, 144162, 130864, 80630, 33906, 144921, 76774, 144145,
    39770, 91212, 97529, 134769, 6909, 118984, 55930, 39809, 31288, 144932, 53128, 31627, 152,
    33785, 130768, 81187, 63090, 414, 33992, 121757, 5905, 54619, 62386, 31957, 143624, 33933,
    144949, 72048, 67410, 108858, 97540, 31074, 6093, 39189, 33409, 144856, 92323, 66068, 54035,
    38938, 97664, 137010, 6006, 96050, 19706, 119046, 135678, 97708, 79217, 102078, 124209,
    144106, 103962, 121845, 67443, 134754, 85025, 7080, 24462, 81974, 144463, 135150, 144964,
    72906, 69182, 97015, 143786, 143720, 27155, 114012, 77392, 82527, 34702, 909, 13939, 34335,
    130810, 49665, 5870, 885, 31805, 34470, 49322, 66086, 23571, 5943, 35027, 39148, 92465, 54116,
    49517, 144979, 40377, 94831, 135220, 143671, 71713, 63156, 145004, 7556, 81484, 144433,
    143685, 33442, 72516, 2408, 87348, 145008, 92408, 46969, 72789, 30957, 29984, 25323, 81278,
    98156, 40274, 109079, 63393, 20283, 82164, 8362, 24592, 111808, 139328, 60015, 91747, 69158,
    145038, 56788, 57085, 143744, 145048, 143764, 9176, 47470, 1984, 95342, 144499, 104821, 73023,
    51241, 145058, 136099, 103889, 145074, 139963, 143809, 87487, 90612, 35660, 55059, 8931,
    78489, 9648, 135363, 145089, 131923, 145116, 93249, 82745, 57538, 145133, 145151, 145159,
    145178, 145198, 27641, 145213, 57925, 88447, 43350, 144608, 145220, 80896, 145232, 145261,
    104903, 74462, 144265, 129755, 100200, 91174, 144282, 122419, 11704, 44451, 48716, 143973,
    144001, 89144, 4949, 144894, 28798, 141120, 95204, 144354, 144665, 144676, 145274, 129426,
    49114]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [46021, 17115, 59585, 19521, 76460, 38829, 76643, 21917, 39309, 31645, 511, 31560, 34669, 34589,
    61212, 76610, 92195, 17511, 19564, 39630, 110307, 108962, 760, 46094, 144085, 72506, 131017,
    49577, 3288, 103669, 97687, 1247, 34411, 34535, 76750, 49368, 1593, 748, 104663, 145283,
    87306, 47249, 47272, 20119, 145300, 40139, 135275, 125946, 18914, 40605, 20575, 135296, 69109,
    143743, 36387, 114854, 131681, 111985, 68020, 66346, 67271, 1928, 127949, 47927, 24773,
    135416, 144324, 145325]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [24159, 14, 50297, 17092, 18756, 19548, 34421, 144420, 92195, 38829, 33798, 46277, 77877, 748,
    76839, 17403, 96836, 34509, 145333, 130820, 80503, 6120, 135760, 137257, 103830, 32858,
    125946, 135788, 40605, 120047, 27021, 35890, 51748, 67271, 105929, 97243, 27517, 112563,
    89081, 107390, 145357, 144903]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [17115, 17092, 19521, 76460, 38829, 19564, 18756, 21917, 511, 31560, 34421, 34669, 96535, 39630,
    108962, 17511, 81174, 92195, 72506, 68020, 46094, 76839, 17403, 96836, 76750, 20069, 748,
    145283, 87306, 124729, 47272, 145300, 137257, 34815, 40139, 125946, 92153, 20150, 40605,
    125067, 20183, 134379, 20575, 135296, 35888, 47397, 143743, 36387, 128134, 111985, 135697,
    51748, 67271, 105929, 97243, 42041, 130299, 18334, 145367, 137772, 135416, 93822, 145391,
    145325, 144903, 70492]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [50297, 17115, 17092, 49190, 31560, 19564, 19548, 18756, 114807, 34421, 134997, 108962, 92195,
    21917, 46094, 17511, 76750, 72506, 77877, 130820, 80175, 130712, 92718, 68020, 3288, 46277,
    1593, 748, 135106, 47249, 135760, 137257, 40139, 135275, 135788, 18914, 40605, 125067, 120047,
    27021, 20183, 36387, 111985, 51748, 41906, 105929, 119185, 42041, 130299, 18334, 144212,
    57591, 137772, 143879, 135416, 107390, 144903, 37971, 59073, 70492]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [13571, 17092, 49190, 60, 17159, 18795, 97332, 33887, 30735, 228, 76421, 52485, 13819, 17357,
    13625, 38811, 33862, 13733, 29716, 136951, 50843, 13678, 46277, 33906, 19548, 33263, 134997,
    135017, 114807, 130960, 144145, 34012, 72077, 72237, 130864, 55930, 55951, 34423, 54619, 6226,
    6463, 760, 46354, 31652, 131033, 31805, 62817, 55485, 130958, 130712, 62386, 56079, 49430,
    6662, 6356, 748, 131017, 62634, 885, 49322, 20069, 95648, 692, 31957, 108858, 34182, 65984,
    80175, 65932, 136447, 19706, 60568, 92615, 51016, 34589, 130820, 66043, 135678, 40677, 136566,
    67410, 135106, 49547, 7220, 135788, 131254, 53515, 26811, 120965, 119185, 77507, 3288, 137232,
    35027, 68791, 71713, 56361, 135258, 128333, 47249, 21739, 96306, 143685, 135760, 111740,
    125485, 27021, 15227, 111985, 15777, 139332, 145399, 66377, 135173, 131271, 41889, 3175, 8116,
    106017, 40904, 9625, 18334, 137581, 35656, 27517, 82527, 32986, 87501, 66074, 130917, 47202,
    115541, 135201, 135220, 63156, 131170, 109180, 67827, 131142, 78286, 39987, 125935, 135275,
    131332, 20139, 135792, 35129, 145423, 103780, 124611, 35166, 40193, 119663, 121801, 135296,
    77269, 30957, 24462, 145428, 137591, 40705, 63393, 120049, 22949, 137482, 145450, 143764,
    2598, 105901, 20019, 8514, 131775, 30250, 129964, 8688, 17897, 73486, 9420, 14914, 130297,
    145465, 135363, 57471, 106094, 145477, 131979, 145489, 137772, 109469, 88177, 145514, 121289,
    57916, 145520, 138212, 145543, 135416, 135438, 145557, 144543, 143890, 139490, 144780, 4256,
    96661, 144596, 129900, 123442, 58344, 89021, 133129, 122457, 139613, 48716, 58550, 83903,
    133156, 107524, 28798, 92035, 135495, 133330, 37971, 100691, 113309, 140977, 144313, 38238,
    135551, 139775, 59164, 66844, 139013, 29411, 111162, 139101, 129442, 129457, 38600, 118020]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [26, 17115, 18705, 25137, 31250, 33842, 134144, 21917, 33943, 80206, 90776, 17334, 46094, 21551,
    31560, 19564, 50312, 120919, 130720, 19871, 90561, 31732, 130768, 81186, 31074, 39648, 85762,
    126886, 104627, 77933, 17717, 54035, 135074, 130908, 135959, 22174, 134247, 5905, 5967, 1593,
    118976, 1247, 130810, 5870, 6006, 72506, 1046, 60682, 67230, 87196, 119046, 18079, 103933,
    32858, 67443, 40304, 23009, 27155, 41252, 131485, 54971, 130933, 1186, 14957, 62918, 38938,
    54068, 94839, 143671, 63284, 1724, 46833, 85884, 102078, 1514, 1520, 134368, 85025, 7080,
    56788, 115780, 61943, 121346, 3145, 54264, 131782, 35610, 99131, 135089, 69268, 2885, 131633,
    95860, 145576, 109562, 18451, 145588, 4273, 135989, 136462, 132825, 54340, 11446, 33118,
    31407, 133242, 11960, 145613, 95204, 144826, 133882, 76411]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [24159, 13561, 25137, 50297, 136487, 17449, 50363, 18756, 25190, 292, 55690, 80206, 33700,
    50312, 33758, 134223, 31465, 85762, 29702, 97349, 76510, 56119, 53363, 87196, 126886, 25271,
    54200, 85095, 135042, 33739, 78910, 17717, 19787, 38831, 33923, 144197, 6120, 39189, 14342,
    118976, 98156, 57384, 39050, 1186, 137010, 137079, 1726, 103935, 144104, 134368, 77849, 60721,
    80321, 81525, 77178, 92352, 31921, 66086, 61927, 140076, 98580, 130421, 92387, 126960, 135810,
    96626, 56265, 131382, 103962, 120047, 20183, 139316, 145619, 144476, 97015, 129857, 119870,
    121356, 64046, 140808, 51424, 145634, 144499, 15346, 66578, 98509, 110526, 104043, 137445,
    138450, 11446, 58323, 28863, 16526, 95204, 138860, 86989, 144826, 75879, 59231, 139851,
    139077]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13561, 50297, 25137, 49284, 54200, 21917, 136487, 114677, 23531, 50338, 90776, 292, 55690,
    80206, 110169, 17226, 31560, 152, 46094, 50312, 33943, 49302, 31465, 14056, 50892, 76508,
    134223, 6006, 101260, 33785, 85762, 34192, 17713, 144197, 72048, 108962, 23726, 71949, 130768,
    31074, 54035, 104627, 369, 1247, 72506, 32858, 98156, 81525, 33923, 77178, 92352, 38938,
    97664, 1046, 14072, 39189, 118976, 101502, 137079, 143671, 1724, 85884, 7080, 69182, 97015,
    27155, 73380, 131485, 99131, 130933, 39050, 130810, 34509, 14957, 5870, 137010, 25727, 6120,
    39809, 95447, 96767, 137032, 119046, 33409, 72516, 102078, 144104, 32889, 56484, 145656,
    103962, 120047, 40627, 20183, 67443, 85025, 72789, 25323, 145619, 131681, 111808, 56788,
    119870, 63955, 121356, 52679, 54264, 144499, 15346, 143809, 55059, 131922, 145672, 116060,
    57619, 143879, 43350, 23185, 107444, 44451, 145686, 143973, 138654, 133242, 16526, 95204,
    144025, 75879, 94583, 133882]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [18705, 13561, 50297, 49284, 21917, 33842, 31250, 136487, 33718, 50363, 46249, 49302, 13840,
    31560, 31465, 46094, 135029, 34662, 33758, 29702, 17334, 110307, 5967, 19901, 13897, 38831,
    77933, 130768, 81186, 126886, 33739, 80206, 17717, 77178, 67781, 14957, 85095, 135042, 87196,
    1186, 6120, 119500, 31975, 110790, 1179, 62918, 54068, 72506, 1046, 19915, 18079, 19069,
    103933, 130421, 77039, 129857, 51424, 131485, 63674, 36272, 134247, 130933, 92352, 34509,
    67230, 95447, 137032, 137079, 7168, 39917, 96886, 94839, 52598, 61783, 26152, 135810, 96626,
    56265, 131382, 134368, 85025, 30940, 35004, 122866, 41695, 131681, 61943, 121356, 93072,
    71852, 54264, 24030, 99131, 47947, 66486, 15346, 115317, 91713, 98509, 137445, 145700, 57619,
    109562, 145714, 36695, 132640, 138393, 4273, 135989, 4740, 11446, 138654, 33118, 28863, 94583,
    133746, 45264, 133882, 108826]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [134817, 25164, 13571, 55679, 19530, 22299, 60441, 54247, 76421, 114676, 5649, 33842, 50852,
    50814, 38811, 33758, 135029, 141674, 79089, 77933, 130752, 61065, 25558, 33959, 31260, 33862,
    134247, 145742, 135009, 33263, 38831, 17504, 33818, 38864, 55784, 81637, 34421, 46461, 22437,
    66074, 76750, 24516, 5967, 136574, 136006, 14503, 31652, 131056, 126886, 110473, 79153, 87196,
    141506, 130878, 130933, 34141, 6443, 136918, 135042, 145745, 101388, 47680, 145764, 61175,
    131092, 6954, 131125, 31778, 34589, 67438, 139916, 31975, 92328, 34335, 1179, 95478, 139263,
    103295, 137010, 22628, 94667, 91574, 130917, 110341, 6062, 67781, 103722, 130791, 81186,
    68696, 101440, 31804, 145786, 33310, 135670, 26109, 61783, 128333, 51268, 18985, 72761, 20610,
    113879, 70793, 99017, 59769, 92465, 111637, 96886, 1661, 135106, 145792, 1367, 14605, 92815,
    131170, 54725, 96344, 76929, 136017, 145821, 40193, 145825, 63197, 53342, 41744, 9161, 135696,
    139397, 61943, 126027, 30306, 63674, 86236, 15397, 60087, 73560, 114271, 50952, 70857, 114026,
    111618, 92615, 145853, 137156, 40058, 145864, 81484, 79311, 95506, 78286, 98563, 108922,
    130421, 51308, 102088, 125485, 135283, 40588, 97758, 135839, 35772, 125503, 1849, 78962,
    145885, 114822, 30940, 52669, 145897, 137469, 20639, 22938, 35928, 51667, 36388, 87444,
    131711, 71599, 94850, 139332, 47444, 35957, 119849, 109273, 32116, 135686, 32132, 95787,
    140404, 145908, 63950, 145924, 24682, 121346, 71852, 36120, 64029, 131761, 119947, 32163,
    27202, 36197, 73411, 71418, 87123, 47516, 41889, 145951, 145963, 135184, 95705, 141200, 24704,
    31147, 137357, 96089, 47998, 41476, 102465, 139434, 60886, 135201, 47249, 40064, 145974,
    35087, 145984, 143657, 92445, 20000, 40537, 131382, 50583, 56640, 86165, 134368, 119798, 2492,
    72837, 51355, 20250, 137587, 66201, 15754, 73220, 70971, 87638, 82394, 105864, 15777, 41124,
    146006, 110829, 24649, 81548, 9588, 20856, 63538, 17884, 131778, 15305, 77101, 2114, 3161,
    17905, 135089, 66486, 15346, 41952, 26910, 137377, 146030, 146044, 40867, 63738, 136577,
    90137, 91514, 35289, 35888, 141854, 61480, 146061, 8404, 111985, 121343, 146068, 146082,
    98713, 131744, 41252, 105714, 125043, 63709, 32188, 137338, 90195, 105787, 9637, 146103,
    146118, 135363, 137649, 142124, 96451, 60197, 146137, 131977, 64445, 137708, 64452, 146156,
    71442, 146172, 146189, 146202, 27606, 146220, 146227, 135397, 146251, 120182, 64599, 127336,
    146267, 132155, 146274, 146298, 146318, 146329, 146344, 134892, 3542, 146363, 3581, 136233,
    146368, 102647, 93400, 146393, 30492, 138043, 135641, 146410, 120317, 42974, 146423, 123207,
    146432, 146463, 146465, 146484, 132351, 64884, 27950, 57786, 138107, 146498, 146513, 146541,
    146559, 10497, 138253, 146561, 55276, 132609, 146579, 114419, 78525, 61676, 146601, 127133,
    146620, 146628, 146653, 146668, 83286, 146679, 146700, 61696, 146718, 4030, 112657, 146733,
    107039, 127523, 146737, 74312, 146763, 146777, 93844, 4541, 146794, 28504, 146810, 146830,
    43920, 146843, 146852, 146876, 146892, 112754, 132951, 83530, 103589, 146897, 79684, 107135,
    16393, 146917, 136761, 146939, 91408, 146948, 114735, 80622, 123545, 146975, 44438, 37527,
    146990, 146996, 147016, 147024, 147042, 58611, 33118, 75294, 5011, 147058, 147084, 147093,
    129098, 147107, 96215, 147121, 94427, 135939, 134989, 136338, 96234, 138759, 18488, 33140,
    147143, 133411, 135526, 147161, 147182]
private theorem eq64c0 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [33162, 136939, 147195, 147210, 147216, 147242, 133514, 33169, 147254, 147269, 147293, 147306,
    147316, 147334, 147351, 133555, 147374, 147389, 141410, 147396, 147410, 135551, 12544, 147428,
    147440, 147457, 75998, 147474, 147488, 70256, 147511, 147533, 147542, 45293, 24998, 138982,
    25047, 117676, 147552, 124929, 138993, 135660, 147574, 147585, 108323, 29315, 147606, 70374,
    147622, 143493, 147639, 129396, 141581, 147652, 147673, 147693, 147708, 141466, 147721, 45589,
    76222, 139861, 89896, 143579, 84742, 105111, 13181, 124652, 49046, 147736, 100978, 147745,
    139161, 147766]
private theorem eq64c450 : m64c0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [38707, 17113, 21959, 17092, 17139, 60, 25417, 17262, 46231, 13561, 21917, 33718, 130720, 23530,
    13819, 30735, 59567, 49642, 29702, 25547, 19548, 19499, 29738, 25535, 46249, 33906, 13897,
    17334, 90063, 29747, 46277, 13789, 134997, 303, 25517, 29854, 5765, 124665, 17366, 46102,
    29790, 17947, 39580, 50843, 147779, 72305, 72134, 19901, 25647, 91202, 101247, 1117, 67000,
    134947, 127230, 13988, 80178, 81650, 130712, 46594, 147801, 85095, 72321, 34616, 799, 49694,
    24225, 122210, 49430, 18043, 39498, 34380, 39062, 70768, 62929, 147820, 136901, 119082, 97468,
    34545, 14166, 18008, 46423, 131042, 31857, 98122, 47165, 30105, 50924, 30810, 63253, 30128,
    147827, 113864, 114094, 7396, 119760, 18997, 101779, 7794, 15701, 147840, 131516, 47545,
    119227, 137536, 87731, 80206, 14224, 31340, 1005, 34662, 34732, 49368, 68686, 147860, 110638,
    39917, 94839, 52598, 1381, 122850, 71713, 135258, 21717, 15051, 131297, 56596, 147872, 98579,
    1724, 26999, 86570, 20139, 147895, 119742, 90507, 98055, 147916, 35166, 54865, 114126, 102143,
    47022, 53468, 144856, 147923, 147948, 147967, 147968, 22860, 20017, 2108, 26828, 24696,
    131794, 124634, 3175, 141289, 9337, 109120, 69037, 79518, 18307, 136594, 14940, 871, 134792,
    55930, 63234, 115541, 101699, 68737, 144432, 32750, 147997, 32887, 119663, 57046, 121801,
    131402, 105359, 77039, 148002, 40677, 148022, 148046, 114151, 41693, 137305, 112208, 53382,
    63896, 72881, 122699, 148055, 41733, 119677, 121318, 131427, 141873, 50606, 52560, 53353,
    3145, 63588, 126070, 63603, 8688, 8706, 148073, 2885, 8781, 15383, 14876, 101919, 131813,
    30372, 135389, 64554, 128535, 69899, 3589, 136063, 148087, 42819, 42857, 134576, 132574,
    16237, 128706, 148110, 148115, 148142, 148150, 112689, 148170, 132829, 132913, 85322, 136724,
    148189, 141647, 148205, 148213, 102894, 148230, 148252, 37536, 83903, 81404, 134659, 136853,
    110250, 148257, 118546, 81076, 75497, 78669, 29000, 107799, 148275, 148298, 59117, 111125,
    45364, 23364, 148316, 136806, 148325]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [33660, 13528, 45993, 17159, 46177, 23726, 121234, 5674, 19518, 22142, 148340, 140095, 113795,
    55737, 62918, 62804, 91598, 14129, 53364, 135220, 118161, 60999, 130847, 62634, 130810, 46487,
    134297, 80542, 94677, 49547, 148363, 143671, 59729, 14657, 19069, 7307, 135792, 124611,
    148372, 15257, 7965, 73672, 131681, 41114, 9049, 47043, 134481, 85244, 101641, 134599, 132548,
    148394, 148412, 90720, 148427, 29092]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [17195, 13607, 14063, 31526, 141523, 134834, 144082, 29799, 17246, 22567, 17700, 54201, 56058,
    5781, 148434, 6879, 97490, 33887, 84974, 90630, 101264, 39354, 25441, 71993, 1186, 148451,
    148478, 87243, 122627, 118099, 6101, 25883, 25949, 55871, 140331, 49448, 60568, 140077, 14657,
    54399, 121779, 67905, 1161, 22644, 24240, 26243, 61407, 135220, 85884, 78351, 148486, 135314,
    81954, 8514, 72933, 148508, 95342, 80039, 127413, 90219, 30090, 19034, 98420, 145116, 116066,
    88202, 148520, 148531, 148559, 10985, 148571, 12087, 5243, 136791, 103035, 148588, 148601]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [13528, 17159, 23726, 59585, 18705, 31526, 22567, 29799, 46177, 19518, 141523, 17700, 17246,
    52485, 62918, 33887, 228, 55737, 483, 62804, 25871, 101264, 113795, 90630, 24336, 62634, 1186,
    118099, 25949, 119500, 94677, 130862, 19069, 121779, 9049, 130847, 39088, 51016, 134297,
    18029, 140331, 49448, 49547, 135220, 56361, 59729, 131214, 22507, 7307, 118858, 131167, 1809,
    23661, 140275, 15257, 7965, 2714, 135173, 136038, 80037, 47898, 99131, 69268, 73460, 80831,
    25348, 101641, 26950, 10015, 132186, 132548, 90720, 148611, 136791, 134917, 29092]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [33660, 45993, 17195, 14063, 141523, 46177, 144082, 29797, 22567, 23726, 54201, 19518, 56058,
    97490, 103303, 70912, 148340, 101264, 148434, 148451, 66035, 1186, 62918, 62691, 6101, 53364,
    60568, 14657, 7307, 121779, 5674, 60999, 90630, 130847, 24337, 1161, 14129, 46487, 34598,
    22644, 25949, 140331, 49448, 40348, 26243, 61407, 8247, 98013, 78351, 148486, 131167, 15257,
    109032, 41114, 30090, 101641, 132548, 148633, 123382, 90720, 29092, 148640]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [24157, 136487, 17159, 50299, 17139, 49190, 13561, 25190, 5674, 33700, 111227, 97355, 29702,
    50363, 22552, 17357, 76438, 78910, 68523, 90630, 52497, 13789, 54201, 141523, 33887, 33906,
    29738, 46257, 13840, 22567, 134997, 126898, 84972, 23530, 136951, 29797, 34167, 1186, 130959,
    130712, 55951, 50843, 17246, 81901, 14063, 80206, 458, 101404, 14399, 24185, 122627, 47709,
    81909, 81658, 55930, 127894, 55871, 72246, 86500, 22644, 22033, 87264, 17578, 46423, 39805,
    85095, 140331, 19706, 34370, 51016, 80178, 130960, 80224, 7478, 831, 56181, 60568, 140050,
    65984, 137151, 69290, 32801, 70768, 25949, 51200, 14671, 1726, 113864, 56458, 32889, 47022,
    148660, 103981, 112222, 140338, 24696, 143792, 30367, 26502, 90219, 120138, 55038, 134280,
    989, 17531, 34437, 140077, 96306, 97932, 26152, 56408, 81207, 135810, 56267, 20168, 148685,
    55560, 1866, 24460, 77849, 115650, 105496, 49593, 53468, 137305, 140394, 128121, 148691,
    109263, 137480, 148717, 24495, 105891, 60060, 56855, 141261, 140355, 51409, 30229, 135173,
    148722, 148747, 148765, 80039, 9265, 127413, 17897, 23093, 101604, 47947, 140421, 8732, 26852,
    119185, 137209, 140444, 30090, 137536, 101920, 57203, 103347, 15437, 136598, 141630, 16237,
    148774, 111342, 148795, 112689, 112725, 148812, 145232, 10985, 141647, 123515, 43987, 102915,
    83903, 37597, 148817, 138658, 120476, 148834, 148861, 102985, 107693, 107698, 139687, 12087,
    24920, 148866, 138792, 148883, 140472, 138829, 148906, 140597, 65075, 141424, 148915, 126716,
    103122, 139077, 148935, 139135, 13061, 45668, 141494, 140485]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [60, 17092, 53193, 33718, 17264, 134834, 124665, 130720, 25441, 90063, 13819, 25517, 17947,
    144082, 52485, 72278, 17770, 110154, 950, 134792, 18043, 147916, 13681, 25535, 25547, 24337,
    5823, 31921, 62929, 148946, 148972, 137259, 18997, 101779, 92726, 148986, 13733, 1117, 34545,
    148994, 19792, 56197, 61420, 125935, 127749, 119742, 149008, 119663, 57046, 121801, 31857,
    53382, 9058, 20326, 69215, 63603, 87809, 30372, 87731, 131588, 140457, 148110, 19263, 149025,
    44477, 149047, 149067, 149074, 149093]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [12, 23507, 17092, 140029, 62540, 110154, 144082, 90063, 25576, 52485, 46201, 5771, 17770,
    25535, 19583, 21940, 948, 31680, 19945, 1117, 122788, 147916, 5823, 31921, 31074, 70724,
    56197, 61420, 149104, 140370, 1495, 149008, 145656, 57046, 141983, 63393, 109032, 141605,
    67457, 40750, 140115, 120901, 92726, 97026, 73813, 14880, 138269, 149128, 138311, 43535,
    141356, 107144, 132981, 48546, 30979, 75337, 89241, 149147]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [140029, 60, 17092, 33718, 62540, 97332, 90063, 25517, 13819, 21940, 80513, 19583, 46201, 46398,
    948, 31845, 147916, 97026, 52485, 31921, 70724, 122788, 137259, 35166, 140115, 13733, 14166,
    125935, 140370, 1495, 119663, 121801, 7498, 141546, 63393, 53382, 3175, 8116, 41348, 87731,
    98456, 138269, 140457, 138311, 43535, 139544, 74534, 50122, 19263, 141356, 107144, 138681,
    89241, 133901, 139019]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [12, 23507, 53193, 25441, 110154, 50831, 144082, 19583, 46102, 90063, 5771, 124665, 71993, 950,
    80718, 25535, 25547, 31680, 147916, 19499, 5823, 938, 1117, 148994, 149161, 56197, 61420,
    140370, 1495, 149008, 145656, 57046, 53382, 109032, 141605, 67457, 9058, 129813, 68022, 92726,
    40762, 97026, 14880, 30372, 131588, 95013, 43535, 127145, 149177, 99884, 95125, 44477, 149047,
    149065]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [5569, 49190, 17092, 17159, 60, 25417, 29702, 17357, 21917, 17334, 46231, 52485, 13819, 33887,
    29799, 55705, 17700, 136951, 33718, 13733, 19548, 13897, 80206, 134997, 50843, 25517, 33906,
    17246, 20069, 130958, 6879, 39278, 55951, 72278, 34167, 130712, 72077, 34380, 6101, 95648,
    137057, 49430, 118970, 101264, 131042, 14166, 118099, 25871, 130960, 55930, 24240, 70765,
    85095, 18043, 760, 90036, 130991, 51016, 1186, 22033, 114807, 6226, 70742, 140331, 49448,
    137079, 39672, 25949, 148946, 24225, 19706, 60568, 95488, 62634, 39062, 72305, 19792, 7193,
    122866, 5976, 119500, 63253, 30128, 82134, 20590, 23661, 63603, 131516, 137209, 41410, 87731,
    55038, 98456, 18008, 115541, 94839, 52598, 135220, 54707, 96793, 70835, 125935, 35129, 135810,
    119742, 98055, 137270, 122699, 35417, 131427, 20326, 69215, 36076, 102243, 135173, 42168,
    78451, 3175, 2885, 26502, 109143, 137536, 57203, 30372, 15437, 92995, 136598, 26950, 5848,
    68686, 68791, 7168, 1381, 135247, 135258, 2398, 68737, 63156, 131142, 96306, 14632, 15051,
    39987, 54399, 135269, 46833, 85884, 131332, 20139, 96812, 103780, 119663, 27021, 121801,
    135296, 135314, 77039, 24460, 68863, 63393, 78401, 53382, 120049, 22949, 131681, 77316,
    112229, 95750, 137482, 105891, 8514, 36507, 63970, 129964, 73460, 86824, 73486, 15383, 14876,
    131815, 57471, 116074, 57591, 145489, 135389, 3408, 96485, 122059, 10015, 132186, 127496,
    149198, 99586, 99614, 70067, 132574, 128706, 138269, 135416, 135890, 139443, 132582, 140457,
    139471, 107064, 135477, 11136, 148205, 118401, 19263, 148571, 102925, 4892, 37536, 83903,
    149211, 148817, 135920, 81404, 102985, 149074, 79746, 118550, 148883, 134917, 138819, 129215,
    38238, 60347, 59164, 135553, 139805, 133901, 139027, 149225, 12922, 139077, 149245, 136806,
    149263]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [13528, 17113, 38707, 17139, 71888, 49248, 19518, 30735, 124665, 46277, 25535, 228, 46249,
    46177, 29747, 29790, 90630, 34041, 23726, 149268, 799, 46102, 29854, 24336, 70768, 149285,
    80513, 130862, 111492, 59610, 29742, 62929, 30816, 46594, 97468, 97621, 5765, 46317, 147779,
    49694, 81650, 47165, 1005, 50924, 1117, 67000, 34545, 49368, 6620, 14414, 147860, 39917,
    55558, 7396, 31857, 15703, 68883, 72881, 2714, 79440, 80831, 871, 34662, 134792, 885, 62918,
    54068, 56361, 21717, 22063, 114078, 134359, 147997, 124611, 147916, 35166, 32887, 101779,
    98122, 148022, 109206, 135344, 3145, 122970, 136038, 131271, 80037, 124634, 99131, 51885,
    69037, 64191, 73571, 149302, 132385, 132813, 132829, 132844, 85322, 149318, 141647, 107144,
    31403, 133400, 149338, 136853, 133446, 85726, 149347, 29092, 23364, 149369]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [24157, 136487, 17139, 50299, 13561, 68523, 31465, 76438, 33700, 14063, 52497, 46277, 25190,
    90630, 62540, 13789, 50363, 149285, 97332, 78910, 84972, 24185, 86500, 14414, 80513, 80224,
    23530, 748, 31845, 13840, 97349, 29742, 139269, 19581, 46257, 25883, 17578, 46423, 122788,
    81650, 47022, 69290, 134280, 885, 56181, 65984, 14671, 134359, 32889, 55560, 137198, 140115,
    140355, 90219, 17531, 77178, 31921, 22644, 24361, 140050, 135760, 51200, 40493, 137259, 56408,
    113864, 127749, 56495, 135854, 34907, 7437, 32936, 7498, 115650, 53468, 137305, 66294, 94864,
    51409, 30229, 80039, 47947, 95356, 30367, 140444, 118787, 101920, 48043, 97824, 139544, 10985,
    141647, 138519, 74534, 107144, 149376, 138681, 140472, 29092, 149400, 139019, 13061]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [38707, 136487, 50299, 49286, 30735, 49248, 71888, 13561, 29716, 31465, 46094, 13656, 33739,
    29747, 50363, 46249, 71975, 14957, 62540, 97332, 228, 19901, 46317, 110307, 13678, 19581,
    59610, 29854, 24336, 80513, 13840, 46277, 29742, 31921, 1255, 34662, 748, 31845, 14414, 885,
    17578, 67410, 85004, 57192, 39756, 67000, 62918, 34545, 54068, 101321, 39917, 24399, 55560,
    135854, 30957, 66294, 2714, 53528, 47947, 56907, 5765, 871, 17531, 831, 31948, 6620, 14266,
    65984, 47202, 104561, 18079, 135744, 71713, 56361, 135760, 51200, 40493, 137259, 134359,
    20170, 101779, 7467, 7118, 40677, 135344, 2577, 20019, 3145, 135732, 30229, 51424, 80037,
    81703, 135598, 124634, 85180, 79531, 120138, 118787, 48043, 145700, 57619, 132385, 70080,
    109568, 132844, 139544, 58245, 48745, 133374, 138782, 133446, 85726, 133574, 29092, 133746,
    45264, 23364, 149416]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [136487, 50299, 17139, 49286, 23530, 30735, 13561, 111227, 54201, 17264, 25535, 14063, 52497,
    46277, 22567, 22552, 49642, 29747, 46249, 90630, 124665, 13656, 50363, 303, 19499, 84972,
    13789, 1117, 149438, 17947, 149285, 87243, 29738, 80178, 25883, 39580, 130720, 90063, 29854,
    70768, 62929, 111492, 141523, 47165, 67000, 7396, 47022, 90219, 46257, 17531, 31921, 134792,
    34545, 148994, 115514, 46423, 81650, 148972, 65984, 21717, 35166, 32889, 98122, 147840, 53468,
    72881, 2714, 3145, 148986, 871, 134280, 1005, 831, 50924, 34662, 56181, 92317, 17578, 55871,
    31816, 31948, 14266, 147860, 122627, 14671, 98579, 1726, 103830, 56408, 113864, 59905, 127749,
    147916, 57046, 31857, 101779, 148002, 81273, 32936, 148022, 137305, 20019, 56855, 51409,
    30229, 80039, 127413, 24696, 124634, 101919, 131588, 145700, 3429, 149455, 69719, 149466,
    16237, 149480, 109568, 148110, 132813, 10985, 141647, 148215, 149376, 58245, 148252, 37597,
    149503, 23364]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [33660, 17195, 13607, 17139, 54201, 23530, 59553, 71874, 144082, 141523, 19499, 17264, 53193,
    33718, 124665, 50363, 111227, 130720, 22552, 90630, 13561, 14063, 303, 25441, 33887, 126899,
    22567, 90063, 25417, 13897, 17366, 46102, 29797, 110154, 29702, 5771, 25547, 84972, 13789,
    29738, 25535, 56058, 52497, 71993, 34167, 13681, 134997, 130555, 81901, 6879, 13988, 97490,
    80718, 5674, 148451, 81658, 130712, 127894, 55871, 119082, 128358, 76565, 49642, 17947, 29854,
    24337, 1161, 458, 101404, 50831, 147779, 6101, 24240, 140331, 39498, 46271, 80178, 50395,
    119500, 49448, 5823, 70768, 134947, 46423, 122627, 68022, 67905, 134792, 5848, 1117, 62929,
    148994, 56181, 87264, 147860, 60568, 7193, 126942, 147827, 14657, 113864, 147895, 121779,
    147916, 18997, 31857, 101779, 98122, 24460, 63204, 148660, 147840, 53468, 112208, 63896,
    147967, 72881, 9058, 41733, 148717, 27462, 30372, 14940, 59855, 32801, 989, 1005, 1186, 50924,
    47709, 62691, 34337, 22644, 147820, 14166, 22033, 18008, 148434, 50452, 149519, 26243, 61407,
    40030, 149524, 52598, 135258, 21717, 131142, 7262, 129579, 78351, 90494, 56458, 148486,
    119742, 149008, 57046, 1866, 102143, 81954, 77039, 7794, 148002, 25324, 81273, 87504, 47022,
    54893, 77308, 85912, 148022, 47418, 114151, 115859, 128121, 53382, 148691, 63458, 79360,
    137480, 20736, 41142, 149544, 149565, 69211, 56855, 149570, 15276, 51409, 41227, 53421, 73527,
    8781, 149596, 30090, 102373, 14880, 101919, 87809, 18307, 136594, 131588, 149613, 32555,
    149617, 9673, 110876, 149635, 149659, 149664, 149693, 149702, 27563, 135389, 94918, 3428,
    128526, 95911, 149727, 16237, 128706, 95013, 140457, 148110, 148774, 149739, 148138, 111342,
    149748, 148520, 112689, 148170, 141647, 149771, 149025, 37597, 120476, 149791, 149067, 122735,
    100263, 149797, 149813, 103035, 12249, 148298, 148906, 148640, 126716, 149828, 148588, 45668]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [21959, 17113, 33827, 92211, 17262, 19583, 86113, 30735, 105235, 25647, 6429, 29747, 39062,
    46487, 14954, 149852, 34616, 139285, 29776, 147801, 49430, 19901, 39580, 46249, 60999, 67000,
    18043, 7307, 87731, 103303, 14224, 47165, 30105, 34732, 1024, 60682, 49694, 85095, 20081,
    56544, 115288, 70835, 128442, 147872, 149862, 149880, 20139, 7680, 1798, 72405, 121801,
    149896, 144856, 109032, 141605, 41114, 148055, 119677, 131427, 141873, 52564, 20017, 41859,
    53353, 79518, 123382, 28230, 83903]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [24157, 12, 50299, 49190, 76438, 50843, 34370, 72246, 34616, 19583, 21940, 80206, 30891, 85095,
    950, 34437, 31680, 831, 14247, 72307, 81909, 17578, 149862, 56408, 125935, 135810, 56267,
    145656, 7396, 149896, 20590, 91670, 141605, 129813, 149916, 148722, 57203, 148795, 112725,
    88863, 99884, 44477]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [50299, 17113, 17092, 49190, 29747, 29790, 50843, 76438, 20069, 34370, 33906, 34616, 39580,
    30735, 46249, 139285, 34732, 67000, 72305, 30891, 25949, 55930, 144856, 22860, 87731, 80206,
    49694, 85095, 63253, 70835, 147872, 149862, 56408, 125935, 149104, 127749, 135810, 56267,
    72405, 121801, 20590, 91670, 131427, 141873, 148508, 148722, 63603, 114231, 137536, 131813,
    19034, 145465, 116074, 112725, 148205, 99884, 148252, 83903, 149935, 103122]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [17113, 49190, 92211, 17262, 19583, 29776, 76438, 30735, 6429, 29747, 34370, 14954, 149945,
    147801, 39580, 139285, 31592, 34616, 67000, 144858, 46249, 950, 34437, 31680, 34732, 114807,
    85095, 20081, 115288, 149966, 128442, 40465, 149862, 149104, 134352, 149880, 127749, 20139,
    1798, 56267, 54865, 72405, 149896, 149979, 63882, 91670, 141605, 129813, 78439, 119677, 8500,
    131427, 141873, 149916, 148722, 114231, 137536, 131813, 116066, 9840, 28230, 99884, 83903,
    5005, 149996, 103122]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (0, 4, 4) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (0,4,4) (2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (0,4,4) (2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (0,4,4) (2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (0,4,4) (8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (0,4,4) (4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (0,4,4) (2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo1.R01.PosX
