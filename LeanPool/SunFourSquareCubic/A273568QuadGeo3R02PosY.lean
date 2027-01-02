/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R02Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R02.PosY
/-- Packed bitset 0 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask0 : Nat := sunMask% [
  "66e66f66efff66e66f76f66f76e66f66e66fefeeff67e6ef76e76ff7f6ff66e66fffffff6ef67f66e66f7f",
  "f77f77f7ffffffff66ef6f62237f209f7fffffff15d1df44025f08005fcf005f3151ff11155g13/889fdf0",
  "8ff5f22405fffffff11d15f19f15f062fdfc464eff4cf6f4f665f44fc4f44544f44644f6f677f64c64f544",
  "44f6666fff4664f54cf4fffffff445c6f4c446f55d55f7f777fc64fefcffdcfafefff9fabdf8f99cfffa9f",
  "f8fafcfcf89dfffebef8f8dcfaf89ff8f8bcf8fcfcf8ff9dfafc9cfcfcdff9fd9dfff99df8f8fcf51f15f3",
  "7bfff15b35f5fd55f55915f1191dfff955f31d15f11957f1391ff119f5f1f9fdf19f35f1fd95f19957ffff",
  "fff3bb37f37bf7f62227f028f7f402a5ff0905f71115f00005fff00ff2f405f888cdf0800ff001f5f108f5",
  "f6ef67f8fc9df0c147f11d1df19115f020f5f45f2ff0fff7f51f35f20f2cf40f24ff0f24f4ff25f20f2ff4",
  "4ff4f00f2fff1f35fafffcf0af27f88fbcf8affef31f35f19f35ff2ff5fffffff91ff7ffff35f9df9dfd1f",
  "f5f91f35ffff37fb1f15fb7ff7f91f1ff91f35fffffff99f15fb1f15fd9f57fb3f3ff99ffffd3ffdfccefc",
  "f408f6f00326f00904fffffff00004fcf005fa8c9cf11f55f8888ff0032cf888f4fffffff0040ff0824ff1",
  "1d15f5d555f030f4fffffff2f8f6f2f2fcf2f9f4fffffff6f4f4f6f225fff644f2f05ff2f0fff2f024f2f8",
  "f5f2ff25fafc9cf2f85ff3fd55f3f115fafafeffff8dff2ff6ff8ff4ff0ff4ff0ff4ff0f04ffff05ff5f44",
  "ffff44ff0f0fff0fafff0fffff8f05ff4f04ff8f46ff9f9dff9f15ff2ff4f6222ff22afff322fef22f2ef6",
  "a22efeaaaef6f22ff2262ef6e66ef2226ffffffffe6efef6affff3272ef2a27ef33f3ff3b33fff22feffff",
  "fff028fff0ff24f02d04f42024ff3515f4f10ff22c14f02344f8fcaff82024f139f5fffffff13515f0a44f",
  "f13f15f1b11df020fcf40204f408f6fd4324f40905ff0004f400f4fff00fff04a4f48144f4080ff40024f4",
  "08f4f59f17f40404f6804ff55d15ff9115f623f6f51f1ff018fff2222ff0090ff4001fff111ff4f01ff205",
  "0ff000fff2222ff030aff00afff0df0ff3159ff8804ff33d3fff911ff820fff40244f428f6ff0274ffffff",
  "fc8accf22266f4f04ff20444f00044f8004fff0064f808f4f1af4ff8ceccf2c257f11dd5f7d555f135f5f6",
  "2326f22ef6fffffff37b3ffffffff2a22efefbaff33f37f33377f2233ff22226fffbfffffffff22626f2a2",
  "66f3ff3fffbbbff222f6f446c4fc88fff20264f72b66f40044fffffff4ff45ff044ff00046f1115ff000f4",
  "f808f4f48f45ff8cccf0804ff91d55ff9555g13/00ff6f0af24g10/15ff0f04f5ff15f20f04f00f4ff00f8",
  "ff00f24f88ffcfcef8df00f44faaf66f5df55f7ff55fffffff44644f888fff00224f22b26f40005f888fcf",
  "4f005f31515fffffff2222ff11135f00cfffffffff00404f0805ff11f17f9999df020f4g110/5f55ff4ff6",
  "f4ff64f44f44f55f5dfccfecf4ff45f66f66fccfccf55f5fff4f74f44ff4f4cfc5f44f44f6fff6f55f55f5",
  "df55fceffff5320ff02ff6f02a24f02b04f46444ffa88cfdf98dfafc8cf1f155f0a0fffffffff028f4f4ef",
  "45f0a404f1b157f13d15ffb555f060f4f4060ff33bfff1133ff1090ff4042ff0080ff4ff0ff2040ff0004f",
  "f1111ff0f22fff48ffff8f2ff9850ff0ff5ff33f3ff1911ff020ffff1317f61cf6f68324f6292ff71115ff",
  "fffff6f00fff0604f60ff4f6222ff60224f648f4f68f0dfe4404f68046f71df5f7d115ff26f6f44f0ff00f",
  "fff32f2ff00f0ff40fffff6f0ff4ff0ff28f0ff00f4ff10f0ff88faff10ffff0af0ff0ff1ffffffff11f7f",
  "f3df1ff2affff40344f44dfff1836ff80944f50144f0014cf4f545f28544f5f144f0014ff00164f009f4f0",
  "8f5dfffffff0814ff55d55f19155f0a5f4feaaaef22ff7f32226fffffff733b7faf2a6f6f22ff226aef222",
  "e6f2232ffffffff7fbf7faefbff2f62ff2af66f37f37f3f777f2a2f6fff776f4fdfffffffff5fd55f4f544",
  "fcfcccf5f445f6f444f6f667f7f55ff4f464f4fff4f5ff55f4f4f6f4f4f6fffd55f5f555fffffff4c244f1",
  "5bf7f262f6f0f904f44444f26227f4f045ffc4f4f0f464f0400fff40f4f049f4f4cf0fffffffffc8fef15d",
  "95f1f595f060f4f"]

/-- Packed bitset 1 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask1 : Nat := sunMask% [
  "66e66f66efff66e66f66f66f66e66f66e66fefeeff66e66f66e76ff6f6ff66e66fffffff6ef67f66e66f7f",
  "f77f77f7ffffffff66ef6f62227f008f7fffffff11915f40005f00005f4f005f3151ff11155g13/888fdf0",
  "8ff5f00405fffffff11d15f19f15f020f5f44644ff4cf6f4f665f44d44f44444f44444f6f667f64444f444",
  "44f6666fff4464f44cf4fffffff44444f4c446f55d55f7f777f464f4fcfedcfafafff8fabdf8f99cfff89f",
  "f8f8fcfcf89dfffebef8f8dcf8f89ff8f8bcf8f8fcf8ff9df8fc9cfcfcdff9fd9dfff99df8f8fcf51b15f3",
  "3bf7f11b35f5fd55f51915f11915fff915f31d15f11955f1191ff119f5f1f9f5f19f15f1fd15f19957ffff",
  "fff3bb37f33bf7f62227f008f7f00225ff0905f51115f00005fff00ff2f405f888cdf0000ff000f5f008f5",
  "f6ef67f8fc9df08047f11d15f19115f020f5f40f2ff0fff7f11f35f00f24f40f24ff0f24f4ff25f20f2ff4",
  "4ff4f00f2fff1f35f8fffcf08f25f88fbcf88ffef11f35f19f35ff2ff5fffffff91ff7ffff35f99f9dfd1f",
  "f5f91f15ffff37fb1f15fb3f77f91f1ff91f35fffffff99f15f91f15f99f57fb3f3ff99ffff93ff5fccefc",
  "f008f6f00224f00904fffffff00004f4f005fa8c9cf11f55f8888ff00024f008f4fffffff0040ff0804ff1",
  "1d15f5d555f020f4fffffff2f8f6f2f2f4f2f9f4fffffff6f4f4f6f005fff444f2f05ff2f0fff2f024f2f8",
  "f5f2ff05fafc9cf2f05ff3fd15f3f115faf8fcffff8dff2ff6ff0ff4ff0ff4ff0ff4ff0f04ffff05ff4f44",
  "ffff44ff0f0fff0f2fff0fffff8f05ff0f04ff8f46ff9f9dff9f15ff2ff4f6222ff22afff222fef22b2ef6",
  "222efaaaaef6f22ff2262ef6666ef2222ffffffff66efef2affff2262ef2a27ef33f3ff3b33fff22feffff",
  "fff028fff0ff24f02904f42004ff3115f4f00ff22414f02044f8f88ff02024f139f5fffffff13515f0a04f",
  "f13f15f1b115f020f4f40204f408f6f40224f40905ff0004f400f4fff00fff0404f40044f4000ff40024f4",
  "08f4f59f15f40404f4804ff51d15ff9115f622f6f51f1ff008fff0022ff0090ff4000fff111ff4f00ff204",
  "0ff000fff2222ff0002ff008fff08f0ff1151ff0804ff11d1fff911ff020fff40244f008f6ff0264ffffff",
  "fc88ccf22266f4f04ff20444f00044f0004fff0064f008f4f08f4ff88cccf08057f11d55f5d555f131f5f6",
  "2226f22af6fffffff33b37fffffff22226fefaaff33f37f33377f2223ff22226fffbfffffffff22626f2a2",
  "66f3ff37ffbbbff222f6f44644f888fff00264f22b66f40044fffffff4ff45ff044ff00044f1115ff000f4",
  "f008f4f08f45ff8cccf0804ff11d55ff9155g13/00ff6f00f24g10/15ff0f04f5ff15f20f04f00f4ff00f0",
  "ff00f24f88ffcf88f8df00f04f2af66f55f55f5ff55fffffff44644f888fff00224f22b26f40005f888fcf",
  "4f005f31515fffffff2222ff11135f008fffffffff00404f0805ff11d15f9999df020f4g110/5f55ff4ff6",
  "f4ff64f44f44f55f55fccfccf4ff45f66f66fccfccf55f5fff4f74f44ff4f4cf45f44f44f6eff6f55f55f5",
  "df55fceffff4220ff02ff6f02224f02904f46444ffa88cfcf88dfafc8cf1f155f020fffffffff028f4f4ef",
  "45f02404f1b157f13d15ffb115f020f4f4020ff33bfff1133ff0090ff4000ff0000ff4ff0ff2040ff0004f",
  "f1111ff0f02fff08ffff8f0ff0040ff0ff5ff33f3ff1911ff020ffff1315f608f6f60224f6090ff71115ff",
  "fffff6f00fff0404f60ff4f6222ff60024f608f4f68f05f60404f68046f71df5f79115ff22f6f40f0ff00f",
  "fff22f2ff00f0ff40fffff0f0ff4ff0ff20f0ff00f4ff00f0ff88faff00ffff08f0ff0ff1ffffffff11f1f",
  "f19f1ff02ffff40344f44dfff0036ff00944f40144f00144f4f145f20544f0f144f0014ff00164f009f4f0",
  "8f55fffffff0814ff55d55f19155f021f4feaaaef22ff7f22226fffffff73337f2f226f6f22ff22626f222",
  "66f2222ffffffff3fbf7faafbff2f62ff2af66f33f37f3f337f222f6fff666f4fcfffffffff5fd55f4f444",
  "fcfcccf4f445f6f444f6f667f5f55ff4f464f4fff4f5ff55f4f4f4f4f4f6fffd55f5f555fffffff44204f1",
  "59f7f262f6f0f904f44004f26227f4f005ff44f4f0f044f0400fff40f4f048f4f0cf0fffffffffc8fef15d",
  "15f1d115f060f4f"]

/-- Packed bitset 2 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask2 : Nat := sunMask% [
  "g110/bg18/ddfffffdfffbfffffffdg27/bfffffffdfffffdg23/dg123/bfffffbfffffbfffffbffffffbf",
  "ffffbffffbffffffbfffffbg29/bg10/bffffff9dg16/ddg28/dg29/ddg27/bbg10/bfffffbbffffbbffff",
  "bg12/bffffbfffffbbffffbfffffbg35/bg19/dffffbdg17/dffffbffffffdg10/bdg17/dg10/bg12/dg23",
  "3/dg22/bfffffddffffdg11/bdg17/dg10/dg257/bdg10/9g10/bddg28/ddg16/ddfffbg17/bg11/bbffff",
  "bffffffbfffffbdfffbfdfffffffffbbdg17/dg17/dg27/bfffffbfffffbg17/bg11/bfffffbg35/bg114/",
  "bg46/bffffffbffffbbg29/bg17/ddfffffffffbg11/bg12/ddg27/bfffffffdg22/ddg23/dg59/dffffdg",
  "17/ddg10/dg78/dg16/ddg118/ddg11/dfffffdffffddg10/dg12/dg23/dffffddg244/9g35/bfffff9dg1",
  "0/bg18/dg34/9g29/dg29/bg17/dg17/dg119/bg35/bg17/bg35/bg35/ddffffdg11/ddg16/dffffffdg11",
  "/dg16/dfffffddg115/"]

/-- Packed bitset 3 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask3 : Nat := sunMask% [
  "g136/dfffbfffffffdg35/dg153/bg17/bffffffbfffffbffffbffffffbfffffbg48/dg117/bg12/bffffb",
  "g12/bg10/bbffffbfffffbg35/bg19/dffffbg18/dg22/bg18/dg23/dg256/bg11/dg11/bg287/bdg21/bd",
  "g29/ddg16/ddfffbg17/bg12/bffffbffffffbfffffbffffbg11/bbg94/bg11/bfffffbg197/bg11/bbg47",
  "/ddfffffffffbg24/ddg58/dg84/dffffdg17/ddg10/dg95/ddg118/ddg22/ddg10/dg36/dffffddg286/9",
  "g30/dg34/dg77/dg17/dg155/bg284/"]

/-- Packed bitset 4 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask4 : Nat := sunMask% [
  "g110/bg25/dfffbg35/bfffffffdfffffdg147/bfffffbg11/bffffffbfffffbffffbffffffbfffffbg40/",
  "bffffffbdg77/dg27/bbg10/bfffffbffffffbffffbg23/bbg10/bg35/bg43/dg22/bdg17/dg23/dg256/b",
  "g11/dg11/bg287/bdg10/9g10/bdg29/ddg16/ddfffbg30/bg11/bfffffbg94/bg17/bg11/bfffffbg150/",
  "bg46/bg12/bg47/ddfffffffffbg24/ddg27/bg30/ddg83/dffffdg17/ddg10/dg95/ddg118/ddg22/ddg1",
  "0/dg41/ddg244/dg41/9g30/dg64/dg185/bg35/bg17/bg90/dg23/dg11/dg23/dg115/"]

/-- Packed bitset 5 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask5 : Nat := sunMask% [
  "g129/ddfffffdfffbg35/bfffffffdfffffdg23/dg123/bfffffbg29/bg12/bg40/bfffffffdg17/dg99/b",
  "g12/bffffbg23/bbg10/bg35/bg372/dfffffdg11/bg287/bdg21/bdg29/ddg16/ddfffbg17/bg12/bffff",
  "bg17/bg11/bbg64/bg29/bg11/bfffffbg35/bg161/bg60/ddg94/dg24/dg59/dffffdg17/ddg10/dg78/d",
  "g16/ddg118/ddg22/ddg47/dg250/dg42/dg10/bg18/dg94/bg35/dg173/bg71/dfffffdg71/dg116/"]

/-- Packed bitset 6 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask6 : Nat := sunMask% [
  "g130/dfffffdg11/dg35/dg29/dg239/dg99/bg17/bg23/bfffffbfffffbg35/bg679/dg21/bg31/dg17/d",
  "fffbg17/bg17/bg17/bg11/bg95/bg11/bfffffbg35/bg161/bg61/dfffffffffbg169/dg23/dg107/dg11",
  "9/dg11/dg11/dg341/dg29/dg571/"]

/-- Packed bitset 7 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask7 : Nat := sunMask% [
  "g110/bf7g16/ddffffbdg10/b7ffff9g22/bfffffff5fffff5g17/dfffbfdg112/dg16/bdg17/bg10/bdff",
  "ffbfffffbg18/dfffffdg11/dffffbffffdf95g16/ddffdffdffff5ffffff7ff9f97ffdfdg12/5g16/d5ff",
  "ff57g10/77fffff7ffb3b7g14/db7dff9fbdffff7g15/9fffff9b3ffff7f5fffbg13/dffff77g10/7fffbb",
  "f7g17/7ffdffdff9fbdg20/dfffff9ffffffff5ffffffffbfffff9ffdg20/bff5g16/77ffffffffbg13/37",
  "g23/7g14/bf77ffff7g34/777ffff7g11/7fffffb7g14/bbbffffbg16/bf7fffff7g11/77ffbff7g40/b7f",
  "fffd7ffffdg24/7g22/dg27/bg19/3g15/bfbg23/7fffff7g11/7g132/5g11/dfffffffff7fffffffdfff3",
  "g13/7g17/5g17/dfffbffffff97g10/77ffff5fffff9dg10/7fffffb7g10/3ffffff5g11/7ffff55g17/5f",
  "fffffff9g12/7ffff9bffff9fffffdffffff7ffffbfffffb3ffffbbfffff3fffffbffffdfffff9g23/bbg1",
  "13/3b7g16/7g27/b3ffffbffffff7g24/7g16/bf7ffffddg51/bfffffbfffffbffffffddg10/dg11/ddg23",
  "/5g16/7fffff37ffffb7ffdfdfffdffffffff5g10/ddffdf55ffff77g10/55ffffffffdfddg20/dfdfffdg",
  "11/dfddg32/dffdg16/ddg140/dfddffdfffffff7g15/df7ffffff7g10/dfffdf55fffff7g10/55fffffff",
  "ff7dg11/7fffff5g11/dg11/dffff7g36/7g11/5g118/7d7fffffffff775ffff7fffffddfffffffff73fff",
  "ff9dffffffffbf3g15/bf7dg10/57g17/7ffdg23/dfffffffdfffffffff9f9g27/bg29/bg19/7fffffffff",
  "bg14/7ffbff7g10/7ffffff7g22/7g12/7g21/77fffffffffbfbg11/3g15/bb3g23/7g17/7fffbg26/dg21",
  "/7f5fff7g13/5g11/5fffff7fffff7g11/dg11/5g17/dg17/7fffff5g17/5g35/7fffffff"]

/-- Packed bitset 8 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask8 : Nat := sunMask% [
  "g110/bg18/ddfffffdg39/bfffffffdg159/bg18/bg10/bfffffbg47/bffffffbdg17/dg105/bfdffffbdg",
  "27/bbg10/bg35/bg25/dg41/dg41/dg256/bfffffdfffffdg113/bg186/dg75/bg30/bg17/bg18/dg93/bf",
  "ffffbfffffbfffffbg149/bbg46/bg125/bfffffffdg22/ddg83/dg22/ddg34/dg71/ddg142/ddg71/dg26",
  "8/dg11/bg323/bg72/dg41/dg11/dg23/dg11/dg17/dg41/dg43/"]

/-- Packed bitset 9 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask9 : Nat := sunMask% [
  "g135/bdg16/9g30/dg27/bfdg159/bdg10/bg41/bffffffbdg20/dfffffffdg11/9fffdfdg12/dg68/bffd",
  "g26/dg47/bg29/bg23/dfffffdg17/bg29/bg174/bg90/dfffffdg288/dg87/bg30/bg36/dg44/bg29/dg1",
  "7/bg169/bg45/bg133/ddg10/dg84/dg11/dg32/dffdg20/dfdg17/dg195/dfddffdg43/dg65/dg198/dg1",
  "0/ddg16/dg41/dg261/bg77/bg68/dg11/dg35/dg103/"]

/-- Packed bitset 10 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask10 : Nat := sunMask% [
  "g129/ddffffbdg16/dg30/dg27/bfdg129/bdg29/dg10/bg41/bfffffffdg16/ddfffffdg16/dfffffdg35",
  "/dg47/bdg75/bg372/dfffffdg288/dg87/bffffffbg23/9dg465/bg13/dg10/dg36/dg59/dg35/dg22/dg",
  "17/dg197/ddg340/dg30/dg10/dg263/bg156/dg35/dg17/dg85/"]

/-- Packed bitset 11 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask11 : Nat := sunMask% [
  "g110/bg18/ddfffffdg16/dg22/bfffffffdfffffdg23/dg112/dg16/bdg17/bg10/bdffffbg24/dg17/df",
  "fffbfffffffdg16/ddg28/dg29/ddg27/bbg23/bg28/bbg10/bg35/bg366/bfffffdfffffdg47/dg252/dg",
  "53/dg17/dfffbg30/bg29/bffffffdg17/dg17/dg27/bg29/bfffffbfffffbfffffbg35/bg113/bbg46/bg",
  "60/ddg63/bfffffffdg22/ddg23/dg59/dffffdg17/ddg10/dg23/dg17/ddg35/dg16/ddg142/ddg298/dg",
  "41/ddg10/bg18/dg286/bg16/bbg72/dg41/dg11/dg23/dg11/dg17/dg41/dg43/"]

/-- Packed bitset 12 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask12 : Nat := sunMask% [
  "ffffff7fffff7fff7f7g23/7fffff7fff7fffffff7fff7fffffff7fff7fffffff7fff7g23/7fffff7fffff",
  "ff1ff9dfdffbdfff3fffff3f7f7ffdff1f9d5g15/bfff1fff5fffdf5fffffffdffbdfffffffff7fdffdg12",
  "/7fdf5dfddfddfddffdffff7f7fff7dffdf5fdddg26/ddfffdf5dg14/df5ffffffdffbfffffdfffff9f99f",
  "ffff9g10/bfffffffffdffdffbf9fffbffbffbfffffbffbffffffffdfddff9fdfffff9dffdfdffffdff5f7",
  "fffff5dff5fdffddfddffdf7dffffffff7fffffff5bfd7fdbfbff5fff7g17/5f5bfd7fffffff7fff7f7fff",
  "7fffffff3bffff7f7g10/9fbg10/3fffffffff9bdfff99bbff1dfffffbg12/dfff5f5fff9ddbff5f5fffdf",
  "dffffdffffbfff7f7fff7ffdffffd9fffffdffff7fffff7dffff5fff7f9dfffffdffffbfffff1bfffff9g1",
  "0/bbg14/7g115/7fff7ffffffffbfb7fffffff7f7fffff3f7ffbffff3bff7fbbbfff3ffbffbbbg15/bb7g2",
  "7/7fff7f7f7fdf7fbf7fffffff7f5fffff3f7ffffd7f3f9dffbf9fff3ffb7fbfbfff7fff5fffdddf7fbdff",
  "ffdddfff1d5g229/1bffffdfff5fffffffdbffdfffffffffbfffffffff1bbf5f9fdfffdg19/df5f1b5fffd",
  "fffdf1f1fdfffdfdffffd7fffffffdf7fff5f99fffff9dfff9fffff3fffffff7f7fbf7fdf9bffdffb7fffb",
  "fff5fffffffdddfffffffdffddfff1ddf7f7f7ffdffff19ffffff7fff199fffd9fffffd9fffff3fff79fff",
  "f7bbfffbbbfff1fffffbbbfff1dfffff9ffff9b5fffbbdfffffffffdfdg115/7f3fff7fffffffbffbg26/3",
  "fbf7fbbffff7fff7fffbg21/bffbffffbfff7f7f7ffffddg43/9f9fff9fffff9fffffffbfffdfffdfffddd",
  "f9fddfffffddfffdddg13/3bffffdfffdg10/dffffffff7fff7f7bfd5f1bfdffbbffff1ffb7ffbffffdfff",
  "dffbff7ffbffffdfffff7ffd5ffffffffdfd5fddffff7f7f7f7fff7fddfddffddfff7f7f7f7dfd5g13/5df",
  "f7g14/ddf7fffffffdffdffdfdddg118/d5fffff7fffff7fdffdffdffddfffffff7fffff7fffffdffddfdf",
  "ffffffff7fffffff5fff5g17/dfffff5g13/5fffff5fff5f5fff7fdfffdfffdg15/5fdf5fdfdg15/5fff5f",
  "ffdf5f7f5f7fdfdfdfff5f5fdfdfdffffdff3fffff5fffff1fd9ffdffbff3fdfff7ffffffffdff1fddff9f",
  "dbff1ffbg11/bfffffdff9ffdffbffbff1fddff5ffffffdfd7f79ff7fffffff7fbg15/7f3ffff9fd5fffff",
  "ffffbg11/bfff79ffffffdd5ffb1d7ffddfff7f1d5fff7f7fffffffddg16/d9g19/dff9bfdfffbfbff9ffb",
  "ffbbffffbbfbg14/99fffffffdg14/7g15/7fffffff3f3fffffffff7fff7f7fbf7fbfbfffbfff7fbfffff3",
  "g11/3f3fffffffff3f3f7g13/3bff7f7f7f7ffffffffbfbffff3fff7f3ffffbg10/bbbbg14/bffbfffffff",
  "fbbffffbffbff7f7f7fff7fffffffff5g11/dfdddffffddfffdfffffffff7ffd5f7fff7fffdfff5fff7fff",
  "ffff7fff5fffdf7f5fff7ffffddfdfdddffffffffdff5f3dff7f7fff7f9fdfdffdffdf3f7fff7f7f7fffff",
  "ff1fdf5f9ddffffdff7fbfffff7g17/9ddfdf5f5f5fffff5f"]

/-- Packed bitset 13 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask13 : Nat := sunMask% [
  "g112/7fffff7g11/dfdfffdfff7fffff7f7g27/bfff3fff5fffff5g23/dg115/bg13/bg39/bfffffbg17/d",
  "g13/bfffdfffffffffdg17/dg61/dg83/9g35/dfffffdg17/7fff7fffffffdg11/7g29/bfffff3g149/7ff",
  "f7g19/7f7fffff7f7g19/bfffffffbg15/bg33/7g29/7fffff7g13/bfffffbfffffffff7g23/7g229/5fff",
  "ffdg15/dg19/7g33/5f5g11/9f3fdg19/df7fffffbfffffffdfffffffff7fffffff7fffbfffffffffdfff7",
  "fffffff7fffffffffdg15/7fdg13/1g13/bfffdg13/7fff7fffff7fbfffffffff1fffffbfbfff3g29/dg11",
  "7/7fbg41/7fbfffffffff7g41/7fffffffffdg55/bg53/3fffffdfffdg23/7f7fff5f7g27/dg23/5g13/df",
  "ffff7f7f7fffffffdg11/7fff7f7fff5g13/5g21/7g13/dfffdg131/7fffffffdfffdfffffff7fffff7g29",
  "/7fff5g37/5fffffffffdfffffffdfffdg19/7g49/7fdg13/7fffff5g11/dfffff7fffff7g11/7g11/5g23",
  "/dg11/dfffff5fffffffff7g41/5g41/7g17/7g25/dg35/9fffffbfffffbg65/7g11/7fff7g13/bfff7fbf",
  "ffffbg11/7g11/bfff7g13/7fff7g21/7fff7f7g33/bg11/bg13/7g57/7g11/5g23/5g11/dg15/5fffffff",
  "7fffffffffdfffffff7fffffffff7fffffff7g17/bfffff7g27/7fffffff"]

/-- Packed bitset 14 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask14 : Nat := sunMask% [
  "g129/ddfdffbdg16/dg26/bfffdfffffdg23/dg112/dg16/bdfffffdg20/dffdffffffffbg37/bdffdffff",
  "ffdff5g13/dffddfddffdf7g17/5ffdffffffff5g21/5f5ffdg12/7f7fff7g26/9fbg20/dbfffffdffff5d",
  "g22/5g11/df7fffdffffffdg10/7fff7ffdffffd9fffffdg10/7dffffdffffffdfffffdg10/3bg32/7g139",
  "/7g29/bg65/7g11/7g14/d7ffffdg20/7fff7g10/dg11/dg236/dfff5g31/5g33/5g13/df7fffffffdffff",
  "d7fffffffdg14/9dg17/7g25/7ffffffffddg26/dg16/9fffffdg18/bffff7bg10/5g11/3g29/dg117/7g1",
  "3/bg41/7g41/7fff7ffffdg72/dffffdfffffdg11/dg24/dg26/bfd5ffbfdg24/dfffff7g16/d7g241/dff",
  "fffdffddg13/7fffffdg23/7fff5g79/5g170/d7g38/bfd5g26/bg13/d7g17/7g139/7g11/7fff7f7g11/b",
  "g11/bg11/7g11/bfff7g21/7g10/bfbg44/bffbg22/7f7g34/dg17/d5g29/5fffff7fdfff7fffffffdffdg",
  "12/5fffffff7fff7f9fffdfffffdg19/5g23/7g27/7fffffff"]

/-- Packed bitset 15 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask15 : Nat := sunMask% [
  "ffffff7g35/7fffff7g11/7g11/7fff7fffffff7fff7g41/dg59/dg23/dffdg14/dffdffdg19/7dffff7g3",
  "7/dg33/dg71/dfdg11/9fffdfdffffdffdg17/dg26/bg10/dg23/dbg28/7fffffff7g10/bg23/bfffffdff",
  "ff5dg22/5f5fffffffff5f5fffdfdffffdffffffff7f7fff7ffdfffffbg16/7dg11/dfffffdg10/7g149/7",
  "g23/7g29/7g25/7g81/7g11/7g11/7g13/5g241/7g31/7fffffffdfffdg21/5f5f5fffffffff5f5fffffdf",
  "dg13/df7g31/7fffffffffdg15/5fffffffffdg15/5fdg227/7fffff7g87/bg69/dg11/dfffdfffffffdg1",
  "3/dfdg14/bffffdfffdg25/7bff5f7bg22/dfffdfffff7g13/7fff5g233/7g31/7g29/5fff5g23/5g13/7f",
  "ffffffff5g31/7g23/7fff7fffff7fffff7g11/5g13/7fffff5g17/7g17/7fffffffdfff5g35/5fffffdff",
  "ffffdff7ff9g35/9ff5g25/7fffffffff5fff1f7fffffffff1f5g121/7g35/7fff7g37/7g11/7fff7g13/7",
  "fff7f7f7f7ffffffffbg17/bg52/7f7f7g91/dg11/dfdg10/dff5ffdff7f7fff7fffffdg25/7ffffffdg16",
  "/7g23/5fff5fffffff"]

/-- Packed bitset 16 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask16 : Nat := sunMask% [
  "g130/dg49/dfffdfffffdg223/dg11/dffffffdg10/dfffdfffffdg31/dg65/7f7g10/bg24/dfffddffffd",
  "dg24/5fffdddfff5f7fffdfdg13/7f7fff7g31/7fff7fdg17/5g149/7fff7g19/7f7g15/7fff7g33/7g35/",
  "7g17/dg17/dg41/dfffff7g232/bffffdfffdffffffffbg22/7fffffdfdg25/5ffb5fffffffdf5f3fffffd",
  "fdg15/7g17/dg19/7fffdg25/dg11/dfff3fdfff7f7ffdffffddg24/dg10/dg16/dg18/dffffffdg15/dfd",
  "g115/7g99/7fffffffdg45/dg31/dfffdg27/7bffffffffdg25/7bff5f7g23/dfffdffbg10/dfffff7fff5",
  "g227/5g11/7g25/7fffffffffdg19/5fff5g17/dg19/5fffff5fff7g31/7fff5fdg17/7fff7fffff5fff7f",
  "7fdfffdfff7f5g13/7fffff5g17/7g17/7g11/dg35/5fffff5ffffffdff7ff9g35/9ff5g25/7dg14/7g169",
  "/7fff7fffff7fffbg29/7fffffffff7f3f7g121/dg53/dg35/dg15/5fffffff7fffffffffdfffffff7g17/",
  "7fff5fdg17/7g17/dfffdf5fff7fffffff"]

/-- Packed bitset 17 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask17 : Nat := sunMask% [
  "g109/76f7ff7ff7g11/dfd76f5fff7fffcfff5ff7ffffff7f7g13/efffffcfff5fe7ff5ffffffff7ff7fff",
  "ffffdf7fdg115/bfffffffffdfffffdfffffff9fffffdg11/9fffdfffffffdfffdfbfffff9fffdfffffdff",
  "fffff9fffdfffffdf9fffdg13/dfffdfffffdfffffdfdfffffffffdg13/dg18/bffffdg42/bbg10/bffff9",
  "fbg15/9fffff9fbfff9bbffffbbg17/bfffdfffffdfffff9bg10/dfff7fdfff7fffffeg25/dfff6f9fffff",
  "ffff7fbfffffbfffff9g11/bfff7g123/efdfdfff7f8b7ffffbbfdfffffff9f3fffcfff5ffbffdf9fff5f8",
  "fffff9bbfdffbafffffffff8bfffffbag27/bfffffbg23/eg11/ag11/efffffafffffbfffffag17/bfffff",
  "ag115/7fffbbbfffb33ffffbffeffbbfffffbfffffffffebffefef6fefafag15/ebffffb3ffffffafeff3f",
  "fffbf3ffff33fefffffffd3bfff8g11/cb2f4fffffffcfffffebffff8f3f4f8fffffcfefffb3bfffffffff",
  "93ff5ffbffff9bff5f9f3fdf873fcff77f7ffffffff73ffffbbfdff32fcfff3g10/3ffcfff3f4ffffffffb",
  "afcffbeg10/3ffdffbaffff7ff5fff3f5ff33f7ff7ffff93bfffafaffffbffffc3efffff7fffffffffe3ff",
  "ffcf2fffffffff93bffff3afff8fffffb3fffffbafffb3ffffff3fff8bbg112/7ffffbbg22/bf3fffeffff",
  "ffbffffbf3fffafbfffe7eg15/a3ff6fffaf6fbg11/bb3ffff76f4fffffffa33f5ffffffff32f4g11/7fff",
  "ffffbf3f7fffffffb3af4fa3fffffbff7fffffcffbeffff3g22/b3ff7fbbffdg23/5ff3ff4f9fffffbffff",
  "fbfffcfbfffffdfffdfb3fffffbffefdfff5fffff5ffffffff7ffffbbbfffb33f7ffbbffff3bf5fbfbffff",
  "fff7fffff5fffffffbfbg21/bbff7ffbffffb3ff7fbfbfdfbbbg112/7ff5ff7ffffffff5fffffdfdfffdfd",
  "fffffcfffffe7ff6fcfffcfdffffff7ffffefffffcfff5g11/efd7ff5g14/76fffd7ffffcfefffffffffcf",
  "efffffffffdg11/df7g15/efefffffffffdg11/dfffffff7fffc77fffff6fffbfbfff9g11/cf6fff9fbfff",
  "cg11/afafffffffff8fffffffafffffffff9g17/9fffff8ffffff7ff7ff3ff7g32/3ff4fffff6g35/6ff7g",
  "11/3ff6ffffffffbffffbbfffffbffffdbg17/bffffbg11/9bffffbbffffbbffffbg11/bbffffbfffffbbf",
  "ffff7ffcff7g17/3ffffbfffffefff7febff5fffff4fafffffa7ff4fabffffabg17/7ff5fbfff5fafff5ff",
  "fefffb3ff7g14/37f7fff3fffefffffe7ffefff2f7fffbg15/ag12/bffefbfffffff7fffab3fffff7fffdg",
  "19/7fffdfffffdg11/ef6fffffffffcfefffeg11/dg17/dg13/7f5ff7ffffb7ffffffffdff76fffbf7ffff",
  "fff5fffffff9f7f5f8fefffffffffa7ffffeg13/efff97ff5f9f7f7fc77f5f"]

/-- Packed bitset 18 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask18 : Nat := sunMask% [
  "g110/eg19/dfffffdfffffffefffdg35/dg169/dfffffdg11/dg11/dg41/dg17/dfffffffffdg17/dg37/d",
  "g43/bg15/bfbg15/9fffffbfbfffffbfffffbg27/dfffff9g11/dfffffdfffffffffeg25/dfffefbg23/9g",
  "257/bg23/eg11/ag53/ag227/dg29/efffffefffffcfbfcfafffffcfffffffbg27/9fbfdf8fbg17/bg17/b",
  "g29/afffffeg17/eg11/bfffffbfffffffffdfffffefefffffffffcg23/efefffffffffdg41/cg119/bg41",
  "/bfbfffffffffefeg49/dfffffffbfbg13/dg19/bfbfffffffffbg53/bfffffbg33/efffffffbfffffbg15",
  "/dfbfffffffffeg11/dg107/dg119/dg19/dfffdg19/dfffdg61/dfffffcg11/dg11/dg29/efefffffffff",
  "dg23/cg29/eg11/eg11/efeg17/eg33/eg51/cg41/eg17/eg13/bg11/dg23/bg11/9g17/bg17/bg47/efff",
  "ffefffffffffcfbfffffbfffdg31/bfffdfeg11/bg25/bfffefffffefffefffafffffbg31/eg13/afbg39/",
  "dg11/efefffffffffefefffeg11/dg17/dg119/"]

/-- Packed bitset 19 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask19 : Nat := sunMask% [
  "g130/dfdfffdg11/dg35/dg29/dg145/dg11/dg53/dg27/dg17/dg13/dg23/dg43/bg15/bfbg15/9fffff9",
  "fbfff9fffffffbg17/bfffffffffdfffff9g53/dfffff9g23/9g257/bg35/bg53/bg227/dg17/dfbfdffff",
  "fffdg11/9fbfdf9g23/9fffdg13/9fbfdf9fbg17/bg11/bfdfffbg13/dfffbg11/bg19/dg15/bfdfffbfff",
  "ffffff9fffffffbfffffffffdg25/bfffffffff9fbfffffbfffffffffbg19/bfff9fbg117/bg41/bfbg35/",
  "bg25/dg21/bg33/bg53/bfffffbfffdg23/dfffffdfdfffffbg21/dfbg21/dg107/dg119/dg19/dfffdfff",
  "ffffdg11/dfffdg23/dg37/dfffffdg11/dg11/dg11/dg29/dg23/dg17/dg11/dg11/dg23/dg17/dg17/df",
  "ffffdg51/dg73/bg11/dg23/bg11/9g35/bg65/bfffffbg35/bg43/bg23/bg45/bg41/dg23/dg17/dg17/d",
  "g119/"]

/-- Packed bitset 20 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask20 : Nat := sunMask% [
  "g360/dg53/dg11/dg17/dfffdg11/dg11/dg13/dg66/bbg10/bg28/dg31/bfffdfffffdfffffdg15/7ffff",
  "f7g35/7fdg39/7g127/dfffffdf7g21/dg17/dfffffdg377/dbg35/bffffff7fffdfffffdfffffffbg13/5",
  "ffbffffffff5fdf3fdfdfffdg15/3ffffbffdffbffdg14/bffdfff7f7fffffffffbg19/dffbffffffffdff",
  "f3f5fff7f7fffffffdg17/dg35/dg41/dg156/bffffff7g28/bg24/7fffffffdg20/bg36/bg10/bg11/bff",
  "fffbg23/bfffffbffdg23/5ffbffdg29/dffbfffffbffffdfff5fffff5g35/dg17/dg53/dg119/5g11/7ff",
  "fffdfdfffdfffffffdg15/dg23/dg13/dfff5g19/dfffffdg11/dg11/dg13/7g47/7g77/bg43/7ffbg35/b",
  "ff5fffff7g35/7g179/5g47/5g121/dg29/dg23/dg35/dg15/5g35/5fffffffff7f5fdg35/dfff5fff7fff",
  "ffffff"]

/-- Packed bitset 21 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask21 : Nat := sunMask% [
  "g118/7g15/6f7fffffffefff7fffffffff7f7g23/7feg159/dfffffff9fffffdg15/dg23/dfffffdg17/df",
  "dfffdg13/dg15/dg11/dg13/dg23/dg43/bg15/9g23/9fffffffbfffffbg27/dfffff9g15/7g11/eg29/6f",
  "dg23/dg139/efffdfffffcg17/dfffffcg17/cfffffdg17/cfffffffeg33/bg23/eg65/ag125/bffffffff",
  "feg23/efffffefbg23/bfffffffffeg17/efffffffdg29/efffffefffffff7fff8fffffdfffffffbg27/9f",
  "7fdf8fbfdfff7g11/3g13/eg17/efff7f6fffffffffbg23/eg11/3fffff3f7fffffffdfffffefeffffffff",
  "fcg35/dg41/cg143/bfffffeg13/7fffafffffefeg15/afffeg29/cfffffffff7g13/4g11/7fffffffff7f",
  "ffffffffbfffffefffffffff7fffffffffeg33/bg33/dg29/dfbfffffffffeg11/5g19/bfbg13/7fbfffff",
  "ffff7fffff5fffffffffbg39/bfffdfbg117/dg19/dfffdfffffffcfffffefffffffffcg13/eg21/eg129/",
  "6g21/eg11/eg13/efffffffffeg41/eg51/cfffffeg35/eg131/eg31/efff7fefffffffff4fafffffaffff",
  "feg29/bfff5fafff5g135/7g33/cfefffeg11/dg17/dg119/"]

/-- Packed bitset 22 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask22 : Nat := sunMask% [
  "fbffbf7bff3b7fff773fff333bfff3g12/3fff333bff37ffffff3bff33ffffff3bfff37fff773fff33ffff",
  "ff3fff333bff33b9b51b3999535dfff71dbd131bf19f5ff7f7ffffff1ff9f3199117fdd557199f13ffffff",
  "19f1f3dff7571f9153g12/9f9f93d9bd9ffd9d175fff57199d5779f5f7ddf557ffffff1ffd77199d17g24/",
  "5fdf771f9517ffffffff9f371f9f17ddf13b3d1933dfffff1d153f5ff1b3fdf577fffffffffd3f1d1137fd",
  "55771d1f33ffffff3f73337fdf77g12/1f11339f9f73dbf11b7b39135dff57d9bd9bd9ff9b5ff557ffffff",
  "fff93b5931f7fd75d75d3f17ffffffd9f3135f755f5f3113ffffff5f31737bbf3f99b31b39df13ff7f7799",
  "9fdb19f393g18/191b97fd77575d5f57ffffff1f531f5f57df1f131fffffff1f133b9b9fbb99b1bb391b3b",
  "7f7f7799bdbb19f1f35df577ffffff1ffd33991f37fd5d77191f73ffffff3b773f7f557f9f99bbffffff9f",
  "99bb9b9f3399f1fb79f9135dff57bbff3319ff935df557ffffff5ffdf71df11ffdff573bff33ffffff39f1",
  "1ffff5571ff113ffffff1fff331bff13fbf33b3b3bf37f7f773b3733ffffff7ff7f7fffffffffb33ffffff",
  "ff7ff73b3f73g18/3f7f33ffffff3f33333bbfffd9b13ffb3b335d7f7f59f5bf59f1b35df577ffffff5ff9",
  "33fffffffd557f591f33ffffff595f3f5f5577ff1133ffffff5f11f7db9fbbg108/bfb11f3f19135f7f57f",
  "fdd9bfffffffff557ffffff1ffd333f5517ff55573f3f33ffffff1ff1535f75571f3133ffffffff19b31ff",
  "f13fbf99ffb3b377f7f773b373739f1f77ff777ffffff1fff3719f517ffdfff19ff17ffffff195ff75f555",
  "71f1117ffffff1f1137fb9f17fff15bffffff5fff573ff7f39ff9dbg12/1ff973fff177fff557bfff53fff",
  "fff5fff57fff5573ff373ffffff1ff1fbffffff9bfffb399ff37ffff79d9ff31ffff35dfff7ffffff1ffff",
  "f3bbff7fffff75b9ff3ffffff1fdff37ffff73f9g15/9b9ffbdff57ffddd775d7f775d5777fff7f77ff777",
  "ffffff5ffd775d5577fd55f75ddf77ffffff5d5d775f557f5f55f7g12/5fff77ffffff7b3bb3ffffff3bb7",
  "33g24/3b333fffffff3b7f73ffffff3f7b337f7777g12/3f333b3bbf339fb9fbff999bffffff9f9d9b9ff9",
  "9fdffddfffffff9ff9bb9f9b9ffffddf9f9f9bffffff9fd9dbdfddffbf999fffffffff99bb9f9f9b99bf9f",
  "f91b935d7f573b3733ffffff5df7f7ffffff1ffb33191317fdf757191f13ffffff5d57575f57571ff313ff",
  "ffffff13731f9ff3ddf91b7919135d7f777f15135df1935dff57ffffff5ff9335f1f5fffffff591f13ffff",
  "ff5951135f5f57g12/5f11337bbf33fff55fff5d57ff7ff7ff5557fff5d7fff5f7fffffffffd77ff7757ff",
  "555fff5f57g14/d557ff7777ffffffff5577ffff77fffffffddd5fffffff5dd7ff5df5dfddfddfffffff5f",
  "fd7fdffddffdd55ffddf7fffffff5dd5df7fd55fdfdddfffffff5fd57f5fff5fddf55fffffff7fff77f9f5",
  "f319f193fdf557ffffff9ff9f319f117fdf55f19ff53ffffff19f1137ff7773ff113ffffff1ff1331bff13",
  "f9ffbf3b5f3f5dff77195f371fffb75fff7fffffff1fff37195f37fddf77195f37ffffff195f3f5f5f7g13",
  "/3fdf379bffbfddf57f391b135f7f57391513f9f193g15/93319511fff5557191f13ffffff19f51bdf5557",
  "1f1113ffffff1f1f333fbf33g108/99f51b39ff135dff5ff9f51719f5db5df557ffffff1fff331ff717fdf",
  "5579dff13ffffff39f5135ff5571ffff3ffffff1ff73f1bff13ffffff3919175d7f57999d9f19f197fdffd",
  "fffffff1ff93ffffffffd5d571f1f17ffffff1951175f55575f5757ffffff5f557f9bdf5799b1fffb1b1g1",
  "3/99f19fddfddfffffffdff93f99191fffd55ff91f1fffffffb9d1ffdf557fdfff1fffffff9f99bfff9f1f",
  "99b51f3999135dff77d99d9bf9f1937ff777ffffff1ff93319931ffddddf999f13ffffff19d1935fd5571f",
  "d193ffffff1f913ffbff33"]

/-- Packed bitset 23 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask23 : Nat := sunMask% [
  "bbffbf3bff337fff773bff333bfff3g12/3fff333bff37ffffff3bff33ffffff3bfff37fff773fff33ffff",
  "ff3fff333bff33b9b11b3999535dfff719b5131bf19f5ff7f7ffffff1ff9f3199117fdd557199f13ffffff",
  "19f1f35ff7571f9153g12/1b9f1399bd9ff99d175fff5719955739f5f75df557ffffff1ffd77199517g24/",
  "5fdf771f9517ffffffff9f371f9f179db13b3d1933dfffff1d153f1ff1b3fdf577fffffffff93f1d1137fd",
  "55771d1f33ffffff3f73337f5f77g12/1f11331f9f73dbf11b7b39135dff57d9bd9bd9ff9b5ff557ffffff",
  "fff9335931f7fd7557593f17ffffff59f3135f755f5f3113ffffff5f31737bbf3f99b31b391f13ff7f7799",
  "9fdb19f393g18/191317fd77575d5f57ffffff1f531f5f57571f131fffffff1f13339b9fbb99b13b391b33",
  "7f7f7799bdbb19f1f35df577ffffff1ffd33191f37fd5577191f73ffffff3b773f7f55779f99bbffffff9f",
  "99bb1b9f3399f1fb39f9135dff573bf73319ff935df557ffffff5ffd7719f11ffdff573bff33ffffff39f1",
  "1ffff5571ff113ffffff1fff331bff13bbb33b3b3bf37f7f773b3733ffffff7ff777fffffffffb33ffffff",
  "ff7f773b3f73g18/3f3f33ffffff3f33333bbfffd9b13ffb3b335d7f7f59f53f59f1b35df577ffffff5ff9",
  "33fffffffd5577591f33ffffff595f3f5f5577ff1133ffffff5f11f7db9fbbg108/bfb11f3f19135f7f57f",
  "f9d9bfffffffff557ffffff1ffd333f1517ff55573f3f33ffffff1ff1535f75571f3133ffffffff11331ff",
  "f13fbf99ffb3b377f7f773b373739f1f77ff777ffffff1fff3719f517ffdfff19ff17ffffff195ff75f555",
  "71f1117ffffff1f1137fb9f17fff15bffffff5fff573ff7f39ff9dbg12/1ff973fff177fff5573fff53fff",
  "fff5fff57fff5573ff373ffffff1ff173ffffff9bfffb399ff37ffff7199ff31ffff35dfff7ffffff1ffff",
  "f3bbff7fffff71b9ff3ffffff1fdff37ffff73f9g15/9b9ffbdff57ffd5d775d7f775d5777fff7f77ff777",
  "ffffff5ffd775d5577fd55775d5f77ffffff5d55775f557f5f5577g12/5fff77ffffff3b3b33ffffff3b37",
  "33g24/3b333fffffff3b3f73ffffff3f73337f7777g12/3f33333bbf339fb9fbff999bffffff9f9d9b9ff9",
  "9fdffddfffffff9ff9bb9f9b9ffffddf9f9f9bffffff9fd9dbdfddffbf999fffffffff99bb9f9f9b99bf1f",
  "f91b135d7f573b3733ffffff5df7f7ffffff1ffb33191317fdf757191f13ffffff5d57575f57571ff313ff",
  "ffffff13731f9ff3d9b11b7919135d7f777b151359f1935dff57ffffff5ff9335f1f57ffffff591f13ffff",
  "ff5951135f5f57g12/5f11337bbf33fff55fff5d57ff7ff7ff5557fff5d7fff5f7fffffffffd77ff7757ff",
  "5557ff5f57g14/5557ff7777ffffffff5577ffff77fffffffddd5fffffff5dd7ff5df5dfddfddfffffff5f",
  "fd7fdffddffdd55ffddf7fffffff5dd55f7fd55fdfdddfffffff5fd57f5fff5fddf55fffffff7fff77f9f5",
  "f319f193fdf557ffffff1ff9f319f117fdf55f19ff53ffffff19f1137ff7773ff113ffffff1ff1331bff13",
  "f9ffbf3b5f375dff77195f371fffb75fff77ffffff1fff37195f37fd5f77195f37ffffff195f375f5f7g13",
  "/3f5f379bffbfddf57f391b135f7f57391513f9f193g15/933191117ff5557191f13ffffff19f5135f5557",
  "1f1113ffffff1f1f333fbf33g108/99f51b39ff135dff5ff9f51719f5d35df557ffffff1fff331ff717fdf",
  "55719ff13ffffff39f5135ff5571ffff3ffffff1ff73f1bff13ffffff3919175d7f57999d9f19f197fdffd",
  "fffffff1ff93ffffffffd55571f1f17ffffff1951175f55575f5757ffffff5f557f1b9f5799b1fffb1b1g1",
  "3/99f19fddfddfffffff9ff93f99111fff555ff91f1fffffffb951ffdf557f9fff1fffffff9f99bfff9f1f",
  "99b11f3999135dff77999d9bf9f1937ff777ffffff1ff933199317fddddf199f13ffffff19d1135fd5571f",
  "9113ffffff1f913ffbff33"]

/-- Packed bitset 24 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask24 : Nat := sunMask% [
  "g112/7g16/ddfdffbdg13/bff9g16/bg19/5fffdd7g13/df9fdffdg14/7fddff7ffdfdfffdff7g11/7ffd9",
  "g27/dfdf7fffd5g10/bf7fdf9f7g19/ddfdfffffffffdg13/dffff9bfffddfff9dbg35/bfffff9fffffff7",
  "g14/bg14/7g11/7g26/bff7fffff7g17/7fffff7ffdff5g13/9dffdfd9fbdg20/9dbfffd77ffdg17/dfdfd",
  "fdfd77fffffffbf377fdbfffffdg14/7fddffffd9fbfffdff7g14/dfffffdffff9dg10/bbff7fffff7g20/",
  "bff7ffdg11/dff5fbfffffd9ffdffdf5g11/dfffdfffffdg25/55fdff5ffffffffbfffffdbffdg15/7f7fb",
  "fff7g10/7g54/7fffffffff777g25/dg14/d7g10/d7g13/dg11/dfffffffff7ffffd7g249/7f7g17/7g21/",
  "dg21/df5f5g15/3f7fffbffffffb7g11/5g10/9dg17/7ffff3fffff7g14/dfff5ffff55g16/7fffffffffb",
  "g16/9dg11/dg10/bffffffbg10/dg11/bg48/d7f7g16/77g10/d7fff57fffd57fffdg16/dff57fdfd5g14/",
  "dfff7g19/bff77g37/bg11/bffbg53/ddg10/ddg15/dg24/ddffffdffffddg14/dfffdg14/dffdg32/ddff",
  "ffdfffffdg11/dffdfffdfdg21/dffffdffdg20/dfdg17/dg34/dfdg29/5g17/5g10/5g11/d7ffff7ffffd",
  "7g22/d57ffff77g37/dff7ffddfddffdffdg20/dd7fffdg11/dfdffffd55fdffdg11/77fdffffffdg17/9f",
  "7fffffffffdfdffffffffbff9fff9fffffdf7g14/99f9g11/dffffffffbff7g130/7fdffff7fffff9dg16/",
  "dg10/57g17/7dfffdddffff5g10/7fffffbg112/bff7g16/77ffbg16/bfff7ffff7fffff7ffbg11/bg23/b",
  "fff7ffbg18/7f7ffffffffbfbg28/7g15/bbfbffff777g15/7f7ffbfffffbg22/d9ffdffdffdg11/7ffb3f",
  "ffffdffffdbg10/9ffffdf5f7fdfff7fffffffffbfffff9f7ff9ff5g11/7fdffddff9fddffff77fffffffb",
  "ffffff9f7fffdfffffdg11/bfffffff77fdg14/77fffffff"]

/-- Packed bitset 25 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask25 : Nat := sunMask% [
  "g112/7g22/bdg16/9g60/dffdg23/dfdfffdg17/dg37/5g70/bg11/bg41/bg103/7fffff7fffff7g20/bff",
  "dg26/df7g29/77g10/77ffbg20/7g32/dfffffdg17/bff7g26/bg20/7g64/7g40/7f7g16/7g54/7g10/77g",
  "52/d7g293/7g87/bffffffb7g11/5g10/bdg17/7ffff7fffff7g18/7ffff7g27/bg29/dg17/bg91/7g11/d",
  "ffff77g29/7g167/dg41/dg11/dg69/dfffffdg53/dffdg20/dfdg17/dg66/5g40/d7ffff7fffff7g107/7",
  "g17/dg23/77g237/7fdg10/9dg16/dg11/7g17/7g11/5g129/bff7g41/7g10/7g64/7g10/bg47/bfffffff",
  "7g21/bg32/dg17/7fff7g37/7g127/"]

/-- Packed bitset 26 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask26 : Nat := sunMask% [
  "g135/bdg16/9g41/dg18/dffdg25/dfffdg14/7ffdbg36/dg16/bg48/dg16/bg41/bg109/7ffdff5g50/df",
  "7g41/7fffbg59/dg17/bff7g47/dg28/dg35/5fffffdg18/dg100/7g41/dg11/d7g388/b7g22/bdg17/7g1",
  "0/7g18/7ffff5g27/bg29/dg17/bg103/dfffffffffdg25/5g101/bg189/dfffffdg17/dg61/dg84/dg40/",
  "dg11/7g23/7g83/7g15/dfdg23/7g39/dg17/9fffffdg17/9g169/9g17/dg11/7g17/7fffffdfffffdg16/",
  "bg112/bff7g41/7ffff7fffff7g45/bg85/7g27/bg29/dg14/7fff7g22/9g142/"]

/-- Packed bitset 27 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask27 : Nat := sunMask% [
  "g130/dfdffbdg13/bff9g36/dfffdg15/dfdfdffdg16/ddff7ffffffffdg14/7ffdg30/df7fffddg10/bff",
  "fdg23/dg26/dg14/dfbg35/bfffff9g85/7g23/7g25/dg30/d77ffdg19/dfffdfdfffffffffbf37ffdbg59",
  "/dffff9g15/7g26/bg20/dfffffffdfffdg16/dg35/ddffffdffffffffbfffffdfffdg23/7g76/7g53/d7g",
  "13/dg21/7g321/df5g15/7g12/b7g23/dg17/7g10/7g18/5ffff55g178/dfffff7fffdg25/5g20/dg27/7g",
  "52/bg156/dg32/dfffffdg20/dg143/dg17/dg22/dg11/7g22/ddg44/dg12/dg25/7g17/dffffdf5fdffdg",
  "11/7ffdg24/dg11/dg10/bff9fff9g25/9g11/dffffffffbff7g143/9g17/dg10/77g17/7fffffdfffffdg",
  "10/7fffffbg133/7g23/7ffff7fffff7g77/bg28/7g24/7g16/7g33/dfffdffdg48/df7fdg131/"]

/-- Packed bitset 28 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask28 : Nat := sunMask% [
  "g112/7g16/ddffffbdg16/9g36/5g21/bfdffdg14/7ffdff7ffdfdfffdff7g11/7ffdg32/7ffff5g12/7ff",
  "fff7g22/dg40/bg35/bfffffbg49/7g35/7g17/7fffff7g26/dfbdg20/9fbfffd77g24/dffff77ffffffff",
  "f37fffbfffffdg14/7ffdfffffdfffffdff7g14/dfffffdg17/bff7g26/bff7g104/bg18/7f7fffff7g65/",
  "7fffffffff777g41/7g10/d7g293/7g17/7g45/7f5g15/7g12/b7g11/7g10/9dg17/7ffffbfffff7g18/7f",
  "fff55g26/bg17/dg29/bg71/d7f7g17/7g10/d7ffff7ffff77g29/5g18/7g22/77g106/dg53/ddffffdfff",
  "ffdg36/dg32/dfffffdg20/dg32/dffdg20/dfdg54/dg29/5g17/dg22/d7g10/7g29/77g40/7fffdfddffd",
  "ffdg20/df7g17/dffffff5g16/77g28/7g77/7g130/7ffffff7fffffdg17/dg10/77g17/7fffffdfffff5g",
  "16/bg132/7g24/7ffff7fffff7g42/7g21/7g12/bg28/7g18/bffff777g15/7f7ffbg32/dfffffdg11/7g3",
  "3/7f7fffff7g20/9ff5g11/7fffffdffdffdfffff7g14/9fffffdg44/7fffffff"]

/-- Packed bitset 29 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask29 : Nat := sunMask% [
  "g112/dg19/9ffbdg13/9ff9g12/dfbg17/dfffdfffdg15/dfdfdffdbg28/dff7fffffffdffd7g33/df7fff",
  "9dg10/bfffdffffffff3g29/d7g10/d7fffffffff777fffbg35/b5ffff9fffffff7g29/7g41/7fffff7g15",
  "/bg33/dg30/d775fdfdfdg13/dfdfffdfdfffffffffdf37ffdfffffddg32/7fffffffdfff7ffffffffd7f7",
  "fddg14/7fffdf7fdfdg17/dfff9ff3g12/dfffffffdfffdffffdffffffffdffdfffff3ffffff5g17/5ffff",
  "55ffff9ffffffff9fffffdfffdffffbg95/7g54/7fffffffff7fffdfdg19/7g136/bg12/dg16/ddfffffff",
  "9ffdg12/dg16/9dfdffddf9g14/dg42/7g16/7ffffffffdg17/dfd77g15/7g12/37g37/dfff7g10/77g17/",
  "7ffff57g13/dg119/dg33/7fffffffdffd7ffffffffdffffffdg15/dfd57g19/dfff7g76/bg32/bg23/bg1",
  "7/bg41/bg24/9bfdg11/dg38/dffdffbbg10/dffdfffffdg15/7fffffbg64/bbg10/dfdffffdg15/dfffff",
  "fbbffffff7dg28/dg11/dg11/7dg21/d5dg56/dfddfffffffdffdfffffffffdf77ffddg10/df5ffffdfdfd",
  "ffdg11/5ffdfff5g32/dfdffffffff9ff9fffbfffffdf7ff99g13/9ffffffffbff9ffffffff9g45/7g11/7",
  "g11/7g23/7g52/9g17/dg29/dfffffdfffffdg16/bg114/77g19/bg17/bfff7g10/77g22/77fbg14/7g24/",
  "dg10/9dg13/bff9g10/7fdfbf9fdg10/7dfffd5g16/7fffffdfdffbg29/dffdfffffffdg15/dff9dfdffff",
  "ffffdffffdfdf7fdg11/dg11/99ff5g22/ddfffff7fffffffdffd7ffbf7ffffffff99dfdg13/dfd55f9fdg",
  "11/bfffffffff"]

/-- Packed bitset 30 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask30 : Nat := sunMask% [
  "g112/dg19/dffbdg13/bff9g14/bg21/dg19/dfffdffdg29/dg13/d7g35/7ffffdg14/dffffffffbg41/dg",
  "11/7ffffbg36/7ffffbg79/7fffff7g49/dg30/df75g19/dfffffdg14/7g63/dff7g17/7fffff7g28/bg20",
  "/dfffdg16/dg12/5g22/55ffffdffffffffbfffffdfffdg100/7g54/7g35/7g319/dfff7g28/b7g41/7g10",
  "/77g22/77g178/dfffffffffdg22/dff5g20/dg80/bg195/dffdfffbg10/dffffffffdg21/bg115/dg28/d",
  "g11/dg11/7dg22/7dg83/7g16/7ffffffffdffdg11/7ffdg36/dg10/bffffffbfffffdffff9g35/bg57/7g",
  "11/7g23/7g52/9g17/dg35/dfffffdg16/bg115/7g41/7g10/77g130/7g27/bg29/dg26/dfffffdg13/dff",
  "fffdg131/"]

/-- Packed bitset 31 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask31 : Nat := sunMask% [
  "g132/dffbg14/9ff9g14/bg17/dfffffffdg15/dfdffffdg29/dg10/dffdg34/dfffffddg82/bg35/bffff",
  "f9g166/dg24/dg17/bg64/dg24/dfffffdg24/bg20/dffffffffdffffffffdffdg35/5fffffbg14/dfffff",
  "fffbg365/dg29/dffdfffffdg74/7g59/bg77/7g176/dffdfffffffffdffffffdg15/dfd7g20/dg80/bg24",
  "4/bg65/bg17/dg22/bbg83/dg69/dffdg16/dg12/7ffffffffdffdg14/dg47/9g17/9g23/bg11/bg416/7g",
  "53/9g17/9g16/bg12/7ffffd5g27/bg29/dg30/dg17/dg135/"]

/-- Packed bitset 32 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask32 : Nat := sunMask% [
  "g132/dffbg14/bff9g14/bg25/dg15/dfdg34/dg13/dg34/dfffffddg14/dg61/7g41/bfffff9g101/bg65",
  "/7g23/dg17/37fffffffffdg53/dfffffdg24/dg21/9ffbg20/dg20/dfffff3g29/5fffff9ffffffffdfff",
  "ffdffffffffbg95/7g64/7fffdg158/bg38/bg32/bffffffffbg103/dg17/7g12/bg77/5g134/dg44/dfff",
  "ffffffdg25/7g20/dg113/bg41/bg66/bbg101/bg64/bg18/dg15/dffffffbbg48/dg34/d5g71/dg29/7ff",
  "ffffffdffdg11/5ffdg50/bg14/dbg13/bg11/bg155/bg76/bg153/bg38/7ffbg14/7g35/bg17/bg29/7ff",
  "ffd7g16/7fffffdffffbg29/dg29/9g18/dg27/bbg47/bf7ffffffffbg20/7ffbg13/bfffffffff"]

/-- Packed bitset 33 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask33 : Nat := sunMask% [
  "g112/dg19/dffbdg13/bff9g14/bg21/dfffdg15/dfdfdffdg29/dff7g10/dg34/df7fffddg14/dfffffff",
  "fbg30/7g10/d7fffffffff7fffffbg35/b5ffff9g37/7g47/7g49/dg30/d7fdfdg19/dg15/df37ffdg39/7",
  "g11/7ffffffffdg20/7fffff7g28/bg12/dfffffffdfffdffffdg11/dg12/dg22/ddffff9g14/dfffdffff",
  "bg95/7g54/7g13/dg21/7g275/7g25/dg19/df7g15/7g12/bg42/7g11/7g22/57g13/dg153/7g10/d7ffff",
  "ffffdg25/5g20/dfff7g76/bg116/bg39/dg38/dffdfffbg13/dfffffdg21/bg115/dg28/dg11/dg12/dg2",
  "1/d5g57/dffdg20/dff7g16/5ffffffdfdffdg11/5ffdg36/dfdffffffffbff9fffffffffdffffdg14/9ff",
  "ffffffbff9ffffffff9g45/7g11/7g11/7g23/7g52/9g17/dg35/dfffffdg16/bg153/bfff7g34/77fbg50",
  "/bg17/bg29/7dfffd7g16/7g10/bg29/dg26/dg21/dfffdg11/dg119/"]

/-- Packed bitset 34 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask34 : Nat := sunMask% [
  "fbg22/bg17/bfffffbbg10/bbg22/bg11/bfffffbbfffffdg17/dg22/bff9ffdffbfffddfffbbg13/bffff",
  "ffffbfdg15/9fdfffdbbg27/ddg13/dffd9g30/dfffdfbdg14/dffffffffbg41/dfffff7ffff57g16/73g2",
  "3/1ffff9g52/bg76/ddfffffff7g20/d9ffffff77ffdg13/77fffff7g14/dff7ffdffffffdg25/7g17/dff",
  "fffffffdfffffdg12/77fffff7ffffddg16/dfff99fbfffffffffdg10/bfffffdg14/dffddf3fffdffffbb",
  "g13/7fffff5ff9ff9g14/9bfffffffbg41/bg50/bff3ffffffffdg55/5fffdg25/9g15/df9g111/bffbg38",
  "/bfffffbg11/bg14/bffffffffbg71/dfffffffdfffdg19/dfffdfdfffffffffdfffffffdffffffbg53/7f",
  "fbg20/5ffbffbffffffffdff5g116/dg12/dffffddg25/dffdff7ffffffffdg13/dffffff5ffdfddg14/dg",
  "101/bfffffbfffffbffbg20/bg17/bffbffbg11/bg23/bffbg11/bffbfffff99bg10/dg16/ddg10/bfffff",
  "ddg10/9g13/5fffffffffdg17/9f9g16/dg47/bg12/5fffffdg22/bbg30/7g17/dg10/57g22/d5g44/dg11",
  "/ddg13/dfffffffffdf7fffdg12/d7ffffffffdfddg11/5ffdg32/7g14/bff9g11/7ffdbg13/bfffff7ffb",
  "ff9ffffffff9ff1g32/bg23/bbg10/bbg40/bbg49/bfffffbg35/bg16/bg141/dg11/bg17/bg23/9g42/df",
  "ffffff7g17/bfffffffffd5g18/7ffffd7g22/dfff99fbg20/bfffffddg17/9fbffffd7fff9g12/d7ffffd",
  "5ffdg23/9g17/dg26/9ff9ff3ffffffff9dg12/dfffffd5ff9ff9ffffffffdg11/"]

/-- Packed bitset 35 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask35 : Nat := sunMask% [
  "g42/bffffffbg34/bg11/bg53/bff9g40/dg15/dfdfffffbg28/dg13/dg34/dfffffbdg14/dffffffffbg4",
  "1/dg10/57g41/5ffffdg129/ddg29/bffffff7fffdg35/dfffffdffffffdg53/dfffffdg46/99fbfffffff",
  "ffdg31/dfffffffffdg25/dfffff9g14/dg104/7g64/7fffdg25/9g293/dfffdg19/dg30/bg53/7g23/5g1",
  "4/dg119/dg12/dg31/dfffff7g29/7g20/dg113/bg83/bg24/9bg10/dg17/dg72/dg167/dg23/dg45/dg12",
  "/dg23/df7fffdg13/7ffffffffdffdg11/5ffdg47/bff9g29/bfffff7ffbff9ffffffff9ff5g374/bg17/b",
  "g23/bg68/bg10/5g18/7ffffd7g22/dg34/dg24/dffffdg18/dfffdg23/9g17/dg26/dffbff7ffffffff9d",
  "g19/7ff9g23/"]

/-- Packed bitset 36 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask36 : Nat := sunMask% [
  "g24/bg23/bbg34/bg18/bg46/bff9g10/dfffbg41/dfdg48/dg34/dffffffdg14/dg61/7g47/9g167/7g15",
  "9/99fbfffffffffdg31/dfffff3fffdg25/dfffff9g14/dbfffffffbg160/7fffdg158/bg38/bfffffbg26",
  "/bffffffffbg79/dfffdg19/dg30/bg77/dg134/dg44/dg56/dg113/bg23/bg17/bffbg41/bg21/bbg101/",
  "bg64/bg18/dg22/bbg48/dg10/5g23/ddg44/dg36/dfffffdg13/7ffffffffdg17/dg50/bg14/dbg13/bg1",
  "1/bg386/bg41/9g68/bg10/5g18/7ffffdg23/dfffbbg54/dffff9g18/dfffdg23/bg59/bg23/bg23/"]

/-- Packed bitset 37 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask37 : Nat := sunMask% [
  "g24/bg23/bbg34/bg17/bbfffffdg40/bffbfffffbfffddg45/9fdg83/dfffdffdg14/dg61/7g215/7g159",
  "/bbfbfffffffffdg10/bg26/3fffdffffbbg19/dff9ff9g14/9bfffffffbg41/bg53/bffffffffdg55/7ff",
  "fdg25/bg15/df9g111/bffbg38/bg41/bg83/dg35/dg14/bg56/bg20/dffbffbg128/dg50/7ffffffffdg4",
  "1/dg137/bg17/bffbg14/bg23/bffbg14/bg109/9g83/dg83/5g23/ddg81/dfffffdg22/dfdg15/dg50/bg",
  "14/dbg25/9g68/bg11/bg305/bg41/9g68/bg10/5g23/dg23/dfffdg55/dffffdg91/bfffffbffffffffbg",
  "23/bffbg20/"]

/-- Packed bitset 38 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask38 : Nat := sunMask% [
  "fbg40/bfffffbbg10/bg23/bg11/bg56/9fffffbg50/dfdfffdg44/dffddg30/dfffdffdg14/dffffffffb",
  "g41/dfffff7ffff77g16/77g23/dg332/bbfbfffffffffdg31/dffddfffffdffffbg14/7fffffdff9ff9g1",
  "4/dg50/bg62/dg55/7fffdg25/9g15/dfdg267/dfffffffdfffdg19/dfffdfdfffffffffdg14/bg53/7g23",
  "/dg134/dg44/dffdff7ffffffffdg23/dfddg14/dg161/bg35/bg23/9dg11/dg28/bfffffddg10/9g41/dg",
  "140/7g17/dg10/57g68/dg36/df7fffdg12/d7ffffffffdfdg15/dg92/9ffffffffdffdg56/bg11/bg305/",
  "bg17/bg23/bg50/7g17/bg10/5g18/7g28/dfffdg55/d7fffdg12/d7ffffdfffdg23/9g17/dg29/9ff7fff",
  "fffff9g19/dfff9g11/dg11/"]

/-- Packed bitset 39 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask39 : Nat := sunMask% [
  "fbffbf7bffffffff7f3fff3ffbg16/3fffbf3bff3fffffff3g21/7f3fff3fffffffbg11/bfbf9fbfffdfdf",
  "fffffffd9fdff99g13/bff9fffffbbg22/bffffffdfff99dg13/dfdfdfd9bd9fffffff5fff5f19ff5fffff",
  "fffdff5fffffff3ffdff59fd1g27/df7f9f95g10/bfff5fff5fdff9ffbfffffdfffffdffdfffff9g17/dff",
  "dffdffffdfffdg14/bg20/9f9dffffdffffbfb3fffffbf7fffffffffbffbffbf7fff7g10/b3f7bf3fffff7",
  "ff7g14/33fffff7f7ff3bfffffff7ff7ff7fff7fffffff3bffffff7fffffffffd9g22/99fffffd77ff5dg1",
  "8/dfff5f57ffffffff1f17ffdfdfff9dffbf3fff3f7fff7ffdffffddffff7dff7fffffff3fff3fddff7ffd",
  "ffff5dg14/3g29/7fddfdfffdffdfddffdfbfffbfd9ff9ffdg13/dffddffbffdffffbg14/bbffffddf9ff9",
  "bfffffff9fffffdfffdfffff7f7g11/3ff73fffffff7g15/bfffffffff7fff7g25/7f7g26/bff3fffffff7",
  "fffbfffffff7g14/d7ffffffffd57ff5dg14/7fffd57fff11ffffffffdf15ffdfdg223/dfffff7f7f7f7g1",
  "3/7fff7g13/5fffffffdfffdg19/df5f5f5f5fffffff5f5fffffffdffff97fffffffdfffdf7ff7fffff9dg",
  "13/7fff7ffff37ffff7g18/5ffff55g13/5ff5g116/dffd7fffff7fdd7f7g13/7fff7fffffff7ffd7fddf5",
  "7ffd57g26/5f55g14/5fff7fffffff7g11/3ff73g25/bffbbfffffff7g14/bbffff77g19/7fff7fbffbfff",
  "fffbfffffffbfffbffffbg17/bffbfffbg31/bfbbg20/99ff9ff9ffffddffdf3bf7bffffffffdg10/3ffbb",
  "f19f3ffffffff1g15/dffff7fffff39g10/7ffdg116/d5fffff7g10/55ffffdg18/7fffff7fffd7g22/dfd",
  "fffff7fffffffffdfffffff7ffffffffdff5fffffff5ff7ffddfddffdg10/7fffffdffddffdf7fffdg13/7",
  "dfffdf5g15/d5ff5g21/7ff9f5ffddfddffdffdg13/19ff1ffffffffdg13/75ffff77f3ff91fffffff1ff5",
  "fffffffff9ffbf3bff3f5dff7f19ff3fffffbf7fff7fffffff7fff7f19ff3ffdffff1g15/3g19/3fffffdf",
  "fffffdfd7ff9ff1fff7f7ffbf7fff9f99g16/93fffffffff77g17/73fffd55fff111fffffffff1fffffff7",
  "g115/3fff3g11/7fffffff7g11/3fff3ffff73ffff7ffbg14/73fffffff3g11/3g17/3bff7f7f7f7ffffff",
  "ffbfbg14/bffbg10/7g18/37ffff77g13/7f7fffffff7g11/5g13/ddfddffdffdg10/dffffff7fffd7fffd",
  "g13/7ffffdf7fdfff5fffffffdfddffffdf7f99bf1f39ff1f7fff7fdffd9ff9ff9fffff7g13/1ff71ffddf",
  "fffdg13/7fffff77f9fff9fffffff1f9fffffffff"]

/-- Packed bitset 40 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask40 : Nat := sunMask% [
  "g110/bg18/ddffffbg14/bffdg36/dg23/dffdg10/dfffffddg11/dg17/dg30/dfffffd5g14/dg17/dffff",
  "fdffdg23/dffdfffffffdfffdg37/9dffffdfffffff7g41/7g35/7g23/7g49/d9g10/dg19/dfffdf57ffff",
  "ffff9f17ffdfdffffdg14/7ffdg11/dg16/dffffffdffffddg14/7g29/7g130/77g63/7g66/d7g40/dg11/",
  "dg228/dg11/7g31/dfffffffdg23/df5g13/df5g12/b7fffffffdg14/bg18/7ffffbg24/7ffff55g13/dff",
  "7g120/7ffffffffd7f7g28/d7ffff7fffddg29/55g14/dfff7g19/bff7g29/bg180/dg32/9g26/dg265/df",
  "f7fffffffffdg16/dffffffdfffffdg18/df5g15/d5ffdg26/7g26/dg47/dff7g120/7fffffffff7f7ffff",
  "7g23/d7g28/77fffd55ffff57fffffffff1fffffff7g131/7g23/7ffff7ffffffffbg35/bg25/7f7g10/bg",
  "14/bg32/bfffff77g15/7g40/dg13/dg10/dffffdg13/7ffffdf7fdfff7fffffffdfddffffdf7ff9ff5g11",
  "/7fdffddg25/dff7fffdfffffdg13/7ffffffffdg11/dg11/"]

/-- Packed bitset 41 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask41 : Nat := sunMask% [
  "g130/9ffffbbg13/bff9g36/dfffdg15/dfdfdffdbfbg13/ddff7ffffffffdff7g10/dfffdg30/df7fffdd",
  "g14/dffffffffbg14/dg26/dffdfffffffdfffdg38/dffffdg25/bfffffbfffff7g11/bg35/7g73/99ffff",
  "ff77ffdg23/dfdfffffffff9f77ffdffffffdg32/7g20/dfffffdg14/7g32/dg11/dffdfbfffbffffffffd",
  "g13/dffddfffffdg25/ddfdffdg14/dfffdg19/bfff3g23/bg83/bg23/7g13/dg15/7fffff7g13/dg261/7",
  "g13/dfffffffdfffdg19/df5g13/df7g12/bg42/7ffffbfffff7g18/dffff57g13/dff5g129/dg20/7g10/",
  "d7ffff7g32/dfddg14/dfff7g19/bfff7g52/bg54/bg25/bg60/9ff9ffffffffdffdg14/dg14/bffdg26/d",
  "g143/dg17/dg33/d7g68/dg12/dg16/dffffffdf7fffdg13/7ffffdf5g16/5ffdg24/9g11/dg55/dffffff",
  "ff9ff5g42/7g11/7g88/bg17/dg10/77g17/7ffffd5fffffdg10/7g159/bfffbg13/bg15/bg58/bg17/bg1",
  "0/7g24/7g16/7g40/dffdg21/dffffdg18/df7fdg11/dfffffffdf7ffbff9g13/dfffffffffbfffff7g13/",
  "9ff7fffffffffdg19/77fdg11/dg11/"]

/-- Packed bitset 42 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask42 : Nat := sunMask% [
  "fbffbffbg10/bfff3g19/bfffbffbff3g29/7fbfff3fffffffbg13/bf9fbfffdg11/9fffffbg13/bff9fff",
  "ffbbg29/dfffbg17/dfdfddg14/dfddffdg22/dffddffdg27/dffffffdg18/dfdffbffbg11/dg26/dffdff",
  "fffffdfffdg14/bg20/9ffdffffdg13/bg11/bfffffbfffff7g11/bg35/7g31/bbg40/99g10/dg35/dffff",
  "fdfdg237/bfff3g23/bg39/7g67/7fffffffff77ffdg20/77fff9bg11/7ffdfdg223/dg29/7g13/dffffff",
  "fdfffdg19/df5fdfdfdfffffffdfffffffffdffffbg12/dg29/7ffff37ffff7g18/dffff57g13/dff5g116",
  "/dg12/dg31/dffdff7fffff7g26/dfddg14/dfff7g83/7g35/bg37/bfffbg31/bg23/9dff9ffdfffffdffd",
  "g25/bfffbfddg10/9g15/dg11/9g13/dg117/dg17/dg33/d7g57/dffdfffffffdg36/df7fffdg13/7dffff",
  "f5g16/5ffdg24/bg41/dg19/77fbffb3fffffff9ff7fffffffffbffbfbbffbfffffffbbff3g11/7g11/7fb",
  "bff3fffffffbg15/3g41/9g17/bg17/bfffffffff77g18/bfffd75fffff1g169/bfffbfffffbfffffffbg1",
  "5/bfffffffbg30/bg37/bg10/7g18/7fffff7g36/dg45/d7fffdg13/7ffffdf7fdg21/7f9fffffb9g10/dg",
  "29/9ff7fffffffffdg13/7ffffffff9g11/dg11/"]

/-- Packed bitset 43 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask43 : Nat := sunMask% [
  "ffffff7bg10/3fff7g19/3ffffffbg10/3g21/7f3fff7fffffffbg17/bfffdfdfffffffffdg19/bffdffff",
  "fbg30/dg21/dfdffdg14/df7dffdffffffffdffdfffffff7fffff7dfdg28/dffffffdg18/dfffffffbffff",
  "fdfffffdg26/dffdffdffffdg39/9fddffffdg33/7g17/7ff3ffffffff7g21/7f7ff7ffffffff7ff7ff7ff",
  "f7ffffffffbg17/bg22/99g10/5dg22/5f5fffffffff5f5fffdfdg225/7g11/3fff7fffffff7g29/7g25/7",
  "g31/7g35/7fffffffff77g22/d57fff95g10/55ffffdg223/dg29/7g13/5fffffffdfffdg19/df5f5f5f7f",
  "ffffff5f5fffffffdg13/dfffdf7g23/7fff7ffff3fffff7g18/dffff5g14/dff5g126/7ffdg28/7fff7fd",
  "df5g32/5f5dg14/5fff7g52/bg29/77g73/bg35/bg27/dffbffffdfffdg25/3fffff1bf3g24/dffff7g17/",
  "7g231/dff5fffffffdg12/dg10/7fffffdffdfffdf7fffdg14/dfffff5g15/d5ff5g24/bg11/dffdg40/77",
  "ffff77fbfff7fffffff1ff7g14/3bffffddffff19g10/7g17/19g10/1g35/3g12/dfffff9ff5ffffffffbf",
  "ffffbg19/d7fffffffff77g17/7ffffd55fff357fffffffff5g177/bg23/bg48/bg16/bg13/7g24/77g13/",
  "7f7fffffff7g11/dg20/dffdg10/dg10/d7fffdg13/7ffffdf7fdg21/7fffffff39g10/dffffffbg22/1g3",
  "5/9g11/1g11/"]

/-- Packed bitset 44 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask44 : Nat := sunMask% [
  "fbbbbf33b3ffffffff33bf3ff7f77ff7ffff33b33f3ff33fb3fb3fb3bb3f33f3g11/77f77f77fb3b37fbfb",
  "bbf3ff33f73b73fb9999fb9999fffdddff9df9ffbbfbfffffff9b999fbf999fd9f99f99999fffffffbfbbb",
  "fffffffffdfdfbbbbbfff9f9f9ff99fdb9d9fddddfff555dfffdddfd55fdfffffff7f7fff5555df7ff5ffd",
  "5f5dfffffff55f5ff5575dfffd7df57d5ff557ddg13/57fddf9999ff3151ffffddff131fffb377fff77fff",
  "f111ff3f51ffdff1ff1115ff51f1ff1531ffffd7ff57f5ff1111ff999dff1ff1ff5315ff9b9bff31111ffd",
  "dddf1f1f1fb3bf3f777f7f91133fbf9d9f91f11f51f11f11f1ff15111fffd7ff57d55f1111bf99999f1ff1",
  "5f53971fffffff311f3fffffff119fffb3bf3fffffff311f3fff9fbf99ffbf111f3f55ffff373f3fffdf7f",
  "57ff7fffffff9bffbf1fff7f531f3g109/bbfbff33f3fffdfdff33ffffb3ffff77ffff11f1ff7ff5ff91f1",
  "ff91f1ff33f3ff15f1fffff7fff7f5ff11f1ff99f9ffffffffdbfdffdfdddf3b111fffffff131f1fb3377f",
  "777f7f13191f3f13ff93f11f13151f13f3ff1f111fffd75ffffffff3319fffffff3ff33fd315ff9ff9dfbf",
  "115fffffff1f1f5fffb77f7f7fff1f515f3f115ffff37f3f337f5ff5ff5f555fffffdf5fd55f1f11df9f99",
  "dffff57f5f15dfbffbbf33333fffffff333f3fb3373fffffff33333f3f333fb3f33f33373f33f3ff37733f",
  "ffffff77f77f33333fbbbbbf7ff77ffbbfbg109/dfdfdff75f5fffdfdf577f5fffffff777f7f575fffffff",
  "ffd7ff5f575fff57ffff575f7fffdf5f5fdf5f575f5fffdfdf5fff5ff75fdf9999bff311fffdfddf351g15",
  "/11391f3f111f91f11f11111f11f1ff3f333fffdfdf57d57fbbbbbfffffff3ff33f57151g109/d9f9bf73b",
  "33ffdddfffffffff3f73fffffff71f13f7f91bfd1f13f73b3bf53f9ff55933fffd77fffffff51913ff9d9f",
  "fffffff5fb53fffb99f3f935fffffff159f1fb7f73fffffff35d11f7fd55f9df11fffffff15f1ff15911ff",
  "fd75f5fd55f1591ff9d999f1ff11f57979fffffff3f3f3fffffffbfbfbfbf3f3fffffff3f373fbfbfbfbff",
  "73fff373f3ff7ff3f373ffff77f7ff77f3ff7ffffbfbf3fff7f7ff73f9ddb9f35f33ffddfdg19/57575f3f",
  "3b1f95f3ff3f131f1ff3fff5131fffd75fffffff155f9f9d9b9f1ff31g115/99b99f31119ffddddf991fdf",
  "b337bf777fff1113ff7f119fb9f1ff11119fffffff5711bfffd7dfffffff1939bf9999ff1ff99f53159f99",
  "999ff5911fffffff939f1fb3b73fffffff11911f3f959f91f11f11b17f11f1ff15991fffd75ff7f75f1599",
  "9fb99f9f1ff11f539d1fb99f9ffffffffddddf119f1fb3bf3fffffff11993fffffff91f91fffffff11f9ff",
  "5fdd5fffdf5f77ff7f13991ffffddf1ff91f539d1f99bd9f31351ffdfddf113f1fb3377f77ff7f99bd9f3f",
  "b71f95f51f1fb71f1ff5ff15b51ffff75f57f55fffffff99bd9f3ff55fffffff99999f31511fffffff111f",
  "1ff3373fffffff11591f3f119fd5f57f3333bf11f9ff15111ffff77f57d55ff5111f99999f1ff11f5f551f",
  "ddg11/dfdfff7fffff7f7ff77ffff55f5ff7ff5ffd5f5ff75f5ff55f5ff55f5fffff7ffd7f7fffffffffdf",
  "dff5ff5ff57f5ff9b999f331b1fffffff135f1fbbbfff7f7f7f93119f3f131f93f11f131f1f33f1ff571f1",
  "fffd75fffffff13131g10/33f53f51fffffffb9999ffdfddf311f1fb3f73fffffff3111ffbf999ff1f11f3",
  "1111ffff1ff35111ffff75f77d55fffffffb99b9f3ff31f7f151fdfdddf7755dfffffffdddffff77f7f777",
  "fff55557f7ff5ffddfddf55555f75f7ff55d55fffd75f57d57f55557ffddddfffffff57f55f9f99ff311ff",
  "fffffff111g10/77fffffffff3f11ff9ff1ff1911ff5ff5ff1511ffffd7ff57d5ff11f1ff9999ff1fffff5",
  "755ff"]

/-- Packed bitset 45 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask45 : Nat := sunMask% [
  "fbbbbf33b3ffffffff33bf3ff7f77ff7ff7f33b33f3ff33fb3f33f33b33f33f3g11/77f77f77f33b37fbfb",
  "bbf3ff33f73b73fb9999fb9999fffdddff9df9ffbbfbfffffff9b999fbf999fd9f99f99999fffffffbfbbb",
  "fffffffffdfdfbbbbbfff9f9f9ff99fdb9d9fddddff7555dfffdddf555fdfffffff777fff5555df7ff5ffd",
  "5f5dfffffff55f5ff5575dfffd7df57d5ff5575dg13/57f5df9999ff3151ffffddff131fffb377fff77fff",
  "f111ff3f51ffdff1ff1115ff51f1ff1531ffffd7ff57f5ff1111ff999dff1ff1ff5315ff9b9bff31111ffd",
  "dddf1f1f1fb33f3f777f7f11133fbf9d9f91f11f51f11f11f1ff15111fffd7ff57d55f1111bf99999f1ff1",
  "5f53171fffffff311f3fffffff111fffb33f3fffffff311f3fff9fbf99ffbf111f3f55ffff373f3fffdf7f",
  "57ff7fffffff9bffbf1fff7f531f3g109/bbfbff33f3fffdfdff33ffffb3ffff77ffff11f1ff7ff5ff91f1",
  "ff11f1ff33f3ff15f1fffff7fff7f5ff11f1ff99f9ffffffffdbfdffdfdddf33111fffffff131f1fb3377f",
  "777f7f13111f3f13ff93f11f13151f13f3ff1f111fffd75ffffffff3319fffffff3ff33f5315ff9ff9df3f",
  "115fffffff1f1f5fff377f7f7fff1f515f3f115ffff37f3f337f5ff5ff5f555fffffdf5fd55f1f11df9f99",
  "dffff57f5f15dfbffbbf33333fffffff333f3fb3373fffffff33333f3f333fb3f33f33373f33f3ff37733f",
  "ffffff77f77f33333fbbbbbf7ff77ffbbfbg109/dfdfdff75f5fffdfdf577f5fffffff777f7f575fffffff",
  "ffd7ff5f575fff57ffff575f7fffdf5f5fdf5f575f5fffdfdf5fff5ff75fdf9999bff311fffdfddf351g15",
  "/11311f3f111f91f11f11111f11f1ff3f333fffdfdf57d57fbbbbbfffffff3ff33f57151g109/d9f9bf73b",
  "33ffdddfffffffff3f73fffffff71f13f7f913fd1f13f73b3bf53f1ff55933fffd77fffffff51913ff9d9f",
  "fffffff5fb53fffb99f3f935fffffff159f1fb7f73fffffff35d11f7fd55f95f11fffffff15f1ff15911ff",
  "fd75f57d55f1591ff9d999f1ff11f57979fffffff3f373fffffffbfbfbfbf3f3fffffff3f373fbfbfbfbff",
  "73fff373f3ff7ff3f373ffff77f7ff77f3ff7ffffbfbf3fff7f7ff73f9ddb9f35f33ffddfdg19/57575f3f",
  "331f95f3ff3f131f1ff3fff5131fffd75fffffff155f9f9d9b9f1ff31g115/99b99f31119ffddddf111fdf",
  "b337bf777fff1113ff7f119fb1f1ff11119fffffff5711bfffd7dfffffff1131bf9999ff1ff19f53159f99",
  "999ff5911fffffff139f1fb3b73fffffff11911f3f959f91f11f11b17f11f1ff15911fffd75ff7f75f1591",
  "9fb99f9f1ff11f53951fb99f9ffffffffddddf119f1fb3bf3fffffff11993fffffff91f91fffffff11f9ff",
  "5fdd5fffdf5f77ff7f13991ffffddf1ff91f539d1f99bd9f31351ffdfddf113f1fb3377f77ff7f99bd9f3f",
  "371f95f51f1f371f1ff5ff15351ffff75f57f55fffffff99bd9f3ff55fffffff99999f31511fffffff111f",
  "1ff3373fffffff11511f3f119fd5f57f3333bf11f1ff15111ffff77f57d55ff5111f99999f1ff11f5f551f",
  "ddg11/dfdfff7fffff7f7ff77ffff55f5ff7ff5ffd5f5ff75f5ff55f5ff55f5fffff7ff57f7fffffffffdf",
  "dff5ff5ff57f5ff9b999f33131fffffff135f1fbbbfff777f7f13111f3f131f93f11f131f1f33f1ff571f1",
  "fffd75fffffff13131g10/33f53f51fffffffb9999ffdfddf311f1fb3f73fffffff3111ffbf999ff1f11f3",
  "1111ffff1ff35111ffff75f77d55fffffffb99b9f3ff31f7f151fdfdddf77555fffffffdddffff77f7f777",
  "f7f55557f7ff5ffddfddf55555f75f7ff55555fffd75f57d57f55557ffddddfffffff57f55f9f99ff311ff",
  "fffffff111fffffffff777fffffffff3f11ff9ff1ff1111ff5ff5ff1511ffffd7ff57d5ff11f1ff9999ff1",
  "fffff5755ff"]

/-- Packed bitset 46 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask46 : Nat := sunMask% [
  "fbbbbf7bb7ffffffff3fff3ffff7g14/3ff3bfbffb3fbbbbff3ff7g11/77ffff77fbfb37fffbfbf3ff3fff",
  "fffffbf999fb99ddfffffdff9ff9ffbbfbg13/bff99fdff99g27/dfdfbfbbffff9f9fffffffffdddffdddg",
  "10/dfdffd7fdfffffff7g11/7ffffffff5dfffffff7df5g10/dfffffdfffff7dg17/ddfffffffbfddffffd",
  "fff9fbg21/bff9ffdffdff9f9g27/9f99ffdf9fff9ff9ffffdffffbfbff3ff7ffffffff3ffffffbffff7g1",
  "7/bff3ff7bf3ff3ff3g11/7ffffffff3ffffffbfbff3ff3ff7ff7ffffffff7b7g39/9fffff1fffff5dg28/",
  "dfffff5fffffdfdg219/dfdfdf3f1f3fffffff1f3f1fffff7f7g17/9fffff9f1fff1g25/7g24/9dfff377f",
  "ffffffff3fffffb77g16/17fffffffff33fffff7g12/dfffd55ffff1dfff99dffff5ffffdddg219/dfdfff",
  "5f5fffffff7f7f7fffffff7g17/dfffff5f5fff5g13/df5fffdf5f5f5f5fffdfdf5fffffffdfdfbfbdbfff",
  "35ffffffdf3f3g21/3ff51ffff51f1fb7ff3ff7g12/dffff5ffbfffbfffffff3ff7ff5f755g109/dbffbf7",
  "bb73ffddg10/bff3g13/7ff1bfdff17f7bb3fffff9g10/d7ffffffff5f9fbff9dfffffffff5ff57fffffff",
  "ff97dfffffffffbf9fffffbg22/99ffffffffdf5g10/df7fffd55ffffffffdb99ffff1ffffd7dfffffffff",
  "bfbfffffffbfbfffffbg15/bfffbfbfffbfffbfffbg23/bg23/9dff9fbdf7fffdffdg28/b1f9ff3ff3ff3f",
  "ffff3g11/75fffffff7fffdfddffff3ff7g224/bbbffffd955fffffffdffffffbb77g13/3ff5df9ff55f19",
  "b7ff1df5g11/7dfffff5fbfbffff9bfdffff5ff5fdd7ffdffdffffffffdffdfbbff9ffbffbg32/dg22/bff",
  "b9fffffdfbffbffffffdffbffbf3b373ffdffff3b3f3fffbfff7fff7fffffff7ff77f9ff73fffb7ff1g14/",
  "77ffff7g10/bfff3ff7fffffffffd9d9ff9551ffffffff9fffffb373g16/59ffff57fff3ffffdfdg11/7ff",
  "ffd55fff151fff9f9ffff7ffff75g116/bf9f9g11/dg23/9fffff9f9fbfffbg13/dfdfffffffdfbg15/dff",
  "ddg19/7f7f7ffff7g24/7f7f7g18/77g19/7ff7ffff777fdffffffff5dg17/7g16/5ffdffddfffd7fffdf7",
  "g10/d7ffffdfffdf7ffffddddfffffffdff57f9ff9ff39g10/dg29/9ff3ffffffff5ff5g11/7ffffffff9f",
  "f9ffdbfdff1g11/"]

/-- Packed bitset 47 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask47 : Nat := sunMask% [
  "ffffff7bg14/3g19/7fffbfffff3g29/7fffff7g26/9ffdffffffffdff9ffbffbg19/dff99g27/dfdfffbb",
  "ffffbf9fffffffffdfdffdg14/dffdffdg19/7fffffffffdg27/dfffff7g19/dg19/dg29/dffdffdg35/df",
  "ffffdffdg33/bg25/bg39/bfbg20/7bg40/dfffff5fffffddg34/5fffffdfdg241/3g63/7g77/77fffff7g",
  "16/d5fffff9fffffdg10/dg223/dfffff7g19/7g17/dfffffdfdfffdg19/df5f5f5f5fffffff5fffffffdf",
  "dffffdg38/7fff1ffff73f5ff7g23/5ffffffbg10/7ffdfffdg109/dffffffbff3ffdg11/bffbg13/7fffb",
  "fdff17g10/dg20/5f9fbff9dfffffffff5fff7g11/dg11/9g28/b9ffffffffdf7g16/d75ffffffffdbb9ff",
  "fffffffdfdg11/bg41/bg55/dfffdg11/dg29/1fdff3ff7ffffffff7g26/dfffff7ff7g231/dff5fffffff",
  "dffffffff7g14/7fffffdffddf7ff7ffddf5g18/dfffbffff9bfdffff5ff5fdg16/dffdffbg41/dg25/bbf",
  "ffffdg11/dfffffff7bffbffdfffffbffbfffffff7g11/7fffffdff7bffff7ffdg35/7ff7fffffffffdfff",
  "ff9ff9ffffffffbfffffbffbg17/9ffff77fff7g23/d75fff1f1fff9f9g131/bg35/bfffffbg33/bg129/d",
  "fffffffffdg45/d7fffdf7g16/dfffdffffffddfdg13/dffdff79g10/dg29/dffbg32/dffbffdbfdff5g11",
  "/"]

/-- Packed bitset 48 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask48 : Nat := sunMask% [
  "fbffbf7g11/3fff3g19/3fffffbfff3fffffff7g21/7fbfff7fffffbfbg13/bfdfb9fddffffffff9ffdffb",
  "g19/bffdffddg29/dg21/dfdffffdg15/dg22/7ffffffffdg28/dffffffdg26/bffdffffffff9g29/dffdf",
  "fdg35/df9fff9ffdg11/bg47/3fffff7g17/7g15/bfbg75/dg42/dg237/bfff3g112/7g18/7fffffffff77",
  "g24/7ffffbg16/dg223/dg43/dfffffdfdfffdg13/dfffffdf5fdfdf5fffffffdfffffffdfdffffdbg11/d",
  "f3g23/3fff3ffff73f5ff7ffbg15/dfffffffbfffbfffffff3fffffffffdg109/dg41/7fffffdff57f7ff7",
  "g26/5fdffffddfffffffff5fff7g11/dg11/9g29/9ffffffffdg12/dfffffdfdffffffffdg12/dfdg11/bf",
  "ffffffbg29/bfffbfffffffbg23/bg23/9dff9ffdfffffdffdg28/bbf9ffbg24/dg11/dfddg239/dffdfff",
  "ffffdg23/7g11/5df7fffdg13/7ffffff5fffbfffffffdfffffff5fff7g20/bfffffbffbg32/dg22/bffbb",
  "fffffffbg17/3bffbffdffff3bff3g19/7fff7fbg11/1g15/7g19/3g233/bfffbg49/bg74/7g28/7g18/7g",
  "32/dfffffffffdg45/d7fffdg12/d7ffffdfffdffffffddfdg11/7f9fffff39g10/dg29/9ffbg23/7fffff",
  "fff9ff9fffbffff1g11/"]

/-- Packed bitset 49 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask49 : Nat := sunMask% [
  "g110/bffffbbg10/bg139/7g65/dg41/dg35/9g11/9fffffffffbfbfffff7g41/3fffff7fffff3g29/bfff",
  "ffbg16/7g52/dg42/dg227/3g102/dffffbg17/b7g28/77fffff7g17/dfffff9g11/dffffdg227/7g47/5g",
  "23/dfffffdg17/dffffffdg47/5g11/7g153/bg11/dg37/1g11/bg22/9ffffddg23/9g52/dg18/dg10/dg1",
  "2/dg11/bg150/bg11/bg261/bffffff97g15/bb7g29/7fffdf7g22/bffffdg35/bg67/bg11/bg16/3ffffd",
  "fffffbffffffbg65/bg239/9g77/bg77/7g47/7g12/7g41/dfffff7fffff7g47/9fffbg43/bg11/dg23/9f",
  "ffbfdg14/"]

/-- Packed bitset 50 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask50 : Nat := sunMask% [
  "g52/7ffbbbfffff7g18/7fffbb7fffbffffff7g24/dff9fffffbbg25/dg29/dfffffffffbfdg29/dffdg32",
  "/dffffffffdf7g131/9g11/dg63/bg113/dg42/dg221/dfdg17/7fffff7g27/9g54/dg23/7g28/33fffff7",
  "g17/dfffff9g16/dg221/dfdg51/5g25/dfffdfdfffffdfffffffffdffffffdg42/7fffff7fffb7g41/7ff",
  "ff757g122/dg14/7g23/7g10/bg22/9ffff9dg12/57g53/dffffffffdf7g27/dg12/d7g58/bg55/dg11/dg",
  "46/bg24/dg261/b77g26/bb7fffdf7g18/dfffbffff9bfdffff7ffffdf7ffdffdg14/bg41/dg25/bg33/df",
  "ffffbffffffbg29/b7g34/bffffff7g310/bg18/dg162/dffff7fffdf7g27/dfddg10/5fffffdg83/9ffff",
  "fdg14/"]

/-- Packed bitset 51 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask51 : Nat := sunMask% [
  "fbbbff7ff7ffffffffbbg22/3ff3ffbbg10/7bf3g11/7ffffffffbffbffffbfff3ffbff7bffffbdbdffb99",
  "dfffffffff9fffffbbg17/bbffd9f9fffddg45/db9fffdffdfffdd7g20/7g11/7ff7ffddf5ffffffff7dfd",
  "g10/d7ffffdfff5ffdg14/5fffffbfffff3fdfffffffffbf5fffff7g15/3f7g11/7fff7g13/dg17/9fff3f",
  "ffffffbfffffffff3b37ffffffffbfffffbfbg21/bbf3fffff7ff3ff3g11/7g11/bfffbfbff3ffbg16/5g1",
  "1/dg83/9g111/bbfbff7ff7fffdffffbbffffbbffff7g11/7ff7ffdbf1fffdf7ff3bf3g17/dff1ff9ffddf",
  "9ffffffffdbg10/bf37ffffffffbf7fffbfbg15/bfb3fffff7g44/bffbffffffffdfffffff3g11/7fffffb",
  "fff7g11/7g13/7fff5g23/7f9g15/df9ffffffbg15/b7fffff77g16/33fffff7ffff77fffff3g27/bbbg12",
  "2/dg19/7g27/dfffffff5fffdg13/dfffffdfffdfdfffffffffdfffffffdffffff9g14/bg29/bff1fffff7",
  "ffbff3g20/bffbffffffff3ffbg116/dffdfffff7g32/7ff7ffddf5ffffffff5g23/5fdffffddfffffffff",
  "5g11/bg11/bfdg27/9dg10/5dg12/dfffffdfff1f9fffddffff1fffff5f9g11/bfffffffffbfffffbfbg15",
  "/bg17/bg23/bfffffffbfffbg11/9dfffffdfffffdg28/bfbbff9dfbffffffff9ffbg10/dg15/dd9bfffff",
  "bg119/dfffff7g10/5fffff77g16/77g10/57g34/dg22/d97ffffffffdfdg21/7ff7fffffffffdf7ffd9f3",
  "g11/7ffffffff5f9bffffffff7fffff5bg22/9bffffbbg34/5bf9g20/1ff9ffffffff3ffbfffbg10/3b3ff",
  "fffffffbfffffbfbg15/7fffffbg11/3g31/bfff7g229/bbffbf9g17/bg15/bfbg11/dfffbg13/dfffffff",
  "ff9f9g12/bffdg12/99ffffdfffff9dffffbg18/bbfff9fbfffd57fffff3g11/7ffffdg10/9fbg10/dfffd",
  "ffdfffff7g38/ddfdfffd57fffdf7g10/d7ffffddffdffffffddfffffffffdfffff9fffff39dfffffffffd",
  "g25/b3ff9ffbffffffff5ff5g10/d7ffffffff9ff9ffdbb9ff1g11/"]

/-- Packed bitset 52 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask52 : Nat := sunMask% [
  "g108/bfbfffb9bg10/dg28/d9g52/dg121/dg47/7g35/dg66/3g23/7g23/bg16/dg95/dg112/bfbg47/1ff",
  "fffffffbg19/dfffff9fffff9g59/bg62/dfffffffbg47/7fffdg25/9g15/dfdg267/dfffffff5fffdg13/",
  "dfffffdfffdfdfffffffffdfffffffdffffff9g47/1fffff7ffbg23/bffbg128/dg47/ddf5ffffffffdg23",
  "/dfdffffddfffffffffdg54/dg11/dg12/dfffffdg10/dg12/dg27/bg35/bg23/bg23/9dfffffdfffffdg2",
  "8/bfffffddg10/9g29/ddg127/dg23/7g28/77g57/d9fffffffffdg36/df7fff9g13/7g10/bbg14/dg29/b",
  "g36/bg22/bff9ffffffffbffbg14/bbg16/bg23/bg11/bg269/bg35/bg17/bg23/bg30/99ffffdfffffdg2",
  "5/bfffffffffd5g18/7g15/9fbg10/dfffdffdg45/dfdffffd7fffdg12/d7ffffffffdffffffdg16/9ffff",
  "fb9dfffffffffdg29/9ffbffffffffdg13/d7ffffffff9ff9fffbffff9g11/"]

/-- Packed bitset 53 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask53 : Nat := sunMask% [
  "g114/b9g41/bfffffdg46/dfffffdffdfffddg42/7fffffffffdg18/dfffdffdg14/dg13/dg47/7g35/dg4",
  "1/bg21/bg11/bg55/dg95/dg111/bbfbfffffffffdg10/bg24/bf3fffdffffbbg22/9ff9ffdff9ffffffff",
  "dbg49/bg62/dg25/bg29/7fffdg25/9g17/9g219/dg55/7g27/dg11/dg14/9g47/3g32/bffbg128/dffdg4",
  "7/7ffffffffdg30/ddfffffffffdg11/bg54/dg18/dg10/dg12/bg27/bg17/bg17/bg23/bg30/dg34/bg17",
  "/bg29/dd9g126/dg52/77g57/d9g48/7fff9g22/df9bg14/dbg64/dbg25/9g15/bg12/bg17/bg65/bg273/",
  "bg13/dfffbg23/9fdg28/99g36/bfffbfbfffd5g34/9fbg10/dfffdg54/dd7fffdg19/dg20/dfffffdffff",
  "fb9dg36/bffbffbffffffffdg23/9ff9fffbbbffdg11/"]

/-- Packed bitset 54 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask54 : Nat := sunMask% [
  "g114/bbg95/bg13/7g41/7g64/dg35/7g11/7g57/bg17/bfbg24/7fffff7g38/bffbg16/5g95/9g120/7g3",
  "5/7fffff7fffdf7fffbg25/9fffffbg58/bg63/dfffffff7g17/bg29/7fffdg25/9g17/9ffffffbg22/77g",
  "16/37fffff7fffff7g214/7g27/dg11/dg14/9g44/bff7g164/dffffffff7g35/7g14/dg30/ddfffffffff",
  "dg11/bg41/bg11/ddg22/9fbfffffffffbfffffffbg27/bg17/bg17/bg23/bg11/bg53/bg17/9g29/ddg12",
  "7/dfffff7g35/7g10/77g34/dg23/97g35/7g11/7fffbg24/bbg15/bg65/bg41/bg12/3g83/bg234/bg52/",
  "dfffbg23/dfdg12/bg15/b9ffffdg30/bg10/d57g33/9g12/dfffdffffffff7g92/dfffffdg44/3g14/dg2",
  "3/9ff9fffbfbff9g11/"]

/-- Packed bitset 55 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask55 : Nat := sunMask% [
  "g115/bg109/7g41/7g190/bg24/3fffff7fffff3g29/bfffffbg16/7g95/dg227/3g107/3g17/bg29/7g29",
  "/9g17/dffffffbg41/3fffff7ffff77g33/bbbg178/5g23/dfffffdg17/dffffffdg47/5g11/7g161/7g35",
  "/7fffdf5g34/dffffddg64/dg11/dg18/dg10/dg12/dg11/bg17/bg94/dg35/dg41/dg127/dfffff7g35/7",
  "g10/77g58/97g35/7g11/7fff9f3g22/bbg81/bg25/9g27/b3g17/bg65/bg239/9g77/bg34/dg35/dfffff",
  "d5ffffff7g27/dg12/dg12/7g41/dffff77fffff7g95/bg11/5g23/9fffbfdg14/"]

/-- Packed bitset 56 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask56 : Nat := sunMask% [
  "g224/77g41/7g11/7g45/9g53/9fffffdg23/9fffffbg11/bg13/5g16/bg24/5fffff3fffff1g29/9fffff",
  "9fffff7g10/3g47/5g47/1g120/3g41/5fffbfbfffff3g23/9fffffbg22/3g35/3g40/bg30/1g17/bg29/7",
  "g29/9g17/1ffffffbg22/77g16/3ffffff7fffb77g214/5g23/dfffffdg17/5ffffffdg11/dg35/5g11/7g",
  "40/ddg111/dg13/dg33/dg35/ddffffdddg11/5g10/dg77/bg17/9g11/bg17/7g17/bffffff7ffff77g63/",
  "dg35/dg35/dfffffdg127/dfffff5g45/d77g27/dfdfffddffffffdffff55fff9fbffff93g15/bb7g16/bg",
  "10/bf3g28/bbg15/bg30/bg36/9g23/dg15/bg12/3g16/b3g64/bbg136/dg37/5fffffffffdf5g27/dffff",
  "fffdg10/b9g52/dg29/9g12/bfffffdg10/9ffffdg11/bg18/bffffdf7fffd57fffff7g27/9dg11/57g11/",
  "7g16/7g24/dffff7ffffff7g23/dg17/5fffff9g47/dg11/5g21/df9fffffdg11/dff"]

/-- Packed bitset 57 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask57 : Nat := sunMask% [
  "g224/77g99/9g53/9fffffdg23/bfffffbg25/7g16/bg30/3fffff3g29/bfffffbg16/3g95/5g335/bg47/",
  "7g29/9g17/5ffffffbg40/7g10/b77g214/5g23/dfffffdg17/dffffffdg59/7g41/dg159/dg36/dffffdd",
  "g12/5g106/dg11/bg17/7g29/77g375/9fbffff93g15/bf7g27/bf3g28/bbg107/dg28/3g17/bg64/bbg31",
  "7/bg18/dg10/dffffdg41/d57g33/ddg11/57g11/7g16/7g36/7g41/7fffff9g59/5g23/9fffffdg14/"]

/-- Packed bitset 58 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask58 : Nat := sunMask% [
  "g224/77g41/7g57/dg53/dfffffdg72/bg24/7fffff3fffff3g29/bfffffbg16/3g95/dg120/7g41/7g11/",
  "3g23/dfffffbg130/3g17/bg29/7g47/9ffffffbg22/77g16/7ffffff7fffb77g269/dg47/7g11/7g243/d",
  "dg119/bg202/dg127/dfffff7g45/d77g34/dg11/dg11/97g45/bf3g45/bg107/bg12/3g16/bg65/bg234/",
  "bbg52/dg42/bg16/9ffffdg11/bg29/d57fffff7g27/9g12/dg29/7g36/7g47/9g59/5g23/dfffffdg14/"]

/-- Packed bitset 59 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask59 : Nat := sunMask% [
  "g224/77g153/dfffffdg72/bg36/3g29/bfffffbfffff7g10/bg95/7g263/7g71/9g17/bg77/7ffffffbg2",
  "2/77g16/7g10/bg271/dg59/7g41/dg202/ddg11/5g88/bg354/7g95/7fff9fbffff97g45/bg30/bbg83/d",
  "g23/dg28/3g16/bg65/bg137/dg47/df5g46/b9g82/bg12/bfffffdg10/9ffffdg11/bg29/ddffffff7g27",
  "/9dg11/7g29/7g36/7g23/dg17/7fffff9g59/5g23/9fffffdg11/dff"]

/-- Packed bitset 60 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask60 : Nat := sunMask% [
  "g224/77g53/7g45/9g59/dg29/bg25/7g16/bg36/7g52/7g95/dg335/dg95/dffffffbg40/7g282/dg59/7",
  "g40/ddg202/ddg11/dg10/dg532/9fbffffd7g15/bb7g27/bg78/bg89/7g16/b7g64/bbg336/dg221/9g59",
  "/dg29/dg11/dff"]

/-- Packed bitset 61 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask61 : Nat := sunMask% [
  "g248/7g28/7f7g15/7g23/7fffff9fffffff5fffffdfff3fffffbf7g27/1fffff5f1fff5f5g15/1f1fff9f",
  "dfffffdfff7fffffb9fffff35fffdg12/bg28/1f7fff7f5fff55g10/7dffff3fffffffdfffffdfff7d7g10",
  "/3g10/1g41/5fffff77f7g20/bg11/75g223/dfffbg13/7fffffffff7g19/5fffbg47/7ffffffdffff9dg1",
  "7/7ffff7g23/33fffff7g16/ddfffff9g16/55fffffbg15/3ff7ffbbg17/7f7fffff7ff337g21/7g138/df",
  "dg51/dg23/dfdfffdg17/dfffffddg40/7f7fffff7g10/5g35/77fff55g111/bg23/7ff7g23/7ffbbbffff",
  "fbfff7d77g15/9ffffbd9g11/5ffffb9dfff97dg35/7fffffdffffffff5f5fff5d55fffffffffddg17/55f",
  "f7d7g10/bg43/7fff37g10/77g12/7ffff7g12/7g10/bdg11/dg40/bfffffbffffffdg17/dffffbffffffd",
  "g224/b9bdfff97dffffffff3ff7ff3b77g26/3b3fffdf3ffffdf5g15/bbfff99fdffff77ff7dffff99g16/",
  "9ffffffbg34/dffffffddg15/b99g11/dfffffffffbbfffff35dffdfddffbff7ffb3f7g27/b7fffffffffd",
  "f55g10/dfffffffffbbffffff55ffffffffddfdffffddffffffffdffffff7f7g15/7fffffff7fff7g11/55",
  "5fffffffffddffffd55fffdfdffff55fff55g118/9g77/bg18/dg114/dffffddg41/dg16/ddg16/dfffffd",
  "dg10/dfffff9g15/7g35/dfffffffdfff5fdg15/df9fffdfdfffffffff7fdff"]

/-- Packed bitset 62 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask62 : Nat := sunMask% [
  "g277/7g17/7g29/9g17/bfffffbg35/dfffffdg17/bfffff9g17/bbg23/bg28/bg29/bg83/5fffff77g259",
  "/dg17/7g29/7fffbg107/3g269/dg53/dg25/dfffdg23/dg43/7fffff7g47/7g116/bg26/7g23/7g17/7g1",
  "5/9ffffbdg17/bg49/dffffffff5fffff5ff5g89/7fff3g11/7g13/7g41/dg53/dg17/dg11/dg242/7ffff",
  "f7bf7g26/7bffffdffffffffdg15/bffffd9fdg14/ddg16/bffffffbg34/dg23/b9g22/bbg10/dffdffbff",
  "7fffbg29/bg10/dff5g21/bfffffff5ffffffffdffdg14/dffffffff7g23/7g17/5g15/df5fffdfdfffffd",
  "g201/bg181/dg17/dg23/dg80/7g40/"]

/-- Packed bitset 63 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask63 : Nat := sunMask% [
  "g279/7g45/9g53/9fffffdg23/bfbfff9fffffffdfffffffffbg24/bg28/bf7fffff7g21/bg19/7g63/dg2",
  "9/bg12/dg354/7g28/7bfffff7g23/bg16/57fffffbg51/b7g215/dg23/dfffffdg17/dffffffdg59/7g40",
  "/75g111/bg53/bfbfffffbg22/9fffffd9g11/5g65/5g17/dg17/dffffd7g58/77g375/bfbg21/bb7g27/b",
  "f3fffff3g22/bbg16/dg90/dg46/bg65/bg317/bg18/dg215/dfffffbg83/bg20/"]

/-- Packed bitset 64 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask64 : Nat := sunMask% [
  "g325/9fffffff5fffffffffbfffffbf7g33/df1fffdfdg21/bfdg15/bfffffff5fffdg12/bg28/9fffffff",
  "5g21/bfffffffdg22/7g10/bg48/7g22/bg367/7g35/7g23/bg23/bg15/bg252/dg23/dfffffdg24/dg59/",
  "7g41/dg173/bg22/9fffffd9g22/d7g53/7g17/dg94/77g17/7g352/d7g16/b7g29/3g28/bbg21/dg17/bf",
  "fffffbg42/dg17/dg28/7g10/bfffffb3g64/bbg239/dg77/bg18/dg179/dg17/dg17/dfffffbg83/bg20/"]

/-- Packed bitset 65 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask65 : Nat := sunMask% [
  "g248/7g28/7g17/7g47/bfffffbg35/dfffffdg23/9g29/dg12/bg28/1g11/5g11/7fffff3g41/9g41/5ff",
  "fff7g288/7g23/bg83/7g23/bg130/7g192/dg29/dg323/9ffffbdg82/7g497/7bg28/7bg34/d9g34/bfff",
  "fffbg94/dfffffbffffffbg29/bg35/bg317/bg304/7g40/"]

/-- Packed bitset 66 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask66 : Nat := sunMask% [
  "f30f04f33f1ffffffff3ff06f76f66ff4f54fbff0df3ff0cff4f0cf30f44f71f35f7fff4ff1f15f74f44f3",
  "0f44f30f44ff0f14fb1f04f76f66f55f55f54f44f5ff4ff76f66ff6f44f5ff45f5ff4dff4f44ffffffffcf",
  "edf76f66ff7f57f54f44f54f44f54f44ff4f5cfffffff14fa8fffffff50f80f1ff80f32fa6ff6fc0f1ff81",
  "f1ff88ff5f80f32fe2f50fb0ff4fc4ff1f95f11fb1ff0f82g13/31f80f9fff9f9ff99fdff99f9ff99fbffb",
  "fffffdff9ff99fbffbbffff9df9ffd9fdffbffdffddffff9dffff99f9ffddf9ff99ffff9fffffddf99fb9f",
  "99f9ffd9f99f9ff99fbbfbfffdfd9f9ff99g10/bbf99fddff9fb9fddfddff9f9df99f99f9df99fbbfbbff9",
  "f9fffdfddfb1ff3f73ff3f51ff3g14/5ff1f1fff1f1fff9ff5ff3f5fff1f51ff1f55ff5ff3ff7fbdff9f11",
  "ff1f51ff1ff5ffdf35ff9f1ffa1f3ff33f7ff22f5ff6cf7fff6ffff60f9ff3ff9ffa8ffff20f1ff60f5ff2",
  "0f5ff66ffffbff9ff31f3ff22f3ff22ffffbffbffb8f98ff9fbffffff8ff9f9fff9fbafffffcff9f9fff9f",
  "9fff9ffcffbf98ff9fd8ff9fdcffdff9ffdf98ff9f98ff9f9aff9ff8ff9fb9ff9f14f0ff55f5dff0ffcf1f",
  "f08fb3f2eff4f4ff1ff09f1ff88ffff2cf10f48f50f28f54f4eff1f1df90f08f56fccf10f08ffcf1ffffff",
  "fff0ff0ff3ff3ff0ff0fffff0ff6fffff4ff4fffff3fffff8ff4fffff0ff0ff0ff0ff5ff5ff1fffff0ff4f",
  "f2ff0ff4ff4ff0ff0ff5ff0fd8f98f11f11fd0f01f1ff00f33f27ff4f40f3ff23f5ff4cff4f00fffffff51",
  "f31f54f44ff3f37f1ff00fffffff98f02ff2f32ff5f44g10/99ffff0bffff0dffffbfffff4dffff1fffff8",
  "9ffff09ffff49ffff29ffff4dffff9dffff29ffff0fffff09g10/09f10f0ff13f31fffffff1fff1fbafaef",
  "f6f62f9ffc9f1fff8ff4f68ff0f48f54f64f54f46ff3f37f10f00f10f09f56f44ff0ff0ff9f9ff30f00fff",
  "ffff70ff0f3ff18f32f26ff6ff0f3ff01f3ff09ff5f00f30f40ff9ff9ff4f4fff5f15f30f80f3ff80f74f4",
  "6ff0f10f71f33fdeffcfddffdffcffcfdffffffeffeffcffcfdfffdfdfffcffdffdffcffcfdcffcffeffef",
  "ffffffdcffcffffffffeffeffcffcffdffcf90f21f91f39fd4f3fffff21fb2f26ff4f60f9ff21f9ff28ff4",
  "f60ffffffff0f28fd4f64ff1fb5f90ff0f92f20f91f20ff5f74fb1f24f92f00f11f11f72ff2f1ff00fbafa",
  "eff4f4ff1ff05f1ff18ff5f91f10ff0f50f21f54f44ff1f35f32f22f10f00f12f80ff8f98f31ff1f10f00f",
  "11f11f52f04f1ff00f3ff26ffff4ff3ff21ffffffff4f08f10ff0f50f60f54f44ff1f15f10f04f14f00fff",
  "fffff9f99fffffff18f08f19f19fd8f88f1ff0bg13/1ff09f1ff18ffcf2af18f4aff8f28f5cf4cffff5df3",
  "8ffaf18f88f18f28ff8f18fffffffddfcef99f99fd9f88fffffffbbfbfffcfc8f9ff8bfdff88ffefaaf9bf",
  "f9fd8fa8fdcfccffdfddf98fa8fdcfccf98ff9ff8f98fbff8ef54fc4f55fd5f54fcffffff4ff7ff7ff6fc4",
  "f5ffc5f5ffccff6ff6f54fdcf76ff6f54fc5ff5ff5f54fc4f54fc5f54ff5ff4fd4fffffff30f00f11f11ff",
  "2f6af1ff11f73f37fffffff1ffc1f3ff89ff4f00f33f66fd0f20ffcfceff1f1fffffffff2f20f10f00ff1f",
  "94f31f40f10f00f11f11f54f00f3ff11ff6f66ff4f40f9ff01f9ff08ff4f00f9afc8f54f64ff4f44ff7f37",
  "f10f00f11f31ff0f02ff1f10f71f00f32f2ff13f11f59f9ff3ff2ff32f66fffff0f3fff1f1ff88ff5f00ff",
  "8f40f50f20f54f45ff1f35f10f0ff10f20f11f20ff0f12f31f14f18f24f9df9ffffffff1ff04f3af26ffff",
  "fff1ff05f1ff0dffef04f39f55f5cf64ffcf44ff9ff5ff8ff4ff8f05ff8f04ff8ff4f3dff6g110/2f22ff1",
  "f13ff8fffffff10ffef6effcfc9ffff01ffff08ff4f02ffff5fff0f21ff6f66ff9f1fff2f22ff2f00ff0f0",
  "0ff0f10ff1f04g109/10ff0f11ff1f50ff4f1fff8f32fffff7ff1f1fff1f1fff8ff4ff0f90ff2f50ff0f54",
  "ff4ff1ffdf10ff8f18ff0f50ff2ff9ff0f3dff0f9ff1ff1ff11f7ff12fffff8f7ff76ffff58f1ff11ffff9",
  "cffff11f1ff50fffffff5ffd4ffff1df1ff10f1ff90f1ff10ffff1ff7ff10"]

/-- Packed bitset 67 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask67 : Nat := sunMask% [
  "f30f04f33f1ffffffff3ff06f76f66ff4f54f3ff05f3ff0cff4f04f30f44f71f35f7fff4ff1f15f74f44f3",
  "0f04f30f04ff0f14f31f04f76f66f55f55f54f44f5ff4ff76f66ff6f44f5ff45f5ff4dff4f44ffffffffcf",
  "edf76f66ff7f57f54f44f54f44f54f44ff4f54fffffff10fa0fffffff50f80f1ff80f32fa6ff6fc0f1ff81",
  "f1ff88ff5f80f32fe2f50fb0ff4fc4ff1f95f11fb1ff0f82g13/31f80f9fff9f9ff99fdff99f9ff99fbffb",
  "fffffdff9ff99fbffbbffff99f9ffd9fdffbffdffddffff9dffff99f9ff99f9ff99ffff9fffffddf99fb9f",
  "99f9ffd9f99f9ff99fbbfbfffdfd9f9ff99g10/bbf99fd9ff9fb9fddfddff9f9df99f99f99f99fbbfbbff9",
  "f9fffdfddf11ff3f33ff3f51ff3g14/5ff1f1fff1f1fff9ff5ff3f1fff1f51ff1f55ff5ff3ff7fb9ff9f11",
  "ff1f11ff1ff5ff5f31ff1f1ff21f3ff33f7ff22f5ff64f7fff6ffff60f1ff3ff9ffa8ffff20f1ff60f5ff2",
  "0f5ff66ffff37f1ff31f3ff22f3ff22ffffbffbffb8f98ff9fbbffbff8ff9f9fff9fbafffffcff9f9fff9f",
  "9fff9ffcffbf98ff9fd8ff9fdcffdff9ffdf98ff9f98ff9f9aff9ff8ff9fb9ff9f10f0ff55f5dff0ff8f1f",
  "f08f33f2eff4f4ff1ff09f1ff08ffff28f10f48f50f28f54f4eff1f1df10f08f56f4cf10f08ff0f1ffffff",
  "fff0ff0ff3ff3ff0ff0fffff0ff6fffff4ff0fffff3fffff8ff4fffff0ff0ff0ff0ff5ff5ff1fffff0ff0f",
  "f2ff0ff4ff4ff0ff0ff1ff0f98f98f11f11f50f01f1ff00f33f27ff4f40f3ff23f5ff4cff4f00fffffff51",
  "f31f54f44ff3f37f1ff00fffffff10f02ff2f32f75f44g10/99ffff0bffff09ffffbfffff4dffff1fffff8",
  "9ffff09ffff49ffff29ffff4dffff9dffff29ffff0bffff09g10/09f10f0ff13f31fffffff1fff1fbafaef",
  "f6f62f9ff89f1fff8ff4f20ff0f40f54f64f54f46ff3f37f10f00f10f01f56f44ff0ff0fb9f9ff30f00fff",
  "ffff70ff0f3ff10f32f26ff6ff0f3ff01f3ff09ff5f00f30f40ff9fb9f74f4fff1f15f30f00f3ff00f74f4",
  "6ff0f10f31f33fdeffcfddffdffcffcfdffffffeffeffcffcfdfffdfdfffcffdffdffcffcfdcffcffeffef",
  "ffffffdcffcffffffffeffeffcffcffdffcf90f21f91f31fd0f3fffff21fb2f26ff4f60f9ff21f9ff28ff4",
  "f20ffffffff0f20fd4f64ff1f35f90ff0f92f20f91f20ff5f74fb1f20f12f00f11f11f72ff2f1ff00fbafa",
  "eff4f4ff1ff01f1ff18ff5f11f10ff0f50f21f54f44ff1f35f32f22f10f00f12f00ff8f98f31ff1f10f00f",
  "11f11f52f00f1ff00f3ff26ffff4ff1ff21ffffffff4f00f10ff0f50f20f54f44ff1f15f10f00f10f00fff",
  "fffff9f99fffffff18f08f19f19fd8f88f1ff0bg13/1ff09f1ff18ffcf2af18f4aff8f28f5cf4cffff5df3",
  "8ffaf18f08f18f28ff8f18fffffffddfcef99f99fd9f88fffffffbbfbfffcfc8f9ff8bf9ff88ffefaaf9bf",
  "f9fd8fa8fdcfccffdfddf98fa8fdcfccf98ff9ff8f98fbff8af54fc4f55fd5f54fcffffff4ff7ff7ff6fc4",
  "f5ffc5f5ffccff6ff6f54fd4f76ff6f54fc5ff5ff5f54fc4f54fc5f54ff5ff4fd4fffffff10f00f11f11ff",
  "2f22f1ff11f33f37fffffff1ff01f3ff09ff4f00f33f62f50f20ffcfceff1f1fffffffff2f20f10f00ff1f",
  "10f31f00f10f00f11f11f50f00f1ff11ff6f66ff4f40f1ff01f1ff08ff4f00f9afc8f54f64ff4f44ff3f37",
  "f10f00f11f31ff0f02ff1f10f31f00f32f2ff13f11f51f1ff3ff2ff32f26fffff0f3fff1f1ff08ff5f00ff",
  "0f40f50f20f54f45ff1f35f10f0ff10f20f11f20ff0f12f31f10f18f24f99f9ffffffff1ff04f3af26ffff",
  "fff1ff05f1ff0dffef04f39f55f5cf64ffcf44ff9ff5ff8ff4ff8f05ff8f04ff8ff4f39ff6g110/2f22ff1",
  "f13ff8fffffff10ff6f66ffcfc9ffff01ffff08ff4f02ffff5fff0f21ff6f66ff1f1fff2f22ff2f00ff0f0",
  "0ff0f10ff1f00g109/10ff0f11ff1f50ff0f1fff0f32fffff7ff1f1fff1f1fff8ff4ff0f10ff2f50ff0f54",
  "ff4ff1ff5f10ff0f10ff0f10ff2ff1ff0f31ff0f1ff1ff1ff11f5ff12fffff8f7ff76ffff50f1ff11ffff9",
  "8ffff11f1ff50fffffff5ff54ffff15f1ff10f1ff10f1ff10ffff1ff3ff10"]

/-- Packed bitset 68 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask68 : Nat := sunMask% [
  "g19/3g14/7ffffffff3ff2fffcf6fffffeff79ffff7ffffff9f3ffffffffb8f6ff3ff7fffaffffbbfeff7e",
  "f7g14/7ff7fff6f7fffff7ff7ff7ff7ff7fff7f7g14/7ff7fffff7ff7ff7ffffffff7ff7g14/7eg10/76fe",
  "fffffefffefefffffeff7ffffffffefff7fffffefefffeg16/7ffffffeg17/7feg17/bfffffbfffffbg17/",
  "bg29/bfffffbg26/dg14/bg11/bffffffff9ffbg14/dg11/dg17/9fffffbffbfffffbg21/3g35/dffffdff",
  "fff59ffff5g11/bfffff99ffff5ffffff7ffff35fffffffeg17/eg17/7g11/6g29/7g11/6g122/def7ffff",
  "fffff2ffffdffbffbff3fffff7ff9ff3ff9ffbfffff7ffd9ffffdbffffdffffffbf3ff9fffffd6g11/eg23",
  "/2g11/7g23/4g11/8g11/9g23/3g133/2fffff2g11/efffff3fffffafffff6fffffeg17/bfffff2fffff6f",
  "ffff2g11/6g38/bfffffbffffffefffff8fffffdg11/bfbffffffffb9g17/9ffff7ef6ffffffff73ffff3f",
  "fbff3ff3ffffffff3ff7ff3ffafff5f6fffdfffffbg11/dfffffffaffbffefffffefff2f3ff73f7ffdg12/",
  "effffdg17/dfffffdffffffdg11/dg16/dg18/efffffdfffffeg11/7g11/3g35/8g11/9g11/3g17/5ffffd",
  "g12/affff5g14/6ff5ffbff1ff3fff5ffffd9ffff5eg11/bf3ff3ffaff98fefffffbfffaffff31ffff5ff6",
  "ffffffff57f7ffffffff7ff2ffffffff7ff7fffffffff5f7ffffffff58ffff5ff7fff9f3ff5ff6ffd4f6g3",
  "3/bfaff3ff3g14/3ff3ff3ff3fffdfffffbfefff9fffffff7ffffffff3fffffb9feffbff2g41/bffffffff",
  "bffbffdffbfffffffffbffffddg22/ddffffbffffffffbffbg113/7ff7g11/6ff7ff7ff7ff7ffffffff7ff",
  "fff7ffefffff6g35/eff7ff6g11/eff7ef7g11/7ff7ff7fff6f7fffff7fffff7fffffffff5f7g17/7fffff",
  "7fffff7fff5f7fffffffff7f7ff77f7ff7eg10/5g11/76g10/7fffff5g23/5ffffff9ffff7fffffdfffff7",
  "g11/7fffff5ff7g17/6g14/7fffff5ff6fffff7ffffffff5ffffffff7g17/6g14/7g114/efeg17/7fffeff",
  "fffffefffff3fffffffff4f6fffffffff9fffffff7fff9fbfffffffff6f6fffff7fffbf3fffff7g135/3g3",
  "5/8g11/dg11/8g17/dfffffff7ffffffff7g23/7ff7g11/7g14/7ffffffff3g17/3ffffffff7ff7f"]

/-- Packed bitset 69 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask69 : Nat := sunMask% [
  "g112/7g35/7g35/7g17/7g440/bg26/eg195/eg11/eg331/eg23/eg47/eg11/eg44/bffffffeg179/eg244",
  "/bff7g32/bg32/6fffffffff7g13/6g11/7g35/7fffffeg44/bg23/bg155/bg128/7g41/eg47/6g123/eg1",
  "09/7g41/6g173/eg35/7g59/7fffff7g325/"]

/-- Packed bitset 70 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask70 : Nat := sunMask% [
  "g46/efffefeg53/efffef7g21/6f7g11/7fffffffff7f7g23/7g17/7g314/bg36/3g35/dg35/9g11/7ffff",
  "f5g221/eg11/2g13/7g23/7fff9g29/6g35/6g11/7g23/4g47/7g268/bffffffeg34/bdg17/dg17/3ffffb",
  "fffffbff7g14/bffefff5f6fffdg28/bffefffffffff3f7fff7f7g51/dg53/dfffffeg11/7g11/bg59/3g1",
  "7/5g46/bg12/bg22/bg18/bfffff7fffffffeg23/eg21/dg31/efffcfeg35/effbg20/7ffbff7g32/bffff",
  "ffffefffff6g233/7g41/efffff6g35/efffff6g15/ef7g11/7fffffffffef7g23/7g23/7fffff7fff5f7f",
  "ffffffff7f7fff7f7fffeg23/eg85/7g41/6fffff7g35/eg179/6g47/7g141/7g85/7g35/7g11/7g53/7f"]

/-- Packed bitset 71 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask71 : Nat := sunMask% [
  "g19/7g14/7ffffffff3ff3fffdf7ffffffff7g23/bbf7ff3ff7fffbg13/7g17/7fffff7fffff7ff7ff7ff7",
  "ff7fff7f7g14/7ff7g20/7ff7g137/bfffffbfffffbg17/bg35/bg80/dg11/dg17/bfffffbg30/3g35/dff",
  "ffdfffff5g17/bfffff99ffff5ffffff7g229/7fffffffffbfffffffbfffff3fffff7g21/9g29/7g35/7g3",
  "5/7g47/3g262/bfffffbg12/dg29/dg251/7g71/3g35/bffff7g17/7fffff7g17/7g17/3ffbg11/bg27/7g",
  "25/7fffffffff5f7g29/7fff5g58/7ff7ff7ff7g23/7g23/7g230/7ff7g20/7ff7ffffffff7fffff7fffff",
  "fff7g38/7ff7g164/dg23/dg41/5g41/5ff7fffff7ffffffff5ffffffff7g17/7g149/7g17/bfffffffff5",
  "f7g17/7g15/7f7g239/7ffffffff7g23/7ff7g26/7g38/7f"]

/-- Packed bitset 72 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask72 : Nat := sunMask% [
  "g19/bg23/bffbfffdg11/dg11/dg16/bg20/7g29/7ff7ff7ff7ff7g44/7ff7g137/bfffffbfffffbg17/bg",
  "35/bg26/dg53/dg11/dg54/7g35/dffffdfffff5dg16/bg18/7g247/bffbff3fffff7fffff3ffbg12/dg22",
  "/bg90/dg11/dg157/bfffffbg17/bfffffbg35/bg11/bg50/bfffffbg12/dfffffdg370/dg41/5ff3fffdg",
  "31/bg11/bg17/7fffffffff7g13/bg11/7fffffffffdg31/7g62/7ff7g29/7g65/bffffffffbffbfffffbg",
  "44/bffffffffbg116/7g41/7g47/7g198/dg34/5g41/5ff7g14/5ffffffff7g185/bg29/7g257/7g35/7g2",
  "6/7g38/7f"]

/-- Packed bitset 73 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask73 : Nat := sunMask% [
  "fffffffb3g17/7fffff5f5ffffffffbffbfffff3ffbg29/b1f5ffb9fdg32/dg14/dffffffffdffdfffffdg",
  "29/dffffffffdffdg14/d7g11/5fdg17/dffffffffdffdfffffdffffffffdffffffffdg15/5g17/5fdg110",
  "/dg11/dg11/bg29/9g11/dg17/bfffffbg24/3fffff3g17/dg10/9g11/dfffffdg23/d5ffffd9fffff5fff",
  "ffdg223/5fff5f5g11/3fffff3fff5fdg11/9fffff3fff9g13/dg15/7g29/3fffff1g11/7fffff5g59/dff",
  "fff1g226/dff5ff93f3g14/bbfbfff7g10/dg12/5ffffdg20/5ff95f1ffdffdfff1fffffdfdg15/1ffffff",
  "fbfff3f3g17/1fffff1fff1g13/dg11/dfffff9fffffffff1f1fff5f7g111/7f7ffb1f3ffd5f3ffffffffb",
  "3f3fff7f7g11/3fffff7g14/dg17/d3f3ff99fffffff7fff5f7fff7f5fff1f1ffffffffdg32/9ffffffffd",
  "g20/7ffffffff9bf9fff9f9fff5g10/b9f1fff7ffffbfffffbg26/3ffbg26/5ffb5g11/9f9g11/5fffff9f",
  "ffffdg29/1fffff7g17/dg17/dg11/5g227/5ffdff5ffffffffbff7fffff7g14/bffdfffff5ffbfffffdff",
  "ffffffdg20/9ffdfffffdfffff5ffdffdff99ffffdff9ffbffbfffffffffdfdg17/9fffbffffdg20/dff99",
  "fbfff9f9fff9f9fffffdfff7ffffb3ffffdfffffbg23/9g12/9g10/dg23/bbg11/5ffffdff7ff9df9g14/b",
  "bf3g14/9ff1fffff3ffbbffffdffffffffdg15/9f1fff9f9fff9g125/1f1g11/7g11/dg11/1fffff1g33/3",
  "f5fffffffff1f1fffffdg111/7g10/dg12/7g16/dg17/dg23/dfffffddfffffdg13/5ffbff3fffff3g17/5",
  "g17/1ffbg14/dg14/bff9ffbff9fffff1fffff5f"]

/-- Packed bitset 74 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask74 : Nat := sunMask% [
  "g52/7g33/df7g128/dg12/7fdg17/dffffffffdffdfffffdffffffffdg24/dg17/5g112/dg53/dg29/bg36",
  "/3g17/dg22/dfffffdg23/ddffffdffffff7fffffdg223/5g27/5fdg11/dfffff7fff9g29/7g35/7g17/dg",
  "65/7g281/dg25/5fff5f7fffffffff7fffffdfdg15/3g31/dfffff7fffdg13/dg11/dg15/3f7fff7f7g123",
  "/7g10/bffffff7g34/dg17/d3ffff9g20/7g77/7g15/bfffff7g28/bg56/dffbdg13/dg23/dg29/5g23/dg",
  "29/dg227/5g17/7g29/5g17/dg41/dg27/dfdg47/dfffdg13/dg116/dff7g38/9ff5fffff7ffffffffdfff",
  "fffffdg17/7g149/7g23/5fffff5g33/3f7fffffffff3f7fffffdg221/5g29/7g17/5g17/dg29/dfffff5f"]

/-- Packed bitset 75 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask75 : Nat := sunMask% [
  "fffffffbg35/bffffffff7ffbg29/bff7g38/dg14/dffffffffdffffffffdg29/dg11/dg14/dg14/dg17/d",
  "ffffffffdffffffffdg33/7g17/7fdg110/dg11/dg11/bg29/9g29/bfffffbg59/dg11/dfffffdg24/5fff",
  "fdffffff5fffffdg223/dfffff7g11/7fffffffff5fdg11/dfffffffff9g29/7g53/dg59/dfffff1g229/d",
  "g51/dg25/5fff5f7fffffdfff5fffffdfdg47/7fffff7fff9g41/bfffff7f7g116/bfffffdg11/bg60/3ff",
  "ff9dg25/7g71/7fffffffffbfffffbg19/dg71/dg15/dfdg23/dg29/5g53/5g230/dff5g41/dffbfffffdg",
  "29/9ffdfffffdffffffffdffdffbfffffdffdffbg14/dg17/dffffffffdg23/bbfffffffdfffffdfffffdf",
  "fffffffbfffffdfffffbg23/dg12/bg35/bg16/dfffff9ffdg32/dffdfffff7fffbffffdg24/9f5fff9fff",
  "ff9g127/7g11/7g23/7fffff7g33/3g11/3f7g176/dg29/ddfffffdg13/dffbff7g23/7g17/5g32/bffdff",
  "bffdfffff5fffffff"]

/-- Packed bitset 76 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask76 : Nat := sunMask% [
  "g43/bffffffff7g32/b3f7fff9g34/dg23/dg78/dg71/7g17/7g124/dg41/dg11/dg17/bfffffbg59/dg17",
  "/dg23/ddffffdg12/dg241/7fffff7fff7g19/7fff9g29/7g346/dg54/dffffdg24/dffffdg12/dg232/dd",
  "g10/bff7g23/7g14/dg17/dbffff9dg13/7g62/dg20/7ffffffffdg12/dg55/7g29/7g71/7g305/7g23/7f",
  "fffffffdg29/dg14/7ffdg11/dfffffbg41/dg23/99g34/dfffffbg36/bg10/dg24/bg16/dg26/7g14/dff",
  "ffffff7ffffffffdg24/df7fffdg145/7g63/3f7g11/7g158/dg41/dfffffdg50/7g65/7fffff7f"]

/-- Packed bitset 77 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask77 : Nat := sunMask% [
  "g34/7ffffffffbffbfffff7g32/bbf7ffbg138/5g71/dg184/dg11/dg17/bfffffbg30/bg40/dfffffdg23",
  "/ddffffdffffff7g253/3fff7g19/7fff9g29/7g35/7g17/7g65/3g281/dg29/dg35/bfffffffbg23/bfff",
  "ffffffdg41/bfbg129/5g17/7g53/3g40/dg41/dg29/9ffbg27/7g37/7g29/7fff5g13/bg53/7fffff7g29",
  "3/7fffff7g23/7g56/dg11/dfffffbffbg62/99g11/bg22/dg53/dg23/bg17/dg41/dffbfffff7ffffffff",
  "dg26/7g149/7g29/7g33/3f7fffffffffbf3g239/7g89/7f"]

/-- Packed bitset 78 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask78 : Nat := sunMask% [
  "g22/3ff77f7fffff7ffffffff3ff3fff5f7ff73ffff7g17/7ff7ff31ffffb9g28/dfffffdff7fffffffff7",
  "f7ffffffff7ff7fffdg16/7ff7ffffffff7ff7ff55g71/5ffff7fffff7g17/7ffffff7g22/9g14/bffbffb",
  "ffbffbg14/bffbg14/dfffffdg17/9fffff9ffbfffffbfffffffff9g23/bg28/dbg10/dg17/bffffffbg65",
  "/dffff5fffff5fffff7g17/99ffffdg254/7fff3f3fff7g19/7fffbg29/7g47/7fffff7g17/7fffff3g35/",
  "dg31/7fffff7fffffffff7f7g11/7fffff7g164/bdg16/bg30/dfffff9g29/dg23/dg47/dfffffdg161/dg",
  "13/7ffffffffbbf3g17/3fffff7g17/7g15/bffffbdg13/7fffffbffffffff7fffffbffbffbffbg14/7fff",
  "fffdfbffffffff5fffff5ff7ffffffff7ff7g53/bg21/5f3fff1g25/7fff5g13/bg50/7ff7g20/7ff7g14/",
  "7g240/dg19/bff7bfbg14/7ffbfffdfbff7bffffdg29/d9fbg14/9ffbffffffffdfffffbffbg29/bg32/99",
  "g22/bbfbffffffffdffbffbff3ffb3f7g23/3fffbg10/dff7g11/7ffffffff9bg16/dg17/dff7ff7ff7g14",
  "/7ffffffff7ff7g14/7g167/3fffff7g21/5f3g17/7g15/3fffffbfffffff3g116/dg11/dfffffbfffffb3",
  "fffff7g22/dg29/9bffffdg29/7ff7g17/7g32/7g32/7fffff7f"]

/-- Packed bitset 79 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask79 : Nat := sunMask% [
  "g28/7fffff7ffffffffbff3fffff7g32/b3ffffbg38/7fffffffff7f7ffffffff7ff7g32/7ff7g80/7ffff",
  "f7g17/7g44/bffbffbffbffbg14/bffbg14/dfffffdg17/9fffff9ffbg68/dg11/dg17/bg77/5fffff5g23",
  "/9bffffdg254/7fffff3fff7g19/7fffbg29/7g53/7g347/9g29/dg323/bg34/7fffffbffbg20/7g35/7g5",
  "6/bg23/7g33/5g13/bg50/7ff7g38/7g263/7g17/7g11/7fffffdg29/dg29/dfffffbffbg62/99g34/dfff",
  "ffbfffffbg41/dg59/dg23/7ffffffff7ff7g182/7fffff7g23/7g33/3g142/dg18/7g22/dg29/dfffffdg",
  "29/7ff7g89/7f"]

/-- Packed bitset 80 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask80 : Nat := sunMask% [
  "g25/7ff7g23/7ff7fffff7g23/b9fffffbg34/dg149/7g17/7ffffff7g22/dg17/bfffffbg35/dfffffdg1",
  "7/9fffff9g18/dg23/bg28/dg11/dg17/bffffffbg70/7fffff5g29/dg254/7fffff7fff7g19/7fffbg29/",
  "7g47/7fffff7g23/3g269/dg53/dg29/dg23/dg241/7g23/7g33/bffffbdg13/7g62/5g98/7g29/7g71/7g",
  "38/7g240/dg22/7bg28/7bffffdg29/dbg16/dg11/dfffffbg65/99g34/dfffffbfffffbbg29/bg10/dg24",
  "/bg16/dg17/dff7fffff7g23/7g185/7fffff7g57/3g13/7g141/7g58/dfffffdg124/"]

/-- Packed bitset 81 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask81 : Nat := sunMask% [
  "g25/7g35/7g17/7fffff3bfffffbg184/7g17/7ffffff7g40/bfffffbg35/dfffffdg23/dg42/bg28/dg11",
  "/dg17/bg77/5fffff5fffff7g23/dg264/7g23/bg77/7fffff7g23/bg286/bg36/9g29/dg263/bg59/bfff",
  "ffdg40/bg41/7g497/7g29/7g35/ddg28/dfffffbg65/dg41/bfffffb3g29/bg34/dbg34/dg282/3g304/7",
  "g40/"]

/-- Packed bitset 82 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask82 : Nat := sunMask% [
  "g26/7f7fffff7ffffffffbff3fff7g215/7ffff7fffff7g17/7g44/bffbffbffbffbg14/bffbg14/dfffff",
  "dg23/dffbfffffbg33/bg28/dbg10/dg17/bg77/5fffff5g29/dg254/7fffffffff7g23/bg77/7fffff7g3",
  "41/dfffff9g29/dg265/bg92/7ffffffffbg20/7ffffffdg19/7ffffffff7g56/bg21/5g35/5g13/bg50/7",
  "ff7g20/7ff7g14/7g263/7g17/7g11/7g35/dg29/dg113/bfffffbbg40/dg62/7ff7ff7g14/7g11/7g182/",
  "3fffff7g21/5g19/7g15/3g142/dfffffbfffffbbg28/dg29/9bffffdg29/7ff7g50/7g40/"]

/-- Packed bitset 83 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask83 : Nat := sunMask% [
  "g19/bg14/77fffffffbff3fffdffdfffff5g14/dfbg14/bff7ffffff7g28/7g11/77f7ff7ff7ff7fff7g16",
  "/7ff77fffffff7ff77fffffff7ff7g26/77fb7ffffbffbffbffffffff3ffb3ffffffff7ffbf7fff3f7fff3",
  "g13/3fff3g37/dffbffbffbffbffbffffffff9ffbbfbffbg12/bfdg14/bffffffff9fffff9ffbfffffbg21",
  "/dg38/bfddffdfffff9fdfffdfffffdfdfffbfbfffffbg30/7ff7g32/7ffbf5fff1f5fff1g13/bfffbf9ff",
  "fff5ffffff7g154/bfffbg11/bfdfff9fdfffffdfffdfffffdfffffbfdg36/dfffffff7fffff3fffff7fff",
  "ffbg12/dffdffbfffff9ffffffffdfbfffff3bff7g35/7ff5g17/7fffff7g23/1ffffffffdg23/7ff3g130",
  "/3fffff3fffffbg11/3fffffbffffff9fffffbg11/dg11/bg10/bg11/7g38/bfffdfbffffffdffdffdffdf",
  "ffffdg10/bfffffbfffdg260/7g11/7fffff3g29/7fffffdfffff7g37/7fff7ffff37g13/5fffff5ffffff",
  "dffbg16/77ffffbff7ffb3fddffff5ffbg27/7f3fffffbfffffbg11/39ffffffff5ff9g11/9fffffdg10/3",
  "fff5g13/bg24/dg19/7ff7df7ff7g18/dffff7dfffffdfffffff7ffffffff7g87/dffdffffffffdg152/7f",
  "7g17/7g11/7fff7fdfffdg25/5fffffffff7g127/5dg10/3g11/bfff9f1fffffffffbfffff9f7fff9f5fff",
  "dffdffdf1fffff5fffff7g38/77g19/5fffffffffdf7fff5g10/75g166/37ffff7g11/bbffffffff5ffbg1",
  "6/77ffdfbffffff7ff7g142/dfffdfbg17/9fff9f9ffffff7ff9fdfffbg11/dfffffff9fffff9fffffdfff",
  "ffffffbg19/7ff77g22/75g11/bg13/7fff5g13/7g20/7f"]

/-- Packed bitset 84 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask84 : Nat := sunMask% [
  "g19/bg23/bffbg27/dg16/bg38/7g11/7ff7ff7ff7ff7g44/7ff7g137/bfffffbfffffbffffffffdffffff",
  "ffbg44/dg71/dg11/dg11/dg11/bg71/dfffff5g17/bg258/dg13/3fffff7fffffbg15/dg25/7g257/3fff",
  "ff3fffffbg11/3fffffbg47/bg50/bfffffbg12/dg397/7g14/7fffff5ffffffdg19/7ffffffff7g11/5ff",
  "bg27/7g13/bg11/7g41/7g62/7ff7g29/7g111/dg166/7g17/7g47/7g138/dg10/7g17/5g23/5ffffffdff",
  "ff7g11/7g38/7g20/5g26/7g167/3g17/bg29/7g293/7g65/7f"]

/-- Packed bitset 85 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask85 : Nat := sunMask% [
  "g34/7ffffffffbff3g44/bff7g35/7g11/7ff7ff7ff7ff7fff7g16/7ff7ffffffff7ff7ffffffff7ff7g27",
  "/7g35/7ffff7g23/7g44/bfffffbfffffbffffffffdffffffffbg38/dfffffdg71/dg11/dg17/bfffffbg7",
  "1/5fffff5g17/bfffff9fffff5ffffff7g253/3fffff7g51/7g35/7g83/7g133/3fffff3fffffbg11/3fff",
  "ffbg47/bg50/bg18/dg29/dg382/7fffff7ffffffdg28/7fffffddg35/7g13/bg11/7fffffffff5g31/7ff",
  "f5g58/7ff7ff7ff7g23/7g23/7g254/7g17/7g11/7g35/7g138/dg10/3g11/bg29/5g11/3g11/7g38/7g20",
  "/5g11/7g14/7g167/3g17/bfffffffff5g19/7g15/7g304/7g38/7f"]

/-- Packed bitset 86 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask86 : Nat := sunMask% [
  "g34/7ffffffffbff3g44/bff7g35/7g11/7ffffffff7ff7g23/7ffffffff7ff7g41/bfffffbg32/7fffff7",
  "g17/7g44/bffbffbffbffbg14/bffbg44/dffbfffffbg62/ddg10/dg17/bfffffbg71/5fffff7g23/bg260",
  "/7fffff3fffff7g47/7fff7g253/3fffff3fffffbg17/bg47/bg63/dfffffdg397/bg20/7ffffffdg19/7f",
  "fffffff7g50/bfffffbg57/7g13/bg50/7ff7g23/7g14/7ffffffff7g254/7g17/7g11/7g35/5g149/3g41",
  "/5g23/7g38/7g20/7g11/7g14/7g167/3fffff7g21/dg19/7g15/7g148/bg23/bg11/dg29/bfffffdg32/7",
  "g50/7g40/"]

/-- Packed bitset 87 in the quad geo3r02pos y certificate. -/
noncomputable def certificateQuadGeo3R02PosYMask87 : Nat := sunMask% [
  "g19/bg14/77fffffffbg15/5g31/bff7g35/7g11/77f7ff7ff7ff7g44/7ff7g29/b7ffffbffbffbfffffff",
  "f7ffb3g11/bf7fff3fffffbg13/3fff3g40/bfffffbfffffbffffffffdfffbffffbg12/bg31/dffbfffffb",
  "g62/dfffdfffffffdfffdg19/bg69/bf5fffbf7fffbg13/bfffbg169/bfffbg11/bfffff9g23/bg46/7fff",
  "ff3fffff7fffffbg12/dg28/7bg41/dg47/bg35/bg130/3fffff3fffffbg11/3fffffbffffff9fffffbg11",
  "/dg11/bg10/bg50/bfffdffffffffdffdffdffdg287/7g11/7fffff3g29/7g11/7g46/7g14/7g12/dg19/7",
  "ffffffff7g44/3fffffbfffffbg11/79g11/bg11/bg16/7g42/dg19/7ff7dg28/7dg277/7g29/7fff7g31/",
  "5g149/3g11/bfff9g11/bfffff9f7fffbfdfffdfffffff1g11/7g38/77g19/7fffffffffdf7fff5g10/75g",
  "166/3g17/bfffffffffdffbg16/77g163/bg21/bg11/bfffffbg19/bg21/bg59/bg54/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R02PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R02PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R02PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R02PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R02PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R02PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R02PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R02PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R02PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R02PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R02PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R02PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R02PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R02PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R02PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R02PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R02PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R02PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R02PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R02PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R02PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R02PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R02PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R02PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R02PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R02PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R02PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R02PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R02PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R02PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R02PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R02PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R02PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R02PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R02PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R02PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R02PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R02PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R02PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R02PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R02PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R02PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R02PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R02PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R02PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R02PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R02PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R02PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R02PosYMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R02PosYMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R02PosYMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R02PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R02PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R02PosYMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R02PosYMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R02PosYMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R02PosYMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R02PosYMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R02PosYMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R02PosYMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R02PosYMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R02PosYMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R02PosYMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R02PosYMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R02PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R02PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R02PosYMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R02PosYMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R02PosYMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R02PosYMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R02PosYMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R02PosYMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R02PosYMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R02PosYMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R02PosYMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R02PosYMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R02PosYMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R02PosYMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R02PosYMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R02PosYMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R02PosYMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R02PosYMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R02PosYMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R02PosYMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R02PosYMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R02PosYMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R02PosYMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R02PosYMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 84736, 8161, 35597, 47157, 76739, 35541, 202, 49462, 91129, 70140, 118671, 75858, 51440,
    236047, 228178, 145170, 28403, 48032, 142196, 8372, 115876, 212482, 20426, 25812, 25415,
    35204, 36456, 25442, 49542, 120419, 32328, 436, 49480, 25611, 8875, 293034, 47976, 82869,
    85225, 145250, 38763, 184400, 39389, 20751, 85177, 70344, 35886, 8712, 130985, 118556, 9028,
    79597, 59491, 49801, 263660, 39430, 222355, 70319, 728, 8925, 59744, 52492, 157553, 39747,
    110060, 52597, 70806, 52348, 75982, 9147, 46215, 28621, 168756, 52450, 47229, 48464, 33257,
    10004, 237030, 21050, 154618, 9886, 74804, 28722, 1594, 1561, 110120, 116239, 9952, 224118,
    85356, 52754, 77030, 188949, 82287, 122349, 104533, 175190, 21653, 47330, 21399, 76850, 1218,
    135322, 1098, 192727, 184084, 168279, 48569, 235881, 71187, 208110, 102739, 102412, 222675,
    208001, 1910, 10272, 21709, 60816, 206014, 77426, 172152, 151398, 175215, 26455, 10853, 10893,
    22267, 53175, 116394, 237055, 265505, 82434, 53077, 241349, 123633, 243960, 96174, 169054,
    175305, 146953, 245439, 123987, 41277, 173776, 45839, 94193, 22223, 32503, 142244, 165717,
    72499, 189882, 71798, 198926, 100487, 60920, 74897, 147431, 104565, 124049, 171872, 263180,
    32005, 10978, 75234, 93592, 272344, 77466, 52984, 79885, 261583, 260752, 11760, 120680, 94619,
    261504, 257624, 120471, 33713, 230349, 10617, 45898, 166704, 10229, 55804, 11293, 86875,
    151585, 71487, 101740, 40687, 214471, 23526, 81007, 55338, 55356, 147094, 257172, 263686,
    26868, 111700, 152428, 21603, 143492, 97539, 41006, 175753, 37706, 245638, 97642, 93512,
    37108, 96877, 32108, 29401, 87145, 71644, 169187, 63694, 165554, 224715, 71749, 154845,
    206606, 86133, 218747, 3236, 231993, 257666, 53207, 119841, 254034, 172212, 11056, 55744,
    95646, 143802, 242138, 54370, 230457, 10430, 122506, 71328, 263743, 124611, 231466, 152087,
    169295, 80307, 137795, 232054, 247976, 23112, 249617, 22429, 22446, 246251, 10202, 33735,
    60638, 47389, 11306, 185729, 54674, 213373, 208519, 78050, 199869, 30363, 37022, 169397,
    265415, 78072, 86563, 4920, 32091, 37564, 123200, 53960, 146321, 29875, 62309, 96515, 23492,
    12295, 261609, 191380, 4082, 13920, 107888, 108964, 49012, 242186, 191411, 236982, 223417,
    12564, 158694, 87045, 263813, 62748, 174954, 96747, 41040, 158748, 41066, 188374, 22058,
    12737, 206672, 12783, 55470, 51050, 21638, 51065, 232333, 30621, 163786, 2973, 12889, 112024,
    87163, 13707, 87404, 41586, 107750, 83934, 96918, 112049, 151381, 131390, 10910, 263759,
    261071, 61356, 30064, 1844, 146112, 260671, 166647, 152101, 54570, 158216, 2494, 3608, 97139,
    120547, 169360, 184591, 271085, 221758, 183713, 34161, 163645, 3654, 169074, 259596, 131824,
    124719, 185911, 208299, 191345, 279504, 263802, 62286, 248723, 206532, 131883, 93754, 41430,
    236136, 107881, 36015, 4996, 12500, 204955, 246296, 86645, 199699, 237011, 219410, 86723,
    151301, 22857, 12784, 174001, 86763, 235615, 105461, 37769, 50349, 13692, 3014, 73085, 103537,
    55694, 203323, 63725, 205031, 86228, 277307, 41327, 96452, 29364, 41704, 37042, 55156, 143178,
    287193, 37647, 248331, 22793, 232319, 63032, 293048, 246414, 242343, 218795, 293059, 208871,
    186308, 250049, 263861, 225368, 132354, 263884, 101137, 216941, 293085, 64639, 293100, 293109,
    293122, 263894, 159366, 132408, 246450, 287341, 261884, 196433, 263904, 263929, 293149,
    152810, 191667, 165571, 64927]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [293159, 246491, 264024, 219991, 293173, 159529, 278286, 225572, 264048, 34540, 46544, 264069,
    264086, 293197, 148013, 106101, 220065, 293213, 237339, 214920, 14804, 242492, 264143, 291756,
    191759, 109226, 257918, 98586, 108270, 159624, 282917, 42373, 282651, 152961, 98614, 23969,
    233020, 148255, 256963, 233049, 293218, 293247, 231596, 108350, 15106, 159938, 104345, 15144,
    65893, 109721, 182649, 268353, 31052, 240686, 174205, 191896, 106519, 66013, 207245, 66019,
    173548, 125521, 233273, 88125, 219006, 276027, 209297, 293248, 261161, 246712, 42696, 250431,
    179600, 293275, 165952, 66495, 122730, 293286, 43094, 6367, 209491, 264277, 229825, 286158,
    293301, 293313, 194166, 236367, 293336, 204425, 125991, 66711, 284402, 176961, 282718, 201051,
    78535, 238391, 195025, 293350, 222949, 177095, 238421, 177152, 148588, 177171, 264352, 215317,
    180517, 264393, 193737, 140329, 6836, 140357, 233599, 166342, 278475, 16054, 264470, 43646,
    220567, 287859, 260438, 275031, 67058, 286260, 209720, 84444, 264496, 201399, 249259, 264512,
    263305, 195249, 67242, 293373, 117591, 240380, 133820, 122809, 231108, 293376, 293401, 266143,
    293419, 293432, 241761, 67294, 209822, 293452, 293458, 239693, 293480, 293489, 126783, 293511,
    136183, 57546, 293522, 293540, 264544, 157215, 201700, 36063, 73966, 235871, 293565, 293570,
    134390, 44314, 293595, 293611, 78767, 187685, 165649, 161651, 264677, 197402, 291800, 210190,
    114655, 264697, 220985, 179849, 187757, 177722, 221047, 264751, 187771, 264777, 262597, 44486,
    136525, 149528, 89967, 134543, 262620, 264799, 210215, 264810, 265182, 90015, 264816, 293629,
    277262, 293636, 68321, 121182, 243431, 255635, 293653, 237268, 293666, 264844, 84652, 264857,
    264873, 76559, 78790, 277967, 57923, 293689, 202162, 164962, 7989, 141111, 50648, 38360,
    293700, 134789, 8026, 138122, 293725, 293741, 178089, 234374, 243553, 293748, 293771, 285725,
    264901, 18490, 192416, 227409, 293787, 293803, 178171, 262935, 39078, 213836, 264924, 264928,
    259217, 279016, 248491, 162506, 293810, 69043, 78867, 117952, 270829, 202666, 69122, 293826,
    106914, 285147, 239805, 153704, 227544, 270876, 202713, 211802, 99610, 18944, 285755, 245856,
    293844, 216156, 115471, 115537, 196213, 286203, 268263, 293864, 248513, 156625, 258660,
    174677, 174698, 263076, 227912, 288926, 285796, 288519, 107223, 293887, 19699, 196875, 107295,
    293900, 293909, 263103, 293932, 118055, 115617, 58686, 48287, 58762, 135167, 293940, 293959,
    255991, 79119, 293981, 135279, 196316, 47570, 156360, 49883, 128179, 293991]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 36304, 35, 204283, 69917, 73, 69932, 58964, 20180, 27264, 192629, 109813, 150900, 8390,
    35171, 31740, 69965, 142179, 31673, 218104, 8508, 157, 470, 137995, 20451, 79237, 8553,
    184446, 175152, 60237, 137780, 70401, 107460, 237481, 79669, 9990, 131074, 145194, 20101,
    8243, 240058, 93306, 138202, 154029, 311, 118523, 76122, 39694, 52426, 26087, 120272, 1016,
    60471, 1407, 27403, 31917, 71073, 74818, 50923, 1302, 1071, 92711, 8968, 1582, 206397, 85787,
    241897, 29210, 168955, 189325, 76265, 259574, 3575, 217176, 55305, 78122, 236153, 232463,
    147118, 21342, 59821, 1035, 102353, 52588, 166086, 52710, 230683, 39899, 145551, 70791, 21139,
    234902, 123876, 82462, 110384, 70441, 52621, 120071, 38888, 168344, 39804, 1604, 21778,
    294014, 259508, 281597, 193441, 146069, 232014, 131215, 241784, 60619, 86223, 196411, 48117,
    280428, 154693, 110777, 48815, 137316, 86475, 3722, 158286, 41726, 234991, 100919, 194256,
    287108, 30404, 63259, 103314, 103333, 55185, 138959, 217959, 214484, 47493, 117241, 163687,
    26804, 87034, 224784, 152391, 232161, 138750, 163970, 83804, 33934, 129734, 117417, 281860,
    222511, 265695, 233393, 164601, 246763, 264261, 235823, 294030, 233532, 294036, 217419,
    284779, 285657, 51138, 234041, 230031, 7718]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [25333, 228168, 25306, 349, 70326, 141206, 492, 168795, 92976, 282541, 3112, 96529, 70009,
    224143, 60126, 91303, 93407, 49982, 35647, 76007, 32794, 21547, 76218, 136606, 40138, 41281,
    53838, 34206, 2614, 62377, 13438, 152475, 220257, 56426, 282823, 210075, 230603, 294048,
    149432]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [25333, 25306, 349, 70326, 492, 8455, 168795, 92976, 282541, 52006, 77642, 70009, 224143, 47211,
    27678, 49982, 35647, 59591, 32794, 21547, 76218, 124241, 54364, 154681, 30112, 136606, 169545,
    53838, 2557, 245479, 62377, 282823, 244698, 212408, 7696, 149436]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [51702, 228168, 171867, 25306, 349, 141206, 70326, 47179, 168795, 282541, 123719, 92976, 32432,
    116773, 3112, 53532, 94146, 124241, 40138, 53049, 41281, 34206, 76284, 245479, 3993, 108958,
    211274, 77642, 56426, 282823, 294048, 7696, 149436, 256814]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [69883, 171867, 20486, 141206, 70326, 91173, 70229, 184939, 92976, 228168, 116773, 102604,
    128308, 3112, 21547, 40138, 182261, 41281, 34206, 112998, 220257, 56426, 242838, 43125,
    294048, 212408, 149432]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [36304, 204283, 74541, 69919, 25306, 20180, 58964, 69965, 20101, 35171, 75812, 115822, 168006,
    192629, 109813, 8332, 20716, 154029, 20270, 123719, 92976, 157, 8235, 59010, 35844, 198509,
    27459, 8243, 207907, 76704, 211194, 8390, 8455, 198461, 31740, 31898, 79237, 102643, 237446,
    492, 8553, 142179, 213071, 38709, 223960, 85297, 218104, 184446, 198618, 154574, 52006,
    145194, 218, 349, 74734, 137776, 28386, 115871, 51925, 92342, 280361, 222639, 39629, 204303,
    94146, 59515, 168795, 28969, 20504, 108575, 60344, 470, 102353, 165473, 212308, 9048, 120272,
    1407, 59591, 240178, 1604, 71705, 21183, 9656, 181510, 198626, 1429, 31917, 71073, 154354,
    8935, 213634, 45947, 123876, 92711, 1582, 212524, 38814, 206399, 110280, 1035, 198717, 50905,
    27403, 3088, 93045, 50923, 76122, 145459, 151227, 1489, 52906, 128296, 168955, 86223, 154681,
    154693, 77255, 36851, 169545, 34051, 71960, 224371, 2557, 97304, 245479, 83716, 147118,
    224784, 77642, 232161, 59817, 47209, 27653, 47293, 52694, 52588, 166086, 70791, 82955, 137815,
    70441, 131117, 33970, 26095, 124241, 276050, 281597, 265536, 191427, 130497, 241784, 196411,
    110777, 199173, 47460, 50849, 281617, 111247, 46065, 179079, 123163, 62022, 285918, 169036,
    48022, 10791, 2469, 137316, 109592, 13218, 112248, 53812, 112286, 232389, 158286, 229288,
    97243, 12183, 100919, 100935, 76284, 62268, 29848, 169631, 124398, 53905, 103333, 55185,
    151601, 47493, 3993, 27883, 117241, 261657, 214381, 208201, 248846, 224808, 4159, 63357,
    242073, 138750, 33917, 175709, 40930, 156998, 128455, 146432, 49030, 154142, 46454, 120784,
    132125, 61789, 76339, 281860, 252139, 229785, 229804, 233393, 294067, 220328, 193015, 264261,
    236345, 265461, 226247, 294085, 15750, 235414, 282031, 265475, 222284, 255234, 217419, 243139,
    167047, 245056, 73975, 212408, 7696, 149436, 164921, 204007, 140985, 161713, 280138, 272057,
    247399, 153550, 294098, 282226, 36068, 234197, 155977, 282251, 202494, 162328, 262887, 218056,
    106838, 212908, 247646, 294113, 150081, 281323, 288131, 49350]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [3, 35, 49453, 59353, 282541, 70009, 150900, 73, 137995, 217116, 93306, 138202, 311, 240058,
    52426, 60237, 71905, 78122, 27264, 178, 21342, 224143, 1016, 60471, 230683, 1071, 39694,
    234902, 35942, 32794, 168344, 21547, 9990, 76218, 172176, 199470, 128410, 46301, 189325,
    23059, 136606, 3575, 265403, 204802, 3722, 194256, 287108, 63259, 55093, 163687, 236087,
    87034, 158622, 88581, 235823, 138099, 234041, 255362, 7718]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [3, 114, 92295, 58987, 25240, 25344, 49453, 47592, 59353, 70009, 33432, 217116, 79153, 94163,
    74653, 171867, 79663, 71905, 59168, 38875, 197678, 27264, 8530, 224141, 29426, 60377, 228225,
    102830, 21547, 60237, 151118, 128410, 54391, 23059, 3575, 110839, 204802, 100881, 194256,
    33845, 287108, 55093, 87034, 158622, 152290, 112417, 83828, 152589, 67150, 233658, 259957,
    138099, 47865, 255362, 243398]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [3, 35, 58987, 114, 25240, 49453, 32313, 59353, 47179, 74653, 171824, 217116, 79153, 178, 93306,
    171867, 79663, 52426, 3112, 137995, 71905, 25344, 94163, 32432, 60377, 59612, 168344, 151790,
    40502, 23059, 245919, 110839, 33845, 55093, 199101, 269885]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [3, 35, 47179, 171867, 137995, 73, 79669, 240058, 60237, 93306, 49823, 178, 116773, 52426,
    138202, 199101, 27264, 311, 32432, 21342, 60471, 230683, 203355, 1302, 145415, 39694, 3112,
    168344, 136606, 3575, 86475, 3722, 194256, 287108, 63259, 163687, 78122, 87034, 194344,
    285966, 222511, 88581, 235823, 234041, 255362, 7718]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [36304, 203124, 74541, 20180, 27264, 49821, 192629, 35171, 59010, 123719, 168006, 8332, 75812,
    25403, 8180, 81912, 8390, 82226, 70033, 31740, 38709, 228168, 211194, 27280, 157, 25388,
    102643, 349, 178, 230, 189006, 27459, 79669, 20716, 223960, 207907, 35844, 115946, 51710, 470,
    142179, 47179, 115966, 20695, 59527, 31892, 36412, 218104, 120316, 75964, 94156, 39296,
    137995, 33689, 115871, 92342, 129308, 36207, 93306, 143483, 171867, 137776, 70167, 9048,
    102353, 26095, 26393, 32432, 52683, 60471, 9550, 39694, 76020, 1582, 960, 257653, 52413,
    27653, 198717, 8935, 52426, 3112, 168344, 1035, 31917, 70791, 145415, 70441, 191427, 9936,
    32772, 245995, 52370, 154786, 116773, 166086, 203355, 45947, 85580, 28893, 116089, 168955,
    86223, 281617, 276502, 111247, 224371, 86269, 21348, 198626, 52621, 91477, 52830, 2049, 21828,
    156893, 265536, 60619, 174858, 154681, 110647, 222387, 41227, 138262, 168289, 53532, 245919,
    61485, 47460, 50849, 206080, 248151, 37269, 53593, 34050, 128256, 33559, 173866, 116930,
    128349, 10791, 261590, 76284, 62268, 30404, 46140, 147118, 12382, 143596, 2816, 194344, 86711,
    147344, 61828, 121648, 158462, 120828, 146669, 13738, 211409, 3075, 71062, 116326, 93045,
    52694, 102830, 21139, 38888, 1489, 244586, 124241, 276060, 61256, 193441, 241784, 50077,
    11121, 36775, 39929, 287097, 48113, 2206, 168960, 145810, 85881, 261088, 281368, 285918,
    53099, 147007, 36808, 2469, 75495, 204809, 32957, 112286, 97222, 41726, 97243, 83694, 117169,
    131859, 169631, 103314, 103333, 118353, 83696, 138959, 97304, 151601, 245479, 3993, 30499,
    199101, 206444, 206169, 12415, 211282, 138750, 124780, 182318, 237762, 151696, 40969, 155050,
    71157, 207458, 294141, 2919, 83333, 246328, 71631, 30605, 287539, 78282, 132045, 93826,
    185201, 175612, 112034, 208633, 12943, 32579, 83967, 92902, 112998, 294067, 294156, 113043,
    228573, 94902, 264261, 235823, 130909, 43159, 294160, 143992, 197970, 294187, 260649, 294193,
    195047, 193087, 259919, 254926, 130134, 43703, 88886, 238539, 179737, 92188, 67434, 38156,
    48223, 187675, 265495, 149335, 291599, 149403, 149436, 251246, 256814, 204007, 140985, 164935,
    260712, 294208, 265190, 210240, 280165, 251297, 117835, 273157, 294230, 141024, 266050,
    216763, 171193, 90538, 294254, 171485, 262859, 262887, 127729, 196192, 268212, 118064, 268494,
    285199, 119744, 19874, 135233, 150665, 92273, 271023, 79130, 69812, 271047, 184842]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [35, 69883, 69919, 25306, 69989, 165419, 92976, 150807, 69965, 59456, 198461, 8553, 31810,
    141206, 107460, 70256, 115822, 59449, 145194, 114, 249735, 36666, 79237, 60344, 20559, 85297,
    74734, 280361, 168795, 237446, 31700, 48526, 55577, 110280, 60105, 59817, 120272, 1407, 3088,
    76122, 1604, 71705, 92441, 217158, 86475, 63259, 4507, 23714, 122658, 83083, 9305, 50905,
    27403, 47293, 52588, 230683, 50923, 82955, 1302, 96074, 281597, 120449, 50990, 137091, 29026,
    29295, 123163, 36883, 154389, 36940, 189261, 137316, 109592, 41281, 208501, 34206, 13830,
    232389, 229288, 12183, 100935, 287108, 30430, 63217, 285966, 232499, 232189, 274264, 55527,
    232540, 144713, 75583, 280505, 46507, 55630, 22115, 46517, 188429, 229785, 56426, 88581,
    277340, 284687, 16478, 294048, 230031, 294271, 195906, 103955, 127471, 162328, 212898, 287312,
    45331, 99969, 156300, 252097, 108557]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [69919, 20101, 25306, 25240, 114, 58964, 35555, 69965, 79153, 92976, 154029, 25344, 198461,
    204303, 32682, 39237, 32313, 165419, 70208, 31810, 59449, 280361, 249735, 8455, 60344, 8235,
    47592, 33230, 8553, 52006, 1604, 222639, 102700, 107460, 20504, 79237, 74653, 49496, 85297,
    1407, 76122, 59612, 71705, 168795, 39625, 92441, 115822, 31700, 74734, 110280, 59817, 120272,
    82919, 60377, 47293, 240178, 79663, 76329, 248401, 14041, 13756, 23714, 237446, 20356, 60105,
    50923, 82955, 33970, 92711, 212524, 237494, 281597, 138349, 214084, 154693, 29020, 179079,
    247995, 123163, 37321, 229317, 54633, 86475, 13216, 100919, 33845, 55093, 55185, 83824,
    232189, 4507, 252516, 104263, 22925, 75583, 37793, 30653, 188425, 139968, 236345, 66655,
    84430, 269885, 282031, 197488, 160676, 43923, 284673, 260009, 144917, 153550, 142787, 287395,
    162443, 99969, 178808, 252097, 178866, 69836, 19965]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [69883, 47951, 115850, 25240, 25306, 35555, 173481, 92976, 69989, 114, 25533, 204303, 150807,
    59456, 79153, 222, 165419, 91173, 25536, 141206, 70208, 32313, 25344, 20356, 102700, 33230,
    74734, 79237, 49496, 70095, 76685, 45706, 237447, 154549, 85297, 1604, 33413, 121711, 110282,
    60105, 59817, 9109, 71705, 294287, 243893, 22299, 61931, 230984, 54633, 154389, 55577, 23714,
    21678, 163314, 85510, 82955, 212524, 168827, 204478, 61907, 193690, 120449, 291314, 137091,
    157652, 29295, 229317, 154070, 36940, 136831, 189261, 54868, 37455, 228998, 39011, 257745,
    124494, 279306, 63502, 257287, 63573, 104263, 144713, 75583, 252530, 105477, 37161, 119078,
    139968, 294292, 254811, 43923, 130752, 294314, 99969, 156300, 252097, 178866, 294332, 100173]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [69883, 47951, 25240, 35555, 69965, 173483, 69989, 58959, 277657, 143012, 150807, 59456, 107460,
    25344, 198461, 141206, 91173, 59275, 70208, 121994, 129780, 25536, 222, 375, 294336, 235684,
    32313, 100208, 20486, 145310, 92689, 237447, 185657, 253254, 36666, 102700, 49496, 70095,
    165437, 85297, 92441, 294273, 45706, 110280, 1407, 96074, 259508, 22299, 211325, 122065,
    116268, 154070, 154389, 86475, 55944, 37161, 92386, 9305, 230683, 96193, 143066, 281597,
    151989, 146081, 50990, 146110, 29295, 37321, 26254, 36883, 151285, 217158, 36940, 136831,
    189261, 86039, 41281, 54868, 181016, 208501, 34206, 30430, 279306, 4274, 62580, 130583, 72228,
    63488, 248401, 208357, 122655, 55577, 144713, 188425, 122658, 265216, 229785, 56426, 278436,
    43125, 6816, 247026, 7076, 275202, 205702, 281206, 149594, 227040, 262899, 212898, 127586,
    244364, 156300]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [69883, 240037, 25286, 94129, 69917, 20180, 69965, 27264, 49821, 198461, 277657, 69989, 82189,
    31673, 109794, 28315, 70256, 70033, 31740, 70401, 27280, 25384, 92689, 141206, 218, 184939,
    91173, 45706, 25587, 8555, 107460, 189006, 157, 150807, 79237, 59275, 25492, 130373, 228168,
    375, 8289, 185657, 115966, 8893, 75092, 470, 9936, 36193, 35846, 79669, 183642, 280361, 70241,
    171867, 110093, 20486, 142166, 960, 31700, 85297, 95966, 70564, 35240, 9345, 92441, 48526,
    115871, 52370, 116773, 52710, 31917, 245995, 1407, 85510, 145551, 52426, 28889, 96074, 9332,
    261500, 60471, 30008, 232067, 230683, 94592, 212089, 8968, 38888, 26095, 168344, 208124,
    81988, 53532, 145810, 208501, 13830, 97222, 221617, 72773, 151093, 3088, 71073, 74818, 96193,
    203355, 21139, 39694, 92711, 3112, 91477, 116366, 60685, 29165, 93025, 91238, 224281, 259508,
    26491, 122065, 222387, 280428, 261088, 281368, 118993, 11819, 91292, 35313, 217158, 2471,
    169606, 86039, 86475, 75495, 181016, 229288, 41726, 12183, 41384, 30404, 63259, 72824, 143596,
    257745, 232490, 237762, 122177, 27616, 12709, 2919, 224961, 78246, 224988, 232540, 112013,
    55630, 5109, 112034, 208633, 12943, 188429, 122658, 249297, 9305, 52588, 1302, 137815, 52621,
    26355, 197009, 246193, 185744, 124178, 198079, 265274, 189277, 235702, 141479, 72533, 173822,
    205783, 206016, 124241, 21828, 276060, 61911, 193441, 146069, 146081, 123452, 207088, 85787,
    241784, 86223, 110643, 204724, 189208, 2192, 50990, 146110, 26199, 110724, 26588, 189325,
    154693, 40138, 47460, 76265, 29295, 26628, 34050, 100555, 169036, 23215, 23216, 152213,
    261590, 36883, 168862, 189261, 109592, 41281, 97165, 34206, 204809, 32957, 112286, 131848,
    55078, 30430, 63217, 158589, 37508, 63360, 2816, 218141, 244816, 117417, 156998, 62692,
    260538, 63488, 283237, 63951, 248395, 173521, 27907, 104198, 76339, 105398, 120828, 208370,
    55527, 287539, 182338, 22115, 152711, 93827, 54220, 46517, 271297, 14279, 232669, 265308,
    200156, 14384, 256705, 106140, 98568, 280704, 159642, 170061, 87992, 168552, 287741, 294364,
    266948, 5977, 229785, 112998, 66443, 56426, 236310, 242838, 88581, 264261, 43125, 6931,
    233711, 209807, 294375, 275202, 81615, 264654, 187673, 294048, 230031, 281206, 149436, 201889,
    237386, 17310, 201922, 262582, 164935, 227040, 44558, 270401, 57829, 294392, 294409, 134724,
    204023, 266060, 195906, 240008, 68867, 294254, 171485, 127471, 18518, 262899, 18558, 243647,
    212898, 294424, 265031, 36288, 234611, 265106, 115522, 178504, 45331, 279420, 294435, 74318,
    294457, 127873, 69467, 74366, 294470, 292979, 294487]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [3, 35, 73, 69932, 35171, 203158, 8390, 143012, 69968, 20559, 70326, 92304, 92342, 8841, 118266,
    76943, 237463, 288617, 85371, 8508, 211151, 33341, 154029, 198626, 26327, 39804, 168390,
    70229, 21342, 70441, 156500, 224227, 137316, 3722, 230710, 179210, 81178, 152662, 25536, 230,
    92386, 1016, 27403, 102604, 60126, 70791, 1071, 82462, 120071, 128308, 74889, 60529, 141450,
    60863, 46020, 34006, 110602, 206397, 135871, 135416, 130497, 29210, 129717, 80509, 230836,
    158286, 91632, 234991, 287108, 204908, 152391, 232161, 138750, 291864, 246311, 101050, 54169,
    220058, 42360, 42619, 233171, 272244, 220257, 240767, 117651, 143375, 7123, 260201, 81677,
    164995, 157360, 171193]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [3, 36304, 35, 73, 69932, 8390, 35171, 69968, 203158, 20559, 92342, 8841, 192629, 39298, 8508,
    33341, 115946, 230, 21342, 50923, 70441, 39804, 1604, 53049, 25536, 1016, 198717, 27403,
    198626, 166086, 39899, 8935, 1071, 281597, 191427, 29210, 168955, 196411, 154681, 129717,
    11123, 208060, 80509, 137091, 137316, 287108, 76284, 62268, 152391, 138750, 246311, 61828,
    4514, 179210, 55577, 152662, 32579, 220257, 282823, 92188, 143375, 294511, 245056, 7696,
    81677, 164995, 171193]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [36304, 47951, 74541, 35171, 143012, 58959, 8390, 70208, 25344, 150787, 27459, 185596, 59456,
    118529, 92342, 95151, 8180, 75812, 32305, 25403, 198508, 39296, 235684, 70378, 70366, 36412,
    203158, 165437, 110280, 85371, 70167, 120316, 230, 100208, 47313, 9550, 53049, 55944, 91632,
    25536, 96178, 27403, 102353, 39899, 1671, 39804, 1489, 294513, 191427, 135416, 168955, 174858,
    154681, 11121, 41227, 281617, 276502, 248151, 53612, 40214, 86269, 154389, 36940, 136831,
    116585, 206119, 131859, 119254, 138750, 62580, 152414, 249933, 62624, 263162, 40969, 232189,
    122655, 81178, 190778, 93975, 94902, 149403, 7710, 251297, 294538, 185273, 262885]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [35, 69932, 20246, 58959, 35163, 203158, 59124, 143012, 32305, 204292, 69968, 118145, 211151,
    185596, 150787, 25344, 20551, 118529, 174821, 85371, 118266, 118947, 8841, 91515, 240913,
    235684, 92380, 26327, 154029, 70229, 21342, 39804, 55944, 25536, 51712, 100208, 79336, 27403,
    102604, 129607, 156500, 218662, 53049, 91632, 234991, 152391, 152414, 146430, 249933, 62626,
    26931, 12512, 179210, 81178, 92386, 1016, 35263, 21120, 60112, 39899, 82462, 120071, 128308,
    1671, 100609, 261625, 60529, 138489, 124237, 143110, 60863, 11651, 135416, 29210, 154681,
    129717, 11121, 71278, 190591, 71853, 261634, 80509, 248151, 46306, 53612, 41243, 40214,
    136831, 72145, 204908, 62580, 12460, 40937, 55577, 101050, 190778, 49126, 261801, 242390,
    244844, 7123, 294552, 140905, 189605, 44806, 90529, 252620, 262885, 216185, 234653]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [36304, 25306, 79153, 25240, 81889, 74541, 25344, 49823, 33413, 114, 115822, 168006, 76739,
    8235, 25388, 349, 75868, 8332, 236047, 27459, 8372, 95475, 36348, 20451, 204303, 165419,
    35844, 184063, 33432, 32332, 51871, 20716, 79237, 20356, 8455, 25442, 50754, 80382, 28606,
    36421, 47592, 51885, 9028, 213071, 206981, 39237, 171824, 154549, 229196, 52006, 74734, 36412,
    728, 8925, 693, 82263, 115895, 102643, 211194, 25564, 168279, 8935, 52927, 70051, 27653,
    60377, 60471, 118229, 59612, 144430, 221536, 171867, 92711, 38814, 168795, 110220, 137776,
    102700, 198666, 93408, 214163, 36207, 185607, 163314, 9550, 9952, 82955, 91348, 21027, 189016,
    80254, 237494, 118614, 103107, 288244, 231981, 189029, 181510, 39525, 165489, 39859, 59591,
    59758, 85356, 52348, 28893, 151790, 277490, 1228, 154337, 59817, 32772, 92543, 45947, 82425,
    76020, 145586, 257653, 243893, 71705, 169545, 71062, 48569, 212524, 206726, 168960, 214084,
    144196, 26628, 22429, 121502, 230467, 147007, 184175, 10791, 70925, 61911, 61256, 116386,
    221677, 146818, 144097, 257429, 39929, 135965, 77257, 45898, 86274, 154977, 116930, 289884,
    276309, 95280, 10910, 21591, 197087, 22994, 204464, 142882, 219341, 265536, 237041, 3346,
    10409, 230984, 110647, 77476, 110724, 157652, 247976, 37269, 111239, 128256, 107597, 10229,
    151585, 53097, 10747, 61595, 217320, 97139, 158050, 242157, 41669, 33827, 143147, 169631,
    224484, 23483, 37564, 53960, 242175, 248161, 30493, 236136, 191382, 2816, 12416, 232175,
    285966, 124956, 83333, 5056, 265568, 138450, 75583, 37769, 13692, 112034, 218269, 260741,
    14041, 59702, 230423, 257666, 77959, 77466, 196411, 197062, 154681, 281368, 86875, 85954,
    163521, 122538, 252261, 265564, 124259, 96948, 78007, 95350, 294564, 32859, 94682, 12007,
    219636, 53754, 232235, 182132, 117059, 13216, 2581, 172536, 169074, 72765, 208538, 55043,
    33845, 12217, 76274, 62268, 185920, 13293, 228998, 55093, 199262, 78093, 183736, 103333,
    107855, 83696, 97304, 83716, 236153, 261609, 147104, 112358, 138717, 294587, 116660, 41445,
    83824, 105350, 112469, 175753, 27933, 145884, 76329, 147358, 61817, 55470, 252516, 73027,
    112660, 104263, 232323, 97730, 119290, 87404, 3059, 185215, 55672, 259163, 37161, 112049,
    131547, 22136, 131787, 35986, 36808, 230748, 129921, 111385, 208182, 141524, 136788, 111410,
    217521, 172055, 144217, 194303, 108935, 12070, 11450, 141545, 72047, 242041, 63169, 248382,
    62341, 129801, 78174, 141413, 12368, 143596, 244604, 237677, 61705, 237762, 229618, 204955,
    131730, 83283, 154117, 128455, 246285, 263215, 97513, 97567, 237011, 120784, 245043, 158800,
    249614, 12745, 93826, 83918, 105477, 83081, 96918, 83967, 83362, 119078, 252139, 42772,
    250417, 139968, 179600, 233393, 235369, 93199, 267198, 43094, 240885, 130070, 294085, 293301,
    293327, 194166, 78522, 265701, 113157, 280862, 84430, 276642, 269885, 142004, 294598, 142761,
    6756, 294612, 209623, 220390, 133560, 193087, 254817, 193102, 294635, 254926, 209720, 88721,
    253312, 160676, 173110, 282055, 93235, 121867, 265788, 277598, 155750, 263521, 160732, 259957,
    34675, 238539, 198312, 43886, 88899, 28116, 293419, 179737, 166997, 56826, 43923, 294654,
    284673, 113656, 275180, 294667, 260009, 80123, 113746, 288812, 283016, 294674, 89173, 231646,
    233830, 38174, 57116, 265941, 57178, 229959, 229030, 287927, 294691, 226830, 114126, 260623,
    262489, 73927, 272032, 294714, 16951, 275298, 164871, 283429, 89648, 57675, 114428]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [255234, 36063, 275985, 245056, 187648, 149335, 212408, 268928, 195692, 264697, 221009, 122913,
    161705, 266015, 262605, 44558, 143453, 293636, 153621, 187850, 212418, 237270, 161858, 17656,
    149817, 252355, 258507, 268949, 294726, 267683, 294750, 287001, 294753, 127253, 266069,
    129667, 260997, 267722, 294769, 253330, 98930, 171278, 58222, 294784, 273840, 79551, 167103,
    294815, 115100, 212262, 68731, 99106, 262783, 252073, 251431, 278932, 234374, 90538, 275548,
    18366, 179993, 212971, 34882, 185266, 99288, 99306, 294816, 210615, 218056, 222895, 162425,
    185301, 190674, 95784, 128853, 127642, 31551, 272097, 188138, 106933, 196803, 18854, 134946,
    294844, 211802, 294858, 265360, 127729, 79061, 107034, 101443, 294877, 99651, 294882, 121373,
    279057, 227823, 268212, 193228, 162911, 287421, 58762, 178758, 272163, 178777, 19874, 135233,
    252097, 69770, 185577, 69836, 234857]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [30, 240034, 84736, 20101, 35171, 58987, 154029, 32313, 25537, 20241, 118671, 92976, 192629,
    75029, 70140, 27280, 49462, 198461, 51160, 228178, 492, 198509, 35204, 20751, 123747, 207907,
    8553, 120316, 59353, 154574, 75812, 36460, 223595, 218104, 70344, 130985, 94146, 224069,
    223960, 39298, 624, 20559, 8390, 94163, 470, 8528, 108575, 20574, 70240, 91515, 237446, 31701,
    32682, 1429, 60344, 120419, 280361, 94382, 93053, 33970, 122349, 9656, 212308, 74653, 9305,
    145392, 143735, 135322, 266600, 145424, 30020, 116225, 145644, 9694, 70791, 9147, 222639,
    180765, 228208, 9886, 205988, 47639, 21828, 82919, 198626, 110060, 76122, 52754, 151227, 1561,
    110093, 28969, 204459, 168955, 71905, 110280, 60105, 224141, 93376, 198717, 47293, 28730,
    145459, 59635, 21401, 240178, 76850, 121634, 145504, 77203, 79885, 50077, 265505, 246068,
    94619, 40502, 154693, 50849, 137795, 166668, 34051, 95316, 71469, 123633, 22446, 179079, 2494,
    137312, 237636, 206532, 27883, 131899, 48977, 175539, 77612, 152290, 158748, 55545, 29401,
    22925, 23706, 13756, 1035, 154786, 29426, 50905, 47340, 31917, 102665, 48464, 110386, 38875,
    237030, 26095, 1604, 28621, 79663, 235722, 281597, 276493, 194412, 172212, 95646, 86223,
    54370, 120680, 71290, 234940, 1844, 86228, 36851, 152101, 110839, 281617, 271504, 154933,
    247995, 21945, 167193, 166704, 243964, 47476, 285918, 169026, 175305, 11306, 108621, 41277,
    2469, 117050, 53812, 184604, 2557, 265415, 100935, 86563, 22590, 124398, 208201, 107881,
    83214, 4195, 13949, 211282, 107971, 40930, 49030, 62774, 151742, 37078, 152589, 12687, 179198,
    37108, 117433, 232189, 174001, 63573, 11591, 51065, 62906, 87145, 12889, 83934, 125703,
    294900, 226225, 264261, 15750, 259856, 235414, 293328, 125991, 282718, 15854, 265715, 66804,
    272765, 213022, 177093, 262267, 222284, 244486, 293432, 16310, 294922, 138099, 206494, 149436,
    144059, 161713, 264777, 153550, 121182, 251287, 255635, 36068, 234197, 264873, 294939, 142787,
    285928, 262887, 293803, 264928, 259217, 276240, 294958, 202666, 180041, 181451, 123398, 36288]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [204283, 69919, 92295, 49453, 69932, 76704, 8243, 147, 116003, 49480, 217116, 20270, 21050,
    28503, 109928, 59515, 218, 142196, 38763, 102837, 168070, 31740, 82777, 59195, 25611, 184446,
    121693, 50025, 184464, 47229, 102353, 21547, 235540, 228282, 11760, 117250, 197678, 223625,
    32433, 71187, 74804, 109952, 131117, 151118, 165473, 11056, 146176, 122522, 40546, 188452,
    109592, 29848, 221639, 2709, 131883, 55982, 230516, 55338, 248846, 87034, 156998, 154142,
    72290, 97650, 176945, 275031, 67150, 155713, 233658, 243398, 243553, 99315, 294965]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [204283, 69919, 92295, 49453, 69932, 25573, 25473, 184045, 8243, 147, 28323, 116003, 20270,
    115915, 59195, 102546, 85236, 31874, 20695, 80457, 198005, 25824, 25611, 109928, 102353,
    74849, 102837, 1361, 151118, 235540, 180800, 228282, 245919, 55982, 203610, 197678, 33230,
    70208, 32433, 71187, 50025, 184464, 131117, 21547, 22186, 173749, 61019, 40546, 188452,
    122596, 53886, 30403, 221639, 2709, 131883, 193814, 117250, 248846, 87034, 130000, 29906,
    72290, 97650, 56575, 28015, 176945, 67150, 182969, 127084, 99315]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [69932, 25573, 25473, 184045, 115915, 25533, 115850, 76685, 28323, 147, 178, 203153, 47965,
    294980, 35555, 32296, 59195, 171820, 25403, 142196, 31874, 180800, 25611, 20695, 50025,
    102839, 3112, 1653, 279999, 228282, 198005, 33230, 76698, 70208, 25812, 70167, 71187, 9162,
    151118, 235540, 40546, 55982, 203610, 4062, 39011, 197678, 32433, 184464, 102353, 1903, 1489,
    22186, 95912, 2049, 60613, 53532, 245919, 122522, 10617, 75410, 188452, 122596, 53886, 30403,
    221639, 2709, 167235, 193814, 78209, 112413, 86675, 29906, 97650, 286285, 285485, 67150,
    130462, 180325, 182969, 134723, 99315, 136928, 74245]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [204283, 69919, 76704, 178, 142196, 20270, 9086, 21050, 31740, 31898, 76698, 31874, 115876,
    49480, 25611, 39573, 1653, 137995, 33230, 70167, 59527, 184464, 47229, 102353, 3112, 245919,
    122522, 55982, 32433, 71187, 74804, 120272, 157553, 208110, 52597, 52492, 1489, 53207, 2049,
    11056, 151467, 261504, 230349, 10617, 40605, 141563, 41384, 29848, 221639, 2709, 40687,
    193814, 236982, 154142, 293275, 248452, 193015, 56575, 28015, 275031, 155713, 197488, 249259,
    167047, 265182, 243553, 262935, 234453]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [16, 240034, 84736, 20101, 92295, 25361, 184045, 39187, 203153, 25573, 192629, 25473, 115915,
    75029, 25533, 115850, 49462, 51712, 92976, 28323, 492, 36637, 33230, 20241, 51160, 123747,
    75812, 121985, 85236, 27452, 59353, 198461, 294980, 624, 20695, 224069, 130985, 94156, 245794,
    32682, 218104, 198509, 32433, 36460, 1653, 20559, 70208, 94163, 59195, 223960, 31701, 39298,
    222639, 123842, 110169, 52450, 31874, 59125, 144444, 135322, 60344, 198005, 70463, 8528,
    93349, 165461, 9886, 95912, 180800, 118311, 25824, 25611, 71187, 9305, 93053, 33980, 52444,
    143735, 85615, 180765, 1232, 235540, 94382, 49496, 110363, 93376, 1016, 50025, 145644, 47293,
    145392, 102837, 22186, 76850, 59916, 151118, 80457, 121634, 166048, 36721, 276493, 241962,
    70167, 108575, 110280, 60105, 59995, 82921, 184464, 198626, 9694, 31917, 100351, 46178, 59635,
    151227, 1361, 83011, 228208, 145504, 235722, 10948, 77203, 231808, 173749, 29211, 54370,
    71123, 179079, 40546, 108621, 41277, 237636, 22590, 96510, 2709, 189835, 167235, 55982, 27883,
    203610, 48977, 4062, 152290, 39011, 286285, 11591, 21678, 198717, 29426, 50905, 102665, 59688,
    154354, 70791, 74849, 76122, 107489, 110386, 52754, 1903, 79663, 205988, 172180, 11009, 38961,
    246068, 71290, 120398, 230457, 138262, 53522, 152078, 40502, 123902, 234940, 245919, 271455,
    110839, 281617, 271504, 248151, 154933, 163402, 247995, 21945, 167193, 253485, 196930, 75410,
    169026, 188452, 192839, 122596, 34166, 2557, 294994, 222670, 53886, 116641, 26789, 11457,
    206532, 54012, 193814, 182197, 175539, 206382, 13949, 78217, 104819, 204935, 124793, 169434,
    86666, 62774, 197678, 152589, 179198, 37108, 232179, 167278, 121652, 224960, 174001, 63573,
    72310, 146610, 29957, 22925, 87145, 96889, 208244, 37808, 112026, 29994, 83934, 261376, 4747,
    83388, 285485, 269704, 286308, 28015, 282718, 66804, 272765, 277707, 113383, 262267, 130462,
    286321, 180325, 182969, 138099, 260149, 67972, 220896, 127084, 153550, 134723, 58026, 230105,
    162305, 234384, 271670, 262885, 227428, 99315, 270762, 74245, 207881, 295020]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [69932, 69919, 35171, 147, 118671, 20751, 58987, 8243, 116003, 154029, 102546, 27280, 154574,
    8390, 171820, 1561, 120316, 70344, 75959, 228282, 92342, 207907, 109928, 198023, 116225,
    28730, 228225, 229244, 28798, 154693, 95316, 131899, 75852, 154772, 1429, 71673, 48464, 29453,
    221717, 281597, 172212, 22446, 2494, 86897, 32950, 265415, 221639, 124398, 236070, 248846,
    107881, 87034, 36015, 40991, 97650, 56575, 137903, 15750, 125991, 293432, 144059]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20081, 69932, 58987, 92355, 116003, 35862, 234889, 109775, 102546, 27280, 515, 27380, 118187,
    171820, 120316, 144392, 109835, 75852, 75959, 196907, 28798, 29453, 153972, 116225, 71673,
    1561, 21041, 21823, 470, 118569, 70344, 116218, 118221, 228225, 110012, 84866, 204608, 192795,
    221717, 61945, 131563, 145840, 204305, 40991, 97650, 13664, 37826, 125964, 200926, 137903,
    204399, 125991, 274879, 295032, 295052, 295058, 144059, 239805]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20081, 31691, 81912, 20751, 234889, 51440, 109835, 515, 194191, 109775, 178, 76685, 25403,
    239919, 115882, 93306, 70344, 204568, 21041, 75959, 28798, 144392, 207907, 153972, 137984,
    196907, 31784, 8563, 116218, 145676, 104595, 118221, 93405, 110012, 47639, 221711, 61945,
    180435, 122185, 274265, 13664, 200926, 274879, 177093, 173126, 256407]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [69932, 35171, 20751, 35555, 109775, 234889, 223595, 25403, 27280, 76698, 35212, 171820, 1561,
    32313, 76685, 120316, 70344, 204568, 207907, 153972, 118221, 93405, 28798, 192795, 2494, 8553,
    470, 118569, 1429, 48464, 110012, 100299, 47639, 146740, 172212, 61945, 145840, 190727, 86897,
    212994, 167311, 163876, 37455, 124398, 107881, 97650, 12889, 294900, 194916, 238293, 259797,
    15750, 125991, 274879, 177093, 295058, 226979, 144059, 44776, 165231, 227393]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [20081, 16, 240034, 20101, 173481, 32296, 81912, 8248, 25533, 203153, 76685, 178, 47965, 184045,
    115850, 25537, 75031, 51712, 115915, 20751, 109775, 33230, 59353, 51160, 94156, 25403, 168018,
    20695, 25473, 36637, 25579, 93306, 20574, 224069, 150943, 31701, 79323, 94163, 36460, 153972,
    70167, 28798, 51440, 207907, 154323, 27452, 31784, 8528, 25611, 110012, 1653, 165461, 70208,
    118221, 21041, 110095, 48727, 36721, 145504, 118311, 70463, 59125, 49496, 60105, 84866,
    204568, 194191, 151118, 235540, 83011, 116641, 9936, 110363, 47340, 46178, 1309, 1688, 154622,
    80457, 180376, 221711, 276493, 196374, 120453, 234940, 245919, 193478, 167235, 55982, 203610,
    152290, 39011, 13949, 111105, 249815, 122185, 174954, 232297, 184532, 71180, 167278, 55605,
    144712, 261376, 110280, 21678, 29426, 59688, 154354, 217969, 145392, 107489, 151189, 102839,
    151204, 70831, 151227, 1903, 25864, 22186, 1361, 79663, 146740, 77937, 2049, 77203, 11009,
    254034, 2114, 131225, 60613, 95646, 137075, 157789, 48738, 71853, 61945, 199044, 84950,
    154922, 53532, 40502, 260734, 71880, 85915, 26223, 163402, 247995, 21945, 40546, 180435,
    22590, 189835, 193814, 30499, 46358, 129390, 12401, 78217, 124793, 86666, 62774, 271905,
    249937, 151742, 158738, 188526, 179198, 117433, 121652, 158463, 174001, 2966, 272278, 13756,
    269079, 230563, 201159, 274879, 177093, 78567, 80103, 220410, 257389, 262267, 129209, 250834,
    130462, 222284, 88844, 170614, 173126, 160811, 56844, 117785, 182969, 57578, 38311, 256407,
    179901, 117833, 17665, 44776, 134723, 295086, 235523, 260410, 150155]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [8180, 25361, 49462, 32682, 35171, 142196, 120316, 75812, 39298, 20559, 492, 32432, 36384,
    218104, 76698, 223960, 70344, 180765, 135322, 40044, 35555, 35212, 25824, 198717, 82921,
    47293, 9147, 228208, 235722, 204459, 54370, 2709, 206423, 286285, 192629, 9305, 9694, 102665,
    52597, 116342, 48464, 70791, 50923, 76850, 20854, 9886, 166048, 205988, 172180, 193690,
    172212, 71123, 137795, 196930, 206532, 131899, 40706, 63870, 182197, 232179, 63573, 11591,
    32431, 22925, 87145, 2946, 12889, 83388, 200924, 66804, 272765, 138099, 153550, 136928,
    227510]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [25361, 69946, 31691, 75798, 49462, 109835, 79252, 32676, 20559, 234889, 123747, 100269, 35862,
    75812, 115876, 492, 223960, 523, 33483, 144392, 218104, 151133, 50025, 137984, 77046, 180765,
    25824, 8563, 104595, 198717, 82921, 47228, 102665, 116342, 239919, 54370, 286285, 36384,
    118569, 145676, 9694, 50923, 74849, 76850, 20854, 9886, 172180, 13011, 193690, 86223, 2333,
    110529, 82289, 40706, 182197, 22644, 146547, 274265, 63575, 146610, 22925, 87145, 259650,
    139073, 4747, 83388, 200924, 66804, 272765, 254811, 153356, 153550, 164983, 90261, 58026,
    234446]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31662, 25361, 36333, 75798, 79252, 31691, 32676, 92295, 69946, 234889, 142196, 100269, 35862,
    75812, 115876, 109833, 33483, 20921, 59241, 523, 145676, 40044, 110292, 104595, 47228, 52597,
    116342, 168827, 77046, 26398, 239919, 61322, 142912, 492, 25824, 8563, 8492, 52683, 82921,
    39573, 50923, 20854, 21176, 13011, 193690, 216327, 231466, 188324, 22594, 41004, 146610,
    259650, 83388, 295097, 254811, 153356, 259946, 160772, 290055, 255550, 164983, 90261, 121221,
    8068]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8180, 69946, 75798, 79252, 35171, 142196, 120316, 100269, 523, 35555, 115876, 25812, 218104,
    70344, 35862, 8221, 36384, 8563, 223960, 102830, 77046, 180765, 135320, 198717, 47228, 79206,
    9147, 9785, 239919, 21768, 61322, 131899, 192629, 70095, 245995, 39573, 145645, 93045, 52597,
    212089, 48464, 203355, 33970, 168827, 21176, 21828, 193690, 79885, 122064, 30112, 137795,
    206532, 146321, 62580, 61764, 32431, 22925, 12889, 200911, 66804, 113299, 34660, 254811,
    153356, 259940, 295119, 255550, 153550, 141072]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16, 35555, 35171, 8180, 203153, 32313, 230, 81912, 118663, 192629, 115850, 75031, 115915,
    28323, 25533, 25537, 75812, 25403, 70140, 33230, 76685, 178, 142196, 76698, 228178, 202,
    70208, 31701, 79669, 49462, 32432, 20751, 223960, 154574, 20695, 207907, 94156, 218104,
    120316, 70344, 35212, 39296, 93306, 70791, 76850, 92342, 25812, 25611, 94382, 203355, 52754,
    1653, 470, 245995, 198717, 9147, 85594, 22186, 283453, 70167, 60105, 21678, 39573, 3112,
    156844, 180765, 151118, 9886, 205988, 53207, 79885, 108575, 49496, 154786, 102830, 1903,
    85580, 1489, 196338, 83011, 204459, 122064, 50077, 60613, 54370, 1844, 152087, 50849, 166668,
    120471, 37321, 184604, 27883, 246328, 32431, 1035, 39747, 28730, 52597, 145415, 21401, 26095,
    91477, 95646, 232031, 199044, 138262, 71328, 245919, 260734, 86228, 219545, 137795, 281617,
    53593, 33713, 122522, 285918, 2494, 221758, 163645, 30363, 55936, 78072, 131859, 248733,
    116641, 193478, 146321, 55982, 131899, 48977, 174954, 158738, 97642, 121648, 11591, 29401,
    87145, 144712, 13756, 110282, 9936, 93045, 48464, 53175, 2049, 11009, 156720, 151954, 254034,
    85736, 191427, 172212, 131225, 26542, 259555, 154922, 168289, 53532, 40502, 32514, 47460,
    146897, 248151, 23114, 10617, 123633, 246251, 21945, 243960, 169054, 175305, 261590, 169360,
    229588, 3654, 169397, 37455, 124108, 222656, 237636, 197948, 37503, 22590, 124398, 206532,
    206423, 118353, 151601, 193814, 30499, 63870, 182197, 46358, 263686, 83214, 206382, 63357,
    39011, 12415, 122185, 86666, 86675, 271919, 12687, 151301, 96831, 37108, 117433, 118624,
    22925, 12889, 112024, 169187, 83934, 103541, 112712, 23714, 97750, 125703, 266310, 250438,
    122241, 274752, 264261, 66804, 220410, 143560, 222284, 195249, 265852, 226843, 260108, 293595,
    128762, 212038, 263558, 264873, 134723, 295086, 295131, 235523, 142787, 138122, 287403,
    268984, 262885, 293787, 293803, 213850, 279018, 276240, 99427, 136928, 288775, 192528, 119744,
    293981, 295148, 178866, 19988, 128179, 268057]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [240034, 84736, 20101, 173481, 27264, 58964, 154029, 8161, 70033, 198461, 92976, 27280, 157,
    224069, 8553, 32682, 115876, 94163, 130985, 59353, 9086, 31810, 237446, 20574, 47179, 82919,
    143735, 21050, 60344, 33689, 31740, 1561, 137995, 168756, 9656, 8528, 36456, 47229, 157553,
    198626, 135322, 22446, 179079, 13949, 174001, 50905, 208110, 102353, 47293, 76122, 151227,
    237030, 38888, 240178, 46215, 222639, 77203, 281597, 128296, 120680, 36851, 152101, 271504,
    230349, 247995, 167193, 41277, 2469, 137312, 183713, 2557, 265415, 101740, 236982, 62774,
    249937, 151742, 29906, 179198, 61828, 63573, 224693, 224709, 293275, 193015, 236345, 293336,
    238391, 249259, 231108, 238600, 167047, 153550, 117835, 168634, 84716, 213836, 202666, 234453,
    180041]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [240034, 20101, 173481, 154029, 92976, 184045, 25579, 198461, 47965, 27280, 20559, 51160, 31874,
    121985, 224069, 32682, 36637, 8553, 59353, 109775, 25473, 168018, 154323, 130985, 94163,
    130475, 143735, 51712, 492, 20574, 110012, 135322, 228208, 95912, 180800, 237446, 8528, 36460,
    82919, 50905, 79206, 198626, 1429, 145392, 237030, 222639, 28798, 198753, 145504, 196374,
    110839, 247995, 40546, 167311, 206124, 174001, 153972, 110363, 47293, 9694, 110060, 102665,
    46178, 59688, 76122, 151227, 26360, 28621, 235722, 146740, 2114, 120680, 61945, 234940,
    271504, 29295, 22446, 163402, 190727, 137312, 122596, 2557, 265415, 30403, 167235, 4062,
    152290, 13949, 62774, 249937, 151742, 188526, 179198, 167278, 63573, 224693, 23706, 88448,
    78567, 130462, 295154, 238600, 295176, 295186, 182969, 138099, 153550, 117833, 99315, 294958,
    234453]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [240034, 27264, 173481, 69946, 8248, 217458, 25579, 47965, 76646, 51160, 115876, 224069, 75798,
    154323, 94163, 110012, 109775, 25473, 168018, 59353, 150943, 211166, 180800, 33689, 8528,
    20574, 80814, 21176, 31784, 36460, 118221, 194191, 198753, 135320, 95912, 259542, 13949,
    36384, 153972, 70095, 48727, 79206, 46178, 217969, 237031, 82861, 222639, 137995, 131100,
    116089, 180376, 196374, 154974, 10628, 247995, 78047, 167311, 184532, 110363, 157553, 59688,
    1309, 70692, 168827, 77203, 193690, 222387, 234940, 271504, 190727, 167191, 191237, 224353,
    136831, 183713, 83648, 248363, 53900, 55113, 167235, 101740, 129390, 124494, 62550, 62580,
    62774, 249937, 151742, 179198, 257287, 61828, 167278, 184624, 158463, 97698, 2946, 23706,
    88448, 201159, 78567, 201421, 257146, 212251, 295186, 182969, 38311, 153550, 117833, 141141,
    90603, 106814, 213836, 285755]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [84736, 173481, 27264, 69946, 25579, 8161, 228168, 92976, 154323, 47965, 217458, 115876, 145250,
    70095, 130985, 47179, 150943, 214153, 109775, 120419, 59353, 130475, 110012, 26393, 27280,
    85523, 33689, 36384, 36456, 48727, 47229, 102353, 237031, 168756, 9903, 36667, 55577, 237447,
    70692, 137995, 137091, 22446, 173974, 2946, 110292, 192727, 208110, 47293, 85510, 110060,
    46178, 154354, 38888, 22299, 193690, 245694, 206037, 120680, 222387, 26616, 169295, 167191,
    166704, 224353, 136831, 78047, 183713, 204809, 62286, 55113, 48955, 101740, 80736, 12314,
    129390, 124494, 62550, 62580, 97582, 249937, 184532, 257287, 61828, 167278, 190778, 107750,
    224715, 88448, 220379, 201159, 78567, 201421, 182969, 153550, 121182, 168634, 295201, 262813,
    171485, 287453, 262935, 213836, 287058, 264988, 213871, 202658, 285755, 185030, 99969, 150665,
    79130, 118129]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [36304, 30, 35555, 115850, 35171, 69946, 75798, 173481, 33413, 8221, 115822, 168006, 82234,
    25579, 109775, 115915, 109809, 236047, 32313, 47967, 8248, 81912, 25533, 35846, 33434, 70208,
    142196, 115831, 33230, 115876, 76685, 203153, 217458, 198538, 92342, 36384, 36460, 25446,
    49542, 207907, 20426, 206575, 28572, 102643, 178, 168018, 20751, 154549, 20695, 102331, 9028,
    121711, 123746, 93306, 123774, 150943, 70378, 21678, 163314, 212089, 70925, 221536, 221557,
    198658, 93408, 180800, 33689, 131100, 82686, 110292, 1337, 237031, 192727, 118221, 102830,
    196338, 60417, 154622, 145342, 110173, 135320, 47393, 9147, 203281, 83011, 9645, 103107,
    175191, 47313, 52370, 100351, 39859, 38814, 21176, 70502, 180376, 39747, 71062, 222675, 70831,
    39525, 79206, 39573, 92707, 1649, 131000, 48727, 71202, 184084, 52597, 116140, 21348, 52413,
    145415, 100603, 23002, 259542, 2106, 212096, 254034, 61361, 137795, 86246, 169012, 208266,
    173974, 107489, 59758, 110384, 82425, 76020, 168344, 212524, 1594, 204478, 196374, 193690,
    93446, 222704, 259526, 10466, 271722, 26616, 53065, 285918, 77549, 224353, 54602, 208089,
    128349, 52749, 207718, 52494, 70441, 70692, 1903, 91477, 85594, 85580, 168827, 50186, 21768,
    53144, 2049, 213658, 219333, 61002, 95646, 259555, 61322, 95526, 145801, 30106, 154935,
    191237, 101725, 171912, 82001, 117059, 112248, 30363, 208649, 41704, 62268, 124342, 116641,
    158386, 80960, 259603, 158655, 12401, 72927, 130598, 112465, 41006, 97582, 174954, 37078,
    151301, 158463, 277934, 118624, 71631, 87181, 205885, 191225, 61929, 211221, 144101, 110647,
    61028, 189206, 214084, 77257, 167191, 243960, 77285, 169360, 167311, 63169, 55001, 41367,
    185911, 212643, 248723, 221644, 103314, 248818, 48955, 137253, 129390, 4194, 39011, 124469,
    124494, 96651, 213735, 147173, 39039, 244783, 111808, 112413, 128455, 62675, 259664, 173529,
    61764, 122185, 271905, 169655, 184532, 83333, 167278, 93808, 49114, 112660, 22081, 5076,
    13756, 96918, 130618, 55716, 61630, 3623, 37455, 222656, 184024, 22594, 138959, 97296, 280385,
    63333, 191380, 147104, 77642, 279469, 62550, 249815, 295231, 130583, 82646, 2897, 260532,
    40969, 37683, 40348, 93797, 12737, 295245, 93512, 86761, 120828, 112013, 132045, 185201,
    232364, 218269, 72371, 239464, 37161, 88414, 6061, 194853, 295248, 250431, 88448, 295275,
    266105, 269702, 236310, 133332, 295281, 264240, 259782, 295310, 264267, 6367, 259823, 84369,
    240349, 120885, 200894, 133443, 205412, 229841, 141969, 238333, 215121, 217607, 233502, 43360,
    113184, 295326, 215222, 246843, 137665, 259875, 275776, 222949, 201159, 78567, 195047, 201196,
    238440, 192256, 220410, 43541, 214102, 155592, 193408, 128547, 272771, 295342, 220531, 223027,
    170566, 67132, 16184, 295352, 222284, 81569, 170614, 121867, 295361, 259946, 259957, 34675,
    43847, 259973, 88884, 295378, 275914, 293432, 275932, 56844, 295406, 73706, 140546, 113580,
    252948, 136027, 260009, 133858, 113746, 284481, 283397, 89265, 38160, 195494, 216983, 295415,
    260619, 212251, 222553, 57357, 260108, 89537, 210021, 164883, 50557, 48223, 295427, 164906,
    114442, 235871, 7604, 68029, 260160, 295441, 290605, 251246, 195732, 260230, 295467, 260249,
    220985, 179851, 177726, 290055, 263357, 221092, 277883, 243320, 255550, 90101, 265210, 260346,
    255688, 294408, 134723, 295483, 270509, 90249, 235521, 260377, 260410, 267722, 262813, 293725,
    165154, 68867, 294254, 18379, 223799, 287403, 287453, 295501, 99288, 90603, 262885]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [106814, 245314, 295510, 295533, 287058, 245885, 207266, 295551, 69059, 99427, 213871, 106897,
    202696, 272117, 50699, 69165, 183323, 285944, 192482, 150081, 127697, 295565, 162649, 291293,
    221370, 294882, 241597, 288830, 234627, 210799, 256240, 45387, 45403, 210864, 45430, 263066,
    295575, 178691, 273727, 150525, 275708, 121624, 268502, 270986, 295595, 234802, 256604,
    178876, 79130, 81863, 212378, 69855, 273730]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [25240, 79153, 74541, 8161, 49823, 27264, 75031, 28323, 25388, 25344, 8180, 70140, 183660,
    118663, 154323, 25403, 228178, 92689, 47151, 31701, 70095, 27459, 51848, 184063, 237447,
    70282, 204559, 28844, 25611, 142819, 79669, 25812, 470, 20356, 211194, 70344, 1489, 144430,
    120316, 663, 46178, 48478, 120432, 128990, 137995, 116089, 178947, 102700, 3112, 156844,
    212509, 207962, 214153, 222690, 20451, 204303, 9550, 203355, 151790, 1228, 119859, 70167,
    49496, 94156, 110282, 60471, 110012, 45947, 53207, 9936, 9952, 52927, 77476, 72640, 144204,
    53593, 222400, 13869, 78074, 111027, 239506, 62580, 121648, 55577, 194388, 245995, 157553,
    59612, 10988, 218221, 53423, 206734, 230984, 36775, 206037, 122506, 203553, 291314, 199044,
    260734, 214203, 47460, 247976, 37269, 33713, 180416, 230378, 37321, 146271, 136831, 97139,
    158050, 55936, 76274, 131859, 3905, 53960, 206159, 83696, 236788, 12314, 107698, 4973, 222371,
    281635, 130801, 72228, 249937, 158738, 100708, 87147, 144712, 75583, 120846, 97730, 93045,
    28730, 11009, 22299, 61256, 60619, 222387, 53532, 245919, 71880, 248151, 128256, 116930,
    185187, 78047, 183713, 184604, 229588, 204809, 63773, 188492, 53900, 169631, 193374, 123200,
    46142, 48929, 146321, 55982, 118353, 286376, 260431, 86595, 243918, 175664, 112354, 119254,
    186113, 40930, 295611, 244041, 97567, 145884, 145896, 96831, 117433, 257287, 61828, 55470,
    32431, 190778, 49657, 260741, 83967, 131547, 131787, 125703, 128496, 92902, 295616, 294156,
    284920, 240497, 140157, 194166, 78522, 130081, 24366, 295633, 187050, 295649, 177128, 51108,
    66960, 187190, 201421, 265788, 155750, 117591, 295119, 269950, 260032, 57116, 7330, 226843,
    16951, 118426, 114255, 257421, 44473, 221009, 266015, 260712, 294208, 161858, 134659, 295674,
    168634, 260969, 294750, 295201, 127253, 44886, 129667, 179993, 171485, 185266, 259293, 293787,
    222895, 167861, 295690, 213836, 162425, 190674, 31551, 99482, 188138, 288756, 285147, 99651,
    245864, 292490, 268212, 119744, 234790, 100169]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [47951, 31662, 230, 228168, 272317, 114, 202, 76739, 25536, 150807, 58959, 8332, 91173, 294336,
    192629, 82263, 349, 20494, 28606, 109845, 194191, 26127, 95920, 8925, 218104, 123868, 26393,
    150852, 60377, 85510, 79885, 241926, 115895, 728, 211166, 85342, 118229, 85523, 22186, 48422,
    151989, 191427, 120680, 2206, 152087, 45898, 10229, 169074, 143147, 228998, 158378, 74734,
    21139, 85356, 52754, 26095, 76850, 257653, 85564, 9903, 71819, 119841, 151954, 172212, 50077,
    120471, 23114, 100518, 91292, 166704, 154389, 2494, 30404, 13293, 23483, 101822, 151601,
    109457, 2816, 61817, 12784, 246328, 175612, 83362, 268910, 125847, 43094, 295698, 295717,
    294187, 209942, 222837, 237268, 234416, 134946]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [35862, 114, 230, 8235, 76743, 25537, 36333, 36348, 82263, 523, 130963, 31784, 192629, 8332,
    21098, 51871, 100225, 206981, 60377, 217969, 222639, 168795, 207983, 36207, 156437, 349,
    28606, 100269, 213071, 80814, 280354, 143735, 231939, 95912, 48422, 207898, 115895, 153972,
    8925, 218104, 47228, 79885, 241926, 79252, 85342, 145645, 85510, 118229, 45965, 102839, 25864,
    71705, 77046, 261145, 259509, 191427, 121445, 2206, 62186, 242147, 29795, 206382, 63357,
    232323, 79237, 8455, 211166, 74734, 59688, 52894, 85356, 26095, 85625, 22186, 257653, 75948,
    11735, 257429, 40502, 208154, 86833, 86228, 23114, 21945, 45898, 188324, 2557, 2581, 169397,
    211386, 143147, 13293, 228998, 101822, 214450, 244596, 274136, 107946, 72869, 120573, 4217,
    72253, 146534, 182228, 179198, 61817, 5056, 12889, 13692, 14041, 259163, 83362, 22136, 142004,
    113299, 254811, 153356, 173126, 32642, 16354, 261231, 255234, 57786, 267462, 44794, 141072,
    138122, 141141, 104386, 134946, 135233, 185577]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [204284, 20081, 35862, 198454, 272317, 114, 31662, 76739, 25536, 31784, 8339, 185597, 20494,
    100269, 130963, 51871, 8455, 280354, 70873, 77046, 26393, 122335, 207986, 145325, 21041,
    49475, 145232, 79252, 47228, 28889, 9903, 121445, 219424, 108857, 207898, 8925, 211166, 85342,
    217969, 25864, 75948, 85638, 151989, 257428, 110687, 40546, 41262, 166706, 172323, 214450,
    40709, 63347, 72869, 175370, 83812, 211958, 146534, 248766, 274845, 142004, 295738, 57786,
    267462, 295746, 291623, 68342, 295762]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [204284, 20098, 35862, 84738, 31662, 51786, 272317, 228168, 25536, 58959, 91173, 20494, 168679,
    222, 84804, 36333, 218102, 79252, 130963, 150807, 280354, 70873, 85523, 26127, 123868, 95920,
    77046, 26393, 33597, 163205, 120680, 207898, 211166, 92386, 47228, 85510, 85625, 28737,
    207986, 85564, 110687, 34189, 158378, 96178, 165682, 10004, 151989, 191427, 152087, 37239,
    120471, 100526, 91292, 166704, 10228, 62184, 83694, 30404, 214450, 151601, 235077, 143178,
    274226, 249933, 146534, 268910, 295776, 280293, 274845, 294187, 276583, 222837, 68342]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [20081, 25240, 79153, 74541, 35862, 114, 75031, 25344, 95475, 165419, 109833, 76739, 25403,
    36333, 31784, 184063, 36637, 51160, 154323, 8455, 36340, 523, 8332, 48032, 130963, 27459,
    240110, 109845, 25611, 50754, 8563, 142818, 663, 79252, 20356, 211194, 204303, 8925, 280354,
    20451, 51871, 94156, 211166, 74734, 165461, 231939, 207898, 70167, 185607, 153972, 100269,
    49496, 110012, 217969, 71705, 102700, 237494, 48422, 60473, 168835, 60377, 46178, 52894,
    84866, 1688, 116814, 204568, 77046, 21041, 156437, 110282, 110363, 47228, 102839, 59612,
    25864, 118614, 10058, 25937, 92543, 145645, 59688, 39694, 28893, 22186, 110486, 77450, 218221,
    60613, 286390, 71278, 199044, 40502, 35922, 208154, 260734, 23077, 219545, 110979, 260431,
    193814, 206382, 244596, 120754, 274138, 62580, 141643, 130805, 204341, 158738, 54104, 5056,
    123476, 2966, 260741, 22136, 9936, 96178, 85342, 9952, 1309, 45947, 59591, 45965, 85356,
    151204, 123112, 151790, 243893, 230423, 197087, 221717, 206734, 257429, 137075, 48738, 229505,
    53532, 116449, 247976, 82289, 40546, 188324, 172323, 121502, 10791, 55815, 22590, 193478,
    3905, 48929, 53960, 78093, 214450, 83696, 37579, 62341, 136270, 107946, 12416, 122148, 141629,
    72869, 120573, 41445, 151660, 244816, 117378, 223103, 130522, 83283, 13507, 146434, 224951,
    71157, 145884, 146534, 145896, 182228, 179198, 117433, 41829, 103541, 259163, 83362, 276845,
    285502, 261290, 200911, 274845, 194166, 142004, 193323, 113299, 192198, 187050, 206451, 80103,
    254811, 187144, 51128, 254926, 295798, 187190, 223769, 153356, 155750, 173126, 32642, 6931,
    295119, 295813, 226466, 295838, 289412, 295850, 57792, 275985, 126918, 121593, 288002, 295859,
    221009, 38311, 153487, 195822, 261356, 153643, 179901, 17665, 44776, 44794, 234253, 295086,
    141072, 253065, 294750, 134785, 127253, 161946, 44886, 272133, 295762, 285141, 227715, 245603,
    205861, 295872, 295902, 163004, 135233, 150761]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [240034, 198454, 8235, 49823, 32296, 76646, 8339, 25537, 70095, 8180, 349, 25388, 8443, 79237,
    213071, 59081, 8520, 36207, 25473, 94163, 25812, 8492, 8935, 213547, 207962, 192629, 70463,
    104595, 245995, 9550, 52866, 1228, 257653, 261145, 53207, 470, 203355, 52348, 93581, 61256,
    234940, 10184, 157864, 166177, 206159, 146321, 83716, 107698, 131702, 252743, 97567, 154154,
    22058, 100708, 61817, 55470, 232323, 55605, 75583, 12889, 97730, 131787, 274857, 295097,
    34660, 50455, 262291, 114255, 44088, 293636, 188138, 134946, 99651]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [240034, 92295, 25361, 8235, 198454, 31662, 49823, 76646, 25388, 33483, 59144, 213071, 224069,
    59081, 26136, 25473, 94163, 8520, 95151, 20921, 204587, 75812, 70463, 8492, 9550, 166048,
    82861, 1228, 239919, 261145, 85638, 40044, 55706, 145676, 104595, 145392, 82955, 52348, 52866,
    2030, 93581, 131185, 231808, 151989, 29238, 244807, 234940, 110839, 41262, 47789, 83716,
    175678, 185417, 252743, 103534, 100708, 71180, 232323, 75583, 46514, 123498, 295097, 34660,
    50455, 88844, 240909, 160772, 238539, 155804, 195766, 262597, 260281, 295918, 8068, 188138,
    99651]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [240034, 92295, 25361, 8235, 198454, 31662, 8339, 185597, 8443, 38764, 59081, 47151, 59144,
    204587, 25473, 95151, 145232, 280077, 20921, 116003, 94163, 237447, 25812, 70463, 49475,
    52129, 80264, 52866, 207986, 239919, 8492, 104595, 39666, 52349, 82861, 207962, 36686, 2030,
    261145, 40044, 274245, 29277, 166667, 116503, 116206, 55706, 8520, 77367, 245995, 198633,
    1453, 151219, 145629, 53207, 131185, 151989, 29238, 246236, 234940, 86833, 110839, 41262,
    206159, 146321, 77589, 189957, 175678, 107698, 123235, 146431, 185417, 252743, 103534, 71180,
    62886, 199402, 97730, 84389, 201142, 34666, 50455, 67116, 240909, 279346, 155804, 201539,
    44088, 17002, 195766, 260281, 295674, 295918, 260952, 8068, 99651, 108464, 227693]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [204284, 27264, 92295, 31662, 198454, 25388, 185597, 8339, 183660, 8180, 94163, 47151, 20494,
    178947, 49475, 145232, 59144, 8492, 207986, 8520, 237447, 25812, 9550, 203355, 1489, 116503,
    54623, 86595, 105202, 185417, 280077, 145676, 9518, 1453, 52349, 1228, 93581, 53207, 151989,
    36775, 71880, 219424, 29277, 41262, 206159, 146321, 175678, 107698, 12500, 211958, 103534,
    295649, 34660, 51108, 50455, 114255, 188138, 295929]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [204284, 20081, 74541, 25240, 79153, 92295, 35862, 272317, 25470, 31662, 198454, 109833, 219203,
    36627, 95479, 31784, 20494, 36340, 47151, 237447, 8339, 51871, 8492, 94163, 36333, 25812,
    79252, 154323, 211194, 39446, 94146, 38764, 8563, 8925, 280354, 204303, 70163, 211166, 77046,
    120316, 280077, 100269, 28893, 204568, 21037, 49475, 207986, 36686, 178947, 207898, 51160,
    9936, 168835, 46178, 116814, 21041, 82993, 123826, 80264, 25937, 1282, 173764, 59688, 75069,
    52349, 82861, 137837, 77367, 145676, 39676, 70873, 21117, 217969, 145629, 116241, 25864,
    22186, 10004, 294513, 53207, 92760, 130555, 23079, 166667, 241928, 116503, 206159, 260431,
    105202, 189957, 244604, 141643, 223103, 185417, 252743, 128478, 74804, 96178, 9518, 85342,
    52894, 110012, 141234, 8988, 84866, 59591, 39694, 85625, 122335, 52830, 151790, 145325,
    291309, 85638, 131308, 131185, 110581, 218221, 156893, 151989, 36775, 137075, 229505, 29020,
    212589, 40546, 188324, 172327, 54674, 122471, 192887, 78093, 111027, 146321, 77589, 55357,
    175678, 107698, 237752, 40851, 72869, 244816, 130805, 175370, 83283, 211958, 253844, 103534,
    84389, 200911, 274845, 43413, 209584, 142004, 201127, 201142, 295945, 50455, 187190, 197808,
    262291, 291399, 223769, 153356, 114241, 291568, 57792, 244731, 134417, 149335, 288730, 243202,
    295746, 187754, 295957, 295978, 247614, 193138, 45086, 295993, 118880, 227693]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [8161, 51786, 27264, 25344, 8180, 70319, 75031, 9040, 183660, 1489, 26393, 20451, 54623, 86595,
    62580, 163718, 20356, 8455, 49496, 110282, 110363, 9550, 28722, 8935, 1218, 248151, 169054,
    108857, 3905, 53960, 279310, 274226, 72945, 204341, 145884, 291561, 295649, 295798, 155750,
    251261, 295762, 245603]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [76739, 25361, 154026, 25344, 203226, 9048, 70317, 75029, 59081, 74734, 116003, 70463, 102837,
    71705, 20450, 142818, 21483, 79889, 62580, 146431, 163718, 20356, 8455, 32361, 184464, 2030,
    198044, 197087, 40044, 29238, 286390, 71278, 169054, 116206, 3905, 53960, 204884, 120754,
    152308, 204341, 295798, 245854, 155750, 81615, 295762, 285141, 99651]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [51786, 70202, 27264, 234887, 59504, 8180, 223015, 70317, 75029, 59081, 203226, 9040, 25363,
    102837, 20450, 70463, 184464, 39698, 146431, 163718, 20356, 32361, 142818, 123149, 92402,
    205989, 198044, 40044, 29238, 110669, 199044, 108857, 228898, 116206, 204884, 152308, 274226,
    204341, 291561, 193087, 261444, 296005, 295762]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [74525, 58959, 8161, 51786, 27264, 25344, 8180, 32662, 234887, 36514, 59504, 75029, 70317,
    189166, 203226, 1489, 26393, 39698, 33597, 54619, 86595, 86694, 1218, 9903, 2030, 3366, 11093,
    169054, 288692, 108857, 274226, 62580, 163718, 223461, 291561, 255278, 210181, 251261]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [204284, 25240, 84738, 8161, 58959, 31662, 25470, 27264, 198454, 51786, 25536, 272317, 92689,
    219203, 25344, 189166, 154323, 129780, 8339, 36333, 20403, 70282, 20494, 8367, 8180, 47151,
    237447, 91173, 130963, 51652, 59061, 70140, 28844, 49496, 79252, 70319, 211194, 142819,
    100225, 25812, 84804, 77046, 218102, 120316, 9550, 25937, 222639, 207986, 91374, 49475, 39676,
    1489, 94156, 280354, 145325, 26393, 39698, 33597, 9903, 151038, 207898, 70873, 76109, 166508,
    82244, 28889, 165682, 10004, 256876, 54623, 45706, 80264, 116773, 21117, 21120, 25695, 173764,
    52349, 116814, 10988, 53207, 26470, 206037, 146271, 111027, 62580, 249937, 60098, 60006,
    157553, 31914, 85625, 122335, 156844, 1218, 11093, 257428, 123633, 40546, 288692, 154389,
    108857, 172525, 229588, 34189, 216365, 29795, 193374, 158378, 221772, 146351, 86595, 105202,
    107698, 4973, 40851, 239506, 274226, 83812, 147246, 146534, 145896, 74804, 245995, 96178,
    9518, 8988, 45965, 10971, 11009, 151936, 253955, 151989, 53423, 3366, 230984, 36775, 199044,
    53522, 33713, 128256, 212589, 166706, 10228, 37321, 268335, 169054, 116297, 147521, 54674,
    104694, 54868, 141563, 206108, 173899, 183713, 54922, 55936, 78074, 206145, 146325, 118361,
    260431, 40666, 3993, 109457, 214399, 175664, 72228, 63502, 169638, 152517, 248395, 86670,
    224951, 211958, 92902, 296020, 295776, 235368, 284920, 15698, 274845, 140157, 209584, 201083,
    130936, 295649, 220490, 16084, 291339, 67192, 43803, 114255, 57786, 288730, 243202, 295746,
    251261, 134543, 68342, 221205, 222895, 213836, 243676, 46819, 202627, 288756, 118880, 221404,
    204050, 227874, 127952]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [69883, 20098, 49823, 206559, 192687, 75031, 150807, 228178, 33529, 70623, 222, 31692, 178967,
    204303, 3112, 9310, 85527, 145295, 119859, 144204, 222400, 86694, 25388, 79669, 45947, 248685,
    13033, 62001, 119007, 100549, 116930, 86475, 76274, 169631, 111805, 244041, 145884, 95421,
    125875, 266446, 201421, 260712, 251473]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [20081, 79153, 74541, 20098, 35862, 92295, 31692, 75031, 39446, 51871, 20356, 94163, 168835,
    80800, 204303, 228178, 8925, 100269, 151790, 25388, 25864, 21041, 248685, 137837, 23079,
    236788, 20451, 51160, 211166, 9936, 212509, 82993, 110486, 85638, 218221, 144204, 37269,
    222400, 46142, 53960, 72869, 175370, 83283, 244041, 145884, 158800, 295945, 67116, 291623,
    150023, 262976]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [20081, 74541, 35862, 206559, 31692, 59205, 36514, 39446, 51160, 32662, 33529, 8925, 60382,
    80800, 70623, 316, 204303, 59504, 168835, 52588, 1282, 151790, 21322, 137837, 25330, 25640,
    85527, 25864, 71710, 23079, 144204, 214470, 86694, 45735, 102906, 84866, 154817, 82993,
    104529, 85638, 218221, 199461, 71888, 55779, 276372, 219690, 208569, 204884, 77658, 72869,
    223461, 176772, 43430, 201127, 197808, 140435, 264744, 291623, 90725, 243704, 221289]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [69883, 20081, 207114, 20098, 206559, 20310, 192687, 107460, 118527, 228178, 222, 31692, 8886,
    70623, 59504, 25388, 60382, 1527, 85527, 145295, 137837, 86694, 59099, 110060, 1282, 47439,
    82993, 10342, 222400, 62509, 194342, 244041, 71157, 145884, 201127, 201421, 260712]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [69883, 204284, 25286, 58959, 25344, 173483, 129780, 25388, 109794, 25536, 84766, 28315, 35844,
    76681, 92689, 45706, 141206, 32328, 91173, 198538, 79669, 198508, 150807, 228178, 95479,
    184939, 237447, 59125, 35212, 100208, 76698, 28403, 25587, 143012, 70167, 25564, 36456, 8289,
    20494, 20757, 9030, 80393, 218168, 115946, 214128, 142166, 120316, 213525, 59294, 39338,
    75832, 235684, 165437, 180800, 33689, 28808, 38743, 60324, 221550, 171867, 9518, 25937,
    116773, 20883, 96012, 95966, 136585, 60265, 178967, 47639, 52413, 47439, 39804, 145295, 74804,
    9109, 9936, 85523, 168344, 28889, 192727, 48478, 156844, 80280, 27413, 21348, 21139, 207718,
    92386, 178981, 85510, 59758, 110384, 92707, 21284, 39694, 3112, 1106, 9318, 82244, 11705,
    221694, 212096, 151989, 52984, 174858, 110626, 206037, 120680, 130555, 53443, 48113, 41227,
    61377, 199044, 261088, 80307, 248151, 100555, 91292, 23178, 166694, 146271, 171912, 158216,
    265560, 131608, 111385, 191445, 94235, 157960, 111443, 142286, 194303, 230955, 240932, 12072,
    222640, 136831, 189261, 172525, 208501, 221617, 124679, 186053, 86563, 30404, 55078, 102977,
    119254, 77674, 274226, 208001, 224526, 124237, 1718, 144314, 137183, 72483, 206014, 100487,
    124017, 22255, 228372, 143066, 77941, 22299, 277435, 83480, 151936, 138303, 53236, 85736,
    194414, 123452, 11056, 54304, 221673, 61028, 36775, 71278, 190591, 10430, 2298, 10442, 145810,
    146120, 152087, 26616, 50849, 29295, 119007, 120471, 123633, 33559, 154070, 116930, 154389,
    83558, 142269, 36954, 12027, 172488, 237110, 54841, 223685, 63146, 86039, 54868, 72728,
    212994, 204809, 3696, 103247, 63807, 158355, 249423, 3851, 213598, 13486, 62580, 191411,
    130579, 205110, 249933, 72228, 260538, 63502, 120594, 169638, 151696, 97582, 237011, 91700,
    197009, 83426, 60529, 143110, 76185, 60582, 151418, 104565, 244584, 222730, 211325, 93592,
    53423, 154681, 77476, 11121, 222387, 2192, 205055, 168960, 76045, 276718, 71880, 26254,
    261590, 118715, 116975, 208461, 13091, 95350, 104728, 131502, 158520, 173988, 237098, 254024,
    184961, 129984, 77285, 206119, 80715, 37508, 72145, 152517, 248395, 173529, 152540, 122177,
    158748, 80035, 146547, 41078, 72471, 93025, 173822, 145735, 81988, 61907, 131215, 38961,
    259141, 37239, 130782, 63075, 26628, 71942, 47476, 23201, 152213, 214294, 168858, 228418,
    55001, 147246, 86666, 71157, 166134, 211958, 211925, 41066, 12709, 22058, 261685, 158881,
    125000, 14083, 261724, 261737, 34435, 30731, 296039, 296049, 158908, 101089, 261753, 208726,
    139215, 167385, 281380, 175905, 291454, 141791, 261770, 290770, 261782, 221843, 105690,
    261801, 293048, 208799, 214751, 296065, 244844, 42012, 196430, 208880, 186308, 296086, 64639,
    296103, 296114, 65088, 5519, 176270, 274508, 159546, 296136, 194626, 293213, 216567, 291456,
    65315, 280696, 164347, 261961, 261978, 263118, 296154, 112765, 261993, 215033, 296162, 212662,
    259718, 221931, 265604, 130047, 15440, 205384, 33073, 200866, 66199, 296183, 282682, 24249,
    37935, 267072, 285450, 262051, 296193, 198208, 180692, 286679, 15594, 31099, 262090, 262118,
    296211, 92902, 119334, 268910, 267121, 112998, 209424, 179600, 88478, 295616, 262137, 262169,
    233414, 95421, 242838, 125847, 43094, 43125, 6367, 295633, 130938, 133489, 295649, 272765,
    293350, 260649, 222949, 133535, 220388, 207796, 203863, 296237, 6816, 192332, 296247, 6836,
    192361, 279226, 140368, 195147, 256574, 295342, 296268, 285559, 140427, 88721, 282001, 296286,
    209746]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [250811, 201421, 246932, 43803, 260586, 296302, 271613, 242962, 190151, 262336, 197374, 123265,
    136484, 262357, 262374, 262396, 262405, 288868, 134030, 189487, 296313, 262432, 190909,
    244678, 251166, 67702, 260674, 209942, 119939, 195494, 270171, 7307, 7330, 271485, 136040,
    16820, 212243, 296325, 187616, 235871, 260149, 81615, 67978, 187673, 288730, 201768, 136504,
    179819, 296336, 296364, 179849, 284054, 161705, 144059, 262544, 187771, 263357, 262582,
    259428, 260712, 68308, 173264, 222837, 130752, 90137, 296381, 98934, 187971, 162013, 173293,
    273260, 253359, 290071, 210410, 79551, 296395, 212948, 219068, 162100, 262746, 296412, 262783,
    127330, 188038, 262796, 103885, 103913, 38464, 296417, 293748, 18366, 294254, 238983, 223799,
    171485, 259293, 205746, 262835, 18518, 296440, 262885, 227428, 106838, 262947, 128853, 106994,
    267845, 74251, 178382, 178384, 296460, 294882, 81802, 217915, 197896, 249748, 45365, 296479,
    180150, 74366, 227874, 178662, 162842, 90959, 221482, 183462, 273454, 293909, 263103, 228801,
    104097]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [16, 8140, 20098, 49821, 222, 45716, 8161, 228168, 20310, 27264, 32313, 204292, 70033, 231902,
    120419, 49480, 436, 115876, 59275, 20407, 31740, 121994, 8367, 25611, 104139, 217068, 728,
    8925, 39389, 32389, 36414, 102335, 25492, 8339, 70241, 107460, 470, 542, 293034, 185596,
    185657, 28624, 9332, 235881, 26393, 154618, 51712, 287524, 21050, 110349, 217049, 218655,
    253254, 261500, 38888, 128990, 85356, 123107, 70623, 52370, 157553, 74818, 85371, 46215,
    20849, 75964, 75131, 175190, 26868, 95262, 60471, 47229, 79336, 116324, 110060, 96193, 123876,
    85377, 52426, 1671, 1553, 10004, 12094, 91632, 83694, 158641, 143598, 239506, 232490, 279306,
    4274, 287193, 152414, 123466, 62626, 107987, 246296, 245638, 26327, 52492, 131117, 91477,
    235702, 208124, 11651, 230457, 76265, 248599, 53049, 232054, 46306, 37328, 30239, 289884,
    116585, 91459, 93660, 75495, 97165, 213373, 32957, 30367, 72773, 72824, 48163, 211308, 222371,
    291864, 263162, 263813, 199697, 41006, 76339, 93779, 96178, 116239, 30008, 21120, 52597,
    212089, 203355, 52722, 26355, 26095, 28621, 76850, 80562, 72398, 77848, 175225, 258740,
    185744, 29165, 218662, 265274, 206606, 280380, 151852, 248339, 296488, 189882, 246041, 147431,
    194156, 10893, 263180, 32005, 294513, 231993, 235722, 11677, 10978, 131812, 272344, 193441,
    77458, 232014, 85787, 86223, 61356, 50990, 26199, 263743, 71407, 53532, 47460, 151546, 247976,
    53593, 10589, 179078, 246251, 53618, 54570, 38820, 243960, 96174, 154743, 147007, 36902,
    41281, 2527, 34206, 167310, 29364, 29780, 265415, 259596, 131848, 55113, 63360, 239450, 72961,
    12460, 26931, 117417, 263215, 86610, 72991, 27907, 151774, 156558, 105398, 208357, 263237,
    296509, 159091, 206224, 200247, 296514, 296530, 220069, 106140, 244893, 291756, 81387, 139571,
    296552, 282917, 195075, 274151, 113363, 177171, 215317, 130134, 148876, 209720, 265908,
    296560, 296584, 161431, 277079, 73913, 293565, 294552, 293595, 253006, 205702, 210190, 296601,
    277279, 153617, 121182, 36079, 58375, 294538, 68867, 104387, 185273, 262899, 212878, 296612,
    213836, 296627, 213519, 212898, 294424, 184317, 19058, 293864, 156625]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [74541, 74525, 84736, 35119, 94129, 69917, 115800, 35163, 69965, 198461, 92983, 351, 198478,
    157, 211151, 8555, 69932, 91129, 52052, 20188, 35911, 118529, 59532, 52450, 150787, 70256,
    92402, 35597, 70140, 79237, 21342, 9523, 47312, 21659, 208110, 206503, 198079, 53077, 10617,
    41243, 40214, 221741, 23216, 2494, 169074, 234991, 107834, 78072, 32091, 218141, 12512,
    154414, 87045, 290173, 130878, 234653]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [74541, 84736, 94129, 81912, 35171, 49462, 69965, 27459, 69946, 8180, 79237, 157, 91129, 212482,
    85297, 35597, 28344, 25812, 52052, 9550, 35555, 75858, 49496, 2816, 218141, 70140, 236047,
    212524, 1594, 294273, 1910, 224281, 97139, 278111, 142196, 71187, 52356, 47313, 21659, 208110,
    9952, 154811, 1489, 83088, 122506, 281617, 198999, 41243, 37321, 35313, 86269, 55804, 10258,
    222400, 23216, 245439, 36940, 2494, 163645, 169074, 124719, 78072, 87045, 125158, 14279,
    293611, 149594, 262620, 296655, 234611]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [36304, 115800, 31662, 35163, 81912, 35171, 316, 206559, 102641, 49496, 35555, 75858, 151038,
    351, 192687, 115850, 69955, 70282, 69946, 25812, 52356, 9550, 110311, 128308, 237031, 266404,
    10466, 41243, 2816, 190764, 9310, 47313, 163314, 70925, 70433, 212524, 168827, 26470, 269293,
    213658, 61002, 281617, 53065, 10218, 124637, 37321, 86269, 208175, 10258, 288692, 102810,
    158013, 169360, 13866, 86521, 208649, 2642, 78072, 232412, 62298, 12579, 63506, 179189,
    100708, 296660, 226843, 293611, 165649, 289606, 161858, 210576, 157457]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [36304, 35119, 74525, 115800, 35163, 82197, 189006, 102641, 198478, 92983, 206559, 316, 192687,
    145342, 8319, 28344, 69965, 351, 70282, 59532, 52450, 104167, 69946, 79237, 206320, 25808,
    52356, 92814, 60112, 52712, 70925, 110311, 196332, 83016, 41243, 40214, 158013, 211940, 25330,
    198014, 49947, 47312, 92402, 21659, 27679, 145520, 1477, 70433, 53262, 53065, 53612, 10218,
    189340, 86269, 208175, 11293, 23216, 288692, 230847, 208649, 2642, 107834, 232412, 62298,
    131719, 27616, 249892, 100708, 279730, 296682, 148988, 188808, 296655, 234653]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [16, 36304, 74541, 31662, 25240, 49821, 228168, 81912, 222, 35555, 8161, 69946, 27264, 35171,
    120419, 25533, 20310, 8180, 82226, 33413, 28844, 92342, 436, 32313, 70140, 70208, 70282,
    25611, 49496, 115876, 470, 142196, 25812, 115850, 84804, 8925, 121711, 38709, 26393, 9550,
    110245, 128990, 253254, 21176, 211194, 163314, 70925, 45947, 245995, 47313, 52370, 102830,
    70441, 47229, 96193, 85356, 85580, 46215, 168827, 20849, 248791, 93660, 169360, 232412,
    248733, 257745, 51223, 194344, 287193, 60471, 157553, 71062, 116326, 203355, 52492, 237031,
    9147, 26095, 91477, 1594, 1489, 11677, 10978, 77926, 253955, 110647, 138262, 186011, 76265,
    281617, 53593, 36940, 83694, 117169, 239450, 239506, 279306, 222371, 107987, 237762, 130801,
    86675, 156533, 151301, 169655, 96831, 39747, 116140, 1903, 212524, 76850, 1649, 26470, 213658,
    254034, 75297, 237055, 50077, 122506, 291314, 54477, 47460, 53049, 247976, 37269, 128256,
    166704, 173866, 152190, 171890, 222400, 288692, 82001, 61630, 183713, 184604, 29364, 55936,
    188492, 72773, 78072, 129390, 158641, 237752, 2816, 100944, 291864, 63965, 199699, 41006,
    97567, 156558, 12745, 295245, 220276, 186835, 236310, 66493, 133321, 93199, 267207, 264261,
    130081, 78535, 294187, 194043, 249041, 222284, 121867, 265788, 263305, 259940, 155750, 233830,
    296693, 296708, 226843, 89445, 95098, 293611, 165649, 210190, 134543, 263606, 161858, 265210,
    293787, 222895, 295690, 213836, 296627, 185301, 234605, 296724, 265121, 244558]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [20098, 84736, 45716, 75812, 121994, 75858, 185596, 231902, 130985, 189006, 240913, 185657,
    31740, 107460, 49480, 36412, 154618, 33230, 212482, 27459, 728, 21050, 70623, 70033, 349,
    1553, 28621, 75964, 294273, 10004, 175190, 152013, 2494, 143596, 237677, 4274, 245638, 21659,
    92450, 52621, 52426, 38888, 294513, 231993, 50186, 191427, 172220, 116394, 154897, 10589,
    86475, 252712, 30363, 246296, 62748, 208357, 246712, 296748, 263621, 278436, 153351, 293595,
    205702, 121182, 259455, 58375, 262899, 295523, 213519, 212898, 19058, 244364]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [84736, 230, 109775, 79153, 75812, 75858, 25579, 192629, 231902, 236047, 154618, 33230, 102643,
    27459, 728, 9048, 145310, 168006, 349, 110282, 110292, 79944, 175190, 21768, 2494, 237677,
    124469, 118229, 46178, 212089, 70692, 52621, 76020, 52426, 48569, 1553, 196338, 83011, 70502,
    231993, 119841, 23002, 204478, 191427, 172220, 116394, 136616, 119859, 61361, 260734, 116457,
    72640, 45898, 10229, 75495, 97139, 30363, 13869, 37455, 169074, 76284, 131859, 62286, 124494,
    244041, 259664, 296020, 88448, 294067, 284920, 113312, 201159, 160628, 44314, 293595, 7604,
    221092, 294208, 294101, 288046, 90538, 90603, 295523, 290654, 245856, 244364]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8140, 20098, 84736, 8248, 109775, 349, 25579, 51774, 8367, 75798, 20403, 185657, 168006,
    102641, 212509, 70623, 180378, 33230, 110292, 96178, 8988, 10004, 110687, 124469, 124494,
    39525, 70873, 212089, 173764, 141234, 145415, 1453, 70692, 85594, 28737, 207986, 196336,
    70502, 269295, 53265, 207381, 93446, 96125, 253485, 30367, 76284, 244041, 259664, 12579,
    175741, 259879, 113312, 201157, 223562, 259957, 7604, 221092, 288046, 121180, 58375, 179993,
    210576, 90603, 106814, 295533, 244364, 275679]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8140, 20098, 45716, 109775, 206559, 231902, 121994, 349, 32389, 51774, 20407, 104139, 185657,
    75798, 49480, 542, 154618, 107460, 185596, 102641, 52426, 213081, 70623, 9310, 141234, 8988,
    85371, 75964, 10004, 175190, 4274, 245638, 316, 96178, 110060, 212089, 1453, 70831, 26355,
    28737, 269293, 11093, 189325, 151560, 232054, 96125, 10589, 75495, 208649, 263780, 48163,
    12579, 208357, 179189, 238471, 43708, 67719, 57382, 293595, 289606, 294101, 121180, 259455,
    58375, 104387, 210576, 90603, 213519, 184317, 107132]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [30, 36304, 8140, 20098, 25240, 31662, 81912, 8248, 222, 207898, 109775, 82234, 206559, 69946,
    20310, 33413, 32313, 27264, 28480, 35555, 8161, 102641, 49496, 28844, 51774, 8180, 316, 8367,
    59061, 20407, 35171, 115876, 36333, 118527, 75798, 121711, 8886, 109809, 70140, 192687,
    185657, 70282, 26393, 93076, 151038, 9550, 154622, 213081, 115850, 25812, 163314, 70925,
    207986, 253254, 39698, 104167, 107460, 39676, 20849, 70623, 103111, 180378, 96178, 52370,
    85371, 211213, 168827, 1649, 196336, 10004, 71888, 54623, 95262, 245995, 10058, 157553, 31914,
    212089, 141234, 8988, 102830, 70441, 116140, 1903, 9147, 1671, 1489, 28737, 26470, 10466,
    155228, 62001, 96125, 10600, 237607, 241428, 191253, 93660, 232412, 124469, 239506, 279310,
    107741, 111808, 245638, 93779, 12745, 295245, 179189, 110292, 9310, 39525, 39747, 110060,
    1453, 52494, 237031, 70502, 95298, 77926, 213658, 53265, 193688, 52965, 61002, 53425, 207381,
    172224, 83545, 208154, 245915, 245543, 75386, 54477, 34017, 151560, 212575, 137795, 281617,
    86246, 53593, 166537, 46069, 33713, 53065, 166704, 191237, 243960, 152176, 171890, 288692,
    82001, 86475, 185187, 61630, 213373, 54922, 216365, 30367, 86521, 104770, 62509, 100944,
    211308, 123466, 214525, 81117, 82646, 12579, 63965, 63506, 175741, 41006, 271905, 86694,
    156533, 146534, 156558, 208357, 93797, 201157, 187087, 257234, 220433, 249041, 81569, 67719,
    195469, 89445, 57382, 57439, 7604, 293611, 296762, 17382, 276583, 134543, 161858, 58375,
    210576, 90603, 222895, 213836, 127910, 210864, 296770]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [207114, 25533, 38709, 351, 45716, 120419, 231902, 49821, 189854, 32389, 185596, 142196, 128990,
    194344, 104139, 47229, 1527, 96193, 52426, 85356, 158013, 83694, 287193, 115800, 436, 470,
    116326, 26095, 276687, 10978, 269293, 204174, 47460, 10589, 116585, 97168, 263780, 78072,
    4274, 199697, 265908, 104387]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [84738, 25533, 38709, 70208, 33434, 49821, 228168, 142196, 25579, 120419, 118221, 217458,
    175191, 194344, 33230, 47229, 116326, 91374, 124494, 222371, 244041, 47313, 70873, 173764,
    39859, 85356, 75257, 93446, 253485, 222400, 34189, 83694, 72927, 287193, 244783, 199699,
    97567, 145896, 24366, 223562, 170614, 259946, 260230, 221092, 68342, 106814, 293787, 295533,
    234605, 282469, 45403]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [39160, 84738, 207114, 25533, 25470, 33434, 49475, 39392, 118221, 8373, 59504, 25579, 142196,
    189166, 130963, 60382, 1527, 52349, 175191, 91374, 137837, 124494, 194342, 115800, 47313,
    70873, 1282, 39859, 82993, 75257, 10342, 199152, 237586, 288785, 54602, 40851, 62526, 72927,
    145896, 201127, 177077, 68342, 45403]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [207114, 25470, 92983, 45716, 8373, 120419, 189854, 49821, 228273, 39392, 38771, 118223, 145390,
    52349, 59504, 115800, 189166, 50806, 60382, 1527, 85356, 240801, 158013, 83694, 194342,
    199697, 25330, 51652, 8339, 436, 104143, 116326, 92814, 1282, 96193, 26095, 276687, 83016,
    10978, 208033, 199152, 237586, 77512, 10589, 116585, 97168, 35721, 263780, 62526, 4274, 63905,
    104387, 245608]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [36304, 8140, 207114, 20098, 35119, 35163, 115800, 49821, 69946, 8161, 230855, 59024, 192660,
    51792, 51593, 81912, 25330, 222, 92983, 20310, 75798, 20407, 32313, 206559, 45716, 28480,
    49496, 316, 102641, 8180, 121994, 94458, 231902, 8373, 85253, 8339, 120419, 59241, 185596,
    104143, 28851, 115850, 115822, 59387, 93076, 8367, 288313, 25787, 204292, 351, 189854, 70136,
    70282, 185657, 192687, 436, 50806, 8886, 157557, 70925, 26393, 154622, 83016, 131028, 29081,
    123876, 31951, 197467, 213081, 36581, 25446, 1527, 74818, 96193, 207984, 253254, 189017,
    104167, 25808, 92814, 31914, 1477, 110311, 165798, 175190, 191253, 107460, 52356, 27679, 1453,
    276687, 70502, 208175, 11386, 163845, 245638, 95262, 9310, 47312, 47229, 145390, 27560,
    116326, 166508, 222673, 224119, 141242, 116140, 52426, 85371, 211213, 94477, 10004, 26470,
    146081, 232014, 55744, 266404, 157922, 46069, 96125, 10218, 86269, 82000, 92862, 199807,
    11395, 29742, 118746, 86425, 212616, 91459, 93660, 12094, 87218, 86521, 2642, 83694, 26868,
    63905, 252739, 21621, 199697, 93779, 71202, 1407, 77811, 168278, 30008, 92450, 25695, 52712,
    70433, 85356, 123107, 26355, 237031, 26095, 22164, 1671, 91477, 10978, 21828, 26183, 272344,
    158196, 207088, 204174, 244446, 206058, 246089, 151502, 281617, 53593, 116268, 107541, 46316,
    204176, 10589, 53065, 212591, 166704, 208266, 47381, 72682, 171890, 288692, 30237, 102810,
    124259, 11320, 120719, 219721, 172428, 63107, 86409, 191334, 204786, 232235, 37397, 163857,
    23449, 211258, 116585, 158013, 75495, 3623, 29780, 208653, 263780, 26902, 279306, 4274,
    100944, 211308, 107987, 151684, 12579, 63965, 27907, 147260, 175741, 271905, 86694, 249892,
    246398, 249857, 156558, 208357, 194782, 279599, 166989, 265620, 215079, 190817, 136861,
    117572, 257234, 238471, 143564, 143355, 288357, 67546, 240776, 183865, 57178, 57382, 17459,
    283342, 296790, 121180, 167078, 171295, 288295, 253503, 58375, 264889, 104387, 90603, 212890,
    296612, 184317, 210864]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [30, 74525, 69955, 49480, 82197, 198014, 59532, 154337, 27264, 36504, 110349, 70033, 28344,
    206320, 79237, 70533, 470, 60112, 75964, 41243, 40214, 232412, 211940, 92402, 59765, 38888,
    53319, 208033, 76265, 41281, 131848, 72773, 249815, 41006, 236997, 195075, 215317, 148876,
    148988, 265908, 296560, 161431, 296809, 213519, 212898]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [30, 31662, 49480, 115876, 198014, 154337, 27264, 36504, 293034, 39676, 8988, 470, 121711,
    75964, 232412, 35555, 163314, 1337, 38888, 52965, 208033, 223909, 54477, 76265, 38820, 243960,
    41281, 213373, 29364, 131848, 72773, 152414, 41006, 236997, 215317, 126172, 148988, 265908,
    296560, 161431, 296660, 161858, 296813, 213836, 213519, 212898, 107132, 101606]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [30, 25240, 31662, 59006, 33413, 207898, 198014, 59532, 36333, 171815, 121711, 39676, 25257,
    27264, 8248, 10058, 8988, 1899, 232412, 211940, 163314, 60382, 52965, 53319, 208033, 54477,
    33713, 97168, 112449, 41006, 157277, 161858, 213836, 288168]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [74525, 31662, 192646, 198583, 207898, 198014, 206320, 59532, 154337, 171815, 36504, 76907,
    59667, 36471, 39676, 1337, 36534, 41243, 25257, 59765, 60112, 8988, 228269, 144478, 53319,
    208033, 38820, 40214, 211386, 211940, 70533, 92402, 39745, 198773, 230683, 71684, 1302, 20977,
    128308, 168115, 110581, 52965, 54477, 76265, 278021, 141525, 103148, 208281, 269304, 72773,
    103500, 104886, 187087, 262291, 148988, 209882, 283394, 161431, 130203, 296823, 234309,
    287054, 212908]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (1, 0, 3) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,8,5) (1,0,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,8,7) (1,0,1) R02.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,8,1) (1,0,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,8,3) (1,0,1) R02.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,8,1) (1,0,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,8,3) (1,0,1) R02.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,4,1) (1,0,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,8,5) (1,0,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,8,7) (1,0,1) R02.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,4,3) (1,0,1) R02.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,8,-3) (1,0,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,8,-1) (1,0,1) R02.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,0,3) (7,8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,8,-7) (1,0,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,0,3) (5,8,-5) (1,0,1) R02.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,8,-7) (1,0,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,8,-5) (1,0,1) R02.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,4,-3) (1,0,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,0,3) (3,8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,8,-3) (1,0,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,8,-1) (1,0,1) R02.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,4,-1) (1,0,1) R02.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,0,3) (1,2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,8,-3) (1,0,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,8,-1) (1,0,1) R02.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,8,-7) (1,0,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,8,-5) (1,0,1) R02.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,8,-7) (1,0,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,8,-5) (1,0,1) R02.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,4,-3) (1,0,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,8,-3) (1,0,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,8,-1) (1,0,1) R02.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,4,-1) (1,0,1) R02.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,2,-1) (1,0,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,8,5) (1,0,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,8,7) (1,0,1) R02.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,8,1) (1,0,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,8,3) (1,0,1) R02.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,8,1) (1,0,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,8,3) (1,0,1) R02.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,4,1) (1,0,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (1,0,3) (-5,8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,8,5) (1,0,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (1,0,3) (-7,8,7) (1,0,1) R02.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (1,0,3) (-3,4,3) (1,0,1) R02.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (1,0,3) (-1,2,1) (1,0,1) R02.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,0,3) (0,1,0) (1,0,1) R02.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (1,0,3) (0,1,0) (1,0,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo3.R02.PosY
