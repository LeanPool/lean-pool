/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R02Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R02.PosX
/-- Packed bitset 0 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask0 : Nat := sunMask% [
  "fe4c6ff544f5f2f627faaeabf80021fffffff810a5f000a9f8f8a9f3333ffcceedfc4021f50fa1faaeaff9",
  "98eff0f5f1f00221ff3377f5e46ff2f6f3f75d5fffccfdf6f767f64465ff6445ffffffff44c4f646c5fefc",
  "ccf7555ffffffff64544f6f5c4feeeeeffdccff7f445f66666f77555ffcc4ff666f6fa0f2ffd4ff5faff27",
  "f81f25f99f9dfffffff80f84f80f84f9ff15f91f5ffcff44f80f04fcff84fbbfbg11/04f90f04f93f1ffbf",
  "f2ffa2ff6f6082ff544f5f6f223f4002ffc0021fffffffdf0a7f51ff1fefa23f5153ff4c665f4f023f501a",
  "1feaeabf558affffff1fffffff531f7f58f2ff666f7faf98ffdf5f4fffffff1f121fcf5c4fffffffff586f",
  "1f180f0f901f3f33ff6f7f6f2f100f4f180faffaaf1f18ffffffff0f304f1f395f1f10ff2f3f2ff4c6ff5c",
  "4f4f6ff67f20021g13/81084f11195f0fa00fffffff4474ff08000f545c4faaefaf1909ff0f400f00200f1",
  "f195f9880fffffffffbfdffd75fff3f777f3b373g14/33d5f131d1fff959f1315ff577f5f331f1ffb9d9fb",
  "bffbfffffff3f5d1f533f1f37377f1b17ff333f3f2084ff564fcfbf373f8206df8004ffffffff800f4f020",
  "eff0ffc0ffffffff6644f19f55f623eeffaeeaff32fff4f444f08240ff3155f1915ff333fbf2f8fff544f4",
  "f2f2f3f444f5f800g10/00f4fc88faf0f8f0f111fff4f6f4f020f0fffffffeeefef111fff0fff2f446fcff",
  "f1f5f980ffff2af2f2080ff544f4f2f223fc88a9f81410fffffff8508ff000f0f0f800fddddff4c6c4f2f0",
  "00f40188faffabf5109ff6f622f11331f13115f182fff222f6ffffffff44f4f2f22bf2f021f84000g13/4c",
  "4cff0fc00f15f1ff6464cf10001f447c4ffbfbbf1159ff2f480f113fff33337f1800ff6f3f2f77effffeef",
  "ef3f3f3f762f3fb22f6fffffffba2f6f766fef3fff3f3f3fffff6f6f722f2f7f3f2fbaefaf33ffff7f6f2f",
  "322f2f333f7fbaafff33ff2f6899fff44f5f6f2b3f40fb1fc40d0fffffffc8fdcf40090f6fab2f531dff44",
  "6d4fffffff401f0febebbf5f4dff4f6b0f446d4f53195f5809ffffffff2081ffffffff2f23ff3803ffa08f",
  "ffffffffa009ffa00bff2f81ff3333ff6475ff6545ff6019ffaaebff3119ff2f41g14/3f01fff3g124/3fb",
  "1ffffffff6f66ffff775f8fafafffffff8f394f1f3b1f0fa40f5f33ff4f746fff220f5f380fbfeaaffffff",
  "f8fec8f2ff22f1f33df1f21ff2f2f2g121/b999ff767f6f6f767f00121f8ff10fffffffe45ccf8a988f0fd",
  "08f5199ff66766f13111f40190faafaafb9d8ff0f504f22323f93115f1a11ff223f2g121/afafffddcfcfa",
  "fafffafafbf8b8f8fffffff8d9fcfa98f8f8f9f8f999fffcdefcf8f8f8ff9dffffbefaf998fffbfdf8fabb",
  "faffb9fdff98fffabafef32a2ff76ef6f2fa23fa3a63fa3a23fffffffa2aa6fa2be2fffffff3bbfff66e66",
  "f22a22fe2ba2fffffff33abff6ff6ff32a22ff3bb7f3aa2ff32bf2f71ffff555f5fff223f48021g13/d119",
  "5fcf888fcff88ff115ffc4f44f400f1f511b5ffffffff108ffff511f5f311f5311ff5824ffeaafaf2290ff",
  "544fffaf2aff0142ff8081ffffffffc008ff1108ff0f80ff951fff4464ff0f00ffffffffeeffff5138ff0f",
  "40ff88a8ff1311ff5f00ff222ffff4d4ff54df4fff7e7f44565fe6f66fffffffef5c7fccdccfcfd44f5555",
  "ff7777ffffffff445c4feeffef555cffcfdccfc5744f57555f5c54fffffff"]

/-- Packed bitset 1 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask1 : Nat := sunMask% [
  "f64c6ff544f5f2f223faaaabf80021fffffff810a5f000a1f8f8a9f3333ffcceedf00021f50fa1faaeabf9",
  "98aff0f5f1f00221ff3337f5c46ff2f2f3f75d5fffccfdf6f767f64465ff4445ffffffff44c4f646c5fefc",
  "ccf7555ffffffff64544f6f5c4feeeeef754cff7f445f66666f77555ffc44ff666f6fa0f2ffd4ff5faff27",
  "f81f25f99f9dfffffff80f84f80f84f9ff15f91f1ffcff44f80f04fcff84fbbfbg11/04f90f04f93f1ffbf",
  "f2ffa2ff6f6082ff544f5f6f223f4002ffc0021fffffffdf0a7f51ff1f6fa23f5113ff44665f4f023f501a",
  "1feaeabf510affffff1fffffff531f7f58f2ff666f7faf98ff5f5f4fffffff1f121fcf544fffffffff186f",
  "1f180f0f901f3f33ff6f7f6f0f100f4f180faffaaf1f18ffffffff0f300f1f315f1f10ff2f3f2ff4c6ff54",
  "4f4f6ff67f00021g13/81084f11191f0fa00fffffff4474ff00000f545c4faaefaf1109ff0f400f00200f1",
  "f115f1800ffffffffbbfdff575fff3f373f33373g14/33d5f131d1fff951f1315ff577f5f131f1fdb9d9fb",
  "bffbfffffff1f551f133f1f33377f1b17ff333f3f2084ff544f4f3f373f00061f8004ffffffff800f4f000",
  "eff0ff40ffffffff4644f11f51f623e2ffaeeaff32fff4f444f00240ff3155f1915ff333f3f2f8fff544f4",
  "f2f2f3f444f5f800g10/00f4f888faf0f8f0f111fff4f6f4f000f0fffffffeeefef111fff0fff2f446f4ff",
  "f1f5f180ffff22f2f2080ff544f4f2f223f888a9f81010fffffff8108ff000f0f0f800fddddff44644f0f0",
  "00f40180faffabf1109ff2f622f11331f13115f182fff222f2ffffffff44f4f2f223f0f021f80000g13/44",
  "4cff0f800f11f1ff44644f10001f447c4ffbfbbf1119ff0f400f113fff33337f1800ff2f3f2f77effffeef",
  "ef3f3f3f322f3fb22f2fffffffb22f6f766f6f3fbf3f3f3fffff6f6f322f2f7f3f2fbaefaf33ffff3f6f2f",
  "322f2f333f7fbaafff33ff2f6099fff44f5f6f2b3f40fb1fc0090fffffffc8f9cf40090f6fab2f5119ff44",
  "6d4fffffff401f0febebbf5f4dff4f6b0f446d4f53195f5809ffffffff2081ffffffff2f23ff3003ffa00f",
  "ffffffffa009ff200bff2f81ff3333ff6475ff6545ff6019ffaaebff3119ff2f41g14/3f01fff3g124/3fb",
  "1ffffffff6f66ffff775f8fafafffffff8f394f1f3b1f0fa00f1f33ff4f746fff220f5f380fbfeaaffffff",
  "f8fe88f2ff22f1f335f1f21ff2f2f2g121/b999ff767f6f6f767f00121f8ff10fffffffc45c4f88988f0f9",
  "00f1111ff66766f11111f40190faafaaf9998ff0f500f22323f13115f1a11ff223f2g121/abafffddcfcfa",
  "fafbfafafbf898f8fffffff899fcf898f8f8f9f8f999fffcdefcf8f8f8ff99ffffbefaf998fff9fdf8fabb",
  "faffb9fdff98fffabafaf32a2ff76ef6f2fa23f23a23fa3a23fffffffa2aa6f22ba2fffffff33bfff66e66",
  "f22a22f62ba2fffffff33abff6ff6ff32a22ff3b37f3aa2ff32bf2f71ffff555f5fff223f40021g13/d119",
  "5fcf888fcff88ff111ff44f44f400f1f511b1ffffffff108ffff511f5f311f5311ff5820ffeaafaf2090ff",
  "544fff2f22ff0102ff8001ffffffff8008ff1108ff0f80ff111fff4464ff0f00ffffffffeeffff1138ff0f",
  "40ff88a8ff1311ff1f00ff222ffff4d4ff545f4fff767f44565fe6f66fffffffcf5c7fccdccf4fd44f5555",
  "ff7777ffffffff445c4feeffef555cffcfdccf45744f57555f5c54fffffff"]

/-- Packed bitset 2 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask2 : Nat := sunMask% [
  "fffdfffffdfffffeeg10/ceg11/eg16/bg11/ceg10/eg11/dffffffeffffbg18/dffffffdg11/dg17/eg26",
  "/efdfffffffffeffeffffdg17/dfffffffffeg44/eg56/eg30/dfdfffffffffdfffffdfdg26/bg30/bg17/",
  "dg17/dg19/dg33/bg12/dffffddg28/bdfffffdg16/dg11/dfdg45/dg10/bfffffbbfffffdg155/cfcfffb",
  "fbfffdfdg15/eg25/dffffdfffefefffbefag16/cfffbbffffffdg16/dg11/dfdg33/dfffffffdffeg29/e",
  "ffffffdg10/efffffffdg10/aeg10/ddg40/ccg12/bfffbg18/dfffffffffebg11/eg17/eeg39/eeefffef",
  "eg16/eeg22/bg19/bg23/eg26/eg17/bg17/bg11/bffafffddg22/ddg27/b9dfffffdg18/bg16/dfffbbff",
  "ffffdg10/ddg10/bg58/eg13/dffffddg172/eg13/eg15/bg11/eg13/afffffffffeg25/ag123/ddg11/ef",
  "fffdg18/eg16/ddg29/cffffdcfffffeffffdffffffdffffffbg129/cfffffbg13/dg11/eg15/9fffffffd",
  "fffffffffdfffffeffffbag16/b9g10/bbg17/bebg21/eeeg14/bbg11/eg17/ag10/bfffffbg11/bg14/df",
  "fffebg38/bfffffffddffeg19/eg15/bfffffffdfffaffbfffddffffdfffffbeg10/ddg11/eg16/dffffff",
  "dg22/bcffffdcg11/dfffffdffffbfffffddffffdg47/ddg16/ddg23/dfffffdfffffdfffffff"]

/-- Packed bitset 3 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask3 : Nat := sunMask% [
  "fffdg23/dg29/bg66/dg101/dg189/bg66/dg53/bg48/dfffffdg28/dg47/dg10/bfffffbbfffffdg167/d",
  "g58/bg60/dg35/dg47/dg18/dg23/dg297/bg17/bg11/bg31/dg27/bfdg45/bfffffffdg10/ddg88/ddg38",
  "8/ddg16/dg35/ddg34/ddg10/dffffffdg184/9g28/bbg28/bbg106/bg11/bg119/bffffffddg22/ddg35/",
  "dg22/bfffffddg11/dfffffdffffbfffffddg52/ddg47/dfffffdfffffff"]

/-- Packed bitset 4 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask4 : Nat := sunMask% [
  "g27/eeg28/bg11/cg11/eg11/dffffffeffffbg18/dg75/efffffffdg17/dfffffffffeg246/dg53/bg48/",
  "dfffffdg28/dg47/dg10/bffffffbfffffdg155/eg64/efeffffeg18/eg40/dg35/dg47/dg10/eg73/eg45",
  "/eg227/bg11/bffffffddg22/ddg27/bbdg41/dfffbbffffffdg10/dg70/eg13/dffffdg203/bg186/dg53",
  "/dg29/cfffffdfffffeg11/dg136/eg47/9g23/efffffag28/bbg58/bbg11/eg34/bg71/bg31/eg23/dfff",
  "afffffffdg23/dg58/bcfffffdg11/dfffffdffffbfffffdg53/dg42/dfffffdfffffdfffffff"]

/-- Packed bitset 5 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask5 : Nat := sunMask% [
  "fffffffffdg47/bg35/dg30/dg83/dg17/dg142/dg11/dg34/bg48/dg17/dg53/bg47/bdfffffdg16/dg11",
  "/dg47/dg16/bffffffdg275/dg11/dg35/dg47/dg83/dg47/bg226/bg11/bffffffdg24/dg27/b9dfffffd",
  "g35/dfffbbffffffdg10/dg84/dffffdg389/ddg16/dg35/ddg29/dffffdg18/dg136/dg47/bg28/bg17/b",
  "9g10/bbg58/bbg46/bg11/bg67/dg39/bfffffffdfffbfffffffdg23/dg35/dg23/dfffffdg11/dfffffdf",
  "fffbfffffddffffdg47/ddg41/dfffffdfffffdfffffff"]

/-- Packed bitset 6 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask6 : Nat := sunMask% [
  "g27/eeg28/bg11/eeg10/eg23/bg94/effeg32/eg300/bg142/bffffffbg161/efffffbg65/eg154/eg73/",
  "eg12/bg32/eg30/eeg40/eg23/eg23/bg19/bg86/bg11/bffag56/bg26/bg20/bg282/eg55/afffffffffe",
  "g25/ag214/eg154/efffffbg41/bg23/efffffag28/bbg71/eg34/bg32/bg98/affbg87/bffffffeg22/bg",
  "122/"]

/-- Packed bitset 7 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask7 : Nat := sunMask% [
  "ffeeeffdfdfffffffffebeabfffaabfffffffdbdfdfceffffcf8affffffffdefedfcfef9ffefebfeaeffff",
  "fffffefdf9fdeaafffbbfffffffffefffffffddffffcg10/edeffffeg11/dffffeedffffccg16/dfffffdc",
  "fffeefffffccffffdcfffeeeffffddfffeccfffefffffbg16/ebfffffbg11/bg17/bg20/effbg14/effag1",
  "6/eefffffeeeffffefffffffffeeeeffffeg21/efeeg14/efeeffffffffeeefffffeeg21/efeffeeffffff",
  "99ffffdfdg15/dddg15/999ffff99fffbg11/dd9fff99bfffffffff99g11/dffffb9ffff99ffffbfbffece",
  "ffdfefffffffffeffa9g13/db9fdfdb99dfcfa8afffffffcefeffcfcceffeddefeaefafdf99ffefcf8g14/",
  "a8cfffffffffbfdffdfdg11/bfbg14/bbfdfdbdd9fffdddfdb9fffdfffdfffdf9fffffbg20/bbfffffbfff",
  "db9ffffbbfbfffffffffefffffffffdfafffff8cg10/9fffdf8ffffffcg10/edg10/beffffeg11/ccffdfe",
  "effff9dg20/dfcfdfffffffcfcfffff8g15/cf8fafcf8f8fdf9fffffffdfcfcf8g25/dfffffff9fffff8ff",
  "fffffaffa8fffffcfeffffffffa8e9fffcfag14/a8fcfff8e8fffdffffeeedfffce8ffe9eafffffffffaff",
  "fffeeaffbfffffb9ffffbaffffabg244/a99ffffefdfffffffcaff9fff8d8fffffffdbffdffaabafefabff",
  "dbbdffceeddffffffffe9fefefefbfdffdffefefbffeedfffb99ffda89fffffffffa8g16/ecfffffcg11/d",
  "fffff9fffef8ffffbbg11/cffffe9ffffaefffffffffefcg149/bdg32/dfbfdfdfbf9fffac8fdfbbffcffc",
  "ffffff9fffbaafffefffffffffefec8ffffeffdfffffdff9ffefbfag123/bfffffffefffffffcfba9ffff9",
  "8g11/dfeebbefeffaafdfb9ffeefeffdffd9ffeb9afefffeffff8ffeffdcffffaffdffdffdefdffefffag1",
  "27/dfcfeg14/bcfefffffffdf9fffeb9fafef9fafdb9fffcfefffffcfafffdffffbefafdf8fffffffeffbb",
  "ffffb9ffffbbffffbbg22/baffffbbbbfffffffffbfffffffaffffffffbbffffeefffffeffffefbbg20/ea",
  "bfffbbffffbfbfffabfaffbffffdfdfffffffffceceg14/dbdfffcff9ffcffffffbddfffefcffcfcfffffd",
  "bg10/d8ffffdffffff9ffdbdfffdaecfffaffffffb8ffdfefffffffffdfeafffffdffffffffdfbfffdfadf",
  "fcfacffdfffffcffcg14/efffffdfb9ffefecffffffffdff9ffdfa8ffefbg13/eg17/eg13/ceddffcfdfdf",
  "dfdg17/ddffeeffefdfdfffefdfcfffffffdfddffdfddfffffff"]

/-- Packed bitset 8 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask8 : Nat := sunMask% [
  "g27/eeg40/eg11/eg11/dffffffeffffbg17/ddffffeg17/eg41/dg10/eeffffffdffffdffffeffffffddf",
  "ffeeffffeg101/eg17/eg126/dg53/bg13/9g28/dfffffdffffbdg30/dg45/dg10/bffffff9dffffdg18/d",
  "g136/eg66/effffeg18/eg28/eg11/dg35/dg11/efeg33/dg130/eg246/ddg22/dddg26/bbdg24/bg14/ef",
  "dfffbbffffebdg10/dg65/cffffeffffffeg11/cg203/bg13/9ffffeg16/eefffffeg18/ag143/dg47/9g1",
  "6/eg30/bg129/efeg44/bbg11/cg11/efffffag16/b9g10/bbg58/bbg11/eg34/bg36/dg34/bddg10/cg17",
  "/dcffffdg11/dffffefcfffafffffffdg23/dg58/bdfffffcg11/dffffbcffffbg59/dg29/dfffffdg12/d",
  "fffffdfffffff"]

/-- Packed bitset 9 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask9 : Nat := sunMask% [
  "ffeg17/befffffeg10/bffffdfffffdfcg15/dfeg10/ag12/dffffeeg24/dg15/efeg23/dfffffeg23/eff",
  "fefffffffcfffffcfffefffffffdfffffefffeg22/eg57/eg20/eg17/eg126/9g41/bdg10/bg11/ddffffb",
  "g30/dffff9g11/eeffffefffffffffeg17/dbbfdfdffddfdfacag13/cfefefffffeffbffbfdfbdffffeg17",
  "/befffffffffbg35/bffdfffffffffdfdg15/dg59/eg11/afffffecg10/9fffdf9g29/beffffeg12/cffff",
  "eeffff9dg20/dfffdfffffffcfcg21/cf8fafdfcfcg13/cfcf8g33/9fffff8fffffffeffaffffffffeffff",
  "ffffa8edg20/effcfff9fcg17/dfffbeefffffffffbfffffeeg10/9ffffbaffffeg245/a9dffffffdfffff",
  "ffcbff9ffffddfffffffdbffdffeafag10/dg18/efffefbfdffdffffeffffeedffff9dffffcg11/ag16/ee",
  "g17/dg11/8ffffbbg17/bffffag12/cg149/bdg34/bfffffbfffffbd9fffbg13/9fffbg167/bfffffffeff",
  "fffffcfff9fffffdg13/efbfefffffafdfbfffffffffdfff9g11/eg19/dg15/eg127/dfffeg17/efffffff",
  "dfffffffffaffffffffbg14/ag11/bfdg24/bg29/bag17/bg16/bbg11/eg28/eefffffbffffbfffffeffef",
  "ffffffdg11/cfceg14/dfdfffffffffdfffffffddffffffffcfcg23/dg17/eeg10/bg35/bfffffbfffffbg",
  "35/bg23/bg19/eg17/eg13/cefdffdg30/effefdg20/dg13/"]

/-- Packed bitset 10 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask10 : Nat := sunMask% [
  "ffeffffdfdfffffffffefefffffag10/bffffdg18/effffcfeffffefffffeg12/dg10/bbg17/ddffffeg10",
  "/efeg21/efffffffeg16/dffffffefffeeg12/dg10/ddffffcg27/eg96/eg126/9dg23/dg16/dg11/bg48/",
  "dffff9dg10/dg34/bfffffbdffffffdg35/dffffdg16/bfdg136/eg17/bdg14/df9ffffffcg10/edg11/ef",
  "fffeg11/ccfffffeg28/cfffffffffcfcg21/cfffffcfffffdfdfffffffffcfcg35/dfffffeg10/eg17/ee",
  "g22/e9g11/dg11/dg35/9fffffaffffebg244/addg14/eg18/bfffffabg12/dffeeedg16/eg11/effffffd",
  "fffb9dffffcdfffffffffeag16/ecg27/efffffffbg16/efffffeeg11/cg149/bg41/bfffffffffdfbg59/",
  "bg125/bg15/cg23/efbfffefffffdfbfffffffffdg35/dg143/dfcg17/eg16/b9g10/bffffffefffffcg11",
  "/eg22/b9g10/bbg23/effffbg29/bbffffeefffffeffffeg29/bfffffbfffffag10/dg11/cfceg15/bg10/",
  "cffffffbddfffefcffcfcg18/dffffdg10/bfffffbecfffafffffffeg17/eg22/bfffeffeg41/eg16/beff",
  "ffbg46/eg35/eg25/dfffffdfffffff"]

/-- Packed bitset 11 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask11 : Nat := sunMask% [
  "g20/bfbbfffeg41/eg10/ag18/eafffbg24/eg70/eeg17/eg11/effffefffffbg17/bg59/bg14/effbg17/",
  "eg180/bg17/bbg52/eg12/bg46/efeffffffffbffffffbfffffefeg16/eg136/eg29/bg35/beffffeg11/e",
  "effffeeffffbg23/eg47/bg47/bfffffefffffffaffbg17/bffbg46/eeg22/eeffffffffbg11/eg245/bg5",
  "3/bg26/bg20/bfbfffffbfffffffffbbg65/efffffbffffbeg11/eg149/bg35/bg17/bbg17/bg35/bg130/",
  "bfffffffeg10/bbg33/bbg16/bbffffffeffffaffffffeffffbg18/ag131/eg44/bg38/effffffffbg54/b",
  "g16/bbg18/bg22/affffbfffffffbffffffeffbg53/bg12/effffffbg11/ag11/bg10/eefffaffffffbbff",
  "ffeg12/bg16/bg47/bbffffeg12/bffffebffffbg13/eg68/effeg11/eg24/"]

/-- Packed bitset 12 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask12 : Nat := sunMask% [
  "fefeeffffdfffafeefffffffffbfebffffffffbefffbf9fbffffffffbbfffffeeg11/efffbeeffffffff9f",
  "dfbf8ffebffbbg11/effffffdffffffdfeffeg11/eg12/efffffdffffefffffdg12/cffffefffffeeffffc",
  "ffffffdffffeeffffdg12/eg13/ag23/afffefbg11/bfffffffffeg11/eg51/cfdfffbfbfdfdffffbff9g1",
  "9/effefffbfffffffeffefeebffffffffbeebfdg19/dffffbfeffffefffffddg40/dfbfffffffffbg13/bg",
  "28/dffffbdfffffdg16/dfdfffffffffdfdg13/bbffffbfdfdffffdg14/bfdfdffffffffbffffbffdffffd",
  "ddfbfffdffffdfffbfdg136/cfcfffbfffdfdg17/efffbfbffffffcg10/edcfffffdffffeffffefaffffff",
  "fdfdddfdffecg27/cfdfefefffffdg17/efffffffffcfffffffdfffffffcfefefeg19/dfffffcfffcfffdg",
  "15/efeeffffcfffefaeffdfffdfffffdg13/bf9fffcffeffffdfffffeeffbfdfdfffffeffffeg22/9fffff",
  "afffffefeg123/efffffffffbfbfbg19/bbefeg21/efefffefafffffeffbefag17/affbbg13/efefddffff",
  "ffffefag21/ebffefff9f9ffffffffbbdffffedcg11/efffefbg11/bfcffdfffb9dffffag11/cg11/affff",
  "fdg17/eg12/dg16/cg11/effffffdffffdg159/efeeg28/bf9feffeffffbffffffeefffff9ffffeeffffea",
  "fffffff9fff9faffeafffffffffafffffefeg131/efeffeg20/efffefffbfbfeffeffffbfffffffffbfffb",
  "fffffeffffeefbffeffbfffffaffebfffffffffbfffffffeg129/cfefafbg10/bffbfffffffafffefbf9fb",
  "fffffffbbbfffffefffffcfbffffffffbefffbfffffbfffffafffaffb9g27/bfbfbffffffffbffbg13/bff",
  "fbfffffffbbbfffffefefafefag25/bfffaffbfffffbbg17/dfffffeebfdfdg23/9fffdffdffffddfffffc",
  "efcfcfbg16/cffffddbffffffffb9ffffffcffffefffeffcffffffffefbeg11/dffffffffebffffbfffffc",
  "ffcg11/cfffffeg14/dffcff9ffdff8ffcfffbfdffffbcg10/dfffffdg35/dg11/ddg34/ddfffffdfffffd",
  "fffffdfffffff"]

/-- Packed bitset 13 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask13 : Nat := sunMask% [
  "fffffffffdg47/bg35/dg30/dg244/dg11/dg34/bg48/dffffbg12/ddg52/bg47/bdfffffdg28/dg47/dg2",
  "3/dg275/dg11/dg35/dg47/dg23/dg59/dg41/bg232/bg18/dg52/bbdfffffdg35/dfffbffffffbg11/dg1",
  "7/dg47/dg18/dffffdg203/bg598/bbg46/bfffffbbg66/dfffffdg23/dfffffdg17/dg11/dg23/dg35/dg",
  "23/dfffffdfffffdfffbfdffffbdg65/dg41/dfffffdfffffdfffffff"]

/-- Packed bitset 14 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask14 : Nat := sunMask% [
  "fefeeffffdg28/bffffbg12/bbfffffeeg11/eg16/dffffffeffffbg11/effffffdg47/eg23/eg29/dg50/",
  "bg17/bg73/efffffffffdfdg27/effeg14/efeg11/efffdg26/effffefffffddg40/dg11/bg47/bdfffffd",
  "g28/dg21/bfdffffffdg16/dg15/bffdffffdg16/bg138/eg35/bffffffeg10/eg12/effffeg18/eg28/cg",
  "11/dg35/dfffffffffefeg51/efefffffcfffffffffdg23/bf9fffefffffffdfffffffffbfdg35/bfffffa",
  "g249/efddg33/bg19/dffffedg16/eg18/dfffbfdffffag11/cg17/dg30/dg28/effffffdffffdg191/bff",
  "feffeffffbg18/eg23/eg16/eg508/bg16/bg11/bbbfffffefffafeg34/bfffffbg18/dfffffffffdfdg27",
  "/dffdffffddfffffcffcfcg18/dffffddfffffffffbfffffffcffffefffeffcg23/dfffffffffbffffbfff",
  "ffcffcg11/cg20/dffdfffffdfffffffffbfdffffbcg107/dfffffdfffffdfffffff"]

/-- Packed bitset 15 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask15 : Nat := sunMask% [
  "fffffffffdg33/bf9g11/bg66/dg158/bg11/bg73/dfffffffffdfdffffbg29/bg28/dg19/dffffbg12/dd",
  "g40/dg59/bdfffffdg28/dg21/bfdffffffdg16/dg18/dg17/dfffbg174/bg83/dg11/dg35/dg47/dg23/d",
  "fffffffffdg23/bf9fffdg17/bfdg35/bfffffbg251/dg54/dfffffdg35/dfffbddffffbg11/dg17/dg30/",
  "dg35/dg196/bg11/bg53/bg514/bg16/bg11/bbbfffffffffbg36/bfffffbbg57/dffdfffffdfffffdffdg",
  "20/dg23/dg11/dg23/dg20/dffdg11/dg20/dffdg11/dfffffdffffbdg65/dg41/dfffffdfffffdfffffff"]

/-- Packed bitset 16 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask16 : Nat := sunMask% [
  "fffeeffffdg18/eg28/bg23/eg11/dffffffeffffbg18/dg11/eg35/eg23/effffffeffffcg11/efffffdg",
  "243/bg12/dg53/bg42/dffffbdfffffdg28/dfdg28/dg16/dg18/dffffdg18/dg136/eg42/cg23/effffeg",
  "18/eg28/dg11/dg35/dg47/dg17/eeg10/eeffffffdg28/eg16/dg41/ag251/ddg51/bbdfffffdg18/bg16",
  "/dfffbbfffffbg11/cg11/efffffdg30/dg16/cg18/dffffdg162/eg35/effffbg18/effffffeg16/eg18/",
  "eg136/eg35/eg35/eg11/eg148/cg47/bg23/eg22/b9g70/bbg11/eg34/bfffffbbg24/eg41/dfffffdg23",
  "/cfffffdfffffffffbfffffffcg11/cg11/eg11/dg35/dfffffeg17/dfffffdg11/dffffbcg16/dg47/dg4",
  "2/dfffffdfffffdfffffff"]

/-- Packed bitset 17 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask17 : Nat := sunMask% [
  "g22/bbfffeeg10/bg29/eeg10/efffffaeffffffbffffeffffbfffffeeffffffbfffffffffeg16/eeg52/e",
  "eg11/eg16/eeffffefffffbg17/bg50/effffffffbg17/efffffbg11/bg126/bg17/bbg34/bbg24/bfffbb",
  "g23/bg16/eg12/bg46/eeeffffffffbffffffabffffefeffefeg148/eg29/bg36/effffeg16/efeffffbg2",
  "3/eg46/bbg37/affeffffffbffffefffffebfeffbg20/bg46/eeg11/bg10/eaffffffffbfffffefffffag1",
  "2/eg11/bbfffeeeg29/bg10/eefffffefffbfffffffbffffebfffffffffbbbfffefaffffbg13/eg14/eg44",
  "/effffffffeffeg20/bfffffefffffbffaffbg53/bg26/bg10/baffefffffbfbfffefbg33/eg216/bbg22/",
  "eg11/bg17/bbg17/effffefefffffffffeeeffffeffffbbg12/ag123/bbg16/bbg34/bbg21/efffffffaff",
  "fffbg15/eg138/efeg15/eg28/bbg11/eg11/efffffafffffffag20/bbfeg56/bbg11/eeg16/bbg15/bfff",
  "ffffbffffffeffbg53/bg12/eg18/afffffbg11/bfffeeefffaffffffbbffffeg12/bffffeg11/bg47/baf",
  "fffeag10/bbffffeaffffbg122/"]

/-- Packed bitset 18 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask18 : Nat := sunMask% [
  "g27/eeg10/bg29/eeg10/efffffafffffffbfffffffffbg13/bfffffffffeg17/eg52/eeg11/eg22/eg300",
  "/bbg24/bg45/eg12/bg46/eefffffffffbffffffafffffefeffeg150/eg29/bg41/eg23/bg204/eg12/bg1",
  "1/bg20/eg24/bbffffeeg40/eg23/ebg22/bg178/bg26/bg11/bffffffffbfbg292/bg17/bg25/efffffff",
  "ffefeg23/eg178/bg35/bg154/eg47/bg23/efffffbfffffffeg111/bg16/bg109/bg11/bfffffffffag25",
  "/bg16/bg47/bffffffag10/bbg10/bg122/"]

/-- Packed bitset 19 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask19 : Nat := sunMask% [
  "g27/eeg40/eeg10/eg29/eeg16/eg17/eg52/eeg34/eg74/effffffffbg216/bg25/bfffbg24/bg16/eg59",
  "/efeffffffffbffffffafffffefeg153/eg29/bg36/effffeg23/bg204/eeg22/eeg20/eg30/eeg29/bg10",
  "/eefffffeg16/eg18/bffffbg178/bg26/bg20/bfbg256/bbg34/bg17/bbg17/effffeg11/eeeg23/eg123",
  "/bg53/bbg21/eg215/bg38/eg128/bg14/eg56/bg12/eg41/eefffag12/eg17/eg11/bg47/bfffffeg11/b",
  "bffffebffffbg122/"]

/-- Packed bitset 20 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask20 : Nat := sunMask% [
  "g23/bfffeeg40/eg11/eg13/bffffeffffbfffffeeg16/eg17/eg52/eeg11/eg16/eeffffeg101/eg162/b",
  "bg34/bg84/bg57/bffffffbg161/eg66/effffeg18/effffbg23/eg85/eg47/bg46/eg24/bg20/eg30/eeg",
  "29/bg10/eefffffeg16/ebg15/efeffffbg178/bg26/bg10/bbffffffffbfbg310/bbg17/effffffefffff",
  "ffffeeeffffeg18/ag141/bbg35/bg35/bg154/eg46/bbg23/efffffafffffffeg20/bbg71/eg34/bg71/b",
  "g37/bg11/bfffefefffag25/bg64/bffffffag11/bfffffeffffbg122/"]

/-- Packed bitset 21 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask21 : Nat := sunMask% [
  "g27/eg41/eeg10/eg13/bg23/bfffffffffeg16/eeg52/eeg11/eg22/eg83/bg23/bg192/bg25/bfffbg11",
  "2/bffffffafffffefeg153/eg29/bg41/eg23/bg109/bg94/eg23/eag20/eg29/eeg41/eg10/bg12/eg10/",
  "bfbg10/bg205/bg11/affffffffbfbg39/eg252/bg17/bg23/eg11/eeefffffffffbg13/eg177/bbg21/eg",
  "13/bg240/ag111/bg16/bg14/eg116/eg12/eg17/eg11/bg47/bfffffeag10/bbg10/bg122/"]

/-- Packed bitset 22 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask22 : Nat := sunMask% [
  "c46dfc5c6dfdf6f4fc4464fec566feffffffcc64fd7465fd4474fc4464ff4464fcc464fcff64fc45e4fcfd",
  "eefd6464fd66fffff5f4fefcfcfcf666feg120/a2bbba00e4f8ffffff2fa03881a418ffffff40a0f920a31",
  "800b01812a0bfffffffaca99cffa23a41a01cf1a01932e23a22ff5ff5fcfcfafabafaaabaccadd870615af",
  "2f1d8c02178c1af58ffffff402ff9f12158ffffff4031ff5131f9f42158ff61584fa158f13359ffffff6ff",
  "f5ff3f158f8b9d8f2237a10281f30605ff3f21g20/024ff31731ff0321f11319f106f1f94201fff201f51e",
  "01fffffff11f0ff3fff5ff1f01ff8b89ff6623f0ff85e44e45ef2f07880af7f89af5dffffff51b1f920a55",
  "800b05800a0df00a058c4e0f8ffa5d841a058f1a05904e05afeff5ffffffff8f8d8f3a27f9dbf9b9dff9ff",
  "fffff153f3bf53f9bffffffddbffb377f3f153f1bffffff1f3f9bf53ffbff3f1f5fbf5bf53f1f557f7f37f",
  "f5ff5ff1ffdfffff77f3bccecdc9fe8b8fafc99afaaba8da898ffffffd9a8f9aca99889fff999b99f88a89",
  "8acab98ffaa98c9a898f9a8998cef98bafffffffbbaffbf9ffaaafa113f99957119f2f01f0020788fa898f",
  "fffffff31f930211844745cffffff0830f8c4a098g13/120194ff4dc26ff5ff1f0faf8b89ffaa23affffff",
  "046238f6ffb8442038852018ffffff4c28f9242f9c04301c84209fffffff953919g13/5311904601826ff5",
  "ff5f098fdbbf9f6223aa22a3fef6e7ff2fbffa26a3fa32abfffffffe2faffa22bfffffffff62abfa22a3fa",
  "62abfffaabfe3aa3ff32a3fb37b3fa2fffffbfa3ffababff6fe7f456a588de898f7f0198df8b8af723afff",
  "fff6762fb2561180f701805609fc56058856218ff64f8cde8f8fde8990560182fff7ff5f01ffffa99f7623",
  "a223a7a23727af6f77e22327aaf3f7affffff67b2fb22337aa2367e2232ffa2367aa7327aff327efbbefef",
  "3327b23727a2fff7ff3f27afabafeffffff22fb3afffffff3f91a36a33a816f1effffff4061fb21f11b00b",
  "f1e00219f00211aaf233affa99a41af1aff211b00619afffffff1f11af8f99fff2f7a5fb91ff17119f3f73",
  "b113179f13119fffffff131f931331f1131193333bf91353dg12/51ff19f1b959ffffff33fffff1f519fbb",
  "999f33b3bg120/04681844645cf6ff98153139df645cffffffcca9ff75311926f23a3733ff0c219a842018",
  "ffffff45a41ff520d944601827ff7ff7f018fcf89ff6a2ba89a8f8216198fff85865ef7c832018ffffff41",
  "f2f921213801381805209f252018f52018fff89861a018f13519f1e01c23ff7ff9f018f9b898f3223a113d",
  "19g18/b3373bffffffddbdf93135f955351911bd9f1135199f3599ff371951b5f9ffff191575f977ff5ff1",
  "fd19fffffff3373b2a2f5a0c6f5afaff5a88affacd6f5effffff48fffb2f2f5a0a3f5fec6fdf082f5a8c2f",
  "7aff2f5a49af5bf92ffb08ff5afaff5ff9ff7af8bfdafa2f7a002f18007218f2f21848233891339dffffff",
  "c8aaf928231f00321a1933ff00f21ff4665cff2218f3a218ffffff00ff1866ff5ff1f219fcfeddfaaabad4",
  "ec5dc4e45df6f6fec6e47cc5e45cffffffc4e4fdfff55dc4fedce6e6ffc4e4dcc4e4fcffe45dc7e45cf5e4",
  "fdc4e47cg13/cfcdcf6e67ef26a3f32623ffaf23f33223g14/eaafffffffff3327ff666ff332f3ff7777ff",
  "f2a3f73a33ff3333f32ef3ffffffff3f23ffabbbff223ffffffff7464fcf6fcfc5474fcf564fcffffff54f",
  "4fffffffffcfcfc55f7ff5464fcf466fcff6efe55e4fdff66ff546ffdg13/efefef766fe"]

/-- Packed bitset 23 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask23 : Nat := sunMask% [
  "446dfc5465fdf6f4fc4464fec564feffffff4464fd7465fd4474fc4464ff4464fcc464fcff64fc45e4fcfd",
  "ecfd4464fd66fffff5f4fefcfcfcf666feg120/22bb3a00e0f8ffffff0fa03881a018ffffff40a0f920a11",
  "800b01810a09fffffff8ca998ffa23a41a018f1a01932e23a22ff5ff5f4fcfababafaaabac8a9d850615af",
  "2f158402178c12f58ffffff402ff9f12158ffffff4031df5131f9f42158ff21584fa158f13159ffffff6ff",
  "f5ff1f158f8b9d8f2237a10281f10601ff3f01g20/020ff31311ff0301f11319f102f1f94201fff201f51a",
  "01fffffff11f0ff3fff5ff1f01ff8b89ff2223f0ff85a44e45ef2f05800af7f81af59ffffff51b1f920a15",
  "800b05800a0df00a05884a0f8ffa15841a058f1a05900e05af6ff5ffffffff8b8d8f3a27f9dbf9b9dff9ff",
  "fffff153f3bf53f1bffffffddbffb373f3f153f1bffffff1f3f1bf53ffbff3f1f5fbf1bf53f1f557f7f37f",
  "f5ff5ff1bfdfffff73f3bccecdc9fe898faf899afaaba89a898ffffffd9a8f9a8a99889bff999b99f88a89",
  "88ca998ffa898c9a898f9a89988ef98bafffffffbbaffbf9ffaaafa113f19117119f2f01f0020388fa898f",
  "fffffff31f930211844745cffffff0030f8842018g13/120194ff45c22ff5ff1f0faf8b89ff2223affffff",
  "046018f6ff18042038852018ffffff4420f9242f1804301804209fffffff953119g13/5311904601826ff5",
  "ff5f018fdb9f9f6223aa22a3fef6e7ff2fbffa22a3fa32a3fffffffe2faffa22bfffffffff22abfa22a3fa",
  "62a3fffaabfe3aa3ff32a3fb37b3fa2ff7ff3fa3ffababff6fe7f0568188de898f7f0198df8b8a7723afff",
  "fff6762fb2561180f701805609f056018856018ff60f8cde8f8fde89905601827ff7ff5f01ffff899f7623",
  "a223a7a23727af6f77e22327aaf3f7affffff6332fb22337a22327a2232ff22327aa7327aff327afbbafaf",
  "3327b23727a2fff7ff3f27afabafaffffff22fb3afffffff3f11a32233a812f1affffff4021fb21f11b003",
  "f1a00219f00211aaf233affa99a41af1aff211b00611afffffff1f11af8f99fff2f3a1f391ff17119f3f33",
  "b113139f13119ffffff5131f931311f1131193333bf113119g12/51ff19f13119ffffff33fffff1f119f9b",
  "999f3333bg120/04281844645cf6ff18153139df645cffffffcca9ff35311926f23a3733ff04211a842018",
  "ffffff45a01ff5201904601827ff7ff5f018fcb89ff6223a89a8f8016118f3f018456f7c812018ffffff41",
  "f0f921211801301801209f012018f52018fff89841a018f13119f1601823ff7ff1f018f9b898f3223a113d",
  "19g18/b3373bffffffd9bdf93135f911351911359f1135199f3519ff351951b5f9ffff191175f977ff5ff1",
  "f519fffffff3373b082f5a086f5afaff5a88affacd6f5effffff48fffb2f2f5a083f5f4c6fdf082f5a8c2f",
  "5aff2f5a49af5bf92ffb08ff5afaff5ff9ff7af8bfdafa2f7a002f18007218f2f218002338913319ffffff",
  "c8aaf920231f00321a1133ff00f21ff4665cff2218f1a218ffffff00ff1866ff5ff1f219fcfeddfaaabad4",
  "ec5dc4e45df6f6fec4e47cc5e45cffffffc4e4fdfff55dc4f45ce6e6ffc4e45cc4e4fcffe45dc5e45cf5e4",
  "fdc4e47cg13/cfcdcf6e67ef22a3f32623ff2f23f33223g14/aaafffffffff3323ff666ff332f3ff7777ff",
  "f223f73a33ff3333f326f3ffffffff3f23ffabbbff223ffffffff5464fcf6f4fc5474fcd564fcffffff54f",
  "4ffffffffdcfcfc55f5ff5464fcd464fcff66fe55e4fdf766ff546ffdg13/efefef766fe"]

/-- Packed bitset 24 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask24 : Nat := sunMask% [
  "ff6fff5f7dffffffffdffeg14/dffdff7f6fff4f7cff6f6effffeeffdffefffffeffdffdffffffff6ffcff",
  "6ffffffffdfffffcffff7eg124/bbff6fe6feffffffefaefeeffefeffffff7ff7ffffffff7ff3ffffa2fff",
  "fffffeffbfeffffff7fbbffffaeff7ff6ff7g19/aaffffeddcffeffeffffffeffffedffffcg14/eddcffff",
  "ffcfffffdffffdffffdeffffffdg10/dg15/ddffffdfcffffffffb91f7ff5g28/b5ff3ff31ffff73f3ff3f",
  "f1fff1f9ff11ffffb3ffff9ffffffffdffdg11/19fffbfbffff3fffffedeefeefeffffff8fag15/dfbbf9a",
  "fefdc8ffadf8fbadf9fbbddcffefefffffedfbbfbffbbd9fffeg17/bf8ffeeffffbf9fdg11/bfffbbg12/d",
  "fbffbffffff5fff5fffffff3f3fbg11/7fdfffffff3f3f5fff7f7fffdg17/3bfffcdefffefeffffffeffab",
  "e8ffa99ffffffdff9f9eff999cffff9ffffff9ffa9daffb99fffabedffdffffffffcfffdg10/bbg10/efbf",
  "fff9ddff5fdg12/8ffa98g15/119cff55cffffff0ff2ffcffc98g24/6fff5ffff1fffffafffff27bffffff",
  "4f6ffcffffffcfaab88ff218ffffffff39f92f6f9c1ff11dcfaf9fffffff9ff919g14/31594ff45f6fff5f",
  "fff99fffbbf9ffe33fffffffffeeg10/eefffffabg27/6effff2a3ffffefffffabfffffffffafbfffff7g1",
  "0/bbfffbabfffff7g123/7fffef77feffffffefbbfaaffffaffffff7fbffb3f73faaf7fff6f77ffef77ffb",
  "ff3fbfffbfeffbffffff7fbefffff6ffffffffbffffbbfefffffffffb3g13/bfabbbdfff5fffffff5f75ff",
  "3ff11b1fff1f1f21ff1f333g10/bff7fbffbff351bfff5g22/2f7bg246/cf6cfdfffffffffbb9fff65cfff",
  "fffdfb9ffff7919ffffffbf37ffef23bfcff45cffffffdfbdfffff8ddcff45fefffffffff1fffffffffa2b",
  "bfffafdfff7fcffffffeffffd9ffff9ffffff7ff7ffaffbfe6ffafa1ffaff2ff2fdfffaf9ffffff7ffbf9f",
  "ffff9fffeg11/3fffffaf8fff6fbff3dfdg18/bff77bffffffffbffb3f75fddfff9f9fbd9f9fbf9dbffd9f",
  "fff73f7fbdf9ffff3bdff5ff7fffdg15/373bffeffe4feffeg12/cffffeffffff5ffffbffeffaffffffefe",
  "fff4fefff8ffffaffffff5ffffbffaffb5g19/bffaffbffbffffff6f7efeffffffefbbbefffbbfffffffff",
  "bbfb2fff3f2f7aba3f3bff2ffa3ffffe7efffe3effbbfbg12/6fff7ffffbg10/aabbfffc5ffff5ffffffff",
  "cffeffcff65g10/5ffffffffcfffffeff6ffcff7dfcffcfffff67fdffdfffff5ffcffc7g16/cfffff67fff",
  "fa3f7f66g10/aabg15/bbg10/727fffffff7f2g13/7f7fbbffffbbbg17/3fffbbbfffa3g10/66feffffffd",
  "ffefffffefeffffff7ff7g11/cfc5ff7ff5f77fffff6fcffffffdffdfdff66g25/effffff"]

/-- Packed bitset 25 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask25 : Nat := sunMask% [
  "ff6ffffffdffffffffdffeg14/dffdff7f7fff4f7cff6f6effffefffdffeffffffffdffdffffffff6ffcff",
  "6g145/bfff6g13/ag15/7g11/7fffffffag33/7fffff7g19/efffffeffffffffeg17/eg41/eg51/91f7ff5",
  "g29/5ffbff33fffff3f7ff3ff7ffffffff91ffffbbffffbg23/7dg16/efffffefeg26/bbfdfffffefffadf",
  "fffadg10/efefffffeffbbfbfffbd9fffeg17/bg10/bg33/dfbfffffffffdg11/7f7g27/dg38/efeg12/9f",
  "fa9fffffffdff9fdeffbfbcffff9ffffffdffe9feffffdfffabfdffdffffffffcfffdg10/bbg22/5fdg12/",
  "8ffeg19/bcffdfcffffffcff6ffcffcf8g24/effffffff5fffffeg19/eg12/9ffefeffffffffbdfdbfeffe",
  "9ffffdg12/9ffdfdg15/dfdfffeg11/dffffbfffffeg245/7ffffffffeffffffffbffbfffffaffffffffbf",
  "ffff73faff7fffff77ffff77fffff3fbfffffeg11/bg15/bg17/bg14/bfabfbdg11/5f77ff3ff3fb3fffff",
  "3f21ff5f33g11/bffffbffffffffbfff5g277/dg10/b9ffff5cg16/3bg16/bg23/ddffff5g11/1g22/7feg",
  "11/d9ffff9ffffff7ff7ffaffbfe6ffffa1ffbfffff3fffffbf9fffffffffbfffffff9g15/7g38/bffffbg",
  "12/bg11/bfffbg11/bfffffbg49/effffeg12/effffeg17/affffffeg11/affffag11/bfffffbg20/bg15/",
  "6f7efeg15/bbfffffffffbbff2fff3f6f7efe3fbbff6ffa3g10/ebeg18/6fff7ffffbg10/effffffc7ffff",
  "5ffffffffdffeffeff67g10/5ffffffffcfffffeffeffcfffdfdffcfffff6ffdffdffffffffdffd7g16/cg",
  "11/a3f7f76g10/eabg15/bbg10/7a7fffffffff6g24/bbg17/3ffffbbg18/eg17/effffff7g16/cdfffff5",
  "g17/dffffdg36/"]

/-- Packed bitset 26 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask26 : Nat := sunMask% [
  "g364/dcfffffeffffffeffffedffffdg24/cfffffdfffffffffdfffffffdg32/dfdg10/bffff5g29/5ff3f",
  "fb3ffff7bfffffff1fff3fdffffffffbbffffbg35/7ffffffffeffefeffffffag20/bffaffffefffaffaff",
  "bffffffffeffefefffffefffbfffffbg23/bfag58/7fffffff3fffbg13/dfffffffff3fdfff7g23/7fffff",
  "dffffeg18/d9g11/9fffffbfffff9g16/dffffebffffdg12/dg22/effffff9ffff5g17/e9g16/b3ffff55g",
  "16/c9g29/7g16/67fffffff7ffffeg12/cfffdag12/6fffbefff71fcfffdfffffff9ffd1g16/75fdfffdf6",
  "g16/9fff77g29/bg35/bg10/bbg11/bfffff7g16/bbg133/effffeffffffeffbfaaffffaffffff7ffffb3f",
  "fbfaffffff6ff7ffeffffffffbfbfffffefffffffff7g50/bffbfbdg11/5ff7ffbffbfbffffff1g20/bff7",
  "ffffffff7g281/cg13/9fff65cffffffdffdffffff3bffffffbff7ffefffbffff67eg15/edfdfffdfeg20/",
  "6g146/bffffbg11/b3g11/9ffdffffffffbfffbfffffff7ffdffffff3fffffff7g47/cg11/5g17/efffff5",
  "fffffaffffbffffff5g11/5g22/bg12/effefeffffffeffffeg18/efff7g17/7g10/efeg22/7g16/efffff",
  "f7ffff5ffffffffcffeffcff6g11/5g17/effcfffdfdffdffffffffdffdffffffffdfff7g16/cffffff7g1",
  "0/eg11/ag17/bg20/7g17/7ffffffffbbg22/bbffff7g11/6feffffffdffefffffffeffffff7ff7g14/dff",
  "7ff5ffffffff6fcg41/effffff"]

/-- Packed bitset 27 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask27 : Nat := sunMask% [
  "g363/ddffffffeffffffeffffedffffcg17/eg12/dg10/eg17/dg21/dg11/95f7ff5g29/5fffffb7fffff7",
  "fffffff5fff7fdffbfffffbfffffbg35/7ffffffffeffefeffffffag17/dffbfdaffffefffadf9ffbdffff",
  "fffeffefefffffefffbfbffffd9g21/bfffffeg38/dffffbg18/7g17/dg11/5g38/efeg15/ed9g11/9ffff",
  "fbfffff9g15/bfffffefefffdg12/dg22/eg11/5g14/affedg18/bfffddcffffff6ff7ffeffcf8g28/5g16",
  "/67g12/eg12/dffffcfffffffffdfdfffffeffffffdg11/9ffdg19/dg279/7feg11/ag12/7ffffbg12/7ff",
  "7fffff7ffbffbfbfffffeg11/bg33/b7g13/bffbfbdg11/5ff7g12/5f1ff1g17/bff7fffffffff5bg279/e",
  "g11/bfbfffe7efffffffffbfffffb7bg15/bfffffe7eg22/7g22/eg146/bff77bg11/b3g11/bg20/7fffff",
  "ffbffff7bffffff7g20/77fffffff7g17/cffffeffffff5g10/ag12/5fffff8ffffaffffff5ffffbffffff",
  "5g35/6ffefeffffffeffbfeg15/bff2fff7fffffff3ffbff7ffb7ffffe7efffefefffbfbg12/7fff7g16/e",
  "fffffd7ffff5ffffffffdffeffdff7dg10/5g17/effdfffdfdffcffffffffdffdffffffffdfff7g16/cfff",
  "ffe7ffffb7g16/ag17/bg20/7g17/7ffbg29/bfffff7g13/effffffdg10/effffff7g16/c5fffff5g17/dg",
  "41/"]

/-- Packed bitset 28 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask28 : Nat := sunMask% [
  "g486/7ff5g29/5ff3ff33fffffbf3ff3ff3fff3ffff77ffffbbffffbg11/dg31/eeffffeffffffag20/bfb",
  "bfffffaffaffaffaffffffffeffefefffffefffbfffffbg23/bfbg10/dg18/bg12/dffffbg18/3g29/dfff",
  "7f7g22/bffffdffffffefffffffffbff8fff99ffffffdff9f9ffffb9effffbffffffbfffbfeffffdfffabf",
  "dffdffffffffcfffdg30/dfff5g17/af8g15/1fbfffffeg15/efcg45/bfbffffff7ffffeg12/9ff77ag12/",
  "bffffdbfff7g13/dfff7g16/d7fffff7g18/9g27/eg35/eg11/eg41/eg134/effffeffffffeffbfaaffffa",
  "ffffff7ffffbfff3fbafffffeff7ffeg14/bfeg18/7g14/bg26/bffbfbdg11/5ff7ffbff1fbbfffff1ff1g",
  "17/bg17/dg275/dg11/bf9fff75dfffffffffbfffff919fffffffff7ffffffbg22/9dfffff5g24/bfffffd",
  "fffffeffffffeffffd9ffff9ffffff7ff7ffbfffffeffefa1ffeg13/dg21/eg19/9fffffbfffffdg18/bff",
  "ffbg11/b7ff5fdffffff9ffddfffffdfffffdfffffbffffdffffffffdffdff7g22/bffffffeg29/7ffffbg",
  "12/efffff7fffffeg23/7g35/effffeffffffeffffeg22/7feg15/7g10/efeg22/7g23/5ffff5ffffffffc",
  "ffeffeff67g10/5ffffffffefffffeffeffcfffdfdffefffff7ffdffdfffffdffcffc7g16/cg12/7f7ff7g",
  "11/ag17/bg11/a7g34/bbg22/bbffffbg13/effffffdffefffffffeffffff7ff7g14/dff7g11/6fcg48/"]

/-- Packed bitset 29 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask29 : Nat := sunMask% [
  "g364/d8fff9fafff9ffeffbfadfffdfffffffcffff9ffffdcffffffcfffffdffffffffdg41/9d9g12/7ff5",
  "fffff77g22/5ff7ff7fffff7ffffffff5fffffdffdffffffff7ff57g34/77fffffff66f6fefff67fafffff",
  "fbg10/7bf3ff6ef7fef3fb7f2fffff66ffffe7fffefff7fefffffff7f2fff7g17/bfbfag31/7ff9g20/7ff",
  "5bg10/bff7ffffffffbf5fff5ff7ffffdfff7g23/3fffffdefffag11/bfbffffdffffffffbfff9fefffcff",
  "fffdfffddg16/abffffffffbf8ffffffddfag17/bfbfbf3fffff7f1fffff15g10/c9g10/1fffff55ff7f55",
  "ffffffffefffffff89g14/3f1ffffffdfffff7g14/bf33fffffff3ff6fafffffaffffffefffbg13/6ffffe",
  "fff73fag11/bfff3g16/7ffffffff2g16/bfff67fffff3ffffefffffbfffffefffbffbffffffffeg19/eff",
  "fefffffffefffffabffbff3ffbfeffffff7ffbg11/bfbbffeff7ff7ff5g11/5deffef8fffe3g13/6fffdcf",
  "ffb3b6ffaffe7ffffaffefcfffffag16/5d2fff7g16/bfbfffffeaffbfaffffffeffffaag11/7ffffb7fff",
  "fefff7ff6ff7ffaffffffffbfbfff3fefffffffff3g23/bfeg21/ddfffffffdg11/dffffffff7ffffffdf7",
  "fffdg10/7ffffffff5fffdffff7ff5g20/dg12/bffbfbffffffffbffbfbfbf7bffffffffbfffbfff7fffff",
  "7ffffffffbg17/7fffbffbfbg29/bbg362/3fffbg18/b3f77fffffffdffdfb7ff5fffffdbfffffff57ffff",
  "bff7bbfff7ff53g10/57ffff77ff7g14/bffbffffffffefffbffffff8efffbffff5fffffff4ag16/efffff",
  "5effdf8fff7fffffff5fff5fffffff5fffdffag14/dbfafffbf7fffcfffbfffff21ffefffeg13/efbfffff",
  "75g10/7fff7ff9g10/abef7f71g14/6ff7g11/ddfffabff7ff7ff6f5ffffffffcffeg15/ef5fdg11/dfffe",
  "ffcfffdfcffdfefffffff7f55fffffffd7ff7g16/efefeff7g16/2g21/efbg17/eff7g14/bff7bf7fffbf3",
  "g21/bfbbffbf3ffffffff77fdfffffdfcdffffff7g13/7g14/5ff7ff76fffff7f7fcfffffff7f7g31/efff",
  "fff"]

/-- Packed bitset 30 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask30 : Nat := sunMask% [
  "g364/dcfff9feffffffeffbfeg12/dffffdg12/cfffffdg50/9fdg15/5fffff7g23/5ff7g17/5fffffdffd",
  "g12/7g34/7ffffffffeffffefffeffag20/bg11/bffag11/effffefffffefffffffffbg23/bfeg58/7g11/",
  "bg13/dg11/dfff7g23/7fffffdefffbg11/bffffffdg12/dg11/dfffddg16/ebg10/affffffddg33/5ffff",
  "f1dg10/c9g10/9ffffff7ffff55g16/89g16/3ffffffdfffff7g16/77fffffff3ffffefffffeffffffeg17",
  "/7ffffffff73feg11/bfff3g46/77g16/bg12/bg46/bbg34/bbg25/effffeg18/7g17/efffffeffffeffff",
  "feg18/6g28/eaffffeffffffeffffeag11/7fffff7g11/6ff7ffeffffffffbfffff7fefffffffff7g47/dd",
  "fffffffdg11/dg15/df7fffdg19/5fffdffff7ff5g533/bg17/7ffffffffdg14/bfffbfffffff5g17/7fff",
  "7g37/8g17/5g17/efffff5fffff8g11/5g11/5g34/dfffffffffbdffffffeg15/bffffff7g17/9g10/ebeg",
  "22/7g12/dfffeffffff7ffff5ffffffffcffeg17/5g17/effcfffdfcg15/5fffffffdfff7g16/effffff7g",
  "16/ag23/bg20/7g17/7ffffffffbg23/bbffff7g19/cdg20/7g14/dff7ff7ffffffff7fcg41/effffff"]

/-- Packed bitset 31 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask31 : Nat := sunMask% [
  "g365/cfffbfeffffffeffbfeg12/cffffdg12/cfffffdffffffffdg41/9fdg15/5fffff7g23/5g20/5ffff",
  "fdffdg65/effag18/bfbfffffffffbfbffag11/effffeg37/bfbg33/7g23/7g17/7g10/5ffffff7ffffdg1",
  "56/7fffffffbg11/eg11/bfffffffff7g11/efffffffag15/3fbg38/3ff6fefffffeg33/7ffag11/bg68/b",
  "fffffffffbg11/eg37/bfffffffffbg11/bg13/bfffeg25/efefffeg26/6ffeffffffffeffefefffffeg18",
  "/6g158/dg20/dg41/5g11/7g20/dg35/7g23/7g494/bg11/53g11/7ffff77g40/8g17/4g17/efffff7g17/",
  "5g11/5ffffffbg151/5ffffffffcffeg15/ef5g20/cg18/7g10/d7g19/efffeg19/2g41/eff7g14/bff7ff",
  "ffffffbg23/bg15/7fffffffffcfffffff7g35/6fffff7fffefffffff7g33/effffff"]

/-- Packed bitset 32 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask32 : Nat := sunMask% [
  "g365/cfffffefffdffeffffeg12/cffffdfffffeffffffcfffffdg50/dfdg15/5fffff7g23/5g20/5fffff",
  "dffdg195/7g23/7g17/7g10/7ffffff7g39/eg31/bfffdfffffefffffdfffdg27/bfag39/7fffffffbg23/",
  "bfffffffff7g11/efffffffag15/3fbg38/3ffffefffffeg29/efff7ffeg11/bg29/2g38/bg59/bg35/bg2",
  "6/effefefffeg23/bg14/affefefffffeg18/2g158/dg20/dg41/7g546/3f7ffffffffdg29/bff7fffff7f",
  "f73g16/7g41/8g17/4g17/efffff7fffff8g11/7g170/5g11/eg15/ef5g17/eg21/7g31/eg23/eg41/eff7",
  "g14/bff7ffffffffbg23/bg14/77fdfffffdfcdffffff7g28/dff7ff76fffff7f7fefffffff7g33/efffff",
  "f"]

/-- Packed bitset 33 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask33 : Nat := sunMask% [
  "g364/dcfffdfeffffffeffffedg11/dffffdffffdfffffffcfffffdg50/dfdg15/5fffff77g22/5ff7ff7g",
  "14/5fffffdffdg65/effeg35/efffffefffffeffffefffffeg70/dg23/7g25/dfff5fffffffdfff7g23/7g",
  "130/7fffff77g10/eg11/7fffff77ffff77g16/eg17/7g12/7g16/77fffffff7ff7fefffffeg24/7ffffff",
  "ff77g17/7g46/67g22/eg47/efffffeg61/dfffffcg18/7ffffdg18/effffefffffeg17/d6g158/dffffff",
  "ffdg11/dffffffff7g23/7ffffffff5ffffffff7ff7g20/dg530/7ffdg14/5g17/5g11/5fffff7g41/cg17",
  "/5g17/efffff5fffdfcg11/5fff5fffffff5fffdg30/dfffffffff75ffffffeg21/75g10/7ffffffdg10/e",
  "feg22/7g12/dg10/7ffff5ffffffffcffeg17/5g20/cfffdffffdg11/d5fffffffdfff7g16/effffff7g58",
  "/eff7g17/7ff7fffff7g29/7g19/cg53/eg41/effffff"]

/-- Packed bitset 34 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask34 : Nat := sunMask% [
  "g241/3fffb7bf5fbfffffffffefefbf6f8fffffffefcfffffffff7f5f97g12/efdfcfff6fef3fffffff6f9",
  "g30/cfffdcfefffeffffffcffffedfffdcffffffcffffdfffffeffffffdffdffdffdfffefffeffffffdfff",
  "dfffffddg19/efdddffffff9fff1f7ff5g29/5ff3ffb7fffffbfffffff1fff1fdffffffff33f5fff1g29/9",
  "g13/66f6feffffffaaffffbbg10/7bf3ff2aff7af2fa7f3g11/e6fffefff7fefbfffbf7f37bg19/afbfag4",
  "2/dffffb37ff7ff7ff7g11/bff7ffffffff3f5fff7ff7ff3g29/7fffffdefffag17/ed9fffffffbfff9fef",
  "ffafbfff9fffd9g10/bbffffebefbfff9fbfa99g22/9fffffffb3fff9b7f5fbffffffeffaffaffe9afffff",
  "ffff9f932fb7af6f45cffffff2ff1ffe6f0b9g13/3f3ffffffff6fff5g17/7fffffff37fffag12/cfffdaf",
  "fffffcefcf9fefffef7f71fdffe9fffffff97fd3g14/7ff59ffffff2g16/9ffff7g121/efff7fbffbfbfff",
  "fffeffabafffe3ag12/37fbfbfffa3effffffeffb7faffafefffefeg18/2fff7g19/a3ff7a23f3faffffff",
  "effffag12/77fffbfffffff2ffff7ff7ffeff77ff7fb7afff7fefbfffff3fbfbg30/bbff3bg12/befbfbcg",
  "11/4ef7ffabfb7bfaff1f1fffbg16/bff5fff5ffffb3bg28/7g247/defcfefffffffffbbbdff65cffffffc",
  "ef9fff7ff7fffffffbff3ffeff3bf86f038g10/1ffffeddffffffag143/93ffbbg18/b3f77bffffffdffdf",
  "b33fffffffdfb1ffdbfffffff9ff5bffff77f53fffbffff3bffffff7fff7g17/7g12/bffffff8bfffacfff",
  "feffffff4bg22/5fffff8ffffaffffff5ffffbg29/affffffc7ff5ee6fefeffffffeefffeg12/cefeffeef",
  "f7g13/efff5ff6fe7efffe7ef7g20/5ffffffffefefffffffff7ff7ffff5ffffffffdffeffd7f7ddffffff",
  "def4fdfffffff6ffddfffeffdffddg11/7fd7ff5dg27/cdcffff7fffffbg16/ag17/eg17/eff7ffffffff7",
  "ffffffbf7ffffffffbbg22/bbg13/76fefeffffffdffffff7f6fcffffff5g14/efc5ff7ff5ff7fff6f6fcf",
  "fffffd7g29/efefeffffff"]

/-- Packed bitset 35 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask35 : Nat := sunMask% [
  "g365/cfffffeffffffcffffefffffcg17/eg23/eg17/dg21/dfdg12/7ff5g29/5ffbffbg14/5g14/3ff7g4",
  "7/7g11/bg17/7ffbff3ffffbfffbff3g28/bfffffbg21/bfbg42/dffffb7g35/7g50/bg17/ef9g17/affff",
  "f9fffdg11/bfffffefeg47/dbff5fbg15/eg19/bfff4fcffffff6ffdfffff4f9g54/bffffeg17/efffffff",
  "ffdfdfffffeffffffdffeg11/dg26/eg16/dg252/bff3fag11/ag12/7ffffbg12/7ff7fffff7fffffbfaff",
  "fffeg11/bg48/bg17/5ff7fffffbffffffff1g23/7g290/eg13/bfffefefffffffffbg14/bffbffeffbfff",
  "ffefeg24/eg170/7fbg11/b7g11/bg20/7fffffffbfffffbffffff7g34/bg17/effffff5g23/5g10/affff",
  "ff7ffffbg29/ag11/eeffefeffffffeffffeg12/dfffffeg26/efefffefeg51/5g11/efffff7g11/5g17/e",
  "g53/cg29/eg35/eff7ffffffff7ffffffff7g32/bg14/7ffffeffffffdg10/effffff7g16/c5fffff5g52/",
  "effffff"]

/-- Packed bitset 36 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask36 : Nat := sunMask% [
  "g365/cfffffeffffffcffffeg12/cg10/eg12/dffdg25/dg21/dfdg15/5g29/5ff7g17/5fffffdg11/7g21",
  "0/7g17/7g10/7g46/eg41/efffffdfffdg11/bfffffffefffffffbfffdg37/7g35/3fbfff7g13/bfffffag",
  "15/bg40/3ffffeg35/efff7g14/bg29/ag161/effefefffeg17/bfffffafeg21/efeg18/2g28/eaff3feff",
  "ffffeffffeg12/7g20/7ffeff7fffffbfefff7feg408/dffcfeg15/effffffffcefdfff7g13/7ffeff7ffe",
  "7f6feg17/dffffffeg168/3f7ffffffffdfffff73g31/7ff73g16/7g41/8bfffeg12/4g23/7fffff8ffffe",
  "ffffff7g34/eg135/5g11/eg15/ef5g17/efffffdg15/7g31/cg29/eg35/eff7ffffffff7ffffffff7g32/",
  "bg14/77g10/dffffff7g10/dg17/dfffff7g18/7g33/effffff"]

/-- Packed bitset 37 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask37 : Nat := sunMask% [
  "g247/bg17/bg27/dg17/dfffffeg11/dg30/cffffcfffffeffffffcffffeg12/cg34/eg17/dg21/dfdg12/",
  "7ff5g29/5g20/5g14/7ff7g203/37fffff7g17/7g10/7g46/eg21/eg19/efffffdfffdg11/bfffffefeg16",
  "8/bffffeg24/eefefffffffefffffffffeg182/eg17/effefefffeg25/eg21/efeg18/eg29/33f3feg11/e",
  "g43/7fbfefffffeg411/eg17/effffffffeffffff7g23/7g28/eg168/3f7g14/73g31/7g20/7g41/8bfffe",
  "g12/6g23/7g10/effffff7g34/eg135/5g11/eg15/ef4g43/dg27/cfcg27/eg35/eff7ffffffff7fffffff",
  "f7g32/bg14/77g10/dffffff7g10/7g16/ddfffff7g52/effffff"]

/-- Packed bitset 38 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask38 : Nat := sunMask% [
  "g364/dcfffffeffffffeffffeg12/dffffdfffffeffffffdfffffdg21/dg28/dfdg12/7ff5g29/5ff7fff7",
  "g13/5fffffdg11/7fff7g43/effefeffffffag20/bffaffffafffaffbg11/effffefffffefffffffffbfbg",
  "21/bfag48/7fff7fffff7g11/bg13/7fff7g35/7fffffdefffag18/dg12/9fffffafffff9fffddg10/bfff",
  "ffebg52/5g17/e9g10/9fffffb7ffff55g10/3fffff8bg29/7g17/7fffffffbffffag35/effffbg13/bfff",
  "bg25/eg16/bg130/7g13/effefefffe7g13/7ffffffffe7effffffefffffeffefefffffeg18/6fff7g25/a",
  "ffbfaffffffeffffag12/7ffffbg12/7ff7ffeff7fffffbfafff7feg11/bg34/bg13/bffbfbg12/dfffffb",
  "ffbfbffff9f1g20/bff7fffdg283/dffcg17/65fffffffdffdffffff7g10/7ffeff7ffeff67eg10/5ffffe",
  "fdffffffeg170/77fffffffdffffb3g23/bfffbffff7ff7g17/7fff7g30/bg24/5g23/5fffff8ffffbffff",
  "ff7g34/bg11/efffefeg11/eg22/7g17/dg10/efeg22/7g23/7ffff5ffffffffdffeg17/5g17/effdfffdg",
  "17/5g28/cffffff7g22/ag38/7ffffffff7ffffffff7ffffffffbg23/bbg13/7g11/dg17/7g17/5ff7ff7f",
  "f7fffff7fcg41/effffff"]

/-- Packed bitset 39 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask39 : Nat := sunMask% [
  "g364/dcfff9feffffffeffbfedg11/dffffdffffdfffffffcfffffdffffffffbdffffffeg33/9fcg15/5ff",
  "fff33g22/5ff7ff77ffff3bf7ff3ff1fff3f9ff13ffffb3ffff3ffffffff5ffdffffff7g24/eeffffefffe",
  "ffag20/bffffffffaffaffaffaffffffffeffafefffffefffffffffbfffffffeg15/afeg10/dfbg21/dfff",
  "ffffdg11/bg11/3fffbg11/7fdfffffffff1fdfff7g23/bfffffdcfffbg11/bff8fff9effffffdff9fdfff",
  "ffdafffff9ffbdfafffbfaffffefffabfdff9fffffbbfcfffddg21/affffff9ffff1fffff91g10/89eg15/",
  "55ffff77eg15/89g22/cfeffff7g16/bbfffffff3ff3fefffffcffffff9ff55eg12/7fffddbff27f9fffdf",
  "ffffff9ff95dg15/15ffffd5cg17/dfffbg23/efffffbbg28/effffffbffffefffffabffffbffffffbg22/",
  "abg24/dcffffceffffeffffff7fffff7ffffdg12/cfffffcffffcfffffedg16/c6g16/dg11/eaffffeffff",
  "ff6ff2feaffffeffffff7ff3ff7fffffaffffe6ff6ffaffffffff3fffff2fefffffffff3fffffefeg15/ag",
  "23/dff7ff7fedffffeffffff5ff7fffff7ffffffff7ff7g11/7fefffffe5ffffffff5ff7ffdg17/dg264/b",
  "f9ffffdffff5fffffffdfffffffff5dbfff3fffffffdfffbfffff1dffffffdfffffffffdfdfff5dg22/bff",
  "ffffefffffefffeff6ffffc9g11/7ff7ffffffffaffeg17/efcffffff7ffffffff7fffffefcg15/efcfffe",
  "fffffffdg36/7ff5fdffffbf9fffdf5fff7fbfffbfffffbf5ff5ffffffff5ffdfd7g21/bfffffffag11/af",
  "ffffffff5fffffff7fffffffff5fafff7fefffdf7fff5fafffffffff7f7g11/7fff5fffff7g24/dfff7fff",
  "ff75fcff7fcfff7dfffffffdffffffff75feffffffff7ffffff5g10/efeg12/cfff7cffff7g12/dg10/5ff",
  "ff5ffffffffcff4ffcff47g10/5fffffd5feffeffeffeffcfffdffffdfffff77fdffdfffff5ffcffc7g16/",
  "cg14/7ff3fffffebffffag17/bg11/6ffffffff7fffbffff7ffffffff7ff3fffff3bf7g20/bbffffbg13/e",
  "fffcfcfffcfcfffffeg39/efcfffffeg35/effffff"]

/-- Packed bitset 40 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask40 : Nat := sunMask% [
  "g489/5g29/5ff7ff77fffffbf7ff3ff3fff3ffff77fffff3ffffbffffffffdffdffffff7g24/eeffffefff",
  "fffag29/bffbffaffaffffffffeffefefffffeg17/eg17/eg10/dg23/dg47/7g11/5fffff7g29/ddfffbg1",
  "4/9fff9fffffffdff9fdfffffdffffff9fffdfbfffbfeffffffffabfdff9ffffffffcfffddg28/dffff1g1",
  "7/bdg16/55fffff7g16/edg29/7g16/bffffffff3ffffeg12/9ff75g17/ddbffb7g13/dfff5dg16/5ffffd",
  "5cg17/dfffbg23/eg35/effffffbffffefffffag12/bg22/ebg145/6ff6ffbg11/7fffff7fffffbfffffef",
  "f6ffeffffffff7fffffag17/eg17/eg26/7ff7ffdg11/5ff7fffff7g23/7g23/dg17/dg276/5g17/5dg16/",
  "bfffff5dffffffdfffffffffdfdfff5dg22/bg12/effffff6fffff9g11/7ff7g29/efdg21/efcg17/cg11/",
  "dg36/7ff5fdffffbf9fffdg17/bffffdffffffff5ffdfd7g21/bfffffffag59/eg62/7ffffffffeff7ffff",
  "f7dfffffffdffffffff75g10/7ffffff5g10/efeg22/7g12/dg10/5ffff5ffffffffdff6fffff77g10/5ff",
  "fffd5fffffffefffffcfffdg10/77fdffdffffffffcffc7g31/7ff3g11/eg17/bg20/7g27/bg23/bffffbg",
  "13/efffffffffeg47/efcfffffeg35/effffff"]

/-- Packed bitset 41 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask41 : Nat := sunMask% [
  "g364/dcfffdfeffffffefffffdg16/dffffdfffffffcfffffdfffffffffdg40/dfdg15/5fffff77g22/5ff",
  "7ff77ffff7ffffffff5fff7fdffdffffff7ffff7g44/effffeffffffeg35/eg11/effffefffffeg70/dg47",
  "/7g17/7g149/dffff5fffffd5g10/cdg16/55ffff77g16/cdg29/7g25/7ff7fefffffeg24/7ffffffff77g",
  "17/7g16/7ffffff7g46/eg47/efffffeg61/dg24/7ffffdg12/cfffffcffffcfffffedg16/d6g41/efffff",
  "eg17/7g11/eff7ffeg14/7g11/7g47/dffffffffdg14/7fffff7g23/7ffffffff5ffffffff7ff7g20/dg37",
  "3/efffffeffffffeg20/7g29/eg41/efeg11/dg36/7ff5g14/7g17/5g11/5ffffd7g41/eg33/7fefffff7f",
  "ff5fefffffffff7f7g11/7g34/dfffffffff75g28/75g10/7ffffff5g10/efeg16/7dffff7g12/dg10/5ff",
  "ff5ffffffffcffeg17/5fffffd5fffffffefffffcfffdffffdffffff7ffffdffffffffcfff7g31/7ff7g41",
  "/7ffffffff7g17/7ff7fffff7g49/cg53/cfffffeg35/effffff"]

/-- Packed bitset 42 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask42 : Nat := sunMask% [
  "g364/dcfffdfeffffffeffffedg11/dffffdffffdfffffffcfffffdfffffffffdg40/dfdg15/5g29/5ff7f",
  "f77ffff7ffffffff5fff7fdffdffffff7g49/effffeffffffag20/bg11/bffag11/effffefffffefffffff",
  "ffbg23/bfeg34/dg35/bg11/7fdfffffffffbfdfff7g23/bfffffdefffbg11/bffffffdg12/dfffffdg10/",
  "dg16/abffff9g12/ddg21/affffff9ffff1g17/e9g16/55ffff77g16/89g29/7g16/bbfffffff3ffffeg30",
  "/7ffffffff77g13/bfff7g16/7g53/effffffbg28/eg11/efffffabg11/bg22/bbg25/effffeg18/7g17/e",
  "fffffeffffefffffeg18/6g28/eaffffeffffffeffbfeag11/7fffff7g11/6ff7ffeffffffffbfffff3fef",
  "ffffffff7g56/dg11/5ff7fffff7ffffffff7g14/7g17/7g403/effffffefffffbg11/7ff7g29/eg41/efe",
  "fffefffffffdg36/7ff5ffffffbfffffffdfffffbfffbfffffff5ffdg13/d7g21/bg37/7g17/efffff7fff",
  "ffag11/7g11/7g34/dg17/eg21/75g10/7ffffff5g10/efeg22/7g12/dg10/7ffff5ffffffffcffeffcff6",
  "g11/5g14/effeffcfffdffffdffffff7ffffdffffffffdfff7g16/eg17/bg29/bg11/7ffffffff7g17/7ff",
  "ffffff3bg22/bbffffbg13/efffffffffeg47/efcg41/effffff"]

/-- Packed bitset 43 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask43 : Nat := sunMask% [
  "g371/effffffeg27/dfffffffcfffffdg16/eg51/5fffff77g22/5ff7ff77g13/7fff7ffff77fffff7g23/",
  "7g25/effffeffffffeg35/eg11/effffefffffeg17/eg15/eg36/dg47/7g11/dfffff7g29/ddg22/dg12/d",
  "fffffdg10/dg16/efffffdg12/ddg28/dffff5ffffff7g11/dg16/55g23/dg29/7g25/7ffffeg12/dff7g2",
  "3/77g13/dfff5dg16/dfffff5cg17/dg27/eg47/efffffeg35/eg146/eff6g17/7ff7g11/eff6ffeffffff",
  "ff7fffff6g17/eg17/eg26/7ff7ffdg14/7fffff7g23/7g41/dg266/dfffffffff5g17/ddg22/5dffffffd",
  "fffffffffdfffff5dg42/6fffffdg14/7g29/efdg39/efdg11/dg36/7ff5fdg12/7g20/dg13/d7g41/eg39",
  "/dfffffdfeg27/dg40/77fcff7fffff7dg16/75g10/7ffffff5g12/eg16/7fffff7g12/dg10/5ffff5ffff",
  "ffffcff4g17/5fffffd5fffffffefffffcfffdg10/77ffffdg11/e7g46/eg169/dg48/"]

/-- Packed bitset 44 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask44 : Nat := sunMask% [
  "c220484168ffffffff4824c86222faff225f482469593fdb5820485f204840224c50f0686f226ecfa8c8c8",
  "ffdf6f204f4f654c4f304bff226f49204af7315933f6faffffff5d644c1022499f2f6f1131595464cc30a4",
  "6812204898a8cfdcfcfc3ff26f9fa8ead8ffdfdf204f5f6078112049ffffff51f14a73bf5921eg10/8af58",
  "a8af58afaf5f30af5922affa20af5832afd8a0ff5c3bff792faf7eafafd8afff5f6fafdf6feff820af5fff",
  "af5861ef5aceedcc7767feffffff4c65fc44674cg18/44654cf6656c55654c44f76effffffcfedccddff5f",
  "4f674fff6f4f5465fdff6d4c4565fe53315b1371fbffffffff755f17735b9fb9ff13715b9331db13317b13",
  "31fb133b7f9bf9fb3f337f9fb9dbg12/5f71fb1331dbff715bd3315b467c6c236afaffffff28fc48002f48",
  "8f284f00284d212cc800f84f1f395900a84c64fcfc3f7b7fafaaea99ff5f4f684fffffff002f4fff2848cf",
  "284a5f31f915f1g20/9f33ff1d31f91531fd1531f91f39f93f33ff55fdffbfbbffdfb9f9g15/9f9157ff9f",
  "fbbf95571fbffffffbffafag12/8ffac9aff8cf8cf8c9ccf8c8ccffc8dffdddcff8dc9ff9f9affeee8ffcf",
  "8ffffffcff8cfcffccc8cffcbfffac8cdfcca42bf4901e4f9ffffff48e44f88aecfcfa64fffffff9cacca0",
  "0a448faacc800bf4e00f4682ff66fffafd8ffffff4fa44fffe44800a469ffa66a41af4afaafdcd9e8fefff",
  "fff88acdc88aadc9fbddfc8a8dd88a8dc8aa9dcdaa8dc8ab9dc88f8fcafbafefffffff8ffdfcfa8dfcfe8d",
  "cc8a8ddffb8dcefbbfeg120/4f644c4f64fcffffff4cfc4cf5f64ecfedcf4f644d4464dc4675ccffffff44",
  "644cccfcecef666ecfeeccccffff4f654f4f665eg12/456f4f5220483162f8ffffff183f68ffffff9f2fef",
  "1028c91120c8ffffff56664c10304c12f0687f6efe9fa8c898ff5f5f206f5f644c102049g13/2226aff64f",
  "cffffff0c2448446f6c8ff04f56644d0020d82020fc13206a11315dffffff2ff26eafa8ca98ff5f4fa0ff4",
  "f6048f1317g14/aa8cdd9e8f9ffffff582449512a59df604f72226b7222ef532059522849f0204d50f069f",
  "f6a6fdfa8c9f8ffdf5ff04f7f626b502049ff21f97322fbcafae88bfaffffffff8afef88afac88ffefffbf",
  "bd98afac98afac89afae8ffffff9ffae8affaee9ffbdf8affffeffacfcffac8cefecdfffaeacbfacag120/",
  "53b9f93371f9ffffff1d75f91337f99f31ff3577f911b1f91131f91331f91131fd11f1f93f33ff9fb9f999",
  "ffff5fb1ff7f7bfb1971f9ff31f95131fb432f5a016ff8ffffff4f245833277a8f247f0da4590324d84564",
  "fc1f2458ffffff01f4fc2f267e8facd8f9ff5fcf245f4f6c5cffffffff2459f1245a42214a0160faffffff",
  "082c4a8aaeeeffffff0021fbf820caffffff3a366a00204e84f0eaafaaefafaaea88ff5f5f33ff4f604a8c",
  "a8cbffa8ca41304a627f5a4564feffffff08255af0b25f8f20df11b15b02ffda00205a1320fb00205e00f0",
  "7a2f227fcff8dabfff5fffffff4f605a10a05bff257a41205affffff0ff1f8ffffff4cfc4d04f248cff84f",
  "0cf059ffffff04ff4916f0480ff84c44f46c2ff26e9ff8c9fcff5f4ff04fffffff44f0fffff04845f04b72",
  "226a6762faffffff3a266a33337baf636ff622ebfaaaea22226a3a2e6a626fff66f66effff6eafaafaaeff",
  "ffffaeef6f626a322f6bff2a6a63226a5fef6c77effeffffffdcffcd76ef6effffff76ff6f54efccf4ef6c",
  "5feffc54ef4cffffff7fffffdfefcddcff5f5fff4f5fff4c55ffddffff4cf5ef5e"]

/-- Packed bitset 45 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask45 : Nat := sunMask% [
  "4220484160ffffffff4824486222fadf205f402049513fd95020485f204840204c50f0686f226ecfa8c8c8",
  "ffdf4f204f4f654c4f3049ff226f41204af3315933f2faffffff5d644c1022499f2f4f1131595464cc1020",
  "4812204898a8cfdcfcfc3ff26f9fa8c898ffdf5f204f5f6058112049ffffff51f14a73bf5921eg10/8af58",
  "20af58afaf5f30af5922affa20af5832af5820ff5c31ff792faf7eafafd8afff5f6faf5f6feff820af5fff",
  "af5861af5aceedcc6767feffffff4c65fc44674cg18/44654cf6654c55654c44f56cffffffcfedccddff5f",
  "4f654fff6f4f5465fdff654c4565fe53315b1371fbffffffff755f13335b9fb9ff13315b1331db13315b13",
  "31fb13315f9bf9fb3f337f9fb9dbg12/5f71fb13315bff315b53315b467c4c236afaffffff08fc48002f48",
  "8f284f0028490128c800f84f1f395900284c44fcfc3f3b7fafaaea99ff5f4f284fffffff002f4fff28484f",
  "284a5731f91571g20/9f31ff1531f91531f91531f91731f93733ff55f5ffbfbbff9fb9f9g12/dff9f9153f",
  "f9ffb9f95531fbffffffaffafag12/8ffac98ff8cf8cf8c98cf8c88cffc8dffddd8ff8dc9ff9f9affaee8f",
  "f8f8ffffffcff8cfcffccc8cffc9fff8c8cdf8ca42bf4901e4f9ffffff08a44f88aecf8fa44fffffff98ac",
  "c800a448faacc800bf4c00f4682ff66fffafd8ffffff4fa44fffe44800a449ffa66a41af4afaafdc89e8fc",
  "ffffff88acdc88aadc9fb9df88a8dd88a8dc88a9dc9aa8dc88b9dc88f8fcafbafefffffff8ffdfcfa8dfcf",
  "e8dc88a8ddffb8dcebbbfeg120/4f644c4564fcffffff4cf44cf5f64ccfedcf4f644d4464dc44754cfffff",
  "f44644cccfcec6f666ecfecccccffff4f654f4f645cg12/456f4f5220481160f8ffffff183f48ffffff9f2",
  "f4f1020491120c8ffffff56644c10304c10f0687f66fe9fa8c898ff5f5f204f5f644c102049g13/2226aff",
  "64fcffffff082448446f4c8ff04f54644d0020d80020f813204811315dffffff2ff26e8fa8c898ff5f4f20",
  "ff4f6048f1315g13/daa8c9d9e8f9ffffff582449512259df204f72226b7222ef512059522049f0204d50f",
  "069ff226fdfa8c9d8ffdf5ff04f7f626b502049ff21f97322fbcafac88bfaffffffff8afef88afac88ffaf",
  "ffbfbd98afac98afac89afac8ffffff9ffae8affaee9ffbdf8affdfcffacfcffac8cefecdfffaeacbfacag",
  "120/5331f91171f9ffffff1935f91133f99f31ff1131f91131f91131f91331f91131fd11f1f93f33ff9fb9",
  "f999ffff5f31ff7f73fb1131f9ff31f95131fb432f58016ff8ffffff0f245833277a8f245f0124590124d8",
  "4564fc1f2458ffffff01f4782f267e8facd8f9ff5f4f245f4f645cffffffff2459f1245a42214a0160faff",
  "ffff08244a88aacaffffff0021fbf020caffffff32326a00204e00f06aafaaefafaaea88ff5f5f31ff4f60",
  "4a88a8cbffa8ca41304a423f5a4564feffffff08255af0325f8f205f11315b00ffda00205a1320fb00205e",
  "00f07a2f227f8ff8da9fff5fffffff4f605a10205bff215a41205affffff0ff1f8ffffff4cf44d04f2488f",
  "f04f04f059ffffff04ff4916f0480ff04c44f46c2ff26e9ff8c9fcff5f4ff04fffffff04f0fffff04845f0",
  "4b62226a2362faffffff3a266a33337baf236ff2226bfaaaea22226a32226a222fff66f66effff6eafaafa",
  "aaff7fffaaef6f626a322f6bff226a63226a5fef4c77effeffffffdcffcd76ef6effffff76ff6f54efccf4",
  "ef4c5feffc54ef4cffffff7fff7fdfefcddcff5f5fff4f5fff4c55ff5dffff4cf5ef5e"]

/-- Packed bitset 46 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask46 : Nat := sunMask% [
  "f6fffffdfdg16/bffffffbffffbffff93g11/3bfffafbg10/3bfffffbg17/dffff3bfffffffffdffffffff",
  "5ff7g12/7f5g11/effffffff67ffff7ffefff7f4ffeffcg17/eg17/7ff77f5ffffffff7ffffffff5ffdg14",
  "/5g14/afffffafffffdff5ffafffffaffdffbff7g17/dg14/dff5fffffdffdg23/d75ffff7g22/5ffdffef",
  "fefffffeff6ff7g11/effdg17/577ffffffeff5f5fff3f1dffff5g11/75fffff5g10/5fff3f1fff3ff7fff",
  "f7fffbfbfffbfbfffff3g23/5fff3f3dffffddff7f7fffffd7ff7g13/d5fff7ffffffd5ffffdfff33dffff",
  "ff5ffffffffbfffffffdffff7g13/dg14/33fdfffbbg10/bg29/33ffffbfffff33g10/3bg16/bg35/bg18/",
  "eg23/beffdfcfffffafffdffeffffdfffff9g11/eeffffeg17/ceffdg11/dfcfff7bffff5fdg11/dg11/7f",
  "ffffffffdbdg10/bdfffffffffdfdfffff7g23/5fffdf7ffffbffff5fffffabffffdfcfffffffffdffffff",
  "bg10/abffff9b8fffafffffffcfffabffff9f9fffffag23/cffffbbffffb8g249/6b55g14/d7f7ffffffff",
  "f3ffffcbcg15/6765ffef8dff6ff7fff7ffffffeg17/45fff375g15/b26g16/55fffff6ffff64ffff4g17/",
  "26fffbddg16/eefffffdg15/b3g15/bbffffdg11/d7g11/7g10/33ffff3fffff33g17/7g10/9g18/3fffff",
  "bffff7fffffffeeg40/bffffffeffffbg11/bfffffaeg23/eg10/aeffffeg243/7fffff77g13/7fff3f7ff",
  "fffffffb6fffbbefff7fffffffe7ffffffff3ffffff36g34/bg138/eg16/bffffffbfffbbffffag11/bbaf",
  "ffafafffafaffffbag23/effffbfffffbg18/5fffffffffdfddg10/ccffff5fffffffff4ffcff6f4cffffc",
  "effdfcg18/dg14/5f7fffffecffffcfff2bf6ff776g10/7fffff3f7g10/efffffefffaffeffabffffaffff",
  "f6fe7g10/ag17/eeff37f7ffffaeff7f6ffffff7ff7g20/7ffffffffeg11/cffeffffffffeg20/eg17/4ff",
  "7ffdfffffdff7ffff"]

/-- Packed bitset 47 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask47 : Nat := sunMask% [
  "f7fffffffdg33/9g12/7bg16/7bg48/5g15/7f7g20/7g12/7f5g41/7fff7f5ffffffff7g47/bffffffff7f",
  "fbg14/7g35/7g32/d75ffff7g22/dg35/dg18/7g12/7g11/5g11/75fffff5g10/5fff3f1fff3ff7g14/bg3",
  "7/bdffffddffff7fffffd7g16/d5g10/ddffffffff3fdffffff5g16/dffff7g13/dg17/dfffbg65/7g108/",
  "bg75/7fffffffdg11/dg21/dfdg11/dg17/7g53/dfffffffffdg23/bf9fffbfffffffdfffffffffbf9ffff",
  "fbg29/bfffff9g249/7fdg33/dbg16/77f5ffffddfffffffff7g25/7fff3f5g17/7g16/55fffff7fffffdf",
  "fff5g18/7g29/dg196/bg11/bg17/bg35/bg270/7g15/bffffbfffff7g17/3g42/bg166/bbffffbg11/bbg",
  "10/bfffffffbg28/bfffffbg18/5fffffffffdfddg10/ddffff5fffffffffdffdffffddg29/dg23/dg11/7",
  "fff7g11/7fffff7f7g41/7g33/7f7ffffbfffff7ffffff7g95/7fffffdfffffdfffffff"]

/-- Packed bitset 48 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask48 : Nat := sunMask% [
  "fefffffdfdg28/bffffbg13/bg16/bbfffffbg165/dg41/dfffffag11/bg35/dg11/dg23/df5ffff7g22/7",
  "fffffeffefffffeg17/effdg18/7g10/5f7fff3f9fffff5g18/dg10/5fff3fbfff3ff7ffff7fffffffffbf",
  "bfffffbg27/7ffdfffffdffff7g23/d5fff7g17/bfffffff5g16/dffff7g13/dg21/bbg46/bffffffbg10/",
  "3bg16/bg54/eg29/efffffffffdg13/dg11/eeffffeg17/ceg14/dfffff7fffff5fdg11/dg35/dffffffff",
  "fdg31/dg21/afffffdg11/dffffffbg10/abffffbbefffbfffffffefffffffff9fdg29/dg10/bcg267/dg1",
  "7/cbg16/effdffffddg34/dg23/b6g16/55fffff6g10/4g17/26ffffddg16/eefffffdg50/dg23/bbffffb",
  "fffffbbg28/9g24/bg13/eg40/bg11/bg11/bfffffeeg23/eg10/aeg248/7fffff77g13/7fff3f7fffffff",
  "ffb7fffbbffff7ffffffff7ffffffff3ffffff77g173/eg27/bbffffag11/bbffffffefffaffffffbeg23/",
  "eg10/bg18/5fffffffffdfddg16/5fffffffff5ffdff7f7fffffdg48/dg11/7fff7g11/7fffffbf7g10/ef",
  "ffffeg24/7g10/ag22/7f7ffffaeffff6ffffff7g47/eg29/eg17/eff7ffdfffffdff7ffff"]

/-- Packed bitset 49 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask49 : Nat := sunMask% [
  "fffffffffdg16/bg11/bffffbg13/bg16/bbg207/bfffffdff5ffbffffffffdffbg35/dffffffffdffdg23",
  "/df5ffff7g22/dg35/dg17/57g10/5g13/5g11/75fffff5g10/5fff3fbfff3ff7ffff7fffffffffbg35/3f",
  "fdfffffdffff7g23/d5fff7ffffffd5g17/5g16/dffff7g13/dg15/7fdfffbbg40/3g23/3g17/bg35/bg46",
  "/dfdfffffffffdg13/dg35/dg15/dfdfff7fffffffdg11/dg11/7g23/dg17/7g23/dfffdg11/5fffffbg17",
  "/dg23/bfffffbg17/bfdg29/dg11/dg267/dg12/bffffdbdg18/dffffddg34/dffffffdg16/37g16/55fff",
  "ff7ffff75ffff5g17/37ffffddg23/dg50/d7g11/7g16/3fffff33g28/9g18/7fffffbffff7g49/bg11/bg",
  "53/bg249/7ffffff7g13/7fff3f7fffffffffb7fffbfffff7ffffffff7ffffffff3ffffff77g201/bbffff",
  "bg11/bbg10/bg42/bg18/5fffffffffdfddg10/ddffff5fffffffff5ffdff7f7fffffdg48/dffffdg126/7",
  "g101/dfffffdfffffff"]

/-- Packed bitset 50 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask50 : Nat := sunMask% [
  "f6fffffdfdg28/bffff9g12/7bg16/3g29/3bg18/5g15/7f5g29/efff7f5g23/eg17/7ff77f5ffffffff7g",
  "41/ag17/bg83/d75ffff7g37/eff6ff7g11/effdg17/577ffffffeffff7fffffddffff5g11/75fffff5g10",
  "/5fff7f9fff3ff7g14/bg35/3f3dffffddff7f7fffffd7ff7g13/d5g16/dfffbfdffffff5g16/dffff7g13",
  "/dg21/bbg46/bffffffbg10/3bg16/bg35/bg18/eg27/dfcfffffbfffdg26/effffeg18/eg20/7fffff5fd",
  "g11/dg21/dfdg11/dg17/7g29/7g15/efffffdg11/dg23/9f9fffbfffffffdfffefffffbf9fffffbg29/bf",
  "ffffag249/6fd5g15/7f7g14/cbg16/77f5ffefedfffffffff7ffffffeg18/5fff375g16/e7g16/55fffff",
  "7g10/4g17/b7fffffdg16/effffffdg196/bffffffeffffbg11/bfffffbeg23/eg10/ag514/bg10/bbffff",
  "ag11/bbbfffefefffafaffffbg29/bfffffbg18/5fffffffffdfddg16/5fffffffffcffcffffddfffffeff",
  "dfcg18/dg14/7f7ffffffcffffefff6ff6ff776g10/7fffff7f7g10/efffffffffeffeffbg11/6ff7g32/3",
  "7f7ffffaeff7f6ffffff7g23/7g71/5fffffdfffffdfffffff"]

/-- Packed bitset 51 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask51 : Nat := sunMask% [
  "g121/7395fb3f6ffffffffdfffdg13/b7b3ffffeeeffbfcef9220cffffffffefcg15/ag12/7b7g17/4ff3b",
  "fffe1g30/efffe2affff5fffff2ag17/ag40/5efffceeddff7e7ffffffffccffffc6efeg26/6f5efffe7ff",
  "f4f7eg11/dffdffdfffffffffefcg10/ddfc5efffd77d7fb771g14/dfffdg10/5fff7fbfff7f77fffffff9",
  "f7f7ffffbffff337fffffdg29/dfd77f5fffffffb3fbffffffffbbffdfd3bf5fffffff9bbbffbbbffffbff",
  "5f9fbbdg13/bffbg12/5g21/bbdfdfffffdf39fff5g28/9dbbfff7fffff5fdff9f39ffff3bfff5fdffbfbb",
  "g38/d7g13/bg18/eg16/afffdfffffffdg11/bfffffeeg22/eeg11/effdfffff3ffffb1fdffffffffeaeed",
  "feeefcg13/beeeg14/afff4ff4ffeg11/dg15/eecg10/efff5ff5fffffffddeg15/caafdfffffffc8acfff",
  "baffffbfddfdfaedf8ffffffdfdg26/cfeeg10/bdffeg246/3af7fb363ffffffffbfbg15/dcag15/d6f7cf",
  "dffd4ff7fb6fff6fffffffdff8g10/df6f5g20/aab6fff66ffffffff8caedfce6fffffffffdee5fffbfaff",
  "f8f4ff9b60ef9f315g17/dff9ff5fffffffcffcg22/abcg13/dceefffbffdffffffffeeefffbaaeffbfedf",
  "fabaffffbacg20/8ffdg21/bbg369/73f7ff37g11/bffff33f7fffffffbfbffff3bffff7f7ffbfbg10/7f7",
  "ffbf777g21/7f7g14/7ff7fef29ffbff3g14/cfefffffffffede5ffffbbffffffffbf37ffdf65fffdg30/6",
  "9g10/b9ffcfffffeeffffedfcffffffffa8afdg13/99b9ffaag10/9bbfff8ffadffcffffafaeg20/dfecdf",
  "ffffffffbdffefeg12/5fffffffffcfedff6ff4ffffffffdf5fffffffff4ff4ff7ffffffffeg11/6g34/cc",
  "ff5ff4fff6b7fef6fffffffffbfafffffbf7g10/ag17/eefef6ffffff76fffff6g19/ef6a6fffffffffbbe",
  "fef6g10/7efffffffffdcffdg29/efdfffffdfffdg17/dg13/dfffcg11/cff5ffdf"]

/-- Packed bitset 52 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask52 : Nat := sunMask% [
  "g123/95ff7f7g12/dg14/7f3fffffffffbfdfffbb9dg10/dg15/bg12/7bg18/5ffffffff5g30/eg10/5fff",
  "ff2eg17/eg40/dfffffffddff7eg10/cg35/effeg26/dffdg22/dfffdg13/5g18/dg10/5fff7fbfff7ff7g",
  "16/bfffff3ffffffdg35/5g23/dfffbg11/bbffffbfffffff7g35/dg21/bbg15/dg29/dfffff7fffffdfdf",
  "fff3dfffffffff5fdffffbg90/afffdfffffffdg17/eeg22/eg15/dg11/7g11/eeeffffffeg14/eeeg18/6",
  "ff4g43/efffdff7ffffffffdeg28/aaefffbaffffbfdffffaefffffffffdfdg28/eg11/bdg268/bg16/eag",
  "16/effefffffefffffffffeg10/bg37/b6ffff6g11/edg16/5g11/cfffff2effff55g17/dfffffdg34/bdg",
  "14/dffffffffdg14/bbbfffbfffffbbbffffbbdg20/9ffdg21/bg376/77g11/bfffff3f7fffffffffbffff",
  "bbffff7g17/7ffffff77g42/7g130/efffffffffaag16/bbbfffag11/bbffffffafffeffffffaeg22/eeg1",
  "0/bg18/5fffffffffdffdg14/df5fffffffff5fffff7g59/dffdfffff7fff6g11/afffffbf7g10/ag17/ef",
  "fff6ffffff77g40/beg26/dffdg29/eg11/dg17/dg32/dffdf"]

/-- Packed bitset 53 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask53 : Nat := sunMask% [
  "g123/bfffbg10/dg20/bg14/dg30/bg41/9g34/e2bffffdffffffbg17/bg40/dffffcffdg14/cdg65/dg25",
  "/dg14/bff1g29/5fffffbg28/33g40/7g123/dffffffdg28/ddfffff7fffffdg12/7ffff7ffffffbg90/bf",
  "ffdfffffffdg11/bfffffeg39/dg160/ccbcffffbfffffffffdfbeg52/bg255/bbfbg10/bg16/ebg30/bg1",
  "73/bg21/bg17/bbbg16/bg22/bg24/bbg375/3g17/33g11/bffff3bg11/bg17/77g22/7g21/eg35/eg19/7",
  "fffff7g35/7g11/bg138/5g27/df5fffffffff5g61/dfffdfffffffbg16/bfffffbg30/effff7ffffff7g4",
  "0/bbg26/dcg34/dfffffdg54/dffff"]

/-- Packed bitset 54 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask54 : Nat := sunMask% [
  "g123/bffb3f7ffffffffdg18/7b3fffffffffbfdffdbb9g11/dg15/bg12/7g28/1g34/e2bffffdfffff2bg",
  "17/bg40/dffffcffdfff7g10/cdg65/dg25/dffcdg10/bff5g29/5fffffbfffff7g17/bfffff3g38/dg125",
  "/dffffff7g28/ddfffff7fffffdg17/7ffffffbg39/dg50/bfffdfffffffdg11/bfffffeg39/dg131/dg18",
  "/bg10/abcfffbbffffbfdffffbeg11/dg40/bdg268/bg16/cbg16/efffffffdg21/ag52/cffeg14/dg14/e",
  "fffffaffdg35/eg26/bg17/eg21/bbbg16/bag21/8g24/bbg375/3g12/bfffff3g11/bffff3bffff7f7g22",
  "/77g22/7g270/5fffffffffdg19/5fffffffff5fffff7g59/dg24/bfffffbg30/effff7ffffff7g26/ef7g",
  "11/bg63/dfffffdg54/dffff"]

/-- Packed bitset 55 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask55 : Nat := sunMask% [
  "g122/bbfffffeg29/bffffeffffbfeffffbbfffffffffefeg15/bg36/bffff5g30/eg10/5ffffffag17/ag",
  "40/defffffedffffeg10/dg47/eg17/dg12/eg12/dffffeffffffdfffff5g29/5fffffbg23/bfffff3g51/",
  "7g11/bffffffbg10/bbbfffbbg11/bbg52/bbg10/bffffdg29/dbffff7fffff5g12/3ffff5ffffffbg90/b",
  "fffdfffffffdg11/bfffffeg39/dg11/5fdg11/eg21/eg23/4g47/dg11/deg28/eacffffaffffffdffffae",
  "fffffffffdfdg28/eg11/bg251/bfffff77g10/bg16/ebg18/7fffffffff7fbffff7g10/bg37/bg16/efff",
  "ff7g10/ee5fffffffff9f7ffff61ffff31g538/3g17/bfffff3g11/bffff3bg11/bg17/77g22/7g148/dfe",
  "fffffffffceg16/dfffffeg19/efffcffffffeeg22/eg17/eg12/5fffffffffefeg15/df5fffffffff5g61",
  "/cfffdffffff6bg16/ag18/eg17/effff6ffffff7g40/bbg15/7eg10/dg95/dffff"]

/-- Packed bitset 56 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask56 : Nat := sunMask% [
  "g244/5fa1g28/bfefffb2efffb5ff7ff2ffdffffffffbffffffef7fafefffag18/5ff7ffffffff5ff5fcef",
  "ddff7e7fffffffffdf5ffcfeg21/d5fffffeedeffff7eg13/efffefddffdg13/d5fffffffdffc5g10/bf75",
  "g14/dfffdfffffff9ff5fff3fbfff3ff7ff3b7ffff7ffffffbffffbbffbfffdg19/d7ffdfffffffdff55ff",
  "fffffbffeg11/d5fdf3ffffff84ffffeffbfbfffdfff6g16/dffff7f7ffffaef9fffdg21/baefdffd4fdff",
  "ffffffdg22/37ffddf7fff7ffff9dffffdf3dfffffffff5fdffffbg39/dffdffffffffbffeg23/8g15/dg1",
  "9/bffeffeefeffcg14/effcg11/effedfdfff7fffff7g13/dg11/77g22/dffffff7ffdff7ffff7g23/dfff",
  "5g11/5ff7ffafffffdeg10/dbfffffbg10/aaefffbaffffaffffffeefffffdfff9fdffffbeg23/cg10/bcg",
  "128/effdefefeg12/dffffffefffffffeffefffeeefffeg13/dg17/eeg13/effeg15/dffeffbffeg14/9bg",
  "11/affffca9g15/effcffffdcffaffffffeffffff9dff8g13/dg23/36ffff4g11/55fcffffffff45fdff4f",
  "fffffffbffffffff26fdff55g13/effccfffffdfffffffcff4ffffff7g16/bcg14/93f7fdfff5fff7f5fff",
  "fffffb2bffdbfffffa3bffffeecff9fag10/eefff8ffdg15/7f5fffafffffffffefffefbg21/cffffeffff",
  "fbfffffbffbffffffffbg11/bffeffeefbfffdfeg11/effbffffffdffffaefefffcg242/7ff7ff36g11/3f",
  "7fff2f7ffff6ffffa6fffbaefff7fffffff7fffffffff3ffffff667g163/efffffedfcffffffffb9bdg11/",
  "9df99b9fffaffff99ffffdbbfffcffedff8ffffefaeg20/dff8ffdfffffffbdg17/5fffffffffdfdg11/dd",
  "ffdf5fffffffff5fffff7f7fffffdg17/ddg32/df5dfffff7fef6fffffffffbf3fffffbf7g10/affffeeg1",
  "6/7ffffff77fffffffefeeffag11/eff2ffff7f7ffffaefffffffdfff6g47/efdfffffdfef5g17/cg13/df",
  "fffff7ffdfffffeff5ff5f"]

/-- Packed bitset 57 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask57 : Nat := sunMask% [
  "g247/5g35/3fffff5ff7ff3g11/bg35/5ff7ffffffff5ff5g20/df7g27/5g35/dg17/5g11/5g13/5g18/dg",
  "10/5fff3fbfff3ff7ffff7g17/bffffffdg20/7ffdg10/75g22/d5fff7ffffffd5fffffffffbfffffff7g1",
  "6/dffff7g13/dg21/bbg40/3g23/bg17/bg94/dg19/bg11/dg17/dg15/dfdfff7fffff7g13/dg11/7g23/d",
  "g17/7g23/dfffdg11/5g383/dg12/bffffdbdg18/dffffddg16/9dg40/bfffffdg11/ddg10/ddffffdg17/",
  "bfffffddg16/ddfffffdg10/dg39/d7g11/7g11/3g10/bbg28/9g18/7fffffbg54/bg11/bg53/bg249/7ff",
  "fff77g13/7fff3f7fffffffffb7fffbbffff7g17/3ffffff77g197/bfffffffffbfffffbfffffbbg10/bg4",
  "2/bg18/5fffffffffdfdg11/ddffff5fffffffff5fffff7f7g186/7g59/dg17/dg20/7ffdffffffff7ff5f"]

/-- Packed bitset 58 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask58 : Nat := sunMask% [
  "g247/1g35/2fffffdfffff2g11/bg47/dffffcffdfff7g47/efdg27/dg25/dffcdg10/bff5g29/5fffffbg",
  "23/bfffffbg38/dg125/dg31/37ffddf7fff7ffff9dffffdfbdfffffffff7fdffffbg39/dg38/bg15/dg19",
  "/bfffffeg23/eg11/efffdg11/7g25/7g81/dg384/bg11/bffffcbg16/efffffffdfffbg17/8g43/eg23/e",
  "ffdg11/bffffffffaffdg35/cffeg23/bg39/bbbfffffffffabbfffffeg21/8g24/bg42/eg41/eg35/eg25",
  "5/37g11/bfffff3ffffff7ffffbffffbbffff7g17/3ffffff77g293/5g23/dfffff5fffffffff5fffff7f7",
  "g68/ef7g11/bfffffbg35/7ffffff7g26/effag20/dg53/dfffffdg35/dg18/dffff"]

/-- Packed bitset 59 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask59 : Nat := sunMask% [
  "g247/1g35/2fffffdg17/bg16/eg18/5g11/5g59/eg28/ddg16/dg11/c5g10/bff5g29/5fff3fbfff3g25/",
  "bffbg23/d7g10/dg125/dg31/3fffdg11/9fffffdfbg17/bg39/dg38/8g15/dg19/bfffffeg23/eg11/eff",
  "fdg11/7g25/7g41/7g27/dg11/5g247/dg59/dg88/bffffcb9g15/efffffffdfffag55/bfffffeg23/effd",
  "g11/bffffffffaffdg35/cffeg23/bg40/bbfffffffffbbbfffffffff9fbg15/9g24/bfffffffffefffffb",
  "g26/eg41/effbfffffeg11/eg14/eg255/37g17/3g11/befffbbefff7fffffff7fffffffff3ffffff76g17",
  "0/effeg23/bfffffffffag11/bbfffeffefffaffffeffeg53/5g23/dfffff5fffffffff5fffff7f7g182/d",
  "g53/dfffffdg35/dffffff7g11/5ffff"]

/-- Packed bitset 60 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask60 : Nat := sunMask% [
  "g247/5g35/2fffff5fffff2g11/bg35/5g11/5fffffeg17/dg35/effeffff7g21/dffdg26/5g13/5g18/dg",
  "10/5fff3fbfff3ff7ff3g13/bfffffbffffffdg20/7ffdg11/5g10/eg12/dfff7ffffffe7fffffffffbfff",
  "ffff6g21/7ffffffbffffffdg21/bbeg16/dg22/3g10/7fffffdffffff3dfffffffff7fdffffbg54/eg23/",
  "ag15/dg25/eeffffdg17/eg15/dfffff7fffff7g25/77g29/7ffdff7g28/dfff5g11/5ff7ffafffffdg11/",
  "dffffffbg10/abffffbbffffbfffffffefffffffff9fdg29/dg10/bdg249/bg17/dg12/bffffcbg16/effc",
  "ffffdcffbg13/ddg40/36ffff6g12/dg10/47ffff5g17/26ffff55g16/ddfffffdg10/cffffff7g32/dg23",
  "/bbffffbfffffbbg28/9g24/bg13/eg28/eg41/eeg34/eeg254/77g17/3f7fffffffffb6fffbbefff7g17/",
  "3ffffff76g173/eg23/bfffbbffffag11/bbffffffefffaffffffbeg23/eg10/bg18/5fffffffffdg13/df",
  "ffff5fffffffff5fffff7f7g23/dg36/dfffff7fff7g17/bf7g10/efffffeg16/7ffffff77g28/affff7f7",
  "ffffbeg59/eg11/dg17/dg20/7ffdffffffff7ffff"]

/-- Packed bitset 61 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask61 : Nat := sunMask% [
  "f66ffffdfdfffffffffabeffff7ag10/3dfffb7ffff878ffff6afff9aafff4faffff2affffe9g11/cffff6",
  "ffffffbfffffffffd6effff395ff7f6feffffffff664dg13/373f9ff6eeffbfce8f3315ffffffffefdfcff",
  "ffffffe8eafbffffffff4fff727ff3f15ffffffff7f7fef3bffff5eg11/affbffbffbfffffff1bffbfffff",
  "ff1fffbf2ag10/bfffbffaffeffeffeg14/effaf5g11/5effffeeddfffeffefffffffc75fdff77fcg19/67",
  "f6efef76ff7ff6ff6f76effffffffedccfdff7fffffffffefcff7f5fffffdcffd67fef3f95ffff5g17/35g",
  "10/5fff3fbfff3fd7ff3f3fff3fffffbf9fffff3fffff9dg16/5fff3f3dffff9dff7f7fffffeefffeefeff",
  "fffff8ffcg14/9bbfdfbbeeef8facfffbbdff8aaedfcfefcffffffffeaeaf9ffdffffeg16/bbcfffeefeff",
  "bbfffdfdg28/b9f9f7fbfff5fdfdff39ffff33fff5fdffffbg24/9f9g13/777g11/efeg15/acffffffffdf",
  "9f9fffaeafdfff8fffffffff8ddfffffffffeeefffcfag10/cffffeeeg10/dffdfefef7ff5ff5f5fdfffff",
  "ffce44ffffecg14/eeeeaf4fcccfffffff4ff4ff4f4f8ffffffffefd8g14/e54cfff5fffffefffdeffefaa",
  "ffffdeffefffffffcacfdfffffdfffffffbbdfdfbaefefbfdfdfeecfffafffdf9fdfdffbefefffffff9fff",
  "ffffeffffedfffbffffffbefffffffeg241/2284fff66fcfffffff83f69g13/13ff9f32aeafffffff6664f",
  "f4744ff3ff6aff6efefffccbf9ff5ffff66fff645cf1f15g14/22a6g15/644fff7f6ffffffff775fffffff",
  "ff0f8fff3236ff3355g10/affffe8dff9ff5ffff4g149/aeg34/bfbfffbfbfffac8fffbg11/bf9fffaeeff",
  "ffdg10/eefffffeaffffdffffaeg134/7f7fffffffffdfff9fffff9fffffff5f7fdf7fbfffffbfbf7fbfff",
  "1f3fdf9fbf9fff3fffffbfdf9fffffff7fffffffff9f3fffffbfff7f7fff73g17/377bff377bffffffffbf",
  "fbfbbffff77fffffbf7ffffffff3ffffff37g17/77fff7g16/7fffffbbbfffdfdg17/efefffffff9b9fbfb",
  "bbfafffffffbbefffdfcfffff8fafffffffffafafdg13/bfafdf9fffffffffdfefefffffff76efefffffff",
  "a3f7bffbb7ffffffffbbbfbf2fffaf67e7ef3bbfff2fa7ff2fa7eff2efffffbfbg14/6e7efffbffffbffff",
  "7eefefffffffff5fefffffffcfc4ffff64efffffffdf5fffffffff4ff4ff6f44ffffdcffcfcffffffeefff",
  "cg11/46ffffffff7f7fffffecffff6fff26a6ff766fffffffffb666fffb37fffffffffbbfffbbaeff67a6f",
  "fa6e6ff36g17/ebg11/eeffffffff3ff7fffbaeff7f7fffffffff7effeg16/6efffffff7fffffeefeffcff",
  "ecfffffff5ff5g15/efcffdff7g11/ccf5ffdfffffdff7ffff"]

/-- Packed bitset 62 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask62 : Nat := sunMask% [
  "f66ffffdfdfffffffffeffffff7g11/bffffb7g11/7ffffbabfff4fbffff6fffffeg24/bg16/7d5ffffeg1",
  "0/664g16/7ffff6effffffeg16/dg10/eg18/67fffff5g20/deg28/bg11/dfffffbg11/bg35/dg17/eefff",
  "ffeg10/d75ffff7g25/7fffff7ffffffff6f77fffffffffeffffdg17/7f7ffffffeffff7fffbf9dffff5g1",
  "8/5g10/5fff3fbfff3ff7ff7fbfffbfffffbfbfffff3g23/7fff3f3dffffdfff7f7g24/dg14/bbffffbbff",
  "fffffdffffffffbg26/dg21/bbg10/bffffdfdg28/bffff7fbg10/39fffffffff7fdg59/eg18/dffffffff",
  "dfdfffffag17/adg10/eeffffeg17/eeg20/7fffff5fdfffffffffee4g21/eeeg15/efffff4f4g35/7ffff",
  "fefffffffffaaffffdeg11/ecg15/bbffffbaefffbg11/afffffbfdfffffefffffffffdg24/beg249/6add",
  "g14/e7g16/dbg16/7ffdffeffdfffffffff6g24/7dfffffdg15/2ag16/e4ffff7g12/5g16/3bffffbg17/e",
  "eg203/bg11/bg11/bfffffbg532/eefffffffffeffffffbg10/bbffffag11/bbbfffafafffafaffffeeg23",
  "/eg10/bffffffeg11/5fffffffffcfccg14/df5fffffffffcffcffffddfffffeffcfcg35/7fffffeeffffe",
  "fff26f6ff766g10/6fefffff7fffffffffbffffffefffeffeffb7ffffbeg40/3ff7ffffaeff7f7ffffffff",
  "f7eg19/7g15/effffcg30/effffdg17/7ffdg13/"]

/-- Packed bitset 63 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask63 : Nat := sunMask% [
  "g122/bbdffffeg10/eedg16/bffffeefffffeffffbbdg22/bg24/dg14/3bffff5g12/ag16/dg11/5fffff2",
  "ag46/5g11/5effffeeddfffeg10/cg47/eg13/ddffdg12/efdg10/dffffeffff7fd7ffff5g17/7dg10/5ff",
  "f7fbfff7ff7ff7f3g11/bfffff3fffffbdg20/7ffdffffffff7f7g11/efffffffff8ffdg14/9bbfffbbeff",
  "fdfedfffbbdffffffffcfeg11/bfffdffdg21/bbffffeeffffbffffdg30/bffff7fffff5g12/3ffff5g47/",
  "7g13/eg17/edg16/afffdg25/efffffdg33/dfefff7fffff5fdg17/edg14/eeeg18/5ff4f4g28/ef5g10/e",
  "fffdg11/deg29/bdffffaffffffdfffeeefffffffffdfdg28/eg11/bg250/73fffff77g10/bg17/bg16/6f",
  "7fffffffff7g30/7g22/afb7g15/eg18/5fffffffff9fdfffb23ffff377g16/9dfffff5g512/73g17/bfff",
  "fff77fffffffffbffffbbffff7ffffffbg18/7g22/7g148/77efffffffffabg16/bbbfffag11/bbbfffffa",
  "7ff6fe7ffffefffffbg16/6f7fffffffffbfffffeeg11/5g11/edffff65ffffffffdf5fffffffff5ffdff7",
  "feffffffdg16/dg29/efffffeffff6b7fff6g11/eg17/bbg17/effff6g18/bg24/7fffbbfffff7ffffffff",
  "f7eg40/dg53/5g11/7ffff"]

/-- Packed bitset 64 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask64 : Nat := sunMask% [
  "g122/395ff7f7g10/efcg16/3ffff6ffffbffefffb9dffffffffefdg11/9fffbg13/b7ff7ff7g14/3fffff",
  "5g41/5fffffaeg10/bffffffeg28/5g11/5fffffeefffffeg10/cg35/effeffffffff6f7g15/dg14/cg14/",
  "df7fff3f9fffff5g18/dg10/5fff3fbfff3ff7ff7f7g11/bfffff3ffffffdg20/7ffdffffffff7f7g21/bf",
  "fdg14/bbbfffbbfffffffdg28/bffffffdg21/bbg10/bffffdfdg28/b9fff7fbfff5ffffff39fffffffff7",
  "fdffffbg54/eg29/bfffffafffdg25/eeffffdg17/eeg14/dfffff7fffff5fdfffffffffeeeg21/eeeg21/",
  "4g31/dg11/efffdfffffaaffffdeg10/caeg15/bbffffbaefffbffffffeefffffffff9fdg29/dg10/bg250",
  "/3af7g14/9bfeg14/dbg16/6f74ffffd4ff3ff7fff6ffffffddff9g13/d5ff7ff7g16/b6g16/ecfffff6g1",
  "0/5g17/36ffff55g16/9dfffffdg155/eg47/eg22/eeg23/efffffdffffeeg248/77g23/3f7fffffffffbf",
  "fffbbffff7ffffffff7ffffffff3ffffff77g39/7g133/efffffffffabg16/bbbfffag11/bbbfffffafffa",
  "feffffaeg23/eg10/bffffffeg11/5fffffffffcfecfffffeg10/5fffffffff4ffcff7fffffffdeg16/dg2",
  "9/eeffffeffff6f7fff6g11/efffffff7g10/bg18/7fff6g18/bg24/7ffffbeffff7g51/cffeg11/dg17/d",
  "g17/cff7ffdffffffff7ffff"]

/-- Packed bitset 65 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask65 : Nat := sunMask% [
  "f66ffffdfdfffffffffabeg16/bdffff7ffffffcffff6efff9affff4feg23/dffff6g18/effff3f5g15/ef",
  "cg15/7fffff6fefffffeg41/4fff7f7fffff5g14/bbg17/ag16/bbg16/aag10/bfffffffffeg20/eg17/ef",
  "fffeeg16/eg38/effffffffeffeg41/effffffffbf9dffff5g17/3dg10/5fff7fbfff3ff7ff7f3fff3ffff",
  "fbfbfffff3g27/7f7dffff9fff7f7fffffeeffffefefffffff8ffcg14/9bbfdfffffff9facffffffff9bbf",
  "dfcfefeg11/bf9ffdffffeg16/bbefffffffffbffffdg30/bg10/5g12/3ffff7g47/77g12/efeg15/acfff",
  "fffffdf9fdfffaebfffff9fffffffffaddfffffffffeeg17/cffffeeg20/7fffff5fdfdfffffffcecfffff",
  "eg15/eeefaf5fcfcfffffffcfffffcf4f8g26/effffff5fffffefffffffeffaffffffffeffffffffacfdff",
  "fffdffffffffbfffffeffefffdfdffecfffffffdfffdfdg21/effffeg11/bg250/6bbffff77fefffffffeb",
  "ffbg14/bg16/677fff67g14/efffffbfffffffff7ffff77fffffbg15/2fbg16/eg17/75fffffffff3f9fff",
  "323fff337g11/bfffffffffbfffffff5g393/7f7fffffffffdfffdfffff9fffffffff7fff7fbfffffffbf7",
  "fbfff1f3fdf9fbf9g13/9g17/9f3fffffffff7f7ffffbg26/bffffffffbg17/bg70/dg21/efffffff9ffff",
  "fffffag13/dfffffffffag11/bfdg17/dg24/7efeffffffffbffffffbg10/bbg16/bbfffffa7ffffa7ffff",
  "eg22/6e7ffffbffffbfffffeefefffffffff5fffffffffefccffff64ffffffffdf5fffffffffdfffffff64",
  "fffffcffdfcg23/d7g16/eeffffefff6fa6ff776fffffffffbeeg16/bbfffffffff7fb6ffb7ffff36g30/e",
  "effffffff3ff7ffffaeff7f7fffffffff7fffeg17/eg19/dfffdfffffff7g41/7g16/"]

/-- Packed bitset 66 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask66 : Nat := sunMask% [
  "2f0f4fbf3531ffffff2f262aeff6669fdd9fdf9df90f44809f9d994f444c0f270f5ff6644ff44a8f8cf88f",
  "cc886f544ceff7260f150f1f0460afafaag120/2f22fe2f36f7ffffffaf22f6affaffaffaff7f33f7afeaf",
  "f3f3bf72f22ff2f26ff6ff6f6fff2f6afbafeafaefeff76fe6ff2f6ef27fffff7f6ffabfeg126/7f5464ff",
  "ffff3f222fdffff4ffc88f5f55f51f40823f1f111f40f03f2f2ffff4545ff812bfaafa5f4c4f5ff44cfff0",
  "24ff454f5f54e4ffffffafca8caf9aa8ffffffaf8eb8cffa888fca8fdf9bf9afca9c9f9b998f8a88ffffff",
  "cffefecffa8acf8ef8cf8a88ffdeeccffaec9fff9fbf8ea8ffffffbf9f99bfd53fffffff3f3733fff711ff",
  "ddbf5f17f11f5591dffdddffffff3f171f5ff5555ff513ffffff3f1d155f555d5ff5353f373f1f1531bfbf",
  "fb2ff2403ff020ffffff4ff0248ff608aff8af5ff1f10ff1841ff9110ff00f0ff20f6ff4f55ff00f8ff8f8",
  "2ffa224ff44c5ffc240ff10fffffffbffffbaff2f0aff060ffffffaff0e08ff2408ff8cfffffffcff0c29f",
  "fd519ff1558ff24fcffccccff04ffffffcg12/cff4648ff14f9ff460affbea3f00713f3f72ffffff1f0060",
  "9ff6629fc8efff51f11f4fe01f1971ffffff9f8aef5ff47c5ff062ffffff1f19715f546c5ff17f1f09ef1f",
  "04f0bfebee2faaff2f1c6fffffff4f4cefcffe4f9ff99fffffffff5ddf1f9d1fff088f0f0a1f5ffccf4ff8",
  "4f8f88ff8f8f8f4f7ccfffffff2f2b3f5f0c2fefabag121/2f01442ff025ffffff0f00f08ff2008fc88f5f",
  "11f13f62a21f19338f000f0f020f7ff7774ff8f28f98f84f4cc44f544c5ff0649f898f1f2420afefaf2ff0",
  "f0ff10f0ffffff3fa2f28ff2ff8fc8ff5f11f11f51f11f19ff0f00f80f02ff4ff4f46ff0f2ff8af81f39f1",
  "ff54ff4ff4f40f8fffffffffbfbbfbef98f8ef98faffffffdfb9f9dffbfdcfccffffbbfbdfc8f9ff99ffdf",
  "88f8cfcfffcffcffeffafacf8ffccf88f8cfdcfccffffcdf89ffdf8cffefabfa2f0001g12/1ff133ffffff",
  "8fe88fff11f18f408f9f39114f40000f030f4fff454ff0029f8cff4ffcf4cfdccc4ff5648f012f1f1d31ff",
  "efeeff5119ff1131ffffff9f5931dff7559fdd9fff73f39f5191ffffff9f1511bf333fdff555fff3139f99",
  "f99f9999df555dfff337df511f9f153fbfbbbb2f40802f50a4ffffff0f60a0bff3918fd98f5f51f1afebaa",
  "3f7bb33f40812f62afcffccc5ff19b8fc9ff0f4880ffdcdc6ff2b60f45ff5f4fa0affbaa3f40807fd0afff",
  "ffff5f4ff49ff2809fc88f5f51f11ff0801f59931fc08fbfca8f5ff5c45fff829fd9f9ffffff5fd4fc5ff2",
  "a5ff4fff5f44a0bfebaa6f7f662f1f20ffffff2f1f20afff80afdf8f7f5ff12f5f843f1f1f2f1f006f5f4f",
  "6fff54efff8faf9ff86f1f006fff4cffffffff1f0f3f1f2fefffeeffffff2f1024ffffff4f5464fff3919f",
  "df9f5f11f38f40801ffd110f00020f0a0fffffff6ff202ffffff0f08004f546f4ff0660f010f5f1531afab",
  "fa3f153fff952fffffff4f042faff62fffffff7f15ff4f448f9f9dff8f040f0f460fcffccf4ff40f8f8cff",
  "0f1c0f4f5c6f4ff42fffffff1f042fafafaf2ff0102f10f0ffffff0ff0b88ff210efccdf5f31f92f7098ff",
  "19194f5f560f0f3fffffff4ff456cfecfc0f0812ff545cfff8fc1f111f9fbcb8ffabbaffffffff5c7cffff",
  "ff4f447cffff7ecfdddf7ff5fdcfccde5f5dfdcf44fcff665f4ff45c4ff4decfccfc5f4cfccfdcddffffff",
  "cf457fff667eefeffe"]

/-- Packed bitset 67 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask67 : Nat := sunMask% [
  "2f0f0f3f1531ffffff2f2622eff6669fdd9fdf9df90f44809f9d994f44440f070f5ff6644ff4028f8cf88f",
  "8c884f544c6ff7260f150f1f0420afafaag120/2f22f62f32f7ffffff2f22f6affaffaffaff7f33f7afeaf",
  "f3f3bf72f22ff2f22ff6ff6f6fff2f6afbafeafaafeff76fe6ff2f62f23fffff7f6ffabfeg126/7f5464ff",
  "ffff3f222fdffff4ffc88f5f55f51f40821f1f111f00f03f2f2ffff4545ff012bfaafa5f4c4f5ff44cfff0",
  "24ff454f5f5464ffffffaf8a88af9aa8ffffff8f8ab88ffa888fca8fdf9bf98fca989f9b998f8a88ffffff",
  "cffefecffa8a8f8af88f8a88ffdeeccffaac9fff9f9f8ea8ffffffbf9f993f153fffffff3f3733fff711ff",
  "ddbf5f17f11f5591dffdddffffff1f171f5ff5555ff513ffffff1f1d115f555d5ff5353f373f1f1531bfbf",
  "bb2ff2003ff020ffffff0ff0208ff2008ff8af5ff1f10ff1801ff9110ff00f0ff20f4ff4f55ff00f8ff8f8",
  "2ffa224ff44c5ff0240ff10fffffffbffbfbaff2f0aff060ffffff8ff0608ff2408ff8cfffffff8ff0c29f",
  "f9519ff1518ff24fcffccccff04ffffffcg12/cff4648ff14f9ff460affbea3f00713f3f72ffffff1f0060",
  "9ff2629fc8efff11f11f4fe01f1971ffffff9f8aef5ff4745ff062ffffff1f19715f546c5ff17f1f016f1f",
  "04f0bfabea2f2aff2f182fffffff4f4c6fcffe4f9ff99fffffffff5ddf1f191fff080f0f0a1f5ffc4f4ff8",
  "0f8f88ff8f8f8f4f7c4fffffff2f2b3f1f0c2fafabag121/2f01002ff021ffffff0f00f08ff2008fc88f5f",
  "11f13f62a21f19330f000f0f020f7ff7774ff0f28f98f84f4c444f544c5ff0249f898f1f2420afafaf2ff0",
  "f0ff10f0ffffff3f22f28ff2ff8fc8ff5f11f11f51f11f19ff0f00f00f02ff4ff4f44ff0f2ff8af81f39f1",
  "ff54ff4ff4f40f0fffffffffbfbbfbef98f8ef98faffffffdf99f9dffbf9cfc8ffffbbfbdfc8f9ff99ffdf",
  "88f8cfcfffcffcffeffafacf8ff8cf88f8cfdcfccffffcdf89ffdf8cffefabfa2f0001g12/1ff133ffffff",
  "8fc88fff11f10f408f1f19110f00000f030f4fff454ff0029f88ff4ffcf4cfdccc4ff5640f012f1f1531ff",
  "efeeff1111bf1131ffffff9f1131dff7559fd99fff33f39f5191ffffff9f1111bf333fdff555fff3139f99",
  "f99f9999df555ddff3379f111f9f153fbfbbbb2f40802f50a0ffffff0f40a09ff3918fd98f5f51f1afebaa",
  "3f7bb31f40812f62afcffccc5ff1938fc9ff0f4880ffdcdc6ff2b60f41ff1f4fa0affbaa3f40803f50afff",
  "ffff5f4ff49ff2809fc88f5f51f11ff0801f59931f408f9fca8f5ff5c45fff829fd9f9ffffff5f54fc5ff2",
  "a5ff4fff1f44a0bfebaa6f7f662f1f20ffffff2f1f20afff00afdf8f7f1ff12f5f803f1f1f2f1f006f5f4f",
  "6fff54efff8faf9ff82f1f006fff4cffffffff1f0f3f1f2fefffeeffffff2f1020ffffff4f5464fff3119f",
  "df9f5f11f30f40801ff9110f00020f020fffffff4ff202ffffff0f08004f546f4ff0260f010f1f1531afab",
  "fa3f153fff152fffffff0f042faff62fffffff5f15ff0f448f9f9dff0f040f0f060fcffccf4ff40f8f8cff",
  "0f1c0f4f546f4ff42fffffff1f042fafafaf2ff0102f10f0ffffff0ff0308ff210cfccdf5f11f10f5090ff",
  "19114f5f560f0f3fffffff4ff456cfecfc0f0812ff545cfff8bc1f111f9fbcb8ffabbaffffffff547cffff",
  "ff4f447cffff7ecfdddf5ff5fdcfccde5f5dfd4f44fcff665f4ff45c4ff45ecfccfc5f4cfccfdcddffffff",
  "4f457f7f667eefeffe"]

/-- Packed bitset 68 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask68 : Nat := sunMask% [
  "g27/eeg16/eeg22/eeffffffbg22/afffffeg12/bg123/bg34/bbg17/bg11/efeffffffffbefeg15/affff",
  "ag12/bg151/eg27/bg13/efffbbbfffffag10/efffffafffffeg70/bbg10/efeffffefffbg14/efffeeg14",
  "2/bfffffeg17/eeg10/bffffffeg28/baffffeg11/eeffffeaffffbag18/bg143/eg41/effffebg11/bfff",
  "feeffffffffafefffffffffeffffffbfffffeg17/eeg40/eefffffffffafffffffbffffeefffffffffbbbf",
  "ffffbfffbbg151/eg14/eg11/bfbg18/bfffffag11/effffffffafbfffffffffeg42/bg29/efefffffbffb",
  "efbfffffbfffeg10/ag20/bg32/bg17/bg20/bffaffeg11/eg20/bffbfffbbbg33/bfffffeeg10/bbg11/e",
  "fffffabfffeg11/eeeffffeffffbefffffbffffffefffbfbg33/bg35/bfbfffffbg21/bg11/bfbfffbbfff",
  "feg34/efeg10/bbg16/bbfffefffffffbffffefffffabfffeg12/bg151/eg17/effffffffbg26/efffffbf",
  "ffffeg23/eg39/bffffffefffffffffbbbg29/bbfffffffffaefffbbg13/eg27/eg17/eeg22/eefffffeg2",
  "2/eeg15/eg12/eg29/bg48/bbfffeg18/bffffbg122/"]

/-- Packed bitset 69 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask69 : Nat := sunMask% [
  "g69/eeg35/eg12/bg224/ag218/bg116/bg14/efffeg143/bfffffeg29/bg41/eg11/eeffffefffffbag18",
  "/bg208/eeffffffffag11/eg12/eg59/eg10/bg12/eg10/bbbg10/bg180/bg24/bg20/afbg117/eg138/bf",
  "bg51/bg23/eg12/eefffffffffbg13/efffbfbg33/bg43/bg21/bg11/bfbfffbg53/bbg21/eg23/eg12/bg",
  "217/eg23/eg99/affffbbg13/eg69/eg29/eg16/eg12/eg29/bg53/eg23/bg122/"]

/-- Packed bitset 70 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask70 : Nat := sunMask% [
  "g45/eeg23/eg35/eg172/bg29/efefffffffffefeg15/affffbg12/bg193/effffbbfffffag10/eg11/eg7",
  "0/bg37/eg190/eg29/bffffeg12/effffeffffffag204/eg22/eeffffffffefefffffffffeg72/eeffffff",
  "fffafffffffbg15/bbbfffffbfffbg167/eg13/bg24/bg20/eg54/bg64/bg138/bbg52/bbg11/efffffbbf",
  "ffeg23/befffffbg10/bg35/bg35/bfbfffffbg21/bg11/bfbfffbbg39/eg12/bg17/bbg11/bffffeg10/e",
  "g12/bg211/bg76/eg52/eg19/eg45/eeg22/eg89/bg48/bffffeg18/bffffbg122/"]

/-- Packed bitset 71 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask71 : Nat := sunMask% [
  "g27/eg41/eeg48/bg191/eg32/bg192/bg13/efffbbffffffag116/bg14/eg147/bfffffeg29/bg35/beff",
  "ffeg11/eeffffefffffbg205/eg22/eeg20/eg12/eg17/eeg40/eefffffffffbg23/bbbfffffbffffbg178",
  "/bfbg24/bg20/bfbg256/bbg52/bbg11/efffffeffffeg23/bffffffbg10/bg35/bg43/bg33/bfbfffbbg5",
  "2/bbg16/bbg40/bg178/bg62/eg39/bg16/bbg41/affffbbg13/eg69/effffffeg22/eg16/eg12/eg29/bg",
  "53/eg18/bffffbg122/"]

/-- Packed bitset 72 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask72 : Nat := sunMask% [
  "g70/eg35/eg172/bg29/eg29/effffbg12/bg205/ag10/eg11/eg108/efffeg149/eg36/eg34/eg11/eeff",
  "ffeffffffag204/eg22/eeffffffffeg11/eg12/eg59/eg10/bg23/bbg10/bg181/bg24/bg20/eg11/eg24",
  "6/bbg40/eeg10/bg23/eg23/beg16/bg35/bg43/bg21/bg11/bfbfffbbffffeg47/bbg21/eg12/efffffaf",
  "fffeg12/bg281/bffffffeg10/bbg30/bfffffffffaffffbbg13/eg69/eeg45/eg12/eg29/bg53/eg23/bg",
  "122/"]

/-- Packed bitset 73 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask73 : Nat := sunMask% [
  "ffffffbfbg11/eeffffffffbfffbfffbg15/efefffbfffbffffefffffeffffbfffafefbfffffffefffbfef",
  "ffffffbfffffbfbg123/effeafbfffffffffefe6ffffffffaffeffffb3g11/bffffe3ffffffffeffefeg12",
  "/afaffffff6feefffffeg14/bfeg141/6g10/ebbffff7ff7ff7ffffbf3f3fe3ff7fff7ffff77fffff3ffff",
  "bg11/6feffff3fffe77g15/effeg12/efefffffffffefeeg16/bbffafabffffffffeffefefffefeffffffe",
  "faffffffffeg45/7fffff7g11/7g29/77fffff7g11/7fffff7g10/77g17/7fbffffeffffffefffffbfff3f",
  "bffebg17/3fffffbf3fff3g10/e3fffffff2fff3fffff7e7fff3f6fff7g22/bg17/3fffffag11/7g11/3ff",
  "ffff7g35/7ffff7g11/bffffffffbfbffeffffffff66ffbff77fbffag16/3b7g16/e7efffaffffffff3fff",
  "7ffff67effffffffefffffbfffffebg22/6effffffffbffbbg15/bfbfff6fffbfffbffffefffffaffffbbf",
  "fafafbg13/6f6fffffbfbfffafbg123/7g15/eff6ffbffbbfbffabffff3ff7f7ffffffbbfef77ff3fffbff",
  "ff7fffffaffffbbg11/6g16/bfffffffbg10/bg20/bffbffff73fffff7ffff3fffbfbbff3ffffffff7g14/",
  "3f3ffffff7ffffffff7g23/efbbfeg15/bffefeeg16/bbffffabg22/bfffffaffffffefeg14/bfffffabfe",
  "g124/bfffbg11/7fffffff7fbfffbfff7g17/3fffffffbfffff7fffffffffbfffffbfbfffff7fffff3fff7",
  "fffffffbfffbfbfffefbefffbfeffffffefe6ffbffbbfaffbbffff7g11/bbg16/efefffffffffbff2fefbf",
  "fffefeffffff6fe7ffffffbffffbbeff6ffeg26/eeffff73ff7ff7ffffffbfbfebbfbfffbffffffeffffbe",
  "fffbg11/7ff7g19/ebbeffffffafbfffffffffeg11/ag19/bg15/eg43/bg15/effffeffffffef77g16/77f",
  "fff77ffffffffef77ffffff7g11/7effffffef7fffffff7fefff7fff777g12/eg20/e7fffff77g27/eg12/",
  "effffff7g11/7ffffe7g34/bffffffffeffeg11/effff33ff7ff7ffff3b7fff7fffffff3g19/7f3fbg13/7",
  "f777fffffbfffabg122/"]

/-- Packed bitset 74 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask74 : Nat := sunMask% [
  "g34/bg29/bg23/bg11/bg178/3g29/eg23/6feg21/bg156/bg17/7g17/7fffff3g18/effff3fffff7g70/b",
  "g11/efefffefeg17/eg63/7g29/7ffffff7g11/7fffff7g29/7g23/3fffffbg17/7fffffbg16/e3g17/7ff",
  "fff7fffff7g40/3fffffbg11/7g11/3ffffff7g35/7ffff7g41/77g23/7g16/e7efffeg12/7ffffefeg20/",
  "eg37/bg29/bffffeg10/bfffffffbg23/bfffbg150/bbffffbbfffffffff7g12/7ffffffbg10/ag83/7fff",
  "ff7g23/7g23/7g294/7fffffbg29/bg23/bfffff7fffff3g11/bfffbfffffffbg22/bbg10/7g29/eg18/bf",
  "fffeg11/7g11/bg79/eg206/77g11/7ffffff7g11/7g23/7ffff7g41/7g41/effffff7g11/7ffffe7g64/b",
  "g24/3g23/bg23/bffffbg122/"]

/-- Packed bitset 75 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask75 : Nat := sunMask% [
  "g532/7f7fffff7fff7fffff7fffff7g23/7g24/eg12/eg35/eg11/effefefffefeg17/eg94/7fffff7g11/",
  "7fffff7g29/7g23/7g23/7fffffff7fff7g10/e7g11/7fffff7f7fff7g46/7g17/7g18/7g35/7g46/7g24/",
  "7g17/7ffffeg12/7ffff77eg45/eg47/efffffeg182/eff6g17/7ff7g11/eff7ff7g14/eg17/eg65/7ffff",
  "f7g23/7g23/7g294/7g109/eff6g17/7g29/eg55/eg33/7ff7ff7g25/efffffeg15/7ff7g41/eg47/eg71/",
  "eff7g23/7g11/7ffffff7g12/eg16/7fffff7g40/7fffff77g47/7g16/e7g46/eg218/"]

/-- Packed bitset 76 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask76 : Nat := sunMask% [
  "g519/7ff7ff7ffffff3f3ff3ff7fff7ffff77fffff3ffffbg13/effff7ffff77g18/eg12/eg32/bffaffbf",
  "fffffffeffefefffffeg17/eg100/7g11/7fffff7g29/7ffffffeffffffefffffbfff3g23/3fffffff3fff",
  "3g10/e3g17/7e7fff7fffff7g40/3g17/7g18/7g35/7ffff7g11/bg13/eg12/bff77g22/b7g17/7ffffag1",
  "2/7fffff7eg21/bg23/eg38/bfffbffffeg11/bffffffbg23/bg145/eff6ffbffbg11/3ff7g11/eff7ffbf",
  "fffffff7fffffag17/eg65/3fffff7ffffffffbffbg11/7g318/7g35/bg29/7g17/bg18/effffffefffffb",
  "ffbbg10/7g11/bbg16/efefffffffffbffffffbffffeg11/7ffffffbg46/bff7ff7ffffffffbffbffbfffb",
  "g11/bffffbg14/7g20/bffffffffeg59/eg71/eff7g23/7g11/7ffffff7g12/eg18/efff7ffff7g35/7fff",
  "ff77g40/effffff7g16/e7g46/eg17/bg11/bg12/bg23/bg23/bffffbg122/"]

/-- Packed bitset 77 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask77 : Nat := sunMask% [
  "g532/7g17/7fffff7g23/7fffff7g82/efefffefeg17/eg94/7fffff7g11/7fffff7g29/7g23/7g23/7g22",
  "/e7g11/7fffff7effff7fffff7g40/7g17/7g11/7g42/7ffff7g41/7g24/7g16/e7efffeg12/7ffffffeg9",
  "3/eg209/7g17/7g17/eg83/7fffff7g23/7g23/7g121/eg172/7g130/7g29/eg35/7g53/7fffff7g25/eff",
  "fffeg15/7g191/7g11/7g47/7g41/77g40/effffff7g16/e7g265/"]

/-- Packed bitset 78 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask78 : Nat := sunMask% [
  "ff2f6fff7fffffffffbfbeebfffeg10/bfff3f6eafbfffbb7f6f7fbfafaf7ffe6f7fff7bbfafffffffaf7f",
  "ff7fffff2fbf3f7fffae6bbfbg125/b3fe7ff6ffffffffbfa6feg12/7fb3ffffffff3ffbffffa3ffbfa6ff",
  "7ff6fefffefefffefefffefefff6fe7ff2ffffbffffff7ffffabfeg126/7ff7feffffff3fff6ffffffefff",
  "fff7ff7ff3ff3bbffff3b3ff3ff3ffffffff77e7ffb3afffffaffff6f7ff7fefff72ffff7fffff7effffff",
  "fffeeeefffeg10/ag24/afefffbfbfffbg11/efeffffeeffaefafffaebfffefeg14/efebffffffffbg15/3",
  "ff77bg14/bg21/3f77ff7ff7ff7ff77g13/7ff77f7ff7ffbf37fffff77fbfbffbffff7f7ffeffffffff7ff",
  "a7ffffe2fffffff7ffbff7ffbaf3fff3fffffff3ffa3f7fffff7ffa2fbffeffffffff7fff6f7ffe6fbffb3",
  "fffffffbffffffff3fffff7g11/6fffff2fag15/3fbfffffffff3ffbff2fffffefeg30/bff3fffff6fbfff",
  "bfaff227f7f7ffeffffffffaaeafff66affffffff7bff3f6ffa3f7b7bffffffbffaef7ffe7e7ff26afffff",
  "ffffb7bfff66e7fff7fbfebffffb6fbbfebffffffff7f7effffffff7f6efffffe7g19/3fff3fff6fffff2a",
  "3f7ffeef7fff6fbfaeffffffbf7g11/bf2b3fffaeaffffbg124/a3g16/32fafff2faffffffffb3ffff62ba",
  "ff7bbbff23bfff22bffff7fffffafefffefafffffefff6fefffaffffabbfffa6bbfffffffff2g14/3fa2g1",
  "4/7f73ff3ff3ffff7fff3f23ff3f22ff7ff6fffff2ffffafff7ffffffff6g269/bfffff7g11/b7bfff77g1",
  "0/3fffff7bbfffffffff7fffff33g10/33bfffffbfffbbbfff77ffff33ffff73ffff73ffffbfbffeaaf7f7",
  "7feffffff3ffffbfffbbbffffff7ff7ffbfebae7f7fbb3f6bff3ff2ag13/bfffff7ffaabfffefeffffffbf",
  "67ffffefbbbffbfafffbg23/bbbfffffffffbffbffbbbffffffbffbbfbffbbg11/bbbffffbg15/bbg13/bf",
  "fbfbfffffefffffeg17/eg12/bffffeg23/effffffbffffbfffffag14/bfffffbffffffffeffffff7f76fe",
  "ffffff7f766efff3bbffffff7ffbffbf6faf3fffbb3fb33f3faa2g10/23ag18/7ff66fbf23ffffb77bbfab",
  "faff777g15/666ffff66fffffffff77g16/677fff6f6ffffefffff66fffeeffffff7ffffe6ffff66ffffff",
  "fffe66g10/23ffff6ffffffff7ff2g17/bff7ffafffffb7g11/3g19/7ffbbffff67g10/33ffffebffffbg1",
  "0/7efeffffff7f677effff7effffff7ff7ffffeeff7f7fffff67ffff777f7ff6fe7ff6feffeefefffefeff",
  "feg16/efffffffff"]

/-- Packed bitset 79 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask79 : Nat := sunMask% [
  "g27/eg10/bfffffefeg22/eefffffffffafffffffeg11/afffbffffffeefffbg161/bg32/eg23/efffffff",
  "fbg164/eg27/bg13/efffbbffffffaffffeg11/ag11/eg16/eg59/efeffffefffbffffffafffffffeg16/e",
  "g45/bg65/bg11/bffbfffffffffeg17/eeg10/bffffffeg28/beffffeg12/effffeeffffbg41/efeg27/bg",
  "47/bfffffefffffbfeg29/eg41/effffeg17/eeg20/eg12/eg17/eg41/eefffffeg35/eg156/eg14/effef",
  "fffffffbfbg24/bg11/effffffffbfbg52/bg29/efffffbffffag12/eg305/bg35/bfffffffbfffbg29/bf",
  "bfffbg40/efeefffffffffbg29/baffffffeg23/ag149/eg17/eg35/bfffffeg14/bg14/eg39/bffffffef",
  "ffffffffbbg18/bg22/effffbbg13/eg69/eg41/eeg16/eg29/bg47/bbffffeg11/bbffffebffffbg122/"]

/-- Packed bitset 80 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask80 : Nat := sunMask% [
  "g18/bffefffffeg14/3g11/7fffffbfffff7ffeg20/7g152/bg17/6feg12/7ff3g11/bfffff3g13/efffff",
  "ffffefefffffffff6feg21/bg133/eg24/7fffff3ff3bfffff3b3ff3ff3ffffffff77efffb3efffffag11/",
  "effff7ffff7g19/eg39/bfffffbfbfffbg11/efefffffefffffag11/eg17/bg29/bg52/7g17/7g24/bg21/",
  "effffffbg17/bg13/bfffbg10/ebffffeg24/bg40/afbg15/3fbg12/bffffffffeg35/3fffffffbfffbfbg",
  "11/efffffffffefafff77ag12/bfffffbffb7bg16/7ffff37g11/7ffff67efffffffffbg11/bg23/efffff",
  "eg38/7ffeg11/eg179/6fbfffffbg15/bfbfffffffff7g11/7fffffafffffefbfffffffff6g44/3g20/3ff",
  "3ff3ffffffff3ff3ff3fffff7ff7fffffbg17/7g289/bfff77g10/bffffffbbfffffffff7ffffffbg10/3g",
  "17/77g11/7fffffbffffbfbfffafffffffeffffff7g10/bffffff7ff7ffbffbfffffffb3ffbg35/efeffff",
  "fffff7fffffffbfffffbg162/bg40/bg47/efffffffff7fefff7g36/7g11/7eg22/7ffff7g18/7g16/7fff",
  "ff67g40/efffff67g17/7g28/e7g13/7ff6g17/bg11/b7g11/3g23/bg16/33fffffbffffbg122/"]

/-- Packed bitset 81 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask81 : Nat := sunMask% [
  "ff7g15/bfbefffffeg10/bfff3f6fffffffff7f6fffffafff7ffeg10/bfffffffff7g25/bg125/bfff7g13",
  "/ag15/7fbg17/ag14/efffffeg18/7g19/eg129/7ff7g26/7fffff3ff3bfffffff3ff3ff7ffffffff77fff",
  "fbbg28/7g23/eg35/afefffffffffbg11/efefffffeffbffbfffbfbfffeg28/bg15/3fff7bg14/bg21/7g3",
  "3/7f7g19/bffbfffffffffeg11/efffffeg35/eg11/eg23/eg29/7g17/ag17/bfbg15/2fffffefeg33/3ff",
  "fffefffffffaff7f7f7f7ffeffffffffaafbfff67affffffff7fff3f6ffeg22/7ffff3g11/b7bfff67f7ff",
  "f7ffffbffffbfffffebg11/eg11/efffffe7g27/6fffff6e7ffffeg41/eg148/3ffbfffffaffffffffbfff",
  "ff72baffffffff7fffff36g11/afefffffbfffffffff6fffffefffffbbfffbebg25/3fa2g14/7f7fff3ff3",
  "ffffffff3f23ff7f33g11/2ffffbg12/6g288/7fffff7g17/bbg16/bg11/bffffffbfffffbffff7fffff3f",
  "ffff3fffffbffffffbfffbfffffffeffffff7g10/bg15/bfeffffff7ffbff7ff3g23/bfbg15/7g13/ag162",
  "/bg40/bfffffbg20/bg15/7f7efeffffff7f7f7ffffbbg10/bffbg11/3fbbff7faa3g10/ebg19/7ffe7fff",
  "fbffffbfffffeffeg21/e7ffff6g29/77g10/efffff6g18/7g16/eg11/b3ffff6ffffffff7ff6g17/bffff",
  "fag41/bbffff67g11/3ffffebffffbg10/7ffeg17/eg27/7ffff77g56/"]

/-- Packed bitset 82 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask82 : Nat := sunMask% [
  "g44/7g11/6g23/eg19/bg177/bbg17/3g11/efefffffffffefefffffffff6fefffag17/bg167/7g11/3g11",
  "/77effff3bfffffafffffffff7fffff73ffff7g71/bg11/efeg23/eg93/7ffffff7g17/7ffff7fffff7g18",
  "/7g23/7g46/e3ffffeg12/7ffffe7fffff3g40/7g29/3g47/3fffffffbfffbffff777g22/77g40/e7efffe",
  "7bg10/7bfffefeg20/eg59/6g12/eg10/afffffffbg16/bbfffffbg210/bg75/bfffff7g10/bbg11/7g23/",
  "7g269/bg23/77g10/bg17/7g17/bfbfffffbfffffbfff77fffff7ffff7g11/bfbfffbbg52/bg30/bffffeg",
  "11/7g11/bg205/bfffffbg74/7g12/7g18/7g22/67ffff7g13/eg27/7g28/6g12/efffffe7g11/7fffff7g",
  "64/bg48/bg23/bffffbg122/"]

/-- Packed bitset 83 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask83 : Nat := sunMask% [
  "g10/bg16/77fffffbg10/7g23/77fffff7fffefffffffbffff7ffffff3ffff73g135/7fffffbg24/efffff",
  "3g10/7g18/6g11/efefffffffff6fefffafefffffffff7fffffbg154/efbfff7g11/7f7ffffffbg11/efff",
  "f7fffeffag11/effffbg27/bbbg21/eebg22/bg11/efeg11/efffffefffffefffag47/77g10/7g29/77fff",
  "ff7g11/7fffff7g16/77g10/77fffffbg16/77ffffebffff7g12/7g16/7ffffff7ffffeg12/7ffffe3ffff",
  "73g40/77ffffeg66/7ffff77ffffffbfffffffff77g22/77g23/7g16/67effff7g11/7ffffefeg20/effff",
  "ffbffffbg48/bg11/eg10/ag24/bg10/ag126/77g23/7ffffabg22/33g22/efbg10/7ffffeg16/eg42/7ff",
  "ff77ffff7ffffffffbfffffffff7g13/bfffffbfff7g34/bg23/eg26/bg20/affeg11/efffffeg21/bbg34",
  "/bg17/bbbg21/eg23/bbfffffbbg14/bg19/7fffffffff7fffff7g13/7bg23/bg10/7fffff7g15/bffbfff",
  "3bfffffbg16/7fffffbbffff7g17/3bg10/eg18/bffffeg11/7g11/bffff77g34/77fffff7g25/eg21/7ff",
  "fffeg28/bg80/bg69/7ffff77g11/7g41/efefff7g13/eg27/7g16/7g13/7g10/effffff7g16/e7g16/77g",
  "16/bg22/eeffff33ffff77ffff7fffffff7g17/7g11/3ffffefeg16/bbffabfeg120/"]

/-- Packed bitset 84 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask84 : Nat := sunMask% [
  "g106/bg166/efffffbg29/eg11/efeg15/ag17/bg154/eg47/effag93/bg37/eg225/eg17/effffffbg204",
  "/eg23/eg20/effffffbg76/ag24/bg10/ag181/bg24/bg32/eg86/bg68/eg47/affeg11/eg27/bbg52/bg2",
  "3/eg23/bg97/bg32/bffbfffbbg52/bbg10/eg23/eg23/bg341/eg19/eg69/eg83/efffffbg77/bg122/"]

/-- Packed bitset 85 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask85 : Nat := sunMask% [
  "g27/77g16/7g23/77fffff7g23/7ffff7g173/7g29/eg11/efefffffffff6fefffffeg190/7g23/7ffffff",
  "eg11/eg93/efeg11/eg11/eg51/77g10/7g29/77fffff7g11/7fffff7g29/7g23/7g23/7g23/7ffffeg12/",
  "7fffff7fffff7g40/7g72/7ffff7g18/7g22/7g24/7g16/67effff7g11/7ffffefeg321/7g23/eg77/7fff",
  "ff7g23/7g23/7g109/eg11/eg172/7g65/7fffff7g58/7g29/eg35/7g53/7fffff7g25/eg21/7g185/7fff",
  "ff7g11/7g43/efff7g41/7g41/effffff7g16/e7g265/"]

/-- Packed bitset 86 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask86 : Nat := sunMask% [
  "g28/7g41/7fffff7g11/bg11/3fffff7g172/bg29/6g11/efeg15/ag17/bg193/effff7ffffffag16/bg76",
  "/bg11/efeg23/eg51/7g41/7ffffff7g11/7fffff7g29/7g23/7g47/7ffffeg12/7ffffe3fffff7g40/7g7",
  "2/7ffff7fffffffbfffffffff77g22/77g40/e7effff7g11/7ffffefeg93/eg228/bg24/bg81/7g23/7g13",
  "/bfffffffff7g109/eg11/eg172/7g54/bg10/7fffff7g18/bfffbbg52/3g11/eg18/bffffeg11/7g11/bg",
  "287/7g11/7g41/efffff7g13/eg27/7g41/effffff7g17/7g64/bg48/bg23/bbfffbg122/"]

/-- Packed bitset 87 in the quad geo5r02pos x certificate. -/
noncomputable def certificateQuadGeo5R02PosXMask87 : Nat := sunMask% [
  "g27/77g16/7g23/77fffff7g16/7g11/77g202/6g11/efeg15/efeg221/eg119/eg11/eg51/77g40/77fff",
  "ff7g17/7g28/77g22/77g23/7g23/7ffffeg12/7ffffefffff77g40/77g76/77g17/7g65/7effff7g18/eg",
  "268/7g23/7g136/7g23/7g23/7g109/eg11/efffffeg166/7g65/7g28/7g23/7g41/eg121/eg213/7g11/7",
  "g41/efefff7g13/eg27/7g41/effffff7g17/7g70/7g73/eg120/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R02PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R02PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R02PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R02PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R02PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R02PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R02PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R02PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R02PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R02PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R02PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R02PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R02PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R02PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R02PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R02PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R02PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R02PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R02PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R02PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R02PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R02PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R02PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R02PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R02PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R02PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R02PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R02PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R02PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R02PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R02PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R02PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R02PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R02PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R02PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R02PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R02PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R02PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R02PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R02PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R02PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R02PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R02PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R02PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R02PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R02PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R02PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R02PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R02PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R02PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R02PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R02PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R02PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R02PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R02PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R02PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R02PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R02PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R02PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R02PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R02PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R02PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R02PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R02PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R02PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R02PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R02PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R02PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R02PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R02PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R02PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R02PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R02PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R02PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R02PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R02PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R02PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R02PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R02PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R02PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R02PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R02PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo5R02PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo5R02PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo5R02PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo5R02PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo5R02PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo5R02PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [181195, 47232, 47261, 35451, 68819, 42394, 134873, 46784, 63916, 63895, 128596, 18449, 18436,
    180254, 64046, 45766, 141821, 165, 47012, 92411, 24503, 18649, 64295, 100467, 36030, 360,
    24007, 296, 71504, 204517, 29645, 18526, 53921, 31391, 88733, 403, 71813, 171448, 54290,
    77026, 92497, 74857, 98647, 142374, 42446, 119901, 121453, 111908, 222382, 64358, 251089,
    88780, 71590, 27465, 24255, 199263, 85712, 85624, 151636, 54259, 94624, 537, 47584, 628,
    154553, 94648, 200268, 211515, 172721, 206489, 44013, 205775, 26579, 144267, 106300, 8985,
    211857, 70876, 187499, 27695, 206390, 54360, 76256, 199539, 149259, 79099, 150410, 121935,
    139842, 24550, 176414, 43991, 206460, 47860, 42849, 107700, 79078, 26412, 189140, 109126,
    24648, 19764, 8376, 151052, 1960, 71724, 24992, 204400, 26709, 54006, 27522, 43849, 33647,
    19284, 88942, 96130, 142458, 77195, 184162, 36593, 206534, 36661, 206566, 33668, 204713,
    135933, 80629, 78447, 131843, 66254, 183623, 55882, 1599, 156361, 161446, 113934, 212543,
    71016, 10690, 145034, 156683, 36649, 9981, 127217, 10002, 11875, 48514, 223496, 10094, 127511,
    34286, 212552, 109637, 49897, 26756, 48633, 161984, 36932, 49134, 101258, 46613, 10835, 31850,
    9675, 9200, 152222, 36992, 182441, 142615, 151823, 20017, 156404, 92577, 20631, 55772, 216568,
    184113, 164313, 206794, 66523, 77540, 200759, 200806, 152096, 102250, 57036, 96497, 12477,
    250193, 3686, 122697, 200871, 194955, 142896, 246582, 109808, 79329, 211227, 45931, 1620,
    132979, 19891, 65174, 9418, 181665, 101281, 11863, 206669, 55491, 28362, 190705, 3074, 206681,
    172528, 166341, 134805, 57727, 152391, 56647, 42869, 212711, 76334, 109687, 183010, 49242,
    183354, 79503, 122100, 122126, 188775, 12045, 145302, 152004, 122501, 120632, 233739, 128149,
    3957, 96347, 251104, 173170, 220318, 37245, 95181, 37261, 28697, 206815, 49646, 136002,
    215160, 77628, 58671, 188376, 93959, 110864, 180610, 37309, 12424, 244763, 194454, 140728,
    133277, 45883, 106970, 206901, 37477, 145450, 210702, 177460, 28254, 11592, 97020, 142223,
    161931, 181554, 96219, 10103, 177266, 122062, 194408, 159870, 169983, 96657, 92837, 56278,
    206273, 168582, 57884, 86260, 212225, 209915, 100264, 161646, 65309, 89339, 219300, 122295,
    176938, 89559, 99104, 38028, 66807, 164414, 102379, 251121, 30489, 198781, 94449, 161901,
    28801, 21954, 57318, 11485, 206927, 10506, 57389, 70053, 66952, 102503, 207030, 140845, 66982,
    149724, 41565, 207040, 22089, 75277, 235621, 36493, 244731, 96260, 120895, 84843, 190813,
    207082, 21731, 86420, 140334, 26909, 216746, 96964, 74231, 233784, 58905, 207116, 251140,
    251159, 166514, 251182, 251184, 201167, 207194, 216908, 166594, 205452, 233929, 97179, 164903,
    207228, 251212, 248155, 207237, 90686, 207253, 223835, 80927, 134069, 13446, 227177, 251230,
    59305, 251239, 183208, 207296, 59375, 251248, 212860, 44897, 44914, 77914, 251268, 196072,
    207343, 94214, 176092, 251281, 212921, 4745, 91011, 223880, 72934, 251311, 218887, 251323,
    77941, 251339, 73878, 166878, 59510, 207493, 38523, 222887, 73903, 207514, 222935, 143115,
    207580, 166239, 196210, 230001, 251347, 141066, 220808, 199113, 204484, 207600, 59842, 207644,
    251362, 218595, 251380, 60253, 130150, 152844, 194813, 201926, 207839, 120173, 51124, 60370,
    248309, 251394, 38865, 175156, 74592, 172262, 207951, 214599, 224276, 118741, 126139, 173292,
    205524, 251422, 215294, 121219, 251429, 207989, 233544, 248991]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [171734, 199126, 191656, 208108, 208117, 124043, 229047, 208170, 61041, 208182, 251442, 251460,
    208268, 180884, 143294, 130650, 251477, 126223, 137962, 137982, 137996, 210359, 208300,
    208319, 251491, 251518, 103938, 208460, 116572, 202396, 208506, 248518, 82191, 208518, 216423,
    251527, 52167, 208540, 251549, 251554, 61640, 215018, 39707, 45108, 251581, 104283, 116842,
    208620, 208652, 208665, 52324, 82431, 208681, 208688, 6534, 243713, 208750, 133553, 131033,
    82600, 104525, 193917, 167341, 251598, 251608, 147822, 251620, 180946, 247186, 250768, 175806,
    62040, 208874, 251640, 250785, 251661, 251669, 232373, 236469, 23291, 228072, 208896, 251684,
    208940, 251704, 126987, 104891, 251714, 104918, 251730, 209043, 16800, 251757, 251763, 251780,
    153877, 172386, 251793, 251819, 76042, 17018, 62678, 234763, 159213, 251829, 176058, 251853,
    205887, 154065, 167675, 199210, 17177, 251860, 251886, 209279, 209306, 203235, 179544, 251888,
    53259, 251906, 63110, 251922, 172460, 45369, 83350, 172473, 209407, 251938, 209414, 163353,
    251959, 251972, 205174, 209446, 251997, 68547, 209477, 203416, 198175, 209510, 252002, 117996,
    167854, 209558, 209568, 209594, 252023, 209605, 198183, 252033, 252059, 163566, 209632, 17974,
    241970, 95824, 209656, 40975, 148983, 183743, 144844]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 35, 78320, 63837, 63818, 26133, 134336, 31147, 7371, 63878, 70634, 176231, 107688, 105834,
    19054, 35926, 18953, 41207, 18471, 139745, 88334, 29677, 190406, 30351, 18485, 24171, 24512,
    85573, 64049, 236, 53811, 24070, 7567, 166094, 30282, 160572, 46490, 71738, 71621, 111938,
    54237, 78804, 75078, 35477, 36254, 197447, 183700, 54079, 36378, 94689, 64656, 211381, 71828,
    64095, 77075, 100564, 77063, 135220, 27550, 1323, 19744, 43694, 19576, 193412, 135154, 151442,
    214887, 28087, 107790, 1185, 54814, 118430, 194819, 100734, 111708, 33294, 7652, 106518, 1180,
    77451, 54946, 20260, 181069, 73599, 69080, 64406, 24406, 45502, 64624, 211333, 55089, 155332,
    144988, 20397, 109031, 65545, 211253, 141889, 109705, 12011, 56892, 168398, 210015, 10328,
    4143, 50466, 136588, 7668, 64756, 46920, 89140, 109859, 176157, 94321, 190256, 88850, 33304,
    28307, 89021, 19296, 182497, 47772, 71786, 1990, 211417, 220478, 140539, 109582, 169609,
    206857, 211952, 113797, 49012, 113367, 176811, 72026, 44079, 56106, 155622, 219047, 79859,
    163902, 102055, 49494, 89912, 122525, 28025, 75330, 168980, 204340, 12939, 210665, 152289,
    149630, 194832, 193649, 250144, 149642, 80058, 102219, 37216, 169697, 212009, 181207, 211443,
    101707, 101724, 156809, 122547, 90082, 10393, 220132, 72652, 31707, 72667, 20950, 58837,
    129475, 250250, 166671, 87819, 155684, 90788, 13579, 241150, 137026, 137083, 137096, 13746,
    252073, 157480, 235932, 233518, 51166, 201971, 171634, 152983, 252086, 153023, 123873, 236991,
    178376, 204965, 252099, 252114, 22834, 252129, 252147, 202330, 61611, 227820, 232827, 42054,
    6623, 252160, 238475]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [33840, 16, 74089, 73532, 7380, 150251, 249, 27264, 210835, 339, 100484, 64747, 70965, 64815,
    181412, 106197, 21213, 24617, 206438, 128531, 235259, 36699, 3298, 89961, 50373, 112256,
    90078, 11372, 102357, 81557, 104451]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 42359, 74089, 210835, 35877, 29701, 68777, 7380, 73532, 665, 204505, 160601, 71852, 53761,
    108, 181412, 23988, 64747, 119272, 19531, 109190, 8334, 1249, 20325, 21269, 49844, 206695,
    235259, 92954, 12991, 71219, 112256, 212077, 248382, 5433, 118818, 103443, 173903, 252191]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [33840, 16, 73532, 100447, 7380, 53855, 118295, 119272, 71852, 160601, 125759, 42359, 181412,
    135241, 24617, 3070, 128794, 36699, 92954, 50373, 112256, 80097, 102357, 203990, 5435, 173903,
    104451]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [32763, 35877, 29701, 131354, 204497, 210835, 88017, 100484, 249, 23988, 206438, 68777, 150251,
    64747, 109190, 139720, 33190, 78354, 70965, 211525, 211836, 140442, 21269, 206695, 235257,
    36699, 102768, 212647, 11372, 97204, 250371, 104359, 104451, 112675, 224829]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 45436, 63839, 42359, 210829, 27179, 35877, 30828, 24070, 18953, 53811, 176203, 70708, 53881,
    18805, 118280, 29739, 200060, 45446, 88017, 375, 41268, 35477, 68857, 100564, 204505, 166094,
    71852, 665, 70818, 216046, 54237, 71927, 8617, 204387, 180381, 30282, 43694, 18915, 78939,
    225916, 119272, 48855, 7938, 209785, 106028, 209797, 23988, 562, 30352, 106518, 206383,
    183700, 134894, 135211, 7660, 1185, 54814, 64406, 54499, 100976, 65424, 548, 8334, 92562,
    88921, 1249, 113720, 85149, 41414, 226012, 1134, 48172, 19535, 64904, 109859, 100793, 88094,
    20325, 55409, 127460, 187684, 1761, 101490, 209923, 58061, 238231, 252196, 70900, 107790,
    27709, 25028, 106337, 1990, 210893, 45918, 164638, 128119, 142483, 21286, 198962, 49844,
    101466, 49012, 113367, 34298, 2350, 161583, 209990, 113840, 210642, 10193, 126881, 209891,
    125918, 122450, 94356, 12104, 122515, 169997, 12152, 56388, 3385, 211985, 77584, 140267,
    75359, 38015, 127801, 24878, 235540, 226029, 229870, 210028, 70065, 70731, 33304, 218321,
    151866, 9384, 155332, 20372, 190681, 74062, 250953, 56048, 101036, 120614, 155622, 219047,
    69450, 163902, 84045, 120031, 50665, 152289, 12991, 71219, 58614, 131630, 195621, 57966,
    89344, 4029, 207008, 42575, 168398, 4051, 216202, 182545, 90079, 121007, 161701, 102351,
    172141, 66791, 58735, 72667, 145833, 101835, 136138, 89644, 57216, 65988, 89722, 136147,
    12525, 209941, 65315, 58343, 90234, 111448, 70106, 210070, 252218, 252230, 22373, 13205,
    205666, 13366, 223822, 196013, 229872, 146155, 181853, 252241, 252260, 250326, 13637, 252283,
    250342, 252299, 204809, 166802, 250467, 252304, 226130, 238866, 252324, 230026, 252350, 73101,
    115731, 192932, 212077, 210182, 201979, 155098, 252360, 210213, 210229, 252374, 252392,
    118818, 103443, 249352, 210303, 173903, 210351, 121465, 202330, 31041, 120306, 165773, 29218,
    15782, 116676, 82247, 252403, 175751, 252428, 211734, 202566, 240423, 248562, 252441, 252462,
    252477, 39815, 192002, 220100, 252487, 247119, 82612, 252509, 179112, 224829, 219205, 138416,
    199427]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35, 26133, 63818, 78320, 53761, 31147, 7371, 210835, 29677, 176233, 68777, 7380, 35926, 105834,
    70634, 88334, 139745, 41207, 18485, 47844, 46490, 71738, 74089, 111938, 176372, 236, 19054,
    197447, 75078, 71828, 190406, 77063, 1323, 64049, 54946, 118430, 112829, 19576, 36378, 135154,
    36227, 206695, 7567, 69578, 27550, 176157, 190256, 160601, 194819, 54653, 28087, 77075,
    134539, 144988, 12011, 211072, 112256, 156983, 4143, 72576, 31707, 71127, 7668, 89140, 69080,
    47971, 28307, 19744, 100734, 64490, 71786, 55089, 66329, 109582, 128794, 200524, 235259,
    56660, 109705, 184301, 28025, 75330, 210665, 102219, 140244, 173499, 212011, 21720, 101724,
    106923, 90082, 57114, 80848, 87819, 235781, 229970, 173038, 227820, 232827, 6623, 252191]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [78320, 53761, 68777, 24956, 85570, 43556, 149137, 176233, 35926, 7380, 77052, 134770, 210534,
    18840, 204540, 41318, 200076, 74711, 183801, 19467, 43621, 85560, 85594, 48343, 7766, 74089,
    113536, 36378, 31523, 77075, 27293, 194697, 64163, 54196, 172743, 108096, 26430, 176264,
    48231, 54946, 94336, 200204, 182994, 112829, 226734, 64490, 252517, 66230, 134539, 210613,
    21876, 43642, 78903, 48003, 176484, 100948, 100941, 55452, 211419, 108300, 195691, 108547,
    77510, 87456, 79514, 127760, 106820, 125878, 31657, 110966, 135955, 89667, 7567, 74064, 7668,
    181068, 190256, 127186, 70746, 182497, 128895, 44054, 65142, 113999, 77316, 128788, 252539,
    69721, 200524, 136372, 171456, 71053, 163875, 235259, 206059, 48623, 12939, 210678, 102219,
    114612, 72576, 99097, 102861, 177160, 50863, 57114, 11442, 189326, 71253, 57393, 247948,
    98860, 129532, 210712, 252554, 252568, 38325, 136937, 77935, 210732, 252583, 185458, 60532,
    222676, 237112, 252605, 217625, 117058]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30, 78320, 31147, 287, 68777, 29677, 149137, 7380, 100447, 70634, 134770, 77052, 94593, 105834,
    18485, 181412, 88334, 85594, 7768, 88788, 111938, 28069, 54891, 236, 125760, 200076, 74711,
    125745, 36227, 28087, 43621, 85560, 7567, 172751, 100716, 36378, 77075, 176264, 134819, 54196,
    70746, 21876, 71127, 89140, 176484, 34136, 182994, 100941, 194391, 210872, 160601, 214887,
    44054, 136321, 194228, 128788, 195691, 108547, 75330, 173499, 112256, 177160, 7668, 54946,
    26727, 100948, 190256, 1389, 28307, 41624, 55089, 134539, 211419, 142771, 66329, 21337,
    198307, 71053, 211253, 235259, 12939, 86091, 37216, 12334, 101724, 3462, 12392, 72576, 122321,
    247522, 46157, 157007, 114678, 247948, 119719, 210712, 115194, 136937, 252615, 229970, 252583,
    14115, 173038, 252635, 185458, 60532, 172274, 14958, 252099, 103456, 22834, 29136, 23080,
    232827, 174254, 217625, 252653, 218963, 230414, 16549]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [32763, 35, 26133, 63818, 7371, 53761, 30261, 35926, 41207, 210835, 19054, 24956, 68777, 150251,
    78676, 77052, 41318, 176372, 35394, 190406, 197447, 54196, 54208, 75078, 252664, 66230,
    206695, 69578, 8441, 176157, 1323, 1345, 47971, 64947, 194697, 71786, 252517, 165498, 235259,
    164835, 12011, 78903, 34030, 21184, 30800, 190256, 1389, 19744, 135154, 180479, 223434,
    211072, 204340, 44441, 129220, 31657, 193693, 173499, 72576, 99097, 144339, 57114, 156820,
    80848, 87819, 38346, 136937, 123138, 230382, 232827, 158783, 252685, 224808]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [3, 78320, 63853, 63839, 42359, 31147, 70634, 7353, 7380, 105834, 108, 7371, 43558, 118280,
    181393, 100447, 118295, 139745, 53826, 88334, 29677, 287, 53811, 24070, 236, 78739, 43621,
    64049, 18485, 85560, 43085, 85573, 85120, 35937, 100762, 166090, 111938, 23988, 30413, 54085,
    30282, 181412, 172751, 71738, 8617, 140016, 64656, 119272, 71842, 125760, 204505, 41268,
    24617, 36378, 144914, 64490, 53883, 197447, 160601, 106028, 64785, 100734, 18805, 94593,
    65424, 182497, 36227, 54891, 77075, 7567, 209797, 71786, 214887, 134539, 71127, 1134, 133209,
    7668, 21184, 1185, 34136, 73599, 134819, 28307, 19296, 85141, 28087, 20325, 69695, 27874,
    135684, 109582, 31772, 226029, 135211, 211893, 64895, 89140, 54946, 26727, 44108, 100941,
    100695, 1323, 47971, 64624, 89021, 1990, 164638, 98750, 131677, 192660, 190681, 169609,
    198962, 69367, 141889, 56048, 56106, 36699, 206713, 89254, 12011, 10995, 203830, 75330,
    112256, 90023, 206832, 211936, 26348, 19531, 135241, 64908, 25028, 100948, 71918, 64449,
    69080, 1249, 118430, 64406, 33304, 1418, 19861, 66329, 140539, 206857, 211952, 128794, 119825,
    113797, 118441, 223425, 49012, 113367, 34298, 1843, 209990, 128877, 109705, 184301, 219047,
    163902, 203820, 112009, 102055, 84045, 84057, 195714, 71211, 66567, 169997, 92954, 210665,
    152289, 129220, 56388, 57966, 207008, 140244, 173499, 212009, 168398, 21720, 77600, 101724,
    106906, 121007, 250141, 118599, 72667, 70039, 140352, 90241, 212025, 57438, 119719, 75252,
    94466, 58837, 238738, 252218, 85432, 252695, 99297, 13205, 13324, 223822, 235781, 13504,
    250326, 149828, 13746, 252299, 176098, 223998, 244892, 248290, 244411, 81557, 173038, 212077,
    60418, 252360, 217287, 185458, 60532, 248382, 5435, 210229, 118818, 204965, 14958, 252099,
    252114, 22834, 252129, 15016, 252147, 173903, 210351, 73185, 121465, 61286, 31041, 120306,
    194320, 232827, 252713, 217625, 252653, 252720, 247856, 208916, 252737, 16711, 199188, 62289,
    219248, 40288]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [33840, 16, 35, 63818, 32779, 73532, 24512, 53855, 68804, 36254, 74711, 46490, 26133, 125759,
    105817, 35926, 144988, 210015, 78804, 204540, 77451, 181069, 171456, 12939, 50373, 211985,
    80097, 236908, 252635, 153023, 233434, 117066]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [30, 210829, 32779, 176264, 105817, 27179, 53855, 35877, 200076, 100564, 74711, 76997, 30828,
    210872, 28069, 106518, 176484, 8744, 182994, 131374, 125745, 108547, 101049, 211985, 58061,
    7660, 19390, 106337, 88921, 180381, 43816, 41414, 211548, 226013, 171456, 204665, 101036,
    20543, 12939, 12152, 71219, 193693, 136547, 210712, 196013, 38307, 136937, 191230, 210182,
    252635, 226222, 192002, 233434, 199427]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [33840, 30, 68799, 32779, 210829, 176264, 68804, 24512, 105817, 53855, 74711, 125759, 748,
    27179, 108547, 204540, 176484, 181069, 8744, 88850, 43816, 211548, 226013, 171456, 101036,
    164858, 20543, 12939, 50373, 80097, 236908, 252635, 153023, 29054, 233434, 107359, 252757,
    228754]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35, 63818, 27179, 134336, 107688, 18953, 73532, 24512, 35877, 35926, 30351, 176233, 176203,
    19054, 100564, 88017, 190406, 125759, 43694, 19576, 71828, 94689, 46490, 106518, 77451, 77063,
    19744, 54653, 21269, 144988, 96797, 211985, 210015, 10328, 35477, 7660, 20260, 181069, 106337,
    151442, 218321, 101466, 198307, 140560, 155622, 56892, 122515, 12152, 250144, 71219, 209923,
    102219, 42575, 2851, 129475, 87819, 196013, 123004, 137096, 115731, 103443, 210303, 252775,
    6623, 117066, 238475]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 32763, 35, 63818, 26133, 68777, 210829, 78676, 53761, 35877, 88334, 7371, 35926, 41207,
    18953, 18485, 139720, 30261, 64049, 100564, 210835, 46490, 252664, 53811, 29739, 35477, 19054,
    54237, 176372, 23988, 78804, 150251, 8359, 53881, 41318, 204497, 190406, 78354, 64095, 43694,
    75078, 216046, 180381, 109190, 88017, 197447, 211381, 204387, 200060, 68857, 109859, 1323,
    1345, 47971, 100976, 135154, 71786, 66230, 206695, 69578, 131791, 64747, 7660, 1180, 77063,
    107790, 54814, 8441, 190256, 113720, 210893, 155332, 49012, 235257, 155601, 101490, 12011,
    12152, 106518, 64756, 21184, 46920, 1971, 64908, 27550, 19744, 19296, 140436, 20372, 176811,
    189410, 135510, 56106, 206713, 36955, 49943, 120614, 155622, 219047, 209891, 211072, 129154,
    108319, 89912, 122515, 50665, 204340, 50373, 102219, 169697, 140244, 173499, 156983, 212647,
    175893, 144339, 238231, 102351, 122547, 172141, 11372, 10393, 58735, 57114, 72667, 156820,
    134269, 114678, 235540, 223629, 207151, 152431, 80848, 205666, 97204, 166671, 13366, 87819,
    223794, 146155, 245838, 252241, 252073, 235895, 157480, 123138, 235932, 215386, 252791,
    252775, 252403, 175751, 32285, 227820, 39815, 232827, 252685, 104574, 224829, 126470]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [63878, 139745, 249, 27179, 18471, 210524, 236, 160572, 77075, 107688, 100484, 33294, 183700,
    36378, 131354, 203653, 30800, 70965, 28087, 55089, 180479, 121993, 140638, 24512, 7567, 54946,
    211333, 211525, 1990, 2019, 165498, 113367, 44079, 36699, 109705, 56892, 95091, 102768, 10328,
    4143, 136588, 210070, 241150, 211721, 250371, 31041, 107311, 252802, 6623, 238469]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [23899, 249, 27179, 35394, 24956, 193391, 210524, 236, 100484, 54208, 100554, 183700, 252517,
    135776, 30800, 70965, 46842, 194697, 28087, 113367, 73734, 78903, 19531, 88560, 1249, 64947,
    1990, 180479, 165498, 250953, 44079, 126881, 56892, 31657, 131630, 3385, 49596, 12334, 36754,
    46106, 210070, 223756, 250371, 202330, 6270]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [139745, 249, 27179, 29677, 18471, 236, 111938, 36378, 77075, 375, 33294, 183700, 107688, 24512,
    7567, 1185, 70965, 211333, 28087, 55089, 113367, 55709, 19531, 54946, 1249, 1990, 44079,
    109705, 184301, 69450, 163902, 56892, 12991, 131630, 168398, 10328, 4143, 229819, 136588,
    210070, 155684, 241150, 250371, 202330, 31041, 252802, 6623]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [63878, 23899, 139745, 249, 27179, 24956, 18471, 210524, 43596, 100484, 54208, 131354, 182411,
    107688, 108257, 252517, 30800, 1281, 54114, 28087, 63966, 24512, 88560, 70965, 1990, 183981,
    180479, 165498, 150757, 126881, 95091, 102768, 154788, 131630, 36754, 46106, 211721, 250371,
    61648, 107311, 250634]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [47232, 47279, 74659, 203620, 63839, 18375, 45762, 182411, 7435, 46784, 63989, 7528, 121800,
    64046, 149151, 134952, 24170, 43575, 18494, 41270, 24157, 68889, 176241, 70642, 24956, 53883,
    27293, 181423, 18526, 189708, 18953, 71504, 85641, 18767, 18840, 53921, 64095, 154498, 85594,
    64895, 88560, 109859, 88880, 125834, 180430, 19284, 74962, 106084, 200089, 54196, 183600,
    98647, 222097, 139971, 200243, 7867, 200213, 8364, 140000, 134971, 113597, 110841, 54499,
    88799, 176311, 139967, 200234, 222380, 19625, 94336, 7837, 200143, 79156, 36388, 113633,
    209837, 167938, 200319, 55037, 188324, 118425, 100233, 54370, 537, 211390, 106028, 134498,
    72119, 131570, 252829, 54539, 8995, 19535, 64776, 43942, 8236, 211330, 9012, 79099, 8515,
    64503, 35493, 183719, 54944, 19831, 27541, 206390, 24390, 21222, 46521, 19272, 7652, 54022,
    181105, 189140, 88094, 43164, 78987, 8577, 26285, 931, 26326, 78903, 200204, 43919, 200326,
    71648, 106300, 69594, 106514, 77510, 121998, 227132, 7674, 131802, 134539, 200373, 113991,
    79665, 177407, 142789, 70934, 169757, 173149, 200697, 177007, 24782, 56100, 9177, 37087,
    184113, 200463, 41414, 36577, 2094, 181655, 216141, 144948, 199994, 94149, 155332, 181665,
    20396, 65550, 48432, 200501, 71039, 240749, 136380, 71053, 48574, 250953, 119738, 71902,
    27971, 135849, 28151, 56203, 26783, 48739, 44176, 206004, 49975, 108189, 69380, 49262, 183371,
    200614, 122096, 122126, 222174, 21784, 74537, 238231, 21837, 200857, 233755, 235627, 42937,
    70900, 21239, 20315, 216120, 163856, 125845, 69706, 200495, 200524, 86054, 200682, 163875,
    9557, 119126, 101394, 214442, 109687, 88384, 86075, 200592, 69420, 10300, 151973, 66493,
    69850, 106789, 21555, 251020, 127760, 125878, 12904, 184331, 200773, 12956, 12165, 184516,
    209915, 12190, 2579, 182528, 86340, 96819, 20733, 207086, 135955, 135969, 114612, 20819,
    132878, 58667, 210613, 200838, 72576, 122176, 161825, 99097, 212247, 145833, 37413, 109783,
    122362, 89667, 161901, 70013, 65315, 201084, 140808, 145459, 12574, 44716, 140350, 25551,
    142223, 44774, 66110, 214483, 3832, 11674, 87759, 65375, 58549, 218321, 133941, 128895,
    163754, 189407, 231229, 206059, 214404, 19811, 57769, 177412, 79514, 149484, 200739, 50189,
    252846, 200757, 167996, 114358, 86246, 174967, 154654, 200806, 31657, 114383, 65309, 110966,
    28646, 200828, 3385, 219300, 162075, 250141, 252196, 110864, 231479, 24824, 57082, 109772,
    90153, 159993, 96897, 206903, 189326, 71279, 167976, 90234, 21016, 114540, 86525, 220338,
    114549, 11611, 66069, 22089, 193447, 102592, 20197, 37549, 46193, 201011, 136294, 200906,
    222127, 57597, 101932, 19861, 156687, 86033, 200665, 176805, 10970, 249782, 99796, 206273,
    2506, 50256, 200646, 12424, 201056, 231540, 99162, 136632, 210688, 240797, 119426, 201098,
    25687, 201109, 184669, 216834, 129532, 219007, 223665, 223694, 252848, 90574, 145949, 58972,
    252866, 13246, 252885, 170378, 222555, 59282, 59375, 191194, 149798, 201382, 204781, 252898,
    143012, 90952, 250366, 201424, 13746, 175385, 252615, 217082, 181896, 123275, 191296, 173696,
    252304, 175400, 201577, 201589, 123311, 252919, 252935, 14115, 222614, 185115, 242523, 204299,
    201721, 244061, 230026, 59858, 252951, 252971, 5008, 252980, 201785, 115578, 115591, 142016,
    133057, 201845, 130046, 14401, 252994, 201903, 253017, 50932, 189465, 103076, 123670, 74581,
    194813, 201947, 152898, 60355, 201955, 247976, 51126, 239076, 212077, 201979, 216409]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [246708, 115849, 115871, 253026, 202009, 5376, 86811, 202031, 158092, 14738, 173292, 170856,
    202090, 126151, 253041, 253057, 191523, 14855, 158148, 202127, 202131, 218656, 252605, 253074,
    51480, 170950, 51577, 202198, 39196, 202217, 29123, 143277, 15201, 224456, 253090, 210351,
    236380, 15400, 227677, 202256, 202278, 253109, 213333, 6057, 6077, 253131, 202293, 82099,
    6145, 202314, 249047, 253150, 6177, 116557, 153523, 241565, 202341, 221400, 202396, 61555,
    52021, 165773, 253156, 155191, 253170, 153611, 239213, 15782, 202421, 202451, 116704, 213491,
    202486, 15948, 245200, 15960, 186273, 202566, 253189, 82436, 253207, 147721, 107316, 235409,
    208688, 189339, 253218, 6607, 164769, 161184, 31070, 168742, 217627, 104525, 253235, 108827,
    143540, 45221, 253251, 217666, 121476, 141436, 117066, 16415, 253276, 202646, 202671, 124765,
    253293, 124787, 253309, 40113, 202746, 253319, 239438, 253329, 124877, 253355, 148039, 249713,
    208916, 253371, 104883, 219234, 253377, 127429, 251730, 62287, 253394, 253417, 138735, 253426,
    31306, 82792, 138758, 159020, 225892, 120397, 238184, 210477, 52795, 245383, 202937, 139035,
    225053, 253453, 62810, 156267, 253469, 161068, 253476, 29481, 253502, 35193, 253507, 240522,
    253520, 168161, 168832, 203173, 253541, 150177, 83183, 253560, 248795, 253575, 253591, 253606,
    253627, 253640, 197147, 187025, 245477, 40576, 171301, 91773, 209362, 253652, 245527, 53388,
    203283, 253677, 218040, 150217, 245567, 250884, 236814, 117853, 253692, 228383, 107563,
    203375, 73472, 203407, 198156, 203420, 92061, 139228, 209556, 143862, 253710, 139283, 68593,
    253726, 225276, 253729, 209632, 139470, 171365, 92205, 18019, 241970, 209656, 76099, 253744,
    18173, 203526, 42320, 53686, 68702, 63701, 193202, 105753, 23839, 203589, 253767, 174858,
    253784]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35, 27179, 68819, 210829, 83679, 18549, 212316, 204505, 35394, 95981, 18449, 35877, 41318,
    134770, 30828, 24070, 7463, 165, 64113, 100564, 30282, 7563, 7380, 403, 176233, 64295, 200060,
    64163, 29739, 29635, 18805, 53811, 74680, 665, 64904, 71827, 19467, 109021, 41404, 19084,
    200108, 24666, 151052, 8118, 163706, 108096, 8376, 26579, 42394, 7938, 27465, 109151, 176484,
    183801, 120544, 71543, 74436, 64970, 204540, 48172, 107790, 88921, 100793, 113720, 76256,
    113536, 88077, 1960, 109126, 100976, 7766, 7712, 131383, 48343, 92497, 54623, 253794, 64707,
    43849, 20253, 1271, 84991, 182994, 45783, 49066, 253821, 69798, 3482, 214921, 28036, 19695,
    46920, 48003, 953, 43991, 142387, 161479, 45931, 65142, 3074, 74422, 101466, 108547, 111137,
    2350, 49206, 65800, 145671, 156966, 136467, 2767, 207063, 11747, 88901, 71819, 1185, 54814,
    64449, 120801, 151866, 45918, 10637, 1599, 55429, 19891, 109902, 216544, 211232, 206681,
    127460, 74062, 252539, 206586, 1761, 176791, 10116, 44079, 218367, 109525, 101036, 2331,
    219535, 36928, 161575, 211976, 113840, 55709, 128771, 24593, 112880, 96201, 55305, 55772,
    188831, 21579, 162056, 109717, 50665, 86091, 163921, 168398, 20764, 109733, 90079, 57036,
    177160, 102379, 114448, 24878, 57264, 96033, 102946, 77754, 120121, 99256, 126100, 237277,
    131764, 1056, 48855, 25028, 210893, 135645, 71867, 36489, 128119, 20372, 187684, 49844,
    166343, 171456, 204665, 118440, 120614, 9200, 85880, 101541, 197520, 10252, 48731, 135903,
    76203, 212410, 56221, 89205, 204713, 44232, 156404, 212427, 79503, 33037, 155622, 12045,
    87456, 96260, 92891, 125918, 102136, 92958, 12152, 149628, 131630, 209923, 57966, 31941,
    77628, 177138, 136494, 58061, 233348, 50863, 109755, 218400, 57114, 169856, 57216, 67136,
    50905, 57569, 3906, 136313, 25645, 204732, 170145, 212756, 170211, 67265, 25713, 13259,
    253837, 13265, 251230, 38307, 90806, 38325, 90837, 162273, 90907, 244804, 253843, 99465,
    59510, 250455, 250467, 73008, 123514, 214527, 123523, 205844, 142039, 78037, 46287, 60219,
    60239, 252350, 60253, 107166, 196336, 152916, 112441, 107965, 253871, 151538, 185458, 219922,
    233385, 217384, 252392, 204965, 78185, 204024, 251039, 155175, 134163, 204998, 29218, 216423,
    82247, 52175, 116779, 52260, 249563, 34907, 253873, 61815, 252477, 39815, 42054, 16184, 16205,
    231371, 220100, 249645, 6628, 253889, 241790, 131055, 227978, 224808, 253910, 147949, 40390,
    253930, 46362, 253947, 253959, 202912, 138965, 167667, 209225, 203107, 205135, 148492, 214014,
    253969, 53304, 148611, 63128, 172460, 91796, 45355, 45390, 91901, 40667, 216358, 174726,
    149049, 41052, 253992, 88690, 205916]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [42359, 43556, 139770, 18796, 78670, 43126, 205343, 360, 45446, 63968, 176203, 70659, 74711,
    92411, 23988, 36030, 43642, 120573, 118308, 32916, 111873, 200268, 19182, 172721, 119272,
    54237, 206403, 227051, 18649, 43694, 242705, 70760, 204387, 18436, 251089, 108262, 156592,
    180254, 24229, 924, 189486, 85624, 206460, 21394, 296, 26709, 30800, 181068, 194391, 65424,
    176337, 111908, 64490, 20549, 66523, 161646, 85531, 73729, 135211, 27695, 36129, 54360,
    127186, 144906, 144122, 131843, 164638, 113934, 36649, 36551, 235259, 56647, 106435, 79859,
    77540, 156435, 235540, 28279, 70731, 42849, 48231, 26452, 27709, 8198, 64406, 180531, 44054,
    101281, 48877, 28362, 10094, 223434, 189454, 48623, 21415, 87218, 65701, 216568, 49370,
    203820, 114337, 42575, 77584, 49646, 136002, 122295, 96497, 102861, 243198, 37301, 72667,
    2843, 102865, 132707, 171541, 199632, 13637, 4927, 205497, 22576, 223035, 146582, 115731,
    192932, 76922, 224276, 205526, 229583, 233028, 78650, 78216, 208518, 162812, 229596, 254011,
    133553, 254022, 147872, 254039, 205593, 254062, 175842, 217977, 91779, 209446, 23779, 118173,
    83593, 173314, 139561]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47222, 105809, 107635, 27197, 31127, 47353, 96066, 78670, 43556, 180233, 45446, 205216, 100510,
    53973, 100463, 42804, 68925, 24496, 32916, 36453, 189634, 85624, 30427, 227051, 8200, 7892,
    8299, 108, 105940, 48090, 68945, 106135, 68973, 71621, 189486, 78994, 159905, 30800, 48194,
    34063, 73598, 194391, 135022, 199525, 54672, 166134, 101772, 73729, 142142, 193995, 1077,
    24649, 144393, 127186, 70926, 47555, 43747, 189380, 206265, 165460, 194941, 88994, 42478,
    119988, 87208, 80078, 122272, 77634, 155487, 85531, 42849, 34033, 27695, 48231, 925, 180456,
    100900, 203664, 164367, 37975, 48877, 65193, 223434, 56647, 199843, 48623, 128757, 28419,
    46026, 203820, 194433, 65782, 50173, 205421, 111410, 37215, 136003, 215199, 86420, 136844,
    102861, 38053, 86567, 26701, 156886, 114864, 199634, 254077, 245847, 254093, 128259, 254106,
    22576, 223033, 99548, 243395, 133919, 254115, 115731, 175682, 76922, 158122, 14875, 229583,
    233028, 254138, 164002, 155201, 147473, 205025, 124581, 246216, 39882, 29389, 209113, 210504,
    254156, 254175, 117666, 151366, 254183, 95724, 91779, 242006, 23779, 173314, 254199, 76459]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47222, 78320, 105809, 107635, 27197, 87380, 96066, 31127, 78670, 205343, 18796, 42359, 43556,
    74711, 53973, 92411, 100510, 100447, 43642, 32916, 19182, 99759, 119272, 18649, 118308,
    100941, 48213, 69104, 70760, 48194, 85624, 227051, 27861, 34063, 925, 48090, 106135, 24649,
    7814, 160601, 54781, 64490, 108262, 134819, 194391, 246100, 7892, 66523, 54360, 127186, 65424,
    121870, 47555, 135022, 111908, 129100, 165460, 42478, 119988, 173173, 122272, 77634, 144536,
    181339, 85530, 70731, 73729, 142142, 193995, 34033, 27695, 24961, 100900, 254211, 210602,
    36649, 1686, 204641, 55591, 1781, 48623, 188971, 216568, 49345, 49370, 65790, 74115, 232641,
    215199, 96497, 243178, 171541, 240808, 128259, 254106, 5084, 223033, 254115, 185428, 76922,
    243539, 14875, 229583, 233028, 224599, 32241, 155201, 147473, 39882, 131321, 241829, 209113,
    210504, 160455, 117687, 205611, 95724, 199931, 91779]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [47222, 107635, 27197, 31127, 68777, 47353, 78676, 35915, 180231, 205216, 45446, 111873, 150233,
    100463, 42804, 36030, 7346, 24496, 18616, 189634, 32916, 119272, 206403, 118308, 43694,
    150378, 18937, 85624, 227051, 8299, 18436, 131405, 176337, 70760, 204387, 205775, 8490, 24229,
    26732, 47555, 206337, 111908, 203805, 30427, 54686, 105940, 30800, 48204, 73598, 254226,
    85531, 204517, 142142, 21184, 36129, 68945, 64947, 68973, 189486, 36649, 189380, 36551, 1811,
    194941, 215199, 136844, 145521, 95373, 70731, 69578, 1077, 204400, 27709, 924, 181068, 76779,
    43747, 183628, 55882, 9067, 37975, 48877, 28362, 120829, 180479, 223434, 56647, 21415, 79294,
    128757, 65701, 55341, 159944, 50032, 203820, 21599, 156435, 42575, 46634, 77584, 30955, 49616,
    10342, 86420, 102861, 28279, 156886, 102652, 142978, 216387, 128259, 254106, 254248, 231343,
    22576, 223035, 254115, 152844, 115731, 158059, 214598, 158122, 233028, 5987, 119603, 214635,
    130827, 194564, 143480, 199210, 117666, 151366, 95724, 91779, 172473, 242006, 23779, 118173,
    173314, 154455, 254199, 35845]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [47220, 105809, 87178, 107635, 35440, 27197, 31127, 139715, 205216, 203635, 83679, 96066,
    180223, 212306, 108, 180233, 35394, 64021, 7463, 7519, 27200, 142102, 35957, 29635, 68925,
    18549, 248, 18599, 85530, 78725, 142309, 7380, 42804, 100463, 53973, 200, 27319, 189634,
    100510, 70708, 24496, 74680, 149154, 75090, 231215, 139910, 54672, 227051, 94750, 7605, 89018,
    74862, 128023, 30427, 211504, 19481, 33953, 24649, 77033, 127175, 8281, 149225, 105940, 30800,
    69656, 200108, 18915, 199252, 85622, 71827, 132859, 203686, 189179, 42849, 133207, 142142,
    99743, 203765, 8893, 68973, 206488, 203708, 206422, 187499, 164367, 33563, 1239, 182994,
    109881, 135022, 139791, 222408, 30447, 34033, 77452, 46920, 48231, 135250, 48090, 180456,
    32916, 41404, 48307, 47555, 43747, 141860, 199525, 101203, 20525, 155487, 48333, 193995,
    25028, 48194, 34063, 106135, 74386, 73598, 223109, 19394, 64534, 70926, 7712, 184045, 36513,
    227077, 49959, 69798, 194433, 33069, 215127, 159980, 114419, 56997, 58047, 100283, 1056, 8334,
    48851, 19695, 27695, 135245, 68945, 48343, 144393, 24413, 46842, 100900, 189486, 131838,
    78436, 10637, 254226, 86002, 172595, 189380, 65193, 21288, 21323, 55573, 74062, 206586,
    199843, 109525, 1815, 108547, 56703, 79446, 9664, 206265, 89205, 165460, 106767, 88994,
    222432, 101617, 203820, 162056, 163846, 73683, 50173, 110043, 156967, 232641, 80078, 46091,
    122272, 101772, 3482, 169726, 107917, 57036, 77634, 86420, 136844, 144359, 229870, 218428,
    50905, 95398, 102652, 71819, 1077, 24961, 183289, 54815, 953, 120801, 46855, 84998, 210893,
    33240, 154587, 45918, 219508, 184160, 55429, 222197, 9067, 206549, 127226, 26611, 211232,
    128788, 174889, 127580, 101466, 230858, 230997, 101036, 2331, 49081, 119085, 111137, 20557,
    55699, 128781, 75106, 142607, 24593, 112880, 49224, 182489, 183010, 169976, 145607, 155622,
    249147, 211072, 65800, 74115, 79972, 11111, 152031, 205421, 92958, 12152, 84847, 31897, 86089,
    120955, 209923, 57920, 37215, 165476, 173173, 152122, 119860, 50356, 102236, 163921, 136003,
    215199, 188374, 96497, 44622, 26830, 66887, 28810, 149300, 70053, 209953, 203785, 161913,
    98836, 43171, 203878, 199348, 150518, 96647, 77754, 110897, 25645, 240808, 38325, 234063,
    254264, 245847, 128259, 13697, 222887, 137405, 254279, 227331, 223033, 99548, 205846, 254296,
    14379, 142039, 133919, 25797, 199499, 152916, 76922, 236973, 233028, 130787, 78651, 227706,
    218737, 165699, 113283, 246939, 164002, 208519, 134163, 155215, 147473, 164039, 126329,
    249557, 205025, 202577, 61815, 246216, 121322, 254306, 6534, 160814, 195138, 162858, 39897,
    144659, 228754, 228771, 29389, 143763, 210504, 159130, 202912, 243005, 231161, 254175, 17277,
    195334, 171287, 148611, 245488, 95724, 91779, 203263, 254331, 172471, 27108, 17825, 218233,
    154338, 23779, 41052, 105721, 254199, 175329]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [35, 18361, 68819, 64113, 88733, 7346, 43556, 78670, 403, 100523, 78804, 36453, 7892, 47012,
    200060, 83769, 150378, 160632, 203664, 220527, 12708, 35877, 18860, 73729, 8200, 44108, 36441,
    45488, 183801, 71621, 210568, 26579, 74422, 76203, 194941, 38053, 176484, 925, 76256, 151860,
    192671, 55894, 44079, 48623, 219535, 135833, 27953, 49206, 46026, 183992, 11934, 109717,
    111410, 212631, 112981, 90079, 136494, 102861, 177160, 120121, 136313, 38307, 219922, 217384,
    34907, 124581, 210419, 16184, 254347, 220100, 39882, 158810, 253930, 63128, 254361, 173314,
    76459]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [18325, 90, 18361, 42340, 24018, 64113, 74836, 47331, 7346, 64207, 41251, 100523, 35974, 36453,
    70746, 47012, 74704, 43825, 113472, 79120, 18860, 43600, 33618, 20297, 43556, 21184, 8200,
    194031, 176346, 19614, 184587, 94853, 925, 45488, 100242, 198338, 38053, 78670, 108125,
    176484, 181103, 176150, 24567, 151860, 254379, 188795, 74422, 204665, 3183, 242434, 140220,
    183992, 72206, 225993, 216740, 204287, 57626, 195858, 90457, 254385, 254408, 204005, 158810,
    68269, 76457]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [18325, 132544, 90, 18361, 42340, 68819, 68799, 43556, 47331, 64207, 26268, 100523, 35974,
    232911, 36453, 70746, 79120, 78670, 30828, 41251, 176264, 43600, 200060, 43825, 44108, 26247,
    47012, 8200, 176346, 94853, 132814, 87317, 19614, 206032, 80131, 177160, 198338, 33618,
    176484, 194391, 172743, 71621, 188795, 204665, 242444, 140220, 183992, 11934, 171534, 72206,
    195550, 155672, 59408, 254385, 219922, 217384, 112680, 158810, 253930, 76457]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [76148, 35, 90, 24018, 64207, 64113, 88733, 7346, 74704, 113472, 68819, 35915, 188538, 78804,
    100242, 200060, 45446, 26709, 20297, 183801, 70760, 140220, 35877, 69182, 69578, 44108, 76779,
    94130, 150378, 74422, 77770, 21184, 94853, 176150, 92613, 45488, 254379, 192671, 55894, 48877,
    183992, 11934, 220413, 56372, 57966, 212631, 57626, 90457, 227177, 254424, 254385, 243466,
    217384, 204005, 17399, 221956, 76459]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [47222, 68799, 105809, 87178, 210829, 31127, 68819, 27197, 42359, 47351, 96066, 83679, 205216,
    43556, 47012, 100523, 7463, 78739, 30828, 35957, 78670, 85530, 29645, 29733, 100463, 27319,
    53973, 41251, 403, 43825, 18549, 7380, 176264, 19084, 200108, 48213, 48194, 88921, 32916,
    71827, 33618, 8118, 172743, 7892, 246011, 176484, 8200, 48090, 18915, 246100, 47555, 160601,
    8270, 139791, 227051, 79050, 142142, 925, 24649, 109881, 105960, 71621, 7766, 113536, 132563,
    203664, 253794, 164367, 53811, 20253, 1134, 44108, 121870, 7712, 70746, 19119, 203708, 54781,
    26579, 149225, 88073, 28036, 180456, 134819, 194391, 69656, 48307, 54623, 69104, 199525,
    47792, 19481, 8291, 73729, 133207, 193995, 19695, 48231, 34063, 127186, 70926, 100900, 210568,
    155487, 34033, 106135, 203765, 43991, 135022, 161479, 45931, 56528, 56552, 216544, 254436,
    106658, 127752, 166134, 161575, 113840, 44199, 69798, 151946, 88994, 119988, 92962, 56997,
    101772, 58047, 86404, 77634, 100283, 155672, 71819, 1077, 24961, 120801, 45918, 206032,
    210602, 197606, 108547, 2350, 184076, 211976, 254454, 48731, 165460, 183992, 57799, 65800,
    84045, 50173, 215127, 205421, 220527, 216655, 159980, 173173, 232641, 163921, 109733, 122272,
    171534, 57036, 177160, 25467, 218428, 136220, 219087, 198338, 95398, 237277, 240808, 48855,
    211893, 135221, 24272, 25028, 74386, 182994, 151860, 184160, 129100, 45839, 127580, 55980,
    1781, 101466, 204665, 212556, 218367, 199843, 48623, 230997, 101036, 2331, 219535, 49206,
    182489, 156404, 199869, 49345, 89865, 102716, 21579, 125918, 65790, 94163, 198893, 162056,
    163846, 37998, 109717, 50208, 84843, 149628, 212225, 86089, 111410, 152122, 161671, 206815,
    212631, 77628, 136494, 215199, 142668, 96497, 235281, 28810, 70053, 203785, 98836, 43171,
    86567, 25645, 114864, 240938, 67260, 170211, 38325, 234063, 128259, 13705, 254470, 204484,
    155717, 141133, 254106, 244611, 223033, 254296, 14379, 142039, 243395, 133919, 71356, 254115,
    60243, 115731, 234145, 152916, 51112, 237078, 151538, 185458, 14875, 217386, 246801, 229583,
    233028, 243691, 103887, 246939, 164002, 213466, 155201, 147473, 126290, 52260, 61815, 124581,
    246216, 206166, 39882, 39897, 253889, 245233, 158810, 228754, 202829, 29389, 40390, 253930,
    210504, 202912, 243005, 250086, 204377, 203107, 254481, 17279, 117687, 186984, 254501, 63102,
    95724, 199931, 91779, 203263, 254361, 172471, 91901, 154290, 204198, 154311, 218233, 154338,
    94576, 197412, 254517, 228557, 41052, 209713, 254199]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [18325, 35, 27179, 107635, 88756, 43600, 212316, 35877, 29679, 100447, 74711, 87380, 26247,
    205343, 113720, 144914, 64490, 108262, 31390, 27861, 18796, 232911, 100793, 120544, 134430,
    99759, 19488, 107790, 54360, 198869, 64449, 41404, 109151, 19182, 211966, 118523, 49066,
    188831, 66523, 144536, 220455, 99256, 43955, 106118, 65424, 210893, 55429, 183404, 74062,
    21415, 188971, 44234, 162012, 126100, 25713, 253837, 13733, 5084, 196336, 254536, 254551,
    53304, 63128, 43017, 139561, 205916]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [18325, 18361, 132544, 107635, 42340, 23981, 42810, 78725, 142309, 64021, 64207, 212306, 74711,
    33510, 100447, 43600, 26247, 70708, 35974, 54831, 180223, 54360, 1228, 99743, 79120, 232911,
    24567, 48343, 231215, 128023, 142374, 134430, 159905, 189634, 68925, 94853, 68945, 198869,
    77033, 89018, 74862, 206250, 87317, 19614, 118523, 162012, 58070, 22248, 135250, 73598,
    100793, 144393, 41404, 210534, 55429, 172595, 127226, 188795, 56703, 242444, 176881, 89205,
    194433, 220498, 80131, 3482, 195550, 162273, 59408, 254574, 254408, 254536, 148611, 172580,
    42271, 175329, 205916, 76457]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [18325, 23913, 132544, 18361, 42340, 23981, 361, 78725, 88756, 18860, 74711, 205343, 87380,
    64021, 85560, 33510, 18796, 35972, 43600, 26247, 180223, 100447, 54360, 87317, 99759, 27861,
    188222, 119884, 232911, 100948, 128023, 142374, 43808, 206314, 54831, 77033, 74862, 36160,
    206250, 211966, 118523, 194408, 58070, 175905, 18578, 107786, 135250, 1228, 100695, 144393,
    106361, 64952, 134430, 109151, 183307, 164638, 195484, 254379, 172595, 127226, 183404, 188795,
    74062, 197497, 242444, 188971, 89169, 21491, 254581, 72206, 195550, 56455, 252230, 253837,
    254593, 254621, 175409, 81225, 164664, 233281, 73389, 254536, 53304, 254633, 139561]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [35, 107635, 18860, 78725, 33510, 248, 43600, 212316, 64021, 68925, 35877, 180223, 64113, 42810,
    26247, 18796, 189634, 18599, 99743, 113720, 85622, 211504, 8281, 200060, 107786, 183801,
    149154, 30800, 27465, 120544, 43747, 54672, 159905, 7605, 64904, 68945, 144393, 77033, 41404,
    68973, 30427, 65193, 106767, 114419, 200, 43955, 183289, 73598, 36441, 46842, 109151, 210893,
    172595, 127226, 74062, 206586, 118440, 206265, 89205, 169976, 50623, 203820, 194433, 209923,
    156967, 90079, 3482, 169726, 177138, 86420, 136844, 50905, 25713, 253837, 254264, 162273,
    191566, 186077, 134163, 249563, 34907, 205025, 42054, 16184, 254551, 148611, 63128, 73454,
    205916]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [35, 47222, 18361, 107635, 31127, 27197, 68819, 78804, 205216, 139761, 212316, 134770, 45446,
    180233, 35915, 64113, 88733, 203635, 18551, 47353, 7463, 42804, 35394, 29635, 200060, 35877,
    100564, 100463, 7346, 7380, 85531, 111873, 105940, 150233, 139715, 113472, 7605, 74680, 8490,
    200108, 150378, 665, 32916, 203805, 30427, 54653, 183801, 68973, 189486, 109151, 206337,
    164367, 47882, 88077, 24496, 189634, 64904, 118323, 47555, 206488, 206403, 204387, 8299,
    18860, 30800, 48029, 94130, 109491, 131383, 70760, 54672, 73598, 41404, 8893, 45488, 142142,
    194031, 19084, 43747, 83769, 65193, 36129, 26732, 44098, 100793, 120801, 10637, 65142, 254226,
    74422, 206586, 156966, 3482, 136844, 150518, 102652, 131764, 42849, 69578, 88901, 21184,
    34033, 183289, 48003, 48204, 924, 68945, 48343, 19394, 24413, 89018, 48307, 64947, 192671,
    184045, 9983, 48877, 227077, 21288, 109615, 211232, 252539, 205264, 223434, 109525, 1811,
    108547, 254462, 49224, 46026, 69798, 55772, 20096, 194433, 215127, 114419, 90079, 10342,
    86420, 44622, 102861, 22180, 96649, 77770, 26701, 156886, 1056, 20253, 8334, 71819, 77452,
    26709, 33563, 76256, 47047, 210893, 135645, 219508, 183628, 222197, 9067, 161512, 195577,
    206549, 19891, 55894, 189380, 3075, 187684, 55573, 74062, 1761, 20465, 165421, 2331, 111137,
    79446, 55709, 9664, 128757, 49151, 112880, 212410, 56221, 89205, 44232, 65701, 11934, 159944,
    49312, 96255, 203820, 21599, 12082, 65790, 65800, 220413, 74115, 50173, 254642, 56372, 57966,
    80078, 102236, 89986, 163921, 20756, 31941, 136003, 215199, 50466, 134594, 120121, 156908,
    50905, 3906, 34804, 97076, 240932, 76423, 223654, 254077, 254658, 182628, 226798, 227177,
    38307, 254680, 90806, 142978, 216387, 254701, 245847, 254711, 162273, 128259, 254106, 231343,
    205817, 223035, 137642, 142039, 88244, 220896, 213045, 196440, 86737, 214598, 185505, 217384,
    60703, 233028, 130462, 204005, 103887, 78651, 215371, 249557, 34907, 205025, 202577, 186299,
    254347, 208750, 229625, 193917, 112675, 29389, 40390, 175842, 159130, 202912, 138965, 209225,
    203107, 148492, 151366, 17399, 17439, 148611, 63128, 91779, 221820, 198122, 254331, 45390,
    125376, 23779, 221956, 254726, 254199, 35845, 205916, 76459]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [210829, 68777, 27179, 27200, 78676, 100436, 403, 117, 203653, 18436, 74037, 46920, 18937,
    252662, 111908, 113615, 30261, 180254, 48172, 181068, 8118, 7766, 134421, 106171, 200, 70882,
    113720, 28306, 43694, 7712, 1883, 253821, 219471, 57036, 177160, 237277, 107790, 54815,
    100976, 37975, 216544, 28362, 120829, 36551, 127580, 56647, 44079, 219535, 3224, 96201, 55341,
    86091, 42575, 126001, 75359, 89463, 149734, 102946, 34761, 231576, 28279, 204732, 170145,
    13259, 38325, 214527, 173301, 157840, 119603, 168218, 39815, 131012, 39897, 46362, 253947,
    53304, 154455]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [76148, 24018, 35440, 64021, 27200, 203653, 100510, 205929, 83679, 242242, 53789, 78725, 74704,
    53826, 18599, 77033, 71827, 248, 74037, 113615, 200, 69182, 70882, 27695, 176150, 48090,
    180456, 165460, 114771, 183257, 46091, 57626, 133207, 25028, 54815, 99743, 92613, 203765,
    76779, 223109, 42501, 28306, 70926, 100900, 43694, 7712, 33240, 154587, 84675, 172595, 128788,
    142607, 83852, 24593, 156933, 222432, 94163, 122272, 56997, 126001, 58047, 57036, 110897,
    95398, 155487, 90457, 204732, 38325, 254424, 236973, 119603, 253969, 95724, 154455]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [35440, 210829, 64021, 53973, 108, 27200, 403, 180223, 47012, 83679, 78725, 96066, 53826,
    100510, 227051, 30828, 18599, 71827, 99743, 182994, 71543, 54623, 46920, 27695, 48231, 107786,
    48090, 203765, 223109, 113720, 7766, 7712, 135022, 85723, 165460, 253821, 88994, 42478,
    162056, 56997, 58047, 57036, 77634, 38053, 231576, 100283, 155487, 73729, 19695, 25028, 54815,
    34063, 109881, 144393, 70926, 100900, 71621, 33240, 45918, 36513, 127580, 56647, 44079,
    199843, 219535, 49081, 24593, 156933, 222432, 94163, 86089, 87208, 122272, 101772, 177160,
    102946, 110897, 95398, 240808, 114864, 204732, 170145, 67265, 13259, 38325, 152916, 112441,
    76922, 219922, 246216, 16184, 39897, 253930, 210504, 254175, 253969, 95724]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [76148, 27179, 112809, 27200, 117, 180254, 203653, 100436, 205929, 64049, 63895, 18436, 54519,
    27255, 53973, 19576, 18937, 113615, 41390, 79138, 8341, 7766, 200, 69182, 74037, 70882, 48172,
    176150, 181068, 48090, 43694, 85723, 212349, 56278, 200625, 74704, 339, 99743, 92613, 8118,
    180456, 76779, 42501, 28306, 100976, 70926, 166363, 184162, 84675, 37975, 65531, 19918,
    169609, 216546, 28362, 36551, 222432, 87208, 4092, 168618, 56997, 126001, 58039, 75359, 77634,
    177160, 110897, 34761, 231576, 28279, 155487, 90457, 67292, 254424, 173301, 207839, 119603,
    254741, 194342, 161092, 154455, 254754]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [210829, 35451, 42359, 63839, 78320, 18375, 30307, 64042, 53811, 7380, 18436, 45766, 18860,
    30828, 149151, 24370, 18796, 43575, 100447, 43621, 176264, 200076, 78794, 85643, 360, 176233,
    24503, 188550, 29635, 85560, 23988, 204497, 41268, 74711, 204540, 134770, 43642, 24007, 18805,
    70731, 189140, 1271, 8198, 74386, 100948, 100793, 134819, 140016, 119901, 210872, 142374,
    246100, 187485, 160601, 113536, 109151, 8081, 36160, 206250, 64273, 46811, 27570, 182994,
    161271, 54370, 7768, 163706, 134430, 252829, 176484, 172743, 36185, 8617, 28069, 64656, 46521,
    27511, 135178, 47792, 19488, 41624, 112829, 200234, 151636, 121935, 108262, 144906, 19272,
    19674, 88843, 19625, 64707, 48855, 44108, 100695, 64449, 225979, 99759, 19119, 64785, 64490,
    212323, 231440, 1134, 73729, 71807, 7668, 106539, 194391, 106028, 55037, 46912, 19390, 65424,
    88560, 43999, 209797, 211859, 43816, 133209, 127186, 26430, 27695, 54360, 1298, 229726, 64904,
    25028, 92562, 107786, 128119, 44054, 9384, 54946, 113703, 79351, 192756, 184160, 254211,
    71016, 121982, 55957, 108547, 164609, 161583, 113840, 154734, 112936, 206777, 37673, 222174,
    135645, 28335, 181655, 69695, 131677, 65499, 45839, 233700, 121963, 247511, 1686, 211232,
    74062, 206566, 70934, 49844, 101466, 171456, 204665, 198307, 71043, 113367, 119738, 101036,
    9587, 21415, 140633, 209872, 27953, 177010, 9200, 24593, 48757, 25223, 165460, 106689, 198255,
    20088, 183369, 180585, 77628, 121007, 95245, 114809, 250141, 11485, 11747, 57571, 204400,
    1505, 45918, 164638, 135471, 142771, 101092, 156687, 176983, 128788, 27933, 1761, 48623,
    24765, 230997, 161971, 199070, 87218, 20017, 216572, 220178, 113246, 65798, 66523, 84045,
    28530, 114337, 120031, 254772, 122528, 169997, 168580, 92954, 71219, 154659, 113268, 152331,
    37237, 207008, 168398, 112256, 231054, 90019, 109733, 20819, 50438, 58667, 58061, 96497,
    176958, 145413, 21876, 252196, 247522, 108344, 182583, 142848, 140728, 24856, 24878, 149548,
    235540, 173447, 11548, 25467, 229870, 57438, 219857, 58758, 95330, 144536, 58806, 106477,
    108377, 67106, 11680, 21113, 145582, 95398, 125895, 114743, 151866, 19861, 72171, 34286,
    56048, 49028, 210642, 74750, 114060, 222516, 96657, 66503, 107850, 92837, 102692, 126881,
    95013, 216694, 206287, 75215, 12939, 50202, 114781, 66619, 216655, 212225, 31657, 86091,
    65309, 131630, 111410, 11240, 193693, 99038, 58634, 77600, 72576, 74537, 3652, 216713, 45883,
    95289, 99160, 102459, 109808, 11584, 57393, 220532, 133718, 84088, 26683, 198338, 84110,
    75273, 198503, 73719, 42705, 232935, 171541, 71113, 215201, 37965, 12841, 102659, 66177,
    129338, 140436, 214404, 36733, 141941, 109687, 195709, 212441, 87456, 149474, 84843, 56388,
    177054, 66791, 114098, 206901, 246352, 206832, 149732, 24908, 58833, 80718, 216842, 216848,
    252210, 85415, 85432, 115001, 151143, 67260, 216890, 170215, 216908, 254786, 97132, 13205,
    216938, 38092, 207204, 210712, 86622, 223822, 154940, 44869, 254804, 254820, 4543, 254832,
    38307, 250266, 13504, 254862, 254868, 150789, 191230, 254593, 77935, 196072, 254880, 217027,
    254910, 143014, 13705, 252299, 244804, 254914, 204809, 216209, 143045, 4817, 217049, 217059,
    217082, 244832, 254938, 251339, 252583, 254948, 97627, 59553, 143085, 217129, 201689, 217136,
    254972, 252324, 91162, 59836, 162490, 67510, 28997, 201744, 5007, 254979, 210137, 14291,
    123506, 172997, 238947, 115591, 238969, 70267, 38794, 254999, 152769]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [133919, 14415, 252994, 146621, 81398, 189465, 255016, 115648, 255031, 60243, 107150, 109278,
    152840, 255048, 217228, 192932, 175682, 51112, 207896, 108409, 51193, 251394, 238019, 60473,
    185428, 74600, 151538, 115871, 217285, 185458, 60532, 107231, 217311, 232547, 155980, 244966,
    60571, 255064, 248382, 158096, 224276, 189729, 222676, 255076, 210229, 217363, 189580, 217386,
    236137, 25866, 118816, 51480, 170937, 213186, 217404, 249352, 202230, 255102, 198580, 255108,
    217433, 226222, 255127, 15269, 61238, 190034, 236380, 198605, 15418, 84400, 255150, 202256,
    232018, 132399, 204024, 51813, 78216, 6118, 107994, 255156, 213397, 187886, 32241, 6177,
    51894, 174142, 255168, 168316, 253170, 15793, 147473, 116676, 217539, 39815, 192002, 217583,
    231371, 39882, 255198, 174254, 217609, 217625, 229514, 82612, 217638, 255212, 252509, 131055,
    208831, 217674, 179112, 16391, 255228, 251620, 6831, 131090, 111562, 147872, 202718, 104682,
    229185, 111856, 255233, 104717, 217715, 23251, 228045, 40169, 251684, 23314, 104918, 251740,
    62287, 255250, 62365, 131204, 138735, 186624, 255268, 33446, 216446, 138865, 159053, 138892,
    255283, 40414, 253930, 253947, 253959, 246022, 30783, 255306, 126822, 250086, 68345, 126493,
    163053, 167675, 217920, 62816, 203127, 255315, 253502, 86944, 35213, 192328, 171271, 190118,
    186925, 230749, 45269, 255343, 255356, 222082, 87034, 53304, 246249, 199931, 255367, 110783,
    108907, 174645, 98206, 167796, 87085, 243145, 255386, 63220, 150217, 95758, 105392, 117853,
    218064, 194673, 187143, 119055, 226475, 107579, 218133, 214112, 255402, 255422, 209556,
    139363, 244417, 252033, 255437, 255441, 144816, 172486, 26107, 218233, 255467, 218246, 171365,
    94576, 139483, 23756, 63612, 221909, 149049, 18123, 255476, 63674, 18183, 139561, 174841,
    253784]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [181195, 30, 63853, 32779, 68799, 105817, 27179, 27408, 88036, 85573, 118280, 85594, 36030, 285,
    134934, 165, 329, 7371, 43558, 29677, 205343, 85120, 42394, 53883, 296, 18449, 204517, 118295,
    105834, 63989, 100467, 63916, 125760, 210523, 141821, 74068, 92545, 142348, 169490, 111938,
    125745, 109021, 48213, 100716, 77075, 226633, 98647, 76997, 85712, 85624, 64358, 255495, 690,
    8985, 64371, 181412, 106300, 76187, 255506, 149259, 54891, 180380, 144267, 121800, 24617,
    107700, 100538, 121854, 70876, 69327, 163732, 100941, 8960, 27837, 28307, 106118, 1389, 8350,
    131374, 36237, 72408, 71813, 64778, 34136, 19284, 85141, 48633, 164858, 152222, 188290,
    176126, 57966, 135991, 12408, 86462, 229768, 211936, 135211, 1149, 1077, 89140, 1185, 27522,
    26709, 128053, 24648, 8744, 135303, 8016, 214319, 77026, 54578, 64406, 183623, 134539, 96184,
    165275, 206542, 211548, 2146, 211966, 119825, 223496, 101049, 107815, 36992, 206264, 182439,
    182489, 206004, 10279, 34324, 106435, 152123, 136002, 93950, 127801, 161814, 99104, 190309,
    44671, 12525, 66928, 212027, 66028, 247739, 68979, 42849, 77144, 36131, 26452, 24550, 19545,
    1249, 210905, 20325, 45931, 156361, 216765, 114583, 136321, 30894, 140509, 169609, 127217,
    190705, 3074, 206681, 108300, 101446, 118441, 223425, 250953, 218367, 49897, 211611, 10161,
    244749, 72039, 1932, 66419, 222417, 246121, 212411, 69420, 151957, 106260, 80629, 200614,
    98963, 100128, 156966, 2641, 95173, 21720, 34646, 122272, 211443, 90078, 89482, 50455, 37309,
    66807, 46157, 212249, 218351, 133267, 231502, 129065, 120073, 2923, 65988, 10506, 90241,
    121728, 84125, 71306, 100166, 170248, 38181, 70197, 146115, 4586, 175094, 235837, 220091,
    212921, 81023, 218553, 223998, 220808, 254621, 251362, 107965, 252635, 121166, 252360, 255530,
    255538, 126139, 14875, 133921, 204965, 255553, 252099, 252114, 173903, 61113, 178651, 61210,
    255581, 255588, 61286, 255607, 16121, 232827, 233434, 33145, 253218, 6568, 252487, 208720,
    219190, 107359, 230414, 252757, 133607, 198678, 143637, 237833, 219231, 160262, 220144,
    167396, 255618, 228754, 23346, 202819, 62422, 154065, 203164, 255637, 213950, 254188, 209372,
    219990, 23447, 17541, 249120, 107604, 221873, 159635, 40847, 255654]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [33840, 68819, 43085, 128596, 139745, 24070, 35937, 18485, 30413, 30261, 46784, 78719, 188575,
    53855, 43825, 748, 105933, 28087, 886, 194020, 47971, 222382, 236, 36038, 94593, 1960, 48074,
    33618, 171448, 8446, 68966, 199263, 206857, 50373, 164414, 181451, 18756, 106321, 28055,
    176414, 73599, 214296, 48047, 92497, 106361, 1418, 56596, 56106, 1843, 255675, 209990, 9162,
    206623, 44232, 183010, 49242, 169983, 102220, 173499, 80097, 112282, 101724, 122295, 175032,
    57036, 243178, 37477, 236924, 206068, 207030, 56455, 255691, 116037, 126223, 219418, 134732,
    255709, 119649, 252737, 255714, 163566, 174824]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [74660, 47232, 33969, 43825, 136, 128596, 29739, 26215, 47376, 78670, 180273, 78739, 214250,
    47427, 71827, 7528, 18735, 227051, 28055, 54499, 111898, 45783, 78903, 7660, 106514, 19695,
    33618, 48260, 88921, 100900, 7814, 68966, 7892, 222382, 48432, 172528, 255734, 128746, 112282,
    175032, 243178, 177160, 2892, 37477, 162097, 71286, 56455, 71648, 48231, 27541, 109127,
    106135, 48047, 203765, 69220, 32852, 107649, 44023, 78447, 154587, 255757, 161479, 112849,
    20396, 56596, 163875, 27948, 106677, 108472, 110964, 102220, 163921, 140289, 57036, 238507,
    236924, 145450, 218428, 66110, 173596, 191148, 255773, 252935, 91212, 238519, 219376, 246801,
    220100, 23236, 250768, 255789, 138416, 199427, 248733, 209307, 43402, 203385]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [33840, 111626, 74660, 33969, 128596, 35937, 47427, 30413, 78670, 111923, 105881, 180273, 18756,
    214250, 18735, 64952, 227051, 100485, 94593, 28087, 236, 36038, 78903, 48074, 33618, 8446,
    106361, 48432, 167986, 73811, 118584, 86530, 71648, 26287, 106321, 28055, 109127, 48260,
    73599, 214296, 48047, 203765, 100900, 1418, 199263, 7892, 112849, 20396, 106600, 101959,
    56596, 199843, 27948, 195803, 255675, 200592, 163921, 112282, 101724, 175032, 177160, 238507,
    236924, 56455, 66110, 219376, 246801, 126223, 220100, 134732, 255709, 255789, 255801, 163566]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [47232, 47261, 68819, 134873, 128596, 18485, 29739, 139745, 35937, 46784, 94593, 7660, 42446,
    27465, 105933, 28087, 64049, 24070, 1960, 171448, 176414, 88788, 222382, 199539, 236, 48074,
    88921, 73599, 199263, 7892, 9418, 109582, 172528, 57036, 177160, 218313, 106518, 109127,
    92497, 44023, 78447, 9353, 161479, 194228, 21337, 209990, 183010, 49236, 108472, 164313,
    169983, 110966, 49646, 101724, 122295, 102351, 37477, 206068, 145450, 210702, 207030, 164903,
    235781, 59375, 255773, 14115, 238866, 173292, 126223, 220100, 250768, 255789, 199427, 252737,
    127735, 199188, 163566]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30, 31127, 27189, 214866, 47232, 68799, 27179, 105817, 47279, 29679, 78739, 78670, 88036,
    18549, 47376, 41251, 205343, 96066, 7528, 88756, 83679, 100466, 53881, 401, 118295, 43825,
    232911, 100523, 29739, 53973, 43556, 63989, 68889, 1389, 125745, 32916, 8746, 48213, 113720,
    227051, 176414, 48090, 7712, 139987, 200143, 33618, 94336, 180428, 220230, 26247, 140000,
    176443, 113597, 76187, 169106, 71827, 106118, 925, 24649, 32852, 54196, 107649, 222382,
    218277, 70746, 255495, 54987, 255812, 182411, 206390, 19545, 64776, 150342, 7892, 19467, 8989,
    54781, 253794, 183719, 220008, 149229, 24272, 24390, 198869, 54578, 106361, 74962, 8781,
    54891, 45783, 33908, 183953, 188324, 19695, 48231, 43955, 26287, 27541, 106135, 931, 48047,
    203765, 31628, 56455, 1077, 34063, 88086, 100900, 7814, 131836, 218303, 254379, 113999, 79665,
    222879, 211966, 55591, 128746, 2323, 219535, 242444, 212580, 49236, 161584, 89311, 112274,
    10329, 140289, 175032, 243178, 114448, 71286, 136220, 34033, 211893, 36131, 85141, 75291,
    134539, 1599, 206542, 113960, 129100, 55491, 183404, 48432, 163875, 26644, 184082, 252846,
    37998, 50208, 111400, 173173, 232641, 86340, 163921, 122272, 57036, 177160, 10374, 11391,
    212249, 145833, 129065, 44671, 218313, 218428, 66110, 214483, 220455, 155672, 200906, 240808,
    100769, 71648, 28036, 19535, 24961, 125834, 54499, 47047, 21239, 154587, 36493, 216120, 36577,
    161479, 45931, 34446, 101301, 21288, 10768, 206053, 56100, 211976, 71902, 108472, 49975,
    69380, 194408, 80305, 2506, 200757, 102136, 205421, 37684, 220527, 114383, 110964, 37215,
    114418, 99070, 72518, 3462, 21784, 210613, 136824, 50455, 122349, 112296, 218400, 218351,
    157007, 2851, 2892, 58254, 238507, 29913, 44698, 161929, 110881, 244773, 80578, 44324, 90384,
    181339, 90640, 146055, 173596, 255825, 255855, 222555, 255773, 90837, 59399, 13733, 255858,
    177875, 218522, 255882, 173696, 219424, 252935, 218553, 223998, 81104, 242523, 254621, 91212,
    254106, 223033, 252635, 38861, 86757, 255893, 199666, 130358, 255919, 185572, 14875, 14882,
    246801, 202131, 233542, 210748, 214845, 255932, 73153, 61286, 67843, 233281, 39616, 76928,
    61446, 153511, 255946, 116557, 241565, 127143, 220100, 104525, 230414, 23236, 124765, 143643,
    239438, 228754, 144210, 202829, 253394, 224958, 198056, 141529, 148138, 62422, 255966, 254536,
    225024, 213760, 160446, 29481, 253507, 240522, 95724, 254631, 91779, 209362, 17541, 107563,
    236843, 203385, 159600, 252002, 40839, 255974]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [181195, 32779, 121800, 180273, 222, 100485, 118280, 35972, 33969, 64217, 18449, 26215, 165,
    85122, 139791, 134952, 64371, 18735, 28055, 88921, 183799, 206477, 31524, 296, 106514, 166298,
    85624, 107700, 131374, 183700, 111908, 163732, 55744, 92545, 106300, 128053, 100941, 69220,
    64952, 85712, 77075, 3138, 72408, 152123, 236, 1149, 193995, 1323, 28307, 94712, 98647,
    219509, 227076, 190705, 36556, 49897, 195803, 65698, 188290, 200614, 161646, 57967, 187587,
    135991, 136002, 106906, 12408, 99104, 37309, 90103, 190309, 84125, 100166, 170246, 70197,
    191148, 4622, 218953, 134091, 38666, 126139, 204965, 231839, 255581, 217564, 208720, 208885,
    124825, 205167]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [18325, 23981, 42340, 63853, 132544, 23913, 24957, 180273, 35957, 121800, 18767, 33969, 7463,
    18624, 189708, 222, 134952, 43600, 35972, 139791, 26215, 18494, 200204, 7777, 182977, 64503,
    142102, 105864, 27319, 88880, 78426, 134971, 43156, 64226, 1239, 64952, 222097, 7867, 33231,
    1781, 92643, 69798, 72206, 163964, 134906, 986, 106514, 43976, 180456, 77033, 43942, 69220,
    88799, 98647, 206509, 56552, 71875, 2224, 188795, 166134, 119126, 189011, 20525, 195803,
    65698, 183992, 21491, 200614, 58070, 128164, 2950, 155487, 155717, 81225, 173292, 229581,
    15400, 161184, 254039, 124825, 73389, 153692, 202912, 73413, 254517]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [18325, 63853, 42340, 32779, 132544, 23913, 85122, 180273, 31153, 107767, 33969, 118282, 18767,
    222, 18494, 35972, 139791, 63968, 43614, 1239, 26215, 28055, 200204, 43976, 26388, 27319,
    85823, 64406, 88799, 255986, 78426, 134971, 55744, 64371, 64217, 128053, 200273, 135303,
    69656, 64952, 7777, 7867, 33231, 107798, 92643, 72206, 256001, 216668, 986, 100941, 69220,
    19284, 28307, 19182, 46878, 56552, 101941, 190705, 195803, 10193, 65698, 21491, 3394, 135991,
    190309, 114714, 2950, 155717, 126139, 249365, 61208, 255581, 233269, 241550, 208720, 218971,
    219981, 76981]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [18321, 181195, 68819, 32779, 35957, 35972, 118280, 18449, 47351, 18494, 18767, 18624, 139791,
    7463, 88921, 211390, 211330, 64970, 374, 182977, 134952, 27319, 19284, 88799, 183700, 79156,
    64503, 106518, 200204, 100941, 69656, 8236, 98647, 210534, 55143, 92643, 69798, 243198, 89667,
    44716, 21068, 219087, 142142, 193995, 181105, 41414, 71875, 169611, 49897, 10193, 183992,
    200614, 256001, 207040, 38666, 155717, 173292, 204965, 256029, 255581, 15400, 245233, 208885,
    124825, 256040, 174801]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16, 27189, 214866, 32779, 74660, 105817, 68799, 210523, 88036, 7371, 78670, 78739, 26215,
    118282, 136, 285, 42394, 205343, 33969, 183191, 128596, 188222, 88756, 53883, 64217, 43556,
    100485, 18735, 100466, 180273, 31153, 63989, 85120, 118295, 43825, 236, 232911, 64371, 47427,
    63968, 181412, 142348, 166298, 175498, 131518, 255986, 71827, 206422, 163732, 92545, 135303,
    33231, 78426, 8781, 237221, 31524, 77075, 925, 64952, 176303, 206477, 54781, 125760, 107700,
    198869, 43685, 183799, 125745, 176443, 19198, 131523, 227051, 183907, 26709, 26287, 106118,
    28055, 8960, 100900, 85712, 54627, 255495, 180380, 220008, 94750, 68979, 54831, 54499, 32852,
    7814, 26247, 78953, 19095, 986, 77144, 7660, 19695, 1077, 33618, 100941, 48213, 54578, 106361,
    131374, 76187, 8800, 183953, 80286, 195484, 56455, 71648, 135245, 43955, 34063, 125834,
    106135, 8746, 48260, 112155, 214319, 48047, 28307, 7892, 134554, 211966, 101049, 206264,
    106677, 111400, 152123, 112282, 175032, 190309, 219833, 44671, 71286, 78903, 48333, 48231,
    19531, 26452, 24550, 128053, 8016, 203765, 1323, 64406, 69220, 64358, 154587, 134539, 46878,
    96184, 165279, 216765, 30894, 227076, 48432, 190705, 48949, 56596, 3138, 128746, 56640,
    127750, 48633, 164858, 195803, 127242, 246121, 20614, 182489, 72408, 188290, 106260, 200614,
    57914, 173173, 57967, 73811, 163921, 34646, 187587, 135991, 140289, 243178, 44633, 177160,
    12408, 99104, 37309, 2892, 58254, 129065, 219403, 229768, 84125, 66110, 72790, 65375, 240808,
    1149, 34033, 211893, 36131, 109127, 33304, 85141, 85954, 20325, 216120, 36577, 128937, 255757,
    45931, 156363, 36601, 211417, 211548, 140509, 20396, 101959, 9471, 21288, 28362, 36556,
    118441, 163875, 41486, 108543, 199843, 27948, 49897, 56100, 10161, 10193, 66419, 222417,
    256061, 200592, 206004, 106731, 65698, 108472, 49975, 2510, 50665, 184335, 50208, 80023,
    256077, 161646, 114397, 154678, 110964, 95104, 102816, 161671, 156784, 114418, 232641, 21720,
    122272, 90078, 210613, 2678, 161814, 50455, 229742, 58147, 72667, 21914, 212249, 156820,
    172927, 37424, 2923, 236924, 21954, 86462, 12527, 218428, 161929, 110881, 28869, 99882, 80578,
    44324, 131756, 94494, 90384, 181339, 89792, 128669, 170248, 90701, 38181, 70197, 216986,
    90738, 173596, 255855, 136894, 255773, 256082, 244106, 227238, 212882, 256107, 166795, 137205,
    134091, 72959, 177875, 218522, 177903, 173696, 219438, 217102, 218553, 81104, 254621, 251362,
    91212, 81182, 254106, 238527, 171629, 256123, 199664, 126139, 241407, 14875, 14882, 246801,
    205549, 218693, 233542, 252099, 73153, 178651, 241464, 61286, 233269, 167189, 255946, 116557,
    217564, 127143, 220100, 107359, 104517, 230414, 110568, 202829, 253394, 16814, 141529, 148138,
    62422, 245369, 16927, 52783, 225022, 209307, 255801, 17541, 256129, 203385, 182822, 166267,
    159635, 222327]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [33840, 181195, 26162, 111626, 107767, 165, 329, 105834, 18756, 74068, 27179, 134934, 160562,
    27408, 30570, 36030, 296, 42849, 111652, 85624, 70876, 180552, 18449, 36038, 27522, 64776,
    1418, 100538, 111938, 176126, 212027, 89140, 106321, 8446, 200273, 27837, 183404, 101446,
    166134, 107815, 72039, 36992, 100128, 156966, 72518, 120073, 86530, 255530, 61113, 61210,
    6568, 134732, 255709, 209372, 91986, 113301, 221873]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [18321, 42340, 26162, 63853, 132544, 27179, 31127, 18549, 139883, 107767, 18536, 41251, 43614,
    27319, 26388, 19633, 253794, 83679, 7528, 100523, 35972, 68889, 296, 53973, 64776, 139791,
    47376, 180428, 47595, 200273, 100883, 7777, 107798, 26644, 3394, 57036, 200906, 94336, 48090,
    24390, 200143, 107649, 56552, 180556, 183404, 101446, 21491, 69380, 58070, 10374, 136220,
    2950, 59399, 220092, 252935, 61208, 219981, 43402, 209372, 113301]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [18321, 26162, 63853, 132544, 111626, 165, 41280, 139883, 105834, 107767, 100523, 41251, 43614,
    19633, 253794, 47376, 18756, 74068, 53973, 26388, 121800, 35972, 48090, 111652, 18549, 89140,
    180428, 8350, 47595, 107798, 212266, 24649, 200273, 27837, 30570, 162097, 200906, 83679,
    140409, 8446, 85823, 94336, 164807, 1522, 56554, 180556, 183404, 206053, 166134, 21491, 69380,
    176126, 58070, 44674, 86530, 66128, 41581, 59399, 175145, 61208, 255709, 151306, 113301,
    76981, 221873]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [181195, 63853, 27179, 165, 329, 18549, 105834, 83679, 29739, 41251, 27408, 19633, 7712, 47376,
    296, 36237, 100636, 111938, 255812, 37998, 83888, 18449, 121800, 27541, 64776, 180428, 27837,
    94712, 85624, 107649, 19467, 31628, 160675, 140585, 176126, 162097, 94336, 24649, 1249, 44023,
    21239, 161479, 94149, 76536, 2146, 34446, 183404, 101446, 206053, 107815, 72039, 37684,
    114383, 72518, 136002, 3462, 108664, 57036, 127801, 65988, 140845, 100166, 256155, 255825,
    222555, 4586, 38325, 191148, 59399, 252935, 204965, 214845, 137962, 61210, 253218, 43402,
    209372]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [181195, 68819, 27179, 47232, 78670, 43556, 118280, 71512, 42394, 18649, 35877, 18449, 92411,
    85594, 7528, 205343, 180254, 64113, 165, 204517, 64295, 64163, 63989, 29739, 27293, 30282,
    7563, 296, 403, 53883, 53921, 182411, 142348, 109021, 106300, 665, 227051, 26579, 100941,
    1389, 7938, 125745, 119272, 176414, 251089, 176311, 206460, 19467, 35394, 98647, 24666,
    111908, 94336, 183700, 111898, 85624, 144914, 206016, 18840, 1960, 106518, 88921, 1249,
    113720, 19284, 54196, 8989, 48172, 54814, 92497, 7892, 222382, 69327, 64406, 100976, 70746,
    54539, 45783, 71127, 64895, 27709, 19545, 54499, 54623, 55143, 211966, 172532, 135991, 111448,
    135211, 7660, 48231, 24272, 33304, 88086, 20325, 134539, 1599, 34446, 2323, 219535, 21394,
    152222, 212410, 49975, 176126, 155522, 89942, 57966, 12334, 212249, 75242, 233755, 88901,
    36131, 1185, 109126, 8236, 85141, 47047, 44023, 219494, 83961, 36577, 96184, 161479, 45931,
    156361, 211419, 129100, 113999, 20372, 79665, 194228, 140509, 20396, 206669, 223496, 163875,
    206059, 48633, 2350, 211611, 10193, 203750, 56221, 204713, 206004, 49236, 188290, 69420,
    200614, 106435, 50598, 119988, 77540, 125878, 12152, 37684, 110966, 86340, 95181, 135955,
    122272, 136002, 57036, 177160, 243198, 2851, 2892, 65988, 21954, 145450, 86469, 218313,
    211936, 21068, 207040, 71648, 19535, 26452, 219509, 155332, 113934, 160675, 101281, 11863,
    55491, 77316, 190673, 36649, 101301, 169609, 190705, 3074, 206681, 127460, 69721, 10094,
    10103, 250953, 212552, 34298, 49897, 77510, 36928, 92591, 108189, 69380, 80629, 122096,
    219047, 49345, 49370, 96260, 94356, 102136, 50665, 184335, 149628, 200806, 161646, 156966,
    2641, 3462, 21784, 106906, 93959, 99097, 173504, 38028, 72667, 157007, 231540, 99763, 169856,
    226029, 140845, 161929, 84125, 235621, 71306, 207116, 251159, 251184, 100166, 170246, 90640,
    243107, 207276, 255855, 170378, 38325, 59305, 191148, 4622, 59375, 136937, 251248, 90837,
    212873, 252283, 256163, 252615, 157487, 134091, 251303, 4927, 59510, 250455, 250467, 252935,
    14115, 238866, 223998, 220808, 254621, 230026, 60190, 219571, 51015, 201979, 256183, 107965,
    252635, 252360, 126139, 173292, 205526, 219376, 252392, 204965, 210748, 103456, 175594,
    173903, 256197, 73153, 143277, 256211, 255581, 120306, 52021, 15693, 204998, 29218, 216423,
    238463, 253218, 220100, 252487, 208720, 253889, 254022, 250768, 255789, 138416, 208885, 16549,
    124825, 199427, 205593, 239438, 245268, 126987, 104891, 127735, 16711, 16800, 62422, 228116,
    248733, 209225, 253507, 240522, 160455, 98173, 43402, 63128, 209372, 172460, 43459, 198407,
    205174, 209446, 107561, 203385, 174801, 139228, 256237, 139391]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [30, 32779, 105817, 68799, 47261, 29677, 134873, 134934, 287, 88036, 36030, 63916, 141821,
    118295, 85120, 45446, 105834, 181412, 77052, 64371, 48213, 151052, 144267, 30352, 183801,
    199263, 111938, 105933, 71827, 54891, 46784, 47584, 209785, 71927, 149259, 169490, 70876,
    106337, 34136, 76997, 27465, 100716, 76187, 77075, 163734, 125760, 107700, 8744, 28307,
    164858, 100564, 100467, 71813, 89140, 106118, 128053, 77026, 85712, 64358, 165275, 140585,
    246121, 85880, 169983, 50455, 12408, 97020, 199625, 43849, 70900, 34033, 27522, 109859,
    171448, 24648, 1418, 131374, 78447, 66254, 183623, 41414, 136321, 161958, 127217, 108300,
    21337, 223425, 101490, 209990, 66419, 36992, 183010, 164313, 96347, 211985, 102250, 4039,
    182545, 49646, 93950, 127801, 99104, 37309, 12477, 231502, 207030, 247739, 229768, 244796,
    123123, 207493, 60370, 121166, 256250, 14875, 246801, 233544, 178651, 153182, 126223, 137962,
    121465, 255588, 61286, 232827, 233434, 230414, 255618, 208940, 228754, 124929, 202819, 62899,
    213950, 63058, 17541, 236843, 203416, 252002, 148859, 40886, 163566]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [30, 203620, 27189, 32779, 105817, 18624, 78739, 68799, 83679, 134952, 7463, 47279, 18549,
    18767, 43825, 47427, 18494, 41318, 154498, 48213, 210534, 64503, 151052, 95981, 30352, 32916,
    41404, 70876, 33908, 8746, 183801, 71827, 182977, 33618, 34063, 925, 106135, 24649, 135022,
    113597, 211390, 211330, 149229, 24390, 74962, 7712, 140000, 89667, 200204, 931, 181105, 7814,
    27465, 150342, 76187, 48432, 255734, 211976, 232641, 163921, 243178, 114448, 44716, 43171,
    100466, 78903, 211893, 1077, 43955, 109859, 106118, 27541, 203765, 21239, 71875, 200524,
    24782, 184082, 56203, 85880, 65264, 194408, 151946, 173173, 210613, 77634, 50455, 109755,
    218400, 218351, 2923, 167976, 218428, 222555, 173696, 219424, 256257, 256285, 256292, 91212,
    253871, 130358, 243539, 14875, 246801, 202131, 230414, 228754, 256040, 202829, 168832, 209307,
    205611, 254631, 91779, 17541, 236843, 256319, 209632]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [30, 27189, 32779, 105817, 68799, 29677, 78739, 83679, 18549, 285, 36030, 88036, 47427, 43825,
    118295, 85120, 64217, 181412, 48213, 19633, 64371, 183801, 71827, 77075, 180428, 7712, 54891,
    136, 125760, 33618, 34063, 128053, 85712, 107649, 64358, 46826, 55744, 107700, 106135, 8746,
    24390, 28307, 7814, 163732, 183953, 254379, 140289, 34033, 43955, 106118, 27541, 925, 931,
    48047, 69220, 131374, 76187, 227076, 48432, 255734, 128746, 140585, 246121, 102220, 163921,
    34646, 243178, 114448, 56455, 100467, 78903, 19695, 1077, 26709, 24649, 203765, 106361,
    255495, 255812, 78447, 21239, 154587, 183623, 136321, 2146, 55486, 209990, 36992, 72408,
    50208, 114383, 161671, 90078, 127801, 50455, 12408, 99104, 37309, 218343, 190309, 129065,
    44698, 162097, 66028, 247739, 70197, 173596, 255825, 222555, 218522, 173696, 219424, 218553,
    256292, 91212, 238527, 5256, 121166, 256250, 185514, 14875, 246801, 178651, 153182, 137962,
    61210, 61286, 104409, 107359, 230414, 23236, 219823, 220144, 228754, 110568, 124929, 202829,
    253394, 224958, 209307, 63058, 254631, 91779, 17541, 236843, 203407, 252002, 256322]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [47279, 18549, 85570, 134952, 83679, 134894, 7463, 24956, 36030, 70708, 176203, 70659, 18767,
    18953, 41318, 45446, 154498, 68857, 30352, 48213, 63916, 54237, 210534, 252517, 151052,
    200268, 71827, 144267, 95981, 199263, 139813, 149259, 70876, 46784, 108096, 19764, 211390,
    24070, 106337, 24648, 183801, 64358, 8376, 142387, 200060, 42849, 171448, 107700, 24390,
    181105, 47584, 27465, 211330, 36593, 209923, 89667, 100467, 78903, 71813, 48003, 27541,
    200204, 931, 134498, 139842, 78447, 131843, 252539, 235259, 119126, 120614, 85880, 169983,
    127760, 96347, 180610, 57264, 207030, 43849, 1056, 19695, 26709, 109859, 180430, 48343, 1990,
    21239, 183623, 41414, 69706, 127217, 200524, 66402, 121998, 36992, 10252, 183010, 212419,
    155622, 188831, 203812, 209891, 122501, 42575, 182545, 49646, 90079, 75359, 210613, 127801,
    109755, 37309, 37413, 167976, 162114, 252230, 223665, 212756, 99368, 183208, 13637, 220682,
    90907, 72958, 81023, 175126, 252350, 14875, 86836, 178651, 137962, 121465, 235085, 15400,
    82247, 256349, 133553, 219821, 124929, 202819, 256359, 253541, 209307, 214014, 254631, 17541,
    73472, 252002, 159634, 225276]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [35, 210829, 27179, 68777, 74659, 27200, 35877, 46784, 35394, 78676, 111873, 18436, 78719,
    24070, 150233, 64046, 45766, 47376, 64113, 30282, 85531, 181423, 41318, 95981, 45446, 24956,
    200060, 64095, 204497, 100564, 53881, 188550, 375, 18805, 329, 29739, 36129, 181068, 33647,
    100976, 64947, 109151, 33224, 134971, 32944, 27465, 7766, 189486, 252662, 200089, 43694,
    43794, 78939, 183801, 68973, 537, 83757, 47694, 108096, 256369, 111908, 128004, 64556, 7968,
    151636, 176337, 54237, 71927, 194697, 19467, 206403, 180381, 31523, 252517, 64904, 54627,
    70760, 78981, 88077, 1134, 78903, 200204, 1249, 204387, 106171, 212323, 79170, 72119, 144122,
    8334, 8118, 88086, 8376, 92624, 26709, 30800, 216046, 70776, 88560, 54814, 924, 206460,
    119272, 156592, 48172, 31169, 42849, 70900, 64756, 69578, 34030, 27709, 54290, 100793, 1616,
    127460, 187684, 226012, 165498, 156655, 152391, 164835, 56106, 20549, 254462, 45844, 122126,
    210893, 1489, 36489, 128895, 200474, 10637, 44361, 55409, 94786, 216758, 220055, 24734,
    155332, 65142, 200404, 20372, 212543, 125845, 10690, 145034, 9981, 48877, 101301, 120829,
    55957, 200524, 166341, 83983, 223496, 180479, 223434, 235259, 56647, 101490, 2350, 9177,
    49134, 256398, 55709, 120614, 85880, 182441, 142615, 151823, 109683, 156766, 65701, 183354,
    55772, 165450, 212419, 50032, 84824, 109415, 92896, 106820, 11038, 114335, 11155, 212239,
    131630, 2628, 30955, 210613, 177160, 90210, 57264, 89667, 37549, 79329, 78447, 145015, 142458,
    156628, 66287, 156687, 200918, 10002, 216546, 28362, 206566, 49840, 10103, 42869, 111331,
    2331, 33664, 211611, 256411, 1883, 113767, 10252, 48731, 55305, 135903, 48757, 212410, 56221,
    89205, 253821, 183010, 92577, 151973, 75147, 212595, 79859, 126881, 212441, 203820, 79514,
    12092, 129154, 206273, 205972, 168980, 212614, 156435, 210678, 89348, 232650, 42575, 44556,
    204624, 99070, 20764, 135977, 212645, 20823, 21784, 90079, 229740, 50863, 38028, 129050,
    188846, 151100, 134448, 102865, 4239, 131733, 149734, 102946, 231576, 145521, 46201, 25635,
    114743, 32970, 106623, 36551, 1781, 48998, 189187, 212563, 79503, 109964, 50598, 56278, 96255,
    12045, 92869, 233624, 145180, 204325, 200757, 200775, 152289, 31657, 71219, 195621, 209923,
    80435, 77600, 75359, 132674, 86420, 212671, 164414, 24824, 109772, 206901, 42924, 110881,
    102554, 12702, 85049, 134594, 42937, 77754, 50494, 11680, 80581, 28279, 12782, 37965, 126100,
    136744, 140937, 57569, 57593, 136313, 108490, 212556, 56326, 2506, 96393, 72507, 90023, 99104,
    169856, 109799, 66130, 29929, 122709, 3951, 256426, 201109, 207151, 170145, 212730, 212736,
    181800, 166594, 205452, 212773, 212796, 212810, 80848, 205666, 256444, 235687, 129654, 157200,
    256456, 162238, 252568, 256472, 229872, 75520, 136894, 254868, 214941, 175094, 212860, 256493,
    13637, 192911, 210732, 170460, 212902, 13705, 212921, 256507, 244135, 244158, 216209, 229960,
    223880, 207418, 72958, 251311, 162409, 91050, 115480, 59510, 95503, 59900, 201764, 254248,
    5008, 146483, 256513, 129985, 213011, 123514, 123523, 84300, 146555, 205844, 256540, 130046,
    14415, 256554, 256574, 256590, 252350, 181944, 256598, 107166, 78048, 123703, 152844, 203953,
    231659, 115731, 256608, 194123, 146765, 60370, 201971, 213045, 215239, 213078, 51271, 115872,
    39036, 220955, 76923, 73927, 213123, 229684, 121203, 204954, 252392, 233544, 219959, 256632,
    119792, 256643, 213216, 231096, 256667, 256674]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [213258, 5843, 60945, 236272, 231883, 247763, 256702, 213277, 144623, 256715, 202270, 67857,
    116502, 208376, 213333, 119603, 31030, 256721, 213359, 256740, 107994, 213391, 224647, 229394,
    213397, 130801, 227719, 32241, 208460, 147355, 156088, 256766, 194564, 104159, 216423, 124483,
    52167, 205018, 104164, 162694, 215422, 213491, 124534, 68001, 73299, 187889, 221464, 256776,
    168218, 211734, 213590, 230382, 6439, 130961, 39815, 229596, 32351, 256788, 16205, 238463,
    6568, 107339, 6628, 249658, 82600, 52469, 158792, 237758, 193917, 82677, 128437, 52598, 45221,
    205040, 224808, 256808, 39996, 40047, 6883, 253910, 62040, 213661, 208874, 147949, 256823,
    253329, 251079, 213672, 230554, 62437, 256843, 117303, 213690, 156134, 105042, 256855, 16927,
    40439, 256865, 213743, 159130, 127476, 138965, 213760, 168788, 85399, 125182, 94232, 256892,
    62654, 205304, 186846, 97946, 162996, 213807, 62707, 179376, 256907, 256917, 62810, 199210,
    84520, 203125, 35185, 213888, 253541, 256932, 213951, 256958, 53207, 91707, 100214, 213990,
    214000, 53304, 148611, 125297, 159409, 172473, 203312, 219659, 107561, 229239, 203416, 42219,
    255714, 214112, 214140, 256961, 164598, 149008, 87128, 92311, 173314, 203542, 154455, 240061,
    144031, 118210, 214207, 214237, 256990]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [32763, 3, 181195, 23899, 53761, 47261, 47232, 134873, 26133, 18449, 63878, 203635, 41207,
    35926, 23988, 100436, 210524, 64049, 30261, 204517, 78354, 150251, 42444, 182411, 88017, 403,
    193391, 210848, 200268, 18953, 27408, 210835, 210879, 92411, 71504, 63966, 29645, 24007,
    46490, 199263, 79078, 188270, 150366, 206489, 35477, 100554, 149259, 108257, 296, 120573,
    70731, 79138, 8448, 92497, 46842, 135154, 71786, 66230, 206695, 54399, 106518, 46920, 1971,
    1096, 27522, 199831, 176157, 109126, 88921, 113665, 44117, 131853, 211008, 55882, 49897, 9200,
    50665, 46106, 73734, 64747, 7660, 106296, 24992, 89140, 107790, 85213, 94321, 88462, 140442,
    2019, 184162, 135439, 113934, 36611, 183981, 176805, 36928, 155622, 219047, 56808, 173197,
    129143, 127116, 211072, 127760, 34510, 155641, 12152, 44441, 87203, 200625, 95158, 34661,
    168618, 31669, 215162, 3499, 121007, 89463, 58699, 172001, 57114, 72667, 2843, 156820, 106970,
    101835, 114476, 107927, 207097, 226070, 157131, 166671, 87819, 4492, 216387, 59375, 257000,
    41945, 164422, 25738, 123138, 219704, 215386, 155180, 133544, 257023, 6270, 252403, 175751,
    61648, 215018, 45108, 246994, 107311, 257029, 158783, 257050, 213612, 175806]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [88334, 63818, 117, 100484, 68819, 360, 131354, 139720, 107688, 249, 47700, 18471, 53811, 43596,
    172721, 211381, 70965, 107700, 54042, 113615, 190406, 78820, 189140, 1281, 192737, 77195,
    66254, 189454, 206713, 12011, 3298, 200806, 102768, 154788, 4051, 110864, 97204, 223794,
    257058, 234619, 247156]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [117, 100484, 68819, 47353, 131354, 200, 150378, 30427, 160642, 31391, 215462, 120544, 43596,
    64167, 78820, 88901, 1281, 113615, 64481, 200463, 156361, 214325, 7674, 48851, 76256, 44023,
    189454, 194264, 205786, 200806, 65895, 135955, 86405, 41735, 121039, 161851, 31696, 37876,
    114488, 86691, 184871, 215580, 166802, 202553, 247078, 234619, 237143]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [63818, 100484, 68819, 42394, 360, 19054, 139720, 200, 249, 197447, 47700, 120544, 172721,
    176964, 1281, 107700, 1323, 113615, 44013, 200463, 189140, 48851, 27695, 27550, 77026, 76256,
    44023, 135645, 77195, 66254, 189454, 12011, 200806, 65309, 193693, 136467, 4051, 49613,
    110864, 114488, 13366, 166802, 257073, 234619, 237143]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [88334, 117, 100484, 68819, 131354, 200, 139720, 188536, 30427, 249, 43596, 215462, 120544,
    160642, 18471, 35937, 1281, 107700, 113615, 66254, 216134, 44061, 214325, 64167, 78820, 7674,
    168497, 64481, 44023, 200463, 77195, 131651, 189410, 189454, 194264, 3298, 154788, 86405,
    41735, 37876, 114488, 122820, 223794, 86691, 184871, 215580, 247078, 234619, 247156, 237143]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [32763, 203620, 18361, 18375, 47279, 7315, 45666, 105837, 7346, 63989, 136, 18551, 203635,
    212316, 27216, 18494, 100463, 117, 214250, 63878, 47353, 180231, 182411, 180254, 200, 96066,
    176241, 30261, 100436, 189708, 112809, 139761, 42804, 203653, 144882, 150378, 206354, 18953,
    205929, 45633, 24496, 64295, 200143, 257090, 209837, 106084, 36388, 151052, 200346, 71512,
    105940, 85641, 48029, 211330, 160642, 64970, 29635, 100554, 113597, 35493, 160614, 19272,
    53921, 74037, 181105, 30427, 83771, 204549, 8299, 64167, 193423, 135154, 8577, 108547, 88901,
    89140, 54944, 26285, 206390, 84991, 26732, 73598, 94321, 28306, 74962, 113615, 120801, 111137,
    2394, 204613, 28151, 219471, 184593, 67136, 1271, 7674, 21184, 24961, 48003, 64776, 34143,
    79138, 135296, 192653, 43942, 41404, 46842, 151061, 218321, 165946, 184162, 131651, 183981,
    189454, 119750, 119126, 107808, 135849, 197528, 44232, 174938, 33210, 20733, 207082, 46106,
    212203, 126507, 77678, 240797, 131764, 71648, 100872, 48333, 106296, 48851, 88880, 953, 48343,
    76779, 8236, 87187, 41631, 76256, 215737, 200463, 211008, 71867, 219508, 183628, 166363,
    76236, 37975, 214404, 200707, 257117, 200594, 69796, 212349, 79313, 20096, 155622, 133766,
    66560, 29896, 184331, 57884, 12956, 129231, 50256, 156966, 219300, 102236, 135955, 122148,
    114612, 168618, 31669, 126001, 177138, 74537, 238231, 121039, 37309, 57114, 31696, 37876,
    257133, 99133, 145833, 3699, 114666, 66863, 90374, 77768, 87759, 121597, 156908, 4282, 21167,
    35744, 216387, 184900, 207360, 143012, 90932, 253843, 215580, 229985, 201744, 95572, 173301,
    29012, 115620, 157840, 46287, 225612, 162712, 202566, 164769, 131012, 233502, 229514, 168752,
    253235, 104554, 141436, 117066, 253272, 107382, 40113, 40149, 40390, 228170, 125080, 213862,
    62816, 231183, 257140, 240522, 253520, 168175, 148492, 17306, 83183, 187025, 63128, 91775,
    198122, 254331, 257162, 125369, 17506, 45390, 53424, 23462, 117926, 192506, 118173, 83605,
    18183, 254199]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [181195, 23899, 68819, 108081, 43596, 23988, 43537, 78820, 18449, 41207, 24359, 27293, 70659,
    204517, 193391, 35477, 63966, 200098, 199263, 43925, 227040, 748, 78354, 54399, 77139, 107790,
    85213, 226633, 190577, 88977, 250144, 25330, 49616, 86405, 88017, 36112, 46920, 24229, 171449,
    8682, 56048, 49975, 49262, 230932, 21579, 50665, 209915, 161646, 96797, 87203, 49646, 72667,
    101835, 114488, 252210, 122826, 184871, 164422, 252403, 237721, 198808, 227964, 197998,
    107467, 108039, 252002]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [76148, 47222, 31127, 107635, 47232, 68889, 69536, 78820, 27197, 27255, 18767, 200098, 19576,
    68819, 134539, 18840, 171449, 48204, 94336, 79219, 43164, 36577, 129079, 254226, 49224,
    108189, 135932, 86246, 200625, 4092, 97076, 142978, 245847, 254106, 203107, 186904, 257182,
    230758]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [47222, 47232, 107635, 68889, 27197, 68819, 27255, 18449, 24157, 204517, 18767, 206337, 7528,
    8364, 113633, 107790, 48204, 94336, 54499, 200108, 43747, 134539, 184045, 49616, 99097, 46920,
    24229, 54022, 113720, 206489, 43164, 36577, 129079, 21415, 49224, 108189, 69380, 135932,
    50059, 50665, 86246, 209915, 3385, 13259, 142978, 191194, 15948, 237721, 252477, 253218,
    168742, 83086, 203107, 203526]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [76148, 47220, 181195, 23899, 107635, 43537, 78820, 27255, 69536, 169078, 78354, 18767, 53761,
    200098, 27197, 41207, 88977, 25330, 18840, 27408, 77139, 171449, 108189, 86246, 200625, 4092,
    49616, 252210, 142978, 203107, 186904, 257182]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [32763, 193368, 18375, 47279, 47232, 68819, 18449, 7528, 180254, 23988, 182411, 70659, 63968,
    29645, 53921, 212316, 403, 296, 36030, 31391, 35477, 85641, 88017, 120573, 204517, 71512,
    144886, 200344, 109021, 8106, 79078, 200268, 149259, 206489, 205775, 209837, 64295, 199263,
    176443, 54259, 190424, 151052, 19535, 131405, 24666, 19272, 8577, 18953, 506, 118308, 107790,
    120544, 590, 43126, 88901, 46920, 48003, 109126, 182994, 48343, 181105, 92497, 200117, 69594,
    24550, 88921, 113720, 76256, 120809, 21415, 135933, 70731, 1960, 106300, 48855, 206390, 43999,
    19284, 55882, 111137, 46613, 204713, 69420, 80629, 161646, 121007, 72576, 99097, 43849, 71648,
    106518, 204400, 24229, 200463, 211008, 71867, 1599, 55429, 163754, 113999, 79665, 37975,
    163875, 189454, 49897, 119126, 77510, 49154, 182487, 49975, 122100, 174938, 127760, 125878,
    50665, 12956, 50256, 193693, 216202, 182545, 49616, 122295, 214359, 102861, 110864, 216099,
    157007, 2843, 101835, 89644, 57216, 35724, 67136, 209981, 65375, 109859, 953, 135645, 218321,
    36577, 113934, 206059, 56048, 36928, 227132, 9200, 197528, 200614, 155622, 129143, 127116,
    249782, 94356, 12104, 84045, 122515, 109058, 57884, 12152, 166110, 200806, 209915, 100264,
    65895, 93913, 251108, 156966, 135955, 77584, 140267, 36754, 114612, 49646, 136002, 89463,
    238231, 122321, 121039, 161851, 57114, 72667, 145833, 109783, 96649, 46166, 67106, 257188,
    120121, 152363, 144370, 232935, 214921, 98866, 257201, 207097, 129532, 67265, 13259, 97179,
    94200, 166671, 87819, 223822, 201254, 257229, 166714, 67359, 90806, 38325, 59375, 136937,
    191194, 257234, 201424, 175385, 253843, 204809, 215580, 166802, 4927, 252583, 250467, 252304,
    202330, 165773, 29218, 116676, 6270, 215018, 202566, 52324, 237721, 257257, 257029, 257050,
    133553, 233502, 192032, 39915, 253235, 227978, 117058, 237143, 254039, 40113, 232353, 211178,
    46362, 253959, 202937, 257266, 83086, 167667, 62816, 148492, 187025, 141566, 167777, 91775,
    172460, 107467, 108039, 53388, 45390, 125513, 209446, 73472, 252002, 118173, 18183]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 181195, 53761, 23899, 203635, 26133, 64049, 41207, 35926, 150251, 193391, 360, 47261,
    210835, 134873, 18616, 92411, 210848, 42394, 63966, 47700, 113536, 100554, 188270, 42444,
    66230, 206695, 27522, 8441, 176157, 79138, 8448, 77026, 46842, 172721, 135154, 44013, 88942,
    131843, 77195, 46106, 27695, 89140, 54006, 107700, 85213, 19084, 113665, 71786, 66254, 183623,
    219047, 211072, 66560, 204340, 44441, 65309, 3385, 168618, 3499, 58061, 252196, 156820,
    207116, 13446, 245838, 216387, 41945, 215386, 252403, 45108, 252477, 187986]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [47222, 203620, 7315, 180231, 47261, 47353, 43573, 63989, 18494, 45666, 85594, 18616, 74037,
    7346, 24496, 100436, 63878, 134770, 222380, 150378, 134421, 113633, 8299, 200, 105940, 24157,
    18767, 200108, 113615, 83771, 189708, 176241, 64167, 200143, 203805, 30427, 160642, 68889,
    74962, 113536, 253794, 122176, 21184, 84991, 26732, 94336, 24390, 41404, 54499, 8364, 113597,
    193423, 206982, 134539, 121998, 128757, 96201, 200592, 33210, 20733, 168618, 57036, 7674,
    54944, 88880, 34143, 73598, 118425, 19084, 113665, 131843, 65076, 214325, 108547, 128771,
    257117, 86075, 55341, 49262, 183369, 49312, 21555, 125918, 34510, 86246, 110966, 136467,
    212452, 126001, 136494, 161701, 252196, 90092, 65357, 21167, 13265, 216387, 201382, 128259,
    254574, 207360, 143012, 163994, 15782, 257282, 15948, 252477, 131055, 253947, 203107, 213862,
    240522, 253520, 216458, 91796, 254331, 257162, 23462, 40996, 139612]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [203620, 26133, 47261, 360, 139770, 18549, 43573, 27293, 41207, 63989, 18616, 85594, 19182,
    204540, 18840, 92411, 24157, 18767, 85624, 26579, 189708, 176241, 134770, 64406, 54196,
    151037, 222382, 30427, 211515, 160642, 176233, 44013, 7563, 251089, 113536, 200143, 26326,
    68889, 7674, 19695, 54360, 176484, 54499, 100233, 172721, 211330, 64566, 206695, 108547,
    122176, 96497, 154498, 135211, 27695, 88880, 94336, 41404, 206982, 134539, 128119, 128771,
    45992, 159944, 66523, 86091, 65309, 168398, 45883, 231540, 24878, 142896, 235540, 64167,
    113476, 54944, 171448, 931, 113665, 253794, 204549, 21239, 131843, 151866, 45918, 34286,
    161575, 121998, 152222, 101541, 200592, 20080, 216568, 108189, 183369, 33037, 106435, 219047,
    216694, 95050, 86246, 87203, 220318, 207008, 58061, 57036, 127801, 93959, 252196, 184465,
    65357, 102592, 50920, 252218, 143012, 15782, 15948, 147671, 208652, 252477, 220100, 31070,
    167341, 179112, 240522, 253520, 40576, 216524, 243145]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [181195, 53761, 23899, 203620, 26133, 7315, 203635, 150251, 47353, 27293, 47261, 7346, 41207,
    63989, 63878, 45666, 117, 35926, 100436, 35600, 78354, 210848, 150378, 257090, 151037, 200,
    193391, 100554, 188270, 227040, 63966, 54399, 46842, 30261, 7674, 41631, 100233, 71786,
    160642, 748, 83771, 66230, 64167, 73734, 27522, 8441, 113665, 113597, 30427, 113615, 226633,
    64699, 108547, 88977, 184294, 95158, 20733, 252196, 41735, 46106, 156820, 21184, 54944, 84991,
    79138, 85213, 73598, 215737, 135154, 211330, 160614, 131843, 87529, 214325, 257117, 200594,
    219471, 216568, 219047, 29896, 33210, 87203, 102236, 122150, 168618, 31669, 126001, 215171,
    12394, 31696, 37876, 75373, 198270, 216387, 257000, 184871, 163994, 252403, 45108, 131012,
    213862]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [32763, 181195, 203620, 18377, 23899, 53761, 108081, 7315, 203635, 88334, 45666, 27295, 43596,
    7346, 193391, 41207, 23988, 35926, 131354, 117, 63878, 47353, 63966, 24359, 100436, 24371,
    78820, 139761, 30261, 200, 182411, 180254, 64167, 144886, 64295, 78354, 188536, 150378,
    107649, 257090, 200268, 27408, 188270, 88017, 169078, 199975, 120544, 100554, 43925, 160642,
    36388, 227040, 108257, 24007, 30427, 204517, 100768, 73734, 54399, 85213, 46842, 199263,
    113615, 193423, 71786, 214880, 748, 8682, 106518, 88901, 109126, 41631, 160614, 64699, 238621,
    36112, 77139, 7674, 46912, 215462, 1096, 107790, 171449, 48343, 192653, 27827, 8027, 28306,
    215737, 64481, 151061, 65076, 214325, 9200, 21478, 24592, 88977, 198248, 194264, 25330,
    135955, 86405, 89482, 41735, 46106, 37876, 114488, 70731, 7660, 21184, 24992, 54944, 8441,
    953, 79219, 135296, 73598, 94321, 113665, 19296, 135154, 204549, 43880, 44023, 113879, 200463,
    211008, 140442, 184162, 189454, 10806, 128781, 200707, 44232, 219471, 69796, 212349, 79313,
    155622, 184294, 225585, 65737, 173197, 190279, 102134, 29896, 57884, 3957, 86246, 44441,
    33210, 65908, 96797, 190796, 69890, 87203, 155538, 80458, 89986, 86362, 122148, 212452, 34661,
    126001, 106461, 58699, 12394, 121039, 180610, 57114, 72667, 75373, 101833, 114476, 66863,
    170062, 243245, 122826, 4622, 216387, 257000, 184871, 166802, 149859, 219704, 155180, 133544,
    252403, 175751, 202553, 169349, 247078, 52419, 229514, 227964, 257299, 52575, 197998, 253272,
    257314, 154047, 167675, 205898, 179430, 257343, 257182, 171799, 125255, 139061, 63128, 228300,
    198122, 254331, 257162, 17506, 53424]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 18449, 106001, 18471, 71504, 150251, 35477, 18953, 100484, 249, 214286, 47261, 210835, 1971,
    150366, 210524, 108078, 46490, 1281, 168497, 131853, 66230, 131651, 176811, 211585, 190577,
    56808, 154788, 215162, 207097, 59343, 171595, 220091, 61648, 234619]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [76148, 47220, 43537, 18494, 63989, 27255, 100463, 151052, 200344, 200098, 113597, 47279, 24496,
    48333, 48029, 131651, 194035, 200594, 12881, 184331, 200625, 20733, 4092, 171595, 17134,
    17306, 45390]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [47220, 47279, 151037, 150251, 18449, 106001, 47261, 43537, 63989, 109021, 71512, 113597,
    200344, 26133, 136, 18953, 24496, 1971, 151052, 48851, 150366, 24550, 76256, 131843, 66230,
    111137, 190577, 122100, 184331, 209915, 65895, 20733, 198270, 62816, 17304, 83183, 91775,
    107467, 45390]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [76148, 47220, 151037, 43537, 63989, 210835, 100484, 193252, 181451, 150251, 249, 1971, 1281,
    257351, 24496, 64393, 101057, 48029, 160891, 214286, 131843, 131651, 12881, 56808, 95091,
    11188, 200625, 20733, 136003, 171595, 257140]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (1, 0, 3) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (1,0,3) (2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (1,0,3) (2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (1,0,3) (2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (1,0,3) (8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (1,0,3) (4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (1,0,3) (2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo5.R02.PosX
