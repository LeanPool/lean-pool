/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R11Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R11.PosY
/-- Packed bitset 0 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask0 : Nat := sunMask% [
  "2e22b22ef3f2ffffff2a22ffef6ef6ffffff2f2fb23a22bb6af2b2g13/b33b3ffffff6ef6f7aae7f23ff3b",
  "3ffffffbbbbbb0af0f08ff9f0ffffff8af2ff8bfaf81fffb90affbf1af0b24affb0g12/aaf2b2fff0bf0af",
  "4f08af1b83ff3b34affb01bf1b1g108/0888900885f1ffffff088a9f8deab01fd5918aaff15cc5f4g18/af",
  "b2b20ff09ff9f1d1ffffff1f9191cdc6d41b9f93g109/82090fa27f2fffffff8629ff92890fd7591ffffff",
  "fa2fb2fa22b2g13/b33f3fff29ffcf0d2f91191fd9191ffffffff9191f831f20811ffffffff0f12ff89f8f",
  "2ffffff481fff1f90f2g18/aa72f22ff2ff0ff0f28f99fa5d91f3f812ff1bf3f3888a989999d9ffffff8c8",
  "a9g13/888f98decfdcf98f98g18/cffcdf8af8d9888ffcddffddc8ca9cffffffc8a8988889d9ffffffccce",
  "df89a8989ddd99888f98g24/aaaabf8ffc9f88f8dfa889999d9999f88a9abbfb99ffffff0801dfffffff89",
  "23df8929f81df5f9080fdf3a27fa4803d8g12/bb73fb0ff1df08ffd8ec45de1d9fd94803dffb11f9f804f0",
  "f801f1fffffff802g10/55f1f98ff1f800f0f8f0f0g13/a22fafff0fff8f0f0fc4df4ff91f1f80ff4fb11f",
  "f1911f12a23f2g12/8928ffdfd5f1fffffff800f04808f4g12/aafafa0ff0ff09f0f4cc47fffdd5f5c842f",
  "81b15fff8f29008f3f0ffffff080a9f8d2e901d5f93f88f90g24/aa22b32ff2bf88ffd48913901f9391f80",
  "3901b1393fe66f6fe45d4fffffffc46dffd7dddfd55d5fc4fdffffffffd44f5g13/eeefffff4dffcffd4fc",
  "c5f4fff7f7fc46d4ffffff4af4924affd2fffffffaffdfcffe935fff934fff9f5af4964af4d6g13/bf7b34",
  "ff49ffefff2cff5b27ff5934efed67ff7d3ffffff2a33ffffffff3b3fffaf2fbfffffff2a2fbf3a2fbg19/",
  "ee77ff2ff2ff2afffffa27ff3fb3bf7bf7bf3b33bf0810982a33faffffffcc5fdff93899ffffff191f9938",
  "1098g18/ba33fa2ff2bf18f0d8c8f1f81d999948129f1b51990ff0f0ff01f8ffffff7f4fff8f28ff9ffdf9",
  "0f0ff41f8ff06ff3f2g12/bf33f30ff0ff0ff1f08f0ff01f91f1cf8bf81f11f1c88f98c809d0ffffff5c0b",
  "9fffffff5d5d95795f91ffffff5c0990g13/a2bb24fffdf5df9d1ea2bbf5d9995580b907b7bb3g126/0f12",
  "9fcdfcd45d5591889f981810f0481099g12/aa32b20ff19fffffff88119f1d91914c52d0fb9191ff99999f",
  "f9d9ffffffdffb9f9ff99d9ffd9b9f9f999f9999dfddddg14/bbfbdffddf9ff9d9bf9f999f9999ffbbbbdf",
  "dddf58af9f1c81dfffffff58829f9dac90fdd59118ff90f8a0915a8090g12/bae2b21ff1ff5cf4d4988198",
  "1ddfb95882901b91914c44d4g18/cdecd47df5d74c4fd4ffffff4c44d4g12/ee76f66ff6ff4cf4f4fc45d4",
  "5df5d54f46d55f55d55d55fd191ff9ffffff5d57ff997df11d5ff1191ff11911f15911g14/bb33f31ff1ff",
  "9ff1f19911f11df1f1fb3bf39b11f1fb22f2fe23fafffffffa22ffff2ff2ff77f3fa2ff2fa6ff2ff22fag1",
  "3/af2f2fffffffaf3f2fb33f2ffb3f3fa32f2fbb3f328f8f008f9f4ffffff3bffff89fcf11dfdf328fff11",
  "9f9f14cfcf4g12/effaf22ffaff2afaf2bafff21df9f149faf01bf9f108f0f00c01f0ffffff0802ff8928f",
  "01d55f14cfff41c20f04810f0g12/ab26f28ff0ff08f0f29951f1fdb1f14832f01bf9f1888cda2805dg13/",
  "8d2dd61f75d3080fd2fc04f3cc04d2g12/aaaefa2ff6ff08f4f6c80fda1d9df3481fd21b15d3fc4f90f88f",
  "d8fffffff80f9ff92f90fd5f91f88f98fa2fb6f90ff0g13/b2fb2ffff9fffffd1f80ff0fdff91f80f90fb1",
  "f91"]

/-- Packed bitset 1 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask1 : Nat := sunMask% [
  "2a22b22af3f2ffffff2a22bfef6ef6ffffff2f2fb23a22b36af2b2g12/bb33b3ffffff6ef6f7aa23f23fb3",
  "b3ffffffbbbbbb0af0b00ff1f0ffffff0af2bf8bf8b81fffb10affbf1af0b24affb0g12/aaf2b2fff0bf0a",
  "f0f08af1b03ff3b34affb01bf1b1g108/0880900881d1ffffff08829f89a8b01fd591088ff15cc5f4g18/a",
  "fb2b20ff09ff9f1d1ffffff1d91914dc6d41b9f93g109/80090fa23f2fffffff8029ff92890fd5591fffff",
  "ffa2fb2fa22b2g13/b33b3fff09ff8f0d2f91191fd9191ffffffff1191f811f20811ffffffff0f12ff89f8",
  "f2ffffff081fff1f10f2g18/aa32f22ff2ff0ff0f28f99fa1d91f3f812ff1bf1f38888989999d9ffffff88",
  "8a9g13/888f98dccfdcf98f98g18/cffcdf88f8d9888ff8ddddddc88a98ffffff8888988889d9ffffffccc",
  "edf89a8989ddd99888f98g24/aaaabf8ff89f88f8df8889999d9999f88a9a9bf999ffffff0801dfffffff0",
  "903df8929f81df5f9080fdf3a23fa4801d8g12/bb33fb0ff1df08ffd8cc45de1d9fd94803dffb11f9f800f",
  "0f801f1fffffff802g10/55f1f90ff1f800f0f8f0f0g13/a22f2fff0fff8f0f0fc45f4ff91f1f80ff0fb11",
  "ff1911f12a23f2g12/8928ff1f55f1fffffff800f04800f0g12/aafafa0ff0ff09f0f0cc45fffdd5f54802",
  "f01b11fff8f29008f3d0ffffff08029f892a901d5793f80f90g24/aa22b32ff2bf08ffd08913901d9391f8",
  "03901b1393fe66f6fc45d4fffffffc46dffd7dd5fd55d5fc4fdffffffffd44f5g13/eeefffff4dffcffd4f",
  "c45f4fff7f7fc46d4ffffff4af4924affd2fffffffaff9fcffc935fff934fff9f5af4924af492g13/bf7b3",
  "4ff49ffafff2cff5b25ff5934ef6d65ff593ffffff2a33ffffffff3b3fffab2fbfffffff2a2fbf3a2fbg19",
  "/ee77ff2ff2bf2afffffa23bf3fb3bf7bf3bf3b33bf0810982a33faffffff4c5fdff93899ffffff191f991",
  "81098g18/ba33fa2ff2bf18f0d888f1f81d919948129f1b11990ff0f0ff01f0ffffff5f4fff8f28ff9ffdf",
  "90f0ff01f0ff06ff3f2g12/bf33f30ff0ff0ff1f08f0ff01f91f1cf8bf81f11f1c88f984809d0ffffff580",
  "b9fffffff5d5d91591f91ffffff580990g13/a2bb24ffddf59f9d1ea2bbf5d9991580b907b3bb3g126/0f1",
  "29fcdfcd41d5591889f981810f0481091g12/aa32b20ff19fffffff88119f1d9191481290fb1191ff99999",
  "ff9d9ffffff9ffb9f9fb9999ffd9b9f9f999f9999dfddddg12/bfbbfbdffddf9ff9d99f9f999f9999ffbbb",
  "bdfdddf188f9f1881dfffffff18829f99a890fdd59118ff90f88091588090g12/baa2b21ff1ff5cf4d4988",
  "1901d9fb15882901b91914c44d4g18/cd6cd45df5d74c4fd4ffffff4c44d4g12/ee76f66ff6ff4cf4f4fc4",
  "5d45dd5d54f46d55f55d55d55f5191ff1ffffff5d57ff9939f11d5ff1191ff11911f15911g14/bb33f31ff",
  "1ff1ff1f19911f11df1f1fb33f31b11f1fb22f2fa23f2fffffffa22ffff2ff2ff77f3fa2ff2fa2ff2ff22f",
  "2g13/af2f2fffffffaf3f2fb33f2ffb3f3fa32f2fb33f308f8f008f9f0ffffff3bffff89f8f11dfdf308ff",
  "f119f9f14cfcf4g12/affaf22ffaff2afaf2bafff21df9f149faf01bf9f108f0f00801f0ffffff0802ff89",
  "28f01d55f14cfff41800f04810f0g12/ab22f20ff0ff08f0f29911f1fd91f14812f01bf1f1888cda0805dg",
  "13/892dd21d55d3080fd2f804f34804d2g12/aaaefa2ff6ff08f4f2880fd21d95f34817d21b15d3f80f90f",
  "88fd8fffffff80f9ff92f90fd5f91f88f98fa2fb2f90ff0g13/b2fb2ffff9fffffd1f80ff0fdff91f80f90",
  "fb1f91"]

/-- Packed bitset 2 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask2 : Nat := sunMask% [
  "ff3fbg31/bf3g10/bffbg15/7fbg46/dfdffffffdff7fffffffddffffdffffbg11/bg34/7g128/cfedfffe",
  "bdffffffffccafffafffbffffffffeg34/eff7dffdg12/bfdg123/66dffb27fbfffffff9e7bfff7fdffff7",
  "dg14/b37bbg14/37fbfff7g11/7dg21/bdfffb37g14/bffffbfffffffbg28/bf77fbffffffbffffffffdfb",
  "g18/afbeg16/bfbg55/eeffffag23/dffddffabdd9g18/dffddddcfffdg24/befebfffffdffcg11/dbfd9g",
  "19/eedg16/edfdg10/dg43/effffffdfffdg128/6ffbg12/ef6fffdffffbg13/bg16/eefffbffffffeg16/",
  "dg123/6ffffefddfffffffde7g15/eg37/7fffdfffffff5g23/6g25/bdffffbg13/bg19/7fbeff5fffefff",
  "feg10/bg19/e7g15/af6fbg37/eeg10/aeg28/affebg13/efffffff7fbfffffffbf7fbg27/77ffffffffbf",
  "ffffeff7g20/aff7g22/afffffffff9g16/bg15/7fbefffffbfffffaffffbffbffbg30/dfeg11/7d9dff7f",
  "ddffffffff3fbbg13/e2fbbffffffddg11/dfffdg140/b7bfeffddffff599fbbg11/b7bbg12/affefbefff",
  "dfffffffaff7bg49/dffddg40/ddg11/dfffffddg16/dffeeg10/ceffffffdfffffdddfcfffdfffffffff7",
  "g15/efefffffdfffdg15/dg122/77g17/7fffffffbffffffff3g29/37fbfff7g11/7fbfffffbg120/affcf",
  "ffafdffffffffbbffffaffdff9ffdffa8g28/efffffefffffafffffbffffffdg16/8ffffffeafffffffff8",
  "cffffefefffbfffffddg11/bbg15/eg11/ccffffbffffffdg232/"]

/-- Packed bitset 3 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask3 : Nat := sunMask% [
  "ffbfbg33/7g13/bg64/dfdg23/dg180/dffdfffffdffffffffdg57/dffdg14/dg123/efdffbfffbfffffff",
  "bffbg48/bg16/dg21/bdfffbbg28/bg33/bffffffbg10/bg20/beg16/bg63/eg23/dffddffffffbg24/dff",
  "ffdg27/effffffdg18/bg19/eedg16/eg57/eg139/6g17/6g22/bg17/eg156/effdffffffffe7g89/7g26/",
  "dg38/7ffeffdg39/eg18/7fbg38/eg43/ebg13/efffffff7fbfffffffff7g30/7ffffffffbg32/7g67/bef",
  "ffffbfffffaffffbfffffbg30/dfeg11/7ddfff7ffdffffffff3fbg38/dfffdg140/b7g11/5fdfbg12/b7g",
  "17/efbg12/ag98/ddg11/dfffffdg318/bfffffbg123/cfffafdffffffffbbg10/dffdfff8g40/bfffffbf",
  "fffffdg16/dffffffeafffffffff8g17/ddg11/bbg28/dffffbffffffdg232/"]

/-- Packed bitset 4 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask4 : Nat := sunMask% [
  "ff3fbg31/bf3g10/bffbg66/dg23/dg16/bg163/dg17/ddbg55/dg17/dg124/7dffbfffbfffffff9f7ffff",
  "ffdffff7dg34/7fbg15/7dg21/bdfffbg21/bfffffffbg33/bffffffbffffffffdfbg18/bfbeg16/bg87/d",
  "ffddffafffbg24/dcfffdg25/efeffffffdg18/bg19/eeg17/edfdg54/eg139/6ffbg14/7ffffffffbg13/",
  "bg17/efffbg23/dg123/effffefdfffffffffe7g65/7g49/bdffffbg35/beffdg19/bg19/eg59/eg10/bg2",
  "9/bffeg14/efffffff7fbfffffffff7g30/7ffffffffbfffffeff7g23/7g22/afffffffff9g34/befffffb",
  "g16/bg44/7fbfff7g11/3fbg184/7g11/7fbfbg13/7g19/bg12/ag138/eeg10/ceg20/dg27/efffffdg19/",
  "dg123/7g83/7fbfffffbg120/bffcfffag10/bbfffffffdffdffdfff8g40/bfffffbffffffdg23/eefffff",
  "ffffag11/bffffffdg11/bbg33/bffffffdg232/"]

/-- Packed bitset 5 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask5 : Nat := sunMask% [
  "ffbfbg31/bg12/bffbg64/dfdg23/dffffbg175/dg17/ccffffeg12/eg34/eg21/dg123/efdffbg11/9efb",
  "fffffdfffffdg14/bffbbg34/dg21/bffffbg16/bffffbfffffffbg40/bffffffffdg20/bfbg17/bfbg55/",
  "eeffffbg140/dg17/dfdg10/dg50/dg148/eg24/bg17/eg159/dg75/dg49/bdffffbg43/eg15/bg36/afff",
  "bg49/aeg28/bg17/efffffffffbfffffffbfffbg37/bg29/bg35/9g35/efffffbg16/bg30/dg14/d9dffff",
  "ddffffffffbffbg14/afffffffffdg12/dfffdg144/effdfffffdf9fbg31/eg14/bg150/cfffffffdfffff",
  "dfdfffffdg27/efffffdg19/dg209/bfffffbg120/bffffffbfdffffffffbbffffaffdff9ffdffa8g34/ef",
  "ffffafffffbffffffdg16/bg17/ag11/bg18/bbg27/eeffffbg239/"]

/-- Packed bitset 6 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask6 : Nat := sunMask% [
  "ffbfbg44/bffbg64/dfdg18/dffffdg180/dffffffffdffffffffceg17/eg56/dg123/effffbfffbffffff",
  "f9ffbg26/bbfbbg14/bg19/dg21/bffffbg29/bg40/bg31/bg81/bg23/dfffdffffdddg18/dffddddffffd",
  "g53/bg21/dg81/dg154/dg18/bg17/eg159/dfffffffdg17/eg100/dg18/bg29/eg95/eg44/bg13/eg17/b",
  "g41/bg65/9g35/efffffbfffffbffffbffbffbg30/dg14/dddfffffdffffffffbfbbg14/ag22/dg146/bg1",
  "0/dddfbg12/bfbbg15/eg14/bg98/dg12/dfffffdg297/bg20/bfffffbg246/aeg29/bbg28/effffbg239/"]

/-- Packed bitset 7 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask7 : Nat := sunMask% [
  "ffaebg13/eeefffeffffeffffffafffbebffaffeafabeg16/bg10/effaffffefffbbg24/dfffffffbfffff",
  "bfbfffffffdffffbffffffffbffbg14/bg19/bfdfffbbg123/ae9g13/8cafffefffff9fff9fceffffdg38/",
  "bdfffffffffbf9g125/ddfbg11/9fbfffffedefdffdg12/eg19/bfffbfffffffffedffdffddg20/bfffb9g",
  "10/bffbff9bfffbffffffdbffff9ffbfbg18/bbfffbffffff9ffbfffffbfbfffbfbg12/bfaeg14/efabbg2",
  "4/eg30/affag30/ddbbffd9ffffffecffdfeffffcffffffecfffcg24/aabfbfffffffaffadffffffffdbf9",
  "9g19/dffdfffffffddffdfdffffcffffffccffdffffffffefffeg24/dfffdfecffdffdffdg121/bfbffbbb",
  "fffbg12/8bg21/eeafffeg12/abfffag13/efffffffffdg18/bffffbffffffafafbffffefebfffbfffffba",
  "g26/bfbbffffffeg13/bfbbg15/effffffdfffffffffefdfffffddg52/dffffffcg37/affffdfff9bdfff9",
  "g13/eg18/bfffbg12/efffbaffffdbg48/bbffbfbg23/eeg10/affffffefffffffbg14/bfffffbg11/efff",
  "ffffffbfffffffbfffbbg36/bfffffefffffffffbbg12/9ffefffffff9g12/8ffaffffffff8g10/9eg19/b",
  "ffbg23/bg14/bfbffbg26/bfffffbfffffffffabfeg13/bafbefffffffffbg152/9ffbffcffefeddfffdf9",
  "fff8ffffffeffag19/ag12/acfbfffdfbg129/dg11/ceffffffefefffffdfffffcfffffdg20/effeg23/dg",
  "126/bbfffbg18/bfffffbbfffffffbg38/bffbfbfffbfbg120/bffeffbbg10/bbffff8bfeff9dffffa8fff",
  "f9fffffeefeg14/eg11/affaffbffffffdfbg14/9ffeffbdg10/8fafffffffffbfffffddfffffffafffbbb",
  "g14/ag11/cffefffdfffffdbbg230/"]

/-- Packed bitset 8 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask8 : Nat := sunMask% [
  "ffbg33/bfffffbg41/bg34/dg23/dffffbg177/eg15/cfag21/dg177/dffbg11/9fffffffedfffffdg36/b",
  "g16/dg21/bffffbg21/bg12/bffffbg23/bffffffbg10/bg20/beg16/bfbg55/affeg30/dfffffd9g25/cf",
  "ffdg24/bebg68/dfffffffeg50/dg138/bg59/bg147/effffffdfffffffffefffffffddg97/afffffffffb",
  "dg40/bg12/eg89/eg11/bg47/efffffffffbg11/bg43/eg26/efffffff9g15/effffffffcg10/9g23/bg70",
  "/bg33/ag174/eg43/bg12/ag172/dfffffdg20/eg236/bg126/bffefffbg10/bbfffffffeffffffffecfff",
  "fbg23/eg11/affeffbg23/dg17/8g11/bfffffdffffffffeg32/effeg242/"]

/-- Packed bitset 9 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask9 : Nat := sunMask% [
  "ffbg15/efeffffffffeffffffaffffeffffffeffffeg35/eg29/dfffffffbfffffbfbfffffffdffffbg48/",
  "dg128/bf9g13/8g11/9fff9fcfffffdg177/dffbg11/bg14/dg36/bg17/dg20/bffff9g10/bfffff9ffffb",
  "ffffffdfffff9ffbfbg23/bfffffffffbfffffffbg20/bg17/bfbg24/eg33/ag30/dfffffdbfffffffdffd",
  "ffffffcg11/cg24/bebg12/bg33/dffdg18/dg10/dg12/eg31/cffdg138/bg12/bbg22/effffeg12/bffff",
  "bg54/efeffffffeffbfffbfffffbg27/bg49/dfffffffffefffffffddg59/dg168/bg42/eg40/eg100/9g1",
  "2/9ffaffffffffcg10/9eg22/bg38/bfbg29/bg15/eg17/ag12/bg161/eg23/eg19/ag151/dg33/dfffffd",
  "g213/bg41/bfbg126/bffffffbg11/bffffbbfeff9g11/9ffffffffeg29/ag26/dffffffdg10/8fbffffff",
  "fffbfffffdffffffffag39/dg238/"]

/-- Packed bitset 10 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask10 : Nat := sunMask% [
  "ffbg15/efefffeg11/eg11/eg70/dg13/bfbfffffffdffffbg26/bg152/dg13/cfafffefffffdfff9fcg44",
  "/bdg137/ddfbg11/9fffffffedffdffdg32/bfffbg10/dffdg24/bffffbg13/bfffbfffbffffffdfffffff",
  "fbfbg23/bfffffffffbg28/bg17/abbg58/ag152/ddffffdffffdffffffcfffdg41/dffdg132/bffbfffff",
  "bg12/dbg22/eg18/bfffbg54/efeffffffeffffffbfffffbg27/bg49/dfffffffffefffffffddg52/dg259",
  "/eg89/dg10/9g12/cffaffffffffcg10/9eg22/bg38/bfbffbg26/bfffffbfffffffffeg30/bg205/bg179",
  "/dfffffdfffffdg175/bfffbg75/bfbg133/bg11/bfffffffefffdg19/eg29/ag26/dg17/cfag15/dfffff",
  "fffag35/efffdg238/"]

/-- Packed bitset 11 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask11 : Nat := sunMask% [
  "ffbfbg31/bfffffbg27/bg13/bg34/dg23/dffffbg193/ccffffeg12/eg182/dffbg11/9ffffffffdfffff",
  "dg32/bfffbg13/dffdg21/bffffbg16/bffffbfffffffbffffbffffbg18/bffffbffffffbg29/bfbg17/bf",
  "bg55/affeg163/dg10/dg44/dg141/bg12/eg41/ebfffbg54/afafbfffffffbfffbfffffbg27/bfbbfffff",
  "feg39/dg17/ddg97/bfffffffffbdg36/bfffbg114/ag47/eg89/bg10/9g24/8g10/9g23/bg43/bg26/bff",
  "fffbg26/bafbg169/efffffdffffdfbg33/bg12/bg166/dfffffdfffffdg204/bg47/bffffbg133/bg11/b",
  "g17/8g43/eg26/bg17/ag11/bg14/eg32/effeg242/"]

/-- Packed bitset 12 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask12 : Nat := sunMask% [
  "bfafbbg12/aaafffeg11/afffffbaaffbeaffbbg16/bbffffffeeg22/bbffbbffffff9ffbfdffffffbffbf",
  "ffbfbfd9ffff99affbffbfbfffafffbg13/affbbffffff9afff99ffbbbfffbfbdfffb99bffb9g126/eafbf",
  "fefffff9fff9fcefffffcg22/afffbffffffffbfbdg10/bdfcfffffbbffbg111/efb9fbg11/aeffff9fb99",
  "fdff9bg13/aeabbg13/bfffbfffffffefadbfdffdfffdbfbg14/bfff9bfbg11/bffa9fafbffffffc9ffffb",
  "f9afbg18/bbfffbffffff8ffaffdffffffd9bfbffbaff9bfffbbfafbbbbfbfbffffffffaabg20/eeffffba",
  "fbbg24/aafaffbfbg12/bbg121/bbfbffffffffababffabfbffffffffbbffffbaafffeeg16/bbg35/bffff",
  "ffaffbfbfbfbfffffffaaag21/baefffafeg16/bg12/afbffffffffbffbffefffffffffbfbffbbffffbg12",
  "/89g17/99fffeabg15/aafffbg20/dfffcfdfff9b9fffffffb9bbfff9ffffffabbfbfafff99bfffbbfbff9",
  "dg25/bbfbbffffffebffddff9ffbffbffbff9fb9fb9ffbffffffffdfddfffffffefeffffffddfffffffcg2",
  "9/eeg13/ddg14/cg14/bfbfffbg12/dffffbdffffbcffffffaffffeg18/bfffbfffffffeffffdg10/bcg17",
  "/bffbg14/eg11/bbffbg37/abg13/bffffffbffbffbfbg17/eefffffbfabbffffffbbffbfbafafbg18/bab",
  "ffbffffffbafag14/efbabffbffbbbfffffffdbf9g12/8ffaff9ffff98ffffdffcffdg18/bffffbg12/9ff",
  "ffbffdffdcf9bf99f9fffdf8fb9dbdbd9ffffffffbfffffffffdfdf9dffff9dfffffffeabfbg13/bafbbff",
  "ffffdffbd9fffffffddbdddf8bbffbffbbg132/cdfeddddffd989fffffdfefdeffafbg12/ebg16/bffbfff",
  "dfbddcffafbfbffd9g108/dfbfbf9fdg13/bfbdffbdfddfb9d8fffff9fff9g19/bffbbffffffdffffd9f9f",
  "bffddff9ff9fb99b9fb9g108/dfdfff9bdff9g12/ddfffdbddff99dfffffddffdfbfbg14/bbbffbg11/99f",
  "9bfbfdfbf9ffbbfb9f9ff9fffffbg15/eg13/bg11/bfffefbg17/bg11/bfffffbfffffbfffffbfffffbg10",
  "8/bffffbbffbfbffffffaeaeffbbfbfbbffffbeeffffbebafbeabafbg30/bffbfbffbbfbffbbfbbffffb9f",
  "ffffbbg16/cdffffbffffb88fffffcffffeefefbg12/aag16/ddfffbfdfffbdffffb9bfffbg108/"]

/-- Packed bitset 13 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask13 : Nat := sunMask% [
  "bfbfbbg12/bbbg15/bg12/bffbbg16/bg48/dg13/bfffdfffffdffffbg26/bffbg163/eeffffeg11/ceg28",
  "/efffbg11/dg11/dg128/bg11/befffffffdfffffdg14/bfebg14/bg13/efffdffdg21/bfffbbg16/bffff",
  "bfffffffbg28/bg11/bg13/bffbg12/bfbg17/bebg55/aefeffbg149/efefffeg193/bg21/cg23/eag16/e",
  "ag45/bbg11/afbfbfffffbbbfffbfffffbg27/bfbfffffffeg13/bffbg22/ddfffffffffeffffffddg52/d",
  "g49/dffffbdffffbg12/eg18/bg11/eg15/bg90/ag47/eg89/bg23/8g11/8g78/bffd9g18/dfff9dffff9d",
  "ffffffffbffbg13/bafbfffffffdfffdffffffffdg148/cfffffdffff9fbg10/effeg14/eg17/bg133/bfb",
  "g29/bdf8g29/bffbg24/dg120/dfffffbbfffbg18/bffffb9dg46/bffffbfdfffbg17/bg15/eg13/bg17/b",
  "g35/bfffffbg120/bffffbbffffbffffffag30/bbffbg38/bg231/"]

/-- Packed bitset 14 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask14 : Nat := sunMask% [
  "ffbfbg13/eaafffeg11/effffffaafffeaffbg17/bffffffffeg39/dg13/bfbfffffffdffffbffffbfffbg",
  "17/bg15/dg150/eeffffefffffdfff9fcg33/bg10/bdg138/dfbg11/bffffffffdffdffdg14/bfag15/bff",
  "fbfffffffffbdbg26/bffffbg13/bfffbfbffffffffdffffffffbfbg19/bfffbfffffffffbg30/bg15/eab",
  "g20/eg35/efag141/bg10/ebebfffbfbg15/aaffffeg17/bg150/bffbfffffbg12/cbg18/bfffeag16/ebf",
  "ffbg47/bffffffefbfbg11/bfffffbg27/bfbbg46/dg10/effffffdg39/eg13/ddg372/cg11/cfffffffef",
  "fdg23/bg38/bfbbfbfffbg22/bfffffbg10/bfbg13/bbfbbfffffffffbfbg156/cfffffdffffdg11/deg20",
  "2/dg11/dg168/dffffffbfffbg19/dffffdg46/bfffbfbg252/efag87/dg35/eg14/eg14/eg149/"]

/-- Packed bitset 15 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask15 : Nat := sunMask% [
  "g18/efffffeg23/eg70/dg71/dg17/dg133/effffeg210/effffffffdfffffdg14/efeg81/dg52/dfffffd",
  "g17/dg83/eefeg261/eeg28/eg48/eg33/edg23/eg46/cfdfffdg23/eg59/efffddg14/dffdffdg11/dfdd",
  "fffffffffeffffffdg53/ddg14/eg195/eg108/efeg34/dg21/dg65/cfdffddg245/dfffdfdfffdg13/eg4",
  "7/cfffffffffddg108/dfffffffdg16/dfffffddg69/dfdg142/ddg51/dg44/eg29/eg272/dg23/cdg22/e",
  "eg34/ddg16/dg113/"]

/-- Packed bitset 16 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask16 : Nat := sunMask% [
  "g114/dffffdg17/dfffffddg41/dfffffdg150/effffefffffdfffdfceg28/eg15/dg11/dg140/eeffffff",
  "fddffffdg14/eg29/efeffffffdg43/eg11/eg41/eg31/eg340/eg29/eg82/eg23/eeg16/eeg28/eg16/dg",
  "12/efffffefffdg11/dg37/efffdg35/ddg16/ddfffffffeg44/dg49/dfffffdfffffcg11/eg30/eg16/eg",
  "35/eg53/eg47/eg125/cg47/dg10/defffffdg11/dfffddg18/dfffddffffddg36/dfffdffffffffdg148/",
  "cfffffffffddcg11/eg17/eg27/dfefffffffffddg108/dg35/ddg40/dfffffdg17/dg113/dfffffdg17/d",
  "g11/ddg46/dffffffdg340/dg23/cg23/eg17/eg17/dg17/dg113/"]

/-- Packed bitset 17 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask17 : Nat := sunMask% [
  "ffbfbbbffffbffffffbbg16/bg12/bffbbg14/bg33/bbffbbffffff9ffdfdfffffffbffff9bfff99fffb99",
  "bffbg35/bfbbfffbbffdfbfffffffbffbbg114/cfffffdffdffffffffeeffffcfffff9fff9fceg43/ddg11",
  "/dg123/bfbbfbfffbfffffffaffbfffffddfffdddg13/abfbbg13/bbffffffefffefefbfffd9bg14/bffbf",
  "fbfffbbg16/eg11/ebg29/bffffafffffbffffbg18/bffffbefbfffbbfffbfffffffffebg26/bbfbg22/ef",
  "fffffffbg11/effeg122/9ffdffffffffafffffaffdf9dffdf9ffffdg34/dg15/dbffdg11/bfffffdfffff",
  "9fffffffag21/dfffffffeg33/bffffffffbff9feg12/bg21/cg23/eag22/dg18/dffffeag14/999bg10/a",
  "bffbfcfffb9bfffbbfbff9dg30/efffffceffdfffffbbfffffbfffffbfbff9g11/ddg15/dddfffffffeg37",
  "/effffffdffffdfffffffffefeg14/dbfffbg12/dffffbdffffbeg11/ebg17/bg11/eg15/beefffffffffb",
  "g24/afffbg49/aag17/bffbffbffbfefffbg13/eg17/bfffbg37/bffefbg16/bfffffbbeg23/8g11/9g35/",
  "afffff8fffffbffffbffbffbeffffb9fbfffffffffdbfdd9fffffffeg10/dffd9dffff9dfffffffebfbbg1",
  "3/aafffcfffffdffddbfffffffdbfffffffbbffffbbg132/cffdfffffdd98bg10/eabffbg13/abefffffdf",
  "fffffffbffdffffffffeefefffbbfd9ffbf99bffffbg10/bfdffddddffffbbg31/bfffdffdfffffddbbfff",
  "9bffffddffffbbdfffdfdfbfffbg12/afeffbffdfffffdff98g11/abg16/afeff9ffdffdefcffbffdfffff",
  "ffffefeff9fbg116/dfffff9g17/9fffffffdg29/bbffffffdfffffdfbfffdfbfdfff9fffffbfbbff9g540",
  "/"]

/-- Packed bitset 18 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask18 : Nat := sunMask% [
  "ffbfbg31/bg12/bffbg64/dfdg18/dffffdg180/dffffffffdfffffffffeg198/bfbbfbfffbfffffffbffb",
  "g26/bbfbbg13/bbg19/dg21/bffffbg28/ebg40/bg31/bg81/bg140/dg81/dg173/bg22/dg154/dg25/eg1",
  "00/dg18/bg17/bg11/eg107/ag32/bg13/eg17/bg41/bg65/9g35/efffff8fffffbffffbffbffbg42/dffd",
  "ddffffddffffffffbfbbg14/ag22/dbg156/dddfbg11/bbffbg15/efffffdffffffffbffdg31/bg10/bg13",
  "/bg31/bfffdffdffffffffbfff9bffffdg296/bbffffffdg13/bfdfff9g552/"]

/-- Packed bitset 19 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask19 : Nat := sunMask% [
  "ffbfbg31/bg12/bffbg64/dfdfffffffbg10/dffffdffffbg38/bg136/dg17/eeg17/eg44/dg11/dg125/b",
  "bfbg11/bffbg11/dg14/bffbbg13/bg20/dg21/bffffbg28/ebg40/bg31/bg18/ebg61/bg395/eag177/dg",
  "25/eg44/dffffdg50/dffffbg13/bg17/bg11/eg15/bg91/ag32/bg13/eg17/bfffbg37/bg65/9g41/9fff",
  "ffbffffbfffffbg42/dffd9dffff9dfffffffebffbg14/afffffffffdfffdffffffffdg157/dd9fbg10/ef",
  "fffbg15/eg14/bffdg147/eg17/cg189/bg25/dg29/bbg18/dfbfdfffbg552/"]

/-- Packed bitset 20 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask20 : Nat := sunMask% [
  "ffbfbfbffffbffffffbbg29/bffbbg49/bffbbffffffdffffdg23/dg51/dg128/dg17/eeg10/bfff9feeg4",
  "3/ddg137/bbfffffbg10/bg10/dddg16/bbg33/ddg21/bfffbbg28/eg41/bg28/bffbfffbbfffbg37/bbfb",
  "g31/bg244/dfffff9fffffffag29/eg47/eg12/bg45/eag47/eg14/b9bbg10/abffbfffffffbfffbffbffb",
  "g37/efffdffffffbfffffbfffffbfbg14/ddg25/eg44/dg14/eg17/bfffbg18/dffffbeg30/bg11/eg15/b",
  "eeg89/bg17/bfffffbffffffffbg13/eg17/bfffbg37/bg21/bffffffbg36/bg41/afffffbffffbffffffe",
  "ffffbdfbg22/eg10/dffd9dffffbffffffffebffbg14/afffffffffdffddbfffffffdbfffffffbfffffbbg",
  "142/d9ag11/efbffbg14/bg15/bg19/bfd9g108/dfbfffbg30/ag11/abg33/bg12/effffdfbg122/bg55/b",
  "bg12/dfbfffdfbfdfffbfffffbfbbffbg540/"]

/-- Packed bitset 21 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask21 : Nat := sunMask% [
  "ffbfbg14/bg32/bg271/dg18/eg198/bfbbfbfffbfffffffbffbg26/bffbbg13/bbg14/bfffd9bg20/bfff",
  "bbg28/eg41/bg31/bg46/bbfbg31/bg250/9fffffffbg29/eg107/ag22/dg18/dg20/9fbg15/bg56/eg39/",
  "dg25/eg44/dg31/dg23/dg36/bg119/ag17/bg14/bg13/eg59/bffffbg102/cg10/bffbffffffffbg25/eg",
  "10/dffdddg13/ebffbg14/bfffcg18/dbfffffffbg149/ddeg11/eabffbg13/ag16/bg27/9fbffffbg18/d",
  "g37/bfffdffdffffffdfbfff9bffffdfffffbbffffffdfffffbg12/bg13/dfffeg11/ag22/9ffdffffffff",
  "bg142/9g55/bbffffffdfffffffbfffffbfdfff9g552/"]

/-- Packed bitset 22 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask22 : Nat := sunMask% [
  "ffbfffeeafeaffffffeeafffefefeeeebfefefafeeffffffeefffafffffffefffeffbffbfffffffeafeeef",
  "afeag12/efafeadd9f99ecaf88ffffffcfce8fcd8e8afd9f9fcc8f98dc8ecccc8e8afffffffdfe8ccc8ef8",
  "fffffffc8f88cf8f88ffffffcfcfaaed9e88dd9b9fed8f89ffffffce8a8ffd8f8afd9b9feeafebdc8ac8cc",
  "8a8afffffffffa8fcc8aa8fffffffeafeadd9b99ffffffff8faccd8a88fd9b99g12/ce8a8fcdcfcfefba8f",
  "ccfffcdd9bf9cc8a8ag12/ccfaf8fffffffc8a88cc8a88ffffffcfcfa8efaaaaffffffedff8ag12/cd8a8a",
  "ef9a8fcdff8affffffcdaa8afffffffdfa8ecd8baafffffffd8a8add9b9bffffffcfafabdd8a8addff99ec",
  "ff9cffffffcefbffcdfa9aecff8g13/eefaaafffffffcfa8fcdffa8g12/ccfeecffffffcfffa9cdffc8dd9",
  "bfded8ff8ffffffcf8affcd8afaed9affcffff8fdfaf8g13/dfffccd8af8fffffffd9afccf8affffffffcf",
  "8ff8cdfff8fddb9beccf8bffffffeeca8ffdfbbfffffffedcf8ffccecaecea8afffffffdffffffdbbfffff",
  "fffccabg15/cfaaedfa9afddfddec8f88ffffffeeca8fed8f8aef9a8fec8facfcaae8ec8ffafffffffdff9",
  "cec8af8fffffffe8a8cecae88ffffffef8fa8ed9a88ffffffedafacffffffcf8b8fcd8b8effffffcc8f8cd",
  "cabccccfb8efffffffcfb9cdd9bbdfffffffd9f9dcc9b8cffffffcf8fafcd8b8cg108/dd9fd9ef9fc8ffff",
  "ffcf9fcfed9eeaec9ecfcc9fcfdc9ec8cc9edafffffffffedccd9ee8fffffffcdfc8fc9ecfffffffcfdfef",
  "cfffc9ffffffff9f99ffffffcfcecfdf8a8aef9aafff9f99ffffffcf8a8afffffffffa8cff9bb9ffffffff",
  "eeccg12/cfcfafcf8af8ffffffefcfcfffffffcfcecfcfceceefdecfcfcffcdfcfcccffeceg10/ddcfceec",
  "fffffffffecccffeccffffffcfefeg116/d9b99ecff88fffffffe8a8ffffffffc9a8ffd9f99fc8fc8fdfa8",
  "afffffffefa8cfd9bb9ffffffff8a88ecceccffffffef8faaefaaabdfdfddfccfcfffffffcfcfcfcdcfcee",
  "cdfcfcfcfdcdcffcecccfcffffffffcffcccccffcfffffffccfccg12/dfcfefcdcfccddfb99fccffffffff",
  "fceff8fcdcf8aecfa8fcccf88fccac8ccca8afffffffcfa8ccccfaafffffffcca88g12/cfdfa8cdca8fffb",
  "bbbeeafabffffffeeeeefffafaeefbaafeeafaffffffffeaafafffffffefaaeg14/aaaafeaaaaffffffffb",
  "faaefeabadd9bfffc8fffffffffcf9fffcd9effecffffcc8ffffc8affcd8afffffffffcfeffcc8afffffff",
  "ffc8affcc8affffffffefffffcfcag26/cffa8aeefa9feeff8fdefacceffaaafffffffffbfdfefaa8fffff",
  "ffeff88eefaaeffffffcfffeccffa88dfbb99efbf99g12/cfaafaeffedfcfaf98ffaad8cfaa9afffffffff",
  "a9ccfabb9ffffffffea98cfaa9fffffffefbfbfffffffdd9fb9ecafa8g12/cdffeeed9fafcf8fb8dcffe8g",
  "13/cffafdd9fb9ffffffff9fb9cc8fafffffffcf8fa8cfcfa8df9b99ecaf88ffffffee8a8fcdceceeebaff",
  "cccf88dcfaf8fd9b9bfffffffcfa8dcc9aa8fffffffc8a88cc8a88ffffffcf8fa8cd8b88dddfffec8ff8ff",
  "ffffcfcfffcdcffeecbbffcc8fffdf8bf8g13/cfffccc8ff8fffffffc8ff8cc8bf8ffffffcf8ff8g115/d9",
  "f99fe8f98fffffffe8e8fff8a8bfc9a8ffcff88fc8fc8ff8e8afffffffcfa8cfc8aaaffffffff8a88fc8f8",
  "8g10/a8fd8a88ffffffec8f9fffffffce8affffffffec9a9fcc8f9ffc8ag15/cfa9ffcfabffffffffccedf",
  "cccedfffffffcf8fbfcd8b9fdd9b9bec9f8affffffce9f8fcdfa8aecfa8fecdfeedc9ecacc9a8afffffffd",
  "fa9ecc9aaffffffffc9b8acc9a8affffffdf9fbbcd9afadd9b9fec8f8fffffffce8b8fcf8a8fec9b8fcc8f",
  "8ffebag15/cfe8fcc9aag13/cc8a8fffffffdf9fbfffffff"]

/-- Packed bitset 23 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask23 : Nat := sunMask% [
  "ffbfffeeafeaffffffeeafffefefeeeebfefefafeaffffffeefffafffffffefffeffbffbfffffffeafeaef",
  "afeag12/efafeadd9f99ecaf88ffffffcf8e8fcd8e8afd9f9fcc8f98dc8ec8cc8e8afffffffdfe8ccc8ef8",
  "fffffffc8f88cf8f88ffffffcf8faaed9e88dd9b9fed8f89ffffffce8a8ffd8f8afd9b9feeafabdc8ac8cc",
  "8a8afffffffffa8fcc8aa8fffffffeafaadd9b99ffffffff8faccd8a88fd9b99g12/ce8a8fcdcfcfefba8f",
  "ccfffcdd9bf9cc8a8ag12/ccfaf8fffffffc8a88cc8a88ffffffcf8fa8efaaaaffffffedff8ag12/cd8a8a",
  "ef9a8fcdff8affffffcdaa8afffffffdfa8ecd8baafffffffd8a8add9b9bffffffcfafabdd8a8addfb99ec",
  "ff98ffffffcefbffcdfa9aecff8g13/eefaaafffffffcfa8fcdffa8g12/ccfeecffffffcfffa9cdff88dd9",
  "bf9ed8ff8ffffffcf8affcd8afaed9affcffff8fdfaf8g13/dfffccd8af8fffffffd9af8cf8affffffffcf",
  "8ff8cdfff8fddb9beccf8bffffffeeca8ffdfbbfffffffedcf8ffccacaecea8afffffffdffffffdbbfffff",
  "fffccabg15/cfaaedfa9afddfddec8f88ffffffee8a8fed8f8aef9a8fec8fa8fcaae8ec8ffafffffffdff9",
  "cec8af8fffffffe8a88ecaa88ffffffef8fa8ed9a88ffffffedafacffffffcf8b8fcd8b8effffffcc8f8cd",
  "cabccccfb8efffffffcfb9cdd9bbdfffffffd9f9dcc9b8cffffffcf8fafcd8b8cg108/dd9fd9ef9fc8ffff",
  "ffcf9fcfed9eeaec9ecfcc9fcfdc9ec8cc9edafffffffffedccd9ee8fffffffc9fc8fc9ecfffffffcf9fef",
  "cfffc9ffffffff9f99ffffffcfcecfdf8a8aef9aafff9f99ffffffcf8a8afffffffffa8cff9bb9ffffffff",
  "eeccg12/cf8fafcf8af8ffffffefcfcfffffffcfcecfcfceceefdecfcfcffcdfcfcccffeceg10/ddcfceec",
  "fffffffffecccffeccffffffcfefeg116/d9b99ecff88fffffffe8a8ffffffffc9a8ffd9f99fc8fc8fdfa8",
  "afffffffefa8cfd9bb9ffffffff8a88ecceccffffffef8faaefaaabdfdfddfccfcfffffffcfcfcfcdcfcee",
  "cdfcfcfcfdcdcffcecccfcffffffffcffcccccffcfffffffccfccg12/dfcfefcdcfccddfb99fccffffffff",
  "fceff8fcdcf8aecfa8fcccf88fccac8ccca8afffffffcfa8ccccfaafffffffcca88g12/cfdfa8cdca8fffb",
  "bbbeeafabffffffeeeeefffabaaefbaafeeafaffffffffeaafafffffffefaaeg14/aaaafeaaaaffffffffb",
  "faaefaabadd9bfffc8fffffffffcf9fffcd9affecffffcc8ffffc8affcd8afffffffffcfeffcc8afffffff",
  "ffc8affcc8affffffffefffffcf8ag26/cffa8aeefa9feeff8fdefac8effaaafffffffffbfdfefaa8fffff",
  "ffeff88eefaaeffffffcfffeccffa88dfbb99efbf99g12/cfaafaeffedfcfaf98ffaad8cfaa9afffffffff",
  "a9ccfabb9ffffffffaa98cfaa9fffffffefbfbfffffffdd9fb9ecafa8g12/cdffeeed9fafcf8fb8dcffe8g",
  "13/cffafdd9fb9ffffffff9fb9cc8fafffffffcf8fa8cf8fa8df9b99ecaf88ffffffee8a8fcdceceeebaff",
  "cc8f88dcfaf8fd9b9bfffffffcfa8dcc9aa8fffffffc8a88cc8a88ffffffcf8fa8cd8b88dddfffec8ff8ff",
  "ffffcfcfffcdcffeecbbffcc8fffdf8bf8g13/cfbfccc8bf8fffffffc8ff8cc8bf8ffffffcf8ff8g115/d9",
  "f99fe8f98fffffffe8a8fff8a8bfc9a8ffcff88fc8fc8ff8a8afffffffcfa8cfc8aaaffffffff8a88fc8f8",
  "8g10/a8fd8a88ffffffec8f9fffffffce8affffffffec9a9fcc8f9ffc8ag15/cfa9ffcfabffffffffccedf",
  "cccedfffffffcf8fbfcd8b9fdd9b9bec9f8affffffce9f8fcdfa8aecba8fecdfeedc9acacc9a8afffffffd",
  "fa9ecc9aaffffffffc9b8acc9a8affffffdf9fbbcd9afadd9b9fec8f8fffffffce8b8fcf8a8fec9b8fcc8f",
  "8ffebag15/cfa8fcc9aag13/cc8a8fffffffdf9fbfffffff"]

/-- Packed bitset 24 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask24 : Nat := sunMask% [
  "ffbg15/eeafffffffefffffffefffeeffffffeffffeg26/efeg21/bg13/ddg10/cffffeafff9fffffff9ff",
  "fceffffcffeg14/affeffffffffcf9cffffddg14/9f9g111/9f9dg12/ceff8fffffefffbb9fcfffffdfdbf",
  "dg32/ca8cffffddg14/bbbg11/dbg12/dffa8bff9b9fcfff8affffffcdeecefffffffdffceg14/ea8ffdfb",
  "9g14/d9b9bffffddfffffdg15/a9bffffdg29/dfffffeag17/dg16/dbffbffffddg12/bffdffbffffffffd",
  "ffffbfffbfbg13/dfffffffffbffffffffdbfffffbg15/dfffbffffbbfffffbffffffffeaag17/bffeefeg",
  "33/eabg27/dfddg12/eedecfffffcbffffffefffecg19/dffddeebffbfffffffffa8fffffd9g13/dfb99g1",
  "8/efabaffffbafffffffefffafffabefeffffeg11/eg16/bg21/bbbg109/df9ff9g14/9g10/ddg10/e9ef9",
  "cddefeg11/dfffffaffffffffdffcg42/efeeeffffeefffbfbfffffbg10/eg16/bg11/eeeg21/bg11/dfdf",
  "ffffffefcfcfdfffdfffffffefffffdfcfcdffffdg11/ddefffeefffffffffeccfffffdg128/bfbg27/bbb",
  "fffffbbfeaffbffffeefffffffeffeeffbffbffffffffefabg20/bfbbdfdfddffdfdg17/cg11/dddeffcfc",
  "ddfcffffffffcffcffefffeffffffffdfccg19/ddfdddffffffddfffffffffcfffefdfffebfdffffcfffee",
  "feceefcdfefffffffffcfffefffffbffffffffdffdg19/ddbffffbfbg28/bbfefffafffffffffeg13/eg15",
  "/ebag22/bbg136/efffffbffeg11/effeg15/efffag35/bg108/dffffdfdfffdg12/dg11/dffffddg42/dg",
  "24/dfddg16/dg13/dg48/dffddg13/ddfdfdfdffffddffbffffffdfdg15/dfffffdfdbfbg13/dg18/dffbf",
  "ffbfbg128/9fdg16/edffffefffd9bffffffdfff9fdfffcedg11/dffeg12/eag21/d9bdffffffffddfffff",
  "ffffcf8g10/d9bffdffffffeaag34/cefffdg17/dfbffdf9f9fffdfdbg21/b9fefffeedffeefffdeceg10/",
  "deg14/dfaefffbbbg14/9bfbg19/eafafffffafffbfbfffffafffbg16/effefffbfbg37/"]

/-- Packed bitset 25 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask25 : Nat := sunMask% [
  "ffbg17/eg15/effffeffffffeffffeg65/dg15/eg12/bg12/eg14/affeg10/bffffffdg128/bf9g27/bb9f",
  "cfffffdg38/ebg137/ddfffffdg22/dg36/bg17/dg39/bffdg11/dffffffffbfbg23/bfffffffffbg31/bg",
  "14/eg22/eeg67/ddg13/effdffffffbg11/cg25/ebg12/b9g45/eg32/eg164/bff9g41/9edfffeg17/bg56",
  "/effffffeffffbfbfffffbg27/bg12/eg36/dfffffffffefffffffdfffffffefffffdfefddg18/eg15/dg1",
  "66/bbfffffbbfeeffbg23/bg10/bg73/eg59/dg23/dg11/cffffeffeeffeg22/bg38/bfbg28/bbfffffbff",
  "fffffffeg30/bbg160/efffffbg17/eg19/ag149/dfdg33/dg219/bg41/bfbg153/efffdg19/eg15/eg13/",
  "ag33/dg12/eg10/dbg10/eeag39/dg32/dg23/dffffffefffeg81/eag87/"]

/-- Packed bitset 26 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask26 : Nat := sunMask% [
  "ffbg15/eeg60/eg49/dfffffbg11/bfffffffffcg17/affeffffffffcffcg134/9ffdg12/ceg12/bg11/dg",
  "35/dg61/bg13/ddfedeg33/bbg24/dg21/a9fffffdg36/ag44/dg12/bfffffbg13/bg29/bffffffffdg47/",
  "eag58/eg45/eedeffffffdbg11/eg24/eebg12/ebffffffbg45/bbg11/bfffbfffeffffeg28/bg135/9ff9",
  "g14/9g11/dg11/9fffeffefeg17/ag11/dg42/effeg29/eg29/eg244/bfbg27/bfbfffffbbffbg23/bffbg",
  "36/dfdffdg40/dfdddfdg14/eg12/dg27/dg17/cfffffdffffbg11/effdg26/bg40/bg29/bfffffbg41/bg",
  "160/eg20/eg18/efffeg144/dffffdfdg16/dg88/dg16/dg85/dfdffffdg10/dfdg23/dbg34/dffbfffbfb",
  "g128/dg24/effffdg17/cedg14/eg12/eeg33/ddg23/9g11/bbg34/cg27/dfdfffffdfdg23/bffffffeg38",
  "/dfbefffbbbg37/eafbfffffbfffbfbfffffbfffbg23/bfbg37/"]

/-- Packed bitset 27 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask27 : Nat := sunMask% [
  "ffbg15/eg17/effffeffffffeffffeg65/dg15/eg12/bg12/eg14/affeg11/cg134/bfbg13/cg14/bbfcg4",
  "4/abg138/dfffffdg15/a9bffffdg36/bg57/bg14/dffffffffbfbg23/bfffffffffbg30/bbg14/eabg58/",
  "abg30/dg12/eefefffffffbffffffeffffcg24/eebg12/bbg43/efeg15/eg16/eg164/bffbg41/9cdfffeg",
  "17/bg11/cg42/efeefffffeffffffbfffffbg27/bg12/eg36/dfffffffefefdfdfffdfffffffefffffffff",
  "ddg18/eg16/cg165/bbfffffbg41/bg133/dg23/dg11/cffffeg29/bg40/bg28/bbfffffbg40/bbg160/ef",
  "ffffbg14/effeg19/eg149/dg35/dg43/dg130/dg10/bffffffdg17/dffffffffbg37/bfffbfbg153/efff",
  "dg19/eg15/eg13/ag44/cfag10/dfbffdffffffffbg35/efffdg22/dg33/dfeffffeg85/eag87/"]

/-- Packed bitset 28 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask28 : Nat := sunMask% [
  "g18/eeg20/eg39/ag21/efafffffdf9dffafeg11/8fffdfbg11/bffffffffddf9ffffffffdffccfccffcff",
  "ffffff8ffcg19/dff8g111/dg15/cefag10/bffffffffefd9bfffffafeg26/9ffffefffeg12/efbbfeg10/",
  "eg21/9fcfffffeeffffffddfecefffffffdffceefdfeg32/d9bcaffffddffffdg23/cg29/efffffe8g34/c",
  "fffffffff9g11/dbffffdbg13/bg26/dffbffffffff9ffffffbg19/bffffffecefcffffffffeefcffffbg1",
  "5/dffdg14/dg18/eg45/eefe8fffdf9bg10/eeffbg16/dffddfcdffcfffffffffefffffffag12/ed9b8aff",
  "ffffefag18/bbg11/afffbbfffffbbeg11/eg14/bffffffbag13/efaffeg110/dff9g14/9fffffdffffedg",
  "10/d9fffdddefag11/cfddg11/dff9g42/effeeg15/bfbg10/aag28/eg22/bbg222/bbg34/bbfffffffffb",
  "bg11/efffffbbg13/eeeeeg14/efabdfdfddfddfdfffffffcfdfefffdfffffdfcffffffeffffdfdddfdg13",
  "/eg13/dg22/ddfdddffffdg12/ceff8fffdf9bfeffcfffefaafddg21/ecdfeag30/edcb8fffffbfefag19/",
  "bfffffafffefag10/ag12/eg15/eeffffeeeg13/efebbfdffffffcafffffffffdg12/eg11/dffffddg11/d",
  "fffffdg12/affffeg16/eg32/bbbg10/affffbfffffbag14/effbeg35/bg108/dfffb9ecag23/bfbfffeff",
  "eg25/dffbfffffffffbff9g24/dfdffdecg10/eeceeffffffffeg36/dffdg13/eefeeg12/edcfecdfdffff",
  "dg10/dfdg23/dbg15/dg18/dffbfffbfbg128/df9fffffdg10/e8fffff9ffe9fffffffefffffffffce8g11",
  "/effcffafffffffffeefffeefeg14/d8b9ffffffffc8fdg20/e9fbfffafbffd9bg18/dfffffbfffffffffc",
  "ffffeeeg15/d9bbfdfdf9bg28/bffffffeffffdg14/dffdg15/dffafffaaag24/eddfcfffffffdedfcfffd",
  "fdffedfcfffffeg20/dffcffcffeg14/eg22/"]

/-- Packed bitset 29 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask29 : Nat := sunMask% [
  "g18/eeg60/eg21/efefffffdfddg16/cfffdg22/ddfdffffffffdffcg15/dg22/dffcg111/dg15/ceg23/d",
  "dffffffffeg26/dffffeg21/eg48/ddfeceg10/eg38/ddfceffffddg58/eg41/cg21/dfffffdg100/eefcg",
  "23/dg33/eg45/eefecfffdfdg32/dffddg15/eg20/efdfcg54/eg48/eg118/dg14/dfffffdffffeg11/dg8",
  "2/effeeg28/eeg28/eg306/eg39/efefffffddg20/dg21/dddfdg27/dg22/ddfddg18/eeffeffffffffeg7",
  "0/efeg54/eg29/eg20/eg36/eg70/eg57/eg168/dg120/eeg65/eg17/dg22/dfdg23/dg16/dg156/dfdg16",
  "/eeg27/dg13/eg123/cffffeeg16/ddg49/dg17/dg15/dffffffeg39/effdffffffffeg29/dffcg20/eg22",
  "/"]

/-- Packed bitset 30 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask30 : Nat := sunMask% [
  "g18/eeg60/eg21/efag25/8fffffbg21/dg13/cg15/cffcg22/8g111/dg15/ceg12/bg10/ddffffffffeg2",
  "6/dffffefffeg12/efbffeg48/ddfeceg10/eg38/d9bcaffffddg28/eg71/cg81/dg26/bg19/eefcg20/df",
  "fdg14/dg18/eg45/eefecfffffdbg14/bg16/dffddg15/efffffffag12/effb8ag27/bbg22/bbeg33/beg1",
  "3/eg118/9g14/9g10/eg11/d9g20/dg17/9g42/effeeg28/ag29/eg246/bg47/bg11/eg20/efeeeg14/efa",
  "bdfffddg40/dfdddfdg27/dg22/ddfddfffffdg12/efffeg11/eg69/dbafffffbg29/bg16/bg53/bbg32/e",
  "g48/eg21/eg33/bbg21/bbg54/bg108/dfffb9g26/bfbg78/dg12/eeceeffffffffeg53/effeeg13/ddg21",
  "/dfdg23/dbg15/dg18/dffbfffbfbg128/dfdg16/edffffffffeg18/cedg27/effffeg53/ebg47/cffffef",
  "eg15/dffffffffbbg40/dg17/dg15/dffefffaaag37/effdfffffdffeffeg26/dffcg20/eg22/"]

/-- Packed bitset 31 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask31 : Nat := sunMask% [
  "ffbg15/eeg12/bg16/eg29/eag21/efefffffbff9ffffdfffffffffeffffd9f9bg13/dfffffddfbbffffff",
  "fdffdg14/c9ff8ffefbbg13/dffdg111/bfbdg12/eeffffdddfffffbfbffffffffd9fffdfffbg26/c9ffcf",
  "effbfffffffffdffffffffeg48/ddfbdg10/eg25/bg13/ddfdeffffbdg13/efffffffb9fffffbg14/efag1",
  "1/eg37/dffffddfffffdffdg17/9g38/dg41/dffffbffddfdffffffffeeebffdfbbg15/dfdffdffdffffff",
  "ffdg17/ccag16/cfffefffdg19/eefeffff9fdbg13/dbbfffddffafffffffdffddg13/efafcffffbbfffff",
  "fff9ffcefdfdcg27/bbg16/bfffffbbeg29/dfffbg14/effffdg110/bffbffffdfffffffefbffffd9ffffe",
  "bg10/dbfdg16/edg18/bfeg12/dg27/effeg29/afefffffffffeg17/efeg244/bbg13/efag27/dffdg10/e",
  "g34/cffeffefffdffffdg19/ddg19/dfdddfdg26/cdg22/ddfddg102/efefffffffbbg13/effffffffbfff",
  "ffbg14/efbfbg27/afffffffbg12/efffffffbg17/bg10/eg12/bfffffeg28/eeg21/efeg31/bbfeg19/ab",
  "bg47/efffffeffbfbbffffdg15/bffbg20/ee9afffffffffeddg15/afaffeag10/bg11/bfb9fdg16/ddfff",
  "fffbfbffffffffdg36/9ff9ffffbfffffffffbfffffffffdg17/eeebg21/dfbg39/eefbfffffffffeg16/d",
  "dfffffffffefefffdddg17/dbg15/dfffdg14/cffaffebfbffffffffcffdg116/bff9ffffdfffffffffeef",
  "fffbbfbfebg28/dffddg14/effefeeffbg11/cfffffefffffffddfdg20/eg47/ccffffeeg11/efffedefff",
  "dfbffbffdfdfffffffefbfbg11/bg11/dfdfda9afffffffffedg15/9bfffffabbffffffffbg16/ddfdg50/",
  "dffdg33/dfffffffff"]

/-- Packed bitset 32 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask32 : Nat := sunMask% [
  "g18/eeg60/eg21/efeg31/bg21/dg13/dg15/dffeg22/dg127/eeg12/bg10/ddg35/dffffeg12/dfffffff",
  "feg48/ddfbdg50/ddfdeffffbdg13/efffffffb9fffffbg16/ag49/dffffdffffffdffdg56/dg41/dffffb",
  "ffddfdffffffffeeebffffbbg15/dfdg14/dg18/cg17/dg144/bbg16/bfffffbbeg33/bg14/eg118/bg14/",
  "bg10/ebg10/dbg38/bg14/dg27/effeg29/ag29/eg246/bbg13/efag76/effeffefffdffffdg40/dfdddfd",
  "g27/dg22/ddfddg112/bg29/bg16/bg87/eg48/eg21/eg33/bbfeg19/bbg48/eg118/b9fdg16/dfffffffb",
  "fbffffffffdg39/9ffffbfffffffffbg27/eefbg63/effbg26/dg36/dbg15/dg25/bfbffffffffdg138/ef",
  "ffffffffeg29/dffdg15/effefeeg14/efffffefffffffddfdg20/eg48/cffffeeg21/dffffbg16/bg11/b",
  "g11/dffffebag10/dg15/dffffffabbg25/ddfdg50/dffdg33/dfffffffff"]

/-- Packed bitset 33 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask33 : Nat := sunMask% [
  "g18/eeg60/eg21/efeg23/eg28/ddg10/dg18/dffeg19/dg130/eeg24/dg35/dffffeg12/dffffffffeg48",
  "/ddffdg10/eg39/ddfdefffffdg13/effffffffdg22/eg11/eg37/dffffdffffffdg20/dg38/dg41/dg19/",
  "eeg23/dfdg14/dg18/cg17/dfffffffdg19/eefeffffdfdg32/dffddg15/eg16/dfffefdfdeg53/eg48/eg",
  "139/dffffeg11/dg54/dg27/effeg29/efefffffffffeg17/eg261/efeg27/dffdg10/eg34/dg14/dg20/d",
  "g21/dddfdg27/dg22/ddfddg189/eg20/eg36/eg18/eg278/dg37/dg39/dg42/eeg23/dg41/eg40/efeg23",
  "/dg16/dfffdg20/eg11/dffdg302/cffffeeg16/dg50/dg33/dffffffeg81/dffdg43/"]

/-- Packed bitset 34 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask34 : Nat := sunMask% [
  "g80/eg77/dg29/dg159/dg23/dg107/dfffdg51/dfdffffffdg22/dg22/eg11/eg42/dffffffdg20/dg38/",
  "dg41/dg44/dfffffffdg27/cg25/dg27/dfdg21/dffeg10/ddg38/dfdg54/eg188/dg36/eg95/efeffffff",
  "fffeg312/dg10/eg49/dg20/dg21/dfdfdg51/dfddg266/eg215/efdeg10/ddg20/eg45/dg215/dfdg17/d",
  "g20/dg20/eg317/cg78/efeg26/dffffffeg84/dg43/"]

/-- Packed bitset 35 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask35 : Nat := sunMask% [
  "ffbg15/eeg29/eg30/ag21/efeg23/eg29/dg29/dfffffeg131/bffdg12/eeg24/9g35/bffffeg12/dffff",
  "ffffeg48/ddfbdg36/bg13/ddfdffffffdg13/efffffffbdg20/efag49/dffffddfffffdffdg98/dffffff",
  "ffdfdffffffffeeeg22/dfdffdffdg27/cag16/dfffefffdg20/efeffffffdbg15/bffffdffbg27/afcfff",
  "ffbffffffffdffdffdfdcg27/bg23/bfeg29/dfffbg19/dg110/bffbffffdfffffffefbffffdg17/dbfdg5",
  "1/dg30/eg29/bg29/eg247/bg13/efag27/dffdg45/cffeffffffdffffdg19/dg20/dfdddfdg27/dg22/dd",
  "fddg159/bg29/bg76/eg29/eg21/efeg32/bg23/bg47/efffffeg110/bffbg18/ddg17/dg54/bg27/effbg",
  "21/dfbg39/eg30/dfffffffffefefffddg18/dbg40/effbffffffffeg233/dfdg69/cg17/efffefffffdfb",
  "ffbffdfdfffffffeg27/dfdfdfdag26/9bfffffafbffffffffbg107/dfffffffff"]

/-- Packed bitset 36 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask36 : Nat := sunMask% [
  "ffbg15/eeafffeg23/eefffag17/bfffffffefffeg20/bffbffdffdffffdfffffffffeefffffe9fff9g13/",
  "dffecefeg13/eaffefffffffefffcff9f9fffffffffcfbeffffbdg109/d9fb9g12/eebaffefffffffbbbff",
  "ffffffd9bf9g18/effffafffffffefa99dd9f9bffffffcfdfbfffbbbbg24/effabbfffbbg13/cdfa9eg12/",
  "efbfbag10/befdbb9bffffffdfbfbbdddb9bffffb9g13/efffffffa9bffff9g14/efag19/ag28/b9ffffdd",
  "fdbffdffdg12/bfffdfbffffbbg13/9g20/bffbfffffffffbfdg19/dfff9ffffbbg12/eeeabg27/ebbag25",
  "/efabg17/bbfffbbg127/efebbfdffbbg15/bffffffbbeg14/bfbg11/bddfbbffffffffcfafbfffffbdg10",
  "9/d9ffbffdfdfffffffffbfffedfefffd9fdffffffffd9fdbeefefeg12/effffag24/cfdfffdfffdg19/ef",
  "feg10/bg15/effefbg14/bffbfffffffffefeg12/efffffffbffbffffffffdfdfffffffefeeffdfffdg15/",
  "dfdddfffdg13/efeffefffffffffedcdfffdfffffffcfeg149/bbbfffffffffbg23/bfbg11/bg21/bbbfdf",
  "dffdg19/dffdg14/dffdfdddfdg14/eg11/effdg13/dfdfffdddfdddffffdffdg24/bg10/dffdg23/bg24/",
  "cfdff8dfdbffffffbbg27/bbg16/bfbg27/bbbg16/bffffbbbg18/effffffffeg17/bfffffbg15/eag10/e",
  "fafffffbffffffffeffffffffbg26/cfffdbg16/ddeffffbg13/efffeg24/cffffeffffd9g108/ddbfb9g1",
  "8/ddfffffd9fbffffffffdfff9g22/bg12/dfd9fbfffffffdf9fb9dfdfb9ffbff9g12/eeaaffcdfedfffbb",
  "g33/ebfbag13/d9b9bffffffcf8fb8dd9b99dddfffffdfffffffffefefffcdfffffdbbg10/9bf9g19/eaff",
  "ag11/adf9bfbffffffffaffbg115/ddffdffdg11/eefffffefffddfdffffffffddfddffcedeg13/efffeg1",
  "0/dcfddfdg12/cg14/dfdfffffffeeag10/d9b9g44/efedfdddfdfffffffffbfffdffbbfdd9fffffdfdfff",
  "ffffeeffbg10/b9ffffffffd9fdfccde9ag25/effbeffbbbbffffffffbffbdd9bffffbfbg13/eeafbfffff",
  "bfffbg11/bg22/effbg15/bg11/bfbfffffff"]

/-- Packed bitset 37 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask37 : Nat := sunMask% [
  "ffbg15/eeffffeg24/eg90/dg16/eeffeg29/cffffbfffffffffcfbeffffbdg112/bg13/eeffffefffffff",
  "ffbffffffffdg38/9g13/dfffffffffbg114/dg21/b9bffffdg16/ag54/ddffbfffffdg12/bfffffbg19/b",
  "g33/bg25/bffffbbg15/bbg58/ag18/bg133/efebfffffbg16/bffffffffeg42/efag119/bffbffdg15/eg",
  "18/d9ffbeefffeg42/cfdg27/effeg59/efeg20/bffbffffffffdfdfffffffefeeffdfffdg52/edcg12/cf",
  "eg150/bbfffffffffbg37/bg21/bbbg109/dffffdffdg35/dffdg50/dff8ffdbffffffbg28/bbg16/bg29/",
  "bbg17/bffffbbg157/eg47/effffefffffbg113/dg26/dg10/dfffdg37/dg15/dffdffdg108/dfdg41/9bf",
  "bg35/bfffbfbffffffffbffbg141/efffdg11/dfffffffeg74/efag10/ddbg47/efffdg12/bffffffbffdf",
  "dfffffdg25/dfffffffffdffffffefeg29/eg20/dg22/eafbfffffbg15/bg53/bfffffffff"]

/-- Packed bitset 38 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask38 : Nat := sunMask% [
  "ffbg15/eeg29/eg54/bfffffdffdg22/bg20/ecg32/cg22/bg111/9ffdg12/eeffffefffffffbg10/ddg53",
  "/dfffffbg51/cdfb9eg34/bg14/ddb9bffffbdg13/efffffffa9fffff9g14/efag49/dffffddffffffffdg",
  "98/bffffbg14/eeabg58/abg160/bbg22/bbeg28/bffffbg18/bg111/bffbg14/bfffeffeffff9g10/d9g5",
  "3/dg27/effeg10/bg18/eg29/efeg272/bfbg69/bfbfdfdffdg22/dg17/dfdddfdg50/ddfdddffffdffdg3",
  "5/dg53/dffdffdbffffffbg29/bg16/bg29/bbg22/bbg138/bg18/eg52/efffffbg108/dfbfb9g18/dffff",
  "fff9fbffffffffdg39/dffffbfffffffffbg27/efeeg76/effefddfdfffffffffdg35/dbg37/bfffbfbg12",
  "8/dg18/efffffeffffdg17/cedg63/dg23/dg48/eg26/df9fffffdfdg11/bg11/bg11/dffffebag28/beff",
  "fbbbffffffffbfffff9bg21/eg88/"]

/-- Packed bitset 39 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask39 : Nat := sunMask% [
  "ffbg15/eeffffeg24/eg29/eg30/dfffffffdfffffffffefffffff9g20/ecg28/effffffdf9fffffffffdg",
  "121/bdg12/eeffffeg60/dffbg67/ddfb9g32/dff9bffffffffbffffddfdfffffbdg13/efffffffa9g20/e",
  "fag49/dffffddfffffdffdg12/bfffffbg19/bg59/dffffbbg16/bg28/bbbg25/efag152/effbbffffbbg2",
  "2/bbeg29/dfffbg19/dg110/bffbffdfdfffffffffbfffedfeg15/dbfdbg50/dg27/eg34/bg378/dfdffdg",
  "19/dffdg14/dffdfdddfdg26/eg23/ddfdddffffdg38/dg53/dffdffdfffffffbg46/bg29/bg105/eg56/d",
  "bg16/dfeffffbg47/efffffdg110/bfbbg18/ddg17/dfffbg37/d9fbfffffffffbfffffdfffffbg17/bbff",
  "ddffdg57/bbbbffffffffbg17/dfffffffffefefffcdg18/dbfbg35/affdffbffffffffeg233/dfdg68/ef",
  "eg26/df9fffffdfdfffffffefffbg23/dfdfdf9ag32/bfbbffffffffbg117/"]

/-- Packed bitset 40 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask40 : Nat := sunMask% [
  "g18/efefffeg23/effffeg56/dfffffffdg17/dg17/dffeeg28/effffffffdfffffffffdg122/dg13/efff",
  "feg18/dfffdg173/dg13/effffffffdg20/efeg54/ddg103/dg57/eg25/efeg358/dg15/edfeg15/dfffff",
  "efefeg44/dfffdg23/eg64/eg348/dfdg22/dffdg14/dffdg32/effdg15/dfffdfdfdddffffdffdg35/dff",
  "dg50/dffcdfdg243/cfffdg18/deg52/efffffdg108/dg23/ddg17/dg41/ddg15/dfdg119/dfffffffffef",
  "efffcdg18/dg38/edfdg316/efeg26/dfdfffffdfffffffffeeg23/dfffffefffeg25/efffeg18/dddg111",
  "/"]

/-- Packed bitset 41 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask41 : Nat := sunMask% [
  "ff57f57e46df7e56d4ff77ffefcedeg12/6ff7f67e46d4g18/7ff7ffeecefe6e4fd4fe46f67e47ff7f57dd",
  "fd5fffdeefdf4c5fdfff7fffcdcfdfffffff4effdf6effff5c4g21/dfdfffcccfff4c4fdf4c4fff5c5fff5",
  "f5fff5d57f5ff77ff4c76d4ff77ffedcedeffffff6ef6f66e77fe5c46d4g18/5fd7ffcccedc5cffd44c66f",
  "6ffffffdd77d5fddffdff4fff7d5ff4ff7fffcdfffeffffffceffff6f7ff65d5ff7g24/efeffe4c4ff46f4",
  "ff65c4fff5d7ff57ff7ff5f57ff5d57d5ffffffdddfffffffff5ff7df7ff7f75d57d5g18/5fd7ffddffdd5",
  "d5fd55d57f7fd57f55f57d55f57f55e46dfce56d4ff77ffefcedfffffff4ff7d4ff77f75e46d5g21/7ffce",
  "eedc4e4fdf4e46f6dee7f45f77d55d57f55e46df4cf6d4ff77ffcfcedeffffff4ff6d46f7ff6g24/7ff7ff",
  "cccfdccccfdf4c46ffffffff7d57ddfd77f5fecedf6c57d6fff7fffdcedeffffff6ff6d67ff7f77cf6d4g1",
  "8/7fdffffccedcg12/7c47f47d77d5fffffffef6dffcf6d4fff7fffffedefffffffef7dcfff7f6ffffd4g2",
  "5/efedcfcffd4fef6f6fcf7f4fff7d5g216/dd77f75e46df4cffdfff77ffedcedeffffff6ef6d66e77f6g2",
  "6/d7ffffffff4c4fd6fc46f65f4ff6ffffff7f77ff7e76ff7e76ffff77fffffefeffffff7ff6ff7f77fe7e",
  "7efeg18/7ff7fffefefefe7fff7e76ff7ef7fe7f77ff5d57f55e56df5ef6d4ff77ffdddfdeffffff4ef6d4",
  "eefffe5d4fd4g18/5fdfffeeeefe4c4fd4cccefe5e47f45d5fd5g108/5d57fd5e46df4c56dcff77g14/4ef",
  "6ddffffff5d77ddg18/7fdg15/5f57ff5f47fcffffff5d57f5ffffffeef6f6ffffffcddedeffffff4ef6f4",
  "7e77f65d56dg22/7fffcdedf4f5ff56e57f65c57ff5d57d55f57f55f47ff5ff7f5g18/4ff7f4ef77f67f66",
  "f6g18/5fd7g14/5f57f75f57f45ffff55dfffddg14/7g14/5ff7f5ffffff5df7fdg18/7ff7fffdfffd5dff",
  "f55df7f75df7f5fdf7f5g114/5f46df4f56d4ff7fffcfcedeffffff4ff6ff6f7ff65f46d5g18/7fd7fffff",
  "fff4f6fd46f46f65fc7f4ffdffdg108/5d5ff75f7fdfdddfd7ff7fffddffdfffffff7fffff7ffff75d5fdg",
  "19/7g11/5d5fd75d5ff77f7ff75f5fd75d77f7ffffff5d57d7ffffffdddfdfffffff7ff7d77f77f7g24/5f",
  "d7ffdfdfff5d5fd75d57f75f5ff7ffffffdf57f7fe46ff4e56f4ff77ffcfceffffffff4ef6fe6e77f65e46",
  "f4g24/cfcefe4f4ff46e76f67e67f6df57f55d57f5de4fffdd57d5ff77g14/4ef6d4ee77f65c46d4g18/5f",
  "dfffdccffc4cffd44c46ff5c47f45d57d5g115/ecedf7cf6dfff77fffdcedfffffffeef6df6e77ffff46dg",
  "19/7ff7fffceedfffffff6c67ff7c67ff7f77ff5d5ff55e5edf4cded4ff7fffcddedeffffff4effd4fe7ff",
  "65cfed4g18/5fdfffccdedc4c5fd44c5ef67e7ff6ffffff5d57f57e66df5d57d5ff77g14/4ef7f46e7ff65",
  "cf6f4g24/cccedc4ccfd4cc46f7dc47f4ffffff"]

/-- Packed bitset 42 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask42 : Nat := sunMask% [
  "ffdfff7f5fff7f5fdeff7fffefffdeg12/6ffff7fe4fdg26/efffefffffffecff6ff5fffffdffdffdfffdf",
  "ffdf6fdfdg11/dg13/6effffdecg27/ceffff5fffdf4efffffedfff7g114/dfffdffffff7ffffeffffffef",
  "fffeg12/6ffffeddg28/efffff7fffff6g23/5fffff5fdfddg24/7ffff7dd77dg31/7ddfd75ff7fffd57f5",
  "5fd7d5ffdffdff5fffff5fddff7fffffffdg20/eeg40/eeff6fefff5ffffd5ffdffdff7g38/7g31/dfffdf",
  "dfffffdcg10/ddffdff7ff7ffffff6f7ffeg24/7ff7f7fef6g27/efeg16/67f67ff7f7g326/7ff75fdfff4",
  "fffffff77ffedfffeg12/7f77f7g36/5d5ff7fcc6f6ffcff6g12/7fffff7f7g27/7f7g38/effffff7g23/7",
  "f7fff7ffeg26/eeg34/effeff7f7ff7efeefffe67f7g116/7fff7f7g11/7g69/7ff7ffff77ffffffff5d5f",
  "ffffffffeffefeffffffddfedeg12/7ef7fedd57dg26/cfedffffffffedffefe57ff5fd7dd5ffff5df5fff",
  "7ffffdg24/ef7ff6g42/dfdff7ffdffc5ffff5ddfffddg41/ddf7g27/dffff5dfff7ddf7f7fdf7fffdf7f5",
  "g120/5f5fdcffffffcfffdeg12/6f7ff6ff6g35/7fff6fcff6ffffffffdffdg109/d5ff75f7fdfffffdfff",
  "ffffddffdg18/7dd5fdg31/5d5fd75ddff7ffffff5fdfdf7d7ff7ffffff5f5fffffffffddffdg13/7f77f7",
  "g37/ddfff5dd7f7ffdff7g11/7fffffffffefcfff7ffcffeg14/6ef7f6def6g26/cffefe5ffff7effefefe",
  "f7f7ffffffddffffdfffffdfffddg24/eefffefcfeg26/dcfffc5dffdffcfeffffffff5dffddg118/df7ff",
  "effff77fffdffdg21/7fdg26/cfeg11/7fffe7fff7ff7ff5d5fff5f5fdf4fdfdfff7fffcdffdg14/effffd",
  "cffdg25/ccffdf5d5fff6efffffe7g117/"]

/-- Packed bitset 43 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask43 : Nat := sunMask% [
  "g24/efffdeg12/eg61/dffdffdfffffffdg17/dg21/eg27/dfffffdfffdfffffffffdg122/dg18/effffeg",
  "12/effffeg173/dg22/dg20/eg47/efffdffffddg103/dg444/dg15/edfffeg68/dffeg212/eg225/dfdg2",
  "2/dfedeg13/efffeg34/dg14/edfffffffffdffffdffdg38/eg50/dffcdg245/cfffdeg12/effffeg59/dg",
  "133/dg58/dddg15/dfdg135/cffeg15/eg34/dfffffdg12/eg52/effffefffeg31/dg23/dg133/dffdg79/",
  "dfdfffffdg15/cdffdg14/efffffeg28/dfffdfdddg129/"]

/-- Packed bitset 44 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask44 : Nat := sunMask% [
  "ffffffffdg15/efffdg20/effdg51/dffdg28/dg20/ecg37/dffffffffedg118/dg22/eg131/ddffdg32/d",
  "ffdffffffffddffdffdfddfffffdg22/dg20/eg51/dffffddfffffdg97/ddffdg51/eg49/eg338/dg15/eg",
  "515/dg26/edg19/dfdfdg45/dg110/eg246/cfffdg188/dg22/ddg58/dddg17/dg27/ddffdg56/ddg105/d",
  "g12/eg236/dg14/dffdg23/dg55/dfffffffdfdg13/cg23/dfffdg31/dfdg129/"]

/-- Packed bitset 45 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask45 : Nat := sunMask% [
  "ffffffff5fffffffdeff7fffefffdg23/dg42/eg11/dg240/eg89/7fffffffdfddg29/7ff77g32/7fffd7g",
  "23/dg11/dg10/dg77/d5g47/7g56/dg48/7f7g57/7f7g330/7fdg11/77ffeg59/5f5fffffdg21/7g425/dg",
  "16/eg10/dg13/7fffffff5fdg39/dffeg59/7g54/7g56/7g32/7ffff7g15/7f7g124/deffffffeg22/7g17",
  "4/7fffdfffffdfffffffdfffdg18/7g36/5fdfdfffdg11/dfdg15/dg13/dg15/77f7g38/dg38/cg27/7f7f",
  "ff7g32/5ffff7fffffeg238/dg17/dg21/7fdg271/"]

/-- Packed bitset 46 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask46 : Nat := sunMask% [
  "ffdfffffdfffffdfdfffffffefffdeg12/efffffffdfdg42/eg11/dg233/effffffeffffeg12/eg77/dfdf",
  "ddg83/dffdfddffdffdffffffffdfddg10/dg21/eg41/eg13/ddffdg89/cg453/dfffffeg11/effffeg63/",
  "efeg135/eg77/eg242/effffeffffffdfffdeg17/effdfdg39/dffeg12/dfffffffdg33/effffeg44/dg15",
  "/dfffffdg77/dg22/dg120/dfdfdeg29/effeg41/eg11/dg113/dfffdg77/dfffffffdg11/dg17/dg13/dg",
  "63/dg30/efcfffffffffeg23/eg26/dfffffdffffffffefeg336/dfdfffdfdfffcfffdfffffffcfffdg23/",
  "dg29/dfdg131/"]

/-- Packed bitset 47 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask47 : Nat := sunMask% [
  "ffffffff57dfffffdfffffffefffdg51/dg11/efffffffff7f57fdg14/dfffffffffcfdg53/dfffefeg21/",
  "5ffff7ff77fffffedfff77g53/7ffffdfff7fffffffeffeffffffff77f5g20/7fffdg59/6f7g17/7ffffff",
  "fff7ff7g37/7g27/7fffffffd7f7ff7g23/dg10/ddfffffffffedg66/eg10/d5fffffdff5fffffffdffff7",
  "ffffdfdg18/7g27/7g28/5fddfffffdffdfdfffdfdefffffffffeg52/dffdg22/ddfffffffff7dffffefef",
  "ff7ffffffdg16/7f7g35/dfffff7fffffefffffffff7dg222/77f7fdfffffffff77ffefdeg14/7f77f7g38",
  "/6g27/7g13/77g53/7g28/77g326/5ffff5g11/effffffffdfdg13/7ffff7g56/5fd57ffff7g41/7g135/7",
  "ffffffff7ffff7g15/7f7g124/deffffffcfffdg18/7g36/eg10/eg128/7fdfffdfdfffffffdfffdg18/7g",
  "56/5fdf5ffff7g10/dfffffffdfffdg46/7ffffffff7f7ff7g23/7fff7fffffffcffffffcg20/7f7g36/6f",
  "fff7fffffeg12/dfffffffdfffffdfddg62/dffdefffffffeg11/dfdg117/dfdfffffdfffffffffdfdg73/",
  "7f7g111/7ffff7ff77ffffdfddg24/7ffff7g41/7g18/"]

/-- Packed bitset 48 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask48 : Nat := sunMask% [
  "ffffffff7g15/eg97/dg65/dfffffeg149/7g63/ef7g27/7g82/7g23/dg10/ddfffffffffedg77/d5fffff",
  "dff5g38/7g56/dffdffffffffdfdfffdfdg63/dg25/ddg15/efefff7ffffffdg16/7f7g35/dfffff7g15/7",
  "dg222/77f7fdfffffffff77ffeg17/7f77f7g38/7g27/7g425/dffffdg11/eg24/7ffff7g60/7ffff7g41/",
  "7g149/7g15/7f7g124/deffffffcfffdg55/eg139/7fdfffdfdfffffffdfffdg18/7g56/dfdf7ffff7g10/",
  "dfffffffdg100/cffffffcg20/7f7g36/effff7g242/dfdfffffdg85/7g221/"]

/-- Packed bitset 49 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask49 : Nat := sunMask% [
  "ffffffff7g93/7f7g17/dg11/dg53/dfffffeg29/77fffffeffff77g58/dg51/dg196/dg11/dg10/dg77/d",
  "5fffffdff7g12/7ffffdg48/7g28/5ffdg14/dfdg63/dg25/ddg15/efffff7ffffffdg54/dg21/7dg222/7",
  "7g13/7fffffdg17/77g40/6g27/7g13/77g53/7g29/7g331/dg20/dg77/5fd57ffff7g191/7g15/7f7g332",
  "/7fffffdfffffffffdg88/7g18/dg50/7g49/dffffffdg97/dfddg214/dg85/7f7g219/"]

/-- Packed bitset 50 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask50 : Nat := sunMask% [
  "ffffffff57dfffffdg11/dg51/dg11/eg14/dg14/dfffffffffdfdg53/dfffffeg26/7ff7g71/dfff7g10/",
  "effffffff7g27/dg59/eg70/7g27/7ffffffff7ffff7g23/dg11/dg10/dg66/eg10/d5fffffdg10/dfffff",
  "ffffdg20/7g27/7g28/5ffdfffffdffdfdfffdfdg63/dffdg22/ddg15/eg12/dg16/7g59/7g223/77g13/7",
  "fffffdg59/7g27/7g430/dg11/effffffffdg20/7g56/5fd77ffff7g41/7g149/7g15/7f7g124/deg29/7g",
  "36/eg10/eg130/dfffdfdfffffffdfffdg18/7g65/7g69/7g37/7fff7fffffffcg27/7f7g36/eg10/eg20/",
  "dfffffdfddg86/dfdg119/dg17/dg75/7g111/7g13/dfddg24/7g65/"]

/-- Packed bitset 51 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask51 : Nat := sunMask% [
  "ffffffff5fffffffdfffffffefffdg51/dg26/dg14/dfffffffffcg55/dfffffeg153/dg59/eg70/7g38/7",
  "ff7g23/dg11/dg10/dg66/eg10/d5fffffdg41/7g56/dffdfffffdffdfdfffdfdg63/dg25/ddg10/dffffe",
  "g12/dg16/7f7g41/7fffffefffffffff7dg222/77g13/7fffeg61/6g27/7g425/5ffff5g11/eg10/dg13/7",
  "ffff7g60/7ffff7g41/7g144/7ffff7g15/7f7g124/deffffffeg22/7g36/eg141/dfffdfdfffffffdfffd",
  "g18/7g56/dfdffffff7g18/dfffdg46/7g37/7g11/cg27/7f7g36/6g10/eg236/dfdg17/dg295/"]

/-- Packed bitset 52 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask52 : Nat := sunMask% [
  "ffffffff57ffffffddff7fffffffdg51/dg11/57g13/dg116/77fffffefcg54/dg11/5fffd54ff7f6fffff",
  "fff77g26/cg59/efffffeg31/dfdg30/7g24/7ff7fffffffd5f5fd5g27/efffffffdffffffefffdg16/7g3",
  "8/4fffff4ff7f6g10/d5g15/efcffffffffceg19/7g27/7g10/cfdg15/57fdffffffffdfdfffdfdg28/7g3",
  "4/dffdg20/7fd5fffffffff6dffffedg11/dg16/7g42/d7g15/7f7g222/7g13/7fffffdg57/5f7ff7ffdg2",
  "1/7f7g95/7g344/effffffffdfdg13/7ffff7g36/6fffff6ffff6ffffff7f7ff7g44/77f7g42/7f77f7g96",
  "/7ffff7fff7f7fffffffff7f7g116/47dfffdfdeff7fffefeg20/7g27/7ffffffffcfefffffe7f7fffffff",
  "fdg117/7fffdfffdfdfff7fffdfffdg13/7ffff7g24/7g11/5fdfdf5f5ff7ffffffff5fdg15/dfffffffff",
  "dfdfdg43/dff7ffffffffdfffffdfdg24/7fffffffcg66/cfffffeffffeg20/cfffffdfddg54/dg11/efff",
  "dg15/dfdg137/dg75/7g125/dfddg24/7g47/df57g14/"]

/-- Packed bitset 53 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask53 : Nat := sunMask% [
  "ffffffff57g10/7g203/77g74/5ffff5fffffefffffffff7g26/eg59/eg70/7g35/ddffffdg42/eg70/eg1",
  "1/7g86/dg17/dg11/dg36/7g37/dg23/7g330/7g13/7g65/7ff7g24/7g467/7ffff7g47/eg11/7g44/77f7",
  "g144/7ffff7g15/7f7g132/eg22/7g36/cg155/dg22/7g36/dfdg17/dg120/7g74/cg10/eg552/"]

/-- Packed bitset 54 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask54 : Nat := sunMask% [
  "ffffffff57g18/dg51/dg11/7g131/7g75/5fffddfffffeffffffff7g27/dg130/7g24/7ff7ffffffffdff",
  "fdg47/dg66/eg10/d5g26/dg20/7g27/7g10/dfdg15/5ffdffffffffdg36/7g34/dffdg20/7ffdffffffff",
  "f7dg17/dg16/7g42/dg16/7g224/7g107/7g472/7g47/6g11/7g45/7f7g44/7ff7g107/7fffffffff7f7g1",
  "17/7dg36/7g27/7ffffffffdg10/7g130/dg13/dfffdg18/7g36/dfdfdfff7ff7ffffffff5fdg29/dg46/7",
  "g41/7g74/dg10/eg20/cg63/dg31/dfdg137/dg75/7g153/7g49/7g15/"]

/-- Packed bitset 55 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask55 : Nat := sunMask% [
  "ffffffff57g10/7g59/dg143/7g63/dg11/5ffff5fffffeffffffff7g158/7g27/7ffffffffdg47/eg59/7",
  "g10/eg38/dg48/7g28/57g10/dg95/7ff7fffffffff7g35/7g59/7g224/7g107/7g472/7g47/6g11/7g45/",
  "7f7g44/7ff7g117/7f7g117/7g14/eg22/7g27/7ffffffffdg10/7g204/dfdfffff7ff7ffffffff5g78/7g",
  "41/7g74/dg10/eg536/7g15/"]

/-- Packed bitset 56 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask56 : Nat := sunMask% [
  "ffffffff57g10/7g72/7g130/7g75/dffff5fffffeffffffff7g27/eg59/eg70/7g36/dg47/eg59/5g22/7",
  "g26/eg59/cg17/5g441/7g77/5ffff7g24/7f7g95/7g411/6g10/effffff7g49/77f7g44/77f7g96/7ffff",
  "7fff7g11/7f7g116/4g11/7fffefeg20/7g36/efefffffeff7g126/7g13/7g21/7g41/dfdfffff7ff7ffff",
  "ffff5g120/7g74/cg343/7g153/7g49/77g14/"]

/-- Packed bitset 57 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask57 : Nat := sunMask% [
  "ffffffff57ffff76f4ff77ffffcefeg15/7f7fffeg34/cffcfff6feg128/77ffef77f6ff77ffefeg15/7f7",
  "7g43/6fff7f6ffffffff77g26/eg59/effffefffffeg20/57ffff57fdg27/7f7g35/ddf5ff5g24/dfcfffc",
  "f5ff5ff7fffefcg57/4f4fffffeef7ffffff7f7ff7g26/cg17/7g59/5g441/5ff7ff6ffffffff7ffeffffe",
  "g54/4ffff6fff6f6g18/7f7fff7f7g27/7f7g41/7g17/7g11/77ff7ff6g70/7ffffffeffffffff7f7g119/",
  "eg111/effffeffffffeffffeg12/7g41/5fffffff7ffeffffff7f7g11/efff7ff7f7g26/7ff7fffeg40/77",
  "f7ffffff7ffff7ffffffdg14/7g61/d5ffff5fff7g11/7f7g114/5f4fff4f5ff6ff7fffefeffeg14/7ff7g",
  "36/6f6ff6ff6ff7ffffffffdg117/5g13/7g26/7g36/5f5fffff7ff7ffffffff5g17/5ff7ffffffffdg17/",
  "7ff7g69/7ff4ff6f4fffffffffeg17/7f7fffeg32/4ffff6fffefefffffffff7f7g228/7ff6ffff77ffffd",
  "g24/eg41/7g10/7g219/"]

/-- Packed bitset 58 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask58 : Nat := sunMask% [
  "ffffffff5fffff76f4fff7fffffffeg15/7f7fffeg41/6g254/eg91/5fffff57g31/7g36/dffff7g26/eff",
  "fdf5ff5ffffffefeg57/5fffffffeff7ffffff7f7ff7g26/eg519/5g14/7ffeffffeg63/6f7g18/7f7fff7",
  "f7g27/7f7g59/7g11/7ffffff6g77/eg130/eg111/effffeffffffeffffeg54/5fffffff7fffffffff7f7g",
  "20/7g29/7g47/7ffffff7g11/dg77/5ffffffff7g128/7f4fff7f5ff6g26/7ff7g36/7fffffff6ff7fffff",
  "fffdg117/5g77/5fffffff7g11/5g17/5ff7g26/7ff7g72/4ff6f4g27/7f7fffeg32/5ffff7g558/"]

/-- Packed bitset 59 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask59 : Nat := sunMask% [
  "ffffffff5ffffffefcff7ffffffeg17/7f7fffeg41/efeg252/eg59/eg37/dg32/7g35/ddf5ff7g24/dfcf",
  "ffffdffdff7fffefeg57/4f4fffffeff7ffffff7ffff7g26/eg77/dg441/5g77/5ffff7fff7g20/7g35/7f",
  "7g71/7g84/eg247/eg66/7fffffff7ffeg56/7ff7g44/7ff7ffffff7ffff7g84/7ffff7fff7g11/7f7g114",
  "/df4fffffdffeff7fffefeg17/7ff7g36/efefffffeff7ffffffffdg117/5g40/7g36/5fdfffff7ff7ffff",
  "ffffdg17/dg29/7ff7g75/efcfffffffffeg23/eg32/4ffff7fffefeg248/7g303/"]

/-- Packed bitset 60 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask60 : Nat := sunMask% [
  "ffffffff57g10/7ffffffeg17/7f7fffeg41/6feg128/77g16/eg15/7f7g44/7fffffeffffffff77g86/ef",
  "fffefffffeg59/7g36/dg29/dfcg11/7fffffeg57/4g10/7ffffff7f7ff7g26/eg519/5ff7g74/5ffff7ff",
  "f7g20/7f7g33/7f7g59/7g11/77g83/eg314/7g10/effffff7f7g47/7ff7fffeg41/7f7g18/dg76/d5ffff",
  "5fff7g13/7g116/4g38/7g36/eg10/7g126/5g13/7g63/dg10/7ffffffff5g120/7g17/eg23/eg32/4g259",
  "/7g83/7g219/"]

/-- Packed bitset 61 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask61 : Nat := sunMask% [
  "ffffffff5fffff77f6fff7ffffdg18/7f7fffeg37/cfff6g130/7fffef77f6fff7ffffeg15/7f7g44/7fff",
  "7g98/effffeg32/77g31/7g36/dg31/efffef7ff7ffffffffcg57/4g10/7ffffff7f7ff7g26/cg17/7g501",
  "/5g14/7g62/cffffefff6g20/7fffff7f7g27/7f7g59/7g11/7g84/eg130/eg111/effffeg66/5g17/7f7g",
  "20/7g29/7g47/7g18/dg77/7ffffffff7g128/7f4fff6f7ff6g26/7ff7g36/6ffff6fffff7g126/5g77/dg",
  "19/5g17/7ff7ffffffffdg93/6ff7f6g33/eg32/4ffff6g15/7f7g540/"]

/-- Packed bitset 62 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask62 : Nat := sunMask% [
  "abbfaf277f2227362223b62267ff66677766g12/2f3222ffbfaaf7f666233226ffffffeffeee6ffe76fff6",
  "6affffffe377aag108/1f0ff01f5ff10f36f02fa2f2af89f8cfcdfc7f6ef6ffffffafaafaffcffafff5f52",
  "f00f6ffffff8f8cfc1ff9f1ff30f00f00f0dfadf8ccfffc40fff830ff2822fb2a6ef76e44f5ece2fb2ffff",
  "fff2ff32ag12/08f12cffffffbffbfb88f9b8f0f169fcf56cf2f72affffff204f1001041032a23af08130c",
  "ccddeg12/622a32ff5f11f5f45499999dffffff8a88f800f8f0f83070080090c00d10420f01236f23020f0",
  "122e223028f014645452f2af3ffffff222f23ff2f3bfffcfd8a888dffffffceeccf02f911f210418ec8894",
  "fa501f18f16036f02139f1363ff22018f02454f46676f6fffffff2fff22ff4f46f5ff46317f37ffffff8b8",
  "fca01ff12f11f42ffffff51ff22222fa2aaefaa2226a2ffffff33b3b36ff7ef2a2aa3ffffffa226a2ff2fa",
  "2f7f6e6afbaaeg12/22fabaf632e22f22a26627ag217/4f4f44aacf88814f0422afa2008f004e4f54322f2",
  "2ffffff22af22ff4f54fdff44000f14ffffffff8fcc00ff10f01f48888f20400f0022aff200cff20004f22",
  "2a2f26081f0efefff2ffaf2ffffffaa2af2fffff0fdfdff8888fcffffffcecdfcfffffff010f00800f0400",
  "5f4005f08805f2f111f9faaffaa009f08667f6e333f3fffffff223f2aff1f4cfffffff81f0dffffffcedfc",
  "ca0fff8f09f580c1f18f21f08f00f00f65f00f226f2f2f222fa8900f46f44f2aaf2g14/0ff0fdfd5df0000",
  "5fffffffac8d8fff810f01044fa0000fff501401fffc04ff2666ff6ffffffd99ffbcdcffe622ff2ffffff6",
  "6fff7fffff2fdfff6440ff7ffffffda8ffad0fff6f09ff24c4ff64f0ff2ffcf88264f00024400ffffff82f",
  "f0046454426ea22g14/4f00f7f444575115ffffff8ac8c8ffffffff52440b4140425500004f0ff2ef2f6aa",
  "72af2a32a0881184ff54f322b2affffff2623fafffffff5f54c80210cffffff8af9c9fffffff4554c88010",
  "840052844af02fffffff88c03g12/44cf4662aa22g14/8f02f5fc46589807ffffffcac8ca40ff12f09946c",
  "8880a51bd9f84ff20c4ff45ffffff26f6224ff54f44f54426fe22ffffff26f3f2fffff0ffffff04ff0cfff",
  "fff9ef8c82efa3ff4f06f0cf000fcff88820f2f915f3ff1153fa2b22f80816fc4f56faf2e2fffffffb3373",
  "fff0f2ff5f46f80002fffffffbaaaefb1f9bff5557fa800afe0052fff0ff80f4f5f0f0740ffffff5fd7554",
  "f47446f2b62ffffff2f2362ff1f51ffff440f23c4g12/0ffb50ff1341cf47f45f07c0ff0f80ff4f00ff848",
  "0fff666ffc544ff47f4ff2a22ffffffff26f2ff2f22fffcccff00c4ffffffff88c8fff810ff5040ff1000f",
  "ff528100f121f4f1f30fc12f3aa3230891af44df632fa33ffffff322a32ff8ff2f5fcd6100816ffffff9a8",
  "ada10f852f0185af808125f0f12g108/464f448acf8802062032a626828100464544666e6fffffff22a222",
  "ff0f00fffcccaa88ccffffff8b88e80ff850ff18402a02214305001fff13bfff995ff5113ff33f1ff11f5f",
  "f5553ffb3fffffffbff3f3ffff11fffdddfff915ffffffbffbfb1ff913fff1511ff511fff511f20f00f06f",
  "00ff0400f2a2a2ff8180f44544f22f32fffffff32622ff5f11f5fcf4ff8004fffffffa88c8f0f810f11151",
  "f80f00f00500g108/000f0f084ff000f40022e3aa04c100777777322e22ffffff262f22ff0ff0f5ff54080",
  "00cffffffaa88c840ff10f01043083002404528g108/"]

/-- Packed bitset 63 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask63 : Nat := sunMask% [
  "abbfaf237f2223362223b22267ff66677766g12/233222ffbfaaf7f666233226ffffffeffeee6ffe76fff2",
  "62ffffff633722g108/1f0ff01f5ff10f14f02fa2f28f89f8cfcdfc7f6ef6ffffffafaafaff8ffafff5f50",
  "f00f6ffffff8f88f81ff9f1ff10f00f00f0df8df8ccfffc00fff810ff2822f32a66f76e44f56c22fb2ffff",
  "fff2ff32ag12/00f12cffffffbffbfb88f9b8f0f169fcf56cf2f72affffff004f1001041032a232f08130c",
  "ccddeg12/222232ff1f11f5f45499999dffffff8a88f800f8f0f01070080010400510020f01236f23020f0",
  "122a223028f014645452f2af3ffffff222f23ff2f33fffcfd8a888dffffffcecccf02f911f210418a88894",
  "f0501f10f12014f02111f1323ff22018f02454f46676f6fffffff2fff22ff4f46f5ff46111f37ffffff8b8",
  "fca01ff12f11f42ffffff51ff22222fa2aaefaa2226a2ffffff33b3b36ff7ef222aa3ffffff2222a2ff2fa",
  "2f7f6e6afbaaeg12/22fab2f232e22f22a26227ag217/4f4f4488cf88010f0022af22008f00444f54322f2",
  "2ffffff222f22ff4f54f5ff44000f14ffffffff8fc800ff10f01f40080f20400f00222ff2004ff20004f22",
  "2a2f20081f0efefff2ffaf2ffffff2222f2fffff0fdfdff8888fcffffffcecdfcfffffff010f00800f0400",
  "5f0001f08005f2f111f1faaffaa009f08667f6e333f3fffffff223f2aff1f08fffffff01f0dffffffcedfc",
  "c00fff8f01f58081f18f01f08f00f00f05f00f226f2f2f222f08100f44f44f22af2g14/0ff0f5f555f0000",
  "5fffffffa88d8fff810f01040f80000fff501401fff404ff2666ff6ffffffd99ffbcdcffe622ff2ffffff6",
  "6fff7fffff2f5fff6400ff7ffffffda8ffa50fff2f01ff24c4ff64f0ff2ffcf88024f00024400ffffff02f",
  "f00464544226a22g14/4f00f7f444135115ffffff8ac8c8ffffffff50400b4100425500000f0ff26f2f222",
  "72af2a32a0081184ff54f322b2affffff2223fafffffff5f54c00010cffffff8af9c9fffffff4554c08010",
  "8400528408f02fffffff08c03g12/44cf4662aa22g14/8f02f5fc46509807ffffffca88ca40ff12f099424",
  "88802519d1f04ff2044ff45ffffff26f2224ff54f44f54426fa22ffffff26f3f2fffff0ffffff04ff04fff",
  "fff9ef8c826fa3ff4f06f0cf000fcff88800f2f915f3ff1153fa2b22f80812fc4f56faf2a2fffffffb3333",
  "fff0f2ff5f46f80002fffffffbaaaef91f93ff5557f88002fc0052fff0ff00f4f5f0f0740ffffff5fd7554",
  "f47442f2b62ffffff2f2362ff1f51ffff440f0344g12/0ffb50ff13414f47f45f0740ff0f00ff4f00ff040",
  "0fff666ffc544ff45f4ff2a22ffffffff22f2ff2f22fffcccff0004ffffffff88c8fff810ff1040ff1000f",
  "ff520100f121f4f1f10fc12f3aa32108912f44df632fa33ffffff322a32ff0ff2f5fc56100816ffffff9a8",
  "8da10f812f01852f808125f0f12g108/464f448acf8802042032a222028100464544666e6fffffff222222",
  "ff0f00fffccc8a888cffffff8b88e80ff810ff10400a00214305001fff139fff991ff5113ff33f1ff11f5f",
  "f5553ffb3fffffff3ff3f3ffff11fffdddfff115ffffffbffbfb1ff913fff1511ff111fff511f00f00f04f",
  "00ff0400f2a222ff8100f44544f22f32fffffff32222ff1f11f5f4f4ff0004fffffffa88c8f0f810f11151",
  "f80f00f00500g108/000f0f004ff000f40022a322008100777777322a22ffffff222f22ff0ff0f5ff54000",
  "004ffffff8a88c800ff10f01043081002400520g108/"]

/-- Packed bitset 64 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask64 : Nat := sunMask% [
  "bfffbfbfffbbffffffbbffbbg28/bbg12/bbffbg24/bg10/bbg216/ddg17/efffffefffffcg34/9cfdbg13",
  "/9dfdbffffffffdfdg120/bbffffbbffffffefffbbefff99ffffddefefffffffffefbfbbg11/ddfbf9dfff",
  "fffefefffdfff9bffffffffeffddfbfd9fbffffbbg15/bedg10/eg11/effffbg12/bbg15/bfffffff9bffb",
  "g11/bbbffbbbbffbbg12/bfffbbffffffeeefffffffffebbfbg13/affebg13/bfffbfffffffefeeg229/df",
  "bfff9fffffffbg18/eg10/eg15/dfdbffdffffffffeffffdffffffbffffceff9ffbff9bbffffbg17/ecfff",
  "feg18/ag16/88fcg21/dfffffcfefffbbffff9ff99fbffbfffffffabffbfacffb9eeg38/9dg17/bfbfffbf",
  "fff99fbff9g11/bdfffffffbffbffbfd9dfefffffeg26/ddg13/bffdg14/afc9fffff9dddffffdbfffbg12",
  "/ddfffbcdffffefeg27/ddbg10/aeg10/dbfffcceffffffffbg10/dg17/dg35/dffffddffffffffaeeg12/",
  "dffbfdfffbffdfbbffbg17/bbg42/abbfffffffffabfffbg12/efbfbbfbbfbbdffffbg60/dg11/cfefffff",
  "fffbffbfffcfaefbdfbfffffffbfdfffddffffffeefffbffffffeeg17/efffbg12/cfff9dffffffdffff9f",
  "ffffffdffffdffd9fffffbbg138/efffddg12/efbffbg12/afbfdg13/bg11/effffdffbfd9ffff99ffffbb",
  "fffffffffefffffdddffffffffeg11/bffbg10/ddffacddffffffffeedbfffd9bffffdfffbc99ffffff99g",
  "17/bffffbffdfffdfdg16/bg15/9ffdg14/9ffdfff9fffffdbdffdfbg115/ddfbffb9fffffffbfeffffff9",
  "9fffdddffeg10/bg14/ddfbacddffffffffeef9fffdfbffbfd9fbaeb9ffbf99g324/b9g16/bafffbbcfdff",
  "fffffffeg11/efffbg12/bafcfffffffffafefffdfffbf9fffbf9fdfbg114/"]

/-- Packed bitset 65 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask65 : Nat := sunMask% [
  "g324/ddg17/eg47/dg257/bffffbbg28/eg11/eg388/dfffff9g37/eg17/dfffdg29/dfffffffbffffbg42",
  "/ag41/dfffffefefffffffffdff9fffffbg19/eeg74/9g83/dg14/efddffffffdffffffdg23/cg37/bg27/",
  "cefffffffffbg10/dg68/ag14/dffbfdfffbffdfffffbg63/bg14/bg16/bfffffbbg78/eg10/bffbfffcff",
  "ffbdfbg33/eeg17/efffbg24/dffffbfffffffdffffdffd9fffffbg139/eg17/eg35/bg11/effffdffbff9",
  "ffff99ffffbbfffffffffeg16/eg29/bffdfffffffffedffffd9bffffdffffc99ffffffdbg31/dg16/bg33",
  "/9ffdg14/dfbg115/ddfffff9fffffffffeg12/dfffeg10/bg17/bbffdfffffffffefbfffffbffffd9fbff",
  "ffffbf99g540/"]

/-- Packed bitset 66 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask66 : Nat := sunMask% [
  "g324/ddg17/eg47/cfdbg26/dfdg120/bg17/bfffffddffffddg16/bg15/bffdg16/9g12/dffbffffbffff",
  "bbg16/edg41/bg23/9bg16/bffbfbbg41/bbfbg43/effeg229/dfbfffdfffffffbg29/eg21/dg25/cfffdf",
  "ffffffbffffbg17/edg23/ag41/dfffffffefffffffffbffbdfbg10/abffbfafffbg41/bdg28/9dfbff9g1",
  "2/dg15/dddg52/dg14/efcdffffffdfffffffbg60/bg28/eg89/bg17/bfffffbfffffbffbg62/bbfffffff",
  "ffbbg20/bfffffbg79/eg13/bfffcfffffdfbfffffffffdfffddg37/eg20/bdffffffdg12/dffffdffd9ff",
  "fffbg177/bg27/effffdffbfddffffbdg21/dddg38/acg11/edffffd9fffffdffffeffffffffd9g17/bfff",
  "fbg25/bg33/dffffff9fffffdffffdfbg116/dfffffdfffffffffefffffffdfffffdg13/bg17/bacfdffff",
  "fffffeg13/dfffeffffbffdg540/"]

/-- Packed bitset 67 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask67 : Nat := sunMask% [
  "g324/ddg64/ddg20/bg131/bfffffbg11/bfffffddg20/bfbg31/dfff9g12/ddfbfddfbffffbbg16/eg66/",
  "9bg344/dfbfffdg37/eg15/dg19/dffffffbffffefffdfffffdbfffffbg17/eeg23/eg41/dfffffffeffff",
  "fffffbfffffbg11/bffffbcg44/dg29/ddffffdg20/bffbffffdddg34/ddg13/bg17/afc9fffff9ffdffff",
  "fbg59/dg11/ag11/dbffffeg107/bg32/bg55/bg27/bfdg65/dg29/dfffffdfbfffffffbfdfffddg37/eg1",
  "6/dfffddffffffdg12/dffffdffd9fffffbg210/dffbffdffffbdffffbg16/dfdg35/dfffdfdfffffffffe",
  "fffffdbg10/cfdffffff99g22/bg25/bg15/dg17/dffffff9g10/dfbg116/dfffffdfffffffbfffffffffd",
  "fffdfdg13/bg19/dfdfffffffffeg10/bffdffffffffbffdg324/b9g17/bfffffdg23/eg29/bfffffdffff",
  "fbfffffbg118/"]

/-- Packed bitset 68 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask68 : Nat := sunMask% [
  "g324/ddg64/9dfdg14/dffdg237/bffffbbg58/bbg23/9bg344/dfbfff9g55/dg33/9fffff9ffffffbg17/",
  "eeg65/dfffffffefffffffffdff99fbffbg13/bcffbg41/9g18/bg10/9dffff9g28/dddg52/dg14/efcdff",
  "fffdffdfffffbfffbg13/dfffbg37/dbg28/efffffffffbg10/dg17/dg40/ddffffffffafeg12/dffbfdff",
  "fbffdg67/bfbg14/bg17/bffbfbbfffffbg60/dg13/effffffffbffffffdffffbdfbfffffffbg65/9g12/b",
  "fffffffdfffffffd9fffffbg177/bg32/dffbff9ffffb9ffffbbg15/dfdg20/bffbg14/bdfdffffffffeef",
  "ffffdbbfffffffffcfdffffffdbg22/bffffffffdg16/bg15/9ffdg21/bfffffffdffdfbg115/ddffffb9g",
  "16/99fffddg33/bdddffffffffeefbffffffffbfd9ffffbfffbfbbg540/"]

/-- Packed bitset 69 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask69 : Nat := sunMask% [
  "eg17/efffffeg41/eg11/eg246/cfffdg13/effffeeg40/ccfffdg12/ddfffffffffdfdfffdg114/dfdffd",
  "g13/eefffdeffdddfffddg13/eeg15/dfdfddffffffdefedfdfffdfffdfdddecefddfffddffcfffdg17/ed",
  "ffffdddg34/dg10/cfffffdffffffddfffffffffddffffefeg48/eg44/efeeg226/cffdffdffdffffffffe",
  "ffffcfffdffdffdg13/eg21/dg11/dfdfffffddffdffcffdfddffdeg23/ecg23/efeg14/ccfeg21/dffffc",
  "ffeffffffffecfffdffdfffffffffefffffecffdg38/cdfddffffffeeffddfdg11/cdfddffdfddfccffdff",
  "dfddg13/effddg37/cceddfffffffffeffffffdffddfddfecedfffffddeedfffffdg23/dg35/dg10/eg12/",
  "dfffeecfffffdfffffeg21/eeg82/ccdg16/effffccffdddfffdg31/dcffddffffffceffddfffffffddfdd",
  "ccdfdddfdffddg29/dg37/dg15/dfffffffdfffcfceffdfffffddfffddffffdg18/dffffdg30/ddfffdfff",
  "fffdffffdfffffffdffffdffffffdfffdg132/dfffddg20/eg17/eg27/cfcffdffdfddg108/dddfffdfdg1",
  "6/dfffffddg33/dddg15/ddfffffddffffddfffdfdg111/cecffddfdffdfffffffeeeffcefffdffdffdg13",
  "/efeg15/ecefdfffffffffefddfffffffdffdeefeffdfdffdg71/dg35/dg216/ccffffdg11/eeffffcdg23",
  "/eg16/ceg10/eeffffddg10/ddffffddg112/"]

/-- Packed bitset 70 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask70 : Nat := sunMask% [
  "g343/effffeg41/eg177/ddffffddg52/dfffffddffeffdffffddg24/edfffffdg46/eg12/dg18/eg323/e",
  "ffdfffffdg37/eg35/dfffffffffdffeffdg30/edg23/eg16/eeg23/dfffffffeg13/dg12/efffffefffdg",
  "49/eefffdg16/ddffffdg11/ddg16/ddg67/eeedg86/eg16/eeeg213/eg41/dg65/cffeffdfffffdfffffd",
  "ffffdg18/dffffdg42/dffffdfffffffdffffdg215/efffffffffddg108/dg30/dg52/dffffffdfffffdff",
  "ffdg119/dffffdfffffffffeffcffffdfffffdg32/eg12/efddg10/dfffeffdffffdg349/dg23/eg17/eg1",
  "7/dg11/dg118/"]

/-- Packed bitset 71 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask71 : Nat := sunMask% [
  "g24/eg323/eg193/dffdg22/dg20/eeg28/efedfffffffffdffdfefffdffffddg25/dg65/ddg471/edg23/",
  "eg82/efffdg49/effffdg14/dffdffdfdfffffffffdfddg16/dg52/eg15/eeg225/dg24/dffdg50/effdff",
  "ffffffddffdfedfffdfdffddg91/dfffffdfffdfffffdffffddffffdg79/dg15/dg132/dfffdg78/dg108/",
  "dfffffdg18/dg58/dffffffddfffffffffdfdg119/dffdg12/cg56/effdg10/dg119/dg216/dfffffdg17/",
  "cdg23/eg28/eeffffddg16/dg113/"]

/-- Packed bitset 72 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask72 : Nat := sunMask% [
  "g325/dg22/eg193/dffdg22/dg21/eg41/dfffdfffffdfffddffdg88/ddg10/dg460/eg24/eg41/dffffdg",
  "36/dffdg54/dfdg11/dffddffdfddfddffdffdfdg17/dg62/ddfffffffdfffffdg241/dfffdg63/dg15/dg",
  "91/dfffdfffffdfffffddffffdg84/dffffdffffffdfffdg158/eg53/dffdg108/dddfffdg77/ddfffffdd",
  "fffffffffdfdg119/dg75/dg17/dfdffdg349/dg23/eg166/"]

/-- Packed bitset 73 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask73 : Nat := sunMask% [
  "g325/dg23/eg40/dcg176/dffffffdg14/eg33/dfffdfffffddfffffddfffddg25/dfffffddg58/ddg344/",
  "dffdffdg20/dffdg13/eg42/dffdfffffdfffffdg24/eg24/eg17/cfeg21/dfffffffeg33/cffdg38/dffd",
  "ffffffffefffdg16/ddffdfdg11/ddg16/dg52/eg15/efedfffffdfffffffffdg23/dg35/dg10/eg12/dff",
  "ffeffffffdg135/cdffdg37/ddffdfffffffdfffdffffffffddfddcg11/dg29/dg65/cffeffdfffffddfff",
  "fdffffdg54/ddg10/dffffdfffffffdffffdg215/effffdffdffdg108/ddffffdfdg22/dg34/ddg16/dfff",
  "fffddfffffffffdfdg119/dffdg12/cg10/dg32/ceg11/efddfffffffdffdefffffdfdffdg325/dg23/dg2",
  "3/eg17/eg11/efffffdg11/dg118/"]

/-- Packed bitset 74 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask74 : Nat := sunMask% [
  "g216/7f7ff7ffffffef77f67ff7ffffeffeg20/effeg39/7f77ff7f7ffffffddfffdfffffdf4fffff7ff7f",
  "eeg27/eg30/eefffeg13/7g112/7f7fd57f7f7f4f5f557fffffefcfcf5f5f75g14/ef7g31/4ffff7fffff7",
  "cfffdf5fff55f7ff77f77f7ff7df57ffffffffcfcef55f5g47/dff5ff5ff5g11/5ff7g325/df7f75ffdffd",
  "c75fefffffffcfcfeeff5f75g13/7ff7eg30/efff76f7ffffcffffcffff75ffffff55g10/77f7ffeg24/ef",
  "eg26/dg12/4f6g14/7f7fffffdf7f7d5fdffffffffcffcfff7g16/eg50/5cff5f5dfd7f55f75f5df676f7f",
  "ffffffedfcfff7f5g53/77fcfefffef645ffff5f757ffff5ffff677ff6g13/dg17/6g35/cfffefcfff77cf",
  "ff67f5fffffffff777fff777777g12/777777g57/6f7ffff77ffffff777f7fffffffeeffeef7ff7feefffe",
  "5fff5g14/67ffeg37/effffeeff6f7f7fff57ff77fffffffedf47g12/5fdf57g55/7fff7cefece57ffdfdd",
  "ff7fd5ff7dg37/6f7feg24/dfffdf6eff7ff4f6ff5cf65ffdffddg110/7fff7f5fff6f5fd4g32/6g33/6ff",
  "ff6fffff7effffcffdffdff7ff7ff5f5dffffc6ffffffffcfceff5ff5g14/effeg28/dfffff5ffffff7fff",
  "f4cffff7f5d7fdf5fff5f7fffffffff7ffddfdffd7g17/7f7g29/df5dff5ffdg12/5f5g114/7ffffff4f56",
  "f67ff7fffecfffffdg16/ee6feg24/dfffff4ffff6ffffff6ef7f7df57f5g324/7f7fdf7d5fff74ffcffff",
  "ffffddfcf777g16/eg32/df7fffdff6ffff7effef755g111/"]

/-- Packed bitset 75 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask75 : Nat := sunMask% [
  "g335/dg13/eg218/cffffffdg14/eg33/dg15/dfdfffdg29/cffddfdg47/dfffffdffdg11/dg336/dffdg2",
  "0/dffdg65/dg55/eg41/dg41/cffcg71/ddffffdg26/eg113/dg53/dfffffdfffffdffffffdg141/dfffdg",
  "169/dfffffdg11/dffffdg66/dg12/dffffdffffffdg120/dg41/eg53/dg117/dfffdg17/dffdg59/dg12/",
  "dfdg134/eg23/eeg33/dg17/dfdg352/dg23/eg53/dg112/"]

/-- Packed bitset 76 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask76 : Nat := sunMask% [
  "g348/eg203/cfdfddffffffefffdfdffffdg48/dg15/dfffffdg17/dg11/dfffffdg47/dfffffdg457/dg1",
  "7/eg26/eg41/eg130/dfdffffeg12/dfffffdg65/dfffffdg202/eg26/effffeffffffeffffedfffdg103/",
  "dg65/dg17/dg89/dg127/dfffffdfdeg86/dg117/dfffdg17/dg55/dfffdg15/dfdg121/cfdefeg33/eg32",
  "/dg19/dg543/"]

/-- Packed bitset 77 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask77 : Nat := sunMask% [
  "g228/ef77f6fff7ffffeg66/7g103/eg138/6f7ff7ffffffffcg57/4g17/7ffff7g26/cg519/5g14/7g71/",
  "6g26/7f7g101/7ffffff6g10/dg197/7g84/7g26/effffeg11/eg72/7f7g20/7g96/dg77/7ffffffff7g12",
  "8/7f5fff6f7ff6g66/6ffff6fffff7g126/5g19/dg77/5g123/6ff6f6fff7g62/4ffff6g15/7f7g540/"]

/-- Packed bitset 78 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask78 : Nat := sunMask% [
  "g349/eg314/dg11/cg59/dffdg11/dg340/cfdfffffffffdg174/dg29/dffdffffffffeffcg94/efffffff",
  "ffeg89/dffffeffffeg73/cg136/efffeeg104/dg99/ddg83/cg11/dffdg123/dffcg107/eg11/eg84/dff",
  "fdg17/dg62/dg12/dfdg121/effefeg66/dg563/"]

/-- Packed bitset 79 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask79 : Nat := sunMask% [
  "g324/ddfffddffffdfeffaefffffffefffefdfffdg30/9cffbcffffffbfffffffffbg236/bffffbbffffbf",
  "ffdfffffffefffcefddfdg29/dfb9g14/dffffffff9bfdffffffffdg328/dffffdfbff9d89df9cffffff99",
  "ff9dg37/99f9g13/ddffddff9fdfd9ffacfdcfedbfffffbg17/eeg40/8cfcffffffffcg12/dfffffffefff",
  "fffffbffffffbffff999fdffbffff98ffcg38/cbfcg18/dffffffdfffdcffffccffffddfffffffafffffbf",
  "fbffafd8dfdffdg29/ddfdff9ffffffffaffffffffbffffffffafc8ffffdcffdfffff9ffffeefffeffffff",
  "f9fffffddg33/ecbg10/afffefdfffff99ffffcfffeefcfffffffffbfffddg18/dfffdg29/efdfddddffff",
  "ffaaffeeg13/bfdfdg16/bfefbfaeffffbg41/ef9fbffcffffff9fffdfffffffffdfdddffffccfcfecddff",
  "9g64/daffffffffeffceg12/d8fd8eddfddf9dffbfddffdg11/bg43/cfff8effffff9ffffefffffffdffff",
  "dffc8effffeefbffff99fffffd9ffffbffffddfffffdfdg32/999dffffffffbffffffdg11/9fdffffddfff",
  "fffffbfffffffdffcg46/cdffbfeg30/cffcfecffffbdffffbfffffbcfffffffffdfcffdffdg29/dff9cfc",
  "g11/efffdbdffdffdfffcfcfffdfc99ffffdfffffbbfffffbffffbffdfffdg34/99fdg21/9dffffdfdffdf",
  "dg115/ddfbff9dfbbfaffbfffffefd8dfffddg29/cdff9ccdfffffffbffeffffdfdff9fddfaffafffefeg3",
  "25/b9fffffdffffb8fffffbfffffcg40/b8g10/befffffdfffffbfffffbfffffdg112/"]

/-- Packed bitset 80 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask80 : Nat := sunMask% [
  "g324/ddffffdg59/9dg257/bffffbbg16/eg41/bbg23/bbg339/dfffffffffdf89g10/99g41/dffdg23/dg",
  "13/bg23/eeg73/eg15/bffff99ffdfffffff98ffeg41/dg29/ddffffdg26/efdedg49/bffffffffbffffff",
  "ffafc8fffffdffdg10/eeg53/dbg10/ag12/bffffeg20/dg53/eg32/bfdg20/efbfag49/9fbffdffffffdg",
  "16/dfffffddffffddfffdg77/cg13/dfffcfdfffdfffffbg65/9g28/d8g132/dg50/bg32/dfffffdffffbd",
  "ffffbfffffbdfffffffffdfdg38/bdfdg15/dbg10/efffffffd99g10/bbg10/bffdg38/9ffdg21/bffffff",
  "fdffdg117/ddffff9dffbfag11/adg38/bdfdg10/efffffffffbfddffffag332/dg11/dg11/cg53/eg136/"]

/-- Packed bitset 81 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask81 : Nat := sunMask% [
  "g324/ddg23/eg40/dcg280/efffcfffffdg47/dg11/dg342/dfffffdg17/dg71/dfffffdg67/cfcg63/cff",
  "cg38/cffcg29/ddffffdg28/dg69/efcfffffffffdg29/dg35/dg11/eg17/cg184/dffffdg22/dddg11/dg",
  "95/dffdffdfffffddffffdg59/cfffcfffffffdg17/dffdcg185/eg30/dfffffdfffffdg23/dfffffdg35/",
  "dg29/dfffffdddffffdg20/dfffdg34/ddfdg27/dfdffdg124/dg15/dfdfffdg35/cfdg23/dg337/dg23/d",
  "g41/eg11/eg136/"]

/-- Packed bitset 82 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask82 : Nat := sunMask% [
  "g330/dffffdg13/efffeg37/efffeg268/dg11/dg53/dg11/dg349/cfdfffffffffdg150/efeg50/dddfdf",
  "fffffffcffcg38/eg33/eg31/efdg69/efeg15/dffffeffffeg79/efffeg126/efffeeg53/eg22/dg95/dg",
  "14/effeeg12/ddg58/eg32/eg130/dffcg83/eg23/cg11/cg71/eg12/dg20/dg76/dg140/dg39/eg27/eg5",
  "50/"]

/-- Packed bitset 83 in the quad geo3r11pos y certificate. -/
noncomputable def certificateQuadGeo3R11PosYMask83 : Nat := sunMask% [
  "g324/dfffffdg318/bfffffbg74/dffffffffbffdg337/dfffffffffdf89g10/99g80/efbg24/eg52/cg36",
  "/bffff99ffdfffffff98g63/dg11/eg31/efdg69/afefffffffffdfffffdffffeffffeg61/afffefffffff",
  "bfffffefffeg12/bfffdg86/bg22/efbg79/dfffffffcfefffddg77/effceg18/dfffdfffffbffdg92/bff",
  "fffeffbffff99fffffdg10/ddg71/bg16/bg10/cg46/dg36/effefedffffbdffffbfffffbcg11/cg53/eg1",
  "7/efffffc99g10/bbg10/bffdg63/bg10/dg123/9dffbfag11/adg52/effffffdg10/afffffeg338/dg11/",
  "cg53/eg136/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R11PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R11PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R11PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R11PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R11PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R11PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R11PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R11PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R11PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R11PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R11PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R11PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R11PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R11PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R11PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R11PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R11PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R11PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R11PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R11PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R11PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R11PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R11PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R11PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R11PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R11PosYMask25
private noncomputable def m25 : Nat := (sunMask% ["g3240/"])
private noncomputable def m26 : Nat := certificateQuadGeo3R11PosYMask26
private noncomputable def m27 : Nat := certificateQuadGeo3R11PosYMask27
private noncomputable def m28 : Nat := certificateQuadGeo3R11PosYMask28
private noncomputable def m29 : Nat := (sunMask% ["g3240/"])
private noncomputable def m30 : Nat := (sunMask% ["g3240/"])
private noncomputable def m31 : Nat := certificateQuadGeo3R11PosYMask29
private noncomputable def m32 : Nat := certificateQuadGeo3R11PosYMask30
private noncomputable def m33 : Nat := certificateQuadGeo3R11PosYMask31
private noncomputable def m34 : Nat := certificateQuadGeo3R11PosYMask32
private noncomputable def m35 : Nat := certificateQuadGeo3R11PosYMask33
private noncomputable def m36 : Nat := certificateQuadGeo3R11PosYMask34
private noncomputable def m37 : Nat := certificateQuadGeo3R11PosYMask35
private noncomputable def m38 : Nat := certificateQuadGeo3R11PosYMask36
private noncomputable def m39 : Nat := certificateQuadGeo3R11PosYMask37
private noncomputable def m40 : Nat := certificateQuadGeo3R11PosYMask38
private noncomputable def m41 : Nat := certificateQuadGeo3R11PosYMask39
private noncomputable def m42 : Nat := certificateQuadGeo3R11PosYMask40
private noncomputable def m43 : Nat := certificateQuadGeo3R11PosYMask41
private noncomputable def m44 : Nat := certificateQuadGeo3R11PosYMask42
private noncomputable def m45 : Nat := certificateQuadGeo3R11PosYMask43
private noncomputable def m46 : Nat := certificateQuadGeo3R11PosYMask44
private noncomputable def m47 : Nat := certificateQuadGeo3R11PosYMask45
private noncomputable def m48 : Nat := certificateQuadGeo3R11PosYMask46
private noncomputable def m49 : Nat := certificateQuadGeo3R11PosYMask47
private noncomputable def m50 : Nat := certificateQuadGeo3R11PosYMask48
private noncomputable def m51 : Nat := certificateQuadGeo3R11PosYMask49
private noncomputable def m52 : Nat := certificateQuadGeo3R11PosYMask50
private noncomputable def m53 : Nat := certificateQuadGeo3R11PosYMask51
private noncomputable def m54 : Nat := certificateQuadGeo3R11PosYMask52
private noncomputable def m55 : Nat := certificateQuadGeo3R11PosYMask53
private noncomputable def m56 : Nat := certificateQuadGeo3R11PosYMask54
private noncomputable def m57 : Nat := certificateQuadGeo3R11PosYMask55
private noncomputable def m58 : Nat := certificateQuadGeo3R11PosYMask56
private noncomputable def m59 : Nat := certificateQuadGeo3R11PosYMask57
private noncomputable def m60 : Nat := certificateQuadGeo3R11PosYMask58
private noncomputable def m61 : Nat := certificateQuadGeo3R11PosYMask59
private noncomputable def m62 : Nat := certificateQuadGeo3R11PosYMask60
private noncomputable def m63 : Nat := certificateQuadGeo3R11PosYMask61
private noncomputable def m64 : Nat := certificateQuadGeo3R11PosYMask62
private noncomputable def m64c0 : Nat := certificateQuadGeo3R11PosYMask63
private noncomputable def m65 : Nat := certificateQuadGeo3R11PosYMask64
private noncomputable def m66 : Nat := certificateQuadGeo3R11PosYMask65
private noncomputable def m67 : Nat := certificateQuadGeo3R11PosYMask66
private noncomputable def m68 : Nat := certificateQuadGeo3R11PosYMask67
private noncomputable def m69 : Nat := certificateQuadGeo3R11PosYMask68
private noncomputable def m70 : Nat := certificateQuadGeo3R11PosYMask69
private noncomputable def m71 : Nat := certificateQuadGeo3R11PosYMask70
private noncomputable def m72 : Nat := certificateQuadGeo3R11PosYMask71
private noncomputable def m73 : Nat := certificateQuadGeo3R11PosYMask72
private noncomputable def m74 : Nat := certificateQuadGeo3R11PosYMask73
private noncomputable def m75 : Nat := certificateQuadGeo3R11PosYMask74
private noncomputable def m76 : Nat := certificateQuadGeo3R11PosYMask75
private noncomputable def m77 : Nat := certificateQuadGeo3R11PosYMask76
private noncomputable def m78 : Nat := certificateQuadGeo3R11PosYMask77
private noncomputable def m79 : Nat := certificateQuadGeo3R11PosYMask78
private noncomputable def m80 : Nat := certificateQuadGeo3R11PosYMask79
private noncomputable def m81 : Nat := certificateQuadGeo3R11PosYMask80
private noncomputable def m82 : Nat := certificateQuadGeo3R11PosYMask81
private noncomputable def m83 : Nat := certificateQuadGeo3R11PosYMask82
private noncomputable def m84 : Nat := certificateQuadGeo3R11PosYMask83

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [25265, 8100, 58943, 228157, 39161, 74533, 35563, 32247, 69959, 59014, 192622, 47163, 82185,
    70025, 74614, 51700, 212, 49458, 20545, 59060, 76677, 51735, 49925, 236033, 27364, 48046, 513,
    51757, 33452, 76700, 224059, 76937, 31900, 79247, 74649, 59137, 79838, 369, 102653, 228200,
    51910, 79299, 31886, 76730, 33269, 51927, 82789, 36544, 48435, 108740, 74670, 175154, 32352,
    79644, 39401, 129302, 150830, 9036, 165431, 120010, 33472, 31818, 79589, 8993, 145409, 74749,
    76858, 60373, 145393, 27680, 26337, 76761, 25922, 28560, 35615, 36502, 79625, 36607, 59484,
    92717, 60019, 79214, 82957, 145469, 59600, 20834, 85441, 217672, 8989, 151076, 28586, 110237,
    49550, 123886, 70445, 131082, 31961, 104503, 84873, 70714, 9190, 60388, 131020, 71048, 21062,
    229217, 131097, 131066, 60304, 181584, 131001, 77372, 102404, 74848, 131107, 26361, 71010,
    118198, 76911, 32374, 59977, 131132, 84770, 82911, 85605, 80522, 82928, 59823, 244798, 39604,
    230402, 119849, 245682, 83535, 77263, 151272, 236587, 26618, 70693, 76161, 205789, 29177,
    77930, 95230, 136065, 29543, 36773, 77970, 74938, 47750, 71864, 53465, 144494, 280322, 76267,
    110789, 169549, 131348, 3134, 142878, 32493, 181970, 60541, 284615, 131382, 131402, 131168,
    11688, 10974, 198037, 77939, 53325, 22331, 136084, 61415, 131408, 2300, 296850, 131328,
    186007, 53585, 118997, 72680, 74963, 116523, 191330, 144213, 83594, 112209, 157992, 40718,
    120748, 137259, 214523, 83279, 26927, 26939, 131740, 46493, 34414, 83959, 131785, 26300,
    77174, 10065, 83449, 21732, 246045, 197033, 259510, 75269, 21864, 131820, 30061, 77488,
    116895, 46055, 189894, 22421, 54548, 75402, 166549, 131477, 274114, 31845, 129907, 130426,
    124870, 131610, 118721, 26757, 180454, 163368, 131628, 105010, 124889, 12029, 62159, 83600,
    214340, 193366, 167313, 53913, 40632, 276541, 124406, 103359, 3946, 214461, 204308, 55191,
    224769, 131891, 78124, 80744, 55320, 13377, 151624, 30522, 50268, 96609, 158664, 83774, 33915,
    103463, 130523, 121801, 147204, 12644, 131990, 80041, 188520, 74989, 13596, 63552, 224975,
    120801, 71600, 87118, 77788, 132021, 37834, 87394, 30639, 27002, 198434, 277437, 61917,
    257714, 168968, 35983, 60657, 55873, 222434, 112252, 53810, 131648, 186036, 237624, 131840,
    53962, 131881, 128439, 282763, 131926, 124938, 81012, 55350, 243908, 26838, 77622, 4951,
    37066, 131669, 112362, 77311, 239444, 131708, 22699, 5008, 130587, 132069, 224886, 23611,
    120778, 12529, 47690, 151704, 260798, 147248, 83847, 131744, 130025, 11553, 55472, 208372,
    26266, 37122, 64010, 63715, 46276, 22469, 111329, 184577, 72751, 169385, 29372, 83177, 12161,
    222668, 80730, 78085, 194425, 61724, 205108, 224878, 30570, 124794, 79722, 112554, 112564,
    112617, 146515, 76323, 241274, 71621, 132133, 218301, 181046, 64144, 81262, 125025, 239539,
    299277, 323764, 36250, 232637, 199959, 199977, 103586, 14168, 237917, 327867, 299831, 230314,
    268818, 322824, 132390, 274392, 132400, 132428, 64732, 207480, 78393, 50381, 132533, 322842,
    200314, 65055, 296109, 269099, 65080, 65125, 132682, 176310, 42284, 299316, 132697, 78437,
    297746, 314429, 42430, 326098, 303896, 291006, 200534, 132812, 169965, 252817, 132854, 65737,
    132867, 139644, 78453, 198172, 297025, 88049, 133107, 66029, 291031, 170196, 218596, 133193,
    250303, 79509, 66286, 225988, 112848, 130054, 129529, 261163, 133248, 238196, 297068, 250423,
    112984, 133270, 298731, 236536, 313505]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [125855, 186871, 84364, 137640, 133411, 84387, 133430, 133461, 133477, 313527, 246798, 246801,
    282710, 291143, 113328, 241079, 130708, 133503, 153134, 212689, 197486, 6830, 240356, 133600,
    133628, 130816, 66929, 6853, 316482, 133654, 197819, 120970, 173038, 143351, 133712, 133734,
    295371, 133807, 121024, 133814, 130169, 295812, 277440, 67318, 325119, 135591, 113612, 133833,
    133850, 56930, 188941, 133893, 161054, 78688, 288359, 133947, 268564, 244658, 215413, 134016,
    134038, 134053, 318635, 173201, 236428, 67673, 134070, 134096, 134143, 79775, 78732, 275248,
    235500, 313607, 309437, 279839, 266253, 57502, 134223, 134259, 308935, 49716, 262507, 275343,
    114412, 57687, 167043, 167655, 215614, 134355, 284007, 38280, 252983, 236447, 220872, 121906,
    134409, 153435, 68009, 304813, 313643, 284031, 291602, 34794, 134469, 134485, 114623, 149456,
    295469, 220964, 38307, 134524, 247333, 68277, 121141, 127081, 231657, 121155, 134582, 127126,
    288535, 68341, 227159, 114809, 302258, 293655, 121184, 134637, 141018, 177828, 134648, 149835,
    227218, 252359, 136923, 260350, 7937, 130278, 135752, 115020, 141107, 117888, 217852, 119643,
    266077, 134803, 17993, 188841, 161998, 98977, 31450, 134825, 303400, 252182, 289682, 219083,
    134844, 306539, 134851, 179982, 296013, 328300, 264969, 121283, 183282, 217655, 99444, 290754,
    99540, 196092, 245892, 167916, 38597, 322615, 181483, 313195, 79033, 34997, 162696, 135052,
    135075, 239230, 119729, 245609, 39134, 180210, 166461, 58760, 135199, 135203, 128965, 276258,
    302596, 69814, 79139, 249166, 100167, 167989]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [74544, 28294, 25250, 20123, 32213, 75779, 240039, 69911, 51, 8152, 69930, 49809, 58968, 25348,
    25370, 28368, 8268, 184056, 224023, 20278, 31738, 184423, 59100, 75860, 38858, 76712, 76661,
    8382, 35133, 25486, 69974, 115933, 8212, 20589, 25519, 20529, 32330, 20638, 206334, 80405,
    142813, 214116, 49915, 70369, 59443, 49803, 599, 52342, 100621, 84812, 109896, 39315, 49443,
    82213, 121675, 1346, 144179, 1559, 236942, 168437, 26031, 217559, 175181, 145236, 116360,
    59898, 60271, 82259, 31710, 20674, 49523, 151325, 79649, 39493, 129818, 52398, 70764, 52482,
    82419, 145684, 194201, 750, 141248, 70799, 52940, 70822, 141217, 75084, 76953, 137784, 110036,
    154347, 35961, 287165, 135946, 135340, 9527, 38768, 1142, 21130, 59742, 102846, 109973, 76970,
    77124, 39508, 79923, 75928, 60058, 28793, 74874, 205998, 59955, 135861, 129119, 61484, 214200,
    232036, 137799, 71919, 152109, 87174, 77792, 28675, 21361, 60124, 25967, 35894, 59756, 9145,
    71703, 80472, 41179, 197082, 13018, 72572, 85801, 136617, 3419, 138260, 120061, 165517,
    172276, 26576, 74946, 246345, 146872, 181898, 230248, 179243, 204793, 63286, 105176, 136840,
    229451, 185961, 77315, 11495, 297726, 203650, 37733, 147694, 3003, 158491, 54216, 203676,
    71660, 47713, 38880, 188957, 121736, 124190, 4782, 168450, 49997, 75184, 77415, 3208, 102876,
    92737, 218726, 34012, 51186, 79711, 180270, 54358, 129893, 11135, 71829, 120407, 122504,
    71316, 48756, 110901, 223384, 251895, 30137, 21944, 111286, 175311, 53108, 146993, 109449,
    246382, 86371, 137848, 53730, 53772, 120726, 29354, 77283, 71561, 313488, 79971, 62208,
    158331, 86543, 236600, 53857, 122609, 224482, 37510, 30466, 229421, 30511, 12291, 158610,
    63887, 78191, 13459, 4252, 21605, 186068, 62612, 308150, 135487, 73005, 12681, 77749, 49110,
    136272, 72378, 79747, 112704, 317841, 81321, 329671, 274479, 256900, 299927, 65333, 152925,
    65550, 137537, 81397, 65768, 254654, 88340, 139865, 66342, 312242, 137606, 140105, 43271,
    245828, 193641, 88633, 292666, 16186, 280125, 67263, 43895, 126423, 113627, 56863, 188687,
    16635, 114132, 308295, 309666, 197387, 68103, 313735, 84614, 198359, 210221, 303517, 136534,
    262645, 324861, 212425, 68405, 268206, 142799, 302510, 109739, 313458, 150174, 69404]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [35161, 70270, 359, 204107, 25596, 49503, 173486, 115816, 411, 290301, 82822, 35878, 211163,
    59497, 51676, 48399, 240087, 59724, 70956, 31671, 59159, 32712, 20484, 211192, 145186, 207725,
    138333, 20444, 45932, 198811, 70971, 59930, 79350, 36691, 28971, 178971, 77445, 92838, 74780,
    63398, 172120, 183782, 184931, 70222, 70060, 35230, 79843, 9234, 50919, 76031, 52646, 193249,
    60239, 219240, 10036, 219320, 32003, 52994, 246087, 130774, 10210, 71980, 143631, 212146,
    232222, 241739, 124344, 55160, 93736, 13432, 62492, 83257, 63535, 108649, 54163, 3057, 42343,
    81385, 328352, 254381, 276618, 138058, 257224, 81574, 295754, 239883, 329442]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [70540, 359, 144388, 25435, 204107, 25596, 194, 411, 48399, 290301, 82822, 121701, 240087,
    59497, 36512, 59724, 70956, 110165, 31671, 51676, 70207, 50738, 9228, 52748, 151214, 92838,
    100222, 70222, 211192, 20444, 109956, 59930, 165479, 178971, 77445, 138333, 63398, 22822,
    172120, 183782, 9234, 110000, 52646, 21428, 222625, 60239, 60074, 28971, 219320, 81985,
    207833, 74780, 80501, 29018, 10210, 71980, 55834, 143631, 232222, 53746, 241739, 212653,
    117214, 93736, 63849, 54062, 62492, 123650, 123242, 83257, 173527, 63535, 54163, 3057, 137478,
    276618, 257224, 303127, 166011, 67961, 317790, 137119, 265006]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 72, 28307, 28357, 25435, 118669, 197453, 204107, 411, 32265, 345, 82822, 20484, 121701,
    109804, 32712, 36512, 31671, 50738, 211192, 20444, 9228, 222625, 36691, 29018, 22822, 20706,
    20359, 109923, 52803, 50919, 76118, 52646, 1621, 26447, 124207, 207833, 123942, 290788, 74780,
    85968, 143631, 232222, 53746, 124344, 62492, 301854, 63535, 172120, 79477, 27958, 276618,
    123510, 296710, 67961]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [15, 27261, 20169, 35161, 28307, 28357, 118669, 197453, 25542, 204107, 49503, 32265, 115816,
    82822, 36512, 51668, 109923, 35878, 31671, 121701, 145186, 207725, 32712, 20484, 79843,
    206338, 70661, 92838, 203211, 184931, 70060, 59159, 32438, 45932, 52803, 50919, 76031, 60239,
    79350, 10036, 61196, 11766, 290788, 261096, 121506, 85968, 197216, 241739, 124344, 27915,
    108649, 79477, 13751, 30982, 81574]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [15, 74544, 25250, 38695, 69911, 31658, 8152, 69930, 49809, 25435, 25348, 58966, 28307, 31730,
    8268, 35133, 47596, 25370, 38858, 33433, 20444, 82751, 76712, 35543, 59100, 75860, 144388,
    20531, 184423, 25376, 109804, 345, 69974, 214116, 80407, 20638, 20589, 194, 411, 583, 25679,
    36512, 74681, 82803, 217559, 82822, 31776, 52122, 70764, 59724, 222625, 49915, 211192, 154551,
    236942, 60271, 26031, 108571, 121675, 52398, 71226, 144179, 39355, 82927, 52940, 70956, 52646,
    750, 9228, 21428, 80293, 59930, 61497, 50738, 70540, 28675, 109956, 49531, 110000, 35894,
    74780, 135340, 214202, 232036, 70799, 52482, 59742, 151214, 9145, 76970, 77120, 1621, 28611,
    70471, 79923, 85479, 79649, 137226, 122504, 138260, 122425, 163380, 29018, 146872, 137799,
    172120, 94715, 3003, 82419, 205899, 154347, 32511, 138526, 60857, 41179, 274199, 92737, 77874,
    1815, 129893, 123942, 38975, 135961, 120060, 26197, 74946, 251895, 71919, 246382, 222417,
    137848, 53772, 212653, 122609, 152353, 73005, 111903, 63535, 22822, 101032, 232548, 12887,
    129187, 234898, 9012, 39508, 28768, 75928, 110036, 124190, 4782, 84848, 84932, 207833, 34012,
    51186, 77086, 85801, 80866, 137305, 71316, 110705, 136108, 110901, 84988, 143631, 296887,
    23396, 111433, 204793, 53730, 53746, 124298, 97118, 120726, 29354, 313488, 30361, 55041,
    245138, 199650, 224482, 46138, 208551, 30511, 12291, 62343, 62396, 158610, 232570, 235073,
    188353, 63901, 62492, 121544, 206577, 63914, 5053, 77315, 135487, 306349, 46423, 124805,
    86655, 63507, 222990, 86746, 12673, 77749, 77765, 12872, 147416, 83948, 129635, 34475, 64275,
    85039, 274479, 137478, 200472, 23925, 27958, 24011, 137539, 236706, 214989, 313857, 88340,
    139865, 66342, 137606, 292666, 223030, 177263, 280125, 321036, 78630, 67263, 166011, 226696,
    123300, 123510, 16635, 137711, 212731, 80131, 184225, 308295, 67961, 134230, 121083, 89580,
    215627, 313735, 195680, 84614, 262645, 68405, 268206, 57949, 328146, 68544, 267720]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [25310, 75779, 32213, 359, 51, 224023, 25519, 48299, 184056, 28368, 70369, 70207, 49443, 32330,
    51841, 136050, 25486, 145236, 151325, 75084, 25607, 31710, 175181, 39788, 240808, 145684,
    59898, 28793, 28926, 883, 20674, 84812, 129818, 52688, 1346, 76953, 1559, 80472, 152109,
    185961, 87174, 61852, 157527, 109896, 70556, 39550, 52748, 52342, 141217, 188957, 35961,
    74874, 61196, 100737, 61201, 71254, 102876, 144501, 37510, 13459, 266449, 86094, 147694,
    83322, 4567, 77792, 203676, 112704, 55738, 14697, 140105, 258226, 78661, 188687, 57231,
    223870, 114132, 258457, 46805, 301633, 142799, 317790]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [25310, 115848, 25401, 91133, 48299, 138000, 277662, 28382, 276, 70207, 273886, 70369, 49443,
    20521, 95179, 82259, 51841, 59429, 52000, 82253, 907, 59898, 110265, 28926, 40193, 63078,
    70117, 25607, 20674, 121695, 1346, 76953, 110116, 124207, 71254, 60623, 112158, 152476, 4541,
    61852, 109896, 70883, 59599, 116797, 52748, 240808, 118246, 80472, 36613, 145428, 100737,
    61201, 190570, 266728, 27796, 144501, 138651, 216360, 62264, 55162, 53991, 147694, 83322,
    4567, 190632, 260736, 203677, 55738, 64099, 35765, 218756, 237930, 205312, 65759, 160373,
    120122, 57231, 114132, 153362, 212037, 258457, 301633, 317790]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [47947, 25310, 72, 75779, 115848, 48299, 91133, 138000, 32265, 25401, 70207, 75853, 276, 118188,
    82259, 59429, 145236, 151144, 20521, 95179, 175181, 28926, 25607, 84812, 20737, 124207,
    290788, 40195, 152109, 129818, 52690, 1346, 240808, 145428, 61201, 71254, 81985, 77235,
    138651, 167241, 168501, 46465, 208340, 147694, 190632, 116748, 203677, 65759, 6097, 120114,
    140105, 180324, 303250]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [25310, 72, 75779, 32213, 75853, 224023, 25519, 32265, 48299, 118669, 20521, 28357, 82213,
    142813, 28368, 32330, 49443, 25486, 20484, 151325, 175181, 109896, 145236, 1346, 28793, 74874,
    60623, 129818, 52690, 118246, 76953, 1559, 129326, 80472, 35961, 124207, 135946, 63078, 37510,
    185961, 203650, 112647, 158483, 87174, 54216, 20674, 84812, 20737, 141248, 39550, 59756,
    61201, 218726, 197082, 71829, 290788, 236600, 13459, 301854, 147694, 203676, 112704, 6097,
    140105, 188687, 252047, 303250, 136534, 142799]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 38695, 75779, 72, 69930, 31658, 20169, 25435, 58968, 25334, 25370, 35850, 8258, 28307,
    32265, 109804, 75862, 76712, 118669, 141185, 35543, 28357, 345, 109815, 69974, 70190, 80405,
    32330, 20484, 76745, 36512, 25679, 50738, 116001, 49915, 20416, 8473, 129818, 82259, 82822,
    39315, 222625, 141202, 121701, 163282, 207917, 175181, 145236, 20737, 107515, 116037, 184481,
    36691, 39355, 76837, 27406, 52690, 110000, 32412, 36181, 39243, 39550, 144179, 129326, 77235,
    20706, 51988, 1022, 52803, 141248, 59595, 82419, 118246, 109973, 39510, 49575, 171851, 154612,
    110036, 290788, 120060, 119101, 28675, 70883, 50919, 1621, 188957, 28753, 28768, 240200,
    96279, 304507, 60951, 197083, 203563, 110679, 138260, 206628, 2375, 122425, 29018, 33189,
    9542, 9145, 32784, 9014, 224220, 165812, 124207, 32511, 22960, 138526, 274199, 151255, 26463,
    207833, 224423, 221671, 123942, 80866, 71829, 38975, 244813, 48756, 110901, 80616, 152109,
    30271, 119158, 137322, 271081, 168501, 124486, 22808, 112647, 208340, 77765, 41166, 203676,
    112704, 59734, 61870, 192823, 124211, 72517, 168902, 71800, 144075, 92737, 61972, 110528,
    112085, 86311, 95538, 222417, 78029, 138412, 254082, 111433, 11411, 112144, 71142, 230280,
    135427, 289053, 53772, 120726, 30353, 236600, 122623, 208551, 102440, 26825, 119248, 152344,
    184200, 13459, 111696, 63914, 117356, 37641, 12466, 301854, 40913, 117421, 77315, 112403,
    128453, 135487, 211944, 63492, 26969, 156711, 175573, 63507, 111903, 34368, 138806, 12681,
    147694, 83335, 12775, 118373, 26278, 91730, 46505, 135497, 71660, 129187, 42094, 98317,
    232824, 5505, 209065, 291486, 14914, 65550, 290978, 27958, 276618, 254525, 256969, 220162,
    112723, 215040, 216613, 192009, 264248, 320483, 323840, 113401, 223030, 16186, 67176, 247087,
    226520, 31190, 180324, 299426, 315313, 188687, 314091, 113814, 84486, 126607, 329486, 282090,
    323919, 123300, 73824, 76472, 89152, 304759, 123510, 140670, 189497, 307149, 114101, 134204,
    309666, 57367, 272046, 67961, 323074, 257523, 16995, 270280, 260157, 126924, 287378, 316675,
    206881, 313735, 136534, 262645, 324851, 114858, 188823, 68370, 309022, 255694, 57949, 57984,
    142799]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [25250, 74544, 28294, 32213, 8152, 69911, 49809, 20521, 197453, 35133, 38858, 20434, 25519, 750,
    82751, 74681, 1559, 20638, 108571, 52940, 184423, 20589, 211192, 109896, 121675, 150894,
    52482, 151325, 85546, 236942, 74874, 411, 26031, 82213, 154551, 1346, 52646, 77120, 75928,
    137226, 74780, 214202, 3003, 32712, 20776, 9228, 52926, 35894, 116360, 76970, 80472, 121736,
    28793, 110412, 41179, 135961, 119111, 71919, 185961, 83948, 31776, 21130, 70799, 76118,
    151214, 85479, 154347, 163794, 51186, 244580, 79711, 180647, 11766, 280420, 122384, 223384,
    61111, 146872, 251895, 30141, 246382, 121506, 143631, 86390, 137848, 204793, 307456, 36976,
    71561, 313488, 53857, 224482, 46153, 188353, 136842, 73005, 172120, 88340, 66342, 292666,
    280125, 133917, 255095, 16635, 38189, 308295, 57430, 303250, 243361, 212037, 268206, 301812]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47947, 74544, 25250, 25310, 49809, 91133, 69911, 115848, 144388, 31730, 20521, 25348, 194,
    25401, 82751, 49482, 52122, 8931, 20664, 74681, 121675, 20638, 20531, 118188, 59672, 150894,
    52940, 138000, 26031, 154551, 1314, 85546, 236942, 60271, 214202, 184423, 141174, 20589,
    31776, 108571, 75928, 74780, 142194, 411, 70540, 211192, 750, 20434, 235681, 118211, 70799,
    52482, 52629, 52646, 77120, 28611, 110105, 163380, 71919, 11430, 63341, 3003, 9228, 82927,
    1346, 151214, 118174, 121737, 154347, 61201, 93552, 138384, 135372, 180647, 135961, 146872,
    71502, 143631, 86390, 137848, 54822, 97118, 313488, 109551, 167241, 188353, 63897, 237683,
    73005, 154177, 86750, 172120, 101032, 55609, 12872, 83948, 274526, 24011, 5944, 214989, 16635,
    7348, 308295, 215627, 149517, 114737]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [81885, 25242, 28294, 25310, 144388, 79155, 58955, 115848, 20664, 20434, 20222, 138000, 118939,
    20638, 184423, 141174, 118188, 28467, 154551, 116315, 8959, 185625, 85546, 38899, 110265,
    20581, 70540, 185613, 85373, 118174, 22166, 10900, 110889, 180647, 33344, 174011, 59206,
    211192, 82213, 20776, 9228, 118211, 50908, 151214, 28611, 123813, 124021, 76208, 110476,
    11017, 11766, 11430, 36976, 111593, 138713, 136346, 54122, 37139, 164019, 139651, 236706,
    312941, 130097, 130912, 143570]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [81885, 69911, 28294, 58979, 25519, 58955, 49482, 35133, 74681, 20222, 141174, 39476, 85546,
    28793, 20589, 82213, 109896, 38903, 26031, 206338, 76886, 31778, 28467, 32438, 185613, 20776,
    21130, 52482, 8959, 22166, 1559, 29478, 76208, 8251, 123733, 276, 118188, 116360, 110265,
    143607, 163794, 10900, 244580, 136294, 79711, 135372, 85801, 11766, 246382, 121506, 137848,
    53714, 307456, 37382, 36976, 197945, 174011, 164019, 174199, 92910, 292666, 280125, 128590,
    113627, 7143, 143570, 130191]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 28294, 32213, 69911, 75779, 72, 58955, 8152, 69930, 20169, 58968, 25348, 58979, 25370,
    8258, 25334, 32265, 28307, 75860, 76712, 25542, 69974, 28357, 8251, 184056, 20589, 70415,
    31710, 345, 197453, 204107, 32330, 25519, 28463, 80405, 145186, 36512, 49915, 28467, 184423,
    32438, 26031, 94456, 74681, 39315, 121701, 129822, 276688, 76745, 76661, 82213, 175181,
    109896, 145236, 121675, 1559, 116037, 32712, 20776, 109923, 35878, 20484, 92394, 141248,
    206338, 1346, 144179, 31671, 203217, 39476, 21227, 52482, 28793, 74874, 208104, 70661, 52926,
    188957, 60058, 154347, 129119, 207917, 59987, 9527, 52803, 21130, 76118, 82419, 39510, 76886,
    224220, 151255, 135861, 130774, 214202, 79477, 146569, 1022, 232071, 50919, 9145, 32784,
    116360, 109973, 129326, 121736, 110036, 143607, 49997, 3208, 84932, 29478, 304507, 60949,
    13018, 79711, 180270, 85801, 221671, 71829, 11766, 61946, 3419, 110679, 280420, 290788, 48756,
    110705, 136316, 136246, 30095, 259532, 35925, 80606, 29003, 29018, 251895, 22384, 30271,
    208484, 71142, 36976, 124106, 37510, 22797, 12549, 22808, 146478, 199726, 34368, 83335, 49110,
    158491, 203676, 112704, 71660, 28675, 9542, 70971, 77138, 80472, 83436, 75184, 124207, 22974,
    144075, 163794, 235720, 136294, 26000, 72572, 123942, 38975, 50971, 263739, 74946, 223384,
    30137, 83554, 246382, 121506, 93629, 95538, 217534, 111433, 112144, 137848, 307456, 53772,
    120726, 29354, 54865, 77283, 71561, 93148, 197216, 313488, 236600, 197945, 122609, 224482,
    101730, 107879, 109459, 263438, 168501, 78191, 136271, 13459, 136840, 186068, 117421, 143085,
    246273, 146446, 130005, 37670, 211944, 63507, 203650, 12681, 104929, 147694, 246027, 174011,
    118372, 94392, 77792, 13747, 324270, 65550, 254525, 137539, 220160, 271937, 30982, 200770,
    310241, 215040, 312242, 296030, 264248, 233437, 140105, 245828, 125989, 192174, 292666, 88809,
    280125, 136416, 136463, 113627, 31190, 67409, 130191, 135926, 113804, 188673, 136486, 113814,
    67651, 140670, 16635, 224006, 136034, 308295, 57367, 260157, 126924, 313041, 136527, 187798,
    89932, 243268, 328061, 136534, 282228, 188823, 68370, 127231, 119578, 119614, 68527, 142799,
    301752]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [27261, 25250, 74544, 35161, 51, 184931, 49809, 28368, 224023, 115816, 35133, 20278, 100621,
    71703, 138001, 49443, 8293, 52940, 59742, 76031, 60271, 3003, 8212, 38858, 59159, 79843,
    85167, 21361, 151325, 22166, 76953, 77124, 93342, 138260, 232036, 73005, 27915, 20678, 45932,
    1142, 47713, 35894, 143748, 141217, 76970, 145684, 48064, 137784, 77423, 50198, 23001, 54358,
    116846, 85968, 124344, 13484, 135487, 112542, 37733, 87174, 88205, 129759, 43271, 136014,
    197387, 303250]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [27261, 25250, 74544, 51, 25435, 31658, 49809, 28368, 31738, 20278, 141185, 35133, 100621,
    116001, 82822, 151325, 168437, 38858, 750, 52940, 75928, 85546, 60271, 36691, 3003, 50738,
    79843, 76970, 77124, 137784, 236942, 138260, 232036, 73005, 27915, 111903, 87174, 110000,
    35894, 141217, 1621, 145684, 4782, 207833, 54358, 122504, 204793, 30353, 124344, 135487,
    156711, 232340, 27958, 43271, 123510, 309666, 135715, 313735, 303250, 243361]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [27261, 25435, 31658, 184931, 20222, 123717, 116001, 185613, 8572, 100621, 118180, 82822,
    123756, 85546, 36691, 194, 79843, 22166, 36181, 39882, 240200, 203563, 138260, 95491, 137322,
    173527, 27915, 8293, 31778, 25423, 51988, 85383, 1621, 48064, 50198, 52948, 244813, 3467,
    61972, 110778, 112085, 119158, 242033, 271073, 30353, 13484, 135487, 156711, 63551, 265572,
    208392, 232340, 135497, 14914, 290978, 233102, 113137, 248612, 7143, 314091, 113829, 84486,
    255095, 126731, 121121, 303250, 154448, 57984]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27261, 25250, 25462, 35596, 20222, 27300, 123717, 115816, 20278, 100621, 95173, 138001, 8293,
    118180, 20678, 45932, 76023, 77124, 110214, 60271, 29450, 20359, 79843, 47713, 22166, 1621,
    93342, 36181, 85503, 10044, 61997, 95491, 173527, 27915, 199422, 35536, 25423, 9297, 96241,
    21233, 35894, 151325, 145684, 48064, 218641, 279476, 39882, 214269, 168380, 77423, 29497,
    26169, 23001, 61972, 72650, 119158, 102932, 271073, 124344, 63887, 13484, 175363, 112542,
    208392, 41526, 232340, 200511, 233102, 15245, 88205, 281911, 129759, 187308, 247101, 136473,
    113829, 296710, 197387, 149438, 121121, 303250, 31301]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [15, 25310, 31658, 8100, 58943, 38695, 49431, 47947, 25348, 115848, 49809, 138000, 118939,
    74622, 81918, 144388, 236033, 59206, 51696, 194, 35850, 25401, 74578, 20521, 59062, 31878,
    29085, 82789, 50738, 70540, 31744, 20531, 102561, 306333, 74670, 35615, 138134, 277746, 39300,
    154551, 36548, 211192, 108571, 217101, 20664, 39243, 192702, 135305, 39355, 116015, 82259,
    75853, 9228, 109964, 9203, 82927, 39682, 151214, 138166, 9590, 28926, 1154, 110014, 1621,
    60046, 116122, 121737, 145428, 110105, 110274, 76094, 9542, 8931, 70799, 36607, 145409, 1666,
    206508, 28768, 222625, 163282, 9852, 138201, 157563, 116315, 151144, 59599, 123886, 59734,
    52642, 60388, 80293, 31776, 59823, 21535, 131132, 107562, 80522, 224220, 217479, 77839, 82662,
    8993, 240808, 128309, 118246, 76761, 28611, 76858, 145487, 137151, 110154, 38800, 217672,
    116797, 74749, 258763, 124207, 72448, 86119, 173806, 138476, 32511, 60541, 76161, 138384,
    274199, 198942, 224423, 260754, 70960, 124190, 84862, 175243, 87186, 144075, 107614, 138902,
    157758, 141355, 172193, 22331, 61392, 110709, 11183, 29018, 137801, 35291, 61870, 124239,
    197083, 95230, 120090, 135961, 138268, 120060, 129848, 110901, 151524, 122425, 152081, 146872,
    40195, 169549, 30271, 278018, 138556, 268557, 222417, 214401, 26757, 172385, 111433, 112158,
    131488, 11430, 169355, 137322, 13867, 212653, 138934, 30522, 40807, 50246, 152353, 206652,
    123464, 63914, 289063, 117356, 237682, 193512, 229451, 34351, 83257, 185409, 85730, 50975,
    122096, 26618, 186007, 86311, 124870, 78021, 138412, 11983, 116991, 23390, 112162, 86005,
    124298, 97118, 138629, 216360, 204820, 109543, 93483, 30361, 188471, 124711, 131840, 158354,
    72100, 122112, 144126, 105144, 78085, 206417, 83700, 12280, 138970, 111049, 123218, 111058,
    62343, 80744, 261601, 105224, 63341, 62398, 83196, 138682, 78146, 26838, 138713, 61638,
    119248, 112379, 249803, 83766, 37641, 152433, 111130, 151652, 224849, 5053, 12593, 11495,
    97492, 11509, 138796, 175755, 292574, 22822, 124985, 139046, 112617, 147694, 138454, 77749,
    4541, 101032, 138879, 10974, 71392, 11374, 111418, 63127, 23431, 289053, 242033, 29372,
    117150, 91622, 278036, 12161, 83680, 124923, 167241, 208551, 55191, 138953, 48987, 232570,
    138698, 100974, 26943, 284807, 124805, 156711, 105371, 111903, 112502, 130025, 138814, 132117,
    179174, 46465, 208340, 253839, 295233, 55491, 49851, 29973, 216369, 232548, 208242, 12887,
    81197, 139087, 63011, 37855, 129187, 81204, 139098, 139119, 283106, 103552, 109026, 30768,
    221817, 14168, 139324, 64377, 218318, 284638, 87556, 139333, 237313, 139374, 143250, 274328,
    137401, 232685, 73275, 141838, 257822, 14348, 298004, 139414, 101853, 307902, 269517, 14489,
    194546, 182430, 232746, 257850, 51261, 223141, 290865, 321529, 64997, 179418, 194587, 106034,
    65092, 250093, 5505, 78405, 98413, 264071, 176310, 264118, 81368, 125315, 274533, 314039,
    24011, 65578, 42466, 137530, 250186, 42500, 155515, 103706, 291974, 73382, 153026, 200619,
    264201, 65737, 109396, 148354, 268636, 139644, 139651, 172818, 91947, 139749, 139769, 157118,
    112750, 194749, 272641, 170269, 139776, 66242, 120114, 120876, 314249, 133338, 137604, 309400,
    140079, 122745, 140105, 130912, 201117, 222951, 140261, 167596, 160537, 264385, 140288, 6830,
    187117, 192340, 140335, 140378, 38046, 295794, 113409, 220507, 280110, 220575, 246878, 67130,
    321036, 238482, 126371, 78677, 275938, 140575, 195339, 275832, 143570, 140604, 308846, 67524]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [140629, 84484, 182749, 113870, 73824, 113910, 280039, 318296, 123510, 307149, 224007, 114052,
    140742, 114295, 291815, 256197, 140837, 313033, 215553, 140860, 177504, 149312, 140876,
    300936, 299486, 80351, 252983, 140906, 121904, 140917, 177566, 177568, 140938, 140970, 253433,
    140979, 220991]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [74544, 69959, 32265, 28307, 192622, 25435, 35563, 59014, 82185, 48299, 109804, 345, 141187,
    20545, 49925, 91133, 184423, 74563, 35543, 47596, 214116, 31680, 82751, 31730, 76712, 411,
    93013, 273886, 33269, 95866, 20638, 49482, 39464, 59480, 36512, 224059, 74681, 222359, 277662,
    51910, 59429, 59672, 74625, 8268, 20444, 110194, 26337, 249765, 70117, 95179, 31900, 145469,
    60132, 236942, 129689, 276, 583, 101686, 25633, 52629, 59608, 9145, 32374, 70207, 513, 118174,
    168722, 31725, 82957, 52940, 70956, 52876, 39508, 85546, 110265, 21062, 32493, 190715, 207833,
    49560, 8989, 131107, 21682, 145302, 60271, 4782, 261630, 138526, 27364, 77372, 49531, 109997,
    59724, 71226, 59756, 70445, 120634, 84780, 79923, 205899, 144081, 143792, 152476, 28675,
    79214, 20834, 82419, 92709, 85441, 230402, 70993, 75928, 165479, 163487, 144306, 83449,
    143776, 246045, 198037, 77939, 85801, 80866, 137305, 144494, 30070, 26197, 75390, 236587,
    110789, 71919, 31845, 180454, 141526, 71522, 141402, 224574, 112189, 112292, 169076, 55041,
    103359, 188353, 63901, 151624, 77311, 50109, 158664, 266674, 112467, 169444, 55609, 54163,
    55666, 60099, 121695, 70883, 102404, 110048, 22946, 39604, 122330, 85479, 1985, 60812, 246219,
    81985, 129700, 266728, 180647, 27796, 37212, 74780, 77263, 110739, 135340, 3479, 163380,
    95237, 71502, 143631, 105010, 124889, 83594, 54822, 222434, 184577, 138651, 251933, 55940,
    3800, 124677, 294998, 263800, 248715, 111533, 144680, 146331, 189958, 40718, 282763, 168501,
    62442, 206577, 5008, 285960, 77721, 63492, 158118, 86655, 154177, 86750, 172120, 26979, 12673,
    169649, 96817, 112682, 37828, 30639, 203677, 26300, 287458, 64144, 219738, 97837, 129635,
    132238, 274304, 242361, 223736, 309303, 238105, 325423, 309489, 65657, 237354, 297025, 108364,
    5944, 88169, 37876, 73523, 170318, 66286, 143964, 160278, 265657, 230545, 250423, 238232,
    298731, 88575, 309574, 317199, 316225, 153134, 51124, 24488, 6853, 195200, 295824, 260011,
    195359, 140608, 288359, 134053, 144022, 189497, 291166, 260472, 134156, 73888, 304775, 78734,
    308295, 222555, 309437, 323347, 189080, 57689, 291602, 34794, 313735, 295451, 130858, 220943,
    260251, 84614, 38307]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [25250, 228157, 69911, 32247, 25265, 35133, 75860, 69987, 212, 142194, 38858, 58966, 79299,
    70309, 82253, 110237, 213082, 59100, 102653, 750, 217559, 296839, 80407, 79247, 70764, 70929,
    110036, 49915, 26031, 51841, 234898, 59898, 36613, 54368, 122609, 147064, 59276, 25607,
    153976, 38768, 60373, 27680, 52733, 151187, 151076, 76953, 77120, 9190, 70471, 100737, 71254,
    284615, 53325, 123942, 151272, 232036, 169567, 55873, 118749, 23396, 12019, 144213, 83177,
    245138, 62264, 55162, 53991, 214461, 30511, 129805, 158610, 80761, 213721, 123248, 73005,
    96714, 190632, 77788, 3003, 83932, 81262, 65242, 65759, 174199, 88092, 226094, 307478, 235500,
    153362, 273011, 189564, 155918]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [8090]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [25250, 228157, 25265, 115795, 27319, 123717, 59001, 275732, 186, 92346, 51645, 142191, 51801,
    51988, 52509, 20737, 21403, 141226, 171799, 109903, 70943, 50919, 296839, 79199, 25814, 39575,
    27782, 118602, 109839, 27406, 141237, 52618, 151187, 109973, 110191, 28753, 143039, 146797,
    207412, 112134, 4373, 51890, 102653, 59276, 51950, 166090, 85373, 9741, 36613, 28906, 80463,
    206008, 2004, 110873, 257714, 290788, 241918, 130445, 102091, 214331, 213687, 76296, 3872,
    169627, 53989, 147064, 118357, 194425, 21977, 136346, 30551, 123248, 2950, 125021, 232605,
    141763, 176153, 302687, 209247, 303688, 6235, 274774, 316252, 319390, 126607, 140643, 114412,
    114426, 68181]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [25250, 228157, 69911, 32247, 25265, 27319, 75860, 212, 142194, 38858, 58966, 165431, 228200,
    80407, 79299, 145236, 20737, 70309, 110237, 213082, 175181, 51988, 50919, 750, 171799, 70929,
    141174, 79247, 70764, 9190, 70471, 38975, 122609, 4373, 49915, 25814, 102653, 26031, 25607,
    60373, 76837, 27406, 145393, 27680, 144179, 151076, 77120, 171851, 100737, 71254, 284615,
    197033, 123942, 290788, 280322, 151272, 55873, 23396, 12029, 144213, 213687, 83177, 245138,
    76296, 214461, 158610, 213721, 123248, 12872, 3003, 81262, 65759, 66029, 226094, 193924, 6283,
    180324, 133833, 126607, 235500, 273011, 189564]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [74544, 69959, 141155, 123717, 25435, 27319, 59001, 115795, 49448, 51645, 20545, 141187, 186,
    47596, 35543, 74563, 49925, 51801, 224059, 184398, 82751, 203191, 214116, 203182, 20638,
    92346, 33275, 129584, 74681, 91133, 8268, 277662, 39464, 130377, 142812, 118575, 150875,
    244561, 175141, 109903, 59480, 59429, 74625, 142191, 33488, 70943, 50919, 70117, 118602,
    70238, 70207, 95179, 235681, 52940, 130394, 79317, 20444, 60099, 59600, 21403, 52876, 236942,
    20737, 583, 71185, 77372, 156827, 84780, 144422, 52149, 513, 121695, 27406, 49560, 49531,
    59724, 141226, 79923, 156703, 110042, 59276, 101686, 33232, 1528, 70956, 9012, 9741, 32374,
    168722, 296839, 165479, 207833, 38768, 118211, 39575, 82949, 141237, 151187, 52629, 82253,
    52509, 116361, 168056, 28753, 143039, 145302, 110265, 261630, 189873, 131402, 59985, 31725,
    70702, 52618, 39604, 122330, 120634, 110191, 28630, 241879, 75928, 85546, 141285, 60678,
    61168, 60769, 2004, 144081, 158175, 118334, 2146, 110762, 172344, 29686, 294998, 144570,
    77721, 153976, 51950, 70883, 29436, 79210, 109997, 85373, 60153, 85479, 80463, 142869, 143776,
    246219, 61269, 291320, 241918, 116438, 135332, 40183, 166644, 95237, 112134, 180454, 240567,
    143631, 117055, 86018, 143162, 80761, 278157, 50109, 232509, 175685, 144544, 104836, 152466,
    266674, 4373, 86655, 11553, 55666, 51890, 31900, 166090, 110048, 8989, 21682, 70993, 22199,
    143775, 76177, 232193, 77939, 199467, 77103, 110873, 180647, 80866, 61321, 27796, 74780, 2375,
    110739, 144501, 2414, 207412, 84988, 141526, 130445, 92856, 118749, 83594, 54822, 222434,
    72750, 169076, 136970, 72757, 144661, 103285, 55103, 144680, 192875, 117194, 183730, 53989,
    147064, 118357, 182199, 168501, 62442, 72154, 72843, 141621, 232472, 23585, 96647, 191490,
    155309, 168422, 136340, 144585, 83279, 123248, 158118, 248396, 62738, 112467, 86729, 103495,
    154177, 157023, 96817, 87123, 232539, 203677, 123488, 143676, 125021, 141728, 97837, 298678,
    271304, 87609, 290813, 41944, 168594, 41986, 223736, 290823, 307917, 176153, 256711, 65179,
    179550, 204228, 274071, 5768, 108364, 176608, 250273, 283676, 303688, 15438, 160390, 117500,
    252167, 276820, 6235, 88575, 43051, 144842, 274774, 309574, 317199, 195093, 316252, 187224,
    160636, 80121, 161101, 126607, 140643, 57077, 296689, 134156, 311846, 304775, 161473, 323347,
    114426, 57689, 126879, 322590, 238903, 314603, 123690, 134494, 240797, 130858, 220943, 84614]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat := [8090]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [8088]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [81885, 79155, 28307, 25242, 123599, 115913, 75806, 59112, 198519, 8644, 173649, 35133, 25853,
    648, 110377, 70292, 118174, 82286, 25814, 50024, 185709, 141264, 109839, 1314, 116130, 157594,
    216244, 151969, 54368, 62231, 120428, 115932, 8552, 49483, 28674, 1398, 9377, 31929, 165781,
    124007, 54273, 142886, 219329, 266728, 33358, 141402, 163622, 97284, 21977, 112392, 207437,
    117418, 112430, 111852, 96751, 117439, 117441, 306295, 328392, 84100, 304381, 159558, 42883,
    172986, 140285, 197310, 143353]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [79155, 25242, 28307, 123599, 75806, 141174, 79199, 345, 222359, 36512, 59112, 109839, 110377,
    184423, 102653, 70292, 1314, 118174, 39508, 60132, 185709, 51910, 8552, 8959, 21062, 243886,
    141264, 54368, 120078, 110195, 92434, 151969, 33358, 85831, 71502, 55940, 151622, 77311,
    49483, 27364, 53122, 92709, 85441, 70841, 145082, 154648, 36678, 60812, 266728, 137305,
    119091, 224312, 110789, 141402, 97284, 189958, 158647, 21977, 167344, 117418, 112430, 111852,
    306295, 328392, 132645, 65804, 88169, 238232, 319390, 197310, 195359, 288359, 260472, 119404,
    114101, 222555, 89453, 57709, 295451]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [79155, 25242, 228157, 69957, 141155, 59001, 28307, 27319, 8182, 25334, 75806, 20235, 49448,
    186, 115913, 74563, 51645, 115795, 51801, 203182, 184398, 59112, 28327, 277662, 70292, 129584,
    118575, 36512, 82751, 95708, 59480, 175141, 8921, 8268, 25853, 244561, 51988, 8552, 49483,
    235681, 20638, 74625, 28357, 25814, 20741, 101686, 109839, 36452, 70207, 79317, 39575, 110377,
    52509, 276, 183662, 110288, 52880, 50919, 59276, 27406, 9741, 51890, 118602, 20434, 52629,
    84770, 28753, 79923, 168789, 249761, 243886, 110042, 115932, 513, 121695, 141237, 21682,
    85373, 25984, 143039, 32404, 110265, 168722, 165479, 257655, 189873, 141264, 52141, 71193,
    1033, 60467, 50024, 79210, 1528, 39550, 116130, 21403, 38880, 141226, 109973, 52876, 165781,
    33648, 216244, 144422, 189031, 52149, 60842, 241918, 8526, 51950, 60099, 59985, 118211, 1314,
    70702, 52618, 70956, 151187, 8959, 122330, 168056, 79695, 110214, 168757, 60678, 143775, 2004,
    61223, 199032, 110480, 77939, 54273, 151969, 266728, 256540, 145844, 116451, 110789, 166644,
    95237, 116967, 112134, 86390, 48949, 97284, 112392, 96647, 2879, 4373, 151704, 297724, 102653,
    108882, 145377, 110048, 163266, 33232, 59756, 120078, 118174, 110191, 28906, 204445, 206008,
    110476, 37194, 54259, 128324, 60968, 141365, 110510, 199467, 2146, 33358, 119863, 172263,
    2375, 47466, 110805, 232381, 34109, 141526, 141402, 118749, 83594, 54822, 214331, 314206,
    116620, 169082, 72757, 32068, 80730, 248715, 3872, 117194, 189837, 183730, 118357, 62304,
    260427, 63864, 26825, 168501, 158647, 278157, 72843, 21977, 211307, 175561, 104836, 72974,
    117406, 40913, 152466, 77721, 111783, 123248, 112430, 143090, 63492, 111852, 26952, 158118,
    33022, 37072, 103495, 169462, 112597, 112626, 83860, 157023, 248754, 11567, 74989, 141654,
    117439, 30639, 203677, 13774, 306293, 85019, 73100, 158885, 125021, 239543, 219905, 167465,
    325314, 159558, 169977, 244628, 176608, 250273, 133107, 125601, 303072, 117500, 238232,
    181268, 15903, 309574, 317199, 140285, 160585, 143353, 277592, 80121, 288359, 67544, 123295,
    167009, 174476, 57077, 119404, 7340, 7348, 161473, 222555, 260094, 161539, 128641, 277124,
    266253, 114304, 203940, 244237, 123340, 57709, 142048, 322590, 314603]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [72, 25435, 47596, 345, 33488, 74681, 224059, 39464, 79199, 222359, 236942, 141174, 92346,
    21062, 49925, 70117, 198519, 142191, 52296, 82621, 79881, 141187, 59429, 74802, 77372, 1398,
    52940, 8989, 156827, 85546, 211911, 80463, 22199, 70883, 29436, 70814, 26337, 92717, 145302,
    165812, 240200, 61168, 142869, 83466, 180647, 80866, 27796, 172344, 61602, 142714, 263800,
    147064, 72154, 208321, 81116, 144570, 155309, 266674, 136340, 112403, 143676, 176153, 314360,
    303688, 160390, 88575, 274774, 195359, 73792, 114101, 149284, 295451]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [81885, 123599, 47596, 25435, 35591, 39212, 74681, 70943, 59429, 142812, 648, 1398, 151183,
    110234, 141187, 198519, 74802, 52940, 52296, 211911, 82621, 22199, 205015, 180454, 48492,
    70883, 85479, 145302, 93538, 61168, 142869, 232193, 83466, 110597, 118334, 77103, 180647,
    80866, 172344, 142268, 61602, 147064, 3972, 80761, 72154, 199112, 37713, 96751, 143676,
    320077, 64787, 176153, 176245, 304381, 314360, 283676, 303688, 160390, 42883, 24469, 220659]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [81885, 32, 74545, 192622, 109, 123599, 20607, 20169, 50787, 171828, 648, 9723, 110234, 79881,
    141187, 8428, 1398, 50908, 11017, 28405, 198519, 21676, 198637, 985, 38899, 82621, 61168,
    205937, 110597, 122534, 172344, 180454, 168186, 308158, 176153, 160390, 24469]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [84746, 25265, 20169, 25435, 47596, 345, 8125, 8428, 145236, 141174, 1398, 50908, 21062, 70117,
    198519, 110234, 118188, 102338, 74802, 21676, 85441, 145336, 142515, 11688, 11017, 80866,
    28405, 36560, 70883, 52803, 26337, 9262, 38899, 266631, 240200, 77430, 94622, 80315, 110835,
    61602, 30425, 208321, 282778, 155309, 112403, 37713, 138842, 13596, 232605, 196451, 188589,
    16058, 195359, 283895, 149284, 114412, 17100, 17188]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [25242, 228157, 25265, 69957, 72, 32265, 59014, 25435, 28307, 192622, 27319, 82185, 25334, 212,
    345, 79199, 35543, 51645, 49925, 59112, 31680, 93013, 76712, 76730, 82751, 36512, 20638,
    59480, 26337, 102653, 141174, 20434, 121701, 145236, 28357, 228200, 513, 20737, 118188,
    175181, 51988, 235681, 101686, 50919, 52629, 236942, 116037, 31900, 36452, 109997, 9145,
    168789, 21062, 51950, 79214, 27406, 52803, 110265, 28906, 276, 25814, 1033, 70883, 49560,
    1314, 8989, 84780, 205899, 141264, 129700, 27782, 28675, 70445, 8959, 28753, 143039, 32412,
    277483, 32493, 22235, 138526, 11688, 29216, 80866, 116967, 145377, 52690, 82419, 85373, 85441,
    109973, 9190, 9741, 165812, 131344, 240200, 206008, 246045, 110476, 37194, 241250, 146797,
    10418, 290788, 131408, 2375, 110835, 112134, 86390, 213687, 55041, 103359, 118357, 189958,
    188353, 151624, 278157, 2879, 12870, 30639, 102404, 92717, 38880, 118174, 28586, 83466,
    110587, 245682, 266728, 244813, 77263, 80315, 219591, 31845, 119158, 130445, 54822, 222434,
    72757, 263800, 248715, 3872, 169627, 192875, 143162, 146331, 168501, 152344, 232472, 50109,
    5008, 208321, 40330, 81116, 282778, 155309, 40913, 112403, 63492, 151704, 131992, 157023,
    74989, 13596, 26266, 54122, 12858, 32104, 63621, 64010, 112044, 83888, 73100, 232605, 239543,
    143209, 108103, 200297, 196547, 252817, 306832, 283635, 174185, 297025, 214989, 112723,
    125601, 66286, 117490, 250413, 250423, 238232, 193924, 250558, 319390, 130816, 6853, 133734,
    28102, 195359, 80121, 255035, 288359, 143413, 161091, 126607, 215413, 174476, 323919, 73856,
    189497, 291166, 114006, 277044, 119404, 78734, 7340, 7348, 114101, 161443, 260094, 161539,
    309437, 277124, 149284, 114412, 114426, 260157, 244721, 264644, 284031, 313735, 149517]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [79155, 58966, 32247, 75862, 142194, 31730, 184423, 35563, 25370, 165431, 80407, 47596, 8268,
    70207, 214116, 109839, 20484, 51910, 79247, 131097, 277662, 224059, 74625, 52940, 141185,
    70117, 118602, 79299, 33269, 49482, 74681, 32374, 110237, 60933, 750, 60019, 60373, 27680,
    84873, 49575, 49915, 77372, 59756, 39510, 75928, 123942, 71919, 4373, 55462, 27364, 9036,
    52482, 131107, 59608, 151076, 85546, 197033, 198037, 180647, 38975, 47750, 144494, 206628,
    236587, 71502, 143631, 184577, 86913, 111533, 266674, 12496, 136346, 86750, 172120, 63552,
    55609, 2950, 116748, 98317, 141907, 298731, 6283, 130097, 133893, 16680, 308295, 235500,
    126924, 38307]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [79155, 59001, 115795, 20235, 20545, 51801, 184398, 35563, 186, 28327, 74625, 47596, 8268,
    95708, 118575, 183662, 214116, 92346, 109839, 74681, 224059, 70207, 109903, 52940, 52509,
    70117, 118602, 33269, 8552, 60099, 110377, 21682, 168722, 79881, 141187, 51910, 8526, 60467,
    141237, 21403, 141226, 216244, 32374, 243886, 165479, 171799, 77372, 151187, 60153, 150945,
    110480, 33358, 85831, 96647, 4373, 51890, 59276, 27364, 108882, 39575, 39550, 131107, 120078,
    123110, 120634, 168056, 86143, 128324, 11017, 110873, 180647, 27796, 241918, 95237, 141526,
    143631, 142714, 214331, 169076, 294998, 276378, 152466, 266674, 77721, 123248, 103495, 138842,
    55609, 112682, 2950, 116748, 203677, 158885, 141763, 249450, 325423, 88575, 274774, 302050,
    197310, 140608, 57077, 114304, 295451]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [79155, 8125, 8182, 20169, 115795, 20235, 69930, 49448, 28327, 20371, 20480, 74625, 95708,
    49483, 28405, 8428, 79317, 20613, 109825, 8552, 136643, 277662, 110288, 110377, 21403, 38899,
    168722, 60933, 70117, 118602, 207917, 8524, 21676, 52509, 165479, 151905, 59276, 216244,
    60842, 33358, 96647, 4373, 116748, 183662, 71193, 59985, 39550, 116361, 110214, 168757,
    204445, 142515, 54259, 110480, 128324, 11017, 38975, 61602, 34109, 169082, 53962, 122150,
    123248, 152519, 37713, 2950, 13774, 158885, 196451, 250096, 5902, 250273, 192980, 140277,
    315495, 267434, 57077, 283895, 114304, 142652, 142062, 287959]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [81885, 20169, 58968, 115795, 79155, 32245, 20235, 8125, 25370, 20222, 8258, 8428, 38899, 35563,
    20484, 21676, 32374, 60933, 69930, 33269, 207917, 8524, 60373, 21403, 185625, 51910, 109825,
    11017, 33344, 60019, 27680, 85546, 110165, 142878, 110480, 116400, 38975, 120726, 41369,
    237624, 124437, 147611, 266674, 13970, 223617, 37139, 164019, 64144, 196451, 98317, 250096,
    5902, 192980, 6283, 148519, 316224, 140277, 113401]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [81885, 79155, 25265, 8096, 8125, 228157, 38695, 39161, 74533, 20169, 25435, 35563, 115848,
    49809, 20222, 192622, 84764, 109, 138000, 36323, 25334, 25773, 75816, 51645, 109804, 82751,
    174, 70025, 20371, 276, 141174, 28405, 102338, 33550, 20531, 8428, 28327, 8499, 76677, 109923,
    51988, 136209, 145236, 102333, 109855, 74614, 25814, 135842, 20664, 109825, 8524, 74670, 8701,
    219219, 676, 129584, 304249, 185613, 102653, 156687, 76769, 110377, 36607, 100729, 50024,
    109964, 110165, 60459, 116001, 1033, 21356, 110025, 9228, 39575, 52803, 82662, 110284, 110288,
    36560, 59985, 109999, 85383, 109973, 39626, 110265, 27415, 38732, 31886, 71185, 21676, 79214,
    27406, 116130, 59630, 151214, 38899, 192770, 110214, 39550, 8959, 74739, 206508, 28753, 9262,
    21544, 28586, 84780, 216244, 76920, 38800, 32412, 110195, 249778, 110570, 110630, 50908,
    93345, 77813, 110191, 157683, 2004, 91244, 151873, 110476, 11017, 80628, 110938, 47678, 47281,
    199032, 10840, 168090, 11653, 100628, 11688, 110480, 53325, 110422, 22421, 40215, 173982,
    268081, 26723, 130427, 116967, 63099, 78005, 111418, 112144, 112188, 205806, 26885, 193352,
    147611, 208372, 92717, 38880, 118174, 110557, 22289, 61917, 155191, 197102, 10789, 104673,
    111315, 11918, 217309, 172393, 112134, 102091, 111481, 112233, 203611, 111062, 13922, 111084,
    4196, 152402, 308158, 111164, 194365, 111173, 111728, 111199, 83289, 105339, 248737, 13550,
    283234, 111872, 73014, 111983, 116724, 86776, 97678, 111228, 211976, 77789, 12970, 203473,
    269074, 10330, 11033, 111286, 33745, 216337, 214306, 11411, 232222, 29749, 112252, 111500,
    12108, 186036, 232148, 2652, 3872, 63809, 55173, 111558, 224769, 111580, 229421, 63864, 4048,
    77614, 112362, 111109, 117346, 2865, 295227, 152449, 112403, 143085, 112430, 62702, 12529,
    62720, 63492, 151704, 112453, 152519, 112485, 131992, 249854, 112502, 112512, 83860, 223617,
    37103, 74989, 108642, 111990, 112662, 112005, 112693, 112063, 55738, 129191, 186157, 83987,
    239543, 272463, 159002, 205193, 125125, 137434, 269539, 323996, 132575, 157038, 132588,
    159462, 327219, 257445, 5505, 250096, 109173, 305179, 125369, 24027, 169965, 132841, 268593,
    302321, 103698, 191857, 132932, 42594, 250257, 233228, 15280, 125535, 219004, 209311, 302824,
    125601, 325449, 112842, 189391, 15504, 316145, 37945, 122708, 117490, 192980, 250413, 112982,
    220264, 238232, 264248, 311012, 113059, 113081, 15903, 113295, 78554, 113305, 113318, 113328,
    272733, 241079, 292937, 275784, 34662, 78569, 317199, 292804, 80101, 220459, 39042, 286808,
    16058, 38038, 113413, 319390, 197310, 181750, 170497, 196689, 143335, 329244, 246878, 126285,
    259965, 6914, 318542, 6978, 92146, 170670, 7026, 287873, 140587, 135611, 144003, 143570,
    293442, 113660, 212007, 67432, 24561, 202311, 316030, 18070, 115116, 115123, 329144, 190311,
    102525, 180030, 184286, 127634, 24863, 18785, 150059, 106958, 109746, 307639, 115329, 329257,
    265070, 115430, 69379, 107105, 115536, 178526, 39120, 118049, 115573, 328809, 115596, 58701,
    115680, 115706, 268013, 120257, 308125, 115735, 150750, 306683, 258811, 153953, 256351, 45665,
    323642]
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [25242, 69957, 69930, 72, 31658, 32265, 28307, 118944, 32692, 20235, 198009, 345, 20416, 76712,
    107458, 20480, 49925, 51950, 513, 51887, 206571, 8622, 79589, 28357, 190699, 212, 82259,
    207917, 74720, 194, 175181, 118188, 21062, 82789, 32438, 283219, 79374, 151020, 181508, 483,
    93378, 9542, 145377, 116315, 1314, 168076, 76761, 241333, 33269, 108571, 76094, 50919, 9709,
    76911, 32924, 110587, 118211, 123792, 21473, 168902, 224423, 85642, 85730, 120495, 181741,
    36938, 4443, 208659, 59823, 1055, 59599, 85441, 28611, 224220, 192823, 131344, 124576, 165836,
    120671, 197083, 248679, 95230, 29216, 80866, 38975, 118997, 119030, 179243, 219575, 36800,
    119158, 194081, 152321, 185409, 26943, 259639, 41166, 13774, 101686, 118246, 22166, 107562,
    206008, 138526, 26463, 37194, 204984, 71823, 33344, 53585, 241413, 116481, 53665, 146993,
    274114, 138556, 116523, 78029, 62142, 12049, 120726, 242033, 34163, 75514, 29855, 248715,
    4010, 83729, 263438, 26825, 4951, 278157, 240274, 152344, 123464, 37641, 237682, 12466,
    291870, 12496, 83279, 13970, 147662, 72230, 83809, 83335, 117439, 120809, 147399, 23720,
    73100, 283106, 23744, 232605, 232637, 214684, 165904, 314482, 176285, 232981, 320248, 65550,
    236706, 65993, 284764, 221927, 278331, 235338, 312910, 314800, 6057, 119328, 6255, 250523,
    120912, 148519, 177201, 160537, 113401, 321614, 121002, 238482, 216661, 28102, 239687, 318965,
    195359, 298791, 318664, 58168, 192450, 217655, 121312, 127735, 310376, 304891, 34983, 27178,
    121350, 227666, 227794, 38646, 95630, 115627, 121414, 69762, 20036, 325150, 203114]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [15, 25310, 58943, 25370, 85100, 32245, 144388, 58968, 8473, 154551, 121701, 136653, 222625,
    110077, 2016, 70540, 223965, 70883, 32374, 49550, 50738, 211192, 70799, 240200, 369, 217672,
    28768, 123813, 185625, 107515, 61870, 165812, 116400, 30271, 279512, 30522, 130523, 121801,
    37767, 12887, 30639, 261745, 200297, 252817, 130816, 6853, 66990, 31190]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [15, 25310, 58943, 25354, 85100, 27319, 144388, 115913, 28439, 49483, 93013, 154551, 222625,
    83003, 2016, 25401, 1110, 70883, 70799, 110014, 115795, 49448, 50738, 70540, 121701, 74625,
    26337, 168397, 83766, 218263, 217672, 145487, 246014, 165812, 143612, 54259, 34109, 103300,
    122150, 253839, 30639, 5532, 193988, 252817, 160390, 228546, 220575, 235441]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [32, 74545, 8153, 25462, 82228, 25354, 168016, 109771, 115795, 27319, 85100, 115913, 50738,
    70540, 69974, 110367, 20248, 144388, 93013, 25569, 28439, 145487, 2016, 23205, 49938, 115932,
    154551, 110014, 32374, 52191, 143050, 83766, 145175, 95143, 145409, 116797, 1085, 246014,
    59955, 75972, 266273, 121539, 13440, 54098, 218263, 49448, 25401, 48557, 985, 21275, 104211,
    230690, 228865, 165733, 123442, 121488, 30271, 26757, 92622, 223422, 12764, 29930, 37765,
    119286, 30639, 214242, 125002, 160390, 310626, 250558, 155622, 161999, 239799, 309789, 100002]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [15, 32, 25462, 25354, 85100, 69974, 8250, 20248, 222625, 184423, 58955, 27272, 74625, 59642,
    204644, 59121, 32374, 2016, 35591, 95143, 1085, 123813, 246014, 13027, 218263, 369, 70883,
    198637, 110014, 230690, 185691, 93569, 123442, 156937, 36773, 219642, 316876, 11449, 83663,
    279512, 30522, 13440, 107991, 37765, 83959, 123489, 125002, 261745, 160036, 37903, 160390,
    310626, 126415, 31198]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 47086, 25242, 74545, 82228, 25569, 59001, 115795, 8153, 85100, 28439, 28307, 27319, 168016,
    69976, 115859, 51433, 28357, 95166, 107458, 50738, 76660, 70540, 154551, 93013, 74625, 49448,
    49458, 25401, 76700, 25853, 20638, 513, 110367, 115913, 49938, 70222, 115932, 51950, 237465,
    31776, 59443, 145377, 168076, 151020, 9279, 144388, 118188, 9544, 1895, 131471, 145158, 76094,
    145409, 985, 116797, 116361, 110234, 196340, 228865, 32818, 154745, 74802, 59833, 157563,
    1318, 52509, 122330, 1621, 157612, 145487, 145569, 9741, 246014, 32924, 21473, 165836, 198058,
    168100, 2144, 116934, 122534, 13188, 242033, 185409, 77749, 30637, 198637, 116315, 1271,
    59599, 85373, 21275, 240808, 21414, 76761, 28611, 107562, 79695, 77839, 124576, 86161, 165733,
    224423, 33358, 38975, 27834, 121488, 274114, 179243, 219575, 62055, 86369, 123124, 116517,
    26757, 122556, 34109, 122598, 105063, 30425, 122448, 248715, 144126, 83729, 26825, 246270,
    278157, 152321, 112392, 4303, 167344, 37641, 237682, 100974, 81133, 40913, 4373, 83279, 29930,
    83335, 117439, 21639, 37767, 119286, 122656, 214242, 13774, 238092, 176604, 229691, 231102,
    235338, 312910, 160390, 301150, 140079, 122745, 155622, 278481, 298791, 161999, 229043,
    122985, 31578, 321720, 309789, 34983]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [69957, 25348, 69930, 236033, 74720, 25310, 31658, 345, 79617, 194, 82789, 2016, 207917, 53585,
    181741, 230248, 41166, 39682, 52642, 85441, 52876, 28768, 28965, 175253, 110587, 80866, 53665,
    78021, 289053, 13885, 32068, 122150, 11593, 314482, 262075, 195359, 106619, 68719]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [123599, 277662, 69930, 51801, 25310, 141155, 236033, 8771, 648, 192763, 70207, 228189, 82789,
    60099, 120428, 82259, 21213, 29436, 155087, 52642, 222625, 52168, 137047, 116192, 198519,
    52876, 110154, 168397, 157907, 230248, 22513, 123183, 78021, 289053, 138629, 32068, 92622,
    4937, 276753, 26862, 111783, 37828, 131543, 83384, 262075, 58176, 221261, 78978, 19023]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [141155, 47961, 228189, 45741, 648, 23205, 60099, 35675, 53585, 181741, 120428, 207917, 155087,
    36486, 52876, 104211, 241239, 137047, 266273, 116192, 216401, 27432, 145175, 33269, 123139,
    184088, 1686, 116144, 110148, 118261, 35191, 21082, 157907, 230248, 22513, 123183, 32068,
    3845, 29855, 92622, 4937, 22672, 111103, 122150, 223422, 12764, 11593, 83384, 312851, 105652,
    278307, 281890, 125728, 88989, 103839, 19023, 284194, 38646, 118073]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [69957, 25354, 69930, 74720, 120010, 47961, 194, 23205, 82789, 2016, 181741, 145175, 207917,
    20480, 104211, 266273, 53585, 218263, 33269, 32438, 116144, 35191, 110587, 116192, 22513,
    78021, 29855, 92622, 4937, 276753, 263438, 223422, 12764, 123478, 11593, 125002, 105652,
    314482, 209011, 6255, 250523, 310626, 195359, 106619, 284194, 38646, 100002]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [32, 47086, 25242, 74545, 207108, 25569, 8153, 115795, 85100, 25462, 27319, 168016, 115859,
    107458, 70540, 47961, 20480, 51950, 27432, 82756, 49448, 49458, 93019, 74625, 154551, 1517,
    145377, 49938, 207917, 25401, 49925, 115932, 110367, 115913, 31776, 25853, 21660, 36486,
    104211, 145175, 144388, 26047, 1895, 228865, 33269, 123139, 116361, 116144, 32924, 35191,
    9503, 23205, 76094, 1449, 145487, 104479, 145569, 123792, 246014, 75972, 2016, 151922, 266273,
    120495, 231482, 121461, 71959, 131471, 116192, 121539, 145158, 74802, 85330, 155087, 203250,
    22156, 27677, 1318, 145409, 116797, 85441, 168076, 157612, 241239, 165836, 4826, 116373,
    248679, 204455, 53585, 107549, 181741, 10182, 228904, 22513, 274132, 111103, 81133, 120801,
    218263, 30637, 101686, 198637, 116319, 1271, 1686, 165739, 93569, 26482, 168106, 116400,
    122438, 22441, 27834, 116934, 121488, 62055, 11884, 86350, 123124, 199486, 116517, 111362,
    211256, 197230, 116625, 3845, 29855, 102098, 92622, 37551, 105144, 4939, 105184, 83729,
    263438, 120764, 26874, 50268, 4303, 138432, 37641, 237682, 179154, 40913, 223422, 185409,
    12764, 54098, 83335, 76074, 119286, 125002, 312851, 105652, 238092, 209011, 280727, 142419,
    281890, 125728, 314800, 119328, 6255, 170480, 117542, 250523, 310626, 6762, 155622, 278481,
    149080, 113635, 298791, 31418, 161970, 161999, 234347, 103839, 253617, 253729, 321720, 127774,
    309791, 79014, 34983, 284194, 38646, 95630, 118073, 69709, 253215]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [58932, 82228, 8130, 69976, 31658, 50738, 74720, 64, 51433, 25354, 115972, 120010, 20638,
    118211, 9279, 48823, 212, 95143, 9544, 77749, 69930, 20959, 118188, 32438, 59599, 12466,
    83279, 29930, 314731, 250558, 16460]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [58932, 69976, 32258, 76660, 50738, 141155, 51433, 9279, 59121, 118261, 137047, 48823, 70150,
    198542, 45741, 448, 513, 110148, 77749, 118602, 198519, 184088, 59599, 240808, 116168, 21082,
    102048, 154886, 100763, 22407, 118720, 32068, 144126, 167344, 4373, 83279, 314731, 250558,
    162028, 118851, 19023]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [58932, 8130, 69976, 32258, 76660, 50738, 154534, 25354, 115972, 9279, 59121, 118261, 137047,
    48823, 20638, 70150, 36392, 45741, 448, 110148, 131191, 77749, 203211, 20959, 20642, 198519,
    245970, 21082, 21096, 222734, 37267, 100763, 22407, 121516, 118720, 23418, 13440, 167344,
    83279, 2964, 176604, 250558, 277343, 31198, 16460, 162028, 19023, 118917]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [58932, 8130, 69974, 31658, 27272, 64, 51431, 25354, 120010, 36392, 45741, 115972, 76903, 48823,
    118188, 32438, 59121, 95143, 110148, 212, 20959, 448, 198696, 230690, 60444, 100763, 22407,
    154944, 35316, 121516, 23418, 13440, 183809, 233539, 250558, 31198, 16460, 119754]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32, 25242, 74545, 207108, 8130, 51613, 25354, 8153, 69930, 31658, 85100, 69974, 25462, 27272,
    64, 27319, 25529, 107458, 32692, 118944, 20480, 59121, 51950, 8351, 207917, 49938, 115972,
    51431, 20248, 32438, 118188, 31778, 95143, 26047, 108740, 74625, 20959, 168076, 151020,
    110367, 76911, 32924, 212, 115913, 283219, 84828, 21096, 9503, 25401, 51870, 21660, 1314,
    104211, 123792, 221595, 23205, 54686, 49925, 230690, 185691, 246014, 248679, 266273, 245105,
    29216, 53585, 120495, 231482, 181741, 21931, 101719, 119030, 228904, 124663, 121539, 111103,
    13440, 50268, 152344, 12821, 218263, 85330, 21275, 26463, 2016, 197083, 79711, 156937, 116400,
    146993, 121516, 111362, 37382, 23424, 116998, 112204, 4010, 120748, 263438, 163696, 26874,
    37641, 291870, 223422, 12764, 54098, 83335, 37765, 123489, 125002, 314482, 280727, 138058,
    33382, 310626, 155622, 31198, 16460, 126473, 113690, 298791, 31418, 161970, 161999, 221175,
    296013, 269228, 107012, 284194, 119754, 69762, 119765, 25221, 228845]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [69957, 32265, 184423, 58955, 194, 108769, 120010, 49797, 175181, 70883, 59642, 28461, 369,
    82213, 76094, 21414, 110148, 60444, 21473, 59955, 36773, 146903, 30522, 36396, 198696, 50919,
    116360, 123813, 165836, 35316, 224555, 30271, 116523, 118721, 83729, 105257, 237682, 5156,
    284764, 221927]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [25569, 69957, 168016, 74720, 27432, 194, 120010, 47961, 144388, 25853, 115932, 93019, 145377,
    76094, 228865, 71959, 185409, 36392, 368, 175181, 198706, 50919, 116361, 123813, 21473, 4826,
    151922, 35316, 123124, 116523, 211256, 83729, 4127, 237682, 12466, 83279, 29930, 30637,
    289654, 297830, 127774, 309791, 79014, 34983]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [58932, 184423, 45720, 364, 47961, 27432, 120010, 93019, 115932, 76094, 74802, 59822, 198696,
    145377, 8986, 110148, 228865, 22407, 71959, 116192, 22513, 116523, 30522, 36392, 59642,
    118246, 116361, 123813, 60444, 258763, 4826, 151922, 154944, 48823, 35316, 147525, 23418,
    83729, 138432, 237682, 185409, 233539, 289654, 18765, 257373]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [184423, 51579, 58955, 194, 45720, 364, 108769, 25542, 93019, 618, 20300, 28461, 369, 94456,
    74802, 8986, 21414, 21473, 119849, 36773, 146903, 154055, 10550, 71959, 30522, 36396, 59822,
    198696, 50919, 59642, 116361, 123813, 110148, 60444, 258763, 154944, 48823, 35316, 224555,
    116192, 11935, 118721, 12319, 4127, 5156, 233539, 16086, 307322, 36111, 162696, 267912]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [31658, 28294, 69930, 58955, 58968, 20222, 72, 25462, 25370, 123717, 25334, 74567, 115816,
    25773, 234882, 194, 28357, 184423, 189178, 69974, 165423, 123733, 81918, 74578, 76712, 236033,
    102561, 32322, 33269, 28509, 36548, 185613, 29089, 25822, 20484, 75853, 52141, 369, 20706,
    207917, 28467, 32438, 8473, 20416, 8959, 197453, 166065, 39315, 36502, 36526, 123756, 49797,
    8655, 175141, 123760, 207944, 211163, 154503, 104455, 8865, 107562, 244561, 196922, 1033,
    21544, 116360, 82213, 121701, 9542, 50024, 50919, 74848, 217672, 110309, 85383, 38880, 9145,
    22166, 230690, 70883, 25967, 28630, 38732, 32924, 79214, 118246, 76903, 38934, 846, 28753,
    224220, 71010, 38903, 131020, 144446, 110214, 185625, 32374, 21182, 39774, 206338, 163266,
    70923, 32784, 123813, 204644, 39626, 110265, 116037, 188957, 39704, 110036, 31961, 9639, 1085,
    138232, 59955, 21535, 104479, 22954, 29450, 21473, 39851, 124207, 110873, 110630, 136601,
    26618, 108838, 124633, 29620, 116299, 32470, 35689, 22235, 76177, 198942, 124032, 119849,
    221671, 123942, 11099, 83535, 47750, 48756, 37212, 3467, 2300, 110778, 29018, 169549, 22384,
    146903, 110927, 166551, 96158, 71479, 154385, 30245, 108620, 36800, 77840, 142878, 124211,
    144075, 124021, 92737, 86161, 124063, 156878, 224423, 124255, 80866, 36773, 38975, 50971,
    110679, 110709, 123916, 80606, 236587, 85883, 72650, 152109, 154055, 11849, 37311, 30217,
    120022, 171896, 268081, 121516, 116570, 75466, 41687, 3769, 83675, 279512, 124394, 13324,
    244606, 105257, 30522, 97384, 168411, 107991, 291870, 143085, 30570, 92773, 26969, 260794,
    46479, 185531, 147325, 49851, 46523, 124124, 26300, 124143, 96221, 258763, 124239, 72469,
    131252, 100628, 27606, 11017, 151997, 203521, 197066, 30051, 61963, 189976, 138352, 61972,
    228322, 116470, 11237, 60632, 120537, 36869, 288789, 120099, 30231, 53665, 54647, 26723,
    119147, 118721, 230280, 111467, 112211, 36976, 120726, 29328, 93132, 271073, 83663, 94254,
    102426, 13846, 30361, 29814, 124707, 208301, 124106, 30412, 37048, 124368, 53962, 124406,
    80932, 111593, 4010, 243908, 263438, 163696, 77663, 180981, 103463, 138776, 111130, 111145,
    124794, 72230, 62720, 63494, 37072, 96732, 147284, 112512, 169463, 41054, 93518, 83335, 12775,
    174011, 72324, 22892, 5123, 5156, 37855, 124560, 1985, 205918, 198892, 181929, 30271, 251917,
    111433, 12019, 112188, 111451, 80906, 124649, 29749, 124298, 242033, 119062, 75514, 124735,
    261659, 80997, 158628, 13440, 193496, 109480, 12433, 301854, 40913, 37670, 155319, 22808,
    105371, 29904, 124550, 124821, 246315, 111975, 117439, 87394, 14044, 4700, 29720, 53714,
    107783, 34192, 37510, 205095, 191364, 235073, 118793, 124805, 152519, 112554, 94269, 73096,
    291410, 125002, 23744, 298659, 105499, 32601, 81262, 125033, 125068, 139232, 175899, 103623,
    64375, 14262, 125168, 14285, 125208, 139374, 105810, 179367, 257805, 125247, 33363, 271564,
    14448, 276151, 181112, 283472, 232746, 167465, 232811, 176244, 296109, 65094, 256711, 314228,
    65357, 125315, 166960, 125369, 327838, 200486, 310958, 42462, 198148, 320959, 233102, 15068,
    188632, 228477, 274069, 320287, 189781, 286293, 5837, 254574, 125406, 76373, 174199, 319143,
    196578, 323188, 125510, 133151, 209311, 27034, 125578, 112757, 256734, 79509, 125631, 318468,
    125673, 198222, 194840, 312910, 125711, 128510, 223986, 125728, 226115, 125759, 92910, 141938,
    240715, 125776, 113059, 236334, 125855, 125877, 15644, 143526]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [240503, 113105, 306045, 125989, 216654, 276896, 312941, 78554, 113318, 126022, 120912, 292937,
    78569, 304290, 15932, 179694, 296243, 286808, 312952, 113401, 66920, 126188, 196693, 126220,
    67176, 16207, 295371, 302075, 126309, 126335, 126336, 6904, 240975, 126379, 126390, 16261,
    126415, 328624, 241771, 149102, 31198, 143570, 113660, 126473, 212007, 16474, 187291, 126486,
    305502, 226592, 247101, 113765, 187315, 188687, 113829, 307092, 67590, 252973, 113967, 307149,
    7169, 220723, 38188, 302142, 260600, 197521, 312999, 47853, 126805, 126831, 313037, 203940,
    126832, 119487, 279851, 126848, 177496, 285649, 140895, 119514, 187630, 126924, 195634,
    313041, 126947, 326376, 34794, 302158, 84602, 322143, 127018, 313089, 220964, 177687, 296756,
    17376, 280142, 234127, 285694, 195810, 306472, 292351, 127081, 127093, 31301, 114763, 127126,
    258440, 114858, 127142, 177828, 127161, 252359, 76589, 292370, 127215, 127231, 17827, 127235,
    24815, 31402, 301752, 318100, 82393, 127289, 316030, 312333, 17997, 58138, 161970, 308417,
    298546, 101256, 210427, 183968, 313144, 127338, 127354, 313165, 299027, 298287, 181559,
    101921, 300152, 127379, 18437, 127445, 272094, 127513, 18582, 127542, 326794, 127558, 38529,
    173392, 127625, 202605, 167896, 291374, 127660, 223655, 290754, 303421, 127664, 245892,
    313195, 127747, 279383, 196122, 107046, 239185, 19225, 196184, 288159, 212452, 127804, 178526,
    127817, 69408, 38646, 127845, 206308, 210824, 127869, 313278, 309050, 273358, 270896, 19593,
    127903, 127914, 227918, 19634, 99921, 74397, 313291, 127945, 127966, 234753, 127996, 188925,
    255972, 123411, 292787, 92253, 128032, 325025, 48273, 58701, 19865, 128138, 128154, 118102,
    276258, 107419, 234819, 20007, 100167, 298359, 128208, 20067]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [13, 75779, 58943, 228157, 69911, 32213, 32245, 20169, 35563, 69957, 8100, 27300, 25354, 138001,
    28307, 75862, 192622, 32265, 47163, 31710, 345, 276, 48046, 102653, 70415, 51927, 228200,
    141202, 82791, 8224, 8572, 79843, 80405, 76730, 32712, 25542, 28432, 36396, 31818, 138134,
    25519, 21130, 76661, 51700, 28461, 70190, 20776, 175181, 217113, 25679, 181824, 76745, 20268,
    33472, 145345, 241872, 196900, 60444, 145236, 222359, 27680, 100368, 93342, 60390, 28793,
    8448, 26325, 70714, 151076, 70971, 39882, 154347, 118198, 36730, 128297, 203217, 39476, 50881,
    47396, 52398, 52803, 92709, 36181, 29003, 145393, 70693, 230402, 82928, 84770, 181970, 29177,
    60949, 53369, 95741, 11766, 61946, 35925, 130774, 146478, 77372, 100336, 198811, 1346, 52482,
    203490, 59642, 76761, 109973, 74749, 28768, 82911, 60058, 61870, 22974, 284615, 131382, 29478,
    21757, 136294, 23001, 79711, 129119, 129833, 74938, 222397, 136084, 71864, 290788, 131412,
    83554, 119158, 95491, 146446, 130005, 22787, 12549, 79722, 173527, 27915, 211954, 111962,
    265572, 96856, 34393, 55640, 21227, 28675, 20834, 70445, 131132, 1621, 9190, 10065, 246045,
    29497, 50198, 77059, 261556, 29543, 61413, 223384, 30137, 111329, 86311, 185397, 116523,
    179265, 163368, 62159, 214340, 11449, 240157, 197216, 184577, 208511, 29372, 12139, 122623,
    214461, 107879, 109459, 239444, 13459, 5008, 63413, 13484, 136840, 12581, 121801, 151704,
    12640, 131744, 34368, 112587, 249871, 188521, 147694, 63552, 118372, 41130, 208392, 71600,
    87118, 232340, 3004, 63680, 30639, 112704, 132428, 214841, 314429, 65550, 254525, 252817,
    15052, 220160, 139640, 88049, 15245, 88205, 289271, 245207, 130054, 229796, 284388, 88436,
    233437, 298143, 192107, 194956, 130686, 66993, 223030, 261113, 121002, 133807, 198306, 248612,
    293442, 130191, 135926, 78688, 288359, 136486, 113814, 126638, 173201, 243033, 185362, 224006,
    201592, 205578, 57367, 130220, 121906, 287378, 153435, 284031, 268939, 264668, 279965, 247300,
    187798, 130253, 121121, 89932, 190254, 201984, 244529, 282228, 68361, 227159, 255645, 129258,
    149835, 142799, 326529, 17900, 195918, 35817]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [27261, 20202, 8152, 27276, 198456, 204107, 32295, 31671, 35536, 8251, 25265, 95173, 212, 59060,
    25710, 60373, 94, 25423, 26031, 9527, 71048, 85503, 35878, 100611, 21042, 279476, 94456,
    59985, 21233, 232071, 217982, 35894, 3327, 2363, 61997, 129907, 54865, 184056, 109896, 109863,
    96241, 82419, 1559, 48064, 110139, 11688, 52948, 11728, 71829, 130426, 208484, 53772, 117044,
    13204, 86047, 172550, 23484, 299016, 103359, 131926, 22699, 32985, 48317, 37730, 104929,
    246027, 232315, 199422, 71660, 132390, 246550, 198172, 190143, 133107, 239967, 129759, 281345,
    187308, 188941, 136473, 236447, 197387, 89940, 303250]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [20144, 8152, 204107, 25242, 198456, 8251, 31886, 82185, 59060, 25265, 212, 49925, 513, 71048,
    116001, 192702, 60373, 232071, 60241, 59480, 35878, 25423, 74670, 129584, 25626, 10974, 94456,
    51988, 109896, 59985, 21233, 102404, 85441, 154612, 304507, 3327, 248737, 184056, 96241,
    85330, 128309, 1559, 11688, 52948, 71829, 229517, 296850, 2367, 214202, 186009, 76267, 129907,
    23349, 37382, 13204, 53810, 103359, 131926, 22699, 13970, 175573, 37730, 232315, 132390,
    14914, 286637, 198172, 133107, 129759, 78732, 236447, 149438, 136527, 136558]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [20144, 129776, 27276, 94, 31886, 25242, 8250, 198456, 82185, 109, 49925, 229247, 212, 25710,
    60241, 28906, 116001, 483, 675, 26031, 129584, 109896, 25626, 39575, 232071, 36707, 248679,
    213662, 22344, 94456, 8851, 76023, 76151, 3327, 53032, 84962, 51069, 36560, 59985, 1055, 9510,
    85330, 31916, 9262, 83090, 145997, 11688, 85642, 110570, 158154, 10396, 11728, 229517, 296850,
    2367, 110528, 54497, 229336, 31861, 116983, 37382, 2522, 23484, 158102, 248737, 175573, 76323,
    223617, 112649, 61803, 132390, 42443, 274061, 31082, 192980, 129759, 324913, 67927, 236447,
    222830, 136527, 136558]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [20202, 8152, 27276, 92296, 198456, 94, 82185, 8251, 80357, 25242, 59060, 229247, 60241, 224023,
    25710, 232071, 25423, 8531, 26031, 32675, 675, 279476, 109896, 25626, 35878, 21233, 110139,
    36707, 184056, 96241, 85330, 38775, 21042, 219240, 10911, 3327, 229517, 2367, 37382, 51069,
    94456, 109863, 59985, 1055, 9510, 100611, 96103, 145997, 11688, 158154, 10396, 11728, 71829,
    71124, 234941, 84962, 230270, 229336, 31861, 208484, 2522, 23484, 158102, 248737, 32985,
    223617, 101032, 132390, 108179, 198172, 139774, 31082, 192980, 129759, 113249, 187308, 215342,
    136473, 174548]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [15, 81885, 75779, 228157, 38695, 58943, 32245, 20169, 25242, 35563, 69957, 25435, 28307, 49925,
    82185, 25265, 192622, 32265, 165455, 47163, 212, 345, 276, 141174, 48046, 129584, 102653,
    51988, 70190, 59121, 60241, 49550, 181796, 175181, 222625, 128229, 71050, 31886, 76730,
    192770, 32712, 141202, 82789, 76151, 51887, 79838, 145236, 84780, 36181, 82259, 85330, 3327,
    483, 27406, 39575, 52803, 151076, 76761, 74749, 181970, 284615, 93569, 158154, 53369, 110889,
    59985, 102404, 1621, 61870, 131344, 22974, 29478, 175411, 163794, 11688, 197083, 110570,
    248737, 32978, 77765, 129187, 50908, 145393, 27680, 92717, 120671, 85642, 29543, 119158,
    86311, 11918, 37382, 135427, 12280, 168501, 124437, 111696, 214521, 205108, 131740, 13970,
    22787, 13550, 121801, 175573, 138806, 61803, 74979, 12858, 101032, 30601, 112704, 164019,
    132705, 314429, 65550, 254525, 252817, 274061, 220160, 203738, 109270, 98831, 297025, 125648,
    229796, 274928, 240356, 261113, 121002, 226520, 180324]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [69911, 59014, 75862, 74670, 82822, 513, 163131, 136653, 196900, 28793, 25519, 8572, 9036,
    145345, 241872, 100368, 35543, 25542, 80405, 39476, 59642, 82928, 154612, 240200, 77934,
    36396, 59823, 60373, 21130, 70714, 33344, 265572, 20776, 33189, 1055, 76837, 59600, 9190,
    82911, 60444, 32511, 145983, 10889, 29177, 77059, 79711, 71829, 77970, 11766, 83554, 71142,
    11449, 184577, 214461, 77315, 12549, 79722, 147248, 211954, 241274, 97678, 30639, 5505, 15347,
    112723, 281911, 223030, 198306, 130191]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [79155, 49809, 138000, 8125, 20235, 109, 115848, 74670, 136653, 51950, 156687, 108571, 513,
    20664, 50738, 77930, 80405, 39476, 39243, 9036, 10900, 33344, 8499, 59823, 60373, 145345,
    110480, 77970, 240274, 97678, 30639, 93378, 1055, 9228, 118211, 151214, 28611, 240200, 110476,
    83554, 130427, 112134, 184577, 22691, 83279, 117421, 135487, 111990, 12970, 5505, 236706,
    125601, 221927, 192980, 281911, 130912, 38038, 130816, 6853, 321614, 223030]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [79155, 35591, 49809, 138000, 8125, 85100, 109, 8250, 74670, 196900, 51950, 135842, 20664,
    115848, 83003, 51645, 8499, 39476, 198637, 2016, 128323, 33344, 93378, 1055, 118211, 59642,
    248679, 79711, 13027, 22344, 218263, 25354, 8572, 26047, 71185, 9228, 151214, 145345, 100368,
    9262, 110476, 110480, 229336, 11449, 22691, 83279, 120582, 211954, 97614, 223617, 40378,
    111990, 12970, 65993, 37903, 125601, 221927, 160390, 192980, 306895, 281911, 38038, 293442,
    305516]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [138001, 8250, 109, 52094, 8921, 51950, 196900, 20664, 21130, 8572, 9036, 47396, 145345, 241872,
    27272, 198456, 80405, 100368, 26409, 2016, 213662, 36396, 39476, 70445, 59642, 151214, 82928,
    9262, 93342, 248679, 79711, 128297, 33344, 13027, 77970, 22344, 11766, 12549, 97614, 265572,
    129621, 25354, 8448, 1055, 9228, 80231, 70714, 60444, 83090, 32511, 246045, 29177, 110480,
    51184, 261556, 257426, 229336, 83554, 130427, 112130, 11449, 184577, 136260, 13459, 211405,
    111834, 12581, 211954, 96856, 55640, 12970, 286595, 286637, 192980, 88380, 281911, 278405,
    192235, 310050, 218347, 187110, 223030, 293442]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [81885, 79155, 25242, 32245, 20169, 25265, 8096, 38695, 35563, 198456, 27272, 85100, 82185,
    138001, 109, 28307, 75816, 192622, 25354, 8499, 8250, 49925, 45720, 20248, 8351, 276, 51887,
    32712, 31878, 51950, 8572, 20812, 8921, 212, 108769, 219219, 9228, 21414, 74614, 483, 135842,
    59383, 20662, 229170, 128229, 60241, 29145, 31778, 59121, 33308, 94456, 1055, 196900, 60444,
    85566, 9468, 28461, 118188, 36396, 36560, 110247, 26409, 36181, 91364, 59985, 20910, 83003,
    180814, 52283, 91249, 40238, 109825, 92717, 151214, 283219, 84828, 100368, 9503, 128301,
    116280, 224555, 174, 9262, 131344, 2016, 128323, 248679, 3327, 110889, 245105, 155211, 22344,
    80628, 110936, 120296, 119026, 119158, 214401, 185880, 13536, 120582, 265572, 85330, 27406,
    198637, 36607, 59642, 206498, 84780, 198874, 110476, 110480, 197083, 23003, 30039, 79711,
    158496, 10410, 33344, 13027, 190604, 10585, 116481, 128337, 146993, 289880, 229336, 214306,
    172393, 97076, 124663, 11449, 117088, 116625, 12240, 136260, 223422, 105319, 12549, 248737,
    12581, 124541, 97614, 37103, 40378, 54098, 218263, 128309, 185695, 252119, 157683, 11692,
    85642, 110570, 11135, 61534, 118293, 118997, 120495, 10230, 111333, 112085, 194103, 130427,
    208484, 232222, 37382, 23424, 12138, 212653, 224651, 158782, 128352, 102961, 230510, 152402,
    214521, 97445, 83799, 128383, 37653, 13970, 81161, 112617, 223617, 61803, 169649, 269371,
    208392, 203473, 112063, 239543, 143213, 14249, 303809, 30870, 159241, 98168, 250063, 286595,
    298027, 274061, 194701, 233122, 139640, 286637, 214994, 37899, 33382, 37904, 15539, 245553,
    112896, 242770, 192980, 281911, 278405, 295300, 84331, 297083, 140306, 128569, 121002, 226520,
    305476, 293442, 305516, 115043, 304848, 310760, 202385, 262805, 18348, 190374, 18677, 18700,
    173421, 190684, 298591, 18736, 180030, 121350, 267912, 19373, 197902, 153768, 19427, 178621,
    173579, 128012, 203032, 294485, 39120, 314178, 19804, 69800, 25221, 256351, 45665]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [15, 58943, 35591, 207108, 75779, 25435, 345, 47163, 32265, 70321, 115972, 141202, 145236,
    76730, 48046, 192770, 26169, 70190, 39476, 52482, 241872, 11728, 69957, 141174, 93378, 47396,
    50908, 52803, 27680, 76151, 93342, 29459, 257426, 29543, 86311, 129011, 62612, 22787, 121801,
    211954, 96856, 77765, 55640, 30637, 254525, 42656, 187110]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [15, 32, 49809, 25435, 35591, 207108, 345, 32265, 82751, 228157, 8153, 69957, 32692, 76730,
    115972, 115848, 51645, 25529, 25401, 74625, 192770, 246014, 141174, 20959, 47396, 50908,
    86311, 232519, 205108, 104836, 194365, 111199, 96856, 284764, 240356]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [32, 74545, 207108, 8124, 8130, 39161, 47086, 49809, 8153, 25435, 115848, 51579, 228157, 107458,
    115972, 364, 109855, 168077, 51645, 25401, 74625, 141174, 82751, 20959, 221595, 228904,
    228200, 74802, 9510, 47396, 104211, 93342, 249778, 26169, 11728, 100763, 154944, 78005,
    129011, 111173, 83374, 97897, 233539, 307322, 150750]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [15, 35591, 20202, 47086, 8124, 207108, 8153, 58980, 32265, 345, 51645, 231, 115972, 229247,
    70321, 82755, 69957, 25401, 26031, 171799, 9055, 29459, 74625, 47396, 60046, 11653, 26169,
    26532, 29543, 20959, 74802, 224132, 93342, 9801, 165739, 10911, 53730, 185929, 129011, 111199,
    76061, 211954, 12723, 30637, 219874, 169863, 42656, 284764, 125720, 94903, 233539, 38031,
    24505]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [15, 20144, 32245, 20202, 20169, 25242, 47086, 69957, 8100, 32213, 27276, 138001, 82185, 109,
    28307, 25354, 198456, 47163, 8182, 8250, 32265, 345, 212, 28432, 141202, 31710, 25494, 26031,
    276, 70415, 20278, 51887, 20459, 8224, 231, 32712, 168077, 76661, 59121, 675, 151214, 229247,
    20268, 70292, 25679, 36560, 25756, 60241, 8677, 94456, 33472, 25626, 196900, 60444, 36707,
    29085, 219223, 8851, 60046, 28793, 28906, 119789, 483, 70190, 306333, 1055, 47396, 85330,
    26325, 110139, 25542, 31778, 9510, 92709, 21414, 32800, 100368, 154347, 59985, 50881, 9228,
    52482, 203490, 283219, 29459, 10911, 248679, 128301, 22344, 8448, 203342, 38775, 80231, 9190,
    83436, 10288, 22974, 23001, 3327, 245105, 2522, 29372, 33942, 21227, 120357, 33232, 70445,
    59642, 93342, 39882, 104551, 131344, 83090, 29177, 50198, 197083, 222734, 146775, 158154,
    83489, 110510, 29194, 10396, 26540, 168100, 11728, 257426, 29543, 13027, 131412, 206763,
    94552, 29001, 130776, 84962, 37382, 208511, 185929, 13458, 128383, 111199, 22787, 12549,
    248737, 79722, 248391, 27915, 211954, 207741, 269371, 51069, 101032, 4556, 185984, 12991,
    28675, 74749, 20910, 9260, 61870, 142242, 110476, 11692, 85642, 110570, 10410, 129119, 11135,
    229517, 61415, 26197, 110528, 54497, 30141, 229336, 86311, 95491, 179265, 36944, 31861,
    208484, 194463, 97076, 53730, 240157, 199858, 37472, 122609, 224651, 72114, 23484, 55262,
    194314, 129011, 211405, 2893, 13529, 12581, 12614, 297724, 223617, 61803, 188521, 37102,
    132002, 265572, 208392, 185214, 30637, 188431, 37856, 30694, 236200, 30817, 30870, 219874,
    132390, 214841, 314039, 194701, 297025, 31082, 192980, 186800, 284388, 186838, 297083, 194956,
    194965, 324913, 113215, 288836, 176938, 194006, 310050, 238427, 218347, 187110, 121002,
    240375, 325051, 128611, 205578, 44034, 153435, 284031, 177665, 187798, 305726, 17475, 17493,
    282228, 44700, 245598, 129258, 266039, 326529, 17900, 195918]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [75779, 35563, 69911, 94, 192622, 8124, 142194, 80357, 92296, 32675, 168740, 8531, 102653,
    82791, 145220, 39575, 39263, 9071, 232071, 76745, 184056, 80405, 175181, 9026, 25710, 145236,
    21130, 129689, 219240, 30095, 203217, 109863, 25936, 52803, 38868, 70971, 79695, 60178, 60058,
    165733, 10969, 53032, 3546, 117088, 166772, 173527, 12723, 25423, 79843, 31916, 100336,
    100611, 109973, 230402, 129341, 145997, 218970, 40022, 261556, 95741, 228396, 119135, 37258,
    83554, 35723, 117163, 109469, 32985, 146478, 232315, 63552, 116712, 65550, 129759, 261113,
    130191, 190254, 285707, 35817]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [81885, 58943, 75779, 69911, 192622, 35563, 25265, 49925, 31878, 70321, 76730, 20812, 102653,
    145220, 128229, 26409, 80405, 48046, 175181, 145236, 39575, 76744, 9026, 9055, 198637, 52803,
    145345, 36181, 181970, 2016, 129621, 174, 21130, 70971, 230402, 246045, 40022, 261556, 53369,
    110889, 158496, 33344, 83554, 130427, 117088, 12240, 12281, 112587, 97614, 65550, 274061,
    42656, 226041, 295300, 261113, 129061]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [81885, 59021, 58980, 207108, 192622, 8124, 85100, 25265, 35563, 8153, 31878, 45720, 20812,
    115972, 145220, 128229, 31664, 70321, 74802, 168740, 26409, 25401, 135842, 96105, 165739,
    49925, 25984, 9360, 181970, 2016, 76744, 174, 9026, 9055, 9674, 198637, 38868, 30039, 155211,
    130427, 214306, 117088, 12240, 109469, 147586, 136260, 76061, 97614, 12723, 54098, 129621,
    83947, 109034, 14249, 233122, 42656, 33382, 226041, 125720, 295300, 233539]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [79160, 58980, 69911, 8124, 70321, 92296, 142194, 8531, 39575, 168740, 8403, 32675, 145220,
    33282, 76744, 45720, 184056, 31770, 39263, 9026, 20812, 109863, 25984, 96105, 165733, 198696,
    9674, 25936, 198637, 21119, 31916, 38868, 9360, 145085, 287534, 31939, 219240, 145997, 33344,
    3546, 83554, 117088, 166772, 12723, 174, 203217, 1294, 70769, 142685, 109973, 70971, 230402,
    9553, 79687, 129689, 218970, 40022, 154680, 129724, 54375, 95741, 53032, 228396, 37258,
    234951, 117163, 12240, 109469, 147586, 136260, 29951, 143671, 14249, 233122, 42656, 226041,
    125720, 42726, 295300, 84331, 244489, 130191, 226907, 191091, 89932, 285707, 240011, 35817]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (5, 3, 3) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,8,7) (1,0,1) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,8,5) (1,0,1) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,8,5) (1,0,1) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,8,7) (1,0,1) R11.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,8,3) (1,0,1) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,8,1) (1,0,1) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,8,1) (1,0,1) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,8,3) (1,0,1) R11.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,8,3) (1,0,1) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,8,1) (1,0,1) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,8,1) (1,0,1) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,8,3) (1,0,1) R11.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,8,7) (1,0,1) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,8,5) (1,0,1) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,8,5) (1,0,1) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,8,7) (1,0,1) R11.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,8,-1) (1,0,1) R11.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,8,-3) (1,0,1) R11.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,8,-3) (1,0,1) R11.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,8,-1) (1,0,1) R11.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,4,-1) (1,0,1) R11.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,8,-5) (1,0,1) R11.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (5,3,3) (7,8,-7) (1,0,1) R11.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,8,-7) (1,0,1) R11.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (5,3,3) (5,8,-5) (1,0,1) R11.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,4,-3) (1,0,1) R11.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,8,-5) (1,0,1) R11.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,8,-7) (1,0,1) R11.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,8,-7) (1,0,1) R11.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,8,-5) (1,0,1) R11.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,4,-3) (1,0,1) R11.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,8,-1) (1,0,1) R11.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (5,3,3) (3,8,-3) (1,0,1) R11.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,8,-3) (1,0,1) R11.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,8,-1) (1,0,1) R11.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,4,-1) (1,0,1) R11.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (5,3,3) (1,2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,8,-1) (1,0,1) R11.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,8,-3) (1,0,1) R11.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,8,-3) (1,0,1) R11.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,8,-1) (1,0,1) R11.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,4,-1) (1,0,1) R11.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,8,-5) (1,0,1) R11.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,8,-7) (1,0,1) R11.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,8,-7) (1,0,1) R11.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,8,-5) (1,0,1) R11.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,4,-3) (1,0,1) R11.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,8,-5) (1,0,1) R11.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,8,-7) (1,0,1) R11.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,8,-7) (1,0,1) R11.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,8,-5) (1,0,1) R11.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,4,-3) (1,0,1) R11.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,8,-1) (1,0,1) R11.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,8,-3) (1,0,1) R11.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,8,-3) (1,0,1) R11.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,8,-1) (1,0,1) R11.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,4,-1) (1,0,1) R11.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,8,7) (1,0,1) R11.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,8,5) (1,0,1) R11.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,8,5) (1,0,1) R11.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,8,7) (1,0,1) R11.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,4,3) (1,0,1) R11.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,8,3) (1,0,1) R11.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,8,1) (1,0,1) R11.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,8,1) (1,0,1) R11.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,8,3) (1,0,1) R11.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,4,1) (1,0,1) R11.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,8,3) (1,0,1) R11.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,8,1) (1,0,1) R11.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,8,1) (1,0,1) R11.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,8,3) (1,0,1) R11.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,4,1) (1,0,1) R11.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,8,7) (1,0,1) R11.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (5,3,3) (-5,8,5) (1,0,1) R11.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,8,5) (1,0,1) R11.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (5,3,3) (-7,8,7) (1,0,1) R11.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (5,3,3) (-3,4,3) (1,0,1) R11.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (5,3,3) (-1,2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (5,3,3) (0,1,0) (1,0,1) R11.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (5,3,3) (0,1,0) (1,0,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo3.R11.PosY
