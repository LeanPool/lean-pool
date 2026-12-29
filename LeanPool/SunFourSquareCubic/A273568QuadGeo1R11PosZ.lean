/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R11Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R11.PosZ
/-- Packed bitset 0 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask0 : Nat := sunMask% [
  "80100b80040bf8960b84f00bg12/8240fbffffffb1331b85f40bfffffff00ffbcc4c4fa00f0fbf391b8810",
  "0bd1f11fd2400b9f1f8bffffff9c848984f289ffffffe6008b84f0f9ffffffb53399850089fffffff4fff9",
  "ce44cd842fffb51ff98e108fdd999d86408984106b8040fd9cc44991f15bg12/8240f9ffffffb333598100",
  "49fffffff01ff9cf4f4f9f9ffbb319f9cc1049ff337b824049g109/1119bf91199fd9599f5ffddfffffff3",
  "9f9bff51f9g13/11199g13/d5fdfff3f9bf199b9f911ddf11199ff5999g108/d1119b9f1119ffffff91f11",
  "bg12/9371f9ffffffb1731991f119fffffff11ff9ff777f999f9bb11919b9ff1bd11119b35119g108/a0f0",
  "fb80ff2998fc0991f919ffffff82f00980f8fdfffffff5f75dg13/0fffbccf44d81ff0fbff99988f889fff",
  "ddd82f08f8012cbf010099894f980f009ffffff821009a272fbffffffb13339931159fffffff01ff9ccdcc",
  "df01f2bb51919aa3a2bf5755df25889a232abffffffbaf62ba2f22g14/a6afbffffffb3333ba3222bfffff",
  "ffaaffbee666ff7ff7fb33b3baa32fbf3333ba27fab8a98abc88ca9988da9ccfcfdffffff8a88a9g12/bfb",
  "fb9g13/88ff9cfddeda88faff999b98a98a9ffffff8bcaa9g109/6f66fc44f4ddcc44dc4f44dg12/d464fd",
  "fffffff7775dc5444dfffffff44ffdcc445defff4ff75d5dee766fdfddddf6444dc0f00fa2f22f98f61f80",
  "f0ffffffff82f00f81f1ffffffffb9fb9f81f00ffffffff0ffffccfc4f80ff0fb3f91f8af00fddfb9f8ff0",
  "0g109/8a1f0b8f8f99beaf2bf0ff0dffffff8a0f09c8cffbffffffb13f19810f09fffffff22ffbcc4f4df8",
  "8f8bb33f3bffffffd91ff9824f098f1f0f8f0f09bf8409fff909ffffff8f8009g12/bfbb998f0009ffffff",
  "ff0ff9cf444d8f0ffbbf3b3b8f1009ff1119bf5119c8118fc80f0dd8850dccff0dffffffce454dc841ffff",
  "fffff93f1dg13/81ffdcc45fdc80f2fffffffc811fdd91f1dca418dc8bg10/aa6ffc0f4f9ffffffca01f9c",
  "0f0f9g12/e100f9fffffff11ff9cc45fdc4fffbf119f9c8bff9d511f9e6f6ff"]

/-- Packed bitset 1 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask1 : Nat := sunMask% [
  "g124/bfbfffb9g12/bg16/9g17/bg12/bffffbff7g15/cff4g11/4fdfff5g14/dg14/7fdg18/eg22/dg122",
  "/bf9bfffffffdbf9bfdfffdg10/dffffffdg31/dffdg14/dffdg350/dffbf9bffbg13/bbg29/effffeefff",
  "f99ffffbffffffcg24/76fbffffffabf7fbffffffff77ffaa7g10/b37bg15/3ffbfefefffbffffbfffbfff",
  "7g15/eff7fffffffffeffffeef7g15/eg13/7g23/7g15/eg16/cffcbff8aff9fcffb9ccfffdg43/ebffbef",
  "fdfda8fffffffdfffebffbg123/efffe7ffffef7ffeeg31/7g16/7fffee76g15/e7g15/effefffef6fffcf",
  "effccg16/ddfdfffffffffdg17/effffecfcffeg137/efffffffeffdfffffffdg12/7ffdecg29/e7g147/c",
  "fbfbffaffffffbfffcdg16/eag11/9ffbg19/eeefffc8g11/dbg28/efefffef5fdfffffffffdfdfffcfdg3",
  "1/e65fdfefffffffdg20/"]

/-- Packed bitset 2 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask2 : Nat := sunMask% [
  "g130/bg13/bg16/bg17/bg12/bffffbg18/cffcg11/4fffff7g14/dg14/7g20/eg147/dg11/dffdg14/dff",
  "ffffdg34/dg14/dg358/9bg17/bg29/effffefffff99g244/dffcbffbaff9fffffdg50/bffffffdffb9fff",
  "ffffdffffbffbg135/7ffeeg31/7g20/ef7eg32/effffffff7ffffffffceg16/dg30/effffeg162/dg12/7",
  "fffecg29/eg364/"]

/-- Packed bitset 3 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask3 : Nat := sunMask% [
  "g124/bfffffbg13/bg16/9g17/bg12/bffffbg18/cff6g17/5g14/dg14/7g168/9bg10/9bfdg14/dffffff",
  "dg34/dg14/dffdg355/9g17/bg30/effffeg18/eg239/9aff9ffffb9ddg48/bffffffdfff9fffffffdffff",
  "bffbg135/7ffeeg31/7g20/ef7g33/effffffff7ffffffffdg48/effffeg162/dg12/7ffdecg29/eg155/b",
  "ffffffbfffcg17/eag11/bffbg19/efeffffbg12/bg30/efffef5g17/cfdg32/6dg32/"]

/-- Packed bitset 4 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask4 : Nat := sunMask% [
  "g130/bg13/bg16/bg30/bg258/dg14/dffffffdg49/dg358/dg18/bg29/effffefffffdbffffbg32/effff",
  "ffffabg16/aag30/bffffffefffbffffbfffbg37/eeg17/eg70/dfffbffbfffdg55/ebffffffdfff8fffff",
  "ffdffffbg141/eeg52/effeg680/"]

/-- Packed bitset 5 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask5 : Nat := sunMask% [
  "g124/bfffffb9g12/bg16/9g30/bg23/dg16/dg18/dg16/dg18/eg22/dg122/bf9bffffffffbf9bfdfffdg",
  "10/dffffffdg49/dg358/9g17/bg35/efffffdg38/effffffffabg16/aag11/bbfbg15/bffffffefffbfff",
  "fbg138/9fff9g55/ebffffffdfff8fffffffdffffbffbg133/effffeeg52/effeg45/cffffdcg16/ddg29/",
  "effffefffffeg156/dg15/decg29/eg155/bffffffbfffcdg16/eag11/9ffbg19/efefffc8g11/dbg123/"]

/-- Packed bitset 6 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask6 : Nat := sunMask% [
  "g124/bbffff99ffffffffdfdf8ffef9ffffffbffff9ffdfdg13/cffcddffffffbfdff9g18/9ffffffffcff",
  "dffff99ffffbg12/9g11/bffffbg18/cg10/bbffffbeffff9g121/dff9bf9ff9fffdfb9fdffddffffffffd",
  "fdfffdg16/ddfdg14/dffdffffffbffdfbfffdfddg124/bfffffbbffffffbbffbbg12/bbfffbfffffffbff",
  "bbfbffbbg19/bfffbbfffbbg138/deff8f9fff9fffffffcffedf9g35/cefecfffffffbfff9faeff8g17/df",
  "fffcddg11/dg29/dffdfdg16/ccdffdfffffddddg133/9eebff8cfa9dcfffdg51/dedf8cfffffddfdbeffa",
  "bg133/effefeeffeg14/eg34/eeg43/effdcffdfdcg17/dg17/dg16/ccfeeg13/efffcg121/9ffffbffef9",
  "9fffffff9ff9fffffffcedfcde8dffbg13/9ef9bg24/bfffbbg18/9fffbfffefb9ffffa9ffffadffffffcf",
  "cfedg12/bffff9ffeffbg20/cffbbfffbfefdg22/bef9ddbdf9dcdffcfffffffeeefefeag11/9ffbg19/ce",
  "fdfdfaefffffffffedfffdg25/eefffcefffdffffffdfddfdeefcfdg30/effdfdfeffffffdffdeffffdg12",
  "/"]

/-- Packed bitset 7 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask7 : Nat := sunMask% [
  "g124/bfffffbdg12/bg16/9g54/dffffffffcg26/dg183/9bg10/bbfffffdg49/dffdg17/dg355/bg17/bg",
  "35/eeg484/eeg53/eg43/efffffffffdg35/dg16/ecg161/dg16/ecg18/eg67/bfffffbg33/eg23/eg34/b",
  "ffffffffbfeg17/eag11/bffbg19/eefffffeg42/effffefffdg12/effcfdg33/dfdfeg15/dg12/"]

/-- Packed bitset 8 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask8 : Nat := sunMask% [
  "g124/bfffff99g12/8ffef9g11/9g18/effdddg30/9ffffffffdffdffff9fffffbg12/9g16/bg18/eg17/e",
  "ffff9g124/bbg10/b9fffffdg31/dg17/dg21/dg124/bg14/bffbbg12/bbfffbfffffffbffbbfbffbbg168",
  "/dfffffffffbg13/bg35/eeffcg13/afff8g461/effeffeg14/eg35/eg46/ddffdg55/ecg161/9ffbfffff",
  "fffeffefeg75/bg11/abffffafffffffffefeg18/bffeg23/eg34/bffdfdbdfbfffffcg13/eag11/bffbg1",
  "9/eeffffffeg41/effffefffdg13/efefdg30/effffdg17/dg12/"]

/-- Packed bitset 9 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask9 : Nat := sunMask% [
  "g124/bfffffb9g12/8ffefdg11/9g54/dffffffffcfffffffdbffffbg12/9g16/bg18/cg22/9g124/9bg10",
  "/b9fdfffdg49/dffdg371/bfdfffbg49/cg44/eg65/eg147/9fefffcffb9dcfffdg51/dfdf8efffffffffb",
  "ffffbg133/effffeeg52/eeg47/cfffffeg17/dg17/dg16/ccg142/dffffbfffff9fffffff9ffbg13/e8g1",
  "7/defbbg163/bg10/cdg16/eag11/9ffbg19/cefffffaeg10/dg35/eg16/effcfdg33/dfdfeg28/"]

/-- Packed bitset 10 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask10 : Nat := sunMask% [
  "g125/bfffff9g12/8ffefdffffffbffff9g18/cffcddg30/dffffffffdffdffff9fffffbg12/9g11/bffff",
  "bg18/cg10/bg11/9g124/bbfbff9fffffb9fffffdg34/dg17/dffffffbg11/dg124/bfffffbbfffffffbff",
  "bbg25/bfffbffffbbg23/bg148/9fffffbg10/eg41/edg17/dg17/dffffdfdg11/dg29/dffdfdg16/dfdff",
  "dg364/efffffeg53/eg106/ceg20/dg121/dfffffffff9ffffffffbffbffffffffeffffefdg17/efdg49/d",
  "fffbg11/b9ffffbdffffffffeg20/9ffeg23/cffbffffffffdg22/bffbdfbdfbdg13/eefffeag11/bffbg1",
  "9/dffdfdffeg66/eg68/"]

/-- Packed bitset 11 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask11 : Nat := sunMask% [
  "fdbfdbfaffdg12/bg25/9ffdbg13/8afffffeffff8bfdffffffbfdbfdbfdffdfffffdfffff9bfffffffdff",
  "f9fdffb9g10/dg14/dfff9g13/dfffdfffffffdffffbfffffffffdfddfd9ddfffdfdffffffffcfdfffffdd",
  "g17/dg16/dg18/eg22/dffffffdffffdg118/99fdbf9bfdfffdg10/dffffffdg38/bffbffffbbfffffff9f",
  "ff9ffffddg108/dfff9ffffd9bffffff99ffbbg12/dffffdg25/9bg10/9bffbfffddffdffdfffff9g125/b",
  "fdfffbfdfffbdffffffeg22/dg18/cfffffcg22/defffffd9bffffffd9bffffff99fffbffffffcefddfeeg",
  "11/9bfbg14/9bfffeffdfff9bffbbffd9fffbffbg10/dfffbffbg11/beeg17/eeg28/bag15/bffffbffbff",
  "bfffffbg13/efcfdg18/dffdfdg14/bfbbg13/8afffdffdfff8effffffdffffbffbffffffdffffdg115/ef",
  "ffffeffffeefeg45/eefffefeeg28/eg15/ddffffdg17/ddg11/dg17/dffffdffdg21/dg334/d9bfbffaff",
  "bff9bfffcdg10/cfffffcceg10/9ffbg14/8ffffcfefffc8eg10/dbfffd9ffbffeeg111/"]

/-- Packed bitset 12 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask12 : Nat := sunMask% [
  "g112/9bg16/bbg29/bg30/bfffffffffdg239/d9fffffffdg14/dffffffdg408/dg53/cfffffdg39/dbfff",
  "fff9ffffbffffffdfffdfeeg29/bbg10/bffffbfff9fffbffbg17/bg12/eeg17/eg30/eg26/bg23/dg55/a",
  "bfffdffdfff8fffffffdffffbg879/"]

/-- Packed bitset 13 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask13 : Nat := sunMask% [
  "g112/dg17/b9g29/9g30/bfffffffffdg13/dg10/dg24/dg16/dg18/eg22/dg130/d9fffffffdfffdg10/d",
  "ffffffdg41/bg366/dg53/cfffffdg38/ddbffffff99fffbffffffcffddfeeg11/9bfbg19/effdfff9fffb",
  "fffd9fffbffbg30/eeg17/eeg56/bg21/cfdg63/dfff8fffffffdffffbffbg138/eeg52/effeg68/ddg11/",
  "dg22/dffdg356/dfbfbffbg10/cdg16/cceg10/9ffbg19/cfefffc8g11/dbg123/"]

/-- Packed bitset 14 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask14 : Nat := sunMask% [
  "g67/aag10/ag32/9g48/bg40/dfffffffdfffdg227/d9g22/dffffffdg47/bg17/dg108/dg66/dg11/dfff",
  "ffffdfffdg242/dg25/eg15/bg19/eg10/bbfff9ffffffbg10/dg20/eg48/bg23/bffbg21/dfdg21/dfdg1",
  "4/bfbg26/9fffffffdg14/dffffdg864/"]

/-- Packed bitset 15 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask15 : Nat := sunMask% [
  "fdg47/dffdg26/8bfdffffffffdffdfffffdfffffdfffff9g18/dg29/9g40/dfdffd9fdfffdg227/9dg11/",
  "dg10/dffffffdg46/bffffffffbfff9ffffddg108/dg18/dg59/9fffbfffdfffdg142/dg11/eg22/dg18/c",
  "g29/efffffd9ffffffff9fffffffddg10/ceffdfeeg11/9ffbg19/effffff9fffbffffbffffffbg10/dg20",
  "/eg17/eeg53/bffbfffffbg15/cfdg18/dffdfdg14/bfbbg25/8effffffdg19/dg648/dbffbffbffbfffff",
  "ffcg11/cfffffeeeg10/bffbg19/efefffcbeg15/dbffbffeeg111/"]

/-- Packed bitset 16 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask16 : Nat := sunMask% [
  "d9df9bfbffbfffffbf8ffffbg30/cdfcdg13/ccffdff9df9ffffffffddddfddfd9ffbdf9fdfdfdfffffffb",
  "fefbbffffb9ffffffefeeffcffcfdffffffbffff99fdb9bg12/cffcddffffffbfdffbbfdbdfdff99fffd99",
  "fdfdbfbfff8fddfdfdd9ffffbg12/cfdcfdffffffbffbd98fdadbg23/bbffbfbffdbd9fffffbffdcddg110",
  "/dfbbfbf99dffffb9fffffdffffffffdfdfffdffdg14/d99bg16/dfffff9bffd9bfffd9fdfbf9d9ffd99dg",
  "108/d9db9bfffd9dffffffb9ffbbg30/9df99bg18/d9ffbbffd99bb9ffdbd9fb9dfbd99dg111/bffffffbd",
  "dfff9ddfffbfffffffcffdddg16/ddg18/cffddddfffdffff9fffff9ddfffdddfffbbfdddbdffff89dffff",
  "ff8cfff9ffffffcedcddg12/bdfbb99fd9dbg12/effcfdfcdfbbffd99bbffbfbfdfdddfefcddfbfbbbg10/",
  "bbfaffbg14/eeg15/afebg15/eg10/bffbbbfffffffbfbbbffffbffffffff9fcbfffffffdcfffdffffffff",
  "eeg14/bfffbbg21/dfdf8cfffffd9fbbbfbfbffffffffdffdg121/effffeeg52/eefeffeg26/efffbfbbff",
  "bfbffffffffbeg16/cdfdffffffffbdfb9f8df99g13/ccfddfc8fffffff9ffbff9dffdfb9g115/dfffbfff",
  "ff9fbeefbff9ffbfffffffcedfdfcccg13/9ffdcf9g13/ddffdff8cf9g13/d9fffffacf9fdfffbfffffbdb",
  "fffb9fffffdffffffdffdfdg12/bfffb98ff8fbg18/cffffbbffbbbbff9f9fff9bbffffbdd9dbbff9ffbdf",
  "8cffdccffbfffffffcecffdcccg10/9ffbdg18/ccfdfdc8cfbffffffff9fbfdd9fffdfac9bdfbg11/bffff",
  "ceg10/dfddffcefcg16/c8g17/dfffeffffffddg15/efeff"]

/-- Packed bitset 17 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask17 : Nat := sunMask% [
  "g112/dg12/bffffb9ffffffffefffcffefdg11/9g30/bfffffbfffdg13/dffffffffcfdfffffd9ffffbg12",
  "/dg16/9g29/bbffffbfffff9g124/bbffff9dffffb9fffffdg10/dffffffdg41/bffffbffffffdg348/dff",
  "fbfdfffbfffffffeg41/cg44/ddg22/ddg40/dg51/eg17/eg46/bffffbg25/9fcffffffffdffffdg51/dfd",
  "f8effffffdffbffffbg133/effffeeg52/eefeg51/eg17/dfdg32/ccfdffeg137/dg18/9g10/cfffffeceg",
  "33/ddg149/bffbff9ffffcdg16/cceg10/9ffbg19/ceffffe8eg10/dg124/"]

/-- Packed bitset 18 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask18 : Nat := sunMask% [
  "g130/bfffffffffefffcg11/bfffffdfdf9g13/cffcdg31/dffffffffdfddfffddfffffbg12/dffcffffff",
  "ffbffff9cfffdg24/bg10/d9g130/dffffffdfffffdffffffffdfdfffdffdg14/dfdg17/dfffffdg12/dg1",
  "24/bbffffbffffffffbffbbg34/bg23/bbg148/dg17/dg40/ddfffffdg11/dg126/bg13/ag17/eg77/bffb",
  "g12/dg56/cfffffffffbffffbg133/efffffeg52/eeg38/bffbg31/dg14/cfffdg13/cefdffeg15/dg121/",
  "dfffffffff9ffffffffbffbffffffffedfdfefcg13/bfffff9g13/dfffdfffcf9g25/dfffbfffffbdfffff",
  "9fffffdffffffdffffdg17/9cffcg20/effffbg11/dg19/bffbdfacffdfeffbfffffffcecffdcecg13/bg1",
  "9/dffdfdefefbg55/dfdffffefcg16/ddg17/dg32/"]

/-- Packed bitset 19 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask19 : Nat := sunMask% [
  "fffffffbg65/efffffbg141/bfffeg43/bg29/bbffffbfffffbfffffbg124/bfffffbg71/bffffffffbg12",
  "2/bfffffbfffffffbbffbbg55/bfffbffffbbbbfffbffffbg145/eg41/eg160/bfag17/eeg45/bffffbg27",
  "/eg42/bbg25/aeg148/efffffeg53/efeg465/bffbffbffbffaffffeeg10/efffffeeeg13/bg19/eeffffe",
  "beg10/bfffffbfffffeeg111/"]

/-- Packed bitset 20 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask20 : Nat := sunMask% [
  "g219/bfffffbg26/effeffffffffbffbfbg29/bg11/bfffffbg118/bffbfbbg71/bg14/bfffffffbbg112/",
  "bbbffffbg68/bffbbffffffbbfffbfffbbg220/bg113/bbbg11/bg19/eg68/bg33/eg15/bffffbg25/eeg1",
  "48/eg64/eg26/eg315/bg14/bfffffbffffffbg35/bg29/bg11/bfffbbfffffbffffbbffbffbffag16/eef",
  "fffeeg40/eaffbffffffffbfffffbfffffeg17/bg22/eefeg63/efeff"]

/-- Packed bitset 21 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask21 : Nat := sunMask% [
  "aef888bbd999ffffffeefcccg12/eaeafag12/afcc8ag12/aac88cffd999ffffffaac888bec8f8fbfb9dff",
  "ffffbbdd99bedcc8eafa88ffffffaac8c8eac8f8ffffffaecff8abc98aafefa8ffffffafc88cafc88cg12/",
  "bac888fafa8caef88fbbd9f9bacfc8abf888g12/eac8f8ffffffaeebfaffffffafcfa8ffffffaac88cbff9",
  "b9ffffffbbd999bafaaafaf98cg108/aeff89bbd99fbaf9c9aef999ffffffbacfc9eec9f9ffffffaffbf9b",
  "bd99bafcfa9ffffffaac98dffc989ffffffaffda9fae989faf98daef889bfd999bfc8c8aafbbaffffffaac",
  "8d8fae8f8ffffffaeebfaabcd8aafcfa8fffffffac88cbff9f9ffffffaacf88fffffffbfb9dbefa88bfdf9",
  "9ffffffbafa88g13/acaf8fffffffefbf8bbca8affcfedffffffbaca8cbffa88ffffffbafaf8baca88fbfa",
  "8dffff9bffdf99fecfc8feff88fffffffeefd8fecff8fffffffecff8ffefabffcfa9fffffffeefaeffcf8a",
  "fffffffeff8affdf99ffff9dfeffa8fbfb99fac8d9fff888fffffffac8d8fac8fcfffffffecdf8fbfaaaff",
  "cfecfffffffac88cffd9d9fffffffbc888fac888faf8cffefcccffddfdfeccfceeffdcffffffefccccg13/",
  "ecdfcefccceefcfecffffffeecdccefcefcffffffeeccccfeccccfefcccbffbb9bbfb99ffffffaaff89fff",
  "fffbbfbf9fafaf8ffffffaefff8abfaabefffa8ffffffbbfb9dbffbfdg13/efeecfafa8cffffffbbd99ffa",
  "c8c8eeffdcffffffaaeaeaebc8faffffffaeebfabbd99bafcfa8ffffffaac98cefcccfffffffaad888ffff",
  "fffbff9daef988bbd999bac8c8aafa88g12/eecag14/abc88eafcfa8g12/aff8f8ffffffaec888baeaaafa",
  "f88ceffeecffdfddfedecceefecdfffffffffefeeefefcffffffeedffcffffffffdffdffffffeedffceffe",
  "efffffffefdecefffffffefeccaef888bbfbbbg18/aaeaeafbf9f9ffffffeecffcabffcaafcfa8ffffffaa",
  "c88cafccf8ffffffaacc88bac888fbf88caefaffbffbffbafaffaefaffffffffaefffffafaffffffffeefb",
  "ffabfaffbg11/aaffffag11/aafaffbafafffafbffaff8afbbd99fbac9cfaaf99ffffffffadccfefc8ffff",
  "ffffbec9fffbebbfafcfafffffffaad88fafc89fffffffeecccfbacffffafaafaff88fbfd999bff9c8fff8",
  "88ffffffafcac8eff8f8ffffffafc9f8afc8ffafcfa8g12/afc8a8ffffffafcc88ffc988fffe8caef98cbb",
  "ff9dbaffccaafd8fffffffaaf9cceaf9fcffffffaef9ffffffffeffffcffffffbbfd9daffbafffffffaafb",
  "febaffdcfefdccefffcffbdbdffaeacfeefa8fffffffffdfdffacafffffffffeebfffbca8fefefafffffff",
  "eaca8ffffeafffffffeacaaffffa8ffafaaf"]

/-- Packed bitset 22 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask22 : Nat := sunMask% [
  "g117/dddfffffaffffc9ffffffffeaebeffff8ffffffbfdff9efcbdaffffeeffffffeffcccfffffdg12/bf",
  "d9dfffffffbffbbffff9fbffefd8ffff9bg12/efe8ffffffffbffbfbffffffbfffaaffffffeeffcffffbb9",
  "ffffffbfff9fbffbbbg118/bbfbfbbffffff9ffffb9fffffffbfffbg15/bf9fbf9bbffffbbfffffffffdff",
  "fffbb9g10/b9fffdb9g114/bffbbbffffbbfffffffbffbbg27/bfbfbffbbg22/bbg16/bg119/bffffbffff",
  "cfffffff9fffffffffeafffec8g10/ddfffffabg14/efccfffdbg12/9fffdddg11/dffffdfdg11/cg26/dd",
  "fdffdedeffffeeg10/ccffdefcg14/dfddg236/effefffffeg12/eeeeg14/effffeefffeg18/eg34/ddfff",
  "fdcfeffcdg13/efffcg30/eefffcffffeg28/b9bfbfbbbg18/bbfbfbg14/dffdebffdaafffaaffffffeeff",
  "fcffeg11/dfddbfdb99g121/bf99ffffffffbffbffffffffaffefffc9ffffffffbfd9g28/cf9g13/bfdfff",
  "ffffffbfffbg12/8ffffacffffffffefeefffbfaffffffbfdbf9ffebffbfffabg14/cff8ffffffffdfffff",
  "dbb9g13/bff9dfbfffdfeffcffffffffafbefeaf9fcfffffffff9ffffffffeffffefffffffffdfdfffbag1",
  "7/ddg19/beg22/afag20/eg11/effffffffeg10/dg15/"]

/-- Packed bitset 23 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask23 : Nat := sunMask% [
  "g117/dddfffffbffffd9fffffffffefbeffff9ffffffbfdff9effffbg12/effcddfffffdg24/bfffbffffd",
  "ffffffd9ffff9bg12/effcffffffffbffffbg18/eeffcffffff9g10/9g125/bffbffbffffff9fffffdffff",
  "fffbfffbg47/9g10/bdg124/bbfffffbfffffffbffbbg29/bfbffbbg23/bg146/cfffffffbfffffffffeef",
  "fffdg36/edg17/9g464/effeg50/eg84/dfffeg17/eeg18/dfdg131/dffffffffbffbffffffffaffefffdd",
  "g10/ddg60/bg12/dg14/efeg13/bfdffdffeg26/dffffffffdg22/bff9dfbg17/effffeg14/dg23/dfdg44",
  "/eg24/eg32/eg19/dg15/"]

/-- Packed bitset 24 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask24 : Nat := sunMask% [
  "g125/bffffc9ffffffffeeebeffff9ffffffbfdff9ffdfdbg12/effccdfffffdg33/dffffffd9ffff9bg12",
  "/effcffffffffbffffbg28/bdg10/dg138/dfffffdg59/dg11/dg124/bbffffbffffffffbffbbg29/bffff",
  "bbg22/bg147/cfffffff9fffffffffeeg41/edfffdg13/dg17/dffffdfdg11/dg26/dffdffdfdg17/edffd",
  "ffdg367/effeg14/eg35/effffffffeg83/dg13/eeg20/dg131/9ffffffffbffbffffffffaffefffcfffff",
  "ffffbfdg31/9g29/bg12/9fffffdffffffffefeffffffbffffffbfdff9g29/dffffffffdg22/bff9dfbfff",
  "fffffcffffffffefffffag37/dfdffffag62/efeg68/"]

/-- Packed bitset 25 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask25 : Nat := sunMask% [
  "g117/ddg11/cg13/eg19/dbg53/bfffff9g12/dg16/8g11/bfbg27/bbdg149/dfffffdg29/dfffdg17/dff",
  "fffffdg11/dg125/bffffbg40/bfbfffffbg22/bg147/cfffffffdg16/ag17/bg17/ddffffbg12/dg22/df",
  "dg11/dg27/dffffdg19/cdfffefdg358/ddffffddg19/efffdg40/eg97/eefffdg14/dfdg131/9g20/effe",
  "fffc9g11/9g28/ef9g64/bg17/bg25/dffffffffdg22/bff9dfbfffdg13/afbfffbfbfdfffffffff9g23/d",
  "fdfffbag38/bg23/bfbg41/eg26/"]

/-- Packed bitset 26 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask26 : Nat := sunMask% [
  "fffffffbff99fffffffffcccg12/efeefag14/dg15/bfffbdfffd9g35/dg11/ddg12/eecff9ffffffeffff",
  "9bfd9fbffffeg16/adg13/bed8cdfffffffff8fffbfbg12/ddg15/8g11/bfbg10/aafffffffefefcfff9bg",
  "14/efafag135/dfdg15/dg13/dfffdg23/dg13/dfffdfdg114/bffbfbffffbbg39/bfbbffffbg22/bg57/e",
  "ffffedg34/effffffeg17/dg18/b9fffdbfffffcdg16/8g17/bg17/b9ffffbg12/dfffd89g10/cfffffffd",
  "g11/dg27/dffffdfffffffeg11/cdffeeg10/eeefffdecdffffffbffbfbfffff9g10/cdg11/dfffbfcg11/",
  "9bffffbffffbaffffffbfff9dfffbg18/ecg222/effffefffffdg24/eefffcg11/eg28/eg11/dg13/bff9f",
  "bfbfbbbg18/bbfbfbg23/bbfffbbg28/dfbfdb99g124/bfffdffffffdg12/cfffc9g11/9g24/cfffe99fff",
  "ffffffefcg16/bg12/dg17/ddfffbg13/dfffbffffffbg34/bbdg13/bff9dfffffdffffcffffffffbg19/9",
  "g25/dfffbg13/efeffdcg21/bg21/bfbg35/bg32/"]

/-- Packed bitset 27 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask27 : Nat := sunMask% [
  "g36/efeefag14/dg25/9g35/dg25/eg11/efffffffdbg23/ag14/bfdeg15/bfbg29/8g24/bag15/bbg14/e",
  "fafag153/dg13/dfffdg168/bbg42/bffffbg22/bg143/9fffdg79/dfffdfdg58/dffffdg23/eeg10/efef",
  "ffdecdg341/dg24/eefffcg73/bfbbbg18/bbfbfbg23/bbffffbg28/dfbfdb99g124/bfffdg19/cfffc9g1",
  "1/dg28/ef9g60/dfffbg17/bffffffbg34/bbdg13/bff9dfffffdg13/bg19/dg29/bg15/effdcg43/bfbg6",
  "8/"]

/-- Packed bitset 28 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask28 : Nat := sunMask% [
  "g36/efeefag102/efefffffffffefffffbffbg23/ag14/bffeg17/bg29/ag24/bag15/bg15/efafag340/b",
  "bg42/bffffbg80/effffeg42/eg37/bg89/bg87/eeg10/eefffffeeg46/bfeg12/bg10/ag15/bg18/eeg36",
  "0/bbfbfbg23/bbffffbg30/bffbbbg261/bg17/bffffffbg34/bbg17/bg20/bg49/bg15/efffeg21/bg21/",
  "bfbg68/"]

/-- Packed bitset 29 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask29 : Nat := sunMask% [
  "fffbfbg30/eg19/dddg13/eefccfffdf9bffffffffdddfbff9fffbfb9g112/bffbbf9fdbaffd9g18/effcf",
  "dffffffbffbfbg28/b9g12/bbfbbbfaf98dg117/ddffffffdg13/ecfdfefcdfdg14/dddg16/dddffefdg10",
  "/dfdfffdddfffdddg111/bfbbfff9g43/bffb9g17/dfffff9bffffffbbfffbbbdb9bfbfb9g12/dfecffdg1",
  "3/eeffdfecffdffffffffdffdg26/cg17/dffdfffffdg10/9fffcfdbg14/cedffffeg10/ddffffffbg16/d",
  "dfffdfdbffffffffddfbffdddffffdcg10/dfdg18/efcecg15/ddfdffdddg13/effdcdffcg17/ddddfefce",
  "dfffbfbg31/eg10/bffffbbffbbg46/bafffffffbbf9bffacff9g12/baeafbg12/bffbfbg19/effefffcfe",
  "fffffffbbd9fbfffffffbffbdg118/ddfeffddg23/dffffffffdffdg24/efffeg20/efecdffffffbbfbg20",
  "/bafaebfffdfdffffffffdffdbfffdbg12/eefccdefeff9fffffffbdfd9bbdb99fff8adg118/bfbeefdg14",
  "/edfcfefcfffffffffbfdfffffffbg17/dfffcf9g13/bfdffffeffag10/b9dffffd9g12/bfdbd9fffffdff",
  "ffffbfdff9fff9g22/dff9ffffffbfddfbffd999ffff9dfffbffbbff9dbafffdg12/eafbcfeefffdffffff",
  "bffbg23/dfdefffaffffffffbfbffbbffddfefdddfffffffbfbfffbg18/dg23/db9g17/dfffffag16/b9ff",
  "efeef"]

/-- Packed bitset 30 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask30 : Nat := sunMask% [
  "g36/eg20/ddg21/dfdfffffffffdfdg11/dg112/bfffff9fdffffddg21/cg11/bfbg28/b9g17/bfffdcdg1",
  "18/dffffffdg16/dg22/ddg23/dg12/dfffdddfffdddg113/bffffbg43/bfffbg23/bbffffffbffffbffff",
  "bffbfbbg123/cfdg15/cedffffeg40/dfdg15/dddffffdcg112/bfbg31/eg10/bfffffbffbg47/bg228/dd",
  "feffddg23/dg40/eg20/effcffffffffbfbg44/bfffdbg34/dffffb9bfff8g120/bg20/edfcfffcfffffff",
  "ffbfdg29/cf9g15/dffffeffag18/9g17/dg17/9fffbg25/9g15/bb9ffffbdfffffffbff9dfafffdg12/ee",
  "ffdfeeg13/bg30/ag17/ddfefdddfffffffbfbfffbg18/dg70/efeff"]

/-- Packed bitset 31 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask31 : Nat := sunMask% [
  "g36/eg43/df9g11/dg11/bg112/bfffbfbg29/cg11/bfbg28/bdg15/bbbfff9ag126/dg13/eg25/dg41/df",
  "dfffdg115/bffffbg43/bg27/bg22/bbg119/9fffcg17/cfdffffeg40/dfdg15/dfdffffdg34/cecg16/df",
  "fffdg23/cg17/dfddfffceffffbfbg47/bbg50/bg228/ddfeg27/dg40/eg23/effffffffbfbg20/bafaebg",
  "18/bffffbg20/eg11/dfdfbfdb9bfff8g120/bffeffdg14/edfcfffcg41/cf9g23/ag18/9g14/dffdg21/b",
  "g25/dffffffffdfffffdbb9ffffbffffffffbff9dfafffdg13/afbfffffffdfffffffffbg30/ag17/ddfff",
  "dg15/bg85/bfffffeff"]

/-- Packed bitset 32 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask32 : Nat := sunMask% [
  "fffbg32/eg45/bg16/bfffffbbg112/bfffffbg26/eg63/bbg145/eeg47/eg140/bffffbg43/bffbbg23/b",
  "bffffffbbfffbbbfbbffffbbg126/bg15/efffffeg43/bg11/bg10/eg112/bfbg31/eg67/bg15/afffbg13",
  "/efeg48/efffffffbbfbfbg10/bg122/eg64/efffeg22/eeg227/bg47/bg23/bg35/bffffffbg65/bg11/b",
  "fffbbfffffbffffbffffffbffag16/eeffefeeg40/efffaffffffffbfbfffbg17/bfbfffbg43/bg47/eff"]

/-- Packed bitset 33 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask33 : Nat := sunMask% [
  "g36/eg45/9g10/ddg10/bbg112/bfffbfbg29/dg42/bg17/bbffffeg140/ecfdfeg21/dg23/dg138/bffff",
  "bg43/bfffdg23/9fffffffbffffbfffffffffbbg12/dffcffdg13/eeffdfecffdg38/cg41/cffbg14/cg47",
  "/dg14/bg10/eg112/bg33/eg67/bg11/dfffedffdg13/efeg46/dfefffffffffddg132/ddfeg27/dg36/ef",
  "ffeg22/eeg31/bafaebfffdg14/bfffdbg18/efeg11/dfdfbffbbbfff8g228/9dfffff9g16/ddg21/dg35/",
  "dfbfffbbfffffbffffbffffff9dbafffdg12/eafbffeefffdg36/efffag10/bg11/dfffffffffbfffffbg1",
  "8/dg23/dbdg23/ag17/bfffffff"]

/-- Packed bitset 34 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask34 : Nat := sunMask% [
  "g36/eeeeg19/bg20/dd9g10/eddg10/bg112/bfffbg31/cg24/bbg15/bbg14/efaabfff9ag141/cffdeecf",
  "fdffffffeffffdffffffffeg27/eg125/bffffbffffbg43/bg23/bfff9g22/bbg12/dfffffdg14/effdfed",
  "ffdg11/dffffffffeg17/eg37/9ffbdffdg13/bffdg18/dfffffbffeg17/dfdfffffffffefffffffbbg23/",
  "dg12/efcecg16/dffffdfffffeg15/efceffffffffefeefffffeeffffcefbffbfbfbg23/bfffbfffefdfff",
  "fffeffffdbg10/bg15/bg17/eeg16/dffffddfdg12/effeffefdcffffffffefffffffddg20/efddeffffff",
  "fefdffdg130/ddg21/efffffffdg36/effeg56/bbfbfbfffdg14/bffffbbffffbg14/ddg12/dfbffbbbfff",
  "9g14/bbfbg21/eg16/bffbffbg29/effffffefbg119/bg12/ddg14/dfddg18/bff9ffffffbg13/bffdg10/",
  "dffffffbbfffffbfbffbfffbff9dbbfffdg12/bbfbfffefffdfffffffffdg26/bffbag14/efffffffdffff",
  "fffffbfffffbfbdg17/dg22/bg23/eag16/aefffffff"]

/-- Packed bitset 35 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask35 : Nat := sunMask% [
  "g36/eg45/9g10/eddg10/bg112/bfffbg31/cg24/bbg15/bbg14/efaabfff9ag144/dg17/dg162/bffffbf",
  "fffbg43/bg27/bg22/bbg33/effffedg41/eg37/9fffdg125/cecg16/dffffdg23/eeg10/eefffffeeffff",
  "cefbffbfbfbg23/bg16/efffffbg10/bg15/bg18/eg233/ddg29/dg39/eg56/bbfbfbg23/bbffffbg28/df",
  "bffbbbg238/ddg14/dfddg21/bffffffbg27/dffffffbbfffffbffffffffbff9dfbfffdg13/bfbfffffffd",
  "g39/bg15/efffffffdg15/bg67/eg26/"]

/-- Packed bitset 36 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask36 : Nat := sunMask% [
  "g36/eeeeg19/bg33/eg161/eg41/bbg14/efafbfffbbg335/bg43/bg27/bg22/bbg33/effffeg24/eg55/b",
  "g89/bbg38/eeeg45/eeg10/eefffffeeg61/bg26/bg18/eg304/eg56/bbfbfbg23/bbffffbg30/bffbbbg2",
  "79/bffffffbg34/bbfffffbg11/bg19/bbg49/bg15/eg25/bg92/"]

/-- Packed bitset 37 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask37 : Nat := sunMask% [
  "g36/eeg42/dd9g11/dg11/bg112/bfffbg31/dg41/bg15/efbfbfffdeg141/cfffeecg51/eg130/bffffbg",
  "43/bg27/9g22/bbg33/effffedg83/dg65/dg11/eg126/bfffbg46/bg26/bg18/eg16/dffffdg15/effeg2",
  "2/ddg22/ddefffffffeg135/dg70/eg56/bbfbfbg18/bffffbg21/dg12/dfbffbbbfff9g250/dfdg22/dg2",
  "3/dg10/dffffffbbfffffbffffbffffff9fbbg16/bbfbfffeg43/bag22/dg18/dg40/bg23/eag16/aeffff",
  "fff"]

/-- Packed bitset 38 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask38 : Nat := sunMask% [
  "g93/eg221/bfbg146/eg29/eg163/bg71/bg143/bffbg78/efffffffbbg195/bg59/eg215/eg47/eg57/bf",
  "bfbg387/bbg17/bffbg17/bfbg47/bg41/bg66/bg25/"]

/-- Packed bitset 39 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask39 : Nat := sunMask% [
  "10fa4410f804101804d4ccf5102c04544c44544c44fffa3632ff27ffffff3f6f26ffffff122f25fabaae1f",
  "09f61a8f0d52380c95080400f308f2f62a1018f844c44c02304866766e44fc4cffff0f627ffaffffffbf2f",
  "2affffff100028c8888e4f010af28f090270088c88888ff2748ff8d9af3f72cfd454cf2254ffffffff4c5f",
  "ffff5faf3af2ffffffbf2f72g12/ef88daff0552cfaf51afbf508f025800f20622f2f600381644e44688a8",
  "8e757557446f4efff01632b226ffffffbg11/00202ec8b9ce0ff10620af07ffffff80220effffff02f020f",
  "2190046c4f482f8024e4456575d5dfff000223222ffffff3faf32g12/ca8c8a0f81028faf01023400ff000",
  "00ff28500f80480180464c554802804444444ffddddfff00422322effffff3f3f37ffffff00f036c8888ec",
  "f998e008f0d8230048000040ffa000ff4002f3f226cc4440960004c4f4f4c4c44fff200g14/2ff2ffffff2",
  "e2af2c8fc8a0f0102088f010f300488000888fa8800f004a23e3244c4546f66676666e6444c44fff020223",
  "222ffffff3f2f22ffffff913171cc888a0f0102408f01133119aafaaa4ff26f4ff26f4ffa605ff6f4fffff",
  "f4ff6f46ffe67fffa606ff662g18/4ff260ffffff4ff3f24fff614ff268effaeg115/64ff4f263b2264e74",
  "4202b02757755f46f44fff311g12/3f2f22ffffff2063b1ffffdf2f2302a8af8f663300g12/dcfcccfffff",
  "fffeeee9ff888dcccccfccfcffff898bebaaaffffffbfbfbbg13/8888a9f89caffffff9ab888fccecdg108",
  "/32f26350f04010f84054c444102040f667665f5d55fff060f2bf63ffffff3f2f62ffffff100070d88bca1",
  "f034230af41ffffff900040g325/cf647f4f446f4fc46f4f4fffff446f7f557feffcefff44ef6f666g10/7",
  "ffffffff4f46ffcfffffff546f4fffff6f446f4f44640fab04ff038601af144d474402030444674444f7ff",
  "ff870623fb2ffffff7f6f32ffffff66a232c9a8bafffffff08fb14a3030d40030g108/"]

/-- Packed bitset 40 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask40 : Nat := sunMask% [
  "f9ffffb9ffdff8bfdg19/dfffdfffffffbag22/9faffffafefffffdffffffdffffddfdfbddffdff9ffffff",
  "fd8fff9g13/efffffeg11/afffbg10/bbffffffd8fcb9fafeffffffdffbffd9dbfd99defc9g109/dfffdff",
  "bffff88ff9feefeg14/ccefdfffffffbabg21/8facbfcfffdf9ffddfbbbg10/eeeffffffff9ffff9ffbf99",
  "g12/dfffdfdfffddg22/bbg12/dfffff9fffbbbfbff9bbfff9ffbf99ffff9fffff9fcfff9g13/effddffff",
  "fdfffffffefffbg11/bfffffffcffcbfcfffbfdffd9fffffdfdffd9fdffc9fdfffffbffffbfffffffefeff",
  "ffffffdfffffdceffdg30/bfaefbd8fffbdffdffb9bffbbg149/efffffeg11/eg23/cg11/dg11/dfffffeg",
  "120/dffdffebffbg17/dfdefddg31/bfff9ffffdfffffdbf9bfffffffd9g39/dfdg12/bfbfbbg10/bbg13/",
  "9eeg15/bffbbffeefdg648/dbffbddfffb9ebbff9eefeffffffffcffffdeeefffffffffefbfbbg18/eeaef",
  "bcbeebbg12/dbfdb9feaeb9g108/"]

/-- Packed bitset 41 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask41 : Nat := sunMask% [
  "fdg77/ag24/bfffffff9g48/bg40/dfdffd9ddfff9g116/bg10/effeg14/efeg33/9ffdffcfffdfbffffff",
  "bbg11/eg14/9g22/dg53/bbfffffffbfff9ffbf99g10/bg19/eg41/dffdbfcfffffdffdbg10/dbfffffffd",
  "fffffbffffbfffffffefeg15/eeg33/bffffffafffbdffffffdg375/dg46/dfffffdbf9ffffffffd9g39/d",
  "fdg14/bfbbg26/eg16/bffbbffeffdg648/dbffbddfffbbffffffeg11/cffffdeeeg39/cbfffbg12/dbffb",
  "9feafbg109/"]

/-- Packed bitset 42 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask42 : Nat := sunMask% [
  "fdfffffbfffff8bg59/bffffag24/bfffffffbfffffffdcfff9g19/eg15/bg21/ebffeg16/dffdbddfffbg",
  "109/dffffffbffff99ffbg19/cdeg33/9fbdffffffff9ffdfffbbg11/eg14/dfffffdg23/dg53/dfffffdf",
  "ffffdg10/bg22/dg18/bg22/cbg10/dbg10/dbfffffbfdfffffbg65/bfaffff8fffbfffdfffbfffbg150/e",
  "fffffeg35/cg11/dg17/eg130/bg20/eg50/bfbbffffffffbg39/dfdg14/bfbbg25/9eg16/bffbbffeffdg",
  "649/bffbfffffbffbbffbg12/efffffeeeg13/bbg18/efafffebeffbg13/bffbbfeafbg109/"]

/-- Packed bitset 43 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask43 : Nat := sunMask% [
  "fffffffbfffff8bg34/bg24/bffffag24/bffffdff9ffffffffcfff9g35/bg22/bbfefeffffffdfffffddf",
  "ffd99ffff9g113/dffbffff99ff9g32/bg22/9ffdffcfffdf9ffddffbg12/efffffffff9ffff9ffbf9bg12",
  "/dfffdg43/dfffffdfffbbfffff9fffff9ffbf99ffffbfffffbg22/dg41/dbg10/dbg10/dbfffffbfdffff",
  "fbffffbg60/bfbffbfafffbdffffffbbffbg477/dg16/bffbg26/eeg18/bbffeffdg649/bffbfffffbbg62",
  "/bffbg19/bffbbffbfbg109/"]

/-- Packed bitset 44 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask44 : Nat := sunMask% [
  "ffffffb9fffff8bg21/dg35/bfbffffafffffffdg14/dfbffffdffbffffffff8fff9g31/bfffbg11/bffff",
  "fffbffbbfag11/bfff9fffdb9ffffbg116/bffffabffbg32/bg22/bfffbfefffffbfffffbbg12/efffffff",
  "ffdg10/dg12/dfffffdffffdg36/dfffffdg10/dfffffdfffffdffffbfffffbfffffbg35/bg11/bg11/bg1",
  "0/dg11/dbfffffbfdfffffbffffbg60/bfbffbd8fffbffffffbbfffbg349/eg59/bg67/dg16/bffbg11/bg",
  "13/beg16/bffbbffeffdg658/bbeg17/eg43/bffbg19/bffbbffafbbg108/"]

/-- Packed bitset 45 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask45 : Nat := sunMask% [
  "fbfbffbbfffffaffbg55/bafffffaffbg16/bbfbffbbffbfffbffffffbafffbg15/efffefefffffffffbff",
  "fbg18/bbfbfbfafffffffffbfbg10/bffbfffffbffaffbffeg35/bffbfbg24/eg10/bfffffbbffffbeg11/",
  "afffffafffbg19/efefffffffffbfffbg19/afefbfffffffbfffbfbg11/afefbg112/bbffafabffaffbg16",
  "/eg15/bfbbg20/efabffefffffffbbffffffffbfbbffffabffffbfbafffbg61/afebfbeaffbbfffbbbbbff",
  "fbbffbbg118/bffefffffeffffbg12/effeffeffeg32/effeg11/bfbg12/effbg122/aeffbbg19/eeg33/b",
  "aebbbffffffbffbbbbbg23/efeg22/eefffeefffffffffbffbbbg25/aefffbffbfbfffffffbfbbbg121/ef",
  "efffeg59/eeeg28/eeg333/efffffeg59/eg35/bfbbbeffabfeafffbg12/efeeffeeeg13/bbg18/eeeafbe",
  "befbbfffffffbfffbfbfbbbfeeabbg108/"]

/-- Packed bitset 46 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask46 : Nat := sunMask% [
  "g13/ag59/efffffbg45/bg35/bg35/bg138/bfffbg31/bfffbg37/bg13/eg120/ebfffffbg35/bg22/eg12",
  "/bg11/bffffebffffffbg73/bfffbffffffbbfffbg150/efffffeg35/eg29/eg130/bg19/eeg50/bg27/eg",
  "38/bfffbbg25/aeg16/bffbbg127/eg59/efeg29/eg444/bffafffbg12/efffffeeeg13/bbg18/eeffffeb",
  "efbbg11/bfbfffbfeefbg109/"]

/-- Packed bitset 47 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask47 : Nat := sunMask% [
  "fbfbg75/bg19/bfffffbg113/bfffffbg91/bg18/bg75/bfbg11/afffbg222/bffffbg68/bffbbfffbbfbb",
  "fffbg123/bg13/bg12/effeg53/bg140/bg71/bfffbg52/eg45/eefffbffbg141/eg91/eg437/bbbffffbf",
  "fafffbg12/eg47/ebffbffffffffbfffbfbfffbg114/"]

/-- Packed bitset 48 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask48 : Nat := sunMask% [
  "fbfbfffffffffbg58/bffffffag41/afffbg15/eg15/bfffbg19/bfbfbfafffffffffbfbg22/bg41/bffff",
  "bg35/bg24/bfffffag35/bfffbg19/afefffffffffbfffffbg11/afeg114/bbffbffbffbg19/eg15/bfbbg",
  "22/ag11/bg11/bbfffffbffffffbbg65/bfeffbfafffbfffffffbfffbg150/eg41/eg216/beg16/bg64/bf",
  "fffbg25/aeg16/bffbbg664/bfebfffbg12/effeg18/bbg18/eeeafbg21/bbbfeefbbg108/"]

/-- Packed bitset 49 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask49 : Nat := sunMask% [
  "fbfbg75/bffbg17/bfbfffbg223/bfffffbg71/bfffffbg11/bfffbg116/bffbg22/eg66/bfffffbffffff",
  "bbfffbg68/bffbbfffffffbfffbg123/bg13/bg12/eg56/bg219/bg100/bg12/bffbbg127/eg539/afffbg",
  "12/effeg61/bfffbfbg114/"]

/-- Packed bitset 50 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask50 : Nat := sunMask% [
  "9bffff99ffff99g10/98ffefffffffdg35/9fffeffaffeffffffffbfffffaffffffffeffbffbffffffffcf",
  "ffafffffffff9f9g19/bfffbg10/bbfffffff8f9a9faffefffffbbfbffbdfffaaaffffbf9fffff9ffff9ff",
  "fffbffffffdffffdg23/bg11/bg23/bffbffdg18/bbffffabffbeffffffabfbaeg18/bbfbg20/afffaefbf",
  "feebffbffbbffbffffffffbfffeffffff9ffffbffbfaaffffffaffbefffffffdffffdg22/bag12/cffffe9",
  "ff9bbffbfb9bfbffbffafa89fffbf99ffbf89bfbeffffff89ffaeg18/bbbfbg11/bfffffff89ffbecdffee",
  "dg13/bfae8fffaedfffffbffffbafbfeaffffff89ffe8ffffffdffffdg30/aeaffac8ffea9ffffbfbfffbf",
  "fffeeg190/eeg23/effffeg265/bfbffbg11/bg13/ag17/abfbbffeffdg658/bbfbg11/bfbfbg44/bbbbg1",
  "9/bbbbbffbfbbg108/"]

/-- Packed bitset 51 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask51 : Nat := sunMask% [
  "fbfffff9ffff99g10/98g46/9ffffffag29/bg11/cfffefffffffffdf9g43/bffbbfag11/bfffdffffbbff",
  "ffbg116/bffffbbffbeg54/bg10/efffffffbg15/effffffdg17/eg40/eg12/cffffedg10/dffffffffeff",
  "cdffffff9ffff89fffeffffff99g46/bfffffcffffedg17/dffffedg10/bg12/89fff8g42/bfbffbfffffa",
  "dffffffbfffbg544/bbg664/bbg62/bffbg19/bffbbffbfbbg108/"]

/-- Packed bitset 52 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask52 : Nat := sunMask% [
  "fbffffbbfffffbg58/bffffffag32/bffffffffefffag31/bfffbg19/bffbbfaffffffffbffbffffffffbb",
  "ffffbfffffffbffffbg41/bg179/eg60/effffeg20/effeffffbffbffbffbffbeg31/bffbg23/befffffeg",
  "16/bfffffbeffffffbffffbg60/afbffaeffffafffffbfffffbg197/eg294/bfbffbg25/bg17/bffbbffeg",
  "661/bbfbg60/bffbg19/bffbbffbfbbg108/"]

/-- Packed bitset 53 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask53 : Nat := sunMask% [
  "bbfffff9ffff99g10/98ffeg50/affeffffffffbfffffaffffffffeffbg11/cfffeg11/dg34/bbg13/affe",
  "fffffbffbffbdffffaaffffffdfffff9ffff9g12/dffffdg35/bg29/dg126/dg17/efffeg49/cffffedg21",
  "/ec9fffffddffff89fffeffffff99g52/cffffedg16/ecfffffdg10/bbfbfeeg65/bfffffbfffffbffffeg",
  "216/effffeg282/bg35/bg664/bbfbg11/bfffbg67/bffbbg114/"]

/-- Packed bitset 54 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask54 : Nat := sunMask% [
  "bbg10/bbg10/baffeg47/eg14/bg14/eg18/bg71/bffffbffffffbg23/bg222/efffeg77/eebg12/bfffeg",
  "84/eg17/bffffag65/bfffffbfffffbg196/eg348/bg667/bg11/bfbfbg67/bfbfbg114/"]

/-- Packed bitset 55 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask55 : Nat := sunMask% [
  "3bfbffbbffffbbg10/baffafffffff7g11/7fff7g26/bg10/7aff2ffbff3fffff2ff3f3fffbf77bfffbfbf",
  "ffffffff37bfff7fff7g11/3g29/bffffffff7ffbff7bg15/7ffbffffbg15/77g59/7g11/7g121/7ffffff",
  "effefffffffe6ff6fff66g50/6fef7fffff6f7f777fff7f6fffffbff3ff37fafffefffffff7ff66fffff7g",
  "13/3ffbg26/bg11/6ffffffffbfffffa63ffff3bfffbbaffffaffffff2fff366g52/b6fffffffff33ffff7",
  "7afff3afbfbfbfbfffffbfffbffffffff77f7fff7f7g50/7ffffffff3fffffffbfffbfff7ff7ff7fffffaf",
  "ag12/effeff7ffff7ffffff7ff7g32/7fffffffff7f7ff3fbg139/36ff7ff7ff7g50/effffbffafff7f77g",
  "38/eg20/bg25/bfffbbfeg10/bffbbfeeg112/bf3ff7bff7bbafaeaffffff3b6f6bffffff7f7g10/bfffbg",
  "25/bfffb3fff7f3aff6ffffffffa6f6ag441/73beafafbffffff6afbf26ff6f777g14/bbg37/effbb7ff33",
  "3feffbag108/"]

/-- Packed bitset 56 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask56 : Nat := sunMask% [
  "fbfbfffffffffbg65/bg45/bg31/bg29/bg11/bfffbg241/eg19/eg78/bffffffffbfffeg31/bffbg53/bf",
  "fffffbffffffaffffag12/eg52/bg11/bg137/eg81/bg207/bg69/bg25/bg17/bfffbg666/ebfffbg12/ef",
  "feg65/bfbffffbbg108/"]

/-- Packed bitset 57 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask57 : Nat := sunMask% [
  "fbfbfffffffffbg11/affag77/bg338/effeffffffffeffefffeg53/eg34/ag14/eg20/bffbg53/bffffff",
  "bg11/bg65/bg11/bg25/bg89/bg21/bg81/bfbg139/beg59/effffbg69/bg47/bg115/bfbfffffffffaffe",
  "bffffffffefeg20/bfffbg29/bfffffffbg11/bfffbg445/afffbfffffffafbfbg22/bbg41/bfffbfbg114",
  "/"]

/-- Packed bitset 58 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask58 : Nat := sunMask% [
  "bbg10/bg11/baffag62/bffbg30/bg322/efffffffefffeg55/eg36/bfffeg10/eeg90/affffag66/eg10/",
  "bg25/bfffbg77/bg29/bg81/bfbg323/bg667/bg11/bfbfbg69/bfbg114/"]

/-- Packed bitset 59 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask59 : Nat := sunMask% [
  "fbfbg21/effeg62/aff2fffff7g118/7g23/77g203/effffffff6ff6g57/ef7fffff6fff777g35/eg62/6g",
  "44/7g65/3fffff7g33/77g58/7g24/7g11/ag78/7ffff3g310/eg130/bf3g22/7g61/7ffbg547/37g115/"]

/-- Packed bitset 60 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask60 : Nat := sunMask% [
  "f3f3fbfffffffbfbfbf2ffebe2f72befff2ffff7g14/e6f76ffffffff3fbffffffffeafbabffffffe2ff2b",
  "f3f33be3f32g109/e3f3fff3f37fffffffe2ff6be6f36beff3fbfff7g18/effffffff3fbfffffffffefbeb",
  "f2f36ffffffff3f37be7f76fe362fbf373fffbeaebef7f2be36b2be3722bff77g14/e77f6ffffffff37bg1",
  "5/3f37febf22bfb733be3722fe362fffbfbfffefaefe2ffffe2636ffb662g20/7776ffffffff37bfffffff",
  "feaeaafefe26fe6f62ff3777fe3722fe3f2fbb3f33fbefaebe2ff2befffefa3f63bg18/e6f76ffffffff3g",
  "10/aafaabaefaefa6f2fbfbf33ba3f22fe3effbb3f33fbaeafbeaefbba2e33g25/e6f77ffffffffbfbffff",
  "ffffaaeabbaae27fa2f27bf7f77fa3fa3ff373fffbfbffbfeeffe26fffa263ffa362ffff77g14/e677ffff",
  "fffff77bfffffffffaeaffaf66ffa3f2ffbb73ffa3f2ffe76ffbf37f3fbaeffbe26f2bef6f2ba36f2fff7g",
  "15/ee7f6ffffffff77fffffffffaaefaba26f6fa6ff2bb37f3ba3ff6fe36ffbffffffbaffebeaefbbb37f3",
  "be76f6g19/e67f6ffffffff77fffffffffeeefeff66f6fafff2bb37f3be77f2fe362ffb37b3fbbeeffe36f",
  "afa363g10/77g14/e7776ffffffff3g10/bfeaafabeeffabfaaff3733fa3722fe3f2fff7777ffafaebe27f",
  "2fa2732ba3723bff77g14/e6776ffffffff37bffffffffeefeefaf726fa2f2fbf3f33be7766ffb73fbf373",
  "3ffaeaebf26f2fe2672be3722bg18/e6776ffffffff37bfffffffffbfbbbe2626fe6f22bf3733be3722ff3",
  "62fff3733fbeeaebf26ffbb26f2bff622bfff7g16/7f6ffffffff37bffffffffbbeaabb2636fbafaaff3f3",
  "3bfb722fefefffbbfbbg13/aaebebabeaabg18/eg12/bfbffffffffbbfbfbaaeaffaaffabbbfbbbabfaafe",
  "362ffb373ffbfeafbe26ffba26ffba76ffbff77g14/e677fffffffff37bffffffffabeafbf26affa2f2fbb",
  "373fbe37ag111/377fbfbffbffbfbfbf37f3bff7f3bf3733bff7g17/777ffffffff37fffffffffbbfbfbbf",
  "737fb3f33bb3733fb3733feffaffbffbbfbaffefe2ff2fa2fb2fa3f26ffff7g14/eef7fffffffff7g10/aa",
  "faafa2ff6fa2f2afb3f33fa3f22fe36ffbf37b3ffafbebf37f3bf2636bf7777fff77g14/e6776ffffffff3",
  "7bffffffffefffabe27f6ffffffff3733be37b2f"]

/-- Packed bitset 61 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask61 : Nat := sunMask% [
  "f3f3fffffffffbg11/2f7ag10/7g14/e6f76g20/affbffffffff7ff7ff3fb3ffff33g110/3f3fffbfbg15/",
  "6f3fbfffffffff7g39/efffffffbfffffffff3fb7befff7g15/effbffffffffefebfffffbg18/ef7f7g29/",
  "7fffff7bffff3bef7f2ff7f7fffffffffeg11/6ffffff66g23/7g21/eefffefee7ffff77ff77fffef767g1",
  "14/bb3f73fbffffbg37/7f77g19/bbffbbfbfbffb3fbfbf7ff7fbffbbff3f3fffbffffbfeg10/2e3ffab6a",
  "ffff7g15/ee77g21/eefffaf6effbbfbffbb7bffaff6g12/7ffeeffbg10/ebfbefffff7g40/bfffbffffef",
  "ffff7bffff7fffff6g110/bfbffffffffbbeg10/3fbg26/e7776g19/bfffffabeeffbbfbffff7f7fff72ag",
  "14/affebfffffffefbafabfafbg19/effeg19/eeffefaffaefbbfbfbg13/bf3fbf3f33ffbfffbfffffff3f",
  "7bbfb77fbg19/7777g20/bfffbf7fffff7f3fbf77b3bff7b3ff7f3fffffbffbeffeffffffff6ffeg10/7g3",
  "8/bfffefbefb7g15/726g31/ebeafbg18/eg24/bfffbeefafffffffbfbfbbbfffaag220/7ffffffbffffff",
  "bg10/bbfff3fbg21/7g25/bfffb7ffff3fbfffb3ffff33ffffbffbffbbfbag11/2fbafabf2fffff7g38/ab",
  "ffafefff6fb3f3ffbffb7feffe6ff3fffff3ff3ffbg11/3f3ffff77ffff77g14/eef76g19/efffafe27f6f",
  "fffffffb7f3fefff6f"]

/-- Packed bitset 62 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask62 : Nat := sunMask% [
  "fffbg50/eeffeg20/bffbg16/bfffffbbg112/bfffffbg91/bg127/eg18/eg188/bffffbg68/bffbbfffff",
  "fbbfbfbffffffbffbbg126/bg77/bg10/eg112/bffffffffbg41/efffeg46/bag34/eg21/effeg31/bbfbf",
  "bg133/effeg88/eeg335/bffffffbg65/bfffffffffbfbfffbbfffffbffffbffffffbfbag16/eg48/bffbf",
  "fffffffbfbffbfffffefffeffffffffbfffffbg44/eg23/bg19/efffef"]

/-- Packed bitset 63 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask63 : Nat := sunMask% [
  "g82/bg16/bfffffbbg112/bfffbg91/bfbeg145/eg69/eg118/bbfffbg71/bffffffffbfbfbffffffbffbb",
  "g15/eg17/eg89/effbg14/eg62/bg10/eg112/bffffffffbg92/bg15/eg215/eg91/eeg335/bffffffbg15",
  "/bfbg59/bfffbbfffffbffffbffbfffbfbag16/abfbg48/bfffffffbbfbffffffffeg87/bg19/efffef"]

/-- Packed bitset 64 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask64 : Nat := sunMask% [
  "fbfbfffffffffbg11/affag26/effeg20/bffbg17/bfffffbg112/bfffffbg17/bg59/bg34/eg13/eg77/b",
  "g14/eg11/effffffeeg53/eg133/bffffbffffffbg61/bffbbfffffffbfffbg10/bffffffffbffffffeg10",
  "/eefffffeag21/eg30/eefffbg33/bg70/eg152/bfbg58/effffbg44/ag26/effeg170/effeffffffffeff",
  "eg524/ag11/afbbffffeg57/bfffffffbg66/eg23/bfffffeg19/"]

/-- Packed bitset 65 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask65 : Nat := sunMask% [
  "g28/ag10/7g15/7f7g24/bffffffff7fffff7g119/7f3fffbg31/7g47/bfffffffff7fb7g21/effbg10/eb",
  "g26/7g37/7bffff3bfffffffff7g28/6g24/7g28/eefffff77ff77g122/bffffbffffffbg37/7ff7g23/bf",
  "fffffff3fffbf7ff7g21/eg11/efffffeaffff7g18/7g28/eefffbg33/bg70/efffff7fffff7g128/bg43/",
  "77g28/efffbfbg27/eg74/eg22/bfbg11/bg11/bfffffbg57/bfbfffbfbfffffffff3g24/eg10/7g47/bg3",
  "47/7g13/bg11/bfff3fbg21/7g35/3fbfffbg21/ag13/bbffff6g57/bf3g46/7fffff7g19/7g23/bfffffe",
  "fffffffff7f7fffffff"]

/-- Packed bitset 66 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask66 : Nat := sunMask% [
  "g28/ag10/7g15/7f77g23/bffffffff6ff7ff7f7g117/7f3fff3g31/7g48/eg10/37bg20/effbg10/ebg26",
  "/7f7fffffffff7g25/7fff7f3bffffffff7g53/7f7g32/eff7fff7g122/bf3ff3g16/bbg26/7ff7g23/bff",
  "ffffff7g30/eg11/ebg10/77g16/77g10/7g12/bfffffffff7g18/7ffff7ff7ffaeffbg10/ebffffffff7g",
  "19/7g29/eff7ff7ff7ff7bg121/bfffffbg41/7f77g22/bbffffefffffefff7f77g14/7ff7ffeg24/7g16/",
  "7777fffffffff7g18/eeff6g127/3ffffffbg17/ag10/7g41/bg17/bbg34/beg58/efffefffffffbbbg224",
  "/77fbffffbffffffbg10/bbg26/77g35/7ffff7b3g17/bffag13/bbg10/7g41/bbfffffeffef7g21/7ff7f",
  "fefbg11/bebfffffffff7g15/7f77g23/bfffffeg19/"]

/-- Packed bitset 67 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask67 : Nat := sunMask% [
  "g28/ag26/7f7g24/bffffffffefffff7g119/7f3fff3g31/7g59/b7bg170/7f7g35/7g126/bf7ff3g44/7f",
  "f7g23/bg39/eg11/eg11/7g17/7g64/beffbg11/bg67/7g173/7f77g22/bg18/7g17/7g45/7f7g160/3fff",
  "fffbg17/ag10/7g41/bg117/efffffffbbbg225/7ffffffbffffffbg10/bbg26/77g35/7ffff7b3g17/bff",
  "ag25/7g41/bbffffffffef7g21/7ff7ffeg13/bg11/7g15/7f77g23/bg25/"]

/-- Packed bitset 68 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask68 : Nat := sunMask% [
  "g28/bg286/bfbg116/7g53/7g37/7g128/7ff3g44/7g26/bg51/eg11/7g17/7g58/7fffffbg83/7fffbg16",
  "9/7f7g23/bg11/efff7g78/7g150/7ffffffbg28/7g41/bg17/bbg333/77ffffffbg17/bg28/7g35/7ffff",
  "7b3g17/bffbg25/7g41/bg11/7g21/7ff7ffffbg11/bg11/7g15/7f7g24/bg25/"]

/-- Packed bitset 69 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask69 : Nat := sunMask% [
  "g28/ag10/7g15/7f77g23/bffffffff6ff7g122/7f3fff3g31/7g59/b7g21/effbg10/ebg26/7g37/7ffff",
  "f7bg62/7f7g35/7fff7g239/eg11/eg12/7g16/77g10/7g12/bfffffffff7g29/afffbg10/eg59/eff7fff",
  "ff7g131/bg41/7f77g22/bfffffefffffeg21/7fffffeg74/eff6g127/3ffffffbg17/ag10/7g41/bg17/b",
  "bg34/bg59/eg239/7g13/bg11/bg26/77g35/7ffff7bg21/ag13/bbg10/7g41/bfffffffffef7g21/7ff7g",
  "16/bg11/7g17/77g23/bfffffeg19/"]

/-- Packed bitset 70 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask70 : Nat := sunMask% [
  "g28/ag62/6ff7g122/7f7fff7g31/7g59/37g24/bg11/bg71/bffffffff7g53/7f7g32/eff7g285/77g10/",
  "7g22/7g29/bfffbg73/7fffff7fffbg169/7f77g22/bbffffefffffeg21/7g80/eff6g127/3ffffffbg17/",
  "bg10/7g41/bg17/bbg34/bg298/77fbg23/bg26/77g35/7fffffbg21/bg13/bbg86/7ff7ffffbg11/bebff",
  "fffffff7g15/7ff7g23/bfffffeg19/"]

/-- Packed bitset 71 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask71 : Nat := sunMask% [
  "fbf3g21/af7ag10/7g42/bffffffffaff2fffff7g116/7f7g21/7f77g10/7g48/7g140/effeffffffff6f7",
  "6fffeg22/7g30/e66ff6f66ff7777g10/bfffffffffeffeg11/eg62/6f7fffffbg21/bg11/3ff3g29/7g23",
  "/bffffffff3ff7ff7ff7g21/eefffffffff667ffffefffff7g16/7f7g28/66fff3f2g102/6fffff7fffff7",
  "g116/7f6fffffffffbeefffffffff76bg28/777g23/bfffeefffbfaafff777g20/affeg21/7g16/77f7g27",
  "/7f7ffffffff7ff7g116/b72fffffffffeeafffffffffa6f2g10/7g16/7f7g23/bffff76ffefbaffff37g4",
  "52/ag11/2fb3g62/afafffffbg10/7g23/6f6fffffffff7g19/7g23/bfff7f6g19/"]

/-- Packed bitset 72 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask72 : Nat := sunMask% [
  "fbfbg21/affag65/7fffff7g118/7g23/77g200/eg11/6ff7fffeg53/e67fffff7fff777g35/eg62/7g44/",
  "7g29/7g23/bg11/7fffff7g22/eg10/67g29/7g28/6efff3g104/7fffff7g136/eg10/ebg58/eefffbg235",
  "/2fffffffffefefffffffffe6f6g58/77g464/ag11/2fbg63/bfffffffbg34/7f7fffffffff7g19/7g23/b",
  "fff7f7g19/"]

/-- Packed bitset 73 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask73 : Nat := sunMask% [
  "g28/ag10/7g51/eff7fffff7g116/7f7g35/7g208/eg53/ee7ffff67ff77f7g173/7g23/bffffffff3ffff",
  "f7ff7g21/eeg10/efffffeg24/7g28/66fff3g104/efffff7fffff7g118/efffffffffbeeg11/bg28/777g",
  "27/eefffbfag27/eg72/7f7g130/2g11/eg10/efeg10/7g513/ag13/bbg137/7g23/bfff7f6g19/"]

/-- Packed bitset 74 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask74 : Nat := sunMask% [
  "fbfbg21/effeg62/aff2fffff7g118/7g23/77g59/7g152/6ff6fffeg53/ef7fffff6fff777g35/eg62/6g",
  "44/7g29/7g35/7fffff7g22/eg10/77g58/7g109/7fffff7g207/effffbffbg101/7ffffffff7ff7g118/2",
  "g11/efffffffffe7g61/7ffeffeg544/bg34/7f7fffffffff7g19/7g27/7f7g19/"]

/-- Packed bitset 75 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask75 : Nat := sunMask% [
  "g91/eff6fffff7g116/7f7g84/7g159/eg22/7g30/ef7ff6ff7fff777g98/6g74/7g23/bg17/7g21/eeg39",
  "/7f7g28/6ffff3g104/7fffff7g135/eeg66/bfffeffffbffag99/7g131/72g10/eeg23/7g18/7g35/afff",
  "f37g549/7g55/7g23/bfff7f6g19/"]

/-- Packed bitset 76 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask76 : Nat := sunMask% [
  "g28/ag26/7f77g32/6ff7ff7ff3g116/7f7g63/bg19/37g10/37fffffffff7bfbg11/bg11/bg26/7g11/7g",
  "19/7ffffb3bffff7fffffffff7g52/77f7ffffffff77g19/7ff6ff7ff77f7g98/7g138/eeg10/eg12/7g15",
  "/777fffffffff77g12/bffff76fff3ffffff7bg21/ag14/eg56/2ff6ff6ff3ff7ff3g24/bg10/bbg28/7g2",
  "9/7fffff3bffff3bfffffff7e6fffffffffbeeg40/777ffffffffbg13/bbffffefffbfabffff3g21/eg53/",
  "7g18/7g131/72g10/eag10/efbg10/7g18/7g22/bfffffbg11/33g34/bg39/bg19/afffafffbg349/ag13/",
  "bbg80/76ffbfffffffffbfbffffffffebebfffffffff7g16/777ffffffff77g13/bff77f6g19/"]

/-- Packed bitset 77 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask77 : Nat := sunMask% [
  "g57/77g32/eff7g122/7f7g95/bg64/7g43/7g62/7g35/6ff7ff77f7g237/eg24/7g17/7g33/3g104/eff7",
  "ff7fffff7g117/eefffffffffbeeg40/777g28/efffbfabg26/eg205/2g11/eg23/7g59/bg95/efffag353",
  "/ag96/6g36/7g17/77g23/bfffffeg19/"]

/-- Packed bitset 78 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask78 : Nat := sunMask% [
  "g55/7ff7g32/7ff7g122/7f7g63/bg31/37g12/bg11/bg92/7g53/7f7g29/7fffff7fff7f7g262/7g15/7f",
  "7fffffffff7g23/3g29/bg74/eff7ffbff7ffbg118/6g53/77g22/bbffffefffbfbbffff7g75/7g151/6g3",
  "5/7g18/7g22/bg17/bbg74/bg23/bfffbg349/bg109/bg23/7g18/7g23/bfffff6g19/"]

/-- Packed bitset 79 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask79 : Nat := sunMask% [
  "g57/77g32/eff7fffff7g116/7f7g267/7g32/7ff6ff7fff7f7g98/7g139/eg39/7f7g33/3g104/7fffff7",
  "fffff7g116/7e6fffffffffbeeg40/777g23/bffffefffbfabg26/eg72/7g131/72g10/eg24/7g18/7g40/",
  "37g94/efffag353/ag96/6g53/7f7g23/bfff7f6g19/"]

/-- Packed bitset 80 in the quad geo1r11pos z certificate. -/
noncomputable def certificateQuadGeo1R11PosZMask80 : Nat := sunMask% [
  "g57/77g35/7g122/7f7g63/bg204/7f7fffffffff7g19/7fffff7fff7f7g262/7g15/7f7fffffffff7g23/",
  "3g29/ag74/eff7ffbff7g104/bg16/6fffffffffbfeg40/777g23/bffffefffbfbbg26/eg53/7g151/6g35",
  "/7g18/7g22/bg93/bg19/efffbg353/ag109/bg23/7g18/7g23/bfffff6g19/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R11PosZMask0
private noncomputable def m2 : Nat := certificateQuadGeo1R11PosZMask1
private noncomputable def m3 : Nat := certificateQuadGeo1R11PosZMask2
private noncomputable def m4 : Nat := certificateQuadGeo1R11PosZMask3
private noncomputable def m5 : Nat := certificateQuadGeo1R11PosZMask4
private noncomputable def m6 : Nat := certificateQuadGeo1R11PosZMask5
private noncomputable def m7 : Nat := certificateQuadGeo1R11PosZMask6
private noncomputable def m8 : Nat := certificateQuadGeo1R11PosZMask7
private noncomputable def m9 : Nat := certificateQuadGeo1R11PosZMask8
private noncomputable def m10 : Nat := certificateQuadGeo1R11PosZMask9
private noncomputable def m11 : Nat := certificateQuadGeo1R11PosZMask10
private noncomputable def m12 : Nat := certificateQuadGeo1R11PosZMask11
private noncomputable def m13 : Nat := certificateQuadGeo1R11PosZMask12
private noncomputable def m14 : Nat := certificateQuadGeo1R11PosZMask13
private noncomputable def m15 : Nat := certificateQuadGeo1R11PosZMask14
private noncomputable def m16 : Nat := certificateQuadGeo1R11PosZMask15
private noncomputable def m17 : Nat := certificateQuadGeo1R11PosZMask16
private noncomputable def m18 : Nat := certificateQuadGeo1R11PosZMask17
private noncomputable def m19 : Nat := certificateQuadGeo1R11PosZMask18
private noncomputable def m20 : Nat := certificateQuadGeo1R11PosZMask19
private noncomputable def m21 : Nat := certificateQuadGeo1R11PosZMask20
private noncomputable def m22 : Nat := certificateQuadGeo1R11PosZMask21
private noncomputable def m23 : Nat := certificateQuadGeo1R11PosZMask22
private noncomputable def m24 : Nat := certificateQuadGeo1R11PosZMask23
private noncomputable def m25 : Nat := (sunMask% ["g2160/"])
private noncomputable def m26 : Nat := certificateQuadGeo1R11PosZMask24
private noncomputable def m27 : Nat := certificateQuadGeo1R11PosZMask25
private noncomputable def m28 : Nat := certificateQuadGeo1R11PosZMask26
private noncomputable def m29 : Nat := (sunMask% ["g2160/"])
private noncomputable def m30 : Nat := (sunMask% ["g2160/"])
private noncomputable def m31 : Nat := certificateQuadGeo1R11PosZMask27
private noncomputable def m32 : Nat := certificateQuadGeo1R11PosZMask28
private noncomputable def m33 : Nat := certificateQuadGeo1R11PosZMask29
private noncomputable def m34 : Nat := certificateQuadGeo1R11PosZMask30
private noncomputable def m35 : Nat := certificateQuadGeo1R11PosZMask31
private noncomputable def m36 : Nat := certificateQuadGeo1R11PosZMask32
private noncomputable def m37 : Nat := certificateQuadGeo1R11PosZMask33
private noncomputable def m38 : Nat := certificateQuadGeo1R11PosZMask34
private noncomputable def m39 : Nat := certificateQuadGeo1R11PosZMask35
private noncomputable def m40 : Nat := certificateQuadGeo1R11PosZMask36
private noncomputable def m41 : Nat := certificateQuadGeo1R11PosZMask37
private noncomputable def m42 : Nat := certificateQuadGeo1R11PosZMask38
private noncomputable def m43 : Nat := certificateQuadGeo1R11PosZMask39
private noncomputable def m44 : Nat := certificateQuadGeo1R11PosZMask40
private noncomputable def m45 : Nat := certificateQuadGeo1R11PosZMask41
private noncomputable def m46 : Nat := certificateQuadGeo1R11PosZMask42
private noncomputable def m47 : Nat := certificateQuadGeo1R11PosZMask43
private noncomputable def m48 : Nat := certificateQuadGeo1R11PosZMask44
private noncomputable def m49 : Nat := certificateQuadGeo1R11PosZMask45
private noncomputable def m50 : Nat := certificateQuadGeo1R11PosZMask46
private noncomputable def m51 : Nat := certificateQuadGeo1R11PosZMask47
private noncomputable def m52 : Nat := certificateQuadGeo1R11PosZMask48
private noncomputable def m53 : Nat := certificateQuadGeo1R11PosZMask49
private noncomputable def m54 : Nat := certificateQuadGeo1R11PosZMask50
private noncomputable def m55 : Nat := certificateQuadGeo1R11PosZMask51
private noncomputable def m56 : Nat := certificateQuadGeo1R11PosZMask52
private noncomputable def m57 : Nat := certificateQuadGeo1R11PosZMask53
private noncomputable def m58 : Nat := certificateQuadGeo1R11PosZMask54
private noncomputable def m59 : Nat := certificateQuadGeo1R11PosZMask55
private noncomputable def m60 : Nat := certificateQuadGeo1R11PosZMask56
private noncomputable def m61 : Nat := certificateQuadGeo1R11PosZMask57
private noncomputable def m62 : Nat := certificateQuadGeo1R11PosZMask58
private noncomputable def m63 : Nat := certificateQuadGeo1R11PosZMask59
private noncomputable def m64 : Nat := certificateQuadGeo1R11PosZMask60
private noncomputable def m65 : Nat := certificateQuadGeo1R11PosZMask61
private noncomputable def m66 : Nat := certificateQuadGeo1R11PosZMask62
private noncomputable def m67 : Nat := certificateQuadGeo1R11PosZMask63
private noncomputable def m68 : Nat := certificateQuadGeo1R11PosZMask64
private noncomputable def m69 : Nat := certificateQuadGeo1R11PosZMask65
private noncomputable def m70 : Nat := certificateQuadGeo1R11PosZMask66
private noncomputable def m71 : Nat := certificateQuadGeo1R11PosZMask67
private noncomputable def m72 : Nat := certificateQuadGeo1R11PosZMask68
private noncomputable def m73 : Nat := certificateQuadGeo1R11PosZMask69
private noncomputable def m74 : Nat := certificateQuadGeo1R11PosZMask70
private noncomputable def m75 : Nat := certificateQuadGeo1R11PosZMask71
private noncomputable def m76 : Nat := certificateQuadGeo1R11PosZMask72
private noncomputable def m77 : Nat := certificateQuadGeo1R11PosZMask73
private noncomputable def m78 : Nat := certificateQuadGeo1R11PosZMask74
private noncomputable def m79 : Nat := certificateQuadGeo1R11PosZMask75
private noncomputable def m80 : Nat := certificateQuadGeo1R11PosZMask76
private noncomputable def m81 : Nat := certificateQuadGeo1R11PosZMask77
private noncomputable def m82 : Nat := certificateQuadGeo1R11PosZMask78
private noncomputable def m83 : Nat := certificateQuadGeo1R11PosZMask79
private noncomputable def m84 : Nat := certificateQuadGeo1R11PosZMask80

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [17107, 19382, 18717, 49168, 31501, 46012, 33674, 17155, 50275, 13595, 161527, 5620, 25430,
    46152, 23804, 21913, 150007, 25473, 155, 50806, 153735, 13833, 17237, 71963, 31269, 21543,
    33844, 13750, 23744, 17350, 134747, 17961, 31579, 52842, 54357, 34604, 19637, 34718, 54806,
    38896, 39087, 18854, 71709, 34680, 50426, 29926, 19622, 46495, 5910, 130228, 47690, 5884,
    60668, 6562, 22622, 31344, 130979, 61928, 13990, 80171, 39284, 136968, 105166, 139307, 122155,
    101282, 119080, 144429, 66039, 6706, 22726, 14329, 6592, 31962, 78145, 110465, 14064, 97410,
    26046, 50447, 39609, 103325, 72040, 71813, 52525, 1071, 60911, 7587, 51206, 145992, 56436,
    59915, 98017, 199060, 76913, 198025, 125502, 20572, 46788, 95668, 7161, 49804, 50553, 125891,
    24540, 199084, 125955, 7688, 86209, 105310, 67029, 60742, 57078, 51402, 171704, 2001, 63956,
    125049, 92907, 106014, 176814, 30859, 31105, 22870, 30335, 150676, 128405, 7624, 90488,
    128448, 25301, 40656, 85027, 46974, 154264, 51635, 77843, 18113, 47866, 56807, 57322, 49612,
    150413, 56868, 35485, 73352, 77415, 71407, 36217, 54941, 90660, 42207, 47528, 128493, 41935,
    30349, 86224, 188312, 90223, 114767, 15869, 131582, 127444, 67351, 26946, 40893, 57251, 52874,
    9450, 24821, 68188, 162504, 191748, 102193, 135332, 47827, 35267, 63862, 95324, 51722, 73755,
    61517, 122950, 51794, 129832, 155622, 49903, 102323, 66512, 9389, 150894, 124282, 47644,
    176082, 3306, 26632, 86630, 137607, 47055, 73739, 102266, 67301, 18256, 73533, 42010, 42021,
    55094, 9810, 219845, 151073, 203070, 128541, 135608, 128566, 136523, 110708, 190783, 172190,
    128596, 132248, 136268, 128617, 132285, 132314, 153393, 156125, 112465, 116532, 171776, 73975,
    215793, 128720, 172360, 209253, 156264, 128752, 148776, 186823, 83276, 165712, 93633, 148791,
    169565, 212923, 28271, 200759, 167065, 93787, 144597, 10923, 142636, 145381, 178859, 184546,
    52148, 52166, 140166, 208105, 215746, 128885, 58144, 117057, 128896, 124852, 128922, 151785,
    50115, 112798, 128928, 167216, 112817, 58247, 74670, 88913, 160347, 74705, 80922, 128954,
    203573, 158850, 11335, 28692, 74837, 211312, 80948, 197458, 90381, 11572, 213761, 91104,
    91121, 215874, 162368, 83804, 122440, 165945, 163937, 129050, 149205, 78607, 89223, 133309,
    221842, 217164, 194881, 129142, 12168, 89328, 129158, 197566, 218073, 109879, 94494, 100557,
    141416, 179094, 209643, 129199, 129209, 91158, 123935, 161454, 75779, 45134, 55367, 129290,
    84351, 215892, 108081, 111081, 111089, 45257, 124057, 214953, 62667, 129338, 126744, 212840,
    59301, 206897, 168222, 143473, 29325, 144070, 45459, 129381, 118709, 162816, 189515, 129452,
    217433, 174388, 129487, 152999, 70624, 170533]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 1, 2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat :=
  [17133, 17090, 5508, 22424, 56, 49184, 46023, 49205, 153149, 25401, 21957, 189, 85618, 46218,
    92128, 52500, 134775, 54185, 76456, 50821, 5724, 46070, 49641, 31514, 134999, 329, 19424,
    38774, 260, 13700, 141147, 121751, 111232, 80196, 39146, 32483, 5752, 19550, 39108, 39513,
    65889, 301, 49704, 148436, 103737, 122777, 121240, 29860, 56191, 55479, 137042, 21615, 22101,
    39056, 145767, 115485, 39187, 25945, 49500, 90788, 61204, 25779, 39772, 46417, 87183, 50997,
    6524, 87237, 54680, 38955, 34583, 86142, 141199, 6325, 150290, 34194, 87420, 126970, 35589,
    41562, 65885, 49659, 51036, 6405, 25861, 55496, 21626, 23990, 97878, 114046, 56431, 15615,
    51612, 52609, 20152, 137192, 95788, 32792, 161160, 41305, 131537, 103335, 137552, 66555,
    51513, 51175, 25605, 164683, 38940, 38985, 67636, 111639, 61265, 103534, 40072, 110772, 40475,
    102119, 40004, 15181, 122874, 188283, 7878, 122280, 200140, 85229, 22962, 36425, 20718, 47887,
    9140, 42116, 60048, 73368, 32165, 41289, 82401, 120973, 51817, 51829, 73434, 8124, 127837,
    120985, 51478, 3250, 41962, 82446, 128171, 91764, 73867, 3009, 116225, 137898, 114897, 165865,
    210358, 88304, 183335, 132461, 48340, 205678, 83212, 215816, 143898, 43980, 130650, 48554,
    44057, 130086, 79698, 156546, 37140, 44227, 209352, 83926, 218867, 75458, 170114, 65502]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [5553, 55378, 5546, 38723, 111216, 130521, 50853, 147780, 67229, 91584, 17258, 49262, 134315,
    105341, 47167, 35039, 171924, 39785, 131090, 51073, 18837, 32596, 46185, 33916, 18004, 196797,
    52812, 97380, 161559, 110305, 179458, 52860, 150571, 87783, 207869, 159986, 91478, 48909,
    140929, 120743]
private theorem eq3 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (7, 7, 8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [5553, 38723, 130521, 50853, 49262, 154529, 91584, 49690, 67229, 6914, 171924, 196797, 131090,
    18837, 39743, 71753, 46185, 33916, 47167, 35039, 31711, 46364, 72055, 161559, 39785, 67428,
    134315, 51073, 97464, 46837, 32596, 19600, 39166, 179458, 34793, 150570, 36282, 137579, 87783,
    43135, 192580, 100411, 48909, 120743]
private theorem eq4 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (7, 5, 8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [13, 55378, 38719, 19375, 5546, 17151, 158139, 49254, 30731, 92209, 50853, 147780, 46750, 55457,
    130141, 32760, 279, 171924, 72055, 134315, 97464, 53130, 17258, 46185, 72131, 39166, 97380,
    46677, 87783, 159986, 86336, 140929]
private theorem eq5 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (5, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [13, 5546, 92209, 5738, 50853, 38723, 147780, 5945, 171924, 13915, 279, 49690, 154529, 130141,
    30731, 33916, 72055, 67229, 134315, 51073, 46677, 46185, 31262, 35039, 72131, 39166, 114711,
    87779, 192580, 159986, 177182, 86336, 37519, 48909]
private theorem eq6 : m2 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (5, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [13, 17133, 17090, 23513, 21957, 49184, 52472, 38723, 46218, 55663, 50326, 92209, 134775, 76456,
    17426, 19424, 110167, 32483, 50821, 13915, 32517, 25531, 5752, 134999, 22101, 31514, 157458,
    31262, 13700, 21615, 76542, 34583, 111559, 97464, 6125, 90788, 19600, 39108, 54680, 38955,
    154957, 46345, 39743, 121240, 150033, 51036, 72290, 38972, 67636, 49690, 154529, 51093,
    148436, 171924, 191275, 39622, 14220, 87363, 63102, 39056, 456, 50997, 39215, 51073, 6524,
    56431, 126970, 47167, 25945, 80549, 134315, 114046, 30140, 70845, 51612, 62134, 46932, 87779,
    31072, 56191, 25861, 67428, 40072, 40475, 125657, 40090, 20152, 35760, 85229, 147950, 22962,
    120112, 168552, 143767, 41760, 60048, 32794, 64091, 36171, 3230, 103335, 137579, 24331, 71560,
    59679, 39166, 51306, 102119, 135140, 91354, 150904, 8442, 36425, 54904, 20733, 8571, 119910,
    95837, 41962, 90684, 31889, 128179, 114711, 145083, 79595, 50626, 30456, 3009, 57573, 42415,
    146237, 106177, 211976, 114897, 88304, 205678, 192580, 62211, 215816, 156329, 127562, 62581,
    190562, 129888, 132805, 211726, 138472, 43980, 177182, 167263, 44057, 58309, 74762, 214537,
    28744, 62597, 208829, 124529, 44621]
private theorem eq7 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 1, 4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [50291, 49164, 56, 50361, 5553, 153149, 189, 46023, 54185, 52500, 21932, 46070, 33916, 130521,
    29860, 6848, 111232, 65889, 39146, 55496, 39187, 35039, 81720, 6914, 49641, 301, 50921, 39772,
    21626, 131090, 137042, 53118, 87420, 65885, 5724, 80196, 329, 86142, 19957, 101278, 6325,
    54385, 2400, 15601, 122280, 131800, 131537, 73036, 41977, 91764, 73867, 136596, 183789, 36282,
    51546, 9959, 43135, 48320, 83212, 209352]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (7, 3, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [50291, 49164, 50361, 5553, 46051, 153569, 1093, 34610, 19522, 39185, 39772, 65885, 31319,
    65889, 68519, 38940, 55884, 150087, 35039, 155028, 155383, 21626, 6914, 8557, 174894, 54053,
    39146, 80642, 54385, 13792, 5724, 80196, 70824, 386, 62559, 49500, 34272, 39375, 40362, 71826,
    2400, 15601, 67076, 63992, 148498, 105726, 136596, 159858, 48320, 126464, 88590, 176750,
    130501, 94191, 209352, 44371]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (7, 1, 8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [22424, 49164, 49238, 46023, 153149, 50361, 85618, 30731, 54185, 29860, 55496, 111232, 65889,
    39146, 279, 39772, 122777, 22170, 65885, 301, 5738, 50925, 145767, 86142, 25779, 141199,
    21626, 23990, 67229, 137042, 49500, 129562, 51546, 5724, 80196, 329, 49659, 122787, 47213,
    109171, 54385, 15601, 24012, 122280, 91764, 73867, 148625, 159986, 156546, 209352, 83926]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (5, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [50291, 49164, 50361, 61769, 153149, 46051, 68666, 30731, 19522, 13932, 55496, 31319, 59601,
    68519, 62910, 17736, 70824, 155383, 23990, 5738, 122787, 137042, 80642, 31983, 164823, 109171,
    54385, 174894, 54053, 86142, 25779, 39375, 47213, 56195, 129612, 63992, 91764, 73867, 27724,
    130448, 48320, 126464, 159986, 188856, 187111, 28254, 60335, 94191, 53941]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (5, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [13, 5508, 22424, 17151, 5546, 46023, 21957, 153149, 46218, 52500, 5585, 30731, 5738, 49641,
    92209, 76456, 159358, 17317, 301, 18804, 50905, 33876, 13915, 46070, 19424, 279, 5752, 121240,
    50853, 65889, 71934, 5945, 53366, 122777, 329, 39568, 25945, 137042, 121751, 49668, 147780,
    56191, 154529, 46750, 130141, 24209, 50821, 21615, 59632, 115485, 24358, 162235, 86497,
    150290, 55500, 97380, 25779, 72055, 21626, 5707, 13700, 29860, 52812, 39166, 191275, 23990,
    105192, 134315, 78125, 5829, 72131, 6524, 97880, 87420, 166612, 135297, 46185, 80196, 6047,
    76661, 38955, 92310, 145767, 6815, 22170, 61186, 91650, 111661, 15615, 85106, 51612, 20152,
    137286, 112162, 127739, 95788, 176859, 153308, 98433, 174083, 66555, 61808, 155700, 87779,
    46446, 51175, 129882, 87183, 20095, 49509, 55542, 61265, 114046, 20127, 40475, 61991, 81213,
    102119, 20265, 9519, 122280, 150571, 129593, 159490, 22966, 131409, 20698, 87535, 54904, 9140,
    174854, 60062, 27175, 73368, 36171, 51829, 73434, 179499, 55591, 87701, 80355, 90684, 103335,
    136833, 63774, 69389, 51513, 21689, 42067, 161965, 210358, 71780, 206359, 88304, 183335,
    10249, 205678, 121030, 10574, 83212, 74048, 159986, 88518, 93655, 216640, 143898, 11310,
    80071, 130086, 99986, 79708, 176900, 199988, 60335, 58357, 74973, 86336, 208811, 83926,
    218867, 52240, 119131, 130121, 215741, 86467]
private theorem eq12 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 3, 4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [55378, 17133, 56, 38719, 49184, 17090, 25149, 158139, 19375, 38774, 17258, 49704, 79114, 54185,
    260, 39056, 55457, 34583, 140081, 39772, 22801, 19523, 65885, 22101, 96628, 82585, 61204,
    25861, 53130, 56219, 32760, 42116, 41305, 136241, 132461, 48340, 44178, 187231]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 7, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [17133, 56, 52472, 38719, 49184, 17090, 260, 5714, 39772, 22101, 39056, 34583, 171924, 134999,
    38940, 18031, 49704, 96628, 41031, 35589, 31262, 38985, 50997, 22801, 40412, 85875, 129562,
    32760, 42116, 145083, 171627, 156546, 44186, 115444]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 5, 8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [55378, 49184, 38719, 17206, 49238, 76447, 25520, 25149, 158139, 19375, 22087, 68657, 31520,
    96852, 50834, 80212, 86601, 19523, 17258, 260, 38967, 39772, 19600, 22101, 90779, 25898,
    14150, 17642, 87350, 32514, 34494, 61204, 18031, 49704, 91584, 53130, 19914, 79194, 90928,
    96628, 7036, 7999, 42116, 183524, 99645, 88476, 118497, 187231, 16659, 86442]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 7, 8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [52472, 38719, 158139, 22087, 25149, 19375, 6921, 80212, 19600, 50834, 22101, 86601, 171924,
    19830, 81900, 149266, 90779, 25898, 14137, 14150, 62910, 17566, 7036, 31342, 18031, 101320,
    46372, 192183, 140738, 85875, 130159, 90928, 96628, 7917, 7999, 206523, 71774, 97842, 215534,
    215255, 154429, 106907, 74179, 16426, 105006, 129756, 44178, 16657, 86442, 115444]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 5, 8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 23513, 153149, 52472, 46218, 18804, 76456, 30731, 92209, 31262, 187364, 19424, 5738, 32517,
    13915, 13932, 279, 5750, 22101, 59601, 121240, 19566, 111559, 5945, 55496, 6125, 39305, 23990,
    80226, 49668, 39152, 25779, 72055, 90788, 101312, 54038, 17736, 56191, 115485, 19830, 137042,
    5707, 13936, 38955, 154529, 171924, 46345, 122787, 46446, 72290, 5829, 162235, 80680, 68687,
    50997, 51071, 134315, 34173, 22170, 111661, 126976, 126970, 55796, 1021, 59679, 62910, 67229,
    87179, 61186, 63113, 122812, 30140, 40467, 15601, 125941, 85875, 129571, 130159, 51612, 42104,
    90928, 178333, 68147, 87779, 71560, 20095, 124188, 67822, 47213, 188920, 91650, 122848,
    109171, 20127, 125657, 129562, 190618, 46692, 24012, 41031, 73289, 9140, 32108, 95784, 81536,
    30219, 155632, 47099, 49943, 98433, 174083, 104018, 141961, 24057, 49659, 40412, 114046,
    40072, 61991, 86544, 7917, 150397, 67971, 120120, 2549, 143767, 22336, 60048, 8521, 122940,
    15800, 24028, 8016, 125875, 51809, 71760, 141938, 55591, 41962, 90684, 61551, 63784, 69389,
    51494, 51513, 145083, 134555, 73084, 8205, 211976, 206359, 24092, 192580, 203146, 21200,
    62248, 106907, 159986, 88518, 188856, 127562, 62581, 28254, 10713, 216640, 166224, 10735,
    182188, 116813, 33040, 209309, 179655, 77576, 132805, 160243, 118355, 74613, 79708, 58309,
    176900, 129756, 60321, 28748, 196095, 44178, 62597, 208811, 206815, 86956, 123674, 146961,
    143972, 79718, 138689, 175196, 184236, 215741, 173071, 188653, 50745, 115444, 75717]
private theorem eq17 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [5508, 17090, 49184, 46023, 21957, 22424, 17133, 49238, 5546, 50326, 55663, 32483, 65889,
    134999, 76542, 29860, 301, 53366, 122777, 6703, 329, 51036, 38940, 49690, 21626, 49500,
    101412, 86497, 21615, 67636, 129882, 46364, 6524, 24209, 39056, 18031, 145767, 25945, 105192,
    6815, 192183, 32794, 103335, 79541, 137579, 50821, 80196, 19550, 51175, 34583, 34777, 72131,
    191275, 97880, 56367, 70845, 85106, 20152, 102119, 137286, 22966, 20733, 176859, 73336, 8571,
    27175, 153319, 136833, 50626, 21689, 42067, 165865, 88304, 183335, 205678, 143898, 190562,
    43980, 177182, 44057, 214537, 86336]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 3, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [5562, 17090, 49184, 21957, 17133, 61769, 49164, 50326, 46051, 25498, 31319, 46096, 134999,
    68666, 34010, 13701, 119514, 80549, 50821, 456, 19600, 63102, 150033, 39056, 67636, 119523,
    25743, 46364, 39373, 19522, 34583, 49690, 148436, 25945, 6524, 86497, 46372, 164823, 22825,
    35790, 19141, 137579, 60172, 31514, 19550, 51175, 54053, 34777, 129882, 191275, 67428, 97878,
    115599, 56195, 40090, 62134, 111804, 119818, 91354, 150904, 22962, 168552, 20733, 30226,
    178484, 86770, 174894, 50626, 64822, 130448, 132403, 189030, 126464, 205678, 156329, 129888,
    138472, 74762, 214537, 187888, 208829, 44621, 173044, 117528]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, 1, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [23503, 21957, 5508, 17151, 5562, 140020, 22424, 19375, 5546, 5585, 86497, 39568, 55716, 32483,
    159358, 25898, 19673, 46372, 50905, 13866, 15520, 18031, 92310, 21626, 20005, 135297, 147780,
    46750, 129882, 145767, 97880, 20152, 102119, 54904, 32794, 153308, 136833, 61808, 19175,
    215255, 71780, 173044, 86467]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 3, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [23503, 5508, 60424, 49164, 5562, 140020, 19375, 13673, 101211, 21521, 50821, 6703, 144161,
    55716, 17726, 119514, 80549, 20005, 60857, 25898, 53435, 113947, 19522, 46372, 135297, 19550,
    68666, 39684, 67636, 129882, 119754, 20733, 54949, 153308, 177412, 185066, 120364, 196225,
    89365, 173044]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, 1, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [13, 49164, 52472, 19382, 18717, 61769, 32677, 23513, 17155, 19522, 46152, 55663, 33735, 60857,
    33852, 5680, 59601, 13932, 61158, 136068, 17346, 19600, 31319, 13660, 187364, 130738, 68666,
    61046, 46202, 31269, 144161, 19550, 25716, 103325, 76891, 467, 60668, 46345, 50387, 119514,
    188758, 80549, 150033, 17521, 55904, 78145, 68768, 1272, 71709, 54357, 34604, 39305, 80680,
    72290, 38917, 54053, 17736, 34680, 59632, 147793, 80642, 39849, 144429, 154529, 148436, 19861,
    26046, 53212, 71821, 97604, 79145, 46283, 59865, 54038, 34777, 50997, 101239, 103764, 52846,
    51114, 59679, 19811, 71560, 7533, 87324, 7161, 63113, 97878, 124720, 103534, 30140, 71721,
    29965, 20005, 20572, 139358, 20095, 125806, 61186, 61399, 95668, 40412, 164823, 131208, 60911,
    26558, 126990, 125955, 72692, 119754, 61260, 21709, 67724, 56373, 56195, 40090, 22718, 53119,
    103928, 61991, 125923, 51306, 125941, 86562, 26320, 53435, 40609, 35790, 56746, 47055, 20733,
    47858, 35959, 27379, 32108, 1909, 143767, 36494, 121900, 30226, 71753, 54949, 59875, 108920,
    50587, 198131, 35267, 40698, 153806, 111804, 150904, 8442, 120120, 168552, 60742, 95752,
    66216, 8488, 22983, 171704, 150413, 35485, 131754, 20850, 24018, 87069, 71393, 41289, 57175,
    166645, 57401, 54941, 106014, 51817, 2098, 90975, 47520, 86770, 31105, 81700, 71760, 2876,
    79474, 126169, 153954, 3230, 141938, 126124, 90684, 101888, 174894, 130277, 98461, 103890,
    120144, 68147, 60172, 9450, 125891, 34813, 165649, 105671, 61488, 53031, 69249, 128485, 80320,
    126154, 120985, 119987, 127425, 87724, 60105, 73901, 63748, 153613, 61551, 42010, 42222,
    141961, 188940, 134555, 80061, 54434, 79595, 30419, 176082, 86246, 86256, 30456, 40959,
    203850, 145098, 211920, 87874, 193460, 171247, 163186, 60214, 22219, 145144, 156013, 146237,
    197204, 106177, 163284, 27642, 159826, 122053, 120176, 95917, 149719, 127266, 203933, 177412,
    99179, 126288, 128541, 27724, 55122, 178557, 137867, 142254, 123121, 222706, 207447, 10055,
    82968, 211886, 211976, 64822, 212621, 215659, 207869, 156129, 91871, 212338, 88373, 126448,
    126464, 212363, 177559, 176610, 146565, 207224, 106948, 36791, 181463, 159986, 212999, 28098,
    138310, 148791, 187111, 62581, 166199, 109617, 197396, 80846, 200759, 188368, 43622, 10713,
    176233, 135998, 136468, 43686, 175856, 93787, 213047, 93826, 160228, 4498, 33386, 126627,
    207015, 88829, 215346, 185265, 80984, 91108, 182300, 215884, 86378, 206815, 146961, 187888,
    152221, 107586, 133205, 123724, 197756, 30977, 120448, 143044, 182401, 129077, 121946, 89223,
    77682, 123738, 138722, 179945, 214042, 215716, 184226, 92059, 215741, 107805, 94494, 188750,
    90744, 165995, 107860, 188653, 19305, 168760, 58901, 171916, 175318, 86978, 110279, 144319]
private theorem eq22 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -1, 2) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [17090, 33674, 50291, 17133, 46012, 38723, 30731, 23804, 92209, 49168, 62536, 150007, 5620,
    134999, 50361, 5664, 50326, 25473, 31262, 155, 153735, 13915, 53185, 32517, 17426, 46051,
    50821, 22101, 124986, 19424, 55884, 51093, 34610, 31579, 120843, 144185, 111423, 13792, 39108,
    70824, 49690, 31983, 63148, 31072, 35023, 38972, 67636, 39556, 39166, 111559, 39743, 50447,
    111506, 1093, 56191, 13990, 34010, 31942, 62559, 54523, 49743, 67822, 68519, 76542, 62910,
    155028, 191275, 6486, 67428, 161790, 76689, 51206, 126970, 62134, 79314, 35808, 56704, 22962,
    19141, 25531, 34718, 63102, 155383, 52525, 50553, 7688, 128398, 102119, 92411, 7917, 35365,
    20659, 57076, 67076, 8571, 63992, 77415, 30349, 86224, 42227, 55796, 47167, 21978, 47690,
    50424, 167853, 40072, 49804, 147950, 120078, 57322, 49612, 56821, 60048, 8557, 126057, 93080,
    162610, 41863, 174839, 176814, 15325, 190698, 31889, 56938, 128179, 114711, 77472, 111284,
    221622, 206216, 95902, 61839, 186419, 203070, 130448, 197341, 33349, 116532, 62215, 215793,
    36689, 112621, 186823, 215816, 88499, 43596, 176750, 28271, 167065, 127162, 58102, 33040,
    209309, 135463, 180171, 52166, 211726, 196095, 142883, 62597, 11723, 196225, 32563, 215191,
    37748, 37810, 45130, 129290]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -1, 4) (1, 1, 0) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [49184, 21957, 50275, 17107, 5553, 134775, 46218, 32483, 59581, 31501, 113761, 153250, 22116,
    25861, 39622, 72225, 14220, 46932, 51036, 38896, 46495, 39215, 6524, 54385, 56431, 105310,
    8708, 31514, 13750, 13700, 76514, 164683, 81864, 158036, 114046, 98551, 51612, 86209, 178129,
    115960, 150800, 32974, 150676, 60928, 48320, 106926, 215982, 88590, 90381, 165945, 223325,
    85590, 123935, 16744, 84351]
private theorem eq24 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (7, -1, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [5496]
private theorem eq25 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (7, -3, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [49184, 21957, 50275, 17107, 25498, 134775, 46218, 25413, 31501, 1021, 14329, 17237, 19637,
    166021, 23990, 72225, 114046, 31514, 13750, 13833, 13701, 19830, 25779, 14220, 6524, 56431,
    22336, 8708, 73777, 5738, 38896, 164683, 46495, 122787, 81864, 23644, 47213, 109171, 15601,
    51612, 86209, 2001, 60518, 150676, 60928, 88304, 48320, 106926, 188856, 178859, 123935]
private theorem eq26 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (5, -1, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [49184, 50275, 25498, 17107, 134775, 46096, 22087, 25413, 23743, 17336, 31501, 46267, 50304,
    29871, 30777, 23538, 61215, 1281, 61150, 72125, 952, 1021, 38985, 153250, 166021, 70940, 5611,
    46384, 19830, 21629, 113761, 171063, 63277, 14597, 15601, 150800, 13701, 70926, 22116, 122787,
    158036, 47213, 36355, 18166, 69292, 24079, 60928, 118285, 114409, 216412, 74226, 158836,
    124361, 58783, 84351]
private theorem eq27 : m23 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (5, -3, 8) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [17090, 33674, 31500, 50291, 49172, 25498, 17326, 30777, 25473, 13873, 22087, 5611, 134999,
    23743, 25413, 155, 68509, 50326, 53185, 153735, 90049, 32517, 65878, 17336, 76514, 50304,
    61215, 46267, 60688, 17426, 59849, 33275, 29871, 51093, 54523, 31065, 38972, 60556, 72125,
    166359, 38985, 61093, 46051, 19424, 46384, 18938, 49690, 111423, 122787, 149949, 34610,
    113761, 5953, 124986, 61073, 6846, 31820, 6486, 67428, 13792, 97563, 35023, 61150, 39259,
    13990, 22751, 81864, 50447, 59708, 19561, 62036, 952, 70824, 71391, 55824, 141198, 158036,
    31983, 34175, 68519, 25531, 70926, 61320, 62906, 1281, 111458, 21629, 23644, 101378, 141788,
    50553, 51206, 17789, 22962, 66330, 19141, 76542, 80276, 111506, 22116, 56191, 155028, 25743,
    87179, 23628, 171063, 39743, 130979, 47213, 94833, 21736, 98551, 195811, 178333, 35808, 92411,
    120078, 109245, 61906, 66317, 49612, 68959, 63522, 15325, 69292, 8130, 56938, 73581, 55802,
    49659, 31072, 1093, 47694, 50424, 60687, 191275, 161790, 70940, 7211, 63277, 78183, 98068,
    124615, 36355, 53464, 147950, 18166, 47075, 57076, 113907, 60048, 60620, 8557, 24669, 41829,
    93080, 64034, 63602, 36216, 9254, 115698, 150800, 186658, 47905, 56956, 104727, 42227, 22205,
    137451, 24079, 219796, 158985, 223174, 64761, 211186, 53075, 62215, 114409, 36689, 216412,
    112621, 156262, 215816, 60654, 36867, 176750, 167065, 127162, 36968, 58102, 74226, 130489,
    43737, 126613, 43862, 127623, 197458, 142883, 75060, 182314, 165945, 32563, 172741, 77671,
    218390, 37820, 100259, 124414, 205942]
private theorem eq28 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat := [5496]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (7, -5, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [5496]
private theorem eq30 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (7, -7, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [38723, 60424, 21521, 334, 153165, 31468, 46012, 46096, 130829, 92209, 144185, 34718, 21658,
    39166, 22101, 34361, 111559, 27103, 86224, 50821, 13915, 47163, 23538, 3025, 7688, 122275,
    73224, 71629, 57322, 73308, 126214, 216229, 33040, 37742, 215191, 136371]
private theorem eq31 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (5, -5, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [23503, 21521, 153165, 17151, 334, 31468, 60424, 92209, 32483, 67771, 130829, 21658, 91650,
    46096, 22101, 111434, 71530, 20067, 71507, 150397, 85925, 27103, 73308, 35449, 37742]
private theorem eq32 : m28 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (5, -7, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [60424, 50275, 140020, 33674, 31501, 17107, 30731, 49168, 5620, 92209, 25498, 23804, 150007,
    18804, 25413, 13750, 32517, 23743, 13833, 90049, 13915, 30777, 25430, 5738, 279, 6317, 25473,
    70926, 198860, 90528, 54806, 130829, 23990, 1021, 120843, 72055, 13990, 39152, 19830, 25779,
    119080, 110337, 171063, 5910, 130228, 13701, 29926, 56191, 19622, 122787, 39834, 47213, 51206,
    90928, 49659, 952, 25743, 134315, 188920, 63277, 91650, 90488, 178333, 34718, 47163, 49668,
    95271, 87179, 70940, 40037, 109171, 22825, 15601, 7688, 20337, 155632, 47694, 46495, 62910,
    50424, 63244, 59915, 78183, 125502, 86630, 40712, 150397, 119818, 120078, 128131, 82206,
    47075, 57076, 49612, 122940, 119894, 73352, 119946, 42207, 41935, 69292, 22522, 188312, 49903,
    47099, 127440, 56938, 73581, 114711, 57251, 52874, 118133, 57543, 57674, 191362, 219207,
    83003, 127059, 127110, 62215, 10516, 91471, 106856, 78992, 61674, 151522, 107031, 127562,
    91926, 167065, 127360, 158836, 96031, 180171, 52148, 211726, 33090, 11100, 58400, 21358,
    79718, 96498, 145352, 117528, 124414, 133678, 200840, 200251]
private theorem eq33 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [50291, 5562, 21521, 46012, 76456, 101211, 153735, 50326, 68519, 5750, 72225, 50821, 19566,
    50304, 111559, 17237, 67636, 22622, 13792, 17426, 19424, 134999, 38955, 70824, 111423, 155,
    31072, 54523, 46372, 50447, 39373, 86544, 127020, 168861, 55796, 59849, 5884, 49690, 14329,
    67428, 167853, 161790, 2400, 62134, 79314, 24012, 56704, 174644, 137607, 147950, 22962, 8571,
    126057, 15800, 30335, 41356, 60928, 55240, 36689, 209309, 135463, 186482, 196095, 185535,
    53941, 143972, 37810, 58783]
private theorem eq34 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -1, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [50291, 21521, 46012, 46267, 5611, 126901, 111442, 126869, 62036, 17336, 68519, 61150, 166021,
    153735, 21629, 72225, 19424, 70824, 61073, 34610, 17426, 59849, 111423, 111559, 35808, 50326,
    46384, 50304, 80276, 23538, 50929, 60558, 191275, 23644, 54523, 32851, 17789, 126995, 92411,
    127020, 168861, 68959, 134999, 76542, 31579, 31072, 35023, 49690, 81864, 67428, 23628, 167853,
    34175, 50447, 14597, 122275, 73224, 147950, 22966, 8557, 15325, 145640, 8708, 127039, 64790,
    216412, 112621, 127162, 132635, 58102, 74226, 209309, 135463, 218390, 37810, 58783]
private theorem eq35 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -3, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [23503, 19375, 30719, 5562, 76456, 13673, 126901, 46012, 21521, 153735, 19424, 5750, 119539,
    103948, 135297, 13866, 61150, 130916, 46372, 50447, 86544, 7345, 168861, 17726, 31579, 80276,
    67636, 621, 39645, 158699, 26051, 207585, 15800, 125049, 165444, 85256, 120364, 196095,
    110989, 31420, 58783]
private theorem eq36 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -1, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [21521, 30719, 38740, 17151, 5562, 55644, 65878, 126869, 111442, 126901, 61150, 84968, 62036,
    334, 25675, 114785, 122777, 13792, 55716, 19566, 111423, 119539, 33425, 35808, 50304, 59841,
    67771, 60558, 72225, 174830, 32851, 17789, 126995, 86544, 103948, 127020, 168861, 68959,
    165444, 17726, 14928, 5884, 39645, 120849, 46372, 126924, 79314, 22966, 186708, 15800, 136498,
    125049, 119696, 196822, 30386, 85256, 28209, 167053, 85804, 99786, 120364, 110989, 31420,
    37810]
private theorem eq37 : m33 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -3, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21521, 60424, 50275, 140020, 31500, 33674, 17151, 5611, 92209, 25498, 38740, 13873, 18804,
    25413, 17326, 55644, 30777, 53185, 23743, 334, 126901, 31468, 25473, 65878, 90049, 126869,
    46267, 17336, 111442, 279, 60688, 50304, 13990, 130829, 153181, 13792, 84968, 46384, 70824,
    71507, 21658, 59841, 111458, 39259, 61073, 39152, 111423, 122791, 19438, 13701, 19830, 95659,
    23644, 6046, 62036, 47163, 61150, 39834, 119539, 198860, 119080, 34610, 113761, 95271, 60558,
    71391, 26004, 72225, 91650, 51206, 126924, 17789, 49659, 70926, 23538, 67771, 25743, 81864,
    23628, 158036, 53015, 34175, 174830, 56338, 63277, 32851, 15601, 3025, 126995, 90488, 35808,
    150516, 128131, 68959, 63522, 9254, 145640, 196822, 82429, 66585, 27515, 60687, 26051, 67701,
    135205, 2427, 215223, 40512, 122275, 150397, 119818, 73224, 22966, 120078, 85925, 127020,
    47075, 57078, 71629, 73308, 35449, 8557, 119946, 63602, 71420, 8708, 69292, 131284, 56938,
    3268, 115316, 32231, 104727, 22205, 137451, 118133, 24079, 57543, 57674, 205201, 189859,
    64761, 42935, 62215, 216412, 112621, 106856, 151487, 176736, 91926, 167053, 116754, 58102,
    158836, 126613, 160222, 211726, 99786, 127623, 37448, 21358, 186970, 58571, 32563, 172741,
    218390, 37820, 58783, 167476, 113154]
private theorem eq38 : m22 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [50291, 49172, 155, 17426, 68509, 153735, 134999, 72125, 124986, 144185, 50447, 25430, 68519,
    5738, 76542, 46447, 55802, 87179, 66317, 50326, 13915, 31072, 35023, 50424, 38985, 56191,
    49690, 54523, 14597, 98551, 7688, 178333, 92411, 147950, 15325, 73581, 219207, 83003, 127360,
    182314, 96498, 124414, 205942]
private theorem eq39 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -5, 8) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [23503, 49172, 153165, 50291, 155, 17426, 111434, 126837, 153735, 141198, 76542, 55802, 87179,
    120851, 103791, 61906, 66317, 46447, 34500, 31072, 18938, 50424, 38985, 191275, 31820, 101378,
    94833, 86194, 14711, 15325, 111268, 135198, 58400, 100259, 124414, 205942]
private theorem eq40 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -7, 8) (1, 1, 0) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [54020, 5562, 17107, 49172, 17426, 30719, 5910, 23990, 122777, 31962, 13915, 5738, 29928, 87179,
    39645, 6499, 46372, 90037, 13866, 14928, 35023, 50424, 120849, 86544, 7688, 8693, 111268,
    85256, 127238, 83003, 107031, 28209, 180171, 58400, 31420, 96498, 124414]
private theorem eq41 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -5, 8) (1, 1, 0) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [23503, 134830, 5562, 18783, 23804, 17091, 153165, 49172, 111434, 31909, 131073, 33974, 31962,
    29928, 55802, 5994, 33535, 14249, 38985, 62976, 54589, 31820, 120851, 90037, 7359, 14711,
    103791, 66317, 135735, 135198, 31420]
private theorem eq42 : m38 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -7, 8) (1, 1, 0) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [52472, 5508, 5546, 17151, 49168, 19375, 31501, 5562, 167, 50804, 53189, 17258, 18804, 76456,
    22087, 17423, 71963, 5738, 5750, 50821, 33940, 17296, 279, 19600, 121240, 22569, 17726, 5680,
    19566, 13660, 6047, 19811, 62402, 51196, 18862, 1021, 18031, 46750, 14150, 5829, 49668, 5945,
    95473, 25898, 54357, 154529, 19840, 137031, 19804, 61928, 621, 19673, 71521, 31603, 115485,
    72055, 103735, 6585, 137042, 122777, 22330, 86601, 127882, 21641, 14219, 62566, 19903, 46372,
    31962, 23980, 145767, 39259, 52901, 32645, 76775, 19861, 25278, 168459, 46556, 71391, 14312,
    39152, 80498, 17566, 167891, 87179, 134315, 50447, 22170, 72131, 91214, 101320, 14384, 14137,
    21976, 63244, 165355, 96785, 62090, 85871, 86572, 122841, 85875, 129995, 14701, 141808, 42104,
    20556, 155476, 61397, 95668, 91650, 71725, 15590, 140738, 145992, 7314, 2459, 91535, 198025,
    135297, 36348, 178530, 19001, 7855, 27085, 122848, 8319, 199060, 167714, 26438, 63214, 35267,
    8413, 20698, 36459, 174854, 176859, 15800, 64072, 79452, 124638, 85256, 32551, 36250, 8953,
    20102, 14577, 162969, 57298, 66063, 111775, 176121, 137607, 22966, 113979, 85925, 47075,
    27414, 150610, 95784, 22336, 153287, 8521, 119688, 30219, 122950, 15837, 24028, 63627, 77115,
    71774, 86238, 68082, 22522, 49901, 90684, 8855, 15448, 67351, 61808, 90838, 40909, 17692,
    35706, 92608, 7550, 15615, 136167, 82051, 20629, 87632, 8450, 9140, 57076, 41138, 122940,
    72930, 140807, 8016, 119946, 87577, 101830, 67282, 71753, 82298, 104818, 179493, 41380,
    153308, 73867, 102471, 67335, 150718, 22201, 176082, 19175, 20127, 62165, 9177, 186658, 26905,
    15415, 79541, 96578, 86246, 86270, 123017, 197181, 123024, 172031, 123049, 82675, 149663,
    96442, 177374, 203894, 61839, 196943, 146151, 82783, 22223, 9814, 145490, 69623, 208513, 9856,
    123104, 57659, 106177, 221025, 42481, 121004, 95917, 121427, 215245, 203046, 192437, 177489,
    123129, 122325, 10066, 82984, 192468, 161965, 30509, 215314, 122714, 42875, 99460, 215255,
    194527, 21162, 99665, 3845, 198282, 206123, 123328, 156264, 83186, 55290, 112676, 188356,
    217662, 28257, 200759, 165742, 85804, 125521, 205294, 143904, 179655, 160167, 10901, 88716,
    186540, 195185, 107060, 88751, 132863, 117061, 54329, 171340, 103480, 123530, 172613, 16426,
    77628, 216208, 123596, 158850, 79708, 158951, 129756, 123619, 60321, 196094, 91104, 177749,
    92180, 123660, 123674, 28760, 75149, 123711, 107538, 220024, 196225, 209703, 172741, 194052,
    123736, 109821, 23200, 184236, 92057, 86391, 123760, 53956, 185648, 188532, 221974, 130673,
    123853, 130195, 28982, 18521, 44855, 58845, 16639, 18586, 143162, 129233, 89445, 123935,
    79790, 138839, 138871, 171413, 80153, 89557, 12473, 202775, 89587, 107972, 12495, 81105,
    79821, 144650, 207319, 182749, 170372, 127637, 23290, 123990, 202217, 121606, 21456, 222492,
    124047, 110073, 124057, 21497, 182839, 52381, 30609, 143470, 154168, 218241, 218492, 84682,
    29408, 129840, 210934, 118709, 205469, 195340, 174732, 200113, 195121, 173805, 70593, 121705,
    195371, 171506, 203454, 199678, 214440, 113707, 33518, 216300, 124128]
private theorem eq43 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 1, 2) (1, 1, 0) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [13, 46012, 18717, 25149, 50275, 153149, 158139, 21957, 22424, 46023, 19382, 17206, 155, 55760,
    19523, 23804, 30731, 92209, 76661, 76507, 86540, 13915, 21913, 33876, 130228, 39568, 667,
    62766, 90779, 108974, 80212, 34604, 144185, 25779, 119080, 6921, 242, 5707, 51114, 54369,
    162235, 81900, 19914, 121751, 17350, 329, 46495, 6125, 148471, 91584, 86497, 49298, 31342,
    17377, 129882, 6562, 72040, 6524, 87420, 24515, 34682, 19637, 25716, 92310, 23990, 22499,
    103383, 20538, 90928, 7036, 111854, 15888, 153351, 19948, 5910, 62694, 61186, 97880, 111661,
    21731, 161804, 8998, 85106, 79194, 166612, 153880, 20265, 54904, 7999, 124736, 127739, 8831,
    57204, 134542, 3306, 147780, 20526, 26214, 112162, 9519, 153806, 82160, 2549, 49612, 3129,
    61488, 186708, 73755, 162610, 73019, 47571, 73581, 136833, 155700, 2914, 97842, 77154, 42067,
    54502, 120214, 99645, 71780, 60259, 169387, 10249, 57792, 154429, 73975, 186770, 215598,
    159986, 83276, 213229, 93655, 74179, 203336, 216640, 169755, 83606, 80071, 83670, 105006,
    158932, 185473, 24860, 4865, 194700, 80948, 89032, 86336, 11737, 44412, 83877, 139592, 190315,
    214069, 215741, 209641, 96125, 91158, 30560]
private theorem eq44 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 3, 4) (1, 1, 0) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [38719, 55436, 81765, 50905, 31579, 17105, 68657, 29860, 72363, 49641, 159358, 46185, 32514,
    34727, 72111, 78861, 130979, 81213, 13750, 119569, 86618, 71934, 19541, 13979, 19622, 80181,
    24358, 51349, 63862, 50853, 46070, 71709, 97380, 22608, 21626, 71813, 79144, 111920, 202941,
    51722, 23835, 125869, 35485, 179388, 86777, 131801, 26946, 52928, 24133, 88304, 180491,
    205746, 58063, 91066, 195681, 197458, 90381, 75520, 16657, 86442, 86467]
private theorem eq45 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 7, 8) (1, 1, 0) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [5570, 25496, 13763, 136420, 60424, 50905, 25430, 159358, 130979, 17107, 150007, 31579, 62910,
    13750, 50853, 53212, 72111, 119569, 59688, 7287, 46070, 71934, 97585, 60668, 19830, 24358,
    63862, 71709, 111458, 97364, 97380, 22622, 21626, 71813, 191959, 124188, 51349, 23835, 125869,
    47528, 73428, 155622, 174083, 26946, 42021, 215534, 177015, 99986, 197458, 147048, 16657,
    86467]
private theorem eq46 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 5, 8) (1, 1, 0) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [17082, 38728, 46119, 13763, 55436, 136420, 72363, 49223, 50905, 68657, 130979, 60424, 159358,
    78861, 18743, 150007, 46070, 71934, 5814, 34727, 125619, 7287, 62011, 207645, 80181, 22608,
    21626, 54185, 84985, 13979, 71709, 97364, 97380, 24358, 119569, 79144, 51349, 63905, 23835,
    27443, 86777, 52928, 24133, 106685, 83212, 202883, 91095, 147048, 85613, 75520, 86467, 84254]
private theorem eq47 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 7, 8) (1, 1, 0) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 20 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [5570, 25496, 55436, 13763, 18783, 118834, 136420, 60424, 101332, 50904, 25430, 5814, 150007,
    68657, 120849, 13750, 18743, 34727, 62910, 207645, 21626, 125619, 62011, 19541, 26281, 215547,
    71701, 111458, 97364, 24358, 22608, 119568, 6784, 76905, 169019, 63905, 26704, 27443, 8579,
    47520, 102337, 92960, 10698, 202883, 11782, 158963, 86467]
private theorem eq48 : m44 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 5, 8) (1, 1, 0) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [13, 23503, 50275, 153149, 46012, 18717, 23513, 60424, 25496, 46152, 17107, 30731, 23804,
    150007, 92209, 103361, 155, 13915, 136420, 13750, 55744, 21913, 55776, 76661, 51046, 31969,
    111458, 25779, 23990, 67909, 62910, 34682, 19637, 54369, 86536, 13701, 76507, 19830, 39645,
    20095, 111661, 86544, 20005, 71701, 34604, 19622, 191959, 46788, 124188, 61186, 60601, 7688,
    90928, 32874, 50569, 24012, 92907, 125875, 20949, 97585, 5884, 50424, 53150, 7345, 125488,
    153880, 20265, 63862, 153806, 8488, 49612, 112260, 73755, 18196, 125049, 30859, 128493, 55591,
    15869, 47571, 77467, 3306, 191362, 215534, 42978, 219174, 24092, 77660, 4903, 191082, 220521,
    215741, 147297, 75557, 125184, 173044, 16657, 75717, 107965]
private theorem eq49 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 1, 4) (1, 1, 0) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [21957, 5620, 158139, 55760, 22101, 25473, 129882, 32517, 90779, 81900, 39568, 22424, 60668,
    206489, 114799, 71813, 215547, 33876, 5910, 1131, 92310, 171924, 162235, 86497, 19914, 20144,
    153351, 329, 159358, 80680, 130829, 22622, 50997, 63113, 97878, 59688, 166612, 7999, 124736,
    125869, 90660, 174083, 154635, 128976, 206815, 44412, 58807, 86467]
private theorem eq50 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 3, 8) (1, 1, 0) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [21521, 33666, 140020, 30719, 18783, 19522, 154593, 60668, 114799, 39568, 121783, 144161, 53435,
    40968, 25473, 80680, 95245, 119508, 71813, 104018, 30777, 126901, 130829, 92310, 22622,
    120849, 7161, 63113, 1784, 119754, 165649, 35485, 54941, 119696, 174083, 90706, 51240, 111601,
    154635, 120396, 206815, 32329, 91158]
private theorem eq51 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, 1, 8) (1, 1, 0) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [18783, 19523, 50904, 25149, 90779, 5814, 313, 329, 81666, 119508, 81900, 215547, 61863, 18743,
    120912, 95659, 14261, 120849, 39568, 22424, 134226, 31342, 130829, 92310, 22622, 23628, 51114,
    162235, 14361, 20144, 8831, 14969, 62109, 166612, 7999, 124736, 27443, 8579, 122298, 98952,
    8208, 10249, 21276, 120396, 83861, 11782, 44412, 217909, 96125, 91158]
private theorem eq52 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 3, 8) (1, 1, 0) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 20 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [21521, 140020, 30719, 19522, 18783, 126837, 55678, 154593, 60668, 96067, 49681, 524, 119508,
    50904, 313, 81666, 90779, 144107, 62959, 130829, 92310, 14361, 158699, 53435, 40968, 122656,
    104018, 30777, 23743, 134226, 23628, 120849, 119754, 8579, 105726, 122298, 98952, 21276,
    120396, 206815, 217909, 58807]
private theorem eq53 : m49 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 1, 8) (1, 1, 0) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [13, 46012, 25149, 5570, 60424, 38728, 5532, 19382, 22424, 46119, 46023, 19523, 150007, 18783,
    21913, 92209, 13763, 30731, 5772, 101332, 38740, 50904, 18743, 61863, 13750, 13866, 13915,
    76661, 260, 81666, 134254, 242, 76507, 84985, 68657, 147822, 39568, 5776, 81900, 62766, 32802,
    19461, 49298, 17377, 14261, 108974, 162235, 345, 329, 926, 24358, 119568, 35153, 33876,
    121751, 31342, 13936, 34727, 54213, 6562, 90881, 6125, 313, 19637, 49681, 467, 94647, 6314,
    18083, 20538, 46893, 153880, 20265, 5814, 19948, 21658, 535, 207645, 6476, 14361, 110780,
    62109, 79194, 40968, 169019, 114141, 82160, 82080, 7999, 124736, 127739, 8579, 73755, 159620,
    102337, 8831, 153351, 136100, 97364, 97603, 6784, 103383, 127746, 135133, 7036, 7345, 153806,
    7929, 7973, 158407, 54906, 20735, 9129, 181730, 27443, 3129, 25337, 186708, 73368, 47520,
    106020, 20894, 20949, 8778, 15888, 153342, 98952, 68141, 2227, 21689, 42241, 216685, 21039,
    21071, 145154, 22224, 73975, 74025, 10698, 207499, 10895, 123542, 202883, 28732, 120386,
    91095, 11782, 44412, 158963, 183159, 164018, 129142, 58910, 30560, 123913, 37953, 5437]
private theorem eq54 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 3, 4) (1, 1, 0) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [153149, 25496, 158139, 30718, 55436, 21957, 76552, 23804, 17082, 34397, 34682, 49223, 5707,
    7287, 155672, 25779, 17482, 23990, 15039, 155051, 52928, 78485, 46070, 84969, 153714, 80181,
    195213, 81788, 91584, 56993, 90928, 166612, 62011, 49847, 49612, 23835, 111854, 181650, 77154,
    54502, 57792, 106685, 11189, 125700, 4865, 86336, 83877, 37693, 206845, 214069, 85613, 215741,
    75520, 125184, 207553]
private theorem eq55 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, 7, 8) (1, 1, 0) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [23503, 18717, 17160, 25496, 153149, 136420, 23804, 17107, 34682, 21957, 25561, 5706, 86536,
    23990, 29820, 25779, 17482, 175555, 91584, 60601, 90928, 24012, 15233, 49612, 3306, 86336,
    215741, 125184, 96125]
private theorem eq56 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, 5, 8) (1, 1, 0) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [21530, 17160, 25496, 76552, 30718, 47176, 17082, 5590, 21957, 25561, 5706, 195213, 51552,
    91584, 15039, 56993, 78485, 218, 29820, 153714, 46404, 80181, 17482, 51115, 26281, 20176,
    32055, 49847, 112162, 122275, 15233, 9116, 19131, 73408, 8672, 52928, 181650, 9676, 48642,
    86336, 37693, 206845, 85613, 75520, 12309, 207553]
private theorem eq57 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, 7, 8) (1, 1, 0) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 20 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [23503, 17160, 25496, 5631, 55678, 13562, 30718, 23804, 76552, 47176, 17107, 5590, 49634, 31319,
    46190, 5706, 31626, 25561, 51115, 130984, 15039, 56993, 145011, 20176, 22384, 29820, 153714,
    524, 17482, 195806, 175555, 97579, 14969, 32055, 15233, 19131, 8672, 120144, 9676, 37693,
    206845, 85613, 215741]
private theorem eq58 : m54 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, 5, 8) (1, 1, 0) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 20 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [23503, 17160, 21521, 60424, 17107, 19378, 23513, 22424, 5637, 49634, 17274, 55678, 19523,
    23804, 25496, 150007, 18783, 154593, 92209, 50904, 136420, 218, 90049, 61048, 29798, 5772,
    90779, 61863, 18743, 55716, 13866, 134254, 144161, 33844, 86536, 67909, 124165, 6553, 13750,
    81666, 34750, 147822, 49681, 125782, 25561, 853, 6399, 24358, 95659, 60496, 54092, 22656,
    134226, 13701, 46495, 50426, 195806, 175555, 31969, 6198, 76507, 148350, 54209, 119508, 29820,
    313, 926, 23587, 971, 34600, 524, 23628, 120849, 62109, 169019, 136149, 72733, 15114, 26474,
    7098, 113876, 67241, 115666, 119852, 23071, 20949, 98952, 13936, 5814, 62910, 19622, 6677,
    94647, 14361, 14969, 7507, 40968, 145011, 24012, 66257, 23654, 15669, 7141, 9519, 25337,
    148764, 20392, 102363, 153342, 55094, 191924, 20005, 96807, 7345, 125488, 32055, 67207, 20265,
    63446, 7999, 9129, 27395, 27443, 8496, 8557, 8560, 186708, 112260, 8579, 164811, 122298,
    57204, 47646, 136100, 77467, 2908, 2914, 68141, 36289, 8208, 2293, 3014, 195872, 27642,
    120197, 22224, 220166, 102759, 166865, 212363, 21276, 120380, 120396, 89074, 164998, 75089,
    220521, 185627, 133341, 217909, 58807, 58910, 37953, 75717, 216606, 179108, 149930, 23306,
    140625, 192939, 12896, 70395, 173432, 170488, 13163, 16928, 70625, 168788, 127717, 13379,
    70673]
private theorem eq59 : m43 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, 1, 4) (1, 1, 0) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [13, 25149, 18717, 13562, 126837, 46012, 30731, 21913, 13915, 31626, 25779, 76661, 34727, 92310,
    23990, 162235, 153149, 68657, 31342, 14261, 39568, 90928, 20144, 153806, 105726, 30859, 3306,
    10249, 215741, 75557, 96125]
private theorem eq60 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, 3, 8) (1, 1, 0) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 20 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [13, 134830, 13562, 126837, 140020, 30731, 50275, 13915, 31319, 31626, 25779, 90528, 235, 76661,
    14496, 111423, 119539, 53435, 15645, 23743, 90928, 53452, 153806]
private theorem eq61 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, 1, 8) (1, 1, 0) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 20 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [13, 25149, 13562, 46119, 5590, 126837, 30718, 5532, 38728, 30731, 13915, 31319, 47176, 31626,
    19461, 84985, 31342, 17377, 14496, 166021, 111423, 130984, 20176, 114141, 23743, 30737, 14261,
    81900, 110780, 158407, 91095, 16703]
private theorem eq62 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, 3, 8) (1, 1, 0) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 20 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [134830, 13568, 17091, 140020, 13595, 13562, 38728, 5532, 130514, 30718, 50275, 121, 13890,
    31319, 31626, 46119, 14500, 111423, 137150, 23743, 31342, 97437, 9493, 67860, 95314, 140114,
    57399, 120987, 175906]
private theorem eq63 : m59 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, 1, 8) (1, 1, 0) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 20 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [23503, 21521, 17107, 30719, 19378, 50275, 23513, 13595, 161527, 17151, 140020, 23804, 78,
    18783, 19522, 97, 18804, 17423, 17274, 23743, 31262, 30777, 29706, 21543, 29820, 50834, 334,
    46202, 90049, 144161, 86536, 13701, 134254, 126869, 154593, 134747, 130141, 19830, 6259,
    23990, 207642, 111458, 108875, 60668, 97437, 524, 119514, 33844, 62847, 54209, 119491, 29928,
    71709, 95245, 119523, 49659, 70926, 13936, 97585, 54092, 19673, 23788, 131008, 55716, 17736,
    195806, 144429, 90528, 26046, 29882, 158699, 26051, 54053, 119539, 23628, 120849, 31962,
    61150, 50929, 130829, 31820, 6499, 119568, 39645, 29948, 22757, 40968, 119754, 145011, 63013,
    68739, 131171, 42104, 97005, 57044, 120044, 135297, 23654, 66176, 66147, 30140, 15560, 56373,
    77236, 67860, 26436, 19001, 27040, 137150, 78004, 177217, 67241, 119669, 119852, 23071,
    123003, 153289, 85137, 87069, 119696, 82446, 31151, 18280, 8796, 105771, 86544, 7706, 23943,
    7098, 77291, 15199, 51749, 50602, 119690, 119894, 36500, 119910, 53562, 30266, 20357, 148764,
    57399, 106014, 119980, 186737, 64169, 155854, 60107, 101953, 50522, 8855, 166595, 30386,
    174910, 87758, 30412, 59677, 15573, 92829, 7718, 111998, 20300, 63446, 20718, 20735, 73289,
    57078, 32108, 186708, 36114, 125079, 166085, 119950, 119952, 125049, 129965, 82290, 42178,
    77115, 31105, 120987, 131284, 141938, 26905, 41519, 98397, 85256, 90706, 47646, 77467, 17692,
    155870, 86270, 166715, 53639, 118133, 120175, 157630, 57674, 27642, 120176, 120197, 127266,
    71106, 189855, 31178, 218125, 201008, 209167, 120284, 166834, 132288, 202361, 71302, 166865,
    146510, 138139, 106606, 199265, 195987, 202526, 212363, 88423, 120364, 120380, 120410, 75089,
    120422, 120447, 86378, 86956, 196569, 155327, 152185, 154086, 183159, 167409, 196225, 120448,
    32329, 83983, 143044, 138706, 120486, 178955, 138743, 191099, 109821, 5165, 23200, 96498,
    188592, 107795, 164213, 147297, 58827, 218073, 147359, 207307, 18550, 107860, 190366, 22287,
    16683, 84206, 209641, 84222, 133612, 91301, 129222, 143162, 123913, 181327, 141002, 182695,
    200840, 80145, 45160, 143242, 202217, 84606, 179210, 59239, 133862, 70335, 185762, 121518,
    192939, 29342, 206183, 120691, 16853, 120707, 118709, 13004, 49009, 126784, 124090, 207803,
    183287, 215121, 182875, 108523, 120767, 157298, 215153, 70601, 120773]
private theorem eq64 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -1, 2) (1, 1, 0) c64 =
  m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [60424, 49168, 33666, 5562, 52472, 30731, 50804, 198, 126901, 92209, 94626, 55776, 25473, 13750,
    359, 25496, 55744, 13915, 68666, 31269, 19769, 65918, 19600, 25779, 68640, 19622, 139307,
    39858, 6801, 13866, 19566, 50426, 67668, 39834, 85013, 279, 59601, 17726, 19811, 47171, 621,
    38896, 54357, 122217, 50997, 19903, 46372, 121783, 71560, 67771, 136999, 20095, 40412, 178179,
    53435, 20005, 63352, 111775, 25344, 32530, 47163, 154529, 61186, 109171, 90488, 7688, 119734,
    17818, 26475, 15699, 95752, 122298, 90223, 61812, 82489, 1131, 62090, 92803, 90928, 40536,
    7345, 153880, 104683, 119585, 113876, 36459, 47075, 112230, 27379, 95314, 1909, 3118, 122940,
    41236, 136498, 186679, 26830, 175613, 20392, 18233, 54967, 68082, 41962, 90684, 50620, 67333,
    41553, 24769, 103890, 188940, 40921, 218308, 203034, 57610, 215245, 169256, 106295, 66732,
    126380, 215255, 217150, 208582, 11749, 206815, 222049, 89155, 110989, 84073, 184236, 188729,
    147335, 18521, 171635, 75662, 75717, 108081, 108103, 121484, 122537, 190449, 127679, 59263,
    164432, 164457, 193134, 76103, 154168, 218492, 206914, 184660, 152772, 89869, 122559, 173432,
    45653, 103624, 122560, 45751, 175485]
private theorem eq65 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -1, 4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [13, 18717, 49164, 46012, 31501, 19375, 55678, 76456, 17155, 46152, 5945, 80549, 80680, 72055,
    71963, 5738, 5750, 55796, 34680, 114799, 71821, 97604, 19550, 31579, 14137, 59632, 87179,
    134315, 35959, 35485, 15800, 54941, 27275, 174083, 67351, 111601, 40909, 134555, 152221,
    133205, 215741]
private theorem eq66 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -1, 8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 20 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [13, 18717, 49164, 31500, 19375, 55678, 25413, 55640, 17155, 61046, 61158, 46152, 80549, 31319,
    111423, 65878, 80680, 72055, 101239, 245, 84968, 5738, 14928, 34680, 120843, 71821, 90037,
    168861, 19550, 59632, 60558, 101462, 87179, 134315, 92411, 35959, 174083, 114713, 98952,
    57543, 186970, 133205, 197756, 175318]
private theorem eq67 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -3, 8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 20 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [13, 134830, 31501, 19375, 167, 126837, 55678, 29741, 313, 62566, 46152, 50821, 29798, 5750,
    5945, 50904, 121240, 71963, 5738, 853, 25898, 95473, 18031, 14500, 19844, 144107, 20556,
    122656, 29788, 81666, 6047, 55796, 62402, 14137, 49681, 111423, 87179, 53150, 86217, 92411,
    63905, 15800, 8579, 155622, 15448, 174083, 67351, 27609, 202486, 10103, 198763, 21276, 177749]
private theorem eq68 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -1, 8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 20 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [17091, 134830, 17374, 97343, 19375, 55678, 55640, 29741, 121222, 25413, 50873, 31319, 29788,
    80549, 65878, 245, 29798, 19550, 50339, 121240, 59563, 81666, 71963, 853, 14500, 60558, 19786,
    56083, 313, 61063, 29763, 14928, 95473, 120843, 111423, 19840, 7412, 71393, 62701, 147822,
    59632, 5971, 49681, 144107, 86217, 81252, 20556, 92411, 94781, 76820, 9519, 145035, 35959,
    8579, 120897, 121355, 8016, 157487, 101921, 57412, 114713, 134331, 67351, 63785, 198757,
    21276, 186970, 170921, 210403, 13109]
private theorem eq69 : m65 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -3, 8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 20 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [134830, 17091, 5532, 60424, 31500, 49172, 33666, 50339, 5562, 5611, 55678, 121222, 17374,
    25413, 121238, 55640, 245, 92209, 84968, 55776, 111423, 24252, 46417, 80549, 31319, 25473,
    65878, 19550, 71507, 23744, 46384, 61063, 55802, 120843, 121750, 31269, 55744, 14928, 97399,
    281, 13866, 14500, 555, 46372, 67793, 78145, 859, 62036, 34680, 60558, 136999, 79998, 25496,
    59632, 67771, 30881, 39834, 62995, 50997, 90037, 20005, 7412, 67029, 72839, 217054, 15699,
    35959, 41809, 47163, 46450, 1071, 52846, 71552, 5935, 1131, 49681, 71821, 50989, 2374, 66102,
    7359, 81252, 92411, 178170, 94781, 63352, 71605, 47075, 27379, 71629, 143767, 23040, 63522,
    150413, 120897, 26784, 87576, 9254, 20874, 26816, 9312, 126154, 153954, 114713, 134331,
    153613, 57239, 61812, 218308, 21091, 126380, 198757, 207869, 122442, 21358, 222049, 179853,
    32563, 182401, 172741, 164013, 167476, 108103, 125252, 164457, 198737, 13109, 45751]
private theorem eq70 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -3, 4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [17155, 49164, 38837, 61158, 122147, 113817, 19600, 65918, 52472, 19811, 34339, 67668, 47171,
    56083, 13915, 59601, 80680, 5910, 34777, 19622, 81864, 158036, 178179, 7688, 47055, 95752,
    41248, 82333, 69292, 90684, 41553, 175318, 214967, 173432]
private theorem eq71 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -5, 8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 20 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [17155, 13792, 49164, 38801, 13873, 17943, 46267, 148461, 153165, 61158, 31909, 111434, 113817,
    119182, 34339, 47171, 113761, 39532, 59601, 19481, 38837, 5910, 34777, 14711, 159397, 145035,
    66317, 95752, 140114, 82333, 23095, 37448, 184207, 12785, 65637]
private theorem eq72 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -7, 8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 20 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [63, 54801, 113817, 71899, 19600, 31909, 65918, 19786, 61863, 59601, 301, 71963, 18854, 5971,
    19622, 136968, 101462, 62889, 178179, 109179, 7688, 159397, 20556, 145035, 95752, 175613,
    2847, 142027, 41962, 90684, 27267, 41553, 21276, 11749, 122096, 211384, 170921, 210403,
    173432, 174355]
private theorem eq73 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -5, 8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 20 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [63, 13873, 59536, 54801, 113817, 17326, 71899, 31909, 19786, 32773, 153181, 31342, 111434,
    81864, 61863, 71963, 18854, 18936, 34777, 5971, 101462, 62889, 63157, 14711, 159397, 32055,
    18167, 145035, 66317, 8579, 66464, 3164, 82333, 2847, 41553, 60225, 210487, 21276, 122096,
    121119, 170921, 12785, 65444, 214967, 173432, 174355]
private theorem eq74 : m70 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -7, 8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 20 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [134830, 17091, 60424, 13568, 13562, 17160, 49172, 52472, 22424, 5562, 55678, 29727, 19375,
    121240, 25413, 313, 135022, 59563, 25496, 81666, 29763, 71963, 198, 29741, 235, 111423, 29834,
    31626, 13750, 31319, 29788, 147822, 29798, 14500, 46750, 125782, 141669, 19844, 70741, 14361,
    61863, 853, 25890, 1187, 95473, 22726, 171862, 22656, 85013, 159443, 9493, 55796, 34657, 5935,
    49681, 97401, 46372, 7507, 20556, 94781, 72733, 66257, 67207, 8579, 20392, 68082, 57412,
    27308, 61812, 18862, 1180, 52846, 38896, 50426, 109179, 20005, 96807, 144107, 32055, 3118,
    8016, 2773, 157487, 54967, 101921, 32551, 27609, 64464, 195897, 220319, 122325, 170658,
    185627, 100437, 170250, 16703, 149930, 221699, 52321, 127389, 193134, 154168, 152772, 67170,
    173432, 152937]
private theorem eq75 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -1, 4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [30731, 97358, 50804, 50821, 25561, 6399, 19811, 5945, 145767, 25779, 103735, 19600, 5772, 5750,
    71560, 62959, 39834, 19903, 39858, 168459, 178179, 25337, 102471, 971, 62977, 18031, 136968,
    90928, 53452, 9129, 95314, 90684, 212607, 4889, 18586, 141442, 218492, 170488, 45751, 175485]
private theorem eq76 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -1, 8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 20 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [50339, 17374, 33666, 31342, 47163, 39834, 71899, 19811, 54801, 60558, 120897, 19600, 61063,
    78145, 71552, 71507, 25779, 65918, 19903, 178179, 32080, 15699, 90684, 55640, 14928, 120837,
    136968, 90928, 53452, 17818, 145035, 27379, 95314, 113987, 2139, 22522, 67333, 114713, 218308,
    66732, 212607, 189444, 45751, 175485]
private theorem eq77 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -3, 8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 20 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [50821, 121, 97358, 130514, 218, 24358, 25561, 6399, 159368, 33876, 136958, 19811, 54801,
    120837, 19600, 134226, 5772, 5750, 31342, 71560, 31049, 81887, 168459, 24121, 140114, 102363,
    90684, 102471, 50925, 971, 19903, 178179, 2374, 9129, 25337, 98827, 186186, 175906, 198399,
    218492, 16928]
private theorem eq78 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -1, 8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 20 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [18710, 50821, 130514, 97358, 218, 71899, 25561, 54801, 60558, 120837, 18765, 61063, 78145,
    31342, 39834, 90928, 14928, 62977, 136968, 62889, 168459, 191924, 29964, 32080, 121538, 9129,
    27379, 71629, 113987, 98827, 218308, 32588]
private theorem eq79 : m75 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -3, 8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 20 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [134830, 17091, 5532, 60424, 13562, 31500, 49172, 63, 22424, 50339, 55678, 17374, 25413, 55640,
    18765, 84968, 61063, 111423, 31567, 313, 71963, 5650, 25520, 55744, 31342, 23744, 31520,
    55802, 71507, 65878, 31319, 120837, 80549, 71899, 14928, 18862, 30742, 162236, 86601, 120867,
    14500, 61863, 25496, 301, 47163, 54801, 1187, 60558, 136999, 90037, 34877, 32080, 120897,
    31909, 78145, 1087, 59632, 49681, 39834, 50989, 90928, 7412, 72733, 67207, 145035, 8579,
    26512, 32530, 14139, 46450, 31923, 52846, 5935, 62889, 55532, 31987, 2374, 66102, 109179,
    32007, 7359, 81252, 159397, 20556, 94781, 32055, 188881, 105636, 148004, 30958, 122911, 35873,
    121538, 71605, 71629, 113987, 23040, 9237, 27221, 2139, 175613, 2847, 102324, 73822, 27267,
    101921, 114713, 27308, 57239, 63785, 218308, 27609, 60225, 66722, 210988, 207457, 21276,
    208812, 211384, 222049, 32339, 121119, 182401, 164013, 210403, 108283, 65385, 214969, 32588,
    67170, 173432, 174368]
private theorem eq80 : m64 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -3, 4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [18710, 121222, 52472, 13568, 5562, 13750, 30102, 31626, 97401, 65918, 125782, 121240, 859,
    136968, 62995, 15699, 57412, 33666, 55776, 29741, 71552, 50997, 46372, 79998, 7507, 20005,
    67029, 9493, 7893, 35959, 3118, 157487, 54967, 2892, 73533, 212607, 152772, 45751]
private theorem eq81 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -5, 8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 20 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [18710, 5562, 13873, 59536, 30720, 46384, 121238, 25510, 67793, 30102, 97399, 113817, 19550,
    67029, 120895, 35959, 33666, 17326, 121750, 55776, 62777, 859, 25201, 1071, 62995, 20005,
    102144, 178170, 72548, 18988, 64044, 20874, 54426, 153613, 63769, 122442, 32355, 65444,
    174355]
private theorem eq82 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -7, 8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 20 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [18710, 17160, 52472, 5562, 121240, 25510, 13568, 13750, 29788, 31626, 97401, 125782, 14225,
    85013, 9493, 120895, 20874, 57412, 29741, 14361, 7507, 191924, 177284, 53150, 18988, 32496,
    3118, 54967, 2892, 98827, 118267]
private theorem eq83 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -5, 8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 20 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [18710, 17160, 13568, 30720, 46384, 25510, 103300, 78905, 19816, 67793, 121238, 31626, 113817,
    125782, 62777, 29741, 14225, 62995, 17643, 9493, 120895, 20874, 33666, 121750, 859, 25201,
    14361, 72548, 18988, 35959, 2892, 63769, 58654, 32355, 65444]
private theorem eq84 : m80 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -7, 8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 20 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 19 dirs17 dirs19 (5,3,3) (7,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (5,3,3) (7,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (5,3,3) (5,7,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (5,3,3) (5,5,8) (1,1,0) R11.union m2 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 19 dirs17 dirs19 (5,3,3) (7,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (5,3,3) (7,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (5,3,3) (5,3,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (5,3,3) (5,1,8) (1,1,0) R11.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,7,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,5,8) (1,1,0) R11.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,3,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,3,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,1,8) (1,1,0) R11.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,1,4) (1,1,0) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 19 dirs17 dirs19 (5,3,3) (7,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (5,3,3) (7,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (5,3,3) (5,-1,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 19 dirs17 dirs19 (5,3,3) (5,-3,8) (1,1,0) R11.union m23 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 19 dirs17 dirs19 (5,3,3) (7,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (5,3,3) (7,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (5,3,3) (5,-5,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (5,3,3) (5,-7,8) (1,1,0) R11.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-1,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-3,8) (1,1,0) R11.union m33 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-1,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-5,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-7,8) (1,1,0) R11.union m38 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-3,4) (1,1,0) R11.union m22 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,7,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,5,8) (1,1,0) R11.union m44 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,3,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,1,8) (1,1,0) R11.union m49 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,7,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,5,8) (1,1,0) R11.union m54 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,3,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,3,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,1,8) (1,1,0) R11.union m59 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,1,4) (1,1,0) R11.union m43 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-1,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-3,8) (1,1,0) R11.union m65 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-5,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-7,8) (1,1,0) R11.union m70 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-1,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-3,8) (1,1,0) R11.union m75 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-1,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-5,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-7,8) (1,1,0) R11.union m80 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-3,4) (1,1,0) R11.union m64 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-1,2) (1,1,0) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 19 dirs17 dirs19 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 19 dirs17 dirs19 (5,3,3) (0,0,1) (1,1,0) R11.union 0 :=
  done0

end Sun273568.Quad.Geo1.R11.PosZ
