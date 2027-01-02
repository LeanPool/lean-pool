/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R11Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R11.PosY
/-- Packed bitset 0 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask0 : Nat := sunMask% [
  "800920803d2ffffff1913bf8928f21d7593080f92180092480892g12/aa22bf0ff09f08f4d38f89daddd7d",
  "75b53931b3393g18/484f9fcb28911d5591090f91f80090580090g12/aa22b24ff4df08f0d88809901d919",
  "54c0290fb11910800900801d1ffffff2a22bf996a901d5591f80f901f11914810d0g12/aa22b70ff0bf08f",
  "fd48801901d91914c02919b11f10800985d55dfffffff08029f8928941d55b1f80fd01800d0c800b2g12/a",
  "b22b21ff59f08f0d1e841901db3914802923b33bf0c00940a01f4fffffff9139f892994fd55970a0f9f190",
  "0b4g18/aa22b60ff0ff08f0d4afabbeffffff4802f45b11951911919999f9ffffff19139ff939919f57b11",
  "91f99191191591191g14/77f79ff99ff9f9d9f91191g12/1b1191991991f801f0ffffff08029fab2ab29d5",
  "791f80f90fe22b2480090g12/aa22ba0ff09f88f0f0b911d31d91914802b11b11f10813f9f803f8ffffff0",
  "903ffb92bb81d57b9dc4ffc7c45fc4801b9g12/aaa3bf0ff1bfffffffc809b81f91f94883b8fb15f9f8f89",
  "0f8f9dafffffff8f29ff9ff9afff5b1f8ff98faf2f2f8f090g13/bf3b3fff29ffcf4dcf8f1b0fdf191fcff",
  "d4fbf1910f4f9f4801dfffffff4f429f99399f1d559f4c4fdf18009ff8009g14/e66ffffffff88f9ff9801",
  "ff9f999fffffff1b159ffb2fb2ff2ff2fffffffbffbfbb2fb2bfffbbffffff3f6fb2fb2fb2g12/bb2fb27f",
  "ffff3bfff2bb3fba3fbff37b2fb23b3ff30990920911d0ffffff4d56dfc938f01d5591091f98ff32b2g24/",
  "8fffdf09f2f0g12/c99f9a1b119388f0908821d8ffffffcc6fff9928b0bdf5f18c2f919f6099c821b0g12/",
  "ab22f2ffffff99f1d9aaf3bfffffffc82394dbbf912a22fa4f47fcffffff0a02ff993bf99ddfff480ff818",
  "12ff4902fcg18/3ff2ff08f2fff853f81dd3f94862f81b13f9cc74df1d31d3ffffff2b22bfffffff1d7591",
  "0f2f9018a0f14f64f4g18/0ff09f2af2f28821941fb191ffffff1b31f1g111/0b4fff1f0fffffffff2bfff",
  "f8b0fff7g11/1b0fff0b0g15/2b2fff0bffff0f0fffffffff9b9fff6b2fff3ff49f2916b33f2ffffff4912",
  "9fc9bcf05d5591ff1f915bffb04f1094g12/eb32f24ff09fc9f0d8c9559f5d91914912f05b1991g108/6e2",
  "g21/8f2cfffd55ff0cffff1e0cff4cc4g14/ae66ff4ff4ff4ff4ff8c0fff1dd5ff5d1fff5f1dffffffff4c",
  "45d5ffffff6e6fffcd6cd55d55d54c6ff5ffffff6e76g14/ee6ff75ff4dffff4d5cdcddd5dd5d5eefeff5f",
  "f5f5f911b12a23ffffffff480fbf89f8b01d55b3080ff0ffffff4802b0g12/aa22bf1ff1bf2ff2f288f1bf",
  "1d9fb148f2b01b51f14802df4f47d4ffffff4802dfcd6ed45d5fd1595ff1ffffff4802d0g12/ea2ff6fff6",
  "df6af2f2ffffff5d9fd14802f07f17d1880f90882fd0ffffff8c4f9f8daf909d5f93c80f90980f90c84ff0",
  "g12/aaaff2afff9f88ffd2880f909d9f91d91f9fbb3fbf"]

/-- Packed bitset 1 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask1 : Nat := sunMask% [
  "800920803d2ffffff1913bf8928f21d7593080f92180092480092g12/aa22bf0ff09f08f0d38f89da5dd7d",
  "75b13931b3393g18/080f9f8b28911d5591090f91f80090580090g12/aa22b24ff4df08f0d08801901d919",
  "5480290fb11910800900801d1ffffff2a22bf992a901d5591f80f901f11914810d0g12/aa22b70ff0bf08f",
  "fd48801901d91914802911b11f10800905d55dfffffff08029f8928941d55b1f80fd01800d04800b2g12/a",
  "b22b21ff19f08f0d1a801901db3914802923b33bf0800940a01f4fffffff9139f892994fd55970a0f9f190",
  "0b4g18/aa22b60ff0ff08f0d4afabbeffffff4802f41b11951911919999f9ffffff19139ff939911f57b11",
  "91f91191191591191g14/77f79ff99ff9f9d9f91191g12/1b1191191191f801f0ffffff08029fab2ab21d5",
  "791f80f90fa22b2480090g12/aa22b20ff09f08f0f0b911d31d91914802b11b11f10813f9f803f8ffffff0",
  "903ffb92bb81d57b95c4ffc7c45fc4801b9g12/aa23bf0ff1bfffffff8801b81f91f94803b8fb15f9f8f09",
  "0f8f9dafffffff8f29ff9ff9afff5b1f8ff98faf2f2f8f090g13/bf3b3fff29ffcf4d4f8f1b0fdf191fcff",
  "d4fbf1910f0f9f0801dfffffff0f029f99399f1d559f4c4fdf18009ff8009g14/e66ffffffff88f9ff9801",
  "ff9f999fffffff1b159ffb2fb2fb2ff2fffffffbffbfbb2fb2bfffbbffffff3b2fb2fb2fb2g12/bb2fb27f",
  "ffff3bfff2bb3fb23fbff37b2fb23b3ff30910920911d0ffffff4d56df8938f01d5591091f90ff32b2g24/",
  "0fffdf09f2f0g12/c99f9a1b119388f0908821d0ffffffcc6fff9928b0bd75f1882f919f2091c821b0g12/",
  "ab22f2ffffff99f1d1aaf3bfffffffc823949b3f912a22fa4f47fcffffff0a02ff993bf99ddfff080ff818",
  "12ff4902fcg18/3ff2ff08f2fff813f81d93f94822f81b13f94c74df1931d3ffffff2b22bfffffff1d7591",
  "0f2f901820f14f64f4g18/0ff09f2af2f28821941fb191ffffff1b31f1g111/0b4fff1f0fffffffff2bfff",
  "f8b0fff7g11/1b0fff0b0g15/2b2fff0bffff0f0fffffffff9b9fff6b2fff3ff49f2916b33f2ffffff4912",
  "9fc938f05d5591ff1f915bffb04f1094g12/eb32f24ff09f49f0d0c9159f5d91914912f05b1191g108/2e2",
  "g21/8f2cfffd55ff0cffff1e04ff4c04g14/ae26ff0ff4ff0ff4ff8c0fff1d95ff5d1fff1f15ffffffff4c",
  "45d5ffffff6e6fffcd6cd55d55d54c6ff5ffffff6e76g14/ee6ff75ff4dffff4d5cdcddd5dd5d5eefeff5f",
  "f5f5f911b12a23ffffffff080fbf89f8b01d55b3080ff0ffffff4802b0g12/aa22bf1ff1bf2ff2f288f1bf",
  "1d9fb148f2b01b11f14802df4f47d4ffffff4802dfcd6ed45d5fd1591ff1ffffff4802d0g12/ea2ff6fff2",
  "df6af2f2ffffff5d9fd14802f07b17d1880f90882fd0ffffff880f9f892f909d5f93880f90980f90c80ff0",
  "g12/aa2ff2afff9f88ffd2880f909d9f91d91f9fbb3fbf"]

/-- Packed bitset 2 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask2 : Nat := sunMask% [
  "cf64g14/9ff7bfbf2dff9f779f88ff9ffffffffb3g15/bfb7bg13/bffffffdg34/edefffff6fffbf77ffb9",
  "3g11/37g16/26ffeff7fffdg11/dbg15/dff5dbg12/bfa7fffffffbffffffff3fddffffffff37fbg12/bfe",
  "eg38/9fb5fbfff7dfffffffbfb7ffbffddfffffffffbffdffffffffb7fbg12/bffffbffffdfdffffffff5d",
  "fffbffbg15/effffadg10/bfffafaddffffdffffbg27/efafffefffffcfffffag131/bfbfbbg15/7ffff7g",
  "11/7g10/bbfbg16/7bffff7ffffffffbff7fbffbffbg228/afffbffff7ffffffffeff7ffbfffbfbg20/7g1",
  "5/ef6ffffffffaaffffbg131/aff59bff7fd9fffffffff7ffef7dff9ff59faf3fbg31/efffdfag32/59bfe",
  "b5d9fffffffdffffff3fbg11/bffffffffb3fbbg15/7fbfffffffdg30/66fffff7fdfffffffeefffff7ffd",
  "fffffffe7g12/7g23/7ffccg11/dg345/bg13/9bfbfffbdffff7ddfff3f9g38/bfffffffddg151/ef6ffff",
  "f75ffbeg13/7g17/7ffeffdffdfffffbffffffdg25/dddg14/7fddfffdfdff7g29/7g41/75fbfa27ffffff",
  "ffd8efffbffdff9f75fbf97ffdfffffffb37fbg37/dg18/afffffeg11/eg14/bf9g11/bbg16/eg11/ag11/",
  "dbffbg14/affbfb3fd9fffffffdffbfffafbbff7f9bf93fbdg34/dg11/dbg18/"]

/-- Packed bitset 3 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask3 : Nat := sunMask% [
  "df64g14/9ff7bfff2fffdff7g16/3g18/7g14/bg41/efffffff6fffff77g16/37g16/a6ffeg18/dbg15/df",
  "fffbg12/bff7fffffffbg11/dfffffffff7fbg15/eg40/bffbg14/b7g19/dffffffffb7fbg24/dg13/bffb",
  "g21/dg23/dg50/bg133/bfbbg15/7ffff7g23/bfbg16/7g258/bffff7ffffffffefffffffffbg40/efffff",
  "fffbbffffbg134/d9bff7fddfffffffff7ffff7fffdff5dfff7g37/dfbg32/7bbfebfd9g14/3fbg20/b3ff",
  "bg15/7fbfffffffdg30/67fffff7fdg14/7g10/eg13/7g26/ddg11/dg360/bfbfffbfffff7ddfff7g40/bf",
  "ffffffddg153/6fffff75fffeg13/7g17/7fffffdg15/dg25/dddg21/dfdff7g76/a27fffffffff8eg12/5",
  "fff97ffdfffffffb3g40/dg18/bg34/dg11/bg41/dbg22/bffdffffffffdffbfffbfbbff7fdffd7g50/bg1",
  "8/"]

/-- Packed bitset 4 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask4 : Nat := sunMask% [
  "dfecg22/adff9fffdg33/bg15/bg41/eg11/bg41/eg18/dg16/dffffbg23/bg11/dfffffffff7fbg15/eg3",
  "8/bfb7fbg14/b7fffffdg10/bg11/b7fbg24/dg13/bffbg96/bg131/bfbfbbg15/7ffff7g22/bbfbg16/7g",
  "258/bg13/eff7ffffffbg22/7g17/effffffffbfffffbg131/bfffbbff7g17/7fff9ffd9fffbg37/dfbg32",
  "/7bbffffd9g14/3fbg20/b3ffbg15/7fbg38/77fffffffdg14/7ffdg21/7g26/dg12/dg359/bbfbfffbfff",
  "ff7fffff3g49/dg153/6fffff75ffbeg31/7ffeffdffffffffbffffffdg42/7fddfffdfdff7g76/a6g10/8",
  "effffffdffff75fbf97g10/b3g40/dg18/bg34/9g11/bg42/bg17/effffbg11/dffbfffbfbbff7f9bfd7g3",
  "7/dg12/bg18/"]

/-- Packed bitset 5 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask5 : Nat := sunMask% [
  "dfeg21/bffdff9fff9ff8ff9fffffffffbg33/bffffffdg34/efefffffffffbfffffbg13/bg17/afffeg19",
  "/bg15/dffffbg12/bfaffffffffbg11/dffffffffbffbg14/eeg38/bfbfffffffdfffffffbfbfffbffddg1",
  "2/dffffffffbffbg24/dffffffffddfffbffbg21/dg10/bfffaffffffffdg34/afffeg11/bg131/bfbfbbg",
  "44/bfbg31/bffffbffbffbg228/bfffbg13/efffffbfffbfbg38/effffffffaaffffbg131/bfffbbfffffb",
  "g12/effdff9ffd9fefffbg31/efffffag33/bbfffffbg16/bg11/bffffffffbbfbbg65/dfffffffeeg16/e",
  "g40/ceg11/dg345/bg14/bfbg17/9g38/bfffffffddg160/dfffeg37/dg15/dg49/dfdg79/bg11/8efffff",
  "fdfffffdfff9g11/bbg40/dg18/bg32/bfdg11/bg29/bg11/dbffbg14/affbfffff9g10/bfffffbbffff9b",
  "ffffbdg47/bg18/"]

/-- Packed bitset 6 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask6 : Nat := sunMask% [
  "dfeg15/9fffbfffffffdfffdf8g12/bbg33/bffffffdg34/eg31/bg17/aeffeg35/dffffbg12/bg22/dg11",
  "/bg15/eg38/dfbffbffffdg30/dffffffffbffbg24/dg13/bffbg21/dg23/dg34/efffefffffcfffffbg13",
  "3/bfbbg44/bfbg275/bg13/eg50/effffffffaaffffbg135/9bffffd9g18/dffddfbg41/ag33/bbfffffbg",
  "37/bbffbg65/dg25/eg40/ceg11/dg345/bg16/bg10/ddg44/bfffffffddg160/dfffeg37/dg15/dg49/df",
  "dg79/bg11/8g10/dffdg15/bbffbg37/dg18/ag34/dg11/bbg16/eg11/ag11/dg18/affbfbffdbfffffffd",
  "ffbg11/dffdg51/bg18/"]

/-- Packed bitset 7 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask7 : Nat := sunMask% [
  "9fee9g22/bfb9fff9fffff9afffafaefafbag12/afafbg13/afffdaffffdg31/c9ff9fcfffdf9fff9fbdff",
  "9fffffdffaffbg14/ag10/dfffdffffffffdff9g13/dffff9g12/afabfffffafbg11/99ffbfbefbafbg12/",
  "afeg15/affbfdg18/bfaefbffffdfffffff9aafbf9bfa9fffffbffafffa9ffad9faabbag12/bbffbbfffff",
  "fdffedffeffdcffbbbbg12/dffefdbffffdffffffffbbff8ffbfcg12/dffefcg18/afaffeg12/affbfeg23",
  "4/9fbffffbg10/8babffbffbbg19/ebfbbg14/bffbg17/bfffbbg17/e99fdffdbfffffffdfb9fffff9afff",
  "ffdfdff98fffafaffffbag16/bbfffffffffedffdfffcfdffddg12/bfffbg13/eg15/bg14/efag26/affbf",
  "ffeg26/bg14/bffbg11/bg14/bffbg55/bfffbbfbg11/dffdfdbfff99dff9fddff99g36/bffbg29/ebbfff",
  "fd9g13/bfabefffffffcff9dfffadffabfbbg13/bfffag41/bfffffdfffffffeafffdffbf9g12/dffaffff",
  "fefeg24/cffefffefff8fdfbf9g341/9g13/bbbbffbg14/99fffff8g19/bbg12/bfffdffdg151/8ffefffd",
  "ffffbfffffbffeffeeeeg26/dfffffacfffffdg40/dfffddddfffdg74/bg15/dfefffdffeffffffffdg13/",
  "aeg16/ag12/eg28/afffffffdfffffffffabdg11/ddf9fff9fffffffbfffbg17/efffffffffafffffffffd",
  "bfd9g14/affffffff9ffffffffef9fffffbaffff9fffff98fffff8ffeffeg34/98g18/"]

/-- Packed bitset 8 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask8 : Nat := sunMask% [
  "dfeedg24/b9fffdfffffbg25/bfbfbg13/bfffdbg36/eg11/bfffffbdg70/dffffbg21/efbg11/dbffffbg",
  "18/bfeg15/bg23/bfbffbg12/9fbg21/9ffff9g18/bffffbg56/bg21/dffffdg20/bg15/bg239/bfbg15/a",
  "fag67/bg23/dbffffdbfffffffdffbfffffdbfffffdfdffbdfffefbg33/eg44/eg15/bg43/ag137/bfffbb",
  "g23/99fff9fffffbg70/ebbffffd9g15/ebg11/bffffedg24/bg47/dfffffffeeffffffffdg12/dffeg32/",
  "eg372/bbfbg17/bdfffff9g40/dg154/effffffffbffffffffeg38/ag51/ddfffffdg74/bg17/effffffeg",
  "82/bg34/dg72/eg17/efbfffffbbg10/bffffffbg41/bg18/"]

/-- Packed bitset 9 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask9 : Nat := sunMask% [
  "9fff9g22/bfb9fffdfffff9bfffbfbg18/bfbfbg17/dg37/ebffbfffffdfbfff9fbfff9g26/eg40/dffffb",
  "g21/efbg11/99ffffbfffeg16/eg20/dg37/eeg29/effeg54/dg19/bg21/dffffdg39/bg236/bfbg16/bbg",
  "27/eg39/bg24/bfdffdffffffffdff9ffffffafffffdffff98fffafafffffeg27/efffdfffcg36/eg32/eg",
  "29/bfffeg26/bg14/bffbg11/bg77/bbg19/bfff9ffffdfffffbbg39/bg30/bbg19/bfbbg11/9ffffadg24",
  "/bg41/bfffffdfffffffefffffffbf9g12/dffefffffefeg31/efff8g361/bbfbffbg21/8g20/bg16/dffd",
  "g151/9g11/bfffffbg93/ddfffffdg74/bg17/efffdffeffffffffdg13/eg30/eg28/bg78/bg134/"]

/-- Packed bitset 10 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask10 : Nat := sunMask% [
  "dfff9g25/dfff9fffff9g27/bfbg17/dg37/c9g10/dg77/dffff9g21/efbg11/dfffffbeffeg14/efeg18/",
  "bg22/bfffffffdffffffffbbffffbg20/dg20/bfffbg10/dg25/dffffdg14/bbg23/efdg18/efag18/bg23",
  "6/dfbg16/bbg27/eg39/bg24/9g23/bfffffdfffffdg39/efffdg56/bg16/eg29/bg138/bbfbg26/bfffff",
  "bg40/bg30/bfffffdg14/bfbbg11/9dfffadg20/bfffbg41/bfffffdfffffffeffffdffbfbg15/afffffeg",
  "29/efffffffbg361/bbfbffbg14/9ffffff9g20/bg12/bfffdffdg151/cffffffdg16/efeg81/dfffddfdf",
  "ffdg74/bg15/dfefffdffeffffffffdg13/eg17/ag12/eg28/bg17/ebg12/dg46/ag134/"]

/-- Packed bitset 11 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask11 : Nat := sunMask% [
  "dfeg27/9fff9fffff9g25/bfbfbg13/bfffdbg36/edg10/bfffffbdg29/bg40/dffffbg12/bfaffffffffb",
  "g11/dg24/bfeg41/bfffffffdfffffffffbg25/d9g23/bg16/dg19/dg10/dffffffffbfffag20/efdg18/e",
  "fag15/bg239/9fbg17/afffbfffbg38/bffbg17/bg30/bfffffffdg15/dfdfffdg43/dg22/bfffbg13/eg5",
  "9/ag137/bfffbbg24/bfffbfffffbg37/bg33/bfffffd9g16/bg11/9dfffedg20/bfffbg47/dfffffffeeg",
  "24/eg32/cg372/bbfbg17/9dfffff9g37/dffdg151/ag11/bg41/dfffffbdg50/ddfffffdg90/dfeg15/dg",
  "73/bg34/9g72/affffffff9g10/bfffffbbffff9fffffbdfffff9g40/dbg18/"]

/-- Packed bitset 12 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask12 : Nat := sunMask% [
  "bfbffbfbdfdbg18/9dff9bf9ff9fbbbffffbfffbg12/bbbfbffffffffbfffbdfdfdffddfdfdfdfbb9bbfdb",
  "g18/efefffcfffff9fdff98ffffdfffff9g30/dffffd9f9ffbffdffddf9ff9ffdffd9ffffdg12/bfaaffff",
  "fafdffdffdfffffdbf9bfdefbag14/afbfffffffffaffffdg12/cffafd9fdffdff8fffffdfdffffffffbbf",
  "fff9fefdfffffffcfffdf88ed9faaffbg13/bfffbfffffffefeddfdffdbfdbfd9ff8efffbbfff9ffffd9fd",
  "bfdffffffffbbg10/dfdfbfffffbf8efdg18/afag15/bfbbffffffffcf9ffddf9ffd9fbfb99bfbf9g18/9f",
  "ffb99bff9dfdffddfbbbbg26/bfbd9fdbbg14/9bff9g109/9f9g16/bafffbbfbbf9fdfbffffffffedfffea",
  "fbbg13/aaeg15/df9fbfffbbg10/dffffffff9g19/9fffbfffff9f8fffdfffffffafffbg13/bfffbffffff",
  "fefffdfdfbfbfdfbf9fffffffbfff99fffbfdbffdfffffffeffaff99fb9f9dff9fffffffb8ffdffefabg25",
  "/8afbffddffffffffdg121/bfbfbbbbfbfbfffffffffefffffeffbfffbbbbffbg37/bbfag16/bfbbbbbffb",
  "ffffbdfffbd9g13/bfbbffffff9fcffddffeadffaafbbg13/bfffbfffffffbfbd9g14/abbffbbf9dffbffb",
  "dfdffdffffffeaabffd9fbfbfffffffafffff89affebaeg26/cefeffffdbfbfddbf9cffaf9db9ffddfffff",
  "9ffbdfffffffabaabg13/8fff9dbaaafbefeeg26/aafafb9dbbffffbbd9ffffff9bbff9g220/bbg13/bbfb",
  "febfffbg10/bffbffffefbag26/ebfafbffffbffffbfbefbafbfbffbbg139/ddffffcffffffeffffeeg34/",
  "ddffffddfffffdfffffdg21/eeefffcdffddfddffdccfffdfffffffeg16/eeeg15/dddfdfffdfdfeg13/df",
  "bfbffbg10/efbf9ffabf9fdfbg15/aabg13/bfafffffffffbffag10/dfffdffabfffdfffdf8g15/eafaffc",
  "dfedfdddfdbd9g11/bfbfbg12/eg11/eafafbfffffffd9fdbcf8effffbfdbff8fbffffff9g10/bfffff99f",
  "fdf9fffff9dff8fd9fffffbg14/affbg16/9bffffffffbfbfffbfbf"]

/-- Packed bitset 13 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask13 : Nat := sunMask% [
  "g10/dg19/9fff9ff9ff9g25/bfffbg17/dffdffdg31/efefffffffffbfffffbg41/dfffffbg23/dffffdg1",
  "2/bfaeg19/dffffffefbeg14/ag43/bfffffffdg30/dg40/dfffffdbffbffbg18/bg13/bg13/dfbg29/afa",
  "g255/9fbg17/afffbfffbg19/ebffbg13/bbg20/bfffbg123/bfffbg13/efffffbbffbg22/eg26/aeg136/",
  "bfffbbfffffbg18/bfffbbbfffbg37/bg33/bffffffbg13/bffbffffffffeg11/abfbbg13/bg51/dffffff",
  "feefffdg26/eg26/cefefffffffffdg345/bg13/bbfbg17/bg212/eg11/eg35/dfffffdg51/dg78/bg13/e",
  "fff9fffffdg19/beg14/bg43/ag18/eg13/bfbg11/bg29/efefffffffffdbffbg14/affffffff9g10/bfff",
  "ffbbffff9fffff9dg47/bg18/"]

/-- Packed bitset 14 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask14 : Nat := sunMask% [
  "fffffffbffdbg18/dfff9fffff9ffffffffbfffbg13/bbfbg17/dg37/efefffffffffdg77/dffffdg14/aa",
  "fffffefffffffdfffffdffbfffeffag14/eg43/bfffffffdffffffffbbffffbg17/bffdg20/bfffbg10/dd",
  "fdffdbg18/dffffdfffffdffffffffbbg22/effdg18/efag18/bg236/dfbg16/bbffffbfbffdfffbg13/ea",
  "fbbg35/bg24/9g23/bfffffdfffffdfffffffefffbg25/efffdfdg40/eg30/efag27/efbg139/bfbg26/bf",
  "ffffbg40/bg30/bfffffdg14/bfbbg11/ddfffbdffaffbbg13/bfffbg10/d9g29/bfffffdffffffeefbffd",
  "ffbfbg13/efbfffffeg27/efefffffffbg346/bg14/bbfbffbg14/bffbg37/bfbffffbg171/effffeg82/d",
  "fffdffdfffdg92/efffdffeffdg20/ag16/ag12/ag28/bg18/ag12/dg14/bfffbg27/afbg26/bfbffffff9",
  "g10/bffffffbffff9fffff9dffag43/9bg18/"]

/-- Packed bitset 15 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask15 : Nat := sunMask% [
  "ffffffffdfdg19/dfffdg49/dfffdfffffffdg31/eg11/dg65/dfffffdfffdffffdg14/eeg10/dg15/effe",
  "g26/effffdg12/cffffdffdfffffdfffffdfdg14/dg53/efeddfdffdfffffffffcfffffffffdg31/dfdg61",
  "/cfdfffdfdg219/dfdg29/dg51/dg19/dffffffffdg19/dg23/eg29/efffdfdg21/dg10/dfffffffeffeff",
  "fdfffffdffdg14/efeg26/ceg293/eg48/eg27/eeffffddg25/eg26/cefeg14/cfffffdffffdg20/eg30/e",
  "g27/efeffddg503/eg48/dg28/eefffddffdffddg16/eg34/ddffdg21/dg17/efffdfffffdfdg48/eg14/d",
  "fffffffdfffdg20/effffffffddffdg43/eefeg14/cfffffffffdfffdffffffffdg20/dfdg53/dg19/"]

/-- Packed bitset 16 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask16 : Nat := sunMask% [
  "g10/dg19/dfffdffdg46/dfffdfffffdg33/eg20/dg53/dg11/ddffffdg35/dg24/eg29/effeg18/dg18/d",
  "g58/dg25/dg27/dg31/efeg27/efffffdg45/dg41/dg23/dg109/dg19/eg27/eg17/eeeg15/dg149/eg59/",
  "eeg281/eg11/eg64/dg11/eeefffdg12/eg10/eg29/cefefffffffffdg10/dffffdg577/eg11/eg41/dg51",
  "/ddffffdg42/ddffdfffffdg33/efffdfffffdg68/effffffffdg17/eefeffdfffdfdfffdg31/eg11/eefe",
  "g14/efffffffffdfffeffffffffdg16/ddffffdfffffddg66/"]

/-- Packed bitset 17 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask17 : Nat := sunMask% [
  "ffffff9fffdg13/9bfdff9ffd9f88ff9fffffffeabg33/bffddffdfffffbffff9bbfdg19/eg11/bfffff8f",
  "eg29/aeffcfffff9fffffbg23/dffffd9ffdffffffffbg11/9ffffffeeffdffffffffbg17/aeg26/eefeff",
  "9fbffddfffdddfffdg16/dfdg11/dg36/dfffdffffddg21/efdf9ffdg17/ddffffddf8fefdg27/aeff8g23",
  "/effeffdfffffffbfbbbffffbg18/bfffbb9g45/dbffff9bg14/bf9fffbf99fffff9fffffffbffbg14/9ff",
  "9dg26/bfffffffbffffffbbfffdbfdbffbfbffbffffffdcfbff9g12/bfffffbfffb9ffffffddg10/ebbfbg",
  "14/bafffeg15/bbffbfffebffbbfbbffbg108/efefbg13/efffffbbffbfbfffffeeeg13/bg15/eefffffff",
  "faaffffbg131/efbfbbbffffbg12/efffffbffffbafffbg31/afffffag17/efffbbbfbfbbffffbbfbfffbg",
  "13/bffbbfffffffeg11/abfbbg13/bg11/bfffbg13/ag21/dffffffeefeffdg12/eefffffffffeg26/effc",
  "efefffffffffdg10/dffffdg221/dfffdfdg10/bffffdb9g22/bbg22/bffffdfbg11/9fffffbg10/bbg16/",
  "bg53/bffbfffbffffffffbffbfffffffbbfbbg110/eg34/eg11/eg17/eg23/dg49/dfddffffdg39/ddffff",
  "ddffdffddg17/9bbg11/affff9bfdf99ffdfbg12/eabffbg30/bffffffdbffbeafefbdbffffffag16/afeg",
  "13/bf9g11/bbffbg25/afefbg13/bffffffbffbffaff9fbffd9fffffffeffbfffff99ffffdbf9ffbdfffff",
  "ffafffbg22/bg12/bfffffffbffbffbbfbf"]

/-- Packed bitset 18 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask18 : Nat := sunMask% [
  "g10/dg19/dffddf8fffdffffffffbbg33/bfffdffdg34/eg49/aeffeg11/bg23/dg17/bg22/dg27/eg38/d",
  "fffffffffdg30/dg36/dffffffffddg28/dg23/ddf8g31/afffcg227/bffffbg238/bg13/eg50/efffffff",
  "faaffffbg209/eg33/bbfffffbg37/bbfbbg13/bg11/bg39/dfffffffeg17/eg37/effceg11/dg254/bg29",
  "/bg60/bg16/bg56/bg173/eg29/eg23/dg129/bfbg11/ag10/dffdg15/bbffbg30/bffffffdg18/bg16/ag",
  "17/dg12/bffbg25/ag30/bffbffffd9g10/bg11/dffffffdg66/"]

/-- Packed bitset 19 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask19 : Nat := sunMask% [
  "g10/dg19/9fff9f88ffbfffffffeabg33/bfffdffdg34/eg11/bfffffbg31/ag15/bg23/dg17/bg22/dfff",
  "fffffbg17/eeg48/dg30/dg40/dffffddg23/dffffdg23/ddfbg31/ag255/dfbg15/bg29/ebbfbg14/bbg1",
  "9/bfffbg127/bg13/eg11/bg38/effffffffaag140/bbg24/bffffbbfffbg37/bg33/bffffffbg37/abfbb",
  "g13/bg11/bg39/dfffffffeg17/eg10/eg29/ceg11/dg254/bg29/bbg41/bg17/bg16/bg56/bg173/eg11/",
  "eg41/dg49/dfdg79/bg11/ag10/9ffdg15/abg59/ag18/eg13/bf9g11/bfffbg25/ag30/affbfffff9g10/",
  "bg11/dbffffbdg11/bg35/bg18/"]

/-- Packed bitset 20 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask20 : Nat := sunMask% [
  "ffffff9fffdg19/9fff9fafffbfffffffeag38/dffdfffffbffffdbbfdg19/eg11/bfffffag47/bg23/dff",
  "ffdg12/bg31/bg17/beg26/effeffffbg13/dg76/ddg25/9g26/ddfbg31/eg27/efffffdfffffffbfbbbff",
  "ffbg18/bfffbbbg45/dbfffffbg16/9g109/dfbffdg42/ebbg16/bag20/bffffffebfffbg132/eg11/bg47",
  "/aag248/bffffffbg37/abfbbg13/bg11/bfffbg13/ag21/dffffffeefeg15/eg10/eg29/cefefffffffff",
  "dg10/dffffdg238/bg29/bbg29/bg11/bg16/bbg73/bfffbg19/bffbbg145/eg11/eg17/eg23/dg97/ddff",
  "ffddfffffdg18/bbg23/9ffdfbg14/bffbg41/bfffefbdfffffffbg16/afeg13/bfbg11/bg29/afefbg13/",
  "bffffffbffbffaff9fffff9g10/bg11/dbg17/bg50/bfbf"]

/-- Packed bitset 21 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask21 : Nat := sunMask% [
  "ffffff9fffdg19/dffddfeg11/eag34/bffddffdfffffbg28/eg53/cfffffbfffffbg23/dfffff9g11/bg1",
  "1/dg19/bg17/bg39/dfffdfdfffdg67/dffffffffddg25/9g26/ddfffeg33/9g37/bfbg77/dfffff9g127/",
  "dfbffbg42/ebbg16/bafffeg24/bfffbg118/bg13/eg17/eeeg39/aaffffbg203/efffffeg33/bbfffffbg",
  "37/abfbbg13/bg11/bg17/bg21/dffffffeefeg15/eg10/eg26/effceg11/dg243/dg41/bg29/bg11/9g17",
  "/bg16/bg53/bffbg15/bg157/eg11/eg17/eg23/dg98/dffffddfffffdg18/bg13/ag10/dffdg14/eabffb",
  "g30/bfffffffbffbfbg12/bg16/afeg27/bbg28/afffbg13/bg12/bffbfbfff9g10/bg11/dg14/afffbg22",
  "/bg31/"]

/-- Packed bitset 22 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask22 : Nat := sunMask% [
  "df9b99ff9f99ffffffdf9b9fdf9bfbff9fdfffbf99df9bf9dfdfdbfffffffffbbfdf9bb9ffffffffbfbbdf",
  "dfddffffffdf9fb9ffbbbbdd9f9bec9f8affffffce8f8fcd8f8fec9f8fdd9f9bdc8fceeeafaafffffffcff",
  "8ecc8fbaffffffffdfceff9ffbffffffcf8faacd8f8add9b99ecffcfffffffcf8a8fcdcacaecdecfdc8f88",
  "dc8acacc8e8afffffffcfa8ccc8aa8fffffffdda88cc8aacffffffcfffa8cd8aa8fd9b99fccfccfffffffe",
  "8a8ffd8a8afc9a8ffc8f88fc9ac8fc8a8ag13/cfaf9fffffffc8a88fc8a9fffffffff8faafd8e88ddfb99e",
  "c8f88ffffffee9a9fcd8a8afffffffeefafdc8ac8cc8b9afffffffcfaaccc8aa8g12/ecaa88ffffffcfdfa",
  "8cdceccffbbbbffbfbbffffffffbbbfffbbbbffbbbfffffffffbbfbffbbbg10/bbfffbffbffffffffbbfff",
  "fbbbbffffffffbfbbffbbbbg108/dd9f9bg12/ce9b8fffabeaec9b8fcc8f8afc8fceccfb8afffffffcfbce",
  "cecffeg12/cdab8bg12/cd9b8afdfb99eccfccffffffffdb9fedca8aecdaaffccf88fccaf8fcca8affffff",
  "fefaaefcceecfffffffcca88ecdaa8ffffffefefaeedca8cdd9b99ecdf88ffffffcedefffffffffebaafff",
  "fffffebfeaccba8afffffffdfb9ddf9bb9fffffffc9a88ccdfceg12/edde98ffffffeebfabffffffffbaaf",
  "efbaabeffabfefbfabfebaebeefaabfffffffefabfeefeeffffffffebafbeebaabffffffefbffbefbbfbfd",
  "9b99fd9f9fffffffff9b9ffd9b9bfddfdffd9f99fffffffd9b9bfffffffdfbbdfd9bbbffffffffbbbbfddf",
  "ddffffffff9fb9fd9bfbfd9b9dfc9f8fffffffff8a8fff8b8ffe9a8ffccfddfd8ac9fc9f8bfffffffcfaad",
  "fd8aa9fffffffc8f99fc8ac9ffffffff8fa9fd8a89ddfb99fcff98ffffffeefbbfddfb9becfa9fccff98dc",
  "fadfdcfafafffffffcfafcccfabffffffffcfedccefa98g10/b8cfff98fdffddedffdeffffffdeaa9fcdaa",
  "9affffffccafdcdcafd9ccaabafffffffefa9cg13/cab98ccaafag12/cdaa99ffffffffdf9dffffffde8af",
  "fdd8a9efdfaafdc8fffdc8acedc8aaefffffffcfa9fdc8faefffffffc8a8cde8a8cffffffdf8facdd8a8eg",
  "108/dd9b99g12/ce9f9fcd9ffafebbafcc9f8adc9bc8ce9b8afffffffcfb8ccf9baffffffffd9b88cc9b88",
  "ffffffcf9fb8efbbaadd9b99feafaaffffffde8a8fdd8f8bfebaafffffffdd9bd9dc8e9ffffffffcfffcdc",
  "9aa8fffffffc8a88dc8a88ffffffdf8fa8dd8a88ffbbfbec8ff8g12/cf8afaec9affdd9ffbfcaaf8cc8afe",
  "fffffffffafcddfffdfffffffccefcce8affffffffdf9ff9cd8af8fd9b99g13/e8a8fdd8ffafc9a8ffeafa",
  "adc8ac8g13/cfafcdddffdg12/dc8a89ffffffdf8fa8ffffffdf9b9fefcf8fffffffcf8f8fcf8e8fffdecf",
  "cf8f8ffffbdfcf8a8g10/aafcf8aafffffffffaa8feffaafffffffcfffefcf8a8ffd9b99fe8f88fffffffe",
  "8f8ffffffffc9a8ffccf88fd9bd9fd8a8bfffffffcfe8cff8aa8fffffffcaa88g14/8ff8ff8f88g108/"]

/-- Packed bitset 23 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask23 : Nat := sunMask% [
  "df9f9g22/bfbff9fdfffff99df9bf9dfdfdg15/bfbg11/bbffffddg14/bbbbfffffffdg11/eff8fdfffcff",
  "fdf9fffff9bdf8fcfffeg10/dfffffeeg11/dfdg20/d9f9fdffff9g23/bffffffdffff9dfbffbdg19/bffb",
  "g17/dg17/9fffffffdffdffffffffecfefffffdffddfdfffffeefeffcffdcfeeg26/cfcdg19/ddfdffffff",
  "dfffffbffffffff9bfffffeg15/ecefdg13/cfffcfeaffag15/bfbg13/dfffdffbfbffffffbg20/bbbffff",
  "fffffbbfbg20/bg35/bbbbg108/df9g17/9befffffefffdg10/ecfefefffeffffffffeffefeeeg19/bg24/",
  "bfddfddfffffffffbbffffffbfddbffffff88ffffffffeeceg13/eefeeffffffffdeccfdg19/bbdg21/eg1",
  "2/bg11/effffefeg11/dg15/a8cg22/ddg22/eg20/effefffffeffffffffeffffffffeg41/bbg14/dfdfff",
  "fbfbfddfffffff99g39/bfbg19/dffffffffbfffffdg10/efffffbag11/ddfffacffdffeffffffffcffedf",
  "fffabg13/dfbdg14/dff9fdfffb9ffffddffffffeefbbffffb9bg12/defaffddfefefffffffcfffcfeffbg",
  "11/dcfffb99g16/dbffffdffdffdg25/cfffdcdefff9cdfefeg31/dfbg15/dbb99g216/df9f9g13/efbfbf",
  "dg17/df9fe9cfdg10/dffefefbfag10/baafdff99g14/bbbbg132/dffafffd9bffdffffffffbffcdceg28/",
  "ceg21/d9bffffdfddg18/dffffffdg29/dg46/df9g15/dfcfffdffeffffdfffdg11/dfceg16/ag11/eag34",
  "/dfdfffffffff8feffffffffd9fdfffffc8g10/dg15/afebfffffffffafag22/d9g108/"]

/-- Packed bitset 24 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask24 : Nat := sunMask% [
  "dfff9g22/bfbffbfdfffff9bfffbfbdfffdg17/bg11/bfffffdg41/bfdfffdfffff9fffff9bffffdg20/eg",
  "14/dg25/dffff9g23/bg11/9dffffbdg40/dg37/eeg22/effffffeffeg59/dg14/bbfffffeg15/efefdg39",
  "/bg238/bg17/bbg26/eg39/bg24/bfdffdg10/bbffffffbfdfbffffff9ag10/deg17/efffffffffedffdg7",
  "3/eg29/ag138/bbg23/bfdffffffff99g39/bg30/bg22/bbg16/adffdg20/bbg36/dfffb9ffffddfffffff",
  "effbffffbdbg12/defeffddg32/dffffb99g22/dffdffdg25/cfffdedefff9cdfefeg31/dfbg256/bfbg24",
  "/9g20/bfbg14/dffdg151/dffffffdbbffdffffffffbffcdfeg87/dg78/bg17/efffdffeffffffffdg11/d",
  "feg17/eg49/dfffffffffag10/dffdg17/dg15/ag12/ag134/"]

/-- Packed bitset 25 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask25 : Nat := sunMask% [
  "ff9fbg27/9fdffffffbff9fffdfffdg17/bg11/bbg31/dg11/effbfdfffdg12/bffffdfffeg29/dg27/dff",
  "ffdg35/bffbfffdg19/bg58/eg14/dg11/dg36/dg29/dg15/bg22/dg42/bg22/bfbg27/bfbg33/bg149/bg",
  "17/bbg26/eg18/eg20/bg26/dffdg21/dg18/edg14/eeg11/deg47/eg12/bg16/efeg27/ebg137/bbg14/d",
  "fdffffbfbffdg50/bg28/bg22/bbg16/bdffdg20/bbg46/dfffffffeefbbffffbdg16/bffddg33/efffbbb",
  "g25/dg33/effffffcffefeg290/bfffdg19/9fffcfdg17/bg20/bg174/cdg60/dg21/dg83/df9g15/dfcff",
  "fdffeffffdg15/dfdeg16/ag11/eeg34/dfdfffffffff8g11/9fdffffffbg26/ag12/efbg132/"]

/-- Packed bitset 26 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask26 : Nat := sunMask% [
  "dfffbg29/dfffff9bfffffbdfffdg15/bfbg11/bbffffdg38/eff9fdfffdfffff9fffffdbffffdg61/dfff",
  "f9g23/bg11/9fffffbdg69/dffffffffeeg10/dg14/dg36/dg29/dg14/bbg25/dg39/bg236/dfbg17/bbg2",
  "6/eg39/bg24/bffffddg17/bfffbffffffd8g10/deg27/efcfdg56/bg16/eg29/abg137/bbg16/dffffbfb",
  "fdffffffff9g40/bfbg28/bfffffdg16/bbg11/ddfffbdffdg21/bg13/dfbdg23/bbffffddfffffffeffbf",
  "fffb9g16/bffddg37/b9bg54/cfffdefffff9cffefeg31/dg258/bg26/9g20/bg12/bfafdffdg158/dffff",
  "dg11/cdg82/dffffffdg78/bg15/dfefffdffeffffffffdg11/dfeg17/ag12/ag36/dfffffffffag10/dff",
  "dfffffd9g10/dg15/bg12/afag132/"]

/-- Packed bitset 27 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask27 : Nat := sunMask% [
  "ffdf9g27/9fdfffbfbbff9fffdfdfdg15/dfbbffffffffbffbg20/bfbbfffffbfdffdg11/bfffff9fffffd",
  "fffbfbbffffdfffffbbfffffffdfffffddg11/dg27/dffffdfdffdg27/bfbbfdbfdfddff9g11/ddfdffb9g",
  "16/bg14/dg11/cffcffffffffeffcfffffdffeffcfffffeefdffdg36/cg19/dffccfffffdfeg11/efag16/",
  "effffd9ffffdfffefffffffdfffcg19/eeafeg13/dfffcffffbg15/bbbfffffffffbfbg17/bg181/eeffef",
  "fffffffeffffffbfafffbffffffbag14/eg20/ag17/effffffffdefdg15/dbfffedfbfffefbg10/edg14/c",
  "cg11/defffefag16/cbbg11/eg10/eg12/ag29/ddg22/eeg16/9cg112/bbffbg11/df9fffdbfbffdffffff",
  "ffbg26/dfbbffffffffbffbg28/bg15/cedfffdb9fffdfcffffffffd9bdffddf8bfffffffdffedfddfb9g1",
  "3/eeeebg25/cg10/eefbg21/dfbg15/dg19/efefefefeg12/effffafffffffdffdffffffffeafbg18/efdf",
  "fdfdffabag26/effdg42/dfbfffffff9fffffbfffbfffffffffddffbg27/bffdffffbg17/9g109/dfdfdg1",
  "5/bffffffffbfebfefffffffff9fdfdfdffafffffffdffefffffeg18/ag12/efbffeffdfdfffbg10/e8b8f",
  "ffdf9bfebg10/d9bdfddce9ffffffffdfffcfcffa8ffffffffaefafffbbbg13/d9b99ffffffeeg40/ddg17",
  "/dg34/edffffffdff9g15/bafffdffbffff8fffefaeg26/dffdg14/eaabg18/dfdfffffefffffffffcfcg1",
  "1/dg15/dfdag14/efeg11/eeg34/dfcfffffffff8g11/9f8fffffabfdbbdg17/cfffcfag10/efbg22/99g1",
  "08/"]

/-- Packed bitset 28 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask28 : Nat := sunMask% [
  "ffffdg43/dfffdg83/dg17/dg14/dg18/dg70/dffdfddffdg11/dg38/dg23/effcffffffffeg14/dg66/dg",
  "13/efeg21/ddffffffffeg11/dg20/eeg19/cg235/effeffffffffeg20/eg53/eg27/dffffeg19/eg33/eg",
  "18/cg24/eg42/ddg40/ddg128/dfffffdg124/dfffffdffeg11/edg19/eeg39/eeg23/dg17/dg19/efffef",
  "eg14/eg24/eeg27/dffffeg26/eg55/dg20/dg56/dg111/dg28/eg12/dfffdfdffefffffffdg40/effffeg",
  "28/dffeg16/ddffdg50/dffdg49/dg61/dffdg16/efffdg60/eg40/dg27/dfdeg28/eeg242/"]

/-- Packed bitset 29 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask29 : Nat := sunMask% [
  "ffdf9g27/bg11/9fffdfdfdg30/bg20/bfbbfffffbg16/bfffffdg17/dfffffbbfffffffdg18/dg27/dfff",
  "fdg37/dbfffddg53/dg23/effeffffffffeffeffffffffdffdg56/dfffcfffffdg15/bg21/d9g16/dfffdg",
  "19/efafeg13/dfffcg247/eg12/bffffffbag35/ag17/eg28/bfffeg19/eg33/eg18/cbg23/eg12/ag30/d",
  "g22/eeg16/9cg112/bbg14/dfbffffbfbg53/bg28/bg16/efffffbbg14/dfbdffdffeffffffffdffedg19/",
  "efeebg36/eefbg21/dfbg15/dg19/efefefefeg12/effffeg19/eafbg25/dffabag26/effdg242/dfdg15/",
  "bffffffffbfeffefffffffff9fdfdfdffafffffffdffeg24/ag12/efbffeffffdg14/effffffffdffeg49/",
  "efffffbg15/dfbdg49/ddg60/dg18/beg11/ag52/bag19/dfdg15/dfcg27/dfdag28/eeg60/bffffffffdf",
  "bdg17/cg16/efbg22/99g108/"]

/-- Packed bitset 30 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask30 : Nat := sunMask% [
  "ffbfbg27/bg11/bfffdffffbg26/bffbg24/dfbfbbfdffdfffffffffbfbfddffdg17/dfffffbffffffffdf",
  "fdg15/dg17/9ffffddfffdffffdg12/efeeffddffdffeg11/ddfdfdccedefffffffffeddg13/ddffdfeeeg",
  "13/cedcffeffbfb9g13/eeabfffbbfffeg12/bbdg32/caaf8fffbg10/affeg10/bg16/bbg20/d9bdffcef9",
  "efffffffffefdg19/eeag16/cfdcffbfbbg20/bbfbffbfbg16/bg166/bffbg13/effffffbffbffbg11/bff",
  "ffffbbbg34/bbg25/ddg16/ddbfffeg17/efeg11/eg21/efag10/efffefcg24/eg10/bfbfffffffffbffff",
  "ffefeg10/ddg14/deg22/dfdcg110/bfb9ffdg11/bbbfff9bbbg20/dfbbg26/bbfbg14/9ffdffdfffffffb",
  "dg14/bbffff9bbfffbfbfffffffff9bfffedg12/efdg19/eeefbffffffffdffdffcffdfffffffdffdfffff",
  "ffeefbbg11/bffffffffdffdffffafbfffffffdg17/cfefdfffabbg12/efffdffffffffdg11/eafbffdbbd",
  "bg18/dffabag25/deffdfeeg40/eabfffdbf9g14/dfbdffcefbeg25/cabfcfefbbfffffffffeffcfdefdg1",
  "11/bg17/bfffddfffbffbg10/d9fdfdedfdafffffffdffddg13/ddffcfefffbffffffff9ffceffffeg19/e",
  "feffddfffffeg47/cfefffefeg15/dffdfffbffbfddg17/9g17/bfffdccg14/dg44/bfbg14/ebaffdd9g34",
  "/dfeg21/eefbfffffffffafffffffffdfffbg15/efffdfff9g19/dfdb9g27/eaffffffbg29/dg11/bg11/b",
  "ffffffffdffdffdffbg11/dg18/cg17/cffffddg108/"]

/-- Packed bitset 31 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask31 : Nat := sunMask% [
  "ffffbg27/bg11/bfffdg34/bg24/dffffbfdffdfffffffffbfbfdfffdg17/dfffffbffffffffdg18/dg17/",
  "9ffffddfffdffffdg42/dg34/dg43/efefffffffffeg14/dg34/efcg45/bg21/d9g20/dg20/eag16/cffcf",
  "fffbg27/bfbg16/bg183/eg12/bg11/bffffffbbg35/bg26/dg23/eg19/eg33/efeg10/efffefcg24/eg12",
  "/bg16/efeg10/ddg40/dcg113/bg16/bffffbfbg53/bg14/9ffdg10/bdg21/bbg15/9bffffdg14/dg19/ee",
  "efbffffffffdffdg13/dg10/eefbg21/dg17/dg19/efffffeg14/eg12/dg11/ebfbffffbfbg18/dffabag2",
  "9/dg260/bfffdffffbg14/9fdfdfdffafffffffdfffdg17/efffffbffffffff9ffceffffeg115/dg40/ddg",
  "15/dg62/bfffdg61/efbfffffffffefffffffffdg19/efffdg23/dfdbg28/eeg36/dg23/bffffffffdffdg",
  "17/dg18/eg17/cffffddg108/"]

/-- Packed bitset 32 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask32 : Nat := sunMask% [
  "g48/dg87/dg17/dg14/dg18/dg17/dffffddg51/ddffdg11/dg38/dg23/efefffffffffeg49/efdg67/ddf",
  "dffdfffefffffffffefdg19/eeeg16/cfdcg350/dffffeg19/eg33/efeg16/cg24/eg29/efeg10/ddg40/d",
  "dg113/dg20/dg23/dg47/dffdg11/dg20/dg17/dfffffdg14/dg19/eeg11/dffdg24/eeg23/dg17/dg19/e",
  "fffffeg14/eg24/eg28/dffffeg29/dg44/efffffffdg20/dg30/effcg17/dffffdg236/eg11/eg71/dffd",
  "g49/dg16/dg61/effffffdg34/dfeg21/eeg41/eg27/dfdg29/eeg242/"]

/-- Packed bitset 33 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask33 : Nat := sunMask% [
  "g48/dg139/dg23/dg83/dg23/dffffffffdg146/dfffffeg12/efdg20/eeg18/ddg411/eg73/eg11/dg38/",
  "dffdg221/dg20/dg17/dg18/efdg20/eeg107/eg68/dffffeg29/dg52/dg21/eg29/effdg22/dg241/dg62",
  "/eg18/dg49/dg16/dg66/dfdg36/eg22/eg45/dfffdg19/dfdg29/eg91/dg41/dg109/"]

/-- Packed bitset 34 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask34 : Nat := sunMask% [
  "ffbg41/bfffdffffbg26/bffbg24/dfbffbg14/bfffddg54/dg17/9ffffddfffdffffdg14/efffdg19/dff",
  "fdecffeg26/dffdfeeg14/cffcffeg19/efefffffbg18/dg34/afffffbg41/bg21/d9fdffdffdg33/eag16",
  "/efdcffbg24/bg23/bg297/dg59/eg12/efffefeg24/eg22/bffffffffeg27/eg22/dffcg110/bg17/bbg3",
  "1/bg26/bbg16/bg14/dg21/bg16/9bfffeg35/eeeg10/dffdffcffdg10/dfffffffeeg23/dffdffffefbg2",
  "7/efffffefbg12/efffdg21/bffffdfbdbg18/dffafag29/dfeg456/bffbffdg35/bfffdfcg76/ebfffddg",
  "59/eeg11/eg29/efffdfffdg19/dfdbdg27/eag36/dg32/dffdffdg56/dg109/"]

/-- Packed bitset 35 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask35 : Nat := sunMask% [
  "ffbfbbffdfdg21/9fdfffffffff9ffbdffffbg14/bfbg12/bdfdfdfffffffdfdfbbffbfbbff9fbbffdfdff",
  "ffffffeafbfcdffdfffdf9ffffffffdffdfefefbg29/dfff9ffbffffffdf9ffbdddfdfdffffdg12/efeeff",
  "cffeffffdg11/dfffcecefeg12/eeeffeg11/cdg11/cffffcdfdffffd9fffffdfdffffffffeaabffdfafff",
  "dfbdffffffffd9bd9g23/bfffffffefa9cfdfb9fffffffff8fbffdfff9ddffbdffdg11/bbbg21/9fddg18/",
  "eeafbeg14/bbbfffffffeffffedddfddffbfbbg26/bbbg16/bbg15/bffbfffffffffbg16/bfffffbfbbg10",
  "8/df9g16/ebg10/d9bfffffffffd9fffccfbbg14/eg16/ddbfbg14/ddffffdfff9g18/edfffbfdfbg11/bf",
  "9fceefag13/eeffefffffffefefcfdfbfbffffffefeffefdfbfdg10/dffffffffefeg11/bbg13/dcfa9eg2",
  "5/efadcddffdg14/dff9dg110/bffbg14/bbbg58/bbbg14/bfbbffbbfbfdffbdffffdfffffffffefbffffb",
  "9fffbf9ffffffffdfbd9feffbbg14/bfbbg10/99fdffdfffffffffefbffdbf99ffffbbffffdfffffffeefb",
  "bfddfb9g14/dfbffdcfefag25/efedffffb9bg10/b8dfffddfdg18/afbffffa9bg18/cfeabag25/efbbadd",
  "bg238/d9ff9g12/efbfffcdfffbg14/9bfdcfdbg14/efbg12/bd8dddfdfffffffcf9ff8fffbg134/eg19/b",
  "ffdcccg28/efffddf9g11/bffddd9ffdfddg16/eefffddfffffddfdg49/dddfdg23/bfffdfdfffffffffaf",
  "bfdffe9fffdfdg13/dfca9g15/afbg10/a9g13/dg33/bffffffffdfb9ffffffffdfbd9fdfadbg16/bbffff",
  "fffefabag22/99g108/"]

/-- Packed bitset 36 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask36 : Nat := sunMask% [
  "ffbfbfffffdg21/dfdfffffffff9ffbfffffbg29/bffffdfffffffdfdfbbffbffbg19/eefffcfffffffdg1",
  "7/eg45/df9ffbffdfffdffffdg18/dg71/dffffdffffffff9g16/eag10/dg11/dffdg35/ddg14/8g14/dg1",
  "4/bbg22/9ffdg39/bg19/dffbfbbg27/bbg16/bg46/bfffffffbg109/df9g17/bg11/dg11/dfffeefbbg35",
  "/bg24/9g23/bfffbg13/9fefefag27/efcfdg15/efffbfdg21/eg12/bg16/ag29/bg139/bg75/bbbg14/bf",
  "bbg10/bfffffdg16/bbg16/bdffeffbbg44/efbfffbf99g18/eefbfffffbg15/dfbfffffefag27/efffffb",
  "fbg11/8g26/afbg25/effefeg31/dg256/efbfffcg22/deg32/bfbfdffdfffffffcf9ff9fffbg134/eg19/",
  "bfffeeeg53/9g27/dffffffddg95/efffdffeffffdg17/eag29/ag14/dg42/dffdg46/afag22/dbg108/"]

/-- Packed bitset 37 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask37 : Nat := sunMask% [
  "ffbfbg27/9fdfffffffff9fffdg34/bg14/dfffffbfbbff9fbbffffdffffffffeffbfcfffdg17/dfefefbg",
  "45/9ffffddfffdffffdg42/dg52/dg25/eg14/dffffffffdffdg36/dg19/dfffffffffdg15/bg22/9g42/b",
  "g15/ddffdffbfbg27/bfbg16/bg46/bg119/bg17/bg11/bg11/bfffeffbbg35/bg43/eg24/efeg46/effff",
  "ffbg23/eg12/bg16/afeg27/ag24/9dg113/bg15/bbg58/bbbg14/bg13/bfffffdfffffffffeffffffbbff",
  "fbfbg10/bdffeg48/eg19/dfffffffeefbbffffb9g14/dfbfffffffbg27/efffffbbbg16/dg21/afbg25/c",
  "ffabag272/9g17/bfffcffffbg14/9fffcfdg32/ag14/9ffcg158/bfffdccg52/d9fffffdg17/efffdffff",
  "fffdfdg93/efffdfffffffdg15/dfdbg29/ag48/bg11/9g46/ebag22/99g108/"]

/-- Packed bitset 38 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask38 : Nat := sunMask% [
  "ffbfbg39/9ffbdffffbg29/bffdfdfffffffffdg11/9fbbg13/eafbfcdg17/dffffefefbg45/9ffffddfff",
  "dffffdg14/efffdg19/dfffdecffeg29/dg17/cffdfffffbg16/eeefffffag16/bfdbg31/efag16/ag14/d",
  "g15/bbg21/9fdg39/bbg16/dfddffbfbg46/bg46/bg119/9g16/eg23/d9ffffdfbbg32/dbfbg14/ddfffff",
  "fff9g18/edfffbg23/bg31/dg12/effffffffdg21/eg29/a9eg27/affffffdg18/dg110/bffbg14/bbbg58",
  "/bg16/bg13/bdffffdg16/bbg16/bdbfeg48/efffffffddg10/dfffffffeefbbfddfb9g14/dfbfffffefbg",
  "25/efefffffb9bg16/dg21/bfbffffafbg18/cffabag29/efdbg497/bffffccg28/efffdg19/ddffdg19/e",
  "efffdg61/dfdg23/bg15/afbfdfff9g19/dfdb9g28/ag48/bg20/dffdffdg33/eg22/dg109/"]

/-- Packed bitset 39 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask39 : Nat := sunMask% [
  "ffffffffdfdg73/dfdfdfffffffffdg28/eefffcg18/dg42/dg11/dffffddfffdffffdg14/eeffcg19/dff",
  "feffefeg29/cdg16/dffffffffdfffffdfdg14/dfeg16/dfddg31/efeddfdffdfffffffffcfffffffffdff",
  "ffdg38/dfddg53/effdffdg216/dfdg16/eg23/ddg39/ddg17/ddffffffffdg19/dg59/dg15/efffffdg10",
  "/dffffffffefeg27/efeg27/eg293/eg48/eg27/eeffffddg17/dfffffffeg27/efeg20/dffffdg20/eg27",
  "/efeefeg25/efffefdg503/eeg52/ddg22/eefffddg58/dddfdg39/efffdffedg52/eg105/efefeg22/dg1",
  "09/"]

/-- Packed bitset 40 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask40 : Nat := sunMask% [
  "fd57ff5f77dfffffffff77ffdddg15/7f77f75dd7f7g18/5fd7ffdddfdf5ddfdf5d57f7dd57f77f77ff7f5",
  "7f5feceff6d56f4fff7ffedfefefffffffff7f56efff67c46g20/7fd7ffeccefc6e4ffc6c46f67c47f47d5",
  "ff55f57f5ffffffeefefeff77ffcfcffefffffffef6fc6e77f65ec6f4g18/5fd7ffdfdffd6e6ff64f46fe5",
  "ef7f45f5ff55d57fd5e46df5c56f4ff77ffddcefeffffff5ef7d47e7ff67f77f7g18/5fd7ffdccedf5d4fd",
  "45cc6f65c4fff7ff7f7dd57f5ffffff4c56f4ff7fffffeffeffffff4ef6d46efff65c46dg19/5fd7ffccce",
  "dc4f6fd4dd57f77f67f6ff57d57d57ff7e46dffc5fdcffffffffdedeffffff7ef6d47ef7f6fccef4g18/7f",
  "d7fffccedcffffff7e46f67c47f57d57d55dd7ffdec6fffcd6dffff7ffcfcedfffffff4ef6dfeeffff5ec7",
  "dg19/5fffffccceff7ffffffcc6ff5cc7ff5dd7ff5dd7f5fff6g11/7ffeffefeffffff4ef6d46ef7f6fcd6",
  "d4g18/5fd7ffccdedcccffd4g12/5dd7f5dffffddefeff4cf7f4fff7ffcdeefeffffff5ef6f66ff7ffff77",
  "f7g21/7ffcceefc4c6ff64f66f65e67f65f77f5fddffdffffff7d56f4ff77ffeffefeffffff7ff7f46f77f",
  "f7d76d4g20/dfffeddedc6dffd46d56f67d57f5fd57f5fffffffe66ff7f77f7ff77ffefeefeg11/6ffffff",
  "7f66f6g18/7ff7ffeeeefe6e7ff66e67f67e67f6ff77f77f77f77f66fffe76ffffffffeffefeffffff6efe",
  "f6ffffff7f77f7g24/eeeeff7f7ff76e66f6fe67f6ff77f7fff7f5fef6dffefefcff77ffffcfdefffffffe",
  "f6d4fe7ff6fe4fd6g20/d7ffffdfddfe4fdcfe46f6fe4ff4ff57ddfffffffee6dfecf6ddfff7ffddeedfff",
  "ffffcef6dfeef7ffdce6ddg18/dff7ffcceeddccefddece6ffdce7ffddf7dd5d7ff55e46dffc56d4ff77ff",
  "cdcedeffffff4ff6d4ffffff5c4ef4g18/5fdfffcccedcfc4ff4fc46f65c47f55d57d7fddffdfecedffdde",
  "fffffffffdfedefffffffefefefefffffceeddg20/dffffcceddfccfdcfccefefccffcffffffdddffddece",
  "dfecdefcg18/cefedceffffedcdedcg18/dfdfffcecffccdcfdcceceffffffffdddfddfd57f5g14/7fffdd",
  "dfdfffffff5ff7d57ff7f75d57d5g18/7ff7ffdddfdd5d5fd5dddfff5f57f55d57d77ff7ff7ff6ff4df6dc",
  "ffffffcdfedefffffffff6ff6ff7ff5df6dcg18/5ff7ffcdfedf6ffffeffffff5df7fd5df7ddfd57f5fe66",
  "ffff57f5fffffffdcedffffffffef7d4fefff6fccedcg21/7fffccedcfffffffc46f6fc67f4fd77d55df7f",
  "f5ecfff4cf6dffff7ffcdcedfffffff4ef6df6ff7ff5cc6dg19/dfdfffefeeff4ccfdf4cc7ffdccfff5dd7",
  "ff5ff7f55fd6dfdfdedcffffffdffedeffffffdffedc7ff7f65fd7dg25/dfcedcffffff5ff6f6dff7f4ffd",
  "7d5ddfffd5ff6df4cf6d4ffffffcdfedeffffff4ef6d46ef7f6fcfedcg21/7ffccfedc4effd44cfff65cf7",
  "ff5ff7d5g108/"]

/-- Packed bitset 41 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask41 : Nat := sunMask% [
  "ffffffff7fdfffffffff77g20/7f77f7dff7g32/dfdfdf5fdff7ff57f77ff7ffff5ff5ffffff6ffffcfff7",
  "ffeffeg14/6efff7fe66g27/dfffd7f5fff6cc6f6fd57f57ddff55f5ff5ffffffeffffefff7ffcffffeg12",
  "/6e77f6deceg31/d7f7ff76fe6fefefffcfffffffddfffff5fdffffefcfffffffdfefeg13/e7ff6g31/cfe",
  "dffd7fdffcc6f6fc4ffffff7f7fdfff5ffffffff5ffdff7g26/6fddfdg33/7fd7fdfff7ff6ff6ffdff5fd7",
  "fff7f7fdfff7fdcg24/7efff6g31/dfedcffffff7efef6fc7ff57dfff5g108/dfdff5g18/effefeg12/6ef",
  "ff6g36/ddffdg13/dddff7dffffddfffffcffffcffffffcdfffeg12/efffffff77g32/5d7ff7fffffffe67",
  "ff5ff7f5g12/7f5efcff77fffffefeg12/6f7ffffd76dg28/edc7dffd76dd6fefffffffdd7f5g113/7ff7f",
  "ffff7g35/7g35/7ff7fffff7ff7ff7g11/7g14/7g22/e7ff7fe7g35/7g10/e6ffffff7g14/eg11/ddg16/e",
  "effffddfeg26/ccfeffdg12/cffffdffffdddffffdfdffffffefcfffffffdfefeg18/dfceg27/efffefddf",
  "fffeeefeg37/dfffeg13/efffffcefdg26/cffddfdffdffceffffeeffeg115/d5ff5g18/ddg16/7ff7f7df",
  "57dg25/ddffdd5d5fd7ddffffff57f55dd7d7g109/ddff5ffffffffdffdfffffffdg17/efffefccg28/cff",
  "fcfffffffccff6fceff4fdfffd7fffff5fdfff4ffedfffffffcdffdg20/cd6dg25/effeffdddfdf4fc7fff",
  "eg10/5fffff7fffffdfffdfffffffdffedg19/dfd7dg25/dffedfffffff5ffffffff7fffff7ffddg10/dff",
  "fdeffffffcffedeg12/7ff7f7fdfedg25/cffede5fffdf4cfff6fff7ff5fffd7g108/"]

/-- Packed bitset 42 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask42 : Nat := sunMask% [
  "g10/dg75/dfdg21/dffdg37/eg39/dffdg10/ddffdfddffddffffdg18/dffffeg53/dg13/efffdg14/dfdg",
  "14/dfffeg17/eg34/dffdffdg24/dg41/eg50/effeffdffdg82/dg14/dfffffdg112/dfdg21/eg17/eeg40",
  "/ddg17/ddg27/effffeg67/eg52/effffffffeg31/dfdffdg284/eg47/eeg33/ddg16/eefffffffeg26/dg",
  "18/cffffdffffdg27/efeg20/eeg33/dg497/efffefeeg32/dg13/dfffdfdfffdg24/cdg23/eg34/dddfdf",
  "fffffffeg34/dffedg49/dfffdg25/dg50/eg26/dfffdfdfffdg13/dfffdg109/"]

/-- Packed bitset 43 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask43 : Nat := sunMask% [
  "g86/dfdg43/eg25/eg46/ddffffddfffdffffdg18/dg23/decg32/dg13/efffcfffffffdg25/eg57/dffdf",
  "ffffffffeg10/dfffdg43/ddfdg54/dg300/ddg17/ddffffffffdg18/edg59/dg11/efffffffffdg104/dg",
  "268/eg47/eeg33/dg26/eg45/cfffffffffdg25/dfeg20/dffeg33/dg47/dg23/dg33/dffffdg392/ccg32",
  "/dg19/dfffdg24/ddg23/edfdg31/dfdfdg19/dg23/dfffdg19/dfdfdg56/dg86/dg17/dg109/"]

/-- Packed bitset 44 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask44 : Nat := sunMask% [
  "g44/77fffff7g36/dfffdg20/dg11/cfffffffffeg19/7ffeeg31/dffffffffdg11/dffddffffdg15/7ffd",
  "g19/77ffffdg32/d7f7ff7g28/dffffeg28/7ff7g38/7fdffffeg19/dg14/7g26/7ffdfdg33/7fd7g17/7f",
  "fffffff7ffffffffeg24/7ffff7g47/eg11/7g113/dg36/7ffff7g36/dfffdg15/dff7fffffdg11/dfffff",
  "feg82/dg14/defcff77g20/7f7g39/7ffffffffefefffffffff7g238/7g29/7g35/7g18/7g26/dg26/eg55",
  "/dffffffffdg18/eg22/deg106/efdg39/eg344/dffffffffdffdg65/dffffffffcffeg11/dg16/dffffff",
  "fcg25/dfdg31/dfdg21/dfffff7fffffffffdfffffffdg25/dg57/dg23/cg59/5fffdg13/7fffdg109/"]

/-- Packed bitset 45 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask45 : Nat := sunMask% [
  "g10/dg77/dfffdg17/dffdg11/cfffffffffeg55/dffffffffdffffffffdffdffddffffdg18/dg25/dg32/",
  "dg17/dg16/dg18/eg17/eg40/dffffefeg17/dg41/effdfdg271/dfdffdg78/dfffdg15/dg15/effffefff",
  "fffeffffeg92/defcg24/eg40/dfffffffffefeg348/eg11/dg17/effffffffeg26/dg28/dffffffdfdg18",
  "/eg22/ceg85/eg22/dg29/dfffffdfffeg341/dg11/dffdg29/effcg32/dffffffffcffefffffdfffffdg1",
  "2/dfffdfffffffcfffdg21/dfdg31/dfffdfffcg15/dg11/dfffdfffffffdffeg22/dfdg25/dfffdg25/dg",
  "11/dg11/cffedg22/edg25/dfffdfdfffdg17/dg109/"]

/-- Packed bitset 46 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask46 : Nat := sunMask% [
  "g44/77f7g32/dfff7g17/7ff7ff7ffff5ffffffffdg27/7ffff7g32/dffdg20/dffd5ffff5g11/efff7ffd",
  "g19/77g34/dffdff6ff7fffffeffffff7f5ff7fffffdff7ffffffefdfffffffffeg16/7ff7g38/6g35/def",
  "cg29/7g38/6ff7g14/7ff77fffffff77fffffffeg27/7f7g47/effffffff77f7g113/5g15/7g20/7ffff7g",
  "56/d7f7g24/eg17/7g41/eg38/efeff77g22/7g35/dg14/effffffff57g233/eg10/dfdg46/7ffffdfffff",
  "efffffeg11/57dg17/ddffffffdfffdg77/ddffffffffdg17/deg52/dg55/dg63/eg15/dfffffffffdfffd",
  "efdg62/dffdefeg17/dfddg108/7fffff7ff7ffffffdfffffffcg59/6g17/7ff7dffffff5ffffffffdffdf",
  "fffffffdg53/dffdffffffffeffeg11/d7g15/dffff7ffcfdg57/6feg21/5ffff77fdfdffffedeffffffdf",
  "ffdg66/eg12/dfffffffffdg13/cg59/eg21/dg109/"]

/-- Packed bitset 47 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask47 : Nat := sunMask% [
  "g47/7g54/7ff7fffffff7g36/7ffff7g32/dg23/dfff5ffff5g11/efff7ffdg19/77g34/dffdfffff7g26/",
  "7ffffffefdfffffffffeg16/7ff7g38/7g35/dffdg29/7g38/6ff7g17/7g17/eg29/7g59/7g113/5g36/7f",
  "fff7g56/dff7g24/eg59/eg38/efeff77g22/7g35/dg23/d7g304/eg17/d7g18/dg89/ddg27/eg517/5fff",
  "fffffdffdg89/dg24/dg61/eg21/5fffff7fffffffffdfffffffdfffdg89/dg95/dg109/"]

/-- Packed bitset 48 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask48 : Nat := sunMask% [
  "g102/7ff7fffffff7ffffffffdg27/7g37/dg23/dfff7g20/7g22/77g34/dg21/7f5ffffffffdff7ffffff",
  "efdg26/7g41/7g38/dg68/7ff7g14/7ff77g44/7g58/7ff7g129/7g20/7g61/d7f7g129/7g58/dg23/d7g2",
  "93/7g10/eg17/57g246/dg295/7fffff7ff7g14/dg77/7ff7dffffff5g11/dg90/7g20/7ffdfdg59/eg21/",
  "7fffff7ffffffffedfffffffdfffdg185/dg109/"]

/-- Packed bitset 49 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask49 : Nat := sunMask% [
  "g47/7g36/7g17/7ff7fffffff7g41/7g32/dg23/dfff7g43/77g34/dg32/dfffffffffefdg26/7ff7g38/7",
  "g35/dffdg29/7g38/7ff7g14/7ff77g46/7g56/7ff7g150/7ffff7g56/d7f7g84/eg40/eff7g23/7g35/dg",
  "14/effffffffd7g244/dg48/7g10/eg17/57g118/dg17/dg53/dg149/defdg62/dffdg132/7fffff7ff7ff",
  "ffffdfffffffdg59/6g17/7fffdg15/dg11/dg65/eg15/7g23/dfdg57/7g29/7fdfdffffedfffffffdg167",
  "/eg21/dg109/"]

/-- Packed bitset 50 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask50 : Nat := sunMask% [
  "g44/77f7g54/7g10/5g41/7g32/dffdg20/dffd5ffff5g18/dg19/77g34/dffdfffff7g23/dfffffffffef",
  "dg26/7ff7g38/6g35/dffdg29/7g38/6ff7g17/7ffffffff7ffffffffeg29/7g47/eg11/7g150/7ffff7g5",
  "6/dff7g24/eg59/eg40/eff7g23/7g35/dg14/effffffffd7g293/7g10/eg18/7g18/dfffffffdfffdg77/",
  "ddffffffffdg18/eg517/5ffffffffdffdg62/dffdffffffffeg14/d7g15/dfffffffcg59/6feg21/dffff",
  "f7fdfdffffedeffffffdg70/eg12/dg23/cg59/eg21/dg109/"]

/-- Packed bitset 51 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask51 : Nat := sunMask% [
  "ffffff7ff7g14/dg19/77g26/dg11/5fdfdfdf5ff7ffffff7g19/dffdg29/7g27/7ffffdffdffffffffd7f",
  "7ffffffffdffdg20/7fffdg19/77g34/dfff7f7fff5f57g29/efdff7g23/7ff7g27/7g10/7fdffff7f7g26",
  "/dffcff7g26/7g38/7fd5ffdff7ffffffff7ff7ffffffff7ffffffffeg24/7ffff7g24/7g17/7f7ff6ffff",
  "ffff7ff7g150/7ffff7g36/dffff7g12/7fd7f7g17/cffffffefeg57/6f6g38/eff7g21/7f7g35/dfff6ff",
  "ffd6f57feffffffff57g10/e6g10/7g63/6f7ff7ff67f7ffffffff77f7g123/effff7fffffeg48/7g10/6f",
  "fffff7g10/77g11/effffffddffffffdffedg16/7g29/7fffffffdfffffdeg14/7ddffffff7f57g14/cfde",
  "g44/5fffffffdg35/eg80/dg32/defdg62/dffdffffddg242/66ffffdg11/dfdg46/7ffffdg11/47g10/77",
  "dg43/7ff7g38/7g17/7ff7ffffffff7fdfdffffedcffffffdg17/7g37/dffdffffffdffff6g11/7ffffff7",
  "g17/cg59/4fffff7g11/7fffdg109/"]

/-- Packed bitset 52 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask52 : Nat := sunMask% [
  "g44/77g109/7g35/dg20/dg27/dg19/77g38/7f7g65/7ff7g38/7g41/7g26/7g38/7ff7g17/7ffffffff7g",
  "33/7ffff7g47/eg11/7g150/7g41/dffff7g12/7fdff7g24/efeg57/eg43/7g23/7g50/efffffffff7g238",
  "/7fffffeg59/6g18/7g11/eg14/dffeg61/dg26/dg18/eg88/eg80/dg101/dfffffdg242/6g83/eg57/7ff",
  "7g38/7g17/7ff7ffffffff7fdg15/dg17/7g52/eg18/7g17/cg59/4g17/7g113/"]

/-- Packed bitset 53 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask53 : Nat := sunMask% [
  "g45/7g26/dg11/7g17/7g52/7g32/dffdg11/7ffffffffdffdg44/7g35/dfff7g43/7g23/7ff7g27/7g10/",
  "7fdffffff7g32/7g26/7g38/7fd5fffff7ffffffff7ff7ffffffff7g38/7g24/7g19/7ff7ffffffff7ff7g",
  "192/dffff7g12/7fd7f7g128/7g23/7g35/dg11/7ffeffffffffd7g238/7g54/7g28/77g11/eg14/dfffdg",
  "77/dfffffffffdg71/dg35/eg80/dg98/dffdg248/6g17/dg65/6g11/7g45/7ff7g38/7g17/7ff7fffffff",
  "f7fffdg13/dg70/6g228/"]

/-- Packed bitset 54 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask54 : Nat := sunMask% [
  "g44/7g47/7g62/7g27/7ffffdffdg20/dg83/dfff7g43/7g23/7ff7g27/7g10/7ffffffff7g98/7g17/7g1",
  "1/7g33/7ffff7g24/7g19/7ff6ffffffff7ff7g192/dffff7g12/7fd7f7g24/efeg101/7g23/7g35/dffff",
  "ffffdfffffeg21/7g10/7g71/7ff7ffffffff77f7g128/7fffffeg48/7g10/7g17/77g26/dg91/dg15/cff",
  "eg44/dfffffffdg35/eg80/dg350/66g16/dg48/7g16/6g11/77g44/7ff7g56/7ff7ffffffff7g17/dg70/",
  "6g228/"]

/-- Packed bitset 55 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask55 : Nat := sunMask% [
  "g44/7g47/7ff7g59/7g35/dg20/dg27/dg59/7f7g41/7g23/7ff7g38/7ffffff7f7g98/7g29/7g33/7ffff",
  "7g44/7ff6ffffffff7ff7g192/dffff7g12/7fdff7g24/efeg57/6f6g41/7g21/7f7g39/effffdfff7feg2",
  "1/7g10/7g63/6f7fffff67f7fffffffff7f7g128/7fffffeg59/7ffffff7g10/77g26/dffeg88/dg15/dff",
  "eg88/eg80/dg350/66g82/67g10/77g44/7ff7g56/7ff7ffffffff7g17/dg17/7g40/dg11/6g11/7g216/"]

/-- Packed bitset 56 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask56 : Nat := sunMask% [
  "fffffffff7g34/77g46/7ff7g26/dffcfff7fffffefeg17/7fffeg31/dfffffffff7f7ffffffffdg23/77f",
  "fdfdg17/77g37/dg33/7fffff6g10/effeg14/7ff7g38/6ffffff6f6g24/ef7g11/eg59/6ffeg24/7f7fff",
  "ff7g27/7ffff7g44/7ff7ffffff7f7ff7g150/7g40/ddg17/7fdff7ffffffdg17/cfeffeg54/4f7g15/7f7",
  "ff7g12/7f5ff4ff77g20/7f7g38/d7ffff5fff6f6g20/efff7f77f7ff77g62/6f7fffff67f7fffffffff7f",
  "7g123/effff7fffffeg59/6g17/77g14/eff6fffff7ffdffeg17/7fffffeg62/5f57g11/7ffffceg23/eg4",
  "0/66g10/dg11/eg20/eg56/cffcffeg27/efdefdg65/dcfeffcg14/dg227/e7ffffdg11/ceg23/eg40/e6g",
  "11/7g14/7ffffffff7ffefeg15/7ff7g38/efffffffeg21/5fdfffdfdffcffffffdffefeg12/7g40/dffff",
  "fffff6f6ffffffffd7f7g216/"]

/-- Packed bitset 57 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask57 : Nat := sunMask% [
  "g44/77g46/7ff7g29/dfff7g25/7g35/dg11/7ffffffffdg27/dg58/dg39/6g10/effeg14/7ff7g45/6f7g",
  "134/7g27/7ffff7g44/7ff7ffffff7f7g153/7g40/ddg17/7fdff7g24/efeg57/7g17/7ffff7g12/7f5ff4",
  "fff7g20/7g40/d7ffffffff6g256/eg77/7g15/eg11/dg26/eg62/5f5g12/7g29/eg52/dg11/eg20/eg62/",
  "eg29/dffdg65/dg20/dg233/dg105/7g11/efeg15/7ff7g46/eg21/7fffffdffffcffffffdffffeg65/7ff",
  "ffffffd7g218/"]

/-- Packed bitset 58 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask58 : Nat := sunMask% [
  "g44/77g46/7ff7g26/dffdg29/7g35/dfffffffff7f7ffffffffdg27/dg19/77g37/dg39/eg28/7ff7g38/",
  "7ffffff6f7g98/7g29/7g33/7ffff7g44/7ff7ffffff7ffff7g150/7g41/dg17/7fdff7g24/efeg57/6f7g",
  "35/dffcff7g21/7f7g39/7ffffffff6feg248/7fffffeg59/6g18/7g26/dffeg23/eg62/dfdg18/eg23/eg",
  "64/eg83/eg29/dffdg65/dg248/efffffdg77/eg39/eg17/7ff7g38/eg29/5fdffffffffeffffffdg17/7g",
  "52/6g11/7g216/"]

/-- Packed bitset 59 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask59 : Nat := sunMask% [
  "g44/7g50/7g59/7g35/dg20/dg86/dg68/7ff7g45/6f7g128/7g33/7ffff7g47/7ffffff7f7ff7g150/7g4",
  "0/ddg17/7fdff7g26/eg57/6g43/7g21/7f7g44/5fff6f6g32/7g72/7f7fffffffff7f7g128/7fffffeg77",
  "/77g29/eg23/eg62/dfdg107/eg80/eg350/e7g83/7g11/7g47/7g38/eg29/7fdg33/7g50/ef6g11/7g216",
  "/"]

/-- Packed bitset 60 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask60 : Nat := sunMask% [
  "g44/7g50/7g33/7g25/7g86/dg96/7g28/7ff7g45/6f7g134/7g27/7ffff7g47/7ffffff7f7g153/7g41/d",
  "g17/7fdff7g120/7f7ff7g24/7g77/7ffff7g77/7g11/7g228/eg38/eg62/dfdg12/7g71/6g10/dg11/eg8",
  "0/eg368/cg102/7ffffeg18/7g38/eg29/7fdffffffffeg24/7g50/6f7ffffffffd7g218/"]

/-- Packed bitset 61 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask61 : Nat := sunMask% [
  "ffffff004f8400048422f2af99f99dc445c4222aa6ffffff22e2a6ff0faef5f4c44444c4fffffffa88fd44",
  "fcdff010c40820844f0dc4ffffff0f4f00ff0424effeef4fc5446f47c4af3a32g14/8f88fff4440f0004ff",
  "ffff9f99d90ff890ff5f551f11f1ff454000ff0400ff0f000e0433b7370185044c4d442efe26ffffffbbbf",
  "ffff0f04f5f444041405ffffffaa8cccg12/08f405f00506fc6f4fff4f54g13/cc544fc4d44fe6e66fffff",
  "ffe6766ffcfccfffcecfd44c4fffffffefeecfcfc54fc5444fffffffe67f6fc8f8f88cf8fefaeafbbbbbff",
  "fffffcccdefbaaaag15/afaffdfccfeaeaag20/998cf8888ffc88dff911f139bdf9b911ff3bbbbbb11f113",
  "f555d7333b33g14/3f13f5f5df5f55f7ffffff9b99db11f913ff11f319f11351551g109/0f0f00ffffff0f",
  "242022aa62208100f64554a22a22ffffffa2222fff0f00f7f6660200f4ffffffda88d888f898ffffff8888",
  "884085f2efeffea26f32222772ffffff22a3326e6776baaabaffffff222232ff2f32fff6772322b6ffffff",
  "aaabfa22fa32f67ef62a323273f733ffffff88ff880044a022e2f293d151444546226a22fffffff26222ff",
  "ff00f5f545g12/8ac9fc32fa3ff070404c44445155f1ffffff9eff8802ff4022ff222aff10ceffccaaffaa",
  "ffffff23ff2affff88f7ff5402ff2cffffffceffecf6ff5cf7ff440aff0253ff11ff8f0af4efcdf08418fa",
  "a22bf2a3faf4d54cf2ae2afffffff2a22aff8f08f5f44cf0800efffffffe8fcff0f818f09049f88f1af085",
  "1af22fa3f6ef23fffffff2ef2ff2a327f667fff6fe67fffffffa2f23ff2f67f7f667f33337fffffffaabeb",
  "f2fa3bfbbaebfa226ff66f6f888ff998cffba88cfdaaaafb8999ffffffffbaaafbffffffebaaffffaffdfd",
  "fcfdfcccfdffffff8a88f98ff8f9f999ff8888f9ca8ffd140f44544f4410040032a222f4c5465f45c47a3a",
  "22ffffff362222ff0f00fdf5c4140004ffffffbabaea12f830ff3042ff00015005f04f6f444f6f447f7ff5",
  "ffef664fff445f6f45ff6f66ffffff6f6f66ff6f44ffff444f6f4cffffffdfffdfefffdcffff4f4f6f44cf",
  "ffcc988f8854cf44100400f3a23f10850074454f362a22ffffff3223a2ff8f2af5f444554444ffffff9a88",
  "f8fffffff21440ffffff500501f37f33ff7f33f7fff7f3b333f7bff3f77777g13/3333fff3f33f7f7f7g13",
  "/bbffbf3fb3bfbfbfbfb33f3f37733fbffaa89ff8889fc88abfaaa89ff98cdfdccg12/abfefaffff99fdfc",
  "dc9bfb8dfffffffbfac889fa98ffffff9df88cc9ff88f0cf80ffffff08cf80ffffff66efe666effea2ffa2",
  "ffffff2eefa2ffcf88ffffc420cf84ffffffceffccfffffff0dfc008cf8040ff80010f042f6ff244444422",
  "e7a3008588676f6622fefafffffff22622ff0ff0f5ff44000404ffffff8aacc888fcd8f214402a0408ffff",
  "ff8fcf180fcf000f8f08ffa3220f81004fc544g12/afa222ff8f00fff446fff004ffffff8fa8cf0ff810ff",
  "90f08f80024fc54f199f19ffffff1884802af22208c1044cc746aaaa2fffffffaaaaafff9f81fdf4540880",
  "04ffffff8a8cc808f818ff9040098828498511000f10114ff00f0402f2f22200c1005445446e6e66ffffff",
  "222222ff2f22f7ff44008004ffffff8e8acac4ff54ffffff082400f00700"]

/-- Packed bitset 62 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask62 : Nat := sunMask% [
  "ffffff004f8400048422f2af99f99d4445c4222aa6ffffff2222a6ff0fa6f5f4c44444c4fffffffa88fd44",
  "fcdff010c40800844f0584ffffff0f4f00ff0420effeef4fc5444f45442f3a32g14/8f88fff4440f0004ff",
  "ffff9f99d90ff810ff5f551f11f1ff050000ff0400ff0f00040433b73701850444454422fe26ffffffbbbf",
  "bfff0f04f5f444001405ffffff8a8cccg12/08f405f00506fc4f4fff4f54g13/cc544fc4544fe6e66fffff",
  "ffe6766ffcfccfdfcecfd4444fffffffefcecfcfc54fc5444fffffffe67f6f88f8f88cf8fafaeafbbbbbff",
  "fffffcccdefbaaaag15/afaffdfccfaaaaag20/998cf8888ffc88dff111f1399df9b111ff3bbbbbb11f113",
  "f55557333b33g14/1f13f5f5575f55f7ffffff9b99db11f913ff11f319f11351151g109/0f0f00ffffff0f",
  "042022a222008100f44554222a22ffffff22222fff0f00f7f6660000f4ffffff9a88d888f898ffffff8888",
  "884005f2efeffe226f32222732ffffff22a332666776baaabaffffff222232ff2f32f7f677232236ffffff",
  "aaabfa22fa32f676762a323273f733ffffff88ff8800442022e2f211d111444546226a22fffffff26222ff",
  "ff00f5f545g12/8ac9f832fa3ff050404c44445155f1ffffff9aff8802ff0022ff2202ff10ceffccaaffaa",
  "ffffff23ff22ffff88f7ff5402ff24ffffffceffecf6ff54f7ff440aff0253ff11ff8f0af4cf4df08418f2",
  "a22bf2a3faf4d54cf2aa2afffffff2a22aff8f08f5f44cf0800efffffffa8fcff0f818f09049f88f1af085",
  "1af22f23f26f23fffffff2af2ff2a323f667f7f6fe67fffffff22f23ff2f23f7f667f33337fffffffaabeb",
  "f2fa33fbbaebfa222ff66f67888ff998cffb888cf9aaaafb8999ffffffffbaaafbffffffabaaffff8ff9fd",
  "fcfdfcccfdffffff8a88f98ff8f9f999ff8888f9c88ff9100f00544f4410040032a222f4c5465f4544323a",
  "22ffffff322222ff0f00f5f544100004ffffffbabaea10f830ff1042ff00015005f04f6f444f6f445f7ff5",
  "ffef664fff445f6f45ff6f66ffffff6f6f66ff6f44ffff444f6f44ffffffdfffdfcfffdcffff4f4f6f44cf",
  "ffcc988f88544f44100400f3a23f10810054454f322a22ffffff322322ff0f22f5f444554444ffffff9a88",
  "f8fffffff01040ffffff500501f33f33ff7f33f7fff7f3b333f3bff3f77777g13/3333fff3f33f7f777g13",
  "/bbffbf3fb33fbfbfbfb33f3f33733fbffaa89ff8889fc88abfaaa89ff98cdfdccg12/abfafaffff99fdfc",
  "dc99f98dfffffffbfac889fa98ffffff99f888c9ff88f0cf80ffffff00cf80ffffff66efe666eff622ffa2",
  "ffffff22efa2ffcf80ffffc400cf84ffffffceffccfffffff0dfc008cf8040df80010f002f6ff244444422",
  "a72300850067676622fef2fffffff22622ff0ff0f5ff44000404ffffff8a8cc888fc98f01440080400ffff",
  "ff0f8f100fcf000f8f00ffa3220f81004fc544g12/2fa222ff8f00fff446fff004ffffff8f88cf0ff810ff",
  "90f00f80024fc54f199f11ffffff1884002af2220881004cc5462aaa2fffffffaaaaafff9f01fdf4540880",
  "04ffffff8a88c808f810ff9040098020498511000f10114ff00f0402f2f222008100544544666e66ffffff",
  "222222ff2f22f5ff44000004ffffff8a8aca44ff54ffffff080000f00700"]

/-- Packed bitset 63 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask63 : Nat := sunMask% [
  "g10/dg14/9fd9ffcfddg14/ag14/dg22/ddffdffdffbffffffbfdg19/eg10/defffffeg29/effeffffffff",
  "bffffb9ffffbffffffdffff9fffffd9fff9d9fff9fffffffbfffbfffffffceffdffeg12/bg15/8fbcbdfff",
  "fffbfffddg12/cffc9dffbfbfffffdfffffdg16/dddg40/ddg11/dfffddg23/df9g23/dffdffffeg27/efe",
  "eg26/cfafffdfffffbbffbbbbffbbffffffbfffbbg10/dg29/dg17/dbddff9bg13/9ffdg109/9ffff9g18/",
  "acfff9fefffdeeefffffffffeabg15/8aafffffffffdffff99dg10/c8aff9f9bffbg126/affefb9bffdbce",
  "fdffeeeg13/bg11/dg13/8aefffbffffff9ffdbccecdg153/eg70/bffbbfffffbg13/affbffefffffeg11/",
  "abfbbg13/bg11/afffbg13/abg15/9g11/aafefb99fdfffffffffeefffffffffebbg14/dfdecffffffff8a",
  "eefdfffdfbfdg11/bbfffffffdg16/effffffffdffddg31/ddfdddfffffffffeffdffdg14/ddfffdg109/d",
  "ffddffffddfffffffbfebff8fd99fefffffeeg10/effbbg25/beef9fffffffbffd9g13/bffbbg43/bffbg2",
  "6/bg15/bfffffbg12/bbff9fffffffbbg10/ddfdg30/dfbfffbffffffffbfeffbfffbfffffffddfc9fd9ff",
  "9ff9ff9g32/eg11/eg14/dff8ff9g11/dffffffffdffdff8effff9ff9g19/eeg10/efffffeeg26/dfdeefd",
  "dffffffffefddddfddfffffddeeg14/bbg16/bfcffdf9cg17/efbfbbg15/ebg13/bfffbbfffff9fffcbbdf",
  "ffff99fffbg12/aafeff88fdffccg16/eabg15/89afffffffffaaeefbg12/c9acffd9bffbf9fff9fbfff9f",
  "ffffffaffbbfcfd99fdfddg14/afffbg10/dffdecddfffffffeeefbfdg12/bdfff9bf9d"]

/-- Packed bitset 64 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask64 : Nat := sunMask% [
  "g10/dg20/eg17/ag37/ddffdfffffbffffffbfdg19/eg11/eg53/bg11/dffffdffffffdfff9d9fff9g19/c",
  "fffdg15/bg20/dg24/cffc9dffbfffffffdfffffdg77/dg25/9g23/dffdffffeg57/dfffffdfffffffffbb",
  "bfffbbg70/dfffff9bg16/dg109/dffff9g42/ebbg17/bfffffffffdg17/cbfff9fbbffbg126/eg11/eeff",
  "ffeeeg39/eaffffbg365/eefeg15/eefffffffffeg29/cefefffffffffdg233/dfffdfffffdg41/bg29/bf",
  "ffffffbfff9g13/bffbbg73/bg15/bg19/bff9g19/dffdg45/bg16/dffcdfdbff9g38/eg11/eg17/bg23/d",
  "g11/bg117/bg24/cg17/efbffbg30/bg10/bfffcfbdffffff9g19/eg27/bbg16/9g29/bffffffbffff9fff",
  "9fbfff9g21/ddg14/afffbg45/dfffbbf9d"]

/-- Packed bitset 65 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask65 : Nat := sunMask% [
  "g10/dg38/eg37/ddffdg14/dg102/dfffffddffffdg12/bg31/bg17/bcfdffffffbg17/cffcfdffbg13/dg",
  "16/dfdg57/ddg25/9g26/dg34/eg27/cfffffdfffffffffbfbg75/dg23/dg109/dffffdg18/adfffdfffff",
  "dg13/bbg16/aafffffffffdfffffdg155/bbg26/bg25/aag245/bffbg20/bffbg20/abfbg14/bg11/bg17/",
  "ag16/dg11/eefeffddg52/cefefffffffffdg233/dfffdfffffdfffffffbfebff9fdfdg19/effbg28/efff",
  "ffffffbfffdg13/bffbg74/bg185/eg17/cg23/dg87/dg10/dfdffddfffffdg17/bg17/bfdffdfddg19/bf",
  "bg46/cbfdfffffd9g16/eafeffdfffffdg18/bbg16/9g10/eafeg14/c9ffffffbffff9fffdfbfffdffffff",
  "faffbffdff9dffffdg14/ag18/effdg31/bff9d"]

/-- Packed bitset 66 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask66 : Nat := sunMask% [
  "g10/dg14/dfddg20/eg37/ddffdffdg11/dg102/dfffffd9fff9fffff9g11/bg11/dg15/bg15/dffdfdg24",
  "/dffc9dffbfbfffffdfffffdg77/dg25/bg89/dfffffdfffffbbffbfbbffbg23/dg29/dg17/dffdg130/df",
  "fffdg43/bbg15/dg11/dfffffddg154/bbfffffffdg30/dg13/aag11/9ffdffefcdg224/bffbg20/affbg2",
  "0/abfbg26/bg17/ag16/9g12/bffff9g24/bbg27/cefefffffffffdg11/bbfffffffdg25/dfffdg31/ddff",
  "ddg12/dg17/dffffdg109/dffddffffddg13/8fdfdg19/eg29/bg11/bg17/bffbg44/bffbg26/bg137/9ff",
  "9g44/eg14/dffdffdg11/dffffffffdffdffaffffffff9g65/dfdfffddg10/dfddfddffffffdfeg14/bg17",
  "/bfcffdfddg64/dfffcbfdfffff9dg23/efdg21/ebg15/dg11/aefeg14/dffcffdfbg111/"]

/-- Packed bitset 67 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask67 : Nat := sunMask% [
  "g10/dg14/dfddg58/ddffdg14/dg30/dg53/bfffffbg11/dfffffdg112/dfffffdg77/dg25/bg105/bbbff",
  "fbbg22/dg47/dfdfffdg127/dffff9g18/bg24/bbg15/9fbfffffffffdffffbg12/dafffbfbbffbg132/bf",
  "fffffffdg44/eaeg13/dffefcg356/9g24/bbg16/dg10/cafefffffffbfdg11/bbg220/dffddffffddg13/",
  "9fddg24/bg29/bfffffffbfffbg16/bbg89/bg19/bff9g19/dffdg32/bfffbffffffffbg16/dffddfdbffd",
  "ffbffbg62/bffbg11/dffffffffdffdg11/bg81/eg16/eg14/bbg18/eg63/bffffffbffffbbffffffddfff",
  "bg21/dg22/bg15/9dg28/dfffffdfbg111/"]

/-- Packed bitset 68 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask68 : Nat := sunMask% [
  "g10/dg19/ddffdg31/dddfdg13/ddffdfffdfdfddffdg39/dffdg47/dffffffffdffdffdffdffdffdcffff",
  "dg18/cffffdffdffdg30/cfdffdffffffeefefdg12/cefefdffdffffcefffffdfdg14/cfffdfdffddg13/e",
  "eg17/eefffffffffefefdfdffdffddfddg13/ccg29/dg33/eeeg27/cfcfffdddg13/dg71/dffdg11/dffdf",
  "fdffdg109/cfdffdg13/eeeffeeffffffdfddg30/cecefdffffffdffeddddffdg14/ddfffeg23/eeg23/ee",
  "eg26/eeg16/eeg20/dffffffffeeefffffffdfddfdg14/eeeg26/eefffdfffffffdffddg122/eg16/eeeff",
  "feg23/eeeg27/eg17/eeg10/eg23/eg23/eeg46/eeg15/dfdfffffffffeeeeffddg24/eeg26/cefeffdfff",
  "fffddfffcfdfffdfdffddcdfffdfdfddffffffffeefffeffffdfdffdg14/eeg14/dcceddfffffffefeffdg",
  "13/cefddddffdfffffdg14/efffdfffdddffffdg30/dfefddffffffdfffdfffffdfffffdg21/dfddffffff",
  "ffeefffcfffdffffdg14/eg17/dceddfffffffefffdffffffffdfddg229/ccg46/eeg16/dffddg10/ddfff",
  "ffffddfddfccffdfdfffdcdcffdg12/eeefffccffddg19/eg16/cccffdffffffefffddddffdfffdfddeeg1",
  "2/dg17/efffdfffdfdfdg36/edfffffffdffedg13/dfeedfffdfdfddg16/eefeffceffdfddg17/eeeg14/c",
  "feedfffffffcefedfdfffdfffffdfcdeeffdfffdg109/"]

/-- Packed bitset 69 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask69 : Nat := sunMask% [
  "g10/dg20/dffdg53/dfffffdg108/dfffffdfffffddffffdg60/eg11/eefffdg12/cefefdg16/dg18/dg58",
  "/dg21/eg63/efeg27/cfefffdg87/dffdg20/dg109/dffffdg18/eg10/dg30/eeeg15/ddg151/effffffff",
  "fdg46/eeg14/dg278/eg47/eg16/dg11/eefeffddg52/cefefffffffffdffffcfffffdffffdffffffdg14/",
  "eg59/effdg17/dffffdg119/dfffffffffefffdfffdg19/eg33/dg11/dg230/eg46/eg41/dfffffdg28/ee",
  "g46/eeeg13/dfddffdfffffdfeeg34/dfffffdg65/dffeffffffffdg17/eefeffdfffffddg34/eg11/eefe",
  "g14/cdeg117/"]

/-- Packed bitset 70 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask70 : Nat := sunMask% [
  "g10/dg73/dfffdfffdg98/dffffffffdffdffdffdffdffddffffdg77/dg13/efffdg14/dfdg14/dg53/eff",
  "fffdffdffdfffdg110/efffffdg85/dffdg11/dffffffffdg109/dfdffdg18/eg59/ddg18/dg82/eg38/dg",
  "38/eg28/eefffdg11/dg277/eeg46/eeg17/dg15/ddg24/eg27/cefefffffffffddfffffffffdfdffddfff",
  "ffdffffdg38/eg28/efeg460/dg46/eeg40/ddffffddg33/cdffdg20/eg34/ddffdfffdffffeg34/dg53/d",
  "ffeg22/dfffdg48/eg28/eefeffdfffdg13/dfffdg109/"]

/-- Packed bitset 71 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask71 : Nat := sunMask% [
  "g10/dg77/dfffdg98/dffffffffdffffffffdffdffddffffdg77/dg12/dffffdfffffffdffffffffdg74/d",
  "ffdffdg17/ddg101/dg85/dg14/dffdfffffdg109/dfdffdg78/ddffdg14/ddg194/dfffffffdg281/eg82",
  "/dg25/eg27/dg12/dffffdg11/ddffffdfdg41/eg50/dg30/dg53/dfffdfffffdg344/ddg46/eeg31/dfff",
  "fffffddffffdfffdfdfffdg24/cdffdg20/eg34/ddffdfffdg39/dg53/dfffdg13/dfffdfffdfdfdg23/cf",
  "ffdg20/eg28/dfffdfdfffdfffffffddffffdfffdg109/"]

/-- Packed bitset 72 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask72 : Nat := sunMask% [
  "g10/dg77/dfffdfdg108/dfffffdfffffddffffdg26/dg33/dfdg14/dg12/dffffdg16/dg14/effffffffd",
  "dg13/eeg17/eg10/effffffffdfffffddg13/dg65/eeg33/dg15/dg71/dg133/dffffdg26/dffdg30/cecf",
  "ffffffffdffffdddg18/dg143/dg46/efffdfffffffdffddg253/eg23/eg47/eg16/dfdg15/dg25/eg27/c",
  "efefffffffffddfffcg17/dfffddg38/eg15/ddffdg10/effdg17/dffffdg118/ddg13/cg23/eg33/dg11/",
  "dg229/dg47/eeg16/dffdg11/dffffffffddfddfcfffdfffffdg25/cffdg37/cccg13/ddddffdfffdffdfe",
  "g34/dfffffdfdg36/eg26/dffeffffdfffddg23/effffddg17/eeg15/cfefffffffffeefeffdg11/cdfeff",
  "dg113/"]

/-- Packed bitset 73 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask73 : Nat := sunMask% [
  "fffffffdffddfffffff7f7fffdffdff77ff7g13/7f7g33/dffdffff7fffdf7f5ff7ff7g11/dfff664fffff",
  "fffefeeg59/4fffff7fff7f5fff77555ffd5f5ffdfddffdf7fffffdddffffd5fd7g60/5df7d5ffffffff7f",
  "5fff7f5g14/eeffeff7f55g13/e677eg31/eff5ffef7f7ffffffff77f7fdg10/efffeg85/dddfffff7f5ff",
  "fdfdff55g16/55fdg47/df77ff57fffff77dff57775g111/5f7fd5ffffffff7ff7f7g11/75fddg42/dfffd",
  "fddffdg13/55dff7g120/745fe477f7ffffdfff775757g48/77ff7ff4f6f76cf644g18/66ff677fff7g62/",
  "6ff7ff7fff7eeffeff7ff77g13/ef6fffffffffefffef7f77g16/67eg31/6ff7efffffffeff7ef7f7fff7f",
  "ffff7ff7ffffffff7ff7ffeffeff777g16/7g34/6ff7ffffffffef7fff77f7fffffffdddfffecdefffffff",
  "fdg25/eeg26/dg12/dffffcg11/55fffd55df5df5f64f7ff77fffffff5fd7dg14/7e67g31/77ff77fff6f7",
  "fffe45dddffdff7ff5ff7f7dg20/7ff5g14/eg31/dfffffddg11/7g12/5ddf5d5d57fdfff77fffcffe7f57",
  "5g14/e6ffeg39/7ffffffffdddfddf7ff77ff7f7ffffff7g13/77777g13/7f77g46/7g117/5ffd5fffffff",
  "ddffdfffffffeefeg20/eeffeg28/dffffffff7fffffcffc4f5ffd5f77f77ffffffe67ff6fff7fffeeffef",
  "77ff7g13/76f7eg30/effffef7fefffef6ffffffffdffffd5fdf5ddfdfccfff77fdffffedfdffdg15/77g2",
  "5/dfffdg10/6f7dff6465fd75fdg11/dcdefefffffffecffeg19/eeeg26/dffffffdfffefffeffcdfeffdf",
  "dg111/"]

/-- Packed bitset 74 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask74 : Nat := sunMask% [
  "g10/dg14/dffdg56/dffdg137/dg23/dg61/dfffddg16/dg14/effffffffddg13/eeg37/dg121/dddg13/d",
  "g20/dffdg47/dg14/dffdg193/dfffffddg17/ddg143/dg58/dfffffdffddg247/effeg85/dfdg15/dg25/",
  "eg27/dg12/dg46/dfffdg15/eg50/dddg118/dfdfddg20/dfdg14/eeg301/eg20/eeg31/dg14/dfffffdff",
  "dg26/eg106/dfffffdfdg67/dfffdfdg26/eg23/eeg27/dg17/ddffffdfdg111/"]

/-- Packed bitset 75 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask75 : Nat := sunMask% [
  "g10/dg77/dg120/dg30/dfffffffdg63/dffffdg16/dg18/effffddg52/dg31/eg105/dg71/dg17/dg147/",
  "dfddg46/dfdfffdg15/dg125/dffcg14/dg60/efffffffdg129/eg13/eg21/eg176/eg11/dg26/eg44/dg1",
  "7/dfdfdfffffdg13/dfdfdg16/eg41/effffffdfffdg38/dg46/dfffffdg33/dffdg11/effffdg303/dffd",
  "g64/dg18/dffffdg13/eg111/dcg11/effdffdg46/dg10/effffffdfffdfdg217/"]

/-- Packed bitset 76 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask76 : Nat := sunMask% [
  "g242/dg110/eg63/7f7g24/eg103/dfffff7g69/7g17/7f5g195/dg17/7fdff7g122/7ff7g77/7g29/7g77",
  "/7g11/7g231/eg98/dfdg12/7g71/6g10/dg11/7g125/effeg320/eg102/7ffffeg57/eg29/7fdffffffff",
  "eg11/eg63/6f7ffffffffd7g218/"]

/-- Packed bitset 77 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask77 : Nat := sunMask% [
  "fffffffdffdg14/dffdg59/dg34/eg12/eg86/dffffddg10/ddg107/efffeg58/dg31/efffeg101/dffddg",
  "73/dg356/ddffdg73/dg137/eg11/eg107/effeg92/ddg76/dg29/dfecg86/dg141/eg397/dg16/eefffef",
  "ffffffefffeg92/dfccg11/eg74/dfdg30/eg186/"]

/-- Packed bitset 78 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask78 : Nat := sunMask% [
  "fffffffdffddfedg10/dfdddg35/dg19/dfddffddfddfefeffffddccg10/ddfffffefffffffffddcg39/d9",
  "cg15/d9dfffffffffdfdfffddcdfffdfffffdfcedfcfffffffcffdfcdffddg29/efcedfedffffffeeffceg",
  "12/dffccdffefefffffdfffffddg16/eeffffddg28/eg18/effffdg15/effffdffffbbffbfefbfag49/eaf",
  "fag21/9fdfffffffddcdff9fff9f9bff9f99dfffffffff99ff9ffddfdg29/dg13/bfffdfdfffdfff9g123/",
  "dffffdffffffbfbfffffffffbffdfffffdg32/9f9cfcffffffdffffeddfdffffffffd8fdfeddddg123/8df",
  "feffffffbbfdffffddg44/aafffefffffff9ffdffcfcdeg16/bffffffffbffbfbffffeg37/bffeg11/eeg1",
  "3/bffag18/dffffbcffffbg10/dfdg28/edfffdaeg10/effffdfdg11/effcdfefbffbfffffbg11/bffaffa",
  "g35/efffbfbffffffffag11/bbffffafeffffffefffffffbfffffad9fffffffff8g42/ddeffffffffcefff",
  "fdffffdfddfffffffffefefffffffddfffffffdffcg13/dfffdg29/efddffccg10/eedffffdg10/edddfff",
  "cg108/99ff9dddffdd999f9dffffbf98ff9cg36/dddccefffffffbfffefffffffb9g16/bffbfffffbg68/b",
  "g137/9ff9ffffffffaffag11/eg35/cdfaffafffffffdfffcffffffffbdfddd8ff8fffffff9dffddffffff",
  "cedfdeffffbffcfd9cg34/dd9e9fbcffffff9efffeddfdddff9ffdfefddfffffff9fffbfbfffff8f9facff",
  "ffbfcffdfcdfdffdg28/eg23/bffffffdfffcaecfcdff9dfffdg19/efdfcg36/8d9ffcffffff8efffeffff",
  "fdffffffddfcfedffdfdg108/"]

/-- Packed bitset 79 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask79 : Nat := sunMask% [
  "g10/ddfeg11/dfdfdg58/dfffffddg10/ddg29/dg71/dfffffdg112/dfffffddg76/dg25/bbffffefbfeg5",
  "0/bg40/bfffbfbbffbf99g10/99ffbg53/dfdfffdg356/8g10/bg53/eag11/bffdffefcg18/bg13/bg42/b",
  "g14/eg14/bffag119/bg23/ag35/efffbfbg43/bffffffdg10/8g42/dg10/ceffffdg27/dffffffffdffcg",
  "47/efdfffddg10/eg19/dffffdg108/ddfffddffffd99fffdffffff99g65/bg20/bg212/9ff9g11/ag11/e",
  "g35/effbffbg11/dg11/dg13/bg11/eeg52/bfbfbg21/bffffeg14/bfffffffbfbfbfffffffeg39/eg23/b",
  "g11/afffffff9dg23/efdg38/9dbg27/dffcffdg113/"]

/-- Packed bitset 80 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask80 : Nat := sunMask% [
  "g10/ddg13/dfdddg58/dfffffddfefeg35/dfdg71/dfffffddfffdfffffdg23/dg31/dffffdg10/dg13/df",
  "fdddg10/dfffffdg23/ddg52/dg20/dg65/effeg23/dfffffffdfffffffffdg29/dg47/dfffffdg127/dff",
  "ffdg60/dffffdffffffdfffffdg164/dg44/eeg14/dffcfcdg185/eg11/eg53/eg68/eg34/cg42/dfeffff",
  "ffffceg58/dfffdg31/ddffcdg10/efdg17/dffffdg114/dfffddg13/dfffdg295/dffdg65/eg11/cg11/d",
  "dfcg77/eg29/eg34/cffdfddg64/dfffdefdfffffddg23/efdg38/cg11/dg17/ddfcffdg113/"]

/-- Packed bitset 81 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask81 : Nat := sunMask% [
  "fffffffdffddfeg11/dffddg67/efeg36/dg59/dg17/dg11/dfdfffdg12/dg52/dg35/ddg17/eg58/dg35/",
  "eg50/eg50/dffddg10/dffdg53/dfffffdg356/cdffefffffffffdg69/efefeg106/eg78/eg29/eg31/eff",
  "eg70/eg21/ddg106/dffcg85/dg119/ddfffdddfffdfffffffdfffdg307/eg106/eefffefffffffefffeg3",
  "7/efffeg25/eg34/eg75/eeg33/dfeg36/effffeg27/efedg113/"]

/-- Packed bitset 82 in the quad geo2r11pos y certificate. -/
noncomputable def certificateQuadGeo2R11PosYMask82 : Nat := sunMask% [
  "fffffffdffddfeg11/dfdfdg35/dg31/efeffffffccg10/dg77/9g17/dg113/dfffffddg76/dg25/bbffbf",
  "ffbfag77/dfffffffffefffbfffbfffffff99g10/99ffbg53/dfdfffdg356/8g10/bffdg50/eag17/efeg1",
  "8/bg13/bffffeg52/eeg13/bffag18/dfffffcg47/dg23/dg11/effeffffbffbg23/ag50/ag17/bfefffff",
  "fefffffffbffffffdbfffffffff8g53/ceg22/efeffffffffdfffffffdffcg65/eeg18/dffffcg115/dfff",
  "d99fffdffffff99g65/bg20/bg306/dg12/bg11/eefffeg61/efffeg13/eg10/bfffbfffffffbfbfbfffff",
  "ffeg75/aeffffff9dfffdg21/dfcg59/dfffffffffeffdg113/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R11PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R11PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R11PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R11PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R11PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R11PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R11PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R11PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R11PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R11PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R11PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R11PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R11PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R11PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R11PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R11PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R11PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R11PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R11PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R11PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R11PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R11PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R11PosYMask22
private noncomputable def m23 : Nat := certificateQuadGeo2R11PosYMask23
private noncomputable def m24 : Nat := certificateQuadGeo2R11PosYMask24
private noncomputable def m25 : Nat := (sunMask% ["g2592/"])
private noncomputable def m26 : Nat := certificateQuadGeo2R11PosYMask25
private noncomputable def m27 : Nat := certificateQuadGeo2R11PosYMask26
private noncomputable def m28 : Nat := certificateQuadGeo2R11PosYMask27
private noncomputable def m29 : Nat := (sunMask% ["g2592/"])
private noncomputable def m30 : Nat := (sunMask% ["g2592/"])
private noncomputable def m31 : Nat := certificateQuadGeo2R11PosYMask28
private noncomputable def m32 : Nat := certificateQuadGeo2R11PosYMask29
private noncomputable def m33 : Nat := certificateQuadGeo2R11PosYMask30
private noncomputable def m34 : Nat := certificateQuadGeo2R11PosYMask31
private noncomputable def m35 : Nat := certificateQuadGeo2R11PosYMask32
private noncomputable def m36 : Nat := certificateQuadGeo2R11PosYMask33
private noncomputable def m37 : Nat := certificateQuadGeo2R11PosYMask34
private noncomputable def m38 : Nat := certificateQuadGeo2R11PosYMask35
private noncomputable def m39 : Nat := certificateQuadGeo2R11PosYMask36
private noncomputable def m40 : Nat := certificateQuadGeo2R11PosYMask37
private noncomputable def m41 : Nat := certificateQuadGeo2R11PosYMask38
private noncomputable def m42 : Nat := certificateQuadGeo2R11PosYMask39
private noncomputable def m43 : Nat := certificateQuadGeo2R11PosYMask40
private noncomputable def m44 : Nat := certificateQuadGeo2R11PosYMask41
private noncomputable def m45 : Nat := certificateQuadGeo2R11PosYMask42
private noncomputable def m46 : Nat := certificateQuadGeo2R11PosYMask43
private noncomputable def m47 : Nat := certificateQuadGeo2R11PosYMask44
private noncomputable def m48 : Nat := certificateQuadGeo2R11PosYMask45
private noncomputable def m49 : Nat := certificateQuadGeo2R11PosYMask46
private noncomputable def m50 : Nat := certificateQuadGeo2R11PosYMask47
private noncomputable def m51 : Nat := certificateQuadGeo2R11PosYMask48
private noncomputable def m52 : Nat := certificateQuadGeo2R11PosYMask49
private noncomputable def m53 : Nat := certificateQuadGeo2R11PosYMask50
private noncomputable def m54 : Nat := certificateQuadGeo2R11PosYMask51
private noncomputable def m55 : Nat := certificateQuadGeo2R11PosYMask52
private noncomputable def m56 : Nat := certificateQuadGeo2R11PosYMask53
private noncomputable def m57 : Nat := certificateQuadGeo2R11PosYMask54
private noncomputable def m58 : Nat := certificateQuadGeo2R11PosYMask55
private noncomputable def m59 : Nat := certificateQuadGeo2R11PosYMask56
private noncomputable def m60 : Nat := certificateQuadGeo2R11PosYMask57
private noncomputable def m61 : Nat := certificateQuadGeo2R11PosYMask58
private noncomputable def m62 : Nat := certificateQuadGeo2R11PosYMask59
private noncomputable def m63 : Nat := certificateQuadGeo2R11PosYMask60
private noncomputable def m64 : Nat := certificateQuadGeo2R11PosYMask61
private noncomputable def m64c0 : Nat := certificateQuadGeo2R11PosYMask62
private noncomputable def m65 : Nat := certificateQuadGeo2R11PosYMask63
private noncomputable def m66 : Nat := certificateQuadGeo2R11PosYMask64
private noncomputable def m67 : Nat := certificateQuadGeo2R11PosYMask65
private noncomputable def m68 : Nat := certificateQuadGeo2R11PosYMask66
private noncomputable def m69 : Nat := certificateQuadGeo2R11PosYMask67
private noncomputable def m70 : Nat := certificateQuadGeo2R11PosYMask68
private noncomputable def m71 : Nat := certificateQuadGeo2R11PosYMask69
private noncomputable def m72 : Nat := certificateQuadGeo2R11PosYMask70
private noncomputable def m73 : Nat := certificateQuadGeo2R11PosYMask71
private noncomputable def m74 : Nat := certificateQuadGeo2R11PosYMask72
private noncomputable def m75 : Nat := certificateQuadGeo2R11PosYMask73
private noncomputable def m76 : Nat := certificateQuadGeo2R11PosYMask74
private noncomputable def m77 : Nat := certificateQuadGeo2R11PosYMask75
private noncomputable def m78 : Nat := certificateQuadGeo2R11PosYMask76
private noncomputable def m79 : Nat := certificateQuadGeo2R11PosYMask77
private noncomputable def m80 : Nat := certificateQuadGeo2R11PosYMask78
private noncomputable def m81 : Nat := certificateQuadGeo2R11PosYMask79
private noncomputable def m82 : Nat := certificateQuadGeo2R11PosYMask80
private noncomputable def m83 : Nat := certificateQuadGeo2R11PosYMask81
private noncomputable def m84 : Nat := certificateQuadGeo2R11PosYMask82

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [22273, 6804, 50287, 44113, 44132, 187309, 33945, 63749, 50326, 158446, 39835, 70569, 44204,
    59177, 64006, 44340, 292, 42002, 22673, 65781, 105814, 40229, 28163, 68787, 67999, 78545,
    107651, 489, 81332, 87394, 471, 29571, 183026, 66011, 118264, 188647, 27970, 50726, 50859,
    81474, 65955, 25712, 68316, 7276, 34185, 106614, 68341, 22770, 64094, 28464, 31814, 141762,
    135911, 125086, 25584, 90900, 98938, 50604, 29408, 68441, 40931, 31375, 28090, 84509, 41328,
    50992, 51091, 65946, 108813, 64256, 18217, 70748, 22837, 1134, 33684, 25920, 158926, 80747,
    60227, 231723, 60136, 108778, 91734, 91765, 184708, 51221, 24167, 64334, 44699, 125026,
    108851, 7898, 31513, 84518, 7907, 22991, 183207, 65900, 51321, 172807, 151003, 65994, 1154,
    28958, 72464, 42430, 72935, 198786, 188791, 225211, 23305, 108892, 8851, 61002, 92195, 1060,
    108911, 29166, 227410, 91875, 73767, 113367, 99345, 101055, 108599, 52060, 120970, 92101,
    107738, 71260, 51812, 66181, 138558, 244148, 61326, 109046, 81671, 69408, 108876, 64352,
    28736, 108922, 119984, 151587, 60400, 66713, 51997, 52449, 187697, 151926, 61482, 92052,
    108959, 107716, 138068, 102225, 60476, 42625, 26063, 66831, 151165, 82253, 53845, 92799,
    23514, 164821, 92875, 66570, 103047, 188888, 18878, 93446, 91368, 115805, 19617, 206279, 9725,
    34746, 46487, 32223, 60489, 121362, 102240, 80900, 102265, 9851, 129624, 96489, 86626, 129931,
    107306, 54349, 46141, 47360, 179214, 53686, 253390, 108966, 19352, 71558, 47608, 66197,
    109413, 180001, 85110, 61989, 82052, 71323, 220807, 129730, 109502, 11639, 239724, 88027,
    71333, 67084, 108166, 92504, 157403, 86811, 10803, 109548, 60729, 46370, 32763, 87681, 18471,
    66779, 241195, 64460, 66393, 39920, 92357, 138135, 119219, 53637, 66442, 73438, 109104, 73850,
    61681, 2346, 3080, 80976, 142369, 53770, 185323, 33839, 52777, 98345, 40086, 20202, 47101,
    24675, 99066, 227277, 68183, 127899, 151579, 244596, 109471, 32186, 54536, 19497, 11606,
    106810, 66597, 11725, 122189, 74146, 109532, 71704, 147848, 109187, 84792, 121159, 134459,
    45709, 183787, 121407, 33794, 3042, 26654, 136872, 214401, 82286, 30053, 35380, 120077,
    109292, 10084, 66473, 93233, 125691, 35831, 196971, 102572, 82450, 53271, 35186, 73693, 29027,
    142413, 30257, 119238, 71756, 204097, 62186, 115961, 256987, 130440, 198965, 243210, 188026,
    12370, 74564, 109852, 224312, 109929, 254290, 249445, 55282, 29295, 147072, 110051, 55349,
    215076, 72585, 67232, 110112, 130880, 165440, 114715, 110191, 165484, 69850, 64677, 67269,
    110272, 211058, 88834, 27263, 110293, 258973, 116403, 71974, 110348, 140670, 206058, 110358,
    176430, 110383, 110462, 110486, 107408, 178679, 189662, 174760, 250088, 230791, 245120, 99796,
    225894, 99276, 217828, 36751, 238931, 135236, 110561, 116676, 110586, 36797, 256848, 247880,
    110643, 110668, 183179, 119269, 110684, 67337, 253857, 241630, 36850, 168376, 236193, 240513,
    110713, 175396, 216769, 110752, 5335, 118111, 99904, 100585, 110769, 244630, 239234, 204557,
    14091, 122945, 110940, 211526, 110969, 233517, 234557, 193544, 111027, 233534, 210424, 202490,
    69961, 167572, 78542, 23734, 155568, 111120, 75395, 180657, 111152, 198414, 156931, 137183,
    111260, 104310, 253917, 64822, 48777, 75501, 212233, 94337, 226795, 111305, 113137, 68496,
    94421, 56889, 67581, 5840, 213800, 111360, 178886, 178900, 156988, 98485, 257988, 199511,
    111439, 230113, 247585, 111445]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [243176, 211766, 148688, 213879, 111509, 57050, 57086, 6285, 108479, 111532, 68928, 15250,
    195236, 238546, 228667, 99162, 57204, 107561, 186577, 238809, 194964, 128334, 235147, 107894,
    225363, 249790, 253549, 208387, 21642, 250661, 57444, 239080, 186718, 100658, 6468, 57464,
    155611, 111625, 206167, 15478, 57529, 172130, 111683, 263477, 100123, 137280, 197293, 43346,
    111724, 98685, 57695, 67728, 111737, 206973, 57701, 67752, 233996, 133176, 77786, 111785,
    111804, 253126, 203051, 111859, 49851, 21791, 16203, 253982, 112025, 112032, 256583, 198718,
    224280, 112170, 245714, 58425, 174327, 145176, 91279, 235268, 112255, 84155, 112265, 239166,
    67925, 223521, 162219, 58981, 87380, 151504]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [25014, 63760, 22226, 28373, 16843, 22387, 197479, 59127, 63801, 64931, 118219, 22326, 22490,
    184551, 39819, 33545, 16918, 124878, 7004, 25056, 149848, 150455, 59376, 102082, 22510,
    124850, 59254, 28443, 30893, 59142, 17325, 59292, 179028, 461, 59244, 6900, 65797, 22423,
    42187, 91560, 25150, 6940, 63813, 25262, 118701, 25369, 7176, 107178, 63840, 25876, 98977,
    127154, 70645, 50787, 41987, 164210, 84478, 615, 34069, 198207, 76898, 17490, 34259, 59505,
    51420, 68451, 68805, 86061, 72391, 8278, 201841, 64068, 60181, 38899, 25470, 72460, 51347,
    118241, 180173, 22907, 194721, 59720, 59893, 7964, 71050, 28608, 90709, 91684, 7853, 141805,
    193559, 64298, 168904, 115298, 19651, 189595, 45936, 59971, 41143, 42403, 60256, 120628,
    100395, 29641, 44792, 175906, 113865, 113334, 24220, 52467, 73795, 107765, 100307, 71226,
    2660, 26369, 68080, 60209, 173979, 65923, 66277, 72433, 45141, 65884, 60085, 216100, 203870,
    213201, 113846, 174605, 71182, 51552, 38947, 192510, 51751, 26021, 9770, 121905, 51840,
    154644, 201990, 179240, 174020, 20104, 152059, 52808, 113411, 113434, 40102, 53945, 53989,
    61841, 200132, 103068, 113466, 117911, 87991, 127147, 53427, 93045, 69384, 127188, 28457,
    22927, 1342, 162773, 129812, 18950, 115350, 51674, 60397, 19033, 146843, 127812, 222653,
    216049, 52070, 3725, 52089, 174619, 45803, 31699, 8880, 8907, 193684, 107750, 137870, 187922,
    51898, 99562, 47345, 46828, 185368, 81066, 10984, 114429, 69539, 3165, 35435, 130023, 35470,
    154750, 32588, 146989, 151049, 66971, 182327, 67023, 69609, 197621, 74001, 195183, 11467,
    108125, 173188, 64534, 97686, 19455, 96897, 39231, 87466, 77465, 47669, 102983, 10824, 67177,
    36185, 185739, 20752, 55577, 13347, 209377, 116371, 217758, 90491, 74981, 160874, 250549,
    98462, 219686, 114032, 240647, 21502, 249159, 104398, 48851, 178878, 67656, 57178, 104786,
    57276, 72220, 249770, 33887, 33896, 67676, 57542, 238855, 57644, 253620, 235435, 169300,
    105586]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [141102, 95832, 50341, 44316, 407, 355, 120578, 39895, 59466, 59361, 24534, 60028, 31446, 51044,
    167691, 118273, 24311, 41008, 235533, 70966, 197543, 92527, 27943, 212452, 60007, 40895,
    50713, 168427, 44890, 10903, 138321, 45772, 234861, 66502, 107348, 65280, 176905, 50447,
    22956, 69066, 193569, 65128, 52009, 2814, 66743, 45787, 2276, 46597, 182391, 8621, 45561,
    159807, 26143, 33788, 61158, 102862, 53900, 11942, 3933, 53040, 39182, 3534, 121591, 47240,
    181281, 160144, 36626, 231949, 5192, 214701, 56799, 15429, 113683, 235201, 16284, 253841]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [59408, 50341, 196878, 44316, 274, 407, 355, 39895, 78733, 59466, 51046, 38536, 60028, 44890,
    167691, 50514, 212452, 118273, 24534, 50880, 100373, 31920, 124926, 17771, 92527, 27943,
    50447, 24311, 91837, 60007, 66026, 7261, 40895, 235533, 70966, 197543, 168427, 61376, 92006,
    159106, 10903, 108936, 138321, 45772, 2276, 45961, 66502, 50713, 129384, 65128, 52009, 141370,
    142094, 151838, 66743, 60976, 46597, 32128, 8621, 26143, 33788, 61158, 102436, 53900, 130050,
    53040, 107348, 114255, 9553, 121591, 10632, 176905, 47240, 90743, 181281, 231949, 214701,
    103966, 67471, 56799, 248475, 6715, 235201, 16461]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [15, 441, 25125, 91516, 120535, 25107, 31471, 59361, 39895, 167691, 184571, 86157, 212452,
    31920, 50880, 7261, 70966, 91539, 92527, 27943, 28044, 96007, 69066, 163293, 142094, 92006,
    159106, 65280, 28409, 78733, 100373, 61376, 164422, 108936, 138321, 92654, 113919, 102436,
    3933, 53040, 9553, 234104, 247143, 15429, 113683, 49279]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [15, 23981, 95832, 25125, 22662, 44308, 120578, 120535, 25107, 31471, 167691, 59361, 31920,
    31446, 41234, 7261, 70966, 91539, 24465, 27943, 353, 118273, 24311, 163293, 168427, 69440,
    45772, 65280, 28409, 28044, 38560, 24534, 60007, 60028, 100373, 51044, 162335, 61376, 2276,
    113919, 61158, 3933, 9553, 68687, 47240, 36626, 15429, 113683]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [15, 63760, 22226, 29127, 33527, 59127, 63801, 118219, 27930, 25107, 22490, 33545, 7004, 40252,
    30893, 102083, 29369, 441, 59376, 91516, 59282, 31223, 22432, 59142, 150455, 80695, 28044,
    22531, 59244, 63813, 86157, 179028, 59466, 38536, 44413, 22423, 184571, 63840, 583, 31920,
    274, 78733, 25262, 44650, 70931, 63897, 22879, 167837, 91837, 70966, 34299, 113196, 40868,
    60181, 68080, 72391, 127431, 64298, 169396, 17325, 59408, 68826, 100395, 155107, 71066, 64151,
    59921, 64068, 96005, 86061, 60256, 50880, 51122, 78640, 41143, 50572, 176625, 51139, 78343,
    119360, 59971, 26383, 65923, 45205, 184644, 98977, 7261, 84478, 127154, 159575, 193559, 8289,
    115298, 23268, 203870, 175906, 142094, 159106, 138321, 64431, 80860, 174318, 3725, 185368,
    71226, 2660, 92527, 68844, 909, 45141, 1342, 90709, 91686, 7853, 129812, 203485, 31559,
    202001, 51674, 61376, 216100, 113846, 141370, 174605, 45337, 51552, 151838, 10903, 108936,
    45803, 120952, 174648, 51803, 8880, 8907, 121905, 9386, 52218, 10984, 226603, 152059, 52800,
    52862, 233245, 53989, 11467, 71585, 100307, 211007, 121591, 10632, 53427, 118359, 46340,
    130157, 69384, 68805, 60209, 50969, 114281, 18950, 115350, 146843, 61452, 71182, 38947, 52070,
    45411, 99482, 192510, 31699, 51759, 107750, 174020, 96289, 101152, 46185, 52695, 54406, 10047,
    35435, 66462, 112496, 35470, 102436, 47571, 146989, 100505, 53830, 67009, 74001, 10282, 66502,
    42743, 53040, 19455, 96905, 9553, 54207, 10691, 86100, 47671, 127188, 228228, 240381, 214918,
    207121, 222145, 249917, 116554, 114736, 220490, 114815, 203112, 254008, 139426, 48588, 101881,
    136207, 151402, 104398, 250241, 72179, 112778, 114879, 210018, 215406, 211822, 137247, 255157,
    240674, 67632, 243827, 57178, 72220, 132669, 72227, 226897, 184386, 226913, 126526, 264098,
    49279, 6715, 239103, 57644]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [28373, 64931, 40763, 22270, 184551, 407, 28443, 461, 107178, 149848, 129271, 50341, 76898,
    141805, 59505, 44890, 39819, 124850, 66026, 17490, 72460, 59852, 8278, 39895, 22510, 168427,
    50403, 50447, 25369, 212452, 7176, 118417, 44978, 91710, 59802, 91560, 118241, 51420, 22907,
    19651, 113342, 24220, 125271, 107765, 41987, 22927, 28608, 120628, 113154, 29641, 92006,
    66743, 52467, 172910, 142143, 193684, 45961, 114997, 142171, 3294, 53954, 87466, 234119,
    10652, 19567, 112579, 209377, 231949, 224802, 240647, 48851, 248475, 104533, 198446, 57276,
    238855]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [31298, 6832, 40763, 22270, 40778, 50341, 76877, 22601, 225230, 44576, 115024, 33610, 50741,
    44890, 50447, 19586, 66026, 17490, 59505, 22613, 24311, 96227, 91560, 229779, 51420, 22907,
    73046, 8689, 142143, 99772, 39895, 41987, 59359, 7176, 45020, 60294, 91710, 59802, 222462,
    87436, 118241, 28177, 24220, 92006, 66743, 125271, 140437, 96634, 156633, 50403, 50514, 91725,
    141207, 187687, 119203, 45359, 121886, 99462, 172910, 47296, 46569, 46597, 151201, 30036,
    73606, 142171, 134739, 3294, 53900, 176916, 55134, 207610, 118029, 248475, 198446, 57276,
    225031]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [40411, 40763, 6832, 22270, 64931, 28443, 43923, 33988, 461, 40782, 76877, 107178, 28409, 22601,
    39819, 115024, 7673, 66026, 50741, 141805, 17377, 8278, 22725, 96413, 59359, 22613, 86196,
    118417, 1362, 168830, 180173, 8394, 172910, 9770, 142143, 30036, 115520, 142171, 102983,
    99772, 24311, 141207, 59802, 72460, 120628, 65188, 9171, 122283, 99462, 125271, 151201, 92654,
    28234, 53900, 118543, 39063, 156633, 32323, 207610, 118029, 112617, 247143, 240647, 117151,
    201085, 254046, 57276]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [28373, 64931, 40763, 22270, 184551, 43923, 33988, 28443, 461, 22613, 107178, 28409, 118701,
    141805, 39819, 124850, 25125, 22510, 70645, 17490, 8278, 39895, 25369, 17377, 51420, 22907,
    99772, 7176, 28608, 96413, 118417, 91560, 118241, 180173, 19651, 92113, 107767, 87466, 41987,
    25056, 22725, 76898, 25876, 22927, 1362, 141207, 72460, 120628, 29641, 92006, 125271, 9770,
    193684, 61108, 142171, 92654, 154750, 32588, 3294, 64534, 234119, 112579, 102983, 4450,
    247143, 160874, 93632, 240647, 117151, 247533, 48851, 57276, 33879, 238855]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 29123, 33527, 64931, 27930, 22490, 39819, 22310, 91516, 33545, 6994, 28409, 50391, 31434,
    25107, 43923, 102083, 25125, 441, 22613, 59292, 86157, 59244, 40782, 28044, 461, 31471, 59361,
    31223, 80695, 33988, 17325, 59142, 22531, 184571, 25262, 78733, 107178, 65833, 31920, 8061,
    8278, 70966, 141805, 44548, 120628, 22879, 68451, 8394, 34113, 96005, 115168, 98143, 100373,
    17377, 34299, 64298, 180173, 229268, 59921, 64068, 7673, 51176, 18884, 25876, 86196, 96413,
    45141, 1362, 84478, 128620, 78640, 32022, 8573, 96147, 22725, 7964, 68805, 28608, 909, 164210,
    168830, 50880, 7261, 34235, 34259, 108830, 119360, 125117, 1342, 91665, 91684, 141207, 102485,
    129880, 113864, 99462, 9770, 151201, 92920, 218411, 96897, 100307, 7741, 26369, 60209, 50969,
    41234, 114281, 51912, 115298, 60397, 112387, 127812, 71174, 204008, 213218, 180891, 112358,
    99482, 45803, 192510, 51759, 61545, 52218, 65472, 226603, 92654, 61151, 100429, 11266, 52862,
    192433, 39063, 53000, 53989, 71585, 194782, 211007, 28262, 71694, 92527, 93119, 47669, 99772,
    85873, 95976, 7853, 18950, 103027, 163681, 31559, 61376, 101698, 38947, 99417, 102396, 149339,
    107229, 98300, 26093, 115472, 93183, 251003, 20069, 115388, 26669, 136631, 102416, 53731,
    211275, 130023, 35470, 28234, 99036, 102436, 32588, 100505, 67009, 207425, 82004, 107810,
    2472, 175700, 53040, 217402, 64534, 112537, 30202, 107604, 10632, 127458, 77465, 4450, 214918,
    194326, 207610, 145816, 116230, 91114, 223675, 169648, 103718, 149495, 139012, 247143, 197129,
    217137, 116806, 204764, 179070, 240647, 104266, 104278, 56702, 230532, 141696, 104384, 112655,
    117151, 104478, 260278, 112725, 112778, 211822, 117301, 254046, 218962, 188167, 254733, 67632,
    243827, 67656, 72220, 33879, 226897]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [25014, 22226, 63760, 28373, 63801, 118219, 59127, 22326, 59376, 124850, 25369, 179028, 120535,
    63840, 30893, 124926, 28457, 63813, 70645, 17464, 59720, 91560, 100395, 194721, 79765, 150455,
    41143, 184644, 51420, 203485, 175906, 38536, 28443, 17271, 76898, 22927, 65923, 18353, 60075,
    63897, 127431, 163293, 216100, 203870, 174605, 113919, 68663, 71226, 102983, 10824, 59971,
    60181, 8256, 60256, 91837, 90709, 98977, 68007, 78343, 115350, 8810, 113846, 35274, 51552,
    52070, 65435, 107750, 9910, 185368, 10984, 35435, 154750, 152059, 52800, 3933, 19455, 10509,
    39231, 234104, 234119, 115669, 69384, 228890, 222145, 112889, 139426, 136207, 57178, 238836,
    126526, 259238, 239103, 57644]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22226, 63760, 63801, 40411, 59127, 118219, 22270, 76877, 59376, 179028, 28443, 63840, 63813,
    22601, 59359, 124926, 167837, 63897, 44650, 193217, 274, 17528, 100395, 8289, 38536, 150455,
    41143, 60256, 50572, 65969, 17464, 64151, 203485, 115024, 18353, 118417, 188660, 51016,
    127431, 159425, 203870, 175906, 174318, 107767, 182406, 30036, 115520, 82327, 102983, 44413,
    22423, 65923, 86061, 91725, 98159, 90709, 59802, 159575, 193559, 204022, 214452, 115350,
    10903, 125271, 172910, 174648, 8907, 107750, 185368, 101152, 142171, 35435, 66462, 154750,
    66490, 118543, 119389, 19455, 54207, 182340, 71226, 228890, 118029, 222145, 116554, 94053,
    139426, 136207, 63100, 189354, 114879, 210018, 137247, 201085, 57178, 126468]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [70285, 25014, 22218, 22270, 67955, 188247, 120535, 28457, 28559, 150455, 17464, 50502, 33644,
    188660, 98123, 17271, 70645, 17528, 127431, 59359, 28022, 25321, 101692, 115024, 38536, 7637,
    98159, 108540, 157421, 10864, 50946, 18353, 59802, 120350, 29236, 122283, 82327, 92707,
    120096, 182340, 71226, 54216, 115669, 93090, 108083, 87489, 222145, 139000, 118891, 93484,
    13867, 55984, 21167, 100592]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [70285, 59127, 25014, 63801, 22326, 59376, 50291, 179028, 120535, 28443, 28559, 28457, 31884,
    233185, 25369, 34052, 70645, 17464, 91560, 79765, 30893, 17271, 6987, 63897, 162773, 151900,
    147454, 157421, 216100, 8810, 50946, 22927, 65923, 41143, 91725, 102464, 51674, 71234, 113846,
    35274, 51552, 113919, 74262, 68663, 165064, 39231, 54216, 93090, 10824, 228890, 135209,
    118891, 112889, 178699, 13867, 224492, 186056, 93620, 237867, 131606, 153338]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 25014, 28373, 59127, 64931, 63801, 22326, 22490, 39819, 31301, 50291, 50391, 25107, 22310,
    6994, 149848, 43923, 28443, 120535, 59376, 124850, 102083, 59254, 179028, 441, 59361, 6987,
    150455, 22662, 28044, 461, 28457, 25125, 59142, 167691, 63813, 31471, 25262, 59292, 31920,
    22725, 17032, 63840, 91560, 120578, 86061, 17464, 107182, 59720, 63897, 8061, 65833, 41234,
    60075, 34052, 70645, 31884, 68451, 8316, 96007, 71050, 120628, 31446, 51420, 194721, 28409,
    65797, 76898, 64068, 65923, 38899, 141805, 100395, 180173, 68065, 60209, 66277, 41143, 7168,
    184644, 91539, 244914, 168904, 27943, 17271, 18884, 22927, 69066, 7261, 79704, 163293, 34259,
    78343, 772, 788, 129522, 68469, 26538, 189595, 25369, 18198, 76994, 7964, 71114, 164210,
    98143, 50880, 141207, 147454, 113864, 156767, 138515, 41040, 7741, 25876, 1090, 28608, 60256,
    1286, 91684, 100373, 162773, 193559, 32022, 26397, 51912, 18950, 102472, 81516, 61376, 216100,
    51552, 64406, 32417, 113388, 51759, 9830, 73404, 113919, 11167, 152059, 66971, 53989, 3933,
    100307, 10509, 39231, 96375, 11747, 102983, 10824, 101970, 26369, 8256, 125117, 19589, 90709,
    236644, 103027, 119360, 60397, 33742, 125457, 113846, 35274, 169565, 99417, 52070, 102396,
    9770, 3036, 107750, 106735, 121905, 61545, 107229, 79988, 99562, 93183, 102751, 77290, 82210,
    185368, 233064, 52685, 26669, 11108, 114429, 130023, 35470, 154750, 99036, 74262, 113411,
    113434, 3305, 53926, 11942, 66532, 195175, 113466, 82488, 9553, 24761, 170701, 65280, 234119,
    67071, 53337, 41573, 128647, 77465, 96929, 47669, 68687, 127188, 93134, 12648, 130656, 228890,
    244245, 203028, 245268, 27274, 217754, 204374, 87005, 106107, 74981, 113507, 55832, 160874,
    93632, 99849, 153338, 221742, 240647, 171757, 62768, 104478, 219812, 112988, 178878, 153582,
    248450, 67632, 33887, 156080, 238836, 126526, 166475, 175729, 212120]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [22226, 23981, 63760, 22387, 95832, 25056, 184551, 124878, 17413, 17284, 115025, 6900, 79686,
    30893, 86157, 34069, 17494, 41987, 16918, 353, 59971, 24534, 22855, 72687, 24465, 60181,
    45141, 72391, 22907, 203870, 175906, 34968, 38947, 45772, 45936, 17325, 59245, 42044, 40528,
    41134, 174482, 42403, 98977, 25470, 84478, 85841, 162335, 52467, 192510, 73795, 114572, 52808,
    53830, 182327, 200132, 24455, 87466, 69384, 98462, 146078, 161497, 113683, 67676]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [22226, 23981, 63760, 29123, 118219, 27930, 25056, 86157, 17490, 91516, 79686, 30893, 184571,
    16918, 59971, 70966, 80695, 17325, 22613, 60181, 45141, 114281, 98977, 128620, 22907, 203870,
    175906, 127812, 71226, 78733, 59244, 68805, 50969, 84478, 7853, 64298, 113589, 115298, 203485,
    115350, 38947, 192510, 46594, 35435, 102436, 52800, 53830, 182327, 115585, 74001, 53040,
    19455, 96897, 87466, 10632, 69384, 103718, 93616, 98462, 117151, 57178, 264098]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [23981, 29123, 17413, 102053, 27930, 22539, 86157, 79686, 91516, 33610, 64981, 22613, 86196,
    84478, 59802, 213218, 59244, 60181, 18227, 45141, 98977, 44548, 102124, 64298, 34968, 100429,
    24465, 274, 60045, 68805, 23199, 70966, 71234, 2814, 142105, 145544, 99462, 192510, 2276,
    19905, 115472, 9910, 92654, 35331, 35435, 102436, 11266, 53830, 182327, 115585, 52963, 53040,
    217394, 96897, 87466, 10632, 54216, 99772, 91114, 55414, 103718, 47905, 186056, 211566,
    117151, 94389, 218962, 188167, 183491, 264098]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22226, 23981, 29123, 102053, 95832, 31260, 24020, 17413, 115025, 17494, 16918, 31216, 66076,
    274, 64981, 59415, 173682, 86341, 34968, 59245, 42044, 60045, 41134, 200865, 18227, 1272,
    113589, 162335, 2814, 52467, 142105, 115472, 35331, 102436, 52808, 107810, 217394, 102892,
    107366, 87466, 24465, 155913, 160618, 91114, 83080, 183122, 13398, 103718, 186056, 211566,
    216593, 14666, 202534, 249164, 161497, 183491, 67677]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [15, 22270, 27930, 6804, 50287, 33527, 41975, 40411, 6832, 33545, 29127, 115024, 38536, 28163,
    40778, 22673, 188247, 98123, 64014, 70318, 471, 50502, 44336, 274, 59359, 31434, 22601, 63922,
    184571, 22531, 63840, 59282, 22613, 78733, 112329, 34299, 179101, 17528, 34235, 158494,
    225266, 115126, 247341, 64094, 34100, 127431, 31375, 7741, 70748, 72433, 66003, 50969, 84509,
    96005, 102186, 45137, 50572, 184237, 42357, 59466, 7261, 91686, 141207, 28109, 183207, 188660,
    87436, 51122, 115136, 25331, 33610, 41342, 34127, 91846, 159575, 84518, 51029, 101692, 51399,
    91646, 72464, 51265, 183026, 115168, 33684, 89691, 25939, 909, 28022, 44812, 115286, 64176,
    115298, 163681, 115322, 115462, 115350, 213165, 112469, 8785, 175906, 127812, 17753, 114313,
    202001, 255995, 157421, 146843, 2084, 125249, 2936, 61482, 112857, 150520, 112358, 99462,
    173025, 120952, 172910, 92195, 61318, 115334, 64352, 33738, 100437, 91974, 107936, 142094,
    151905, 2994, 99482, 192510, 31699, 125271, 102396, 142280, 65435, 46569, 51791, 8907, 216882,
    138558, 164456, 134712, 26127, 9386, 81216, 54345, 33809, 115413, 174043, 115548, 185323,
    26746, 92873, 92920, 42743, 71585, 99384, 113203, 113894, 151201, 106748, 113219, 46141,
    65472, 115520, 101152, 52685, 115388, 136872, 61660, 54389, 61151, 115711, 198903, 26688,
    46221, 96621, 101209, 52777, 99036, 3236, 19334, 66490, 33852, 115561, 67009, 115739, 192433,
    197620, 71536, 11338, 47608, 66570, 11953, 35100, 151233, 96905, 115775, 211007, 32323,
    102936, 54224, 78843, 38942, 251003, 102430, 112496, 99621, 66986, 233245, 115593, 39063,
    71573, 195183, 115756, 222685, 54175, 9553, 93360, 73693, 77423, 250769, 125854, 53415, 73736,
    92527, 54326, 115669, 93129, 27005, 87489, 88334, 115840, 54635, 188001, 115913, 115951,
    115961, 74530, 114643, 229080, 116047, 88429, 54912, 168493, 116112, 184190, 28799, 88472,
    36027, 116175, 55004, 116182, 169426, 219388, 213448, 162999, 207610, 145816, 106873, 116230,
    12833, 110020, 190601, 188071, 68220, 128077, 118029, 116323, 122554, 210006, 178632, 41626,
    142984, 171192, 130880, 13194, 206571, 36462, 237660, 152626, 246202, 222145, 55629, 103705,
    103718, 13488, 219608, 116403, 256263, 116429, 116447, 110348, 110356, 131114, 250871, 116522,
    146865, 107623, 116533, 116554, 139169, 112617, 250088, 116633, 99276, 47984, 101269, 233412,
    100223, 55897, 110561, 224222, 110643, 93878, 93908, 116767, 104046, 237521, 116806, 116851,
    250577, 94053, 100611, 203112, 214526, 241703, 116897, 140827, 32921, 248315, 27450, 254370,
    249572, 117034, 180657, 37362, 230033, 80326, 62796, 101881, 120279, 137491, 211710, 117113,
    250433, 104384, 117137, 243730, 248526, 189314, 117190, 178879, 117220, 248475, 63100, 177833,
    111439, 230155, 224119, 30582, 43247, 117280, 137247, 213879, 228111, 254445, 100275, 259393,
    231530, 107561, 253505, 254456, 186577, 106480, 169245, 94833]
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [44113, 44132, 63760, 28409, 40763, 158446, 25107, 50326, 70569, 17111, 441, 91516, 63779,
    31298, 17226, 167837, 76877, 7102, 44204, 44413, 40252, 31223, 150455, 28044, 67999, 179028,
    7004, 51016, 583, 50741, 80695, 17325, 63897, 225230, 63944, 34040, 231723, 86045, 96415,
    81474, 60278, 50600, 65011, 19586, 91837, 64129, 31920, 25608, 44699, 59244, 42370, 50726,
    50880, 25712, 222462, 182999, 59880, 73046, 81332, 60320, 81370, 229779, 78640, 68844, 1042,
    27970, 1134, 114281, 1342, 127154, 59802, 78293, 167863, 64298, 68826, 113629, 174482, 22837,
    7978, 188647, 90709, 98143, 7907, 120750, 119360, 66701, 203870, 162314, 19031, 151838,
    159106, 122283, 108936, 138321, 53489, 213218, 174318, 24411, 174648, 51759, 45892, 51812,
    96147, 96634, 66473, 3534, 24311, 65923, 100145, 66026, 25920, 65188, 18275, 28736, 198786,
    66713, 141368, 187697, 45372, 10903, 121886, 140437, 187431, 96491, 114387, 52210, 142171,
    46185, 86085, 53731, 35435, 33839, 71558, 155899, 248991, 99772, 68805, 68080, 50857, 7853,
    159425, 18950, 31559, 164288, 2842, 51552, 108597, 53521, 46472, 120970, 61002, 142143, 8880,
    102225, 66181, 160336, 121905, 119219, 155347, 150365, 61569, 107306, 69500, 175947, 30036,
    185368, 66442, 53686, 120019, 142369, 30075, 35470, 253390, 47101, 100505, 23514, 35831,
    69609, 52287, 107321, 105988, 53040, 137638, 119389, 52347, 19455, 61231, 66597, 10632, 46308,
    176916, 130157, 127991, 119238, 103153, 114661, 178543, 103449, 224029, 55301, 36395, 244138,
    64677, 139053, 114736, 250077, 216765, 249057, 118634, 55862, 116676, 110586, 36797, 217848,
    143445, 119269, 215220, 114815, 222932, 216434, 186103, 207918, 131463, 171556, 122990,
    113567, 206621, 208999, 37209, 254008, 75433, 139426, 131855, 220441, 262333, 228577, 202601,
    250241, 98485, 198446, 257988, 111445, 229346, 15197, 254733, 37618, 6401, 72220, 15373]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [22226, 59127, 187309, 22273, 30893, 118219, 22423, 45020, 44890, 50447, 59408, 292, 26383,
    59605, 91730, 71066, 203485, 59155, 493, 79716, 80747, 170068, 50992, 72391, 51307, 64334,
    187687, 64197, 214452, 52070, 52800, 59376, 50403, 81467, 91725, 60294, 96227, 65955, 70339,
    151003, 51139, 28177, 129812, 119203, 66743, 45411, 60948, 47296, 151165, 192520, 53900,
    52862, 74001, 54054, 53082, 82052, 118359, 93446, 32763, 82929, 4731, 207121, 75043, 67497,
    228639, 233610, 255157, 57178, 63173, 72237]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [6794]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [22226, 187309, 102053, 22273, 24055, 50313, 44457, 63865, 59392, 22725, 70638, 91567, 17377,
    50403, 45020, 140263, 118319, 25505, 29908, 44548, 44285, 38734, 266, 79716, 80747, 86196,
    18361, 1362, 168830, 136048, 64197, 108548, 8573, 29822, 218411, 101263, 82052, 31271, 91725,
    7673, 96227, 223572, 120350, 64330, 229268, 64374, 66743, 23334, 23374, 32266, 192520, 84891,
    233064, 119552, 28234, 47598, 227277, 209588, 217402, 54536, 115453, 108220, 93136, 110047,
    120186, 110396, 265488, 55984, 165882, 37347, 132227, 212982, 194459, 228639, 49024, 63173]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [22226, 59127, 187309, 22273, 24055, 118219, 22423, 22725, 45020, 140263, 17377, 25505, 141805,
    44548, 120628, 59605, 292, 78545, 18353, 135911, 19617, 203485, 59408, 80747, 1362, 168830,
    91734, 64330, 64197, 92052, 86626, 84891, 493, 86196, 91725, 7673, 50992, 229268, 108876,
    151165, 233064, 120077, 28234, 47598, 53900, 52862, 74001, 227277, 82052, 54536, 35186, 93446,
    69384, 32763, 228890, 160582, 4731, 75043, 183179, 55984, 37347, 253917, 64822, 132227,
    212982, 57178, 72227]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [63760, 39813, 50313, 102053, 17111, 24055, 117523, 31298, 41992, 71002, 63779, 200, 44285,
    167837, 50403, 44457, 266, 40252, 44413, 70638, 31223, 63865, 59392, 29576, 583, 7004, 125051,
    193217, 59534, 29600, 67999, 63944, 63897, 80695, 95887, 118298, 50741, 119817, 118700,
    118319, 97919, 76877, 22725, 141781, 91567, 17325, 17377, 50600, 25608, 225230, 65011, 34040,
    59822, 98997, 25509, 29207, 113629, 45020, 50495, 120511, 17720, 18326, 188647, 50880, 96227,
    64129, 167191, 79716, 68844, 18361, 66026, 60320, 200657, 107024, 136048, 59880, 118462,
    167166, 50515, 1134, 19586, 81474, 168830, 51287, 22992, 64330, 73046, 115229, 174482, 1016,
    1042, 96415, 98143, 1362, 127154, 59802, 229779, 120350, 159425, 167307, 119850, 248589,
    119360, 60361, 119861, 46415, 151838, 66743, 10903, 108936, 45721, 53489, 187838, 155828,
    147725, 68654, 155899, 26303, 68805, 65923, 192257, 91837, 97541, 69399, 91730, 229268,
    103027, 64374, 8755, 9133, 187697, 9725, 159106, 138321, 24390, 24411, 45862, 8573, 51772,
    45892, 34987, 52484, 23374, 32266, 69500, 114387, 142171, 53731, 35435, 130044, 33839, 96634,
    28253, 120096, 66532, 105988, 209588, 157077, 30151, 101263, 52347, 136351, 121573, 50946,
    24311, 68080, 100145, 50857, 170068, 96056, 81501, 119539, 2746, 203750, 119984, 66713,
    121169, 61452, 92007, 51552, 108597, 134668, 122283, 121886, 46472, 60976, 99247, 142143,
    140437, 23334, 102229, 25844, 9896, 90943, 20039, 46185, 134548, 93212, 86085, 119552, 130287,
    47013, 215857, 100505, 128960, 3832, 68167, 102864, 107321, 218641, 53040, 137638, 2497,
    248991, 173165, 85106, 61958, 122033, 3534, 102921, 198759, 142009, 108573, 92993, 54536,
    109478, 61231, 107604, 88027, 115453, 46308, 32369, 119951, 71727, 82158, 93136, 54649,
    103282, 74598, 118567, 265865, 258892, 233079, 55301, 110047, 142844, 156381, 122710, 122737,
    120186, 118885, 120202, 32810, 216765, 118634, 265488, 55919, 143445, 143462, 222932, 207918,
    237151, 251031, 43137, 122990, 128149, 165882, 208999, 37213, 111027, 111183, 186354, 131855,
    62817, 228514, 249178, 113293, 262333, 113137, 48874, 156944, 214669, 198432, 257988, 230113,
    114872, 49024, 123735, 15197, 208251, 195185, 120294, 104854, 100955]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat := [6794]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [6792]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [70285, 67955, 100718, 101935, 64958, 22218, 25107, 164002, 30893, 51342, 141233, 22637, 7540,
    60108, 65901, 167815, 120330, 43427, 552, 95948, 120512, 17097, 95990, 31353, 91868, 65885,
    120374, 68673, 29464, 33988, 60747, 33759, 18008, 59572, 51075, 117573, 71058, 60397, 100806,
    28238, 11199, 92423, 160468, 10514, 99772, 205592, 142601, 130732, 247851, 128086, 168767,
    228494, 14301]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [67955, 22218, 164002, 44132, 101935, 64958, 25107, 167815, 118218, 7102, 28044, 33644, 17734,
    31271, 60121, 441, 33988, 31353, 150455, 60747, 95990, 7618, 27970, 91868, 182999, 28750,
    98005, 11837, 92423, 33759, 90709, 59572, 31920, 108830, 64298, 117573, 2842, 2136, 51759,
    8880, 65454, 28238, 66472, 99772, 108220, 262608, 120473, 62325, 64677, 55862, 116676, 119269,
    114815, 104266, 230103]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [67955, 22218, 187309, 6870, 50313, 39813, 24055, 22310, 117523, 25107, 64958, 22646, 63779,
    41992, 44457, 266, 168366, 33644, 200, 44285, 44548, 50403, 16891, 25125, 7004, 63865, 164002,
    25095, 141781, 81148, 193217, 200657, 50600, 97919, 225230, 167815, 33988, 65011, 18353, 7353,
    17381, 59572, 64129, 22725, 7673, 107024, 31271, 68844, 22637, 31920, 98997, 97901, 60747,
    51342, 45004, 95990, 97541, 167166, 95887, 17734, 1134, 1362, 59802, 146914, 60108, 23225,
    78689, 22992, 25509, 50515, 63944, 113629, 29908, 51060, 127445, 167307, 29207, 17952, 189713,
    174482, 1042, 91868, 1315, 91705, 60320, 117573, 64330, 180770, 24390, 32458, 147725, 96147,
    117637, 17097, 50946, 50857, 31353, 38734, 84478, 78622, 91734, 187390, 51922, 29232, 64374,
    60397, 28750, 9133, 108597, 108548, 32439, 192340, 46472, 98005, 8573, 29818, 142169, 35435,
    28238, 41281, 99589, 209588, 218411, 61958, 122033, 99491, 54536, 100892, 51090, 68080, 7457,
    33759, 168830, 127154, 69399, 28672, 120350, 229268, 8643, 2746, 203750, 73767, 61452, 147870,
    47307, 102721, 9896, 90943, 52590, 10969, 52657, 77348, 46184, 134548, 96590, 117866, 10064,
    211275, 141417, 130287, 146944, 96644, 66472, 248439, 47598, 100505, 26211, 35529, 3832,
    137638, 2497, 43836, 142212, 2538, 85106, 117919, 101263, 92965, 218392, 52347, 71327, 198759,
    108573, 10514, 92993, 86594, 128869, 61231, 54196, 107604, 65271, 88027, 96924, 88296, 68673,
    99772, 71727, 108220, 93144, 54649, 219448, 165294, 181227, 214974, 142844, 122607, 24861,
    135211, 246468, 169679, 139053, 118885, 93484, 265488, 55984, 222932, 221705, 228494, 37213,
    94095, 37347, 146511, 94351, 246733, 33867, 249663, 98076, 230103, 257988, 49024, 123735,
    129150, 49114, 217224, 199596, 23756, 100934, 57086, 123891]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [44132, 17111, 31298, 44113, 441, 29600, 40252, 167837, 29576, 44413, 63897, 50741, 80695,
    28044, 70638, 17325, 34040, 25608, 59392, 120511, 118298, 18326, 188647, 27970, 102136,
    236644, 98143, 118319, 182999, 19031, 51772, 99066, 24291, 17720, 1016, 7853, 51287, 45616,
    66713, 2842, 3680, 51552, 159106, 108936, 174318, 155828, 60976, 51759, 92654, 86085, 53731,
    33839, 68654, 28253, 215857, 68165, 71558, 227277, 142009, 151579, 118634, 207918, 165882,
    208999, 111027, 62817, 262333, 189354, 114872, 208251, 217976, 104854, 100955]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [70285, 95797, 17111, 100718, 101935, 40252, 63897, 31255, 50741, 118700, 95948, 25608, 70638,
    118298, 552, 102136, 167837, 29576, 17325, 59392, 112340, 65885, 24245, 118458, 178301, 29464,
    120512, 17720, 1016, 7978, 18326, 17825, 51075, 125496, 3680, 51552, 138321, 86085, 96335,
    102864, 109434, 157077, 102921, 109478, 216331, 205592, 157524, 142601, 258892, 233079, 55919,
    207918]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [70285, 32, 63761, 95797, 109, 158446, 140292, 101935, 25560, 43411, 43923, 50440, 95948, 70638,
    552, 28044, 118298, 17455, 43951, 102136, 106387, 69101, 233204, 29464, 29576, 59392, 1016,
    7978, 18326, 112340, 51075, 22908, 8486, 9706, 3680, 9925, 96309, 96335, 73959, 20299, 157524,
    110427, 131456, 242679]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [72362, 95797, 44132, 22273, 441, 44113, 6829, 7034, 59392, 43923, 40252, 50440, 120628, 236644,
    28044, 43951, 102136, 69101, 41062, 1896, 120512, 17825, 118250, 233204, 66075, 8486, 9770,
    71260, 92654, 92425, 99066, 178301, 9706, 136829, 227102, 100789, 19769, 86626, 93183, 93189,
    165015, 73959, 68165, 31728, 52316, 151579, 69850, 110427, 131456, 252676, 148472, 217976]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [22218, 187309, 44113, 22273, 44132, 39813, 28409, 50326, 158446, 24055, 22310, 441, 25107,
    168366, 70569, 292, 43923, 44204, 33644, 31223, 44285, 33988, 44548, 25125, 27970, 18353,
    100373, 120628, 50600, 22725, 17325, 7673, 25505, 80695, 95887, 141805, 17377, 193217, 65900,
    86196, 78293, 31920, 236644, 28044, 113629, 233204, 59880, 91868, 64298, 231723, 155784,
    64330, 31271, 174482, 1342, 60320, 59802, 229268, 80747, 22837, 188647, 1134, 98159, 98143,
    91734, 51912, 28750, 9106, 92052, 213218, 180891, 136829, 8573, 9770, 96147, 107229, 68805,
    50859, 1362, 50880, 28672, 7907, 65188, 73767, 198786, 66713, 99359, 9706, 204008, 34746,
    51759, 98300, 26093, 86626, 175947, 10969, 92654, 11837, 28234, 71558, 120096, 227277, 158589,
    2472, 218411, 2538, 54536, 88296, 168830, 91665, 7853, 108830, 120350, 81671, 18950, 103027,
    31559, 120970, 8880, 118476, 155347, 107306, 233064, 53686, 118489, 136631, 53731, 211275,
    130287, 253390, 47598, 100505, 53845, 68165, 196971, 217402, 102904, 71327, 100307, 138233,
    86594, 99705, 217185, 71226, 82065, 88027, 118842, 67084, 99772, 127991, 108220, 69249,
    103153, 69850, 120186, 118885, 36797, 217848, 55984, 253857, 165771, 211472, 168759, 193544,
    111027, 37266, 139362, 37347, 252676, 186354, 104266, 178802, 148472, 230532, 94337, 228577,
    75593, 14878, 94457, 189152, 246733, 98485, 189354, 257988, 72179, 6091, 111445, 211822,
    129150, 117313, 199596, 254046, 218962, 100934, 57086, 111532, 99162, 6401, 104854, 33887]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [67955, 22490, 17111, 150455, 29571, 461, 167837, 225230, 7276, 40252, 7004, 63897, 8394, 44413,
    50726, 81474, 64129, 67999, 78545, 68844, 135911, 44699, 8278, 65011, 25712, 229779, 25608,
    78640, 53489, 24386, 92101, 51812, 179028, 493, 40229, 63944, 18884, 26369, 24311, 90709,
    203870, 19033, 108548, 174318, 155828, 119219, 52210, 30036, 142171, 180001, 119389, 82052,
    17952, 189713, 68080, 65923, 65955, 50992, 29908, 180173, 145628, 119360, 60397, 71182,
    108597, 122283, 10903, 46472, 61002, 71260, 61545, 185368, 46185, 3080, 35435, 10066, 35470,
    23514, 35831, 69609, 107321, 137638, 19455, 129730, 61231, 35186, 176916, 218691, 54649,
    119238, 224312, 114715, 64677, 27263, 139053, 36751, 183179, 222932, 131463, 93998, 104474,
    213840, 49114, 117337, 188167, 72220, 128334]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [67955, 50313, 31298, 17111, 63865, 50403, 167837, 44457, 16891, 40252, 7004, 59392, 118298,
    140263, 63897, 266, 44413, 81474, 64129, 81148, 97919, 25095, 50515, 65011, 91567, 25608,
    67999, 68844, 50726, 38734, 229779, 64197, 53489, 115229, 24390, 127154, 29908, 51163, 29232,
    155828, 98005, 29818, 142171, 35435, 120511, 29207, 63944, 17952, 189713, 68080, 95990, 65923,
    96415, 91705, 51060, 78689, 119360, 60382, 64374, 19031, 51530, 51552, 108597, 108548, 10903,
    174318, 46472, 60976, 119219, 46185, 134548, 10064, 66472, 137638, 209588, 101263, 52347,
    19455, 198759, 100892, 61231, 96924, 176916, 54649, 119238, 148177, 135211, 64677, 139053,
    93484, 265488, 119269, 222932, 208999, 37213, 262333, 100045, 72220, 100955, 128334]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [95797, 6829, 67955, 6870, 41992, 16891, 225230, 65011, 17477, 113731, 25095, 97901, 64129,
    24311, 95990, 81148, 69101, 23225, 8486, 59361, 68080, 43951, 118250, 78689, 187390, 100789,
    17952, 50946, 68844, 127154, 29908, 51060, 102136, 29236, 91875, 108597, 24390, 98005, 29818,
    207108, 69553, 100892, 216344, 29207, 63946, 189713, 91705, 179226, 180173, 66075, 51922,
    60382, 60397, 71174, 108548, 71260, 147725, 150365, 93183, 149383, 46184, 165015, 96590,
    10064, 92425, 42676, 31728, 101263, 52347, 204055, 198759, 99491, 128869, 60701, 96924, 24861,
    135211, 139053, 93484, 181482, 265488, 222932, 228494, 131584, 37213, 94095, 100227, 6062,
    49114]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [70285, 22490, 6829, 50391, 67955, 120535, 16891, 28457, 6994, 29571, 461, 67999, 78545, 59361,
    95990, 8486, 50726, 102485, 10864, 18884, 180763, 7637, 125117, 81474, 51060, 29236, 91875,
    108599, 489, 59244, 40229, 50946, 96413, 91705, 65955, 50992, 25712, 180173, 119360, 60397,
    51997, 129880, 26669, 102796, 35551, 198759, 128869, 99509, 71333, 54254, 30257, 119238,
    224316, 110051, 110112, 114715, 139012, 93484, 228494, 202498]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [70285, 67955, 22273, 6800, 6829, 187309, 33527, 33945, 63749, 6832, 158446, 72380, 109, 115024,
    31763, 22310, 22573, 64968, 44285, 91516, 43923, 22677, 28457, 40782, 17132, 22464, 59177,
    254, 59361, 59292, 33644, 164002, 31271, 17245, 22531, 17097, 25095, 7139, 128751, 65969,
    91539, 44548, 65781, 64094, 113297, 120628, 64006, 7581, 180723, 112946, 17528, 86013, 91615,
    516, 107024, 245561, 34351, 60045, 174482, 18274, 22908, 34113, 91820, 233204, 233185, 29436,
    68805, 23019, 207016, 187762, 42227, 50946, 120706, 1147, 91705, 84478, 51060, 29689, 78689,
    236644, 91765, 33674, 33988, 29473, 210065, 69101, 29508, 28044, 22819, 91868, 909, 7189,
    84635, 155107, 91734, 34454, 91684, 25939, 64298, 17861, 120350, 117708, 51922, 91875, 91989,
    7754, 23173, 29908, 17753, 117727, 81671, 117739, 8486, 160014, 115352, 204045, 157421, 9114,
    23027, 198776, 206423, 125249, 92006, 19813, 173778, 220556, 35028, 109046, 29232, 121813,
    91958, 24600, 3699, 164689, 92032, 23421, 32128, 151527, 40071, 9797, 89852, 92357, 92218,
    19276, 107229, 26093, 9925, 10969, 92922, 92965, 11705, 88263, 54254, 93446, 92543, 77483,
    33684, 1287, 185293, 134670, 2928, 60476, 92285, 34788, 145563, 92303, 51615, 86620, 207108,
    33788, 176726, 149383, 92623, 20143, 92624, 20202, 67023, 86580, 92490, 92873, 52963, 11348,
    85110, 9545, 122033, 71327, 71620, 151579, 28262, 92506, 4050, 125399, 216344, 11785, 93056,
    77991, 108220, 93144, 117667, 192494, 40664, 102526, 93183, 9439, 81801, 46184, 3046, 165015,
    11061, 109108, 61151, 3144, 30053, 10064, 211275, 92707, 134597, 92726, 92748, 26765, 214830,
    93232, 93274, 97677, 179528, 9465, 68165, 31728, 29866, 11338, 93290, 158589, 10371, 180001,
    43836, 218411, 41517, 3529, 93317, 204055, 129716, 198759, 125803, 185236, 109467, 35176,
    23562, 86594, 109502, 93360, 19520, 61244, 78505, 106814, 32688, 10652, 88007, 4085, 92527,
    138515, 93129, 109191, 91368, 182495, 30255, 12119, 74398, 190344, 157524, 195659, 103252,
    136395, 265228, 259915, 207570, 223638, 190561, 192741, 207608, 249445, 159885, 231193, 29281,
    265298, 265174, 255671, 130852, 237626, 247072, 13105, 36438, 83326, 122677, 13482, 103705,
    62573, 90816, 113974, 29299, 93484, 235694, 235982, 93516, 93532, 93546, 233390, 116573,
    110561, 93610, 139236, 93616, 93632, 93651, 93685, 143473, 93711, 21167, 165771, 93878, 93904,
    196119, 43127, 237523, 93961, 21342, 93993, 168759, 94022, 228494, 14246, 21375, 104095,
    227130, 94044, 161106, 216488, 37213, 215332, 252664, 94108, 139362, 202498, 94121, 100347,
    262235, 94218, 213895, 95078, 83621, 95116, 95132, 87114, 95248, 111796, 95289, 24955, 16149,
    97389, 136525, 16201, 95466, 85480, 198183, 33417, 232984, 146270, 95510, 101597, 21896,
    227950, 16416, 95612, 235259, 253681, 95679, 27874, 145322, 150894, 95683, 50045, 254167,
    84142, 95728, 264205, 196849, 230656]
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 2, -1) (1, 0, 1) c43 =
  m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [22218, 29123, 33545, 44113, 39819, 27930, 28409, 25107, 28900, 44226, 292, 163657, 16891,
    120535, 441, 184571, 38536, 22613, 25125, 63946, 63952, 274, 141805, 7438, 68341, 100174,
    84509, 168939, 29571, 22725, 59466, 95990, 156587, 51176, 97631, 41342, 65946, 96005, 7637,
    98997, 50491, 7741, 180763, 183026, 33610, 95887, 25539, 87436, 180173, 170109, 17951, 96111,
    68631, 103014, 18950, 99359, 1134, 98143, 91665, 59802, 184731, 51912, 1888, 115320, 108599,
    59359, 18353, 60075, 17840, 25321, 77170, 73767, 1583, 19678, 99338, 2084, 176814, 23320,
    19200, 127578, 19262, 46087, 9881, 108964, 180989, 163782, 96905, 99680, 112537, 99491, 54536,
    85873, 7673, 1362, 168830, 33775, 64352, 52137, 32223, 125140, 121362, 127605, 32148, 163765,
    183234, 159807, 98300, 99536, 26127, 86626, 92654, 26669, 136631, 185323, 35812, 69553,
    248439, 3236, 98345, 41461, 35529, 192433, 197620, 71558, 99066, 227277, 146995, 39084,
    196971, 107810, 217402, 163426, 106015, 52347, 222685, 119052, 30196, 99705, 18802, 99509,
    82065, 213062, 71694, 127458, 73736, 88296, 108083, 69263, 243421, 243208, 239870, 213448,
    150594, 147065, 135095, 177155, 147072, 68220, 243916, 13194, 114715, 241927, 106105, 205745,
    143337, 79252, 241474, 55984, 143748, 153188, 37146, 116899, 179070, 83606, 33242, 137391,
    111940, 263118, 95656, 147286, 91279, 205713, 208738, 90664]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [15, 22270, 50287, 22490, 72636, 50391, 44132, 59500, 113741, 188660, 100373, 24290, 28163,
    80695, 18892, 125117, 31884, 61318, 102464, 69408, 28559, 50572, 7261, 7853, 183207, 78733,
    7109, 96413, 127431, 108830, 72464, 118250, 231723, 198786, 43656, 102796, 115548, 100307,
    129730, 128869, 73693, 88027, 67084, 32763, 30257, 235930, 252556, 67337, 100592, 56418,
    37266]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [15, 22270, 50287, 95797, 24055, 72636, 188247, 78293, 63840, 71002, 41992, 25175, 17952,
    100373, 51399, 101692, 65019, 183207, 178301, 22601, 97901, 78733, 7109, 189713, 7261, 7853,
    69399, 64129, 106387, 23225, 80695, 68080, 50572, 127154, 127431, 108830, 43951, 102136,
    28022, 118250, 231723, 9000, 60382, 198786, 108548, 29818, 64501, 115548, 73959, 164849,
    24454, 100892, 138233, 73693, 198839, 67085, 96924, 252556, 140606, 205737, 265488, 55897,
    131456, 100592, 139270, 131584, 100611, 72086, 94095, 100227]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [32, 63761, 95797, 70612, 72636, 91499, 24055, 137408, 17116, 59142, 78293, 188247, 25028,
    41992, 25175, 16904, 51399, 50440, 28559, 22785, 22601, 17158, 97901, 7109, 7261, 64129,
    222539, 101002, 98024, 178301, 51342, 59971, 60206, 68080, 17789, 127154, 17825, 106387,
    23225, 91791, 87652, 8238, 47268, 28134, 40686, 23113, 73959, 7070, 85838, 17720, 50572,
    129360, 18060, 69399, 127431, 179226, 196897, 102136, 69122, 60382, 180552, 10922, 93154,
    86674, 26625, 64501, 26733, 115548, 107336, 101237, 209588, 98824, 96884, 96380, 67085, 10789,
    32743, 235930, 110400, 239288, 224503, 265502, 99286, 196068, 245343, 100227, 65741, 234723,
    97372, 248033, 89656]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [15, 32, 50391, 72636, 17116, 31255, 59500, 59142, 188247, 178301, 16904, 28163, 150455, 17158,
    23225, 50440, 28559, 1175, 64129, 106387, 222539, 6986, 18892, 60206, 125117, 7261, 108826,
    206279, 47268, 28134, 7109, 96034, 8256, 96413, 18052, 180552, 43656, 93154, 207410, 26733,
    73959, 107336, 101237, 109434, 100307, 235930, 186056, 93673]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [32, 39806, 22218, 63761, 72636, 70612, 50313, 22785, 29127, 95797, 25107, 24055, 25028, 39813,
    25175, 59144, 137408, 188247, 44226, 78293, 41992, 65796, 22637, 25125, 42002, 22601, 43913,
    22609, 50440, 195321, 64129, 50787, 200, 7070, 63865, 127431, 80734, 97901, 97631, 17158,
    85838, 113629, 22725, 29207, 63946, 127154, 23225, 97877, 178301, 167815, 50857, 18060,
    129384, 98997, 47268, 471, 59359, 95887, 51342, 68080, 84509, 96007, 1134, 31353, 1362, 50881,
    7261, 96227, 17825, 146914, 102136, 118250, 51399, 91791, 96111, 8238, 68631, 121253, 69278,
    101002, 98024, 46087, 77348, 88296, 59971, 100174, 1037, 50572, 129360, 141207, 89691, 69399,
    59802, 134135, 196897, 43951, 17840, 87652, 69122, 60382, 64352, 180552, 212465, 108548,
    52137, 125140, 213236, 32148, 99536, 26127, 93154, 29818, 86674, 11015, 82258, 64501, 115548,
    248439, 96708, 52832, 40102, 108985, 192433, 10204, 197620, 71536, 146995, 11937, 127899,
    19382, 125720, 101237, 99649, 98824, 117919, 101263, 163426, 106446, 52347, 96380, 67085,
    32743, 118364, 71362, 162790, 214974, 12841, 205737, 106107, 118885, 110396, 131367, 229976,
    55984, 104042, 104248, 100227, 65741, 58158, 101580, 149037, 147286, 205713, 244836, 206978,
    33516, 208738]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [33545, 44113, 22270, 63952, 441, 63840, 180763, 101692, 17951, 184571, 45004, 97541, 68433,
    28022, 60108, 183207, 184731, 164312, 108597, 20299, 27930, 68844, 33775, 81501, 127445,
    180770, 19262, 92654, 35812, 136671, 99066, 163782, 27005, 147065, 205745, 245782, 235443,
    90664, 50260]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [33545, 22270, 225230, 117523, 44457, 95948, 101935, 7491, 70638, 552, 101692, 69083, 8075,
    50340, 29464, 43427, 81501, 60108, 183207, 78961, 20299, 184571, 63840, 60747, 45004, 68844,
    96415, 97541, 33775, 180770, 71174, 136671, 29276, 147093, 29049, 242679, 254614, 245782,
    50260]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [95948, 117523, 67988, 40425, 552, 50340, 184571, 180763, 101692, 69083, 17951, 134448, 29464,
    43427, 28559, 1157, 59677, 60108, 78965, 20299, 120845, 45004, 68844, 96413, 97541, 33775,
    120877, 28022, 18142, 180770, 26062, 246324, 26733, 35812, 136671, 29276, 134791, 160468,
    163782, 96886, 159656, 242679, 161857, 245782, 67854]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [33545, 44113, 120535, 63952, 40425, 17116, 180763, 98938, 17951, 28559, 246324, 78965, 120845,
    65946, 86061, 96413, 33775, 184731, 99359, 121362, 26733, 35812, 29268, 20299, 163782, 96886,
    130341, 239870, 235930, 135095, 205745, 159656, 97372, 90664]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [32, 39806, 22218, 63761, 169380, 72636, 22785, 44113, 95797, 29127, 25028, 24055, 144, 198,
    120535, 188247, 17116, 22609, 40425, 50440, 41992, 78299, 70916, 42002, 22601, 137408, 22637,
    17158, 100170, 67988, 97901, 63946, 64129, 127431, 23225, 95948, 85838, 28559, 95887, 98997,
    17951, 178301, 7070, 59359, 95964, 59971, 60206, 120877, 87652, 180763, 17720, 68080, 1037,
    66286, 1350, 18060, 146914, 155694, 91791, 96111, 77170, 134448, 47268, 51342, 120845, 96005,
    7781, 50572, 7261, 96227, 17825, 196897, 102136, 17840, 28022, 51399, 69122, 79860, 119203,
    164295, 1969, 121253, 26127, 11937, 134791, 121514, 96884, 122357, 67085, 95988, 86061, 96413,
    81659, 50881, 129360, 134135, 51122, 106387, 149266, 180770, 60382, 180552, 119984, 212465,
    108548, 84566, 10922, 150365, 93154, 20069, 98797, 183155, 3097, 64501, 26733, 69553, 2431,
    11918, 108989, 10204, 197620, 146995, 29276, 159037, 19382, 125720, 101237, 160468, 98824,
    69645, 117919, 32649, 54076, 163426, 52347, 11478, 96380, 121651, 10789, 32743, 118364, 71362,
    135095, 214974, 245245, 249465, 106105, 96966, 110400, 224511, 159656, 98447, 55984, 5552,
    75395, 65741, 33279, 97372, 137391, 98726, 128520, 166818, 232712, 112231, 112248, 97455]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [70612, 50276, 39819, 6850, 27930, 292, 7109, 43913, 63952, 59144, 44226, 22725, 29207, 97631,
    95860, 98938, 98024, 88296, 70663, 113629, 127154, 129384, 184731, 1558, 46087, 86626, 71483,
    12841, 250871, 245343, 147286]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [50276, 39819, 59144, 117523, 65796, 43913, 28402, 44226, 22725, 97631, 29468, 43427, 97877,
    187735, 29207, 1157, 127154, 170109, 18142, 98024, 35009, 113629, 45004, 43483, 59677, 129384,
    97923, 8238, 19237, 87829, 98044, 118543, 99649, 20299, 11978, 130157, 250871, 98048, 221233,
    242679, 67854, 101580, 147286, 33516]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [50276, 6850, 127366, 100718, 65796, 7109, 28402, 59144, 17271, 79693, 97631, 29468, 18884,
    97584, 32057, 24069, 187735, 29207, 45217, 112340, 115136, 98024, 113629, 66027, 95860,
    129384, 97923, 97535, 125232, 45997, 19237, 130319, 154773, 107336, 99651, 20299, 30139,
    11978, 245343, 242679, 239138, 205549]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [50276, 6850, 27930, 59142, 100718, 292, 43911, 17271, 7109, 18884, 32057, 79693, 97627, 24069,
    45217, 112340, 95860, 98938, 125232, 45997, 187735, 96034, 66027, 25321, 184731, 10842, 86626,
    99578, 154773, 107336, 99651, 245343, 57687, 230306, 248378, 239138, 205549, 223861]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [32, 22218, 63761, 169380, 6850, 72636, 44189, 27930, 100718, 44113, 29123, 59142, 22713, 25028,
    24055, 28900, 292, 43911, 17116, 90900, 95860, 77940, 22601, 17158, 144, 50391, 7070, 22613,
    28163, 70663, 7109, 67988, 85838, 28559, 178301, 188247, 64129, 16904, 68080, 68040, 50491,
    18892, 180763, 65946, 100170, 96034, 1350, 18052, 23225, 184731, 17951, 68631, 120535, 17720,
    25878, 120877, 222614, 96111, 69122, 151814, 222539, 206279, 78939, 26127, 77334, 26625,
    237071, 7741, 7261, 51122, 180552, 97560, 46087, 9817, 46727, 150365, 19296, 11918, 29276,
    96884, 52347, 88296, 95988, 96413, 7244, 96227, 1876, 1888, 119984, 189985, 99536, 93154,
    86626, 71483, 86674, 20069, 98310, 19334, 99578, 23113, 73959, 197620, 227277, 195058, 160107,
    3887, 39084, 19382, 125720, 107336, 101237, 99651, 160468, 32649, 54076, 97686, 180989, 11478,
    151546, 32743, 231218, 248279, 239870, 219360, 167414, 235930, 135095, 12833, 67275, 205745,
    104026, 245343, 123042, 65741, 57687, 33279, 97372, 255776, 137391, 111940, 98726, 148962,
    128520, 230306, 248378, 166818, 262246, 239138, 205549]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [39819, 28409, 22725, 150455, 60206, 70645, 59500, 97631, 274, 90881, 141805, 98938, 42181,
    112340, 9693, 108599, 26063, 108964, 6940, 63946, 1154, 125117, 81474, 7673, 33775, 25934,
    18447, 119203, 19243, 9830, 61545, 26101, 98777, 253390, 170587, 99066, 146995, 52279, 163426,
    163782, 20553, 243208, 242831, 83606, 21801, 89298]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [39819, 22785, 44226, 22725, 40425, 1154, 78299, 137408, 198, 95964, 98938, 51399, 274, 60206,
    22637, 141805, 63952, 129384, 91791, 87652, 97631, 95887, 59971, 84509, 7673, 33775, 17825,
    102136, 98997, 180770, 60382, 119203, 164295, 77170, 134448, 108964, 31376, 146995, 163426,
    71362, 214974, 245245, 249465, 110400, 147286]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [50276, 150455, 38504, 40425, 412, 78299, 79693, 95964, 81474, 32057, 198, 24069, 60206, 112340,
    98938, 51399, 87652, 119203, 45997, 82082, 97627, 17271, 95887, 17789, 17984, 7673, 66027,
    134135, 17825, 137774, 51453, 8112, 18447, 60382, 164295, 125232, 77170, 98777, 11937, 121651,
    71362, 249465, 110400, 223861]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [22326, 44155, 150455, 38504, 22725, 79704, 17004, 22662, 412, 81332, 1154, 78299, 634, 40507,
    97631, 274, 40868, 112340, 81474, 90881, 8214, 8112, 45997, 32057, 26063, 26101, 82082, 79693,
    6940, 17271, 17984, 7673, 25934, 43817, 193559, 8010, 137774, 25728, 51453, 98762, 60174,
    164295, 164319, 9830, 61545, 11008, 253390, 83606, 21801, 89298, 223861]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [27930, 25014, 29123, 22490, 102053, 22310, 63783, 95832, 22573, 28457, 28163, 64994, 97631,
    6940, 192210, 274, 25125, 150455, 155306, 59142, 135887, 127118, 31301, 50391, 120535, 59500,
    70318, 63922, 22539, 31471, 40868, 33610, 22725, 81332, 17271, 29571, 127419, 164002, 59292,
    50491, 22613, 22423, 7741, 22819, 18227, 64068, 60045, 7964, 1154, 25876, 91665, 25934,
    141207, 59802, 60075, 31814, 163293, 170088, 87607, 42181, 7551, 162746, 70645, 141781,
    102096, 168830, 200657, 100373, 34259, 102124, 127351, 17753, 25726, 136273, 31934, 7377,
    51060, 87436, 50946, 125117, 1175, 172747, 60150, 24290, 41234, 7673, 33686, 59822, 210065,
    33721, 96007, 33775, 25321, 31884, 25539, 194721, 102153, 31956, 34408, 8256, 8010, 98997,
    8061, 32022, 179953, 42227, 17914, 26397, 59937, 33674, 68631, 28608, 102186, 19589, 189764,
    1342, 68007, 73053, 102464, 147454, 34968, 2276, 197793, 127613, 120366, 51912, 18950, 1888,
    206279, 23276, 28736, 71234, 91875, 10864, 99345, 1993, 45693, 222653, 34724, 28134, 178326,
    19125, 145544, 134269, 8851, 138337, 214370, 102396, 8880, 193684, 121889, 102275, 81597,
    19815, 73237, 183779, 109101, 125672, 26063, 45581, 35028, 102457, 168974, 8479, 103027,
    102687, 32090, 92032, 129522, 64431, 29970, 99462, 19704, 26021, 1763, 3036, 216882, 53557,
    32223, 125140, 23411, 187409, 102265, 215959, 32473, 46727, 9830, 73438, 11061, 102416,
    136121, 102436, 98345, 170587, 92922, 100307, 32668, 102572, 102601, 11649, 100559, 82065,
    41610, 39323, 67114, 68367, 3004, 98189, 46594, 32044, 60538, 184763, 149862, 99536, 26101,
    102526, 98777, 93183, 102751, 87811, 47360, 194605, 52685, 92654, 165015, 26669, 2346, 79816,
    80964, 102831, 33839, 99036, 32560, 214830, 184305, 47133, 96755, 67023, 227277, 160107,
    164628, 68659, 159144, 201905, 102892, 151233, 100849, 114244, 69674, 30202, 93389, 112566,
    138269, 54216, 71333, 4024, 82082, 113496, 71694, 127458, 157403, 93098, 140398, 68673, 10824,
    103014, 222539, 52406, 115199, 64230, 113359, 99417, 174667, 61545, 98300, 99562, 9910,
    175947, 233064, 102761, 32502, 11839, 61695, 243805, 3144, 102796, 136631, 102803, 3755,
    53762, 185323, 92726, 66929, 71550, 176895, 86580, 52279, 30139, 99673, 103068, 90066, 32649,
    64534, 194782, 97686, 218392, 136365, 102936, 203172, 102613, 71678, 46308, 42781, 102649,
    88296, 103002, 146455, 71726, 93154, 10956, 241512, 102837, 77396, 226631, 19334, 253390,
    47115, 26806, 102864, 107810, 99643, 103055, 9545, 3529, 187889, 109176, 103077, 103098,
    182495, 30257, 134902, 71756, 103173, 204097, 109620, 103187, 74464, 103235, 103269, 196993,
    188926, 103280, 103306, 103333, 103349, 103385, 165176, 116112, 142523, 103395, 103417,
    103449, 140582, 12499, 103484, 103498, 28806, 88504, 224316, 4450, 255485, 248710, 109880,
    248722, 214918, 185651, 258884, 231185, 214942, 252556, 255488, 91114, 168140, 20618, 190651,
    103545, 55370, 185758, 203028, 207687, 152549, 241031, 185792, 222782, 165440, 114715, 36438,
    199205, 248531, 13263, 237236, 148319, 36532, 103600, 67269, 4865, 103660, 103692, 103705,
    103718, 244872, 156646, 241927, 157826, 167518, 5044, 110338, 106107, 118891, 28832, 206058,
    20850, 13649, 110383, 146865, 99103, 140674, 140717, 103766, 249046, 108258, 181408, 13867,
    245120, 99796, 163511, 103834, 186056, 182614, 5208, 265819, 240497, 250558, 143473, 131447,
    215252, 178733, 103872, 42870, 99812]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [99849, 103893, 103907, 103941, 14036, 21167, 217137, 100592, 99930, 253457, 104042, 110837,
    191075, 37034, 123026, 14214, 56418, 247629, 264429, 211566, 104095, 107442, 263985, 214526,
    104101, 56468, 104112, 252664, 131707, 162557, 14431, 179070, 244982, 191239, 104213, 48628,
    198414, 219741, 94218, 104266, 227026, 48743, 234628, 245378, 135463, 104384, 104406, 104437,
    253499, 14839, 177761, 104474, 112978, 225997, 48903, 213800, 27535, 98485, 14976, 183981,
    104581, 6107, 48961, 100045, 30580, 94602, 104700, 218962, 188167, 195185, 183491, 231522,
    104842, 209031, 101810, 104854, 33887, 230190, 253527, 41740, 206929, 155125, 40706, 244743,
    30610, 104922, 202689, 238836, 67677, 186718, 104985, 100662, 105017, 238855, 94981, 21702,
    27696, 213895, 253566, 105119, 33242, 30653, 95116, 57687, 146898, 70549, 105123, 155663,
    88937, 49498, 221908, 246888, 97307, 245021, 15774, 163898, 133267, 15813, 140932, 33350,
    85447, 186887, 105258, 221304, 258579, 90510, 186903, 105270, 133396, 89084, 15927, 105285,
    87183, 105315, 159704, 105375, 97372, 16054, 111816, 105449, 105461, 191915, 33440, 161897,
    145076, 198718, 251696, 16416, 105574, 105596, 220257, 105632, 105658, 158340, 211122, 202897,
    214240, 248951, 201575, 172648, 238283, 105727, 150894, 124622, 99219, 260381, 218303, 16733,
    223521, 95728, 97456, 220307, 264205, 105791, 203003, 90664]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 2, 1) (1, 0, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [13, 50287, 64931, 187309, 59127, 28373, 6804, 22326, 39819, 24020, 44132, 44204, 158446, 28409,
    17413, 68983, 25107, 43923, 115025, 6960, 65797, 102083, 441, 7117, 22662, 167815, 7157,
    25262, 44340, 115126, 17464, 59361, 67999, 461, 41040, 25369, 18198, 182999, 64981, 65833,
    16956, 105814, 34052, 179177, 60227, 76908, 141805, 91734, 25168, 51091, 98143, 84635, 180173,
    8316, 78737, 69066, 120628, 22879, 29408, 28632, 44951, 29909, 125005, 180199, 236644, 39835,
    183026, 66011, 22927, 1272, 86341, 28090, 28443, 18884, 86061, 50880, 65955, 50992, 51265,
    168904, 68451, 51920, 51552, 59415, 25520, 65946, 164210, 81474, 23199, 45271, 108826, 17872,
    244148, 108911, 108866, 73767, 217092, 23027, 45709, 51545, 64406, 140424, 179722, 106735,
    76994, 18217, 26369, 22837, 18242, 91684, 18009, 193559, 188318, 169046, 81516, 71399, 216100,
    33742, 2814, 164523, 129854, 107046, 92133, 169565, 100834, 2246, 52060, 52070, 23334, 71260,
    129624, 35331, 61667, 152059, 11266, 19344, 92875, 107366, 108686, 39231, 11639, 47186, 67084,
    108166, 122189, 102983, 32763, 38560, 18032, 72433, 17734, 98159, 7477, 162773, 160334, 64352,
    60397, 19664, 66713, 180802, 35274, 180891, 167768, 107229, 19296, 81224, 53637, 69500, 20026,
    47383, 129982, 66442, 53686, 11108, 113919, 3080, 213179, 120077, 211275, 130045, 154750,
    26733, 11192, 24675, 202040, 170606, 66205, 66532, 196971, 141996, 52963, 10331, 195175,
    175700, 142193, 30179, 220807, 109471, 100868, 170701, 24465, 73693, 66597, 53337, 107381,
    88027, 96375, 10776, 47669, 46370, 109852, 233079, 119702, 185713, 110112, 13126, 246460,
    245268, 36374, 27219, 13488, 155279, 64725, 55737, 27356, 110484, 107408, 178699, 47905,
    116633, 141540, 212829, 55877, 253857, 27418, 106572, 108380, 163199, 215783, 210424, 14551,
    106476, 111185, 14666, 177645, 150726, 199482, 107504, 182709, 163246, 100015, 37563, 57086,
    67632, 253262, 250612, 153818, 57356, 23839, 250661, 126526, 94935, 100681, 212065, 27676]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 4, 3) (1, 0, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [23981, 39777, 28423, 94, 63801, 31201, 63840, 59376, 6987, 471, 124850, 135857, 7276, 22273,
    27943, 167691, 127332, 30933, 79704, 17032, 60209, 22526, 91560, 78343, 59720, 31216, 41328,
    200865, 91591, 31446, 158926, 65039, 292, 59245, 17952, 107679, 41143, 60256, 7853, 102209,
    74262, 149848, 78545, 101970, 65923, 80747, 22956, 24532, 61280, 184644, 18415, 42430, 24163,
    173682, 156773, 32417, 188568, 66831, 60549, 66838, 26143, 73850, 114429, 66944, 42521, 53989,
    82450, 73651, 11725, 71347, 93134, 228890, 244245, 13197, 183122, 169668, 152720, 110293,
    74987, 110668, 24902, 104451, 149621, 57169, 107894, 153919]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 8, 7) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [16864, 44113, 22218, 63801, 70569, 59376, 167691, 124850, 28044, 6987, 471, 179028, 68787,
    34113, 79704, 22273, 7052, 292, 28559, 64094, 7276, 149848, 80747, 107024, 31446, 158926,
    51321, 41328, 1362, 158494, 91560, 22970, 248507, 108851, 17952, 7168, 60256, 1286, 44548,
    65994, 24167, 102209, 213218, 100429, 53989, 32396, 68805, 60209, 86196, 50600, 64298, 112928,
    81671, 119360, 51674, 200733, 61474, 138068, 115472, 65486, 114429, 28222, 74262, 182327,
    129716, 82450, 73651, 11725, 60729, 93119, 228890, 135209, 259516, 74987, 110668, 93632,
    131642, 213746, 78542, 197293]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 8, 5) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [6832, 16864, 44113, 22218, 94, 70569, 109, 107136, 6986, 105839, 34113, 79704, 7052, 292,
    96212, 515, 7266, 7715, 25190, 28559, 107024, 18274, 22526, 22970, 24167, 173682, 102209,
    193661, 26970, 66257, 91846, 200733, 98224, 213218, 99482, 8531, 100429, 198839, 32396, 68805,
    80747, 22956, 1287, 233185, 81671, 1629, 122283, 173739, 106777, 65486, 107060, 140510,
    212488, 174544, 92684, 28222, 105964, 66944, 9465, 93119, 135209, 13638, 48068, 21398, 213746,
    144548, 153935, 218033]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 8, 5) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [6832, 97474, 77896, 22218, 94, 63801, 31201, 146, 70569, 184551, 6987, 63982, 30933, 68965,
    105839, 7052, 17032, 515, 22526, 22970, 79704, 7266, 18274, 164157, 135857, 17195, 127332,
    28559, 91560, 31446, 24167, 193661, 8531, 26970, 78545, 17952, 200865, 1380, 91591, 173682,
    156773, 200733, 102209, 61474, 174690, 32480, 74262, 82450, 198839, 11618, 66257, 107679,
    7176, 60256, 22956, 91846, 18415, 84831, 17651, 117667, 51674, 195467, 98224, 32417, 2233,
    188568, 66831, 66838, 106777, 20104, 212488, 114429, 66944, 42521, 53989, 73651, 71347, 67206,
    222524, 13638, 228920, 48068, 213746, 56697, 163314, 149621, 196280, 144548, 153919, 228680]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 8, 7) (1, 0, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [70285, 15, 64931, 187309, 50287, 33527, 6832, 22273, 22218, 44113, 70569, 135855, 39819, 28409,
    25107, 158446, 43923, 441, 40782, 292, 39835, 147492, 44548, 28559, 41328, 34113, 141805,
    59361, 91734, 69101, 233185, 28044, 120628, 180173, 184571, 105814, 80747, 107024, 24259,
    51176, 236644, 22756, 18274, 78737, 86196, 108826, 64298, 51025, 200733, 92052, 7754, 18892,
    18217, 22837, 7637, 1362, 19625, 61376, 157421, 73767, 1579, 125249, 108599, 32097, 122283,
    68805, 98143, 65955, 29236, 60397, 195175, 100537, 125803, 78733, 84478, 81671, 64352, 29152,
    19678, 79973, 86626, 65486, 32272, 66442, 207410, 53686, 101180, 61667, 100429, 141417, 28222,
    69553, 92707, 28234, 40082, 11266, 9465, 182327, 9487, 196971, 52963, 109434, 2538, 71327,
    115752, 129716, 165064, 54520, 109467, 108686, 170701, 54536, 108058, 60677, 73693, 42114,
    28262, 88027, 60729, 93119, 99772, 32763, 203218, 109852, 235773, 214955, 147072, 265298,
    110087, 215078, 72585, 110112, 245268, 184081, 69850, 259516, 75131, 214673, 171437, 36820,
    55925, 110668, 108388, 225566, 110940, 93993, 21398, 210424, 213746, 37266, 161232, 48456,
    230696, 68905]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 4, 1) (1, 0, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [59127, 50326, 44132, 22326, 28443, 22662, 17464, 64094, 113741, 31223, 7157, 34052, 7276,
    31271, 67999, 76908, 25369, 84509, 134187, 60227, 78545, 183026, 50992, 158926, 44682, 79765,
    471, 64981, 51091, 22927, 70748, 115168, 164210, 1272, 70966, 42430, 61318, 217092, 216100,
    51552, 107651, 25262, 66011, 72433, 84635, 162773, 193559, 125005, 119360, 51674, 66713, 2814,
    35274, 169565, 207108, 154742, 74262, 53845, 92875, 53989, 82450, 220807, 39231, 11639, 67084,
    108166, 108196, 47669, 13126, 178699, 250088, 55984, 78542, 106476]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 8, 3) (1, 0, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [67955, 6829, 109, 115024, 33545, 16891, 44132, 64094, 38536, 7139, 113741, 34052, 7276, 31271,
    67999, 183026, 84509, 60227, 188660, 128751, 17528, 183207, 51922, 33644, 59466, 40229, 18353,
    50992, 34235, 61318, 8486, 108540, 66713, 47669, 471, 180763, 95976, 25939, 231723, 9106,
    206423, 207108, 92873, 82004, 101239, 96897, 99680, 82450, 54254, 67084, 108166, 93129,
    207528, 55984, 67337, 168759, 202498]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-1, 8, 1) (1, 0, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [67955, 6829, 109, 31255, 72636, 115024, 33545, 64094, 7139, 34052, 6986, 112946, 17528, 108540,
    176814, 22326, 84509, 91820, 217092, 38536, 22956, 18353, 23225, 71399, 206423, 47669, 44285,
    33644, 59466, 7109, 180763, 189713, 96034, 96212, 84635, 193559, 193661, 23320, 207108, 35812,
    198839, 54254, 93129, 20887, 229422, 55984, 67337, 168759, 94022, 210387, 228494, 131601,
    261186, 202498]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 8, 1) (1, 0, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [109, 44132, 115025, 6986, 22326, 17116, 7157, 28632, 7353, 34052, 44526, 17528, 7276, 60227,
    71066, 76908, 7117, 183207, 64981, 59415, 44951, 50992, 125005, 71399, 183026, 51091, 189713,
    22927, 22956, 115168, 96212, 72464, 229780, 107196, 23225, 169046, 217092, 102209, 26970,
    108196, 66257, 180763, 96034, 73137, 91846, 84635, 193559, 66713, 2800, 35274, 51552, 207108,
    140510, 212488, 154742, 66532, 220807, 198839, 107381, 213062, 62055, 232827, 180575, 13126,
    218775, 185865, 30291, 20887, 178699, 131601, 215783, 106476]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 8, 3) (1, 0, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [70285, 67955, 22273, 6832, 22218, 6800, 33527, 22326, 70569, 72636, 64968, 109, 25107, 158446,
    115025, 44113, 7139, 6986, 144, 43931, 178301, 40782, 25150, 22677, 38504, 17097, 17116, 7109,
    59361, 29196, 28559, 180723, 254, 7157, 79704, 17526, 50935, 187714, 64006, 292, 18892, 90881,
    7353, 180763, 68805, 22956, 1147, 112946, 233185, 16904, 81474, 8342, 38734, 18274, 178398,
    7942, 8112, 25520, 189713, 51122, 180173, 69101, 71066, 147527, 160257, 34113, 108813, 91705,
    22756, 18088, 25728, 184731, 17951, 9693, 102209, 78939, 102704, 173778, 96034, 91846, 96212,
    23199, 7244, 84635, 29909, 206412, 8134, 125005, 64298, 23225, 69122, 29236, 121813, 71399,
    157421, 98224, 9241, 26127, 32522, 7754, 7637, 1350, 98143, 193559, 25631, 79860, 45309,
    125544, 18610, 121950, 9797, 8982, 47383, 84926, 11081, 53703, 141417, 26733, 28222, 35812,
    28234, 134597, 142312, 195409, 11232, 23113, 3887, 29276, 85110, 100537, 165064, 10537, 19510,
    79517, 10684, 93119, 26970, 92543, 32396, 65946, 98159, 7257, 229780, 18447, 117700, 176772,
    1583, 80786, 121362, 189985, 92218, 107229, 81773, 79973, 19296, 109244, 10997, 66442, 92624,
    115388, 11116, 52766, 26746, 11257, 105964, 115593, 42688, 142193, 10390, 106015, 11478,
    82052, 71327, 129716, 142014, 12019, 198839, 250768, 106022, 32688, 11738, 108196, 26350,
    99772, 246382, 103252, 264764, 203218, 109852, 135095, 180575, 265174, 13056, 138861, 67246,
    218775, 185865, 62573, 90816, 178699, 205745, 262432, 36820, 48068, 93685, 98447, 32885,
    210387, 211580, 131601, 107164, 215783, 213746, 261186, 247538, 258456, 253803, 166550, 95248,
    258502, 105182, 199826, 33330, 176170, 205353, 106320, 15994, 189134, 149804, 255776, 197364,
    21801, 223803, 106364, 106383, 145290, 27874, 238520]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 4, 1) (1, 0, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [15, 50287, 31255, 169380, 64931, 441, 39835, 44132, 28409, 78737, 45271, 63810, 34052, 120628,
    108599, 64981, 51176, 236644, 22927, 95860, 91734, 183207, 184571, 461, 76908, 18198, 217092,
    51552, 106777, 61667, 100429, 154750, 54520, 73693, 28262, 88027, 47186, 147072, 152847,
    75131, 153220, 247909]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 8, 3) (1, 0, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [15, 32, 100718, 31255, 169380, 187309, 441, 22713, 51453, 44285, 28900, 28409, 28044, 78737,
    51176, 120877, 95860, 64129, 22601, 31271, 141805, 106387, 91820, 108599, 11008, 39819, 70663,
    17158, 91663, 1362, 108826, 91734, 146447, 3699, 212465, 61667, 100429, 146995, 39084, 163426,
    243208, 225566, 262235]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 8, 1) (1, 0, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [32, 63761, 6828, 33945, 169380, 39806, 6850, 44155, 100718, 63810, 187309, 79693, 17132, 25028,
    44285, 31271, 17077, 64129, 91615, 17158, 51453, 97560, 40507, 77940, 67988, 18060, 34351,
    8214, 98762, 39084, 70663, 22601, 412, 17720, 18265, 22991, 137774, 23019, 60174, 180552,
    212465, 40664, 32057, 96506, 20165, 19382, 173188, 96884, 28262, 9593, 136395, 93961, 95078,
    15663, 223861, 202980]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 8, 1) (1, 0, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [15, 31255, 6828, 50292, 39806, 169380, 79693, 28409, 441, 22387, 63810, 129371, 40507, 45271,
    51453, 44132, 17077, 70915, 70663, 311, 464, 25904, 174290, 185, 44285, 28044, 95860, 140263,
    7295, 64129, 22601, 72651, 33644, 66257, 183207, 212465, 108548, 81066, 10122, 18803, 73693,
    106858, 148240]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 8, 3) (1, 0, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [15, 16864, 6832, 22218, 39806, 6804, 44113, 28373, 70569, 22326, 44132, 109, 25107, 115025,
    39835, 28409, 6986, 292, 441, 6870, 22677, 168366, 6960, 17019, 7157, 76908, 16918, 25168,
    68983, 7052, 64981, 180727, 28559, 59572, 65797, 7117, 7557, 79704, 60227, 117573, 16956, 515,
    311, 25369, 78737, 44951, 129371, 29408, 22662, 25190, 59415, 7715, 236644, 28726, 8288,
    84635, 247341, 22970, 105839, 18206, 51091, 189713, 7176, 25904, 28672, 8134, 180199, 18274,
    28054, 66257, 81474, 22879, 69118, 51163, 102209, 174290, 22927, 73137, 91846, 45271, 29909,
    151003, 17651, 195467, 217092, 156773, 200733, 18892, 76994, 108813, 25902, 18242, 25306,
    125005, 22991, 24167, 9693, 71399, 212337, 216100, 33742, 98224, 193661, 122283, 11618, 26970,
    108196, 38560, 38734, 23199, 1287, 108826, 8198, 8643, 121105, 92133, 125544, 108599, 212465,
    99368, 25814, 32480, 84926, 10997, 11039, 3195, 92684, 26733, 52766, 136900, 105964, 19352,
    9487, 52963, 182450, 108686, 10486, 79517, 11738, 9593, 26383, 86061, 880, 1272, 7257, 162773,
    229780, 193559, 164253, 23225, 25754, 19664, 2800, 172862, 1629, 180802, 121271, 60449,
    100834, 52070, 8906, 106675, 125601, 119229, 19905, 107292, 19296, 26127, 81224, 23466, 26143,
    29257, 47383, 106777, 81066, 207410, 107060, 53703, 11116, 140510, 212488, 184279, 3080,
    11135, 185025, 26688, 86084, 154750, 172956, 2410, 10122, 53800, 66944, 24675, 182327, 202040,
    46276, 96819, 90983, 3491, 108115, 129716, 30179, 54520, 100868, 87444, 73693, 198839, 228149,
    107381, 47186, 10684, 92543, 109191, 32396, 12137, 77527, 185511, 130540, 27103, 4384, 12725,
    110112, 13126, 245268, 36374, 190771, 127030, 30291, 27227, 251941, 152847, 222524, 13638,
    32773, 55737, 178699, 253743, 205745, 47905, 75131, 214673, 212829, 55877, 48068, 143533,
    186237, 197129, 153220, 247909, 236834, 208004, 131601, 163199, 215783, 213746, 210830,
    212590, 100643, 106476, 186478, 196280, 175223, 106991, 252186, 107023, 253262, 153818,
    153935, 27626, 72312, 244221, 49231, 27676, 6728, 218033]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-3, 4, 3) (1, 0, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [64931, 97474, 22387, 146, 59127, 94, 63982, 6828, 158446, 127332, 77896, 43923, 461, 180173,
    158921, 168904, 68965, 30933, 65833, 28632, 141805, 22526, 120612, 91591, 173682, 68451,
    61667, 28443, 17413, 17195, 59361, 183026, 18217, 69066, 34175, 7266, 120628, 34466, 188318,
    108911, 76958, 169565, 64414, 106735, 93339, 78497, 135857, 149848, 67999, 65946, 64256,
    86341, 65955, 18415, 84831, 164157, 129812, 149989, 45309, 107046, 174690, 53686, 10140,
    53825, 109467, 23544, 32763, 109852, 228920, 108380, 163246, 6430, 250612, 111585, 228680,
    30634]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 8, 7) (1, 0, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [70285, 50287, 64931, 146, 59127, 22273, 158446, 17116, 43923, 41040, 28632, 65832, 461, 180173,
    22756, 233185, 39819, 34113, 141805, 7266, 120612, 51552, 254, 59361, 183026, 98143, 7295,
    120628, 169539, 157421, 107046, 61667, 135857, 28443, 96034, 69066, 65955, 84831, 81671,
    169565, 66442, 53686, 69218, 28222, 109467, 99721, 88027, 62055, 93119, 26350, 32763, 109852,
    184081, 107408, 211402, 93741, 106572, 108380, 21398, 210424]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-5, 8, 5) (1, 0, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [70285, 50333, 169380, 72636, 50292, 6828, 144, 158446, 22387, 22273, 17116, 63982, 63810,
    43931, 70663, 27936, 38504, 464, 17077, 135857, 233185, 157421, 120612, 180173, 158921, 76958,
    213201, 65832, 22601, 112946, 45309, 185, 254, 19568, 96034, 70743, 1350, 65955, 95860, 7266,
    84831, 1593, 20102, 28234, 35551, 20357, 18803, 62055, 26350, 47671, 185421, 264764, 134977,
    13029, 20677, 184081, 36982, 13996, 32885, 14188]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 8, 5) (1, 0, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [67960, 97474, 146, 22387, 59127, 50292, 464, 6828, 63982, 77896, 63810, 120513, 28443, 65832,
    38504, 30933, 27994, 34175, 2186, 135857, 254, 78545, 19568, 69066, 91591, 173682, 76958,
    1593, 46616, 17199, 96034, 7266, 158921, 60349, 45309, 213201, 169565, 64414, 106735, 99721,
    17413, 59361, 183026, 25392, 86341, 18415, 120612, 34466, 84831, 164157, 149989, 18555,
    188568, 73381, 107229, 247478, 20102, 174690, 10140, 20357, 18803, 185421, 82143, 20677,
    211402, 36982, 163246, 132677, 111585, 228680, 30634]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (-7, 8, 7) (1, 0, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,8,7) (1,0,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,8,5) (1,0,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,8,5) (1,0,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,8,7) (1,0,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,8,3) (1,0,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,8,1) (1,0,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,8,1) (1,0,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,8,3) (1,0,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,8,3) (1,0,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,8,1) (1,0,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,8,1) (1,0,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,8,3) (1,0,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,8,7) (1,0,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,8,5) (1,0,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,8,5) (1,0,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,8,7) (1,0,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,8,-1) (1,0,1) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,8,-3) (1,0,1) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,8,-3) (1,0,1) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,8,-1) (1,0,1) R11.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,4,-1) (1,0,1) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,8,-5) (1,0,1) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (5,3,3) (7,8,-7) (1,0,1) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,8,-7) (1,0,1) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (5,3,3) (5,8,-5) (1,0,1) R11.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,4,-3) (1,0,1) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,8,-5) (1,0,1) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,8,-7) (1,0,1) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,8,-7) (1,0,1) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,8,-5) (1,0,1) R11.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,4,-3) (1,0,1) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,8,-1) (1,0,1) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (5,3,3) (3,8,-3) (1,0,1) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,8,-3) (1,0,1) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,8,-1) (1,0,1) R11.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,4,-1) (1,0,1) R11.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,8,-1) (1,0,1) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,8,-3) (1,0,1) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,8,-3) (1,0,1) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,8,-1) (1,0,1) R11.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,4,-1) (1,0,1) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,8,-5) (1,0,1) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,8,-7) (1,0,1) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,8,-7) (1,0,1) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,8,-5) (1,0,1) R11.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,4,-3) (1,0,1) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,8,-5) (1,0,1) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,8,-7) (1,0,1) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,8,-7) (1,0,1) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,8,-5) (1,0,1) R11.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,4,-3) (1,0,1) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,8,-1) (1,0,1) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,8,-3) (1,0,1) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,8,-3) (1,0,1) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,8,-1) (1,0,1) R11.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,4,-1) (1,0,1) R11.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,8,7) (1,0,1) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,8,5) (1,0,1) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,8,5) (1,0,1) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,8,7) (1,0,1) R11.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,4,3) (1,0,1) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,8,3) (1,0,1) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,8,1) (1,0,1) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,8,1) (1,0,1) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,8,3) (1,0,1) R11.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,4,1) (1,0,1) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,8,3) (1,0,1) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,8,1) (1,0,1) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,8,1) (1,0,1) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,8,3) (1,0,1) R11.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,4,1) (1,0,1) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,8,7) (1,0,1) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (5,3,3) (-5,8,5) (1,0,1) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,8,5) (1,0,1) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (5,3,3) (-7,8,7) (1,0,1) R11.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (5,3,3) (-3,4,3) (1,0,1) R11.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (5,3,3) (-1,2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,3,3) (0,1,0) (1,0,1) R11.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (5,3,3) (0,1,0) (1,0,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo2.R11.PosY
