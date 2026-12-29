/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R04Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R04.PosY
/-- Packed bitset 0 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask0 : Nat := sunMask% [
  "f842f54c56ff0802fcaaaffa2a32f6080af00902ff5cc6f48802f1c80ff1a89afaffffff5e4ff4193bff08",
  "0affbefaffeafaf12f02f4aaf2f24cfff47333f32262f3f22af6aeaffaa23ffe222ff223f6ff72a2f3b222",
  "f3fffffffbbbfe2232ff766ef6322aff222ff2aafaffe6f6f72f32f2abf2f632f6f60ff0fa1fd1f30f8ff6",
  "ffaffa2f91f64feff60f8fff1fa1ff8f81f2ff8ff6ffffff1fa0f25fccf60f88ff4fcff6afaaffaff4f30f",
  "8ff22ff8f20ff0f62a3af222faf3323af6ffffff223afe223af2233aff32baf2a33af262bff3aabafa3a3a",
  "fa767ff622bbff223af2eefeffa2fff3efbafa22faf222faf2511ff1ffffff1f0ff4baaffa3012f4100af0",
  "11f2ff1082f09102f0111ff1ffffff1222f2f4cef4120efff00af0ffffffb2f2f31f02f0ffffff5ff6f5d5",
  "55f59155f19115f5bbbffbd1f5fd911ff1911fffb195ff999df9919ff1f99ffbffffffd5fff5ffffffb33f",
  "f3bbbfffb1f5f19f15f591f5f1f1fdf1888af88acaf9c88afcaaaffa999bfd888bf8898affffffffaacaf8",
  "f88ff8fdffff88aafadccefcf88aff89cffaaaaaffaefaf9ff8af8a8faf898faf8ffffff9955f1d915f5bb",
  "bffb99fdfddd5ff5b915ffd995f1ffffff991ff1bd9dfb9b35f3df5df5bb3fff9f1df1bbbffffbf7f39f15",
  "f199fff199fff11193ff55d5ffffffffbbbfff1f99ff999bfff199ffff91ff9391fffffffff999ff11bfff",
  "55dfff1199ff11f9fffffffff1ffff7ff7ff93f1ff13f1ff0000f000f4f100f1f4afaffa0411fff00ff8ff",
  "ffff1081f08f0ff01f1ff1a898fa0020f2ffffff111fff1008f0aafaffa0f4f14ff4f488f0f0ccfcfc1f80",
  "f0fffffff444f4ffffff1111f5008af00100ff1080ff8800f0012ff0ffffff0020f2544ff48a88ff200ff0",
  "ffffffa0f0f1ff81f000f0f014f0f8f042f2ffffff0f00f4ffffff0010f5f00af00101ff1fb0f0f115f900",
  "0ff0a8d8fa0020f2ffffff3119ff11fff0aafaffa0f1f11f91f1ffffff80f1f000f6f4ffffff00f4f6aaff",
  "faf6fef640fef245f4ffd8fcf8c0f4f0fffffffffcfa01f4f6f6fef600ffff01fcf0aafeffa0f4f1ffffff",
  "00f4f02ff6f2ffffffaaeffbeefffeaabffaaebffeaaaffaffffffbeaffafaaffeaaaffaabbffffeeffeff",
  "ffffeaag10/bbfffaffffbafeffaaafffaaafffa0500f81440f90480fcaeaffe0410fc148afa0500ff14a8",
  "f8a622fe1ffff8acf8faf621fe5f5cfc2428ff0408f8bfbbffffffff1f11f904f0f9f5f5fd0f00f40040f1",
  "00f0f4fbaffa899fff201ff00901ff1081f8c4c4fc000fffa89cfaf0e0f2ffffff2008g14/a0f0f12f80f4",
  "10f0f011f1f90210f012f0f1ffffffaabffa4754f4031af0ffffff9a98ff8a12f0021ff8fffffff630f2f7",
  "5df50218ff021cffaafafff2f8f1ffffff22f0f006f1f0g121/111f14440f14000f4ffffff62b2f6d0fbf0",
  "4544ff72aff2d000ff401ff2e899faf0a8f6544cf4g18/e0f0f14ff0f040f0f840f0f40004f18068f1ffff",
  "ffafbffb0010ff410af10121ff9898f9cf45f5040ff1f898fb0f2ff3544cff000fff00fcf1fabaffe8f8f3",
  "2f00f111f1f1ffffff0030f10560f10020f4ffffff88b8fcffffff89a8ff3fa0f0c068f1446ff4f8b8fbff",
  "ffff746cf4082fff0028f0fffffff6f4f50f20f000f0f04ff4ff4f02f0ff4ff54f82f4ffffff4ff2f44f0f",
  "f84f82ffdf83f0df13f9cf8ff9efdafa7f33f75f6ef45f1bff4ffeffffffffeff2f35f02ffffffff4ff2f0",
  "4646f44c4ff54444f4feeffefcdcfc444ff4g13/cc4f4555ff5ecdcfe4674f6feeffe444cff444cf4eeeef",
  "ff4f4f54f4ff4ccfcfc54f5f4f2f2f2f2f2f3f222f6faaffaf232f6f22af2f322fffeeefefffffffbaffaf",
  "abefff222f2f66ff6fafafff22ff2fbaafff2f2f3ff73f3fff2f2fff2f2a000f0f5f5fdb000ffaaaffaa01",
  "0f4a00af2f988ffbf91f3a000f8f22ff2af98fab061f6f44cf6e4fcffff0ff0eaaefff1ffffaffff0b0f2f",
  "0a2f0ff91d1f18050f3c454f5ffffff8150f5b19ff1893fff9fb0f38010f9821ff1ffffffc474f7d4fcf58",
  "01fff841ff1aabaffb0f0f18f11f18ff4f18ff0f14c7cff0858ff0918ffaabfff2a3aff185eff4d5eff189",
  "fff881cff081fffa898ff0838fffc5cff0818fff819ffaffaffa9f8ff4f5cff08f8ff2cf8ffffffffabcaf",
  "92f02f5faeffaae9ffc339bf12302ffffffffa20af023fff1aa9afa3333ff764efff31bff260af0aafaffa",
  "6f6ff2f1af066f6f466f6f44200f0624ff16200fcfbbffb4211f4e22ff2c320ffffffffc600f152fff0efd",
  "cfe4220fa5efcf4ca88ff4348f0eaaeffe6f0f14f00f042f8f1g12/0f40f14f4ff4ffffff0f10fc0f0af01",
  "f11ff1f82f4cf00f00f0ff0afbafa8fa9fe5f4cf48f48ff0f08f0afbaffaff8fd1f00f08ffaf84ff4ff"]

/-- Packed bitset 1 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask1 : Nat := sunMask% [
  "f802f04c46ff0802f4aaaffa2a32f6080af00902ff5cc6f48802f0080ff0a89afaffffff5c4ef4191bff08",
  "0affaafaffa8f2f10f02f02af2f24cfff43333f32262f3f222f6aaaffa223ff6222ff223f2ff32a2f2a222",
  "f2ffffffaabafa2222ff766ef6222aff222ff2aafaffe6f6f72f22f222f2f222f2f20ff0f21fd1f30f8ff6",
  "afaffa0f90f64fcef60f8fff1f80ff8f80f2ff8ff2ffffff0fa0f25fccf60f88ff4fcff6afaaffaff0f30f",
  "8ff20ff0f20ff0f2223af2227af3223af6ffffff223af6223af2233aff32baf2a23af2223ff2aabafa223a",
  "f2767ef6223aff223af2eefeffa2fff3afbafa22faf222faf2111ff1ffffff1f0ff4baaffa1012f4100af0",
  "11f2ff1082f09002f0111ff1ffffff1022f2544ef4100afff00af0ffffffb2f2f31f02f0ffffff5ff6f4d5",
  "55f59155f19115f5bbbffb91f5f5911ff1911fff9195ff999df9911ff1b99dfbffffffd5fdf5ffffffb33f",
  "f3bbbfffb1f5f19f15f191f5f1f1f5f1888af888caf9888afcaaaffa999bfd888af8898affffffff888af8",
  "f88ff8fddfff88aafadccefcf88aff888ff8aaaaffa8faf9ff8af888faf888faf8ffffff9955f19915f5bb",
  "bffb99fdfddd5ff59915ff9995f1ffffff991ff1b99dfb9935f3dd5df5bb3fff9f1df1bbbfffbbf7f39f15",
  "f199fff199fff11191ff55d5ffffffffbbbfff1f91ff999bfff191ffff91ff9191ffffffffb999ff11bfff",
  "55ddff1199ff11f9ffffffffb1ffff7ff7ff11f1ff11f1ff0000f000f0f100f0f4afaffa0010fff00ff0ff",
  "ffff1080f08f0ff01f1ff1a898fa0020f2ffffff111fff0008f0aafaffa0f0f14ff4f400f0f0ccfcfc0f00",
  "f0fffffff444f4ffffff1111f5000af00100ff1080ff8000f0000ff0ffffff0020f2544ff48888ff000ff0",
  "ffffffa0f0f1ff00f000f0f000f0f0f000f0ffffff0f00f4ffffff0010f4f00af00100ff1f80f09111f100",
  "0ff0a898fa0020f2ffffff1119ff00fff0aafaffa0f0f11f11f1ffffff00f0f000f4f0ffffff00f4f4aaff",
  "faf2f6f600fef045f4ff98fcf880f4f0ffffffaffcfa00f4f276fef600ffff00fcf0aafeffa0f4f1ffffff",
  "00f4f02ff6f2ffffffaaeffbeeeffeaaaffaaabffeaaaffaffffffbaaffaaaaffaaaaffaaabfffeeeffeff",
  "ffffaaafffffffffbbbfffaffffbafaffaaafffaaafffa0400f80440f90400fcaeaffa0410fc040af80500",
  "ff1480f8a622fa0ffff8acf8faf420fa5f4cfc0408ff0408f8bfbbffffffff1f11f904f0f8f5f5fd0f00f0",
  "0040f100f0f4aaaffa889fff000ff00100ff1080f0c444f4000fffa898faf020f2ffffff0008g14/a0f0f1",
  "0f00f000f0f011f1f10210f002f0f1ffffffaabffa4654f4021af0ffffff9a98ff8210f0021ff0fffffff2",
  "30f2f75df50218ff0218ffaabafff2f0f1ffffff02f0f002f0f0g120/5111f14040f14000f4ffffff6232f",
  "640faf04544ff72aff2c000ff400ff0e898faf020f2544cf4g18/e0f0f14ff0f040f0f040f0f00000f1004",
  "0f1ffffffafaffb0010ff000af10100ff9888f9cf44f5000ff1f898fb0f2ff3544cff000fff00f8f1faaaf",
  "fa0f0f10f00f111f1f1ffffff0020f00060f10020f4ffffff88b8fcffffff89a8ff1fa0f08020f0446ff4f",
  "8b8faffffff546cf4002fff0028f0ffffffe4f4f50f20f000f0f04ff4ff4f02f0ff4ff14f02f4ffffff4ff",
  "2f44f0ff04f02ff5f82f0df13f1cf8ff8ef9afa5f33f35f4ef45f1bff4ffaffffffffeff2f14f02fffffff",
  "f4ff2f04444f4444ff54444f4eeeffeccdcfc444ef4g12/c444f4555ff5ecdcfe4464f6feeefe444cff444",
  "cf4eeeeffe4f4f54f4ff4ccfcfc44f4f4f2f2f2f2f2f3f222f6faaffaf232f6f22af2f322fffeeefefffff",
  "ffaaffafabafff222f2f66ef6f2fafff22ff2faaafff2f2f3ff33f3fff2f2fff2f2a000f0f5f5f5a000ffa",
  "aaffaa010f4a00af0a988ffbf91f1a000f0a22ff2af98faa020f2f44cf4e4fcffff0ff0aaaaffb1ffffaff",
  "ff0a0f0f0a0f0ff9111f18050f1c454f5ffffff8010f5911bf1811fff9f90f18010f1801ff1ffffffc474f",
  "7d4fcf5801fff801ff1aabaffa0f0f18f10f18ff0f18ff0f14c5cff0858ff0818ffaabfff2a3aff081aff4",
  "d5cff189fff8818ff081fffa898ff0838fffc5cff0818fff818ffafbaffa8f8ff4f5cff08f8ff08f8fffff",
  "fffaacaf92f02f4aaaffaaa9ffc331bf12302ffffffffa202f022fff0aa9afa3333ff764efff31bff220af",
  "0aafaffa2f2ff2f02f066f6f466f6f44200f0424ff14200f4fbbffb4210f4622ff24300ffffffffc200f04",
  "2fff0eedcfe4220f256fcf4ca88ff4208f0eaaaffe2f0f14f00f042f0f0g12/0f40f14f4ff4ffffff0f10f",
  "40f0af01f11ff1f80f08f00f00f0ff0afbafa8fa8fa5f4cf40f08ff0f08f0afaaffaff8f90f00f08ff8f84",
  "ff4ff"]

/-- Packed bitset 2 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask2 : Nat := sunMask% [
  "fffff5ffffff9ffffdg11/6ffffffffefffffffff9f8ff1df9ff1ff9ffag12/dg11/bg10/7ffaffebfffff",
  "dffffcg125/bffffffffaff7ffffffffb3g17/3ffffaffefffff7ffffffffaafafffffffffcg10/affffff",
  "7ffffbff2fff8fffff8ff2ffff2ffffffbfbff7ffffff3fbffeg12/3ffafeg11/3fffbfe3fbefaffffff6g",
  "17/bffff3ffbbfbffffff2ffefb5ffffdffffffbf9fffbfafff3fbff6ffffff7g10/69fbfff1f9ff1fffff",
  "f1faffaffffffffcg15/bffff3g17/dfffff7ffffffffb5g11/7g14/bfffff9f9df9ff9ff1ff9ffbg24/bf",
  "ffffbff7ffbfb7f79ffdfffffdfdg132/dff5g23/7ffdffdg19/bdff7g31/bfff7ffdfffffdffff91g38/b",
  "ffffffffbf91g10/bbff5g11/dfdg21/7g11/5ff5ff2ffff2ffffff8ffff5bfffff7g17/bff3fe9fcff0df",
  "dff5affffaafebfag18/bfffffaff7fbffffffcg11/5ffff8ffffffffc4fdffffff7fb3ffffffff7fafff7",
  "ff0ffcf90ff4ffffbg18/cfcg15/eff3fbffa3fffff0fffff0f8fffffeffffff8f89ffffffffafbg23/ddf",
  "98f9ff8ffffffffeffag24/bffbfbbfbbfbffffff8ff9fffffff5g12/ag10/7ffffff7fffffdffffecffff",
  "8g17/eg24/affff3ffffff8fffff2ffffag12/efffffbfbg21/bfffffffbfffafbffbg18/eg13/bfffbg17",
  "/ag125/3g19/bg15/7fbbff1ff9g14/bf9g17/dg18/bff3fbbff9ff9ff1fffffag26/6f7g12/9ff9ff8f9f",
  "f78f9ffbffffffffb2g11/dg17/bfbfffffffff3ffcg130/1ffffffdffcf5ffffffeffaf6fffffffffefff",
  "ffff6dff8ffdffff2fffffffffafeg27/bf7fffaf2eff8ffcff8fcg18/afbfffbfbbg10/efff9ffaffcfcd",
  "ff9f9fffffffffcfafffffffffefeg11/bfffefffffefefff9g11/9g38/afffff0fffff8ffcfffffffbbg1",
  "4/cg20/7ffffffffdff7g128/7g11/dfcg39/5fdfffefffffeg11/6fcdffffffffefefffffffff6fefffeg",
  "131/bg11/bfaaffafafffffbag10/aaffbffbg10/bfffefbfffbffbffffffffeffeffffffffefag15/bffb",
  "ffeffeg14/cfd4ffffffffeff2g10/bffffff2ff9f90ff8f9g21/eg17/bff3ffafb3ff8ff4ff8ff0ffeg11",
  "/afffffefffffbg23/efffffefffffefffffbg11/eg11/efffffbg11/bg23/afb6f7ffffffafbg11/bag20",
  "/afbffa7ff7g26/afffffffbaffeff6ff7ffffeg24/7ff7f7g36/efeefeffffffefeeg14/eff7f7ffeefeg",
  "132/"]

/-- Packed bitset 3 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask3 : Nat := sunMask% [
  "fffffdg11/dg20/eg11/8ff5fffff3ff9ffag38/affeg11/cg125/bffffffffaff7ffffffffbg32/7g32/a",
  "g14/3g12/affffaffffffbfbff7ffffff3fbffeg12/3ffbfeg11/3fffbfe3ffffaffffff7g25/bffbfffff",
  "fafffffdg19/bfff3ffff6ffffff7g10/69fbfff9ffff3ffffffbffffaffffffffdg53/bdg11/7g14/bfff",
  "ff9f9dfdfffff1ffdffbg24/bg20/dfffffffdg132/dff5g26/dffdg68/dffffd9g38/bg10/dg11/bbg14/",
  "dfdg33/dff7ffaffffaffffff8ffff5g24/bffbfe9fcff4dffff5bffffbaffffag18/bg43/c5ffffffff7f",
  "b3ffffffff7fafff7ff5ffdfb1ffcg49/a7fffff5fffff3fffffffeg18/bfbg24/dfd8ffff8g11/ag42/8g",
  "10/dg30/7fffffdffffecffffcg17/eg42/affffag12/efffffffbg21/bfffffffbfffeg37/bg147/bg19/",
  "bg15/7fbbff3ffbg14/bfbg39/bfbfffffffff3g47/dffdffcfdfffcg26/dg32/cg130/bffffffdffff7g1",
  "1/6g17/7dffbffdffff2fffffffffbg37/6ffffffeffffeg18/eg19/efffdfffffffedg28/eg21/efeg15/",
  "9g44/1fffff9ffdfffffffbbg14/dg32/7g142/cg65/cdg10/eg11/eg135/bg17/efefffffbbg10/abg20/",
  "efbg51/eg17/cff5g11/3g17/3ff9ff1g50/aff7fffff5ff8ff3ffeg11/ag11/bg23/efffffefffffeg29/",
  "eg55/bg35/bffeg53/eg240/"]

/-- Packed bitset 4 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask4 : Nat := sunMask% [
  "fffff5g11/dg35/5fffff3fffffag35/7fffffeg11/cg125/bg11/7fffffffffbg17/3fffffffefffff7ff",
  "fffffffbfag27/7fffffff2fffafffffaff2ffffaffffffbg11/3ffffeg12/3ffafeg11/bfffbfe3ffffag",
  "24/bffffbfffffbffffffaffefbdg11/bfffffbfffffbffffeg17/e9fffff9ffffbffffffbffffag24/bff",
  "ffbg45/7g14/bfffff9g41/bfffffbff7ffffffffbffdfffffdg134/dff5g23/7ffdffdg19/bg35/bfffff",
  "fdfffffdffffd1g38/bffffffffbffbg11/bg14/dg23/7g17/2ffff2ffffff8ffff5bfffff7g17/bffbff9",
  "ffff4dffff5affffaaffffag18/bfffffbffffbffffffcg11/5ffff9fffffffff4fdffffff7ff3g17/9ffd",
  "ff2ff4ffffbg39/3fbfffffffff0fffff0f8fffffeg18/ag28/ddffff9g11/ag30/bffffbffffff8ff9fff",
  "ffff5g30/7fffffdffffefffffcg17/eg24/effff3ffffff8fffff2ffffag12/efffffbg23/bg11/affffb",
  "g18/eg17/bg17/eg125/3g35/7ffbg20/bg38/bffbg11/3g32/eg14/dffdffcfffffcg26/dg32/cg130/1f",
  "fffffdffcf5fffffffffaf6fffffffffefffffff6dffafffffff2g39/bf7fffef6fff8ffeff8fcg66/eg11",
  "/eg17/efffffeg17/9g38/afffff0fffffaffdffffffffbg14/cg20/7ffffffffdff7g209/dg158/bg17/b",
  "ffffffffag11/bffbffbg14/eg29/eg17/bfffffeffeg14/cff4g11/2g17/2ffdff2ff8g23/eg17/bff3ff",
  "aff7ff8ff4ff8ff0g14/afffffefffffbg29/efffffefffffbg11/eg11/efffffbg11/bg76/eg53/eg240/"]

/-- Packed bitset 5 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask5 : Nat := sunMask% [
  "fffffdg11/dg11/7g23/7fffff1fffffbg35/7g17/dg125/bg11/7fffffffff3g17/3g13/7fffffffffbfb",
  "fffffffffdg17/7fffffff3fff8fffff8ffaffffbffffffbg11/3g17/3ffag13/bfffbff3ffffbffffff7g",
  "17/bffffbfffffbffffff2ffeffdffffdg18/3ffff7g17/79fffff3ffff1ffffff3ffffbg29/7g45/7g14/",
  "bfffff9ffdg38/bfffffbff7ffffffff9ffdfffffdg134/dff5g23/7ffdg22/bfff7g31/bfff7ffdfffffd",
  "ffff9g39/bg23/bff7g35/7g11/7ff7ffaffffbffffffaffff7g24/bffbfffffff7fffff7bffffbaffbfbg",
  "18/bg10/bffffffeg11/dffff9fffffffff4fdffffff7ff3g14/7ff4ffcff0ff6ffffbg39/3fbfff7fffff",
  "0fffff0f9g24/ag26/dffeg47/bg11/8ffdfffffffdg36/dg58/3ffffff8fffff2ffffbg12/eg29/bg11/a",
  "ffffbg36/bg17/eg125/bg38/bff7g17/bg41/7fffffbffbff3fffffeg26/ef7g12/dff9ffdffff7eg44/b",
  "fbfffffffffbffcg130/bg21/af7fffffffffeffffffffdff8fffffff3fffffffffbg31/7fffef3fff8ffc",
  "ffcg47/efffffdg14/eg29/efffffefffffdg11/9g38/afffff1fffff8ffeffffffffbg14/dg20/7ffffff",
  "ffdff7g140/dg47/eg17/7g11/eg17/eg131/bg17/effffffffag11/bg20/efffffbffbg11/effffffffeg",
  "17/bffbffeffeg14/cff4ffffffffeff2g17/2ffdff0ffag44/3ffaff7ff8ff4ff8ff0g14/afffffefffff",
  "bg23/efffffefffffefffffbg29/bg11/bg26/6f7g21/ag29/7g41/6g32/7ff7f7g51/eg14/effff7fffeg",
  "134/"]

/-- Packed bitset 6 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask6 : Nat := sunMask% [
  "fffffdg23/7g23/7fffff5g41/7g17/dg137/7fffffffff3g17/3g13/7fffffffffbg11/dg17/7fffffff7",
  "fff8fffff8ffeg11/bffff7ffffff3g17/3ffag17/bff3g11/7g22/7g12/2ffeffdffffdg18/7ffff7ffff",
  "ff7g10/7dg10/5ffffff7g34/7g45/7g14/bfffff9ffdg38/bffffffff7ffffffff9ffdfffffdg137/7g26",
  "/dg62/7ffdfffffdffffdg117/7ffag11/ag29/bffbffdg10/dffffffag23/bg17/cg26/6ffffffff7ff3g",
  "14/7ff4ffcff0ffeg23/dg20/3fffff7fffff0fffff0g14/ag11/bg29/ag59/8ffdfffffffdg12/eg10/7f",
  "fffff7fffffdfffffcg52/7ffffff8fffffag17/eg29/bg71/eg125/bg35/7ffbff5ffdg14/bg41/bfffff",
  "9ff9ff1fffffbg26/eg14/9ff9ff9fffffag44/bg14/cg152/ef7fffffffffeffffffffdffbfffffff7fff",
  "ffffffbg31/7fffef7effaffcffeg44/9ffaffcffdffbg41/efffffefffff9g11/9g44/0fffff8g11/bg14",
  "/dg20/7ffffffffdff7g383/affeffffffffag11/ag20/effffffffbg11/eg29/bffeffeg14/eff6ffffff",
  "ffeff2g17/2ff9ff0g47/3ffaff7ff8ff4ff8ff0g14/ag11/bg23/efffffefffffeg47/bg23/ag11/ag35/",
  "afffff7g29/eg11/efffff7g245/"]

/-- Packed bitset 7 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask7 : Nat := sunMask% [
  "fffff5g11/cg17/5g17/5fffff1fffffag35/7fffffeg11/4g123/0fafff3f3fffff6fffffffff9g17/3ff",
  "fffffefffff6fffffffff3f3fffffffffcfffffff7fffafffff7fffffff2fff8fffff0ff2ffffa6ffeffff",
  "fafeffffff2ffffeaffafeffffffbffafaaffafefffffbfffafe3ffbfag18/effefffffffbfffffaffffff",
  "2ffafa5ffff9ffffffbffff4bffffb3ffff49ffff4ffffff1ffff09ffff51ffff1ffffff3ffff2ffffff7g",
  "10/5ffffffbffff3g12/5ffff5fff7fffff7fffff7ffffffffdff7ffbg11/bfffff9g41/bfffffbff7ffff",
  "f7ffdffdfffffdg134/dff5g23/5ffdffdfbg17/bfff7fbg27/7f3g12/dffff57fffff7ff7g29/bfffffff",
  "fbffbg11/bff7g38/7ffffffff3ff3ff2ffbf23ffff7effbf6bfffff6ffbfffffffeffffff3ffbf2effff6",
  "3ffff3bffffa2ffbf2g18/afffffbffff3ffffffeg11/3ff6f2fffffffff7feffffff3ff7fffffefefffff",
  "f3ff6ffeff6f62ffff3ffffff2ffff2g27/7f3fff7f6fff6fffff6fefff2f2g18/2ffff5g21/7fdg17/2ff",
  "ffff7fffffdffff5bffbfffff7f7fff3f3ffffff8ff9ff0ff6f4g17/efffeffeffef6fff4ffdffcfafffff",
  "cg15/7f6g17/5effefffff7f3ffffff8ffcff2ff6f2g12/efffffbffffbeg17/bffffbffffffaffffbag17",
  "/eg17/bffffbfffffbffffffaffffbfff5f9ffffffbff5fdffffff7ff1fdbffffffffdffbff9f9bff3ffff",
  "ffffbffbfbfff3g19/dbffbg11/3fbfff9ffffffff3ffbf73ffbf7g12/bg14/bg14/3fffffbg10/3ffffff",
  "7g20/bf3fffbffffffff3ffbfbdff8f2fffaf3ffffffeffffaeffcf6effafeffffffdff9ffcffaf6cg14/b",
  "f6fffffffffcffdg14/bffffffffeffaffcff9f2g123/9f16ffbf3cffcf4fffffffffaf6dffffcfffcff7f",
  "fff2dffaff4ffffafffffffffbg29/bf3fffef6fff8ff5ff9f4g120/0ff8ff3ff3ff8ff8g23/8fffff1fff",
  "ffaff4ffffffffag14/cg20/7fffffaff4ff6g11/3f3fffff7fff7ffffffff7ff7f7fffffffffbfffffbfb",
  "g11/bfffbfb7ff3f7ffffff7g20/3f3g12/7ff3fb4ff7f56fffffcff5f5fffffffffdfdfffffdg17/d5fff",
  "f5efffffeg17/dfffffeffffffff7f7fffff7cffdffdffffdg120/aff0f0g12/bffffbffffffaffff6fff9",
  "ffbff3f3g12/effafabff3f6ffffffeffcfffffff5effeg14/bfffffaff0g11/2ffcff4g11/2ffbg14/2ff",
  "9ff2ff8g11/eff7ffffffffcg11/effeffbff3fffff3ff8ff4ff8ff0ff7ffeff2ffbffaff8ffafffff3ffa",
  "g11/effffffffcffeff8fffffeffaff2g11/6ffeffffffffeffeffaffbffffffff9ff9fffffag11/bfffff",
  "7f7fffffeg15/bg25/efff7g19/7fffbfffff7fffffbf6fff7fffff7f6ffffff6g17/4ff7f4effff6fff6g",
  "14/dffff7g18/cg10/7effeffeff7f7fff6f65g131/"]

/-- Packed bitset 8 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask8 : Nat := sunMask% [
  "fffff5g11/dg35/5fffff3fffffag35/7fffffeg11/cg123/bfbfff3f3fffff7g27/3fffffffefffff7fff",
  "ffffff3f3g27/7fffffff2fffbfffff2ff2ffffa6ffefffffaffffffff2g17/bffafeg11/bfffbfe3g23/e",
  "g10/bfffffaffffff2ffefbdffffdffffffbfffffbfffffbffffeg17/c9fffffdffffdg11/eg24/bffffbg",
  "17/dg15/7g11/7g14/bfffff9g41/bfffffbff7fffff7fffffdfffffdg134/dff5g23/7ffdffdg19/bfff7",
  "g31/3g12/dffffdffffff7ff7g38/bffbg11/bff7g53/2ffbf2fffff7effbf7bfffff7g17/bffbfeeffff6",
  "fffff7bffffaaffffag18/afffffbg11/eg11/3ffffbfffffffff7ffffffff7ff7g14/bfffffeff6fe6fff",
  "fbg11/eg27/7fbfffffffff6fffff6fefffff2g18/2ffff7g21/7g19/2ffffff7g20/7f7fff7f3ffffffaf",
  "fbfffffff5g33/7ffdffdfefffffcg15/7f6g27/7f3ffffff8ffdffaffffag12/efffffbfffffeg17/bg11",
  "/affffbeg17/eg17/bg17/eg125/3ffff73ffff7g27/bg31/bffffff7g20/bf3g12/3ffffbfffffffffef7",
  "g15/ef7g12/dffdffcffef7cg16/7fffffffffdg32/cg128/bf3effbf3dffcf5fffffffffaf6fffffffffe",
  "fffffff6dffafffffffag39/bf3fffef6fff8fffffffcg120/8ff9ffbff3g29/afffff1fffffaffcffffff",
  "ffbg14/eg20/7ffffffffdff7g11/bfffffff7fff7g11/7f7fffffffffbfffffbg13/bfffbff7ff3f7ffff",
  "ff7g22/3g12/7ff7fb7fffff6ffffffff5g38/7fffffefffffeg23/eg17/eg131/affbg14/bg20/bffbff3",
  "g14/efffffbff3ffffffffeffeffffffffeg17/bfffffeff6g11/2ffcff4g11/2g20/9ff2ff8g23/eg17/b",
  "ff3fffff7ff8ff4ff8ff0ffffffffbffbffaffcffefffffbffag11/eg14/8fffffeffbffbg11/effefffff",
  "fffefffffaffbffffffffdff9fffffag11/bfffff7g53/7g37/7fff7g248/"]

/-- Packed bitset 9 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask9 : Nat := sunMask% [
  "fffff5g11/dg41/7g41/7g17/dg125/efffff7fffff7g27/7fffffffefffff6fffffffff7f7g17/7g17/6g",
  "12/2ffffa6g17/2g17/bffffag11/bfffffe3g23/eg10/bfffffaffffff2ffffbdffff9ffffffbg16/eg12",
  "/9ffffcffffffdffffdg11/eg24/bffffbg33/7g11/7g71/7fffff7g149/7g23/7g29/7g29/7f3g17/57ff",
  "fff7ff7g41/bg11/bff7g47/bfffffbffffbffffffeffbffbg23/bffbfafffffeffffffbffffeaffbfag18",
  "/efffffbg23/7g14/7ffffffff7ff7g14/bffffffff7fe2ffffbffffff2ffffag27/7fbfffffffff7fffff",
  "7fffffbf6g18/2ffff7g21/7g26/7g10/7bffbfffff7f7fff3f7ffffffag10/5g33/7fffffffbfffffdg15",
  "/7f7g17/5fffffffff7f3g12/aff7g26/eg29/efffffeg17/eg161/3ffbf73ffbf7g27/bg38/7g20/bf3g1",
  "2/3ffffbg11/7g12/effff7g12/dg11/cg16/7g12/dg29/cffff7g123/bf36ffbf3dffff5fffffffffbf6g",
  "12/7ffff2fffbff4ffffeg39/bf3fffff6fffbfffffff5g120/0ffbffffffff8ffbg23/bfffff3ffffffff",
  "4ffffffffbg14/eg20/7fffffbfffff7g11/bg11/7ffffffff7ff7f7fffffffffbfffffbg13/bffffff7ff",
  "3f7ffffff7g22/3g12/7ff7ff7ffff56fffffeff7f5g35/d7ffffdefffffeg23/effffffff7fffffff7g11",
  "/dg120/affbg19/bg15/bffbff3f3g12/effbffbff3f7ffffffeg10/7eg23/bff7g11/3ffcff7g11/3g23/",
  "7ff8g11/eff7ffffffffeg11/effffffff3fffff3fffff7ffaff7ff7fffff7fffffafffffafffff3g29/8f",
  "ffffefffff2g11/eg11/efffffeg32/bfffff7g53/7g19/7fffbfffff7fffffbf7fff7fffffff7ffffff6g",
  "32/7g14/dg23/cg10/7efffffeff7f7g138/"]

/-- Packed bitset 10 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask10 : Nat := sunMask% [
  "g243/6fffffff7fffff7g27/7g13/7g11/7fffffffffefffffff7fffeg13/7fffefffffeff2ffffb7fffff",
  "fffaffffffff2fffffaffag11/eg13/bfffaff3ffbg20/effefffffffbfffffbffffff2ffefb5ffff9g12/",
  "bfffffbfffff9ffff5ffffffdffffdg11/7ffffff7ffff7g17/5ffffffbffffbg21/7fffff7fffff7g11/7",
  "g62/bffffffff7fffff7ffdg146/7g23/7g29/7fbg27/7fbg17/5ffffff7ff7g41/bg11/bff7g38/7fffff",
  "fff3ff7ffbffbfbbfffffeffbffbfffffeg35/bffffbaffbfbg18/efffffbffffbffffffeg11/3ff6fbfff",
  "ffffff7ffffffff7ffffffffeffffffff7ff6fffff6ff6ffffbg39/7fbfff7fffff6fffff6fffffff7g18/",
  "2ffff7g21/7fdg24/7fffffdffff5fffffffff7fffffff7ffffff8fffff3ff7g23/effeffef7fff6fffffe",
  "fffffffdg15/7f7g17/5fffefffff7fbffffffaffeff2ff6f3g12/efffffbffffbeg29/effffbag17/eg17",
  "/bffffbfffffbffffffbffffffff7fdffffffbff7fdffffff7ff7ffbg16/dg15/bfbfff3g19/dbffbg11/3",
  "fbfffbffffffff3ffbf73ffbf7g27/bg14/3g23/7g20/bfbg12/3ffffbfffaf3fffaf3ffffffeffffbeffe",
  "f7effag19/7eg16/7g12/dg26/affcffffbg123/bf1effbf3dffef5fffffffffaf7dffffdfffeg11/affff",
  "fffbg39/bfbfffef7fffeffdffff5g120/1fffff3ff3g29/afffff7ffffffff6ffffffffag14/cg20/7fff",
  "fffffcff6g11/3g11/7ffffffff7ff7f7fffffffffbg19/bffffff7ff3f7ffffff7g20/3fbg12/7ff7ff4f",
  "fff56fffffcff7f5g17/dg17/d7fffffefffffeg17/dg14/7fffffff7cg10/dg120/aff2f3g17/bg11/7ff",
  "fbfffff7f7g12/efffffbff3f7ffffffeffeffffffffeffeg20/bff7g11/2ffcff6g11/2g17/6fffff6ffa",
  "g11/eff7ffffffffcg11/effefffff3fffff3ffcff6ff8ff6ff7fffff6fffffafffffefffff3g29/afffff",
  "efffff2g11/eg17/eg32/bfffff7f7g21/bg29/7g19/7fffbfffff7fffffbf7fff7fffff7f7ffffff6g17/",
  "6ff7f7fffff7fff6g38/eg10/7effeffeff7fffff6f7g132/"]

/-- Packed bitset 11 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask11 : Nat := sunMask% [
  "fffffdg11/dg35/5fffff1fffffbg53/dg123/9fbg11/7fffffffffbg17/3g13/7fffffffffbf3ffffffff",
  "fcg17/7fffffff3fff8fffff0ffaffffbfffffffffaffffffff2g17/bffag13/bfffbff3ffbfbg18/eg10/",
  "bfffffbffffff2ffafbdffffdg12/bfffff3ffff7g17/5fffff53ffff1ffffff3ffff3g24/bffffbg12/7f",
  "fffdg15/7g11/7g14/bg47/bfffffbff7fffff7ffdffdfffffdg134/dff5g23/7ffdffdg23/7g31/bg12/d",
  "ffffdg39/bg11/bg11/bff7g47/7ff7ffaffbfbffffffeffbf7bfffff7g17/bffbg13/7bffffbaffbfbg18",
  "/bg10/bffffffeg11/bffffbfffffffff7ffffffff3ff7g14/3ff6fffff6ff6ffffbg39/7fbfffffffff6f",
  "ffff6g26/2ffff7g21/7fdg24/7g20/7fffffff7ffffff8ff9fffffffdg36/dg10/dg17/7g29/bffffff8f",
  "ffff2ffffbg12/efffffbffffbeg17/bg11/affffbg18/eg17/bg17/ag125/bg23/bg14/bg20/bg10/7fff",
  "fff7g20/bfbg12/3ffffbdff9g14/effffffffef7g12/dff9fffffff7eg16/7fffffffffdg17/bffffffff",
  "effaffcg128/9f9ffffffdffcf5fffffffffaf7fffffffffeg11/afffffffbfffffffffbg29/bfbfffef7f",
  "ff8ffdff9fdg120/9g38/afffff1fffffaffeffffffffbg14/cg20/7ffffffffdff7g11/bg11/7g11/7f7f",
  "ffffffffbfffffbg13/bfffbfb7ff3f7ffffff7g22/bg12/7ff3ffdg11/cff7g38/7fffffefffffeg23/ef",
  "fffffff7ffffffffcfffffdg125/aff9g14/bg20/bffbff3g14/efffffbff3ffffffffeffcffffffffeg17",
  "/bfffffaff0g14/cff4g11/2g17/2fffff2ffag23/eg17/bff3fffff3ff8ff4ff8ff0g14/affcffefffffb",
  "ffag11/eg14/efffffeffbffbg11/effeg14/affbffffffff9ff9fffffag17/7f7g21/bg29/7g35/bf7fff",
  "7g32/7ff7f7fffffffff6g38/eg11/efffffeff7fffffeg134/"]

/-- Packed bitset 12 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask12 : Nat := sunMask% [
  "fdfffdefffff89fffdffffffaffff78ffff5fdffffddfff5fbfff7fbfff3fffffbg12/ddg10/bg10/dafff",
  "f5afffffddfff5ffffff23f2ffffffffbffffbabffffaffffff7f6ff77f6fff3f2fffffffffbffffa3fbff",
  "ffffff77feg14/e7f7fffff3ffaff2ff77f6fffff9fbfff3f3g11/bfff3f7g15/7g13/7fffffffff9f3fff",
  "ffffffcg11/efffff5fffffff3fff8fffff0ffaffbfb7ffffffffaffffffff2ffaff2ffaffffffff7ffeff",
  "fffafffffffbfffbfbbffbffffffff7g11/effeffaffffbeffafb2fffff2ffafbddfffbg12/bbffff39f2f",
  "7fffffff7ffff5ff7f7f1f3f7bbfff3ffffff93fff3fffffffffeg14/b3f3fbdff6ffffffff7ff6f7fffff",
  "ffff7ffbbf7ffbbfffffbfdff9ffffff7fffff7f5fffbfdffbbfffffbg28/bbffffb3f5ffbff7ff9ffdfff",
  "7fdg14/c9fefdabffff99fbfdcffffdfffefffffffffbfafffbfffbffffff99fbfffffffffdfeffffffffb",
  "bfafffffff9fffaf9affaff99faf9fffffffbfff3d9f5ffbbg15/5fdf5ffddf7f5g13/dffff9ff5fbg18/b",
  "bfffffbf7fbbff7ffbfffff9bfff1ffffff7ff7ffffffffbfffffbffbffbffbg11/7fffffbg11/bg41/7ff",
  "bffbffffffffbffbfb33fff36ffbffaffffb2g17/77g10/7ffff7fbfbfba3fbf3g18/abfffff3fffbeffff",
  "faffaffeffeff9ff9f9fffffffdf4fdffffff19f1fdfffafff5ffff75f4fff9f0ff6ffffbfffffffffdfff",
  "fffffdg18/3f1f9fff3f92ff0fff5f0f9fdg10/0ffff5ffffff0ff0f5fffffffff5fffffffff1f5fffffff",
  "fb9f9g14/77g17/5f5fd9ffff5ffffff8ff1f58dfffdg12/effffffffef76ffef7f5f4ffddfcfffdfdg14/",
  "8ffff7g18/bffefff3f5f9ffffff0ffcff2ff6f3g12/efffffaffffbefffffag23/bbfffbbbg29/bffffbf",
  "fffbbfffffafffffabfffb8ff9f93ff2fb0dfffdffffff4ff0fddffffffdfcff5dfcfdfff2ff3ffffbfdf9",
  "fbfff3g11/effffffffbffbffffffff9ffbf90ff2ffffffffaffbff37f3f7g30/77f7fff7f7ff2bfffffbf",
  "ffbf7f7f7ffffff77g16/abf3fbffffff3ff3ff33f3fb8ffff93ffff3ffffffaffffb6ffff59ffffdg17/7",
  "affffbg11/7ffffff5g22/9g12/4ffffdg121/df9f9fff2f3d9f0f5ffffffebf2f7dffbfdf5f4fffffffff",
  "1f0fffbfffbf9f9fbf1f9g27/9f1fbeffff5fff4ffd1f1f5g120/9dffff27f2f3g12/89f8fdfffffffffcf",
  "f7ff5f5f1f8f76ffff7f9f9fbg12/ddg17/7f5fdffffff4ff6g11/bfbfffff76ff6f7ffffffeff2f76ffff",
  "ffffefffff7fffff3fffffffbfffbfbfff3f7ffffff7g17/eff3fbg12/6ff2ffefffff6fffff4ff7ffffff",
  "fffdfeff5g18/dffff7ffffffdg16/55feg11/efff5f7ffffffffcffefffdg124/effdg14/eg11/effffff",
  "dfcfffff5fff5g10/bfffffb5f1fffffffff5fcffffffffeffeffffffffefffffbff2ffa7f0ff9ff9ffa3f",
  "2ffcff4ffffffff8bf0g14/dff4fff3f0ffabg10/c7f5ffffffffdg11/effeffb3f1ff8ff3ff8ff4ff8ff0",
  "ffddfdffffffff89fcfffbffffbbfafffffefffdfeffddfffffbffffabffffb9fbff89f9ffffffffdffcg1",
  "4/a9f9ffffffffaff8fffffaffffffffabfbfffff3f7fbfffbag24/3fff7fffff3bbfbffb3f3g20/abfbff",
  "e7ffffbffbf3fff7ff67f7f7efffff67fffffffeffffffff6ff7f7effff7f7f6g11/7f7g27/eg14/e7f7ff",
  "eff6f7g132/"]

/-- Packed bitset 13 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask13 : Nat := sunMask% [
  "fffffdffffffbg11/affff7fffff7g17/7fffff3fffffbg12/dg11/bg16/dafffffdffffdg23/bafffffaf",
  "fffffff6ff7ff7fffff3g14/affbg11/eg14/eff7ffffffffaff2ff7ff6fffff9fbg21/3g17/7g13/7ffff",
  "fffffbf3fffffffffcg17/7fffffff3fff8fffff8ffaffbfbfffffffffaffffffff2fffff2ffag11/effff",
  "fag11/bfbbffbg31/bfffffb2fffff2ffafbdffffbg18/3ffff7g17/7fffff7bffff3ffffffbffff3g30/d",
  "g32/7g14/bg20/dffbg35/bfffffbff7ffbff7ff9ffdfffffdg17/effeg20/eg11/afffffffbg21/efffff",
  "fffbffag11/af9affaffdffefdg15/7g23/7ffdg26/7g20/bg10/bbff7ffbfffff9ffff9g63/bg41/7ffbf",
  "fbffffffffbffbfbffffffeffbffffffffag17/7g16/7fffbfbaffbfbg18/bg10/bffffffeffeffffffff9",
  "ff9f9fffffffff6ffffffff1ff9fffffaffffffff7ff4fffff0ff6ffffbg18/dg20/3fbfff3f92ff0fffff",
  "0f9g12/bg11/2ffff5g21/5g26/7g20/7ff9ffff7ffffff8ff9fffffffdg24/6ffff7ffffffdg23/effff7",
  "g29/bffffff8fffff2ffffbg12/eg10/beg29/bffffbbg35/bg17/affffffff9f9g21/9fdg15/dfffffbg1",
  "1/bfbfffbg35/bfdfffbffffffffbg53/7g16/7g39/bff3ffffbdg22/bg29/7eg16/7g42/cg128/9f9g18/",
  "effaf7fffffffffeg11/8fffffffbfffffffffbg31/bfffff5fffcfffff9fdg120/9g23/8ff8g11/eff7ff",
  "5fffff8ff6ffffffffbg14/dg20/7ffffffff4ff6g35/7f7g29/bfffbfbfff3f7ffffff7g22/bg12/7ff3f",
  "feg11/eff7g11/eff7g23/7g38/efffff7ffffffffcg131/effdg14/eg11/effffffffeg26/bffbg11/cff",
  "ffffffeffeg14/bffaffaff8g14/eff6ffffffff8ff2g17/6fffff0ffag41/bff3ff8ff3ff8ff4ff8ff0g1",
  "4/affeffffffffbffag11/eg14/effffffffbffbffbffffffffdffcg14/affbffffffffaff8fffffag17/3",
  "f7ffffffag35/bffffffff7g26/effffffffbf3fff7ff7fffffeg23/6ff7f7effffffff6g41/eg14/eff7f",
  "feff6f7g132/"]

/-- Packed bitset 14 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask14 : Nat := sunMask% [
  "ffffffefffff8g11/afffffbg59/bg17/afffffdg11/2ff2ffffffffbffffbag14/6fffff7fffff7g14/eg",
  "14/eg14/eff7ffffffffbff2ff7ff6fffff9fbfffff3g15/bg31/7fffffffffbf3fffffffffcg17/7fffff",
  "ff3fffafffff1ffaffffb7ffffffffaffffffff2fffff2ffag11/efffffefffffffbfffffbbffbg31/bfff",
  "afb2fffff2ffafbdffffbg12/bfffff3ffff7g12/dg10/7bffff3ffffffbffff3g24/bffffbg27/7g20/bg",
  "20/dffbg35/bffffffff7fffff7ffdffdfffffdg14/dffefdafffff9ffffdfffffffffeg11/efffffffbg3",
  "0/bffag11/af9affaffdffefdg35/7fff5ffdg26/7fbg27/7fbg12/dffff5ffffff7ff7g53/bg41/7ffbff",
  "bffffffffbffbfb3ffff7effbffbfffff2g29/7ffff7ffffffaffbf3g18/eg10/bffffffeffeffffffffbf",
  "fffbg18/3ffffffffeg11/6fffff6ff6ffffbg39/7fbfff7fb3ffffffff6g26/2ff1f5fffffffff5g11/5f",
  "fffffffbg17/7g20/7fffffff5ffffff8ff9ffag26/eff6ffef7fff4fffffeg20/ag26/efffff7fbffffff",
  "effcff2ff6f3g18/bffffbg35/bbg40/bg12/bffffffffdfd3ff3ffbffffdffffff7ff5fdfffffffffdfff",
  "ffffdg15/bfffff3g20/bffbg11/bfd7ff3ffffffffaffbff7ff3f7g42/2g23/7g20/bfbg12/3ff3fbffff",
  "fbfffff3ffffffeffffbg29/7eg16/7ffffffdg35/dg128/9f9fffbf3dff8fdfffffffffaf7fffffffffcg",
  "11/cfffffffbfffffffffbg29/bfbfffff5fffcffdff9f5g120/9fffff3ff7g14/8ffcg11/cfffff7fffff",
  "fff6g23/dg29/4ff6g11/bfbfffff7fffeffffffffeff6f76ffffffffeg19/bfffffffff3f7ffffff7g17/",
  "eff3fbg12/6ff2ffefffff6fffffcg14/eg26/7g38/efffff7ffffffffcg131/effdg35/cfffff7g20/bff",
  "3g11/cffffffffeffeg14/bff2ffaff0g11/2ffcffcg11/2g14/dff6fffff4ffbg11/eff7ffffffffdg11/",
  "effefffff3fffff3ffcff4ff8ff2g14/affcffffffffbffag11/eg14/ag11/ag11/dffcg14/eg14/8fffff",
  "affffffffaffbfffffbffffffffag28/7ffffffbffffffff7g20/affbg11/bf7fff7ffffffffefffff6g17",
  "/6ff7f7effff7fff6g11/7f7g27/eg14/eff7fffff6f7g132/"]

/-- Packed bitset 15 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask15 : Nat := sunMask% [
  "g12/ag11/afffffeffffffdffffddg11/bg23/dg10/bg11/afffffag35/abg13/efffffefff7g11/bg19/e",
  "g14/e7fffffffbffaffafff7fffffffffbg21/3g31/7g11/7fffffffffdg17/7fffffff3fffbfffff1ffaf",
  "fffbfffffffffeffffffff2ffaff2ffag17/eg13/bbffbg31/beffafb2fffff2ffafffffffbg19/dfag14/",
  "dffffffdffffbbfffbffffffbbfffbg30/dffeg39/bffffbg12/7f7fffffdffbbfffffbg28/bffffff7f7f",
  "fbfffffbffffff7fdg14/effeffeg20/eg11/efffbfffbg30/bbfafffffffbfffbf9affaff99faf9g35/7f",
  "df7ffddf7f5g21/7g20/bbfffffff7ffbfffffbfffff9bfff5g24/bfffffbffbg74/bffbg20/effbffefff",
  "ffag18/7g10/7ffff7g30/effffff7fffbffffffaffaffeffeffbffffbg18/1df9fffffffffdfffff5f6ff",
  "fdf4ff6ffffbg18/dg20/3fbfffbf93ff9fffdf4fdg24/6ff6g11/7fffffffff5f7fffffffffdg16/7g18/",
  "7f7fffffff7ffffffcffff5bg29/7ffff7fdfffffdfffffdg16/bg23/bffffff7fffbffffff7g70/bbg40/",
  "bbg11/bfffffeg23/eff8g35/9fbfffbg32/bffbf9affaffffffffag48/7f7ff2bfffffbfffbg12/7g17/a",
  "ffffbfffffffff3ff77f7fffffffbg47/7effffbg11/7ffffff5g22/bg12/5ffffdg125/bfffffffffbfff",
  "fffffeff6fffffbfffdf6fffffffff5f4fffbfffbf9f9fbfbfbg29/7fbeg12/1f1f5g120/bg23/9bfdg17/",
  "7fff7fdf77ffff7fbfdg14/dg29/5ff7g20/effeffffffffeffeffeg32/bfffffbg26/effbg14/effaffeg",
  "24/dfeff7g18/dffff7g38/efffff7ffffffffeffefffdg163/efffff7fff5g19/3fffffffffdfcfffffff",
  "feffeg14/bff2ffa7f0ffbg11/effeffffffff8bfcg14/dff6fffff5g26/dg11/effffffff3ffaffbffcff",
  "cffaff2g17/efffffffffbfag11/eg15/bfffffdfffffbg13/cg29/8fffffag17/bfffbffffag28/7fffff",
  "fbbffffbbf3g35/bf3fff7ffffffffeg23/eff7ffeffff7fff6g11/7f7g42/e7ffffeffef7g132/"]

/-- Packed bitset 16 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask16 : Nat := sunMask% [
  "g12/ag11/ag10/7g11/7fffff7fffff3g30/bg17/ag35/ag14/6fffff7fffff2g14/affbg11/eg14/effff",
  "ffffbffaff3g13/bg21/3g17/7g13/7fffffffff9f3fffffffffeg17/7fffffff3fff8fffff8fffffffbff",
  "fffffffaffffffff2ffaff2ffaffffffff7ffffffffag11/bfbbffbg26/bffffbfffbfb2fffffaffaffdff",
  "ffbg21/bg26/bffffbffffff9ffffbfffffffffeg20/dffeg29/7g11/dffbg14/7fffffdffbg35/bffffff",
  "ff7ffbff7ffbffffffffdg14/effeffeg11/effffffffeg11/afffffffbg21/eg11/ag11/af9affaff9ffa",
  "f9g15/7g23/7ffdg23/9ff5g20/bg11/bff7ffbfffff9g35/bffbg11/7g59/7ffbffbg20/effbffefffffa",
  "g17/7g11/7ffff7fffbfbg24/bg10/bffffffeffeffffffff9ffff9fffffffff6ffffffff1ff1fffffbfff",
  "fffff7ff6fffff0ff6ffffbg39/3fbfff3f92ff2fffff0f9g12/effff7ffffff5ffeg23/7g26/7g28/7fff",
  "fffcff7fdfffffdg36/dg23/9ffff7g29/bffffff1fffff3ffffbg12/eg11/efffffbg28/bg36/bffffbg1",
  "2/ag10/dg21/8g11/eg11/ag11/9fbfffbg11/eg23/bfdfffaffffffffag41/7ff7fffff7ffeg10/bfffff",
  "7g39/bff7ff7ffag52/7affffbg11/7g29/bg12/dg130/bg18/effafffffbfffffeg11/8fffffffbfff9fb",
  "fff9g31/beg137/9g23/cff8g11/eff7ff7fffff8f76ffff7fff9g35/7ffffffff4ff6g13/bffffffeffef",
  "fffffffeff2ffeffffffffefffff7fffff3fffffffbfffbfbfff3f7ffffff7g17/eff7fbg12/6ff6ffeg11",
  "/eff7g11/eff7g23/7g23/7ffeg11/eg176/effffffffeg26/bff9g11/effffffffeffeg14/bffaffaff8g",
  "14/eff6ffffffff8ff0g17/6fffff0g38/effefffff3ff8ff3ff8ffcffaff0ffdg14/effffffffbffag11/",
  "eg20/bffbff9ff9g11/eg14/eg11/aff8fffffag17/3f7ffffffag35/bfffffbff3g32/bffbf3fff7ff6ff",
  "7ffeg14/effffffffeff7ffeffffffff6g11/7g44/efffffeff6f7g132/"]

/-- Packed bitset 17 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask17 : Nat := sunMask% [
  "fffffdffffffbf3fffffffff2f7fffffffff4f5fff5fdff58ffff3ff9ff1efdg11/5ffd7g11/bg10/9ff5f",
  "fdafffffcffffdg20/bffbag14/6ffffffffbff2g10/bfff2ffaffffffff7ffeg14/eff6ffbf3bfbaff2ff",
  "7ff6fffffffbffffffefbfffffaffb6ff3g14/5fe5ffeffffbfffff7ffffff7ffaf3ffccff7ffeffffffff",
  "efafffeff4ffef8ff36ff8ffdff8fffffffbffffffbf3af7ffffff3f7ag14/7fffffaffbf36ffffbbfbbfb",
  "3ffaffffffff7g17/bffffbffbbfb2ffeffaffaffdffff9g14/affb3f73ffffffff5ffefffff7f79ffff3b",
  "f1ff1ffffff3ffff3ffeefffffeg17/6ffdf46g29/7ffffbffffff5ffffffffdfffffffd5ff9ffdffbfbff",
  "fffdg27/bffffffff5ffbf37ff9ff5fffffdg14/effeffefag17/deffffffffaffafbffcff9g15/efffffe",
  "g10/afffaffafdfffaf9affafffffff9g15/7g23/5g25/bbff7g20/bg10/bbff5ffbfffffbffff9g45/7ff",
  "fff7g10/bbg41/7ffbffbffffffffaffffbffffffag10/bag17/7ff7fffffffb7ffff7fffbfbaffafbffff",
  "ff7g11/bffffffff6ffffffffeffeffffffffdffff9fffffffff6ffffffff5fd1g10/dfff7fc4ffcff0ff6",
  "ffffbg14/cg24/2f9ff81f96ff2fffff0f9g12/afbfffffffff9fdcg19/dfffdffafafffffffffeffeg26/",
  "effdfd9f9fffffffff8ffdfdfffffdg11/7eg17/4fffffdfffffcffffbg11/b6ffff7g29/bffffff8fffff",
  "2ffffbg12/eg10/beg29/bffffbg36/bffffbg12/ag10/9g21/8g11/cfffffcfffffafffffffdfff9fbfff",
  "bfffffdfdfffeg23/9fdfffafffffdfdbffffdffffffbffff7g24/5ffdffdffdffff5fffbf9dfbfffff7g3",
  "2/ddf5fff9ff5ffdfd8g19/bffbg18/dfddff9ffff7af9ffbfffffffff6f7ff5dg14/affffffff8fbfffff",
  "ffff4ffcff5g127/bg18/effaffffffffcf7cffffffffdff8ffff5ff3efd9fbfffaf7fffcg20/effcffcff",
  "8f7eff8g28/bfff0f70ffffffff5f75ffdfdcffcff5ff3f1g17/4cff7g13/bfffeffcffbf1fff1ff1fffff",
  "fff9ffff9g18/cff8ffffffffcffcff7ff5ffcff8f36ffff5fff9g11/cfdg21/6fdffffff4ff6g32/eff2g",
  "11/6ffffe7fffff3fbffaffbfffbfbfff3f7fffeff7g17/effffbffaaffffffff6ff2fbeg11/ef77ffffef",
  "ffffdeg23/7ff7f5fffeffffffffeffffffff7ffeffffffffefeffffff6ffcf4fffcffffffff7g136/baff",
  "efafffeff8g11/cfffffdffeff9ffffafffefbffffffbfffffcfffffeg29/affeff8g14/ef76ffffffff8f",
  "d0ffffffffcffffffff6f79ff0ffaf9ffdg15/cg23/0ff8f11f58ff4ff8ff0ffdg11/ag11/ag11/cg11/cf",
  "ffffefffffafffffbg29/bfffffdfffff8fffffag17/bf7bf7fffffbafdfffffffff6g23/affbfb3ff3g26",
  "/efffffbf5fff6ff7ff6ffffdeg14/effffffff6ff3g11/7g19/befffffeffag11/eg14/effffbefa2f3g1",
  "32/"]

/-- Packed bitset 18 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask18 : Nat := sunMask% [
  "g48/9ffff7fffff5g30/bg10/dfffffdbfffffdffffdg24/ag23/bg17/2g29/efffffbfffffbg38/7g17/7",
  "g13/7fffffffffag11/eg17/4fffffff7fff8fffff8g14/bffff7ffffff3g17/7g17/bffbff3ffefffffff",
  "f7g17/bffffffffbffffffffaffeffdffffdg18/7g11/7ffefffffff7dg10/5ffffff7g14/eg17/eg47/dg",
  "17/5ff9ffdg38/bg11/bfffff9ffdfffffdg50/bffbfffffffdg21/eg14/affag35/7g74/bg11/bff7ffff",
  "ffffbffffdg255/7ffffffff5ff1g14/7ff4ffcff0ffeg44/2fffff3ff6ff2fffff0g14/bg11/9ffcg26/a",
  "g44/dfd9g11/8ffdfdfffffdg30/7fffffdfffffdg59/9fffffbg119/bg125/bffffdg36/5ffdffdffdfff",
  "fffffbg46/5ffffff5ffffdbg41/dffdff9fffffag35/bffffffffbg11/dffcffdg146/effeg11/effffff",
  "ffdffbfffffff7effbfffffag35/af7effag32/dffdg14/dffeffcffdffbg41/effcffffffff9ff9ffffff",
  "ff9g23/dff8g11/efffff5fffff8g47/6ffffffffdff6g128/eg50/7g26/7g11/eg17/cffffffff7g137/b",
  "ffeffffffffag11/eg20/effffffffbg41/bffeffeg17/7ffffffffcff2g17/6ff9ff0g47/1ff8ff3ffcff",
  "4ff8ff0g14/bg11/bg23/efffffefffffeg35/bg11/bg23/bffbffffffffag35/afffff7g29/eg11/6ff7f",
  "f7g245/"]

/-- Packed bitset 19 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask19 : Nat := sunMask% [
  "fffffdffffffbg11/eg28/7fffff1eg29/bg10/dfffffdafffffdffffdg24/ag41/2g29/efffffbffffbaf",
  "ffff7g10/bg21/3g17/7g13/7fffffffffbfbfffffffffeg17/5fffffff3fff8fffff8fffffffbffffffbf",
  "faffffffff3g17/7g16/bfffbff3ffbffffffff7g17/bffffbfffbfbffffffaffaffdffff9g18/3g22/7ff",
  "fff7bffff1ffffff3ffffbg63/7g11/dg23/dffbg35/bffffffff5ffbff7ff9ffdfffffdg17/effeg20/eg",
  "11/afffffff9g21/eg14/affffffffaf9affafffffffdg15/7g23/7g25/bfff7g20/bg10/bbff7ffbfffff",
  "bffff9g63/bg56/affffbffffffag50/bfbg24/bg17/effeffffffffdffff9fffffffff6ffffffff5ff1g1",
  "4/7ff4fffff0ffeffffbg39/3f9fff3f96ff2fffff0f9g12/eg38/dffeg44/dfddg11/cffdfdfffffdg12/",
  "eg23/dg58/bffffff8fffff2ffffbg12/eg41/bffffbg36/bg17/ag125/bffffdg36/7ffdg14/bg46/7fff",
  "9ff5ffffd8g41/dffdfffffff7affffbg39/9fbfffffffffdffcffdg127/bg18/effag11/eg11/8fffffff",
  "3fffffffffbg29/dfffffaf7fff8g35/dg17/efffffdg44/effdg20/9g23/cff8g11/efffff5fffff8ffef",
  "fffffffbg35/7ffffffffcff6g128/eg26/eg32/eg17/7ffeg17/7ffffffffeg149/eg20/efffffdg14/ef",
  "fffffffbg11/eg29/affeff8g14/eff6ffffffff8ff2g17/6fffff0ffag44/1ff8ff3ff8ff4ff8ff0ffdg1",
  "1/ag11/bg29/efffffefffffbg29/bg11/8g26/bf7ffffffag35/affbfb7ff7g26/efffffbffffffff7ff7",
  "ffffdeg23/7ff7g11/7g20/eg20/eg14/efffffeffeg134/"]

/-- Packed bitset 20 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask20 : Nat := sunMask% [
  "g24/bg22/7fffff7fffff7g30/bg17/bg35/ag14/6g11/6g14/ag14/eg14/eff7ffbfffffbff7g35/3g17/",
  "7g13/7fffffffffbf7fffffffffeg17/5fffffff7fff8fffff8g17/af7ffffff3ffag14/7ffffffffbf7ff",
  "fffffffbffbffbffffffff7g17/bffffffffbff2fffffaffaffdg38/eg35/efffffeg20/dffeg29/7g11/d",
  "g17/7fffffdffbg35/bg11/bff7ffbff7fffffdg20/eg20/eg11/ag23/efffffeg17/bfdfffafdg11/dg15",
  "/7g23/7g26/bff7g20/bg11/bff7ffbfffffbg50/7g59/7g139/dfffffffff6ffffffff5ff1g14/7ff6fff",
  "ff0ffeg44/3fdfff3fd6ff2fffff0fdg12/eg11/dffeg19/dffffffeg41/effffddg16/dfffffdg36/dg28",
  "/7g36/9fffff3g29/eg71/bg17/bg10/dg21/8g11/efffffefffffag11/bfffffbfffffffdfffeg23/bfdf",
  "ffaffffffffbffffdg36/5ffffffffdg19/7g42/5ffdfd8g53/ag35/ag23/dg149/effag11/eg11/8fffff",
  "ff7fffbfffffbfffffdg26/efffffeg35/aff8g17/efffffdffbg20/cg32/bff9ffffffff9ffffdg18/cff",
  "8g11/eff7ff7fffff8f7effff7fffbg11/cg23/7fdffffff4ff6g32/eff2g11/6fffff7fffff3g11/bffff",
  "f3f7g24/eg17/6ff6ffeg14/7g35/7g26/7ffeg176/effffffff9g11/eg11/dg17/bfffffcg35/afffff8g",
  "14/eff6ffffffff8ff0g17/6fffff0ffag20/cg23/1ff8ff3ff8ff4ff8ff0ffdg23/bg35/bfffffbg29/bg",
  "11/afffffbg20/bf7ffffffag35/bffbffbff3g26/eg14/7ff6fffffeg23/eff7g11/7g41/eg14/efffffe",
  "ff6f7g132/"]

/-- Packed bitset 21 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask21 : Nat := sunMask% [
  "g144/ag23/bg17/2g11/7g17/efffffbfffffbg31/afff6ff7g14/5ff7ffeg17/7ffaffffccff7ffefffff",
  "fffefafffeff4ffff8fff6fffffdff8g14/bffff7g24/7fffffaffff7efffffbfffff3g11/7g17/bg11/2f",
  "ffffafffffdg47/dg26/eg23/eg47/dg17/7ff9ffdffbfbfffffdg27/bg11/bfbffffff7fffffdg50/bffb",
  "g23/efffffeg14/affag35/7g23/7g26/bff7g20/bg11/bff5ffffffffbg260/7ffffffff5ff1g14/7ff6f",
  "fcff0ffeg19/cg24/2ffff81ff6ff2fffff0g26/dffeg38/effeg26/effffddfdg14/dfffffdg36/dfffff",
  "dg17/7g41/9fffffbg101/bg17/bg125/bffffdffffffbffff7g24/5fffffdffdg55/7ffffff5ffdfd9g41",
  "/dfffff9fffffag19/5dg14/bffffffffbg164/effeg11/effffffffdffbfffffff7fffbfffffefffffeg2",
  "0/efffffcfffffeffag28/bffffffcg17/eg10/dg17/deg16/bffffffcffff9ffffffbffffffff9g23/dff",
  "8g11/eff7ff7ffdff8f7fffff7fffdg11/cg23/6ffffffff5ffeg128/eg19/eg30/7ffff5g12/effffffff",
  "7ffeg10/efffffffffefcg149/bbffefffffeff8g11/eg11/9ffffafffffbffffffbfffffcg35/afffff8g",
  "16/77ffffffff8ff0g17/6ff9ff0ffffdg18/cg23/1ff8f51ffcff6ff8ff0g26/bg23/eg47/bg11/afffff",
  "ag17/bf7bffffffffag35/bffbff3g44/7ff6fffffeg26/3g11/7g26/effag26/efffffffb3g134/"]

/-- Packed bitset 22 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask22 : Nat := sunMask% [
  "44f4df00f2ff0ff4df0ff2ff08f0df66f2fffff0ff10f0df66f6ff08f0df08f1df2af3ff10f8dff1f5df66",
  "f6ff32f2ff66f6fff0f2ff00f2df10f0df01f0d022f2e20ff0f401f2f208ffd0fffffffff2e301f1c066f5",
  "c488f8cf20f0f66effff11f9d101f4c154f4d42ff2ea66f6e6f0f2cf98f0c231f1d10ff0da20ffe20ff0f6",
  "00f0f20cf1d28cffeef0f0e222ffe2f4f4c60ff1c200f0ca3ffbf3b2fae24ff4c745f4c666f6e622f2e2f1",
  "ffc22ff2e2f1f1dfffffff04f2e1fff0c40cf8ff0cf1d026f2e6f4f1e004f0c364f4c41df1d904f0e33ef3",
  "ffffffff84f5c166f6f626f2e2f7f2e2f4f2c004f1f20cf0c0ffffff88faef8ff8cff1f2ff0cf0df0df0cf",
  "f0ffef99ffdff4f4df88f0cf00ffcf2af3ff10ffdf00f4cff4f4cf66f6ff22f2eff4f6ef02f8ffffffff20",
  "f0f1fff6e42ff4f688f8f84cf6f404f0e4fff0e004f0e064f4e408f0e000f0efffffff18fae010f4e57ff7",
  "f72ff2e2f2f2e2f2f2e040f8e206f0e0f8fff0f8ffe00ff0cc0cf0f408f0d04cf4d4fff0e319f5f16ffcc6",
  "19f1d128f0c0aafbfa39f8c01ff4c36cf4d42af2f2faf6f2f8ffc008ffd218f2c0f5f4d4f0f2e0fff1d5f0",
  "f8f0f8f2d8f4f0c4f4f4e4f0f0c0f4f4c4fff0f0f0f2cffaf3faf0f8c0f0f4f3fffffff2f2e6f2f2e2f8ff",
  "c0faf2e6f4ffc466f7f666f7f62ff3ee26f3f2aafbfa26f3e6fffbe262ffe266f7e62af3f22ff3e27ef7f6",
  "3afbe266f7f376ffe622f3eafffffff3f3f232f3e622f3e2bbfbfbbbfbfbffffffaefafeaafafaeefaeefa",
  "faeaaafbeaeefeeebafaeabaffeaaafbfafafaeafffffffefeeeeeffeeaafafafafaeaeafaeaaafafa54f4",
  "fc44ffec4ff5ec6ff6ff4cfffcf6f4ecf4ffee44f4ec64f4ec4cf4ed44f4ec6ef7fedcffee44ffed64f4ec",
  "66f6ee66f6eef4f6ec44f4eef4f4ec00f0f620f6e41fffdd40f0f409f0d5fffffff2f0e4ffffff64f5c4ff",
  "ffff88f8ceffffff10f8f433f7f74cf4c4aafaee33f3f7f3ffc5ffffff20f8cf21f4dfa8fff92ff6e7f0f4",
  "f12afcdf66f6e7f4f4e520f4c164f4cdaffccdffffff2ff7f3f0fcc1ffffff64f4c5affeebf2f7e3f0fec1",
  "20fcf320f4c1ffffffa8fee92ff0c521f0f128f0d164f5c5f0f0ef20f0c165f4c568f0c120f0cf2af3f330",
  "f8c122f6e764ffc5fff2e3f2f6ebf8ffc920f0f720f0cf46f4d411f3f19ffdddffffff4cf4f404f4d4f8f8",
  "f80ff0d0g12/02f0d02af3f211f9d100f4df45ffd432f2f3aafafaf1f3d100f0d2f4f4d426f3f226f3e26f",
  "f7f6g12/2efff6f6f3e23ff3fb66f7e62efbe227f3e2ffffff36fbe226f7e767f7e66fffe666f3e2f6f3e2",
  "26f3f226f3e24cf8d06ff2e05ff4f444fff06df0d045f0c4ffffff55f1d16ff4c4ccf8cfffffff6ef7f6f6",
  "fae644f5c144f4cf66f2f366ffe2f4fac0f4f0c344f0c0g120/33f3f3aafaea3ff2e622fff22af6f226f2e",
  "6f7f2e22af2ef66f6ef2af2e2ffffff2af3f6b2ffe632ffe367f6e6ffffff22f2e3f6f6e6ffffff33f3f3g",
  "120/13f1f513f3f55ff1f7fff9fd1bf1f5fffffff3f1f517f3f5f7fff59bf9fd13f1f53bfff713f9f59bff",
  "fd57f5f53ff3fffffffff3f3f51bf3f713f1f558f0d142fff14ff4dd46f4f548f0d344f4d5f0f0f1c8f8df",
  "ffffff48f0d1ffffff6af3f3d0ffd144f4d544f5d56ffff362f2f3f0f6dbf0f0f340f0df00ffd140fff00f",
  "f5c400f4f008f4f0f4f4c5f1fff102f4e064ffc559f5d18ffcc86afff232fcc0ffffff44f6c422f6f262f6",
  "e2f2f6c080f4c201ffc4f0f0d4f8f2edfff8ccf2f2f6faf2fefcf0ccfff0e4f0f0f4f4f6d4f8f8ccf0f0c4",
  "faf3fff0f8cff2f7e7f4f4c4faf2f6f2f3e6f0f2c4fff0cef0f0c420f0f075f7f57ff5d570f0f0ffffff74",
  "f0c4f8f8e82ff2c064f4c4ffffffa8f8c83bf3f332fae220fcc175f5d566f6e6g18/20f0cf8ff0d483f2f6",
  "8ff0cca2fffe8af8dce6f0c4f2ffe486f0c4e6f4cf8ff0c4f6fccfaaf3f6b2f8d48ff4c5f6ffc4e6ffe6ef",
  "f2eefaf2e6c6f4e682f2c444ffd64fffe4afffcc00fff23bfff3f4ffdff0ffe002ffc066ffc409ffc044ff",
  "cf2affff1fffc080ffcf46ffc422ffea6fffe6f4ffc488fffa80ffc02ff2f2eafafafff3f722f2fbaefffb",
  "fffffff6f2e2ffffff67f6e6aef2e22affe22bf3f232faf222f6eb66f6e622f2e222f2e2faf2e222f2e2f2",
  "f2e2eafffa62fff27ff7e662f2f26af2f266f2e6f2f2e2ffffff66f6e6fafaea62f6e2ffffff73faf2eafe",
  "eb67f6e662f2e266f2eff3f6e362f2e27af6e2ffffff24f2f00ff2d4ffffff0cf2d00cf2d6ffffff05f2d0",
  "6cffd40ef2d005f2d02ef3f214fad004ffd1ccfedc26faf226f2f6fcfad88cfada24f2d0"]

/-- Packed bitset 23 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask23 : Nat := sunMask% [
  "44f4df00f2ff0ff0df0ff0ff08f0df26f2fffff0ff00f0df66f6ff08f0df00f0df2af3ff10f8dff1f5df66",
  "f6ff22f2ff66f6fff0f2ff00f0df00f0df00f0d022f2e20ff0f400f0f008ffd0fffffffff0e000f0c064f4",
  "c488f8cf00f0f06ef7ff11f9d100f4c144f4c42ff2e266f6e6f0f2cf00f0c211f1d10ff0d200ffe20ff0f6",
  "00f0f208f0d28cffcef0f0e222ffe2f4f4c60ff0c200f0c23bf3f332fae24ff4c744f4c666f6e622f2e2f0",
  "ffc22ff2e2f1f1dfffffff04f2e0fff0c404f0ff0cf0d026f2e6f4f0e004f0c064f4c41df1d104f0c02ef3",
  "ffffffff04f4c166f6f626f2e2f6f2e2f4f2c004f0f204f0c0ffffff88faef0ff0cff0f0ff08f0df04f0cf",
  "f0ffef99ffdff4f4cf08f0cf00ffcf2af3ff10ffcf00f4cff4f4cf66f6ff22f2eff4f6cf00f0ffffffff00",
  "f0f0fff6e40ff0f488f8f84cf4f404f0e4fff0e000f0e064f4e408f0e000f0efffffff10f8e000f4e177f7",
  "f72ff2e2f2f2e2f0f2e000f0e200f0e0f8ffd0f8ffe00ff0c408f0f008f0d04cf4c4fff0e019f1f16cf4c4",
  "19f1d108f0c0aafbfa18f8c00ff4c14cf4c42af2f2faf2e2f8ffc008ffc208f0c0f4f4d4f0f2e0fff1d5f0",
  "f0f0f8f0d0f4f0c4f4f4e4f0f0c0f4f4c4fff0f0f0f0cffaf3f2f0f8c0f0f4c1fffffff2f2e2f2f2e2f0ff",
  "c0f2f2e2f4ffc466f7f666f7e62ff3e622f3f2aafbfa26f3e6fff3e222ffe266f7e62af3f22ff3e26ef7f6",
  "32fbe222f7e366f7e622f3e2fffffff2f3f222f3e222f3e2bbfbfbbbfbfbffffffaafafaaafafaaefaeefa",
  "faeaaafaeaeefeeeaafaeaaaffeaaafbfabafaeaffffffeefeeeeefeeeaafaeafafaeaaafaeaaafafa44f4",
  "fc44ffec4ff4ec6ff6ff4cfffcf4f4ecf4ffec44f4ec64f4ec4cf4ec44f4ec6ef7fedcffec44ffed44f4ec",
  "66f6ee66f6eef4f6ec44f4eef4f4ec00f0d400f2e41fffd500f0f408f0d4fffffff0f0e4ffffff64f4c4ff",
  "ffff88f8ccffffff10f8f433f7f744f4c4aafaee33f3f7f0ffc4ffffff00f0cf20f4dfa8fee92ff6e7f0f4",
  "f128f4df26f6e7f4f4e520f4c164f4c5affcc9ffffff2ff7f3f0fcc1ffffff64f4c5affeebf2f6e3f0f6c1",
  "20f4c320f4c1ffffffa8fae92ff0c520f0f128f0d164f4c5f0f0ef20f0c164f4c528f0c120f0cf2af3f330",
  "f8c122f6e364ffc5fff2e3f2f2e3f8ffc920f0f320f0cf44f4d411f3f19ff9ddffffff4cf4f404f0d4f8f8",
  "f80ff0d0g12/00f0d02af3f211f9d100f4df44ffd422f2f2aafafaf1f3d100f0d2f4f4d426f3f226f3e26f",
  "f7f6g12/26fff6f6f3e237f3f366f7e62ef3e226f3e2ffffff36fbe226f7e366f7e66ff7e626f3e2f6f3e2",
  "26f3e226f3e244f0d04ff2e04ff4f444fff04cf0d044f0c4ffffff55f1d16ff4c4ccf8cfffffff6ef7f676",
  "fae244f4c144f4cf66f2e266ffe2f4f2c0f4f0c244f0c0g120/33f3f3aafaea2ff2e622fff22af2f226f2e",
  "6f2f2e222f2ef66f6ef2af2e2ffffff2af3f232ffe222ffe366f6e6ffffff22f2e2f6f6e6ffffff33f3f3g",
  "120/13f1f513f3f51ff1f5fbf9fd1bf1f5fffffff3f1f513f1f577fff59bf9fd13f1f53bfff713f9f59bfd",
  "fd57f5f53ff3fffffffff3f3f513f1f713f1f540f0d140fff14ff0d544f4f548f0d144f0d5f0f0f1c8f8df",
  "ffffff48f0d1ffffff6af3f350ffd144f4d544f4d56ffff362f2f3f0f2d1f0f0f340f0df00ffd000ffe00f",
  "f4c400f4f008f4f0f4f4c4f1fff100f4c064ffc419f5d18ffcc82af7f210fcc0ffffff44f4c422f6f222f6",
  "e2f0f6c000f4c200ffc0f0f0d4f0f2e4fff8ccf2f2f6faf2f6f4f0c4fff0e4f0f0f4f4f4c4f8f8ccf0f0c4",
  "faf3fff0f8cff2f6e7f4f4c4f2f2e6f2f2e6f0f2c4fff0c6f0f0c420f0d075f7f57ff5d520f0f0ffffff24",
  "f0c4f8f8e82ff0c064f4c4ffffffa8f8c83bf3f332fae220f4c175f5d566f6e6g18/20f0cf8ff0d482f2f4",
  "8ff0c4a2fff68af8dc86f0c4f2ffe482f0c4e6f4cf8ff0c4f6f4cfaaf3f692f8c48ff4c5f6ffc4e6ffe6af",
  "f2e6f2f2e6c6f4c682f0c444ffd44fffe48fffcc00fff03bfff3f4ffcff0ffe000ffc064ffc408ffc044ff",
  "cf2affff1fffc000ffcf44ffc422ffe26fffe6f4ffc488fffa00ffc02ff2f2aafafafff3f722f2f2aafffa",
  "fffffff2f2e2ffffff66f6e62af2e222ffe22af3f232fae222f6e366f6e622f2e222f2e2f2f2e222f2e2f2",
  "f2e2eafffa62fff26ff2e662f2f26af2f266f2e6f2f2e2ffffff66f6e6eafaea62f2e2ffffff72fae2eafe",
  "eb66f6e662f2e262f2eff2f2e262f2e262f2e2ffffff04f2f00ff2d4ffffff0cf2d004f2d4ffffff04f2d0",
  "64ffd40cf2d004f2d02ef3f214fad004ffd1ccfedc26f2f226f2f2fcfad88cfada04f2d0"]

/-- Packed bitset 24 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask24 : Nat := sunMask% [
  "ffffdg11/dg65/dg162/efffff7fffff7g16/efffffeeffffeffffff6ffffc6ffffcefffff7g16/c6g10/e",
  "efffff7ffffeg13/6ffefffffaffffffff2fffffaffaeefffbec9ffacf6ffedcfffbddfffaef3ffbg14/ef",
  "fefffffbffffffeeffffff9fffff0ffefcg123/6fffff7effff6g11/7g18/effff6fffff2g23/6eg10/bff",
  "fff3effff3fffffag20/dffaedaffffdbg14/aebdfffffeffedffffbd9ffffffbffbfag10/cfeffedebffb",
  "fffffffafffffbafffffdffefcfffffffffaeffff3f5fffff5fffbg11/6ecfff2eg16/aeffff3fafffffff",
  "ff7g11/bfffff7e2g17/46ff7ff6ff7ff2g11/afffffag17/eg14/bff7ff7ffffffff6ff7g23/3ffffffff",
  "2ff7ffbffffbbffffbffffffbffffeeffbffefffeefffffabffffaeffffebfffeabfffeaaffbfag24/bg10",
  "/beffaefffffff7ff6fefffffffff7efffffff7ffffeg10/ef7ff6ef6ff6fe6ff6efffffff7ffffeg15/ef",
  "efffffffff7fffff7fffff6effff6fefff3f62ff6e7g12/2ffff7fffffffff3ecfffffffff7ddffffffaff",
  "fcg13/7ff7ffcfffc4bffbff7ff7f7fffff5ffffffafffff2ff6dfffffff2ff6fffffffd2ffefffff6f7ff",
  "f6ffbffedbfffeddg12/2ff7f3g15/ed5fffffffff7f3fffff9affeff2ff6f3fffffffffefbffffefbffff",
  "beffeg14/bffafbeffeffeffeffafffefeg11/effeefefffeg12/bfffffbffffffbfffff6ff6dc3ff3fbff",
  "ffddffffff6ff6feaffffcfffff8g18/affad8fff3ffffffff6ff6ffffffffbffbffaffbfafff3f9eff2df",
  "ffffff2ff3ff2ff3e7g23/efff3g17/be2ffffeg13/6ff7efeffff6ffffff7ff3f3fffbfffff7ff3ff7faf",
  "ffaf2fffaf35ffef76ffffa6ffef6effefeffffff5ffbff6ffef6cffag20/4fffffdffffffffbg13/bfffa",
  "ff4ffff2g120/7ff7f3fffeeb7ff6e7fffff3fff6f6ffffe6fff6fa7ff6efeffeff6fffeag24/efffe6fff",
  "ffffff7f3fff7f7ffffff7ffff7g120/1ffbff3ff3f7dffbffffffff3ffbf7fffffffff3fd3ff3f5ffffff",
  "9ffbfdg18/dfffffdffff5bffbg11/3f7dff3g11/3f3fffffffff7ff7ffff77ff7f7fff7f7fffbfffffbff",
  "ffffff7ff3f3ffffff7ff3f3ffffff7ff7g14/7ff3f3fffffbfff3ff7ff7ff4ffff56fffff4ff7f57ffff5",
  "effefefff7fdffffff7fffe67ffff55ff7ddeffecc6ffff6g12/cffeccfffffffff7effff7f5cff6cg127/",
  "aff2f2g17/5fffffffff3f6fffbfcbff3f1fffff4ffffffeffaffbff3f3ffffffeffefffffff5g24/bff6g",
  "11/2ff8ff2ffaffffffffaffeff2ffffffff9ff3ffeff6ff8ffffffffeffeff7ffffffffcff6g17/3fffff",
  "3ffcff6ffaff6ff7fffff6fffffafffff2fffff3g23/6fffff8fffffefffff2g11/eg11/bfffff6g11/dg1",
  "6/7fffbfffff3f7g21/3g13/7fff3g11/7g11/7fffffff7fffbg11/bf7fff7fffffff7ffffff6fffff7ff7",
  "ef7ffff7effefeefffe6fff7ffffffff7ff7f7fffffeg18/efffefeffee6ffffff6ff7effff7f7ffffffff",
  "fefeffffff3ffff34ffff5g12/9ffff7ffffff1g11/1ffff1fffff9affffeffffffcfffffcffffcffffffa",
  "ffffefffff9ffffff2ffff6"]

/-- Packed bitset 25 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask25 : Nat := sunMask% [
  "g245/efffff7g41/efffff6g11/7g17/7g17/7g18/6g23/affffeffffffbg16/dffffff3g47/2g388/5g77",
  "/7g17/77fffff7g59/7g11/7g35/bfffffbffffbg12/bg11/effffeffffffbffffafffffebffffabfffffa",
  "ffffeg24/bg23/7g52/e6g11/7ffffeg54/2ffff7g41/dg24/7fffffdffff5g11/7fffff7ffffffafffffa",
  "g22/dg11/7g11/bfffffdg17/7g17/5g11/3g12/ag59/efffffeg17/eg71/bg29/bg17/7g28/bg12/3ffff",
  "f3ffff7g66/7g35/3ffffbfffffefffff7g11/eg18/dg10/ecg23/cfffffdg29/effff7g125/3fffffbg30",
  "/7g11/6ffffeg41/3fffff7g11/7g120/1g11/dg41/dg29/dg40/3g12/7ffff7g42/7ffff7ffffff7g17/7",
  "ffff3g12/7fffff6ffff56fffffeg10/dg11/dffffff7ffff7fffff57ffffdefffff6ffff7g17/dg17/7g1",
  "32/ag22/5g11/6ffffffbffff1g12/efffffbffff7ffffffeg10/5g42/8g41/8g11/eg11/cg35/afffff7f",
  "ffff6fffffafffff2g35/9fffffefffff2g11/eg17/6g76/7g35/7g17/7g11/7ffffff6g28/6g17/7fffff",
  "eg18/eg10/7ffffff6g10/7g132/"]

/-- Packed bitset 26 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask26 : Nat := sunMask% [
  "g16/dg65/dg162/efffff7g22/eg11/effffffeffffc6ffffeffffff7g17/7g36/7g35/9fffff7ffffcfff",
  "ffdffffff7g47/3g207/eg17/eg149/eg12/5g17/dffffeg17/eg35/e7g17/77fffff7fffffbg17/bg35/7",
  "g11/7g41/bffffbbffffbffffffbffffeg11/efffffbbffffefffffefffffeg36/bg23/7g15/eg25/7fffe",
  "f7ffffe7fffefffffff7ffffeg17/eg22/eg17/e7g29/dg11/dg10/eg23/e5g11/7g18/bg11/bg22/7ffff",
  "ffbg46/7g11/7g12/bg21/eg47/eg17/efffffeg36/eg24/bffffefffffbg23/eg12/7g17/bffffag18/3f",
  "ffff3fffe7g23/eg22/e6g22/eg31/3ffffbfffffefffff7dg10/eg18/5fffff7ffff6dg23/5fffffdg29/",
  "7ffff7g120/7ffff3ffffebffffeg17/e7fffffa7g11/7fffeeg28/eg12/3g17/7g120/7g11/dg28/dg12/",
  "dffffdg24/dffff5g35/3g48/7g11/7g11/7g17/7g17/7g28/dg22/e6fffff5ffffddffffccfffff6g16/c",
  "cg10/eg139/bg22/5g11/6fffffcbffff5g23/7g17/5g42/9fffffbg35/dg23/dg35/bfffff7fffff7ffff",
  "fbfffff3g35/dg11/7g29/7g76/7g72/7g27/e6g12/7ffff7g28/efffffe6ffffff7fffeg31/dg17/bffff",
  "7g18/5ffff5g11/eg12/dffffcffffffbffffeg12/3ffff7"]

/-- Packed bitset 27 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask27 : Nat := sunMask% [
  "g16/dg65/dg168/7g47/7g11/7g35/7g18/7g34/cdfffdfffffdeg12/7g33/eeg12/9ffffcg256/eg24/bg",
  "29/eg29/bfffffbg11/eg10/eg12/5g17/cffffeg24/eg28/e6g17/c7fffff7fffffbg17/bg35/7g11/7g4",
  "1/bffffbbffffbffffffbffffeg10/eefffffafffffefffffefffffeg11/eg24/bg10/bffffeg78/eg47/e",
  "g10/e7g29/cg11/dg34/eg12/7fffff5g12/3g11/bg22/7g10/dfffffdg13/7g21/dg12/7g12/bg16/bfff",
  "fffbffffbg77/bfffffbg12/7ffffe3g23/bffffefffffeg22/dg13/7g17/bffffeg18/3fffff3fffe7g23",
  "/eg22/e6g18/7fffeg31/bffffafffff2fffff3dfffff7ffffag29/6g24/5fffffdg22/bffffffdffffag1",
  "20/7ffff3g17/3g11/6fffffe7fffefffffff7fffeeg41/3fffff7g132/7fffff7ffff7dg28/dg36/dffff",
  "fdg22/7g66/7g11/7g11/7g17/7g46/dg23/6fffff5g10/ddfffff6g16/dg18/5g132/bg22/5g11/6fffff",
  "cfffff5fffff4g17/7g60/9fffffbg23/dg35/dg35/bfffff7fffff7fffffbfffff3g47/7g29/7g76/7g53",
  "/7g18/7g27/e6g17/7g28/efffffefffffff7fffeffffff7g11/eg12/dg17/bffff7g29/dfffffeffffffd",
  "g17/bffffefffffbffffffbffffe"]

/-- Packed bitset 28 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask28 : Nat := sunMask% [
  "g245/efffff7g41/efffff6g11/7g35/7g18/6ffefffffaffffffff2fffffaffafefffffffffefffffefeg",
  "12/3ffbg23/bg14/bfffff2ffefeg123/7fffff7g17/7g65/bfffff3fffff3fffffbg151/5g15/7fdfff7g",
  "23/7g11/7g17/7f7g17/57fffff7ff7g14/bg38/bff7g11/7ff7g23/7ffffffffbfffffbffffbbffffbfff",
  "fffbfffffeffbffeg23/bffffbffffffaffbfbg24/bg11/effeffffffff7ff6feg18/7g17/7ff6fffff6fe",
  "6g16/eg27/7fffff7g11/6fefffbff2g17/2g14/bfdg11/dffffffbg17/7fffffdffffffffbfffffff7fff",
  "ff5ffffffafffff2ff6g23/efffff6f7fff6fffffefffffefdg12/eff7g29/7f3ffffffeffeff2ff6f3g18",
  "/bffffbg36/bg40/bfffffbffffffbffffffff7feg18/6ff6feaffffefffff9g18/bffbfffff3ffffffff6",
  "ff6g11/bg11/3f9fffaffffffff2ff3ff2ff3f7g23/efff3g19/eg18/6ff7g17/3f3g12/3ff7fbfffaf2ff",
  "faf3ffffff6ffffb6ffef6effefeg17/6eg23/4fffffdg26/aff4ffff2g123/7f3fffffbfffefffffff3ff",
  "f6f6fffff6fff6fe7ffffffffeff6ffffeg39/7f3fff7f7ffffff7ffff7g120/3fffff3ff3g29/bg38/dff",
  "fffdffffffffbg11/bffdff7g13/3g18/7ff7f7fffffffffbg19/bffffff7ff3f7ffffff7ff7g17/3g14/7",
  "ff7ff6ffff76fffffcg10/dfffefefff7g19/57g16/eg12/dg14/7fffff7f5cg131/bff2f2g17/5g11/6ff",
  "fbfcfff7f5fffff4g12/bff3f7ffffffeffeg32/bff7g11/2ffcffeg11/afffff7ffffffffdff7fffff6ff",
  "ag11/eff7ffffffffcff6g17/3fffff3ffcff6ffaff6ff7fffff6fffffafffff2fffff3g29/ag11/2g11/e",
  "g17/eg32/bg29/7g13/7g15/7g11/7g11/bg11/bf7fff7g14/6g17/effefefffff6fff7g11/7f7fffffeg1",
  "8/eg17/eff7fffff7f7g132/"]

/-- Packed bitset 29 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask29 : Nat := sunMask% [
  "g16/dg65/dg168/7g11/6g10/effffff6ffffeefffff6ffffc6ffffeg24/7g10/eeg10/e6g12/7fffeg30/",
  "c9fffcf7fffdc5fffddffffff7g34/eg12/9ffffcg154/eg29/eg17/eg17/eg31/dfffeffffff5g17/bg12",
  "/dffffdffffe5g12/dg10/5g11/2g11/7dffffcg10/eg12/5g17/4ffffcfffffd6g10/cg35/e6g11/6ffff",
  "fc7fffff7fffffbfffff7g11/bfffefffffff7fffefffffff7g11/7g21/eg19/7g11/bffffbbffffbfffff",
  "fbffffeg10/eefffffabg10/efffffeg36/bg15/efffffff7g40/efffffe7ffffe7g11/7g11/7g10/effff",
  "ff7g11/7g10/eg23/eg17/4g11/5g35/4g11/7g18/3g11/bg22/7ffffffbg23/7g22/7g11/7ffffff7ffff",
  "fbg16/bffffefbffff3g11/7g10/dfffffd5g10/eg13/bfffefffffcg12/bg11/7ffffff7ffffe3ffffbg1",
  "8/bffffefffffag22/de7g11/3fffdg13/bffffaffffff7fffdg13/3fffe3g18/bffff6fffff2g16/e6g28",
  "/e6g18/7fffffbffffafffff6fffff7dfffff7ffff4g23/57ffff4dg23/5fffffdg29/dffffcg120/7ffff",
  "3g10/ef7ffff2g11/6fffff27g11/7fffe6g28/eg11/e3g17/bg120/7ffff77ffff7dg28/5g12/dffffdg1",
  "8/dfffffdffff5g18/5ffff7g11/3fffffbg30/dg11/5fffdfffffff7g11/7fffdg13/7g16/7dg10/bg10/",
  "effffff8g10/e7g10/e4ffffddffffddffffccg22/ccg10/eg12/eg29/eg11/efffff6fffff6fffff6ffff",
  "eeg22/efffffeeg10/eeg11/efffffebg22/5g11/6fffffcbffff5fffff5g24/bg10/7g30/bg11/9fffdfb",
  "g23/9fffffffffdfdfffdfffffdg13/9fffdg25/dfffffbfffff7fffff7fffffbfffff1g29/7fffffdg11/",
  "7g11/bg17/7g11/dg16/6g12/7g22/6ffffff7ffff6fffffefffff77g11/3g22/effffff7g17/7ffff3g22",
  "/e6fffffbffffff7ffff7g11/7g16/efffffeeffffff7fffefffffff7ffff6fffffeg12/9fffdg13/bffff",
  "7g18/5fffd5fffff5g12/1fffdfdfffdcffffff3ffff6g12/bffffa"]

/-- Packed bitset 30 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask30 : Nat := sunMask% [
  "g82/dg191/effffffeffffeg11/cfffffeg35/eeg24/7fffeg30/cdfffcf7fffdcffffddffffff7g34/eg1",
  "2/bg207/eg17/eg60/bg59/ag28/eg12/5g17/4ffffeffffff6g10/eg35/e6g18/7fffff7fffffbg17/bg3",
  "5/7g53/bffffbbffffbffffffbffffeg10/eefffffag11/efffffeg36/bg23/7g40/effffff7ffffe7g11/",
  "7g11/7g10/effffff7g46/eg17/4g11/dg35/5g11/7g18/bg11/bg101/bg40/7g10/dfffffddg10/eg17/e",
  "fffffeg31/7ffffe3ffffbg18/bffffefffffag23/eg12/3g17/bffffag24/3fffe7g23/efffff3g16/e6g",
  "29/7g24/bffffbfffffefffff7dg10/eg23/77ffff6dg23/5fffffdg155/7ffff3g29/7fffff27g11/7fff",
  "eeg28/eg11/e3g17/bg120/7fffff7fffffdg28/5g12/dffffdg24/dffff5g35/3fffffbg42/7g11/7g11/",
  "7g17/7g46/9g11/7g10/e6ffffddffffddffffccg22/ccg10/eg139/bg22/5g11/6fffffcfffff5g30/bg1",
  "0/7g42/9fffffbg35/dg59/bfffff7fffff7fffffbfffff3g29/7fffffdg11/7g11/bg17/7g76/7g11/77g",
  "59/7ffff3g22/e6fffffbffffff7ffff7g11/7g16/efffffeeg10/eg31/9g17/bffff7g18/5ffff5fffff5",
  "g12/bfffffdffffcffffffbffffeg12/bffffb"]

/-- Packed bitset 31 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask31 : Nat := sunMask% [
  "g281/efffffeg53/eg28/eg31/bfffff7fffdf7fffdfffffff7g34/eg12/bffffeg154/eg29/eg17/eg78/",
  "bg59/eg17/eg10/eg12/5g17/6g10/d7g10/cg36/6g11/efffffeg12/bg17/bg35/7g21/eg31/bffffbbff",
  "ffbg11/eg10/eefffffabg16/eg36/bg23/7g40/efffffe7fffff7g11/7g11/7g10/effffff7g46/eg17/4",
  "g11/dg35/5g11/7g60/bg46/7g24/bg57/ddg10/eg17/efffffcg31/7g65/7g11/3g17/bg29/bfffe7g23/",
  "eg22/e6g29/7g24/bffffafffffefffff7dg10/eg23/77ffff7dg23/5fffffdg34/eg143/ag17/2g12/7ff",
  "feg42/7g17/bg120/7g11/dg28/5g12/dffffdg24/dffff7g84/dfffdfffffff7g15/dg13/7g46/9g10/eg",
  "12/6ffffdg11/ccg22/ccg23/eg29/eg11/efffff6fffff7fffff7fffffeg41/eg11/efffffeg23/5g17/c",
  "bffff7g30/bg10/7g42/dg107/7g11/bg35/7fffffdg11/7g11/bg17/7g28/eg47/7fffffefffff7g12/3g",
  "22/eg29/3g22/eeg17/7g11/7g16/efffffeg30/eg12/9g17/bg23/5fffd5g18/3fffffdfffdcffffff3ff",
  "ff6g17/a"]

/-- Packed bitset 32 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask32 : Nat := sunMask% [
  "g251/7g11/7g17/6fffffefffff7g35/7g11/eg28/eg41/df7g59/bffffeg202/eg60/5g41/5g23/5g11/6",
  "g17/cg10/eg12/5g17/6g10/d7g10/cg48/efffffc7g11/bg17/bg57/eg19/7g11/bffffbbffffbg23/eff",
  "fffag17/eg36/bg64/efffffeg41/eg29/eg41/4g11/5g35/5g11/7g126/7fffffbg16/bg11/3g54/bffff",
  "fffffdg31/7g77/3g17/bg11/7g17/bfffe3g18/bffffefffffag16/e6g29/7g18/7g16/effffffdg10/5g",
  "29/5g24/5fffffdg29/dffffcg136/effffff3g11/7fffff2g12/7fffeg42/7g17/bg120/7g11/dg28/5g4",
  "2/dffff7g18/5g89/7fffdg31/dg10/bg10/effffff9g11/7g11/6ffffdg11/ccg22/ccg23/eg41/efffff",
  "6fffff6fffff7fffffeg41/eg11/efffffebg22/5g11/7fffffcfffff7fffff5g24/bg10/7g82/dg11/dg1",
  "3/dg29/dg11/7g11/bg65/bg17/7g11/dg16/6g35/eg11/7fffffefffff7g12/3g22/effffff7g22/7g23/",
  "6g17/7g11/7g16/efffffeg30/eg12/dfffdg37/7ffff7g18/3fffffffffdcffffff3ffff6g12/bffffe"]

/-- Packed bitset 33 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask33 : Nat := sunMask% [
  "g16/dg65/dg168/7g29/7g11/7fffff7g29/7g23/7g48/dfffcfffffdg13/7g47/9ffffcg263/dg17/bg23",
  "/dg53/cg10/eg12/5g17/6ffffcfffffd6g10/cg35/e6g11/6fffffc7g11/bg17/bg11/7g11/7g11/7g53/",
  "bffffbbffffbg11/eg10/eefffffag11/efffffeg36/bg15/eg48/efffffeg41/eg29/eg23/eg17/4g11/5",
  "g35/5g11/7g18/7g11/bg53/7g47/bg16/bg11/3g11/7g10/dg31/bfffffffffdg31/7g63/df7g11/3fffd",
  "g13/bg15/dg13/bfffe7g23/efffff3g16/e6g29/6g24/bffffafffffefffff7dg10/eg29/6g24/5fffffd",
  "g29/dffffeg136/effffff2g11/7fffff6g12/7fffeeg28/eg11/e7g17/bg120/7g10/7dg28/5g36/dffff",
  "fdffff5g23/7g60/7g11/7g11/7g17/7g28/bg17/8g10/e7g10/e6ffffdg11/ccg22/ccg150/bg22/5g11/",
  "6fffffcfffff5fffff5g24/bg10/7g30/bg11/9fffdg25/dfffffffffdg11/dg13/9fffdg31/bfffff7g11",
  "/bg53/7g11/bg17/7g28/6g47/6fffffeffffff7g64/3g22/e6g17/7g28/efffffeg11/eg18/eg12/dg17/",
  "bffff7g18/7ffff7fffffdg12/1g10/cffffff3ffff6g12/bffffe"]

/-- Packed bitset 34 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask34 : Nat := sunMask% [
  "f7fffff3ffff9fffdfffffffddfffff7g10/d5ffdg20/bfffffbfffff1ffdff7ffffb7g11/3fffff7ffffb",
  "fffff77fffffffffefffffff7ffff5dfffcg12/d5ffdcg13/dfffeg12/55ffdf5dffddffffff77fffef5ff",
  "ffddfffefdffdd3g11/9g10/b5fffffbg10/bg35/bffffff7fffff7fffffbg10/bg36/5fffddg12/dfffcf",
  "ffffdf7g34/eg24/9fffdcffffffbbffffdfffdff5ffff5fffdg17/dg14/dffdg13/55ffdff7ffff77ffff",
  "37fffff5ffff5g30/bfff9fffffdf7fffffffffbg31/bfffbfbg15/bfffffff3fffbg11/9fffffffbfffef",
  "fffeffdfffdg37/dfffdfffffffbfffefffffffdfffdfbfffefffffffbfffcfdfffffffffcf7fffeffffeg",
  "12/dfffffff7fffffffffef5ffcfffffddg10/effffffff7fffef5g11/7ffeef7ffeefdfffcfffffefffff",
  "c7ffffefffffebg16/e3ffffeg10/eeffffff7ffffeffffeeg12/7fffffffffee7fffeeg11/e7g10/ebbff",
  "fbbbfffbg25/bg35/bfffbg10/efffffefbffffffbfffbffffefbffffbfffffeg23/eg11/efffffeg17/eg",
  "23/eg11/efffffeg11/efbfffffbg11/9fffdfffffdfffffffbfffcg11/dg19/bfffefbfffffdfffcfffff",
  "eg11/dg12/7g11/bffffff3ffff7ffffff7g11/7g41/7ffffbffffff7fffff3ffff7fffffbg11/bffffbff",
  "ffdff5fffdfdfffdfffffff5fffff5ffddg30/b7fffffdffddfffffbf7fffffdfff9g12/77fffff3g16/5g",
  "39/dffbfffff7ffff13ffdfffffff33ffffbffffff7ffff57ffdg17/eag18/3ffffff7fffag17/effffeeg",
  "11/bfffffff7ffeeffffff77ffeeffffff77g15/efffffedg10/d7fffdcg22/ddg23/e5fffdfdfffdfffff",
  "ff7g10/cffffdg143/eff3fffbfffffe77fffef7fffeffffefffffff7ffffefffffffbfffffbg10/77ffef",
  "fffffff7ffeff7fffeffffffbffffbg120/77g10/dg10/ddffffdfffffff7fffdg11/dg11/dg12/dfffff5",
  "7g17/7ffff5g27/dffffffffdffdf7ffffffdffffddg10/7g18/7ffff55ffdfddffdf7g18/5ffffddffdfb",
  "bfffbf7fffaffffcff9fff95dfffcf7fffffffff9ffffecffffdf7fffffffffccfbfffffffffaffffff75f",
  "fcc33fffbfffffff3fffbdg40/efffffefffffefffffcg11/eg29/cfffffefffffefffffcffffdeffffdcb",
  "3fffaf7g11/1fffdg11/ef9fff8fffffcfffffdg13/bfffff3fffab1fffff7fffff7fffeg24/bfffffb3ff",
  "febfffeff3ffffdfffdcf7fffef3fffcdffffcffffdffffffeffffcffffffff3ffff9fffcff7ffccf7ffee",
  "ffffeeffffffd7fffebffffe77ffffffffefbg10/b7ffffff7fffffffff9dfffddg13/dffcffbfffffffff",
  "bbfffcf57ffcdf3ffef7fffefffffffddffffdfffd9fffffffbg11/3fffbg17/ag17/efffffffbfffff3ff",
  "fa33ffefffffff3bffeffffffffbfffa7fffeeg17/eg17/efffffef3g26/eeg11/afbfffff7ffeffbffeaf",
  "fffeffbfffbf7ffeefffffag12/dfffdfffffff5fffddg24/7fffffffffdcg11/a1g10/cbffffa3ffffeff",
  "fffaffffffbfffdf"]

/-- Packed bitset 35 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask35 : Nat := sunMask% [
  "f7fffff3ffffffffdg14/7g11/7g23/bg11/1ffdg26/7g10/77g17/7g22/d5g17/dg22/dg11/77g10/ddff",
  "fffdg166/dfffcfffffdg61/9ffffcg139/bg11/7g104/effdfffdg37/dfffdg23/dg19/dfffffffffcg10",
  "/eg12/dg17/efdffcfffffdg11/eg14/dg20/eeg11/efffffd7g11/bg17/bg23/7g23/7g29/7g11/bffffb",
  "bbfffbg25/bg58/bg15/eg48/efffffeg41/eg29/efffffffbg29/bfffcg11/dg25/bfffffffffcg30/7g1",
  "1/bffffff7g11/7g65/7g10/7fffffbg16/bg34/dg31/bfffffffffdg31/7g63/dg13/3fffdg13/bg11/5g",
  "21/eag18/bffffff7fffag17/eg28/eeg18/77g15/efffffedg10/dg29/dg24/5fffffdg174/3fffbfffff",
  "ff7fffffffffeg12/7ffffefffffffbg20/eg11/eg18/bg120/77g35/7fffdg23/dg12/dfffffdg23/5g48",
  "/dffffddg10/7g23/75ffdg26/5ffffddfffffffffbf7fffaffffdffdfffdfffffff7fffffffff9ffffecg",
  "16/ccfbg20/ccg65/efffffefffffeg11/eg29/eg11/eg11/efffffef7fffag17/dg11/ef9fffcfffffdff",
  "fffdg13/bg10/b1g40/bg11/bg18/7g10/dfffffffffdg11/dg13/9fffdfffffdg19/d7ffffbfffff77g10",
  "/bg48/dfffffbg10/bg17/7g12/dg17/bg11/7g21/eg17/efffffffbg11/bffeg25/7fffeeg17/eg23/ef3",
  "g41/bffffffffeg11/effffffff7ffeefffffag12/dg52/cg12/1g10/cffffff3ffffeg12/bfffff"]

/-- Packed bitset 36 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask36 : Nat := sunMask% [
  "f7fffff3g23/7g11/7g23/bg11/1g29/7g10/77g41/7g17/dg22/5g11/7g11/ddg10/7g11/dg71/7g89/7g",
  "59/bffffeg151/7g47/bg101/dg47/dg33/dg17/eg37/5g33/efffffc7ffffefffffebg17/bg23/7ffffeg",
  "29/eg18/7g10/effffffbffffbg84/bg64/efffffeg41/eg29/efffffffbg29/bfffcg11/dg25/bfffffff",
  "ffcg49/7g11/7g65/7g10/7fffffbg16/bg66/b7g17/7g22/7g77/1g17/bg11/5g22/ag18/bg10/ag17/eg",
  "29/eg18/77g269/3fffbfffffff7fffefffffeg12/7g12/bg29/7g16/bffffbg120/77g10/dg24/7fffdg2",
  "3/dg12/dfffff5g23/5g48/dg40/55g29/7g17/7fffag11/9fffffff7fffffffff9fffffeg41/eg65/efff",
  "ffefffffeg11/eg41/eg11/efffffef7g65/bg10/b1g59/7g11/7g77/7g10/77g10/bg48/dg16/bfffff5g",
  "11/7g11/ddffffdg12/bg11/7g21/eg17/efffffffbg10/33g28/7ffffeg17/eg23/ef3g71/7fffefffffa",
  "g12/dg41/7g23/1g10/effffff3ffffeg12/bfffff"]

/-- Packed bitset 37 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask37 : Nat := sunMask% [
  "fffffff3ffffdg11/ddfffff7g11/7g23/bg11/1g29/7ffffbfffff77g22/5dg17/7g17/dg16/77ffff5g1",
  "1/7g11/ddg22/dg11/5g52/bffffff7g59/5ffffdg24/7g34/eg24/bffffeffffffbbffffdffffff7g41/d",
  "g16/d5g17/7g10/5g30/bg11/7g45/bfbg47/bg53/dg47/dg11/7g29/7g11/7g29/7fffff5g39/d7ffffef",
  "ffffebg16/ebffffeg18/7g10/eg23/eg29/effffffbbfffbg25/bg58/bg17/bffffbfffffeg35/efffffe",
  "g17/eg53/efffffffbg21/dg23/dg23/efbfffffffffcg49/3ffff7ffffff7g11/7g53/7g10/7g17/bffff",
  "bg17/dg48/bg10/dg30/7ffffff7g16/5g48/7ffff17g16/bg11/d7g21/ag18/bffffff7fffeg17/eg17/b",
  "g11/effffff77g10/77g269/3fffffffffeg11/eg25/bg16/7g12/7g142/77g22/dffffdfffffff7g15/dg",
  "11/dg12/dfffff5g60/dg47/7ffff55ffffdg24/7g17/7fffafffffffbffffddfffdf7fffffffffdfffffe",
  "g29/affffff7g23/dg40/efffffefffffefffffeg11/eg41/eg11/efffffef7fffff7g59/bg10/b1g51/ef",
  "ffffff3fffffffffef7fffef3fffcg31/7g15/cg11/eg19/7g39/dg19/dfffffbfffffffffbg11/dg19/df",
  "ffffffff9g19/7g39/eg13/7fffe77g28/7ffffeg17/eg17/efffffef3g27/eg11/ag31/7fffffffffag24",
  "/5g40/eg11/e1g17/3ffffeg12/bfffff"]

/-- Packed bitset 38 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask38 : Nat := sunMask% [
  "fffffff3ffff9g11/ddfffff7g10/d5g23/bg11/1fffff7ffffbg12/7fffff7g10/7g10/eg12/5dfffcg13",
  "/dfffcg13/dfffeg12/5dffff5dfffdffffff7ffffefdffffddg22/dg11/5fffffbg53/7g11/bg10/bg36/",
  "5ffffdg59/eg24/bffffefffffffbg11/5g41/dg17/5fffff7g11/7fffff5g35/bg11/7g47/bg47/bg11/d",
  "g41/dg23/dfffffbg11/bfffffdg51/ef7g35/5g23/dfffcfffffefffffd7ffffefffffebg16/e3ffffeg1",
  "1/effffff7ffffeg18/7g10/efffffeg11/eg11/effffffbbfffbg25/bg58/bffffffbfffbffffffbffffb",
  "fffffeg35/efffffeg17/eg35/efffffeg11/efffffffbg21/dfffffffbfffcg11/dg25/bfffffdfffcfff",
  "ffeg11/dg24/bffffff7ffff7ffffff7g58/bffffff7g10/7g22/bg17/dg48/bg41/7g23/5g53/1g11/bff",
  "fffbg11/5g22/ag18/3ffffff7fffeg17/efffffeg23/effffff7ffffeffffff77g269/3fffffffffe77ff",
  "fffffffeg17/efffffffbg16/77g11/7fffff7fffeg132/77g22/dffffdfffffff7fffdg23/dg12/dfffff",
  "57g17/7g41/dg16/ddg34/ddg47/7fffafffffffdffff5dfffcf7fffffffffdg42/75fffeg13/3fffbdg40",
  "/efffffeg11/cg11/eg29/cg11/efffffcfffffefffffcf7g35/9g29/bg10/b5fffff7g53/7g11/7g53/7g",
  "35/7g39/dfffffdg13/dfffffbg17/7fffdfbg17/dfffffffff9fffffffbg11/3g39/efffffffbg11/7g11",
  "/bg16/7ffffeg17/eg17/efffffef3g27/eg19/7fffffbfffefffffffbfffbfffffefffffag12/dg11/dff",
  "ffdg35/cg12/1g10/cbfffff3ffffefffffeffffffbfffff"]

/-- Packed bitset 39 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask39 : Nat := sunMask% [
  "efffffefffff8fffdfafffffcdffdfeg11/ddffdfffffffbbffffbfffffabg11/9ffdfefffffbg17/ag11/",
  "77fbf363fae6ffffff77fff249ffd8fffffffffae345ffc4f7fdc4ebfafff9fdg14/41fccf57g10/67ffee",
  "f1fbdfdff8fa71f9dffff3fbfffff3fff9fff5f1f3fff3f3fffffff1f1f3f7fff7f5f5d7fff3f3fbfbfbff",
  "fff7fffffffffdfff5ffdffffffff7f7fbf1fff3fff3fbf9f9dfffffff6ffef7g12/1ff9d12ffae6fff9e2",
  "cffed7fffcc6fffbfbfffffbbffbffffffff8fffff6ffeg12/eafffae80ffffa0ff8c0g19/1f2ff3df2df3",
  "ff3fff1ffefdffffff5fedfbbf7fffdffdfbbf3ffffffff31fecff7f6effffeff37f3eff5f6eg14/7f7fff",
  "ff7ffbfffffbbffffdffffff7f7fffffffff7f7fff7f5ffbbffffbbfdg17/dffffffffbffffff7f7fff3f7",
  "ffdffdfff7f5fffffffffbffeacffaecadfafc99fff9fffffefffaebfffffffffeeebbfbfbffffffabfbfa",
  "ffffff9fffffedffffabfafefffffbfbffe8affffb99faf8g10/e6fffffffdfef4fffffffff6fffdf4e4fd",
  "f6c4g21/7fefffffffdfcg12/effff7eefdffeffffffeffffc57ff7f77ff7f7bfffff3ff3fbbffbfb3ff3f",
  "7fffbfb7ffff7fffff77ff7f7fffbfbfff7f7ffffff7fffff7fffffbg14/7f7bffffffff3f3bffbfbbbfbf",
  "bffffffbffaffabfaffeffaeffbffefefffefffffeg13/abfbfbg15/eefefffefbffffbfbffebeffaebabf",
  "afb7ff6fe6ffffefffdfdeffeff5dfffcfffffff5ffff65f6fffdf4fc6ff6g13/effffff4dffffeffeffff",
  "fefefff7fefff7fc7ffdfffdf4fcfff3f62bf6e69ffffdffffff0ff0ddfffffffbf1ecfffffffdf5ccffff",
  "ffb9f9dg13/3bffff5df6cfaffaee7ff7fffbffd5ffffff2ff8cf27f6fffbffffaffefff5f4fffbfcdf67f",
  "6e7f5f4f7fdfecffdfccfaffeffffffffaffffbg13/5f7dfafffeff7f7ebfdfecf6ffcff23f6f3g11/bbff",
  "9fdbff9fbfffdfdfffffffffdffffffddg11/bbff9g14/bfffffffffdg12/bffffd9bffbffbff9df6ff6f6",
  "3ff3f7g12/4ff4f4affffefdf8fc4fffd5g12/bff9ddaff3f6ffffff2ffeffffffffbffafffffffffdf3d5",
  "1ff0feffffff27f3ff67f3e6g18/3ffffff7g13/7ee6ffffefffbfbg12/27ffeff7g10/6ff3eaffffff3ff",
  "3fa37f3eafffff27fffe2dffffc6ffff16fffd0efffeeg16/c4eg11/effff6ffffff4fffcfdfffdfffffff",
  "7fffeag10/cb5fffd0g120/37f3f3bffbfbfffafe33fff23ff6f2b7f3f7f7f6e6fffffff7f6ef7bfffafff",
  "ffffbf3g14/77f6eg10/3ebf7f6e6ffffff33f3f3g120/37f7ff33f7f7fffdfffffdfd9bfdfdfffffffbfd",
  "fd7ff7f5f7fff5g11/dbbfff7ffffff9bffff57f7ffbg12/3f7f75ff7ffffffff7fffff67ffffeffefffff",
  "fff6ff6ff67fffffffaffeffeffffffff6ff2ffffffffeff3ffffffff67feffffffffefffffeffbg11/2ff",
  "63f2ffffffff7ffff6dffffcfdf6fcddfefcf7f7f7fffff5fffffffdfff57ff7f7fffffdfffff6g12/55f6",
  "fffffefff7f7fef7f6f5dff6fffdfffcg121/7f2fag13/5f0f8fffffff7f3fefdf8e8eff6cdf5f4ccg15/3",
  "fbffffffa5fccff5ffdfeffeeeg18/e7f0cfaff2ffa7f2ffcffcffafffff8ffcdfe7f2ffffffefcff6cff7",
  "f4cfbff3fffffddfeff7ffffffff8ffccff7ffcfefffeffff3effff3efcff4ff8ff2cf77ffff7fffffafff",
  "cf6fffff3bfffff7fffff3ffef6fffeff7ffcfabfffffdffdfabg10/afffeff7ffcfbbffef6fffefffffff",
  "afffffa3g10/ebfbfafffbff33f3fbfffffbfffffff7f7f2fffffff7ffe6fff3f2fbfffbbbf3fffffffffb",
  "ffefffffffabfbeefffffffbfff36ff7eeffffffeffffe67fffeffffeeffffff6ff7f667f6e6f7f6f7ffff",
  "fffff7f7fffefeg18/effeff67f6efffffee67f7eff7f6e7effeee7ff6feffffff2ffaf2cffffcffffff8f",
  "fbf82ff2f6ffffff4ff6f4fffff4ffffffbffff9aff3f2ffffff0g11/affaff2ff3fefffafa8ffafa2ffaf",
  "4"]

/-- Packed bitset 40 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask40 : Nat := sunMask% [
  "efffffefffff8fffdfafffffcdffdfeg11/ddffdfffffffbbffffbfffffabg11/9ffdfefffffbg17/ag11/",
  "77fbf363fae6ffffff77fff249ffd0fffffffffae345ffc4f7fdc4ebfafff9fdg14/41fccf57g10/67ffee",
  "f1fbdfdff8fa71f9dffff3fbfffff3fff9fff5f1f3fff3f3fffffff1f1f3f7fff7f5f5d7fff3f3fbfbfbff",
  "fff7fffffffffdfff5ffdffffffff7f7fbf1fff3fff3fbf1f1dfffffff6ffef7g12/1ff9d12ffae6fff9e2",
  "4ffed7fffcc6fffbfbfffffbbffbffffffff8fffff6ffeg12/eafffae80ffffa0ff8c0g19/1f2ff3df2df3",
  "ff3fff1ffefdffffff5f6dfbbf7fffdffdfbbf3ffffffff31fecff7f6effffeff37f3eff5f6eg14/7f7fff",
  "ff7ffbfffffbbffffdffffff7f7fffffffff7f7fff7f5ffbbffffbbfdg17/dffffffffbffffff7f7fff3f7",
  "ffdffdfff7f5fffffffffbffeacffaecadfafc99fff9fffffefffaebfffffffffeeebbfbfbffffffabfbfa",
  "ffffff9fffffedffffabfafefffffbfbffe8affffb99faf8g10/e6fffffffdfef4fffffffff6fffdf4e4fd",
  "f6c4g21/7fefffffffdfcg12/effff7eefdffeffffffeffffc57ff7f77ff7f7bfffff3ff3f3bffbfb3ff3f",
  "7fffbf37ffff7fff7f77ff7f7fffbfbfff7f7ffffff7fffff7fffffbg14/7f73ffffffff3f3bffbfbbbfbf",
  "bffffffbffaffabfaffeffaeffbffefefffefffffeg13/abfbfbg15/eefefffefbffffbfbffebeffaebabf",
  "afb77f6fe6ffffefffdfdeffeff5dfffcfffffff5ffff65f6fff5f4fc6ff6g11/7feffffff45ffffeffeff",
  "fffefefff7fefff7fc7ff5fff5f4fcfff3f62bf6e69ffffdffffff0ff0d5fffffffbf1e4fffffffdf5c4ff",
  "ffffb9f9dg13/3bffff5df6cfaffaee7ff7fffbffd5ffffff2ff8cf27f6fffbffffaffefff5f4fffbfcdf6",
  "7f6e7f5f4f7fdfecffdfccfaffeffffffffaff7f3g13/5f7dfafffeff7f7ebfdfecf6ffcff23f6f3g11/bb",
  "ff9fdbff9fbfffdfdfffffffffdffffffddg11/bbff9g14/bfffffffffdg12/bffffd9bffbffbff9df6ff6",
  "f63ff3f7g12/4ff4f4affffefdf8fc4ff7d5g12/bff9ddaff3f6ffffff2ffeffffffffbffafffffffffdf3",
  "d51ff0feffffff27f3ff67f3e6g18/3ffffff7g11/7f7e66ffff6fffbfbg12/27ffeff7g10/67f3eafffff",
  "f3ff3fa37f3e2fffff27fffe2dffffc6ffff16fffd0efffeeg16/c4eg11/effff6ffffff4fffcf5fffdfff",
  "ffff7fffeag10/cb5fffd0g120/37f3f3bffbfbfffafe33fff23ff6f237f3f7f7f6e6fffffff7f6ef7bfff",
  "2fffffffbf3g14/77f6effffffff7f3ebf7f6e6ffffff33f3f3g120/37f7ff33f7f7fffdfffffdfd1bf5f5",
  "fffffffbfdfd7ff7f5f7fff5g11/dbbfff7ffffff9bffff57f7ffbg12/3f7f75ff7ffffffff7fffff67fff",
  "feffeffffffff6ff6ff67fffffffaffeffeffffffff6ff2ffffffffeff3ffffffff67feffffffffefffffe",
  "ffbg11/2ff63f2ffffffff77fff6dffffcf5f6f4ddfefcf7f7f7fffff5fffffff5fff57ff7f7fffffdffff",
  "f6g12/55f6fffffefff7f7fef7f6f5dff6fffdfffcg120/b7f2fag13/5f0f8fffffff7f3fefdf8e8eff6cd",
  "f5f4ccg15/3fbffffffa5fccff5ffdfeffeeeg18/e7f0cfaff2ffa7f2ffcffcffafffff8ffcdfe7f2fffff",
  "fefcff6cff7f4cfbff3fffffddfeff7ffffffff8ffccff7ffcfefffeffff3effff3efcff4ff8ff2cf77fff",
  "f7fffffafffcf6fffff3bfffff7fffff3ffef6fffeff7ffcf2bfffffdffdfabg10/afffeff7ffcfbbffef6",
  "fffefffffffafffffa3g10/ebfbfafffbff33f3fbfffffbfffffff7f7f2fffffff7ffe6fff3f2fbfffbbbf",
  "3fffffffff3ffefffffffabfbeefffffffbf7f36ff7eeffffffeffffe67fff6ffffeeffffff6ff7f667f6e",
  "6f7f6f7fffffffff7f7fffefeg18/effeff67f6efffffee67f7eff7f6e7effeee7ff6f6ffffff2ff2f2cff",
  "ffcffffff8ffbf82ff2f6ffffff4ff6f4fffff4ffffffbffff9aff3f2ffffff0g11/affaff2ff3fefffafa",
  "8ffafa2ff2f4"]

/-- Packed bitset 41 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask41 : Nat := sunMask% [
  "ffffffefffff8fffdfffffffefffffeg51/dfefffffbg17/ag17/6ffee7g12/effffefffffffffeefdffff",
  "5fffff5g27/ecfdg11/efffeeffffffdffeff7g16/7g47/7g11/7g16/dg18/7g18/6ffeg14/3ffbffaffae",
  "efffffefffefffffefefffffbfffffbfffbg14/effeg12/ebffffff3fffff2ffefag24/3fffffbffffffff",
  "fefdfffffffffdg29/cfffffefffffffbfffeg28/7g89/7fffff7g26/dffeedaffffebg14/eeg10/efffff",
  "ffbffffffeffbfag12/efffffaffafffffffbfffff8afffffdffefcg39/7fdfff7g23/7g29/7g19/5fffff",
  "f7ff7ffffffffbfffffbfffffbffbg29/bg41/7ffbffffffff7ffbffbfbbffffbffffffbfffffefffffeg3",
  "5/effbfbg18/efffffbffffbffffffeffag11/efeg18/7g20/6fffff6fe6g16/eg12/effeg11/7fffff7fe",
  "7ffffffff6fefffbfe3g17/2ffbg12/eg11/ddffffffbfffdg13/7fffffdfffcfaffaeg12/5ffffffaffff",
  "faffeffffffffaffeg11/efffffef7fff6fffffefffffedg13/eg21/dg10/7fbffffff6ffeff2ff6f3g11/",
  "bffffffbffffbg35/bbg40/bg12/bfffffeffefe3ff3g14/6ff6feaffffefffffcfffffdg12/bffbdffff3",
  "ffffffff6ffeffffffffbffag11/3fd7ff2ffffffffaffbff6ff3e7g42/effffefffffbg12/6g17/effbea",
  "ffffff7ff7ff3ff7fafffffa7fffe3ffffffeffffb6ffff6efffeeg16/d6eg23/4fffcfdfffdg11/eg11/e",
  "f5ffffag125/bfffffbfffefffffffbfff6f7fffffffff6g11/6fffffffbg39/7fbfff6f7fffffffff7f7g",
  "120/bfffff3ff7f7g12/bg20/7f5g30/dfffffdfffffbg14/7f75ff7g23/effffffff6ff6ffeffffffffeg",
  "14/eg14/3ffffffff7g17/effbg14/6ff6ffffffff7fffffdffffdfffffefffefeg23/57g16/eg12/dffef",
  "ffffefffff7fffffff5dffefffffffcg123/afag17/bfffffffffbfeffffecfff7fdfffffcg15/3fffffff",
  "feffecfffffdffffeg23/6g11/2ffcffeffaffffffffeg14/dff6fffff6ffbg11/eff7ffffffffcffeffff",
  "ffffeffffffff3fffff3ffcff6ff8ff6ffffffff7fffffafffdfffffff3g27/dfafffffffffdfeg11/efff",
  "efffffcfbfffefefffeg25/effbfffffbg23/7feg11/6fffff7fffffffff7g20/affbg13/7fff7g14/6fff",
  "ffffffefffffff6ff7f6efffe6fff7g11/7f7fffffeg24/effeefffffffeff7fffff6f7g132/"]

/-- Packed bitset 42 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask42 : Nat := sunMask% [
  "g16/dg65/dg37/7fffff7fffe7ffffff7ffff67ffffeg11/75fffddffffd5g28/cfdg11/7fffeeffffffdg",
  "22/7g11/7g17/7g11/7fffff7g47/7g18/7g17/7g17/dfffdfffffdg55/5fffff9ffffcg256/effffffdg4",
  "7/ag35/8g11/cg10/eg12/5g17/6ffffcg24/eg22/efffffeeg17/d7fffff7fffffbfffff7g11/bg47/7g4",
  "1/bffffbbffffbg22/eg36/bg22/efbg10/bffffeg36/eg41/eg35/eg11/eg11/7g29/cg11/dg53/5g12/7",
  "g11/bg33/dfffffdg35/dfbg17/7fffffbg16/bg34/dg41/dg18/9g12/7g23/7g39/dg13/3g11/bg17/7g1",
  "1/3fffff7fffe7g47/eg18/3fffeg13/7fffeeffffff7fffffbffffafffff2ffffe3dfffff7ffff97ffff6",
  "g22/d4g24/5fffcfdfffdg11/eg13/dffff8g120/7ffff3g12/7ffff2fffff6fffff7fffff6g12/7ffffeg",
  "40/effffff6g11/bg120/3fffff3ffff7g29/dg23/dg12/9fffffdfffffbg16/75g65/7g23/7g47/7g16/c",
  "fffffefffff7g18/7g10/dfffff6g35/5dg136/ag17/dg11/efffffcfffffdfffffcg17/bffffffbfffeg3",
  "7/bg11/dg29/dfffffffffdg11/dg13/9fffdfffffdg19/dfffffbfffff7fffff7fffffbfffdf7fffff7g2",
  "1/eg17/dg13/bfffefffffcfbfffef7fffeg60/6g11/6fffffeg22/efffffffbg16/77fffeg13/7g17/7ff",
  "ff6ffffe6g52/efffffff7fffeffffff7ffffeffffffeffffff3ffff3dg17/bffff7g29/dfffffeffffff1",
  "g11/bfffffbffffefffffaffffffbffffe"]

/-- Packed bitset 43 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask43 : Nat := sunMask% [
  "g12/9g11/ddg16/ddg23/bg11/9g10/bg38/efeffffff7fffff5dfffcfffffffffeffddfffcg13/dfdg14/",
  "5dfcff5g11/7ffffefdffffdffefeg135/eg14/7fffff3ffafeg15/eg13/bfffbg14/7ffeg20/7ffffabff",
  "ffeg19/5f7g11/3fff5ffffdg18/dfffffff3g15/7f7ffffffff37f3fff5g59/7f7fffff5fffffffffbfdg",
  "17/dg15/7f7fff3g23/bfffafffbfffdfbfffffffdg37/bfbfag13/dfffffbfbfefffffffbfff8fffffbff",
  "fff8g11/efffffffdg13/7fffdf7fefff7g23/7feg27/7fefdfffffffffefffffdg12/bfffff7ff7ffffff",
  "ff3ff3g20/7g14/7g50/bffffbbbfffbfffffffffefffffefffffeg69/bfffbfffffbbffffbfffffefffff",
  "eg33/6fffff7g41/efffff7fefffffeg11/efffffffbg16/5ffffdg11/cg36/7bffff7dfefffffafeg11/d",
  "g24/bffefff5f4fffffcfff7f6fffffffffdfefffffcg33/dffffbffffff7f7fffdffff7ffcg19/bg17/dg",
  "17/dg12/bg68/3g14/5ff4g32/bff9fffff3ffffffff3g14/efffffffffdfbff5ff0g17/3feg18/3g20/7f",
  "efffffefffffbg12/37fffff7g10/7ff3feffffff7ff7g13/afffffadfffff7g10/cfffffeg17/cg24/5g1",
  "7/7ffffeg11/bdffffcg120/bffffbg12/73fffffff6fffffffff7f6g11/eff7g12/bf7g14/77f6g11/7ff",
  "f7feg13/bg120/bfffffbff7g11/dffdffffdg11/dfff7fdg17/dfbg10/9bffff57f7g15/3g31/eg53/bg1",
  "1/eg29/ag19/efffffffdf6ffddfffcf7f7fffffffdg12/7g16/eg12/75f6fffffefffffffff7fefddff6g",
  "133/ag13/5fag11/bfefdfefcfffefdfffefcg15/bfbffffffb5fefff5fffffffffeg24/bffffffffbg14/",
  "dffdfff7f3ffffffffdff7fffff5g11/dg14/dffdfff7g13/7fffffbffffffffbg36/7fffff7g23/dfffff",
  "bg17/7fffffbg35/bfbfffffbff73f3g31/efffffefbfffffbf3fffffffffbg10/bbfbfefffffffbfffb7f",
  "f7feg13/7fffeg15/7fefff7fef7f7g19/eg25/7f7fffffffeg17/efffffeffffffbffffadg11/dffffcg2",
  "3/cg11/9fff3fbffffff1g11/bffaff3ff3fefffafadffafabfffff"]

/-- Packed bitset 44 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask44 : Nat := sunMask% [
  "ffffffefffff8g11/cdffffeg11/ddg11/bg23/dg10/bg17/ag17/6bfaeg13/ebg13/eefdffffdfffdddff",
  "fffff9fdg14/5dfccfdg11/efffeff9fbffdffcff79fdfffffffbfffffbg15/7fbg22/dg35/dg12/bfffff",
  "bg18/6ffeg14/3ffbfb2ffaefffffeg10/efffffffbfffffbfffbg17/eg13/bffffff2fffff2ffbg21/bff",
  "fffdf2df3ffbffffffefdffffff5fedfbbg11/bf3g15/7feeffffeffb7f3eff7feg26/bg30/7f7fffffdff",
  "bbfffffbfdg17/dffffffffbffffff7f7fff3g11/7fdg12/efcffaedefffff99fff9fffffffffeeg10/eff",
  "bbfffbffffffeg18/dfffffbfafffffffbfbfff9afffff99fbf9g37/df7fdfff7g23/7g29/7fffdg15/dff",
  "ffff7ff7g14/bffbff3ffbg35/7g20/bg17/bg17/bbfffbg12/abffffeg35/eg20/effeg10/bfbfffbeffa",
  "ffabfbfbffffff7g10/dffffff5dfffdfffffff5fffff5f6fffdf5fd6g23/5g20/7fffffffd7ffdfffdf5f",
  "dffffff7bffffdffffdffffff4ffaddg19/dffdffffffff9ffdg13/7fffffddffcg14/bfffdffffff6ffbg",
  "14/bffeg11/eff77feeff5f6fffdfefffdfddg32/dffdfbfffeff7f7efffffff7ffcg19/bg47/bbg40/bff",
  "ffffbg11/effffffff3g14/6ff4ffeffffffdfeg23/9dffff3ffffffff7g24/dfbff7ff2ffffffffafffff",
  "67f3eg40/7ff6g10/bg12/77fffff7g10/effbebfffffffff3g13/b7fffebffffffeg15/eg17/ddeg11/eg",
  "11/5fffcfffffdg11/ebg10/cf5ffffdg125/bg13/bffff7ff6fbfffbfff7f6g11/efffbfffbfffffffbfb",
  "g29/3fbf7g11/3f3fbg120/bfffff3ff7g14/9bfffdg15/7fff7fffdg11/dg12/dfffffd7g17/3ffff5ff7",
  "g20/effeg14/eg35/effbg26/effbg14/effbffffffff7g10/dfffffffdfefdf7g17/dfffd7g30/5feffff",
  "fefffffffff7fffdfff6fffdfffdg151/7fffffdfeeffff6fff5f6dg16/3fffffffff5fecff5ffdfeffeeg",
  "19/e7f3ffbffffff7f3ffcffdffefffff8ffdfff7ffffffffefdff7fffff5dg13/eff7ffffffffdffddff7",
  "ffcfefffeffff3effffbffffffffaff3g18/dffffffffbg26/dffbfffffdffdffbg14/efffffcffbffefff",
  "ffeg25/ebfbfffffbfffbfffffffffbg29/bfbfffffbf3g20/abfbfffffffffbfffbfff7ffffffffefffff",
  "67g16/7ff7ffe7feeff7f6g45/7feefffffefe7ffeff7feg20/bffbfbdffffdffffff9ffbfbg12/dff7fdf",
  "ffffdg15/bffffffff5g11/bffbffbffbfffffbfb9ffbff3ffbff"]

/-- Packed bitset 45 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask45 : Nat := sunMask% [
  "1f2ff23f2ff0ff1ff41f1ff89f0ff23f2ff45f2ff91f0ff65f4ff23faff89faff81f2ff11f3ff81f8ff01f",
  "2ff01f2ff67f7ff05f8ffa3f2ffa3f3ff0ff2f823f2fa0ff2fc51f1ff09f0fcffffff41f2fdc1fff8e5f4f",
  "ca3f2faf9f8f891f0f8ffffff41fff811fff901f2f827f3fa01f8f901f4f891f1fffff7f93ffffb5ff5fdf",
  "ff5ff1ff5fd3ffffb5ff7fd9ff5f97ff7fd3ff7fb9ffdfbfff5ff1ff7f91ffdf91ff5f97ff7fd3ff7fb1ff",
  "dfb9ffdf9ffffff07f2f927f2fag12/1df1fd2ff2fa4ff2ffb5f3f965f4fc27f2facdfef885f0f805fff88",
  "5f8f80df0f8ffffff37fffb05f8f805f0fc8df1fc45feff23faff0ff8ff41f9ffffffff23fbfff5fbff8ff",
  "8fff5fcff33faff99f8ffa3fafff3faff01ffff33faff65faff27fbff01ffff01f8ff81f9ff13f7f9fffff",
  "f1ff5fdffffff1bf5fd7bf7fb57ffff97f5f977f5fd33fffbdbfdf99bfdf913f7f913fdf913fdf933f7fbf",
  "7f7fb33fffb33f7fbf3f5f9ffffffa3f6fa8ff0fcd9f9ff8bf0fcf7f6fec5f2fd91f4f8e5f4fca3f2fa89f",
  "8fc81f0f881fff8ffffff81fff8f1f2f8aff3fbc1fff8c5f4fd81f1f801f3f863fbfa1ff1ff4df5fffffff",
  "f67f7fec1f3fca3f3faedfdffffffff8ff9f9f1f1f801f3f801f9f8aff9f811f3f827f3fe01fff801fffa9",
  "1f1f903f2f823f6fa1ff0fc43f1ff0bf0fc23f2fafbfafc87f8f8effcfc2ff2facffffc83f4f81ffbf903f",
  "8ff87f0f883f2f8fff3fa43f8fcf3f0f8f7f5fcffffff33f2faffffff41f3ff89f8fc23f2fa41f2fc83f0f",
  "86ff4fc23f2fa89f9f8c5f4fcf1fff8ffffff23f2fa4df6fc2ffffaa9f8f801f0fa89f9f8aff2fee7f6fee",
  "ff4fdffffff9ff1fdffffffc1f2fce1f0f8edf4fce3fafa89f8f8ffffff81f2fb89f9feffffff87f2f8a7f",
  "3fa81faf891f9fb89f1f8f1f6f8f3f2fafffffff1fbfffff2fdfffffff3fffcf1f2f8f5fffcf3f2faf9faf",
  "8f1f2f8f1f2f8f1fafaf1f2f8f1f2f8f7f3faf1fbf9fffaf8f1f3f821f2fff3f2ff2ff2ffe1f1ff2bf0ff2",
  "3f2ff61f2fff1f0ff65f4ffabfaffa9f8ffe5ffff21f2ff3ff9fff1f0ff21f3ff27f7ff21f9ff65f4g14/3",
  "ff7fb1ff1fd5ff5ff1ff1fd7ff7fbffffff9ff9f9fff5fd3ff3fbbffbfb9ff1ffffffff1ffbf95ff5f91ff",
  "ff9fffbfb3ff9f91ff1f9dffdfd09f2fff3f3ff0fffff45f1ff09f0ff23f2fff9faff81f0ff65f4ff23f2f",
  "f8bf8ff81f0ff01f3ff01f9ff01f0ff11f3ff2ff3ff01f8ff8ff4ff81f1ff01f2f863f2fa1ff0fcf1f1ff0",
  "9f0fc33f2ffffffff85f0ff65f4fc23f2fa89f8f889f8f801f2f889f8f889fcf891fff827f7fa45fffc01f",
  "0f8fffffff3f2f833f2fa0ff0fc41f1fffff4fca3fafaf1f2fcf1fff96dfcfc23fafac9f8f8c5f4fc81f2f",
  "80ff8f8f1f0f811f3f927f3faffffff29f0f9d5f5fcf5f6f9f7f6fafff4fffdfdfffff6fef7f6faf5f6fcf",
  "5f4f8fdf4fcfffffffffefef5f4f8fffffff7fefaf5f5f8f5f7f9f7f7faf5fcfaf5f4f8f5f7f833f2fafff",
  "ffffffafe73f7ff3ff2fe33f3fbf7f2feffffff77fefe33f2fafbfafab3fafa3bf2fe33fffa33f2fa33f2f",
  "a37f3fa37fefffffffff3f3fa03f2fcbbfbfb0ff0ff41f1ff09f0fc23f2fa41f2ff93f1f9edfdfd23f2fa8",
  "df8ff81f0fb89faf8ffffff41f0f8f3f2f8ffffff45fcfe19f1f989f9ff33f7fb2ff6fafff4ff4ff5ff89f",
  "efcffffff41f7ff81f6f865fffcffffff89fff891f4f811f6f801fef811f4faffffff67f7fe01fcf945f4f",
  "c81f5f889ffffabfaff8ff8ffcdfdffb9f9ffabfaffcffbff89f8ffedfcffaffaff8df8ff8bf8fff9faffd",
  "9f8ff89f8ff89faffffffff8dffff89f8ffcdfdff23f2fb27f2fafff2feebfbff2bf2fe23f2fa63f2fefff",
  "fff67f7fe67f7feffffffaff2faa3f2fa23fafa67f6fe67f6ffeffbfa23fafaa3f2fbb3fbfafff6fcfffaf",
  "efff0fcfff1fffff2fefff2fefff2fefff1fcfff6fcfff2fefffcfcfff0fcfff2fffffafcfff0fcfff2fcf",
  "ff3fefffcfcfff3fefffbfcf1f2fa23f2fa3ff3fd61f3ffa9fffd33f2fae1f2fcaff2fa65f6fc23fffaa9f",
  "ffcf1f2f821f6f825fafc31f3f921f3f827f3fa23fafa31f3f9ebfbf811f3f9abfbfa2ff3fe61fbff89fdf",
  "c23f3fac1f3fc81f1ff6ff5fdffffffcdfdfc85f1fa21f3f8cff9f801fff801f3f82ff3fa45fdfeffffff8",
  "1f1f8f5f6fcf3fffafff0fffffffff9f0fcf3f2faf3f2fcf1f0f8f7f4fcf3f6fafdf8fff1f8f8fff3f9f5f",
  "8f8f1f0f8f1f2fffffbfafffff8f1f1faf3f1f8ffffff23f2fafff0fd41f1fffdf0fd67f6feg12/65f4fc2",
  "3f2fa89f8f881f0f801faf801f8f8c9fff809f2f867f7fe45fcfc09f0f8ffffff8ffaf823f2fe1ff1fdf9f",
  "fff19f1fc23f2fa43f2fff1fff9edfffc23f2facdfcfc85f0ff41fff81ff9f941f0fff1f2f827fffa49f8f",
  "821f0ff8ff1f801f2fbabfafacffcfc51f5ff09f1feffffff4ff3fcd5f5fd65f4fcabfafa89fcf881f0f80",
  "1fff801f8f841f0f801f2ff27f3fa23fafa89f8f889f9ff"]

/-- Packed bitset 46 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask46 : Nat := sunMask% [
  "1f2ff23f2ff0ff1ff41f1ff09f0ff23f2ff41f2ff81f0ff65f4ff23f2ff89f8ff81f0ff11f3ff01f8ff01f",
  "0ff01f2ff67f7ff01f8ff23f2ffa3f3ff0ff2f823f2fa0ff0fc41f1ff09f0fcffffff41f2fd81fff865f4f",
  "c23f2faf9f8f881f0f8ffffff01fff811fff901f2f827f3fa01f8f901f0f891f1fffff7f93ff7fb1ff5fdf",
  "ff5ff1ff5fd3ffffb5ff7fd9ff5f97ff5fd3ff7fb9ffdf9dff5ff1ff7f91ffdf91ff5f95ff7fd3ff7fb1ff",
  "df99ffdf9ffffff05f2f927f2fag12/1df1fd27f2fa4ff2ff95f1f965f4fc27f2fa8df8f885f0f805fff80",
  "5f8f805f0f8ffffff37fffb05f8f805f0f885f1f845feff23faff0ff8ff41f9ffffffff23fbfff1fbff8ff",
  "8fff5fcff23faff89f8ffa3fafff1faff01ffff33faff01faff27fbff01ffff01f8ff81f9ff13f7f9fffff",
  "f1ff5fdffffff1bf5fd33f7fb53fffd93f5f977f5fd33fffb9bfdf99bfdf913f7f913fdf913f5f933f7fbf",
  "7f7fb33fffb33f7fbf3f5f9ffffffa3f2fa8ff0fcc9f9ff89f0fcf7f6fec1f2fd81f0f8e5f4fca3f2fa89f",
  "8f881f0f881fff8ffffff81fff8f1f2f8a7f3fb81fff8c5f4fd81f1f801f3f823f3fa1ff1ff45f5fffffff",
  "f67f7fe41f3fca3f3faedfdffffffff8ff9f9f1f1f801f3f801f9f88ff9f811f3f827f3fa01fff801fff89",
  "1f1f903f2f823f2fa0ff0fc43f1ff0bf0fc23f2fafbfafc83f0f8effcfc2ff2facffffc83f0f81ff3f903f",
  "8ff03f0f803f2f8f7f3fa03f8f8f3f0f8f7f5fcffffff23f2faffffff41f1ff89f8fc23f2fa41f2fc81f0f",
  "86ff4fc23f2fa89f9f8c5f4fcf1fff8ffffff23f2fa45f6fc2ff3fa89f8f801f0f889f9f8aff2fae7f6fec",
  "ff4fdffffff9ff1fdffffffc1f2fc81f0f8e5f4fca3f2fa89f8f8ffffff81f2f981f9f8ffffff81f2f8a7f",
  "3fa81f8f891f1f981f1f8f1f2f8f3f2fafffffff1f3fffff2fdfffffff1fffcf1f2f8f5fffcf3f2faf9faf",
  "8f1f2f8f1f2f8f1faf8f1f2f8f1f2f8f7f3faf1fbf9fff2f8f1f3f821f2fff3f2ff2ff0ff61f1ff29f0ff2",
  "3f2ff61f2fff1f0ff65f4ffabfaffa9f8ffe5ffff21f2ff3ff9fff1f0ff21f3ff27f3ff21f9ff65f4g14/3",
  "ff3fb1ff1fd5ff5ff1ff1fd3ff3fbffffff9ff1f9fff5fd3ff3fbbffbfb9ff1ffffffff1ff9f91ff1f91ff",
  "ff9fffbfb1ff9f91ff1f9dff5fd01f2fff3f3ff0fffff41f1ff09f0ff23f2fff9faff81f0ff65f4ff23f2f",
  "f89f8ff81f0ff01f3ff01f9ff01f0ff11f3ff27f3ff01f8ff0ff0ff81f1ff01f2f823f2fa0ff0fcf1f1ff0",
  "9f0fc23f2ffffffff81f0ff65f4fc23f2fa89f8f889f8f801f2f889f8f889f8f811fff827f3fa45fffc01f",
  "0f8fffffff1f2f823f2fa0ff0fc41f1fffff0fc23f2faf1f2fcf1fff965f4fc23f2fa89f8f8c5f4fc01f2f",
  "80ff8f8f1f0f811f3f927f3faffffff01f0f9d5f5fcf5f6f9f7f6fafff4fffdfdfffff6fef7f6faf5f6fcf",
  "5f4f8f5f4fcfffffffffefef5f4f8fffffff7fefaf5f5f8f5f7f9f7f7faf5fcf8f5f4f8f5f5f833f2fafff",
  "ffffffafe73f3ff3bf2fe33f3fb73f2feffffff77f6fe33f2fabbfafab3f2fa33f2fa33fffa33f2fa33f2f",
  "a37f3fa33fafffffffff3f3fa01f2f833f3fb0ff0ff41f1ff09f0fc23f2fa41f2ff91f1f9edfdfd23f2fa8",
  "9f8ff81f0f989faf8ffffff01f0f8f1f2f8ffffff45fcfc11f1f989f9ff33f7fb2ff6fafff4ff4ff5ff09f",
  "4fcffffff41f7ff81f4f865fffcffffff89fff881f4f801f6f801fcf811f4f8ffffff67f7fe01fcf945f4f",
  "c81f5f889ffffabfaff8ff8ffcdfdff99f9ffabfaffc9fbff89f8ffedfcffaffaff89f8ff89f8fff9faff9",
  "9f8ff89f8ff89faffffffff89ffff89f8ffcdfdff23f2fb23f2fafff2feebfbff2bf2fe23f2fa63f2fefff",
  "fff67f7fe67f7feffffffaff2fa23f2fa23fafa67f6fe67f6ffaffbfa23fafa23f2fbb3f3fafff2fcfffaf",
  "efff0fcfff1fffff2fefff2fefff2fefff1fcfff4fcfff2fefff8fcfff0fcfff2fffff8fcfff0fcfff2fcf",
  "ff3fefffcfcfff3fefff9fcf1f2f823f2fa3ff3fd61f3ff29fffd23f2fa61f2fcaff2f865f6fc23fffaa9f",
  "ff8f1f2f821f2f821faf831f3f921f3f827f3fa23fafa31f3f9a9fbf801f3f9abfbfa2ff3fe41f1ff89f9f",
  "c23f3fa41f3fc81f1ff6ff5fdffffffcdfdfc81f1f801f3f88ff9f801fff801f3f82ff3fa45fdfcffffff8",
  "1f1f8f5f6fcf3fffafff0fffffffff9f0fcf3f2faf1f2fcf1f0f8f5f4fcf3f2faf9f8fff1f0f8fff3f9f1f",
  "8f8f1f0f8f1f2fffffbfafffff8f1f1f8f1f1f8ffffff23f2fafff0fd41f1fff9f0fd67f6feg12/65f4fc2",
  "3f2fa89f8f881f0f801f2f801f8f889fff801f2f867f7fe45fcfc01f0f8ffffff8ffaf823f2fa1ff1fdf9f",
  "fff09f1fc23f2fa41f2fff1fff9edfffc23f2facdfcfc81f0ff01fff81ff9f901f0fff1f2f827fffa01f8f",
  "801f0ff8ff1f801f2f9abfafacffcfc51f1ff09f1fcffffff4ff3fcd5f5fd65f4fcabfafa89f8f881f0f80",
  "1fff801f8f801f0f801f2ff27f3fa23fafa89f8f881f1ff"]

/-- Packed bitset 47 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask47 : Nat := sunMask% [
  "cdffffaffaff8ff9ffeff1ffcff6ffeff2ffcdf6ffddf6fffffefffbfbffbbfbffabf3ffbbf3fff9fdffaf",
  "f2ffbffaffeff7ff8df8ffaff2fffbf3fffffffdfffag17/afdfffffffffefdfffffdfffcfdfffffffff9g",
  "41/9fffffcfdfffbfffffffb3ffffbdffdfffff5ff3ff7ff3g23/3ff7ffbg11/bff7fbffffff5ffdff7fff",
  "ffbff7fb9ffdfbbffffbg12/2ff2fbg12/3ff3ff2ff2ff4ff6g11/6fffff3fbfffff9aff3ffffffff9ffcf",
  "f2ff8ffffffffbffffbcff8f90ff0fd8ff1fdcdg17/1fbffffffffa7fbfffdffffdffffff5feffbbfeffdd",
  "ffffabfbfff3feffffffffb7faffe5faffa7fbffc1ffffaffag20/bffffdffffff9bfffd7ff7ff5ffffff7",
  "f7fff7f5fd3bfffbdbfdf9ffffff33fffb13fdff17fdff33f7fff7f7ffb3ffff3ff7fbf7f5fdffffffeffe",
  "ff8ff8fff9fbffdffdfdffffffcffefffffffffdfcffabfafbffffffeg18/dfffffbfaffffffffc9fff9ff",
  "fcfd99f9f9cdfffd67g10/6dg10/67f7ffcdf7fdf7f7g14/dffffffff7ff67f7ff77ffffefffff57f7ffe7",
  "f7ffe5fffd6fffffd7fdfdffffff7ff7ffbffbff7ff3ff3ff3ff3ffbg20/7ff7g11/7g14/bff3ffbff3g17",
  "/3g14/33f2fbffffff65f3ff8bfaff27f3ff4df6fdc7f6fffffffd7g18/3fffbffffff27f2ffedf6fdffff",
  "fba9fafb0ffffb89f9f9efffffeffffffffefdffffffdffffdffffffcdf6fde5f6fffff7ffeffefffffdfd",
  "ffffffe7f6ffddfdffffffffd7f6fdeff7ffc5fefdfffdfffdf5fdfdfffdf3f3g17/2fdg11/df5f6fdf5ff",
  "fffbf2fff9fbfdfffffff3f2fff3fefff5fffffff3fdf7f3fff3fffdfffffdfff3fdfffffff3ffffbffaff",
  "f7f7fffbfaff37f2ff7ff6fff7f6fffffeffbffag14/33faff3g11/bffffff7f7fff3fbff7ffeg14/bffff",
  "bbffffd7fffff3ffffd7g16/dg11/bbfffffbg11/3fffff7g16/bbfffff3g11/edfffffff3ffffffff7df1",
  "ff2bf8ff6ff2fffdfeffedfffffdf4ff6ff7ffbbf9ffabf3ff3bf3ff3bg10/7df7ffffffffa9f8ffbff6g1",
  "3/b6ff2fbfffffffff3ffffffff3ffaffffffffeff6fffffeff7ff7fffffbfbffffff7ff3fbbffeg14/aff",
  "ffbffffff7ff2fbg11/b3bfffbffffff69fffffffffdaffffffdfffdg11/daffffbffffffefffffabffff1",
  "ffffffdfffff9fffdaffffbg11/9dffffdg15/cg11/eg11/eg41/efffffdg17/cfffffdffffffffbffffbg",
  "12/73f7ff3fffffbffbfffff6fffffffff7fefffbfffbfbfbfbbbfbffbbf2ffffffff37f2fff3f2ffb7f3f",
  "bb7fefffffffff3f3fbg120/bfffff3ff7g11/5ff9bfffdffffffdffffffff7fffffffdffffffbbfffdbbf",
  "fff3ff7ff13ffff17f5g14/93fdfd5ff7fdffffffcdfffffbffffcffcfffffffff9f9ffefffffefffffcff",
  "ffffffeffeffaffddf9ffeffbfffbfaffd9fcg20/eg11/cdfdffffffff77f7fffffeg11/eff77f6ff7ff7g",
  "14/7ff7g17/7ffffffff77f7ff77f6fffffffff7fefffff6g13/dfffefffff8fffff3fffff2fffffafffff",
  "6fffff7fdfffffffff2fffffdfdfff3fffff3fffffefffff4fffff2fdfff3fffffdfdfff3fffffbfdfffff",
  "b27f2fbbffbfd75f3ffffffff77f2ffedf6fdeff6fff5f6fd6g14/3fb27f6fb35feff75f7ff65fffdg12/3",
  "ff3f9effbf99dffffabfbffefffff61ffff89fdff67f3ffcdffffcff7fffff5fffffffffdfdffaff3ffa3f",
  "3ffdffdff15fffff1ffffeff3g14/aff5fffdfffff7fffffff8fffffffff9f0fff7f2fffff6fffffefff7f",
  "ffffbf6fbfdfffffbfbfbfff3fbfffcfff7fffff1fbg17/1fbf3f1fbffffff23fafbfffbfff3f3fffffag2",
  "1/7f7fffbf2fbbbfbfffbf3fff3fafb77ffffefffff2bf2fffffffff7fffffff6ffffffffefffff67f6g14",
  "/7ff7ff67f6ffeff6fff7g10/effeg14/77g10/67f6fff7ffffe7ffffeffeffffffffeff7ff9ffffbbffbf",
  "bdffdfd7ffdff9ff9g14/dff7fdfffffdffffff9ffdf9bff3fb3ffffb1ffffffff1ff1ff3ffbff3fbfffbf",
  "b9ff9f9bff9ff"]

/-- Packed bitset 48 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask48 : Nat := sunMask% [
  "cdffffaff2ff8ff9ffeff1ffcff6ffeff2ffcdf6ffddf6fffffefffbfbffbbfbffabf3ffbbf3fff9fdffaf",
  "f2ffbffaffeff7ff8df8ffaff2fffbf3fffffffdfffag17/afdfffffffffefdfffffdfffcfdfffffffff9g",
  "41/9fffffcfdfffbfffffffb3ffffbdffdfffff5ff3ff7ff3g23/3ff7ffbg11/3ff7fbffffff5ffdff7fff",
  "ffbff7fb9ffdfbbffffbg12/2ff2fbg12/3ff3ff2ff2ff4ff6g11/6fffff3fbfffff9aff3ffffffff9ffcf",
  "f2ff8ffffffffbffffbcff8f90ff0fd8ff1fdcdg17/1fbffffffffa7fbfffdffffdffffff5feffbbfeffdd",
  "ffffabfbfff3feffffffffb7faffe5faffa7fbffc1ffffaffag20/bffffdffffff9bfffd7ff7ff5ffffff7",
  "f7fff7f5fd3bfffbdbfdf9ffffff33fffb13fdff17fdff33f7fff7f7ffb3ffff3ff7fbf7f5fdffffffeffe",
  "ff8ff8fff9fbffdffdfdffffffcffefffffffffdfcffabfafbffffffeg18/dfffffbfaffffffffc9fff9ff",
  "fcfd99f9f9cdfffd67g10/6dg10/67f7ffcdf7fdf7f7g14/dffffffff7ff67f7ff77ffffefffff57f7ffe7",
  "f7ffe5fffd6fffffd7fdfdffffff7ff7ffbffbff7ff3ff3ff3ff3ffbg20/7ff7g11/7g14/bff3ffbff3g17",
  "/3g14/33f2fbffffff65f3ff8bfaff27f3ff4df6fdc7f6fffffffd7g18/3fffbffffff27f2ff6df6fdffff",
  "fba9fafb0ffffb89f9f9efffffeffffffffefdffffffdffffdffffffcdf6fde5f6fffff7ffeffefffffdfd",
  "ffffffe7f6ffddfdffffffffd7f6fdeff7ffc5fefdfffdfffdf5fdfdfffdf3f3g17/2fdg11/df5f6fdf5ff",
  "fffbf2fff9fbfdfffffff3f2fff3fefff5fffffff3fdf7f3fff3fffdfffffdfff3fdfffffff3ffffbffaff",
  "f7f7fffbf2ff37f2ff7ff6fff7f6fffffeffbffag14/33faff3g11/bffffff7f7fff3fbff7ffeg14/bffff",
  "bbffffd7fffff3ffffd7g16/dg11/bbfffffbg11/3fffff7g16/bbfffff3g11/edfffffff3ffffffff7df1",
  "ff2bf8ff6ff2fffdfeffedfffffdf4ff6ff7ffbbf9ffabf3ff3bf3ff3bg10/7df7ffffffffa9f8ffbff6g1",
  "3/b6ff2fbfffffffff3ffffffff3ffaffffffffeff6fffffeff7ff7fffffbfbffffff7ff3fbbffeg14/aff",
  "ffbffffff7ff2fbg11/b3bfffbffffff69fffffffffdaffffffdfffdg11/daffffbffffffefffffabffff1",
  "ffffffdfffff9fffdaffffbg11/9dffffdg15/cg11/eg11/eg41/efffffdg17/cfffffdffffffffbffffbg",
  "12/73f7ff3fffffbffbfffff6fffffffff7fefffbfffbfbfbfbbbfbff3bf2ffffffff37f2fff3f2ffb7f3f",
  "bb7fefffffffff3f3fbg120/bfffff3ff7g11/5ff9bfffdffffffdffffffff7fff7fffdffffffbbfffdbbf",
  "fff37f7ff13ffff17f5g14/93fdfd5ff7fdffffffcdfffffbffffcffcfffffffff9f9ffefffffefffffcff",
  "ffffffeffeffaffddf9ffeffbfffbfaffd9fcg20/eg11/cdfdffffffff77f7fffffeg11/eff77f6ff7ff7g",
  "14/7ff7g17/7ffffffff77f7ff77f6fffffffff7fefffff6g13/dfffefffff8fffff3fffff2fffffafffff",
  "6fffff7fdfffffffff2fffffdfdfff3fffff3fffffefffff4fffff2fdfff3fffffdfdfff3fffffbfdfffff",
  "b27f2fbbffbfd75f3ffffffff77f2ffedf6fdeff6fff5f6fd6g14/3fb27f6fb35feff75f7ff65fffdg12/3",
  "ff3f9effbf99dffffabfbffefffff61ffff89fdff67f3ffcdffffcff7fffff5fffffffffdfdffaff3ff23f",
  "3ffdffdff15fffff1ffffeff3g14/aff5fffdfffff7fffffff8fffffffff9f0fff7f2fffff6fffffefff7f",
  "ffffbf6fbfdfffffbfbfbfff3fbfffcfff7fffff1fbg17/1fbf3f1fbffffff23f2fbfffbfff3f3fffffag2",
  "1/7f7fffbf2fbbbfbfffbf3fff3fafb77ffffefffff2bf2fffffffff7fffffff6ffffffffefffff67f6g14",
  "/7ff7ff67f6ff6ff6fff7g10/effeg14/77g10/67f6fff7ffffe7ffffeffeffffffffeff7ff9ffffbbffbf",
  "bdffdfd7ff5ff9ff9g14/dff7fdfffffdffffff9ffdf9bff3fb3ffffb1ffffffff1ff1ff3ffbff3fbfffbf",
  "b9ff9f9bff9ff"]

/-- Packed bitset 49 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask49 : Nat := sunMask% [
  "efffffafffff8fffffefffffcfffffeffffffdffffddg11/bg10/ebg11/9g10/bg17/ag20/ag29/effffff",
  "fdfffffdfffffffffbg41/bfffffefffffbfffffffb7ffffbdg11/7ff7ff7g23/7ff7g26/5g14/7fbfffff",
  "bg18/6ffafbg18/6ffag17/eg13/bfffbg14/7ffag13/bfffafb7fffffeffbg21/bfbg20/dffffffdfeffb",
  "bfffffdg25/afffffeffeg35/bg12/bg17/7f7fff7f5ffbbfffffffdg17/dffffffffbbfffff7f7fff3fff",
  "fbffffff7f5g14/cffafffffbg17/efffffffffdfeffabfafbffffffeg24/bfafffffffffdfff9fffeff99",
  "fbf9fffffff7g29/df7fff7f7g23/7g27/7f7fff5g11/7g10/7ff7ffbffbffffffffbffbff3ffbg35/7g14",
  "/bffbffbg20/bg14/33fffbffffffeffbffafffff27fbfffffefff7g10/7g29/3ffaffeg10/bfbfffbefff",
  "ffabfbfbefffffeg10/dffffffdg12/df7fff5f6fffff7ffeffefffffdfdg12/dg20/7fffdfffdfffdfffd",
  "f5fdg27/6g21/5fffffff6fffdg19/eg15/7fffff7g15/dfffffffbffffbffefffffffffbfeff77fefffff",
  "6fffffefffffeffbffeg32/bffffff7f7ffffffff7ffeg14/bffffbfffffdffffff7fffff7g16/dg11/bbg",
  "17/3g22/bffffff3g137/eg58/bg12/bg17/affffbfffffffffbg13/b3ffffbg18/ag22/daffffbffffffe",
  "g11/1g17/bffffbg12/dffffdg144/3g14/6fffffffff7fefffbfffffbfbfffbfbg14/3ffafffffffff7f3",
  "fff7g11/3f3g122/bfffff7ff7g14/9bg19/7fffffffdfffffffbfffdg12/9bffff1g18/3fdfd5ff7g20/e",
  "ffeg11/bffeg23/effaffffffffeffbg44/eg11/7g23/77fffffff7g14/7ff7g26/7ffffffffefffffffff",
  "7fffffffeg159/7fffffffefffff6fff5f6g17/3fffffffffdfeffffffffeg23/effbffbfffffabfbffeff",
  "fffefffff89fdfff7fffffdffffdff7fffff5g26/dg12/bfffffff3g14/aff7g27/bfffff7g17/7fffffbf",
  "ffffdfffffbg58/63fbfffffbfffbfbg27/7g17/bf3g20/abfbg17/7ffffffffefffff67f6g17/7ffe7fef",
  "ffff6g17/eg26/7ffeffffffffe7fffffffeg14/bffffbbffbfbdffffdffffff9ff9g14/dff7fdfffffdff",
  "ffffbffff9fff3fbffffff1ffffffffbffbffbffbffbfffffbfb9ffbffbff9ff"]

/-- Packed bitset 50 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask50 : Nat := sunMask% [
  "fffffffffaff9ffdfffff1ffdff6fffff2fffff6ffddf6fffffefffffbffbffbfffbf3fffffffff9fdffff",
  "f7ffbffafffff7fffff8fffff3g17/eg19/dfffffffffefffffffdg15/dg41/dg26/dffdfffff5ff7fffff",
  "bg23/3ff7ffbg23/5ffdffffffffbff7fffffffbfffffbg12/bffafbg18/3ffag17/efffffbfbfffffbfff",
  "bffffffffbffffffffeg17/8f95ffdff9ff9fdg19/5g13/bfffdffffdffffff5feffbffeffddfffffbfbg1",
  "5/7feg15/5fffffffbg41/7fffffffff7f7fff7fdg11/dg17/dfffffffffbfffff7f7fff3g13/dg14/dff9",
  "fffdfbffdffdg21/dfdfffffbg27/dfffffbfbfffffffff9g10/dffbg21/dg11/7f7fffdf7fff7f7g23/7f",
  "ffffffff7g17/7f7fff5fffdg11/dg12/bffbff7ff7ffffffff3ffbg20/7ff7g11/7g20/bffbg32/bbfbfb",
  "fffffffffbfffffeg11/eg63/bfffbfffffbbffbfbg17/dg19/dfffff5f7g11/eg21/dg13/efdfff7fff7f",
  "ffdfffdg15/bg19/efdg11/dfffffffdfffffffag21/bfefffdfffffffbfdg11/dfffffffffbfdfffffffb",
  "ffffbffefff7f7fffffeff37f6g11/efffffeffbffeg32/bffffff7f7fff7ffff7g17/bffffbfffffd7fff",
  "ff7ffffd7g28/bbg17/bfffff7g23/7g20/3g14/7ffcfffffefffdfeg20/bff9fffff3ffffffff3g24/df8",
  "fffff7g17/bfbg18/bg34/bg12/bg32/bfbg11/bbffffbffffff7g10/dbg22/dg24/3g16/dbg16/bdffffd",
  "g120/bg18/bg19/eg11/efffffffffbfbfffbfbg17/eg11/bfffffeg11/bg131/7g11/dffdffffdg15/7ff",
  "fffffdg11/dg12/dfffff57f5g15/7fdfdg24/dffdfffffffffdfdg14/dffffffffefffffag11/bfffffff",
  "fddfcg45/7f7g21/7f6fffff7g14/7ff7g26/77f7fffffefffffffff7fefffff7g17/efffff8fffff7ffff",
  "f6fffffafffff6fffff7fdfffffffffafffffdfdfff3g11/efffff4fffffafdfff3fffffdfdfff3fffffbf",
  "dg21/bg11/afffdfefffffefff5feg17/bffffffffb5fefff5g31/bffbfffffbbfbffffffff73ffffdffdf",
  "f77f3ffffffffdff7fffffdg11/dfffffbg11/dfff7g13/7g14/bg36/7g17/7fffffffffbfdfffffbg23/b",
  "g21/bfffffbfffffff7g11/7f7g27/7fffffff7g11/7fffffffff7g31/7g15/7f7g17/7fffff7fffff7g45",
  "/7f7g32/bfffffbffbg14/dg35/9ffffdfff3ffffffff1g11/9ffbffbff3fffffbffdffbffbffbff"]

/-- Packed bitset 51 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask51 : Nat := sunMask% [
  "f3fffff3ffff9ffffff1ffffddfffff7ffffdffffff5fffff7ffffbfffffbbfffffbg11/1fffff7ffffb3g",
  "11/7fffff3ffffbfffff7ffffefffffeffffff7fffff5dfffeffffff5ffffff5fffef7g11/dfffeg12/55f",
  "fff5dg10/77fffef5ffffd5ffffdg17/dg11/5fffff3ffffbdg17/3fffffbg16/bffffff5fffff7fffff3g",
  "10/bg23/eg12/dffffdffffffdg28/dg12/dg10/eg17/cdfffffdffffcffffffb3g11/5g17/5g11/5ffffb",
  "ffffff9fffffbfffff7ffffd5fffff7fffff7fffff7fffff1ffffdg35/5ffffd7ffffb77g11/7ffff7ffff",
  "fdg12/7fffbdbffff57fffdfbfffbf7fffff3fffb73fffbg12/b3ffffbffffff9g17/7g11/5ffffbfffffb",
  "9g23/5fffff3g11/1fffff5ffffbffffff7g17/dg11/7fffff7fffff7fffffdg15/dfffffff7fffff5g11/",
  "7g11/5fffdf5fffffffffd3ffffeffffffbffffe7fffff7ffffe3g10/efffffeffffff3ffffefffffeg12/",
  "7g10/efffffeg11/efffffefffffeffffffbbfffbfffffffdffffdffffdffffffd9fffdg11/dg23/bg12/d",
  "ffffdbffffff9fff9d9fffb9ffff9fffffeg31/dfffcf5fffcfdfffdfffffefdfffcg13/dg11/7ffffffff",
  "fef7fffcf5fffffffffefbfffafbg11/bfffffffffdg13/dfffdfdfffdfffffeg17/af9fffffdfffcfbfff",
  "9g11/9fffffbfffff9fffffff7g11/3ffff7fffff37g11/7g10/bfffffbg17/3g11/bbffff37fffff3ffff",
  "7g17/bffffbbffffd7fffff7ffffd7g23/7fffffbg17/bfffff7ffffdfffffbg12/7g11/7ffffff3g11/df",
  "fff5dffff3g18/dg10/9ffffffbfffff7ffff13g10/13ffffbffffff5ffffdg22/afffffeg12/bg28/efff",
  "ffag11/bg11/eg11/efffffeg270/73ffff7ffffeg11/eg17/efbfffefbg16/77fffff3fffef7fffef7g35",
  "/7g17/7fffff7g59/7g16/77g22/dffffdffffff57fffffffffdfffffdffffffdffffdfffffff7ffff57ff",
  "ff57g17/7fffdg12/bfffffbg18/dffffbfffffdg17/bg23/ddffffddffff9g29/bbfffbf7fffafffffefb",
  "fffffffffef7ffff7g12/7g27/affffff77fffe77g11/3fffbf3fffbfffffeg11/efffffcg11/eg11/efff",
  "ffcg11/efffffcg23/cfffffefffffefffffdfffffefffffcf3fffff3ffffbg17/bffffff9g11/7g17/bg1",
  "0/b5fffff5fffff3g29/7fffffbfffafffffef3fffffdfffcf7fffbf1fffcg11/dfffffffdfffcfffffff7",
  "fffbfffffff5fffcf3fff9fffffefffffeg11/8f7g29/7fffff3fffdfffffdf7g17/bfffffffffbg11/df3",
  "g17/9fffbfffff9fffffff7g10/75fffffdfffdg19/5fffd7ffffeddfffdfffffff7fffe75g10/5g12/dff",
  "fc5dfffeg17/eg17/efffffbf3fffff7g21/efffffff7fffafffffff7g17/bfffbf3fffffffffa3fffffbf",
  "fffeffffff7fffff5g35/bffffcg11/e1g11/9fffff3ffffefffffedffffebfffff"]

/-- Packed bitset 52 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask52 : Nat := sunMask% [
  "fffffff3ffff9g11/ddfffff7g11/5g23/bg11/1fffff7ffffb7g11/7fffff7g15/efffffeffffff7fffff",
  "5ffffeg17/eg30/5fffff5g11/7ffffeffffffdg35/7fffffbg23/7fffffbg16/bffffff7fffff7fffffbg",
  "10/bg23/eg95/cg11/effffffbbg11/5g17/5g23/9g23/7fffff7g11/5ffffdg88/bfbg11/bfffff7fffff",
  "3fffbf7fffbg25/dg41/9g23/dfffffbg11/9fffffdg29/dg11/7fffff7fffff7g29/7fffff5g11/7g11/d",
  "fffdg11/dfffffeffffffbffffe7g10/e3g16/effffff7ffffeg18/7g16/eg11/eg18/bbfffbg91/bfffbf",
  "ffffbbffffbfffffeg35/cfffffcg17/dg35/efffffcg11/efffffefbg21/dg23/dfffffeg17/efbfffffd",
  "fffffffffdg11/dg31/7g10/37g46/3g11/bffffff7fffff7ffff7g17/bffffbfffffdg11/dg30/bg17/bg",
  "48/bg16/5g35/9ffffffbg10/1bg10/5fffffbffffffdffffdg22/ag18/bg34/bg11/bg23/eg277/bg47/b",
  "g196/dffffdg23/dffffffdffffdg12/57ffff57g17/7fffdg37/dg52/ddg47/7fffefffffeg11/ef7g45/",
  "effffff77ffff77g11/7g15/eg29/eg17/cg11/efffffdg29/efffffefffffdfffffefffffcfffffff7g29",
  "/dg41/5fffff7fffff7g35/bg11/3g11/7fffff7g35/7g11/7fffff7g59/7fffff7fffdfffffdg19/bffff",
  "fffffbg13/bg17/dfffbfffff9fffffff7g10/77g39/eg13/7fffe77g10/7g17/7ffffeg17/eg17/efffff",
  "ff7g39/afffffff7g17/bfffbf7fffffffffaffffffbffffeffffff7fffffdg35/bffffdg11/e1g11/9fff",
  "ff3ffffefffffedffffebfffff"]

/-- Packed bitset 53 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask53 : Nat := sunMask% [
  "fffffff3ffff9g11/ddfffff7ffffdffffff5g23/bg11/3g34/bfffff7ffffefffffeg12/5dfffeffffff5",
  "ffffff5fffeg30/77ffff5g11/7g11/ddg64/7g22/bg53/eg12/dffffdg59/eg29/effffffbbg11/5g58/d",
  "5g17/7g10/dg88/bfbfffffffffdg19/7g17/bg11/dg89/dg11/7g29/7g11/7g29/7fffff5g39/d7ffffef",
  "fffffbffffeg11/e3g23/7g34/eg29/eg37/bg58/bg17/bffffbfffffeg35/cf5fffcfffffdg25/dg29/5f",
  "ffffffffefffffefbg21/dg13/dfffdfffffdfffffeg17/ef9fffffffffcg49/3ffff7fffff37g11/7g34/",
  "3g18/7g10/7g17/bffffbg17/dg48/bg10/dg30/7ffffffbg16/5g42/bfffff7ffff13g16/bg11/dg22/af",
  "ffffeg12/bg28/eg17/bg11/eg11/eg277/bfffffffffeg37/bg172/77g22/dffffdffffffd7g15/dg24/5",
  "7ffff5g60/dg10/dg41/ddffffdg42/7fffafffffefbfffffffffef7ffff7g40/affffff7g34/eg29/eg11",
  "/efffffcg11/eg41/eg11/efffffcfffffff7g59/bg11/5g51/efffffef7fffffffffef7fffff7fffcg31/",
  "7fffbg11/cg11/eg59/dfffffdg41/dg19/dfffffffffdfffffff7g11/7g39/eg13/7fffe77g28/7ffffeg",
  "17/eg17/efffffff3g39/ag31/7fffffffffag24/5g52/e1g17/bffffeg12/bfffff"]

/-- Packed bitset 54 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask54 : Nat := sunMask% [
  "ffbfab2f3f232f3f23eabfaf2fffaf623f33fa3f2f66fff722ffa3f33ff3f7ff7fa23f63233f232b3f3bff",
  "ffff23ff2fa67f2bff3f73afbf2f22ff63ffffff0f00012f3223733f3f23f22f2a6a23ff120f4ec6f502f0",
  "0f2222f39191f9800801f0f0110a000fffffff23223f84002d9f11530fa00f01ff31ffef894f00016f322f",
  "6f232f6ff22f6f2a23ff1fff4fc4f56fff036f22f7fffb3bef0001cf00014f00f9ffffff6f6f2fcf4429cf",
  "00f16ff00fcff8a98dcf890f0c81fffa27f3fb3f22fa2f222a23f81a1f66eef700f803ffffff9199198008",
  "0fffffff080d29ffffff272a2f840c298f18510f8c0f8cf8ad9d8f8fdfcecffffffffabbaf98fag10/9a8f",
  "dfceff9dfa8fbabeg14/988a8f9f8a8g13/dcfeefdf8adfffcecfffffffbfffef1f904f3fb66f7fbf6ff8f",
  "8cf3aba6ff8925f54d4ff98f8cf32b2ffd991ffb490ff5090ff19915fffffff33f26fd4b06f9f905f3fb26",
  "ff0f0efffffff8f88c9afbafbeaabefffffffeaaaebfe9adfdcccff88f8fbaaaafbffffffcccccdffffff8",
  "888dbffffffabaaef8ca8e98f88f9afaaef88f8e98d8f8f4f008f2ff22f622f2fffffff22fa2ff8f20f44c",
  "4ff80f10faaaaffdfb5ff80008f000f0faa222fffffff33222ff4802f8f10ff0f800f11f13fffffff1ff59",
  "93fb3b37f33bf1ff1bf3fbbb3ff139f5fd5f5g12/9f9199ffffff1f11919f1999ffffffbf33bfffffff9ff",
  "1d11f91g14/3f373b2f332f62232faaffaf622b23fef66f66f6ff22f32b3333f3f3b33bg12/2a6f2bfffff",
  "f23322fffffffaf22f32ff22f2bf2238f8fd90f00916ff67762f33f14f01f222b33f8131f4cf4ff18f0172",
  "6f2f3919119ffffff000013caf899ffffff3f223ff500398f10f10f809f08f031cddfcdefdecd6f7667f67",
  "76f45f64ffffffffc564f44f6f544f64f66f6f7d5d75dc456554556454c564dffffff77777fc45f6dcf5f5",
  "7ffffff44f6659d8ff91f00053f3223776f6f33f26fbbaaabf91aff55c4f5bdf88b3322f3ffffff910f019",
  "98f891b0409ffffff37e22ff7222bffffff1f882f11f0218dbf891f1f892f3ffffa3f2f08ff0f2aff2bf81",
  "f0f5cfffdfcff0ffb3ffbdddf5dc81ffd0b1ff90a1f8fffffff2b3f2f9c1fa98f1f592fbf2f09ff2dadcf8",
  "9afbaabafbfafeeefefa8f8cfeaaaabffffffecccffa8f88beeeefff99999f898c9af8989baaafbg12/ac8",
  "8ffaf88ddafeacfa8f8a9ad8fc90f04092f3623ffffff20ff0f22aa7ffc120f44e5ff9cf8cb2222f3d1f5f",
  "bf2000100a0030808fdffffff2f2f6f840f29aff673ff800f55f4658d8f996f4555ffffff73333ffffffff",
  "22b33f8931f4fc5f500f313aafbfbf5ff5dd44575000111180119ffffff23233f8523398f09510fa11f5ff",
  "575ffafffff000fff322ffaabaff4f00ff22e2ff89acff5d5fff0f00fff22fff1911ff800fff00ffff8000",
  "ffffffff3232ff4002fff455fff810ff3f22ffd8fc9ff1f01ffffff66676f40f00f722b23fe76ef6ef6f74",
  "0f0f3f22ff3d19119c0080fc0f0054800a9ffffffff22ffe6262bcf0f5f4f8f0ff0f021bf8f89af88f9fff",
  "ffffbbbffaaf88faaaefbf8ba8fecccfdaff88baaeafbfd999fa98ffbe98889a8ff89ffffffabaaaffc88e",
  "9bf99dfaf89afa8f8af8f9f89cf4445g12/00f00f222a2ff8168f55d5ff00f00322f6f391911d8f000104f",
  "001080009g12/c4446d8f005f4fc44f00f021ad8f89ff2fa32ff2af7bf3ff08f08f2b2af3f8128feee7f71",
  "9f1932a22f399f1998830810804811d119dg12/cc44ed8f8cd9ffffff4cf4e5afffbf2ff23fff72fffaebb",
  "fbafabf337b3fff733ffff6ff32f23f2263ffb3f33ff2623f22633f2a66bfffffff37627fffffffef627f2",
  "feafffafabg133/2f333f62332f00f0ff22af2ffb120fc4c4ff00f00f2222ffffffff80000f00000f4c4f4",
  "fffffff23222fc5002f8f005f0f82ff12f0ffffffff0ff00f2f323f66232f00f00f232a3ff8fa8f44c4ff0",
  "2f10f2226ffffffff80000ff0000fc80f1fffffff232a2f84802fcf455f8f800f0ff02fcf8f8d9f3f13ff3",
  "623ffffff8af0ffa26a23faf21fc6c4f5c2fffbf2a6f39391998208019331118f002dg12/8ff8ad9f11d1a",
  "f800f8ff021afefab2f2a6b3f33f3ff232f2ff22f2f2a23ffffff6fe6ff2ffa63ffffffbfb33faf222bfff",
  "fff7ff77g13/af226bbf33f3ffa22f2ff623cfcfcd6f464f6f766777777fcff66f66fe67fe764f5ec6f54e",
  "f6e7e66ef7d7d75dc666455f57554e464dffffff777fffc64ffdcf4655g12/9d9ff99fdfb9bffbfbf3333f",
  "99f9bf333b33fb533f55d5f511f133bbbbfbb3fffb911131333333195f39ffffff33337f9519399f13719f",
  "99bf11f9f1"]

/-- Packed bitset 55 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask55 : Nat := sunMask% [
  "afbfab2f3f232f3f23eabfaf2fff2f223f23fa3f2f66fff722ff23f23ff3f7ff7fa23f23223f232a3f2bff",
  "ffff23ff2fa63f2bff3f732fbf2f22ff23ffffff0f00012f3223733f3f22f22f222a23ff120f44c4f500f0",
  "0f2222f39191f9800001f0f00108000fffffff23222f8400299f11510f800f00ff21cf8f894f00016f322f",
  "6f232f6ff22f6f2a23ff1fff4fc4f54fff036f22f3ffb33bcf00014f00014f00f9ffffff6f2f2fcf0029cf",
  "00f14ff00fcff8a98d8f890f0801fffa2373fb3f22fa2f222a23f81a0f66eef700f803ffffff9199198008",
  "0fffffff080809ffffff232a2f8408298f08510f880f88f8a99d8f8fdfcecffffffffaabaf98fag10/9a8f",
  "dfceff98fa8fbaaag14/988a8f9f8a8g13/dcfeef9f8adfdfcecfffffffbfbfef1f904f3fb26f7fbf6ff8f",
  "8cf32ba6ff8924f54d4ff98f8cf32b2ff9191ff9090ff1090ff19915fffffff33b26f94906f9f905f3fb26",
  "ff0f06fffffff8f88c9afbaebeaabefffffffaaaaebf89acfccccfd88f8fbaaaafbffffffcccccdffffff8",
  "888c9ffffffabaaef8c88e98f88d9afaaef88f8e98d8f8f0f000f2ff22f622f2fffffff22fa2ff8f20f44c",
  "4ff00f00faaaaff9f91ff80000f000f0f2a222fffffff23222ff4002f8f00ff0f800f11f13fffffff1ff19",
  "13f33b37f33bf1ff19f3f3bb3ff139f5fd5f5g12/9f9199ffffff1f11911f1199ffffff3f33bfffffff9ff",
  "1d11f91g14/3f33332f322362232faaffaf222a23fe766f66e6f722f2233333f3b3b33bg12/2a2f2bfffff",
  "f23222fffffffaf22732ff22f22f2238d8f990f00116f767762f33f00f01f222a33f8121f44f4ff00f0132",
  "2f2f3919119ffffff00001188f899ffffff2f223ff400398f00f10f801f00f031cddfcdcfdecd6f7667667",
  "76f44f64ffffffffc564f44d6f544f6476676f7d5d75dc456454456454c564dffffff77777fc45f6dcf5f5",
  "5ffffff44f6659d8ff91f00013f322377676f33f22fbbaaabf912ff55c4f599f88b3322f3ffffff910f019",
  "98f89190009ffffff33222fb7222bffffff1f800f11f0218d9f890f1f092f3ffb6a3f2f08ff0f2aff2bf81",
  "f0f4cdffdf8ff0bfa3ffbdddf5d881ff9081ff9081f0fffffff2b3f2f8c1f298f1f592fbf2f08ff29ad8f8",
  "9afaaabafbfabeeefefa8f88faaaaabffffffecccfda8f88beeeeffb99999f88889af8889aaaafbg12/ac8",
  "8ffaf88d9af888fa8f8a98d8f890f00012f3223ffffff00ff0f222a2ff8120f44c4ff88f88b2222f391f1f",
  "9f000010000010800f9ffffff2f2f2f840f29aff273ff800f44f4658d8f994f4555ffffff73333ffffffff",
  "22b33f8131f4fc5f500f113aafbfbd5df5dc44555000111080119ffffff23233f8401398f01510f811f4ff",
  "575ffafffff000fff322ffaabaff0f00ff22a2ff89a8ff5d5fff0f00fff22fff1911ff000fff00ffff8000",
  "ffffffff3222ff4002fff445fff800ff2f22fcd8f89ff0f01ffffff66676f40f00f622a23fe766f66e6f74",
  "0f0f3f22ff3d19119c0000f40f001480009ffffffff22ffe6222bcf0f5f4f8f0ff0f021ad8f89af88f9fff",
  "ffffbbbbfa8f88faaaafbf89a8fecccfdaff88baaaafbb9999fa88ff9a88889a8ff89ffffffabaaafac88a",
  "9bf99d9af888fa8f8af8d8f894f4445g12/00f00f222a2ff8120f55d5ff00f00322f2f39191198f000100f",
  "001080009g12/c4446d8f005f4fc44f00f0218d8f89ff2fa32ff2af7bf3bf08f08f2a2af3f8128f6ee6f71",
  "9f1932a22f399f199880081080081191199g12/cc44ed8f88d9ffffff4cf4e5afefbf2ff23fff72ffeaebb",
  "faafabf337b3fff723fffe6ff22f23f2262ffb3f33ff2623f22623f2a623fffffff23623fffffffaf627f2",
  "fe2fffafabg133/2f322f62232f00f0ff222f2ff8120f44c4ff00f00f2222ffffffff80000f00000f4c4f4",
  "fffffff23222f84002f8f005f0f80ff00f0ffffffff0ff00f2f322f62232f00f00f222a2ff8fa8f44c4ff0",
  "0f00f2222ffffffff80000ff0000f080f0fffffff23222f84002fcf445f0f800f0ff02f8f8f899f1f11af3",
  "223ffffff82f0ffa22a23faf20fc6c4f582fff3f222f39391198200019311118f0009g12/8ef8a99f11518",
  "f800f8ff021afafab2f22233f33f36f232f2ff22f2f2a23ffffff6fe6f72ff223ffffffbfb33baf2223fff",
  "fff7f777g13/af222bbf3373ffa22f2ff223cfcfcd4f464f6f766777777f4ff64f66fe67fe564f46c6f546",
  "f6476666f7d7d75dc646455757554e464dffffff77777fc64ffdcf4655g12/9d9fb99f9fb9bfbbbb73333f",
  "99f9bf333b33f9133f55d5f511f133bbbbfbb3bffb911131333333191f39ffffff33333f9511399f11719f",
  "99bf11f1f1"]

/-- Packed bitset 56 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask56 : Nat := sunMask% [
  "g144/a7ffff2efffffff6g11/6g10/bfffa7fefffff6ff3ffeg14/effeffbff7ff3fb7fff7g16/6f3affef",
  "bfff6ff3ffef7fffffffff4fd7ffffffff6fb6g11/affcfdcff7ffaffffffffefffffeff4fffff8ff6ffff",
  "feffag17/af7fffffffffaffbe3af7ff7fff7ffffff6fbf7ffffffbfbbffbffaffffffff3g17/b7ffffbff",
  "bff3fffffaffaffddg23/eg13/effdffffffdg25/efffffeg15/cfeffdffeg14/bg14/7ffffbffffffdffb",
  "fbfffffdfffffd7fffffdffbfb7g14/dfd7g14/bg11/bff7fffff7g26/eebg12/bfffffefffffffffcfaff",
  "febbg20/bffag10/aaffaefafdfffafdfffffffffaffbg11/bff7g14/7ffffffdf7ff7ff7fff5f5g14/b5f",
  "7ffffffffbg11/bffffff5fdffbff5ff3fffff3g32/dg10/5fffffd7fdg14/dg11/77g29/5fddfddg130/a",
  "ffdffffff6ff6ffffffff1ff1ff66abfffd57ff6ff6fffcf0ffe6f2g14/4f4g22/5f2fdfff1fd2fb2fffff",
  "2ffeddfffffffffeffefffeffffdg20/efdfcfeffeefeffffffffeffeffcffefdg18/ecfffdcg137/8dfff",
  "dg13/effffccfffffeg10/dffffdfcg11/dffffedg10/bg17/bdfffddg11/bffffffdfffdg13/efffffefc",
  "fffffbg11/efffefafffffefffdf9fffffbfffffbfdfffag23/8fdfffafffffbffaf9ffdffffff3ff6f7g1",
  "4/beffffffff4ff7fffcfcfffffffffdfffffffff72ff2g14/ag11/affff7ffffff7ff7ffcddffdg14/bg1",
  "0/7bbf7ffffffefdffdfdfff7affbfffffffff5fff7ff59ffbg11/affbfff7g12/bdg129/dg31/bfffff6f",
  "ffffffff4f0fff6fff7fdf9ffe5fefffff0fffffag14/e6f6ffcfffffcg13/cg17/bffffef8fffeaffffdf",
  "fffffcefffffcfffeeafffd99g10/c8g16/bafffcfcg11/9fffffaff9ffffdg18/cff8ff2ffafffff6ff5f",
  "f7fffff0f7aff6f7fff9ffffffff0ff0fdbg20/6fdffffff4ffcg32/8cffffaffffffdffffeffffffdffff",
  "2efff7bdfffffffff70g23/ecffff9g11/6fffffeg13/77fffeeffffeffff37g17/6f6ff7777ffbfffffff",
  "feffffffff7ffeffffffffbfeg24/eg136/bbffeeffffcef8ffeeafffffffffcfeefffcf8fffeaag11/bff",
  "ffecg26/dff9ffdffafffffag16/77ffffffffd5f3ffb7g13/7fff7f3g23/3g17/bfffff3ffdff7ffffd7f",
  "fbff3ffdffffdfffffffffef7ffffff8ffcffaefefffffefffffffdf6fffff6fff7bfffffb7ffffdffdfdb",
  "ffeg14/bffcfddffdf5affcffaffeffafefffffffff3f7bf7ffefffbfffff3ffbf7ffffffffe7fffffff7f",
  "fffffbffbffbff3g41/7ff6ff7ffefeg12/effffffffeff7ffeefefffff7ff7ff7f7fef7fffefeffffffff",
  "effeff7g23/e6fffffff7f7g12/df9ffdg14/bffffdf9ffffbbffff57ffffd7f5fdf3f7g13/7f3f7fff3ff",
  "7g14/bfffdf9ffdffff5dffbffffffff"]

/-- Packed bitset 57 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask57 : Nat := sunMask% [
  "g144/27ffff2efffffff6g11/6g10/bfffa7fefffff6ff3ffeg14/effeffbff7ff3fb7fff7g16/6f3affef",
  "bfff6ff3ff6f7fffffffff4fd7ffffffff6fb6g11/affcfdcff7ffaffffffffefffffeff4fffff8ff6ffff",
  "feffag17/af7fffffffffaff3e3af7ff7fff7ffffff6fbf7ffffffbfbbffbffaffffffff3g17/b7ffffbff",
  "bff3fffffaffaffddg23/eg13/effdffffffdg25/efffffeg15/cfeffdffeg14/bg14/7ffffbffffffdffb",
  "fbfffffdfffffd7fffffdffbfb7g14/dfd7g14/bg11/bff7fffff7g26/eebg12/bfffffefffffffffcfaff",
  "febbg20/bffag10/aaffaefafdfffafdfffffffffaffbg11/3ff7g14/7ffffffdf7ff7ff7fff5f5g14/b5f",
  "7ffffffffbg11/bffffff5fdffbff5ff3fffff3g32/dg10/5fffffd7fdg14/dg11/77g29/5fddfddg130/a",
  "ffdffffff6ff6ffffffff1ff1ff66abfffd57ff6ff6fffcf0ff66f2g14/4f4g22/5f2fdfff1fd2fb2fffff",
  "2ffeddfffffffffeffefffeffffdg20/efdfcfeffeefeffffffffeffeffcffefdg18/ecfffdcg137/8dfff",
  "dg13/effffccfffffeg10/dffffdfcg11/dffffedg10/bg17/bdfffddg11/bffffffdfffdg13/efffffefc",
  "fffffbg11/efffefafffffefffdf9fffffbfffffbfdfffag23/8fdfffafffffbffaf9ffdffffff3ff6f7g1",
  "4/beffffffff4ff7fffcfcfffffffffdfffffffff72ff2g14/ag11/affff7ffffff7ff7ffcddffdg14/bg1",
  "0/7bbf7ffffffefdffdfdfff7affbfffffffff5fff7ff59ffbg11/affbfff7g12/bdg129/dg31/bfffff6f",
  "ffffffff4f0fff6fff7fdf9ffe5fefffff0fffffag14/e6f6ffcfffffcg13/cg17/bffffef8fffeaffffdf",
  "fffffcefffffcfffeeafffd99g10/c8g16/bafffcfcg11/9fffffaff9ffffdg18/cff8ff2ffafffff6ff5f",
  "f7fffff0f7aff6f7fff9ffffffff0ff0fdbg20/6fdffffff4ffcg32/0cffffaffffffdffffeffffffdffff",
  "2efff7bdfffffffff70g23/ecffff9g11/6fffffeg13/77fffeeffffeffff37g17/6f6ff7777ffbfffffff",
  "feffffffff7ffeffffffffbfeg24/eg136/bbffeeffffcef8ffeeafffffffffcfeefffcf8fffeaag11/bff",
  "ffecg26/dff9ffdffafffffag16/77ffffffffd5f3ffb7g13/7fff7f3g23/3g17/bfffff3ffdff7ffffd7f",
  "fbff3ffdffffdfffffffffef7ffffff8ffcffaefefffffefffffffdf6fffff6fff7bfffffb7ffffdffdfdb",
  "ffeg14/bffcfddffdf5affcffaffeffafefffffffff3f7bf7ffefffbfffff3ffbf7ffffffffe7fffffff7f",
  "fffffbffbffbff3g41/7ff6ff7ffefeg12/effffffffeff7ffeefefffff7ff7ff7f7fef7fffefeffffffff",
  "effeff7g23/e6fffffff7f7g12/df9ffdg14/bffffdf9ffffbbffff57ffffd7f5fdf3f7g13/7f3f7fff3ff",
  "7g14/bfffdf9ffdffff5dffbffffffff"]

/-- Packed bitset 58 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask58 : Nat := sunMask% [
  "g144/a7g13/6g11/6g10/bfffa7fefffff6ff7ffeg14/effeffbff7ffbfb7g26/efffff6ff7g14/4ff7fff",
  "fffffeg14/affffddff7ffeffffffffefffffeff4ffffffff6ffffffffag19/7g24/7ffffff7fff7ffffff",
  "bfffffbg11/7g29/3fffffafffffdg48/dg25/eg23/effdffeg29/7g11/dg16/d7fffffdffbfbg18/7g14/",
  "bg11/bff7fffff7g57/dfbg29/eg14/affafdfffafdg12/bg11/bg24/df7g26/b7f7g27/7fdffbff5fffff",
  "fffbg43/5fffffdg17/dg11/77g29/7ffdg133/ag12/7ffffffff5ff1g14/6ff6fffff0ffe7g18/4g22/7f",
  "2fffff1ff6fb2fffff2ffedg22/dg20/efdg18/effeg26/edfffddg233/bg17/bffffffdfffdg21/cg17/e",
  "fffffafffffffffdfbfffffbfffffffdfffeg23/9fdfffaffffffffaf9ffdffffffbff7f7g24/4ff7fffdf",
  "cfffffffffdfffffffff7g30/effff7ffffff7ff7ffddg40/efdg22/5ffffff5dg14/affffff7g12/bg130",
  "/dg37/6fffffffff5f3fff7fff7fdfbfff5fefffff6g20/e7f6ffcfffffeg13/cg34/dffffffdg16/dddg1",
  "0/dg17/bffffdfdg11/bffffffffbg26/ag11/eff7ff7fffff2f7fffff7g15/6g23/6ffffffff7ffeg128/",
  "eg48/7f7fff77g12/effffffff7ffeffffffffbfeg24/eg136/bbffefffffcff8g14/cfeefffdf8ffffeg1",
  "2/bfffffcg26/dff9ffdffafffffag16/7fffffffffd5f3g17/7fff7f3g23/7g23/7ffdff7fffff7ffbff3",
  "ffdg16/7ffffffbg24/7fffff7fff7bffffff7g28/bfffffdffff7afffffafffffafefffffffffbf7bf7g2",
  "6/e7g20/bg44/7ff6fffffefeg21/eff7g11/7g26/effeg26/e7fffffff7g134/"]

/-- Packed bitset 59 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask59 : Nat := sunMask% [
  "g144/ag14/6g11/6g10/bfffa7fefffffeg20/efffffbfffffbff7fff7g16/efffffffbfff6ff3ffff7fff",
  "ffffff4fd7ffffffffeg14/affffffff7ffeffffffffefffffeff5ffffffff6ffffffffag19/7g12/bffff",
  "7ffffff7ffffff7fff7ffffffbfffffbg11/7g17/b7g10/3fffffafffffdg38/effdffffffdg25/eg26/df",
  "feg29/7ffffbffffffdffbfbg11/d7fffffdffbfbg33/bg11/bff7fffff7g26/efbg12/bfffffeffffffff",
  "fdfag29/eg10/affffffbfdfffafdg12/bg14/7g21/df7fffff7g20/bff7g20/bffffff7fdffbff5ffbfff",
  "ffbg50/7g59/7g136/affdfffffffff6ffffffff5ff1fff7fffffd5fff6ff6fffff2ffe7g18/4g24/3fdff",
  "f1fd6ff2fffff2fffddg42/efdg21/eg27/dfffdg162/eg71/bg24/dfffdg21/cg23/afffffffffdf9ffff",
  "fbfffffffdg27/9fdfffaffffffffaf9ffdg26/bfffffffff4ff7fffdfcfffffffffdfffffffff7g42/7ff",
  "7ffcdg18/bg10/7bg21/ag12/5ffffff5g15/affffff7g143/dg31/bfffff6fffffffff5f0fff7fff7fdf9",
  "fff5fefffffcg20/e7f7ffcfffffeg13/cg17/bffffff8ffffaffffdffffffcefffffdfffffffffdddg10/",
  "dcg16/bffffdg13/9ffffffff9ffffdg18/cff8ffaffbfffffeff7ff7fffff0f7effff7fff9g11/cfdg21/",
  "7fdffffff4ffeg32/efffffeg11/eg16/7g11/7g24/eg17/6fffffeg13/77ffffefffffffff77g19/6fff7",
  "7g21/7ffeg10/eg24/eg146/dff9ffeg11/cfeefffdfcffffag12/bffffecg26/dff9ffdffafffffag16/7",
  "7ffffffffddf3fff7g13/7fff7f3g47/3ffdff7ffffffffbff3ffdg14/effffffffbg14/efffffffff7fff",
  "ff7fff7bfffffb7fffffffdfffffeg14/bffdffdffdf7affdffag19/7bf7ffefffffffff3ffbf7ffffffff",
  "f7fffffff7ffffffbffbffbff3g41/7ff6fffffefeg12/effffffffeff7ffeffffffff7g26/effeg26/e7f",
  "ffffff7f7g12/df9ffdg21/9ffffbbffff57ffffd7f5fffbg17/3f7g27/9ffdffff5dffbffffffff"]

/-- Packed bitset 60 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask60 : Nat := sunMask% [
  "g159/6g11/7g10/bffffffefffff6g23/efffff7ffffb7g20/effaffefffffeff7ffef7fffffffffeff7ff",
  "ffffffefb6g11/ag11/affffffffefffffeff6ffffffffeg28/7g17/7g13/7fff7g60/eg44/eg59/efffff",
  "eg14/bg14/7g14/bfbg12/7g11/7g17/7g14/bg11/bff7fffff7g26/eg14/bfffffeg11/bfffffbg20/bff",
  "ag11/afffffafffffag14/bg38/7fffff7g20/bff7ffffffffbg18/7ffffbff7ffffffffbg50/7g59/7g13",
  "6/ag12/6g11/3fff7fbffff77fffff6fffff3fff7f2g16/7g24/6fffff3ffffb2fffff3g47/eg11/eg11/e",
  "fffffeg164/eg23/eg41/eg173/afbg29/beffffffffeff7g25/7eff6g14/ag26/7ffeg31/bg20/7g13/7f",
  "ff7ff7fffbg11/ag19/bg162/bfffff6fffffffff7f7fff7fffffffbffe7fefffff2fffffag14/e7f6ffef",
  "ffffeg13/eg24/affffag23/eag17/ag16/bag17/bffffffffbg23/efffffaffbg17/bg11/bffffffffaff",
  "3ffbg20/7ffffffffeg35/efffffeg11/eg11/eg17/eg23/eg17/efffffeg13/77g33/7fffff777g23/eg3",
  "5/eg136/bbg11/bffeg11/efeeg10/eeg11/bfffffeg29/bfffffafffffag16/7g12/3fff7g13/7fff7f3g",
  "23/3g17/bfffff3fffff7ffffffffbff3g17/ef7fffffffffefffffefffffeg19/7g21/eg17/efffffff7g",
  "12/ag11/bf7bf7g12/bffbf7fffffffff7fffffff7g15/7g47/7ffffeg12/effffffffeff7ffeffefffff7",
  "fffff7f7fffffffffeffffffffeffeg26/e7fffffff7f7g39/bffffbbffff77fffff7f7fff3f7g15/3f7ff",
  "f7g17/bfffffbfffffff7fffbffffffff"]

/-- Packed bitset 61 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask61 : Nat := sunMask% [
  "g159/6g11/7g15/7fefffffeg23/efffff7fffff7g20/ef7fffefffff6ff7ffff7fffffffff6fd7fffffff",
  "feg14/efffffefffffeffffffffefffffeff4fffffcff6g28/7g13/efff7ffffff7ffffff7fff7g54/7fff",
  "ffeg30/eg23/dg47/cfeffdffeg29/7g11/dg16/d7g59/7fffff7g57/dg107/df7ff7ff7g21/7f7g27/7fd",
  "fffff5ffffffff7g43/5ffffffffdg14/dg42/5g136/eg12/6g11/5fff7ffffff57fffff6fffff6fff6f6g",
  "16/dg30/5fffff6fffff6fffddg21/dg20/efdg18/effefffffefdg18/ecffffeg161/eg41/eg78/efcg23",
  "/efffffefffdg15/dg27/cfffffeffffffffefdffdfffffffff6f7g15/effffffff4ff7fffdfefffffffff",
  "dfffffffff7fffeg14/eg11/effff7ffffff7ff7g33/7g35/5g22/eg150/dg37/6fffffffff5f7fff6g10/",
  "e5fefffffefffffeg14/e6f6ffcfffffcg13/cg22/efffffeeffffdffffffcg16/dfdg10/dg22/cfdg50/7",
  "ffffffff7ff7g14/7f7g39/7ffffffff7g36/eg11/dg11/dfffffefff7fdfffffffff7g25/effffdg11/7f",
  "ffffeg18/efffffeg23/7fffff777g23/eg35/eg141/effffcffcffeeg10/efeefffffffffeeeg17/eg26/",
  "dffdffdffefffffeg16/7g12/7fff7g13/7fff7f7g50/dff7ffffd7fffff7ffdg16/7g41/7g42/dffff7ef",
  "ffffefffffefeg14/7g12/7ffff7ffffffffeffffffff7g60/7fffffffeg12/effffffffeff7ffeefeffff",
  "f7ff7ff7f7fffffffefeg38/e6fffffff7g39/dfdg10/57ffffd7f5g19/7f7f7g25/dfdffdffff7g12/"]

/-- Packed bitset 62 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask62 : Nat := sunMask% [
  "g12/2f3f3fffffff2fffff6b3fffff7fffeffffffbfffffb3g10/bbf7fffffff3b7f3fffffff3fffffffff",
  "7fffff7fafff3f3bg24/bfbffff23fffffffffd67fffc6fdfff21fffffffff93f9fffb3ffff259ff0f1g21",
  "/3bdffff3ffffffbfffffd9ffffff7ff33fffbfbf7ff33f7f7fffffffffdfdfffffff1f7f33g10/993bff3",
  "77b5f1dffffffff7fff7ffff73bff3ff9fff99g12/bfffffffffaffffffff6bfa3f733abbff7e7ff7fffff",
  "3fa7bfffffff3bf3bf3bb3fffffffffbg16/7ff3bef3a7b7fff3feffaffdd9f9g16/bbff9fag11/effdfdf",
  "fffdfa9fbbbg15/dffedg25/dfeedffffeg20/bff7ffffbffffbfddfbbbfffffdffff7d7fffbfddfb3b7ff",
  "fb95ffffffffdf95ffdffddfffffffb3f7fff7f7ffbfffffbffffff7f5g14/efbafbebabfffffffffbaefb",
  "fffefffffffff9fafbabfbfbffffffcdcfffffffff998edfffffffbbaafffffbfbcfbaf9effeff89faf98f",
  "8f9g13/ebafbfffffff6ffefffdf67fd5c6g17/7ff8f81bf0f0f5fbb3e3fffffff33a33ff7f33f8fbfff2f",
  "ffbf13ffbg13/3fb3bfffbbbf3ff3bf3fbbbbfffffffff7g16/bfbbg24/bff7g14/bffbg20/6f733febfbb",
  "fafffff737bbbfff6ffe7f6fff3fffb77fffff3f33bg24/2bf23g13/2ff23f2bf2bb8fafd9fffffffff67f",
  "ffffff1ff11f373bfffd577fedf6fffbf2ff27f2fbff9919ffffff0f045bdbfdbfffffff3fa63ffff33baf",
  "39f92ff09ffdf1b9fdffddffffffff7f7g10/65fffffffff777ff5f6fdf5f65ff7f6fff5f7ddfffffffff6",
  "fdff7f7g14/7ff7fffff5ffffffff7f6fdg120/afffbbffffff6g11/4dffff2bffbbffffffddfffdffffff",
  "ff3ffbfddf5fcdg10/3bffbffffffffbbfbfbfffbb9f7f5f2fff3f4dffffedffddg18/ebf8dffbbbbbffff",
  "ffedcffff9f89feffffff99999fbbbffbf99d9bbag21/afa8ddaffaffffffffad9ffdg25/baaffffffffed",
  "e7fffdfcdf3b37fff9f7fbffc5ff6fe67g19/afff7g10/0ff5df4fdeg18/bbfbffffffff3bfbbfddg10/df",
  "f5fabfffbf7fffff5dfff1f5f5d199f1fffffff33ff3fafff3bg10/9f5ffffdg121/d9fd9g18/6bf23ffbf",
  "bbbff76fffffffff1f0fff32ffbf999b9f1993fcff05dd98fbfffffffffe6ffe7f73bcfaf5f5fff5ffffff",
  "fbf8fd9g13/bbfffabf89fabaefbfdg13/cdfbfeafbfdfdffa9affbefaad9bdff9ffffffffbaabg11/dfbf",
  "f9ffffffff9fbfb9g18/8ff25g10/efffff7fffff41bffffffffb11ddfe57f1ff0599facbg19/8f287f4ff",
  "e5f0ff0bfff9fffffffff6ff2ffffffffc9f0ff6b3ffffdffffeff7fff9f1df6f32fff9f1dfebb3ff4f14f",
  "f5d5ddg13/eff7ffdfbfdfffffff4df4ffeg13/77ffffeffffffeff777ffffff77g10/6ff6767fff7f77ff",
  "fffff6f677f7f7efffffffff7e67fffffffff6e7g10/eg134/3f333fffbfbf9df1ff77ffffffdeffcfc6ff",
  "f5f45f2726fffffffff5d1bfff045f7dff5fffffff67e67fffffff8fe8ff1ff2ff17f0g14/ef76ffeffbbf",
  "c9fcffe3bbfffdfeffcff6fff3f11g21/905fdf9f9fffffffa3ba3ffff33fcf7d5f8ff8bfaff0bffffffdf",
  "ffffffff6fbfffffffbf0fff3fafbfff6fffffffff3fffbf3f6fbf3f3fbf3f9fffff1f9fffcg25/dfff1ff",
  "fffff9g15/3fbfffbbfbfffbf7g11/eff7fffffffbffffffbffbbfbff3bg40/3ff6ff7ffefeg12/effffff",
  "ffeff77fe7fefffff67fffeffffff7ffefeefff7f77ff7f77f7fff7g14/7ffffe7ffffefeeg14/9f9ff9ff",
  "ffffbffffbffbbbf9ff9bfbfbbbbff577fdfd7fdfff33bffffffbffffb9fb13b3f33fb1f5f3fffffff3fb3",
  "7fbffbff9f3b799ffbbf3ff9ff"]

/-- Packed bitset 63 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask63 : Nat := sunMask% [
  "g12/2f3f3fffffff2fffff6b3fffff7fffeffffffbfffffb3fffffff7ffbbf7fffffff3b3f3fffffff3bff",
  "ffffff3fffff7fafff3f3bg24/bfbffff23fffffffff567fffc6fdfff21fffffffff93f9fffb3ffff259ff",
  "0f1g16/77fff3b5ffff3ffffffbfffff99ffffff7ff33fffbbbf7ff33f7f7fffffffffdfdfffffff1f7f33",
  "g10/913bff337b5f1dffffffff7fff7ffff73bff3ff9fff99g12/bfffffffffaffffffff6bfa3f733abbff",
  "7e7ff7fffff3fa3bfffffff3bb3bf3bb3fffffff7b3g16/7ff3bef3a7b7fff3feffaff9d9f9g16/bbff9fa",
  "g11/effdfdffffdfa9fbbbg15/9ffadg25/dfeedffffeg20/bfb7ffffbffffbfddfbbbfffffdffff7d7fff",
  "bfddfb3b7fffb95ffffffffdf95ffdffddfffffffb3f7fff7f7ffbfbfffbff7fff3f5g14/afbafbebabfff",
  "ffffffbaafbfffefffffffff9fafbabfbfbffffffcdcfffffffff998edfffffffbbaafffffbfb8fbaf9eff",
  "eff89faf98f8f9g13/ebafbfffffff67fefffdf67fd5c6g16/b7ff8f81bf0f0f5fbb3e3fffffff33a33ff7",
  "f33f8f3fff2fff3f13ffbg13/3fb3bfffbbbf3ff3bf3fbbbbfff7fffff7g16/bfbbg14/bfbfffffffbff3g",
  "14/3ff3g20/2f733febfbbfabffff737bbbfff6ffe7f6fff3ff3b77fffff3f33bg24/23f23g13/2ff23f2b",
  "f2bb8fafd9fffffffff67fffffff1ff11f333bfffd577fedf6fffbf2ff27f2fbff9119ffffff0f005bdbfd",
  "bfffffff3fa23ffff33baf39f92ff09ff9f1b9fdffddffffffff7f7g10/65fffffffff777ff5f6fdf5f65f",
  "f7f6fff5f75dfffffffff6fdff7f7g14/7ff7fff7f5ffffffff7f6fdg120/afffbbffffff2g11/4dffff2b",
  "ffbbffffffddfffdffff7fff3ffbfddf5fcdg10/3bffbffffffffbbfbfbfffbb9f3f5f2fff3f4dffffedff",
  "ddg18/abf8dffbbbbbffffffedcffff9f89feffffff99999fbbbffbf99d9bbag21/afa8ddaffaffffffffa",
  "d9ffdg25/baaffffffffede7fffdfcdf3b33fff9f7fbffc57f6fe67g19/afff3g10/0ff5df4fdeg18/bbfb",
  "ffffffff33fbbfddg10/5ff5fabfffbf7ff7ff5dfff1f1f5d191f1fffffff33ff3fafff3bg10/9f5ffffdg",
  "121/d9fd9g18/6bf23ffbfbbbff76fffffffff1f0fff32ffbf999b9f1993fcff05dd98fbfffffffffe6ffe",
  "7f73bcf2f5f5fff1fffffffbf8f99g13/bbbffabf89fabaefbfdg13/cdfbbeafbfdfdffa9affbefaad9b9f",
  "f9ffffffffbaabg11/dfbff9ffffffff9fbfb9g18/0ff21g10/efffff7fffff01bffffffffb11ddfe57f1f",
  "f0599facbg19/8f287f4ff65f0ff0bfff9fffffffff6ff2ffffffff49f0ff6b3ffffdffffeff7fff9f1df6",
  "f32fff9f1dfebb3ff4f14ff5d5ddg13/eff7ffdfbfdfffffff4df4ffeg13/77ffffeffffffeff777fffff7",
  "77g10/6ff6767fff7f77fffffff6f677f7f7effffffff77e67fffffffff6e7g10/eg134/3f333fffbfbf1d",
  "f1ff37ffbfffdeffcfc6fff5f45f2722fffffffff5913fff005f7dff5fffffff67e67fffffff8f28ff1ff2",
  "ff17f0g14/ef76ffeffbbf89f8ffa33bfffdfeffcff6fff3f11g21/105fdf9f9fffffffa3ba3ffff33fcf7",
  "d5f8ff8bfaff0bffffffdfffffffff6fbfffffffbf0fff3fafbfff6fff7fffff3fffbf3f6fbf3f3fbf3f9f",
  "ffff1f9fffcg25/dfff1fffffff9g15/3fbfffbbfbfffbf7g11/eff7fffffffbffffffbff3bfbff3bg40/3",
  "ff6ff7ffefeg12/effffffffeff77f67fefffff67fffeffffff7ffefeefff7f77ff7f77f7fff7g14/7ffff",
  "e7ffffefee7g13/9f9ff9ffffffbffffbffbbbf9ff9bfbfbbbbff577fdfd7fdfff33bffffffbffffb9fb13",
  "b3f33fb1f5f3fffffff3fb37fbffbff9f3b799ffbbf3ff9ff"]

/-- Packed bitset 64 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask64 : Nat := sunMask% [
  "g159/6ffffe6fffff2g17/bfffffeffffeg24/bfffff3g13/bffffff7g11/7ff3ffff7fffffffffdfdffff",
  "fffff7f77g11/9fbff7fff7g20/7ffff7ffbfff9g13/bfffffffffaffffffff6ffaff7f7afbff7g12/bfbg",
  "11/bfffbg31/bfffbfb7fffffeffaffdddg24/bg11/effdfdffffdffffbbg19/eg26/dffeg29/7g11/dffb",
  "fffffffdfffffd7fffffdffbff7ffffdfffffffffdg17/bg11/bfffffbffffffffdg14/effaffeg12/beff",
  "bfffefffffffff9fafbfbfffbg31/beafffffbfffffaf9effeff99faf9g30/7ffffffdf7fffff7g20/bff5",
  "ffffffffbbg10/bbg10/bfffff3fffff3g29/7fffffbffbfbfffffffff7g19/bg24/bg17/bffbg130/eff9",
  "fffffffff6ffffffff1ff1fff7fbfffd57fffff6fffbf2ff6ff2fbg12/5f4ffffbg19/3fbff79f92ff2fff",
  "df1f9fdg43/efdf5f6fffff6fffdg13/efdg19/7g21/dg144/6fffff2bfffbg42/3bg11/bffffbffffbfff",
  "fff6fffff6ffffffdfffdg21/8fffffffbg15/afffffffffdf9fbfffbfffffffdg27/9fdfffaffffffffaf",
  "dffdg25/bg12/e7fffdfcffbb7ffff9fffbfff5g26/eg14/4ff5df5fdeg30/bfffbg13/dffffabfffbffff",
  "fff5ffffff5ffdbbg10/bbfffffffffbg12/5ffffdg121/ddffbg18/eff2fffffbfbff76fffffffff1f0ff",
  "fb7ffbf9d9fbf1f9fffffdg20/e7f7fbefffffdg131/9ffff9g18/cffeg11/efffff7fffff4fbfffffffff",
  "dffffffff7ffcfdbg29/4ffeg32/cff2ffeg14/7fffff3ff6ff2fffffbfffff3ff5g23/eff7ffdg11/4ff6",
  "ffeg13/77ffffeffffffeff777g18/6ff7f77g20/7f7eg10/eg11/6g12/eg146/9ff9g11/effdfeefffdfc",
  "ffffeeg11/9ffffecg26/8ff8ff9ffaff9ff8g16/77ffffffffddfffff3g13/7fff3f3g39/bfbfffff3ffd",
  "f7fff9fffffbff3g17/eg11/efff3fefffffefffffffff7fffffbfefffbfffff3fdfffffdfffffeg29/dg2",
  "3/3ffffffffbg20/7fffffffbffffffbffbffbff3g41/7ff6ff7ffefeg12/effffffffeff7ffeffefffff7",
  "g11/7fffffeg14/7g23/e7ffffefeeg14/dfdff9g21/9fffffbfbffffffdfd7fdfff3fbg12/dff1fbff7ff",
  "f7f7g12/bfffffbffdf7ff9dffbfffffdff"]

/-- Packed bitset 65 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask65 : Nat := sunMask% [
  "g12/ag11/efffffeg24/bg11/bg11/bg10/bg17/ag50/efffffefdfffeg13/dg39/bfffffbg13/bg18/7ff",
  "7ff7g23/7ff7g41/7fbfffffbfffdg13/bfffffffffeg14/7ffag17/eg13/bfffbg31/bfffbfb7fffffeff",
  "bffddg19/bfff9fag14/dffffffdfeffbbg46/dffeg26/bg12/bffffbg12/7f7fffffdffbbfffffbfdg26/",
  "bbfffff7f7ffbfffffbffffff7fdg14/effaffeffbg17/efffffffffdfefffbfbfbffffffeg24/bfafffff",
  "ffbcffff9effeff99fbf9g37/df7fff7f7g23/7ffffffffbbg10/bbfffff7f7ffbfffffbfffff93g25/bff",
  "3ffbff3ffbg31/bg24/bg20/bg20/effbffeffbffafffff77g11/7g10/7ffffffbfffbg24/eg17/effaffa",
  "bfbfbbg14/effffffff1ff1fffffffffdf7fffdf6fffff6ff6ff2fbfff9f9g12/dbg19/3fbaff9f93ff9ff",
  "fdf1f9fffffdg21/6g15/dfefdf5f7fffff6fffdfffdg31/7g19/7fdg132/eg11/6fffff6g16/dg11/bfff",
  "fffeg11/3g22/bbfffff6fffff6g125/ag44/7fffffeff3bf7fffbfffbg30/ag14/2ff7ff7g56/affffbg1",
  "8/1g22/bg12/5ffffdg125/bg27/bfffff6fffffffff7f6fffbfffbfbfbfbfbfbg27/7f7fbg138/bg23/9g",
  "26/dg13/dg12/9g29/5g23/effeffffffffeffaffeg23/effafffffbffeffbg26/eg17/eg32/eff77g22/7",
  "ff7g20/7ffeg11/eg177/7fffffffeffdff6fff5f6g17/3fffffffffdg10/effeg14/9ff3ffd7f3g14/eff",
  "effefffffc9fcfff7fffffdffffdff6fffff5g26/dg11/ebfffffff3ffeg11/aff1g17/efffffffffbfaff",
  "f7fefffffefffffffff7fffffbfefffffffffbfbg11/cg29/9g23/bfbfffbg38/bffffffff3g41/7ffffff",
  "ffeg23/eff7ffeffefffff6g17/eg38/e7ffffeffeg14/9ffffbg18/9ff9g14/dff7fdg18/bff3fbffffff",
  "1g11/bffbffbffbffbffbfb9ffbff7ffdff"]

/-- Packed bitset 66 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask66 : Nat := sunMask% [
  "g147/2g11/6fffffeg17/bfbfffbg35/bfffff7g13/bg21/7g29/7g19/bg23/bfffffbg17/bg27/afbfffe",
  "g29/bg31/beffafbffffffeffbg27/bfag11/eg14/bbg19/eg35/eg20/bg12/bfffffbg13/7fffffffff7f",
  "7fffbg28/b3f7ffffffffbfffffbffffff7f7g21/bfbfffffffffbfffbfffeg14/abfbfbffffffeg24/bfa",
  "fffffbfbeffffbffffffebfbfbag17/eg11/effffffff7fffff7g23/7ffbfffffbbg10/b3f7fff7f7ffaff",
  "fffafffffb3g16/bffbfffffbffbff3ffbffbfbfffffffff7g44/bff7g17/bg143/effffffffbff3g11/7f",
  "feff6ffffffffe7f2fbfffbfbffffffaffefbfbg13/6fffff3fbaffbfbbffbfffff3fbg27/7g17/effffff",
  "fff7f6g17/eg21/7g142/bg23/efffffeg35/eg11/bg23/bfffffafffffeg156/bfag20/bbfffffbfffbff",
  "ffffeffeg20/ag14/eg43/bg18/affffbg12/bfffffbg11/bfffffaffffbg169/bfbfffff6g15/3fffffbf",
  "bfff7fffffffag17/6fff7f7g272/eg12/bfbffebg10/eg11/effbfffbfbfffffbg44/efffffeg30/7ffff",
  "fff7g14/e7f7g33/7f6g158/bffbffffffffbffffff7g13/7ffffffffb7g11/7f3g21/7g10/bffbffbff3f",
  "ff7f3g23/bfffbfffff7fbg11/7g29/bg15/3fffffff3g14/bff7g17/eg11/2fffffafbfff6g17/6fbfffb",
  "g11/bfbg33/3fffffffbg15/bfffffbg20/eff7g14/bffbfffff7g41/7g35/7ffeffefffff6g17/eg11/7g",
  "26/efffffeffeg14/bffffbg18/bffbg17/7g14/bffffbbff3fbbffbfbbg11/bff3ffbffbffbffbfbbffbf",
  "ffffbff"]

/-- Packed bitset 67 in the quad geo6r04pos y certificate. -/
noncomputable def certificateQuadGeo6R04PosYMask67 : Nat := sunMask% [
  "g159/6fffff6fffff7g10/b7fbfffffffff6fbffbg30/7g35/7ffff7g23/b7g41/7g35/ag16/7effff7eff",
  "fffffff7fbfbg15/bg27/7fffffffbfbffffffeffbffffbg22/bfbg11/eg14/bbbg18/eg29/eg29/7g14/b",
  "fbg12/7g11/7g17/7g14/bg11/bfffffbg29/eg12/bfffbfffefffffffffbfbfbfbfbfbg31/baafffffbff",
  "fffafbfffffffbfbfbbg38/7fffff7g17/7fffff7ffffffffbbg10/bbfffff7f7ffbfffffbfffffbg17/bf",
  "f3g14/bfbbfbfffffffff7g16/bffbg24/bg20/bg130/ag12/6g11/3g10/77fffff6fffbf3fff7f2fbffbb",
  "fbffffffff6ffffbg19/3fffffbfbfffafffff3fbg45/6fff7f7fff7f6fff7f7g11/6g21/7g17/7g124/eg",
  "23/efffffeg35/eg41/eg131/afbg28/bbaffffffffeg18/bfffbffffffeffeg20/eg54/bbffbg18/affff",
  "bfffffff7ffffbf7fffbfbfffffffffbg151/bg30/bfbff76fffffffff3f7fff32ffbfbbbfbf7fffffff2f",
  "ffbg16/e7f7ffeg19/ag22/bfafffbaeg22/eag16/eag15/baag17/bffffffffbg23/eg28/bfffffffff7f",
  "fffffffbff7fbbg29/eg35/ebfbffebg10/effffffbffffeffbfffbfbfffbfbg26/eg17/efffffeg14/7g3",
  "5/7fff7f7fff7f7g11/7fffffeg170/bfbbffffffffbg17/efeeffffffffefeeg11/bffffeeg26/affaffb",
  "ffbfffffbg16/77fffffffffbffffffbbg11/7fffff3g23/3ffffbg10/bbffffff3g14/bff3g17/6g11/2f",
  "ffffafffff6g17/6fffff3g11/7fffffeg29/3g23/3g29/7fffffffbffffffbffbfffff7g41/3fffff7g26",
  "/eff7ffeffefffff7g17/efffff7fffff7g26/efffffeffeg41/bg10/77fffff7fffff3fbg15/3fbfff3g1",
  "7/bfffffbfffffffbfffbfffffbff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R04PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R04PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R04PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R04PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R04PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R04PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R04PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R04PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R04PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R04PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R04PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R04PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R04PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R04PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R04PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R04PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R04PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R04PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R04PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R04PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R04PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R04PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R04PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R04PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R04PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R04PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R04PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R04PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R04PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R04PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R04PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R04PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R04PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R04PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R04PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R04PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R04PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R04PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R04PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R04PosYMask39
private noncomputable def m38c0 : Nat := certificateQuadGeo6R04PosYMask40
private noncomputable def m39 : Nat := certificateQuadGeo6R04PosYMask41
private noncomputable def m40 : Nat := certificateQuadGeo6R04PosYMask42
private noncomputable def m41 : Nat := certificateQuadGeo6R04PosYMask43
private noncomputable def m42 : Nat := certificateQuadGeo6R04PosYMask44
private noncomputable def m43 : Nat := certificateQuadGeo6R04PosYMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo6R04PosYMask46
private noncomputable def m44 : Nat := certificateQuadGeo6R04PosYMask47
private noncomputable def m44c0 : Nat := certificateQuadGeo6R04PosYMask48
private noncomputable def m45 : Nat := certificateQuadGeo6R04PosYMask49
private noncomputable def m46 : Nat := certificateQuadGeo6R04PosYMask50
private noncomputable def m47 : Nat := (sunMask% ["g3600/"])
private noncomputable def m48 : Nat := (sunMask% ["g3600/"])
private noncomputable def m49 : Nat := certificateQuadGeo6R04PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R04PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R04PosYMask53
private noncomputable def m52 : Nat := (sunMask% ["g3600/"])
private noncomputable def m53 : Nat := (sunMask% ["g3600/"])
private noncomputable def m54 : Nat := (sunMask% ["g3600/"])
private noncomputable def m55 : Nat := (sunMask% ["g3600/"])
private noncomputable def m56 : Nat := certificateQuadGeo6R04PosYMask54
private noncomputable def m56c0 : Nat := certificateQuadGeo6R04PosYMask55
private noncomputable def m57 : Nat := certificateQuadGeo6R04PosYMask56
private noncomputable def m57c0 : Nat := certificateQuadGeo6R04PosYMask57
private noncomputable def m58 : Nat := certificateQuadGeo6R04PosYMask58
private noncomputable def m59 : Nat := certificateQuadGeo6R04PosYMask59
private noncomputable def m60 : Nat := certificateQuadGeo6R04PosYMask60
private noncomputable def m61 : Nat := certificateQuadGeo6R04PosYMask61
private noncomputable def m62 : Nat := certificateQuadGeo6R04PosYMask62
private noncomputable def m62c0 : Nat := certificateQuadGeo6R04PosYMask63
private noncomputable def m63 : Nat := certificateQuadGeo6R04PosYMask64
private noncomputable def m64 : Nat := certificateQuadGeo6R04PosYMask65
private noncomputable def m65 : Nat := certificateQuadGeo6R04PosYMask66
private noncomputable def m66 : Nat := certificateQuadGeo6R04PosYMask67
private noncomputable def m67 : Nat := (sunMask% ["g3600/"])
private noncomputable def m68 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [22266, 102356, 54830, 170064, 103798, 75568, 164276, 98408, 232007, 144821, 83107, 75855,
    235656, 222150, 50211, 219459, 164326, 9339, 33620, 54342, 130261, 170270, 203530, 54968,
    50808, 22694, 38312, 31097, 232502, 219483, 103403, 91468, 214837, 75743, 85881, 242860,
    215061, 83209, 314613, 318941, 258392, 250768, 265238, 91641, 246972, 9766, 35526, 197260,
    225894, 91521, 214983, 146723, 9879, 40319, 236754, 276149, 80450, 222167, 219654, 130290,
    10122, 10870, 219636, 133980, 252621, 215139, 49663, 1245, 112076, 219583, 37955, 120556,
    35321, 129492, 164713, 30079, 223615, 10375, 170234, 159320, 28719, 54541, 56073, 83591,
    134883, 170349, 89370, 35391, 87117, 143074, 89906, 76433, 99958, 119569, 83369, 10901, 83355,
    11019, 211732, 206332, 88441, 117854, 82266, 10304, 1105, 34854, 243015, 89411, 338658,
    100890, 308616, 120171, 10246, 98582, 159016, 231693, 1079, 181366, 214248, 225709, 265261,
    249223, 164687, 50948, 219624, 38723, 104400, 112310, 111599, 64477, 63881, 10420, 219698,
    222223, 111963, 89559, 104564, 234871, 10196, 80772, 129558, 41111, 104518, 51306, 28038,
    51159, 41215, 188680, 63798, 82378, 10554, 1668, 76375, 37595, 237118, 76122, 321720, 98532,
    1510, 34360, 25104, 303837, 224333, 87172, 98674, 93601, 224850, 121288, 183271, 138022,
    30106, 80675, 247392, 29035, 323251, 252753, 104734, 11383, 114384, 120597, 85578, 214614,
    89586, 11150, 77957, 34540, 82533, 275340, 155317, 161080, 164849, 114221, 80640, 307447,
    119756, 51756, 176384, 173358, 235030, 261837, 166006, 12238, 165297, 90978, 144169, 81216,
    56822, 42141, 170685, 120829, 230901, 91977, 102895, 215484, 230701, 198158, 162731, 262157,
    222525, 121003, 226547, 56902, 183587, 137544, 287098, 235694, 12377, 200840, 161581, 80917,
    89108, 221575, 220105, 173462, 207146, 202591, 127838, 30269, 13074, 263333, 121190, 176813,
    131993, 111652, 284211, 78268, 92922, 101630, 40511, 203682, 253191, 221800, 132047, 110186,
    58950, 253214, 177598, 200292, 15482, 58540, 223727, 165730, 309743, 53464, 24682, 215909,
    41883, 131466, 297657, 105590, 135319, 177056, 81483, 87634, 90321, 32520, 315179, 170936,
    270164, 42935, 225799, 238317, 166586, 100067, 115547, 4758, 220371, 84403, 39741, 302622,
    94130, 4786, 4340, 49011, 31298, 137928, 183203, 137946, 164831, 219756, 89970, 65634, 161287,
    196260, 65220, 54067, 299531, 2343, 307385, 153322, 2013, 82447, 81264, 77401, 3558, 132287,
    40391, 102434, 65007, 65507, 42311, 127810, 48561, 133664, 11973, 296637, 177249, 128190,
    189030, 206445, 66074, 39404, 293885, 81396, 35399, 32409, 83904, 54139, 54154, 88738, 279767,
    58442, 256347, 29142, 83930, 328073, 29168, 152178, 202538, 231821, 165674, 14745, 181802,
    130548, 266842, 225165, 114737, 143253, 176650, 87604, 283127, 209202, 282503, 308868, 152226,
    177636, 132498, 101364, 171602, 13902, 89062, 256368, 247642, 93319, 14977, 105710, 173988,
    15010, 15116, 68458, 297555, 145585, 303341, 82473, 176744, 84040, 105876, 82296, 238014,
    231415, 181413, 249078, 159408, 31729, 316999, 104885, 94152, 13162, 13192, 147837, 90171,
    147863, 152076, 243886, 87525, 271323, 253402, 93844, 166806, 262546, 236331, 221830, 94201,
    38051, 84287, 93934, 152168, 216062, 94217, 93957, 154343, 220213, 24652, 159264, 110242,
    132110, 274882, 111305, 156333, 39586, 293978, 147689, 323594, 52097, 131219, 80978, 156393,
    123143, 270358, 186082, 132575, 200982, 177469, 106771, 3107, 145740, 294751, 14045, 43021,
    105836]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [113007, 50046, 114961, 247659, 90418, 216136, 136781, 90441, 52151, 114992, 170960, 165980,
    39183, 3369, 51832, 284607, 166820, 3865, 138631, 166376, 271210, 173567, 111318, 156355,
    90387, 290177, 14017, 207327, 103005, 34047, 57603, 351343, 101858, 34593, 325913, 317440,
    354976, 300359, 81639, 216295, 273053, 227127, 329186, 177688, 115819, 346540, 207669, 259023,
    207825, 192658, 212065, 240521, 320712, 107217, 201766, 261003, 233267, 206493, 183937,
    329128, 314514, 201356, 181987, 178083, 167132, 178140, 328395, 195581, 242029, 263673,
    312108, 244275, 204215, 167151, 44168, 353430, 116292, 285692, 287520, 297931, 52237, 279070,
    256485, 162844, 315341, 354996, 308981, 107417, 352912, 351358, 334640, 26096, 355009, 174219,
    113214, 193001, 190497, 331001, 227610, 174250, 174258, 355033, 149127, 291378, 227752,
    110648, 216837, 202301, 101956, 116817, 336494, 167563, 238729, 99177, 355044, 263936, 355060,
    315402, 101975, 297302, 49124, 149313, 338046, 355077, 139817, 351021, 280227, 332025, 184422,
    295435, 84600, 5788, 254017, 162066, 17034, 155392, 354076, 351464, 44718, 117000, 278187,
    339355, 70742, 52301, 174379, 312212, 329428, 59255, 344933, 316898, 95105, 233506, 293321,
    340535, 355097, 351857, 294184, 347455, 17508, 297428, 349978, 261066, 335707, 204618, 17656,
    233697, 268472, 217329, 271776, 208604, 323106, 351607, 280462, 233782, 232254, 343198,
    330657, 217453, 273635, 135556, 130159, 298339, 289656, 54715, 283413, 162160, 134431, 273711,
    179030, 320054, 316836, 189991, 220876, 157888, 347799, 313226, 225481, 268510, 354903,
    271821, 309276, 158031, 268557, 86174, 158060, 355112, 289707, 304366, 190805, 295698, 190845,
    347833, 7530, 7538, 7556, 131265, 187287, 187320, 268676, 95944, 228665, 124432, 307277,
    245308, 212815, 72517, 202881, 292118, 308074, 338261, 273881, 323781, 307234, 289834, 254668,
    355127, 257807, 18567, 258285, 18579, 60451, 350891, 248192, 342544, 350209, 271913, 340823,
    326827, 18788, 242486, 298637, 278247, 224637, 351693, 199052, 61212, 158421, 61247, 288236,
    194136, 277284, 355140, 46535, 96715, 330713, 163956, 125297, 141293, 314237, 355153, 292261,
    46727, 134756, 320248, 46848, 322564, 168900, 8612, 301279, 316608, 174841, 355177, 239574,
    350303, 19706, 213130, 292389, 182639, 252128, 331809, 182649, 311329, 326181, 350686, 355186,
    272076, 133129, 133166, 344286, 335915, 213175, 245944, 288420, 288438, 20029, 180050, 290766,
    97180, 218465, 90850, 134557, 236725, 61637, 274203, 345302, 284133, 234323, 145331, 151043,
    301854, 310327, 169282, 304996, 297458, 292601, 355205, 354637, 9007, 274223, 303738, 293793,
    296111, 292668, 329073, 187994, 151153, 239666, 308340, 239709, 130889, 141963, 195992,
    354206, 229403, 296608, 340618, 180347, 110829, 255273, 203507, 79999, 250096, 351483, 324547,
    62526, 237587, 97800, 314399, 133248, 314860, 338541, 345379, 246477, 327036, 328013, 355226,
    308491, 102112, 30837, 108803, 126502, 255550, 324667, 151619, 324159, 339062, 111796, 302459,
    355234, 294706, 142505, 117516, 265017, 332291, 355256, 265050, 229791, 265082, 250279, 21719,
    109026, 299292, 229804, 355265, 169631, 292995, 196129, 301943, 209974, 230572, 293032,
    293564, 333521, 344771, 355294, 109281, 324181, 301952, 62843, 30908, 297261, 246826, 355300,
    322905, 117717, 293252, 133964, 343956, 22181]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 54792, 30929, 230814, 29822, 50681, 127017, 75442, 27482, 75469, 27597, 63120, 109545,
    119876, 248687, 219435, 75548, 377, 40855, 82078, 219445, 75622, 90936, 261604, 34758, 88733,
    246913, 225999, 242817, 160454, 235953, 80253, 98455, 31125, 209079, 214809, 119925, 246958,
    27608, 85367, 83192, 164476, 37882, 111877, 27672, 104210, 9669, 23027, 38510, 31147, 63576,
    83266, 197667, 146717, 76340, 88693, 49616, 131080, 314629, 80434, 89275, 152850, 242893,
    226151, 1157, 80566, 223560, 1651, 10477, 309381, 35684, 129857, 63204, 30005, 55589, 1003,
    80480, 23044, 76565, 111910, 323353, 23573, 197693, 82311, 51321, 104429, 134154, 64167,
    127601, 154008, 88875, 10271, 22844, 202556, 241172, 10227, 63831, 38596, 63849, 1306, 183191,
    248694, 159402, 131398, 14052, 105901, 1558, 101091, 51139, 76608, 35835, 41383, 134932,
    104475, 236617, 33861, 89430, 165158, 120763, 314738, 285152, 164970, 3484, 57869, 251677,
    198187, 89693, 93909, 215864, 87282, 114654, 121857, 306235, 90410, 272958, 198131, 68907,
    84050, 31289, 120727, 240883, 112243, 113796, 64196, 63816, 1630, 23406, 86852, 170534, 2165,
    219713, 221535, 65680, 80832, 117980, 146935, 231438, 30237, 120923, 196216, 207132, 101030,
    154125, 232034, 152733, 170456, 32224, 37914, 30405, 147304, 42223, 183048, 137387, 236677,
    252747, 320528, 109942, 84151, 348188, 226760, 226768, 105125, 137851, 15304, 241322, 185985,
    154183, 68546, 43824, 83876, 36383, 84242, 89797, 209149, 4627, 43566, 42578, 106321, 223732,
    115354, 13680, 119781, 333536, 136320, 91136, 32083, 87676, 115591, 130570, 84018, 49745,
    173673, 243845, 53016, 138841, 251542, 219909, 1637, 114167, 3237, 99726, 156034, 1714,
    225722, 238169, 321442, 236829, 65144, 138364, 23963, 117961, 185875, 11560, 276284, 100590,
    146900, 78033, 195283, 56304, 215327, 196618, 42119, 2548, 197906, 229992, 85932, 65896, 3494,
    306090, 284561, 236866, 65455, 56479, 48682, 171264, 200198, 270289, 173258, 173513, 181527,
    156574, 181541, 191701, 144711, 66092, 222417, 122350, 32041, 165572, 166329, 85689, 67913,
    249346, 195375, 249373, 155359, 289164, 243694, 238129, 128549, 66254, 106476, 112883, 68332,
    159623, 171720, 68386, 161849, 58632, 59076, 68477, 273031, 106888, 223771, 319156, 106931,
    355316, 90500, 318544, 44034, 263118, 257275, 224121, 285670, 293615, 253834, 263757, 249706,
    107630, 306482, 139869, 175975, 99845, 70629, 291466, 322259, 355340, 163826, 208281, 149533,
    113335, 144421, 351389, 71109, 280283, 254327, 6844, 17734, 276946, 241420, 209755, 217474,
    71974, 191458, 60024, 45960, 60058, 310062, 128920, 143719, 60231, 187375, 336442, 160278,
    319593, 268870, 320444, 124904, 351449, 282181, 280871, 318843, 125463, 315864, 135801,
    245741, 302416, 194416, 323194, 285017, 343487, 317899, 351288, 305875, 350694, 8950, 107807,
    351297, 277685, 110806, 308354, 315955, 281244, 135882, 102084, 131316, 113455, 302043,
    195187, 82004, 126922]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [22331, 27469, 100769, 50754, 63160, 249198, 48264, 704, 9126, 9282, 22507, 23213, 172730,
    27624, 31247, 28447, 23330, 52941, 134856, 82222, 262247, 48301, 127057, 127295, 309312,
    23612, 102383, 105083, 120635, 55974, 76258, 34902, 120285, 120299, 100905, 134898, 50921,
    177216, 262721, 102384, 224969, 91770, 161558, 10708, 137961, 197947, 130456, 56399, 38986,
    57282, 210709, 222321, 123305, 232542, 127347, 28409, 104448, 81050, 170391, 88461, 145508,
    219612, 252627, 10599, 250934, 10622, 312999, 128054, 251724, 176402, 183219, 276372, 48658,
    263261, 104751, 135117, 252865, 234925, 181714, 66948, 127877, 195494, 114705, 174019, 159280,
    289303, 25983, 70641, 300469, 137050, 236640, 124644, 351398, 280804, 19260, 172314, 164189,
    310268, 328135, 234776]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [54783, 9126, 704, 172730, 22507, 169988, 88421, 127295, 27624, 22754, 9282, 23330, 52941,
    82222, 28447, 120201, 170015, 262247, 76555, 33880, 127057, 127440, 23612, 120299, 137307,
    65866, 55974, 30143, 91770, 10622, 173707, 336156, 171211, 240355, 57282, 32596, 25983,
    127347, 28409, 76228, 170391, 252627, 164029, 175597, 128054, 92134, 176406, 261843, 197947,
    121101, 136227, 38986, 215374, 171307, 252865, 101656, 181714, 36261, 145015, 25912, 132185,
    123305, 283067, 67504, 4844, 350936, 210301, 337709, 346812, 297880, 190531, 160073, 70641,
    118718, 186739, 17758, 137050, 145765, 311766, 280804, 73554, 277583, 355359, 328135, 234776,
    209029]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54783, 82017, 63160, 172730, 575, 31247, 88421, 27622, 9282, 23330, 158869, 9362, 52941,
    170015, 48301, 31594, 28447, 181314, 251510, 781, 127057, 9976, 262247, 23612, 33880, 55493,
    120285, 10599, 10622, 302556, 177216, 56399, 153264, 181628, 15512, 166655, 123305, 32596,
    76779, 38705, 53992, 55974, 89342, 223586, 76258, 88674, 155311, 252627, 31826, 137961, 28466,
    92092, 175597, 185256, 337686, 251724, 92134, 81239, 197947, 65866, 152056, 38986, 215374,
    104751, 135117, 185957, 181714, 83888, 93870, 25912, 68412, 89881, 77823, 4844, 25983, 210301,
    297880, 186739, 143642, 17758, 282621, 19260, 134543, 277583, 355359, 310679, 328135]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [54783, 22306, 82017, 75524, 63160, 9122, 575, 131041, 127295, 704, 31247, 27624, 9362, 30965,
    224042, 23330, 120316, 169975, 82222, 88421, 170015, 9976, 48301, 85843, 100905, 10599, 50921,
    23213, 102384, 81050, 31594, 120285, 153264, 65983, 262721, 232542, 76779, 1355, 105083,
    38705, 53992, 120635, 28409, 120617, 223586, 88461, 155311, 250934, 137961, 224078, 28466,
    175597, 185256, 251724, 92134, 197947, 152058, 130456, 56399, 183219, 130488, 48658, 38986,
    93870, 210709, 66948, 15512, 68412, 166655, 174019, 159280, 283067, 289303, 210301, 353020,
    100183, 139982, 186739, 352215, 143642, 236640, 282621, 280804, 19260, 299003, 310679, 199356,
    328135]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 54783, 75442, 37553, 27597, 75469, 50681, 63120, 109545, 27663, 251510, 377, 33529, 221455,
    27911, 27622, 88733, 119821, 158869, 80253, 75622, 271, 235953, 52941, 172730, 75548, 88421,
    242817, 83523, 127057, 248687, 90936, 85345, 160454, 9362, 34809, 37882, 9669, 170015, 262247,
    54393, 22754, 10477, 155516, 314629, 31147, 31176, 28447, 104326, 309381, 781, 33880, 223560,
    10977, 1306, 41271, 131080, 10622, 83293, 104486, 63849, 111910, 64270, 129857, 76340, 86852,
    55493, 154006, 55589, 23044, 134154, 64167, 63831, 183191, 88875, 215092, 23604, 1282, 23406,
    252627, 260728, 89342, 22844, 91040, 63967, 127440, 340968, 251677, 43566, 83307, 82311,
    31289, 127347, 28382, 56233, 27852, 113796, 100944, 38510, 202546, 134932, 1279, 10227, 38596,
    248716, 221535, 65866, 92238, 297381, 320528, 37381, 145015, 333536, 25912, 87676, 14052,
    272958, 58632, 67504, 1003, 84050, 80480, 55974, 30143, 63922, 35835, 241174, 91909, 266016,
    1630, 236617, 170534, 3237, 65621, 117980, 241657, 41441, 196218, 234979, 101030, 120683,
    152733, 171211, 170456, 261843, 65896, 243430, 146994, 57026, 24476, 66005, 270289, 173258,
    25348, 173513, 171307, 138043, 128221, 105125, 252865, 185957, 276223, 181714, 57282, 222417,
    137868, 223690, 101760, 89797, 4627, 87282, 156247, 42578, 266968, 15512, 68412, 207341,
    115591, 49745, 173665, 243845, 53016, 32596, 68477, 43047, 284824, 201502, 347644, 4844,
    219909, 293922, 99095, 1637, 55932, 101401, 101091, 91935, 30199, 64517, 99726, 156034, 89963,
    23963, 92092, 138005, 155693, 185875, 118037, 78033, 242258, 236195, 173389, 30237, 196618,
    225097, 271127, 226348, 176402, 85932, 164970, 37914, 284561, 152014, 196626, 236677, 11230,
    147320, 336793, 121101, 153744, 215374, 176427, 81328, 200858, 296894, 285147, 83849, 122060,
    226845, 222378, 66692, 137851, 132384, 68546, 15450, 216038, 67913, 249347, 249373, 209149,
    166337, 215866, 114598, 138661, 105506, 59045, 91136, 68386, 4229, 303868, 112979, 59076,
    185834, 207344, 25983, 261755, 14148, 88577, 3204, 223771, 319156, 355316, 78911, 341818,
    276558, 348215, 224121, 297880, 300741, 119350, 69977, 99205, 190531, 149432, 70629, 322259,
    118718, 186739, 352220, 189364, 309898, 338681, 351389, 129779, 190730, 228175, 280281,
    309986, 327776, 210431, 157623, 17758, 187254, 268691, 355362, 316813, 60231, 334107, 86192,
    160278, 352797, 163255, 311598, 18771, 254883, 280873, 265888, 300012, 201980, 264542, 8807,
    169163, 285017, 317899, 351288, 355390, 310679, 281135, 176142, 355401, 306949, 107807,
    351723, 333182, 130851, 136501, 299111, 352755, 74092, 108044, 188101, 315955, 327020, 281244,
    113455, 246486, 325240, 337457, 195187, 151857, 109383, 50633, 117696]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [54792, 127017, 9126, 169988, 98455, 22507, 31125, 30929, 119925, 9687, 152850, 271056, 104210,
    219435, 63576, 88693, 76565, 35684, 82078, 23330, 1157, 219520, 226099, 80434, 246913, 146717,
    76555, 137307, 248694, 23573, 105901, 214703, 63204, 54561, 76228, 1059, 170391, 84018, 10271,
    104429, 2165, 1999, 154125, 92134, 302574, 147304, 41676, 109942, 240355, 81366, 267662,
    112629, 262578, 152155, 132185, 198131, 220387, 226151, 1558, 112243, 170295, 88674, 175418,
    321442, 117961, 111104, 146900, 146935, 128054, 32224, 3484, 3494, 30405, 137719, 154128,
    183048, 155599, 65455, 136227, 226760, 191701, 92958, 131398, 36261, 241322, 154183, 43824,
    83876, 122350, 165572, 42548, 68059, 59035, 58668, 273031, 106931, 328731, 350936, 318544,
    263118, 69640, 257275, 210301, 346812, 227835, 139869, 355340, 208281, 149533, 113335, 137050,
    191458, 145765, 350568, 124904, 217960, 351449, 311766, 280804, 282181, 184083, 279507,
    282662, 141742, 314261, 317938, 351742, 110806, 175064, 135882, 102084, 131316, 119681, 82004,
    126922, 169893]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [22329, 40275, 54792, 127017, 100783, 114053, 169988, 224033, 22507, 63258, 127144, 287226,
    271056, 242964, 104210, 219433, 261603, 35684, 200162, 76565, 183865, 226099, 54596, 54561,
    64044, 130527, 214703, 9425, 445, 1421, 101246, 76779, 1404, 155278, 104429, 1059, 170391,
    176310, 38189, 181314, 175418, 65680, 314641, 302574, 147304, 41676, 30251, 11790, 56541,
    57869, 240355, 102690, 267662, 39390, 112629, 152155, 235712, 63204, 41375, 170295, 1157,
    55684, 64196, 64589, 1682, 89644, 117961, 111104, 146900, 65747, 146935, 128054, 1999, 43167,
    290412, 12345, 177212, 183048, 225111, 56481, 24493, 84151, 81351, 181446, 81366, 25553,
    131398, 176524, 66092, 147887, 36261, 241322, 154183, 87552, 42548, 119258, 284438, 58668,
    28689, 220387, 160727, 350936, 44582, 139869, 149533, 113335, 236357, 350568, 266270, 314170,
    196339, 310668, 311766, 134542, 317938, 326890, 277611, 274227, 269532, 205350, 53869, 135882,
    119681, 246812]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [82017, 40275, 246900, 114053, 261603, 224033, 129934, 127144, 144231, 120077, 287226, 219433,
    88693, 35684, 76779, 23573, 9425, 76258, 38189, 181314, 59035, 84018, 209079, 83276, 226151,
    112243, 155278, 41375, 41191, 1157, 1682, 161736, 100590, 146900, 302574, 147304, 41676,
    231213, 147779, 131398, 112629, 185651, 93833, 195375, 87552, 93909, 28113, 1544, 53992, 1421,
    223586, 219586, 152023, 64196, 88674, 314641, 76581, 120844, 290412, 12345, 152056, 3484,
    177212, 137719, 223410, 56481, 54436, 24493, 65533, 84151, 81351, 138402, 156575, 267662,
    25553, 234922, 93209, 155359, 119258, 309524, 32083, 185804, 12896, 132185, 118490, 257279,
    44582, 353991, 139869, 107724, 163803, 149533, 195705, 309932, 273821, 72408, 346081, 311766,
    283841, 141742, 134542, 205226, 338407, 314261, 27053, 347334, 317938, 281166, 326890, 62003,
    73853, 269532, 53869, 302043, 355410, 246812, 126896]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [82017, 230814, 127017, 63160, 54792, 114053, 30929, 225999, 120077, 219435, 119925, 152850,
    31125, 575, 9687, 63576, 98455, 88693, 82078, 146717, 35684, 76258, 181314, 80434, 23573,
    84018, 198131, 105901, 209079, 226151, 10271, 104429, 1157, 155311, 248694, 2165, 314738,
    232034, 147304, 57869, 109942, 93833, 152155, 93909, 51658, 1544, 53992, 1558, 112243, 1421,
    76228, 223586, 321442, 236829, 65680, 117961, 100590, 146935, 32224, 152056, 261890, 3484,
    3494, 30405, 183048, 65455, 147197, 136227, 84151, 138402, 156574, 191701, 234922, 101656,
    112629, 185985, 154183, 43824, 83876, 165572, 195375, 68059, 59035, 166655, 130570, 132185,
    257279, 139869, 175975, 355340, 149533, 113335, 341285, 191458, 346081, 124904, 279507,
    283841, 350694, 314261, 199370, 135882, 131316, 302043, 82004, 126922, 169893]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [54783, 27516, 82017, 30929, 37553, 75442, 50681, 63120, 63160, 251510, 246900, 33531, 91486,
    75548, 109549, 114053, 144231, 50793, 377, 52941, 158869, 33596, 88733, 80238, 163206, 80253,
    160454, 209079, 88421, 9362, 27961, 98455, 31125, 9669, 34809, 120077, 85345, 170015, 9687,
    232542, 28021, 52538, 262247, 31247, 173123, 127231, 88410, 111858, 88693, 185096, 1421,
    226151, 63849, 9976, 155311, 120353, 240807, 80434, 89261, 38596, 41271, 76505, 10622, 10477,
    266919, 10977, 164649, 35684, 33880, 86925, 173160, 23573, 197693, 55589, 1544, 104486, 64502,
    23604, 120288, 129861, 112243, 1589, 181314, 83307, 76544, 53992, 27852, 63967, 91909, 236617,
    76258, 248716, 173234, 3484, 137805, 58930, 14712, 225141, 347644, 51658, 1637, 89342, 64196,
    252583, 261741, 65866, 243430, 261890, 146994, 56481, 92238, 297381, 270289, 181549, 223690,
    32425, 215864, 87282, 186293, 283140, 91136, 32083, 173662, 185834, 323277, 25085, 101091,
    113792, 223586, 91935, 30199, 64517, 88674, 54010, 197798, 156017, 111104, 118037, 161736,
    173389, 30237, 101030, 314738, 42151, 152733, 85932, 147304, 57002, 320528, 84151, 296894,
    214045, 138402, 115110, 222416, 226886, 207469, 93833, 15450, 84242, 67926, 132444, 195375,
    225126, 209149, 267632, 156247, 138661, 206635, 152263, 34403, 111624, 78674, 43689, 106721,
    333536, 52135, 25912, 181628, 15512, 68412, 166655, 119288, 15526, 130570, 89881, 84018,
    243845, 43047, 14148, 171008, 219586, 31834, 219713, 99726, 156034, 155227, 147018, 102428,
    92092, 65196, 176448, 155868, 98820, 100590, 314641, 242258, 65299, 240316, 196618, 271127,
    155540, 42119, 76931, 25233, 200308, 152056, 37914, 265363, 196626, 48554, 153744, 112376,
    173258, 176431, 81328, 200858, 104873, 143310, 122005, 43267, 263345, 138043, 57993, 37381,
    340908, 105125, 252865, 13180, 267662, 243526, 234922, 176524, 101656, 185972, 203167, 165572,
    43500, 175772, 42547, 86096, 138907, 114630, 155359, 105506, 261301, 59035, 171546, 240433,
    114809, 132151, 122653, 92445, 106649, 171671, 257406, 177183, 231237, 136320, 68386, 261938,
    82697, 94125, 49745, 156007, 132185, 67521, 131881, 3204, 249655, 309212, 107265, 352528,
    190547, 353991, 139869, 244586, 355437, 32816, 322259, 149533, 101995, 227984, 189359, 186739,
    193228, 351389, 233526, 228175, 280281, 339887, 235264, 325715, 143642, 17758, 341285, 270047,
    228495, 281982, 336571, 150115, 124232, 268539, 355448, 273784, 315653, 191458, 72408, 143701,
    289714, 176035, 143719, 355464, 268691, 346060, 124645, 163257, 18730, 346081, 204836, 311598,
    268996, 179679, 355483, 46526, 279507, 265888, 335847, 283841, 339941, 245845, 83044, 285056,
    229189, 135834, 350325, 205226, 299003, 305875, 314261, 27053, 347334, 29642, 279577, 281135,
    281166, 326890, 355401, 9052, 175051, 62003, 246096, 333182, 130851, 199370, 250651, 108056,
    188101, 213425, 347884, 281244, 126280, 113455, 302043, 108598, 133288, 343673, 248543,
    325280, 286681, 195113, 337457, 126896, 169893]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39, 230814, 55014, 75524, 90936, 225999, 127057, 242817, 27541, 83523, 48301, 63576, 223560,
    82078, 271, 235953, 314629, 30005, 109522, 31147, 37882, 38705, 64178, 104544, 23406, 43566,
    240883, 260728, 202546, 31594, 781, 146597, 105901, 75622, 1003, 84050, 1558, 10271, 221780,
    22844, 23044, 51321, 134154, 63922, 266016, 10227, 183191, 127601, 154006, 165158, 238169,
    196216, 234979, 170456, 302556, 164970, 3494, 78201, 77451, 3801, 152155, 4627, 42578, 39641,
    171720, 207341, 198131, 76779, 80480, 91040, 86872, 38510, 127440, 134932, 1630, 63831,
    321442, 2280, 100979, 138005, 161058, 155693, 290942, 185875, 117980, 146935, 32224, 173429,
    261867, 177216, 191676, 152014, 152908, 171264, 66005, 105042, 109942, 25348, 173513, 185351,
    185364, 104751, 156574, 251677, 128221, 191701, 226845, 185957, 181714, 66692, 137851, 185985,
    154183, 122350, 101760, 183329, 249347, 112752, 114598, 68059, 235719, 159623, 115591, 161849,
    58632, 25983, 219909, 107630, 178521, 175975, 94868, 254062, 186733, 70795, 352220, 26271,
    296771, 129779, 309986, 327776, 157623, 355362, 354438, 259849, 352797, 179649, 282621,
    228916, 135817, 285017, 317899, 351288, 350694, 292614, 107807, 97574, 327020, 131316, 355410,
    209009, 82004, 117696]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39, 27663, 119821, 27780, 129934, 90936, 242817, 127057, 27541, 271, 129944, 235953, 52769,
    155516, 223560, 104103, 152869, 64270, 257548, 781, 131080, 31147, 200890, 64178, 28447,
    23406, 260728, 38191, 252627, 127487, 154006, 146597, 67504, 1003, 76779, 24283, 155278,
    221780, 41375, 22844, 109712, 91040, 266016, 35571, 10227, 134611, 183191, 159348, 241657,
    234979, 171211, 170456, 290412, 164970, 13040, 50449, 54436, 147320, 173513, 171307, 251677,
    137868, 3801, 87552, 42578, 119258, 207341, 293922, 84050, 131666, 56103, 104373, 63922,
    76608, 41191, 127440, 202546, 1630, 275326, 165197, 1737, 51184, 2280, 100979, 138005, 161058,
    155693, 117980, 50344, 263311, 2547, 120683, 176402, 76581, 224869, 12345, 191676, 152014,
    223410, 66005, 105042, 25348, 231213, 156575, 128221, 226845, 222378, 185957, 181714, 185651,
    13486, 183329, 216038, 249347, 138226, 146005, 166337, 112752, 4627, 36394, 114598, 42620,
    266968, 248748, 185804, 25949, 58632, 284824, 4844, 25983, 261755, 219909, 287441, 313745,
    300741, 295401, 301971, 280220, 163803, 118718, 254033, 186733, 352220, 129779, 348725,
    327776, 157623, 355362, 316813, 259849, 352797, 18771, 221035, 141742, 8807, 169163, 134542,
    194416, 285017, 338407, 20228, 9033, 73941, 327020, 50094, 196063, 355410, 209009]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [230814, 127047, 75520, 129944, 90936, 169987, 127057, 27780, 91408, 225999, 82059, 27541,
    129934, 54955, 275234, 119876, 29955, 48301, 109522, 99563, 230825, 230638, 246912, 9244,
    104103, 152869, 131644, 76018, 52769, 76221, 10564, 231046, 35550, 200890, 104544, 235646,
    75639, 229982, 64003, 240883, 260728, 243088, 134205, 64271, 175662, 221782, 109712, 75827,
    76174, 781, 302556, 13040, 54668, 131666, 56103, 24283, 104968, 10271, 155278, 51313, 91040,
    127440, 83339, 37942, 35571, 64178, 221483, 56181, 38191, 127487, 112020, 159348, 326497,
    64938, 120683, 222498, 12345, 29017, 50449, 54436, 226737, 147362, 85648, 39641, 207341,
    76779, 31289, 80480, 77198, 27856, 104373, 86872, 41191, 1498, 226104, 206307, 10634, 88947,
    93578, 290942, 11548, 263311, 222343, 76581, 224869, 290412, 191676, 152014, 56947, 137765,
    185295, 316755, 104751, 156575, 200283, 216038, 249347, 201381, 146005, 112752, 36394, 138679,
    115392, 249133, 66319, 266766, 327547, 77710, 13904, 66347, 200965, 235719, 248748, 185796,
    25949, 154428, 290419, 67474, 203718, 115601, 219909, 93478, 5140, 253664, 16186, 201791,
    285629, 238593, 302403, 198533, 216514, 300741, 295401, 70594, 163803, 118718, 208274, 352220,
    26271, 296771, 348725, 157623, 174537, 336430, 152405, 303252, 168334, 355362, 326785, 282621,
    141237, 199189, 248427, 19959, 311681, 49231, 239592, 61589, 135817, 134542, 292614, 73941,
    327020, 50094, 281251, 355410, 199918, 355493, 322810, 209009, 234797]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [39, 230814, 55014, 75524, 90936, 119876, 91408, 169987, 225999, 27541, 75510, 48301, 29955,
    55005, 223560, 246912, 257555, 152869, 131644, 10564, 63576, 38705, 76221, 30005, 109522,
    37882, 54639, 10271, 243088, 155258, 240883, 221780, 104544, 31594, 154008, 112020, 175662,
    302556, 1003, 24283, 51321, 75827, 35571, 10227, 23406, 56177, 120285, 183191, 165158, 64938,
    170456, 290412, 147320, 12437, 77451, 147362, 87087, 54668, 93398, 171720, 57558, 163658,
    105901, 236120, 76779, 80480, 131666, 320525, 77198, 76333, 104373, 86872, 38510, 76367,
    134932, 64178, 64741, 321442, 93578, 100979, 138005, 155693, 290942, 152045, 196216, 215327,
    2547, 43166, 32224, 77352, 222498, 247371, 30405, 162745, 261867, 322983, 54436, 197711,
    171264, 185295, 173513, 185351, 185364, 104751, 156575, 135117, 226737, 138476, 185985, 83888,
    58861, 183329, 67913, 249347, 201381, 135270, 39641, 15024, 165929, 161849, 67474, 58632,
    300271, 115601, 48962, 219909, 201055, 285629, 319335, 90617, 295401, 178519, 16945, 175975,
    94868, 139982, 118718, 26271, 296771, 303252, 168334, 354438, 259849, 152493, 235874, 282621,
    292614, 163987, 107807, 278326, 131316, 338521, 62725, 209023, 136868, 234797]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 54792, 30929, 230814, 82017, 75442, 63160, 119897, 63120, 246900, 75524, 104122, 109549,
    119876, 80238, 249198, 219445, 55014, 75548, 209079, 261604, 158869, 34760, 119925, 91408,
    225999, 214862, 75622, 88733, 75510, 257329, 85353, 88421, 9362, 120077, 27672, 30005, 111877,
    85367, 80335, 232542, 83243, 575, 48301, 136633, 37882, 31247, 9976, 63576, 226151, 281745,
    146717, 23027, 85843, 31125, 164517, 120316, 314629, 109522, 98455, 53923, 54639, 76323,
    64178, 41271, 181314, 80434, 31594, 10599, 49616, 55591, 51321, 134154, 127460, 88693, 155311,
    10347, 223560, 76779, 38705, 221780, 38510, 30166, 76424, 252583, 164649, 137341, 183191,
    206942, 89088, 127601, 129977, 23573, 76544, 51658, 80480, 10271, 51139, 23044, 134932,
    241172, 136904, 104544, 76258, 120285, 137323, 35684, 41167, 154008, 261741, 32041, 120727,
    1558, 120635, 55736, 63967, 64196, 10227, 236617, 23406, 10483, 323355, 65299, 215327, 314738,
    175662, 81239, 302556, 162745, 109942, 104751, 198187, 83888, 152155, 132444, 93909, 135270,
    215864, 87282, 29190, 222482, 115354, 39641, 159280, 283067, 68907, 105901, 1003, 240883,
    53992, 112243, 1589, 23838, 55746, 223586, 64502, 91935, 145531, 35618, 290770, 86925, 24317,
    219713, 165158, 156017, 65144, 224078, 65196, 152045, 191618, 185256, 196216, 155542, 152733,
    170456, 32224, 103843, 152056, 261890, 261867, 147304, 177216, 171264, 215533, 252747, 320528,
    84151, 56618, 181549, 37381, 147362, 171320, 195375, 215884, 14712, 114654, 287291, 28623,
    128549, 114705, 106499, 263412, 136320, 91150, 272929, 32083, 93398, 171720, 15512, 165929,
    284654, 127962, 25994, 236120, 166687, 23595, 1498, 63816, 64741, 88674, 54010, 33861, 50913,
    31826, 176444, 181469, 99726, 1714, 238169, 11481, 321442, 236829, 137961, 28466, 92092,
    93578, 175597, 290942, 98820, 215283, 100590, 313365, 308634, 42119, 101030, 42151, 25233,
    229992, 65866, 77352, 173429, 165389, 30405, 322983, 284561, 196626, 146994, 197711, 48692,
    66005, 200198, 121430, 153744, 65530, 112376, 270289, 173258, 173513, 210034, 214037, 156574,
    135117, 105125, 192135, 80707, 186175, 267662, 89693, 297710, 176524, 241288, 101656, 66092,
    14356, 185985, 154183, 122350, 161706, 93833, 165572, 93870, 84242, 57451, 155359, 290698,
    243694, 343897, 222606, 121811, 202716, 15024, 68412, 166655, 261938, 161849, 90410, 89881,
    220360, 94125, 156007, 132185, 58632, 251179, 198131, 159645, 67521, 48962, 131881, 219909,
    44085, 328792, 209453, 336195, 309748, 224121, 346827, 90617, 107265, 285670, 355515, 210329,
    355522, 149329, 306482, 139869, 175975, 107684, 221678, 182242, 70629, 291466, 348348, 167776,
    139982, 163826, 295050, 70795, 186739, 315477, 26271, 17200, 178696, 304199, 144421, 296771,
    351389, 280283, 339887, 336295, 6533, 325715, 143642, 193694, 130662, 299908, 355540, 17925,
    45960, 163017, 163032, 143719, 187375, 124644, 354438, 336442, 259849, 152493, 319593, 346329,
    163257, 18722, 124892, 295905, 39945, 282621, 46526, 179731, 355567, 335847, 231281, 318837,
    172314, 130181, 355573, 279552, 330347, 285017, 299003, 350694, 310679, 163987, 107807,
    199356, 199370, 308354, 250651, 108056, 278326, 131316, 302043, 108598, 246486, 264859,
    206688, 142475, 240014, 136868, 126896, 355597, 169893]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [54783, 22306, 127017, 27482, 22396, 9122, 50681, 9463, 82078, 377, 102339, 214809, 83192,
    242893, 22714, 27929, 30965, 235953, 89261, 63204, 80253, 23213, 102384, 28367, 88875, 1157,
    202556, 111910, 88461, 100905, 80566, 55559, 169975, 51676, 803, 55492, 197693, 31147, 80387,
    1651, 136686, 1421, 28409, 38596, 248694, 118920, 80832, 164970, 65983, 42578, 333536, 181628,
    159623, 262721, 129861, 104924, 28721, 185206, 30145, 23844, 55793, 120617, 76367, 10477,
    35835, 63849, 236594, 250934, 83747, 64784, 3237, 165181, 156034, 225722, 311883, 109908,
    200210, 332940, 247073, 257580, 196618, 2548, 154125, 285152, 50458, 226540, 183219, 137387,
    226201, 48658, 38986, 348188, 263345, 181527, 131398, 83876, 171334, 58449, 106250, 249346,
    58930, 66948, 106321, 68386, 174019, 14052, 173673, 243845, 53016, 138841, 251542, 44034,
    167006, 353020, 107630, 280215, 352215, 6844, 327776, 236640, 351449, 282181, 203012, 335962,
    169142, 8950, 281244, 135882, 328135, 354760]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [54783, 114053, 27482, 127017, 251510, 50681, 9463, 377, 9669, 214809, 242817, 170015, 262247,
    103790, 160454, 9282, 224042, 235953, 242893, 82078, 29955, 89261, 80253, 102384, 88875,
    76221, 22844, 202546, 10977, 120201, 55493, 31147, 82311, 1157, 23604, 38596, 226104, 248694,
    197693, 80832, 164970, 57869, 58930, 4627, 43566, 42578, 333536, 52135, 159623, 14052, 1637,
    1651, 89342, 1421, 76608, 10477, 35835, 63831, 63849, 803, 33880, 156034, 225723, 65680,
    200210, 117961, 170582, 257580, 337686, 196618, 146597, 85932, 3494, 183048, 137387, 297381,
    105042, 263345, 181527, 191701, 226845, 83876, 36383, 209149, 25912, 181628, 68386, 49745,
    243845, 251542, 323277, 107630, 352528, 353991, 208281, 186733, 327776, 275527, 355362,
    319557, 160278, 355483, 323194, 317899, 281244, 135882, 133288]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [54783, 22306, 114053, 22396, 251510, 377, 33596, 169987, 9669, 257555, 214808, 152869, 163206,
    170015, 89257, 131644, 144231, 29955, 30965, 31147, 127227, 102384, 28367, 10564, 243088,
    155522, 27929, 160454, 169975, 80253, 120201, 197693, 54668, 83307, 155258, 80387, 1544,
    136686, 23604, 38596, 111149, 83747, 112020, 82398, 64938, 87087, 223690, 32425, 67368, 52135,
    181628, 119288, 163658, 129861, 55005, 28721, 1637, 320525, 89342, 1421, 55793, 86872, 76367,
    219586, 63831, 55895, 63849, 120288, 64784, 215232, 200210, 215647, 170616, 43166, 285152,
    226201, 297381, 263345, 226737, 58026, 252865, 207469, 138591, 58449, 307495, 109962, 68386,
    49745, 57558, 323277, 30125, 14148, 215964, 201055, 322107, 201062, 91270, 295401, 280215,
    79077, 353991, 249886, 72408, 289714, 158455, 350325, 126847, 234797]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [22316, 214796, 27482, 127017, 22396, 51077, 9463, 82078, 169987, 102339, 119952, 214808, 29955,
    152869, 30965, 83414, 163206, 40855, 113758, 22714, 336, 83192, 242893, 100905, 169975, 80245,
    23213, 27608, 22732, 63303, 102384, 28367, 88461, 267335, 243088, 80566, 28721, 51676, 803,
    55492, 226294, 170582, 34835, 63386, 155258, 1651, 320525, 136686, 127405, 104429, 134898,
    336151, 118920, 332940, 38986, 181527, 42522, 32425, 106250, 53496, 253321, 137008, 67368,
    52135, 262721, 303874, 129861, 9397, 55005, 104924, 80387, 131666, 77199, 27856, 55793, 41245,
    76367, 104475, 28781, 226104, 250934, 64784, 165181, 225722, 104576, 311883, 109908, 294853,
    65680, 200210, 64938, 247073, 257580, 287108, 39241, 50458, 226540, 65983, 183219, 153597,
    236677, 297381, 48658, 76724, 311897, 348188, 213780, 263345, 36008, 226737, 58072, 58449,
    109962, 266143, 206409, 174019, 57558, 251542, 163658, 215964, 167006, 353020, 257734, 171894,
    91270, 280215, 353991, 352215, 336552, 355608, 337113, 6688, 203012, 91324, 344922, 335962,
    169142, 350325, 210528, 288678, 135882, 328135, 354760, 234797]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [54783, 90926, 40771, 37553, 102356, 90936, 54830, 127057, 221455, 129944, 9244, 27663, 251510,
    99563, 209079, 129861, 163382, 52941, 158869, 9362, 224033, 34835, 129934, 261603, 129882,
    103403, 9425, 127277, 31036, 63451, 211019, 164450, 230624, 88408, 111858, 170015, 241991,
    314615, 9789, 91521, 34809, 250768, 134134, 76102, 89261, 86008, 134048, 99583, 35684, 137257,
    309381, 183865, 173234, 50405, 111967, 10477, 88441, 28113, 28719, 41375, 113792, 100944,
    91040, 104486, 56073, 10090, 222194, 260728, 27852, 23595, 215092, 35571, 10977, 237118,
    30195, 82378, 104244, 197662, 338658, 76505, 134205, 10347, 206077, 206307, 223615, 170143,
    133980, 29994, 64380, 35361, 89377, 252621, 781, 76779, 247008, 143097, 240241, 10768, 172831,
    40414, 31289, 25085, 10554, 22844, 1245, 76648, 276312, 40338, 181314, 77170, 41191, 164713,
    243015, 38191, 56233, 63922, 91905, 35391, 219698, 55817, 91935, 89342, 155278, 1421, 112076,
    64196, 56103, 101091, 38932, 197798, 275326, 88947, 156034, 276270, 170421, 114221, 104577,
    41512, 232657, 238024, 235030, 118037, 28927, 30237, 56301, 147258, 82533, 161599, 64883,
    65196, 164902, 215283, 81120, 11548, 119099, 224333, 314641, 263311, 98674, 82586, 146582,
    12209, 120749, 170616, 196618, 271127, 226360, 90978, 162708, 166125, 2013, 230691, 317430,
    12345, 200308, 37914, 13040, 223410, 316215, 161581, 132287, 78177, 54436, 57026, 40389,
    131185, 185560, 127789, 191688, 65007, 153744, 11907, 57910, 114383, 25348, 143310, 262681,
    13110, 114384, 130051, 241217, 104012, 92833, 131993, 340908, 58061, 234922, 200913, 185957,
    115067, 156157, 243886, 48725, 306222, 253200, 267632, 202538, 48578, 36095, 48806, 132498,
    50015, 203453, 93317, 66347, 156463, 211617, 288976, 122734, 148194, 12861, 166614, 25949,
    43047, 284824, 165123, 14148, 247237, 113070, 89584, 33891, 89646, 89963, 200213, 266040,
    84096, 242258, 236853, 36161, 176796, 103524, 76581, 261843, 290412, 85932, 243430, 316192,
    28944, 146465, 302582, 92800, 89108, 24454, 87426, 11230, 240826, 64967, 196961, 84151, 99659,
    92248, 231213, 133664, 81328, 323251, 43267, 53404, 32271, 138402, 156575, 251677, 77500,
    78268, 112424, 209272, 250317, 251069, 267662, 25545, 147837, 197988, 101633, 253022, 105192,
    181714, 185651, 68546, 93833, 13486, 211342, 221800, 93209, 67838, 54139, 210647, 224356,
    84242, 307495, 25660, 249347, 209149, 36394, 87286, 271210, 101336, 152216, 225141, 58540,
    14745, 261301, 119258, 309524, 39058, 115406, 175674, 25812, 66319, 198074, 89039, 14928,
    266766, 173956, 253129, 175441, 115413, 230736, 123218, 106649, 252370, 106721, 118421,
    148221, 48923, 132575, 91136, 90347, 68845, 32083, 248748, 15512, 119288, 185804, 207341,
    310538, 15116, 347644, 25983, 88577, 155317, 222343, 120786, 176402, 82447, 261741, 51442,
    120964, 152056, 50449, 159408, 191676, 28543, 134987, 249099, 56481, 29071, 42311, 112376,
    87454, 316765, 236885, 266395, 138043, 258750, 206445, 40497, 176524, 57318, 185667, 15322,
    33969, 94180, 192351, 303749, 52596, 57367, 226603, 58336, 54119, 200283, 2909, 48760, 159512,
    38051, 57461, 249373, 25678, 87552, 112752, 51544, 42575, 216062, 154343, 165674, 12686,
    112805, 278013, 156632, 114793, 240433, 283140, 94018, 305929, 135341, 103005, 132608, 285050,
    121892, 340028, 323267, 137731, 105981, 93064, 84180, 14381, 128293, 303125, 145937, 308860,
    40512, 232718, 138140, 232877, 203781, 4540, 226447, 122306, 235548, 2824, 93160, 58363]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [147996, 112703, 102765, 87274, 58846, 13497, 156261, 341886, 156668, 14045, 53016, 241057,
    160727, 276516, 156731, 336177, 242670, 207585, 319156, 303933, 233048, 274907, 94388, 148442,
    355316, 115819, 274776, 15693, 241753, 313809, 233103, 87733, 314825, 110434, 87746, 244056,
    340624, 148504, 267753, 275929, 139287, 287397, 242169, 34061, 355616, 282405, 331420, 189201,
    159951, 233164, 341905, 355634, 342746, 107210, 339217, 355661, 204104, 257279, 261003,
    329971, 355676, 16207, 201791, 195581, 69824, 266331, 285640, 263710, 116300, 198533, 107265,
    300741, 238666, 195664, 267944, 79009, 16693, 278089, 190505, 52266, 227590, 178349, 16790,
    253943, 94597, 204297, 227662, 355693, 300446, 287648, 355698, 355714, 238718, 253958, 253996,
    119434, 336492, 174284, 238729, 319434, 309012, 313097, 342860, 99193, 278172, 186632, 345963,
    330277, 149313, 352528, 198744, 280220, 327715, 184420, 84600, 216946, 208229, 5763, 273414,
    186663, 36680, 162066, 149432, 155392, 274797, 44726, 163803, 118718, 190588, 149533, 44773,
    217005, 329428, 129752, 222865, 342409, 304195, 341515, 160165, 355742, 305297, 190684,
    276015, 71024, 254192, 317649, 242642, 291638, 59437, 333444, 212449, 347455, 268133, 17508,
    6107, 290203, 268162, 268221, 345508, 340383, 157448, 348725, 324484, 280281, 143611, 261054,
    45342, 335707, 325715, 135500, 309986, 332103, 71636, 210431, 157623, 149844, 289565, 314028,
    324516, 172087, 296804, 72076, 310005, 172153, 285916, 174535, 345189, 336571, 309276, 193872,
    220895, 179089, 152793, 288150, 72271, 266246, 265857, 278822, 99367, 195833, 124339, 190845,
    313483, 301793, 248078, 245229, 329276, 168401, 228665, 268691, 316813, 346060, 206241,
    124502, 355754, 311666, 299484, 268793, 355765, 203379, 314917, 289834, 262492, 293679,
    194066, 187417, 187437, 187452, 18567, 60451, 284454, 352797, 18722, 61165, 282114, 288213,
    96604, 355483, 355789, 310818, 332183, 96799, 199189, 179739, 265888, 201980, 308250, 19347,
    310254, 277358, 339941, 331809, 287021, 245845, 335442, 152686, 312863, 351257, 287038,
    213173, 311681, 335927, 249152, 20003, 49231, 125913, 169163, 134542, 26969, 194417, 317884,
    191029, 145795, 47274, 338407, 61865, 27053, 347334, 355205, 299019, 292614, 326890, 187868,
    81969, 205263, 155440, 234383, 129004, 337382, 223973, 319111, 355803, 230457, 337842, 333182,
    239661, 199356, 343545, 354206, 355817, 107971, 188052, 194506, 20457, 113972, 74092, 97574,
    324087, 330139, 246246, 351483, 327020, 213425, 281244, 286578, 117368, 118754, 74440, 169515,
    324118, 74493, 302043, 108594, 333214, 354238, 235410, 328013, 355224, 175149, 346441, 201228,
    355828, 52449, 355854, 355871, 172995, 229804, 175194, 102129, 339650, 199959, 246651, 281386,
    299318, 195023, 119042, 326320, 221734, 172640, 219248, 113608, 27312, 327115, 109197, 195097,
    169782, 325828, 98104, 235461, 355885, 62843, 246812, 209023, 301993, 343822, 248647, 311022,
    126896, 343716]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 40275, 50681, 27599, 63120, 34187, 106, 88421, 27622, 75568, 49490, 377, 109545, 88733,
    214703, 441, 91468, 232502, 50808, 75743, 54968, 219433, 33736, 80253, 249171, 48264, 85345,
    164276, 232005, 83523, 33620, 33529, 85426, 109560, 172730, 119821, 160454, 102515, 130261,
    137247, 287226, 54393, 64469, 214983, 215061, 75548, 33834, 9669, 234822, 252627, 127144,
    35526, 31176, 34301, 129492, 104210, 55427, 185132, 33880, 55493, 171008, 10365, 117854,
    185061, 258392, 83276, 1279, 183191, 211732, 214837, 40319, 63963, 315101, 10658, 91571,
    77160, 55589, 38723, 104540, 23406, 104400, 64270, 1003, 164687, 51159, 1220, 76608, 127440,
    103509, 188680, 28447, 83307, 84050, 28392, 30143, 120321, 249223, 114167, 152023, 38596,
    221535, 203772, 66092, 4340, 34448, 127347, 131666, 101401, 55974, 215139, 23604, 89411,
    37953, 164653, 86908, 170534, 165197, 164029, 102420, 112266, 170549, 176392, 222525, 99742,
    263333, 101244, 252753, 83849, 128221, 25553, 156190, 271323, 58926, 4627, 43566, 333536,
    39741, 118444, 243845, 58632, 261749, 201732, 118490, 120131, 225842, 120597, 34850, 63794,
    1630, 64517, 23286, 1306, 85447, 196983, 221544, 25104, 119756, 65670, 114302, 43116, 176448,
    257358, 173358, 92657, 131890, 120935, 146597, 171211, 236588, 65866, 138022, 226535, 130463,
    196626, 3558, 92238, 121101, 316999, 202591, 226399, 270289, 215374, 81351, 181446, 81366,
    252865, 36225, 226845, 88992, 66074, 176529, 293875, 137851, 137868, 226886, 232721, 67770,
    36056, 3782, 154326, 138226, 3865, 52040, 110193, 58930, 58991, 148059, 93932, 114594, 138661,
    94217, 138922, 48787, 115319, 90387, 68386, 177469, 4758, 297555, 12896, 216124, 49745,
    145585, 185834, 67504, 4844, 84040, 293922, 67583, 14163, 104933, 230685, 35835, 202546,
    89559, 55684, 41215, 170401, 99726, 65103, 51205, 77270, 185875, 65210, 235970, 196260, 42080,
    65747, 166006, 54077, 130311, 171090, 41441, 173389, 90037, 225097, 234979, 91977, 164970,
    131523, 152014, 235694, 146994, 31729, 155899, 51832, 121430, 64955, 104861, 24493, 176431,
    296894, 285147, 201650, 207248, 226850, 67678, 247522, 306206, 114474, 276223, 81396, 147887,
    153624, 102740, 132384, 237314, 252910, 211036, 66834, 93103, 222438, 110075, 138158, 14518,
    66879, 128366, 267583, 42497, 34579, 98976, 338079, 262578, 102251, 207469, 223690, 106187,
    203167, 88738, 43525, 175772, 58950, 215567, 138679, 284438, 87676, 68412, 112979, 224465,
    68458, 3157, 127947, 32596, 216136, 201502, 133840, 40574, 28689, 341025, 78911, 334720,
    244035, 115918, 274941, 312026, 192658, 276568, 212065, 306332, 348215, 341635, 343075,
    297880, 320395, 244275, 148740, 353430, 49777, 355902, 44232, 91265, 347717, 44582, 301971,
    139817, 332025, 190531, 26220, 227935, 318789, 278187, 70710, 332377, 295053, 186733, 101989,
    186739, 344933, 351389, 285742, 340535, 285763, 309932, 135484, 271620, 187320, 202878,
    202881, 273881, 254668, 273905, 153422, 163255, 311598, 224637, 330799, 277245, 326860,
    254883, 311325, 221035, 141260, 125297, 168753, 141742, 79851, 8807, 183132, 285017, 298970,
    351288, 281115, 176140, 274223, 296111, 351723, 355917, 97539, 269532, 130851, 195992, 299111,
    352755, 205870, 74071, 188101, 266886, 97800, 338541, 113455, 318518, 142372, 213460, 325240,
    109281, 297261, 109383, 117696, 324203, 310524]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [75376, 22266, 75442, 22282, 75469, 144821, 114053, 27911, 100783, 119849, 271, 63258, 235953,
    75622, 219459, 37882, 22507, 242964, 86652, 54382, 248687, 136154, 226099, 154006, 9356, 9766,
    38710, 76340, 1282, 104326, 175418, 130527, 200162, 23044, 104429, 1159, 1059, 100960, 129468,
    247042, 76122, 76375, 63849, 64044, 76946, 127810, 42401, 102690, 163528, 14052, 222167,
    164756, 63881, 80480, 130290, 10122, 129558, 38767, 266016, 219636, 219656, 104352, 65115,
    104980, 161287, 117980, 128075, 82608, 226547, 121067, 56541, 173258, 240355, 200858, 24555,
    111653, 106002, 215756, 316779, 235712, 58668, 220387, 165980, 99095, 227145, 107724, 350568,
    314170, 18771, 169282, 205350, 175310]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [75376, 235629, 75469, 22282, 35265, 27780, 704, 91384, 9356, 63258, 99640, 22610, 242964,
    100783, 49544, 155146, 86652, 54382, 127047, 63183, 103769, 22507, 98438, 188692, 119849,
    40955, 152857, 38710, 76340, 175458, 100960, 1282, 104352, 89123, 175418, 130527, 27541,
    136154, 10122, 1059, 241174, 1091, 247043, 1510, 76375, 64044, 206082, 243223, 219956, 238066,
    177269, 163528, 115163, 211427, 200890, 164756, 50941, 23664, 170303, 109712, 75902, 76228,
    38767, 129468, 63831, 117998, 219654, 76172, 165141, 207064, 88979, 302187, 154254, 271154,
    53301, 284398, 181413, 128023, 114326, 173258, 42401, 53416, 24555, 102690, 337518, 215756,
    66672, 13299, 316779, 3669, 235712, 58668, 99095, 291053, 222626, 278907, 227145, 195727,
    350568, 342934]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [75376, 235629, 22282, 27563, 144231, 134802, 27780, 235646, 246900, 91384, 704, 163206, 75637,
    214878, 22610, 100783, 49544, 127047, 155146, 63183, 114053, 86652, 146819, 136154, 9339,
    50226, 188692, 31630, 76462, 257548, 119849, 104103, 38710, 100960, 1091, 145697, 89123,
    206082, 130527, 27541, 103769, 99624, 175458, 219586, 247043, 76631, 163528, 28102, 224968,
    130290, 75902, 129468, 1510, 221483, 219654, 275108, 1737, 311026, 105011, 53291, 53301,
    128023, 232041, 173258, 42401, 53416, 316779, 115163, 14397, 155335, 226917, 36044, 81550,
    15087, 327563, 350044, 70959, 268890, 73941]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [22266, 75442, 75469, 27780, 27563, 246900, 163206, 83107, 114053, 27911, 104103, 144231, 28102,
    219459, 164326, 240178, 170270, 235953, 129509, 9339, 91641, 10420, 1282, 127047, 136154,
    119849, 231693, 64167, 63849, 176744, 27541, 9766, 222167, 200162, 1105, 234871, 63881,
    100960, 219586, 241174, 247043, 76122, 1510, 88693, 219636, 161287, 173429, 12377, 56541,
    320528, 127810, 42401, 238066, 163528, 29168, 156247, 265317, 99095, 200890, 54541, 1544,
    80480, 28382, 80772, 104373, 109712, 76433, 266016, 248716, 219654, 1682, 85578, 159348,
    88979, 302187, 271154, 50344, 152725, 224869, 170456, 81264, 226547, 121067, 173462, 147320,
    24476, 336793, 127838, 173258, 121190, 111652, 13299, 32305, 146005, 93909, 152168, 2944,
    59045, 89881, 84018, 90441, 165980, 163714, 285348, 287441, 207884, 227848, 107724, 282591,
    72408, 355127, 257807, 314170, 72653, 268890, 303001, 194200, 280873, 283841, 73941, 129050,
    229403, 197161, 50094, 327861, 344984]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [75376, 39, 235629, 50681, 22282, 35265, 80199, 27599, 119849, 34187, 88421, 129379, 249171,
    134802, 127047, 232005, 232502, 27541, 27622, 75743, 377, 91384, 704, 441, 22436, 80245,
    155146, 33529, 137247, 63183, 22610, 54393, 85426, 27780, 54342, 102515, 152857, 49544, 31176,
    119821, 35526, 297371, 89205, 33834, 76462, 250462, 129492, 33880, 35353, 175458, 34301,
    188655, 117854, 76543, 40955, 155474, 252627, 211732, 29946, 103769, 22507, 127144, 40317,
    38710, 1220, 82225, 275108, 104933, 28392, 30143, 55792, 100960, 247043, 1510, 188692, 206082,
    185132, 1003, 34448, 88875, 83736, 1052, 170303, 63963, 76608, 1081, 89559, 1279, 1091,
    221483, 23286, 164653, 146819, 76172, 181446, 66092, 247522, 130527, 58632, 201732, 77160,
    55589, 50941, 101401, 34850, 64699, 104373, 109712, 75902, 127440, 129468, 104540, 23915,
    76631, 1306, 104400, 64270, 219956, 221535, 188879, 247150, 263333, 81351, 153005, 78254,
    238066, 128221, 81366, 177269, 283036, 207248, 215756, 88992, 67678, 132384, 258776, 163528,
    115163, 4276, 48987, 200890, 164756, 83307, 224968, 1355, 87370, 215139, 120321, 249223,
    230685, 173184, 38767, 37942, 41215, 63794, 134611, 64517, 89409, 37953, 117998, 173694,
    159348, 35870, 111261, 99726, 164029, 89716, 1737, 196983, 287332, 221544, 104594, 102420,
    311883, 25104, 207064, 112266, 43116, 65210, 105011, 196260, 42080, 65747, 131890, 54077,
    236195, 53301, 41441, 308650, 128023, 90037, 146945, 35950, 252421, 232041, 146597, 152908,
    152117, 3558, 65993, 92238, 135093, 24493, 202591, 226399, 215374, 185948, 129643, 50649,
    42401, 121238, 53416, 226850, 337518, 276223, 13299, 32304, 137868, 316779, 237314, 252910,
    155335, 138158, 235113, 3669, 226917, 42497, 106147, 185759, 185779, 15422, 34579, 14010,
    68386, 4758, 297555, 118444, 32596, 165943, 30307, 40574, 67583, 14163, 118490, 249528,
    258948, 113083, 69211, 78911, 244035, 318545, 309573, 347414, 309585, 15829, 312026, 240508,
    195705, 217096, 149604, 299739, 290211, 302688, 334045, 71448, 86174, 284718, 270794, 273905,
    153422, 158763, 143792, 343488, 343506, 286451, 296137, 351723, 97539, 269532, 199341, 136498,
    343564, 199405, 130973, 195188, 109383, 117696, 310524]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [63120, 109545, 100783, 214878, 242964, 33579, 54382, 63244, 246900, 214703, 63258, 22576,
    85345, 50800, 109560, 76375, 131578, 10658, 183191, 55427, 86908, 9356, 91019, 76340, 113847,
    316999, 145740, 243845, 91571, 171008, 1059, 35835, 119740, 152023, 1630, 23406, 119112,
    65670, 176448, 207177, 284398, 120935, 122853, 39005, 307431, 165550, 24555, 240839, 293875,
    190258, 186191, 226886, 93103, 39741, 153981, 185834, 58668, 261749, 222626, 341025, 227145,
    334720, 350568, 311598, 293693, 130851, 195992, 352755, 205870, 297261, 248888]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [100783, 232484, 91352, 214878, 91397, 63318, 28345, 119947, 33579, 63244, 129902, 54382, 31084,
    31201, 190017, 63258, 50800, 109560, 252606, 9356, 75637, 76419, 23144, 10881, 164293, 55255,
    76340, 119740, 41404, 183191, 113847, 284398, 131819, 222361, 101252, 112603, 131578, 37655,
    51649, 91019, 120436, 23664, 35835, 48379, 1630, 183021, 165141, 164849, 226527, 235772,
    82631, 127813, 39005, 12012, 165550, 24555, 198162, 159216, 58740, 266092, 240839, 161297,
    31923, 77512, 186191, 226886, 262720, 153981, 185834, 32154, 222626, 223787, 328698, 227145,
    334720, 271346, 352890, 128724, 350568, 311598, 293693, 352818, 20257, 331134, 195992, 205870,
    296169, 248888, 348514, 63072]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [144231, 232484, 91352, 63318, 28345, 127231, 119947, 307411, 31201, 129902, 127234, 114053,
    246900, 50226, 252606, 104103, 190017, 131578, 75637, 103438, 55098, 55255, 99947, 23144,
    10881, 9356, 31084, 37655, 164293, 52777, 56194, 30188, 41404, 113847, 133698, 284398, 100395,
    1913, 222361, 101252, 240839, 112603, 51649, 57645, 219586, 48379, 305261, 1715, 215413,
    31729, 127813, 39005, 348187, 127529, 65595, 24555, 237298, 159216, 58740, 161297, 31923,
    77512, 186191, 226886, 2790, 93103, 15087, 32154, 222626, 328698, 227145, 271346, 352890,
    128724, 193306, 350570, 202878, 338333, 20257, 352755, 239744, 248888]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [144231, 63120, 235646, 100783, 232484, 63318, 129902, 114053, 246900, 50800, 50226, 104103,
    9339, 75637, 183191, 164276, 85345, 103438, 55098, 55255, 23144, 10658, 55427, 100395, 66594,
    31923, 112603, 145740, 164293, 84050, 131666, 219586, 48379, 1630, 1715, 164849, 311026,
    164883, 65670, 215413, 120935, 31729, 39005, 348187, 24555, 159216, 161297, 77512, 226886,
    14423, 67770, 98976, 15087, 243845, 185834, 32154, 203919, 327563, 222626, 227145, 113103,
    344933, 128724, 202878, 268890, 311598, 277612, 130851, 352755, 205870, 348514]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [75376, 27516, 22300, 235629, 144231, 9189, 127047, 246900, 40847, 22436, 91384, 27541, 155146,
    33529, 232484, 134802, 129394, 214862, 9219, 164276, 119849, 235646, 9339, 63318, 119821,
    206054, 31099, 441, 129379, 202232, 55098, 232005, 63183, 89205, 27961, 22610, 137247, 127231,
    28021, 318456, 52777, 27780, 114053, 28345, 151950, 129902, 127234, 49544, 235479, 22694,
    307411, 243006, 55255, 52538, 275234, 240178, 103769, 164013, 28102, 33834, 111528, 35353,
    75637, 40319, 76462, 104103, 50226, 188655, 237934, 197693, 10881, 76070, 305261, 23057,
    31063, 22507, 103438, 31084, 164293, 77160, 257205, 120353, 76656, 76543, 40955, 131666,
    24283, 34850, 76631, 23144, 82225, 164198, 117854, 48434, 320525, 50941, 28392, 83736, 30143,
    175458, 64502, 219654, 185132, 99947, 224968, 34448, 88875, 1637, 1544, 104518, 104373, 1052,
    100960, 219586, 30188, 48379, 1091, 247043, 221483, 188692, 1306, 112098, 65747, 326511,
    54067, 176813, 114809, 84370, 122714, 191779, 173981, 200888, 225842, 57645, 1589, 64699,
    31298, 127419, 23043, 230685, 1220, 23885, 34301, 1081, 109646, 55684, 129468, 23915, 89409,
    164653, 35870, 1715, 2332, 172855, 308650, 34388, 100395, 1917, 232041, 48405, 241269, 31918,
    11251, 53416, 144985, 66092, 77512, 112603, 263286, 115163, 235105, 67756, 170800, 38101,
    156405, 171590, 93281, 177451, 172898, 190350, 105791, 68386, 173298, 24197, 93448, 30125,
    83307, 41113, 104968, 55624, 109712, 75902, 63963, 80791, 173184, 37942, 104540, 1510, 134611,
    252583, 37953, 159348, 111261, 89716, 119078, 98778, 321792, 221544, 188879, 232599, 309553,
    105011, 53291, 35934, 136654, 130311, 65299, 53301, 120644, 80902, 121308, 197931, 282986,
    138022, 39250, 224410, 302574, 163493, 102926, 152117, 30251, 31729, 201628, 274875, 215535,
    24493, 28555, 131506, 206365, 31769, 28279, 348187, 176431, 104732, 65612, 24555, 78254,
    128221, 283074, 89672, 159216, 177269, 250959, 161297, 153604, 31923, 185972, 290857, 32304,
    137868, 258776, 163528, 13371, 78299, 43281, 237314, 14409, 39432, 147594, 115224, 2790,
    261490, 90191, 185731, 102478, 106147, 185779, 232891, 98976, 81499, 186293, 203700, 68233,
    68248, 43634, 123084, 92420, 85489, 316353, 341680, 327547, 13904, 170936, 14967, 111624,
    285200, 287369, 43689, 285218, 81550, 15526, 15087, 112979, 67425, 118444, 302622, 43031,
    133840, 4844, 40574, 293225, 28689, 32154, 272973, 203919, 243936, 347188, 327563, 159753,
    216249, 156826, 258948, 113083, 251226, 235167, 207718, 110448, 15829, 210262, 195705, 352890,
    128724, 345072, 247954, 354343, 302688, 212675, 270047, 320966, 26488, 232263, 174508, 196332,
    273830, 7495, 7736, 233882, 268890, 292174, 153422, 338333, 326181, 47029, 172795, 158763,
    9033, 313599, 277612, 347920, 354727, 196084, 327898, 275650, 333681, 316103, 143972, 117592,
    109171, 169723, 240089, 182938, 240121, 47962, 175232, 213657, 126805, 62880, 109383, 310524]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22282, 80199, 35265, 50681, 34187, 48235, 80253, 85426, 75743, 9417, 229982, 232502, 377,
    54342, 88421, 54393, 250462, 143074, 102515, 63337, 27622, 185096, 31176, 38710, 80561,
    173160, 704, 75932, 188680, 10658, 82510, 35321, 105730, 127144, 1003, 104933, 170303, 23286,
    55427, 252627, 221535, 14198, 146945, 272861, 105052, 145740, 101401, 87370, 249223, 99624,
    223586, 41215, 64517, 104400, 91821, 129492, 164029, 200877, 152908, 65993, 263333, 121254,
    283036, 88992, 316779, 14397, 14518, 185759, 36044, 87655, 336174, 42981, 243845, 121908,
    14163, 93478, 139004, 69211, 341900, 217096, 149604, 299739, 71448, 284718, 7530, 273905,
    343673, 325280, 293564, 47860, 130973]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22267, 35265, 22282, 80199, 50681, 91352, 48235, 34187, 169962, 80245, 49470, 98455, 9417,
    232502, 23003, 86257, 127144, 88421, 164394, 31176, 30159, 173160, 704, 27622, 38710, 82510,
    35321, 48181, 54342, 1003, 56194, 23855, 41312, 98532, 104400, 249258, 252627, 302543, 133698,
    105730, 50998, 104933, 87370, 170303, 76810, 1260, 1279, 41215, 64517, 23286, 41404, 164029,
    196983, 221535, 170446, 287332, 35950, 266078, 152908, 146994, 185948, 263333, 127529, 121254,
    58740, 283036, 101252, 88992, 14323, 128278, 316779, 93268, 339792, 336175, 257406, 138794,
    77050, 14163, 309899, 217096, 299739, 212703, 19996, 20257, 354745, 265175, 293564, 341860,
    281622, 195188]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22267, 35265, 80199, 91352, 48235, 246912, 49470, 169962, 98455, 9417, 82059, 146382, 229982,
    200152, 86257, 164333, 23003, 164394, 242941, 31176, 134933, 249258, 35321, 164526, 48181,
    86325, 80557, 23855, 41312, 1480, 55771, 133698, 14198, 80959, 58740, 105730, 115580, 50998,
    56194, 63919, 135064, 159014, 170303, 99624, 75827, 91896, 76810, 119735, 1260, 143113, 53039,
    41404, 1521, 10322, 64447, 170529, 165197, 164019, 243242, 1833, 85408, 266078, 226200, 65993,
    252752, 121254, 241623, 101252, 114437, 147849, 25580, 14323, 241303, 93268, 336175, 138794,
    235719, 92484, 78741, 132185, 121908, 25985, 237754, 306269, 309899, 140120, 212703, 124208,
    354745, 341860, 336093, 175249, 144099, 195188, 248631]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [22267, 50681, 75568, 246912, 80253, 49470, 169962, 229982, 82059, 34794, 98455, 23003, 86257,
    88421, 342886, 54955, 242941, 173160, 155103, 35321, 82510, 105730, 48181, 80557, 56194,
    104933, 23855, 231693, 188680, 104400, 133698, 203860, 90048, 57993, 256929, 145740, 50998,
    64003, 86325, 1578, 63919, 99624, 91896, 119735, 1260, 143113, 64517, 41404, 10322, 64447,
    31834, 287332, 200877, 250293, 251700, 230901, 220058, 266078, 272861, 146994, 86085, 104861,
    65492, 272354, 263333, 11964, 121254, 284179, 15178, 164042, 283036, 88992, 147849, 93268,
    336175, 235719, 78741, 132185, 243845, 271243, 121908, 166687, 139004, 332945, 115771, 309899,
    212703, 124208, 193989, 316869, 46992, 343463, 284999, 73757, 311488, 248543, 293564, 278439,
    175249]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38c0 : List Nat :=
  [27516, 50681, 63120, 144231, 75568, 163206, 246900, 127047, 164276, 27780, 27541, 9339, 27563,
    88733, 235646, 50793, 54968, 33531, 104103, 33596, 114053, 232502, 232007, 219459, 85345,
    50808, 33620, 160454, 80253, 88421, 377, 28102, 75637, 229982, 27961, 127231, 28021, 52538,
    9669, 76462, 64469, 22694, 31201, 188680, 240178, 120077, 83209, 41271, 76062, 127487, 235479,
    152869, 40319, 275234, 170234, 184862, 231046, 197693, 155103, 185096, 38723, 30079, 55427,
    206332, 83293, 55589, 83307, 131666, 99624, 231693, 37280, 188655, 143074, 10304, 91571,
    200890, 104373, 219654, 31630, 237934, 117854, 1544, 171008, 247043, 76258, 23915, 252583,
    241043, 257548, 82510, 35321, 261697, 89906, 54541, 24283, 28392, 64502, 37595, 145697,
    134883, 120353, 1589, 50941, 34850, 219586, 1510, 221483, 120556, 155311, 80561, 240807,
    173160, 1637, 10420, 104933, 63967, 223586, 37942, 104400, 173389, 147304, 263333, 104518,
    109712, 1079, 23604, 134611, 308616, 159348, 155606, 102420, 200877, 176392, 50344, 87172,
    166006, 326511, 170625, 128023, 100395, 155540, 91977, 222525, 261868, 165020, 196626, 92238,
    297381, 104670, 11290, 121190, 104873, 11964, 252753, 53416, 284179, 181549, 13162, 306206,
    156190, 52040, 265317, 114809, 173981, 145740, 176744, 4340, 127440, 38596, 64517, 31834,
    156017, 85447, 1737, 51184, 309553, 111104, 54077, 172855, 101512, 230901, 224869, 220058,
    81264, 65866, 138022, 29017, 154302, 226547, 152014, 137388, 146994, 31729, 12377, 80917,
    86085, 104861, 270289, 176431, 296894, 12021, 252865, 203682, 185972, 290857, 189108, 14409,
    226562, 88520, 253029, 271323, 207469, 223690, 203167, 146005, 86096, 148059, 84287, 152168,
    253064, 105506, 186293, 177079, 13791, 87655, 122714, 43689, 192072, 211428, 68386, 68412,
    15087, 4758, 160684, 67442, 173662, 243845, 165108, 84040, 159662, 118490, 101414, 11150,
    225723, 119078, 89970, 147018, 176448, 66511, 53291, 130311, 41595, 121308, 51832, 25307,
    221575, 102434, 210034, 263345, 15178, 164046, 114474, 81396, 13299, 226886, 132002, 58183,
    122196, 43281, 14397, 207445, 66834, 115224, 232721, 13411, 112473, 243598, 243793, 159237,
    267497, 90191, 36044, 105412, 105424, 98976, 253402, 240430, 39055, 54154, 258805, 166806,
    262546, 145997, 148038, 121711, 110193, 57475, 175772, 58950, 138661, 114630, 200292, 48787,
    81481, 249133, 341680, 309396, 284867, 327547, 34403, 122653, 13904, 170936, 270164, 111624,
    42981, 181820, 136320, 90387, 261938, 112979, 154428, 297555, 84028, 43021, 216124, 49745,
    113019, 198116, 203718, 57603, 121908, 293225, 139004, 203905, 106907, 347188, 327563, 159753,
    69211, 355932, 106983, 285348, 139225, 212003, 320673, 350044, 339175, 275954, 15875, 189220,
    240523, 320712, 175885, 285561, 322083, 285629, 244275, 148740, 116280, 320404, 44168, 44232,
    295401, 347717, 139809, 227848, 332025, 313915, 190531, 190547, 220596, 70555, 295435, 248835,
    70594, 139960, 70710, 5901, 295053, 355938, 174379, 186739, 282591, 70959, 134394, 299743,
    287774, 307828, 284664, 71269, 354343, 327935, 71448, 355957, 283359, 155439, 17758, 212675,
    283415, 270047, 26492, 232263, 272701, 336430, 355448, 84837, 143701, 355112, 187254, 187320,
    143719, 307277, 202878, 268890, 292174, 311598, 205786, 268996, 19090, 224637, 351693, 234177,
    8276, 46526, 309284, 303001, 349295, 311325, 141237, 221035, 316869, 326181, 333502, 158702,
    248427, 73493, 20029, 290766, 218375, 218420, 79851, 350859, 350325, 347318, 97373, 281166,
    274223, 9033, 311488]
private theorem eq38c0 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 4, -1) (1, 0, 1)
  c38c0 = m38c0 := by decide +kernel
private noncomputable def c38c450 : List Nat :=
  [331125, 277638, 296111, 73941, 130851, 129050, 141963, 195992, 79975, 277711, 294612, 197161,
    255277, 239769, 240966, 188101, 288668, 53869, 50094, 97800, 346421, 113455, 133288, 199652,
    327036, 318518, 296309, 199918, 319853, 343673, 248543, 325280, 99472, 209974, 191221, 293032,
    240089, 344771, 98121, 301952, 213657, 109383, 117696, 133964, 355974]
private theorem eq38c450 : m38c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 4, -1) (1, 0, 1)
  c38c450 = m38 := by decide +kernel
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 4, -1) (1, 0, 1)
  (c38c0 ++ c38c450) = m38 := (fastChain eq38c0 eq38c450)
private noncomputable def c39 : List Nat :=
  [39, 75442, 40275, 219433, 63160, 91468, 83107, 164326, 127144, 242817, 151910, 80238, 249171,
    129394, 137247, 109545, 75743, 287226, 75548, 98408, 49544, 109560, 35526, 214983, 234822,
    318941, 54393, 170270, 202232, 91641, 31176, 170064, 214837, 441, 215061, 52769, 28076,
    252627, 10365, 129492, 33880, 119821, 98439, 211732, 129509, 130261, 104210, 258392, 1105,
    1003, 225842, 23406, 85873, 222167, 51658, 234871, 120321, 28447, 315101, 183191, 23573,
    87152, 12889, 130290, 77198, 55974, 164687, 76608, 236617, 37955, 23286, 1298, 64270, 164831,
    161287, 146597, 171211, 173258, 171307, 128221, 88992, 66092, 163458, 32409, 58930, 94217,
    155359, 333536, 52135, 67504, 293922, 82296, 84050, 63881, 321720, 51306, 120597, 101401,
    30143, 215139, 49663, 10196, 230685, 51159, 50948, 202546, 89559, 136904, 104540, 63798,
    219636, 104564, 170401, 164029, 34540, 161080, 25104, 2280, 119756, 100979, 112266, 51756,
    155868, 98820, 90037, 102895, 164970, 41676, 152908, 3558, 173462, 24493, 320528, 127810,
    127838, 200858, 57993, 181446, 36225, 67678, 293885, 241303, 132384, 32305, 137868, 110034,
    88504, 211036, 176573, 31961, 128366, 135234, 3782, 88738, 43525, 138226, 4627, 93934, 138631,
    138679, 29345, 82697, 68458, 130570, 39741, 145585, 57569, 185834, 133840, 40574, 49011,
    291053, 317440, 78911, 323423, 204004, 119338, 300698, 212065, 178140, 297880, 320395, 313745,
    91265, 301971, 139869, 186733, 59495, 309232, 208412, 202881, 355127, 18579, 335847, 125297,
    141742, 8807, 285017, 176140, 62003, 269532, 299111, 237587, 196063, 338541, 327861, 109281,
    136879, 343956]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [75376, 39, 235629, 219433, 40847, 34187, 22436, 134802, 63318, 249171, 119849, 129394, 22610,
    137247, 91384, 75743, 35526, 155146, 63183, 49544, 55255, 48301, 50226, 109545, 54393, 31176,
    214837, 35353, 55098, 240149, 127144, 250462, 33880, 103438, 27622, 175458, 315101, 55440,
    252627, 129492, 119821, 202236, 441, 225842, 1220, 34301, 1091, 77160, 1003, 1355, 30143,
    120321, 100960, 89559, 129468, 23286, 185132, 1715, 100979, 161297, 88992, 66092, 163528,
    12891, 32154, 224968, 34448, 130290, 101401, 215139, 75902, 51159, 76608, 48379, 104540,
    103509, 41215, 76631, 1306, 64270, 164029, 25104, 311026, 2280, 119756, 43116, 65210, 42080,
    65747, 53301, 90037, 146945, 146597, 48405, 102926, 3558, 316999, 202591, 85963, 171307,
    307431, 81351, 65612, 128221, 128232, 67678, 31923, 77512, 115100, 112603, 132384, 316779,
    57304, 31961, 261490, 66879, 210195, 333536, 177469, 58632, 303341, 185834, 93448, 4844,
    30125, 293922, 67583, 94287, 78911, 244035, 329940, 323423, 300698, 149604, 128724, 208430,
    273830, 254668, 273905, 153422, 274203, 277612, 97539, 269532, 205870, 136879, 310524]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [22267, 235629, 22300, 48169, 40847, 63160, 91384, 80238, 48181, 246912, 9219, 48264, 119821,
    129902, 119849, 83105, 119876, 31099, 170270, 54955, 63318, 49544, 230825, 134802, 202232,
    85873, 82059, 55098, 55255, 48301, 52799, 31063, 82118, 342886, 131644, 52769, 30188, 109673,
    80505, 129509, 127144, 441, 27856, 175458, 243031, 109690, 10365, 130390, 55482, 164293,
    50226, 225842, 23043, 173184, 28076, 99947, 86325, 80557, 119735, 55771, 211771, 103438,
    111528, 77160, 76631, 243090, 311026, 12238, 66535, 251700, 1917, 171211, 222498, 39250,
    48430, 30251, 128130, 272354, 200858, 121254, 176813, 57993, 138493, 263286, 14729, 294895,
    24197, 224968, 64003, 76544, 57645, 41113, 63919, 30143, 120321, 76333, 23855, 230685, 34301,
    76424, 48379, 104540, 63798, 164740, 88693, 28447, 117998, 1306, 41404, 91821, 1715, 2280,
    93578, 171057, 51756, 64938, 314738, 243772, 48405, 163493, 152117, 85963, 243526, 161297,
    88992, 67678, 31923, 66092, 112603, 32305, 163528, 258678, 43525, 196841, 3924, 87313, 123084,
    92420, 285218, 235719, 166655, 24927, 82697, 3157, 118444, 133840, 4844, 224488, 30125,
    293922, 32154, 12970, 333377, 94287, 321835, 332960, 287456, 271380, 244250, 253664, 178130,
    238593, 320395, 210317, 313745, 184365, 128724, 284679, 290610, 327226, 303252, 273830,
    355987, 326785, 133119, 97217, 274203, 47387, 281259, 301478, 199640, 354727, 117592, 109171,
    294735, 47962, 175310, 62880]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [82017, 22300, 63160, 91468, 80238, 82059, 83107, 164318, 75548, 151910, 31097, 249171, 246912,
    129394, 170270, 54955, 119876, 137247, 98408, 318941, 130261, 50873, 31247, 49544, 230825,
    48301, 109545, 164326, 214983, 54393, 52795, 10564, 342886, 131644, 215061, 91641, 170064,
    52769, 99947, 64003, 27856, 80497, 98455, 63318, 98439, 219497, 64178, 164570, 129492, 129509,
    87117, 85881, 86325, 112243, 243090, 226104, 66555, 75743, 37654, 51658, 225842, 130290,
    10027, 30178, 211771, 64271, 87152, 39250, 224410, 103438, 1105, 76544, 234871, 63881, 49663,
    222223, 10196, 50948, 119735, 219636, 76631, 56181, 258178, 91821, 171057, 64938, 12238,
    251700, 144169, 222498, 137805, 128130, 127838, 215864, 94217, 155359, 3924, 191784, 294895,
    52135, 39641, 165929, 185834, 115601, 293922, 32154, 38312, 134925, 321720, 41111, 51306,
    63919, 77198, 104968, 64699, 215139, 23855, 129558, 75827, 164687, 51159, 89559, 76424,
    136904, 63798, 164740, 236617, 88693, 104564, 117998, 10634, 1715, 77957, 34540, 164831,
    311026, 93578, 161287, 170569, 65220, 314738, 92141, 48430, 3558, 274875, 316999, 24493,
    272354, 202591, 85963, 200858, 12499, 176813, 57993, 243526, 138493, 147362, 241303, 163458,
    110034, 211036, 31961, 128366, 105366, 81447, 210195, 32409, 32425, 88738, 43525, 138226,
    138631, 156247, 15482, 171546, 77710, 235719, 166655, 24927, 82697, 39741, 156007, 132185,
    57569, 67521, 82296, 49011, 4983, 204004, 119338, 300698, 253664, 249655, 178140, 238593,
    32816, 94881, 71070, 339887, 290610, 86538, 331599, 316836, 339911, 303252, 326785, 254668,
    350891, 204836, 242484, 242512, 125297, 8807, 205226, 284133, 305875, 29642, 277612, 324547,
    281251, 196063, 338541, 199640, 240057, 294735, 293252, 343956]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [22267, 54775, 27516, 22300, 90936, 144229, 27541, 33529, 129944, 164276, 246912, 9244, 82059,
    103395, 48311, 22610, 213, 163382, 104103, 9339, 235646, 54955, 75637, 63318, 103438, 34835,
    129926, 206054, 229982, 31099, 230825, 83209, 63544, 256890, 131644, 55128, 50873, 9669,
    41070, 275234, 164476, 48301, 111858, 242941, 258393, 250772, 40984, 127231, 52769, 99583,
    37280, 127487, 151958, 170234, 164570, 52795, 243031, 80586, 172831, 55564, 55377, 29950,
    164624, 120353, 35391, 38191, 206077, 86325, 54541, 63919, 51112, 101091, 55624, 76333, 1245,
    219654, 56181, 200888, 99947, 41111, 24283, 104968, 164649, 211771, 243090, 119735, 76424,
    64502, 30178, 35571, 38932, 23915, 40414, 75827, 55639, 63967, 231693, 112076, 37942, 55771,
    76631, 64003, 129449, 223586, 63798, 37595, 236696, 31298, 23855, 215092, 82378, 134925,
    164740, 117998, 222224, 98532, 28447, 53291, 121275, 251700, 314738, 232041, 164943, 203860,
    201606, 285152, 81239, 90048, 12345, 121361, 152058, 39250, 121003, 146465, 48430, 230713,
    40363, 40444, 137544, 28543, 51842, 48750, 166806, 236331, 67924, 58511, 4612, 165632, 14712,
    78737, 67381, 106771, 24927, 39712, 162575, 165108, 224488, 323277, 121910, 118490, 57645,
    92516, 137928, 159348, 225723, 276270, 171037, 202479, 261404, 171042, 93578, 51756, 309553,
    105011, 81120, 160574, 100590, 326497, 64938, 54077, 65299, 172855, 89509, 31711, 147235,
    308650, 3416, 1917, 100314, 166744, 43166, 92141, 152733, 224869, 25233, 89108, 131175, 40391,
    128130, 65492, 38832, 56601, 221611, 92248, 85963, 38849, 215374, 88465, 81342, 165520,
    173824, 42406, 12499, 121254, 92833, 176813, 132304, 284179, 66597, 15178, 283074, 159216,
    122103, 80708, 58057, 279307, 25580, 241288, 271323, 43846, 223690, 211334, 25641, 13497,
    54139, 262701, 67874, 171345, 57451, 177493, 13559, 166820, 177546, 87552, 138883, 207483,
    257909, 319965, 77618, 173910, 221502, 338090, 93268, 89039, 248723, 51624, 203443, 93317,
    111624, 122687, 173981, 156668, 226709, 14017, 165929, 112979, 161333, 290419, 50046, 185411,
    4276, 43789, 136669, 114992, 30125, 32154, 159662, 93478, 166687, 11150, 1715, 51367, 77957,
    119078, 137653, 11471, 98800, 200877, 171057, 84096, 176761, 101017, 241546, 162708, 215480,
    85932, 200308, 173428, 29021, 92800, 56947, 31729, 200842, 215509, 104833, 220105, 274875,
    247441, 183601, 25320, 252846, 114326, 191604, 109848, 316765, 104751, 236783, 127653, 119599,
    232688, 226737, 250317, 191888, 147849, 77512, 241303, 102713, 112603, 185972, 13326, 101672,
    317385, 24565, 238114, 13486, 83888, 253402, 240430, 48760, 195375, 148038, 201383, 225029,
    88758, 148080, 265317, 123143, 326552, 186071, 327547, 77681, 77710, 315179, 87344, 93348,
    43689, 81009, 294895, 68829, 100077, 211428, 200978, 185804, 154428, 285050, 113019, 210905,
    82473, 52636, 170960, 88947, 232657, 349941, 119099, 120644, 102624, 243329, 102926, 226732,
    48554, 102668, 128232, 222416, 57475, 84287, 271210, 115392, 14882, 242049, 235719, 248748,
    90418, 203718, 293225, 139004, 203919, 241057, 106907, 299556, 330367, 327563, 159753, 250340,
    300424, 319200, 320278, 26030, 69191, 274907, 94388, 355316, 192568, 115819, 346540, 139225,
    216305, 235167, 313809, 335539, 238527, 263619, 295277, 287456, 271380, 244226, 167087,
    253664, 16096, 44085, 118548, 356014, 336200, 178083, 198493, 307701, 238593, 299576, 110515,
    116280, 320404, 44168, 227361, 297302, 295401, 216905, 306503, 274554, 70568, 118656, 331048]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [44677, 351373, 70594, 157270, 328429, 186710, 44726, 163803, 139960, 94883, 175997, 355938,
    332829, 216978, 174379, 331066, 311548, 352115, 356019, 81806, 356045, 79169, 94983, 79194,
    123391, 352890, 315514, 32870, 304195, 242421, 300409, 329157, 293321, 71052, 71070, 299753,
    309934, 217144, 312710, 307888, 276780, 193445, 45338, 329230, 59849, 143631, 340363, 135490,
    162977, 332103, 34625, 290610, 308742, 149834, 330614, 95539, 212675, 283413, 303478, 356049,
    239174, 217575, 174537, 336569, 288097, 356068, 342872, 336430, 124208, 152795, 72271, 323136,
    220936, 356085, 72374, 7354, 158060, 158082, 259730, 26605, 302892, 301156, 301797, 349572,
    143719, 193989, 81870, 326769, 7825, 326785, 353125, 233882, 135638, 248158, 152829, 187437,
    340653, 152497, 338333, 234053, 153520, 39924, 242512, 337313, 154912, 356109, 224637, 232457,
    30709, 61356, 19207, 8276, 277284, 53704, 284362, 310818, 350262, 141237, 19289, 37495,
    199215, 310254, 265596, 54297, 8433, 343451, 162369, 125643, 316869, 46969, 305658, 97006,
    218246, 343463, 169099, 276028, 312844, 266788, 145480, 19930, 153455, 312863, 158702, 287038,
    125789, 125793, 286381, 281572, 213173, 248427, 36881, 172795, 218375, 206601, 317338, 321162,
    26969, 321171, 356121, 47200, 221155, 304595, 125948, 97217, 8869, 73607, 303191, 131558,
    245991, 284133, 97300, 314261, 255180, 297458, 350346, 97375, 73757, 9033, 9042, 288668,
    269651, 53855, 86762, 50080, 223296, 62617, 126300, 307077, 246429, 338541, 175106, 88171,
    266609, 199640, 262652, 262916, 345407, 108694, 318518, 246503, 342793, 30837, 213460, 206776,
    296324, 199918, 355854, 347920, 109086, 143956, 354727, 255778, 300105, 275833, 327898,
    255799, 27310, 99472, 143972, 181140, 230568, 293032, 294735, 272763, 109237, 347182, 336093,
    355885, 144099, 30908, 129258, 75192, 62880, 209023, 356131, 356149, 98230, 356175, 22077,
    275688, 339738, 339745, 126953, 40241, 342229, 355974, 98319, 103750, 22181]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44c0 : List Nat :=
  [82017, 37553, 127057, 246900, 119876, 50793, 9189, 22551, 33596, 160454, 33620, 28102, 52943,
    163206, 27563, 129886, 242681, 114053, 209079, 27780, 22694, 63162, 129861, 9362, 232007,
    85881, 80238, 219459, 164318, 50808, 29899, 99563, 52538, 232542, 89205, 170015, 27961, 38389,
    91641, 80258, 76018, 80253, 230638, 88410, 76062, 152869, 241991, 164450, 10564, 185096,
    64271, 252621, 206332, 31247, 155103, 231046, 173160, 91571, 34809, 181314, 240807, 55589,
    120349, 170143, 10512, 164533, 76779, 28392, 109712, 338658, 134205, 40338, 258178, 23198,
    197693, 83307, 171008, 55357, 31289, 25085, 321720, 104933, 64196, 76258, 120556, 206307,
    234871, 27856, 111967, 91905, 10090, 51658, 10420, 89312, 34850, 64699, 127417, 54037, 23595,
    155278, 1079, 55819, 10977, 188680, 219636, 112098, 308616, 224410, 147304, 258678, 284430,
    15045, 131666, 77170, 1589, 260730, 1421, 219698, 104373, 113792, 99624, 219624, 136904, 1510,
    38596, 252583, 222343, 12238, 98840, 144485, 91977, 222498, 154302, 261868, 322979, 165020,
    145827, 137388, 137805, 185560, 200858, 88738, 52040, 225126, 58950, 260940, 156261, 81481,
    186293, 341680, 32083, 15526, 226972, 94050, 173662, 243845, 56103, 89342, 76221, 50948,
    38723, 219586, 221483, 134611, 31834, 98778, 64879, 147018, 65196, 176392, 263311, 136654,
    24381, 34373, 82586, 173389, 128023, 101512, 241253, 88889, 236853, 155540, 290412, 77366,
    155075, 146994, 12377, 56481, 132287, 57026, 272354, 84151, 270289, 121190, 11964, 252753,
    263345, 57993, 122985, 43500, 200283, 110193, 25678, 132053, 152168, 101336, 3908, 253064,
    3924, 14745, 12686, 114809, 13904, 170936, 148198, 91136, 52135, 13953, 166655, 68425, 310538,
    15087, 160684, 82697, 25949, 94106, 132185, 67474, 176744, 52159, 12970, 76544, 1637, 1544,
    104518, 77198, 1603, 170361, 88693, 23122, 41404, 183202, 156017, 332926, 65621, 155606,
    34540, 155317, 215219, 33891, 41512, 226252, 311026, 92611, 164902, 103903, 215283, 242258,
    215629, 236098, 30237, 100395, 196618, 133649, 36161, 2547, 81264, 230691, 162684, 162731,
    13040, 50449, 54436, 87426, 297381, 320528, 112376, 11921, 121558, 241217, 156575, 340908,
    226769, 164042, 13162, 252865, 267662, 243526, 147837, 234922, 337518, 138493, 67678, 147362,
    203682, 101656, 39396, 115100, 81396, 138086, 236270, 93833, 39055, 183329, 258805, 2909,
    156223, 57461, 209149, 215864, 175789, 36394, 253200, 114630, 48578, 247612, 43634, 249133,
    240433, 171586, 309396, 29325, 253129, 325583, 230736, 115435, 270164, 181820, 136755, 104033,
    132608, 49745, 57569, 198116, 340028, 165123, 84040, 356179, 16036, 233267, 338195, 259136,
    178130, 285629, 116257, 222805, 184365, 149313, 352528, 139809, 227848, 272645, 70555, 184422,
    306521, 274797, 244613, 118718, 5975, 149553, 344074, 244658, 355742, 190684, 231064, 280281,
    339887, 316894, 235264, 325715, 289536, 157623, 6901, 208564, 71666, 86538, 17758, 270047,
    72076, 284934, 172153, 356201, 355448, 356211, 308030, 315653, 99367, 303252, 143701, 176035,
    310038, 323497, 60114, 7614, 187320, 346060, 163878, 355767, 203379, 323781, 187452, 323797,
    350891, 96547, 61212, 160308, 286208, 309284, 265888, 150715, 339941, 326181, 46992, 278930,
    266561, 249152, 35214, 189730, 152696, 274170, 26939, 296039, 97180, 134542, 73554, 236725,
    61651, 141755, 350325, 27053, 347334, 29642, 292614, 272284, 213425, 196063, 110900, 229623,
    289115, 172456, 261364, 33422, 302043, 356225, 50540, 327036, 327040, 219022, 108712, 318643]
private theorem eq44c0 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 4, -1) (1, 0, 1)
  c44c0 = m44c0 := by decide +kernel
private noncomputable def c44c450 : List Nat :=
  [355224, 324623, 239994, 325466, 278521, 181121, 336124, 49394, 343822, 248647, 117725]
private theorem eq44c450 : m44c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 4, -1) (1, 0,
  1) c44c450 = m44 := by decide +kernel
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 4, -1) (1, 0, 1)
  (c44c0 ++ c44c450) = m44 := (fastChain eq44c0 eq44c450)
private noncomputable def c45 : List Nat :=
  [50681, 127022, 63120, 88733, 75568, 98408, 261603, 251510, 27663, 127047, 109549, 48236, 54830,
    85345, 9425, 158869, 29955, 170270, 102364, 170064, 318941, 35338, 91408, 52952, 98455,
    215061, 64477, 49544, 64517, 164517, 88421, 214983, 35550, 173234, 219497, 51313, 10477,
    134883, 64447, 223615, 117854, 10304, 169987, 28021, 83293, 89906, 41271, 252652, 232502,
    55005, 38312, 40319, 28113, 10554, 10267, 89542, 10622, 2641, 135331, 1105, 63881, 101414,
    27852, 222223, 51159, 86872, 87100, 23604, 170410, 302556, 163493, 260752, 263333, 43267,
    58691, 203167, 156247, 155359, 202538, 171546, 67442, 67521, 53992, 51306, 28038, 41375,
    100944, 164713, 243015, 100872, 104544, 76375, 91935, 76648, 88441, 164831, 89970, 307445,
    161287, 176448, 117922, 290942, 118037, 90978, 230901, 261741, 28944, 290839, 262157, 196626,
    152117, 191853, 200193, 153744, 133664, 104012, 163458, 114474, 243886, 32409, 32425, 221800,
    58861, 84242, 145997, 166833, 175772, 138631, 216062, 154343, 122367, 200292, 165674, 105499,
    261301, 87655, 156648, 34403, 191784, 12861, 68386, 68412, 261938, 198106, 15116, 145740,
    43021, 185834, 247237, 165980, 320712, 339217, 201791, 195581, 346839, 266331, 107265, 300741,
    332025, 313915, 162066, 155392, 217005, 26271, 341515, 254192, 348725, 297428, 26380, 209674,
    331599, 232263, 316836, 152405, 289834, 204836, 311598, 340823, 39945, 234177, 355140, 125299,
    338936, 134504, 288438, 125835, 49231, 125913, 305875, 355205, 47381, 274223, 205263, 327020,
    169438, 347884, 281244, 356248, 175194, 205933, 278439, 344771, 293252, 234797]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [235629, 50681, 40847, 75568, 261603, 127047, 200152, 224033, 441, 221455, 158869, 27663,
    146647, 48181, 98455, 129902, 251510, 119710, 102356, 103769, 82118, 55482, 64469, 52952,
    88421, 55255, 49544, 23003, 28021, 9425, 134069, 276312, 237934, 134802, 134048, 109673,
    109690, 76505, 10322, 117854, 134879, 30195, 173234, 129509, 202232, 275257, 41375, 23043,
    64517, 41271, 64447, 223615, 35321, 164293, 50226, 80557, 76594, 10554, 41191, 175458, 10477,
    275108, 101414, 27852, 91040, 173184, 160504, 53039, 23604, 80876, 89757, 262133, 170625,
    66535, 128117, 163493, 30251, 31918, 153744, 263333, 104873, 43267, 253029, 203167, 87286,
    87655, 105730, 135331, 28113, 164713, 34301, 38745, 243015, 143113, 87100, 91935, 2215,
    118037, 28927, 2376, 250293, 90978, 220058, 261741, 243772, 65866, 243430, 28944, 51442,
    152117, 51832, 191688, 42311, 143310, 262681, 104012, 65612, 251069, 114474, 156190, 13371,
    243886, 87525, 48725, 221800, 84242, 145997, 43525, 216062, 13568, 202538, 87313, 123084,
    92420, 67232, 34403, 122734, 12861, 68386, 207341, 67425, 145740, 78769, 284824, 24197, 99085,
    272973, 320712, 339217, 237408, 244250, 201791, 346813, 266331, 210317, 107265, 253745,
    300741, 160165, 313942, 128724, 254192, 348725, 324484, 284679, 102040, 232263, 39945, 96799,
    277318, 19347, 277358, 134504, 49231, 194417, 47387, 281244, 169515, 301478, 175194, 117592,
    109171, 109197, 256067]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [9069]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [9069]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [75376, 235629, 49470, 102356, 221455, 27663, 9189, 127057, 246900, 232005, 48181, 40847,
    127047, 214862, 129379, 98455, 23003, 22694, 202232, 164293, 51086, 52943, 28102, 86257,
    200152, 129886, 52952, 52538, 224033, 111883, 9362, 103769, 27961, 209079, 63275, 9425,
    146382, 230638, 28345, 164450, 88408, 275257, 134069, 240178, 55255, 114053, 100687, 82118,
    49544, 164013, 237934, 164333, 91571, 75954, 129902, 27780, 230645, 99563, 134205, 23198,
    89205, 338658, 265748, 170143, 117854, 10401, 197693, 9282, 50226, 37226, 40338, 31456,
    134048, 109712, 23144, 10322, 76656, 23043, 112098, 120735, 1589, 50941, 28392, 260730, 34850,
    55817, 1480, 41404, 38463, 28113, 80557, 131666, 104518, 64699, 104373, 41375, 173184, 134933,
    53039, 76846, 82233, 64447, 68248, 105730, 76779, 80387, 1637, 31289, 25085, 56103, 99624,
    91896, 91040, 34301, 1079, 109646, 91905, 160504, 221483, 252583, 37953, 1306, 2332, 82586,
    101512, 234910, 90978, 241269, 31918, 54436, 185560, 173796, 166277, 53416, 80959, 57993,
    144985, 89672, 122034, 200913, 32304, 43634, 123084, 67232, 114809, 13904, 170936, 122714,
    285200, 288976, 122734, 190350, 12861, 132575, 68386, 68425, 310539, 15087, 25949, 173635,
    132185, 284822, 40574, 50998, 224968, 320525, 56194, 89312, 77950, 56233, 83736, 135064,
    127419, 23595, 1421, 219698, 100944, 175458, 38745, 104540, 10977, 64196, 143113, 247043,
    1510, 31594, 76648, 197798, 183202, 156034, 117901, 98778, 156061, 41512, 261793, 164902,
    232599, 206218, 89757, 263311, 136654, 293949, 243295, 303618, 34373, 56738, 128023, 34388,
    241253, 100395, 66535, 236853, 250293, 131918, 80902, 120786, 121308, 225767, 2515, 236588,
    83507, 224410, 261868, 147304, 191676, 30251, 249099, 201628, 11230, 131185, 28555, 195333,
    272354, 207146, 33925, 121526, 28279, 226398, 270289, 133664, 66027, 112408, 252752, 65612,
    12566, 237298, 77500, 177269, 147837, 337518, 115067, 250959, 31923, 105192, 290884, 258776,
    13371, 203700, 92420, 249133, 316353, 13894, 270164, 336175, 41966, 278849, 114933, 136320,
    115580, 29345, 198084, 67425, 49745, 24197, 340028, 25985, 219918, 272973, 49016, 356269,
    162780, 332945, 160727, 347190, 340752, 327521, 216249, 156826, 258948, 207585, 244658,
    264055, 313944, 86119, 190684, 204439, 212449, 212703, 102040, 356274, 162217, 217663, 356211,
    26581, 99367, 143682, 268615, 349182, 268793, 355767, 349587, 150425, 136413, 228800, 234072,
    290051, 218273, 134504, 249152, 239617, 88095, 317884, 350325, 338407, 292614, 281179, 155440,
    175194, 333681, 316103, 142625, 181121, 169657, 109171, 356294, 109197, 341860, 175232, 62843,
    256067, 130995]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [80253, 9219, 158869, 129861, 242681, 63162, 27563, 169962, 251510, 111528, 441, 163206, 146647,
    91384, 33620, 29994, 76543, 80238, 237866, 28076, 181314, 173160, 37553, 55098, 76505, 34809,
    27856, 232573, 240807, 252621, 148198, 155103, 104933, 230685, 10477, 48379, 87100, 133698,
    222498, 138086, 15512, 76544, 88875, 1544, 76594, 321720, 10554, 30143, 22844, 113792, 164713,
    100960, 55684, 30195, 188680, 38596, 35870, 31834, 64879, 242258, 30237, 98840, 85408, 220058,
    261741, 103843, 243430, 146994, 134987, 137805, 24493, 131506, 31769, 263333, 121190, 143310,
    11964, 43267, 104012, 32271, 251677, 234922, 170800, 240433, 341680, 156405, 211617, 176744,
    319156, 115771, 15693, 160165, 174508, 355448, 124339, 296657, 326181, 133119, 49231, 152696,
    61670, 347334, 47387, 172995, 339650, 278644, 281386, 195023, 311022]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [35265, 80199, 63092, 48235, 9219, 22436, 158869, 169962, 441, 91384, 129861, 232484, 76543,
    85322, 146647, 34809, 232573, 37553, 55098, 76816, 82511, 29994, 241623, 148194, 34448, 41312,
    48379, 188692, 76505, 76070, 181314, 252621, 164526, 133698, 14198, 58740, 138086, 191779,
    15512, 88875, 85866, 30143, 159014, 164713, 100960, 55684, 1260, 89409, 262541, 236601, 35870,
    164019, 159151, 243242, 242262, 171137, 85408, 134987, 65993, 161581, 316992, 24493, 195350,
    131506, 31769, 143310, 43267, 171296, 32271, 121587, 251677, 101252, 114437, 197988, 14323,
    170800, 85489, 156405, 84370, 251808, 177451, 211617, 138794, 172898, 28689, 156731, 319156,
    238476, 15693, 140120, 39773, 124339, 145216, 133119, 49231, 61670, 347334, 172999, 229804,
    354745, 195023, 30893, 172680, 176231, 195188, 311022, 342028]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [9069]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [9069]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9069]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 30 m54 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9069]
private theorem eq55 : m43 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [30929, 82017, 63120, 54830, 144229, 27541, 170064, 75520, 246900, 63162, 163206, 75841, 119897,
    113758, 50793, 50219, 34209, 251510, 160454, 29955, 214808, 109522, 50808, 169987, 119876,
    151910, 109549, 144821, 91408, 235479, 9244, 164318, 219459, 129861, 213, 158869, 257555,
    85881, 48311, 31097, 214837, 246912, 88733, 27945, 52538, 80245, 98455, 80262, 55005, 88421,
    242976, 281745, 83243, 31266, 31125, 48301, 41070, 51101, 22928, 75933, 80290, 63672, 267255,
    265238, 34835, 131644, 275234, 185096, 232542, 91641, 127227, 297371, 318941, 23595, 35550,
    76018, 76333, 9976, 120077, 9627, 38400, 159016, 54037, 10564, 82129, 30079, 76221, 64178,
    64502, 64517, 159004, 129492, 164517, 113825, 214090, 64477, 63881, 113792, 31630, 803,
    131143, 240215, 234871, 120533, 53992, 41111, 55736, 89542, 164193, 76462, 1105, 321720,
    55746, 222223, 104373, 86872, 1498, 41215, 91935, 88693, 203581, 31818, 237889, 137341,
    120201, 64271, 240883, 31594, 54010, 175432, 243088, 64714, 104306, 51658, 320525, 77170,
    171016, 51313, 104544, 219636, 164649, 55427, 308616, 64405, 23325, 80434, 76544, 76367,
    83339, 23406, 64741, 340972, 170349, 240206, 76779, 28719, 10196, 215092, 1668, 51159, 119735,
    10870, 88674, 56177, 76258, 152056, 164977, 33925, 164831, 215219, 11471, 170582, 215647,
    313365, 173389, 12238, 328364, 181421, 128019, 127751, 121288, 128075, 57744, 43166, 314738,
    175662, 65409, 215484, 222498, 175693, 262157, 224410, 30405, 162745, 322983, 260752, 200840,
    191853, 34554, 221611, 112376, 11921, 270303, 12437, 42406, 119599, 12499, 58691, 83642,
    219737, 77957, 34540, 80640, 307445, 92092, 176448, 117922, 173358, 102829, 175597, 42068,
    98820, 111104, 118037, 131890, 64938, 144169, 144485, 66555, 57765, 101030, 152733, 65831,
    302556, 77401, 92797, 243479, 103863, 146994, 170722, 297381, 197711, 171264, 183601, 65507,
    137817, 127838, 11964, 252753, 104751, 263345, 236783, 24074, 81413, 295159, 232723, 2782,
    242132, 39483, 122209, 261497, 138170, 243793, 43808, 99689, 300640, 87087, 54668, 32425,
    85648, 58442, 33767, 177517, 67924, 225126, 215864, 152178, 37453, 53474, 222482, 290698,
    110278, 81481, 156648, 39641, 261424, 94087, 90418, 31834, 176445, 24317, 156017, 65621,
    173328, 92621, 290942, 215283, 65282, 232775, 155540, 87403, 201604, 40389, 215535, 210034,
    166240, 105933, 226737, 252865, 267662, 58167, 138496, 189121, 4475, 4488, 270953, 235097,
    192351, 248977, 185764, 222579, 93182, 13497, 183329, 2909, 58449, 29142, 94201, 257620,
    110186, 52040, 177598, 319965, 14745, 171443, 42670, 209353, 68729, 219851, 123016, 66977,
    128549, 278731, 106492, 148185, 191749, 118394, 171546, 247612, 203811, 101364, 327547, 81530,
    247642, 94038, 191784, 288976, 171671, 77051, 235719, 200982, 52135, 68412, 207327, 84403,
    67474, 57569, 300271, 30125, 14144, 82296, 12948, 56241, 92144, 132304, 231755, 153481,
    226812, 279307, 297710, 147362, 241288, 203682, 240394, 185972, 226875, 36279, 105272, 176871,
    115163, 122938, 32342, 4389, 207441, 88504, 231771, 14449, 232856, 93103, 32005, 93136,
    226431, 3699, 67770, 216178, 93833, 83888, 58861, 166833, 205685, 156247, 155359, 3908, 4651,
    253064, 14712, 14722, 68691, 130009, 274882, 340226, 53496, 253321, 66208, 147678, 42763,
    3061, 177040, 198335, 161823, 122504, 13756, 230014, 106587, 114793, 177413, 114813, 14967,
    111624, 122714, 92449, 136320, 171720, 68425, 89881, 39741, 57558, 132185, 43031, 67521]
private theorem eq56c0 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [52159, 48962, 113047, 163658, 165980, 166687, 49011, 243526, 138493, 145923, 101656, 176529,
    34920, 247555, 176573, 312681, 122298, 114555, 43496, 4723, 154381, 148173, 130109, 67080,
    66276, 278013, 263462, 114935, 100077, 15512, 195540, 305265, 201732, 181945, 308672, 4983,
    267771, 233135, 190413, 237205, 119338, 296975, 253640, 244137, 304061, 15899, 148597, 190451,
    82754, 244183, 356179, 240521, 171735, 353709, 261003, 338195, 44085, 356014, 16186, 209468,
    307683, 178140, 328395, 317531, 346839, 204215, 319335, 116257, 119634, 285692, 356307,
    295024, 161383, 356321, 160834, 321741, 223903, 307768, 210329, 171894, 291305, 118979,
    309809, 333825, 355009, 149050, 287580, 208086, 149058, 70313, 87889, 315375, 311136, 116751,
    44436, 334805, 36581, 328020, 227674, 198708, 333881, 202301, 356337, 167533, 167548, 319434,
    322201, 91270, 295401, 347717, 79077, 352961, 353991, 70555, 274554, 16971, 79096, 149404,
    318789, 356365, 70646, 70668, 139946, 186710, 278187, 347728, 70718, 332377, 99252, 117040,
    94983, 26271, 232434, 342409, 320222, 304195, 300409, 295528, 296771, 313955, 103189, 290207,
    337521, 71269, 291746, 71309, 44928, 146166, 241615, 45106, 349978, 339887, 233585, 244907,
    204618, 339410, 318334, 178929, 307259, 71735, 123981, 86555, 210487, 174446, 153381, 17862,
    208661, 299908, 343201, 330657, 273635, 130151, 140527, 281926, 344568, 283413, 45826, 72107,
    316836, 228533, 240654, 290463, 280631, 193872, 339911, 279002, 152405, 356201, 266510, 72408,
    45990, 289707, 230274, 349572, 18328, 163032, 187341, 72517, 124502, 355752, 174670, 187375,
    60302, 326785, 334927, 354438, 330008, 183431, 251012, 252021, 293678, 187433, 338302, 152493,
    350891, 342544, 33035, 18747, 245459, 245483, 205787, 212876, 232122, 356375, 356396, 72818,
    217873, 158342, 259937, 356407, 72875, 245587, 245615, 315783, 345242, 72960, 295899, 280722,
    204932, 236659, 323861, 274086, 311603, 312453, 39937, 288213, 310669, 282621, 277241, 351693,
    204949, 30726, 168576, 332165, 355140, 194158, 284362, 179688, 194165, 309284, 308218, 289962,
    202341, 279505, 355567, 308250, 282669, 125299, 265596, 239376, 350838, 320473, 125370,
    228997, 339511, 320248, 8543, 334719, 91324, 315875, 174841, 229103, 354558, 33131, 353398,
    294566, 352740, 298937, 334138, 286992, 325082, 288369, 351526, 162472, 278930, 325091,
    145480, 83044, 218303, 325129, 285056, 252188, 292469, 125789, 297451, 19959, 125835, 195913,
    296039, 218465, 90850, 61630, 97217, 229275, 160408, 125976, 61775, 237828, 350325, 205226,
    126010, 284133, 53810, 29642, 299018, 279569, 292614, 9042, 224999, 355909, 353619, 199370,
    250651, 182815, 308370, 341648, 136519, 62364, 74175, 312940, 191159, 341826, 297147, 74233,
    326972, 313263, 282908, 142113, 74344, 328496, 142189, 20874, 240747, 74382, 110871, 182871,
    288668, 169438, 213425, 117368, 356248, 288710, 316018, 286603, 246429, 338541, 108598,
    334205, 119485, 345379, 74594, 264869, 239994, 278375, 108835, 52683, 52427, 135971, 308530,
    136549, 342038, 180975, 356424, 219130, 266672, 199918, 334250, 196129, 219225, 248873,
    255889, 293034, 75032, 172654, 40720, 322810, 294721, 338568, 229825, 62828, 30908, 75192,
    301612, 195187, 328240, 343822, 248647, 151857, 221371, 260682, 322905, 234797, 169924, 63011]
private theorem eq56c450 : m56c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1) (c56c0
  ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57c0 : List Nat :=
  [22266, 230814, 52512, 22316, 69, 102364, 22396, 214796, 75510, 31046, 249184, 114053, 222150,
    54383, 75568, 104122, 98408, 137149, 48218, 152985, 22912, 164326, 34760, 80238, 30005,
    170270, 169975, 203530, 164276, 9339, 55014, 51077, 209079, 203551, 85367, 27608, 304, 30965,
    80335, 152869, 9444, 9956, 154018, 31247, 9879, 28181, 63386, 23027, 222194, 170234, 155522,
    53923, 27672, 276149, 85843, 104429, 63503, 40319, 136631, 83209, 50948, 10375, 9530, 210833,
    80450, 222167, 163286, 63576, 55658, 942, 120316, 256231, 111599, 54968, 336, 252583, 41271,
    55492, 226151, 54541, 10703, 10304, 55591, 80387, 38705, 100856, 215139, 249223, 75827, 30166,
    64196, 64528, 50913, 28367, 25085, 10420, 120639, 51306, 1589, 10271, 223586, 76424, 111149,
    112310, 91079, 89088, 10483, 134898, 35684, 88441, 154008, 111877, 54639, 155258, 28721,
    131666, 83743, 31298, 1079, 145531, 10901, 206938, 64592, 41167, 102853, 38690, 42522, 38051,
    120252, 221782, 134932, 127460, 265278, 134883, 86925, 164533, 23573, 1714, 114221, 152045,
    198158, 252747, 185351, 214037, 67913, 81009, 91150, 32083, 115547, 15014, 14045, 185834,
    303874, 215964, 136686, 10554, 77198, 23838, 219698, 99624, 231693, 243015, 136904, 76375,
    63798, 55895, 120285, 197269, 170410, 226296, 181469, 165158, 238169, 321442, 89646, 89968,
    325878, 93578, 303837, 93587, 65299, 247073, 170605, 159213, 56324, 224850, 196216, 308634,
    287108, 303292, 287098, 12377, 87193, 28261, 320528, 84151, 65576, 12421, 185364, 200858,
    323251, 104734, 32388, 32409, 32041, 238114, 256347, 84242, 202538, 171436, 156333, 118381,
    135319, 115392, 122668, 68318, 272929, 90367, 93398, 206409, 310538, 165929, 94073, 33822,
    220360, 145585, 350752, 25007, 58632, 251179, 201502, 236120, 55964, 80772, 111963, 129558,
    98532, 104564, 35618, 28781, 85578, 214614, 64784, 88947, 219713, 34360, 28466, 23963, 65196,
    272471, 200877, 51756, 100590, 242258, 191618, 3369, 240316, 56822, 42151, 91977, 82447,
    32224, 229992, 230701, 51442, 92781, 2050, 28237, 39241, 306090, 80675, 247392, 137544,
    196626, 153597, 31729, 232170, 121430, 102434, 316999, 153744, 11900, 13074, 57993, 190139,
    251071, 138476, 40511, 176524, 83725, 243886, 43517, 93870, 57451, 201381, 258831, 175772,
    93909, 328073, 138905, 138631, 138643, 271210, 93957, 109962, 145027, 156300, 173567, 278033,
    220241, 216205, 215909, 220269, 263412, 243726, 32520, 256944, 165852, 89062, 122700, 195392,
    43689, 200965, 190358, 166586, 211410, 67368, 15024, 290177, 177469, 145740, 43021, 50046,
    114961, 303337, 198117, 90441, 103645, 131881, 49049, 201055, 320712, 314514, 329247, 69799,
    309748, 242029, 346827, 263673, 167151, 44168, 313754, 90617, 116300, 107265, 279070, 216650,
    192952, 300847, 16753, 336494, 107594, 216893, 355077, 280215, 32779, 280227, 306482, 162066,
    17034, 155392, 276723, 335631, 356440, 139982, 70742, 332829, 186739, 356459, 17508, 297428,
    336295, 6535, 249886, 335707, 235264, 6688, 325715, 342491, 224241, 193781, 179030, 168166,
    193823, 339445, 355448, 95825, 168429, 143719, 356464, 18463, 298637, 295905, 61356, 351160,
    298740, 303015, 330036, 150727, 33119, 172314, 256774, 79721, 256808, 155051, 47274, 314261,
    145358, 8945, 163987, 297135, 130889, 326913, 308354, 324547, 288678, 117352, 296260, 131316,
    338521, 302043, 328013, 260485, 308491, 206688, 194820, 142460, 117516, 265019, 240980,
    355256, 354738, 221741, 230572, 278439, 272761, 354762, 126847, 203123, 184995]
private theorem eq57c0 : m56 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1)
  c57c0 = m57c0 := by decide +kernel
private noncomputable def c57c450 : List Nat := [301645,136576,205648,169893,343956,256210]
private theorem eq57c450 : m57c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1)
  c57c450 = m57 := by decide +kernel
private theorem eq57 : m56 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1)
  (c57c0 ++ c57c450) = m57 := (fastChain eq57c0 eq57c450)
private noncomputable def c58 : List Nat :=
  [54792, 27516, 75442, 27482, 83107, 214862, 130261, 75548, 75670, 261604, 119952, 102339,
    103798, 9310, 48474, 119925, 55357, 9397, 37882, 38723, 23213, 83414, 164713, 88461, 100905,
    28170, 82266, 221800, 75743, 22732, 236554, 102384, 127982, 104518, 127405, 10246, 98582,
    76033, 120617, 82378, 49616, 2646, 304938, 181527, 171320, 106250, 293917, 266143, 159320,
    83307, 34850, 27856, 23844, 134154, 38510, 41245, 170502, 10227, 89586, 11150, 215232, 65144,
    336151, 118920, 109908, 294853, 200210, 332940, 299531, 231415, 215327, 90978, 1880, 81239,
    243773, 226540, 155080, 226547, 65983, 221575, 311897, 173513, 121190, 154183, 3834, 87282,
    132494, 15482, 39586, 211370, 115354, 290964, 297717, 189962, 106794, 174019, 297555, 34047,
    251542, 336195, 353020, 355515, 257734, 308981, 149329, 352215, 149788, 217453, 124032,
    341959, 302842, 225481, 356487, 45960, 203012, 169142, 97180, 210528, 211614, 62843]
private theorem eq58 : m57 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [27516, 214862, 83107, 130261, 119952, 75548, 9362, 9669, 103798, 22610, 314613, 119925, 85353,
    38596, 55357, 252621, 235656, 22732, 22694, 38723, 82266, 33620, 33596, 102384, 37882, 1544,
    164713, 219586, 35571, 219654, 83747, 221800, 111858, 159320, 104518, 98582, 120617, 23604,
    82378, 49616, 225709, 112020, 138005, 200210, 82398, 170616, 98840, 90978, 304942, 340149,
    171320, 15482, 53210, 25761, 266143, 249133, 132151, 119288, 347644, 83307, 34850, 27856,
    10246, 134154, 170502, 183191, 89586, 215232, 65144, 266060, 231415, 92141, 226547, 65935,
    221575, 185295, 121190, 109818, 236885, 154183, 224890, 138591, 67874, 87282, 93934, 216062,
    138661, 165659, 225141, 39586, 211370, 115354, 201723, 4182, 189962, 297555, 34047, 156007,
    43047, 170960, 323277, 84040, 263619, 253664, 259078, 178083, 285629, 5253, 257734, 149329,
    118718, 280281, 124032, 146430, 302842, 356487, 45960, 187320, 97180, 27053, 9007, 278326,
    209974, 297261]
private theorem eq59 : m57 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 20 30 m59 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [37182, 27516, 261385, 127022, 119952, 82059, 30955, 22551, 9310, 50226, 35338, 22610, 114089,
    252621, 33596, 22732, 55639, 38596, 10507, 33620, 75721, 242681, 9703, 134925, 1544, 75639,
    159320, 127417, 76033, 38723, 64628, 134611, 33870, 215232, 82398, 173769, 164973, 2646,
    304942, 155080, 258891, 206608, 296894, 171322, 221800, 253279, 53210, 25761, 266143, 119288,
    22694, 111858, 127982, 3223, 27856, 127435, 76351, 219586, 2144, 170502, 56078, 154081, 11549,
    163241, 185295, 85963, 121190, 165520, 224890, 138591, 67874, 90265, 211370, 348533, 249133,
    132151, 106794, 321469, 263619, 118718, 178668, 154932, 202981, 356499, 203012, 169142, 27053,
    130851, 296819, 210560, 194784, 211614]
private theorem eq60 : m57 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [88360, 214862, 22773, 130261, 261604, 75670, 164269, 50226, 256861, 114089, 48474, 22551,
    33611, 64061, 9397, 119952, 75721, 22413, 22806, 127291, 38723, 88461, 229977, 9703, 83412,
    102384, 37882, 76351, 56078, 55357, 100905, 175583, 336151, 9310, 22732, 111858, 134925,
    89337, 120617, 2144, 65144, 170557, 11549, 170616, 98840, 1871, 2442, 53332, 340149, 206608,
    181527, 165598, 41825, 209142, 249133, 33596, 80403, 127982, 3223, 27856, 114345, 127435,
    76033, 134154, 41245, 248907, 219586, 35571, 10227, 185154, 83404, 28095, 86684, 211757,
    154081, 2281, 294853, 266060, 200210, 103903, 77292, 39183, 57692, 12280, 90978, 1880, 185340,
    311897, 67874, 3834, 90265, 68625, 132494, 15482, 68097, 253426, 138732, 297717, 348533,
    251816, 105694, 138812, 189962, 224385, 198141, 43047, 4339, 14187, 253664, 353020, 285629,
    107464, 118718, 178664, 352215, 54244, 261330, 149788, 124032, 302842, 225481, 312356, 356487,
    168334, 168449, 210528, 130851, 241950, 194784, 293113]
private theorem eq61 : m57 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62c0 : List Nat :=
  [230814, 246885, 27516, 69, 102364, 22300, 90936, 114053, 98408, 80238, 222150, 235656, 48218,
    33620, 170270, 22551, 235646, 9362, 209079, 82059, 22610, 33596, 85367, 85429, 22694, 232007,
    203551, 242681, 272449, 645, 37871, 170015, 120012, 63695, 52769, 9669, 230825, 31247, 134134,
    10267, 75639, 300, 241991, 152869, 99599, 9339, 83209, 170234, 80450, 196707, 83743, 35338,
    129934, 54639, 83307, 54541, 75827, 38596, 252621, 24283, 31298, 38723, 112076, 64196, 206332,
    40319, 159320, 80480, 27856, 134611, 252583, 120353, 240807, 1589, 101091, 127417, 63967,
    50948, 83369, 112310, 252652, 144010, 104260, 109767, 164533, 10304, 111858, 134925, 25085,
    104518, 226160, 219698, 55639, 64628, 76424, 35571, 41271, 112126, 214240, 219612, 323355,
    41167, 1544, 131666, 1079, 10901, 134883, 88441, 170616, 2547, 85945, 261890, 77198, 1421,
    129558, 99624, 219586, 98532, 63798, 236617, 221483, 219654, 183271, 54428, 317430, 173769,
    147304, 40444, 137544, 287098, 12377, 87193, 224890, 271323, 91136, 32083, 94073, 155258,
    56103, 10420, 112243, 223586, 37595, 64879, 93587, 65299, 12209, 170605, 3369, 240316, 128012,
    98840, 56822, 92141, 203860, 285152, 81264, 161627, 304942, 80675, 336455, 196626, 102926,
    54436, 274875, 153744, 320528, 101051, 133664, 200858, 214037, 248965, 14409, 81447, 243886,
    13486, 130548, 24703, 290957, 132151, 29325, 310538, 154428, 185834, 231693, 136904, 1510,
    76375, 225709, 170410, 33891, 154104, 65196, 93578, 170549, 82398, 103903, 242258, 30237,
    100395, 164943, 82447, 261741, 230691, 297317, 222525, 65935, 247392, 87426, 185295, 48554,
    302065, 176431, 121190, 38690, 323251, 176813, 296637, 284179, 57993, 234934, 101707, 236308,
    226562, 94180, 43418, 90191, 36056, 223690, 221800, 48760, 201381, 58950, 58511, 328073,
    152168, 225141, 42673, 122435, 211370, 53210, 105590, 156355, 266143, 173893, 89039, 170936,
    93319, 15024, 119288, 261938, 106771, 297555, 30556, 115601, 323277, 84040, 137928, 219713,
    1715, 225723, 82533, 34360, 89646, 89968, 303837, 51756, 81128, 100590, 224333, 261837,
    215629, 290412, 200308, 51442, 265363, 221575, 30422, 197762, 84151, 235000, 316755, 156575,
    340908, 102970, 66610, 13162, 251071, 147829, 101630, 40511, 258765, 293885, 198205, 101689,
    110034, 3578, 14397, 227023, 223677, 15361, 37711, 14518, 279831, 267583, 236908, 159237,
    32364, 203263, 87501, 102478, 88520, 215992, 43846, 32041, 138591, 67874, 57451, 110193,
    175772, 36394, 84287, 154343, 122367, 200292, 173567, 177009, 216205, 210115, 131466, 343897,
    66232, 297657, 67118, 67122, 195376, 88780, 115392, 348533, 249133, 242049, 84343, 325583,
    78674, 43689, 81009, 200965, 25892, 211410, 67381, 145740, 82697, 220371, 43021, 128612,
    216124, 198117, 203718, 131881, 3204, 236120, 321469, 263619, 201055, 320712, 285561, 253664,
    16096, 259136, 329247, 69799, 285629, 238593, 263673, 244275, 148730, 44168, 107265, 223885,
    148917, 157049, 162844, 308701, 352512, 16584, 352528, 355077, 295419, 32779, 280227, 244586,
    184420, 44677, 116914, 351373, 162066, 160863, 244613, 163803, 163816, 335631, 356440, 118718,
    342422, 6107, 345489, 350594, 238855, 228110, 182367, 154773, 59759, 273579, 326702, 297428,
    280281, 337118, 235264, 6688, 325715, 342491, 290610, 211261, 351071, 17841, 144042, 303137,
    232240, 124024, 193781, 356527, 270047, 355448, 99367, 303252, 143701, 196449, 163017, 326752,
    187320, 275527, 143719, 289834, 187452, 258275, 264338, 248192, 268870, 340823, 235349]
private theorem eq62c0 : m56 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1)
  c62c0 = m62c0 := by decide +kernel
private noncomputable def c62c450 : List Nat :=
  [79595, 79608, 96374, 324696, 217946, 289880, 286174, 310957, 310205, 141189, 154966, 234177,
    61356, 288277, 286208, 199103, 53704, 254873, 194177, 213039, 8345, 141237, 158534, 346378,
    46716, 355153, 316944, 150780, 141312, 294443, 46848, 239544, 283960, 252128, 339941, 326181,
    218257, 141524, 133166, 272081, 288438, 321162, 245966, 27053, 347334, 8945, 281135, 47381,
    355401, 274223, 303738, 20547, 282741, 296200, 342613, 194588, 223280, 356531, 330240, 356547,
    310693, 251579, 288678, 347884, 281244, 338521, 302043, 318130, 201447, 328013, 246574, 21393,
    126502, 294673, 130897, 324667, 199710, 347582, 180946, 265019, 240980, 255799, 230572, 50608,
    278439, 301952, 293056, 209023, 293252, 342229, 169893, 355974]
private theorem eq62c450 : m62c0 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1)
  c62c450 = m62 := by decide +kernel
private theorem eq62 : m56 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1)
  (c62c0 ++ c62c450) = m62 := (fastChain eq62c0 eq62c450)
private noncomputable def c63 : List Nat :=
  [22266, 37184, 22396, 37553, 75510, 214796, 30005, 103798, 75568, 137149, 164326, 164276,
    314613, 130261, 28181, 249184, 232502, 38312, 9530, 27961, 55014, 55589, 226151, 152985,
    91468, 203530, 304, 80335, 64528, 89088, 35321, 27672, 91521, 214983, 222167, 88410, 127460,
    83591, 942, 111599, 153129, 104968, 249223, 104564, 250772, 153260, 120635, 51306, 10246,
    215139, 221782, 55819, 82378, 206938, 10375, 23618, 202538, 215964, 9444, 10554, 34854, 89342,
    243015, 23604, 55895, 120285, 338656, 127487, 197269, 143074, 23573, 165158, 114221, 224850,
    163536, 207146, 83725, 38051, 135270, 216062, 15482, 115547, 15014, 177469, 14045, 114961,
    145585, 347644, 53923, 89906, 136686, 23838, 10027, 55793, 164713, 89559, 134932, 91909,
    104400, 161553, 85578, 89586, 11481, 161080, 152045, 191618, 196216, 90978, 308634, 249078,
    91977, 171200, 32224, 284561, 102434, 206384, 172754, 185351, 185364, 296894, 104885, 104734,
    258625, 105125, 32388, 32409, 43517, 256347, 307495, 3865, 177554, 138905, 138631, 138661,
    114630, 223727, 165730, 223733, 156333, 39586, 215909, 186293, 243726, 122700, 166586, 290922,
    165929, 33822, 34047, 219909, 322107, 309748, 346827, 313754, 90617, 354996, 352912, 192952,
    149313, 155392, 17508, 249886, 335707, 193823, 339445, 289714, 7556, 356464, 259849, 60451,
    298637, 46526, 295961, 351160, 40622, 61589, 194416, 256808, 314261, 163987, 324547, 131316,
    308491, 355256, 126847, 203123, 136868, 205648]
private theorem eq63 : m62 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [22267, 54783, 50681, 127022, 37553, 129944, 75568, 127057, 164276, 27780, 85345, 164450, 99563,
    163382, 52941, 54955, 164326, 28021, 50873, 34809, 27961, 214983, 88410, 232502, 229982,
    55589, 86325, 31289, 10977, 104968, 100944, 164570, 231046, 230638, 226151, 37942, 87096,
    40338, 111599, 10622, 117854, 197693, 38312, 200890, 64699, 82378, 37280, 10375, 82258, 12345,
    260940, 51306, 80772, 10027, 30178, 23604, 104564, 104400, 76062, 338658, 211771, 127487,
    23573, 159348, 165158, 53291, 222343, 251700, 100314, 166744, 249078, 230901, 50449, 31729,
    172754, 211334, 200283, 209149, 216062, 202538, 177469, 145585, 89906, 104782, 10554, 34854,
    89342, 215139, 155278, 55819, 76433, 91909, 258178, 92516, 161287, 105011, 196618, 90978,
    91977, 29017, 13040, 137388, 56421, 56947, 137765, 220105, 206608, 12414, 65576, 236270,
    226886, 15450, 256347, 84242, 249347, 148038, 249373, 57475, 25678, 225031, 138883, 138631,
    94217, 114630, 186293, 77710, 315179, 186082, 78722, 78737, 248748, 15526, 165929, 25949,
    94106, 290419, 165108, 118490, 16207, 195581, 69859, 110515, 266331, 149313, 155392, 329428,
    299753, 157623, 176035, 153520, 355483, 46526, 163956, 37495, 265888, 248427, 49231, 218375,
    61589, 125913, 256809, 314261, 350346, 324547, 50094, 194784, 345407, 318518, 308491, 117599,
    324181]
private theorem eq64 : m62 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 20 30 m64 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [37182, 54775, 22267, 261385, 29828, 22396, 37553, 9141, 127022, 137149, 214796, 164276, 314613,
    242780, 27780, 75721, 28021, 27961, 54955, 50873, 52952, 55658, 64433, 164570, 27756, 52557,
    111643, 250772, 11001, 152985, 229982, 55624, 30178, 37942, 87100, 243031, 37280, 10375,
    200890, 86325, 136686, 104968, 23915, 159348, 111261, 164973, 39241, 258895, 211334, 207483,
    13599, 290419, 12970, 215964, 104782, 57645, 34850, 100872, 55895, 98797, 171057, 105011,
    91977, 171200, 3466, 29021, 48430, 25266, 56947, 31729, 172754, 127512, 58057, 83725, 25641,
    135261, 200283, 177546, 138883, 114630, 258836, 186293, 309396, 290922, 78741, 248748, 15045,
    29372, 165929, 161341, 220360, 85997, 165108, 118490, 313754, 186685, 53625, 94883, 175997,
    186726, 178668, 54243, 153520, 96547, 242512, 37495, 265888, 356571, 218375, 293750, 314261,
    350346, 97375, 50080, 229623, 255523]
private theorem eq65 : m62 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 20 30 m65 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [37182, 22266, 261385, 22396, 127022, 214796, 31046, 30005, 137149, 164326, 54955, 50226, 75568,
    28181, 30955, 9310, 249184, 75721, 51077, 9530, 256231, 52952, 22604, 50873, 145499, 22806,
    181349, 155522, 163286, 114089, 10507, 22413, 104968, 55658, 111149, 127487, 164570, 111877,
    53923, 27672, 52557, 153260, 37942, 87096, 11005, 24434, 152985, 63386, 304, 9444, 229982,
    55591, 120639, 51306, 104429, 30178, 91079, 10375, 25266, 27746, 83230, 250772, 86325, 80387,
    28367, 10554, 127460, 23618, 165158, 164973, 39241, 155080, 258895, 163536, 28261, 38051,
    202538, 118381, 243726, 77710, 331889, 110333, 177469, 145585, 89906, 104782, 136686, 23830,
    215139, 221782, 111963, 2144, 170502, 100872, 55895, 56078, 35618, 154081, 64784, 92516,
    11481, 161080, 114221, 325878, 272471, 105011, 92781, 2050, 3466, 163241, 11900, 220122,
    206608, 65576, 296894, 104732, 258625, 83725, 32388, 200283, 43517, 3865, 225031, 135270,
    138883, 207475, 66973, 68117, 223733, 215909, 177404, 248723, 32520, 165852, 78737, 165929,
    161341, 33822, 290419, 85997, 25007, 118490, 346827, 167151, 313754, 90617, 178261, 149313,
    160007, 178668, 316727, 337230, 133026, 356499, 33119, 172314, 150925, 281718, 290095, 40622,
    218375, 293750, 194416, 256808, 297135, 324547, 50080, 194784, 308491, 194820, 342647, 142460,
    272761]
private theorem eq66 : m62 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [9069]
private theorem eq67 : m56 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [9069]
private theorem eq68 : m56 ||| fastAccum 8265 maskTab 15 pool (2, 1, 4) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (2,1,4) (7,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (2,1,4) (5,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (2,1,4) (3,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (2,1,4) (1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,4,-3) (1,0,1) R04.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,4,-1) (1,0,1) R04.union m43 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done43 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done59 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq59
    sp59
private theorem done60 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done57 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,4,3) (1,0,1) R04.union m56 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done64 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq64
    sp64
private theorem done65 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done62 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,4,1) (1,0,1) R04.union m56 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,4,1) (1,0,1) R04.union m56 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (2,1,4) (-3,4,3) (1,0,1) R04.union m56 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done56 : Certified 19 29 dirs19 dirs29 (2,1,4) (-1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 19 29 dirs19 dirs29 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 19 29 dirs19 dirs29 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo6.R04.PosY
