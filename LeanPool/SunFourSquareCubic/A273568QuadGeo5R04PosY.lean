/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R04Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R04.PosY
/-- Packed bitset 0 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask0 : Nat := sunMask% [
  "f000f0f042f1f000f4ffaffaf018fcf00bfff1f0fff0a8f0f000f0f00ff2ffbcfaf0f0f2f44cf4f008ffff",
  "0cf0faeafff0f0ffff22f2f0f0f0f0f1f0g126/a040f98000fdaeeffaa010fe840af8a32aff9080f88108f",
  "8800ff8a898fa8fa0fad55ffdf23aff8f08f8bfaag10/44fcc4f4fca0f4f88c05ff0844f30804f6aaaffa0",
  "bf4f7ffffff0904ffffffff888cfaf84ff6a89cfaffffff5c4ff6191dff880cf2faaeffa8fff31ff5f308f",
  "4fa8ffcfag121/ef2fafffaf3f6f2f6fffffbf6f2f6f6faf2f7f3fff6f2f3fff6f6fffffffefafaf6f6f2f",
  "6fefefffffffefafbfefffff6f2f3fff2f6fefafefff2fa4444f4g18/11f1f5111bf50104ff32a2f6a22ff",
  "6222ff6bbbbff00a0fe544cf4g18/b1f9f52fa3f600f0f4ffffff8002f0ffffff08f2f4eaaffa0012f4801",
  "af0f3f2fff08af0ffffff1f4ff0f89efaf022f2544ef6002aff000af2efaffff0faf10f22f06af2f2f1f3f",
  "10840f00042ffffffffaaeffe205ff4f04af023e2ffbcc8f8ccf4f4404ff4aafafa117ff3544cfc1359fff",
  "fffffaaebffe0f0f10f50f4ffffff60f0f00800fa005ff30000f6aaaffa001ff6012ef20101ffffffff800",
  "0f2ffffffa899fa4464f6f44cf6g12/aafaffa0f4f30f00f200f0f200f0f20000f02042f14446f4afaffa8",
  "898fc002af02100ff9a8cf88f00f0100ff0a89ffa1131ff545df420fcff400ff0eeeeffa0f2f93f1ff144f",
  "ff4ffffff9f9dfb8fcff98f8cfcbfbffbaffefe8f8ef8afaeff9ffcf88fcef89f9ff9ffffff8facffdfddf",
  "def8cff8f9cf8ffaefffffcfb8f8cf89ffdf9cffcf802f4f00246ff8b8cfcafaffa8f14f48a8efe23f4ff1",
  "784f0820cf80f0ff0aafcfa2224f257fcf6131cff8accf8faafffb3fff1fff4f022f6f20ff6f01000f2104",
  "4f5b800f4feeffe1010fe544ffff100ff1280f29480f1120ff3b99dfb102ff27f6ef6100aff1028f2baaaf",
  "fb9f8f9ffffff90f0f010f0f20f00f00f48f50f11f4efafff2f32f6ff8af84f4fff1f8ff08f04f00f0ff0b",
  "f98fa2f2ff2df4cf40f18ff0f08f0afaaffaff8f91f20f10ff0f00fffff0810ff8f50f1881ff4babffacc5",
  "4ff081af04dfcff1890f0aa32f2091ff0ecdcfe2a3ff25c5cf40818ff0818f8ffbaffffffff0f10f008f0f",
  "0ffffff6040f020c3f12420f4fbafff6f5cff202fff2110ffb99ffda0f4f1622fffe8d8fa2020f2744df42",
  "488ffa008f0bbbbffa0f0f52ff0f0a8f9f831f1f3f801f0f8f0f1fa26f6fafffaf812f4ff0af0f951fff88",
  "0f8fffffff80ff0fffffff935f7fc4cf4f888fffc4cf4faaafff8f8f1ff00f0f8f0f1f8f8f0ffffff18f2f",
  "122a2ffaafffaf010f5008af07766ff1080f09111f3008ff1a898fa88a8faffffff0028ff62fbf2afaaffa",
  "0f0f10f00fa00f1f0ccfffcffffff0440f11504f4aebffa0418f4040ef0f76fffffffff8500f0050ff4af9",
  "8fa2422f2fffffff519ff0408f0aebfffa5f4f10f10ffffffff04f0f844c4fc0044f34284f4aaaffa0014f",
  "ec88efc1155ff988cf9888ef8000ff5aabefb11f5f3544cf6210cff8a8ef9aabeffb0f4f10f14f022f6f2f",
  "0f6f0g120/0028f04c6cf52a2af6aaaffa009cf4000af09159ff1088f0c44cf4ffffffa898fa8028f3546c",
  "f5f22fffc4fcf4aaaaffa8f8f90f08f0ffffff30f8f11f11fb1ff0f30f00f6afaffaff10f60f0af2ffffff",
  "5f8ff28f00f20f0ff2afd8faffa9fa5fccf6af89ff8f28f2bfbbffaff0f3ffffff0ff3fa1ff1fb"]

/-- Packed bitset 1 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask1 : Nat := sunMask% [
  "f000f0f040f1f000f4ffaffaf010f4f00bfff1f0fff080f0f000f0f00ff2ff98faf0f0f2f44cf4f008ffff",
  "08f0faaafff0f0ffff22f2f0f0f0f0f1f0g126/8040f98000fdaaaffa8010fe800af8a322ff9080f88100f",
  "8800ff8a898fa8f20fad55ffdf23aff8f08f8bfaag10/44fcc4f4fc80f0f80805ff0844f30804f6aaaffa0",
  "9f4f7ffffff0904ffffffff888cfaf80ff2a89cfaffffff5c4ff6191dff080cf2faaeffa8fff31ff5f308f",
  "4f28ffcfag121/6f2f2fff2f3f6f2f6fffffbf6f2f6f6faf2f7f3fff6f2f3fff6f6fffffffefafaf6f2f2f",
  "6fef6fffffffefafbfefffff6f2f3fff2f2fefafafff2f24444f4g18/11f1f5111bf50100ff32a2f6a22ff",
  "6222ff6bbbbff0020f6544cf4g18/b1f1f52f23f600f0f4ffffff0002f0ffffff00f2f4aaaffa0012f4001",
  "af0f3f2fff082f0ffffff1f0ff0f89afaf022f2544ef6000aff000af2afaffff0f2f10f02f022f2f2f1f3f",
  "10040f00040ffffffffaaeffa005ff4f04af02362ff98c8f8c4f4f4004ff0aafafa117ff3544cf41159fff",
  "fffffaaebffa0f0f10f50f0ffffff00f0f00000f2005ff30000f6aaaffa001ff6010af20101ffffffff800",
  "0f2ffffffa899fa4464f6f44cf6g12/aafaffa0f0f30f00f200f0f200f0f20000f00040f14444f4afaffa8",
  "898fc000af00100ff9888f88f00f0100ff0a89ffa1131ff545df400f8ff000ff0eeeeffa0f0f11f1ff144f",
  "ff4ffffff9f9df98fcff98f8cfcbfbffbafbefe8f8ef8afaeff9ffcf88f8cf89f9ff9ffffff8facffdfddf",
  "d8f8cff8f9cf8ffaefffffcfb8f8cf89ffdf98ffcf802f4f00244ff8b8cfcafaffa0f14f48a8efa03f4ff1",
  "384f08204f00f0ff0aafcfa0224f257fcf6131cff8a8cf8faafffb3fff1fff4f022f6f20ff4f01000f0104",
  "0f11000f4feeffe1010f6544ffff100ff1080f29000f1100ff3b999fb102ff27f6ef61008ff1008f2baaaf",
  "fb9f8f9ffffff10f0f010f0f20f00f00f40f10f11f4afafff2f32f6ff8af84f4fff1f8ff08f00f00f0ff0b",
  "f98fa2f2ff25f4cf40f18ff0f08f0afaaffaff8f91f00f10ff0f00fffff0810ff0f50f1081ff4babffa4c5",
  "4ff081af04df4ff1890f0aa32f2091ff0ecdcfe2a3ff25c5cf40818ff0818f0ffbaffffffff0f10f008f0f",
  "0ffffff2000f02041f12000f4fbafff6f54ff200fff2110ffb99ff9a0f0f1222fffa898fa2020f2744df42",
  "008ff2008f0bbbbffa0f0f12ff0f0a8f9f831f1f3f801f0f8f0f1fa22f6fafffaf810f4ff0af0f911fff88",
  "0f0fffffff80ff0fffffff931f3fc4cf4f888fffc4cf4faaafff8f0f1ff00f0f8f0f1f8f0f0ffffff10f0f",
  "12222ffaafffaf010f5000af07766ff1080f09111f3000ff1a898fa88a8faffffff0008ff22fbf2afaaffa",
  "0f0f10f00f200f1f0ccfffcffffff0440f11500f4aebffa0410f4040af0f72fffffffff8500f0050ff0af9",
  "8fa0420f2fffffff519ff0408f0aebfffa5f0f10f10ffffffff04f0f04444f40044f10004f4aaaffa0014f",
  "6888ef81115ff988cf9888cf8000ff1aabefb11f5f3544cf6010cff888cf9aabeffb0f4f10f14f022f6f2f",
  "0f4f0g120/0008f0444cf5222af6aaaffa0018f4000af01119ff1088f0c44cf4ffffffa898fa0028f3544c",
  "f5f22fff44fcf4aaaaffa8f8f90f08f0ffffff10f8f11f11f31ff0f30f00f6afaffaff10f60f0af2ffffff",
  "1f8ff28f00f20f0ff2af98faffa9fa5f4cf68f89ff0f08f2bfbbffaff0f3ffffff0ff1f21ff1f3"]

/-- Packed bitset 2 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask2 : Nat := sunMask% [
  "fffffbffffffffcaffffafffffbag17/afeff9afbff9ffafffffffffbfbfffffffffeg10/eg11/eafffffe",
  "g268/eg17/e7g10/effag11/ag15/dg25/bfffffffffdfag125/eg11/7fffffffff7f7fffffffff7ffffff",
  "f7fffff6g11/eg39/efefffffffff6fe6ffff6g30/7feeff7ffafeffffff3ffff7bffbg32/bffbff2febf6",
  "8ffcffffffffcffff4fffffffff3f5efbfffafbbg17/bfeffffff9fdfffffbffbg12/cfefffffffffefeff",
  "fffffff6ff7f6eff3fffff3fb2ffff2g14/effffffffeg12/bffafeeffefe6ffff6affbfe3ffffbffffff7",
  "g23/affef6ffffff7ff3fb4g11/cfffffeg29/cfdfffffffffeg29/efffffeffff7g12/6fffffeffffefff",
  "fffdfceffafafffafbafeffffffffaag14/bf9ff9g18/effeffffffffefefffag11/dg11/9ffffbffffffb",
  "f9ffdbfbfffbg17/9ffffc8fcfff9f9ff9ffffff8faeffffffffefccg19/bfffffffffdffffffff0ffff0g",
  "12/afbfffaffff6ffffff7fffffdffffc8f8ff80f9ff0affffag12/dg13/ag14/3ffffff0ffff85g13/9ff",
  "fffefff7fbffeffffffffbfff7ffff7ffeff75f9ff7ff9fffdfafffffffff7feg11/ag15/dfffff5ffffeg",
  "14/d5f7ffeffffff6f7g17/6ffccfffffff6ffffffffeffeg32/e6f7fffdffffffffeg16/7ffffffeg22/7",
  "fffff7effffeefffffeffffeg35/eg12/effffeffffffaff8fdfffffffffeg11/affbffffdaffcf9efffff",
  "fffbfabffffeffffffeffcg26/afffffbffdfbfffff9g20/bg20/dffffffffbff9ffffffffbg23/bg26/dg",
  "132/dfdg33/dfdffdfffffdffdg17/dg33/dg20/4g11/6g11/7g29/7g35/6g139/9ffffffffbbg23/bffff",
  "f9ffffdffdffffffffbbfbg26/bffffffbfbfffbfbfffffffff9ff5g13/89f7efffffffbff6g17/6efaff3",
  "df9g11/affaffffffeg20/3f3fffffffffbffdffffb"]

/-- Packed bitset 3 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask3 : Nat := sunMask% [
  "fffffbfffffffffbg35/bfffffffbfffffffffbfbg341/eg11/ag41/bg11/ag125/eg21/7f7g17/7fffff7",
  "g11/eg53/eeffffeg30/7fffff7ffbfeffffffbg47/afeffeg12/cffffefffffffff7f5g29/effffffdg23",
  "/dfefffffffffefefffffffffeff7f7fff7fffff7ffeffffag14/eg21/bffbffeffffeeffffeaffbffbfff",
  "fbg30/affffefffffffffbfbg12/dg101/7fffffeffffeffffffdfcfffffafffbfbffeffffffffabg14/bf",
  "fff9g60/9g11/bf9ffdg24/9ffffd8fcg29/cdg29/dffffffffcffff8g14/bffffffff6g12/dffffcdf8ff",
  "ccffff2fffffag12/dg35/4ffff8dg13/9fffffefff7fbffeffffffffbfff7fffffffeg11/bg15/7feg11/",
  "ag21/5g20/7f7fffffffff7f7g17/effeffffffff7g11/eg33/7f7g12/eg16/7g35/7ffffffefffffeg53/",
  "effffeffffffag26/bffbffffffffdffeffffffffbfabffffefffffffffdg32/bffffbfffff9g20/bg20/d",
  "g11/9g32/bg161/dg33/dffffdfffffdffdg17/dg33/dg250/9ffffffffbbg29/9ffffdffdffffffffbbfb",
  "g26/bg27/dg13/d9f7g11/7g23/7dg16/bg42/dffffb"]

/-- Packed bitset 4 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask4 : Nat := sunMask% [
  "g15/ag11/ag17/afffffefffffffbg21/eg23/efffffeg313/bg41/bg11/bg125/eg21/7f7g17/7fffff7g",
  "11/eg51/6fe7ffffeg30/7ffeff7ffafeffffff3fffffbffbg32/bffbff3ffffebg11/cffff6fffffffff7",
  "f5efffffeg22/effffffdg23/dg11/eg11/6ff7f7fff7ffffffff6ffff3g36/bffbffeffefe7ffff7affbf",
  "e3ffffbg30/affef6ffffff7ff3fbg240/bg11/bffffdffffffbg17/bffffcefffffbffffdg18/effcg29/",
  "dffffffff0ffff0g12/bfffffeffff6g12/dffffc8ffffd0ffff0bffffag12/dg28/3ffffff0ffff8g135/",
  "5f7fffffffff6f7g17/efffefffffff7g11/eg33/6f7fffdffffffffeg16/7ffffffeg22/7fffff7effffe",
  "efffffeffffeg35/eg12/effffeffffffaffbg11/eg11/affbg11/effffffffbfafffffeffffffeffeg26/",
  "afffffbffdfbfffffdg41/dg11/bg228/dg10/dg54/dg20/6g11/6g41/7g35/6g139/9fffffffffbg29/9f",
  "ffffffdfffffffffbfbg33/bfbg15/9ffdg14/bf7eg10/6g17/6effff7dg16/affffffeg20/3f3g12/dfff",
  "fb"]

/-- Packed bitset 5 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask5 : Nat := sunMask% [
  "fffffbfffffffffag11/eg17/efffffefffffffbg21/eg23/efffffeg287/7g217/7fffffffff7f7ffffff",
  "fff7fffffff7fffff7g63/6ffeg41/7ffaffffffff3fffffbffbg32/bffbff2fffffbffcffffffffcg14/3",
  "f5efffffaffbg17/bffffffffbg10/bg12/dg11/eg11/6ff7f7fff3ffffffffbffffbg36/bffbffffffff7",
  "ffff7bffbff3ffffbg30/bffff7ffffff7ff3fbdg11/dg101/7g125/9g11/bffffdg24/9ffffd8fffffbff",
  "ffdffffffeg14/cg29/dffffffffcffffbg12/efffffeffff7g24/6ffff3effffbg12/dg28/3ffffff4fff",
  "f9dg113/dg20/7f7fffffffff6f7g29/7g45/6f7g29/7g35/7g66/eg11/aff8g11/eg11/affbfffffeffef",
  "feffffffffbfbbg14/cg26/afffffbffdfbfffff9g41/dg11/9g228/dg10/dg54/dg260/bg23/bfffff9g1",
  "7/bfbg33/bfbfffffbg12/dg14/bf7g11/7g23/7g17/bg27/3f3g12/dffffb"]

/-- Packed bitset 6 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask6 : Nat := sunMask% [
  "g15/ag29/efffffag29/eg23/efffffeg287/7g41/dg35/dg139/7fffffffff7f7fffffffff7fffffff7g5",
  "7/eg11/6ffeg35/7fffff7ffaffffffffbfffffbffbg38/affff7ag11/cffffdfffffffff3f7efffffaffb",
  "g17/bffffffffbg23/dg11/eg11/eff7f7eff3fffffbffbg59/bffbffbg35/bg14/bg14/efffffeg41/eg2",
  "9/eg29/eg14/effefffffaffag11/ag14/bffffdg21/eg14/eg23/9g11/bg29/9ffffd8g32/cg29/dfffff",
  "fffcffffdg12/efffffeffff7g12/dffffdcfffffeffff7g18/dg35/4ffffdg135/7f7fffffffff6f7g21/",
  "efffffff7g45/6f7g12/eg16/7ffffffeg28/7ffffffefffffeg53/eg26/eg11/affbfffffbffdffefffff",
  "fffbffbg14/cg26/afffffbffdfffffffdg41/dg11/dg228/dg10/dg315/bg23/bfffff9g17/bg35/bg20/",
  "dg14/bg13/7g23/7g45/7f7g12/dfffff"]

/-- Packed bitset 7 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask7 : Nat := sunMask% [
  "fffdfbfffefbfffefefffffefffefeg15/cfafffefefffffag21/cg11/eg11/efefffcfffffdfag251/bg5",
  "3/bg41/bg135/6feg11/6fffffffff6f6fffff6fff7fffffff7fff6f6g11/efffff6g29/7g15/6fe6ff6fe",
  "g24/9ffbfdfff4ff7ff2feffffff3fffffbffbg32/bffbfffff3fe2ff4ffffffffcff2f2fffffffff3f4ef",
  "fffa0ff6f48ffaf4fff2fffffefaffffff9ffffafffefafff3f3ffffffdfffffdffff7eg10/7fff6f7fff2",
  "ffffffff6ff3f3aff2g14/6ffff6fffefffff3ffbffafaeff6f67ffff7affbfa3ffff3g18/eg14/af6ffff",
  "ff7ff3f35ff5ff3ffffb9ff9ffbffffbffffffdg20/3f7ffffffbffffb7ff7f7g18/bffbfffff7f3fff3ff",
  "ffffff3ffbf3g120/9ffdffbfffff8ffefcbfffffaffefeg12/9ffffc8ffffe9ffffdffffffag11/effcff",
  "fffffdfffeg14/dffdffcffcff0ffef02ff6fffffffdaffffag15/eff7ff6f68ffefd0ffff0affefag12/5",
  "g10/dg15/7f23ff6ff0ffff6g120/5ffdf5fffefffff5f7efffff6ff6f7g12/dffffccffefd5ffff5fffef",
  "eeffffeffffffcffcffffffffeffeg11/6f74ff5ff4fffffafffffefffffbffff7bffffbefffffeffff7g1",
  "2/affff6affff2effffeeffff6ffffffeg28/2bg11/6ffff52ffbf3aff8g23/8ffbffffdeffef56fffffef",
  "fafbeg11/6ffefffffff7bffbg11/af3affffffffdf3fffff1g11/7fffffbfffff5fffff5g11/9g11/bg11",
  "/7g17/5g17/3g11/5g132/dfffffeffffeg24/cff6f65ffff4effefe6ff7feg17/dg11/7g12/cffefcfffc",
  "fcfff6f7fff4f4fffffafff6fefffefdfff5fffffcf9g15/efbfff7f7fffffffffcfffffffdfffefffffff",
  "3fff6f2g135/df9fffffffffbfffffffbfffdfdfffbfdfff9fffff9fdfffffdfffffffffbfbg23/dffffff",
  "fffbfbfffbg11/9fb9ff7fbbff3f78ffbf6affffaffffff8ffffeffffffdffff6aff3f79g16/affffffeg1",
  "0/7fffffffff3f3g12/dffffb"]

/-- Packed bitset 8 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask8 : Nat := sunMask% [
  "fffffffffefbfffeg11/eg17/eg13/bg21/eg23/efffffeg259/bg53/bg41/bg159/6g23/6g65/6ff7ffff",
  "eg33/efffffafeffffff3fffffbffbg32/bffbfffffffebg11/cffff6fffffffff7f5efffffeffffefffff",
  "ffff7fffffffeffffffdg23/dg11/eg14/7f7fff7ffffffff6ffbf3aff2g32/bffafeeff6f67ffff7affbf",
  "eg24/eg14/ef6ffffff7ff3fbfffdg11/dg224/bffdffbfffffbffffdffffffbg17/bffffcefffffbffffd",
  "ffffffag11/effeg29/dffffffff0ffff02g10/dbg28/e8ffffd0ffff0effffag41/3ffffff0ffffeg129/",
  "efffff5f7fffffffff6f7g21/efffffff7g11/eg33/6f7fffdffffffffafffffefffffbffff7bfffffeg23",
  "/bffff7affffaeffffeeffff6g35/2bg11/efffffbffbfbaffbg23/ag14/effffffffbfbeg11/effeg26/e",
  "g16/dg41/dg11/bg47/bg191/dg63/dfefff6f7g15/6g17/cfdg21/7f7g29/3fffef2g137/9fffffffffbg",
  "23/bfffff9fffffffdfffffffffbfbg33/bfbg15/9ffdffffbbff3f7fffbf7ag28/6aff3f7dg16/affffff",
  "eg20/3f3g12/dffffb"]

/-- Packed bitset 9 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask9 : Nat := sunMask% [
  "g11/bg11/eg29/efffffbg47/eg263/bg95/bg159/7g11/7g77/7ff7g38/7g14/3fffffbg35/bg14/7ffff",
  "ffffcffff6fffffffff7f5efffff6ff7f6fffffffff7fffffffeffffffdffffefffffffff7f7g12/dfffff",
  "eg14/7f7fff7ffffffff7ffbf3aff3g32/bffbfafff7f67ffff7affffeg24/eg16/6ffffff7ffff3ffffff",
  "3ffffbbffbg44/bfffff7ffff7g29/bg12/3ffff3g120/bg23/bg17/bffffdffffffbffffdffffffbg22/d",
  "g30/0ffff02ff7fffffffdaffffag23/effffff0ffff0effffeg12/7g10/dg15/7f2ffffff0ffff7g125/5",
  "fffffffff7f7fffffffff7f7g23/dfffff7g45/7f7fff7ffffffffbg11/bffff7bffffbg29/7bffff3g11/",
  "7g35/3g12/efffffbffbfbg27/bffbg11/effffffffbffeg11/eg11/bffbg31/5g11/7fffffbfffff7g41/",
  "7g17/5g17/3g155/eg35/efffffefffffeg53/efffff7g11/bg23/9g23/7g17/dg11/3fffff2g252/9ffff",
  "bbffbff8fffffaffffag18/dffffefffbff9g23/eg35/dffffb"]

/-- Packed bitset 10 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask10 : Nat := sunMask% [
  "g11/bfffeg11/eg31/bg21/eg11/eg11/efffffeg259/bg53/bg41/bg159/7g11/7g77/6ff6ff6g26/9fff",
  "fffff6ff7ffeffffffff3fffffbg35/bffffffff7ffaff6ffffffffcffafbfffffffffbfdeffffbaffeff8",
  "ffafdfffag14/bffffbfffefbfffbffffffffdfffffdfffffeg14/efffffaffffffff7ffbf3bffbg43/77f",
  "fff7bffbfbg39/bf7ffffff7ffff3ffffff7ffffbg53/bg35/bg12/7ffff7g120/bfffffbfffffeffeffff",
  "ffffag22/dffffffbg11/ag11/effefffffffdfffeg20/effeff1ffff3fff7fffffffdbffffbg18/7ff7f7",
  "ffffff3ffff3bffffbg23/dg17/3bff7ff1ffff7g125/7fffffffff7g11/7f7g24/7ffff7g45/7fffff7ff",
  "7g22/7g17/7g23/7g11/7g35/7g12/6ffff72ffbf3affag23/afffffffdfffef56fffffeffafbeg11/6ffe",
  "fffffff7g15/afbeg16/9g17/bfffff7fffff7g35/7g17/5g17/3g183/7ff7g11/7ff7g44/dg16/7fffff5",
  "fffffbg11/dg11/dg17/bfffff7g17/dg11/bfffff3g252/dffffbbffbffcfffffaffffbffffffag20/bff",
  "bg23/eg35/dffffb"]

/-- Packed bitset 11 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask11 : Nat := sunMask% [
  "fffffbfffffffffeg11/eg17/efffffefffffffbg21/eg23/efffffeg313/bg41/bg149/7fffffffff6f7f",
  "ffffffff7fffffff7fff6f7g63/6ffeg41/7g11/3fffffbg35/bg11/2g11/cffbfbfffffffff3f5effffba",
  "g14/bg14/bg10/bg12/dg11/eg14/7f7fff3g11/bfbg36/bffafffff6f77ffff7affbfb3ffff3g33/ef7ff",
  "ffff7ff3fbg23/bg41/bfffff7g29/bg12/7ffffbg120/9ffdffffffffbffffdffffffbg17/9ffffdfffff",
  "fbffffdffffffag11/effcg29/dffffffff8ffffbg12/affffbg30/2ffff1affffbg12/dg28/3ffffff0g1",
  "40/7f7fffffffff6f7g29/7g45/6f7g29/7g53/7g35/7g12/eg11/aff8g23/affbffffdfffef56ffffffff",
  "bfbeg11/6ffeg26/ag16/9g41/dg204/dg46/dg54/dg10/dg11/5fffffbg23/dg17/bfffff7g29/bfffff3",
  "g135/df9fffffffffbfffffffbg15/bfffff9fffffffdfffffffffbfbg33/bfbfffbg14/dffffbffffffff",
  "fbf7affffbg29/7g17/bffffffeg35/dffffb"]

/-- Packed bitset 12 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask12 : Nat := sunMask% [
  "fdfbfbfffffbfbfefffffffbf9fafffffbfffdfffffffefff9fafffbfffbfffffff9fffbfffffffdfeffff",
  "fffffbfafff9fbfffffafbfffefff9fbfbg247/bf6f3fbf6f7fbfffbfbfff7fffffffff7g11/efffffff7f",
  "bfffbg25/bfeg11/7f3fffefffffeg125/bfbfffafbfff2f7fffffbfff2f7fffafffffffff7f6f7fffeg11",
  "/bfbf7fff3g27/bfbfffbfffffafffff2fbeg29/1ffffff5ffff77fffff3ffff3bffffbbffff89g28/b9ff",
  "ffafffff1g11/8dfbf9ffffffaff3f5ebfffb4df7ff8ffbf5f7fffffdfff5ffffffbffffbf9fffbf3f3f7f",
  "fffffd5g10/eg11/cff7f5fff3fffffff1bffbfb23fbffffffffabfffffbfff5fffbfffffffffdfdfdfdff",
  "f77bfff7bbfbfb91fff3ffffffd7fdg15/1f9f98ffbf5ffffff61f9f1cffffb67fffbffffffebfffbf9fff",
  "74ffff7f5g11/1fff7fffffffdfffbc5fff7g18/efffffebfffbg12/67fff7g120/9ffdffafffff8ffefdb",
  "ffffbag14/effdffcfffffeffbg11/8ffdg11/cg11/efffffdfb8ffef9fffdffcffcff8ffffbf3ffff8bff",
  "fdaffffb8ffffdfffffff7ffff57fff5ffffff2ffff3bbfffbg12/57g11/bg15/12fffff0ffff7g129/eff",
  "7ff7f7fffffffff6f7fffeg20/7ffff7g18/7ffeg11/eg11/6f77ff7ff7fffffbffbfffff2ffbbfff7bbff",
  "fbffffff7ffef7ffffff7ff6ffffffff3bg10/bbfff3fffffffffeg11/affffffffbff2f3fff6ffffffffe",
  "fffff2ff3f32ff0f5g12/2ffffffff4fffffffdfff6f76ffffffff9fbaff1f3ffffff7ffcg20/aff2f1aff",
  "fff3ff3f3g252/1ff7f5bfffff1ffff5g19/7ffff3ffff7bfffffb7f7fffffffff7g16/b7f7ff9ff7fffff",
  "fff17fffffffffdf7fff7fffff5fbfffbfbfffffffffdf7fffffffffdfbfffffbfff7fbfffbf7fff7g19/b",
  "fffff3fff9fffff3fffffff7fff5g123/df9fffff7fbfbf7fbfffbf9fdfffffbf7f5fdfff5fdfffffdffff",
  "fffff9f9fbf3fbf3fffffff7g11/bfbfff9f9f9fffbf9fffffff5f9ffdffdff7ff3ff4ff0ffeg11/4ffaff",
  "ffffff7g11/6ffffffff9g17/dg11/bfffff3g14/dfffff"]

/-- Packed bitset 13 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask13 : Nat := sunMask% [
  "fffffbfffffffffefffffffbfffeg17/efffffefffffffbg21/eg11/eg11/efffffefffffffbg255/7g23/",
  "7g217/7g11/7g17/7fffeg19/7g45/effeg29/3g11/7g11/3fffffbg35/bfffffafffff1g11/cffbfbffff",
  "fffff3f7effffb4ff7ffaffbf7g11/5ffffffbg10/bg12/dg11/eg11/cff7f5fff3ffffffffbffbfbg23/7",
  "g15/dffffffff7ffff7bffbfbbffff3ffffffdffdg17/bfb9ffbf7ffffff7ffbfbcg17/effffbffffff6g3",
  "4/beffff7g18/eg10/bg12/6g125/9ffdffffffffbg11/ag17/dg11/bg11/ag14/cg11/effffffffeffeff",
  "fffdffcffdffcffffbg12/effffbcffffdg12/7ffff7ffffff6ffff3fffffbg12/dg28/1ffffff4g140/7f",
  "7fffffffff6f7g29/7g33/eg11/6f7fff7g25/7g17/7g35/7g35/7g12/eg11/aff2g14/bffffffff6fffff",
  "ffdfff6f76ffffffffbfbeffff7ffffff7ffcg23/2f1afffff3ff3fbg257/7g36/7ffff7fffffffff7g32/",
  "dff7ffffffffdg10/dg11/7fffffbg23/dg17/bfffff7g29/bfffff3g11/dg123/dg11/bfffffffbfffdff",
  "fffbg11/dg17/bfbg33/bfbfffbfbg12/dffdg11/bffeg11/6g11/7g11/eg44/3g14/dfffff"]

/-- Packed bitset 14 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask14 : Nat := sunMask% [
  "g11/bfffeg11/eg23/efffffffbg21/eg11/eg11/efffffefffffffbg249/7fbg27/7g25/bg39/7fbg141/",
  "eg17/7g17/7g71/6ffeg29/3g23/3fffffbg35/bg11/3g11/cffbfbfffffffffbfdeffffb4ff7ffaffbf7g",
  "11/dffffffbffffbfffffbfffff7ffffffdg11/eg14/7f5fff3g11/bfbfffbg19/5g17/dfffff7fffff7ff",
  "fbfbg15/dg23/bf5fffffffff9f1dfffff7ffffbg11/bfffff77g22/7g11/bg35/bg138/9ffdffafffffcf",
  "fefdbfffffag17/dg11/bg11/ag14/cg11/eg11/efffffdffcffcff9ffffbg11/dbffffbg23/7ffffff3ff",
  "ff7bffffbg12/5g28/13fffff1ffff7g252/bfffffbffffbg11/7g18/bg16/7g35/3g12/efffff2ffbf3bf",
  "f9g14/bffffffffcfffffffdfffef76ffffffffbfbeg11/7ffcg23/af1ag269/bg10/5g30/bfffffbff7g2",
  "6/bffffffff7ffffffff9g16/7fffffdfffffbg23/dg17/bg35/bfffff7g252/dffdfffffbffcffbffeg11",
  "/effbg20/eg59/dfffff"]

/-- Packed bitset 15 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask15 : Nat := sunMask% [
  "g15/efffffffff9feg21/dfffffbfffbfffffffbfffbfffffffdfefffffffffbfeg11/efbfffefff9fffbg",
  "279/7g51/bg175/bg15/7fefffffeg11/bg41/bfffffbfffffaffeg29/3g12/7fffff7g10/bbffffag29/b",
  "fffffafffff1g16/bffffffafffffebffff4dffffaffff7fffffffdfff5ffffffbffffff9fffbfbfff7fff",
  "fffddg10/eg11/cffff5g17/bg19/bg23/dfff7fffff7g37/7fffbfffff5g11/deg17/ebfffff9ffff6fff",
  "fffdg11/5g11/dfffbg24/eg10/bg138/bg11/ag11/ag17/dg11/bg47/cg11/cfffffbffffbffffffbg30/",
  "7fff7ffffff3ffff7bbfffbg12/5g28/13g263/bffffffbg15/7g18/bg11/bbfff3fffffffffeg11/bffff",
  "ffffbffag14/eg11/bffbg14/2ffffffff6fffffffdfffff76ffffffff9fbaffbfbffffff7ffcg23/af1g2",
  "64/bg47/bffffffff7g32/9g11/3g24/bg27/dfffffffbfff7fbfffbg31/7fffbg13/7fff5g255/ag17/ag",
  "29/9g17/dg38/"]

/-- Packed bitset 16 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask16 : Nat := sunMask% [
  "g15/eg11/eg17/efffffafffffffbg11/bfffffffffeg29/efffffbfbg255/7g23/7g215/bg11/bfffffbg",
  "29/bfffffffbg27/bfbfffbfffffbfffffbfbeg29/3g11/7g17/bg35/bfffffafffff1g16/9fffffffff3f",
  "7efffff4ff7ffaffbf7g11/5ffffffbg10/bg24/eg11/cff7f5fff3g128/dg17/eg11/6ffff7g29/bcffff",
  "7g18/eg10/bg138/9g11/affeffffffffag17/dffefffffeffbg11/cffdg11/eg11/efffffffbaffefbfff",
  "dffcfffffdg23/dg17/5ffff5ffffff7ffff7g18/7g28/57g146/7f7fffffffff6g31/7g33/eg11/6f7fff",
  "7g25/7g17/7fffffffff6g25/7g33/eg14/eg11/bff2f7g12/3g16/dfff6f76ffffffff9fbaff1f7ffffff",
  "7ffeg23/2f1afffff3ff3fbg252/bff7f7g36/7ffff7bffffffff7g26/bfffff9ff7g31/7g29/dg17/bg53",
  "/dg135/bg11/dfffffbf7g15/dg11/9fbg39/bfbg132/"]

/-- Packed bitset 17 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask17 : Nat := sunMask% [
  "fffffbfffffffffaf7fffffbg21/ef7fff2f3fffffbfffffbfff7f3fffffffffeg23/2fffff6fffff3fbg2",
  "40/bg37/77ffffffffbg11/bg13/7g27/bg11/bg140/af7fffffbfffbg19/7g15/bfbfffef7fffeg23/bfb",
  "fffaf7fffbfffffafbeg35/5fffff7feeffffffff2f2ff7bfbbffaffaffff4dfdg18/bffffdafabf71ff8f",
  "fffffffcffff9ffffffaff3f7effffbcfdg17/dff5ffffffbfcfffffbffbg24/efefffffffffcff7f5fff3",
  "fffffbffbffffbg45/dffffffffbffbfb3ffff3ffddg23/3fbbf59f7ffffff7ff3fbg12/ef7fffefbffbg1",
  "2/4f5g14/bffffffeffffbfffff7g18/eg10/bffffffcfffff4fffff8ffff9fffffffffeffefaffbafd8ff",
  "ffffffeffeffdfdcfd9ffffbbf8ff9efdfffbffbfffffdfdfffeffffffffefefffaffaffbfbfffdg11/9g1",
  "1/affeffffbg21/dffcfd8fffffbf9fffffffffaffeffffddfffffeg10/affffffcfb8f8ef9fffdfffffdf",
  "fcffffbg12/efafffcfdfffffffffefffff5fcffdcffffb6fbff3effffb6ffffbg35/1g11/9g20/efffff7",
  "g17/c4fffff6ffffafffff9dg10/6efffffeg10/affffffcfdg15/dg16/77f7fffffffff6g10/7fffffeff",
  "ffff6f7ff6ff7g14/6eg23/effff66f7fffeffffffffcg11/ef7ff7ffffffef7g18/6g10/5fffefffffeff",
  "ff7ff7dfdg24/dfdcfdg12/eg11/af32f7ffeg15/6f76fffffffdaff4f36f6fffefd9fb2ff2f7ffffff7ff",
  "eg23/0f1aff9ff3ff1fbfffff9ffffffff37fffffffbff7bg10/75fffffdfdffffffff3ffdfffffffff7ff",
  "ff7dfdg14/bffffff9ffffb1fffff1g142/7ff7g30/dfffff7f5ff5ffdffffff7g32/df57g254/bg11/bf3",
  "bf7ffbffb3ffdg10/5dff7fddfffffff7ffffffbf99fbbfffffff7dfdg14/bfffbff9f9ff7ff3g132/"]

/-- Packed bitset 18 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask18 : Nat := sunMask% [
  "g15/bg31/7fff3f7g15/7g41/7g505/7g29/7g57/eg11/effeg35/7fffff7ffeffffffffafffffbffbffaf",
  "fag26/bffffdaffbff3ff8ffffffffeffffdfffffffff3f7efffffeg22/5ffffffbg35/eg11/eff7f5fff3",
  "fffffbg140/eg41/eg29/eg23/7g10/dg21/8g31/dg21/eg17/ag20/9g11/bg29/dffcff8fffffbg14/eg1",
  "1/eg17/cff8ffefdfffdffffffffcg17/efffffcg17/5ffffdcfffffeffff7eg58/dg135/7f7fffffffff6",
  "g23/efffffff7g39/efffff6f7g12/eg16/7ffffffeg35/efffffeg53/eg16/7g30/aff4f7efffffeffbff",
  "3ff2ffffffff7ffeg26/afffff3ff1fffffffdg41/dg11/dg228/dg10/5fffffffff7g32/dg272/bg11/dg",
  "17/dg17/bg176/"]

/-- Packed bitset 19 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask19 : Nat := sunMask% [
  "fffffbfffffffffeg29/efffffafffffffbg11/bfffffffffeg23/afffffeg287/7g217/7g29/7g69/effe",
  "g41/7g11/bffff7bg35/bffffdaffff73g11/cffff9fffffffff3f7efffffcg22/5ffffffbg10/bg24/eg1",
  "1/cff7f5fff3ffffffffbffffbg45/dffffffffbffbfb3ffffbg27/3fbbffff7ffffff7ff3fbg12/efffff",
  "eg41/eg29/eg23/6g125/9g11/bg29/dffffdffffffbg11/eg14/eg17/dfbaffefbfffdffffffffcffffbg",
  "12/efffffcg17/5ffffdffffffeffff3effffbg41/1g11/9g135/7f7fffffffff6g31/7g45/6f7g12/eg16",
  "/7g42/efffffeg53/eg11/aff2f7g21/6g11/6f7efffffeffbfb3g11/7ffeg23/2f1afffff3ff3fbfffff9",
  "g41/dg251/5fffffffff7g32/dg272/bg11/dg17/dg17/bfbg41/bg132/"]

/-- Packed bitset 20 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask20 : Nat := sunMask% [
  "g51/3f7g15/7f7g39/7fffff3g281/7g215/bg11/bg19/7g15/bg35/bfffffbfffffbfffffbffeg41/7g17",
  "/bfffffag10/dg18/bffffdafffff1g16/dffffffbff3f7ffffffdg22/5ffffffbg47/dff7f5fff3g146/e",
  "g95/cg125/9g11/affeg26/dffeffffffffbg11/effffffffdfffffeg17/dff8ffefdfffdfffffdffdg23/",
  "dg17/5ffffdg11/7g47/5g57/6fffff6g23/efffffeg53/7f7fffffffff6g31/7g15/eg29/6f7g12/eg11/",
  "effff7g48/effff7g48/eg14/2f7g29/dfff6f7effffffffbffaff3f7ffffff7ffeg23/2f5afffff3ff3g3",
  "01/7fffffffff7g32/dff7g269/bg11/dg25/7fffffffffbg11/dfdg162/"]

/-- Packed bitset 21 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask21 : Nat := sunMask% [
  "g17/7g33/3f7g15/7g41/7g286/7g21/bg13/7g27/bg11/bg140/bg11/bg35/bfffffefffffeg23/bfffff",
  "af7fffbfffffbg38/7g23/bfbfffag10/dg18/bffffdafafff3g16/dfffffffff3f7g29/5ffffffffcg35/",
  "eg12/7f5fff3g146/eg95/5g10/dg14/affffff9g17/efdffffffff9ffdg17/dfffeg17/ag20/9g11/bfff",
  "ffffbg24/effdfffffbf9g18/dfffffeg10/affffffcff8f8efdg12/dg23/dg17/5ffffddg10/7ffffff7g",
  "104/6g10/dg11/7efffffeg17/eg34/77f7fffffffff6g10/7g17/6ff7g14/7g24/effff66f7fffeffffff",
  "ffcg13/7ff7ffffffeg20/6g10/dfffffffffefffffff7g30/eg14/eg13/3ff7ffeg27/bff5f7ef6ffffff",
  "9ff3ff2ffffffff7ffeg23/4f5affbff3ff3fffffffdffffffff37g22/77fffffffdffffffff3g12/7ffff",
  "fdfdg14/bg12/1fffff3g176/dfffffff5ff5ffdffffff7g32/df5g255/bg11/bf3fffffbffffffdg10/7g",
  "21/bff9ffbfffffff7dfdg14/bg11/7g135/"]

/-- Packed bitset 22 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask22 : Nat := sunMask% [
  "99fddb88ffeacffcceaafefa88fedadcfccfffffff88fdcaeefeee88fccacffffeaafffbb8fcca88fccbcd",
  "fefeaafefaaafeebf8feca88fccb88fccag121/dfdddeefeeecfffccccfefcecffdcecfcccfffeeeddfddd",
  "ecfcccccfcccccfcccfffffeddfdddccfeefeffeefeefeeefffffffcfeccccfcceccfccc40f5dff0f7eb4f",
  "f4ccffffff48fcd8f4f4cff0f4fc40f4c8e6f4cc6cfcdcd9fdd9ffffff50fce858f4d954f4cc63f6fa6efe",
  "eef0f6c840fcfa60f4cc22faff22f2f2bffafeabffff2ff2f226f2f6f2f2f222f2f2fefffe2af2f223f2ff",
  "aafbfa32faf232f6f766f6f66ef7f6bbf3f3f6ffff26f2f233f3fbffffff89faeffff0ef00f1ff08f1ff04",
  "ffeff0f0ff00f0efecfcef0ff8ef8ff8ef2ag10/40f5ef55f5ff66f6ef22f2eff0f2ff10f1ef00f0ef64f4",
  "df00f2ef0ff0cf00f0ff08f0ff15f1dff1f4ef23faef64f4cf1bf3df01f0cf2ff3ff34f8cf00f4cffcf4ff",
  "ffffffaafafff0f2cf22f4cf00f0cfa8fada88fae8aff8cc8afff888f8f88ff8fcf8f8e8c8fcc8fcfccc88",
  "f8ca88fcc9aafbfa98f8c899fdf9ccfccdaaffeaaafafafcfeec88f8caffffff51f9d151fbf35ff9f551f9",
  "f359f9d157ffd5f9f9ff51f9d17dffd55dfdd551f9d1ffffffdbf9d951fdd155fdd573fbf3f7fff7f9fbd5",
  "51f9d359f9d198f8d819f3f11ff0c410f8f098f1d05ff4c6f0f0f012f0c0f5f5f51ff8d010f1f0ffffff10",
  "f8c0g12/76f6e6fafaeaf0f6c0f5f4c732f2e2fff3dbf3f7fffffbd7f5f3fff9f7d7f5f3d7f3fbf3fff3d7",
  "fff7fff9f3d3fffffffbf7f3f1fbd3f9f7d3ffffdff3f7f3fbfbfbf9fbd3f1ffd3f1f3f389f8d800f2e84f",
  "f4ce00f0f82af2fffffffff2f2ea00f0c874f6cc1df1d9ffffff2ff3ff14f8c946f4edd5f5fd22f2eaf3ff",
  "fbf4f6cf00f0ca44f4cf0effd002f2e88ff8cc02f0f0g15/8e823f6e66ff4cf0effc08bf8c8fafff213f9d",
  "f13f5d146f5f4f2f2f222f2eaf2f2c00ff0c202f0c6g120/19f1d19bfbf91ff1df19f1f15df5d51df1ddff",
  "ffff99f9f97df5d519f1d119f1d13bf3ff1bf9d319f5d15ff5d73bf3f3fffffff9f3df19f1d319f1d311f1",
  "d155f7f51ff1d513f9f13bf1f735f1d5f5f1f1ffffff75f5d51df1d151f1f13bf3f399f9db11f5d1fdf5d5",
  "33f3f3f3f3f3f1f7d133f3f3ffffff4ff1f10ff3f1ffffff0ff2f5ffffff0ff1c5fff0e18ff8c96ff6c50f",
  "f1c30ff0d16ff3f31ff8f10ff4cf6ff4c52ff2e72ff2e7fff2d1fff0c3fffffffaf8d0fcfee4fff8ecfaf8",
  "f0f9f9d1fff9c4fffffffaf8cffdfcd6fafafff8ffcffffff6f8f8c0f8fef1fcfcc4fafae2fefee6f8ffc0",
  "fffffff8f8c088fcd88afaff8ffacf88f8f889ffdf9df9fdf8f8e888f8c8fdfddd88f8cf8ff8c8aefbfadd",
  "f8cc88fcc9eefeeeeafaeffffffffafaeac8f8fa88f8e8fff4d41ff2e4ffffff1ff0f41ff8f4g12/1ff0e4",
  "7ff4f41ff0c41ff2c43ff3fefff8cf1ff4c5fffccc3ffae63ff2e6fff2cffff0f61ff0c460ffdf61ffef2f",
  "ffcff0ffff6cffdf64ffcff4ffef20ffcf65ffdf28ffcf20ffcf3affff74ffcf20ffcf64ffcf22ffef22ff",
  "eff1ffdf2affcf24ffcf42f5dffff7e04ff5c440f5f048f5d044f5f4f0f5e240f5c064f5e648f5c8ffffff",
  "6efff250fdff46fdc14cf5c462fffa62f7e6f8ffc840fdc2d0f5d2g120/8ff8d8bffbfb8ff8cc8ff8f8fff",
  "fff8ff8ecfff8e88ff9c8fffccdaffaee9ff9ffffffffbff8c88ffce9effcccg18/8ffbca8ffac8"]

/-- Packed bitset 23 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask23 : Nat := sunMask% [
  "99fddb88ffeacffcceaafefa88fcda9cfccfffffff88fdcaeefeee88fccacffffeaafffb98fcca88fccbcd",
  "fefeaafefaaafeebf8feca88fccb88fccag121/dfdddeefeeecfffccccfcfcccffdcccfcccfffeeeddfddd",
  "ecfcccccfcccccfcccfffffeddfdddccfeefeffeefeefeeefffffffcfeccccfcceccfccc40f5dff0f7eb4f",
  "f4ccffffff48f4d8f4f4cff0f4f840f4c864f4cc4cf4dcd9fdd9ffffff50fce850f4d954f4cc63f6fa66f6",
  "eef0f6c840f4fa40f4c822f2ff22f2f2bffafeabffff2ff2f226f2f6f2f2f222f2f2fefffe2af2f223f2ff",
  "aafbfa32faf232f6f366f6f666f7f633f3f3f6ffff22f2f233f3f3ffffff89faeffff0ef00f1ff08f1ff04",
  "ffeff0f0ff00f0efecfcef0ff0ef8ff8ef2ag10/00f5ef55f5ff66f6ef22f2eff0f2ff10f1ef00f0ef44f4",
  "df00f2ef0ff0cf00f0ff08f0ff15f1dff1f0ef23f2ef64f4cf19f1df01f0cf2ff3ff10f8cf00f4cff4f4ff",
  "ffffffaafafff0f2cf00f0cf00f0cf88f8da88fae88ff8cc88fff888f8f88ff8fcf8f8e888f8c8fcfccc88",
  "f8ca88f8c9aafbfa98f8c899fdf9ccfccdaaffeaaafafafcfeec88f8caffffff51f9d151fbf35ff9f551f9",
  "f359f9d155ffd5f1f9ff51f9d175fdd55dfdd551f9d1ffffffd9f9d951fdd155fdd573fbf3f7fff7f1fbd1",
  "51f9d351f9d198f8d811f3f11ff0c410f0f018f1d05ff4c6f0f0f010f0c0f5f5f51ff0d010f1f0ffffff10",
  "f8c0g12/76f6e6bafaeaf0f2c0f5f4c732f2e2fff3d3f1f3fffff3d7f1f3fff9f3d3f5f3d7f3f3f3fff3d3",
  "fff7fff9f3d3fffffffbf3f3f1fbd3f1f7d3ffffdff3f3f3fbfbfbf1f3d3f1ffd3f1f3f389f8d800f2e84f",
  "f4ce00f0f82af2fffffffff2f2ea00f0c874f4cc19f1d9ffffff2ff3ff10f8c944f4ed55f5fd22f2eaf3ff",
  "fbf4f6cf00f0ca44f4cf02ffd002f2e08ff8cc02f0f0g15/8e823f2e26ff4cf0affc08bf8c8fafff213f9d",
  "f13f5d146f5f4f2f2f222f2e2f2f2c00ff0c202f0c2g120/19f1d199fbf91ff1d719f1f15df5d51df1d5ff",
  "ffff99f9f97df5d519f1d119f1d13bf3ff19f9d319f5d15df5d73bf3f3fffffff9f3df19f1d319f1d311f1",
  "d155f7f51ff1d511f1f119f1f315f1d5f1f1f1ffffff75f5d519f1d111f1f13bf3f399f9db11f5d1f5f5d5",
  "33f3f3f3f3f3f1f3d133f3f3ffffff0ff1f10ff3f1ffffff0ff0f1ffffff0ff1c5fff0e18ff8c96ff4c50f",
  "f1c30ff0d12ff3f31ff8f10ff4cf4ff4c52ff2e32ff2e3fff2d1fff0c3fffffff8f8d0fcfee4fff8e4f8f8",
  "f0f9f9d1fff9c4fffffff8f8cffdfcd6fafafff8ffcffffff6f8f8c0f8fef1fcfcc4fafae2fefee6f8ffc0",
  "fffffff8f8c088f8d888faff8ff8cf88f8f889ffdf9df9fdf8f8e888f8c8fdfddd88f8cf8ff8c8aafbfa99",
  "f8c888fcc9eefeeeaafaeffffffffafaea88f8fa88f8e8fff4d41ff2e4ffffff1ff0f41ff0f4g12/1ff0e4",
  "7ff4f41ff0c41ff2c43ff3f6fff8cf1ff4c5dffccc3ff2e63ff2e6fff2cffff0f61ff0c420ffdf21ffef2f",
  "ffcff0ffff6cffdf64ffcff4ffef20ffcf65ffdf28ffcf20ffcf3affff74ffcf20ffcf64ffcf22ffef22ff",
  "eff1ffdf20ffcf20ffcf40f5dffff7e04ff5c440f5f048f5d044f5f4f0f5e240f5c064f5e648f5c0ffffff",
  "6af7f250fdff40f5c144f5c462fff262f7e2f8ffc840f5c250f5d2g120/8ff8d89ffbfb8ff8cc8ff8f8fff",
  "fff8ff8ecfff8e88ff9c8fffccdaffaea9ff9ffffffff9ff8c88ffce9cffcccg18/8ffbca8ffac8"]

/-- Packed bitset 24 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask24 : Nat := sunMask% [
  "dfffdfbfffebcffecfaffffefffefedffeefffffff9fffcafffffefffecaffffffeg11/effecfcffeffbff",
  "fffaffffbffffffcffecfcffefeg126/effeefffffddeffffcffffffefffedfffeeedfffdfffffddcffecc",
  "fffeccfffffefffffffffeefefffeg19/cffecfeffefcfff7fffff7fbfff7g17/7g17/7g13/bg39/7fbg14",
  "1/eeffff7g11/7ffffffeffff7g24/eg35/eg10/7fffff6ff6ff6g11/7cfffffffaff6ff9ff7fffff6ef3f",
  "feefffffff3ff7ffbg17/cfffcffffeffffffffbffffffff7ffaff6efffffffaffadaffffffaffbcdeffff",
  "8affefe8ffafefffaeafffed8ffffff8ffbdafffed9fffbfaffffffdfffffcffecg18/dfffbefffffff5ff",
  "bf1fffbffffffff7g11/dffffffffbfffffbf97ffff75ffff5fffff9g12/dg26/bf5ffffff5ffff1ffffdf",
  "3ffffbbffbdg22/bfbg11/7ffffffbffbfbg33/bfbfffffbffffdf3ffff3g120/affeffefffefeffecffff",
  "fffaffag11/bffbfffccfffefcbffbfdffffffaffbffffffffeffeeffffffdfffbg14/affacfeffeff0fff",
  "f06ff6ef9fffdd6ffff4g15/ae87ff6e66ff6df0ffff0effac8g12/7fffdfcffffcfffbg11/3f3affaff0f",
  "fff6g120/dfffd5ffffff7g10/57ff7f7fff7ffffffffdffffdffffdd5ff7d7ffffddg12/dff7dg22/7ffd",
  "ff7df5fffffbfffff7fffffbffff7bffffb3ffff7fffff7g12/7ffff7bffff3g11/7ffffff7g22/bfffff3",
  "bg16/12ffbf3g11/5ffffffbffbeffffaebbffff96ffed52ffbcfaffaf9effffbffffff6ffecffffef5bff",
  "bg11/bf9g15/bd1g10/effffff2fffff7fffbe4g16/d7fffbg13/6g16/c4g10/effffff5g21/bg13/bffff",
  "fffffbg23/bfffffbfffffffbg33/bfbfffbg11/7d6fff6efffffff7ffff6fffef7g15/6e67ff6ff5ff6ce",
  "fffefe7ff7ffffffff5ff7dffffeffffffff7ffff7fff7ffffffffdffefeefffff6g35/bfffff7fffff2ff",
  "fffafffff7g17/efffffbg17/afffff2g245/bfffdbbffbffafffcfaffffaffffffaffaeeg11/afffedfaf",
  "faeeg18/effeeffffeceg29/b"]

/-- Packed bitset 25 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask25 : Nat := sunMask% [
  "ffffffbffffbcfffffaffffeg29/efffffbffffffeg11/efffffdg286/bg95/bg252/7g29/9g11/bg11/3g",
  "41/bg23/effffeg17/dffffffcffffeg11/effffffdffffeg18/dfffffdg35/7ffff3g41/bfffff77ffff7",
  "g47/7ffffff7ffff3ffffff3ffffbbg47/bg40/bg12/3ffff3g120/bg41/bffffdfffffdbffffdffffffbg",
  "22/dg30/0ffff06g11/6ffff4g18/7ffff6ffffff0ffff0effffeg12/7g10/dg17/3g132/dffff5g36/dg1",
  "0/d5ffff7g18/dg35/7g17/bfffffbffffbg11/7g18/bffff3g47/3g18/bg35/bg11/afffffafffffeg11/",
  "eg46/5g17/3g11/5g35/7g17/5g17/7g150/7ffff6g35/efffffe7g11/7g17/7ffff7g18/eg41/bg11/bg1",
  "1/7g293/bffffbbfffffafffffaffffaffffffaffffeg11/affffffbg23/eg40/b"]

/-- Packed bitset 26 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask26 : Nat := sunMask% [
  "ffffffbfffffdfffffbg23/9g41/dg286/bg238/eg53/eg180/eg10/cffffffdg11/eg10/dcffffffdfffd",
  "effffddg12/dfffffdfffcg31/7ffff3g12/7g34/75ffff5g54/7ffff3ffffff3ffffbbfffdg24/bg59/bg",
  "12/3ffff3g120/bg41/bffffdfffffdfffffdg29/dg30/3ffff27fffefdfffdf7ffff4g17/a7fffe67ffff",
  "f5ffff4ffffccg12/7fffdfdffffcg155/7g17/5g18/dg10/d5fffdfffffddg12/dfffdg29/df7g11/7fff",
  "ffbfffffbffffbg11/7g12/7ffff7fffff7g18/7g47/bg35/bg39/dg42/3g10/effffff3g11/6g17/7g17/",
  "6g16/e6g10/eg144/eg12/7ffff6g22/e67fffffdfffcefffffeg30/7ffff7g60/bg71/bg245/bfffffbff",
  "fffbfffffbg11/bg51/efffffcg31/"]

/-- Packed bitset 27 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask27 : Nat := sunMask% [
  "ffffffbffffbdfffcfbg23/dffffefffffeffffeeg22/cg29/cfdffffeg251/bg95/bg142/eg229/bffffa",
  "g10/cffffff9ffffffbg15/dcg11/effffddfffffeffffffdfffffdfffdg18/dg12/7ffff3g12/7g28/dff",
  "fff77ffff7fffffdg12/dg28/5ffffffdffffdffffff3ffffbbfffdg24/bg11/7g47/bfffffbffffffbfff",
  "fbg120/bg119/3ffff37fffff9fffdf7ffff5g17/97ffff7ffffdf7ffff7ffffddg12/7fffdg24/3ffffff",
  "9g251/7fffffbfffffbffffbg11/7g23/7g41/bfffffbg18/3g23/bg23/7g23/7g46/3g10/effffff3g11/",
  "6g16/d7g17/6g16/eg11/effffff5g137/eg12/7ffff6g23/7g11/eg18/5fffdg13/7ffff7g378/bffffbb",
  "fffffbfffffbffffeffffffbfffeg12/effffdfffffeg23/efffffcg30/b"]

/-- Packed bitset 28 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask28 : Nat := sunMask% [
  "g11/bfffefffffffefffefeg17/efffffefffffag21/eg29/efffffffeg251/bg95/bg159/7g11/7g71/7f",
  "ffff6ff6ff6g20/bff7ffbff7fffff6ff7ffeffffffff3g41/bg11/aff6ffffffffeffafafffffffffbffe",
  "ffff8affefeaffafeg18/bffffafffffffffbfaffffffdfffffdg22/dg12/7ffbf3fffbg29/bfffffffdff",
  "fff77ffff7g45/bf5ffffff7ffff1ffffff3ffffbbg28/bg11/7ffffffbg40/bg12/3ffff3g120/bfffffe",
  "fffffeffeffffffffaffeg19/cfffffdbg11/ag11/effeg26/bfffffeffeff3ffff37ff7ffffffff7ffff5",
  "g17/b7ff7f7fff7ff3ffff7g18/7g28/3bfffff1ffff7g246/7fffffbfffffbffffbbg10/7g18/bffff3g1",
  "1/7ffffff7g28/3bg16/72ffbf3g29/bfffffffffef76fffffbffbffeg11/6ffeg11/bg31/3g17/2fffff7",
  "fffff6g35/7g35/5g141/6ffffffff7ffff6fffef7g21/6fffffffeffffff7ff7ffffffff5ff7g19/7fff7",
  "g14/efffff6g47/bg11/7g41/ag251/bffffbbffbffafffffaffffeffffffaffbg13/effffffbg23/eg40/",
  "b"]

/-- Packed bitset 29 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask29 : Nat := sunMask% [
  "g12/dfffffbg23/9g35/bg35/9g256/bffffeg17/eg11/eefffffeg35/eg10/eg12/eg136/eg47/efffffe",
  "f7g11/7fffeg13/7g11/7g136/affffebffffcfdffff8g22/dcffffffdfffdeffffddg12/dg22/bg18/7ff",
  "ff3g12/5g23/5fffd77fffdf5fffd5fffff5g12/dfffdg25/5fffd7dffffdffffff3ffffbbfffdg18/7fff",
  "ff1g11/57fffd5fffff5g35/bg12/bffffbfffffbg53/7g53/7ffffffbg41/bg11/7g65/bffffaffffef9f",
  "ffdffffffcg17/8ffffeeffffdfdffffcffffccg12/9fffdffffffeg23/eg252/7ffff7bg17/bffff7ffff",
  "f7ffffff7ffff7fffff7fffff7g35/3ffffff7g17/3g11/1g23/9fffff7fffff5g23/9g17/3g28/3g10/ef",
  "fffff1g11/6g16/d7g10/eg23/e6g10/eg19/bffffabg16/effffffbg10/ebfffeg18/eg12/bg34/ebg10/",
  "eg12/5ffff6g23/67ffffedfffdefffff6g30/7ffff7g138/7g17/5g23/7fffff7g17/7g11/5fffdfdg23/",
  "7fffffdg125/bffffbbfffffbfffffbffffdffffffbfffefffffffbfffffffffddffffeg23/efffffcdg29",
  "/9"]

/-- Packed bitset 30 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask30 : Nat := sunMask% [
  "g12/dfffffbg23/dg35/bg292/bg491/dg22/dcffffffdfffdeffffddg12/dg41/7ffff3g12/7g23/dffff",
  "f7fffff5ffff5fffff5g12/dg47/3ffffbbg28/3g11/7g11/7g48/bffffbg59/7g180/bffffbffffff9g10",
  "/dg17/bg10/dfdffffdffffddg12/bfffdg283/7g28/7g12/7ffff7fffff7fffff7g60/bg11/bg23/dg11/",
  "dg23/9g46/3g17/3g11/6g16/d7g34/e6g10/eg144/eg12/7ffff6g23/67ffffedfffdefffffeg30/7ffff",
  "7g378/bfffffbfffffbfffffbg11/bg51/efffffcg31/"]

/-- Packed bitset 31 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask31 : Nat := sunMask% [
  "g12/dg29/bg35/bg35/bg256/bg294/7g11/7g166/affffebg11/dg23/effffffdffffeffffddg12/dg41/",
  "7ffff3g36/7ffff77fffdfffffd5fffffdg12/dfffdg48/bbg28/9g11/dfffffdfffffdg48/bffffbfffff",
  "bg53/7g102/bg77/bffffbffffff9g10/dg30/dffffdffffddg12/bfffdg307/bg10/7ffffff7ffff7ffff",
  "f7fffff7g60/bg35/bg11/dg23/9g17/bg28/3g17/1g11/eg16/d7g34/e6g35/eg17/eg41/eg47/eg54/7f",
  "ffffffffdg37/7g143/7g47/7g29/5fffdg157/bfffffbfffffbg17/bg11/bg39/efffffcg31/"]

/-- Packed bitset 32 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask32 : Nat := sunMask% [
  "g12/dg65/bg35/dg256/bffffeg30/eg65/eg204/7g29/7g136/affffebffffdffffffdg23/eg11/effffd",
  "dg12/dg41/7ffff3g41/7ffffdffffff7fffffdg12/dfffdg25/5fffffdffffdg11/bffffdg24/9g11/dg1",
  "1/dg294/bffffbffffff9g10/dg41/dg12/9g292/7g18/bffff7g17/7fffff7fffff7g35/7ffffff7g17/b",
  "g47/7g23/9g17/3g28/3g10/effffff1g11/6g16/d7g10/eg23/e6g30/bffffabg23/bg34/eg12/bg34/eb",
  "g101/7g383/bfffffbfffffbg75/cg31/"]

/-- Packed bitset 33 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask33 : Nat := sunMask% [
  "g12/dg29/dg35/bg35/dg256/bffffeg36/eg46/eg12/eg136/eg53/ef7g11/7g166/affffebffffdfffff",
  "f8g23/cg11/effffddg12/dg41/7ffff3g48/7ffff7fffffdg12/dg34/7dffffdg11/bg29/1g11/5g11/dg",
  "294/bffffbffffff9fffdffffffdg28/dg11/ddg12/9fffdg289/bg22/7g23/7g66/bg35/dg11/7g23/9g4",
  "6/3g10/effffff3g11/6g16/d7g10/eg23/e6g10/eg24/bg119/eg17/6g23/7fffffefffffefffffeg30/7",
  "ffff7g378/bffffbbfffffbg10/dg10/eg17/ddffffeg23/efffffcg30/9"]

/-- Packed bitset 34 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask34 : Nat := sunMask% [
  "fffffffbfffadfffcffbfffbg18/dffffeg11/efffffefbfffffbfffabdffcfffffffbffffafffffffdfff",
  "eddffcfdffffeg132/dfffcffffffffdffdffffffefffffeddffddffffddfffffffdffcdg28/eeg12/ddff",
  "dfddffdef7ffffffffebffffcffffffffdffdcf7fffff5fffff5ffccffffddfffffffdffdffffffff3fffb",
  "fbg11/7fffaffffeff3fffaf5fffefdffdd77fffffbfffag12/7ffffeb7fffefffffff7g10/7ffffeg13/3",
  "fffab3fffffffffe7fffffbg11/77g20/efffffeffbfffffdffff7ffffff9g26/effbg10/59ffefddffff7",
  "fffefffffefffffff5fffeg127/bbffffffffebbfffdffbfff9fdfffdbg11/ddffccg11/efdffcdfbfffff",
  "ffffeg12/bbffeabffffffdfffcddffceffffff7bfffbf7g15/b7ffffff7fffff9ffffdfffddffffdd7fff",
  "fffdffddg11/b55ffdf55ffdd73fffbfffffffbffff55ffdfdffffdfffffffbfffbffffdffffffffdffdef",
  "ffffef9fff8g11/dfffffffdfffcfffffffbfffbg16/eeffffeefbfff8g132/bbffffffffefdfffcff3fff",
  "f7g12/bffffddffcfffffff7g18/7fffff7ffefd5ffff33ffeff7fffff5ffffddffdfddffdfbffffbfffff",
  "f9g10/dg41/dfffffffbffffdg12/bg11/bfff9dg263/9fffdffbfff97fffff7ffffffdfff9g19/dfffdfb",
  "fffffbfffbg11/dg13/9ffff7g17/bffffbg18/3g10/ddffffdffffff7g10/dg12/9g10/d3fffff3g10/9g",
  "17/affffefffffeffffff9fffffdfffffeg10/cfffffdg11/cg23/ccffffefffffeffffffdg11/9bbfffab",
  "bg22/bffffffbfffbffffeg18/eg11/efbg11/bffeg18/eg11/eg18/7g22/eg11/efffffeg12/1fffdffff",
  "ffeffffff3ffffeg383/abfffffbg10/dg23/dffffddfffffeg22/efffffcg23/cfbfffd9"]

/-- Packed bitset 35 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask35 : Nat := sunMask% [
  "g12/dffffffbg22/dg35/bdg34/dg246/7ffffffffebffffeg14/7g68/effffffff7fffeg136/eg53/eg35",
  "/efffffff7g131/bfffffffffebffffdffbfff9ffffffbg12/dfffcg11/efdffddfbg28/bg12/dffceffff",
  "ff7ffffbg40/ddffffdd7g10/dg12/dfffdg25/5fffdfdffffdfffffffbfffbg29/9g11/dg11/dg184/efd",
  "fffcg25/dfffcfffffff7g27/efdg23/dfffdfdfffffbffffbffffff9g10/dg41/dg12/dg293/bg95/7g17",
  "/bg23/bg11/dg11/7g23/9g17/3g28/bg10/effffffbg11/eg16/dg11/eg23/eeg10/eg18/9fffffafbg57",
  "/eg13/bg33/eg11/eg53/efffffeg30/3ffffeg401/dg23/dffffddg28/efffffcg30/d"]

/-- Packed bitset 36 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask36 : Nat := sunMask% [
  "g12/dffffffbg58/bdg34/dg246/7fffffffffbg19/7fffff7fffff7fffeg61/7fffeg204/7g29/7g142/b",
  "g11/dg23/eg11/efdg47/dfffeffffff7g22/bg54/dg29/5fffffdg377/9g10/dg41/dg12/dg293/dg10/d",
  "g13/dfff9g19/dfffdg23/dg18/7g17/bg47/7g23/9g17/3g46/bg11/eg53/eg29/9fffffebbg22/bfffff",
  "fbfffbg23/eg13/bg33/eg102/3g389/bfffffbg10/dg29/dg65/9"]

/-- Packed bitset 37 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask37 : Nat := sunMask% [
  "fffffffbfffadffffffbg39/efffffffbfffffffffabg35/dg270/dfffcfffffffdfffffffffefffffdg55",
  "/dfffeg145/bg17/9g29/bg10/59g28/7g142/bfffffffbfffffffffdbg16/eg11/efffffffbfffffffffe",
  "g18/bg11/dffffeffffff7g23/7g29/7g22/b5fffff5g23/5fffffdg377/9g52/dg12/dg29/dg263/9g24/",
  "dfffdg19/dfffdg23/dg18/7g17/bffffbg29/dg12/7g10/dg12/9g10/dffffff3g28/eg23/dfffffeg53/",
  "eg29/9fffffebbg22/bffffffbg27/eg13/bg33/eg102/3g388/eg47/dfffffeg59/d"]

/-- Packed bitset 38 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask38 : Nat := sunMask% [
  "g11/adffffffbg39/eg18/bdg15/efffffffdfffeddffffdg150/dfffffffffeg17/dfffffffdfffdg29/e",
  "g18/dffffeg47/eg31/bg23/bfffffffffeffffff77fffffbfffag17/eg13/7g10/7g24/7fffffffffeg18",
  "/77g29/bg10/7ffffff9g29/bg17/dg22/5g142/bfffffffbfffffdfffdbg11/ddfffcg11/efdfffffbg27",
  "/ebg10/dfdfffeffffff7ffffff7g23/7fffff9g16/7ffffffdg16/d5fffff5g17/bffff5fffffdg12/bff",
  "fbg13/dfffefffffef9fffcg11/dfffffffdfffcg29/efffffefffffdg151/bg17/bffffdg48/bg22/dg17",
  "/9g52/dg12/dg24/bfff9g264/9g17/7ffffffdfffdg19/dfffdfbg21/dg13/9ffff7g17/bffffbg18/3g1",
  "0/ddffffdffffff7g10/dg12/9g10/dbfffff3g10/9g41/dfffffeg53/cg17/dg11/9fffffebbg22/bffff",
  "ffbg27/eg13/bg11/bg21/eg11/eg53/efffffeg12/9g10/effffff3ffffeg383/eg41/dfffffdfffffeg5",
  "9/d"]

/-- Packed bitset 39 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask39 : Nat := sunMask% [
  "g10/eafffccefffefff9fedaffffeg12/effffeefbfefafffffffbfffbfffffff9fccg10/efeffffebf9fe",
  "cafffecff9fceag126/effeeeffffcdeffefeedffdceffeeefffeefddffddfdfdddfffffffdfdddfffffef",
  "ffffffffeeg10/eeefffffffffeecffffffcdfcce7ff7fffbf7ebefffeeffffff7bfffffff6effff7g11/e",
  "ee6ffefefbfffbg12/7bfeffffffffebfefe6fffeffbf6fa7ffefaffffffa7fefffbfffabffbffffffffaf",
  "fff2e7f7f6ffffffe7fef6fffffeeff6f6fbfbffeg11/b3feffeffeffffffffbffffbffffffeff2fab3f3f",
  "bfffffffffaeffff8ff77f3ff7ff3ff77fffffdf9fff5f6effffceg10/9g20/55f7fffffeef7fffeffdfbf",
  "f5ff1ef57f4ff6g15/cfffffffafffff3ffffffdffff6fffefffffff3fffffbfffffag11/1dffdg13/bfff",
  "fffdffcf2fffcf6fffefaffbfafffbebaffbccebfff889fbffaffbfefbfbeacdffccffffffbffbfaf9ffd9",
  "fbfffaffffff99ffffcdffcfefffeebffbfbffffecffffcaffffff7ffbf377g10/7ff9fffffffff7fff7f9",
  "f9fffdfffdfdfff57ffff7f9fdf9g12/d1fdfff5fffffbfbfff7fffff9fbf55ff9fb5ffdf5bffafa3bfff3",
  "ffffffb9f8f899fff07ff6e6f1f1f0fffffff5f5f5ffffffbdf9f9g28/eefffbeaf5f6c4g132/bfffff2ff",
  "6eecffcce3ff5f92ff6g11/eea4ff6ceffffff3ff7g20/cffcffdff7fffffeeefffffbfff6df9ff5db4ffc",
  "cf3ffff333fffb9fffdf3ffff1g17/977fff7ffffff3ffff7bbffd9g12/57ffdffffffffbg11/3ffd13fff",
  "fb1ffff7g240/77f7ff77f7ffbffbffbbfbfbfbf7f777f7f7f7g16/3ff7f3ffffffbbf3f3ffffff33fffff",
  "ff7fffffbfff7f3fbfbfffb3ffbfbffffff6ff7f72ff3f3fffffffff2ffffffff2ff3e7fff5f1dfffddfff",
  "6c52ff3ffbff9d9effbfbffffff0ffceffff6dfaffaeg10/2d1ffffebfffffffffbf3fffffffffeeefff9f",
  "2fff9d1fffbf6fffffffffecffffdd6fffaffffffdffffff6fffffffffefffffecfffffefffffeeffffd9f",
  "ffffffff8c0effefaebfaffeffaffebfffafbfffffffbfffbfaebg12/ebfafffffbffeffbfafffffffbfff",
  "feffeefebfbeg13/effefefbffebfff7f6bffafeffffff3ffff4fffafcg21/6fffffefebffbfdbff7fefff",
  "fff1fffdffffedfbffafe3ff3fefff3dfffffff5fffd767ffff63ffffaffffff1ffff7fffffeffffff5fff",
  "fedfffff5ffff2bffffbbffffbbg10/21ffffedffffabffff37g10/2fffffe5g247/bfffffbfffff8fcfff",
  "8fcfffffffffaeffff8fcffffccfffccdfffafeg21/ceffffecg29/dd"]

/-- Packed bitset 40 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask40 : Nat := sunMask% [
  "g10/ebfffecg10/efeffffeg12/efffffefffffag21/ecg10/effffffeffffefefffecffffffag126/effe",
  "efffffddeffffeffffffefffeffffeefdffffdffffddg10/dffffffefffffffffeeg11/eg19/effefeffff",
  "fffff7fbg27/7g25/bg39/7fbg141/eeg16/7g17/6g48/efffffeg10/7fffff6ffeg15/cfffffffbfffffb",
  "g23/3fffffbg35/bg11/2fffcfffffffaffbfaffffffaffbcdeffffaafffffaffbfeffffeefffffdffffff",
  "bffffaffffdbfffffaffffffdfffffcfffcfefffeg12/dffffeg12/bg41/dfffff7fffff7fffffbg41/5g1",
  "1/5fffffb7ffffbg17/7g23/7g11/bg35/bg138/bfffffafffefcffecfbfffffaffeg11/eeedffffefffff",
  "fbg23/effeffdffffffffeeg17/dfcffeffbffffb3fffff9fffdg24/dfffff7ffffff3ffff7bfffdbg12/5",
  "fffdg24/13fffff1ffff7g246/7fffffbfffffbffffbg11/7g18/bg16/7ffffff7g28/bbg11/efffff2ffb",
  "f3g18/bg16/dfffed56fffffbffbfbeffbfbffffff6ffeeffffeg17/af1g141/bg13/bfffffffffbg29/bf",
  "ffffffbg21/bg44/bffffefffeg23/6fffffffebffffffff7feg10/dffffedfffffffbff7fefff7fffffff",
  "fdfffffefffff6g17/7g29/bfffffbg23/efffffafffffbg11/ag260/bg23/aeg17/dg29/effffecg31/"]

/-- Packed bitset 41 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask41 : Nat := sunMask% [
  "g11/bffffcg12/effffeg12/efffffefffffeg22/cg24/effffcffffffeg136/dffffffeg10/efffffffdf",
  "ffddffffddg10/ddfffffeg22/eg24/eg11/bffffeg36/eg46/effffffag142/eg83/efffffeg11/eg127/",
  "bffffaffffebbfffdffffff8ffffffbg15/dcg11/effffddfffffag22/efbg10/dffffcfffffff7ffff3g1",
  "2/7g28/dfffff57ffff7fffffdg12/dg28/5ffffffdffffdffffff3ffffbg17/7g11/1g11/5g11/dg41/dg",
  "132/bfffffffffefdfffcfffffff7g17/dfffcfffffff7g29/dfffffffffeg13/dfffdfdfffff3ffff37ff",
  "fff9fffdf7ffff5g18/7g11/7ffff7ffffddg12/5fffdg24/17g257/7fffffbg10/bg11/7g23/7g11/7g36",
  "/7g16/73ffffbg18/bfffeffffff5dffffdffffd77g10/dfffffbffffff9fffefffffffbfffeg12/1g17/b",
  "g10/effffffag11/eg10/cfffffdg18/eg16/efffffefffffeffffffdg11/9fffffag17/eg47/ag22/eg30",
  "/eg12/7ffff6fffffeg29/eg18/1fffdg13/3ffffeg401/eg10/eg17/dg29/efffffcg31/"]

/-- Packed bitset 42 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask42 : Nat := sunMask% [
  "g11/afffcfffffeg31/efffffeg19/dfcg11/efefffffffdfefefffefffffffag141/efffdfffcfffffeff",
  "feg11/dfdfffffffdfdfdfffffefffffffffeg11/efefffffffffefcffffffdffffefffffffff7fbg12/7f",
  "fffffff6fffff7g11/efe7ffffffbfffbg13/bfeg11/efe7ffffffffefffffefaffffffbffffffbfffafff",
  "bg13/eg13/7fffffffffefffffefbg17/7fefffffeg23/2fbg15/efffffcff7ffffffff7ff7ffffffdffff",
  "fdf7g17/dg20/ddf7fffffeg14/5g131/bg10/bbffffffbfffffdffffbg11/ddfffcg11/ef9fffbfbfffaf",
  "ffffff9g15/ebg10/cfffffag11/bf7g23/7g15/dfffffdfffffff9fff9g13/5fffff5g17/bfffffffffbf",
  "ffffdfffffafbfffbg13/dfffcfff6fefdfffcg11/dfffffffdf9f9g29/efffbfefffefdg132/bg41/dg35",
  "/dg35/dfffffbffffbffffff9g47/bbfff9g12/dg24/bfff9fffffbg258/bffffffbg10/7g36/bfffbg31/",
  "bfffffffffbg12/bff3fbfffffffff6ffffffff3ff3fffff7fddffffdfff6ff7fffffbff9f9fffbfbfffff",
  "f9ffcfffff7fffffeg13/9fffffbg131/afbfefffffag17/bfffffeg23/bfffffbfafffffffbfffffffeff",
  "fbfbg17/efffffffbg18/7ffffffffeg23/6fffffffebffbfdg12/9g16/e3ff3feg387/bg11/8g11/ag17/",
  "cg29/cg38/"]

/-- Packed bitset 43 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask43 : Nat := sunMask% [
  "g10/ebfffccffffffff9fedbffffeg20/bfffbg19/dfccg10/effffffeff9fefbfffecff9fdfbg136/ddeg",
  "11/effeeffffeeffffffffdfdddfffffffdfdddg15/eeg10/eg11/efdffffffedfdfffffffffbfffbg13/b",
  "g13/7g11/efffffffffbfffbg15/efffffffffbfeg11/efffffeg137/afffff8g11/bfffffffffdfffff5f",
  "efffffcg11/9g21/dfffffffefffffffffdfffffff9fff7fdffeg15/cg49/eg45/dfefffffaffffbffffeb",
  "afffcfebffffcdffffafffffffffeffdfffdg11/bf9ffd9fbg11/dffffddffffefffeg12/dffffcg12/bf7",
  "g23/7g15/dfdfffdfffffffbfffbg13/7fffff5g11/7fffff9fffdg11/dfffffb7bfffbfffffffbfffff9f",
  "ff97ffeeff5f7fffffffff5f5fdfffffffdf9f9g28/efffffebf5fefdg132/bfffffefffefcfffcfffffff",
  "ag15/efdg11/bg39/eg17/dfcfffffbffffb33ffff9fffdg26/7g10/3fffffbbffd9g12/57ffdg20/3fff9",
  "3g257/7fffffbffffffbg10/7g23/3g12/bfbfbg21/bfffffffffbffffbg11/efffff2ff3fbg18/2ffffff",
  "ff7fdfffffdfff6df6ffffffff9d9effbfbfffffffffceffffeg17/af9ffffeg133/ebffffeffbffefffff",
  "fbfffffffbffffffeg13/ebfffffffbffeffbg18/effffbg21/bfffbffffffbg22/dg30/bffffdfff7g12/",
  "dfffffdfffffffbff7g14/5g374/bfffff8g17/aeffffeg12/dg28/deffffecg31/"]

/-- Packed bitset 44 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask44 : Nat := sunMask% [
  "ffffff33f2fa5ff4fc51f1ff19f0fc33f2fa51fafcffffff77f5fc3bf2faffffff91f8f8f1fff831f8f811",
  "f0f891f6f837f3fa11f8f855f4ffd1f9f9fff2f827f2faffffff45f1ff0df8fcf7f2fa5df6fc95f0fc65f4",
  "fc27f2fa8dfcf895f1f98dfff815f9fdf5f0f8f5f2f8f7f3faffffff05f8f8c5f1f9f1f3fceff2fecffffd",
  "e7f3ffc9f1fce7f6fee3f2ffc1f2fcf5fdfde3f2fec9fcfcdff0fed1f3fff3f8fce3f2fed9fafcf7f3ffc3",
  "f8fcc1f0fcc9f1fc0df2f82bf3fa0ff0fc69f1ff09f0fc2bf2fa5df7ff89f0f86df4fc2bfaff89f8fa89f0",
  "f819f3ff8bf8f8ffffff29fff82ff3faf9feff0df0f889f1f801faffabfafafff0fcc9f9ff09fffcffffff",
  "55fffc81f8fc65f4fc23f2fa89fff889f8f801f2f845fcfc89f8f811f3f9g12/07f0f8ffffff11f2f93ff2",
  "fb1ff0fd53fffffbf3ff3ff3ffd9fafff5f4fd7ffcfd33f2fb9ff8ff93fff911f2f911f9f991f0f9f1f2f9",
  "bffffb11f9fd13f0f9d5f7fdg120/81ffffa3fffa8fffffc1ffffc9fffdaffffec3fffd81fff8ffffffa3f",
  "ffa89fff8ffffffa3fffaf1fff9f1fff983fff8b7fffb89fff881fff881fffa01f2f967f6fffffffd5ff1f",
  "f6ff6fd2ff2fb6bffff8bf0f9f5f5fd67f7ff89fcf981f0f983f2fb13fcf901f0f945f6fd27f3fb11f8f90",
  "1f1f98bf9f909f2f8b3f3fb1ffffdcbf9ff09f0fc67f6fe41fbfc81f4ff65fffdffffff89f8f8ffffff99f",
  "bf945fcfcffffff01f2fcaffbfa45fcfdg13/3fffff3fffafffffef1fffff9fffef3fffaf1fffef1fffaf5",
  "fffef3fffafffffff9fffbf3fffaf9fffef1fffaf7fffffffffaf1fffaf1fffaf1fffab9fff9ebfffaafff",
  "fce9ffffa9ffffaffffaebfffca9fff8ffffffbbffffb9g10/a9fff9a9fff8f9fff8a9fff8affffaedfffc",
  "b9fff9edfffe91fffa3bfffa9ffffe51fffff9fffcg12/b1fff9ffffff33fffe9bfff8ffffff11fff955ff",
  "fc3ffff815fffa77fffe13fff811fff8ffffffc9fafcabfbfe8ff8fcf9f9ffcffcfcbbfafac9fafc89f9f8",
  "edfdfcfbfbfa99f9f9c9f8ff89fafff9f9f98bfcf8ffffffaffbfa89f8f8abfbfaabfffag120/09fef82bf",
  "aff8ff8fc49f9fffffeff6ffefe49fafcffffff6dfcfc2bfaff89f8f889f8f889faf809fcfffff8f809faf",
  "82ffffa89f8f809fff889f9f90ff2f83ff2faffffff4ff1ff0ff0ff2ff2fa4ff2fc8ff8f86ff6ff2ff2fa8",
  "ff8f89ff5fb4ff6fc0ff8f80ff0f80ff2f82ffffa4ffff8fff0f88ff1fa8ffff8ffffffaffffcefffffaff",
  "ffcaffffecffffc8ffff8effffcafffff8ffffcdffffdag10/a8ffff88ffff8affffaaffffa9ffff98ffff",
  "889f2f82bfffa0ff0ff49ffff09f0fcabfafa49f2fcfffff97df5fd2bfffa89f8f889f2f80ff2f8f9f9f90",
  "9f2faf9f2ff2ff3faffffff09f0f8f9fdf801f6f9abfafa2ff2fe49ffff09f0ff23f2faffffffaffafa65f",
  "4fc67f6fe89f8f891f5f801f2f881f8f901fffc41f2f8f7f3faffffffa9f8f881f1fag361/1f6f8f3f6faf",
  "ffcfcf1f5fffbfefef3f6faf1f6fcf9f4f9f7f4fcf3f7faf9fef8f1f4f8f1f7fdfffcf8f1f4f8fff6f8f7f",
  "ffaf3fcfff1f6f8fbfdf8"]

/-- Packed bitset 45 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask45 : Nat := sunMask% [
  "ffffff33f2fa5ff4fc51f1ff19f0fc33f2fa51f2fcffffff77f5fc33f2faffffff91f8f8f1fff831f8f811",
  "f0f811f6f837f3fa11f8f855f4ffd1f9f9fff2f827f2faffffff45f1ff0df0fcf7f2fa55f6fc95f0fc65f4",
  "fc27f2fa8dfcf895f1f98dfff815f9fdf5f0f8f5f2f8f7f3faffffff05f8f8c5f1f9f1f3fceff2fecffffd",
  "e7f3ffc9f1fce7f6fee3f2ffc1f2fcf5f5fde3f2fec9fcfcdff0fed1f3fff3f8fce3f2fed9fafcf7f3ffc3",
  "f8fcc1f0fcc1f1fc0df2f82bf3fa0ff0fc69f1ff09f0fc2bf2fa5df7ff89f0f86df4fc2bfaff89f8fa89f0",
  "f819f3ff0bf8f8ffffff29fff82ff3faf9feff0df0f889f1f801f2ffabfafafff0fcc9f9ff09fffcffffff",
  "55fffc81f0fc65f4fc23f2fa89fff889f8f801f2f845fcfc89f8f811f3f9g12/07f0f8ffffff11f2f93ff2",
  "fb1ff0fd53fffffbf3ff3ff3ffd9fafff5f4fd7ffcfd33f2fb9ff8ff93fff911f2f911f9f911f0f9f1f2f9",
  "bffffb11f9fd13f0f9d5f7fdg120/81ffffa3fffa8fffffc1ffffc9fffdaffffec3fffd81fff8ffffffa3f",
  "ffa89fff8ffffffa3fffaf1fff9f1fff983fff8b7fffb81fff881fff881fffa01f2f967f6fffffffd5ff1f",
  "f6ff6fd2ff2fb63ffff83f0f9f5f5fd67f7ff89fcf981f0f903f2fb13fcf901f0f945f6fd27f3fb11f8f90",
  "1f1f98bf9f901f2f833f3fb1ffffdcbf9ff09f0fc67f6fe41f3fc81f4ff65fffdffffff89f8f8ffffff99f",
  "bf945fcfcffffff01f2fcaffbfa45fcfdg13/3fffff3fffafffffef1fffff9fffef3fffaf1fffef1fffaf5",
  "fffef3fffafffffff1fffbf3fffaf1fffef1fffaf7fffffffffaf1fffaf1fffaf1fffab9fff9ebfffaafff",
  "fce9ffffa9ffffaffffaebfffca9fff8ffffffbbffffb9g10/a9fff9a9fff8f9fff8a9fff8affffaedfffc",
  "b9fff9edfffe11fffa33fffa9ffffe51fffff9fffcg12/b1fff9ffffff33fffe9bfff8ffffff11fff955ff",
  "fc3ffff815fffa77fffe13fff811fff8ffffffc9fafcabfbfe8ff8fcf9f9ffcffcfcbbfafac9fafc89f9f8",
  "edfdfcfbfbfa99f9f9c9f8ff89fafff9f9f98bfcf8ffffffaffbfa89f8f8abfbfaabfffag120/09fef82bf",
  "aff0ff8fc49f9fffffeff6ffefe49fafcffffff6dfcfc2bfaff89f8f889f8f809faf809fcfffff8f809faf",
  "82ffffa89f8f809fff889f9f90ff2f83ff2faffffff4ff1ff0ff0ff2ff2fa4ff2fc8ff8f86ff6ff2ff2fa8",
  "ff8f89ff5fb4ff6fc0ff8f80ff0f80ff2f82ffffa4ffff8fff0f88ff1fa8ffff8ffffffaffffcefffffaff",
  "ffcaffffecffffc8ffff8effffcafffff8ffffcdffffdag10/a8ffff88ffff8affffaaffffa9ffff98ffff",
  "809f2f82bfffa0ff0ff49ffff09f0fc2bf2fa49f2fcfffff97df5fd2bfffa89f8f889f2f80ff2f8f9f9f90",
  "9f2faf9f2ff2ff3faffffff09f0f8f9fdf801f6f9abfafa2ff2fe41ffff09f0ff23f2faffffffaffafa65f",
  "4fc67f6fe89f8f891f5f801f2f801f8f901fffc41f2f8f7f3faffffffa9f8f881f1fag361/1f6f8f3f6faf",
  "ff4fcf1f5fffbfefef3f6faf1f6fcf1f4f9f7f4fcf3f7faf9fef8f1f4f8f1f7fdfffcf8f1f4f8fff6f8f7f",
  "ffaf3fcfff1f6f8fbfdf8"]

/-- Packed bitset 46 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask46 : Nat := sunMask% [
  "fffffff3fffbfffcfdfff5fffffffff7f3g15/7f5fdfbf2fbfffffffbfbfbf3fffbf9fcfffff4fff9f6fdf",
  "7f3fbf1f8f9fff6fff9f9f9ffffff6g11/efffffcffdfffff7ff5ff7fffff7fffff5ffefffffdffdfffff7",
  "ffeffffffffdg11/7fffff7ffffffffdffdffcff5fffdfffdg11/de7f3ffc9f3fde7f6ffeffefffffffff5",
  "fffdffffffd9fffdfff3fff7f3fff3feffffffffd9fefdffffffd3fafdffffffc9ffffbffffffbfbffag11",
  "/3bf3ffeffaff7ff7ffeff6g11/affbbfbfbffffff7ff7fffbfeffffffff2bffffaff7fbfbfeffbffafbab",
  "f3ff8dffffabfffbfff9fdffffff99fffdg12/c5fefdfdfffd6ff6ffd9fff9efffff23fafb55fcffadf8ff",
  "19f3fdg12/4ff4fdffffffbfffff3ffafffff8ff73fffffbfbff3ffbfffdfffff5fefffffcffffffffbff9",
  "ffbbffff33g10/b5f8fff1faffffffffb9f9fffffffff7g124/cdffffb3fffb8fffffe1ffffcdffffaffff",
  "fcffffdcdfffdg11/bf9fff9ffffffbffffbf1fffff5ffff8ffffdb7fffbcdfffdfffff99g10/bf7g21/dg",
  "17/df5fffdfffffff9fff9fffffbfbfffff3fffff5g11/7fffbg11/9fffffdfdfffbf3f3fbfffffffbf9ff",
  "f9f0fdfff6fffdfffdf5fffff5fffdfffffff9f9f9fffffffbfbfbg13/5fffdfffbfbf5fcfdg132/bfffff",
  "ebfffbaffffffbffffabffffafffffefffffeg11/bfffffbbg11/bfffbg13/bg10/eg10/befffff9ffffb3",
  "bfffb9fffff7g24/7fffdffffff3fffff9ffff9ffffff33ffff57ffff3ffffff7g10/93fff93ffff9g246/",
  "ddfffd3ffaff9ff8fdf9f9ffffffff7fffff5dfffdg12/3ffeff99f9f9bbfbfbfbfafb99fffffff8ff3ffa",
  "fdfffffb99f8ff9fffff99f9f9cffffd7ff6ffffffff6ff1ffffffff2ff3fffff6fddffffdffffff2ff2fb",
  "dff9f9bff7fb7ff7ff1ffcff0ff0ff4ff6fdaffffbcffff9fffff9eff3fbg121/dfff92bfffb8ff9ff6bff",
  "ff09fffdaffbff7g12/dfdfd2bfffffbfbffaffbff6ffffff9fdff8dfbfff9fbg21/9fdfbffffffaffafbb",
  "ffbff6fffff2ffafffffaffffffffeffffffff6ff6ff6ff9ffbf9bff7fb2ff6ff9ffeff0fffff4ff2fdfff",
  "3fbffffffaffef99ffbfbg361/dfffff7f7fffffcfff7f5fffffffff7f6fffdf6fffdf6fff7fffffff7fff",
  "dg11/7f7fffffcfff5fcfffff7fff7fffffffcfffffeffffffff"]

/-- Packed bitset 47 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask47 : Nat := sunMask% [
  "g11/bfffdg17/bg17/dfffbfafbfffffffbfffbfffffff9fcg17/bfff9f8fbfffefff9f9fbg137/dffffff",
  "edfffffffefffffefffffffffdfffdg11/dg15/eg11/eg11/efdffffffcdffffbg11/ag11/bbg13/7fffff",
  "6g11/eg21/bfeffffffffabffffeffffffbffffbffeffbbffffafffffbbfffbfff9fdffffffbg17/d5ffff",
  "fdfffdfffffff9ffffeg12/dfcfffffaffbffbg35/bfffff9g11/bff7ffbfffdfffff5fffffffdg11/9g23",
  "/bg15/dfdfffffffff7g135/bfffffffbfffffdg15/dfdfffdg11/bf9fff9g13/9g45/bf7g41/dfffdg25/",
  "bg17/7fffbg17/dfffffbf3fffbfffffffbfbfff9fffffffefffdg11/dfffdfffffffdfbf9g35/bf5fefdg",
  "132/bfffffefffffag11/afffffbg23/bg59/eg11/7fffffdg30/7g10/7g10/dg12/5fffff7g18/7fffd7g",
  "260/bff9ffffdfbfbg15/dg16/3ffffffdfdfdfbfbfbffffffbbfffffffbfffffbfffffffff9f9ffbg11/e",
  "fffff7ff6g11/bffffffff2ffffffff7fddffffdffffff2ff3fbfff9f9fff7fbffffff9ffcff3ffaffeffe",
  "g13/9g138/6ffffbcff9ffebffff59fffffffbg15/dfdfd6bfffffbfbffeffbfffffffff9fdfffffbfffbf",
  "bg21/9fdfbffffffbffbffbffbffffffff3ffbg32/bffbfdfff7g14/9g14/3g395/cg17/efffffeg41/dff",
  "fffeg32/"]

/-- Packed bitset 48 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask48 : Nat := sunMask% [
  "g11/bfffdfffffdg35/efbfffffffbfffbfffffffdfcg11/efffffffff9fcfbfffffffffdfbg137/dfffff",
  "ffdfffdfffefffffefffffffffdfffdffffffddfffdg15/eg11/efdfffffffffefdg36/7g14/7fffff6g11",
  "/efffbfffbg13/bfefffffffffbg11/bfefffffffbffffffbffffffbfffbfff9fdg11/dg12/d5fefdfffff",
  "f7ff6ffd9g16/55fcfffffcff9bfffdg12/5ff5g17/efffffcff73g10/7ffffffdfffff5fffffffcg11/df",
  "ffbg17/5fdfffffeg11/dg145/bbffffffbfffffdffffbg10/dddfffdg11/bf9fffbg24/dffffdbg10/dff",
  "fffbg11/bf7g41/dg11/9fffbg13/3fffff5g39/bf3f3fbfffffffbf9fffdf5fdfff6fffdfffdf7fffffdf",
  "ffdfffffffdf9f9g29/dfffbfff5fcfdg132/bg18/bg10/bg23/bfffffbg59/bffffbbbfffb9g41/bfffff",
  "9ffffbg12/dg24/bfffbfffffbg258/9g17/7ffffffdg16/3fffff99fff9g24/bffffdfffffff9g25/6fff",
  "fffff7ff7ffffffff3ff3fffff7fddffffdffffff3ff3fbdff9f9fff7ffffffff9ffcff7ff5ffdffefdg11",
  "/9fffffbg131/bbbfffbbffbff7fffff7fffffbffbg20/3ffffffbfbfffffbfffffffffbg11/bfbg25/bff",
  "ffffbffbffffffff7fffff7g35/9ffbfdg12/9g16/dfff3g14/dg380/cg65/cfffffdg32/"]

/-- Packed bitset 49 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask49 : Nat := sunMask% [
  "fffffff3fffbdffffd7bg10/37fffbg13/7ffff3g12/bfffff7fffbbg11/93fff977fffffbfff957ffffdf",
  "fff9ffffffb7fffbg12/ddfffff7fffb5dfffdfffffff5ffffbfffff9dfff9g12/15g17/7g10/dffffbdff",
  "ff9f7fffeg11/dfffffffdfffdfffffff7g11/dfffdffffffddfffdfffffff7g21/cfffffff7fffcd5ffff",
  "dffffe3g10/e9ffffeffffff5dfffcfffffb7dfffffdfffcfffffd3fffff99fffbg12/bbg10/3bfff9ffff",
  "fffbffff7dfffa9ffffd33fffffbfffafffffdffffff5ffffcg13/5fffcffffff7fffff99fffdfffffff7f",
  "ffa75ffffddfffc1bfffdg12/57g16/bg11/73g10/bfffffd9g22/9ffffffbg10/51ffffd5g22/73g130/b",
  "bffffbbfffb9ffffffbfffffdfffdbfffffdffffdfdfffcg11/e99fffbg11/efffffffdfffdbbfffabffff",
  "ff9fff8d9fffafffffffbfffbg29/bfbg11/5g11/9fffbg11/bf3fffff5fffff7g29/bfffaf3fffbfffffd",
  "fbfffffdfffcf7fffff1fffcf7fffff5fffdfffffffdfffcg11/bg13/bfffcfffffef5fffdg133/bg17/bg",
  "23/dg17/9g23/dfffffbg11/dfffff9g10/bffffbffffff9g41/bfffff9bfff9g29/bfffffffbfff9dffff",
  "bg246/7g11/9g17/7fffff59fffdg11/d3fffff99fff9g23/d1bfff9bffffff9ffff59fffb9ffff93ffffb",
  "bffffbffffff7g11/7fffff5ffffdfffffdffffff3fffff9ffff9g12/9fffff5ffffd1ffffd3g10/9fffff",
  "bg126/bbfffabbfffag17/ebffffbfbg16/bffffebbfffag13/bg11/bg21/efffffe7ffffbbfffffbfffff",
  "7fffff7g35/9ffff9g12/9fffff5ffffddffff9g17/bg486/"]

/-- Packed bitset 50 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask50 : Nat := sunMask% [
  "fffffffbfffbfffffffbg47/bfffffffffbg25/bfffbg149/dfffffffdfffdg23/dffffffddfffdg29/cg1",
  "1/cffffffdffffeg11/efffffefffffffdfffcfffffffdfffffdfffcfffffdfffffff9fffbg13/bg11/bff",
  "fdfffffffbfffffdfffafffffdfffffffbfffafffffdffffff5ffffdg13/7fffeffffff7fffff99g11/7ff",
  "fa75fffffdffff1bfffdg12/57g28/73g10/bffffffdg22/bffffffbg16/d5g22/77g136/bbfffbbffffff",
  "bfffffdfffdbg10/dfdfffcg11/e99fffbg11/eg12/bbfffebffffffdfffcddfffag67/9fffbg13/7fffff",
  "5fffff7g35/bfffbg13/dfffcfffffff7fffef7fffffffffdfffffffdfffdg11/bg17/cfffffef7fffdg15",
  "1/bg23/dg41/dfffffbg40/9g47/9bfff9g37/bfff9fffffbg258/9g17/7ffffffdfffdg12/7fffff99fff",
  "9g24/3g12/bffff7ffffbg12/bffffbffffff7g11/7g10/dfffffdffffff7fffff9ffff9g12/9fffff7fff",
  "ff5ffffd3g10/9fffffbg132/bbfffag18/bg29/bbg17/bg11/bg27/effffffbg11/7fffff7g35/9ffffdg",
  "12/9g11/dffffdg504/"]

/-- Packed bitset 51 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask51 : Nat := sunMask% [
  "fffffffbfffbdffffffbg47/bfffffffffbbg35/dg142/dfffffffdg27/dg60/dg16/efffffefffffffdff",
  "fcfffffffdfffffdfffcfffffdg25/bg29/dfffeffffff77fffffbfffbfffffdffffff5ffffdg13/7g10/7",
  "g18/7ffff75ffffdffffdg18/57g29/bg47/bg11/9g28/7g137/bbfffbfffffffbfffffffffdbfffffdg10",
  "/cg11/eg17/eg18/bg11/dffffeg43/bg39/bg414/9g95/dg251/7g11/9g17/7g10/dg12/7g34/dg18/7g1",
  "7/bffffbg18/7fffff7ffffdfffffdffffff7g23/9g10/dffffff3g148/ebbg22/bffffffbg41/bg33/eff",
  "fffeg600/"]

/-- Packed bitset 52 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask52 : Nat := sunMask% [
  "bd8fc99f98c93f3e63726f6f54f44g19/90f04332faf39195799000411080459888c9g12/b4f0699f00515",
  "f804f10f161g126/8fc889ffbaabfeefef8cf88feeaaabfcdaafffffff8ff88beeaafb9f999f8ec9899d99",
  "998c8889ffffffafaeaf8f88afafaafbffffff8cf8abbffffb3f73ff3ff3f3737bfff3ffffbbfbfbfb73ff",
  "77f7ff37f3f3f773f3f7f7ffffffff7777f7fb73fbffffff337fffb773fbffffff3ff3ff33f3f3fd8fa92f",
  "ff832f3223g12/22faf3f8120f44c4f500f20bffffff91b19980f0010210094c444dffffff23232fffffff",
  "8f0851ffffff00f429fd8f890ff8212f3aaf63ab2ff0f82f2f2a2ff9db9f54ccf500f80b222afff1991f88",
  "8899000c211fff19fffffffb2a2f8e88a98f2851ffaaaf00f821afefab0f0f81af3fafeaafafffffff326f",
  "a3f91f9f44effd0fff83ffffff91bfb9888f8b00ffa16a2fabffffff2f2faf8d0fa98f2ff11f8f8f00ffa1",
  "fdcf890f41212ff32362ff2f44f55f226b27ffffffddd5f5ffffffa26bf3b1d119ffffff0841110941f9ff",
  "ffff23e33f844129cf4555ffc18f04f921g120/dfcfc94f02437fb37362336f62f26f622a63f8124f44c6f",
  "560f24362faf3d59359c00241500241f80249ffffff67676fce8ae9cf0a51cf8acf40f2659f9f9f2f26632",
  "f32236f236f11f11f662f2ff8120f44d4f700ff03222ff39f911bf111131f131b0f040fffffff67f66f841",
  "22f9f31df0f800fffffff8d8f8f0f8f852fb2a373b3bf01f0ef22aaa3fcb28f44fcf754f4c732a3ff91919",
  "dc4c4cf11f1910880f9fffffff3a2af8480ad8f82d1ff908f80f1a1ddefcf5fffc5ffffef766f7fdfffcff",
  "effeffeffcf54eff554fff7766ff7dfffddd46f45556f455e6f4fffffff776fefd46f6dff6f557feffffff",
  "fff8d8f8fff454daffabb62236f00f41f2ffa2bff171f46c5fd20f00b2222fbbf9519c00009c5444d28400",
  "9ffffff63222f85682fff0f590f8f0f20f029afafaf2f2a2f3f33f7efabaff3f2fffffffffa322f66e6f7f",
  "fffff2322f7bff7ffa2222f2622273b333fffffff2332afe6222faf22772fb22faaffef8dcf99ff60c12f7",
  "fa362f3aff6ffef226fb3f8529f6ee6f700f8a326f2f391d9998040811f559188458dffffff2362afc444e",
  "d8f40d1ffffff00f0a9cdcfcf1f80093fb22363a32fffffff23aaf3f9f20f45c4f505f0036fe6f7d191198",
  "180f10180f1098029ffffff23a22fffffff8f80518faf8f23f2338d8f890f000f2f322b72232fffffff2f2",
  "a2bf916ffcdccfdf0f00f2223ff9191f9931119f0f1099888c9ffffff333b3f8420298f00db0f814f00f02",
  "9ffffff0f19412f3b23ffffff80f90f22ab23f81b0fffcdf51ff913222bf3f3bb3b888b8d40fdf5280909f",
  "fffff232b3f8c89a98ff9f18f9f8f88f9259f9f9f9f9b9d3f733773337fbdfbff333b37ffffff55d7f511f",
  "b177777f791931df1131d5557551b171dffffff33373f951f3d9f135f9f9f9f11f3358f8f890f0a01fffff",
  "f63232f03f28f632a23fb120f47c4f58bf8fb63fff39bb99b838f834b0403g12/27322f9700298f025d4ff",
  "44ff7f4658dff9fffffff6ff22f62f32f00f20f22fa2ffcff0f6ffffff0f00f22f2ff9ff5ff80f88f99f99",
  "f28f02fffffff2fffffd5f33f8ff8dfffff0f04f02f8dafef4f44452f322bf3373f28f00f222a23f812ffc",
  "cccff02f143f222fff1d1198202011919f3g12/232f2f8f00a98f40590f820f33f33fcddfcd4f54456f76f",
  "7ff776f66f66f667e67fd564f44dcf544ff47eef6f7d5d55dffffff667667ecddfdffffff67776fc45f6de",
  "f76f75fd55f44f4e5"]

/-- Packed bitset 53 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask53 : Nat := sunMask% [
  "9d8fc99f98c93f326372236f54f44g19/10f04332f2f39191599000411000419888c9g12/94f0699f00511",
  "f804f10f161g126/8f8889ffbaabeeefef8cf88faeaaabfc9a8fffffff8ff88baeaafb9f999f8c89899d99",
  "998c8889ffffffafaaaf8f88afafaafbffffff8cf8a9bffffb3f73ff3f73f37373fff3ffffbbfbfbfb73ff",
  "77f7ff33f3f3f373f3f7f7ffffffff7777f7fb73fbffffff337fffb773fbffffff3ff3ff33f3f3fd8f890f",
  "ff012f3223g12/22faf3f8120f44c4f500f003ffffff91911980f0010010014c444dffffff23232fffffff",
  "8f0051ffffff00f021fd8f890ff8012f3a2f632b2ff0f80f2f2a2ff99b9f44ccf500f803222afff1991f88",
  "88990008011fff19fffffff32a2f8c88a98f0851ffaaaf00f821afafab0f0f812f3fafeaafafffffff222f",
  "a3f91f9f44cff50fff83ffffff919f99888f8900ff812a2fabffffff2f2faf850fa98f0ff11f8f8f00ffa1",
  "fdcf890f41012ff32362ff2f44f55f226b23ffffff55d5f5ffffff2263f391d119ffffff0041110941f9ff",
  "ffff23633f844129cf4555ffc10f00f121g120/cf8fc94f02417f337362336f62f26f622a63f8124f44c6f",
  "540f24362f2f3d19359c00241500241f80249ffffff67676fcc8ae9cf0251cf8acf40f2619d9f9f2f22232",
  "f32236f232f11f11f222f2ff8120f44d4f700ff03222ff39f911bf111131f11130f000fffffff67f66f841",
  "02f9f115f0f800fffffff8d8f8f0f8f812fb2a373b3bf01f08f22aaa3f8928f44f4f544f4c732a3ff91919",
  "9c4c4cf11f1910880f9fffffff3a2af8480a98f80d1ff908f00f1a1ddefcd5fff45ffffef766f7fdfffcff",
  "effeffcffcf54eff554fff7766ff7dfff5dd46f45556f455c6f4dffffff776f6fd46f6ddf6f555feffffff",
  "fff8d8f89ff454dafbabb62232f00f01f2ffa2bff131f44c5fd00f00b2222fb9f911980000945444d08000",
  "9ffffff23222f85002fff0f590f8f0f00f029afafaf2f22273f33f7efabaff3f2fffffffffa322f66e6f7f",
  "fffff2322f7bfb3ffa2222f2222273b333fffffff23322fa6222faf22772fb22faaffaf8dcf99ff40812f7",
  "fa362f3aff6ffef226bb3f8529f66e6f700f08322f2f391d1998040811f5191084189ffffff2362afc444e",
  "d8f40d1ffffff00f0a1cdcfcf0f80012fb22363a32fffffff23aaf3f9f20f45c4f501f00367e6f79191198",
  "180f10180f1098009ffffff23a22fffffff8f80518f8f8f23f2338d8f890f000f2f322b62232fffffff2f2",
  "a2bf912ffcdccfdf0f00f2223ff9191f9911119f0f109988889ffffff33333f8400298f00590f810f00f02",
  "9ffffff0f19012f3b23ffffff00f90f222b23f81b0fffcdf51ff913222bf3b3bb3b88898900f9f1080909f",
  "fffff232b3f8c89a98ff9f18f9f8f00f9219f9f9f9f9b9d3f333773333f99fbff333b37ffffff55d7f511f",
  "3177777f791931df1131555575519131dffffff33333f951f3d9f135f9f9b9f11f3358f8f890f0001fffff",
  "f63232f03f00f232a23fb120f47c4f58bf8fb23fff39b9999830f01030001g12/23322f9700298f00514ff",
  "44ff7f4658dff9fffffff2ff22f62f32f00f00f22fa2ff8ff0f4ffffff0f00f22f2ff9ff1ff80f00f99f99",
  "f08f00fffffff2fffff95f13f8ff8dfffff0f00f02f8d8f8f4f44452f322373333f00f00f222a23f812ffc",
  "cccff00f103f222fff191198000011111f1g12/232f2f8f00298f00510f800f33f33fcddfcd4f54456f76f",
  "7ff776f66f66f667e67fd564f44d4f544ff4766f6f7d5d55dffffff667667ccddfdffffff67776fc45f6de",
  "f76f75fd55f44f465"]

/-- Packed bitset 54 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask54 : Nat := sunMask% [
  "bd8fffffffff3f3ff7ffefff54g23/4f3f7ffffffbffffff5f7f73fe3g32/5f93ff37f3g146/ecg11/dg16",
  "/eg11/efffffdffffdg12/efffffeg17/efffffbg37/77g11/bg20/7f7ffffffbg26/bfffff3ff3fffdfff",
  "dffffffeg17/eefeg13/dfcfeg20/cffdfdg24/cffcfdg24/3ffbfffffffff7fbff3ffbg20/3ffbfffffbf",
  "fffffff3fffff7g20/bfffffbf7fffbff3ffbg123/dfffdfffffffff3f7fefffffcf5fffe7bf7ffffffffd",
  "ff5fffffffeebfffdf9g10/cdfffffbg10/eg12/5f5fff3fffffbg122/dfdffdffffff7fffffeebfffeeff",
  "ff663ff7fd5g10/4g11/dffffedffff5f5ffdg23/dffffffcf9fffefffffff9g11/76ffffaffffdf1fffe2",
  "ffffd5fffffdefffefffffe3g10/df3ffff53fffffeg11/efffcf2g10/dfffffffff9fdfffffffffeffeff",
  "ffbfffffffffbfbfffffffffcffefffffcffbfbfffffffffeffeff9ffdfffffeg10/aefffffcff8ffefdff",
  "9dffefffffdg18/effffdg17/5ffff5feffff7f7ff7fffffff7fff75f7g32/5g27/afffeeffff6g18/efff",
  "f4f6fff622ffff9ffff5f6ffff46fdfffag10/bbfffdfag17/3g16/73f7fffffffff2g10/76g16/7ff7fff",
  "ffffff2ffff62fffffbg11/afffffbfffff6f7fff3ffffffffcddfffffffff6f7ff7effffff6ffff6e7ff7",
  "ffffff6ff6ffffffff66f6fffddfffe7fff77f77g29/effffffff67f6ffefcg11/bfffefafffffffffbfbf",
  "ffffffffeffffdffffffefeeffff99ffaffaffffffffbffag20/aff8fdafbfffbffbffffbffdffffffffb3",
  "ffffbg11/bbffff77fffffffdffffffff33fffdb9fff7f7fffff9fdfffbg10/bbfff5f9fdfff1ffffb3g22",
  "/3ff7fffffff5g12/7ffffffff7fffff7f7fff7ffbffffdg29/cfffffffff7ff9g39/373ff7g13/7ffff77",
  "77f7bf9ffffff7ff7f77g14/bfbfffbdfffd9ff7ff9f9ffff7g139/7fffffffff7f3fff7g23/7f3g11/bff",
  "fffbfffffbg15/7f3g17/bff9fbfffffffff3f3fffffbffffdfdffff3bf7ff7fffdfdffffff9f7ffffffff",
  "f9ffbffff71f7dg14/bfbfffffffffbffbff1f9bg128/"]

/-- Packed bitset 55 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask55 : Nat := sunMask% [
  "fdeg11/3ff7fffffff5g23/5f3f7g13/5f7f7ffe7g34/b3fff7f3g147/dg168/7g33/bfffff3g137/bffbf",
  "ffffffff7fbg26/bffffffffbg35/bfffffbf7fffbg129/dfffdfffffffff3f7fffffffdfdg16/dff5ffff",
  "ffffeffffdg12/cg17/eg12/5f5fff3fffffbg124/dg15/eg18/d5g10/5g11/dfffffdg40/cg48/ddfffff",
  "deg10/bg10/dfbffffdffffffeg15/dfag20/9fdg39/effefffffcffbfbg12/efffffdfffffeg10/afffff",
  "fcff8ffefdg12/dg23/dg17/5ffffdg19/7ffffff7g60/bg33/7f6fff7bfffff9ffff5ffffff56fdfffeg1",
  "0/bffffdfag17/3g16/77f7fffffffff7g10/7g17/7ff7fffffffff7ffff67g29/7f7g12/cfdg11/7ff7g2",
  "4/eff6g20/effff7ff77g29/eg14/efcg11/bg39/effffffffbffaffag11/eg23/cfdafbfffbfffffffbff",
  "dffffffffb3g22/77fffffffdffffffff3g10/7fffffffdfdg14/bffff5f9fdfff1ffffb3g25/7fffffff5",
  "g12/7ffffffff7fffffff7fff7fffffffdg29/dfffffffff7g372/9fbfffffffffbf3g12/dg10/7g14/7ff",
  "fffffffbffbfffffff7dg16/bg15/5g131/"]

/-- Packed bitset 56 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask56 : Nat := sunMask% [
  "fdcg11/3ff7ffeffffdg23/5f3f7g13/5f7f7ffeg36/3fff7fbg146/edg28/eg11/eg10/dg36/eg43/77g3",
  "4/7g180/bg11/bfffffbg29/bg35/bfffffbf7fffbfffffbg123/dfffdfffffffff3f7fffffffdf7ffff7b",
  "f7ffffffffdff5ffffffffeffffdg12/cg17/eg12/7f5fff3g128/dfdg15/efbfffffffff6f3ff7fd5g10/",
  "5g11/dffffedffffff5g39/eg125/9fdfffffffffeffeffffbfffffffffbfbfffffffffcffefffffcffbfb",
  "fffffffffeffeg11/eg10/affffffdff8ffefdfffdffffffffdg23/dg17/5ffff5ffffffff7ff7fffffff7",
  "g39/5g27/bg35/effffbfffff9ffffdfffffffefdfffeg10/bffffdfbg17/bg16/73f7fffffffff2g10/7g",
  "17/7ff7fffffffffaffff6eg29/6f7fff3ffffffffcdg10/ef7ff7g12/6f7ff7ffffff6g23/effff7g33/e",
  "g14/efcg27/bg16/dffffffefffffffd9ffaffag11/eg23/8fdafffffbffbg136/bg10/dg12/7g16/7ffff",
  "ffbffffdg29/dg54/bg22/77ff7bf9ffffff7g26/bdfffd9ff7ff9ffffff7g244/9fbg11/3fffffbffffdf",
  "dffff3bf7ff7fffdfdffffffff7fffffffff9ffbfffffff7dg16/bfffffffffbg137/"]

/-- Packed bitset 57 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask57 : Nat := sunMask% [
  "ffeg11/3ff7g31/7f3f7g13/7f7f7g39/7fff7g148/eg29/eg11/eg23/efffffeg17/efffffbg37/77g34/",
  "7ffffffbg26/bfffffbff3g134/bffbg11/bfffffbg29/bffffffffbg32/bf7fffbg143/7f7fffffffff7f",
  "fff7ff7g11/7ffffffffeg35/eg12/7f7fff7g146/efffffefffffff7ff7ff7g10/7g16/efffffff7g33/e",
  "g25/7g12/3ffff3fffff7g17/3g12/3fffff3g23/bg20/bg11/eg17/bfbfffffffffeg13/bg35/afffffff",
  "ffafffffffbg56/7ffffffff7ff7fffffff7fff7ff7g32/7g27/eg28/eg11/aeffffbffffffefffffeg16/",
  "bffffffeg34/7bf7fffffffffbg10/7g30/bffff7bg17/bfffffbfffffff7fffbffffffffeg13/7ff7g14/",
  "7ff7ffffffeg11/effeg16/7g42/effeg17/eg35/effefffffbffaffaffffffffbffag20/afffffafffffb",
  "ffbg136/bff7g20/7ffffffff7fffff7f7fff7ffbg87/bfbg27/bfbg29/bfffffffffbfffffbfbg184/7f7",
  "g39/7f7g20/bfbg11/3g17/3bf7ff7g12/bf7fffffffffbffbffff7bf7g33/bfbbg128/"]

/-- Packed bitset 58 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask58 : Nat := sunMask% [
  "fdeg11/7ff7fffffffcg23/5f7f7g13/5fff7g39/7fff7g148/ecg11/dg16/eg11/eg23/efffffeg17/eg1",
  "19/7ffffffdg10/eg18/efeg15/dfeg23/dfdg24/cffcg121/7g133/dfffdfffffffff7f7fefffffcf5fff",
  "f7ff7ffffffffdff5fffffffefffffffdg10/ddg16/eg12/5f7fff7g128/dfdg15/eeg11/6fff7fddg10/5",
  "g11/dffffedg40/efdfffeg19/7efffffffffdfdfffe6ffffd5fffffdefffffffffe7g10/df7g11/eg15/e",
  "feg10/dfffffffffdfdfffffffffeg29/cg49/efffffffffcg17/dg23/dg17/5g24/7fff7g67/eg29/7f6f",
  "ff6f6fffffffff5fffffffefdg19/dfeg17/7g17/7f7fffffffff7g11/7g19/7fffffffff7g35/7f7g12/c",
  "fdg14/7effffffeg19/efffffffff6feg56/67feffeg17/eg35/effeffffffffeffeg11/eg20/effeffeg1",
  "45/7ff7fffffffdg12/7ffffffff7fffffff7fff7fffffffdg29/cfffffffff7ffdg369/dg26/dfffffff7",
  "g17/7g17/7fffdg32/5g131/"]

/-- Packed bitset 59 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask59 : Nat := sunMask% [
  "g14/3e7bffeffffdf45g20/1f05bfbfafbfffffff1f57bff8f5ff98cdg14/7f37ffff85bfff65ff1f9fbg1",
  "36/bbffefffedf99ffffefffffeg14/efaafbffd99fcfcbbbdf99dfdf9c9fffffffefaebfffffffffbafbf",
  "fffffcdfcbbbffffbffffff3ff3fbfbfbfffbg12/77fffff7fffffffbff73fbfff7ffffffff7f7ffffb7ff",
  "fffffff3bffffbffffbffffffbffbff3bf3fffdffbbffffff6ff33bg22/7fd5fffff1f35bfffffff1ff99c",
  "df57f4ff8f95dfc5fffffff77f33fffffffcfff5dffffff41f4b9fddff9ffffff3fbbffffbffffffbff3f3",
  "bfffddffff5dffdfdfdfffffffff599ff9fdffb1f1ffb5g23/bf3bfffffbff1ff9f9efeg15/efeffffffff",
  "f777fffffdfffe7efffffffdffffffff7ffffcfefff4g19/efffefffffefefff5fffdf4ffffffdcf99g10/",
  "bffbffbffdffdfff6fbffffffffddffdffffffffeffff1ff99ffffffff4fdbf94g11/efbfffffffff6fddf",
  "fffdfffffbg121/dfffdbg12/ebbfff6bff7f6f3ffbfd7g10/1fffbfffffff5bff9c9bffbdfbf59f9g10/6",
  "7ff7ffffffbcf7f5dg12/9f9fffffffff3f33ffffbfff19f1ff773ffffd57ffffdffff3fffff33fffbf95f",
  "ff191ff1f13ff3g11/77f7ffb7f3ff9f39ff5ff5ffffffffbf9f9fffffffafffbbffffbfafffffafafbbff",
  "ffffefffffffffdfbfbfffbf9f9dg10/dbbf8g11/afbfffffffafafd9ffff9fefffbbdg23/dg18/7fffdff",
  "ffff777fffffffddf7ff7f5f7f5d5f7f5g21/7f5d7g11/8dff9fffffffaffebbfbafffcfffdfafffbfffff",
  "ffcfcffdfdfc9bfbaefbbf9d99c9fdbfcfeeddb9cc9g13/afffbg13/abffbbafefbfffffff3f73ffeffbbf",
  "fff2g14/effeffffffffafefffbff7ffafebbf3f62ff3f7f7fffffffaffabfffffbfff6a7faff23fafffff",
  "9dg10/bf7ffbfbfbffffffffbb7ffbfdg16/3ffaffb9d9f99bd9fb5f5df9995dfffffffffbfaffffffff9f",
  "78f9ffffff5dfcfdefcfffffffff3ff2fbfbfbbfffffff23effbfffe7fefcffdf7ff1b6fe6fff3d119abc1",
  "fbffffff3fcc3fffffff67f67fffffffaff859afff9f33f3fbg132/6fbb3bffffffc9ff1fe7abfbff7f7g1",
  "0/9fb632bfbf3bb3fc98bbf4ffdfd791d1fffffffffab3fefffbbg13/9f9bdg12/3f73ffffbfffbffbffff",
  "3bg15/3fb9f7777ffbb9b9df3973f5ff75dfb1f1fffffff73bf7ff7ff3f9f3b5f9fff9f33fbbfcf8f9g14/",
  "babbf5bff9fffffffff57ffcfcefdfff8fb63fffffbbbbbcb8fbb4f44dg13/67b2bff7f3bbdf3bdd4ff4df",
  "fff4fdfdffbg20/9f73ff7g17/1f53ff3f7fffff5fff1fdbffffffff9fdbg14/7f73ffffdffffff3ff5f5b",
  "f9fbfffffffff7f3bfbfbbfbf39fd1f333bfbfd5fffdddffffff9dbfffffff1d959b3bb3bff3dfbg12/33b",
  "f3ffffbbbff7b7b3ffb3f37ffbffddg11/76g11/67ff77efffd56fff7fffff7ff5ffff6fff5d7g10/7e7ff",
  "ddg10/7f7fff7fffffffefffffffffdffff"]

/-- Packed bitset 60 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask60 : Nat := sunMask% [
  "g14/7fffffeffffdg23/1f3fbfbfbfbfffffff1fffbffeffffbeg16/7f7g11/7fff1fffbg255/7g22/77g1",
  "6/7g23/7g164/bfffffffffbg11/bfffffbg29/bfffffffbg33/bfffffbfffffbfbg121/dfff9g19/dffff",
  "ff7g11/dffdffffffffeffff9fffbffffffffcffffb6g11/eg11/6ffdg132/dffffbg12/efffff6fffff6f",
  "7ffbfd7g10/1fffbfffffffdfffbcdg33/bg138/bfdfffffffffag11/afffffbffffbg18/bg25/eg11/eff",
  "fffffffafeff9ffffffefffffdg23/dg22/dffffff7f7g10/7ffff5g34/d7g12/dg13/effffeg21/dfcfff",
  "fdfeffffeeffffdfffddffffdfeefdffeeg52/77g11/6g28/eg17/6effff7g12/eg10/6efffff7ffffffff",
  "ddg12/7g17/7ffffdg16/7ffefffddg12/dfdff7g12/eg11/eg14/efcg12/ag14/bfeg11/dffdfffffbeff",
  "efffbd9fbabf9ffffffffbfeeg20/eff8f9afffffbbfbfbg132/eg12/dg12/7g14/b6bfffbfbffffd9g10/",
  "7b7g34/9fffdg12/3f77g33/3ffff7f77ffbfdffff3f7fffffffffb7g10/bg10/9f7fff9ffffff3g51/dff",
  "fffbfbfffffbfffbfffffbg25/7g21/dg120/9g11/7f7bfffffffffdfdfff37bfbff7fffdfdffffff9fbff",
  "fffffbf9fbb3ffffff7dg15/bg12/7bfbg132/"]

/-- Packed bitset 61 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask61 : Nat := sunMask% [
  "g15/efffffffffdfcg21/dfdfffbfafbfffffffbfffbfffffff9fcg17/bg11/efff9f9fbg153/efffffeg4",
  "1/eg11/eg11/effffffffedffffbg11/bffffbfbfffffbg13/7fffff7g33/bg11/bg16/bfffffbg140/bg1",
  "1/bfffffbfffdfffff5fffffffdfffffffffdf9g41/bfffffbfffffdg123/dfff9g13/bfffffdg17/dfffd",
  "g13/9fff9g13/9g27/dg132/dffffbg12/ebffff6bffff6ffffffdg11/5g11/dfff9g24/eg10/bcffffdg1",
  "32/bg11/affffbffffffag29/bg47/effffdffffffefffffdg23/dg18/7fffdffffff7g10/dg12/5g28/d7",
  "g251/9dg10/bffffbfbfbg15/dg16/3ffefffdfdfdbbfbfbffffff99g13/affffffff9ff8f9g12/eg11/bf",
  "fafbfffbffffffff2ffffffffefffffffdffffff6ff6fffff9f9bff3fbffffff3ffcg20/effff9ffffff7f",
  "f3fbg132/effbffffffffd9ffffeffbg17/dff6bfbfffbfbfffffbffffffff79fdg11/bg21/9fdfdg12/bg",
  "14/bfffffbg20/7ff7ffbffbfdfff7g32/9ffbff9fffff3ffbffeg18/bffff7bg21/dffffff6bfffffbfff",
  "bg24/effffff7fffbffffff6g10/dg273/efffdfeg21/dg53/dffff"]

/-- Packed bitset 62 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask62 : Nat := sunMask% [
  "g27/7g29/bfbfffffff3fffbg25/7fffffffbfbfff7fff3fffbg144/effbfffffefffffeg14/effag11/bf",
  "ffffbg17/eg11/affffffffefffffbg11/bffffffbfbfffbg19/7g33/bg10/bbffffbffffbffffffbffbff",
  "bbf3g17/bg45/bfffbefffffeffafbg15/bg31/bfffffffffbg11/bffbffbg29/bffbffffbbffffbg24/bf",
  "fbfffffbg133/bg13/bg45/bg179/bg12/ebffffebffffeg34/bg11/bg23/beg137/bg11/ag11/afffffaf",
  "fffbffffffeg11/bfffffbg17/bg35/eg60/7g304/bg18/bfbg32/bffeffbbfbfbg11/bbbg13/ag41/afff",
  "ffbffffffffaffffbfffeffeg11/effefffffbfbbg11/bg23/effffbfffffffffbfbg132/eg11/ebg28/eb",
  "fbfffbfbfffbfbffeffffffbg21/bg13/bg16/bffbffffffffbffbfffffbg21/7f7ffbbg17/bg11/3fffff",
  "7g10/bffffff3fbg482/"]

/-- Packed bitset 63 in the quad geo5r04pos y certificate. -/
noncomputable def certificateQuadGeo5R04PosYMask63 : Nat := sunMask% [
  "g14/3g12/7g21/3f3fbg13/3f7fbffeg36/7fff3fffbg144/eg29/efbg23/bfffffffffefbg21/efffffbg",
  "14/7fffffffffbg12/77g16/73fffff7g15/bg11/bffffbg11/bffbffbff3g137/bg11/bfffffbg27/7fbf",
  "ffffffbfffffbg27/bfffffbg160/7g23/effffffffbffffffffeg17/eg165/efffffebffffef7fffff7g1",
  "0/3fffbfffffff7fffbebfffbfffffbfbg40/bfbg11/33fffffffffbf3fff73fffff7g10/3fffff33g10/3",
  "f3ffbff3ffbg17/bffbg11/7ffffffffbfbfffffffffeg11/afffffbfbffbffffffeg11/bfffffbfbg15/b",
  "fbg11/ag21/eg60/77g10/7g64/bffeg28/effffffffbffaefbbfbg11/eefffffeg14/bg17/bffffbg12/b",
  "f7bffeg35/bg11/affbffbf6affbg11/affag11/effbffbffag19/7g17/7g24/eg16/7g18/eg26/efeg12/",
  "ag16/effbffffffefefffffffffeffefffffbfbag11/bffeg20/affffbafffffbffbfbg132/efbg10/bg12",
  "/7g14/be3fffbf3bffffbg11/bbg53/77g16/bg16/3fffff777ffbbbffff3g11/bbg10/bbfffffffffbfff",
  "ffbffffff3g48/eg29/eeg17/eg51/bfffff7g23/3f7fffffffff3g11/bg17/7f7g15/7f7ffbfbg11/3g10",
  "/bfffff33bfbff7g12/bfbfffffffbfbfbbbfbfbff7ffbg27/bfbbffbg128/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R04PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R04PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R04PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R04PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R04PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R04PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R04PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R04PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R04PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R04PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R04PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R04PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R04PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R04PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R04PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R04PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R04PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R04PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R04PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R04PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R04PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R04PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R04PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R04PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R04PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R04PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R04PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R04PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R04PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R04PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R04PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R04PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R04PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R04PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R04PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R04PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R04PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R04PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R04PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R04PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R04PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R04PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R04PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R04PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R04PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R04PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R04PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R04PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R04PosYMask48
private noncomputable def m47 : Nat := (sunMask% ["g2880/"])
private noncomputable def m48 : Nat := (sunMask% ["g2880/"])
private noncomputable def m49 : Nat := certificateQuadGeo5R04PosYMask49
private noncomputable def m50 : Nat := certificateQuadGeo5R04PosYMask50
private noncomputable def m51 : Nat := certificateQuadGeo5R04PosYMask51
private noncomputable def m52 : Nat := (sunMask% ["g2880/"])
private noncomputable def m53 : Nat := (sunMask% ["g2880/"])
private noncomputable def m54 : Nat := (sunMask% ["g2880/"])
private noncomputable def m55 : Nat := (sunMask% ["g2880/"])
private noncomputable def m56 : Nat := certificateQuadGeo5R04PosYMask52
private noncomputable def m56c0 : Nat := certificateQuadGeo5R04PosYMask53
private noncomputable def m57 : Nat := certificateQuadGeo5R04PosYMask54
private noncomputable def m58 : Nat := certificateQuadGeo5R04PosYMask55
private noncomputable def m59 : Nat := certificateQuadGeo5R04PosYMask56
private noncomputable def m60 : Nat := certificateQuadGeo5R04PosYMask57
private noncomputable def m61 : Nat := certificateQuadGeo5R04PosYMask58
private noncomputable def m62 : Nat := certificateQuadGeo5R04PosYMask59
private noncomputable def m63 : Nat := certificateQuadGeo5R04PosYMask60
private noncomputable def m64 : Nat := certificateQuadGeo5R04PosYMask61
private noncomputable def m65 : Nat := certificateQuadGeo5R04PosYMask62
private noncomputable def m66 : Nat := certificateQuadGeo5R04PosYMask63
private noncomputable def m67 : Nat := (sunMask% ["g2880/"])
private noncomputable def m68 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [18330, 78, 23935, 74666, 47294, 139872, 88326, 63936, 134932, 83672, 205217, 188218, 189639,
    119877, 71523, 64383, 193384, 181414, 43075, 24037, 7617, 94599, 43047, 43124, 83736, 108076,
    176229, 78780, 8038, 31350, 212168, 205648, 43953, 64898, 204412, 28057, 69292, 180449, 79139,
    100703, 1304, 48304, 94707, 1416, 24316, 183702, 181495, 200236, 71545, 257093, 131388, 96156,
    131805, 69298, 121875, 194354, 259997, 132805, 48387, 226949, 7863, 35551, 274493, 79057,
    176341, 78889, 85165, 206432, 79020, 183944, 45811, 71647, 64735, 8597, 71135, 142133, 69587,
    71142, 181065, 8727, 218278, 203804, 169201, 1966, 88572, 27707, 139825, 54977, 183685,
    189838, 176295, 209812, 8500, 27759, 33928, 24278, 884, 182505, 45779, 36346, 1161, 211891,
    36479, 8624, 194831, 71775, 47895, 26733, 92564, 94848, 127184, 107710, 25114, 150430, 166356,
    190522, 184209, 109903, 87565, 132646, 55563, 231218, 48539, 1754, 49873, 119958, 9133, 49099,
    10167, 92655, 180575, 74475, 33556, 89195, 78445, 140117, 132621, 140429, 133157, 113901,
    171958, 36562, 55878, 9339, 144946, 184022, 76534, 134517, 9931, 145028, 1673, 9457, 55226,
    79389, 74425, 56576, 127092, 145272, 169754, 36898, 200548, 109631, 48596, 250959, 150758,
    44380, 77511, 200568, 120593, 9176, 223468, 10207, 2463, 79785, 1922, 49148, 206262, 161406,
    65019, 214448, 44091, 101593, 222187, 118550, 189210, 216564, 29878, 112036, 145600, 199947,
    86195, 184397, 94376, 11126, 160065, 212642, 140281, 72551, 187540, 164209, 107908, 72604,
    49692, 212686, 177164, 177445, 212465, 30041, 96900, 77679, 99147, 65977, 127270, 57284,
    25471, 188392, 249902, 122423, 85280, 109828, 58768, 11722, 171551, 37579, 119781, 12792,
    145234, 37586, 47044, 135342, 135377, 1545, 114569, 80276, 128113, 85996, 73780, 69683, 79652,
    77244, 140138, 101295, 128610, 109407, 211237, 240748, 165386, 21455, 190742, 107749, 145289,
    149598, 258685, 173472, 56338, 89904, 129024, 80484, 77568, 58636, 20765, 140301, 21766,
    10354, 175892, 190861, 69919, 90151, 132700, 102413, 161870, 21924, 212355, 77694, 37454,
    114713, 192842, 140756, 206070, 114512, 247936, 102515, 220349, 114550, 142234, 109844,
    109240, 155576, 122571, 151840, 107060, 127942, 248006, 46590, 57710, 200502, 149416, 212582,
    182437, 34221, 75049, 169561, 112233, 169799, 10976, 95040, 96289, 28518, 2653, 72520, 181205,
    135954, 3434, 228621, 101709, 215183, 93027, 44635, 211048, 36772, 218341, 112365, 120065,
    89632, 173449, 187633, 20171, 120106, 28240, 22029, 28860, 247729, 136219, 203881, 12684,
    238662, 129295, 102565, 118611, 3854, 28887, 150521, 107016, 56484, 152381, 226773, 237271,
    94144, 10721, 255738, 156942, 80670, 215758, 170091, 122755, 67197, 267368, 207093, 13179,
    216867, 279540, 151147, 240982, 170180, 273165, 276583, 277177, 145884, 75448, 254072, 184739,
    268009, 90813, 168940, 99401, 42974, 286931, 286950, 173356, 136920, 262789, 241181, 157360,
    191218, 286975, 283503, 13672, 177765, 191279, 184938, 240280, 235917, 13775, 266777, 270113,
    196133, 32025, 223886, 207414, 97500, 91024, 235992, 228685, 146340, 168295, 14049, 59657,
    123317, 226146, 223950, 185092, 157726, 176106, 81074, 252320, 262870, 14161, 236050, 286977,
    224058, 43439, 59888, 254097, 252981, 201788, 33416, 5093, 123543, 97866, 282518, 227345,
    277392, 191420, 154998, 102983, 133436, 255012, 191466, 277940, 287000, 110224, 123656,
    109270, 280245, 107162, 14602, 247689, 60291, 134301, 119685]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [157985, 108719, 196374, 123845, 269232, 283525, 242911, 132320, 229682, 266936, 134128, 14922,
    244198, 116025, 126522, 5659, 249354, 126183, 180824, 51621, 60794, 247380, 143204, 231090,
    158276, 178533, 116159, 213254, 287020, 270356, 262283, 158329, 158397, 208215, 251464, 81842,
    126194, 67763, 27043, 138013, 219589, 74788, 103789, 138052, 73217, 213293, 277987, 287025,
    215869, 116488, 254132, 259248, 283646, 124295, 224656, 191777, 147251, 283166, 6222, 126770,
    126555, 104004, 226305, 124415, 67951, 186128, 215891, 256753, 61584, 124474, 279657, 153646,
    279105, 227791, 234462, 138203, 192017, 284549, 164111, 32362, 236386, 282872, 208732, 254000,
    228726, 284170, 179052, 247096, 143519, 238377, 255200, 179071, 287052, 227992, 220203,
    143611, 62009, 128472, 40055, 128481, 62025, 131112, 75930, 147918, 62044, 202712, 138450,
    250046, 253342, 249993, 148084, 62260, 104916, 110627, 42087, 217846, 138759, 160832, 211171,
    82829, 287070, 209086, 159027, 7016, 232489, 40387, 243826, 273277, 285226, 232514, 153814,
    138960, 245909, 247913, 284912, 110675, 219640, 213776, 125106, 221650, 117462, 284582, 52966,
    287085, 257970, 260573, 127899, 258013, 159216, 174491, 148393, 222820, 154026, 186864,
    105268, 222094, 213985, 125271, 221811, 275963, 279280, 109367, 245542, 287090, 139193,
    172579, 17522, 27117, 40627, 218844, 245617, 197245, 261890, 287111, 107559, 203370, 258179,
    105474, 203386, 74001, 287128, 159578, 250927, 209549, 68626, 209648, 148947, 40971, 154381,
    99698, 230835, 95869, 255656, 18067, 41035, 286402, 287143, 142095, 109382, 53629, 163644,
    41183, 183170, 277655, 180153, 204234, 18273, 88013, 287152]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 47240, 27153, 188526, 43513, 47251, 107636, 26158, 100452, 64078, 92409, 180267, 204271,
    180277, 18600, 35943, 42409, 47459, 24115, 47367, 68906, 53990, 46501, 142120, 33196, 74843,
    150241, 210834, 63868, 18667, 68840, 78344, 70638, 203649, 180240, 84612, 53959, 29652, 64198,
    214246, 18572, 88770, 76466, 120565, 54026, 64445, 30305, 100501, 29724, 7957, 73643, 126674,
    200157, 168516, 121869, 71672, 78458, 85836, 92533, 183842, 19666, 171442, 24402, 45496,
    54312, 76215, 219016, 48059, 77161, 45683, 181100, 30536, 947, 100794, 18931, 27717, 92467,
    88102, 70799, 43993, 27467, 134972, 71554, 252822, 193398, 100732, 19648, 69646, 100832,
    24471, 132932, 161246, 31625, 56025, 92904, 50814, 3931, 897, 24541, 34410, 193984, 48163,
    48184, 1295, 108246, 109872, 47959, 131831, 195489, 65156, 204417, 135780, 85916, 49468,
    102764, 76500, 86426, 65351, 67166, 211633, 851, 41388, 168488, 33522, 198868, 189157, 180352,
    9882, 132600, 255752, 161505, 189383, 125793, 2266, 187556, 187577, 227128, 164245, 20586,
    106725, 212339, 94825, 11951, 149471, 20701, 58596, 37226, 270694, 20784, 181627, 37810,
    44588, 101787, 108322, 176930, 90112, 25392, 246364, 44785, 136252, 57504, 49736, 77434,
    33990, 77445, 26446, 43975, 135301, 211513, 33233, 41464, 44350, 216114, 145262, 156367,
    55419, 128971, 37630, 55459, 121965, 111686, 36530, 134376, 172542, 55233, 55580, 119831,
    260092, 127519, 152194, 56684, 10841, 1940, 175375, 49162, 109664, 28404, 168963, 87224,
    20053, 65664, 199857, 140229, 25254, 84778, 188779, 122634, 77536, 77375, 274518, 149607,
    58003, 50797, 90035, 120541, 189295, 161688, 102359, 108347, 136091, 72663, 250207, 156992,
    93064, 142947, 86143, 275504, 201122, 233883, 252228, 75430, 170205, 90528, 13514, 254848,
    287181, 262493, 137282, 252587, 201502, 180714, 169143, 155733, 59904, 143174, 201851, 214570,
    276558, 126744, 146697, 272145, 120741, 121107, 5626, 208098, 269260, 103604, 253122, 147218,
    282658, 178847, 232131, 258273, 143485, 16127, 165187, 252759, 255224, 281492, 186403, 228750,
    251632, 205587, 275845, 125059, 254553, 197021, 176006, 192241, 93530, 148310, 265646, 241937,
    17368, 282692, 53468, 203289, 245775, 167906, 283397, 173313, 180141]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [18395, 43586, 23949, 7413, 53800, 64063, 46480, 85633, 42372, 83710, 204510, 168952, 42347,
    142105, 215719, 44110, 27407, 87311, 351, 64190, 18994, 87312, 19418, 121549, 126703, 100663,
    26538, 981, 8424, 25062, 41357, 190430, 79072, 64526, 145093, 101651, 21830, 228592, 105841,
    54394, 74884, 192649, 64926, 190266, 111896, 252656, 274479, 145021, 268095, 85852, 176658,
    55439, 242310, 101085, 206851, 190709, 212183, 79468, 34237, 194410, 92888, 94357, 79978,
    89422, 281677, 80151, 187620, 129262, 99158, 21159, 140384, 133860, 90428, 22316, 151157,
    137149, 271955, 222068, 269628, 185305, 152914, 39662, 286084, 284541, 273945, 125192]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47231, 42355, 23977, 7413, 42372, 215719, 206416, 30343, 18790, 351, 18994, 19338, 121549,
    19255, 274479, 64526, 18978, 145021, 44362, 85852, 55439, 56656, 89422, 26538, 131449, 68937,
    54394, 111649, 192649, 190266, 1048, 139951, 606, 54929, 66210, 268095, 242310, 101085,
    109160, 188812, 212183, 235640, 152212, 194410, 12096, 79978, 3806, 133860, 22316, 184688,
    273593, 272653, 216936, 262421, 222068, 51045, 152914, 158126, 60731, 202180, 174179, 174266,
    179283, 284541, 232505, 273945, 33482, 63658]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [47231, 70609, 42355, 53800, 42347, 42372, 210525, 168952, 463, 215719, 54467, 31474, 27407,
    7752, 142105, 47449, 131449, 18994, 274479, 100663, 105841, 64063, 176205, 205926, 981,
    100944, 121549, 64526, 226009, 56656, 96313, 68937, 1121, 200283, 64926, 139951, 41357, 606,
    145021, 101085, 176887, 34236, 94357, 37827, 3806, 177367, 133860, 230042, 185305, 247424,
    152914, 158180, 60731, 174266, 286084, 193078, 202892, 284541, 125192, 63658]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [47231, 70609, 18354, 18683, 63892, 53800, 42347, 210525, 83710, 168952, 27407, 7752, 463,
    18994, 100663, 26538, 64063, 142105, 981, 44110, 19705, 109137, 41357, 190430, 87312, 85852,
    89418, 80151, 21830, 67083, 177367, 136766, 68937, 47078, 8424, 64926, 139951, 121549, 606,
    142454, 101085, 176887, 76340, 34237, 140678, 101651, 94357, 96313, 188366, 37827, 136682,
    222068, 178134, 14434, 185305, 39654, 143502, 186353, 286084, 225077, 125192, 46376, 278913]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [39, 47231, 42355, 47251, 23977, 107636, 43513, 18600, 53990, 68840, 24115, 92409, 53959, 74843,
    42372, 24103, 47367, 24159, 205926, 18572, 29625, 42409, 78344, 204271, 214246, 181055, 64198,
    30343, 252518, 76466, 105841, 92467, 63868, 176205, 7957, 274479, 134823, 19582, 27869,
    171442, 76773, 43993, 71629, 27467, 18978, 215719, 54929, 92533, 29724, 106535, 30793, 100732,
    64524, 161246, 107804, 45683, 112147, 48037, 139951, 131449, 68937, 70799, 199819, 33658,
    149185, 200299, 34410, 1089, 107732, 47947, 47959, 211513, 193984, 108246, 30536, 26367,
    27576, 100832, 131831, 94869, 76238, 187556, 45988, 49468, 274518, 76500, 89995, 127795,
    50835, 152146, 3931, 19666, 54800, 64941, 46809, 1471, 145021, 66210, 268095, 44362, 132600,
    128943, 128971, 2124, 55459, 121965, 226009, 56025, 44135, 176999, 57729, 20539, 75104,
    164245, 182469, 256057, 65664, 106725, 11951, 180583, 195697, 28475, 84778, 163919, 34542,
    28536, 72505, 110057, 270694, 106885, 44588, 101787, 166398, 176930, 58714, 79561, 3806,
    88216, 177367, 94505, 49736, 31593, 155485, 77434, 48321, 109872, 78473, 135643, 135412, 9882,
    216114, 199992, 235449, 1628, 56534, 222878, 189383, 109160, 2266, 127543, 119831, 108302,
    206689, 260092, 34256, 56043, 152194, 24769, 56656, 239817, 2402, 108570, 55689, 144437,
    27967, 1942, 9732, 65272, 88415, 194410, 9842, 244085, 28460, 114292, 84035, 56886, 37218,
    220418, 50797, 102279, 90035, 181627, 57006, 3466, 93946, 161688, 3504, 161734, 210938, 46161,
    122599, 22316, 170159, 252228, 75430, 273593, 168407, 28948, 90528, 216936, 254848, 169016,
    250322, 172969, 192916, 169145, 207651, 173311, 180791, 266426, 260398, 22692, 256596, 190223,
    51045, 274310, 14677, 152914, 158126, 128571, 170949, 60731, 5626, 173875, 75793, 51707,
    153382, 174049, 226249, 51939, 272199, 132446, 232131, 151286, 241706, 147536, 143485, 16127,
    217573, 124699, 141423, 82687, 232602, 218965, 143708, 237920, 179283, 284541, 254553, 287199,
    273945, 52879, 204146, 33471, 33482, 192241, 95657, 193527, 63024, 17368, 282692, 203289,
    179616, 246435, 105655, 63658, 283397, 105722, 253773]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [47240, 64078, 68906, 46501, 7413, 18790, 18825, 27153, 203649, 150241, 18667, 180240, 78458,
    206416, 1398, 88102, 180267, 100501, 222368, 85836, 70638, 8442, 190266, 88770, 126674, 18994,
    193398, 206413, 31627, 183842, 121869, 7815, 121549, 195489, 85916, 211633, 41586, 897, 48059,
    26711, 48184, 77161, 100795, 189157, 54312, 71564, 19342, 19255, 85852, 255752, 65156, 94825,
    89422, 69196, 26446, 168488, 111649, 192649, 1048, 44350, 242310, 144162, 172031, 55233,
    101374, 184072, 152212, 56723, 149471, 20701, 58596, 92904, 102764, 149478, 12096, 77375,
    144469, 12412, 136252, 142947, 86143, 275504, 184688, 170205, 207196, 262421, 276558, 126744,
    188415, 202180, 61422, 258281, 174179, 283382, 156189, 68308, 232505, 249761, 241937, 29530,
    167906, 284294]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [18393, 35379, 47240, 64078, 111618, 96069, 7413, 18825, 77040, 160551, 18667, 41292, 85647,
    180240, 47504, 163698, 222368, 206416, 8442, 190266, 88770, 54461, 31528, 8841, 180265,
    121798, 18887, 24589, 200100, 106024, 121549, 206413, 94825, 69196, 48059, 70899, 54356,
    25062, 190241, 100795, 32920, 1398, 235514, 19255, 140144, 12096, 41586, 897, 24531, 66206,
    100102, 1048, 19342, 44350, 144162, 79679, 119357, 49965, 152212, 9220, 141924, 280901,
    240095, 79507, 125910, 149478, 77375, 50440, 72616, 86143, 184688, 207196, 223728, 271007,
    237338, 205719, 188415, 61422, 174179, 165187, 156189, 189627, 264025, 251893, 174607, 218013,
    284294]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [70609, 35379, 111618, 43577, 96069, 47504, 121798, 69043, 119111, 203636, 210527, 160551,
    210834, 142105, 142120, 54467, 46501, 18825, 210978, 206416, 79132, 8442, 31528, 180265,
    100829, 71564, 19255, 69196, 41586, 70899, 26446, 7695, 100102, 190266, 100898, 106024,
    203895, 18887, 897, 54356, 164809, 25062, 100794, 1048, 32920, 19392, 235514, 135650, 55233,
    142804, 190184, 135482, 49965, 152212, 280901, 33044, 240095, 79507, 125910, 50642, 144469,
    72616, 20851, 222118, 136995, 146231, 44991, 205719, 188415, 120741, 247424, 61422, 208512,
    283382, 230627, 249761, 160304, 108875, 71475, 199341, 174527, 83203, 218013, 167906, 105790]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [70609, 188526, 47240, 64078, 47504, 53800, 96069, 18766, 27153, 210834, 150241, 142105, 142120,
    46501, 180240, 78458, 54467, 180267, 463, 126674, 54312, 100829, 85836, 210978, 100501,
    183842, 48059, 77161, 88102, 981, 70899, 85916, 211633, 70638, 41586, 100794, 121869, 19255,
    195489, 65156, 94825, 50814, 136252, 67166, 897, 26446, 48163, 1295, 164809, 200283, 100944,
    25062, 88376, 1048, 24402, 7815, 214385, 79671, 101085, 55233, 25254, 92904, 94357, 216154,
    57504, 65351, 86143, 276558, 120741, 247424, 282658, 162617, 165187, 68316, 249761, 197021,
    148310, 241937, 53396, 167906]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [47231, 70609, 23884, 47251, 42355, 23977, 107636, 27153, 105821, 43513, 18600, 68840, 24115,
    210834, 96004, 76466, 74843, 53800, 47504, 150243, 214246, 142105, 203636, 78798, 96069,
    18766, 205926, 29627, 63868, 46501, 92413, 176205, 113468, 134342, 119111, 68814, 43625,
    42409, 27505, 85836, 210978, 18887, 78458, 168522, 54467, 215719, 100829, 94695, 8922, 7752,
    30793, 94626, 190430, 106095, 100832, 34410, 76803, 48368, 151672, 8939, 66204, 171442,
    139800, 79132, 68937, 193984, 164809, 106535, 112147, 43993, 7957, 7815, 100732, 168506,
    24541, 48163, 47947, 139951, 27407, 77005, 76282, 3158, 50814, 86426, 849, 200283, 199819,
    142355, 56025, 48641, 149467, 76500, 69994, 58516, 67166, 203895, 26446, 54356, 100944,
    121965, 187556, 206689, 135482, 65229, 152194, 24769, 2402, 27967, 1940, 164245, 20586, 65664,
    10285, 167967, 34236, 80308, 180583, 195697, 197542, 216154, 163919, 125859, 77536, 28536,
    80086, 270694, 282260, 20851, 94478, 57504, 3806, 108246, 192635, 100794, 145021, 44362,
    132600, 114191, 235449, 233682, 172598, 79671, 172089, 21283, 55233, 140144, 72378, 175375,
    216628, 176887, 87224, 256057, 228881, 9842, 110012, 79507, 120014, 242083, 215120, 57006,
    102313, 184536, 50835, 72736, 58371, 142939, 41801, 145217, 216788, 88216, 144530, 222118,
    75070, 254848, 230042, 276556, 260398, 287210, 238982, 149951, 178319, 247424, 280450, 283073,
    158180, 170901, 5626, 287217, 224504, 276834, 103716, 178744, 283654, 51939, 272199, 208512,
    147574, 124624, 186353, 147820, 232602, 218965, 234626, 208978, 141534, 40335, 40349, 35076,
    33471, 125192, 117605, 193527, 174584, 143815, 53396, 53468, 274984, 180051, 187420, 63658,
    283397, 180171]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39, 188526, 18572, 63892, 142120, 47367, 53959, 252518, 168952, 47449, 78344, 105841, 23957,
    54312, 30345, 64078, 76773, 54645, 19499, 210525, 77161, 27467, 33658, 274479, 92467, 92533,
    70638, 981, 131449, 29724, 41357, 211513, 65156, 36628, 226009, 96313, 181627, 44588, 136252,
    87736, 3931, 77434, 77445, 45683, 106139, 109872, 26367, 47959, 142454, 214385, 161505, 94869,
    189383, 101020, 56656, 75104, 65272, 212339, 20701, 122634, 92904, 114292, 34542, 220418,
    20734, 120541, 161688, 3504, 161734, 166398, 176930, 211633, 272026, 287236, 168695, 14463,
    152914, 272172, 232131, 278450, 141423, 179283, 52879, 176006, 168848, 203289, 167906, 173313,
    171423]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39, 111618, 68828, 18572, 24932, 42801, 53959, 24159, 70752, 252518, 69043, 23957, 30343,
    160551, 41586, 105841, 27869, 78344, 161246, 18825, 131449, 134823, 19392, 45649, 274479,
    72824, 220045, 8442, 29724, 45683, 180405, 211513, 92533, 9911, 226009, 212544, 57729, 206737,
    136008, 31593, 3931, 70899, 7695, 100102, 109872, 19721, 215734, 27467, 225655, 96213, 222878,
    36628, 189383, 56043, 44135, 56656, 119129, 49965, 66429, 75104, 231415, 182469, 65272,
    114292, 34542, 220418, 181627, 44588, 95257, 161734, 176930, 287236, 136995, 44991, 168695,
    188415, 152914, 60731, 51707, 241573, 232131, 104079, 241706, 278450, 179283, 52879, 204146,
    192255, 171423]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [111618, 188526, 24932, 68828, 78815, 42801, 63888, 105879, 94116, 203648, 43649, 113477,
    105841, 78720, 252518, 69043, 18825, 41586, 188254, 78344, 23957, 30345, 225938, 64354,
    108088, 7516, 47449, 134904, 189143, 220045, 41357, 188569, 131449, 8442, 200207, 107732,
    31374, 19499, 72822, 100452, 70899, 54825, 7695, 85927, 134823, 45649, 274479, 92533, 9911,
    226009, 101340, 112187, 37663, 182469, 206737, 129133, 211992, 165311, 161734, 176930, 33349,
    87736, 12868, 113491, 19721, 215734, 109484, 85770, 142454, 44056, 101020, 176802, 44135,
    49907, 119129, 71067, 9164, 66429, 231415, 106785, 92904, 114292, 220418, 12533, 90304,
    219078, 214482, 38321, 257069, 162309, 162342, 44991, 264637, 84393, 241573, 104065, 278450,
    29304, 43360, 251718, 193515, 153848, 176006]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [39, 23918, 188526, 7322, 33175, 142120, 63892, 203648, 69043, 29671, 78720, 23957, 30345,
    100452, 47449, 64078, 54312, 78344, 63910, 19499, 106207, 77161, 29724, 119926, 92533, 136682,
    72822, 12868, 981, 189143, 220045, 131783, 106513, 21211, 200207, 180405, 41357, 33658, 36628,
    28404, 50020, 122634, 96313, 37238, 87736, 3931, 215469, 109872, 26367, 176279, 215734,
    109484, 142454, 214385, 2167, 206058, 49029, 35643, 119121, 168963, 231415, 87646, 65272,
    145301, 92904, 92720, 79969, 220418, 20734, 21726, 120541, 89480, 184584, 168695, 207740,
    14442, 188415, 241573, 232131, 278450, 213495, 193078, 153848, 176006, 150139]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 70609, 188526, 47240, 27153, 42347, 47251, 7322, 107636, 100452, 180277, 64078, 203636,
    88714, 100473, 63892, 204510, 210834, 47367, 92413, 18683, 150241, 42409, 68814, 210525,
    84614, 30345, 142120, 74843, 46501, 176205, 46480, 78720, 142105, 53800, 30305, 176254, 63910,
    63868, 100501, 113161, 78458, 168952, 210978, 47449, 85836, 24541, 7752, 54312, 100829, 19499,
    190430, 34410, 463, 211185, 54645, 19357, 219016, 981, 131783, 70800, 47947, 43993, 71755,
    18931, 33658, 100832, 180352, 43932, 19838, 220030, 47959, 121869, 230961, 27407, 74099,
    41357, 100663, 31625, 77161, 94339, 164809, 76773, 45496, 100724, 88102, 92533, 233775, 56025,
    1121, 66204, 33990, 27542, 30536, 64926, 54780, 19648, 2167, 65560, 49078, 28404, 65664,
    85916, 136802, 72584, 244566, 83932, 193998, 26446, 109872, 100794, 113491, 24402, 64701,
    101085, 109595, 101340, 120819, 187556, 260092, 48641, 216628, 212339, 140229, 195697, 50020,
    25254, 190203, 20701, 84778, 188779, 122634, 197542, 110012, 92904, 216154, 96313, 242083,
    188366, 37827, 282260, 80151, 102359, 228592, 156992, 129258, 150460, 57213, 136682, 2937,
    136252, 57504, 3806, 87736, 65351, 177367, 67166, 204442, 48163, 106107, 43975, 192633,
    198868, 27717, 33233, 225655, 142454, 96165, 214385, 227067, 9882, 135650, 161505, 195570,
    112879, 190709, 204417, 149376, 152194, 101033, 119972, 169441, 34202, 168963, 42882, 228881,
    37054, 55769, 34236, 237249, 79507, 242339, 215128, 155635, 220418, 21726, 120541, 189295,
    161688, 37810, 101787, 161826, 108347, 93100, 44664, 96937, 127311, 149730, 165575, 184584,
    154857, 72854, 272026, 227208, 218512, 269858, 271955, 230042, 155733, 178134, 282840, 241307,
    214570, 14434, 276558, 130143, 185305, 247424, 204934, 185569, 39133, 60805, 5731, 185714,
    208096, 208113, 249388, 73140, 185991, 39654, 208457, 232131, 162617, 213465, 276688, 213495,
    124624, 245221, 186353, 252759, 186403, 147947, 215620, 82841, 52879, 33471, 29394, 244666,
    176006, 225077, 125192, 287249, 93530, 93538, 174584, 139054, 46376, 241937, 17368, 143813,
    45389, 46462, 230776, 108925, 274508, 167906, 63658, 283399, 278913]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [47231, 18354, 74673, 23918, 53990, 43513, 87331, 47459, 68840, 18572, 48059, 24115, 200157,
    169501, 76466, 119926, 87312, 70638, 53959, 106513, 947, 237220, 92467, 897, 851, 106207,
    171442, 71672, 27467, 106725, 101651, 270694, 21830, 26538, 183842, 69646, 1295, 606, 107805,
    205248, 9231, 164245, 76340, 199857, 206653, 122095, 109208, 150911, 106885, 233345, 136766,
    3931, 254848, 42033, 143174, 51671]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47231, 42355, 53990, 43513, 18572, 47459, 214246, 96069, 205926, 18766, 68840, 88318, 200157,
    76466, 24115, 106513, 215719, 87312, 53959, 171442, 200283, 139951, 92467, 68906, 897, 851,
    29724, 7957, 77005, 27467, 65156, 36628, 270694, 181627, 44588, 3931, 70638, 183842, 108246,
    606, 145021, 132600, 172089, 121965, 205248, 164245, 109208, 240087, 274518, 80086, 106885,
    176930, 254848, 143174, 172198, 183098, 158180, 165187, 147820, 202892]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [47231, 18354, 42355, 105821, 23918, 96069, 18766, 205926, 68840, 76466, 169501, 99744, 19593,
    29671, 24115, 200207, 134342, 53959, 106513, 200283, 7957, 27467, 180405, 87312, 849, 106207,
    119926, 139951, 106091, 270694, 136766, 119111, 189143, 19509, 76803, 77001, 109484, 172089,
    150264, 35643, 48674, 9231, 164245, 87646, 140064, 206653, 122095, 109208, 150911, 79969,
    80086, 12868, 254848, 172198, 267969, 158180, 147820, 35084, 94235, 150139]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [18364, 23918, 74673, 53970, 87331, 35943, 18766, 99744, 200207, 70638, 95982, 119926, 180405,
    200157, 169501, 106513, 244709, 136774, 134342, 139718, 200283, 71734, 87312, 26395, 92467,
    238654, 33175, 911, 851, 106207, 108170, 85852, 169596, 199857, 206653, 101651, 4063, 121010,
    21830, 238602, 26530, 68906, 189143, 183842, 19509, 69646, 181100, 48350, 69076, 70917, 71672,
    211337, 606, 109199, 107805, 71947, 145262, 9070, 172089, 205248, 25172, 101231, 9231, 108465,
    140064, 109208, 240095, 150911, 79969, 80086, 106885, 233345, 119407, 4195, 159996, 194460,
    2801, 72310, 90408, 136766, 58587, 170409, 150806, 177856, 42033, 143174, 137633, 121225,
    39570, 147820, 255224, 259319, 274152, 261934]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [47231, 78334, 35859, 111618, 23977, 74666, 78344, 47294, 105841, 77040, 121798, 64153, 210527,
    74412, 181055, 108088, 160551, 70662, 43577, 35420, 214246, 33197, 18887, 18825, 47504,
    134904, 96004, 24037, 182292, 24159, 205926, 7516, 94599, 74672, 105949, 111238, 64550,
    149199, 92486, 65028, 161246, 215965, 79132, 47493, 77005, 74088, 199255, 183685, 94744,
    199819, 134823, 84655, 54461, 70752, 168506, 96023, 94848, 112147, 111200, 8500, 252518,
    27276, 88572, 172843, 205648, 72102, 100732, 180370, 183876, 200320, 54123, 139951, 135058,
    181265, 183270, 131449, 108113, 30793, 85155, 29981, 41586, 45811, 43967, 107732, 19721,
    100898, 79057, 106533, 47947, 19392, 24581, 7933, 257095, 188240, 76280, 36242, 135291, 54995,
    94626, 92564, 48037, 1141, 7695, 181102, 192635, 135301, 113491, 69585, 70899, 48321, 28057,
    54356, 8442, 85220, 78384, 152170, 41416, 85986, 190520, 36869, 131602, 121965, 109903,
    101953, 169754, 223120, 113878, 114569, 151864, 135412, 66210, 244557, 36572, 1593, 132600,
    161475, 184209, 172598, 168568, 45829, 55459, 72169, 69338, 109160, 226009, 231228, 111123,
    79259, 140144, 128095, 9631, 119148, 176895, 89113, 183996, 135943, 280901, 113257, 121566,
    50642, 109228, 194050, 161734, 95271, 190333, 198336, 33349, 95413, 65144, 27901, 11895,
    240748, 127092, 223502, 55636, 101020, 56027, 235262, 136406, 212544, 44135, 56078, 155614,
    205368, 128857, 71067, 1902, 49148, 28385, 9232, 87224, 9728, 55303, 20001, 42882, 165466,
    172873, 167967, 118550, 34236, 194410, 74475, 181316, 180583, 9842, 246455, 199947, 33044,
    21560, 12037, 205781, 49419, 84825, 240095, 125910, 92933, 134562, 114333, 232542, 129024,
    89451, 72560, 144348, 72718, 184558, 57423, 133720, 30059, 226648, 199351, 57500, 28885,
    34739, 112381, 56505, 177246, 67179, 25644, 49751, 22270, 126713, 152194, 131558, 72378,
    108570, 9164, 49965, 9316, 195699, 106785, 10923, 240754, 92868, 169799, 96256, 89895, 159956,
    11074, 129152, 28518, 25312, 65829, 66558, 77565, 50216, 50742, 131955, 50227, 49504, 33203,
    193655, 2574, 131969, 30639, 133009, 80484, 21642, 21678, 258500, 135954, 135985, 57006,
    35673, 95257, 11326, 214364, 49727, 203791, 152342, 114512, 120867, 173464, 102515, 189919,
    85300, 152146, 72778, 102565, 13109, 133955, 206717, 36712, 109927, 120613, 173192, 102714,
    50094, 94368, 65865, 128102, 128153, 66623, 216647, 45561, 215517, 193570, 95106, 120968,
    86291, 28673, 44566, 75344, 20851, 72731, 249902, 85280, 56463, 144530, 10575, 177367, 34792,
    65365, 108508, 287273, 58856, 58877, 182617, 248114, 240957, 215977, 252228, 132105, 84927,
    166611, 38122, 80867, 279498, 146028, 191080, 166652, 80908, 171571, 287280, 260189, 287308,
    129684, 268239, 157240, 212835, 90813, 38321, 162251, 214788, 157352, 191226, 287319, 196049,
    136995, 212903, 165610, 128260, 44991, 256173, 177765, 90960, 177807, 184938, 13988, 168063,
    222598, 287333, 201643, 166218, 81029, 217105, 276612, 152662, 67445, 201701, 252320, 38619,
    287354, 172544, 207645, 14191, 201733, 123459, 287367, 185201, 5050, 129964, 171840, 59976,
    262249, 137635, 38784, 230946, 67621, 123629, 260398, 75663, 181930, 130124, 118648, 190223,
    75671, 284473, 254404, 103149, 120169, 14649, 14677, 205719, 278020, 239042, 201963, 152914,
    81527, 220926, 173034, 78065, 287381, 233255, 266477, 279454, 171671, 231732, 281774, 246739,
    130338, 287403, 287416, 241367, 5422, 189723, 283525, 202093, 183487, 169287, 81741]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [175573, 158180, 14922, 170909, 170949, 246823, 266230, 30112, 256627, 287425, 75831, 141274,
    15200, 155156, 183524, 227588, 267045, 110409, 287443, 219412, 227616, 15383, 287470, 232664,
    120261, 279509, 272956, 81939, 147108, 15442, 287482, 51707, 191708, 153382, 153396, 147193,
    124218, 6037, 257692, 227683, 229288, 116537, 147251, 283654, 253144, 193811, 270439, 51939,
    272197, 104004, 249517, 124415, 265791, 61569, 241622, 271858, 221439, 194866, 193472, 284760,
    275305, 52159, 16127, 263115, 287502, 250654, 165052, 254000, 104509, 124699, 143505, 116980,
    52600, 6765, 284399, 138538, 186567, 231140, 274538, 247277, 158919, 217793, 251718, 270882,
    271940, 238390, 202861, 236547, 62441, 237920, 128499, 16925, 287510, 179283, 167595, 253955,
    120413, 16956, 159141, 247913, 276743, 273063, 239489, 33471, 91462, 153988, 71475, 199341,
    274945, 221708, 17335, 255333, 268826, 159372, 237020, 17396, 245494, 279390, 214853, 119016,
    218013, 143836, 139193, 53468, 278587, 267749, 259506, 281306, 139216, 244531, 143863, 221877,
    228901, 280737, 199237, 287520, 278789, 156340, 63469, 172632, 68626, 141661, 244702, 228862,
    172646, 267172, 272388, 151421, 139633]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 35379, 78, 43513, 23935, 42355, 7534, 43124, 30343, 74843, 42372, 176205, 106, 205329,
    78780, 76466, 53959, 188218, 69564, 92409, 189637, 42386, 63936, 180265, 134932, 204515,
    29625, 8814, 27869, 18572, 151605, 35551, 78947, 139800, 31528, 73747, 24115, 172729, 8841,
    193984, 113519, 182505, 194831, 206475, 63868, 176229, 176295, 106024, 206416, 34410, 181065,
    79139, 132805, 88770, 100627, 27576, 151653, 274479, 64735, 66206, 48397, 31350, 212168,
    235514, 71564, 68937, 1089, 30536, 36479, 96156, 169201, 69196, 64906, 29724, 69292, 1048,
    32920, 7957, 176341, 31006, 171442, 190241, 8451, 190266, 127198, 1398, 192598, 46809, 19255,
    47044, 9339, 45921, 129358, 94869, 76534, 127595, 45988, 75104, 106727, 3806, 70159, 226739,
    237271, 71135, 142133, 33556, 45683, 26733, 108246, 107710, 33939, 100703, 54584, 64941,
    78473, 133157, 144946, 77244, 55226, 57729, 56656, 200568, 88579, 152212, 182469, 256057,
    216564, 94840, 11951, 246542, 84778, 86203, 79507, 184397, 163919, 84035, 89908, 215120,
    174961, 189962, 168653, 154804, 93893, 72505, 270694, 31921, 44588, 72616, 44635, 11672,
    56484, 11722, 226773, 11755, 57581, 135603, 222912, 3941, 36127, 27353, 70799, 101064, 215469,
    20257, 100102, 220030, 225655, 1545, 128924, 128943, 65114, 94144, 65172, 140138, 211237,
    255738, 36898, 187556, 127519, 56043, 176999, 24769, 9133, 20539, 2402, 260706, 165384,
    164245, 151807, 214448, 222187, 49988, 244085, 145604, 10952, 114286, 114292, 75193, 56886,
    28536, 11126, 233643, 66569, 152033, 49532, 3328, 154672, 50383, 232695, 160065, 220418,
    102279, 37779, 20772, 211626, 181627, 50440, 93946, 144469, 215183, 129400, 72604, 96525,
    150773, 177164, 50835, 150521, 46161, 90375, 151840, 119781, 72824, 58516, 155485, 170112,
    226691, 272514, 122897, 223812, 44841, 4476, 284485, 80952, 4590, 262804, 172969, 164731,
    99949, 252295, 284064, 238957, 155823, 168695, 201902, 248209, 277940, 237338, 207820, 284343,
    287545, 240375, 240398, 274106, 51130, 123783, 200018, 156503, 73217, 61422, 39528, 283646,
    51858, 202320, 263908, 82221, 241706, 147536, 217530, 257789, 280835, 131045, 82687, 227992,
    232602, 131056, 143708, 263817, 209086, 156189, 285220, 138960, 189627, 160304, 68398, 284582,
    108875, 193527, 174607, 179616, 105655, 63658, 221952, 258436, 231428, 264173, 27140, 180155,
    253773, 105790]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [63792, 18330, 107637, 206310, 18346, 85647, 64198, 7409, 41292, 96069, 24103, 189142, 119877,
    163698, 47251, 46798, 18667, 100425, 112810, 33990, 181495, 19582, 109828, 204271, 897, 27707,
    24624, 180449, 48304, 206413, 92541, 216114, 12096, 96289, 242845, 31593, 107089, 1161,
    128059, 8727, 164809, 25062, 200100, 33658, 19342, 144162, 119831, 65272, 206745, 28475,
    149478, 94505, 80265, 49736, 3931, 58563, 170159, 184688, 271007, 67554, 123543, 284334,
    174049, 153549, 174179, 284602, 284294]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [63792, 193373, 107637, 31149, 206310, 105879, 31121, 7409, 85592, 18346, 78696, 113467, 64173,
    88729, 128602, 46798, 85647, 88032, 47418, 23957, 18667, 189142, 810, 100425, 112810, 135324,
    41292, 53887, 108513, 3352, 24932, 64604, 849, 8330, 1161, 69250, 25062, 198867, 48370, 74764,
    126681, 42424, 216114, 135679, 79632, 77354, 109407, 256385, 206745, 149478, 190896, 50266,
    93930, 28223, 94505, 58563, 170159, 271007, 152842, 194524, 249743, 52838, 284602, 153940,
    17102, 88700]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [63792, 193373, 107637, 68828, 31149, 206310, 105879, 69043, 42346, 119111, 78696, 18346, 88729,
    128602, 203636, 111874, 24507, 31190, 96069, 23957, 85647, 35469, 100425, 198867, 70982,
    134342, 112810, 64604, 74764, 49026, 151505, 3352, 849, 8330, 1270, 1189, 29936, 69250, 54825,
    164809, 184011, 140478, 135679, 79632, 108513, 101942, 112187, 256385, 66429, 28405, 206745,
    190896, 28223, 34625, 3930, 93281, 283729, 166557, 271003, 271440, 13470, 147494, 284602,
    17102]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [18330, 107636, 68828, 69043, 7617, 71523, 24103, 203636, 47251, 119111, 96069, 121545, 134342,
    163698, 107804, 105879, 24507, 79020, 183948, 23957, 210834, 180449, 198867, 24932, 64604,
    48304, 181495, 211513, 109828, 100425, 112810, 53990, 27707, 135342, 216114, 96213, 135650,
    184022, 134517, 25172, 31593, 3931, 24541, 1161, 24624, 128059, 8727, 164809, 78889, 55878,
    211399, 101942, 77354, 119831, 1940, 66429, 9220, 65272, 206745, 145289, 173472, 95040, 86337,
    93027, 210938, 94505, 49736, 283729, 268009, 283503, 67554, 123543, 194524, 138052, 232131,
    104079, 147494, 249668, 243826, 52879, 83203, 183170]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [63792, 39, 193373, 43513, 68828, 18346, 31121, 68791, 31149, 23935, 107637, 42346, 200061,
    105879, 206310, 189637, 23957, 176207, 35469, 205329, 76466, 33973, 204515, 64173, 78696,
    100425, 31190, 18468, 128602, 29625, 42372, 85592, 107683, 88729, 111874, 26217, 35549, 94728,
    24115, 206416, 759, 205217, 18572, 79139, 70982, 106024, 73747, 32920, 27576, 223370, 151653,
    24932, 113519, 126681, 242811, 53887, 8330, 193998, 33296, 31350, 42424, 46809, 69196, 189142,
    135324, 54409, 69292, 198867, 101425, 9974, 64604, 68937, 71135, 849, 29936, 190241, 8451,
    36479, 1048, 8220, 48370, 64941, 74972, 19255, 72340, 36526, 77244, 108513, 101942, 181591,
    256385, 88579, 127589, 66429, 206745, 161781, 84778, 88172, 122488, 84035, 89908, 154804,
    93893, 3352, 135203, 64752, 70799, 1189, 69250, 54825, 54575, 48364, 96156, 225655, 78473,
    215483, 184011, 156639, 55387, 65114, 135679, 79632, 94869, 199398, 65172, 10014, 112187,
    49026, 20539, 200568, 120601, 152212, 212389, 182469, 55743, 266672, 169636, 184117, 87671,
    28433, 102693, 10952, 57797, 102037, 94354, 152014, 220510, 163919, 66569, 190896, 174961,
    66625, 168653, 120939, 12176, 28223, 76622, 226739, 151840, 35735, 3941, 58563, 259012,
    190970, 166557, 223812, 44841, 4476, 216999, 284485, 152842, 171641, 39528, 150965, 153509,
    147494, 147536, 143708, 192171, 189627, 285265, 284582, 73428, 193527, 17102, 261773, 105553,
    216381, 105675, 63658, 258436, 231428, 254734, 253773]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [78, 69043, 30343, 7534, 113467, 8814, 18667, 29707, 206475, 203636, 7409, 85647, 181065, 78947,
    45532, 46798, 194831, 112903, 92409, 1161, 216564, 34410, 21186, 26733, 68957, 220030, 132805,
    216114, 37979, 2402, 31844, 187577, 114292, 28536, 93930, 3871, 2982, 271003, 194524, 240398,
    61422, 217530, 263817, 53005]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [190388, 69043, 73546, 30343, 18790, 78664, 113467, 8814, 29707, 85647, 46798, 18667, 45532,
    78709, 1161, 85214, 27489, 232929, 109450, 100491, 21186, 66206, 33620, 26733, 71582, 68957,
    100944, 206382, 108142, 206412, 254232, 106594, 31844, 20586, 44219, 250175, 28536, 66686,
    78491, 93930, 57632, 2982, 207183, 61422, 52169, 217530, 278662]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [78, 119111, 69043, 190388, 73546, 18790, 78664, 113467, 203636, 29671, 96069, 64824, 42355,
    47687, 100491, 106002, 220045, 85214, 251091, 206382, 108142, 109450, 183294, 65420, 71582,
    68957, 24297, 27489, 106095, 45657, 8668, 31844, 20586, 44219, 3871, 232929, 78558, 57632,
    207183, 160140, 52169, 263817, 186747, 160321]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [78, 119111, 69043, 190388, 7534, 8814, 203636, 134932, 85647, 96069, 206475, 42355, 47687,
    108142, 220045, 34410, 181065, 100703, 85214, 76803, 216564, 183294, 107710, 164809, 220030,
    66231, 140478, 21255, 2402, 151807, 20586, 201025, 114292, 28536, 37209, 3871, 57632, 2982,
    160140, 240398, 283646, 263817, 186747]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [63792, 23884, 193373, 18380, 78, 68828, 31149, 42346, 42355, 205329, 105879, 7381, 119111,
    203636, 190388, 23957, 29625, 18468, 35935, 69043, 128602, 78696, 33973, 35469, 107666, 24115,
    31161, 189637, 100425, 31190, 18704, 107683, 189838, 176254, 33537, 7491, 259752, 35551,
    111874, 200174, 134932, 251091, 125790, 225938, 42424, 70982, 106002, 24297, 113519, 106024,
    161321, 193255, 183294, 29936, 47687, 108142, 64824, 53887, 96069, 106095, 45657, 151653,
    64604, 215469, 79139, 48301, 1333, 32920, 9974, 169955, 24932, 849, 1270, 27353, 1189, 34428,
    8451, 36479, 74968, 215734, 127589, 66429, 102057, 219078, 189143, 220045, 69573, 48007,
    164809, 69292, 85214, 106353, 48370, 7697, 85958, 121938, 133171, 171495, 101942, 56043,
    28122, 132960, 256385, 88579, 215657, 184090, 113224, 161781, 129133, 50062, 201025, 220510,
    92739, 154775, 151505, 3352, 70026, 66955, 70107, 22109, 37939, 184485, 57602, 181633, 193998,
    70799, 54002, 171446, 181065, 47932, 54575, 54497, 47044, 114140, 135342, 2003, 215483,
    180433, 184011, 156639, 45912, 154603, 172031, 55251, 231028, 112187, 176802, 49026, 166142,
    173390, 2402, 135545, 1940, 20586, 48691, 212389, 206737, 266672, 84750, 184117, 165286,
    50034, 84778, 102693, 56294, 154612, 102033, 34501, 69503, 95040, 192718, 125939, 152033,
    203853, 171984, 168649, 120939, 41541, 58356, 86483, 41805, 44778, 238662, 58754, 90375,
    76622, 34766, 37558, 246135, 35735, 65379, 2964, 34815, 231608, 3941, 157083, 238672, 184648,
    238734, 266460, 229342, 190970, 207183, 283729, 166557, 170217, 59009, 216999, 173575, 160140,
    13470, 103007, 287552, 155940, 115743, 51089, 81551, 233002, 238017, 266918, 276998, 264637,
    103637, 153140, 190338, 143249, 153235, 249938, 241466, 39528, 227697, 202320, 263908, 162599,
    147449, 147536, 43358, 224917, 217788, 270495, 138759, 263817, 40341, 186747, 287571, 189627,
    283880, 68361, 285265, 156584, 171359, 183728, 95869, 105553, 264504, 105675, 273297, 231428,
    149075, 270761, 159820]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [68791, 31121, 23935, 107637, 176207, 43513, 18346, 41336, 83738, 76466, 64173, 205217, 85592,
    42372, 206310, 18572, 135324, 113477, 100703, 27576, 8814, 68937, 135203, 33556, 190241,
    64332, 151672, 94728, 126867, 108513, 200568, 101263, 37209, 126076, 41844, 20257, 33939,
    220030, 76803, 64941, 8668, 225655, 140478, 65172, 77244, 10014, 57729, 56656, 49988, 10952,
    57797, 84035, 92972, 12176, 33722, 3806, 151840, 3930, 223812, 284485, 240398, 283646, 40335,
    63658]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [18331, 68791, 31121, 23935, 27182, 26166, 107637, 43513, 41336, 78664, 18346, 139754, 64173,
    205217, 176207, 73546, 18572, 206310, 54654, 135324, 27576, 759, 135203, 94728, 43810, 101263,
    41844, 20257, 65172, 77244, 108513, 101165, 56656, 31844, 109816, 3806, 232929, 283572, 52169,
    40335, 143708, 192171, 63658]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [18331, 68791, 31121, 23935, 27182, 26166, 107637, 41336, 78664, 139754, 203648, 73546, 36346,
    121454, 54654, 113477, 135314, 27576, 85707, 135203, 200269, 71873, 249067, 108246, 48282,
    85737, 126867, 219034, 211544, 108513, 172674, 30333, 101263, 114258, 169780, 112075, 140342,
    109816, 189985, 72824, 89804, 3930, 283572, 126316]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [18331, 43513, 139754, 176205, 203648, 188218, 36346, 63936, 54654, 24684, 33556, 128527,
    113477, 88912, 19152, 200269, 48282, 181678, 140621, 49051, 190597, 89718, 41844, 41221,
    19684, 108246, 190266, 126867, 8668, 219034, 133137, 140478, 233682, 65172, 77244, 172674,
    176998, 56656, 101263, 188606, 198890, 210699, 120106, 57504, 3806, 126088, 93165, 72824,
    89804, 177377, 3930, 222926, 268105, 240905, 181762, 283572, 143375, 283646, 282661, 126316,
    29304, 40335, 209086, 63658]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [78, 43513, 23884, 68828, 42355, 105879, 119111, 18766, 69043, 176205, 203636, 23957, 205329,
    7617, 63936, 76466, 150243, 134342, 83738, 113477, 29627, 134932, 189639, 43625, 69564, 24507,
    18704, 24932, 96069, 78458, 220045, 79139, 19101, 8814, 190266, 180405, 78947, 55036, 778,
    74957, 166314, 76803, 35551, 151672, 70982, 183948, 274495, 36346, 34410, 48301, 71629,
    128527, 206475, 193255, 28045, 33556, 181065, 180449, 225938, 27489, 106095, 209812, 1266,
    54575, 100703, 7957, 71545, 100832, 126867, 849, 69282, 100829, 68937, 71135, 193984, 183294,
    33939, 127198, 96156, 64941, 48387, 114140, 135342, 166142, 189951, 270694, 54002, 171446,
    54825, 107710, 47932, 164809, 54497, 47044, 156639, 45921, 144946, 233682, 79652, 134517,
    77228, 172674, 112187, 9133, 215657, 66429, 28405, 206737, 216564, 94840, 135935, 214343,
    72051, 79507, 77536, 72604, 212668, 102323, 21956, 219078, 3806, 72824, 237271, 31006, 1189,
    45691, 1998, 2003, 215481, 180433, 128900, 211399, 114191, 168431, 76534, 65172, 77244,
    211237, 55563, 255738, 172660, 231024, 55280, 36898, 180470, 238207, 140621, 28122, 119129,
    2402, 127232, 1940, 165384, 164245, 65019, 214448, 113224, 182469, 222187, 80308, 29878,
    86203, 107864, 95040, 84035, 151505, 3352, 2649, 102287, 118590, 4089, 102313, 229743, 177164,
    3556, 140756, 136219, 150521, 90375, 41844, 56484, 11722, 3900, 89804, 222912, 34815, 204412,
    100944, 215734, 19791, 145021, 1545, 133157, 132624, 94144, 135679, 135692, 101942, 128610,
    206689, 176788, 173390, 197506, 107749, 84750, 222514, 102693, 110012, 198890, 28536, 11126,
    215120, 112109, 37989, 168578, 154645, 168649, 89312, 28223, 76500, 86337, 235597, 136008,
    28743, 206070, 210699, 129443, 72271, 20171, 120106, 41541, 122423, 247729, 41801, 12684,
    44778, 58754, 226775, 12792, 75414, 67229, 223632, 207183, 283729, 271440, 184739, 59009,
    262770, 170272, 97302, 216999, 284485, 146164, 267824, 162309, 286975, 184897, 283503, 277270,
    252295, 273734, 254097, 252981, 123543, 287592, 254993, 262947, 276556, 103007, 149937,
    240398, 60350, 81551, 274106, 171621, 173044, 248347, 283983, 264637, 103637, 118889, 147102,
    283646, 82221, 104079, 186214, 241706, 147574, 287614, 281450, 104455, 249668, 174276, 227992,
    158830, 208978, 40335, 6954, 228134, 233577, 209086, 257941, 138960, 68361, 272528, 110758,
    174584, 287616, 91704, 279306, 187213, 95869, 222343, 105553, 105675, 63658, 264173]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39, 105821, 23935, 35379, 7534, 30343, 42372, 53800, 188218, 53959, 68814, 107666, 78780,
    113468, 125766, 43124, 92409, 204515, 71523, 42801, 180265, 210834, 181495, 63868, 18572,
    139800, 27869, 139872, 176229, 24115, 26446, 210978, 83672, 94116, 31350, 113519, 176295,
    42424, 27576, 27353, 66204, 27707, 132805, 88770, 194831, 64735, 54584, 48370, 212168, 192598,
    78889, 45649, 169201, 274479, 88579, 75104, 197542, 72616, 57504, 11672, 155576, 142437,
    36127, 19666, 1161, 29724, 100102, 36479, 1304, 32920, 48304, 94707, 176341, 225655, 135650,
    184022, 140138, 56043, 57729, 56656, 260706, 109664, 65272, 145289, 184397, 114292, 163919,
    173472, 56338, 189962, 49532, 164399, 181205, 3434, 177106, 44588, 93027, 129400, 176930,
    44635, 109828, 151840, 22316, 226691, 272514, 122897, 80952, 268009, 136920, 282488, 67554,
    155823, 168695, 207820, 287545, 73217, 215869, 257789, 82687, 232602, 40349, 243826, 68398,
    193527, 180051, 231428]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [63792, 39, 193373, 31149, 23935, 42346, 42372, 18468, 128602, 204515, 107666, 43124, 180265,
    100425, 78696, 111874, 35469, 35935, 84626, 24115, 176229, 113519, 41357, 182505, 53887,
    47687, 92409, 31350, 27576, 189143, 142133, 27353, 29936, 69250, 85214, 198867, 32920, 74968,
    106024, 121938, 9974, 57729, 127589, 184485, 64604, 34428, 26733, 8451, 36479, 54584, 1048,
    48370, 7697, 197429, 36842, 133137, 184011, 65114, 21255, 108513, 172031, 56043, 56656,
    200568, 256385, 88579, 212389, 266672, 184117, 246542, 161781, 129133, 84778, 102033, 184397,
    114292, 163919, 173473, 152033, 174961, 203853, 189962, 49532, 93893, 72483, 151840, 3941,
    93281, 166557, 226691, 122897, 4476, 160140, 80952, 13470, 155940, 123783, 73217, 202320,
    263908, 147449, 40341, 189627, 68398, 160513, 193527, 17102, 231428, 253773]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [18331, 193373, 18380, 42346, 105821, 78813, 31149, 203648, 68814, 35935, 78696, 53959, 33973,
    94116, 53800, 41257, 113468, 71521, 42801, 41221, 35469, 31161, 188218, 100452, 79031, 100425,
    32920, 47687, 189838, 7491, 43649, 48370, 109484, 41357, 188569, 33537, 29936, 88912, 19152,
    1333, 70694, 127589, 72616, 111874, 189143, 69573, 100102, 7697, 42424, 108142, 161321,
    163750, 133171, 9974, 56043, 142523, 49051, 56656, 190597, 69503, 154775, 173500, 136472,
    181205, 129368, 184485, 64604, 64746, 70799, 19684, 48163, 48282, 36479, 85214, 100794, 48304,
    165406, 128924, 256385, 136429, 216628, 20586, 212389, 101572, 69835, 129133, 102033, 205795,
    4100, 21777, 129400, 238232, 70026, 22099, 37939, 57504, 93165, 165573, 246135, 57602, 2964,
    238672, 268105, 134629, 166557, 195100, 287235, 283572, 143249, 249938, 282661, 265890,
    270468, 29304, 43358, 224917, 217778, 40349, 189627, 53383, 180051, 264504, 154429, 231428]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [70609, 42346, 23935, 105821, 18380, 78815, 68814, 78780, 203648, 107666, 63868, 53800, 71523,
    125766, 43124, 204515, 94116, 24115, 42801, 30270, 92409, 188218, 47407, 43649, 161349,
    139800, 159850, 46501, 113468, 47483, 36036, 26446, 41357, 19499, 189838, 54584, 109484,
    188569, 210978, 83672, 100452, 189143, 27707, 88912, 7697, 113519, 43689, 176295, 259997,
    1161, 66204, 94707, 180297, 27407, 42424, 85770, 169201, 135349, 109407, 56656, 48641, 37152,
    50814, 57504, 155576, 139872, 71651, 48163, 85214, 100794, 1304, 43993, 176341, 78889, 45649,
    274479, 129110, 223468, 256385, 75049, 212389, 129133, 190597, 145289, 197542, 205795, 71208,
    56338, 189962, 164399, 211992, 93027, 212686, 187633, 10518, 38054, 93165, 184485, 184594,
    151840, 219737, 223764, 80952, 136924, 205858, 126194, 249938, 73217, 215869, 279462, 168307,
    208512, 284551, 265890, 270468, 29304, 40349, 40397, 243826, 189627, 143815, 205164, 180051,
    187416]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [18331, 47223, 23884, 18380, 111618, 78, 42346, 68828, 31141, 53991, 150243, 78815, 88744,
    43649, 113477, 74672, 78344, 119109, 23957, 29625, 108088, 107769, 203648, 7516, 18704, 96004,
    134932, 188218, 99744, 19101, 263762, 84626, 200269, 212169, 205652, 193420, 64465, 165217,
    253806, 159850, 277919, 33926, 43863, 74912, 189838, 36346, 84655, 225938, 134972, 41357,
    72102, 206423, 8379, 220045, 69573, 849, 64746, 181633, 43953, 7681, 7957, 36094, 54520,
    210554, 109484, 47608, 1266, 181283, 183294, 48282, 107732, 215734, 43689, 71545, 94626,
    192633, 106095, 1364, 108246, 181065, 19152, 24581, 1448, 36280, 45649, 77161, 189143, 19684,
    171446, 188569, 54825, 85214, 199819, 100944, 69282, 181102, 54575, 150256, 83839, 101953,
    55251, 65560, 172674, 176788, 127518, 140621, 176998, 9087, 49051, 119129, 71067, 128128,
    2402, 108570, 215657, 4100, 57006, 45518, 212668, 200860, 89507, 49727, 33349, 266277, 38054,
    46989, 13109, 222536, 34766, 65379, 2964, 129340, 180433, 55371, 31231, 206991, 154603, 36562,
    183301, 20339, 128113, 190522, 45921, 114191, 168568, 36667, 56576, 127094, 206567, 55280,
    71984, 111123, 101020, 28122, 150478, 223468, 113855, 55688, 199057, 176887, 20586, 113224,
    48775, 107839, 80308, 135935, 135941, 214343, 72051, 49330, 190597, 240762, 126886, 238559,
    83857, 49395, 102737, 25288, 154775, 232542, 211992, 136472, 28696, 49647, 21777, 261052,
    129368, 95229, 161708, 102323, 229743, 238232, 176945, 57335, 83894, 260109, 249902, 219078,
    58754, 214482, 206960, 77747, 97063, 42956, 184485, 110205, 12757, 89780, 89823, 83806,
    135342, 215481, 78384, 156639, 45912, 55878, 85996, 69668, 76316, 134517, 34277, 150756,
    205368, 173390, 10805, 109927, 1902, 175375, 37663, 89096, 165466, 141953, 222514, 112075,
    145301, 240095, 197542, 102033, 205795, 69503, 258685, 159958, 28518, 71208, 28536, 249847,
    30974, 58356, 20997, 190333, 247729, 25561, 199600, 189919, 10518, 238662, 227157, 71305,
    93165, 231575, 56484, 84864, 89804, 57602, 102639, 108508, 219034, 244557, 150430, 195480,
    135679, 242270, 101165, 211614, 206258, 28405, 9232, 118550, 136453, 74479, 84811, 110012,
    220510, 198890, 120014, 173473, 192718, 272617, 102287, 25546, 44755, 70952, 3900, 131763,
    170103, 129482, 268105, 260847, 182617, 129523, 195901, 248114, 225561, 58943, 190970, 157124,
    134629, 170217, 184739, 233939, 257433, 59278, 136870, 157352, 157391, 262125, 212872, 170444,
    220698, 162309, 157409, 286975, 44991, 183230, 207386, 90968, 175384, 287639, 252981, 129938,
    156474, 87871, 270714, 132209, 76951, 214531, 243400, 276556, 154998, 237284, 81371, 34821,
    103067, 287653, 287673, 283552, 280237, 173810, 287552, 87903, 60350, 247438, 5466, 283525,
    170845, 230093, 277435, 218647, 158188, 253079, 272914, 61106, 264637, 190338, 185800, 178655,
    153179, 222723, 180894, 149990, 173948, 126194, 153235, 118889, 224492, 227588, 178716,
    264643, 67790, 235080, 249938, 116376, 121744, 276832, 226705, 251515, 61327, 147148, 237595,
    270406, 174048, 39530, 6021, 23111, 130806, 191776, 271308, 23146, 226305, 224735, 208481,
    124447, 15634, 162599, 52091, 104065, 168081, 147410, 234388, 134710, 234462, 280008, 82496,
    261621, 264195, 187987, 286227, 190078, 42063, 238456, 279136, 287614, 196790, 281450, 107342,
    150734, 34931, 227922, 287690, 264425, 138538, 221544, 29304, 121791, 42087, 138759, 112705,
    263817, 213683, 40349, 167563, 82970, 189627, 245407, 222834, 251907, 246427, 63145, 119018,
    203260]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [275967, 279306, 53383, 98211, 286309, 91876, 203288, 281306, 218179, 179832, 63469, 17966,
    269752, 264914, 171359, 141661, 287711, 270627, 84568, 230835, 41015, 264504, 154429, 287727,
    287735, 41071, 149056, 180155, 193235, 149134, 282253]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [70609, 23977, 105821, 42801, 42355, 94116, 176205, 31161, 134904, 141817, 105841, 7617, 7381,
    203636, 43625, 100452, 189639, 24507, 30357, 134342, 113468, 68814, 18825, 54467, 53802,
    96069, 128072, 19499, 71651, 151672, 46824, 24684, 257363, 24932, 128527, 112838, 47947,
    78947, 33877, 161349, 100241, 28045, 33556, 28059, 88912, 1333, 30793, 76282, 34086, 180405,
    199255, 64354, 100832, 187516, 85155, 140060, 1141, 54002, 107710, 47932, 54497, 19721, 48304,
    139951, 27407, 88572, 164809, 48301, 7697, 188254, 78889, 79370, 166142, 189951, 270694,
    211891, 48163, 113491, 135058, 190430, 74425, 223429, 56027, 199849, 165414, 27974, 173496,
    235597, 50814, 75344, 20851, 69994, 12684, 3806, 28885, 171551, 142761, 119768, 49751, 75405,
    34121, 134823, 144946, 233682, 220466, 172089, 3158, 112187, 131890, 142523, 155614, 1940,
    66429, 216628, 55752, 161409, 28442, 129133, 21718, 11307, 165311, 210617, 72560, 106916,
    28743, 3556, 20171, 120106, 188392, 229755, 136219, 10557, 150513, 67121, 80693, 226775,
    184594, 222926, 193984, 54356, 33939, 48037, 76803, 1998, 85220, 94144, 163765, 79654, 168431,
    172598, 135692, 55267, 10067, 56632, 176802, 140144, 65612, 48641, 214445, 37009, 49162,
    101521, 164245, 188986, 42882, 183996, 107749, 25238, 144462, 50020, 12037, 205781, 84825,
    79507, 77536, 215120, 76500, 102313, 282260, 71248, 96953, 122423, 226648, 57504, 72778,
    165573, 11788, 95413, 177683, 262789, 164919, 252275, 165610, 162342, 283503, 268997, 273734,
    222651, 257515, 242533, 129986, 97866, 14410, 102973, 103007, 282125, 283983, 103637, 202242,
    61345, 255140, 265747, 227697, 272197, 224738, 168307, 82221, 126316, 104207, 138201, 124611,
    150703, 16163, 243725, 104455, 251593, 131182, 217793, 196946, 251718, 270882, 271940, 257879,
    105006, 158998, 167520, 243820, 40397, 257941, 273035, 52878, 174584, 83237, 148616, 287098,
    139193, 205164, 91909, 199237, 17840, 274984, 180051, 274619, 187416, 139651, 68748, 159804]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [43513, 74666, 53978, 47294, 46501, 105879, 33175, 63936, 83672, 92413, 214246, 182292, 160551,
    41244, 24159, 45811, 139872, 35420, 8500, 8814, 77040, 29671, 205926, 65393, 71629, 35551,
    778, 78720, 83738, 168506, 274493, 41586, 85923, 48081, 31374, 100732, 9133, 72604, 34410,
    180297, 176295, 42424, 174899, 49907, 43577, 69585, 48112, 21211, 79139, 1304, 259997, 218913,
    216682, 180470, 152194, 206737, 49419, 212684, 177164, 85300, 155576, 75070, 35469, 68937,
    1161, 66204, 1189, 8442, 94848, 106533, 94707, 176341, 166314, 114140, 132613, 121938, 163750,
    211399, 131602, 9365, 72169, 109899, 26746, 226009, 101340, 129110, 56078, 165386, 9728,
    212389, 9842, 34507, 107864, 58636, 181205, 93027, 111443, 83916, 44778, 57500, 3854, 212696,
    237271, 136924, 287319, 13687, 254993, 287748, 262947, 205858, 84393, 130790, 186004, 147251,
    213450, 284551, 186353, 68199, 208978, 222796, 40335, 237943, 143815, 53468, 139433, 68626,
    286113, 274057]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [193373, 43513, 74666, 53959, 35935, 205329, 105879, 63936, 160551, 214246, 181055, 33975,
    35420, 41221, 46501, 24159, 47687, 182292, 200320, 111200, 79031, 8500, 252518, 43577, 205926,
    225913, 42424, 54654, 100732, 168506, 94599, 45811, 29936, 100302, 108142, 778, 41586, 70694,
    151440, 35469, 131449, 69585, 1189, 72086, 19392, 111221, 180470, 57734, 206737, 49419, 70026,
    66955, 111874, 132948, 70799, 8442, 106533, 1304, 111919, 151864, 121938, 211399, 2111, 72169,
    9974, 11895, 48497, 114040, 56078, 256385, 136429, 101261, 49965, 119148, 9728, 212389,
    101572, 200734, 107864, 58636, 181205, 210699, 41541, 85300, 22076, 44778, 50489, 246135,
    34815, 195100, 170396, 287319, 287235, 75543, 128260, 13687, 283572, 30713, 246823, 264385,
    219412, 232664, 120261, 61388, 153382, 153396, 186004, 147251, 283654, 51988, 124645, 228065,
    217778, 188075, 208978, 222796, 40335, 209086, 68361, 53468, 139433, 68626]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [7277]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [7277]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [63792, 193373, 23977, 7322, 42355, 105821, 42801, 134904, 205329, 35469, 7381, 105879, 189637,
    31161, 181055, 107683, 203636, 33975, 41221, 35935, 176254, 105841, 24159, 18825, 149185,
    181509, 46501, 77040, 43190, 43577, 69043, 225913, 121454, 70662, 111200, 47687, 111221,
    70694, 78947, 42424, 54654, 96069, 8668, 182292, 85737, 85551, 48301, 64242, 108142, 29936,
    113491, 32810, 76280, 85155, 24932, 131449, 140060, 1189, 72086, 88912, 100898, 188254, 64604,
    41586, 34121, 1430, 106533, 1333, 19721, 26475, 135058, 127589, 66429, 89718, 70026, 1141,
    54002, 88572, 135258, 8451, 54497, 2189, 238207, 1834, 30333, 119148, 101529, 188986, 129133,
    28186, 114258, 129024, 37503, 28885, 37558, 3909, 95413, 70799, 211891, 112129, 34428, 108113,
    8442, 47932, 134823, 106357, 7697, 100995, 24297, 114140, 85958, 28345, 41416, 113929, 168431,
    211544, 171495, 101942, 227072, 11895, 226009, 169754, 112187, 223429, 176802, 152194, 49026,
    155614, 132960, 57734, 166142, 189951, 256385, 101261, 88579, 206622, 48691, 212389, 42882,
    206737, 55752, 21493, 144462, 102693, 12037, 169780, 205781, 79507, 49495, 72718, 195782,
    70066, 70107, 85300, 22076, 22099, 22115, 37939, 50489, 184594, 246135, 35735, 222926, 49751,
    238672, 240905, 238734, 215977, 229342, 181762, 207183, 59009, 103005, 283572, 169263, 30713,
    217237, 71375, 155156, 110409, 219412, 232664, 241466, 120261, 15479, 130788, 246189, 227697,
    147251, 218741, 272197, 51988, 265791, 241584, 247829, 124461, 15907, 126316, 217788, 217793,
    224943, 16915, 273035, 68361, 285265, 16963, 139308, 199237, 275991, 17991, 203502, 183585,
    95869, 222360, 286387, 26122, 108054, 68748]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [74666, 139754, 24115, 7617, 214246, 53802, 24507, 205926, 128527, 68814, 7491, 33556, 78696,
    35420, 45811, 30793, 195450, 100732, 134342, 168506, 72169, 181678, 140549, 48944, 56027,
    19673, 164809, 194024, 32920, 19392, 76803, 74968, 55387, 163765, 2128, 77244, 9974, 142523,
    140144, 9728, 69835, 49419, 233643, 20171, 41541, 226648, 72778, 109248, 227536, 29148,
    143249, 15237, 255140, 153382, 153396, 265747, 153436, 283654, 202320, 224738, 82221, 224917,
    188075, 283880, 244702]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [53764, 68791, 26166, 74666, 31121, 139754, 24115, 32773, 214246, 18468, 41243, 78696, 199801,
    35420, 45811, 30793, 27182, 7491, 142350, 192648, 85707, 33537, 190388, 109860, 100732,
    181678, 140549, 114323, 90375, 110922, 37957, 3930, 135203, 164809, 194024, 55387, 45829,
    71873, 72169, 9974, 174932, 219042, 102057, 92739, 72778, 143375, 208430, 202320, 242189,
    287571, 120413, 283880]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [7277]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [7277]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [7277]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 24 m54 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [7277]
private theorem eq55 : m43 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [27153, 23918, 74666, 70609, 47294, 119109, 23957, 139872, 63888, 203636, 53802, 134342, 45765,
    33175, 35420, 46501, 30345, 142105, 176205, 64369, 100473, 95982, 43625, 43083, 30401, 205926,
    18766, 92413, 119877, 78720, 193255, 125766, 7516, 100452, 204532, 150243, 176229, 203648,
    200061, 36036, 34410, 19684, 151742, 26710, 77161, 64354, 190430, 242811, 200112, 43725,
    18912, 64333, 151672, 41357, 29824, 54264, 220167, 218278, 106091, 69292, 230961, 71755,
    27474, 259997, 31374, 78889, 71647, 36094, 7752, 68962, 109484, 225938, 100829, 7995, 99744,
    263762, 100241, 19499, 54356, 26367, 69076, 47947, 118422, 161349, 204396, 187533, 210978,
    27765, 98672, 88353, 65393, 139859, 19648, 48081, 200283, 176279, 78458, 109199, 131783,
    54511, 1399, 168506, 28045, 21211, 48282, 113491, 43945, 27391, 94707, 1416, 128034, 100834,
    218913, 8794, 194373, 200207, 198868, 43993, 210635, 71700, 128705, 98717, 192633, 149171,
    8922, 88102, 100663, 189143, 88912, 72102, 28059, 8867, 189402, 79370, 49051, 235269, 35643,
    214385, 66231, 219505, 227067, 80276, 1579, 36572, 55878, 150416, 199292, 49789, 77255,
    233775, 187556, 206689, 150756, 230859, 119972, 101231, 79785, 177021, 176865, 101593, 112036,
    80327, 214341, 106440, 46848, 88940, 181078, 183625, 9070, 113943, 79652, 66295, 172089,
    211544, 206567, 65560, 175864, 200694, 189184, 165414, 49907, 119121, 223468, 48641, 1942,
    176887, 169565, 156942, 188978, 20606, 92655, 87646, 20083, 161409, 206776, 140229, 74479,
    216647, 37182, 33203, 3975, 261064, 169662, 57994, 270694, 12279, 204625, 112286, 136802,
    44635, 3556, 131681, 20889, 211467, 159996, 238654, 30496, 2912, 76414, 187649, 97008, 77715,
    57504, 3806, 41441, 108394, 57540, 57606, 75070, 190501, 140123, 135650, 131866, 94144, 2114,
    76316, 151884, 76869, 56025, 140144, 113760, 10829, 199057, 34200, 106428, 20586, 228881,
    20073, 55769, 144330, 26665, 66569, 128102, 154645, 161600, 256065, 96783, 56409, 190797,
    164399, 177041, 125999, 272617, 20734, 44566, 175024, 215166, 50814, 38013, 99087, 212686,
    37883, 112126, 37366, 58227, 149545, 223475, 11495, 216747, 136859, 34706, 229857, 141968,
    11574, 86516, 25561, 102525, 197708, 10518, 203881, 109828, 10557, 95332, 150521, 77747,
    78518, 240792, 12757, 222118, 114736, 12868, 118486, 120693, 190520, 77301, 19989, 161406,
    28393, 194411, 80308, 149467, 199947, 190203, 109208, 76352, 169799, 145301, 49434, 194901,
    110012, 87476, 89266, 120014, 129178, 79969, 192718, 206290, 96313, 215120, 205981, 258125,
    120958, 120968, 3352, 96407, 160079, 80453, 220418, 28696, 212459, 215049, 282260, 161826,
    144348, 58122, 4195, 194460, 106955, 21924, 136608, 134451, 57213, 102864, 80172, 206916,
    25446, 31955, 155355, 96953, 229258, 210042, 114550, 98833, 216662, 165575, 184584, 201004,
    11742, 22228, 171551, 89804, 204442, 50568, 222912, 21455, 188779, 220394, 92876, 240095,
    248036, 216154, 220402, 227034, 242083, 249847, 65852, 145670, 231549, 110993, 127270, 111443,
    222502, 180658, 80826, 219737, 38143, 220601, 282050, 223829, 90735, 38246, 128232, 201310,
    71316, 67382, 146132, 272026, 268009, 99389, 177683, 142977, 162251, 136924, 241146, 41907,
    201385, 241198, 90872, 220674, 157409, 162342, 207386, 91007, 244820, 284445, 115422, 266775,
    228625, 207446, 269858, 223915, 260994, 191319, 59657, 266546, 59731, 274095, 223950, 286811,
    181148, 93442, 220830, 59829, 162495, 227334, 230042, 254111, 216225, 129980, 81249]
private theorem eq56c0 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [137633, 166956, 155826, 5187, 287748, 207740, 243400, 14442, 103007, 34821, 60182, 244185,
    287000, 81410, 210166, 232730, 149951, 192931, 130187, 108719, 247438, 158018, 173044, 51238,
    152960, 185422, 81606, 256252, 266395, 153065, 86792, 158091, 267417, 5392, 130353, 271607,
    213119, 204934, 188852, 242911, 121225, 283073, 277433, 202128, 171713, 128560, 266245,
    116048, 60805, 132363, 172309, 170992, 243587, 194552, 127359, 15143, 216015, 124079, 180856,
    251464, 287217, 110361, 124154, 224477, 246870, 224504, 119560, 255097, 110399, 27041, 226227,
    61327, 51654, 61345, 241491, 185959, 277987, 15502, 78184, 204027, 82012, 214638, 78220,
    124242, 27061, 153474, 227711, 116548, 153551, 218738, 208457, 241573, 112559, 252774, 241622,
    130854, 168307, 134158, 134710, 147574, 280008, 116752, 252412, 266642, 202569, 61831, 241741,
    206165, 269968, 187966, 6401, 213593, 287773, 287778, 124611, 287798, 16163, 6553, 238456,
    32362, 220101, 42068, 158775, 164770, 45733, 161187, 208732, 228726, 229515, 247125, 217640,
    287813, 167339, 251593, 147820, 52601, 252759, 74305, 287837, 29292, 147881, 133615, 232366,
    247244, 46329, 138477, 147982, 215620, 104812, 259419, 240602, 230471, 124854, 190080, 30169,
    208978, 251718, 257879, 148072, 153679, 148103, 224943, 273484, 275862, 126996, 121709,
    180997, 160289, 138889, 42128, 287510, 167561, 243820, 40397, 175835, 138933, 232512, 82926,
    133106, 40509, 221619, 276741, 35084, 153848, 271203, 105210, 33471, 225077, 62667, 93530,
    150139, 160513, 204161, 263500, 154062, 186893, 62794, 239546, 97967, 154095, 279925, 35181,
    163082, 213887, 253546, 151382, 154265, 167744, 46378, 100217, 245922, 160361, 46411, 171306,
    245495, 17476, 279390, 139146, 228303, 143813, 246274, 148658, 100072, 280589, 148692, 230776,
    23474, 27117, 17586, 265482, 68513, 105474, 63316, 261934, 179772, 256316, 156330, 187261,
    179879, 252027, 287847, 260636, 179989, 93740, 274984, 187297, 180032, 141730, 187416, 18153,
    173313, 125727, 287869, 35328, 118235, 166077, 41188]
private theorem eq56c450 : m56c0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1) (c56c0
  ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [18330, 188526, 45424, 18364, 42347, 7322, 31149, 63910, 63936, 27286, 46799, 83672, 204496,
    96069, 181414, 29671, 210834, 18683, 188218, 232906, 74673, 18656, 88714, 233209, 42409,
    24037, 205217, 41274, 53970, 366, 7444, 64078, 126841, 180218, 30305, 134932, 142120, 181449,
    26221, 68814, 83736, 108076, 315, 183944, 69298, 181495, 69062, 113159, 19838, 169501, 47895,
    1161, 172737, 128018, 74099, 35551, 134422, 253806, 33990, 7828, 226949, 18931, 180405, 71545,
    139798, 106207, 66204, 79139, 54207, 54312, 8397, 26446, 77111, 164809, 180449, 7863, 211337,
    75099, 96000, 43047, 27329, 8735, 220030, 27839, 64926, 45496, 27407, 26395, 85836, 180352,
    35598, 33966, 24541, 106513, 193998, 94848, 181100, 43975, 94656, 48304, 209783, 139825,
    27717, 237243, 169201, 228591, 169596, 206653, 80484, 981, 180350, 71142, 24564, 8121, 70800,
    85165, 163750, 9364, 2167, 136774, 184230, 133691, 156410, 77568, 58648, 190305, 89674, 1121,
    8405, 215469, 54487, 100703, 135272, 1304, 214318, 89195, 142454, 77182, 180433, 134517,
    140138, 25141, 55580, 194880, 74425, 152194, 101033, 2463, 37006, 48674, 216628, 28404,
    198461, 266372, 65664, 65685, 108465, 88999, 212642, 233345, 93027, 72588, 21830, 156992,
    99867, 93100, 3784, 226022, 247938, 136682, 102565, 155576, 4281, 90408, 47449, 73736, 1966,
    19509, 27303, 884, 119926, 189163, 100724, 200446, 135342, 218298, 268088, 85996, 65510,
    10678, 57696, 69352, 108287, 149376, 109631, 10136, 56078, 149416, 30834, 10207, 111289,
    169441, 34221, 190742, 48736, 212413, 189210, 203821, 197542, 79507, 11126, 102248, 58636,
    135954, 101709, 120541, 21777, 215175, 121010, 215196, 136061, 80151, 119407, 28720, 238602,
    133290, 140332, 96937, 173449, 28860, 114512, 57423, 133720, 212259, 169896, 31781, 169935,
    12684, 216788, 67052, 195665, 101879, 129295, 107016, 77791, 78535, 181331, 72822, 133860,
    136766, 72854, 122977, 281029, 234119, 261256, 204870, 137296, 235992, 271955, 272107, 218534,
    226811, 271827, 132191, 155733, 168695, 133436, 107122, 255012, 110238, 130143, 130442,
    116159, 130698, 275172, 199155, 147251, 252478, 130980, 254340, 39887, 236386, 287881, 186353,
    233494, 179071, 62132, 160832, 78294, 232489, 16925, 286066, 176006, 125192, 93538, 174584,
    105268, 222094, 23432, 148653, 105500, 125603, 166275, 267103, 83414, 63499, 255970, 180007]
private theorem eq57 : m56 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1) c57 =
  m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [47240, 32770, 23884, 176254, 76, 23935, 71523, 7598, 7617, 84614, 74843, 63868, 18747, 194010,
    54436, 87331, 45811, 100501, 26733, 33658, 88326, 24357, 42856, 27542, 36355, 87312, 244709,
    189838, 151910, 24393, 194829, 8500, 107805, 216547, 109595, 25172, 101651, 72551, 20837,
    189295, 3762, 68906, 106063, 43832, 183842, 47959, 71734, 142330, 112903, 204417, 205248,
    127092, 34256, 152213, 85916, 122634, 80136, 90060, 107908, 89589, 200866, 44755, 152142,
    87736, 149730, 26530, 65351, 237271, 58587, 42033, 178134, 279593, 282518, 118786, 39570,
    39654, 143485, 245221, 40055, 82841, 244666, 162977, 209193, 287249, 241941, 274508, 236836,
    287128, 118221]
private theorem eq58 : m57 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [42355, 105821, 23884, 176254, 76, 23935, 193384, 107761, 7617, 43124, 71523, 63868, 45811,
    31548, 100501, 24115, 8597, 257093, 94626, 244709, 209812, 205376, 25236, 87312, 33658,
    194831, 88326, 849, 7957, 8500, 189838, 109595, 189295, 28718, 107908, 87736, 211891, 24278,
    8177, 47959, 84993, 114170, 195570, 204417, 127092, 152213, 165386, 20001, 256057, 122634,
    80086, 24817, 132700, 89589, 194086, 177205, 226648, 149730, 119770, 237271, 157600, 252981,
    178134, 279593, 282518, 287895, 245221, 271699, 254000, 40349, 52816, 244666, 222834, 287128]
private theorem eq59 : m57 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 20 24 m59 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [32766, 214873, 105821, 23884, 180241, 107761, 7598, 78815, 23935, 180370, 160647, 183908,
    64153, 54432, 43934, 7617, 94626, 8071, 205376, 159850, 106325, 68906, 42856, 107710, 189838,
    127518, 145066, 106710, 216587, 136464, 49647, 27211, 220045, 71651, 1266, 92805, 1205, 8177,
    54825, 85001, 176802, 187570, 152213, 9232, 33020, 182866, 112254, 28718, 89589, 170055,
    226648, 22148, 214482, 94510, 154866, 160097, 28918, 180674, 42018, 279593, 282514, 245221,
    238143, 133583, 40349, 143762, 52816, 259513, 117889, 287128]
private theorem eq60 : m57 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [76152, 134925, 105821, 32770, 78815, 76, 176254, 64214, 7617, 210541, 54436, 35475, 29771,
    94626, 29688, 33658, 7598, 106325, 87312, 194831, 159850, 47959, 8071, 142330, 107805, 216547,
    109595, 56319, 72550, 170055, 94487, 154866, 160097, 18445, 100501, 106063, 43832, 42856,
    92805, 1205, 27542, 24393, 195467, 85001, 190476, 195570, 144425, 142189, 204417, 205248,
    9232, 180575, 101651, 34507, 216587, 101732, 189295, 2748, 89589, 2829, 200876, 106989,
    114661, 3762, 11585, 189919, 152142, 28918, 180674, 137454, 203905, 178134, 279593, 170721,
    130237, 118786, 185835, 138095, 162977, 209193, 278052, 241941, 259513, 236836, 127993,
    174781]
private theorem eq61 : m57 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [188526, 105821, 203621, 23884, 18380, 78344, 83672, 96069, 30270, 107761, 78815, 68814, 41274,
    210834, 232906, 181414, 188541, 53978, 29671, 193384, 47483, 43649, 42413, 83736, 113477,
    7617, 189639, 300, 64153, 160570, 19838, 160595, 45649, 43047, 214292, 69298, 54335, 54467,
    180370, 111238, 35551, 94626, 8814, 47895, 108246, 629, 84671, 43934, 159850, 26221, 69043,
    180405, 8397, 253806, 19152, 33599, 27717, 206423, 205376, 274493, 161330, 189838, 220045,
    215734, 27407, 100652, 188569, 71545, 139825, 118379, 118411, 183870, 131484, 36346, 188218,
    1266, 1364, 107710, 164809, 48244, 180449, 48304, 7957, 139951, 199255, 223089, 64809, 169201,
    127054, 169075, 18887, 1121, 1966, 71142, 181065, 79139, 8939, 85770, 113468, 68937, 71651,
    135301, 1304, 76803, 85165, 2167, 165497, 142523, 166142, 10805, 49647, 165311, 849, 66204,
    211891, 27707, 54825, 33939, 100724, 210575, 55353, 150264, 176702, 176802, 113855, 79483,
    106710, 111416, 21678, 21777, 12390, 136553, 30041, 136102, 102413, 89674, 155576, 21107,
    193984, 71916, 131805, 89195, 163750, 134517, 86160, 181570, 128610, 55233, 74425, 127094,
    172674, 109631, 140621, 131890, 56078, 131566, 149416, 30834, 210645, 175375, 216628, 34221,
    88960, 112887, 256057, 266372, 65664, 10285, 222179, 189210, 112254, 50020, 84811, 145199,
    11126, 37727, 30020, 45561, 193655, 11198, 66730, 102194, 198927, 58636, 57006, 58648, 215175,
    161698, 93027, 72560, 72584, 49727, 251133, 133184, 112365, 69994, 173449, 187633, 120106,
    157039, 226648, 189919, 58754, 28877, 38054, 3854, 184475, 84864, 37550, 119770, 78922,
    100944, 70800, 218298, 142454, 180433, 156635, 85996, 69683, 184209, 145028, 126713, 231228,
    127518, 111289, 9231, 188608, 231415, 37054, 167967, 107749, 34236, 49395, 197542, 92904,
    34507, 149598, 71208, 172764, 88204, 89312, 193574, 225813, 95106, 72449, 96456, 76500,
    181205, 11307, 101709, 187540, 28718, 102313, 102323, 21809, 238232, 184427, 206822, 133294,
    57172, 108685, 96937, 194086, 129270, 203868, 226537, 122423, 58371, 226034, 80198, 30059,
    44755, 57460, 12684, 216788, 22148, 129295, 85042, 214482, 102565, 80693, 12781, 3900, 212696,
    237271, 102639, 72854, 220715, 162358, 183230, 259772, 140996, 215575, 207414, 157600, 271955,
    97838, 287592, 281073, 276556, 237284, 130143, 123656, 201913, 282125, 130237, 5422, 103300,
    283983, 22776, 123883, 185604, 116159, 287895, 123987, 118889, 118911, 67790, 231977, 84393,
    116488, 259252, 23111, 147251, 272197, 226305, 269277, 213450, 82221, 186128, 278464, 287913,
    199699, 230314, 196745, 214688, 82468, 138201, 179028, 271699, 254340, 287614, 186353, 287925,
    133583, 179071, 202662, 247842, 251657, 16560, 251086, 234626, 68199, 249993, 148084, 16729,
    160832, 40349, 16925, 167520, 52816, 287940, 29471, 213910, 174584, 222834, 40579, 148616,
    279298, 203272, 161149, 287959, 287128, 182833, 287972, 219776, 43499, 87137, 149056, 286113,
    180153]
private theorem eq62 : m56 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [18330, 42355, 23935, 32784, 107636, 7322, 78, 31149, 142120, 63910, 47504, 64078, 205217,
    18600, 139718, 18656, 29652, 181449, 43124, 24115, 181495, 131388, 74843, 63936, 134932,
    204496, 169501, 139798, 45811, 205652, 127180, 88326, 127033, 85836, 8500, 126841, 47449,
    24541, 24278, 884, 27839, 76282, 108076, 981, 8597, 26395, 187502, 136774, 106207, 106513,
    1141, 26446, 106325, 94848, 176295, 9364, 194880, 119958, 48736, 20001, 190305, 3784, 136682,
    4281, 90408, 37586, 78780, 8405, 19509, 88572, 94656, 100703, 119926, 189163, 257093, 194831,
    184155, 144946, 133691, 149376, 206058, 49029, 165386, 28404, 198461, 25236, 195697, 184397,
    216587, 120541, 169725, 212465, 106936, 132700, 89589, 28860, 197694, 149730, 152381, 72822,
    136766, 254848, 235992, 168695, 287210, 110224, 14602, 130442, 171026, 130698, 265094, 138173,
    52052, 232131, 188059, 213683, 232489, 63145, 17522, 107529, 83414, 274069]
private theorem eq63 : m62 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [47231, 18331, 43513, 111618, 23935, 42355, 23977, 68828, 78, 47504, 31141, 105841, 108088,
    63936, 43124, 182292, 160551, 134904, 214246, 96004, 24932, 134932, 18825, 45811, 30793,
    29981, 8500, 106207, 187516, 9133, 30803, 7695, 176295, 76282, 136472, 1141, 26446, 88572,
    94848, 112147, 54584, 55123, 101020, 152194, 2402, 165386, 33349, 69587, 171446, 48037, 43689,
    74912, 184155, 183301, 169514, 9457, 111123, 176788, 155614, 109927, 84825, 28518, 129024,
    21718, 169725, 20171, 260109, 247729, 235617, 107016, 10575, 72822, 262125, 162309, 252981,
    254993, 287210, 230226, 73217, 61584, 82496, 104455, 287044, 249701, 217793, 158998, 213683]
private theorem eq64 : m62 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 20 24 m64 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [32766, 47223, 18331, 214873, 42346, 68828, 111618, 42355, 23977, 26132, 7322, 78, 31149, 18656,
    7444, 205652, 169501, 134932, 96004, 92805, 106325, 27839, 8379, 42856, 19673, 69257, 7681,
    43689, 94315, 2402, 24932, 126841, 64746, 26446, 19509, 211258, 136472, 89438, 169727, 33349,
    181633, 8405, 88572, 54487, 8177, 171446, 125829, 257093, 74912, 184155, 183301, 168431,
    122021, 111123, 108533, 108570, 203821, 200734, 84825, 232542, 216587, 184404, 20171, 11599,
    57433, 136682, 58463, 136766, 180674, 95413, 134109, 252981, 87871, 61586, 104207, 82496,
    196790, 32383, 104455, 259310, 159006, 213683, 63145, 163273]
private theorem eq65 : m62 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 20 24 m65 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [32766, 18330, 214873, 23935, 142120, 7322, 47352, 27286, 31149, 366, 88032, 18656, 204496,
    7598, 131388, 181449, 205652, 18445, 18600, 169501, 139798, 108076, 43124, 127180, 63936,
    27839, 71614, 209783, 183908, 18950, 96004, 120555, 8379, 8654, 19673, 33990, 181100, 77111,
    24564, 189163, 134422, 145066, 190305, 27211, 126841, 47449, 981, 42856, 106207, 8405, 26446,
    54487, 94656, 128732, 43689, 211533, 200446, 268088, 9364, 135786, 108570, 3268, 9232, 136472,
    11599, 94510, 140402, 92805, 24541, 106513, 19509, 24278, 884, 87412, 8177, 96023, 168488,
    8121, 100703, 119926, 135272, 100985, 184155, 65510, 111123, 10136, 108533, 198461, 25236,
    182866, 203821, 216587, 233345, 119407, 156992, 89589, 3784, 89684, 136682, 107016, 231575,
    4281, 90408, 72822, 133862, 136766, 11816, 251271, 235992, 134109, 87871, 232131, 287995,
    196790, 134737, 249701, 275411, 286066, 245407, 264873, 117889, 107531, 83414, 179954, 164583]
private theorem eq66 : m62 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [7277]
private theorem eq67 : m56 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [7277]
private theorem eq68 : m56 ||| fastAccum 6555 maskTab 15 pool (2, 1, 4) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (2,1,4) (7,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (2,1,4) (5,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (2,1,4) (3,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (2,1,4) (1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,4,-3) (1,0,1) R04.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,4,-1) (1,0,1) R04.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done43 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done59 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq59
    sp59
private theorem done60 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done57 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,4,3) (1,0,1) R04.union m56 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done64 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq64
    sp64
private theorem done65 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done62 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,4,1) (1,0,1) R04.union m56 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,4,1) (1,0,1) R04.union m56 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (2,1,4) (-3,4,3) (1,0,1) R04.union m56 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done56 : Certified 19 23 dirs19 dirs23 (2,1,4) (-1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 19 23 dirs19 dirs23 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 19 23 dirs19 dirs23 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo5.R04.PosY
