/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R07Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R07Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R07.NegZ
/-- Packed bitset 0 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask0 : Nat := sunMask% [
  "g115/bffffff7f7ff33f3ff73f3ffb7f3ffbff3ffbbfbfffffffffbfbfff7f7ff7ff3ff73f3ff33f3fffbf",
  "bffbfffffb3f3ffbbfbfbdbf9fffffff5f7f5f99ff9fffffff193f1f19ff3f113f1f577f5ff5bf1f333f3f",
  "ffffff7f7fff737f3f9bbf9fffffff333f3ff9bf9fbfff9fbfffbfffffffbfffdfbfffbfffffbfbfffffff",
  "ff9fffffdfffffbfbfffffbfffbfffffdg11/9fbfff9fbfffbfffff9g110/d9f9g14/33f3ffffffff91fff",
  "f9ff3ff11f1g15/1f5ff15f7ffddf9ff33f3ff99fbffbff9ff33f3ff99f9f9d9f9fffffff5d7f5f111f1f3",
  "3bf3f1d9f1fffffff111f1f5d7f5ffd9f9f131f1f315f7f753f1ffbbfffff9f9f9bff9f333fbff99fff9df",
  "fffbbffbf5d7f5fffffff333f3f999f9f3bff3ff11f1f555f5ffdff9f531f1f115f3fb55f3f733fff9d9ff",
  "f9bff9f3b3ffff99f9fdfffdfbbffbfff7f5ff11f1fb33f3f9f1f1fbbffff911f1fd55f5ff51f1f93ff1f9",
  "5ff3fb51f1ff33f3fdb9f9f9bff9fbf3f3ffbbfbfbd9f9fbbffbf5d7fff15ff9f333fbf1b3fbf19ffbf911",
  "fff555fdff51fdf131f9f99dffff55fdf733fbfff9f9f9bff9ffffffff99f9f9dg10/5dffff119fff33bff",
  "f199ffffdffffbbffff55dfffffffff139fff11dfff75dfff73bfffbf9fffffffff37g10/9dfffffbffbff",
  "dffdf999fbfbbffbf999fffffffff999f9fdddffffdbf9f9bdf9fdddfffbd9f9ffbffbf999f9f9bff9fbbb",
  "fbff99f9f9d9f9fbfffff5d7f5f151f1fffffff1d1f1f3fff3f373f3fdfdfdffd9f9fffffff9ddfbf373f3",
  "f77ff3fbd9f9f9fff9fbfbfbffd9fff9fbffffbffbf5f7f7f191f1f333f3f591fff5dg10/555f5ff51f1f5",
  "75f5f115f3fff5f1ffbbfbfbbffbfdfffdf337f7ff99f9f9dffdfbbffbfddff5f91ff1fb3ff3fddff5ff9f",
  "f3f91ff1ffffffff5ff1f97ff1fd1ff3ff7fffff3ff3f99ff9fffffbfbfff3ff9ff9f9fbf9fbfffbf7f7ff",
  "fdddfdfbbbfbf591f1fffffff111fff555f5ff5ff1f9b9f9f337f3f351f1ff33f3f999fbf9fff9f3f3f3ff",
  "bbfbf9d9fbfbbffbffd7fdf1f1f9f3b3fbf191f1f99ffbf111f1ff55f5ff55fff1f1f1f5f7f3f351f1f733",
  "f3f999fff9bffbf333f3ff99f9f9ddfffbbffbf5d7f5fffffff33ff3f1f5f9f1fffbf115f1ff75f5ffd5f1",
  "f1f5f5f135f7f355f5f737f3f99df9f9bff9fb37f3ff9ffbffdffdg13/55ff5f77ff7f5fff5f5dffff77ff",
  "7f55ff7ff5ff7f57ff5f75ff7f75ff7ff7ff7ffdffffdfffdfffff7fffffffbd9f9fbbffbf7d7f5f311f1f",
  "33bf3f391f1fb9ff3ff55f5ff55ffff51f3f333f9fbfdfff353g15/bbffbfbbffbff99f9fffff9fbbffbf5",
  "dffdf51ff9fffffff7ffffffbffbf11ff9f55ffdff5ff9f53ffff11ffbf35ff9f7fffbf99ff9fbbffff33f",
  "fbfffff9f9d9f9fbbffbf5dff5f331f3fbbbfbf191fff9dffbg14/55f5ff31fff515f3fbdbf9fffffff999",
  "fff9bff9ff33f3fffffffbf9f9fffffff7f7f5fffffffbfbfff3f1f1f3fff3f7f1fff7f5f5fff3f3f3f1f1",
  "f7f7f3f3f1f1f7f3f3fffdfdfbfffbfff3f3fff9f9f9fbfbfbbg10/bbbfbfbbbfbf9b9fbfdbffff9bbfffd",
  "fffffff9fbffb9fff9bdfbfbf9fbffbffbf9b9fbf9fffbfbbbfbfffffff"]

/-- Packed bitset 1 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask1 : Nat := sunMask% [
  "g127/7g11/b7ffffbfffffbg12/bg10/7ffffff7fffff7fffffbffffbfffffbfffffbbg328/dg17/7g17/9",
  "fffff1g23/3fffffdg11/9fffffbg11/bg112/ddg10/5dg10/7fffffdddfff7ffffff5g23/5g10/7fffffd",
  "dg18/dfffdfffffbg12/5g22/95ffffddfffff7ffffb7fffffdfffff5fffff7ffffdg11/bg11/bdbffffff",
  "fff5fffff3dffff3fffff3f3fff3bffff9b7fff5dfffffd7fffbbfffff9ffffff7fff7f7fffffbg16/9bff",
  "ffdg10/5dffff75ffff3fffff5ddfffffffffbbffff75g10/3bfffff1dfff75ffff77ffffbg11/37g17/bg",
  "10/bdfffffbffff999g11/dfffdddfffffffffbbfffffddfffbffffffbffff9dfffffbffffbbg16/bfffff",
  "ddfffff5g10/9fffff7fffff37ffffdffffffdg11/dfffff7ffff77ffffbg18/dffffdffffffbffff5f7ff",
  "f3g11/591g16/dffffffbfff7ffffff9dg10/bg16/3bfffff9dg10/bfffffdfffffdfffffbfffffdfffff9",
  "fffff1g11/5g11/1g11/7fffff9g22/bfffffbfffff7g11/bg17/3fffff7g23/7g23/3g126/bg16/3bffff",
  "ff7fff9g12/7fffffdffff3ffffff37fff757ffff37fffddg10/b3fffff9g22/7fffff7fffff5ffffffdg2",
  "2/7ffffffdfffffdg11/dg41/7ffff7fffff7ffffffbfffff7g11/7ffff77g11/7g23/bg118/9d9fffbbff",
  "fffdffff37ffffbbffff1d9fff9dg17/5fffff3bffff3ffffbdg10/99fffffbg18/dfffffffff7f7g21/3g",
  "13/dfffff7g11/7fff3f7fffff7g23/dfffbfbg15/bfffffbbg11/bffffbbg28/bffffffbffffbbbffffff",
  "fffbbg10/"]

/-- Packed bitset 2 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask2 : Nat := sunMask% [
  "g127/7g11/b7g10/bg12/bg23/7g10/bfffffbffffffbg346/7g17/dg53/bg136/5g11/7g11/7ffffff7g2",
  "3/7g16/dg19/dg22/7g23/5g11/7fffff7fffffdfffff5fffff7g28/bdbfffffffff5fffff3dffff3fffff",
  "3f3fffffffff9f7fff7ffffffdffffbg17/7f7fffffbg17/bg22/7ffffbg17/bbfffff7g10/bffffff3fff",
  "ff7fffff7ffffbg11/b7g35/bffff999g11/dffffddfffffffffbffffffddg15/9g11/bbg118/dffffffbg",
  "22/599g16/dffffffbg39/3bfffff9g11/bg11/dg17/9g17/5g23/7fffffbg22/bfffffbfffff7g11/bg23",
  "/7g23/7g23/3g126/bg16/3bffffff7fff9g12/7g10/3ffffff3ffff75ffffff7fffdg18/9g22/7fffff7f",
  "ffff5ffffffdg29/dfffffdg53/7ffff7fffff7ffffffbg17/7ffff77g11/7g23/bg118/9dbfffbbfffffd",
  "ffff37ffffbbffff1f9g28/3bffff3ffffbdg10/9bfffffbg18/dfffffffff7f7g21/bg13/dg17/7g11/7g",
  "27/bfbg15/bg24/bg28/bg11/bbbfffffffffbbg10/"]

/-- Packed bitset 3 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask3 : Nat := sunMask% [
  "g127/7g23/bg36/7fffffbffffbfffffbffffffbg328/dg17/7g17/9g47/9g142/5g11/7g11/7ffffff7g2",
  "3/7g16/dg19/dfffdfffffbg12/7g23/5g11/7ffffb7fffffdfffffdfffff7ffffdg11/bg12/dg10/dffff",
  "ffdffffbfffffbfbfffffffffbbg11/dffffbbfffffbg36/bg22/7ffffbg17/bbfffff7g10/bffffff3g11",
  "/7ffffbg11/b7g35/bffff999g11/dffffddg16/ddg28/bg16/bfffffddg22/7g18/dg11/dg10/77ffffbg",
  "23/dffffffbffff5g17/599g16/dg10/7g35/3bfffff9dg10/bg29/9g41/7fffff9g22/bfffffbfffff7g1",
  "1/bg23/7g47/3g126/bg16/3bffffff7fff9g12/7g10/3ffffff3g11/7ffffddg10/b3fffff9g34/5fffff",
  "fdg29/dfffffdg11/dg41/7ffff7fffff7ffffffbfffff7g11/7ffff77g154/9f9fffbg17/bfffff1f9g39",
  "/bg11/9g35/7f7g21/3g13/dg17/7g11/7g27/bfbg21/bg12/bffffbbg28/bg11/bbg10/bg11/"]

/-- Packed bitset 4 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask4 : Nat := sunMask% [
  "g127/3fffff7fffffb7g10/bg12/bg10/7g11/37fffffbffffbfffffb3fffffffffbdg10/7ffffff9g10/3",
  "97fff7fffffbb7fff777ffff5bfff33g22/bfbfffffffff7f7ffff9g221/dg17/3g17/9fffff1g23/1ffff",
  "fdfffff3fffff9fffffbfffff3fffffbg16/5d7fff73fffff3ffff3d9fffffffff915fff5d7fffffffff33",
  "9fff317fffffbffffbffffffbffffbffff7ffffff99fff9fffffbbffff5g11/3fffffdfdfff3bfffff3dg1",
  "5/7fffff13g10/73ffff9fbffffbg12/9fffffffffbbffffff7ffff3ffffb3ffffdf1g10/15fffd55ffff7",
  "3fffb3ffff9dg11/37fffdffffffbffffffbffffbbffffdffffbfffffddffffddffffbfffff9fbfffbbfff",
  "fbbffffdddffffd9fffbb9g10/dfffffbg11/bg11/99g22/3fffff3g17/bfffff7g17/3g11/3g17/7g10/b",
  "ffffffbg22/999fffffffff99dfffdddfffffffffbbdfffdddfffbdbffffbffffbg12/bbg11/bfffbfffff",
  "5d7g15/1d3fff3ffffff77fffdffffffdbfffffffff9dffffffbfff77ffffbdbg11/bffffdg113/dfffffb",
  "fffffdfffffbfffff3fffffdfffff9fffff5g23/1g11/7fffff9g17/dffffbfffffbfffff7g11/bfffff7g",
  "11/bfffff7g17/3fffffbg36/dfffffbfffffdffffdfffff3bfffffddfff99ffffb5dffff5dfffffdfff3f",
  "9fff7ffffffdbfff77ffff99bffffbffff73bffffbbffffdg22/77ffff7f7fff7g12/75ffffd5fff7fdfff",
  "777g10/7fffffdg11/77g27/55g16/ddfffff7ffff7ffffffdffff77fffff5fffffdfffff7fffffdg23/db",
  "g16/1ffff73ffff791ffffbfffff55ffff55ffff5ffff77g11/dbg16/bg22/bbg11/3g17/bg17/7fffff3f",
  "fffb3ffffbg11/bbfffffbfffff3g16/bg11/7fffffbg11/9g25/dfff5f5fffbfbfffffffff9fbg11/3g21",
  "/7f7g21/7fffffff5fff7f5g23/bfffff7g17/bfffff9fff9fbfffbbg11/bffffbbffffdfdfffdbffff9bf",
  "fffdfffffff9ffffb9fffffdfffbfbfffffffffbbg12/bfffffffff"]

/-- Packed bitset 5 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask5 : Nat := sunMask% [
  "g127/7g23/bg36/7fffffbffffbfffffbg11/dg29/9g23/dfffffbg24/bg16/9g221/dg17/7g17/9g41/bf",
  "ffff9g11/3g130/5g11/7fffffdfdfff7ffffff7g23/7g36/dfffffffffbg12/7g23/5g11/7ffffb7fffff",
  "dg11/7g40/dg19/bg10/bg11/ddffffbbg10/dg29/99g22/7fffffbg17/bfffff7g17/3g11/3g17/7g17/b",
  "g34/dddfffdddg16/ddg10/bg17/bg16/bfffff5dg34/dffffffdg11/dg10/77ffffbg138/bfffffdg23/9",
  "fffff7g35/7fffff9g22/bg11/7g11/bg17/bfffff7g23/bg167/7fffffff7fff7g12/7fffffdffff7ffff",
  "ff7g11/7fffffdg11/7g47/dg10/7ffffffdffff7ffffffdg17/dg23/dg17/7ffff7fffff79fffffbfffff",
  "5g11/5ffff77g11/dg148/bg17/bg11/9g31/5fffbfbfffffffff9g35/7f7g21/7g11/7fdg23/bfffff7g2",
  "3/dfffbfbg21/bbg11/bffffbbg28/bfbfffffffffbbg22/"]

/-- Packed bitset 6 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask6 : Nat := sunMask% [
  "g188/7g57/bg25/bfffbg23/bfbg256/7g47/bg11/bfffffbg11/3g22/dg12/7ffff7g29/7fffff77g28/7",
  "g11/bfffffbbffffdg11/3fffffdfdfff7ffffff3dg15/7fffff13g16/bfbffffbg12/9g10/bg11/7ffffb",
  "3ffffdf1g10/75g10/77fffbbffffdg12/37g10/bg11/bbg33/dfbg10/bg17/b9g40/b9g22/7fffffbg17/",
  "bfffff7g17/3g11/7g17/7g10/bffffffbg64/bffffffbg17/bg16/bfffffdg53/9g11/77ffffbg156/7g5",
  "3/7fffffbg137/bg16/3bffffffdg10/7dffff7dfffffdfff3f9fff7g11/77ffffbfbffffbg40/77ffffff",
  "7fff7g12/7ffffff7fff7g18/7g17/7g29/7g16/dffffff7g16/7ffffff7g11/7g52/73ffff7bg11/7g16/",
  "7g53/bbg47/7fffffbg10/bg11/bbg11/3g16/bg17/bg11/dg29/7fdg15/dfbg35/7g21/7g13/dg53/9fff",
  "bg23/bbg16/bbg28/bg11/bbg22/"]

/-- Packed bitset 7 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask7 : Nat := sunMask% [
  "9faff81ffff41f0ff01f8ff03f0ff01ffff11f1fff9fdffaff4ff05f4ff43f0fffff0ff07ffff01f0ff01f",
  "0ff01ffff05f1ff0ff9ff1bfebfa3f6272bfeaba3fe2327f66f63ffab33f6f32bf6332fff232bfefba7f66",
  "76ff62f37ff2b23f7337bff3333ffa3f7f6f72ffe2339fa9f85f41101f01121ff1103f11109ff9995f0ff0",
  "df4756ff45741f0fd03f1114ff45747f05101f01505f01f11ffff05ff110ffffffffb9b9ffffff9f98981f",
  "801f3f001f1ff0119f8f989fedfaff6232ffffff7f001fff8cb8ffffffff31911f80101ff0105f0110ffc4",
  "55bfabfa1f40f07f22ff1f80f07f66fc3ff0f11f0ff0bf63f2ffccfc1f0ff03f11f5ff80f0ff00f05f44f5",
  "9f02f01ff0f85f45f4ff80f19fb9b99fcf981ffa1f1f883a3f0f181ff9f9ffffff9f493ag12/3f2a3eff08",
  "3d7f08f81f4c183faa3a1ff818ff0918ffc8199fa9bf1f48121f0818ffffff3f08101fff115fcf549f4912",
  "ff4812df8f983f0834ff39317f2a729fc8985f08101ff8105ff910fff8119fbdb91ff4145fcf541f84f0ff",
  "ffff9ffdd93faff4bfdd12fff6301f8f907ff555ff8430ffb51f1f86383fa510fff610ffffffffd455ffff",
  "ff9f4014ffffff9f8034bf0f169ff015bf2f369f4116ff4094ff6fb7fff014ff8034fff014ff0f14df0014",
  "fff094ff0114ff8415ffffffff5191ff3090ffb2b2ff1f98fff091ff1f9ffff193ff72b2ff5fd4ff9f9cff",
  "54f4ff1090ff1490fffffffff094ff1590ff90939fa9b81f5030ffffff1f88303f00305ff031ff0f7c9fc9",
  "32ff40301f0fb83f1f74fff030ff04311f80f01f80301ff0305f01f0ff803fbfbfba3f6f323f273f3fa67f",
  "ffffff3ff63bbfafbabf6732ff66763f2ff2bfafbeff77337f26b23f2632fff6f23ff6f2ffafbaffa6379f",
  "adb81f61101f0110ffffffbfffb89ff311ffffffff4556ffc1101f0fd03f0314ff8130ff01f03ff3329fc9",
  "9f3ff1105f0110ff9911g108/9fa9b81f64f01f2f901fa1903f20911ff0d11f2f909fe99bff6f985f2f9ff",
  "f64d4ff22bf7f20b09f21903f6fb21ff0b0ffffffffe4f5g111/9b89fc0909fcad8ffffff3fc034fff1111",
  "fff109fcf1afff0101f9f903f8014ffc5747fc4f41fa0181f80101ff0f05f81ffffffffdfedff5f445fdf5",
  "55fffffff7fff5ffff77fdf5f5fff67ffff445f5f5fdf7f44dfff767f7f445f5fc45f5f445f5ff55f7f6f7",
  "fffffff9fa9f89fc8f8ffffff1f80f03f80f81ff0f19f8ff8bf63f6ff51f11f0ff13f02f4ff1ff17f00f01",
  "f80f03f2ff21ff1g10/88f1fff9bc1ff111fffffffff11f3ff1101ff1f11fff109ff192fff1309fff983ff",
  "594fff3307ff3101ff1101fff101ff111dffb3afff9999ffdb81ff4581ff498ffffff3fff199ff6791fff1",
  "89ff51afff4581fffdf3ff51dfff4387ff418fff4181ff4587fff7e5ff51ffff4199fa9ba1f4112ffdf561",
  "f8a13bf809fffffff1f0f139f4112g20/0032ffaa9a1f003f1f00125ff65e5f011aff80f39fe9b81f40903",
  "f62761ff01f3f44109ff8995f5f119f51f3ff40f03f6fb2bf4834ffc8b8ff4010ffffff1f40109ff8985ff",
  "f10ffc2119fa9b81fc0105fc6543fa2323fa3321ff0191f8f109ff152ffd0f05f8f903f8014ff80307f809",
  "05fc45f1f90945ff45c5f81f0ff80f9"]

/-- Packed bitset 8 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask8 : Nat := sunMask% [
  "9faff81ffff41f0ff01f8ff03f0ff01ffff11f1fff9fdffaff4ff05f4ff43f0fffff0ff07ffff01f0ff01f",
  "0ff01ffff05f1ff0ff9ff1bfebba3f6232bfeaba3fe2327f66f63ff2333f6f32bf6332fff232bfefba7f66",
  "76ff62f37ff2323f73373f73333ff23f7f6f32ffe2339fa9b81f41101f01121ff1103f11109ff9991f0ff0",
  "df4756ff45741f0f903f1114ff45747f01101f01101f01f11ffff05ff110ffffffffb9b9ffffff9f98981f",
  "801f3f001f1ff0119f8f989fe9faff6232ffffff3f001fff88b8ffffffff31111f00101ff0105f0110ffc4",
  "55bfabfa1f40f03f22ff1f80f07f66f43ff0f11f0ff0bf63f2ffccfc1f0ff03f11f5ff00f07f00f05f44f5",
  "1f02f01ff0f05f45f4ff80f19fb9b99fcf981ffa1f1f883a3f0f181ff9f9ffffff9f493ag12/3f2a3eff08",
  "3d7f08f81f08183f2a3a1ff818ff0918ff88199fa9bf1f48121f0810ffffff3f08101fff115f4f549f4912",
  "ff48129f8f983f0834ff39317f2a329f88981f08101ff8105ff910fff8119fbdb91ff4145fcf541f84f0ff",
  "ffff9ffd993faff4bfd512fff6301f8f907ff555ff84307fb51f1f86303fa510fff610ffffffffd455ffff",
  "ff9f4014ffffff9f8034bf0f169ff015bf2f369f4116ff4014bf2fb7fff014ff0034fff014ff0f149f0014",
  "fff014ff0114ff8015ffffffff5191ff3090ffb2b2ff1f90fff091ff1f9ffff193ff72b2ff5fd4ff9f9cff",
  "54f4ff1090ff1090fffffffff094ff1190ff90939fa9b81f5030ffffff1f80303f00301ff031ff0f349f41",
  "32ff40301f0fb03f1f34fff030ff00311f00f01f00301ff0305f01f0ff803fbfbfba3f6f323f273f3fa63f",
  "ffffff3ff633bfafbabf6732ff66763f2fb2bfafbeff37337f26323f2632fff6f23ff6f2ffafbaffa6379f",
  "a9b81f61101f0110ffffffbfffb81ff311ffffffff4556ff41101f0f903f0314ff01307f01f03ff3329f89",
  "9f3ff1105f0110ff9111g108/9fa9b81f60f01f2f901fa1903f20911ff0911f2f909fe99bff6f901f2f9ff",
  "f64d4ff22bf7f20b01f21903f2fb21ff0b0ffffffffe4f5g111/9b81fc0109f8a98ffffff3f8034fff1111",
  "fff109fcf12fff0101f9f903f8014ffc5747fc4f41fa0101f80101ff0f05f81ffffffffdfedff5f445f5f5",
  "55fffffff7fff5ffff77f5f5f5fff67ffff445f5f5fdf7f445fff767f7f445f5f445f5f445f5ff55f7f677",
  "fffffff9fa9f89fc8f8ffffff1f80f03f00f01ff0f19f8ff8bf63f6ff51f11f0ff13f02f4ff1ff17f00f01",
  "f00f03f2ff21ff1g10/80f1fff9bc1ff111fffffffff11f3ff1101ff1f11fff109ff112fff1309fff983ff",
  "114fff3307ff3101ff1101fff101ff1115ff332fff9999ffdb81ff4181ff418ffffff3fff191ff6391fff1",
  "89ff51afff4181fff9f3ff51dfff4387ff418fff4181ff4187fff7e5ff51ffff4199fa9ba1f4112ff5f561",
  "f82133f001fffffff1f0f139f4112g20/0032ffaa9a1f003f1f00125ff6565f0112ff80f39fe9b81f40103",
  "f62361ff01f3f40109ff8991f5f119f51f3ff40f03f6fb23f4034ffc8b8ff4010ffffff1f40109ff8985ff",
  "f10ffc2119fa9b81fc0105fc6543fa2323fa3321ff0111f8f109ff112ffd0f01f8f903f8014ff80307f801",
  "05fc45f1f90145ff4545f81f0ff80f1"]

/-- Packed bitset 9 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask9 : Nat := sunMask% [
  "9fbff9fffff5ffffff1ffff13ffff35ffffd5f7fff9fffffff7ff95f7ff5g11/dfffff97f3ff3bfbffd9ff",
  "ff95ffff5ffbff9fffbff7f73f3fffbfffff3f37ff7f77ffbf3ff7ff7ff7ffffff3f3fffffbfff7fffffff",
  "bfffffb7f7ffffffbfffffbff7f7ff7ffffff9fb9fdffffff9fb1ff1ff1f13ffbf39ffff9dfdffddf5ffff",
  "fddff1f1ff93ff1g20/dfb9fd9ffff95ff1f3g222/dffbf9ffffffdffbff5g23/dg17/7g10/dfffff97fff",
  "fbfffbffdffff9fff9f9fffffbbfb9ff3f5bf39f39g11/bf33ffff17ffff7bf7fffff59ffff9ff93f99fff",
  "ffff9fffffbfffbfbdfb9fd9ff9fd5ff9f3fff9f99fbdfffff7ffdg17/dffdff7fffffffdfffffffff1fff",
  "ff7ff5ffffdfffffffff7fb7ffbfbdg16/ddg10/53g11/3ffbfffffdg13/5g11/7g23/3g12/bffff9bffff",
  "9g12/bf9fff9fffffbfbfffffbfff9f9g23/dffbg17/bffbfffffffffbg10/b9fbffbbf9ff73fbg11/1fff",
  "3fbfffff3ff5ffdffffffff7ffffffff9ff9g14/9fff7f7ffbbfdfffbf9ff1bf1fffbfffffffbffffffffb",
  "g47/bffffffffbfffffbffbffbg14/bg12/dfbff73f1fff9g17/3f3ffffffff7ffffffff1fffff9fff7fff",
  "ffff9fffff9fff3f3fffbg17/9f9g108/9ff9ff3ff7ff9fffff3ff3ffffffff5ff5ff7fffff9g11/5fffff",
  "fff7g17/7ffbfffffbff9g11/dg113/9fffffbffbffbffffffff3ffbfffffbff7fffffbfdffffff9ffffdf",
  "ff7fddg14/7fbbffbfb9ffbfffff7fd9g11/dffff5fffff75ffffffff7ffffffff7ffffdfffff7fffff55f",
  "f7f5fff7fddg14/7ffffffffdfffffdffff7fffffffffdffffdfffffdffffff5ff5fdfffffffff5fddffff",
  "dfffffffff7ff7ffffd7ff7g14/7ff7ffffffffdffdg11/dfdfff9fd3ff3f1g12/bff3f3fffff15ffff5df",
  "fffffff9f99ffff93ff5fffffff9fffff9ffffffdffffdbff9fddffbfbfff9f9fffffb3ffffbbg11/3ffff",
  "bbff7fb7g14/7fb3fffff3ff7fffffffbfffffbffffffbg11/7ff7g14/bfdbffffffff3ffff3bffbffffff",
  "ff7f5ff7ff5g26/bfffffbffbbffffb9ffffffff7f33fbffffffbffbfbff5bf3bf73ff5ff7ff3ff7ff9ff9",
  "f95f5ff59f5ffffff1f93ffff3g11/bfffff9ffffffdffdfd9ff9f9dffff9ffdff99fb9ffbffbf9dfffffb",
  "ffbfbbffbfbg12/9fffffffd9f9df9ff9bf99ffffdff9fffffbffffffbff9ffffffffdf9df9ffffff"]

/-- Packed bitset 10 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask10 : Nat := sunMask% [
  "g132/7fffff7fffffff7fffff7g33/7f7g15/7f7g27/7fffff7g19/7g15/7g35/7g349/7g15/7g13/7ffff",
  "f7g45/7g41/dfffff7fffffffdfffffffffdfffff7fffffffdfffffffff7g73/7g11/7g23/7g395/7g411/",
  "7g19/dg11/dg75/7g13/dfffff7fffff5fffff5fff7g17/7g19/7g27/dg17/dg17/7fffff7g301/dg59/7g",
  "47/dfffffdg117/dfdg11/dg39/"]

/-- Packed bitset 11 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask11 : Nat := sunMask% [
  "g23/7ffffff5fffff5f7g11/7fff5f7ff7g30/dg38/7f7g27/7f7g24/7f7g30/dg17/df5g17/dff7ffffff",
  "dg43/dg233/dg65/dfffffdg66/7ffff7ff7g66/dg26/dffdff7fffffffdfffffffff5g13/dfffffffff7f",
  "f7g70/7g11/7g23/7g86/dg45/dfffffffdg17/dg14/dffdg39/7fffffffdfffffdffdg152/7ffffffff7g",
  "192/7ffffffffdffdg47/7g23/dg146/7fffffffdg11/dg21/7g37/dfffff7g18/7ffffdfffff7fffff55f",
  "fff5g21/7g14/dg50/dg14/7ff7g23/7ff7ffffffffdffdg11/dfffffdfdg45/dfdg17/dfffffdg15/dfdf",
  "ffffffffdfdg116/dg35/7g71/dg24/dg10/dg32/dg15/dfdg11/dfffdfffffffdg41/dg54/"]

/-- Packed bitset 12 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask12 : Nat := sunMask% [
  "g146/7g41/7g27/bg29/bg29/bg377/bfffffdg37/7fffffffff3fdg23/bfff9fffff5g11/bg11/dg17/df",
  "ffff7fffffffdfffffffff9fffff7fffffffdg15/bfbg17/dg33/dg13/5g11/7g23/7g23/9g107/bg263/7",
  "g423/7fffffffdg11/dfff7fdg15/7fffffbfbfffbfffff7g55/7fffff7fffff7fff7g17/7g107/7g89/7g",
  "53/bg47/3fffff7g23/bg11/7g17/bg31/dg47/bg35/7g15/9fffff5f5g45/dfffffdg13/dg45/bg13/bg2",
  "7/bg23/"]

/-- Packed bitset 13 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask13 : Nat := sunMask% [
  "g116/7ff3fffbfffff3f3g27/3f3fffffffff7g13/b7f7ffffffbffffffff7ffff7g20/b1fffff3f3g11/b",
  "ffdfffff5fffffddffff5ffffff5g260/dg11/dffbg61/b7ffffffffbg13/bfffffbbfffffff5ff3df7g21",
  "/7ffff7g14/9ffb7g25/bfff9fffff5ffff3fffffbbg11/dg17/dffdff7fffffffdfffffffff1fffff7ff5",
  "ffffdfffffffff7fffffbfbg17/ddg10/7g12/3g22/7g11/7g23/3g12/bfffffbffffbg18/9fffffbfbfff",
  "ffffff9fbg57/bg11/dfbffffffff7g14/bg11/7ff7g11/7g26/bfffffffffbfffffbfffffbf3g20/bg101",
  "/7ff3g23/3ffffffff7ffffffffbfffffbg17/bg29/bg108/9g20/3g11/7ffffffffbg11/dffffffff7g29",
  "/9g11/dg146/7fffffffdg11/dfff7g17/7g17/7g19/7g24/7g10/7fffff75ff7f7fff7ffdg14/7g14/dg1",
  "4/dg50/7g26/7g26/dg37/3g23/b7ff5g13/bffffffdffffffffdffdffffffffdfbg116/dg27/7f5ff7g44",
  "/bg21/bfffffffdffbbf7g15/9ffffb7f7ff7bf7fffffffff3ffff3g24/dfffffdffdg10/dffbg108/"]

/-- Packed bitset 14 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask14 : Nat := sunMask% [
  "ffbfffffffffbf3ff71g11/5fffffff7fffbfdfffff5ff75f7ff7ffffffff7fff7ffff7ffffffff9fffdff",
  "fff7f1ff7ffffffbffbffff7ff7fffbfe3ff2f7g18/bffffffff2f6g14/7bf77ffff73f73ffbffbfffffff",
  "f7f7ff7ffffffffbffcffdffdff9ffffffff5g14/dffcff7ff6ffdff4g20/1g11/1ff5fffffcg125/effdf",
  "fdfff2ff9ff2f5g12/dfdffffffffeffdcfeff9ffcffffffffd8f5ff9ff5dff4ff9f96f49ffffcdfd5feg1",
  "4/dffdbffbff3ffag46/5efd7f5ffd7f5cff3fbafeffffffff19fefffcfdg108/bffdffffffffdfdfff1g1",
  "1/dffdff7fffffbfdfffffffff5g13/dcffffbfff1ff6ffbff7g28/7fffffffffbffbg22/7g11/7g23/3ff",
  "fffbffefff3fefff3feg14/dffffff1f5fff2g11/0ffff5ffffffff7ffffffff5ff4g14/5ffffff4g11/0f",
  "cffdffffffdfffffbfcff7ff7g23/7ff5ffcffdff6ff72f7ff7ffcfffffffffaf5ff1ff7ffdffffffaf4ff",
  "fafcff1bf6fffeg10/7fffff37ff7ff6g19/eg12/7f3ff7ffffffff7ff77f3ff7g15/6feffbffeg11/eff7",
  "ff7fffffeg17/7ffffffff7ff6ffffffff7ff6g11/7ff7ff7g23/6g114/9ffffdfffffddffff5fff3f7fff",
  "fff9ff0f7fffff5bg10/ddg14/afffffff59ff1ffbfffff9ff0fdfffffffffcfdg113/dg11/dg18/7ffff5",
  "ffdffffffff5ffdff5ffffffffdff57ffff57fffff7fdff5ffffff7fdg12/dffff7fffff55g17/7ffff5ff",
  "fff7fffff54ffff5g17/dfffffd5fffff6fffff5ffff7fffffffff9fbfffffdg33/bf7fffff73ffff1g11/",
  "7fffff1fff1f90ff7f3g18/cfffffdfcg29/77g10/6fff9fc9ffffefffffffffbf57ffff53ff3ff1ffff4b",
  "ff9fdfffffffffdfdg116/dfffffdffe3g17/7f7ff7g26/7fffffbfffbfffff7f1ff6fffffe7f3ffefffff",
  "fbffffeffdffdbffefe9ffeffffffff9g11/bfdfffffffffbffffeffffffffdffdffdffdffffffbffffedf",
  "fcfcg11/ddffffcfffff5dffff4g18/5ffff5bffffefffff5fffffeg12/7ffff55fffff1ffff6dffffcg12",
  "/"]

/-- Packed bitset 15 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask15 : Nat := sunMask% [
  "g30/5fffffff7g15/5f7ff7g12/7ffff7g12/dg130/dg17/dg17/dff7g44/dfffffdg128/dffdffffffdff",
  "ffdg12/dfdg17/dffdffffffffdffdffffffdff5ffdffffddffffdffdg228/dg26/dffdff7fffffffdffff",
  "fffff5g13/dfffffffff5ff7g34/7g35/7g11/7g36/7g73/dg21/dg23/dfffffffdg29/7ffdffdfffff7g2",
  "9/7ffdffffffffdfffffdffdg23/7g39/7f7ff7g17/7g38/7ff7g23/7ffffffff7ff7ffffffff7ff7g17/7",
  "g168/dffdg43/7dffdg23/dg146/7fffffffdg11/dg11/dfff7fffff7g19/dg23/7g18/7ffff5fffff7g11",
  "/5g36/5g70/7g24/5g23/dfffffdfdg30/7g10/7g23/d7ffff5ffffffdffffdfffdfdfffffffffdfdg116/",
  "dg27/7f7ff7g84/dg11/dg13/dg23/dg21/dffdg19/dfffff7g60/7ffff55g29/"]

/-- Packed bitset 16 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask16 : Nat := sunMask% [
  "g17/7g12/7g11/bg11/7ffff7g203/7g245/7fff7g98/7fffff7g179/bg35/3ff7ffbg116/3g31/7g15/bg",
  "13/7g11/7g21/7g11/7g176/7ffff7g17/7g15/7g49/7g11/7g11/7g17/7g155/7g24/bg34/7bffbffbfff",
  "ffbffbg194/7fffff7g122/7g56/bg38/3g73/7g24/7ffff73ff7ffbfffffbg166/7g36/bg59/bg11/bg11",
  "/bg29/bg65/bg29/7ffff7ffffffbg23/"]

/-- Packed bitset 17 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask17 : Nat := sunMask% [
  "g108/bffbffff7ffffffbfffffbg20/bffffffff3f7g14/7ff7ffffffbf7fffbffbffffffff7f7ff7fffff",
  "fffbffeffdfffff9g23/dffeff7fffffdff6g41/eg128/dffffff7g20/dfdg11/ddffff9g11/dff7g12/bf",
  "bfff9fffffdfd5g29/bg46/5fff7fffff7f5g135/bffdffffffffdfdg15/dffdg10/dfffffffff5g13/dff",
  "fffffff3fffffbg31/7g12/bg22/7g35/3g12/bfffffbg16/dffffff9fffffag11/9ffffdg54/ag11/dfff",
  "ffbffff7g29/5g11/72ffff7g23/dffffffbfffffaffff1bfffffeg10/7fffff37g25/eg12/7f3g11/7ff7",
  "7g25/bg14/eff7g26/7ffffffff7g11/7ffeg17/7g138/9g20/bffffffff9ff4ffffffffbg35/9fffffbff",
  "ffffff8g11/cg146/7fffffffdg11/dg11/dfff7fffff7g17/7fdg12/dffff7fffff75g17/7ffff7fffff7",
  "fffff75ffff7g36/dg14/dfffffffdg41/77ffff5g11/7fffffffff5g26/dfffffdfeg29/77g14/dfebfff",
  "feg17/7bg14/dg11/dg118/dfffffdg21/7f7ff7g36/bfffffffbffffffffe7f3fffffffffbfffffffdfff",
  "bg17/9g11/bg11/bg13/dg21/dffdg14/dffffeffffffdg23/5ffff7bg10/7fffffeg12/7ffff7dfffffbg",
  "23/"]

/-- Packed bitset 18 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask18 : Nat := sunMask% [
  "g224/dg29/dffeff7g41/3ff7g134/dg29/dg12/effff9ffeffffffffdff7fffff7ffffffff97f7fffffff",
  "ff7g16/dfffbg59/7g157/dg29/dfffffffff7g13/dg18/7g28/7g35/7g41/bffffff3g22/dffffffff7g1",
  "5/affff5g54/2feg15/bffff7g29/7ffefffffffff6ffff7ffeg27/bfffffafefffffffffeg56/7f3g11/7",
  "ff77g25/bg26/eg17/7ffffffff7g11/7ff6g17/7g23/7g147/bffffffffbg41/bffffffff2g11/eg146/7",
  "fffffffdg11/dg11/dfff7g11/7fdfffffffff7g62/7g35/7fffff7g56/bfffffff7fffff1g11/7g15/7f3",
  "g18/eg38/7g17/bffffeg11/77ffff7ffffffbffff7g134/dfffffdg53/7g15/7g10/e7f3g17/dfffbg17/",
  "bg11/bg11/bg13/dg15/bg40/7g23/7bg29/7ffff7ffffff3g23/"]

/-- Packed bitset 19 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask19 : Nat := sunMask% [
  "b7bf73fb3f33913ffffffffbffff77d9bfbf55ff57913f53133f1313bf3711ff13913f139fbf9bg13/13f1",
  "b11ff5399bfbffffffff91937f15917fffffff7ff77f11933f53913f99fdbf1ff93f99f9ff9dd13f13b13f",
  "d999bf77f77fffffff1391ff9f91fff995ffdfddff9999bfb999fff999bfbfbbbf9d9bbf9b99bf99fdbf99",
  "f9ff99f9ff9fddbf9fb9ffdddg15/9999bfdfddff9f9bf9f9d333fbb335fdd57ff9913fffb331f9bb3ffbd",
  "9b9fb9531f9f131f9ff71f9d131f9b1f9f999ffffff7ffffffff991b1ffd333f9b1g110/5f973fffffff3f",
  "f7ff7f95ff7ff7ffff973f1f953f1ff53f1ff53f1fff7f3ff73fffffffffbfbffff77fffffff5ff5ff1f9f",
  "3fffd57ffffff5d5df755fdf7f75df777fff7ddfdff557df7d55df77f7ff755dff755ddf7555ff7ddddff7",
  "77g10/5ddff5ffdf7fdddffb799f31b9913139997ff99f33bfb339b99bb33bb33939973g12/13fd93f3bb1",
  "3ff99bbg13/3d91f5ffd571b99979f9bb3991f93fffffff79b13b3fb33991b3fffffff911b53999f9bb19f",
  "17919f33911b13bdfb9bf77f77fffffff11b9b9ffb9bd99bffff999bfff99bff999fff999bffffbbf999bb",
  "fbfbbbf99ddbfddf9bf99f9ff99f9bfb9bbbfd999bg13/d999ffbffbbf9999f9dfd1b995913915f17f7d91",
  "7b3fb3b915933917957915957917f1399df5799ddffd15b539dd99bf77f77fffffff1591b91f91391d917f",
  "fffff1d99133bbfb7ffdd573bfb3319f93319b917dddd57199f53g12/199f13ffffff7fff77g12/19f9535",
  "ddd779599979f19ff111997f71b9733fbb7ffffff113997b119f7999f9f999f9f119d9719fb9fff99df7f7",
  "ff7fffffff1199fbbfbb71199b7ddd9931b991f199917ffbb73bbfbbb59f9737dfd579999dbf9bf1f1b9f1",
  "f5dfd57ffffff9d999b7fff77fffffffddd5f19f9133bfb37ffdf13f9f913f15917fffffff3fbf3fffffff",
  "17f13f35953f55f1fffdf17f1dd17f15bf7ffdd9bf77f77fffffff5591bf1f913f5fd57b7bb337fff77b3b",
  "b3fffbf3733fb333bbb3bbfbf33b3bb7333bf33g12/33bb33bffbbb77ff77g12/3bfb337fff77fd9d17391",
  "d17111d1ff71d1733ff37511d37193d5fd55d5f111ff7959ff71f9d17755f579d9d9f777f77fffffff11f1",
  "f11fd3733bf37fffffff9799g13/33fbff9179ff99b99fffffff133f9f11bf9f1fbd9f113bdfddfddff7g1",
  "1/139bf11f99f11fdff9f9ff3fd1ff3f55ff7f71ff337fff31f3ff7153ff3951ff31f1ff3159ff7159ff31",
  "51ff3dd9ffb777g10/7fffbdffff7f5bff7d5f917dff99b51f917f7fd5f73fbbb51f93351f91ff1f953fff",
  "ffff1ff1755fd5751fbf3ddfffbg15/91fd9f99f51f917f599f7191ff71119g14/111bf7113fff9d99ff5f",
  "5ff7199ff7119df75f5ff79d9fff77fff7fffffff119ff99f9f7f199f79d99db19bd531119f7f77b7333fb",
  "7f555d77557df793f95fffffff119f5f119d53131b53bd9ddf77ff77fffffff1195b31f9531199f7b59d1f",
  "ffffff111f17fffffff3ff3f111f3f113f97ffffff111f97fffffff99ddf3b3fb79d9d9f777f7ffffffff1",
  "1dbfb9fd9f119d17b7bb3fffffff337b37f73b3333fbb3333b33333b33b3fb73333f3333bf3fffffffb3fb",
  "33bfbbbb777f7ffffffff3fbfb33fb33ffffff"]

/-- Packed bitset 20 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask20 : Nat := sunMask% [
  "b7bf73fb3f33113ffffffffbf7ff7799bfbf55ff57913f53133f1313bf3711ff13113f139fbf9bg13/13f1",
  "b11ff5399bfbffffffff91937f15917fffffff7ff77f11933f13913f99fdbf1ff13f99f9ff1dd13f13b13f",
  "d999bf77f77fffffff1391ff1f91fff995ffdfddff9999bfb999fff999bfbfbbbf9d9bbf9b99bf99fdbf99",
  "f9ff99f9ff9fddbf9fb9ffdddg15/9999bfdfddff9f9bf9f9d333fbb335fdd57ff9913fffb331f9b33ffbd",
  "9b9fb9531f9f131f9ff71f9d131f9b1f9f999fffff77ffffffff991b1ffd333f9b1g110/5f973fffffff3f",
  "f77f7f95ff7ff77fff973f1f953f1ff53f1ff53f1fff7f3ff73fffffffffbfbf7ff77fffffff5ff5ff1f9f",
  "3fffd57ffffff5d5df755fdf7f75df777fff7ddfdff557df7d55df77f7ff755dff755ddf7555ff7ddddff7",
  "77ff7fffffff55dff5ffdf7fdddffb799f31b9913139917ff99f333fb339b99bb33bb33939973g12/13fd1",
  "3f3bb13ff99bbg13/3d91f5ffd571399179f9b33991f13fffffff71b13b3fb33911b3fffffff911b53999f",
  "9bb19f17919f33911b13bdfb9bf77f77fffffff11b1b9ffb9b999bffff999bfff99bff999fff999bffffbb",
  "f999bbfbfbbbf99ddbf9df9bf99f9ff99f9bfb9bbbfd999bg13/9999ffbffbbf9999f95fd13995913915f1",
  "7f75917b3fb33915933917957915957917f1391df5791ddff915b539dd99bf77f77fffffff1591b91f9139",
  "1d917ffffff1999133bbf37ffdd573bfb3319f93319b917dddd57199f53g12/199f13ffffff7fff77g12/1",
  "9f9535ddd779599971f19f7111997f71b9733fbb7ffffff113997b119f7999f9f999f9f119d9711fb97ff9",
  "9df7f7ff7fffffff1199f33fbb71199b79d99131b991f199917ffbb73bbfbbb19f9737dfd579999dbf9bf1",
  "f1b9f1f5dfd57ffffff9d999b7fff77fffffffddd5f19f9133bfb37ffdf13f9f913f15917fffffff3fbf3f",
  "ffffff17f13f35953f15f1fffdf17f1dd17f15bf7ffdd9bf77f77fffffff1591bf1f913f5fd57b7bb337ff",
  "f7733bb37f7bf3733fb3333bb333fbf33b3bb7333bf33g12/33bb33bffbbb77ff77g12/33fb3377ff77f59",
  "d17391d17111d1ff71d1733ff37111d37113d5fd55d5f111ff7119ff71f9d17755f579d9d9f777f77fffff",
  "ff11f1f11fd3733bf37fffffff9399g13/33fbff1179ff99b99fffffff133f9f11bf9f1fbd9f113bdfddfd",
  "df777g10/139bf11f99f11fdff9f9ff3fd1ff3f55ff7f71ff337fff31f3ff7153ff3951ff31f1ff3159ff7",
  "159ff3151ff39d9ffb777g10/7fffb5ffff7f5bff7d5f917dff99b51f917f7fd5f73fb3351f93351f91ff1",
  "f953fffffff1ff1755fd5751fbf3ddfffbg15/91fd9f99f51f917f599f7191ff71119f7g12/111bf7113ff",
  "79999ff5f5ff7119ff7119df75f5ff79d9fff777ff7fffffff119ff11f9f7f199f79d99db193d531119f7f",
  "77b7333fb7f555d77557d7793f95fffffff119f57119d53131b53bd9ddf77ff77fffffff1195b31f953119",
  "9f7b59d17ffffff111f17ffffff33ff3f111f37113f17ffffff111f17fffffff99ddf333f379d9d9f777f7",
  "ffffffff11d3fb9fd9f119d17b7bb3fffffff337b37f73b3333fb33333b33333b33b3fb73333f3333bf37f",
  "fffff33fb33bfbbbb777f7ffffffff3fbfb33fb33ffffff"]

/-- Packed bitset 21 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask21 : Nat := sunMask% [
  "g117/bg19/7fb7ffbfffff3f9dffbfffffbfddg10/dfbfffffffbf77g10/3fbfffbfbffff9bg17/dfffff9",
  "fffbfbfffffffbfffbfbffdffffbbg10/bfffffffbfffdfdg27/9f9g237/7fbg11/9fbfffdf7f1fffff3ff",
  "f3f5fff7f3g13/bfbfffff7fffffff7g35/75dg11/dff5ffdf7d55fff7f7ff7fffffff7ffff555fffddfdg",
  "15/7ffff7ffffffdddg14/5ffff7ffffff7ffff7dfdfff7ffffff7g23/7g23/7g10/dfdfffffffffbffffb",
  "fffffff7fbfffffff3fffbffffffffb5fff7bdfffbffffffb7ffff9dfbffbdfbfff7g11/7fffbbffbfbdff",
  "bg22/bffffffffbffbffbfffffbfbfffbfffffffdfffffbbffffbfffffdfffbg23/bffbg17/7ff7f7ffffb",
  "ffbg14/bbffffb37ff3ffffffbffffff37bfffffffff7g16/b7fbf3g31/bfbffd9f9ffffffffdddffffddg",
  "15/dddg28/bfbg14/bfffff5dfff7f7ffffbbg10/7ffdf7f3ffffbffffffdg10/19fffffffdff7ffff7fff",
  "ffff3fdfffbg16/bbfbff5ffdf7fffffffbfffb59f9g15/9bfffffffff7g11/9dfffb7ffff7fffffffffdf",
  "f3ffbf7g13/bfbfffffdg11/bg33/bfffffffbfffffdfff7g17/3g34/bbfbff3bbbfbg12/33bff3g13/3ff",
  "ffbffbg20/3ffbf77g120/bg16/3bfbffbb7bff9ff9fffffffff77fffffffff3fffff13fbffdffdfff7g11",
  "/7ffffbbfbff13fdg13/bfffff7ffffff3ffff37fffff3ffff3bffff33ffff3fdfff7bffffffdffffddg21",
  "/bfffff7fdg13/bfbfffdf7f7fdff7bfbfb7bf9fbfffbfff7fff3fffffff7fff777g15/bg15/9fffbfbg12",
  "2/bbfffb7dfdfff77bff3bfbff5dffff7ffff7g13/5dffff3bffff37bffbdfdff77fff7fffffff3f9fbfff",
  "fff1399g14/7f7ff7g14/5fff3ffff7ffffffbf5g15/3f7g27/bg23/7f7ff7f73bfffffffffb3bfb7ffbf3",
  "f3fff333fff3g13/7ffffbffbfbf77g10/3fbfb33fffbffffff"]

/-- Packed bitset 22 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask22 : Nat := sunMask% [
  "g139/b7g10/9g11/dg24/7g10/bfffffbffffff9g76/dg293/1g184/dg11/7g11/7ffffff7g23/7g46/bg3",
  "5/b5fffffdg10/b7ffff9dfffffdfffff7g16/bg43/bg10/bg11/dg48/bg27/bg17/bbfffff7g10/bfffff",
  "f3g11/7g16/b7g35/bffffd9g17/ddg15/dddg28/bg125/bffff5g17/59g17/dg10/7g17/7g17/3g18/bg7",
  "1/7g59/bbg16/7g173/bg16/3bffffff7fff9g12/7g10/3fffff13g28/bbfffffbg28/7fffff7g17/7g18/",
  "dg64/7g18/7g11/7ffff77g35/bg238/7g23/3g29/3g61/bg22/bfffff7g17/7ffffbffffff7g16/bbg10/"]

/-- Packed bitset 23 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask23 : Nat := sunMask% [
  "g151/9dg10/ddg10/dg11/77g10/bfffffbffffff9g64/bg41/9g263/1g184/5g11/7g11/7ffffff7g23/7",
  "g46/bg36/5g16/b7ffff9dfffffdfffff7g60/bg10/bg17/bbffffbfffffdg30/bg27/bg17/bbfffff7g10",
  "/bffffff3g11/7g17/7g35/bffffd9g12/dffffddg15/dddg28/bg16/bfffff5dg22/7ffffffbg11/dg11/",
  "9g10/7g18/bg16/bbffff5g17/59g17/dg28/7g17/7g18/bg71/7g52/bffffffbbg15/77g22/bg23/7g143",
  "/7fffffff7fffdg12/7g10/7fffff57ffffdffffff7g52/7fffff7g17/7ffffffdg11/dg64/7fffff7bg11",
  "/7g16/77g160/bbfffffdg10/bbg10/7g24/3fffff37fffbdg17/bg28/7f7g17/5fff3g13/dg15/7f7g82/",
  "bg28/bg24/bg10/"]

/-- Packed bitset 24 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask24 : Nat := sunMask% [
  "g139/bg11/bg11/ddg23/7g10/3fffffbffffff9g376/7g11/bg29/7g167/7g23/7g23/7g10/dg48/7ffff",
  "fdg17/dfffffdfffff7g11/7g138/7g28/bfffff7g17/77g10/7g17/7g40/d9g17/ddg15/dddg153/bg23/",
  "5dg46/7g17/3g72/bg17/7g17/3g41/bg17/7g190/bffffffb7fff9g12/7g10/bfffff57g23/7ffffbbg34",
  "/7fffff7g101/7g335/bg29/7g29/bg31/3g46/7ffffbffffff77g10/3ffffb3g10/"]

/-- Packed bitset 25 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask25 : Nat := sunMask% [
  "g117/bg19/7fbfffbfffffffbdffbfffffffddg20/bg13/3fbfffbfbffff9g24/bfffffbfffffffbfffffb",
  "fffffffbg11/bg283/bg11/bfffffff7fffffffbfff3f5fff7g31/7g37/dg14/5ffff7d75fff7ffff7ffff",
  "fff7ffff5f5fffddfdg15/7ffff7ffffffddg27/7g11/7ffffff7g23/7g34/dg34/7g13/7fff7g13/7ffff",
  "ddg34/dg127/7g12/bg15/bfffff3g17/77g28/7fbf3g33/bfff9f9g10/dffffddg16/ddg45/bfffffddg1",
  "0/bg11/7ffffff3ffffbg17/5dfffffffdg15/3fffffbg16/bfffffdffdg13/b5dfdg62/7g26/dg59/dg21",
  "/3g37/bfffbbbfbg13/3fff3g45/bf7g138/3ffbffbb7bff9g12/7g10/3fffff57fffffffdg15/7fffffbf",
  "bg32/7ffff77g10/7fffff7fffffffdg11/dg35/dg19/dfffffdff7fffff7ffdg13/7g12/77g31/dg266/3",
  "ffff7ffffffbg17/7g61/bbfffffffffb3bfb7ffffff7fff33bfff3g13/7ffffbffffbg13/3fbff73fffbf",
  "fffff"]

/-- Packed bitset 26 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask26 : Nat := sunMask% [
  "g117/bf7f15bfffffffff7fff7ffdbfbfffffff9dg10/ddffff9dffff5fffffdfffbg13/9fbfff9fbfffff",
  "ffffdfffffffbfbfb99fffff9fffbfbfff9dffbfffffff9dffffddg10/9fdfffffffffdfdg21/dfdfff9f9",
  "g219/dfff3g13/7fbg11/bf3g13/dfff3f5fff7g15/bfbg13/dfffff1fff3g12/7ffff75ffdg32/7f7ff7f",
  "fffff75dfff5f7fffddfdg15/dfdff5ffdfffdddfffffff7fffff757dfffffffff7ffff7dfdg10/7dg15/7",
  "ffffff7g34/dfdg22/7fffff7ffffdd5g10/55g10/5dffff5dfffdd5g27/dfffffdddg12/bfbff99ffff99",
  "fffffffbffbbfbfffffffbg11/dbffffbdffffbfffffdf9fbg13/dfbfffffffff999fffffffbfffffff37f",
  "fff7fffff3fbfff77ff7fffffff3fffff77ff3fffff7fbfffff3fffffffbg21/bfbf3g12/3ffbfb3bbffff",
  "fffff3bfbg14/dddfff1ddff3g12/19dg27/d9fbffffffffddfff7bffbff11fbfff7g23/9ffff9dffffddg",
  "10/99fffffff9g21/bfbf799ffffddfffbbfffffd9fdffffbfffbbfffbd9fdffffffff99dffffdffffbf9f",
  "fffdfdffffffff9dfffbg18/ddfdfbbbg13/bfff3f9fffffffff7g23/5g11/5fdfff1fffffffdg15/dffff",
  "f1f9fffdfdffbffff77ffff7f7g10/33fbf77bbbffffffffb3ffff37fff7g12/33ffffbffbg20/7ffbf7ff",
  "fffffdfff7fffff7f11ffff79dfff3fff7f55df7fffffff55ffff55ff7ffdff7fffdffff5ffffdfdg15/9f",
  "ffff1fdf7fbbg27/77ffffff7g15/577ffffdffff7ffdff777fffddfdg15/dfdffd7fdffddfdffdffff7ff",
  "fff7f55ffff7ffff77fff75f7ff7fffffff7ffff5f5ff7f5dff775dffff55g34/dfffffdfff7ffffff77ff",
  "fff7fdff77ffff55fff7fffffff5g11/dffff77fdffffffffddg19/dffffffffddfdffffffffbffff791f9",
  "g14/bffff7ffffff9dffffdffff79dfff7b1fdffdfffff9dg17/dfdffd9f9fff9f9ffffffffbfffff9f9bf",
  "ffffbffbffbg14/9g11/1fdfffffffff3f5fffbg20/dg14/bg11/3f1g15/3f1g15/3f5ff7g12/7f7fffbff",
  "dg17/dffffffffbfbfffbg19/bbffbbfffbbbbbfbffffffbbffffbffffbbfbg10/bffffbffbfbg19/bfbfb",
  "ffffff"]

/-- Packed bitset 27 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask27 : Nat := sunMask% [
  "g151/9dg10/ddg10/5g23/bfffffbg11/dg42/dg16/bg41/9g221/dg17/7g136/7g12/7dfff7f7g27/7fff",
  "fffddg15/5g11/7fffffdfdg10/7g23/7g36/dg22/7g23/5g11/7fffff7ffffddg72/bg10/bg11/dfffffb",
  "dg10/dg29/99g17/7ffff7fffffbg17/bfffff7g11/bfffff3g64/bbg16/dddffffddg15/dddg28/bg16/b",
  "fffff5dfffff7g23/bg11/dg10/99g29/bfffffdffffdfffffbfffffdg11/bbffffdbg143/1g40/bg23/bf",
  "ffff7g17/7g23/bg23/7g12/dg11/d7g10/bg17/57ffff5g18/7g22/bfffff3fffffbbg27/7fffffff7g16",
  "/7fffffdffff7fffff77ffffdg24/7fffffdg28/7fffff7g17/7ffffffdffff7ffffffdg41/dg10/7fffff",
  "f7ffff7fffff7g12/5g11/dffff77g11/dg148/bg17/bg43/5fffbg35/bg11/7f7g17/5g15/7fdg57/bg23",
  "/bg17/bbg28/bg24/bg10/"]

/-- Packed bitset 28 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask28 : Nat := sunMask% [
  "g117/bg67/bg15/bfffffbfffffffffdg13/dfffff9fffffbfff9dg11/dg16/bfdg11/dg27/9f9g219/dff",
  "fbg13/7fbg27/dfffff5g19/bg21/7fffbg18/dffdg32/7f7fffffffff77dfff5f7g24/dff7ffffffdfdg1",
  "4/d7g16/dfdg10/7dg15/7ffffff7g36/dg22/7fffff7ffffdf5g10/55g10/7fffff7dfffddg49/bfbffff",
  "fffffbfffffffbffbbfffffffffbg11/dbffffbdg10/dfbg17/bfffffffff999fffffffbg13/7fffffbfbg",
  "15/bfffff77g10/bfffff3g31/bf3g17/bg36/dfdg15/dddg28/bg15/7bffbffd5g34/9ffffffdg10/99ff",
  "fffff9g21/bfbfffdffffdffffbfffffffffdffffffffbbg30/9ffffffdg13/bg23/bfbg17/7g11/7g23/5",
  "g13/dfff1fffffffdg32/bg23/bffbff7ffbffffffffbfffff3g17/3fffffbffbg20/7ffbg40/dg11/dfff",
  "ffdfffffdffffffdg11/dg56/77ffffff7g16/77ffffdffff7ffdffff7ffffffdg17/dfff7g10/dffff7g1",
  "3/7fffff7fff7g13/7ffff7ffff7f5fff777fffffdg41/dfff7fffffff7g10/77ffff75g11/5g11/dffff7",
  "7fdfffffffffdg19/dfffffffffdfdffffffffbffffff7g39/7fffff7f3g10/bg24/bg16/bg17/bffbg38/",
  "3f5g39/bg13/7g15/3f1g15/3fdg42/dg10/bfffbg20/bffbbfffbbbbbffffffffbbffffbffffbffbg15/b",
  "ffbfbg21/bfbffffff"]

/-- Packed bitset 29 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask29 : Nat := sunMask% [
  "g117/bfff57g14/7g13/bg11/dfffffbfffff5fffffffffbg13/bfbg35/bfffffbg75/bg239/7fbg11/bg1",
  "5/dfff3f5fff7g98/7ff7fffffff5dfffff7g34/dg47/7g23/7g59/7g23/7g11/7fffff5fffffdg54/dfff",
  "ffdffffffffbg13/bg17/bdg14/bg25/99g16/77ffff7fffffbfbg15/bfffff7fff3g13/7g29/bfff3g33/",
  "bg16/dfffffdg17/dg52/5fffff7g29/dfffffdg11/dg29/bfffff9g19/dg13/bg19/dg11/dfdg37/bg15/",
  "bfff7fdg33/5g11/dfdg33/3g23/7g11/bfffffbbbg15/7fff7g13/7g33/7g20/7g35/7ffffffff7fffdff",
  "ff7g32/7ffbg52/77g12/dg57/5g15/7g13/7fffffffff7f5fff7fdfffff7g35/dg17/7g29/7g11/dfffff",
  "7fdg29/dfffffffffdg126/dffffffbg34/dg11/5g24/dg230/"]

/-- Packed bitset 30 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask30 : Nat := sunMask% [
  "g117/bffff7g14/7g47/bg51/bfffffbg75/bg239/7g29/dfffff5g21/bg13/dg27/7g38/7ff7fffffff7d",
  "fffff7g30/dfffdg15/7f7dg14/7ffdg10/7g23/7g36/dg22/7fffff7fffffdg11/7g11/5fffff7fffffdg",
  "35/dg18/ddfffff9fffffffbg13/bg17/bdg40/9bg16/7fffff7fffffffbg15/3g17/bfffff7g29/bg60/d",
  "g17/dg52/dg35/dfffffdg11/dg29/bfffff9g19/dg47/dg35/dg21/7fdfffffffff7g23/dg11/7fdg27/d",
  "g11/dg15/7g17/7fffbg19/7g65/7ff5g14/7g14/5fffff5ff7ffdff7fffdffffdg30/dffffbg53/7ffffd",
  "fffffffdg27/dfffffffdfffdg15/7f55ffff7fffffffff7g13/7ffffff7ff7f5dff7f7dfffff7g34/dg17",
  "/7g11/7fffffdg11/7g11/dfffff7fdg29/dfffffffffdg15/7f5g39/7fdfff7f3fdg27/dfffffffdfffbg",
  "18/dffffffbg46/5g53/5g17/9g20/7g39/dg122/"]

/-- Packed bitset 31 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask31 : Nat := sunMask% [
  "g11/bff7g17/bg35/7ffffffffbg26/bg12/bffffdg16/9fdfffffffffbdffbf3fffffddffff9fdfbf5fff",
  "ffffffbf77ff7fffffff9fbfffbfbg17/bfbfffbg11/bfbffffffffbffbfffffffbbg294/9g11/bfffffff",
  "3fffffff3fff7f5fff7fbfffbg17/7fffffff7g24/7g12/dg19/7f75df7ff7ff7fffffffddfffff5g22/7d",
  "g10/ddg44/7f7g23/7g33/7g37/dg11/7fff7fdfffffdfffffdfffff5g11/7g11/7g138/5fffffddfffffb",
  "fbfb7ffffffff7f3f9f7f37ff3ffffffffddfff75g10/77g12/bfff3fff3fbdg14/7g15/bfffffdffffbff",
  "7ffddf7ffdff7g14/dg14/7g20/dg16/9ddg22/bffff3ddfff99fffffdffffdddfffdg15/7fffffff1dfff",
  "fbg25/dg13/bfdfdg10/ddfbffbg10/dfdg55/3fb7bg25/3g19/bg15/bf77g16/3fbfbg33/bfffbbbffffb",
  "ff3fffffff3bffbg23/bg21/bf3g17/7fdddg15/5fdfffffffff7fdffffdff7f5dff7ffddfff5dg10/7fff",
  "7fffffffddg23/7bg17/bfff379g15/37g12/dfff7g23/77ffffbfbg19/3ffdfffff9ffffffffbffbfffff",
  "bff3f7dff3ffbffff7dfffffdfffffdg10/7g11/7fffffffff7ffbg18/dfffffdfffffffff7fdg11/df7ff",
  "fffffdfffffdfdg39/dg261/7g87/bfffffffff3bbffffbffffffbfbf3fff3g13/7g23/3fbfff3fff3ffff",
  "ff"]

/-- Packed bitset 32 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask32 : Nat := sunMask% [
  "g122/dg16/9g11/bg11/ddffffbg17/77g10/9fbg29/bg11/bg10/bffbfffffffbbg294/9g11/bfffffffb",
  "fffffff3fff7f5fff7fbg29/7g37/dg19/7f7fdfffffff7g14/dg22/7g11/ddg46/7g23/7g83/7fff7fdff",
  "fffdg11/dg11/7g11/7g138/5g12/bfffbg11/bf9fff37ff3g13/75g10/7g17/3fff3g33/bfffffdg11/df",
  "fffdg70/9fdg27/3fffff9g17/dg15/7fffffff7fffffbg39/bfdfdg16/bg71/7bg45/bg17/77g16/3g37/",
  "bfffbfbfffffff3fffffff3bffbg45/bf7g123/bg17/bfff37g34/7g23/7fffffbfbg19/bg29/3fffff3g5",
  "3/7g459/bfffffffff3bbffffbffffffbfbfbfff3g13/7g23/3fbfff3fffbffffff"]

/-- Packed bitset 33 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask33 : Nat := sunMask% [
  "g117/bg21/dg11/bfffbfffffffdfffffbg15/bg13/9fbg29/bg11/bg21/bbg306/bg15/bfff7f5fff7fbg",
  "67/dg28/7ff7g14/5g34/ddg46/7g23/7g83/7fff7fffffffdg11/dg162/7g12/bg15/bfbfffb7ff3g13/7",
  "g29/bfffbg33/bfffffdg11/dffffdg17/dg52/9g29/3fdfff9g17/dg29/bg25/dg13/bfdfdg13/bffbg70",
  "/bfbg81/3g37/bfffbbbg15/bg49/bf7g19/dfdg17/dfffffffff7g11/7fff7g31/dg25/bg17/bfffbf9g3",
  "3/7g29/bfbg19/bg17/bg17/3g75/dfffffdg11/dg11/dg407/bfffffffffbbbg11/bfbfbfff3g13/7g23/",
  "bfbfff3fffbffffff"]

/-- Packed bitset 34 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask34 : Nat := sunMask% [
  "g32/bg35/7ffffffffbg26/bg17/dg16/dg17/bfffffddffffbg29/9fbg23/bfbfffbg11/bfbg19/bbg322",
  "/bfffffdfffffbfffbg63/dg21/7fdf7fffff7g14/dg82/7g23/7g71/dg11/7fff7fdfffffdg11/5g162/5",
  "fffffddfffffbfbfbg11/bf9fffb7ff3g13/77g28/bfffbfbdg30/bfffffdg11/dg75/9ddg27/3fdfff9df",
  "ffffdg10/dg23/ddffffbg39/bfdfdg13/bffbg68/bg65/bg19/3fbfbg33/bfffbfbg15/bfffbg45/bf3g1",
  "23/bg21/bg35/7g29/bfbg19/bffdg17/bg14/3g20/dg35/bg456/bfffffffffbbbg11/bfbfbfff3g37/bf",
  "bfffbfffbffffff"]

/-- Packed bitset 35 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask35 : Nat := sunMask% [
  "g139/dg17/bfffffdfffff9fdfff5g23/9g45/bg343/bfffffdfffffbfffbg50/7g12/dg28/7g10/ddffff",
  "f5g82/7g23/7g71/dg11/7fff7fffffffdfffffdfffff5g191/3fffffbg17/7g29/bfffffbg37/dg11/dg7",
  "5/9ddg27/3ddfff99fffffdffffdddg33/bg25/dg13/bg14/dffbffbg12/dg141/bg41/bg17/bg69/7fddd",
  "g15/dfdg22/dff7fffdffffdg22/ddg23/7g22/bg65/bg21/bg31/7fff3fffffff7g48/bg467/bg14/bg60",
  "/"]

/-- Packed bitset 36 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask36 : Nat := sunMask% [
  "g117/bfff37b7g11/77fffdfffffffffbbffffbfff7fdffdff9fd5ff5ff5ffffffbg13/9bdffffff5g16/b",
  "fffbbbffffbbfbfffbfffffbg10/bffffbbg52/bg236/7ff7ff7g10/bg15/dff53f5fff7g17/bg13/dg14/",
  "77ffffffff7ff7f5fdfffffdg28/7ff7fffffff5dfffff5g22/ddffffffdfffdg14/7fffdg13/7g14/7df7",
  "g17/dff7ff5g21/dg13/dg12/7fffffff7ff57f7ff77fdg11/7ff5ffffffffdff7ff5ff7ff5ff5g32/dg12",
  "2/7ff7ff7ff7ff7ffffbg15/3fb7ffbff7fffff7ffbfffff7ff7g26/bfffffbg14/7fffbfffffff77fffbf",
  "7g14/dd5fff9f5g15/df5g29/5fffdf77ffffffff7ffff95ffff7ffd7g19/31dfff99fdfffdfdff5dddffd",
  "ffdg26/bfffff39g17/ddffffbffbfffffbg14/9fffffbfdffffffffdfddg34/dg17/b7ff7ddfffffffff7",
  "g23/d5f5ffffffff5fdffffdg28/3fd5ff5ff5g11/77f7ff7fffbff7f7fff7fbbbfffffffff7ff7ffbfff7",
  "g13/7g32/7fffff7fffffffff7ff7ff5dffff7g23/7fffff5ff7ffdff7fffdffff5g23/dffffffdfffffff",
  "7ffffffff7g24/dg16/7fdfffffdffffddg28/dfffffdg19/7f55g14/7g13/77fffff7ff7f5fff7f5dffff",
  "f7g34/5fff7g13/7ff7ffffffff7g17/7fd7ffffffffdfffffffdg29/dfffffffff5g12/7ff7f9b9g16/bb",
  "g10/b9ffff7ff7fdfff7f5fdg27/9b9fffffdfff1bg13/7ffb9bfff77bf3f7g17/3ff5fffffffffdg10/77",
  "f7g20/bd9fff3fd7ff7dff7g13/d9g10/7ff7ff99g16/93fd7g37/b9dg27/77f7ff77f77f7fff7g16/7fff",
  "7ff7f7ff7ffffffff7ff7g26/7ff7fffffff"]

/-- Packed bitset 37 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask37 : Nat := sunMask% [
  "g117/bffff7g28/bg11/dfffff9fffff5fffffffffbg13/9bg24/bfffffbfffffbfffffbg22/bg52/bg253",
  "/bg21/5fff7g56/7g12/dg28/7g10/ddfffff5g23/dg10/dg47/7g23/7g71/dg11/7g11/dfffffdfffffdg",
  "35/dg139/bg15/3fbg21/7g29/bg37/bg16/ddffffdg17/dg52/9g31/dfffdbg16/dg29/bfffffbbg18/dg",
  "13/bg14/dfffffbg10/dfdg58/ddg33/d5g10/dfdffffdg28/3g41/bbbg85/7ffddg34/dfffffdff7fffdf",
  "fffdg23/dg23/7g24/dg29/dg55/7fddg28/7g11/5fff7fddg40/dg47/7fdfffffffffdfffffffdg29/dff",
  "fffffffdg125/bdbfffffbg34/dg10/77g22/bd9fff7ffffffdg178/7g29/7g10/"]

/-- Packed bitset 38 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask38 : Nat := sunMask% [
  "g121/37g18/dfffffffffbg11/dfffff9fdfff5g23/9bdg27/bbfffffbffbg79/bg239/7g33/bf5g21/bg3",
  "8/7ff7f5g36/7ff7fffffff5dfffff5g22/dfffffffdfffdg47/7g23/7g59/7fffff7fffffdg11/7g11/df",
  "ffff5fffffdg35/dg125/7fffff7g23/3g17/bfffff7g29/bg24/bffffffff7fffff7g14/ddffff9g17/dg",
  "38/7ffffffff7ffff9fffff7fff7g21/dfffdbg10/5fdg33/bfffff3bg18/dfffffffbg37/dfdg35/dg21/",
  "7g11/7g23/d5g10/5fdffffdg50/7f7ffffffbff7f7fff7g13/7fffffffff7g13/7g48/7ff7ff5dg28/7ff",
  "fff5ff7ffdff7fffdffffdg30/dfffffff7ffffffff7g110/7f55g14/7g13/7ffffff7ff7f5fff7f5dffff",
  "f7g34/5fff7g25/7g17/7fdfffffffffdfffffffdg29/dfffffffff5g12/7ff7f9bdg16/bg12/dffff7ff7",
  "fdfff7f5fdg27/dfffffffdfff3bg17/9fffff7ff3g32/dg35/dg11/dff7g14/9g17/9g17/bff7g38/9dg1",
  "22/"]

/-- Packed bitset 39 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask39 : Nat := sunMask% [
  "g141/dg15/bfffffdfffff9fdfff5ff5g20/9bfffffff7g386/dg73/dg39/ddfffffdg30/dfffdg47/7g20",
  "/dff7ff5g35/dg23/5ffffffffdg11/7g11/dfffffdfffff5ff5g32/dg128/7fffff7g20/3fffffbff7g14",
  "/7ff7g26/bfffffbg48/ddffffdf5g15/df5g29/5fffdg16/9dfffffffdg20/3ddfff99fdfffdffffddddf",
  "ffffdg26/bfffffbbg18/dg28/dfffffbg12/dg35/dg18/7g38/ddfdffffffffdffffffdg28/bff5fffffd",
  "g11/7fffff7fffbg28/bg69/7ffddg40/dff7fffdffffdg47/7g43/dg11/dg206/dg47/dg125/bdg28/bg4",
  "7/bdg11/dg133/7g77/7fffffff"]

/-- Packed bitset 40 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask40 : Nat := sunMask% [
  "g175/7g24/bg29/bfffffbffbg79/bg275/dg21/bg41/7fffdg45/ddfffffdg22/dfffffffdfffdg47/7g2",
  "3/7g71/dg23/dfffffdfffffdg191/3fffffbg11/bfffff7g29/bfffffbg27/7g20/ddg22/dg35/dff7fff",
  "fffff7ffffbg31/dfff9bg10/dfdg33/bfffffbbg17/ddffffbffbg20/bfffffbg12/dg35/dg57/ddg10/d",
  "fdffffdg28/bg21/7ffffffffbff7f7g17/7fffffbg17/7g51/7g44/dff7fffdffffdg30/dfffffff7ffff",
  "ffff7g232/7g17/7fdfffffffffdfffffffdg29/dfffffffffdg12/7g23/bg17/7ffffdfffffdfdg35/dff",
  "f9bg16/b9ffffffff3f7g17/3g47/bdffff3ffffffdff7g14/9g10/7fffff99g16/bbg40/b9dg122/"]

/-- Packed bitset 41 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask41 : Nat := sunMask% [
  "g108/3ff9f62f02faaf00feffffff2f44f2af88faffccfe2f0fff2f20f26fc6f6afc1f22f4ff3fffff32f0",
  "2ffbf9bffaf04f62ff1f2fffffffcfff6f003f2f081fff711f3ff4bf6f901f2f44ff6f005fff981f2f447f",
  "6fcf5f6f44ff7f0fdf3ff47fffffffff4f5f6f1f1f3ffffff08fdf60003f28005f6f621f301c1f60811f24",
  "44dfe0201ff2e23f2ffffff00cff3004ff322fff60003ff5113f7888dfe22f3ff2111f22afbf70092f2c4d",
  "4fff691fb66f6f62ab2fa44dcfe00d0ff6890f244d6f644d4f74fdff300faf24096ff1f93f78090ff00f0f",
  "201b0f20df9fff402fa8410fef622ff04f0fa1d13fb444cfeffffffad88fa444ffe0fc2fa4f4fff04f8fa0",
  "c12ff1513ffc400fe1df1fb850ffa19ffff0006f2c454f6ffffff8064faffffff5c4cf6ffffff2f04f2454",
  "6f604c6f2004ff344fcf6820eff3337ff888cfe01f4f219f5f72ff9f60002f28100f6fffffff0f0f28841f",
  "2676ef61111ffffffff4cf6f600c1f2204ff3ffffff23f2ff9133fffffffff0fff60100f2fffffff003ffd",
  "00dfff623ff8441ffcf09ffd44fffd55dffffffffc447ff91dffff04fffb2fbff8203ff9193ff8889ff8ff",
  "9ff8101fffffffff00af3f028f7f6f8fbff4ff3fc08f3f7fef7f2bafffc4ffff4fefff0c8fbf26ff3f0f8f",
  "fff0afff31ff7f208f7fffff3f109f3f8f9f6f447fef11ff7f700fff8c9faf800f2f44ff6f008fff820f2f",
  "467f6f0cff2f04ffff0f8f2f446fff113f7f408fef8f8f2f111f3ffffff4003f2e021f6f601f35151f3fff",
  "fff444df64801ff6f05f65557ff42c1f2404ff350f9ff6003g14/48f9f25191f3fff9f6f022faf8bafeg13",
  "/af2f2ffffffff66fff8affaf466f6f2e2f2f9fffbf0f8f2f122fff373f7fffffff2f0f2f131fb88f9fe88",
  "8afaa888fefe8afb88c8faffffffccfcfe88a8ffa898ffdccffeccdcfe88cfff98fafa888affffffff88f8",
  "fe9df9fbababfb08f9fffffffff020fff600ff0060ff08f0ff466cff0000ff2900ff4446ff44c4ff004fff",
  "20f8ff1113ff111bfff000ffffffff45f4ff2afbf6666ff6a22ff6f62ff7226af66a2af6777ff732aaff3b",
  "7ff7ffffff22eaf6226ff722fef6333bff333bf7f62af662faf6272afe6ffff6ff46f6ef44f6fffff76f44",
  "f67f5ff76f4cf66f4fff7f4cf7ef46f76ff4f66fcff77ffdf76f46ff7f57f7ef4ff66ff4f66f44f688f9ff",
  "206fffa222ffff20ff4061ff0f31ff4f6cff00a0ff3820ff4466ff4fe0ff006fff01f8ff02a3ff1137ff80",
  "f0ff00f0ff1971ff4cfdff4446fec444fef6f4fff444fe5c6ffeffffff6644ff7f77fff557ff45c4fe6e7f",
  "fff5fdff4446ff5757ffff45ffcffcfe4544fef8f9f602f2f2a2f2f6ffffff00f0f208fff2e6fefff0f0ff",
  "a8f8facdfefe46f4f6ffffff81f8f222f2ff11f3f7cff4f7affafa89f8fa88fdf610f6f29135ffffffff2f",
  "6ff26a26f2464cf60404ff2806f24c46f600c4f2044ffb11fdfb1006ff1117f7c44ff600f4f21104f6ffff",
  "ff0f0fff8f9ffeff0ff38fcffa4f4ff64f4ff60f4fffff0ff26f6ffeffffff0f4ff32ffff28fffff1f1fff",
  "cf4ffefffff24f0ff23ffbf7f99bfb9111f7f713f3b373f3191ffb555df73333ff39f1f35557f791f1f399",
  "dffb91f9fbffffff1113f79999ffffffff9f9ffb48f9f66c46f6cc44f6fe00f30840f22a22fa4c4cf688fa",
  "ff2800f26e66f60ac0f2484ff308f8f2880aff1953ffffffff08f0f2ffffff"]

/-- Packed bitset 42 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask42 : Nat := sunMask% [
  "g108/3ff9f62f02f2af00f6ffffff2f40f2af88faffccfe2f0fff2f20f26f46f62fc1f22f4ff3fffff32f0",
  "2ffbf9bffaf00f62ff1f2fffffff8fff6f003f2f001fff711f3ff43f2f901f2f44ff6f001fff901f2f447f",
  "6f4f5f6f44ff7f0f9f3ff47fffffffff4f5f6f1f1f3ffffff08f9f60003f28001f6f601f30141f20811f24",
  "44df60001ff2a23f2ffffff00cff3004ff322fff20003ff1113f78889fe22f3ff0111f22afbf70092f2c4d",
  "4fff691f366f6f62ab2f244dcf60090ff2890f244d6f644d4f70fdff300faf20092ff1f93f78090ff00f0f",
  "201b0f20df9fff402fa8410fef622ff04f0fa1d13fb444cfeffffffad88fa444ffe0fc2fa4f4fff04f8fa0",
  "412ff1513ff8400fe15f1fb050ffa19ffff0006f2c454f6ffffff0044f2ffffff544cf6ffffff2f04f2454",
  "6f600c6f2004ff344fcf60006ff3337f7888cfe01f4f211f5f30ff9f60002f28100f6fffffff0f0f20801f",
  "2676ef61111ffffffff44f6f600c1f2004ff3ffffff23f2ff1133f7fffffff0fff20100f2fffffff003ff9",
  "001fff623ff8041ff8f01ffd44fffd555ffffffffc447ff91dffff04fffb2fbff8003ff9113ff8889ff8ff",
  "9ff8101fffffffff00af3f008f7f6f8f3ff4ff3f808f3f7fef7f23afffc4ffff4fefff0c8f3f26ff3f0f8f",
  "fff0afff11ff7f008f7fffff3f109f3f8f9f6f447f6f11ff7f700fff8c9faf800f2f44ff6f000fff820f2f",
  "467f6f0cff2f04ffff0f8f2f446fff113f7f000f6f0f0f2f111f3ffffff4003f2c001f6f601f35151f3fff",
  "fff444df64001ff6f01f25557ff40c1f2404ff350f9ff4003g14/40f1f25111f3fff9f6f022f2f8bafeg13",
  "/af2f2ffffffff66fff8affaf466f6f2e2f2f9fffbf0f8f2f122fff133f7fffffff0f0f2f131f388f9fe88",
  "8afa8888fefe8afb88c8faffffffccfcfe88a8ffa898ffdccffeccdcfe88cfff98fafa888affffffff88f8",
  "fe99f9fbababfb08f9fffffffff000fff600ff0060ff08f0ff446cff0000ff2900ff4446ff44c4ff004fff",
  "00f8ff1113ff1113fff000ffffffff45f4ff2afbf6666ff6a22ff6f62ff7226af62a2af6777ff7322aff3b",
  "3ff7ffffff22eaf6226ff722faf6333bff333bf7f22af622faf6232af66ffff6ff46f6ef44f6fffff76f44",
  "f67f5ff76f4cf66f4fff7f44f76f46f76ff4f66f4ff77ffdf76f46ff7f57f7ef4ff66ff4f66f44f608f9ff",
  "002fffa222ffff20ff0061ff0f31ff4f6cff0020ff3820ff4466ff0fe0ff006fff01f8ff0023ff1133ff80",
  "f0ff00f0ff1131ff4cfdff4446fec444fef6f4fff444fe5c6ffeffffff4444ff7f77fff557ff45c4fe667f",
  "fff5fdff4446ff5557ffff45ffcffcfe4544fef8f9f600f2f2a2f2f6ffffff00f0f208fff266fefff0f0ff",
  "a8f8facdfefe44f4f6ffffff01f8f222f2ff11f3f7cff4f7affafa89f8fa08fdf610f6f29115f7ffffff2f",
  "6ff22a26f2444cf60004ff2806f24446f600c4f2004ff311fdf31006ff1117f7c44ff600f4f21104f2ffff",
  "ff0f0fff8f9ffeff0ff38fcffa4f4ff64f4ff60f0fffff0ff26f6ff6ffffff0f4ff32ffff20fffff1f1ff7",
  "cf4ff6fffff20f0ff23ffbf7f99bfb9111f7f713f33373f3191ff3555df73333ff39f1f35557f711f1f399",
  "dffb11f9f3ffffff1113f79999ffffffff9f9ffb08f9f64c46f6cc44f6fe00f30840f22a22f24c4cf688fa",
  "ff2800f26e66f608c0f2084ff308f8f20802ff1913ffffffff08f0f2ffffff"]

/-- Packed bitset 43 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask43 : Nat := sunMask% [
  "g114/7f7bfbff7bg17/bfbffffffff7fff7ffbf37g10/77g10/b7f7bfffffbffffffff7g12/dffffffdbfb",
  "f599fff7f9f3fffffff95df3fddffff95ffffdd9fff5dff7fdfdf7fffffffdfdg21/5f9g122/3fdbg11/9f",
  "fffffff3fbbff5fddffbfffff7fddffdfdfffffddff5fdfff9ffbff5fffff9f9bff9fd9ff7fffff9fb9fff",
  "dg11/79bfff7fbg27/dd9fff5g12/dffffdfbfbfffffffddffffd9bfffdfffffd9ffbffffff3f5ff3df5g2",
  "1/5f5ff7ffffff3f5ff3ffdfff3fdff71f7fffdfffffbf7fff7f3fff9f9fff5fffff9fffffbffff7bffbf3",
  "979g15/dfddf777fff7f3dfffffffff5ffff733f9f733dfffffffff33fbffb3bbfffffffff3ffff9f99fbf",
  "fffffff5g10/7g10/df5g10/55fffffffffd5dffff5dffffd5fffffffffd77ffffddfffffffffdffffffdd",
  "g12/bfbfdf9fffffbfbfffffffd99fbfffffffbg11/dfffffbdbfffffffffdf9ffffbbfffffffffb99ffff",
  "fffff9b9fbfbfff7ff7ffff77ffff7g12/7ff7f77ff7f3ffffff7ff3f7fff7f3fff7f3fffffffbfbf77fff",
  "ff7ff7fffbfffbfbfffbfbfbffffff7f5bfbf539fff7fff7g12/575dffffffff7f5df7ffffffffddff535f",
  "ffddf9ff713bg15/9fbffddddfffffff7ff7bfbfdfbg15/bfbf3ffffffff7ffffdfffbf5fffff3fbf7f9ff",
  "fffdf9fbfffbfff37bf7fffffff3f9fff9f9fbdbffffbffffffffdfffffffbg12/dffdff9bfffffffdffdf",
  "fffffffdffbfffff9ffffb9bg16/dffdffbbfffb99g11/5fbg14/3bfbff77fdff95ffff3dffff5ffffff5f",
  "dff11ffffbdf9ff91fbff33fffff9fbffffffffddfdffbbffff7f7ffff77ffff7g10/7bbbffffffffb3fff",
  "f3f7fffffffffbbfbff3b7fffbfffff333bffbbbbffffbbg19/7ff5ff7ff5dfffffff7ffffffff5ff77f5d",
  "f7ff5fff7f5ff7ffdff77ffdf77fdffffffdff7f7fff7f5ff7ffdfff7ffdfffffffffdffffff7g23/7ffff",
  "ffdfffffffffd7dfffdffff7ffdff7f7ffffdfdff7fffff7dfffffdfdfffffdffffffffdg12/77ffff7fdf",
  "ffffffffd7g10/7ffff7f7ffff5dffff5dfffff7fffffffff557ffff77ffffffdffffffffddddfffdfff7g",
  "25/dfff7f7fffff5g11/dffff77fdf7ffffffddg10/5dffffdffdffffffffddfdfffbfff73ffff395fdg14",
  "/7bfff357fff795ffff7dfff75dfff731fdf71fffff9dfdfb11ffff1ffff7ddffff51fdff9g11/bfdfffdf",
  "dffffffff3g12/5f5ff7ffffffff5ffbg12/1f5fffffffff9fffff1f1fffdfdg15/bffffffffbfbdf5g15/",
  "1f5ffb5f5df7ffffff3ff9f3fffffffff9f7bffffffff9fbffffff5f5fffdfddffffffff9fdffbg108/"]

/-- Packed bitset 44 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask44 : Nat := sunMask% [
  "g141/bg43/bff7g42/dfffff9fbg20/dfffffdfffffdffffffdg11/dg23/9g243/7fbg33/7g19/bfbg29/b",
  "ffffff7ffff7dg23/5f5ff7ffffffff7fffffffff7fdfff5f7g21/dfffff5g11/bffff7bffff3d7g16/dff",
  "dff7ffff7f3dg15/33f9ff33dg35/99fbg19/7g10/dg13/5g10/7fffff7dg16/77g15/dfffffffdg14/bff",
  "fdfffffbfbfffffffff9fffffffffbg17/bdg12/9g17/bfffffffffbb9fbg19/7g18/7ffff3ffffff7g10/",
  "bfffff3g11/77g12/bfffffbfffbfbg13/bg24/dfdg11/dg16/bdg10/bg17/bg77/bfffffff9g21/bfbfff",
  "ff9g123/7g47/7fffff3fffffffdfff7g25/dffbfffff7g26/bg32/3fffffbfffff7g65/7fdfffffdg11/d",
  "fff7ffdg11/dff7g17/7ffdg58/7fffffffff7ffdffff7ffffffdff7g14/dg14/dg18/7g23/7g11/7fffff",
  "7g16/77g33/7g37/7g16/77fdffffffffdg20/dg11/dffffffff3ffff7d7g16/7fffff5ffff7b7ffffffff",
  "f75fffff73fdff1fffff9ffffbf3g16/d3fdg14/bg16/3g12/5f5ff7ffffffffdffbg12/1f5g21/dg17/bg",
  "13/7g15/bfffff7f5ff7g11/7g39/dg122/"]

/-- Packed bitset 45 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask45 : Nat := sunMask% [
  "g116/7ffbfffbg35/bf3g26/7ffffffbg28/dffbf799fffffbf3fffffffffdffffdfffff5fffffddfff7df",
  "fffffdg11/dg21/7f9g124/dg24/bffffdg11/ddffffdffffffdffffdffffffbg10/bbfffff9g11/dg17/b",
  "fffffbg29/9g23/bg31/bffffffff5ffbff5g23/5ff7g11/3ffdg29/bg32/bf7g19/dfffffff7f3dg14/7f",
  "bfdffffdg10/3fffffbg18/9dfbffffffff7g35/7g10/7g23/77g42/9fffffbfbfffffffffdg27/bfbg11/",
  "9ffffbg12/bfffffffffbbdfbg53/bg39/bfffffbg19/bf7g65/7g17/bg18/7g35/7g10/7g29/bg17/bg12",
  "5/7g19/bg41/9fff7g13/bg11/dg124/dg29/dg11/dffffffdg11/dg23/dg16/7g41/7dg11/dffff7fffff",
  "fdg17/dg57/7ffffff7fffffdg11/7g10/77g24/dg45/7g19/dg29/dg11/dfffbfffffffffbf7fdg25/7f7",
  "fffffffff7fffffffbfdg11/dfff7g17/3fdg16/dfffffdg23/5ff7ffffffffdg17/5g17/bg32/bff7g36/",
  "bfbfffffffff9g11/9g17/dg10/dffbg108/"]

/-- Packed bitset 46 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask46 : Nat := sunMask% [
  "g116/7fffff7g107/bffffffffbg19/bg329/dfffff5g47/dg12/7g41/5ff7ffffffffdg29/dg26/bf7bg1",
  "7/ddfffffffff7g17/bfffff7dg35/9g46/5g11/5fffff7fffffdg35/dg19/dfffffffbfffffffdddg27/b",
  "dg29/9g10/9bg16/7g29/7g17/bfffff7g29/bfffffbg18/bffffffff7g44/dg47/7ffffdg30/7ffffdfff",
  "ffdfffffbfffffdg29/bfffff9g19/dfffffffbg19/bg19/dg35/dfffbg17/7g35/dg11/7fdfff5g23/dg1",
  "1/dg36/bg83/7fffff7g17/dg11/5fffff5ff7ffdff7fffdffffdg23/dffffffdg16/7g41/7ffffdg35/dg",
  "29/77g28/7ffffff7ffffddffff7dfffff7g34/ddg34/dg11/5g11/dfffff7fdg29/dfffffffffdg17/5g3",
  "9/7fdfff7f7fdg27/dfffff9fdg22/dffffffff3g26/dffbg38/dg29/7g17/dg20/7fffffffffdg28/ddg1",
  "22/"]

/-- Packed bitset 47 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask47 : Nat := sunMask% [
  "g116/7ffbg41/7g11/7g55/79dfffffff3ffffffffddfffffffffd7ffffdfffff7dffffdfdg33/5fdg148/",
  "bg23/dffffffdffffdg24/dg10/bffffdg12/dg34/dfffff7g48/9ffbffffffff7fffff7g35/7g68/bf7g1",
  "8/ddfffffffff3g17/bffffffdg28/7ffffff9ffbg55/7fffff7g61/dfffffffbfffffffdddg58/9dfffff",
  "ffffbbffbg119/bg11/7g73/bg18/7g40/dfffff7fffffbfff7g37/bfffffbg13/dfffffffbg75/dfffbff",
  "fbg13/7g35/dg11/5fdg27/dg17/bffffff7ffff77g28/3ffffff7g17/7g23/bg20/7g17/7ffffffffdg11",
  "/dffffffff7ffdff7fffdf7ffdg30/dfffffffffdffffff7g40/d7g40/dfffffffdg21/77g16/dg11/7fff",
  "fff7fffffdffff5ffffff7g40/dfff7g25/dg11/5g17/7fdf7g27/dg15/bg13/dg27/5fffffffff7fffff7",
  "f5fdf7g25/dfffffffdg22/dg35/7g41/dg29/7g17/dg20/3fffffffffdf7g26/ddg122/"]

/-- Packed bitset 48 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask48 : Nat := sunMask% [
  "g116/7ffeffbefeg26/bfffff76f6fff6f6fff7f6ff7ff7ffffffff3fffffbfffff3efeg13/cfff6ff5ffe",
  "fe9g17/dffaffdffefc5ffffdfff6fe5ffffcfffefffffffdg23/dg11/9fdf7ffdfffff5df7fffff3fffff",
  "ff99dfbffddfffbbfffff77f3fffffff9g18/5ffff997f7fffffffbf7fffdddfffffff7ffdffefff6fffff",
  "7fbffffffffbefaffddffffdffffff4f2ffd6f6fff5f7ffdff3g14/97f7fffcfffff5fffffcfbfdffffff5",
  "ffefe5ffefff6g16/dcfefffffffdfcg13/aff5ffffdfdffff5g22/d9ffbg111/dg10/7g16/eddffffffff",
  "fb1g18/5ffff5g10/bfffffbf7fffffffffeffffffdcg10/7g12/7g22/7g10/e77fffbffffff7g11/3ffff",
  "bb7ffffbg10/bbg11/dffffffdf7fffefbffffffffdcg23/efffffeg11/dffff5fffff3ff7ff1dg10/bdfb",
  "fffffefffffeffbg20/afffffefffffffffefafffffefffffag20/bffffffefeffffffffbg16/effffffff",
  "f7g15/dfeg19/bfdfbfffff3fffdg21/afdg11/dfeff7ffffefefeg13/afefaffffffff7ffffcfffafe76f",
  "6faf6fafffffbfdfdfffbfffffb77f7fffffffff5fff9fdfbfafdfefffffefefcfefffefbg15/cfeffffff",
  "fafcfffffffefefefeg13/bg15/efffffffbfffbg21/7g11/cfffffcg17/6fffff4g29/cg11/cfffbg12/7",
  "g28/bbffffb7g10/bffffff7g11/3g11/3g20/6fffffffff6f6g14/dfffffdcf6ffdffffffff7ffd6f7fff",
  "df6ffdff7fffdg10/d7f7fffffffffdfffffffffcfdffff7ffffe76fffff7g11/dffff7ffffefffffc74ff",
  "fe76g10/7ffffdfdfffffffffd77g11/5fffdfdfffcfffffffffeg19/cfffefffffffeffffff77ffff57ff",
  "fdfdfeff7ffffffdffff7fffff7g12/dfffdfdfffcfff6fffffffff7f7g13/efffafffffffcfffffcfcfef",
  "ffefefff5f7fffffffdfdfffffffffdfff7fffcfffffffffdfdfbf8fdfefffffeffb5g15/bbefeffdff6fc",
  "9ffff9f6f6fff7fff9fcf6fffffffdfdffffdfffff9fffffdffef8f5ffff9eg10/dfffff9g17/dffffffff",
  "6ffffffff7ffeg14/5g17/3fffff5ffeg26/77f7fff7fffffffff9dffbff5df7ff7ffff9fffbff5ff7f9f5",
  "f3ffdffbfffdfffffffffd57f7ffddg122/"]

/-- Packed bitset 49 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask49 : Nat := sunMask% [
  "g116/7g42/7f7g11/7ff7ff7ffffffff7g35/dfffff9g23/dfffff5g11/5g167/dffffff7g22/dg12/dfff",
  "fdffffff5ffffdg17/97fffffdfffff5fffffdg53/dg16/5g35/dffbg141/dfffffffffbdg18/5ffffdg10",
  "/bfffffbf7g16/ddg118/dffffffdfffffffbfffffffffdg41/dffff7fffff3ffffffdg10/bdfbg86/bg17",
  "/bg74/3g25/bg18/7g35/7ffffffffbff7ffffbg23/bg17/bfffbg201/dg11/dg154/dg11/dffffffdffff",
  "dg17/dg12/dg16/7g29/7g11/75ffff7g11/7ffffffdg10/77g76/5g11/7ffffffdffff7fffff7g18/dg53",
  "/dg11/5f7g27/dg11/dfbfbg13/5g25/7fffffffff7f7fffffffbfff7fffffffffdg21/bf5g22/dg26/7g2",
  "6/7g17/3g35/77g22/7ff7g11/bfffffffffdf7ffdffffffdg10/57f7fffdg122/"]

/-- Packed bitset 50 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask50 : Nat := sunMask% [
  "g116/7ffefffffeg33/6g13/6ff7ff7g20/7ffeg20/dffefeg24/dffeff7g16/efffeg158/dffffff6g22/",
  "dg12/cffffdffefff5f7fffff3g14/97g11/5fffffcg10/5ffeg39/dg16/7ffffffdg31/bg122/7g18/dg1",
  "0/1g18/5ffff7g18/7fffffffffefffffffcg10/7g35/7g41/bg16/bg12/dffffffff7g15/eg29/eg11/dg",
  "16/7dg11/dfbg11/eg29/efffffffffefffffffefffffeg27/efeg25/eg27/eg29/3g25/ag18/7ffffefff",
  "eg26/7g10/efffeg43/bg55/dg51/bfffbg33/eg29/eg29/cg11/cg125/efeg23/6ffdg11/dg14/7g14/dg",
  "12/dfffffffffcfdfffffffffef6g27/efffffff7fffeg19/dg11/7g31/eg44/dg11/7ffffffdg29/dfffc",
  "g41/efffffffcfffffffefff5f7g27/cg11/dfbfeg13/7g17/efffffff6fffffffff6g13/6g29/efff7fff",
  "ffeg10/dfffffdg53/7g17/3fffff5ffeg26/77f7g20/7ff7ff7g11/dffffdfdf7fffffffffdg10/77ffff",
  "ddg122/"]

/-- Packed bitset 51 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask51 : Nat := sunMask% [
  "g152/bg35/bfffffbg29/dfffffbg17/dfffffdfffffdg11/dg167/dg23/bfffffdg12/dffffdffffffdff",
  "ffdg17/9ffffffdg11/dg53/dg16/dg35/9ffbg140/ddfffffffffbg24/dg10/bg24/ddg118/dffffffdff",
  "fffffbffffffffddg59/dg11/dg173/dg33/bg41/bg29/bg37/dfffbfdfbfbg13/dfffffffbg27/dg51/bf",
  "ffbg105/dfffbg41/bg36/bg59/dfffffdfffffdg11/dffffffdffffdg17/dg12/dfffffffffdg31/dg65/",
  "dfffffdfffdg29/dg24/dffffdg37/dfffffdfffdg41/dfffffffdg11/dg29/dg11/dg124/dg77/dg46/9d",
  "g30/dffffdg17/dfffffddg122/"]

/-- Packed bitset 52 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask52 : Nat := sunMask% [
  "g152/bg41/bffffffeg22/dffefeg24/dffeffdg16/efffeg43/dffffffdfffffdg23/dfffffbg41/9g10/",
  "bfffffdfdg10/dffffffeg22/dg12/cg34/9g29/dg32/efffffffffcg23/dg27/dfffbg139/edg64/effff",
  "fffcg57/eg60/dg23/deg29/eg11/dg17/dg11/dg123/eg49/dg11/dg45/efffeg13/ag23/eg47/9fffffe",
  "fffffffffefefefeg23/efffffffffcfffffffefefefeg37/bfffbg63/eg29/eg11/cg125/efeg14/dffff",
  "fdfffffdg41/dg12/dfffffffffcg11/efeg35/efffeg19/dg23/dfffdfffffcfffffffffeg19/cg11/eg1",
  "7/dfdfeg33/dfffdfdfffcg41/cfffffffcg11/dg29/cfffffffffdfdfffeg12/bg17/befffffffeffffff",
  "fffeg13/eg20/bffffffffefffffffffeg34/dffffffffeg50/dffeg43/bdg30/dg11/dg10/dfffffddg12",
  "2/"]

/-- Packed bitset 53 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask53 : Nat := sunMask% [
  "g116/bffbff7g29/3ffffffff7g11/7g26/bg23/bffffbbfffff3ffbffffffffbg10/b7g28/bg150/bffff",
  "fdfffff9g11/bg23/dg11/dg24/dg10/bg34/d9g16/ddffbf5ffffffdffbg26/bg10/59g17/dg38/7fffff",
  "fffdff7ffdg23/dg14/7g13/bbg10/7ffffffdg10/7fdg15/bdffff7dg28/7g35/7g17/5g11/5fffff5fff",
  "ff5g54/bdfffffffbfffffffdddg27/9ddfbg26/9dfffffffffdg17/3g29/3fffffbg11/bfffff7g29/bff",
  "fff3g12/7ffbff7fffff7ff7ff7g41/dg35/dg11/7ffbfbbg34/9bffbf5fffffbfff3fffffffbg23/bffff",
  "f1bg16/bddffffbffbg25/9bg10/dfdfffffffffbg25/dfffbg53/99fffffdffffdddfffdfffffbg17/9g2",
  "4/7ffff77fffff3ff7f77fffffbg10/3fffffb7ff7g13/77g23/bg23/7fffff7g17/dg11/dfffff7ff7ffd",
  "ff7fffdf7ffdg30/dffffdff7ffffffff7g11/7fffff7g22/d7ffffdg35/dg11/dg17/75dg10/7ffffdg11",
  "/7fdffff7ffffddffff5fdffff7g30/dfff5g35/dg11/5fdfffffffffdfffff7fdf7g27/dfffffffffdg17",
  "/7fdg16/bg17/7ff7fddff7f7ddf3fffffffbg17/dfffffffdfff19g11/bfffff9fffff3ff3g20/5fffff5",
  "ff7g38/dg14/7g14/9dfffffffff77ffff99g16/9fff7fffffffbfdfffffffffbg17/b9dg122/"]

/-- Packed bitset 54 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask54 : Nat := sunMask% [
  "g152/bg47/bg28/bbfffffbffbg19/bg329/dfffbfdg47/dg66/dfffffdg52/bbg46/bffffffdg162/dfff",
  "ffffbfffffffdddg28/dg29/9dfffffffffdg17/bg29/bfffffbg11/bg35/bfffffbg72/dg52/bg35/9fff",
  "ffdfffffbg35/bfffffbg19/dfffffffbg39/dg35/dg57/dg11/dfdg76/bg10/bfffffbg42/bg71/dfffff",
  "fdffffdg30/dg63/dg35/dg30/dg40/ddffffdg41/dg35/dg23/dfffffffdg29/dfffffffffdg19/dg16/b",
  "g22/dfffffffdg27/dfffffffdfffbbg17/9ffffffffbg68/dg29/9g17/9g30/dg28/9dg122/"]

/-- Packed bitset 55 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask55 : Nat := sunMask% [
  "g152/bg77/bffffffffbffffffffbg203/9g11/bg23/dg11/dg24/dg10/bg52/dfffffdfffffffffbg37/d",
  "9g17/dg77/dg29/bg17/dg28/bffffffdg162/dfffffffbfffffffdddg58/ddfffffffffdg269/9fffffdf",
  "ffffbg41/9g19/dfffffffbg39/dg35/dg71/dg93/bg90/dg11/dg11/dffffffdffffdg30/dg57/dfffffd",
  "g35/dg47/dg23/ddffffdg37/dfffdg35/dg11/dg11/dfffffffdg29/dfffffffffdg69/bg56/9ffffffff",
  "bg68/dg29/bg16/99g16/9g13/dg28/ddg122/"]

/-- Packed bitset 56 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask56 : Nat := sunMask% [
  "g200/bg28/bbfffffbffbffffffffbg346/dfffffffffbg104/dfffffdg202/dfffffdg330/dg35/dg16/b",
  "bg34/9bg46/bfffffbbg17/ddffffbffbg26/bg10/dfdg35/dg57/dg11/dfdg64/bg28/bg102/dg11/dfff",
  "fffdffffdg30/dg255/dg13/dfffffffffdfffffffdg29/dfffffffffdg36/bg40/bg30/bg17/9ffffffff",
  "bg98/9dg15/99g16/bg41/b9dg122/"]

/-- Packed bitset 57 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask57 : Nat := sunMask% [
  "g230/bfffffbffbffffffffbg203/9g11/bg23/dg36/dg10/bg58/dfffffffffbg56/dg47/dg59/bg17/dg",
  "12/dg15/bdg100/dfffffdg61/dg15/dddg27/ddg29/ddfffffffffdg275/dfffffbfffbg31/bfffffbg19",
  "/dffffbffbg26/bg12/dg35/dg57/dg11/dfdg93/bg102/dg11/dffffffdg35/dg57/dg41/dg155/dg13/d",
  "fffffffffdfffffffdg29/dfffffffffdg36/bg89/9fffffbg23/dg77/9dg15/99g16/bg13/dg27/bddg12",
  "2/"]

/-- Packed bitset 58 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask58 : Nat := sunMask% [
  "g152/bfffffbg35/bg35/bg17/bg11/bg28/bg23/bg24/dg17/9g11/bfffffbg14/bg20/9fffffdg11/bff",
  "bg32/bg17/bdffffdg29/9ffffffdg10/bg68/bg37/d9ffbg14/dg35/bfffffdg29/bfffffdg29/bg17/dg",
  "12/dg185/dg16/ddg59/dg137/dg47/dg75/bg29/bg11/bg25/dfff9fffbg15/dg33/9fdfffffffffdfdff",
  "fffffffbg25/dfffbfffbg45/dfffffdg105/bg90/dg11/dg11/dffffffdg22/dg12/dg41/dg10/bffffdb",
  "g40/dfffffdfdfffdg18/ddg15/dg13/dg10/dffffdfdg35/dfffdg47/dfdfffffdg11/dg29/dfffffffff",
  "dg35/bbg16/bbg14/bfffffffbg12/bg35/9g35/bg41/dg29/9dg15/b9g23/dffffffdfbg20/9fffffddg1",
  "22/"]

/-- Packed bitset 59 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask59 : Nat := sunMask% [
  "g152/bfffffbg71/bg233/bg17/bg42/dg79/bg37/d9g143/dg198/dg16/ddg59/dg137/dg47/dg105/bg3",
  "7/dfff9fffbg15/dg33/bg49/dfffbfffbg157/bg90/dg11/dg18/dg35/dg57/dg53/dg35/dg29/dfdg35/",
  "dfffdg47/dg19/dg29/dfffffffffdg36/bg17/bg149/dg29/bg16/b9g30/dfbg26/ddg122/"]

/-- Packed bitset 60 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask60 : Nat := sunMask% [
  "g152/bfffffbg35/bg35/bg107/dg29/bfffffbg14/bg20/9g53/bg17/bg35/9g124/dbg143/dg215/dg60",
  "/dg185/dg75/bg29/bg37/dfff9g55/dg51/bg252/dg11/dg18/dg22/dg12/dg107/dfffdg35/dg29/dfdg",
  "35/dfffdg55/dg11/dg29/dfffffffffdg36/bg17/bg35/bg71/bg41/dg29/bg16/b9g30/dfbg20/dfffff",
  "ddg122/"]

/-- Packed bitset 61 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask61 : Nat := sunMask% [
  "g158/bg71/bg17/bg215/bg17/bfffffdg36/dg10/bg233/bg17/dg12/dg185/dg16/dg60/dg291/bg41/b",
  "g19/dg47/dg35/dg165/bg90/dg11/dg11/dffffffdg35/dg57/dbg40/dg30/ddg15/dg13/dg15/dfdg35/",
  "dfffdg49/dg17/dg29/dfffffffffdg36/bg32/bg56/dg77/dg29/9dg15/b9g30/dg28/ddg122/"]

/-- Packed bitset 62 in the quad geo2r07neg z certificate. -/
noncomputable def certificateQuadGeo2R07NegZMask62 : Nat := sunMask% [
  "g152/bfffffbg71/bg29/bg77/dg29/bg20/bg38/bg35/bg17/bg161/bg125/bg17/dg215/dg60/dg185/d",
  "g75/bg29/bg11/bg29/bg103/dfffbg161/bg90/dg11/dg18/dg35/dg57/dg47/dg24/dg16/dg29/dfdg35",
  "/dfffdg67/dg29/dg46/bg17/bg149/dg46/b9g30/dfbg26/ddg122/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R07NegZMask0
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R07NegZMask1
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := certificateQuadGeo2R07NegZMask2
private noncomputable def m8 : Nat := certificateQuadGeo2R07NegZMask3
private noncomputable def m9 : Nat := certificateQuadGeo2R07NegZMask4
private noncomputable def m10 : Nat := (sunMask% ["g2592/"])
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R07NegZMask5
private noncomputable def m13 : Nat := certificateQuadGeo2R07NegZMask6
private noncomputable def m14 : Nat := certificateQuadGeo2R07NegZMask7
private noncomputable def m14c0 : Nat := certificateQuadGeo2R07NegZMask8
private noncomputable def m15 : Nat := (sunMask% ["g2592/"])
private noncomputable def m16 : Nat := (sunMask% ["g2592/"])
private noncomputable def m17 : Nat := certificateQuadGeo2R07NegZMask9
private noncomputable def m18 : Nat := certificateQuadGeo2R07NegZMask10
private noncomputable def m19 : Nat := certificateQuadGeo2R07NegZMask11
private noncomputable def m20 : Nat := certificateQuadGeo2R07NegZMask12
private noncomputable def m21 : Nat := certificateQuadGeo2R07NegZMask13
private noncomputable def m22 : Nat := certificateQuadGeo2R07NegZMask14
private noncomputable def m23 : Nat := certificateQuadGeo2R07NegZMask15
private noncomputable def m24 : Nat := certificateQuadGeo2R07NegZMask16
private noncomputable def m25 : Nat := certificateQuadGeo2R07NegZMask17
private noncomputable def m26 : Nat := certificateQuadGeo2R07NegZMask18
private noncomputable def m27 : Nat := certificateQuadGeo2R07NegZMask19
private noncomputable def m27c0 : Nat := certificateQuadGeo2R07NegZMask20
private noncomputable def m28 : Nat := certificateQuadGeo2R07NegZMask21
private noncomputable def m29 : Nat := certificateQuadGeo2R07NegZMask22
private noncomputable def m30 : Nat := certificateQuadGeo2R07NegZMask23
private noncomputable def m31 : Nat := certificateQuadGeo2R07NegZMask24
private noncomputable def m32 : Nat := certificateQuadGeo2R07NegZMask25
private noncomputable def m33 : Nat := certificateQuadGeo2R07NegZMask26
private noncomputable def m34 : Nat := certificateQuadGeo2R07NegZMask27
private noncomputable def m35 : Nat := certificateQuadGeo2R07NegZMask28
private noncomputable def m36 : Nat := certificateQuadGeo2R07NegZMask29
private noncomputable def m37 : Nat := certificateQuadGeo2R07NegZMask30
private noncomputable def m38 : Nat := certificateQuadGeo2R07NegZMask31
private noncomputable def m39 : Nat := certificateQuadGeo2R07NegZMask32
private noncomputable def m40 : Nat := certificateQuadGeo2R07NegZMask33
private noncomputable def m41 : Nat := certificateQuadGeo2R07NegZMask34
private noncomputable def m42 : Nat := certificateQuadGeo2R07NegZMask35
private noncomputable def m43 : Nat := certificateQuadGeo2R07NegZMask36
private noncomputable def m44 : Nat := certificateQuadGeo2R07NegZMask37
private noncomputable def m45 : Nat := certificateQuadGeo2R07NegZMask38
private noncomputable def m46 : Nat := certificateQuadGeo2R07NegZMask39
private noncomputable def m47 : Nat := certificateQuadGeo2R07NegZMask40
private noncomputable def m48 : Nat := certificateQuadGeo2R07NegZMask41
private noncomputable def m48c0 : Nat := certificateQuadGeo2R07NegZMask42
private noncomputable def m49 : Nat := certificateQuadGeo2R07NegZMask43
private noncomputable def m50 : Nat := certificateQuadGeo2R07NegZMask44
private noncomputable def m51 : Nat := certificateQuadGeo2R07NegZMask45
private noncomputable def m52 : Nat := certificateQuadGeo2R07NegZMask46
private noncomputable def m53 : Nat := certificateQuadGeo2R07NegZMask47
private noncomputable def m54 : Nat := certificateQuadGeo2R07NegZMask48
private noncomputable def m55 : Nat := certificateQuadGeo2R07NegZMask49
private noncomputable def m56 : Nat := certificateQuadGeo2R07NegZMask50
private noncomputable def m57 : Nat := certificateQuadGeo2R07NegZMask51
private noncomputable def m58 : Nat := certificateQuadGeo2R07NegZMask52
private noncomputable def m59 : Nat := certificateQuadGeo2R07NegZMask53
private noncomputable def m60 : Nat := certificateQuadGeo2R07NegZMask54
private noncomputable def m61 : Nat := certificateQuadGeo2R07NegZMask55
private noncomputable def m62 : Nat := certificateQuadGeo2R07NegZMask56
private noncomputable def m63 : Nat := certificateQuadGeo2R07NegZMask57
private noncomputable def m64 : Nat := certificateQuadGeo2R07NegZMask58
private noncomputable def m65 : Nat := certificateQuadGeo2R07NegZMask59
private noncomputable def m66 : Nat := certificateQuadGeo2R07NegZMask60
private noncomputable def m67 : Nat := certificateQuadGeo2R07NegZMask61
private noncomputable def m68 : Nat := certificateQuadGeo2R07NegZMask62

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [31759, 20, 59096, 22381, 25041, 50289, 22298, 141093, 101931, 40761, 137402, 28893, 70622,
    149829, 65808, 91495, 91504, 135881, 22640, 68329, 146629, 173664, 6957, 173951, 40991, 38507,
    225589, 27953, 28055, 42039, 25360, 59400, 28553, 164014, 158486, 129276, 50789, 120619,
    140280, 201860, 151792, 100730, 91584, 306, 125049, 120600, 151104, 124963, 692, 65144,
    156569, 73080, 50863, 86465, 23194, 1271, 34356, 162273, 30951, 97525, 128593, 25614, 18138,
    189784, 97858, 198265, 65318, 32072, 136266, 136735, 65180, 18376, 41330, 50954, 22920, 44996,
    84623, 43489, 59651, 113621, 25544, 98141, 7963, 17985, 981, 69061, 25709, 45084, 28569,
    164205, 1954, 172868, 99019, 42465, 23349, 206500, 121345, 84684, 101071, 38841, 214814,
    61049, 86424, 175567, 92566, 19867, 52548, 70891, 38597, 84474, 127524, 158525, 65393, 26014,
    175577, 140414, 34963, 65410, 35293, 100843, 92066, 194215, 96260, 127206, 225680, 179494,
    105902, 106551, 180959, 102282, 39928, 84848, 109228, 81626, 155797, 149859, 158546, 76962,
    89776, 65517, 138465, 35399, 89979, 195529, 154720, 129669, 61757, 35794, 101846, 130231,
    187880, 78866, 151269, 107394, 121686, 102975, 93068, 81442, 25713, 45635, 19675, 45312,
    113338, 2850, 121241, 162946, 66773, 45810, 38799, 102231, 206458, 151529, 151872, 183287,
    109116, 216070, 224432, 147758, 3089, 88087, 26682, 33813, 157296, 98321, 179749, 202030,
    187964, 64503, 52807, 115721, 11253, 134773, 98810, 85033, 54015, 19451, 224394, 2557, 155857,
    54130, 100855, 128992, 167356, 39208, 31058, 109469, 64545, 127702, 221418, 118804, 108130,
    53212, 11607, 70472, 35188, 134847, 47185, 23597, 32350, 157492, 54296, 145737, 125377,
    119576, 39300, 125869, 27004, 162341, 61427, 60883, 134253, 146554, 150556, 78850, 140502,
    157455, 178463, 106691, 183276, 52244, 138511, 11862, 130020, 32562, 102442, 118517, 52799,
    183333, 179999, 130069, 178465, 175706, 61934, 61964, 159826, 237266, 155220, 224400, 184321,
    65583, 203206, 93016, 113063, 109183, 68197, 113489, 126980, 112580, 237064, 96394, 71713,
    158654, 224485, 257511, 47920, 231458, 224499, 160823, 36757, 137098, 55883, 241074, 79305,
    224533, 160852, 55939, 69913, 131393, 135311, 143475, 93707, 198392, 245922, 93929, 196118,
    224585, 263954, 143833, 122913, 168190, 163555, 135372, 224655, 94012, 56402, 228468, 227066,
    250381, 37127, 224703, 165920, 116909, 212833, 116938, 153331, 215778, 249947, 37290, 236886,
    161230, 259835, 177552, 14474, 224780, 224784, 67508, 196236, 224835, 224854, 216871, 99126,
    220462, 264162, 67557, 5855, 5874, 189326, 246712, 191346, 225165, 166152, 258824, 163239,
    104587, 118986, 57055, 37574, 173411, 100285, 163964, 243364, 67624, 258429, 6413, 205071,
    181827, 250856, 139643, 252831, 33125, 132757, 202683, 208405, 224992, 195028, 209503, 216019,
    37791, 63374, 206173, 175728, 132887, 216712, 105030, 37802, 27645, 265420, 218550, 6642,
    172133, 163276, 117503, 172166, 221883, 247440, 196539, 226129, 172325, 149756, 161839,
    178101, 49760, 172373, 174904, 175007, 182142, 21931, 16477, 258266, 251832, 205408, 250023,
    192079, 234354, 203689, 209125, 264788, 124551, 30814, 162172, 68592, 80655, 149171, 198540,
    16730, 218313]
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 1, -2) (1, 1, 0) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [6786]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6786]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 1, -4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16815, 33551, 29135, 39778, 167688, 7038, 488, 168354, 22747, 70634, 97829, 33624, 59148, 7090,
    127410, 68974, 59279, 22665, 70699, 6988, 444, 100747, 141079, 8163, 64149, 68134, 168807,
    7415, 105857, 855, 69192, 63826, 59234, 59556, 167275, 147549, 17044, 7636, 7341, 157033,
    162928, 34458, 134117, 61292, 120712, 183005, 599, 59603, 50845, 50723, 91833, 97547, 18393,
    41352, 198287, 164571, 95879, 79612, 51096, 96040, 1027, 184590, 42381, 51113, 120816, 84637,
    239186, 193469, 164520, 2103, 10911, 53491, 52066, 45876, 77100, 115761, 53269, 69690, 23610,
    29014, 96922, 74156, 170704, 12090, 88035, 84794, 60741, 34121, 95891, 34541, 40996, 45040,
    17785, 45157, 25208, 113364, 140348, 119887, 69438, 134238, 142084, 151913, 146816, 43650,
    24384, 155822, 206031, 140428, 209324, 26027, 2306, 39904, 31582, 89761, 137887, 170474,
    136312, 219197, 18637, 8950, 137892, 23086, 189999, 66574, 11381, 68662, 35087, 256244,
    173147, 157477, 107831, 18705, 108682, 26905, 65550, 107107, 195054, 107612, 12043, 28593,
    108148, 79501, 190230, 2579, 4051, 130133, 35727, 35735, 142347, 99087, 209241, 5486, 104067,
    210390, 127255, 37241, 171617, 178784, 197889, 144457, 63137, 206669, 132668, 75841, 206726,
    132721, 206736, 75947, 75964, 132804, 228685, 153978, 196374, 211092, 243379, 132923, 113022,
    29340, 239585, 253853, 84003, 200003, 220983, 128560, 84149, 67897, 159970, 41961, 223538,
    50195, 70262, 192187]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 3, -4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [6786]
private theorem eq5 : m4 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [6786]
private theorem eq6 : m4 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [65, 22676, 24359, 40237, 7290, 78655, 59913, 29351, 42004, 38713, 70744, 80750, 45175, 90133,
    68431, 45143, 44862, 60006, 60301, 50913, 50764, 9160, 222635, 53227, 2640, 78220, 108812,
    68086, 84501, 46397, 86204, 81435, 141811, 18344, 34562, 115170, 207020, 217121, 8856, 92181,
    46598, 86257, 32154, 152152, 145505, 187397, 54127, 70443, 113240, 9561, 175956, 60628, 39222,
    164651, 79515, 66633, 96949, 168755, 78449, 144057, 123223, 79406, 206766, 189413, 226917,
    65711, 250747, 241400, 218289]
private theorem eq7 : m4 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 7, -8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [22530, 44170, 22676, 17310, 59162, 24359, 78655, 29351, 50913, 118263, 70744, 80750, 180919,
    90133, 25898, 100155, 45143, 90710, 175276, 34146, 218951, 207020, 222635, 9226, 187397,
    203733, 74166, 78220, 118294, 108812, 31330, 84501, 68423, 46397, 129335, 141811, 18344,
    115170, 60287, 60300, 60334, 8787, 9160, 45360, 2255, 92181, 46598, 164506, 86257, 170363,
    92322, 52995, 145505, 54127, 70443, 107369, 93342, 60629, 39222, 217195, 64575, 2640, 96949,
    153290, 78449, 249557, 79406, 256701, 226917, 65711, 6518, 57568, 146331, 63687]
private theorem eq8 : m4 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 5, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [16815, 22351, 44170, 22665, 59148, 68820, 17310, 22747, 97829, 22530, 145442, 127410, 59279,
    145, 444, 22676, 29417, 7341, 59603, 7724, 78655, 112835, 59556, 218951, 157033, 7356, 183005,
    68134, 89720, 8114, 102197, 44663, 63830, 91802, 162928, 34458, 18232, 61292, 65895, 60741,
    65926, 42381, 7636, 168807, 175276, 22854, 34121, 65855, 1132, 60300, 174442, 120712, 60029,
    198287, 8787, 164575, 192355, 45890, 66577, 101969, 129335, 66134, 51113, 45153, 91648, 96116,
    60334, 134458, 193469, 134238, 73178, 2103, 66105, 10907, 108937, 53491, 174312, 209324, 9226,
    29655, 92322, 115427, 61870, 125787, 180842, 60629, 35593, 109153, 203733, 30229, 11630,
    74123, 74166, 93073, 39271, 82613, 142079, 25523, 108812, 95891, 31330, 1027, 17568, 25208,
    78885, 176700, 127557, 65228, 121183, 142084, 9713, 45360, 146816, 45749, 68096, 24384, 45876,
    77078, 195344, 38672, 173046, 23086, 9806, 96862, 52995, 242808, 10341, 26832, 224372, 100309,
    107369, 93342, 11588, 23136, 107115, 108148, 82517, 79501, 195362, 190230, 23610, 4051, 54281,
    130133, 141290, 82142, 225340, 237165, 153290, 238477, 181635, 261543, 204796, 14482, 139410,
    161369, 230057, 217269, 182726, 57151, 256701, 163263, 144570, 225375, 111586, 225528, 238505,
    206766, 226917, 75964, 228685, 153982, 132874, 244466, 57568, 154986, 191679, 193198, 132923,
    29340, 146329, 90574, 202869, 220983, 220263, 172611, 84149, 255915]
private theorem eq9 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 1, -4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [6786]
private theorem eq10 : m9 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6786]
private theorem eq11 : m9 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [29135, 33551, 39778, 7038, 33624, 488, 167688, 70699, 6988, 70634, 7090, 100747, 64149, 1224,
    141079, 193449, 17044, 69192, 68974, 59162, 90710, 225270, 46393, 70744, 22953, 18345, 90133,
    84501, 184590, 100155, 17785, 50723, 170074, 120816, 50845, 167275, 134276, 115761, 95879,
    118294, 118263, 50530, 34541, 112336, 115170, 18393, 41352, 59801, 50764, 113364, 28926,
    119887, 151913, 43650, 115219, 2255, 8856, 115245, 26027, 197792, 71445, 69461, 164506, 77100,
    137892, 170363, 66574, 145505, 85046, 173147, 157477, 18705, 115786, 217195, 28593, 44051,
    170704, 35735, 96949, 144057, 99993, 197889, 205002, 206669, 75841, 200003, 63687, 223538]
private theorem eq12 : m9 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 3, -8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [79440, 28506, 24027, 33624, 6988, 16905, 31468, 70632, 17100, 70699, 43928, 7090, 100747,
    59162, 42010, 78575, 193449, 60761, 50845, 124900, 8319, 22822, 84501, 90710, 1224, 50715,
    167275, 78742, 70744, 184590, 100155, 18345, 50723, 900, 24331, 155682, 95921, 173031, 3011,
    25173, 118263, 30940, 7469, 34537, 17787, 22953, 170074, 33685, 125167, 7998, 45270, 121257,
    115219, 79789, 2255, 98182, 46535, 193670, 73342, 92114, 197792, 23372, 69461, 23430, 170363,
    127913, 196978, 2526, 35135, 157479, 18704, 18734, 67044, 129729, 44051, 175349, 119941,
    250570, 99993, 161328, 100229, 168234, 75841, 241337, 179910, 57505, 196410, 200003, 259319,
    172643, 223802, 196814]
private theorem eq13 : m9 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, 1, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [47, 187298, 179081, 44129, 22351, 91495, 43928, 68329, 145442, 192211, 44351, 38507, 167741,
    225589, 167690, 16905, 24075, 27953, 70632, 72411, 64060, 44415, 78658, 29203, 225605, 182929,
    128745, 65981, 39864, 112325, 218951, 29417, 96017, 63954, 42186, 17481, 50789, 112835,
    118698, 193227, 59603, 31931, 44623, 30940, 25909, 7998, 7356, 96213, 7227, 175276, 125167,
    100406, 158486, 44551, 129390, 170174, 175017, 183029, 34121, 1095, 25946, 193436, 189763,
    170155, 73080, 7469, 25709, 203966, 174425, 17950, 170074, 174442, 183212, 146806, 29594,
    78742, 180764, 184699, 31330, 38636, 136735, 119683, 95921, 129416, 89720, 66134, 136266,
    25544, 91802, 96116, 59830, 156602, 65877, 43949, 848, 128607, 34458, 23194, 78885, 25523,
    59801, 167904, 195210, 141859, 170319, 68096, 149349, 170458, 42632, 146693, 38841, 175765,
    101017, 156620, 9816, 29954, 45635, 23028, 45300, 65228, 179797, 45326, 134238, 19064, 91998,
    121226, 2850, 174597, 2172, 28137, 45749, 180874, 60935, 38954, 174612, 128916, 134261,
    120971, 68615, 100186, 46554, 92114, 73796, 140443, 8895, 45444, 42254, 101069, 29655, 203995,
    170484, 174684, 223590, 138121, 89776, 81640, 172842, 136755, 225616, 115489, 47339, 53621,
    175141, 73408, 9962, 10991, 129983, 80950, 149393, 120086, 174710, 109342, 180974, 31011,
    183318, 71559, 74317, 115427, 92927, 10343, 11403, 225452, 101846, 20382, 115288, 118779,
    18951, 78830, 19638, 135978, 119956, 78391, 175579, 125472, 142084, 52470, 213225, 214394,
    79789, 92167, 225680, 46535, 125310, 24625, 52142, 155793, 149859, 109073, 23430, 173046,
    26048, 53583, 25809, 92398, 96480, 174505, 98782, 71467, 52605, 134378, 20103, 206867, 20128,
    86547, 175120, 78981, 164945, 114510, 35328, 79662, 212489, 212404, 3112, 72502, 52239, 80977,
    77377, 195527, 92689, 2374, 102842, 35794, 242772, 74269, 99581, 47090, 106049, 47588, 85857,
    170533, 197626, 176884, 90987, 160110, 175331, 151191, 127905, 82401, 242808, 98810, 35872,
    61964, 52332, 237266, 11485, 73463, 108167, 41593, 93058, 39271, 141290, 81691, 170245,
    115326, 108871, 85684, 2789, 137985, 198351, 164364, 121183, 1737, 214377, 137887, 174479,
    51598, 54386, 78104, 184280, 198907, 35361, 10038, 11848, 163397, 96342, 20211, 163413, 53938,
    3909, 26853, 71598, 3983, 193716, 121530, 194774, 179267, 224372, 102006, 86792, 211311,
    54263, 88035, 67107, 142079, 31596, 126908, 38745, 155457, 204024, 121166, 86319, 78357,
    184471, 77155, 71122, 179980, 46931, 69583, 61870, 92505, 2609, 173231, 4065, 175349, 130345,
    103130, 225699, 257025, 103168, 74451, 62167, 233003, 114628, 115966, 259371, 258334, 217547,
    130622, 213429, 213451, 136413, 122461, 227578, 55169, 165292, 135079, 71844, 67192, 106874,
    55279, 130798, 188067, 177205, 256827, 116266, 146590, 36287, 223676, 225839, 85903, 142870,
    152513, 221582, 242439, 205736, 152842, 141516, 174752, 75084, 178710, 131207, 106125, 181439,
    55817, 203361, 193171, 223922, 158702, 131264, 262920, 193369, 252353, 183391, 225920, 160164,
    119270, 145994, 80200, 257899, 153092, 158717, 93747, 186129, 233427, 177447, 153105, 175385,
    36941, 177467, 99863, 228947, 21082, 198089, 103934, 197102, 143678, 156888, 14030, 227713,
    93887, 233473, 257964, 245922, 174102, 237165, 175197, 244326, 165850, 158827, 211539, 194616,
    75367, 99993, 234715, 180665, 197910, 197926, 225941, 149545, 225953, 80344, 228519, 131981,
    154890, 104374, 188133, 151657, 112662, 209730, 226771]
private theorem eq14c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [14875, 225990, 41638, 234267, 5907, 156964, 48898, 204951, 226010, 28291, 166154, 148623,
    153588, 37428, 211756, 204962, 197660, 163223, 6013, 106982, 212657, 226054, 169210, 236156,
    246758, 15115, 257838, 232585, 236941, 111459, 135530, 75759, 33075, 200509, 188164, 123764,
    94642, 67614, 15271, 262717, 168234, 123861, 191514, 63374, 21667, 49194, 175759, 257345,
    111672, 226079, 43325, 154986, 191677, 139899, 27701, 57629, 132978, 226086, 220402, 49421,
    202718, 240063, 175465, 242127, 149697, 30675, 199777, 240788, 133207, 135619, 255624, 226102,
    141620, 154332, 140931, 105220, 178017, 135666, 239104, 250333, 226129, 105263, 174213,
    141006, 89085, 133409, 15985, 58021, 87195, 161864, 160192, 76336, 21748, 246923, 58096,
    124348, 246128, 245025, 201705, 33437, 209079, 98910, 199962, 174969, 97810, 146329, 105538,
    243140, 235814, 226211, 173602, 178197, 201516, 178220, 201521, 251832, 159477, 126716,
    128732, 240872, 89538, 149171, 167071, 133996, 258078, 95755, 50199, 206256, 87333, 149211]
private theorem eq14c450 : m14c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1,
  0) c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -1, -2) (1, 1, 0)
  (c14c0 ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [6786]
private theorem eq15 : m14 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -1, -4) (1, 1, 0) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [6786]
private theorem eq16 : m14 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -3, -4) (1, 1, 0) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [31759, 16815, 22373, 63830, 44170, 22298, 149831, 22640, 70622, 33558, 221314, 17154, 141095,
    80694, 24027, 145, 146629, 189636, 68820, 17310, 173664, 67973, 31225, 63859, 59291, 44451,
    42010, 444, 44262, 89677, 22665, 28893, 7297, 97829, 127425, 28051, 164014, 7341, 201250,
    91584, 828, 134420, 692, 8322, 44724, 84474, 59556, 124900, 167758, 758, 127453, 65926,
    125049, 105857, 51452, 155682, 25647, 45084, 44988, 91648, 65895, 102197, 113621, 44996, 1271,
    60029, 120688, 29517, 41330, 65939, 42381, 18345, 81477, 1151, 96176, 64077, 84592, 33685,
    172886, 73503, 73518, 98182, 183679, 19833, 39034, 167989, 67016, 109399, 61874, 109551,
    101969, 50963, 32072, 22953, 98141, 81491, 176700, 42561, 162341, 73178, 23302, 9713, 113604,
    118325, 92076, 174312, 146554, 172915, 106551, 138058, 73811, 77078, 195344, 109228, 92322,
    89849, 225301, 53601, 23457, 46816, 20043, 175612, 226607, 73909, 3782, 96772, 92807, 157329,
    53933, 32622, 66519, 26832, 54013, 53041, 74166, 93073, 82613, 39300, 130246, 85877, 108812,
    18232, 1132, 45153, 1224, 59651, 128838, 51523, 102368, 53491, 98249, 24384, 138344, 42465,
    45890, 120427, 92566, 66407, 19924, 179364, 129911, 178447, 28961, 9986, 179209, 101162,
    84930, 3245, 47112, 179538, 121488, 47604, 74031, 3876, 88126, 130207, 34876, 52995, 68662,
    85033, 39116, 61934, 26865, 107359, 19451, 44051, 38873, 121686, 142339, 82142, 27004, 190891,
    226362, 143265, 114751, 199284, 179589, 226672, 261586, 247363, 107988, 75246, 216942, 224585,
    5486, 14207, 101807, 131768, 261543, 98060, 37337, 94152, 161367, 226394, 14622, 196251,
    149563, 48835, 6087, 6100, 101447, 97167, 173398, 242554, 179910, 98670, 193198, 226410,
    247218, 173481, 133105, 101544, 234759, 236597, 245856, 227913, 98712, 234319, 199931, 252942,
    27823, 197740, 129208, 227948, 218249, 90574, 162172, 16679, 89593, 95729, 58992, 16777,
    248964]
private theorem eq17 : m14 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -1, -4) (1, 1, 0) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [70273, 20, 59096, 25041, 65808, 44663, 59279, 50289, 42039, 124871, 25147, 59368, 18138, 39778,
    68974, 101931, 25614, 24044, 183705, 30951, 44146, 50863, 46061, 151529, 22676, 22822, 64116,
    1066, 43489, 7202, 120712, 17382, 122265, 81626, 175706, 47185, 3574, 113489, 11743, 46334,
    165824, 232732, 187271]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -1, -8) (1, 1, 0) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [70273, 22274, 65808, 124871, 77915, 23970, 17050, 91741, 25147, 44146, 167812, 197509, 18138,
    24044, 59368, 140329, 59495, 42039, 39778, 50496, 135888, 169953, 129316, 72778, 137686,
    25614, 30888, 17382, 151529, 17008, 168890, 16892, 64279, 24541, 38725, 7202, 168924, 30951,
    68356, 8805, 146705, 172821, 92304, 230407, 52864, 170671, 211339, 51483, 22822, 64267, 50954,
    25877, 98156, 25929, 19675, 213276, 197968, 46061, 175553, 9329, 167962, 61629, 154701, 32277,
    107059, 159121, 10253, 3901, 93286, 119577, 100193, 179823, 209406, 174730, 158034, 143850,
    33323, 21800, 223764, 16437, 232732]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -3, -8) (1, 1, 0) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [20, 59096, 25041, 59279, 23970, 6988, 306, 59162, 70699, 44663, 137402, 42039, 183005, 33624,
    25173, 42342, 189784, 65808, 50723, 167275, 25614, 68134, 28555, 22676, 129335, 65855, 50863,
    60761, 38902, 30951, 154629, 151529, 18183, 7957, 25877, 84501, 112375, 102179, 43489, 120712,
    60334, 22854, 198287, 198771, 69449, 193670, 3011, 81626, 35135, 47185, 3574, 54296, 82122,
    3634, 71713, 122913, 100229, 27645, 155001, 144768, 16437, 85628, 16730]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -1, -8) (1, 1, 0) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [70291, 25041, 6843, 23970, 39778, 17044, 17179, 273, 25129, 31422, 6988, 59162, 135888, 70317,
    25064, 30888, 30913, 197509, 16917, 23156, 50659, 59495, 25173, 64279, 38902, 38725, 17382,
    119014, 167275, 125031, 22805, 120712, 168924, 64309, 68134, 97524, 18183, 42236, 25877,
    17787, 60761, 24541, 129316, 25929, 102101, 26392, 8805, 179743, 69449, 154629, 121314,
    184799, 217015, 35832, 52864, 26798, 11961, 92533, 22676, 64267, 1000, 141750, 102179, 18376,
    68313, 17794, 198771, 174586, 24368, 113849, 113316, 189863, 125552, 45876, 195401, 175553,
    179875, 84714, 230407, 32277, 170576, 115566, 53983, 180128, 10322, 47185, 11709, 82122,
    144137, 100229, 224870, 118201, 213993, 33323, 223764, 16437, 85628, 90614, 16730]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -3, -8) (1, 1, 0) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [16815, 16867, 59109, 22274, 23970, 29124, 63830, 39778, 67973, 273, 25064, 68788, 30888,
    221314, 80696, 59495, 25147, 17044, 167812, 22805, 24027, 135888, 385, 68820, 168890, 22665,
    31422, 59291, 28893, 135864, 169953, 28051, 72379, 22418, 213124, 91741, 79752, 81347, 137686,
    147516, 39849, 7520, 140329, 167758, 84333, 932, 59956, 40770, 17382, 125049, 168924, 65895,
    8322, 64267, 91853, 129316, 72778, 102101, 124900, 86254, 51452, 155682, 86052, 18232, 38894,
    22953, 34335, 68313, 206405, 25647, 97524, 42236, 1000, 64279, 188652, 50862, 91648, 38725,
    120688, 151809, 41222, 118265, 32072, 18345, 24331, 24541, 25452, 26392, 213276, 3278, 52864,
    65926, 900, 44988, 1224, 44927, 1251, 60029, 8805, 73518, 121912, 217322, 121361, 230407,
    46142, 168056, 109399, 157329, 180128, 82122, 109551, 93073, 51483, 23156, 60038, 141750,
    7636, 102179, 45153, 33685, 25929, 41350, 197509, 193637, 163700, 68356, 73178, 2121, 9713,
    140362, 113600, 61514, 52521, 39034, 89853, 96176, 51618, 225301, 53601, 167954, 29824, 11004,
    113402, 32277, 101231, 170576, 92430, 19359, 35832, 216303, 130207, 93286, 168730, 53983,
    52304, 10322, 54013, 82111, 62078, 93137, 45610, 101969, 40543, 2682, 120359, 61309, 51917,
    200880, 129513, 9643, 227402, 81513, 1914, 42561, 42434, 129851, 121845, 113849, 65414,
    162946, 108885, 69449, 52051, 98182, 46468, 8856, 125552, 73342, 45890, 138058, 29997, 52186,
    61033, 19833, 60507, 155233, 175553, 42217, 87722, 138143, 46098, 179874, 101648, 155344,
    129934, 107301, 32499, 101162, 84930, 3245, 125680, 215969, 24689, 100526, 125349, 187869,
    26865, 142232, 224392, 2580, 112576, 126994, 119577, 92524, 30254, 228248, 213411, 207517,
    12730, 163458, 113531, 179823, 209406, 176006, 139126, 175788, 226540, 237146, 43076, 67419,
    110897, 5486, 143850, 136180, 14207, 139383, 244960, 101807, 100650, 100229, 173388, 37531,
    260764, 67624, 253766, 124108, 179910, 113700, 216999, 212711, 15571, 144768, 156526, 156188,
    133105, 265431, 186847, 234759, 213993, 57757, 163901, 158179, 222311, 97331, 227913, 95321,
    234319, 145047, 146296, 97807, 227948, 16437, 90574, 146348, 84129, 89595]
private theorem eq22 : m14 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -3, -4) (1, 1, 0) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [70273, 31759, 39799, 149831, 77915, 163975, 42010, 44146, 33558, 17310, 189636, 17070, 179133,
    97829, 7341, 180174, 34572, 105857, 89677, 17008, 24044, 79718, 23208, 170207, 30951, 50496,
    31225, 42039, 64077, 44996, 45105, 25614, 127453, 176700, 19675, 113489, 16892, 108812, 25901,
    98156, 1151, 81491, 170220, 46434, 2965, 179364, 188840, 23457, 138416, 47376, 3901, 10308,
    61918, 61934, 10735, 170671, 211339, 174730, 179589, 158034, 155548, 261543, 144137, 254391,
    236962, 245856, 265194, 58451]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -5, -8) (1, 1, 0) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [30839, 31759, 44108, 77892, 68781, 149831, 39799, 77915, 17008, 33558, 81335, 170041, 17290,
    24044, 33649, 115115, 72847, 25616, 63947, 229765, 187725, 125031, 170207, 113489, 50496,
    79718, 34572, 98156, 179862, 155329, 138416, 47376, 174531, 2563, 10735, 85772, 224953,
    175439, 213936, 89628]
private theorem eq24 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (3, -7, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [70291, 25041, 16917, 42010, 149831, 59162, 28414, 31225, 44451, 163975, 50338, 22640, 89677,
    39890, 17310, 51096, 33649, 189636, 28525, 167275, 70622, 7341, 51124, 17154, 174485, 100388,
    187725, 64077, 108812, 17976, 70336, 196905, 125031, 117807, 11709, 63863, 134420, 41330,
    25877, 45105, 120752, 114284, 60300, 81491, 820, 248581, 167368, 149300, 1977, 155479, 24368,
    77056, 35301, 92076, 98249, 174312, 19748, 195344, 169495, 189970, 61049, 84714, 134392,
    47041, 173091, 86589, 81999, 68662, 159145, 61918, 61934, 121686, 213507, 179589, 264826,
    194630, 144137, 224953, 29117, 206769, 247052, 67897]
private theorem eq25 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -5, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [70291, 25003, 77892, 25041, 33532, 68781, 42305, 42010, 28414, 44451, 31225, 17008, 28908,
    28525, 70932, 146798, 33649, 100755, 25616, 39890, 24044, 17154, 174485, 40310, 167275, 59300,
    61273, 51096, 108812, 41245, 72847, 66565, 22676, 63947, 25901, 96226, 17375, 125031, 212505,
    90099, 63863, 7957, 120752, 114284, 98156, 120816, 179847, 17647, 91965, 24368, 3700, 2935,
    35301, 147883, 45845, 163737, 23372, 195344, 61049, 81195, 129911, 66828, 84714, 134392,
    130000, 47045, 20343, 61918, 157456, 248994, 77444, 213507, 213536, 37790, 100698, 175439,
    50053]
private theorem eq26 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (1, -7, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [31759, 63733, 70301, 167117, 22381, 29351, 22298, 141093, 44170, 28506, 17310, 33624, 70699,
    70579, 6988, 59148, 59162, 64024, 64060, 25368, 70634, 97829, 192221, 44440, 59279, 42039,
    28555, 444, 72409, 41106, 167778, 24075, 29203, 17044, 50650, 44639, 234023, 201860, 100747,
    100730, 225270, 34295, 124894, 84333, 203146, 119830, 681, 63954, 59556, 50764, 31798, 44531,
    218951, 31857, 73057, 136747, 80750, 45153, 7998, 91675, 59719, 192236, 8099, 7636, 50723,
    90710, 8178, 198287, 68134, 134117, 100155, 136735, 120712, 127453, 78655, 187359, 72893,
    72989, 107594, 129335, 41350, 167275, 100972, 24359, 108812, 51113, 45040, 115170, 18368,
    65051, 25713, 46393, 17787, 168807, 60287, 120816, 758, 187384, 943, 90727, 201854, 128607,
    45084, 184590, 29219, 18393, 207020, 179955, 34450, 25898, 34582, 81491, 120841, 59830, 23194,
    69061, 22854, 179494, 71445, 134458, 71394, 146816, 107279, 53491, 45377, 100835, 99019,
    134276, 92181, 219156, 65429, 146705, 45524, 44996, 84501, 77190, 162341, 108550, 188329,
    155814, 96260, 173031, 134261, 8895, 134308, 51821, 91915, 23372, 164478, 77074, 206506,
    134683, 175553, 219197, 76962, 89776, 92305, 40678, 107097, 28926, 179797, 174587, 2103,
    121241, 45347, 113891, 162944, 97984, 204012, 45751, 2255, 209324, 105934, 193670, 138366,
    168958, 100994, 92253, 195344, 109228, 149859, 99260, 8950, 223590, 96446, 8973, 246328,
    106691, 138485, 82305, 89979, 129655, 190204, 242772, 136908, 134773, 114580, 61842, 3983,
    11961, 54127, 70443, 157477, 118806, 108130, 203733, 69690, 47178, 69234, 86107, 96922, 11799,
    71348, 142339, 182242, 81553, 176845, 26140, 9417, 30995, 10951, 88065, 230407, 151181, 20103,
    9986, 146678, 226607, 114510, 11048, 79003, 118482, 102539, 65509, 150368, 69556, 136655,
    164775, 147668, 113430, 182424, 10208, 118541, 29858, 109365, 20264, 106075, 92486, 93286,
    96862, 225291, 10341, 190319, 169015, 61870, 26832, 193712, 122025, 108124, 35135, 135937,
    218386, 155216, 128992, 125787, 18734, 23136, 107107, 113673, 65569, 28593, 108148, 10636,
    82523, 79501, 107390, 109183, 23610, 82588, 80807, 42534, 18866, 141133, 85877, 27000, 142079,
    115219, 119228, 134690, 179875, 179360, 73399, 174505, 29795, 86616, 222170, 114402, 20043,
    82163, 140465, 175612, 80946, 159821, 11024, 53749, 215969, 175300, 180974, 11324, 19360,
    26798, 158937, 86588, 26245, 180128, 96359, 18687, 163382, 113471, 224392, 100309, 185405,
    18694, 70462, 190212, 234120, 125825, 41593, 112580, 130149, 217233, 158658, 116636, 75116,
    79264, 159257, 224485, 108330, 137090, 135247, 253349, 145963, 240503, 212187, 265090, 193391,
    216432, 5248, 77724, 98463, 27371, 143509, 226672, 153134, 103916, 198089, 203803, 48313,
    163546, 56247, 225340, 143815, 197878, 209241, 5486, 175197, 93948, 196144, 165857, 223046,
    224703, 140798, 161125, 37159, 249557, 114056, 37188, 116909, 32903, 169796, 144057, 37282,
    260125, 123255, 155553, 139379, 194384, 237322, 131782, 14482, 116993, 234715, 194425, 197183,
    48669, 100229, 196251, 137173, 225978, 75461, 64829, 56709, 117088, 119644, 154890, 132031,
    245397, 198154, 242520, 178853, 226771, 177765, 242980, 100918, 63034, 5847, 175228, 118956,
    264184, 132186, 33050, 213822, 148623, 235051, 246075, 148626, 240001, 209750, 151432, 132394,
    94587, 21546, 238440, 98548, 168799, 148759, 31630, 117344, 218974, 144457, 205009, 99302,
    208292, 6369, 163263, 72211, 169853, 126378, 161632, 226890]
private theorem eq27c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [106260, 132668, 181825, 75841, 186640, 30612, 226896, 233972, 226917, 104961, 206399, 154067,
    49220, 227008, 117503, 179669, 132923, 113022, 227829, 240067, 175078, 246868, 246894, 227879,
    174192, 253119, 236597, 172244, 205670, 133218, 95256, 111788, 133273, 87149, 140925, 173489,
    140935, 178017, 57937, 76230, 197667, 154376, 226159, 174893, 189036, 237003, 230969, 189120,
    141012, 58060, 202778, 220542, 215697, 137610, 146331, 206229, 40737, 239610, 245740, 192061,
    201548, 205432, 231758, 192065, 200003, 166961, 162047, 128560, 234364, 200047, 158317,
    255835, 89424, 248945, 38312, 22037, 205490, 182909, 156350, 147316, 30810, 145330, 84149,
    124648, 146783, 89595, 208708, 223538, 218313, 87347, 230655, 124801]
private theorem eq27c450 : m27c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1,
  0) c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 1, -2) (1, 1, 0)
  (c27c0 ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [16815, 33551, 39778, 169382, 63830, 25041, 7024, 22676, 68974, 137402, 101931, 76872, 50289,
    164000, 38507, 30913, 65808, 7090, 40991, 135881, 488, 173664, 44262, 221314, 64002, 42010,
    17154, 91504, 193206, 141079, 151792, 124963, 120619, 158460, 28055, 73028, 64149, 72704,
    105857, 69192, 118294, 79612, 86465, 125049, 34146, 8163, 8322, 41047, 78220, 17592, 44862,
    688, 50913, 151104, 168899, 189784, 306, 51096, 129260, 113049, 248487, 59783, 28569, 38597,
    7963, 17568, 65318, 65855, 50863, 81442, 18138, 193469, 45876, 95879, 60204, 24509, 84623,
    91833, 981, 84474, 59603, 855, 66773, 140418, 170232, 101071, 206458, 23542, 138235, 41606,
    54281, 34121, 30940, 68423, 17985, 59693, 60006, 60301, 155382, 98204, 175579, 9160, 142084,
    35265, 174003, 1737, 92115, 150556, 52143, 164506, 77100, 198357, 19867, 101021, 101128,
    19315, 121964, 53933, 175704, 87956, 237266, 187397, 170700, 180919, 122122, 64595, 107394,
    129779, 53460, 170704, 34541, 141811, 164205, 1271, 84637, 198265, 164520, 69438, 134238,
    2068, 172868, 114460, 151913, 65410, 185003, 127206, 225680, 195474, 52109, 23349, 2306,
    46598, 45982, 121345, 86257, 89761, 158546, 233927, 46814, 9907, 52212, 138408, 77284, 69516,
    138175, 47041, 20200, 20227, 42493, 3302, 33846, 10224, 202033, 92479, 71557, 88126, 23529,
    145505, 173147, 82426, 54130, 100536, 157364, 65550, 60628, 39222, 19491, 35188, 10576,
    203208, 90158, 113489, 122399, 145737, 66633, 44066, 176924, 35735, 160947, 143705, 143954,
    206613, 212833, 127255, 224734, 79406, 249589, 180665, 197889, 156921, 5747, 161369, 230057,
    227050, 111219, 209865, 205859, 253373, 243688, 245678, 6111, 243556, 208175, 132477, 75760,
    6413, 144549, 205071, 33125, 63356, 260158, 75964, 65711, 132804, 153978, 196374, 57568,
    172133, 211092, 233769, 205178, 206966, 57697, 198619, 240788, 163901, 257632, 206214, 251832,
    206249, 146354, 220983, 162172, 50072, 159970, 16789]
private theorem eq28 : m27 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20, 59096, 58, 29135, 65, 40761, 17099, 70622, 33636, 40278, 225589, 22640, 129416, 51231,
    168364, 22438, 31491, 30951, 50530, 890, 136266, 175830, 164571, 100855, 23124, 53212, 28893,
    86204, 97547, 239186, 34205, 50845, 190062, 222635, 26027, 137482, 42222, 138393, 174265,
    187880, 11530, 224400, 113240, 115769, 26905, 9561, 65557, 53269, 195054, 70472, 134847, 4051,
    74156, 227066, 144100, 225421, 247440, 76493, 41961]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 7, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20, 59096, 29135, 40761, 146629, 145442, 225589, 70622, 40278, 29417, 22640, 113621, 22665,
    66134, 91802, 50845, 74130, 22920, 50530, 136266, 59651, 175830, 30951, 164571, 100855, 23124,
    53212, 157492, 28893, 40310, 18345, 25544, 112336, 97547, 65180, 222635, 26027, 174479,
    137898, 170363, 92566, 93342, 224400, 11541, 64545, 127702, 65557, 53269, 217195, 4051, 74156,
    74166, 88035, 227066, 256701, 225421, 132887, 163276, 63687, 58933, 41961]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 5, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20, 59096, 58, 29135, 65, 40761, 24014, 17099, 40239, 33980, 33636, 7871, 107144, 40278, 22640,
    68820, 51017, 124900, 175816, 22409, 180715, 31491, 51231, 53348, 44216, 168364, 22438,
    136266, 24331, 184645, 50845, 251629, 164571, 50530, 192256, 86204, 137831, 34205, 203414,
    175830, 8296, 2904, 214785, 174479, 42222, 40560, 138393, 170363, 92341, 32683, 113240,
    115769, 29009, 74156, 164686, 68742, 144100, 206686, 240282, 196730, 256572, 76567, 41961]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 7, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [58, 221, 24014, 44216, 25003, 107144, 22640, 17099, 89677, 22409, 44344, 40278, 33636, 7871,
    68820, 51017, 124900, 65826, 31491, 29417, 180715, 150477, 193231, 50845, 189795, 41060,
    53348, 50530, 24331, 24541, 184645, 42186, 8296, 174479, 167989, 190175, 24757, 53212, 28893,
    80694, 200690, 86204, 18345, 137831, 119014, 175830, 157433, 127557, 194483, 214785, 197792,
    201333, 179161, 170363, 79981, 106744, 73609, 109234, 211213, 43753, 11522, 32683, 23124,
    29009, 110753, 111006, 68742, 144100, 180636, 206998, 265443, 6127, 132757, 240282, 133073,
    38228, 256572, 231772, 76567, 58933, 41959]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 5, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [16815, 22222, 63830, 25041, 221, 25003, 22676, 7038, 28893, 38507, 22530, 22640, 146629, 306,
    145442, 105820, 44216, 40991, 42010, 30913, 27953, 44451, 221314, 25129, 44262, 25173, 180715,
    64002, 7297, 70622, 89677, 68820, 17154, 28055, 112835, 227119, 97619, 31225, 1224, 127425,
    151792, 65318, 193231, 29417, 188296, 41060, 168899, 8114, 113621, 65855, 91802, 59651,
    125049, 59603, 127405, 65895, 25332, 7957, 7469, 60761, 42186, 18138, 63859, 65939, 17568,
    120688, 193469, 189952, 101969, 34121, 64077, 38597, 42381, 38885, 22953, 18345, 24331, 59693,
    81442, 60029, 42434, 175579, 142084, 151913, 194483, 174289, 45876, 149351, 170363, 151249,
    28569, 184699, 41330, 200690, 50530, 42342, 60170, 121183, 8787, 2149, 38952, 79789, 192355,
    197792, 42632, 174479, 158546, 9806, 96176, 92383, 81067, 253388, 217015, 73926, 53933,
    237266, 179552, 78866, 24757, 170700, 53212, 109153, 180919, 217195, 10596, 74097, 54281,
    82122, 3634, 18183, 98141, 1271, 59801, 78885, 42561, 18497, 129572, 127557, 26454, 34963,
    45360, 65410, 176812, 146554, 115245, 23349, 61049, 92562, 180486, 19924, 164708, 69512,
    138175, 179213, 3247, 47041, 3302, 109399, 35069, 227270, 9508, 225452, 178465, 183358, 61918,
    61934, 43753, 54130, 35593, 138235, 121600, 47185, 74123, 74166, 121686, 67107, 227296,
    179589, 5296, 201409, 110753, 163845, 14030, 143705, 197125, 237165, 250570, 182664, 14248,
    56457, 144024, 79406, 161328, 56575, 265443, 245678, 161525, 210852, 209775, 63200, 6413,
    231127, 33125, 132757, 75964, 132887, 223295, 57568, 163276, 30629, 29340, 105118, 205178,
    247566, 203064, 220983, 203687, 231772, 63687, 58738, 162172, 248964]
private theorem eq33 : m27 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [59096, 20, 39778, 137402, 50289, 164000, 488, 127410, 225589, 141079, 124963, 692, 120619,
    140280, 22665, 135881, 124941, 40761, 173664, 50845, 107192, 69192, 86465, 50913, 34146,
    151104, 164571, 65808, 51096, 136266, 17985, 50863, 129260, 25208, 189784, 65228, 98204,
    10907, 127206, 129599, 29655, 100855, 19491, 122122, 157492, 41606, 64595, 22747, 78220,
    60741, 95879, 59783, 68423, 18232, 66134, 25544, 17592, 65180, 25709, 158525, 73165, 69438,
    134238, 172868, 35265, 225680, 46598, 77100, 206458, 19867, 145505, 173147, 170609, 82426,
    127702, 65550, 108056, 35188, 64575, 151269, 122399, 145737, 53460, 170704, 71713, 227066,
    153290, 227207, 212833, 192928, 224780, 5747, 230057, 107632, 205071, 225530, 206214, 220263]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 3, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [137402, 50289, 87399, 145, 31468, 98127, 65808, 164014, 127410, 225589, 135881, 692, 124941,
    22665, 124900, 189636, 120619, 140280, 89720, 173664, 86465, 25735, 8322, 174409, 175017,
    183029, 900, 1343, 170153, 65228, 80694, 25523, 95879, 50863, 33685, 25709, 25909, 84474,
    189784, 102197, 189763, 158525, 134238, 10907, 29655, 167989, 85033, 19491, 157492, 93073,
    22747, 78742, 18232, 66134, 164205, 1132, 1319, 91648, 96116, 175268, 45270, 248510, 73178,
    172868, 2172, 66773, 127206, 1737, 156766, 46554, 121345, 206458, 19867, 206465, 9816, 225301,
    188840, 46816, 3805, 121986, 92465, 47604, 43684, 127913, 155871, 127702, 10535, 35188, 85758,
    92505, 145737, 35242, 101871, 93135, 158717, 194207, 234182, 143727, 224585, 207958, 227066,
    153290, 212833, 116938, 230057, 94219, 232792, 107632, 111567, 205071, 225530, 57505, 27645,
    173481, 249282, 16402, 206214, 214227, 259319, 220263, 244017, 196814]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, 1, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [167716, 39778, 137402, 87399, 22409, 42329, 169382, 114174, 38491, 50289, 193206, 33636,
    164014, 488, 141079, 107192, 107144, 65808, 120619, 51017, 179847, 65826, 25735, 98127, 76899,
    51096, 150477, 175830, 8296, 125, 17592, 1343, 33685, 84474, 113049, 46598, 155242, 23542,
    173664, 80694, 95879, 164205, 40310, 86465, 60006, 129260, 84637, 73028, 129851, 73165, 69438,
    134238, 189935, 2239, 189863, 1737, 194502, 121345, 86257, 89761, 206458, 19867, 174265,
    179457, 188840, 9907, 20200, 20227, 42493, 121986, 92479, 127913, 24433, 60628, 129729, 19491,
    35188, 122122, 85758, 203208, 206613, 192928, 217230, 6395, 216193, 194965, 160183, 189480,
    206204, 146354, 154490]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 3, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [167716, 137402, 87399, 22409, 42329, 31468, 169382, 38491, 114174, 65826, 127410, 76850, 488,
    76899, 179847, 140280, 51017, 150477, 25735, 107144, 98127, 59357, 183029, 124941, 8296,
    151690, 59446, 51096, 40879, 33685, 84637, 84474, 207057, 175017, 129851, 189935, 121012,
    46598, 78951, 53041, 187878, 147978, 23542, 125, 22747, 78220, 66134, 900, 1343, 91648, 96116,
    175268, 45270, 18127, 73028, 34649, 73178, 189863, 156766, 46554, 34976, 194502, 29655,
    155242, 206465, 89853, 179457, 225301, 20211, 20227, 42493, 121986, 90028, 32613, 127913,
    173141, 170609, 192452, 82457, 19491, 122122, 164670, 85758, 103975, 252436, 196074, 161040,
    231969, 232792, 112781, 227776, 132804, 133261, 85987, 214227]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 1, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [16815, 167716, 58, 169382, 39778, 24014, 63830, 107144, 76872, 221, 7024, 114174, 101931,
    64970, 59468, 50289, 22409, 44216, 33636, 33980, 40991, 31422, 127135, 44344, 98127, 125,
    64002, 65826, 488, 30913, 158460, 89677, 124963, 51017, 89715, 40278, 76899, 78596, 40473,
    7871, 17916, 41060, 73028, 59603, 31930, 203414, 8296, 60170, 42010, 119014, 17547, 175830,
    97929, 180715, 41047, 51096, 17592, 150477, 34130, 200638, 175816, 113049, 118294, 65855,
    24331, 81442, 97619, 60204, 24541, 137831, 42342, 23431, 101969, 22829, 200690, 24509, 17568,
    164205, 44862, 60301, 129260, 198265, 194483, 189935, 174003, 80855, 189863, 1737, 60977,
    92115, 197792, 40033, 189952, 46598, 45999, 169495, 101071, 174479, 160082, 42222, 170363,
    92210, 19924, 106744, 190175, 157329, 39086, 19407, 175704, 61934, 64535, 43753, 147811,
    24757, 243712, 90158, 68403, 50530, 31491, 192256, 42381, 84592, 34541, 141811, 60006, 141205,
    18497, 69438, 214785, 118325, 26513, 23349, 121345, 81550, 151991, 9811, 92355, 79981, 233927,
    198237, 9907, 52620, 52212, 73609, 53933, 211213, 114592, 145505, 178465, 24433, 71606,
    170609, 179553, 11530, 54130, 113240, 23542, 60628, 180919, 122122, 203208, 107087, 201409,
    110753, 5442, 158808, 135354, 128147, 209970, 206613, 231969, 227132, 111006, 68742, 216539,
    144032, 192928, 78258, 156059, 206998, 204889, 265443, 148517, 243688, 186437, 6111, 6127,
    150326, 174877, 106242, 191411, 209775, 6413, 104849, 240282, 206944, 229611, 148790, 205178,
    76090, 206966, 133073, 149720, 28324, 250696, 198619, 205935, 197329, 85514, 16426, 196730,
    169881, 146354, 202883, 38228, 154474, 76567, 244031]
private theorem eq38 : m27 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [33551, 68974, 164000, 7090, 25041, 17154, 173672, 22438, 63820, 22727, 69192, 65808, 167207,
    38507, 28569, 86204, 86465, 84474, 8163, 187760, 176793, 2239, 221022, 206458, 138235, 50387,
    44262, 34121, 1076, 981, 65963, 193469, 157433, 159018, 172868, 2904, 45403, 170232, 40560,
    138408, 20090, 54358, 138175, 92479, 23529, 120125, 35188, 227050, 209865, 245678, 243556,
    246736, 236945, 206686, 106522, 233769, 234746, 77787, 206214, 220983, 256572]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 7, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [22222, 68974, 25003, 164000, 70622, 25041, 38491, 65808, 22676, 22438, 207057, 7090, 107192,
    17154, 60761, 25332, 173664, 44262, 86204, 84474, 25735, 8163, 69192, 2239, 9239, 206458,
    32613, 78866, 167207, 38507, 28569, 34121, 18345, 168899, 193469, 157433, 45403, 100186,
    170232, 45876, 34976, 221022, 9865, 138175, 20247, 30105, 225452, 138235, 35188, 143625,
    143705, 37175, 107154, 245678, 243556, 192965, 233769, 160183, 259096, 220983]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 5, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [33551, 22222, 68974, 25003, 70622, 22438, 207057, 38491, 65808, 22727, 59316, 63820, 22462,
    173664, 31910, 86204, 129316, 8163, 187760, 134071, 60850, 2239, 29997, 9239, 206458, 32613,
    50387, 167207, 34121, 17619, 91649, 7475, 1151, 65963, 146789, 2904, 45403, 100186, 1720,
    170232, 34976, 42623, 9865, 54358, 197612, 20247, 30105, 92479, 195552, 142182, 161018,
    209865, 236945, 192965, 63235, 206686, 259096]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 7, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [28368, 22222, 25003, 76850, 28908, 40879, 70622, 25041, 188286, 207057, 38491, 22727, 60761,
    22462, 114303, 22676, 17154, 63820, 25735, 8163, 8344, 50387, 59316, 59446, 25561, 1343,
    134071, 157433, 167207, 18345, 17619, 129316, 25332, 151690, 86217, 65410, 2239, 45403,
    100186, 1720, 170232, 45876, 34976, 29997, 9239, 221022, 192400, 54358, 52674, 30105, 92479,
    127913, 195552, 183358, 26852, 11506, 78866, 87454, 234484, 143625, 37175, 192965, 237954,
    206686, 144816, 247566, 259096]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 5, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [167716, 72364, 22222, 169382, 63830, 25041, 24014, 114174, 101931, 25003, 107144, 38491, 22676,
    221, 70622, 22409, 7038, 42329, 87399, 76850, 44216, 44451, 65826, 125, 44262, 145442, 30913,
    29150, 22640, 89677, 488, 59446, 76899, 97619, 179847, 31422, 7147, 22524, 51017, 162263,
    17154, 78220, 7469, 91864, 7871, 207057, 180719, 41047, 163676, 31930, 41060, 73028, 98127,
    42010, 42381, 170106, 25735, 8296, 40879, 65939, 113599, 113049, 248510, 151690, 80696, 7957,
    65855, 60761, 129316, 150477, 101969, 18183, 200690, 24331, 33685, 25332, 19674, 2149, 32123,
    34976, 189952, 174479, 163766, 92210, 113931, 51096, 17568, 18345, 91802, 1343, 1224, 59693,
    98141, 42342, 164520, 129851, 69438, 194483, 189935, 65410, 174289, 121276, 64227, 45876,
    29997, 46598, 195516, 9239, 101021, 206465, 9806, 241179, 78951, 179209, 216070, 46915,
    174572, 136921, 43753, 23542, 24757, 151249, 1304, 184645, 1271, 119014, 42434, 18497, 175579,
    169888, 2239, 100186, 26513, 189863, 194502, 197792, 195403, 29655, 155242, 77100, 151991,
    174265, 187436, 179457, 194607, 52674, 101176, 61688, 35356, 11088, 11136, 80977, 26705, 3225,
    211197, 26744, 105918, 96342, 73926, 20247, 42493, 30105, 109399, 121986, 90028, 32613,
    107318, 127913, 178465, 183358, 142182, 170609, 197584, 147978, 54130, 53216, 19491, 122122,
    217195, 164670, 99513, 121600, 74097, 79256, 143374, 213665, 116659, 236015, 227296, 201409,
    143625, 110753, 163845, 143705, 196128, 110870, 257528, 158808, 198006, 181585, 237864, 56457,
    111006, 68742, 144032, 192928, 79406, 201446, 265443, 186437, 245678, 227776, 209775, 153721,
    192965, 6421, 194587, 139615, 250628, 191561, 206944, 63429, 191716, 263044, 149720, 189480,
    196506, 247566, 220160, 226143, 245699, 133409, 175509, 174235, 85514, 259096, 214227, 246947,
    192095, 154474, 192099, 176226]
private theorem eq43 : m27 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, 1, -4) (1, 1, 0) c43
  = m43 := by decide +kernel
private noncomputable def c44 : List Nat :=
  [16815, 39778, 64970, 28908, 64002, 33636, 124963, 50289, 40278, 40991, 65895, 89715, 33980,
    158460, 227119, 203414, 59603, 40473, 17547, 168899, 175830, 60170, 65318, 50863, 129260,
    42186, 106683, 129729, 63859, 95879, 28569, 34541, 17592, 60006, 137831, 193469, 38934, 1737,
    23349, 221022, 20200, 20227, 53933, 211213, 175704, 237266, 179553, 23124, 60628, 107087,
    231969, 227132, 216539, 206998, 205935, 197329, 220983]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 3, -8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [16815, 28368, 6843, 22530, 40991, 65895, 59357, 227119, 50513, 59603, 63859, 183029, 175830,
    175017, 189743, 18127, 77056, 79789, 69660, 129729, 28569, 40543, 7169, 25561, 125167, 193469,
    168459, 46482, 221022, 158544, 69484, 89853, 20211, 195552, 61918, 192458, 87454, 252436,
    161040, 216539, 232792, 85987, 16403, 262254, 220983, 105712]
private theorem eq45 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, 1, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [39778, 64970, 28368, 50357, 65002, 59214, 59316, 64002, 33636, 28908, 124963, 33980, 188286,
    59220, 40991, 89715, 78596, 40278, 59603, 167207, 50513, 25215, 17547, 25290, 8020, 175830,
    60170, 187760, 134071, 158460, 22727, 25561, 189743, 137833, 129260, 203414, 69077, 160082,
    25434, 40543, 192256, 17592, 17619, 60006, 60301, 81442, 141205, 8200, 86217, 25989, 42561,
    19002, 1929, 168459, 2037, 77056, 38934, 46482, 221022, 92355, 10148, 195552, 175704, 26852,
    64535, 237266, 179553, 69660, 11522, 87454, 234484, 60628, 107087, 231959, 62611, 131515,
    231969, 216539, 206998, 232792, 205935, 197329, 196589]
private theorem eq46 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 3, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [16815, 28368, 65002, 6843, 28908, 68328, 188286, 44235, 65895, 89715, 22696, 40279, 124963,
    41170, 33980, 50513, 128635, 203414, 59316, 156709, 175830, 187760, 34386, 31269, 63859, 7169,
    188648, 25561, 189743, 18127, 45640, 125526, 77056, 79789, 46554, 95952, 40543, 44905, 17619,
    175276, 125167, 137812, 25215, 96246, 168459, 2037, 128909, 46482, 221022, 89853, 29722,
    195552, 10360, 69660, 234484, 129729, 107087, 131515, 14134, 216539, 166392, 16403, 262254,
    196745]
private theorem eq47 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, 1, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c48c0 : List Nat :=
  [16815, 70291, 25041, 28410, 125, 24027, 31225, 6988, 42010, 25173, 59162, 97619, 39890, 22640,
    31422, 22530, 31468, 70579, 30888, 44451, 22805, 59291, 68820, 29203, 17044, 70632, 87399,
    72411, 17154, 63859, 39864, 197509, 179168, 79456, 7297, 197536, 127350, 127391, 59556,
    125047, 42342, 59530, 45074, 64077, 108812, 60038, 7636, 1224, 38902, 81347, 7520, 225270,
    100747, 127405, 247334, 201250, 234023, 50659, 207057, 124900, 50913, 151105, 60761, 24331,
    155682, 22910, 29517, 175017, 128593, 65939, 45270, 86254, 229791, 43939, 167275, 189763,
    101969, 1027, 1343, 59651, 119014, 39849, 209173, 248510, 145456, 8218, 59956, 180764, 70336,
    162778, 65895, 29552, 8322, 134071, 183029, 38628, 18345, 102179, 1271, 18183, 118263, 30940,
    59830, 175276, 125167, 17568, 65051, 41350, 25332, 25877, 7469, 34582, 170072, 33685, 78885,
    96040, 60029, 59801, 52401, 78391, 34947, 157228, 77155, 180544, 3011, 70767, 184799, 19609,
    151897, 89874, 8468, 201124, 213249, 218664, 200880, 214449, 184471, 60816, 204041, 71394,
    24368, 121241, 121861, 34963, 159777, 45336, 79770, 92005, 45749, 209324, 99019, 25657,
    195478, 73342, 140443, 149349, 19748, 71445, 195401, 52142, 206506, 42254, 9262, 227427,
    61514, 29655, 174479, 170363, 206465, 89853, 47041, 92783, 109342, 67016, 29858, 109399,
    99654, 180128, 10322, 193712, 39158, 187878, 226420, 157364, 128996, 157479, 18704, 10459,
    18749, 118804, 129729, 190208, 85758, 47185, 82548, 112576, 101871, 71372, 67115, 189882,
    71086, 120391, 102449, 73286, 136575, 227402, 227417, 42434, 43647, 198771, 127557, 207389,
    129851, 68356, 73178, 91998, 8787, 113849, 2103, 174289, 175923, 73518, 52470, 79789, 98182,
    113316, 100186, 189863, 65437, 121314, 201333, 179161, 61049, 32139, 137482, 179518, 92562,
    26082, 84714, 179213, 215969, 20211, 73909, 3310, 96774, 109358, 85857, 35832, 52864, 183316,
    43684, 106075, 88126, 26245, 127913, 107819, 66120, 159145, 54013, 53041, 92942, 61983, 90071,
    72546, 192452, 250922, 151582, 136357, 53212, 10535, 70462, 11607, 70472, 35189, 60690, 93030,
    82072, 11709, 122206, 53412, 65593, 35242, 92533, 119941, 77144, 103026, 147449, 163701, 1977,
    26454, 194061, 157269, 51523, 45360, 65410, 38952, 35301, 80851, 173740, 8856, 68615, 46554,
    175553, 42217, 9806, 81195, 225301, 23457, 10951, 230407, 138433, 175120, 11006, 3247, 121472,
    73955, 162988, 121986, 197626, 19360, 172961, 66505, 26832, 4003, 163382, 129722, 93342,
    155216, 65289, 3574, 142047, 2580, 82122, 130246, 82142, 129572, 172868, 195344, 115489,
    129907, 81217, 134392, 232249, 20017, 9986, 164942, 78981, 146988, 40109, 114334, 26215,
    168071, 74299, 214446, 115623, 134822, 155918, 205573, 130345, 222190, 227468, 115922, 221463,
    213329, 261206, 188361, 74580, 257081, 155952, 152393, 130622, 207517, 207564, 85268, 109895,
    227542, 227578, 194327, 165262, 213578, 90260, 109955, 119440, 85306, 188067, 128058, 36257,
    229042, 230450, 4771, 142823, 142870, 235671, 254947, 232199, 241878, 91165, 127229, 229932,
    185788, 209365, 203725, 250515, 138876, 243780, 245293, 255512, 83271, 160240, 141229, 138890,
    183902, 85913, 4824, 30296, 211059, 36635, 143137, 160750, 227603, 227622, 251932, 103704,
    195888, 36702, 77692, 227653, 159232, 5310, 262807, 201409, 79315, 227690, 42957, 110753,
    118100, 75246, 227705, 143705, 221153, 131470, 93887, 29320, 67419, 5486, 37040, 14134,
    217161, 93948, 255099]
private theorem eq48c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  c48c0 = m48c0 := by decide +kernel
private noncomputable def c48c450 : List Nat :=
  [93982, 191105, 21330, 239978, 236835, 158827, 234620, 208026, 239427, 176553, 232022, 110991,
    229187, 123124, 104105, 56457, 225347, 227139, 23722, 153341, 30400, 214610, 155553, 171658,
    48474, 208077, 30534, 94219, 224854, 56636, 244562, 100229, 213761, 144216, 188699, 225978,
    131940, 94336, 245678, 132338, 227776, 111450, 49046, 153648, 232585, 135519, 118177, 224965,
    208266, 258408, 117344, 218974, 126330, 94642, 192965, 191452, 97220, 211921, 106260, 195266,
    231127, 263803, 139601, 225545, 189394, 195001, 233968, 75964, 205116, 154010, 166478, 37774,
    196384, 206172, 15495, 124115, 238856, 154121, 193007, 155001, 163276, 193198, 248642, 257410,
    144768, 263044, 213888, 202718, 251334, 133012, 205189, 173468, 196448, 221902, 227849, 85376,
    246868, 133184, 227861, 133207, 227878, 57731, 218107, 57747, 214027, 205670, 257639, 111788,
    245856, 133261, 135739, 227917, 214138, 166731, 223389, 173886, 197362, 124350, 126621,
    252942, 27823, 259451, 218178, 97807, 146329, 85987, 161948, 227948, 239515, 227967, 89305,
    219044, 90574, 124404, 141655, 234331, 203064, 149082, 200003, 214227, 246972, 200047, 89416,
    84041, 38265, 22084, 84129, 50072, 198511, 112258, 58876, 67897, 133992, 16679, 89593, 16730,
    76822, 218313, 162250, 162706, 162897]
private theorem eq48c450 : m48c0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1,
  0) c48c450 = m48 := by decide +kernel
private theorem eq48 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -1, -2) (1, 1, 0)
  (c48c0 ++ c48c450) = m48 := (fastChain eq48c0 eq48c450)
private noncomputable def c49 : List Nat :=
  [31759, 167117, 23970, 63830, 6843, 28893, 145442, 180719, 44170, 22676, 44216, 221, 42039,
    25259, 22665, 27953, 40991, 17310, 76850, 70715, 28051, 70622, 221314, 25129, 30913, 59357,
    102197, 17275, 50764, 218951, 124941, 44724, 112835, 31931, 25735, 112325, 175796, 91532,
    127425, 193231, 201862, 31857, 78641, 41060, 174409, 59603, 89677, 17179, 227119, 168899,
    34458, 169974, 151690, 7998, 51113, 900, 45153, 91802, 91648, 848, 198287, 95921, 113621,
    25434, 200690, 32072, 129335, 119683, 29417, 758, 77042, 53491, 45890, 31330, 1076, 84623,
    18368, 60287, 81491, 120688, 18497, 179743, 28137, 107279, 45876, 32037, 175765, 39034, 11560,
    18694, 25523, 78742, 184699, 7957, 50530, 17787, 22953, 50723, 22854, 9118, 23028, 45300,
    162341, 125476, 176812, 69449, 92076, 217123, 194067, 105934, 51821, 170458, 189952, 189970,
    86428, 96176, 8973, 51619, 20043, 217015, 31011, 26798, 175331, 11961, 61918, 197584, 155871,
    18734, 203733, 90161, 92505, 38873, 73729, 121686, 109551, 93073, 65926, 18232, 66134, 120712,
    25713, 121183, 134468, 179797, 142084, 2149, 2172, 9172, 214394, 174612, 225688, 214377,
    121912, 180280, 134708, 222170, 53601, 250999, 146678, 96342, 47588, 185381, 182424, 164808,
    92807, 109365, 114580, 168734, 98810, 225452, 178465, 61870, 54033, 3983, 61934, 26865,
    218386, 179267, 136349, 60669, 78496, 216330, 44051, 54281, 80807, 173217, 42534, 3634,
    145737, 74166, 175349, 190240, 142339, 27000, 255061, 227296, 224153, 226672, 194531, 177465,
    193903, 169446, 234182, 227713, 196074, 237165, 14248, 135376, 144024, 223947, 30456, 240610,
    99993, 30506, 94152, 229262, 260562, 209775, 100262, 67614, 163263, 144570, 225375, 205073,
    206766, 21675, 57505, 94985, 243085, 113022, 33241, 206769, 252414, 240312, 248573, 133179,
    247566, 133273, 218249, 145166, 251723, 124464, 58642, 149118, 206848, 220983, 172611, 162172,
    38396, 126706, 240872, 85628, 89576, 127094, 258078, 242708, 252992, 248964]
private theorem eq49 : m48 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [79440, 63733, 22381, 22351, 173664, 59279, 167741, 306, 137402, 98127, 225589, 44262, 38507,
    16905, 127410, 44440, 28506, 33624, 16917, 164014, 692, 118672, 189636, 44351, 76870, 22747,
    28555, 89720, 22298, 97829, 84501, 106623, 18138, 187384, 100972, 167778, 46393, 65318, 45040,
    100730, 91584, 45610, 34121, 42381, 29219, 100155, 25909, 183005, 134238, 167989, 3805, 85033,
    120841, 65855, 115170, 90710, 25709, 84474, 170155, 8319, 60170, 29954, 77190, 45635, 65228,
    66335, 114460, 146816, 24384, 134253, 32124, 101069, 109228, 97941, 158546, 23430, 76962,
    138121, 137892, 9816, 45594, 53583, 164708, 134378, 46816, 73926, 113430, 200927, 53933,
    26853, 35135, 86603, 74097, 108167, 79479, 18832, 88035, 179589, 247363, 103975, 14030,
    197125, 224585, 122913, 101807, 265443, 211714, 178855, 101447, 111485, 107632, 205071,
    181825, 75841, 132887, 27645, 149697, 240788, 15832, 105183, 231758, 128560, 158317, 147316,
    196814]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -1, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [167716, 79440, 44129, 149831, 167741, 22462, 24109, 22351, 135888, 44262, 38507, 38491, 59495,
    273, 25085, 97829, 78575, 91495, 43928, 68997, 44653, 89720, 16917, 44351, 76870, 40279,
    189636, 40879, 120650, 70317, 7341, 102101, 68313, 106623, 187725, 100972, 170155, 33653,
    34121, 25709, 64309, 146806, 40560, 201788, 16938, 42236, 64267, 136266, 188648, 38725, 60300,
    8319, 29954, 128909, 174586, 8805, 170319, 125547, 73187, 92094, 26512, 24625, 121012, 29997,
    45444, 101069, 23412, 97941, 23430, 9816, 53583, 134378, 61629, 32277, 200927, 173091, 26823,
    66535, 125349, 35876, 86603, 179589, 247363, 36958, 14030, 224585, 14207, 126475, 213993,
    235814, 226199, 223764, 16437, 203906, 242186]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -3, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [167716, 28368, 63733, 22222, 25003, 22409, 114174, 169382, 38491, 22381, 44262, 488, 97829,
    76899, 33624, 65826, 127410, 50654, 68997, 98127, 44440, 101931, 107144, 40279, 140280,
    187725, 90727, 179955, 28506, 59446, 50513, 40879, 167778, 34121, 7169, 100155, 188648, 91864,
    187384, 100972, 125526, 35135, 35181, 45610, 51096, 120841, 45040, 65855, 115170, 90710,
    77190, 168459, 34649, 188784, 170319, 77056, 146816, 125547, 154685, 60997, 121012, 46598,
    155242, 77100, 109228, 97941, 158546, 76962, 194607, 52674, 127621, 173141, 82457, 151249,
    65569, 122122, 28593, 74097, 179589, 103975, 197125, 116909, 265443, 211714, 14816, 178855,
    181825, 250628, 126475, 226199, 201548, 231758, 133789, 128560, 203906, 158317]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -1, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [167716, 28368, 63733, 22222, 25003, 114174, 38491, 25085, 59495, 22462, 24109, 65826, 194695,
    59178, 44440, 7277, 98127, 40279, 59446, 17375, 156709, 101931, 106623, 70317, 187725, 89720,
    28506, 40879, 488, 64267, 68313, 24137, 100972, 184715, 147978, 78220, 7169, 91864, 64309,
    120650, 60249, 125526, 201788, 51096, 42236, 40543, 25898, 29217, 100155, 188652, 86470,
    189729, 91675, 22999, 8319, 77190, 188784, 170319, 125547, 122301, 45377, 121012, 45444,
    155242, 77100, 76963, 9816, 61629, 32277, 52674, 81967, 127621, 158937, 26823, 66559, 173141,
    82457, 86603, 122122, 26913, 74097, 107390, 169943, 234147, 252635, 265443, 211714, 107017,
    250628, 195156, 126475, 85943, 213993, 15832, 105183, 226199, 262254, 133789, 203906, 145295]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -3, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [167716, 63754, 59109, 28368, 23970, 6843, 29124, 180719, 24109, 76850, 221314, 38491, 28893,
    25085, 25263, 22665, 40524, 59178, 16917, 97492, 59495, 273, 28051, 65016, 70994, 22462,
    78319, 28444, 22676, 68328, 80696, 16938, 72379, 145442, 385, 76870, 59357, 194695, 175796,
    156709, 201862, 174409, 193227, 23016, 89720, 72628, 128745, 187725, 70317, 64267, 25709,
    225607, 68313, 17375, 100382, 51314, 84333, 7370, 124941, 78641, 848, 40279, 174485, 17774,
    45610, 136266, 91648, 38725, 64309, 187348, 8319, 78740, 51096, 42236, 170059, 18232, 32072,
    188652, 900, 7998, 65024, 120688, 121764, 170271, 180874, 81967, 31011, 74317, 175341, 86589,
    78220, 113621, 40543, 65926, 66134, 50862, 86470, 114284, 24541, 189729, 129316, 22999,
    136299, 170319, 125526, 28137, 213225, 66349, 73187, 121012, 23412, 39034, 9816, 26140, 71467,
    61629, 250999, 129983, 73835, 20128, 84930, 11912, 179542, 136130, 109365, 66559, 125349,
    42744, 61918, 26865, 197584, 179267, 155871, 201788, 11560, 35586, 25434, 7957, 22953, 84623,
    45153, 44927, 7227, 96061, 60329, 25749, 38745, 119956, 1877, 202014, 121166, 149292, 193637,
    89817, 102699, 33733, 23028, 10869, 128909, 125500, 45690, 146816, 125547, 9172, 107279,
    92076, 92094, 32457, 46468, 174612, 154685, 92114, 45890, 51821, 45444, 91915, 32037, 86266,
    175765, 170484, 76963, 8630, 223590, 96176, 151732, 53583, 46757, 129934, 134378, 73408,
    46142, 81820, 130000, 115525, 96342, 47090, 106049, 23498, 39052, 157329, 68178, 130207,
    93286, 26823, 66535, 19396, 98810, 190329, 3948, 121530, 34903, 190131, 192627, 127720,
    122122, 78496, 170906, 197759, 265213, 160521, 55076, 171032, 190560, 169143, 179296, 165292,
    130775, 215119, 55507, 215139, 218772, 199210, 255061, 216080, 169943, 234147, 193903, 36958,
    193929, 216942, 196074, 264830, 233473, 226540, 143850, 14207, 14248, 153264, 111028, 216625,
    137488, 245771, 249747, 163263, 147203, 107017, 75833, 225384, 128719, 63356, 135582, 252854,
    85943, 248573, 133183, 213993, 15832, 105183, 198171, 95299, 214191, 124297, 68567, 161875,
    199962, 183533, 146348]
private theorem eq54 : m48 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [31759, 79440, 63830, 44129, 17275, 27953, 22351, 192211, 38507, 189636, 488, 163975, 167741,
    135888, 44351, 112325, 44653, 95921, 43928, 221, 89677, 25129, 106623, 34458, 91495, 78196,
    1076, 120714, 81491, 25647, 146693, 91441, 105852, 20382, 25523, 184699, 7770, 44905, 141750,
    136735, 50723, 119683, 174442, 25909, 91532, 59603, 105824, 29954, 45326, 125472, 8805,
    142084, 179743, 194067, 45845, 170458, 109073, 51619, 134708, 20043, 92430, 96752, 115566,
    3983, 35876, 87974, 18696, 153105, 194531, 247363, 237146, 253914, 188164, 33258, 206769,
    21748, 58096, 234291, 174955]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -5, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [63830, 59198, 154, 28908, 188, 25003, 78196, 77892, 63784, 135888, 44351, 38517, 44129, 167741,
    192211, 168890, 182929, 149843, 7084, 70932, 29445, 44653, 101962, 31905, 17430, 91495, 7277,
    236651, 95921, 43928, 27953, 18245, 187323, 18208, 31334, 38894, 41245, 119683, 174442, 72870,
    34137, 100971, 25647, 1908, 105852, 20382, 44235, 25523, 184699, 7770, 25393, 120752, 141750,
    136735, 1127, 91853, 25909, 34335, 196905, 28721, 9001, 69417, 51683, 29954, 213276, 125472,
    121845, 8805, 179743, 3700, 92049, 29982, 170458, 18603, 146693, 91353, 109073, 172842, 46098,
    198233, 117813, 170576, 92430, 96756, 115566, 3983, 35876, 88220, 42115, 197015, 213507,
    163458, 190674, 153105, 247361, 215989, 246286, 158034, 244633, 253466, 193549, 253914,
    237971, 21748, 58096, 174955, 162000]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-1, -7, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [12, 31759, 63830, 154, 114174, 78196, 221, 44351, 44653, 149843, 27953, 7277, 112325, 107144,
    25129, 187747, 236651, 28721, 40879, 34137, 17275, 91532, 53522, 173141, 108566, 44216, 68810,
    31334, 44937, 7169, 29217, 81470, 119683, 91802, 81491, 34333, 9118, 125476, 179743, 162944,
    194067, 170458, 127621, 39116, 2510, 87974, 18696, 227296, 224153, 177465, 247361, 215989,
    253466, 32895, 226890]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -5, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [12, 154, 39820, 78196, 44351, 63784, 28908, 25003, 192221, 149843, 77892, 135888, 17275,
    164221, 70932, 29445, 86142, 63820, 182929, 17430, 44129, 221, 25129, 44653, 236651, 107144,
    119184, 72870, 183705, 100733, 65153, 18208, 18245, 1127, 91849, 34137, 22550, 28721, 1908,
    53522, 173141, 163425, 44216, 200698, 68810, 31334, 50530, 7770, 25393, 18037, 91647, 38894,
    81470, 98156, 34333, 28677, 100971, 117805, 69417, 200148, 51683, 8525, 9118, 125476, 179743,
    130174, 162944, 3700, 117813, 138150, 84882, 119758, 96752, 127621, 127890, 87974, 147978,
    108566, 60669, 42115, 176967, 163458, 190672, 224153, 153104, 247361, 215989, 246286, 158034,
    175405, 253466, 158132, 192927, 188164, 237971, 226890]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -7, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [31759, 167716, 28368, 167117, 63830, 63733, 25003, 22222, 6843, 180719, 169382, 141093, 114174,
    70622, 44170, 22676, 76850, 22409, 488, 22696, 25259, 107144, 38491, 76899, 17310, 70715,
    44235, 40879, 68328, 145442, 65836, 44216, 17275, 101931, 50764, 44440, 59446, 80696, 156709,
    63954, 59178, 30913, 98127, 40279, 50654, 187725, 78641, 28506, 89677, 50513, 7871, 8200,
    151690, 221, 91864, 18368, 68313, 758, 187760, 128766, 1304, 100155, 129335, 25561, 50723,
    86470, 34450, 169982, 17179, 200690, 29217, 188648, 900, 115170, 187384, 25239, 168459,
    105934, 10360, 147978, 78220, 95952, 25434, 51096, 42236, 7169, 80750, 18037, 65855, 22953,
    27973, 60287, 81491, 162341, 69438, 188784, 125476, 125526, 125547, 162944, 53522, 8535,
    60997, 121896, 189952, 29997, 66182, 134683, 163766, 107802, 107318, 42707, 66559, 3983,
    61918, 217480, 35181, 40543, 44905, 25898, 51113, 17787, 91802, 90710, 69061, 98141, 120714,
    7998, 91675, 77190, 9118, 18497, 34649, 128909, 174586, 45347, 2149, 77056, 107279, 45377,
    188329, 194220, 45876, 121012, 34976, 51821, 120416, 19205, 155242, 51855, 77100, 187778,
    121413, 174265, 51619, 92210, 138150, 52674, 73926, 127621, 29722, 190099, 158937, 197783,
    178465, 109037, 54033, 2510, 121522, 173141, 122047, 197584, 218386, 69660, 100536, 82457,
    90768, 203733, 60669, 65265, 122122, 73694, 164670, 28593, 74097, 227296, 153176, 163546,
    196072, 171520, 197878, 209241, 37076, 14248, 237864, 165931, 94079, 65690, 14695, 265443,
    211714, 14816, 144457, 210508, 166392, 99176, 6421, 107017, 226890, 183995, 243815, 250628,
    126475, 199696, 199715, 191561, 63429, 240312, 76172, 246152, 192003, 262254, 192035, 239610,
    245740, 231758, 133789, 128560, 203906, 158317, 105712]
private theorem eq59 : m48 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [12, 22381, 97829, 40991, 201862, 59495, 44262, 167786, 28051, 59357, 31930, 162263, 120688,
    8296, 221314, 124941, 100972, 78742, 45610, 184645, 91648, 17375, 51017, 19674, 46598, 26798,
    195552, 61870, 11961, 170609, 26865, 35135, 23542, 65569, 193903, 198006, 161040, 229988,
    181585, 144024, 116909, 178853, 163263, 72211, 117378, 181825, 195156, 30612]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -1, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [12, 154, 97492, 40524, 24109, 70317, 34137, 201862, 59495, 175796, 221314, 28051, 59357, 91648,
    120688, 27953, 22462, 17375, 187747, 22550, 124941, 8296, 170319, 77042, 78740, 189729,
    100972, 28137, 69449, 11961, 237266, 26865, 155871, 201788, 177465, 193903, 237165, 229988,
    144024, 216625, 72211, 117378, 104881, 195156]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -3, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [12, 24014, 188286, 22381, 154, 97829, 24109, 113049, 8296, 7038, 31930, 100972, 25085, 42381,
    25551, 17375, 51017, 22550, 31269, 41047, 68423, 17619, 189743, 184645, 91649, 8178, 134458,
    19674, 2037, 96260, 26513, 46598, 52967, 195552, 35087, 61870, 11961, 170609, 35135, 54127,
    130096, 12012, 196128, 110870, 181585, 111006, 68742, 178853, 6306, 72211, 117407, 181825,
    30612]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -1, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [12, 188286, 154, 97492, 97829, 39820, 201862, 29445, 28051, 120774, 34137, 175796, 25085,
    60204, 25551, 51017, 22550, 124941, 120688, 8296, 31269, 22462, 78740, 141811, 17619, 189729,
    91649, 17375, 64309, 2037, 28137, 8898, 127890, 52967, 195552, 170609, 179552, 26865, 54127,
    193903, 229988, 181585, 216625, 117378, 117407, 104881, 195156, 30612]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -3, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [12, 31759, 167716, 28368, 39820, 23970, 25003, 6843, 97492, 77892, 22222, 169382, 101931,
    114174, 25085, 154, 59495, 22409, 149843, 25259, 68328, 40524, 25360, 76850, 65836, 28051,
    175796, 107144, 194695, 187755, 44653, 59178, 22462, 221, 59357, 156709, 22550, 29445, 34137,
    70317, 70715, 17375, 44216, 51484, 210084, 17179, 368, 69170, 78655, 78220, 45610, 119184,
    200698, 64279, 120774, 25551, 91648, 168459, 53522, 51096, 42236, 68810, 31334, 174485, 25561,
    86470, 900, 189729, 120688, 125476, 125526, 125547, 162944, 28137, 194067, 107802, 173141,
    108566, 80696, 17275, 63820, 78740, 25434, 40543, 46393, 29217, 18037, 188648, 50723, 50862,
    1127, 91802, 98156, 38725, 128635, 120714, 25215, 64309, 9118, 23028, 128909, 125500, 179743,
    77056, 107279, 45377, 69449, 52073, 66349, 194220, 46504, 121012, 189952, 91915, 117813,
    81967, 127621, 23507, 127890, 26823, 66559, 125349, 54033, 61918, 2510, 121530, 26865, 147978,
    100536, 201788, 82457, 90768, 35586, 60669, 65265, 122122, 169943, 224153, 247361, 193903,
    215989, 175405, 196072, 211428, 253466, 237864, 191155, 192927, 216625, 6369, 107017, 117407,
    186613, 250628, 195156]
private theorem eq64 : m48 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-3, -3, -4) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [63830, 63733, 86142, 44440, 221314, 201862, 29124, 145442, 50513, 124941, 28721, 170319, 77042,
    163425, 16938, 90710, 187348, 8319, 8535, 92114, 45444, 66535, 234147, 14248, 216574, 163263]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -5, -8) (1, 1, 0) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 18 24 m65 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [29124, 78196, 72870, 221314, 86142, 201862, 72666, 7084, 164221, 180874, 163425, 16938, 65153,
    170059, 183705, 124941, 187348, 100971, 28721, 8319, 170305, 77042, 92076, 120979, 92114,
    45444, 31011, 18759, 216080, 234147, 246286, 158034, 14248, 104259, 216574, 163263]
private theorem eq66 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-5, -7, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [63830, 63733, 44440, 201862, 50654, 24137, 50513, 97829, 124941, 28721, 8296, 28506, 129335,
    91864, 17619, 90710, 187384, 77190, 9137, 188329, 8535, 105934, 170452, 52202, 158935, 142182,
    180009, 54127, 18759, 158034, 229988, 181585, 14248, 166392]
private theorem eq67 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -5, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R07.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [63733, 86142, 72870, 44440, 221314, 50654, 29124, 28721, 50513, 7084, 164221, 129361, 124931,
    8319, 163425, 16938, 72666, 65153, 170059, 18366, 183705, 187348, 195465, 151942, 8535, 52202,
    54127, 100887, 18759, 157956, 234147, 158034, 229988, 181585, 163263]
private theorem eq68 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 3, 5) (-7, -7, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R07.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,3,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,1,-4) (1,1,0) R07.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,7,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,5,-8) (1,1,0) R07.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,3,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,3,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,1,-8) (1,1,0) R07.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,1,-4) (1,1,0) R07.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-1,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-3,-4) (1,1,0) R07.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-1,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-3,-8) (1,1,0) R07.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-1,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (3,3,5) (3,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-5,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-7,-8) (1,1,0) R07.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-3,-4) (1,1,0) R07.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 23 dirs17 dirs23 (3,3,5) (1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,7,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,5,-8) (1,1,0) R07.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,3,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,1,-8) (1,1,0) R07.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,7,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,5,-8) (1,1,0) R07.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,3,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done44 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,3,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,1,-8) (1,1,0) R07.union m43 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq47
    sp47
private theorem done43 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,1,-4) (1,1,0) R07.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done45
    done46 done47
private theorem done27 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done43
private theorem done50 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-1,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-3,-8) (1,1,0) R07.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-5,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-7,-8) (1,1,0) R07.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-1,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-3,-8) (1,1,0) R07.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-1,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done65 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq65
    sp65
private theorem done66 : Certified 17 23 dirs17 dirs23 (3,3,5) (-5,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-5,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (3,3,5) (-7,-7,-8) (1,1,0) R07.union m64 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R07.flagTab_ok eq68
    sp68
private theorem done64 : Certified 17 23 dirs17 dirs23 (3,3,5) (-3,-3,-4) (1,1,0) R07.union m48 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done66
    done67 done68
private theorem done48 : Certified 17 23 dirs17 dirs23 (3,3,5) (-1,-1,-2) (1,1,0) R07.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq48 done49 done54
    done59 done64
private theorem done0 : Certified 17 23 dirs17 dirs23 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done48

theorem complete : Certified 17 23 dirs17 dirs23 (3,3,5) (0,0,-1) (1,1,0) R07.union 0 :=
  done0

end Sun273568.Quad.Geo2.R07.NegZ
