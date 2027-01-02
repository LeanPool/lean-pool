/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R03Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R03.PosZ
/-- Packed bitset 0 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask0 : Nat := sunMask% [
  "ffffff0f0f038f0f09ff0f0f1f0f810f0f130f8f0f8f0f010f0f113f6fa30f0f01afff891fff113f3f7f0f",
  "8ff10f0f21ffff8f8faf89ffffff864c02bf1d95f60e02960f81a62e328e8c0f860f10868d81f62e2a971d",
  "13a60e84979d1fa60c04868c3f8f0c22c60f2f8eac88ffffff1308f2832812ffffff138893a30a52038f1f",
  "930ff2072c12372a7f030832230812133b1323fc160ba813030a3203081f8ba89bffffff020f828208d897",
  "1b9312188102089212888fa23fe2020880322fa2222aa22208803f1b91aa888c0f88910a09a0222aaf9aa8",
  "c8ffffff02f8fa82f8004ffe4613ff950ff91282f80f83ff0402fc8032fa2a8afd8fffffff93fd3122f804",
  "02f81f02f8a003f80f8af888g12/9319912f2ea3b22ef32ffa9313999f820f8906888f322ab30208812208",
  "81333fb32a18850288910208a1020fff8aaf99ffffff8f0802a23e22260a029a888b120c124f891f822f02",
  "0208023b3b338aa88a222b2393991322080622881f030a2293f91f8aa88effffff023fffa22ff2068ff21b",
  "5ff3024ff2028fff820ff0020ff0322ff2830ff4220fff131fff23fff6f28ff102fff0220fff8abff8ffff",
  "ff464ef6c64e64674ee6574ee55f5f7g13/464ef476fee6cecfec6e4e64dfdfff66cee456ce75f75f75464",
  "f6fceefefffffff020cfa821cf0260ef2124cf5f29ef2228cff8a0ff0020cf2322ef3060ff1f28df0333ff",
  "3624cfc128cf1020ff00f0cff8aacf9ffffff4f4d47f77f77464f66defdcd4e4d5666ef7fffffff474d447",
  "66f66ffffffeecdfd7f7f77664df4c6cd55fecdec666f6g13/1f19f3c6cc44061a8f1f3d91c74cf642f88f",
  "820ff0020800fffffff28c1022080f131931f288040288114a0828f2180faaa888g223/6f80af71812f72b",
  "02f628a3fe889bfffffff60f0ff60812f72ab2ff0c02f62a32ffffffff0826f68f13ff0a22f64c4ffeaaaa",
  "ffffff0208028f0a00060a835f4cc58f8ffa128a4f8a0f008a88983f2a22020802320800333b3322084402",
  "8819222ff246081f8baf8ag12/a62a63262f23322baf666e7722ba2fafafaf22aa23ffffff222a23222b23",
  "333b332f6a2722ff33232a23227a2faaababffffff020802c64e46860f029b9f998a899a038c0f822f0002",
  "0800722a62020800674f54131911260c060a88510308ff93191f9aa988ffffff0a48f2ca58f01e5af21a48",
  "f10af8f28afcff8afff1fac8f83a6af31bfff1fa48f41f59f1ffffff0acff12b48f00ad8ffceecfcffffff",
  "421a8fdb9a8f461a8f53188f52189ff29aafcf9f9fffffff733bfff23aaf6218af5319ffe218afcf989f4f",
  "f8af623aeg13/1a080f9f191f0e0e0f3a2beg13/8a0f2f4e4c4f3e2a2f0a080ffa2a6f1b191ffb191f1b99",
  "3f0a386f0f080f8baaffffffff0208468288f4afaaaf5f7fd5fb191706880f831f270f080fffffff020805",
  "2208041f1915220844028815ffffff03f88fceecfcffffff2ffaafaafabf26fa2f32faafbafabf6ffe6fa2",
  "ffff62fa2fbafaaf22fa6f36fa2f33fb3faafaaf23fa3f66fe7f22fa2faafaaffffffff6cd47a6881926aa",
  "23f298ff028813fa888f939f1fffffff32aaf302980522af2bffffffa28805f28f11468fa3f2880f8aa88b"]

/-- Packed bitset 1 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask1 : Nat := sunMask% [
  "ffffff0f0f038f0f01ff0f0f1f0f810f0f130f8f0f8f0f010f0f113f2f230f0f01afff891fff113f3f3f0f",
  "8ff10f0f21ffff0f8faf89ffffff860c029f1d11f60e02960f81a62e32868c0f860f10860d01b62e22971d",
  "11a60c00971d1fa60c04868c1f8f0c20860f0f8eac88ffffff1308f2830812ffffff130893030812038f1f",
  "930ff2030812332a3f03081223081213191323f81603881303083203081f8ba89bffffff020f8282089017",
  "1b9312188102089212888fa23fa2020880322fa2222aa22208801f1991aa888c0f88910209a0222aaf9aa8",
  "88ffffff02f8f282f8004ffe4613ff910ff91202f80f83ff0002f80032fa228af98fffffff13f91122f804",
  "02f81f02f82003f80f8af888g12/9319912f2aa3322af30ff89313999f820f8102088f322ab30208812208",
  "81333bb32218850288910208a1020fff8aaf99ffffff0f0802a23a22060a029a888b1208120f891f820f02",
  "020802333b338a888a222b2313191322080602881f03082213f91f8aa88affffff021fffa22ff2060ff213",
  "1ff1020ff2028fff820ff0020ff0322ff2030ff0220fff131fff23fff6f28ff102fff0020fff8abff8ffff",
  "ff464ef6c64e64474e66574ee5575f7g13/464ef476fe66cecfec664e64dfdffd664e6456ce75f75f75464",
  "f6fceefefffffff020cf2821cf0060ef2120cf1f21cf2028cff820ff0020cf0322ef3020ff1f20df0333ff",
  "3220cf4128cf1020ff00f0cff8aacf9ffffff4f4d47f77f77464f46defdcd464d5666ef7fffffff474d447",
  "66f66ffffffeecdfd7f7f77664df446cd55fecdec666f6g13/1f19f3c64c44061a0f1f1991474cf602f80f",
  "820ff0020800fffffff2081022080f131911f20804028811020820f2180f8aa888g223/6f802f71812f70b",
  "02f60883fe889bfffffff60f0ff60812f72a32ff0802f62a32ffffffff0806f68f13ff0822f64c4ffeaaaa",
  "ffffff0208028f0800060a035f4cc58f8ffa12880f820f008a88983f2a22020800320800333b3322080402",
  "8811222ff202081f8baf88g12/a22a23262f23322baf666e7722ba2fafafab222a23ffffff222a23222b23",
  "333b332f2a2722bf33232a23223a2faaababffffff020802c64c44060f029b9f998a899a03880f820f0002",
  "0800322a22020800674f541319112208040288110308ff13191f9aa988ffffff0a48f28a58f01e5af21a48",
  "f10af8f20af8ff8afff1fac8f83a6af31bf9f1fa48f01f59f1ffffff0acff10b48f00a58ffceecfcffffff",
  "42188fdb988f461a8f53188f52189ff2988fcf9f9fffffff733bfff23aaf62188f5319ff62188f4f989f4f",
  "f8af623aag13/1a080f9f191f0e0a0f3a2bag13/8a0f0f4e4c4f3a2a2f0a080ffa2a2f1b191ffb191f1b99",
  "1f0a182f0f080f8ba8ffffffff0208068208f4afaaaf575fd5f3191702880f831f050f080fffffff020805",
  "2208041f1915220804028815ffffff03f80fceecfcffffff2ffa2faafabf26fa2f32faafbafabf6ffe6fa2",
  "ffff22fa2fbafaaf22fa2f32fa2f33fb3faafaaf23fa3f66fe7f22fa2faafaaffffffff6cd4782881126aa",
  "23f298ff028813fa888f939f1fffffff32aaf302980122af23ffffff228805f28f11028f21f2880f8aa88b"]

/-- Packed bitset 2 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask2 : Nat := sunMask% [
  "g12/ag11/bfffff2fff733fff7fffffffaffffb3ffff32fffffafffeb3fff73g16/7bg10/eg116/bddff8f",
  "f93g13/afef7f0fff3fffffff87ff3f7f6e7f37ffffabd8ff3f7b3g11/3ff74f7fffffff9fecbffffffffb",
  "bffbfffbfbffbbbbfffafbbafbbbg12/322aa3g12/bbbfeb3ffbb3g10/bf3a3bab3a3affbafaeffffffffb",
  "fbfbg10/dfbbffffbfffff9ffb9fffffff9bfdf9bbfbbfdg11/bfffbg11/9fdffdfdffffff9ff99dg20/ae",
  "fbfffefffffffff3fbfffffffffefffff22af3fffff9fff8f9g13/7bff1fffffffa1ffffeaffdfffffffff",
  "afabfffbafffafa9af8fbfffffffffbffffffff122812fb3fb3fbffffbbbbfb9f9f13g12/9b9abad7g27/e",
  "ffcffa9ffffbaffffa8g11/9feffabfeffbffffffafdg20/98ffff8bfdg17/cffeeffeeg13/7fff7g13/66",
  "6efe76fef7ffffffeffeefffdg14/dffffff765g17/9eg10/8ffefffeffffbef2fffeg11/ef2ff2ef3ffff",
  "f9ff9ff8ffbff3ffffffffbfffff8ff8ff3effffaeg32/7f7f777fff7fffffff7ffd57ffefefffffffffdd",
  "g18/dffffdfe7f7g21/cffefcffdeg15/7feffffffff467ef4fffffff7fffceffeffdfdffdg11/54fdffdf",
  "65effeffefcg225/afffff9fffffbcffef8fffeeg23/aag30/5ffffffffedcffffaaeffffffffa89feffff",
  "0cffdffffffdfdfffffffbffcg15/3f7ff7fffefbbbeeffbbbfffffffffbffdf22ffff719fffbafceg115/",
  "bf9fbffff77ffffff9bfff9fbfbbb13g10/57fd7777ff7713fff9fffffd5ff9b1fffffffffdf1dbfdff93f",
  "9ff9ff9bdffffffffcbfecffbffffdbfeffffff2afbfeeg12/eeffcg18/1ffffdg11/d6f6ffe3adbffceef",
  "fcg115/af8ffdff9dffffffffafbg20/ceeccffeeaefeg11/dfd9dfffffffffbdffffffffdf9fffebeag11",
  "/8fecffafefffaafdffffdfffbfffffa8g19/3ffffdfff8cc5ffdddfffffffffd9fffffff9ff9ffeffefeg",
  "16/bfffffaff7g14/6ffffffffaff6ffffffff3g29/eff7ff3fffffag11/eeffffffabbffafabffffffeaa",
  "abffbfag16/aefffbfffffbbg21/eeafbbfebffffaaaef"]

/-- Packed bitset 3 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask3 : Nat := sunMask% [
  "g228/efff7g17/7f6fff7g13/7f7fff77ffffeg24/77g85/eg26/eg155/7g17/67ffffffffdfffffdg17/5",
  "fffffffe5g134/eg18/eg29/efdg20/dffffffffdg43/7g20/6fff7g10/efffdg14/dffffffff5g74/dg32",
  "/7g67/eg37/7f7g430/edg25/6eg38/7f7ff7g170/77g11/dg28/77fffffdfffffdfffff7g11/5g30/eg22",
  "/eeg35/7g16/dffffff7fdg177/eg37/dg20/eeffffeg22/dg24/dffffcc7g60/7g14/7g20/7g35/7g107/",
  "eg10/"]

/-- Packed bitset 4 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask4 : Nat := sunMask% [
  "g231/b3g15/ef7fffff3g17/7ff7fffffbfag18/3ff77g13/bg12/bfffbfbfffffffffbfbfbffbg13/bbbb",
  "bbg18/3ffbb3g10/bf3b3bbbffffffbbfbg137/efffffffff3fbg15/6feg11/ag15/7bg17/bg12/bfbbfff",
  "bbffffffbbfbfbfffffffffbffffffffbbbbbbfffffffbfffffbbbfbg18/bbbbbbg128/effefffeeg17/7g",
  "20/6feg11/eeg45/bg23/bg20/bg14/bffbfffff3ffffffffbg17/bg444/afffffbfffffffffefeffffeg2",
  "4/eg30/7g15/bg11/abfeffffag20/bg29/bbbeeffbbbfffffffffbg17/bg120/bfbffff77fffffffbfffb",
  "fbfbbfbbg20/7fbbg13/bf3g11/3fbg24/ebfeeffbg17/bffeg35/7g158/bfffffffffefbg27/efeg17/bg",
  "27/bfbg11/afeeffafeg21/bbg28/aee7g158/eg41/eg50/"]

/-- Packed bitset 5 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask5 : Nat := sunMask% [
  "g223/bffffdfff3g17/7fdg30/bg34/dfffbg120/bg43/bg34/dffffdffffffdfffddg23/bg13/3g33/9g1",
  "7/1g17/dg250/7g20/7fff7g29/dg89/dg70/7g521/9dg11/dfffffffbg38/bg12/dg16/dg138/9ffffbbd",
  "g40/bg11/bg12/dfffbdg12/dg76/dg12/dffffdg115/bffffdg107/dg11/dg15/9g29/ddg61/7g68/7g30",
  "/bg13/bffbffbg29/bg40/"]

/-- Packed bitset 6 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask6 : Nat := sunMask% [
  "g12/bg11/bfffffbfff73bg17/bffffbbg10/bbfff7bg17/bg127/bddffbff93g13/bfff7fbg23/b7ffffb",
  "bd9ffbf7b3g28/dbffffffffbbffbfffbfbffbbbbfffbfbbbffbbg12/bbbbbbg34/bfbbbbbbfffffffffbg",
  "130/bffbg13/3fbg15/bfbfbfffff9fff9fbg14/bg17/bffdfffffffffbfbbfffbbfffbfb9bfbfbfffffff",
  "ffbffffffffbbbbbbfbffbbfbg10/9f9f33g12/9bbbbbg154/7g14/77ffff7g18/dg14/dg26/9g11/9g11/",
  "bff3g23/bfffffdff9ff9fffff3ffffffffbg17/bg35/7f77g16/d7g14/ddg18/dg56/7g23/7g27/5dffff",
  "dg237/bfffff9g11/bg29/bg30/5g26/b99ffffff9dg11/dfffffffbg36/bbbfffffffffbffdg13/bbfdg1",
  "33/9ffff9fffbbb9g23/9ffff9ffffffdffbfbg11/9g12/dffbbdfffffffffbffdffbg14/bffbg19/dg18/",
  "dg16/dg12/dffffdg117/9g15/bfbg20/dffdg20/dfd9g11/dg15/bfbg11/9ffdffbfffffbffdffffffffb",
  "fffffb9g19/bffffffff9dfdffdg84/7ffffffff7g154/"]

/-- Packed bitset 7 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask7 : Nat := sunMask% [
  "ffffffffaff3afff0fffafef9fcff9ff2f3fafaf3fcfcfedffffff3fffef0f2ff5efff891fff113f3f7fff",
  "bff18f2f2bffffffffbf9dfffffff6cdffbfff95ff8efb9e0ff1f62e3fde8e0fd64f75d68df1f6ff2f977d",
  "f3becead979d1fbeac05f7bf3f9f4d2bffffffbfbd9dfffffff3cdf3a7f833ffffffbbfffff3ea7f2fdf3g",
  "13/3fff7fa76cf2abeaba337b3327fdf7ffff37a35fbaffffffbffdbfffffffca9ffb9bf9d9df9bbbfa9af",
  "9faafbf9a8a8feeffef9a8889bfffag13/bf9b99fe8f8dfffbb9aaababffffff9bf9fdg120/93f991affeb",
  "bf66ef7g18/07888f32fabf0f2cf9aaf88bffffff2e5885f7bf9f8b88edffffff9fbf9dffffffefc9faaaf",
  "ebaaecadabb8bfbfaafbfefab9feeefffaa889abbfbbffabcfaeaabfbffdddfbeaabfffffffabaabafffff",
  "ffffddg117/dff6f6fe64ffceeeffffffff7f7g14/6cef6f6feeefeeffcffceecffdg14/dg25/6cffef6fe",
  "fffe8ffef2cefff6bffff3aefffeeff6f28ef2f2fefff6eff5fa8ff8f3fff3fecffff7bffff2fff8ffffff",
  "ffbffdffffffdfddg14/dffffdg18/57df55g24/775ff5ffffddg24/df9bf3d6fef49e9aff3f3ff1ffffff",
  "72faffd64ff4f3bbf9fffffff2aef0ba8fff131bf1f6cef5ffbbf1da8bf9ffffffbbbbg225/6fbfffff87f",
  "fffbeffeaefffeag10/66f7ff7d97ff7fbffff3cffffaag10/186ff7bf7fff4eg21/ac9feffff8dfedbfff",
  "fcffdfffffffacbcfffefeefac99cffffaefaeffffac98cfbfbbffecdcdffff9dg13/bffdg13/aefa63bfb",
  "ffb362bfffe6fffaebbefefefefaefaabffffff373ff3aeababf73f372f6a2ff7ff3fa72a2bfffffffffbb",
  "fffffffca99ffcefe4f8e8f9f9b9ffffaabbf8b8e0fee6f6f9a886ffafa6f8b2fffefcfdfbb19g10/bbff8",
  "b08ffffffff9fb99fffffffcfebf6cffaff9ffffe7f6afffffbffaffeffdffff5fffafcg14/effc5ffff5g",
  "11/5ff6efeffffffdffffdffffffe6ffffdfffcfcedffff75ffffefffff6dfefcfdfffffffff7ffffff67f",
  "ffeedfef575fffe65fefffffdfefffeg19/df99ffdff91fffffff7a2bg14/ef6f7f4efc5f7efe7g13/5b19",
  "1fff191ffffb3fcf387ffffffffbfbfffffffff299ff8afcffaffaaf5g12/6ba2fd7df7f0f9c0fffffff53",
  "bdffaaf88f1fd91f269f4g140/efdfffffcddeefeeffffffffefefffefeefdg12/efeffeefcfdfeffeffff",
  "fffeffccdffffddceffefffffffdffddf"]

/-- Packed bitset 8 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask8 : Nat := sunMask% [
  "g116/eg11/eeffffefffffee7fffef7g17/7fffffffffefeg17/7g34/bbg14/3ef7fffff3g17/7ff7fffff",
  "bfbbfff7bbg11/3g17/bg12/bffffffffbbbbffbbfbg18/bbbbbbffffeg13/bffbbbg10/bbbbbbbbffffff",
  "bbfbg122/bffbb7bffebff67g21/bffabf76feff3ffffffffaag14/7bg15/bfbfbg13/affebaaffafabbfb",
  "fbffffffffabbfffffffaaaabafffffffbfffbfbabfbg18/bbbbbbg131/6ffff6fffefeeffffffff7f7g14",
  "/efffff6ffefffffffffefeeg44/eg11/afffffefffffbffff3g11/abffbf6fffff7fffffbaffbfffff3ff",
  "fffff7bg17/bg128/effffffff7fffffffff77g23/7fffeg267/bfffffb7ffffbeffeaeffffeg55/7g27/e",
  "bfeffffafffffffffeg10/beg22/bfffffbebaefffbbg26/bg121/bffffff7ffffffffbfffffbfbbfbbff7",
  "g17/7fbg14/bg15/bfbg22/effeeffbffbffffeff6afffffbg38/7g158/bbffffffffa3bg23/efffefeg17",
  "/bbg11/bg14/bfbg11/bffeffeffaffaag14/7fbbg19/73ffffebfaaf7g158/effefffeg34/eg12/eg37/"]

/-- Packed bitset 9 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask9 : Nat := sunMask% [
  "g115/eg17/eg11/eg17/6fffff7fffffeg17/7g29/7g53/7g17/7g11/7g257/6g28/76feff6fffffeefeff",
  "ffffffeefef7f7g297/eg11/eg79/efff7fffffff6fffff6fffffefffffffff7fffffff7fffff7g94/77ff",
  "f7g48/7g11/7ffffff6fff7g13/6g17/6fff7fffff7feg313/eg33/eg29/efffffffffeg11/efefffffeff",
  "fefffffffeg64/efffffeg23/eefffffffff7fffffff7fffff7g148/7ffeg43/e7g168/eg89/7g16/7g12/",
  "7fffff7g17/7g10/7fffff77g143/eg29/eg17/efeffeefffffeg23/eg16/"]

/-- Packed bitset 10 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask10 : Nat := sunMask% [
  "g12/bg23/bg17/bfffffbg10/bbfff7bbf7f7ffffffbfffffbg21/dg10/bg29/bdg23/dffffbfffffbg17/",
  "bdfffffffff3ddffbff97g19/bfdg19/7fb7ffffbbfbffbffb3fbffdg10/dfffffffffbffdbffffffffb9f",
  "fb9ff9d9ff9bbbg24/9b9999g18/bffbbbff9f9ffffbbfbbbbbbffffff9bfdfdg121/7f9d9ffffbbfffff7",
  "g22/bff3fbbffffff9fbf9dbffffffff7bbfffbf9g15/bf9dfffffffffbfbfffffbfffbfbg14/bbbffffff",
  "fbb999bbbfbbffffffffbbbfbffffffbfbbbfffffffbbbbbbg133/7fffdg31/7fffff7g15/dg17/dg38/dg",
  "44/dffdffdffffffffdg14/dg20/ddg39/7dfd7g25/75fffffffdg31/d7fffdffdffffffff7fffffff7g11",
  "/7fffdfffffff7fffdffffffdffffff7dffffffff5dffffdg237/bfffffdg41/bg22/bb7fffff7g26/bd9f",
  "fffffddg11/dfffffffbdbdg20/bffffffdddffffbbfffdddffffffdg13/bffdg117/ddffdfffdfffffffd",
  "g11/9fdg21/9bffffffdfdffff9g26/9ff99g10/bffdffbg20/bg14/bfdg17/ddg16/dg12/dffffdg117/9",
  "ffdff9g32/dffdg23/9ffff99g11/dfffffffffbfbg11/bffdffdfffffbbfdg14/bbg28/9dfdffdffbg245",
  "/"]

/-- Packed bitset 11 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask11 : Nat := sunMask% [
  "g24/dg29/7fffff4g11/dfffff7g10/dg17/dfffffffeg16/deg11/eg10/defffff6g11/effffd7g11/7g2",
  "9/7fdfffffcg45/7g11/7fffffffdf7fffff7fffffefffffffffdg231/7fdfdfffffff7fff7g21/dfff7g2",
  "5/df5f7fffffffffdg11/dg229/6fffefffffeg25/efffef7fffffefffffffffcg17/dg31/6fefffefffff",
  "7fefffffffff7g11/efefffefefff6g33/dg21/dg19/dg48/77fff5g36/d7fffddeffff7ffff7g23/dffff",
  "fff6g10/dffffff6fff5fffff5fffffdg235/6fffffffcg39/7g13/eg11/eg43/dg11/dfffffffeg23/eff",
  "fffefdfefffffffefdfdfffffdg30/eefeffffffff76g11/eg10/eeg10/77g11/7g11/7g29/eg10/deffff",
  "dg14/eg20/dg14/dg38/efffffcffeffdfffff7ffeg11/eg11/efcg17/ddg16/5fffffeffffffdffffdfff",
  "fffe6g10/eefffff7g11/6g16/7g11/eeg10/e6g37/dffdffdffffffff7eg22/cefcff7efeg14/dffdg39/",
  "7ffffeefcffefffff5g12/efeffffffffcg11/57g10/dffdfff6g145/dfffffffdeffeg17/eg17/effeg17",
  "/effdfdfffffdg12/dfffff"]

/-- Packed bitset 12 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask12 : Nat := sunMask% [
  "75ffff44f5fffefcfcffffff4cf4fcffffffc4f4ff44fcf4ffffff44f4f444fff5cefcfe46f5f445f4fc55",
  "fff545f4f4ffffff46fff475fff555f5fffdfdfdd5f5f5ddf5f5ffffffd5f5ff55f5f555f5f55df5fd75f7",
  "f557f5f555f7f55ff5f5f5fff555f5f5fffffffffdfdfdfffdf4f5fffcfcfffffffff5f5f4g19/4f4f4fcf",
  "ff4f4f4f5f7f7f7f6f6f6f5f6f4f5fff5f4f4f4fffffff5f5f5g108/75ffff55f5ffddfdff57fdff77f5ff",
  "ffffffddfdff55ffff55f7ff5dfdff55f5fff7f7ff5ff5ff55f5ff55ffff55f5ffffffff77ffff75fff5fc",
  "fdffccfdfd44f4f5c4f4f5g12/44f4fd55f5ff44f4f5c4fcf7eefeffffffffc4f5f555fff544f4f5ffffff",
  "44f5f5g216/75ffff64ffffeefffe64fff465fff4ffffffe6ffff64ffff64fff665fff464fffd6ffff47df",
  "ff464fff67dfff57ffff5ffffffe4fff475fff5g12/44f5f744f4ffffffffc4f4ff66f6f744f4f544f4f54",
  "6f4f54ef4f546f4f544f5fd55fff564f4f5ffffffcff5f577fff544f5ffffffff76f7f6ccfdfcffffffc4f",
  "dffffffff46f5ff44f5f444fff566fff644f5f444f5f4f7fff7g15/5f475fff554ffffdcfffc54ffff54ff",
  "f4ffffffdfffff54fff4f5fff5fffff454fff556fff454fff454fff45dfff554fff4ffffff74fff575ffff",
  "44f5ffeffcff44f4ff4cf4ffffffffccf4ff55f5ff55f5ffc4f5ff44fcff46fcff44f4ff55f5ff57ffff4f",
  "f4ffffffff44fdfff5ffffccfdffccfcffffffff4cfcffffffffe6f6ff54f4ff54f4ffe5f4ff44f4ff66ff",
  "ff44f4fff4f4fff5ffff4ffcffffffff44f5ffffffff44f7ffccfcfc44f6fcg12/c4ffff44f4ffc5f4f444",
  "fcf446f4f5fff4f4ffffff6ff6f6ffffff4ff6f4ffffff66f7f677fff546f7ffcefdfc46f5f446f5f4ffff",
  "ffc6ffff4ef5f446fdf546f5f44ef7f746fdf446f5f44ef5f457fff5g12/56fff4ffffffefffffeefcfc66",
  "f4f466f6f4ffffffeef4ffeefcffeefdfc6ffff6ffffff6ef4fc66fff4f6fffcffffff67f6f4ffffff66f5",
  "f475ffff66f7ffeefeff4cf4ffc4f4ffffffffc5f4ff66g10/46f4ff4ffcff4ff4ff65f4ff44f4ff57ffff",
  "44f4ffffffff66f7ff7ffff54cf5ffcefcfc4cfff44cf4f4ffffffeef6ff5df5ffccfcf4ccfcfdffffff4f",
  "f4f46cf4f4fcfff65dfff5fcf4f6ffffff4cf5f475ffff66f7ffcdfcff44f4ff44f4fffffffff6f6ff44f4",
  "ff66ffff44f4ff4ff4ff46f4ff46f4ff64f6ff5fffff44f4g11/5ff75fff554f5ffdefdfcf4fff4f6f6f6f",
  "fffffc4ffff44f4f544f4f44cf4f4ffffff46fff5d5f5f564f5f455fffd55fdf5ffffff44f5f4f5ffff55f",
  "ffffcfcffccfcff54f4ffffffffc4f4ff44f4ff44f4fffffffff5f5ff46f4ff44f4ff44ffff55ffff5ff4f",
  "ffffffff4f5g110/7dfff54cfdffccfffcfefef64cfcf4ffffffeefeff4dfcf44cfff4fcfcf44cfcf54eff",
  "f45ffdf5cffcfeddfff5ccfcf4ffffff4cfff4"]

/-- Packed bitset 13 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask13 : Nat := sunMask% [
  "f5ffff74fdfffffcfdfffffffffefdfffffff7feff4ffff5ffffff6effffccfff7dfffffc6fdf545fcfff5",
  "fff5fffff5ffffffdffffdf5fff5fdfffffdfffdf5fff7ddfff5fffffff5ffffddfff5g13/dfff7f7fff5d",
  "5fff5dffff5f5fff5fffff5g11/dfffffdf4fdfffcfcfffffffff5fff4g25/efffef4fcf7f7fff7f6fef6f",
  "5fef5f5fff5f4fff4fffffffdfdfdg217/5fffdffffffddfdfdccfcffd4fef7g12/44g10/66feffccfcf7e",
  "efeffffffffc4fff5f5fffff4fffdffffffdffdfdg216/75ffff64ffffeefffe64fff675fff4fffffffeg1",
  "6/67fffeecffffeffffcfdfffcg11/dg13/dfffffdfffdg13/4fff7f4feg11/efff6g11/efefff6fff7fef",
  "ef5fffef5fdfffdf5fffff5fff5g11/d77ffff7ffdffffffff77fff7fdfffdg25/7ffff55fff7g12/55fff",
  "5g24/77ffff7fffffdcfffc54ffff74fff4g12/54fff4g11/effffff5ffff4d5fff4d4fff5fdfff5f4fff4",
  "g18/6ffffffffcff5ffdffdffeg14/5g11/efffff4ffcff4ffcffcffcff5ffdg20/dffdg117/4fffffcfff",
  "cf4fefeg13/4fffff4g11/7fffffffcfffffefcfffffffffeg13/cg18/7effffdffdfd56fdf756fff4ffff",
  "fff6ffff6ffff4ffffff6ffffe4effff66fdf4c6ffff4efdf5f7fff5g12/dffffdffffffefffffeefcfcf7",
  "fff776fef4fffffffefeffeg11/6ffffeffffff6efdfcf6fff6f6fffdfffffff7fff4fffffffffdfdfffff",
  "f66g10/4cfcffdg12/5ffff66g10/66feff6ffcff4ffcfffffdfffffffff7fffff5g22/6ffdffcffcff5ff",
  "ff67ffef6fffffffffeff5g23/cffdf4effcf4g11/5fffff6ffffffdffdfdf7ffff76ffffddffff54fffff",
  "4g11/6ffff5cg10/7g11/dfffffd6ffff74g11/4g17/7ffff7ffdffdffdfff5fffff6feg14/44g10/6efeg",
  "14/d5fdff67fffffdg17/dg10/75fffffcfcffeffeff54g13/eff55g17/7fdff66feffcefcfff4g136/7df",
  "ffffcfdfffffffdfefeff5cfef5fffffffefeff5dfff7fffffffefeff4efcf76ffff5dffdf5cffcfffdfff",
  "5fcg10/ddffff"]

/-- Packed bitset 14 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask14 : Nat := sunMask% [
  "g29/dfffffff7ffffcffffdffffff7effffceffffdfffffd7ffff77fffff7fff5g17/dg24/dg17/dg24/7f",
  "fffd7ffffdffffff7g29/5fdg49/ef5fff7f7fff7f7fffffdfef5f5fff7g15/dfdg241/7fff7g13/5g11/7",
  "fffffffff7g13/dfff7f5g21/dg222/6dg11/dg34/77fffeecffffeffffcfdg15/dg37/5fff7f5feg15/eg",
  "11/efefff6fff7fefff7g42/7ffdffffffff77fff7fdfffdg48/55fff5g30/7g11/55ffff77fff7g12/d4f",
  "ff4g18/dffff4d5ffffd4fff5fdfff5g24/7g11/5ffdg20/dg17/6fffff6fffffdffdff5ffdg20/dffdg11",
  "7/7g11/5g35/7g13/efefffffffffeg44/dfffffdg12/effffeg17/ceffffeeg10/deg22/dg24/7fff7f6f",
  "ff5fffffffefeffeg11/7g11/6efdfdf7g31/dfdg18/ddg22/eg12/efeffefffffcffffffffdg38/eg11/d",
  "ffffffffeg14/dg28/4g17/5g12/dffffdffffff77g10/77fffff5g11/6ffffdg11/7g11/dg12/4g34/7g1",
  "8/6feg26/7efeg14/ddfdfff7fffffdg17/dg11/5g16/5g14/effd5g17/7g10/dffdfff4g143/dfdg27/ef",
  "effddg13/effceg16/cffdfffdfffdg12/ddffff"]

/-- Packed bitset 15 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask15 : Nat := sunMask% [
  "g15/eg11/eg11/eff7ffff7ffffff7eg17/efff77ffeg31/5g11/dfffff7dffff5g41/7fffff5dg10/dg23",
  "/dg19/dfff7g31/cfcf7fffff7fffffffdfff5fdfff5g13/dfdfdg245/7g53/7g246/7dg16/7ffff7g24/7",
  "ffffffdg11/dfffdg53/7fffeg29/eg11/ef7fffeg55/7fdfffdg30/dffff7g42/7fffff7g12/dffff7cg1",
  "7/dg22/5g11/dcfffffdg28/7g11/5fffffdg17/7g11/efffff4fffff6g11/5g150/efffefdg17/cg31/ef",
  "cfffffffffeg44/dfffffdg12/eg16/efffffeeffffeefffffeffffdeg34/eg32/eg14/effffeffffffeff",
  "dfcfffffeg27/dfdg18/5dfdg20/7g11/eefeff6ffcffcffefffffdg38/effffffffeffdffffffffefefff",
  "ffffffeg26/dffff4fffff4g11/5g132/7ffffffffdfffffffffefeg26/6efeg15/dfdff6ffffffdg17/dg",
  "11/dfffffdfcg23/eff7g32/cfffdg136/7dfffffdfdfffffffdffffff5dfff5fffffffffeff7dg11/efff",
  "f4efcf7fffffdfffffdcffdfffdfff5g13/dffff"]

/-- Packed bitset 16 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask16 : Nat := sunMask% [
  "g15/efefffffffff6fffffffffef7ff7ffff7ffffff7ef7f6g13/efffe7ff6g13/6ffffff7ffff77ffff57",
  "ffffffdfffdfffff7ddfff5fffffffdfffffdfff5ffffff7ffffffdg11/dfff5dffffffdfffdfdfff7g25/",
  "efcg11/df7g31/efef7fffff7g11/7fffff7g15/df7g243/7f7g15/7g11/7f7g23/7g246/7dg16/7ffff5g",
  "12/7dg10/7ffff7g17/dfffffffdg21/7g21/5f7fff4g17/7g11/eg11/4f7fffcf7fffffdfffffdg15/5f5",
  "fffff5g15/7f7fffffefffffffdg16/eff7f6cffff7effff6fdf5f4ddfffffffff7g15/5f5g114/7ff7fff",
  "ffeff5ff7ffcg14/7ff7ff7ffffffffeff7ffcfffffcffefffff6ff5ff7g20/7g11/ecfdffccfcffffffff",
  "4ffcfffffffffef6fffdg10/efffffccf4fffefffffdfcfffdf5g20/7df5g11/7g11/7fdg13/cg23/ef4ff",
  "fff6fefffffffff6g32/eeffffdg11/cg12/eg17/effffeeffffcefffffeffffdeg34/eg14/5g17/6fffff",
  "dffffffffeffff7ffffffeffdg35/df5fdg16/dffdg15/dg16/eefefffffcffcffcg21/cg22/edfdffcffc",
  "ffdfffffcdf4g11/6fffdf5ffffffffeffeffffffffdffcfffffffffdfffffdg17/df5g110/7dfff5fffff",
  "ffefffefffff7fff7f6g24/6ef6f6ffffffeefff7fff5f56ff7f7fdfffdfdfff7fffffffdf5f5ffffff7dg",
  "13/dfffffdg11/eff7ffdg29/cfffdfffffdg135/deffdffdffffcffffffcffcfcfffffffffefffffdg14/",
  "cffcfffffffefffffdcffcfffffffdg18/"]

/-- Packed bitset 17 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask17 : Nat := sunMask% [
  "g15/efeg19/ef7ff7ffff7ffffff7ef7f6g13/efffe7ff6g20/7ffff7fffff5g17/7dffffdg47/5dg10/dg",
  "31/efcg47/ef7fffff7g11/7fffff7g15/df7g261/7g11/7f7g23/7g246/7g35/7dg10/7ffff7g17/dg51/",
  "5f7fffeg17/7g11/eg11/4f7fffcg13/dg15/5f7g21/7f7g33/7f7fffff7fffffffdf5f5g144/7ff7fffff",
  "fff5ff7ffdg14/7ff7ff7ffffffffeff7ffefffffeffffffff7ff5ff7g20/7g11/edfdfffcfcffffffffdf",
  "feg15/dg10/efffffeefefffeg11/df5g20/7df5g39/cg31/efeg60/dg12/eg17/effffeeffffcefffffef",
  "fffdeg49/5g17/efffffdffffffffeffff7ffffffeffdg35/df5g18/dffdg32/eeg58/effffffffeffdfff",
  "ffdffeg11/6fffff7g20/dg38/7g110/7ffff7fffffffefffeg11/eg24/7ff7f7ffffffeefff7fff5f56ff",
  "7fffdfffdg13/df5f5fffffffdg31/eff7ffdg29/cfffdg141/deffdfffffffeffffffdffefcfffffffffe",
  "fffffdg14/effefffffffefffffdcffcfffffffdg18/"]

/-- Packed bitset 18 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask18 : Nat := sunMask% [
  "g37/effff7ffff7ffffff7efff6g13/efffefffeg20/7ffff7fffff5g17/7g30/7g22/5dg10/dg33/cg11/",
  "dg35/ef7g17/7fffff7g17/7g261/7g11/7f7g23/7g317/dg51/7f7fffcg47/cg29/5f5g222/7ff7ffffff",
  "ff7ff7ffcg14/7ff7ff7ffffffffeff7ffffffffcffffffff7ff5g23/7g11/eefdffccfcffffffffdffcg1",
  "5/dg10/effffffef6g15/dfdg20/7ff5g257/eg26/eg38/df5fdg16/dg35/eeg61/dffdffcffdfffffddfc",
  "g11/efffdf5g20/dg12/dfffffdg17/df5g110/7dg11/eg40/7ff7ffffffffeefffffffdff6ffffffdg17/",
  "df5g41/efffffdg29/dfffdg145/dfffffffcg21/efffffdg17/eg13/ddffcfffffffdg18/"]

/-- Packed bitset 19 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask19 : Nat := sunMask% [
  "74445544445f464cfdffffff5f4657fffffff4645d45cc554f4f556e67f7eeefff564455f4f4554444fff5",
  "4555ffffff54f45f666f77f75ff5df5f5f575ffdff7ff757ff57fffffff75f5dd7df55775f55f77f77ff7f",
  "7777ff77d75ff5575ff5f75f5dffffff575f5dffffffffccdcf4c45ff44cfff4c5f4f4c656fffffffcccdc",
  "fefefff6f45ff67676f66676f64fd4f66676f444f5f44655fffffff4555cf4c454g110/445dff445fff4ff",
  "dff44f5ff6677ffffffffccddffcf55ff4455ff667fff677fff455fff4455ff44f5ff44f5ffffffff545df",
  "f4c55f5755dfffffff57dfdfdfdfdfd77f7fffffff5755ff5f55ffffdfff7f777f77777f7f777f5755ff57",
  "ff7f5755g15/7555g108/744ef64444ff544cfc4444f45446f6fffffffd55fdefeefe464cf666eef6f777f",
  "74644ffffffff6544f5f555f5g12/4c44f47444f54644ff445cfccdccfc7666f6fffffffcccfc44c4f4666",
  "6f66766f6eeeefe4644f4c444f4fffffffe4cf5ffffff5454fcf444f4755f7f54445f554cfc5445f654465",
  "eg12/74e45f5664f6feeefff66f76d6445fffccdcfffffffccfddffffff5454dc5644577555555f555fff5",
  "dfd5555f75557d7fffffff5575d5fd5755755557f77f7f777f7575555d55555fffffff555f5ffffff77777",
  "fdddddd74cd5c446d7f4f4cfc555dfd544e5efffffff5fc5cc4cc5c465c5dffffffee6eff46cc5cc44c5cc",
  "44cfdf55f5dffffffd45d5c444c5cfccfdd5f555f444dff4445f7544757fffffff6677f44c755dfcddde67",
  "777eeefff66455fd555555c45f5f64555ffffff5fd55d4445557f44ff4c54ff4c4cfff644ff5446g14/c4c",
  "fff5755ffe66effe666ff4644ffcdccff44f4fff666ffffffff56f4ff4f44fff6f67ec4445fc6fcfcc4f4f",
  "cd5575ffffffff4565cd5d55dc6465cee667ef6667ee7667effffffe666g14/d4545cc6455ff445d5d55fd",
  "fd55dfdd5f5f5d447defffffff445ffe4f7dcc645d4e667fee667f6c6f5f4e667ffc445f5fc45f5ffffffd",
  "455dccc45d4744454c456df454cfcddddfdf44656fffffffcccdc44cd56d64454666676e66676464454d4c",
  "45cg19/55f5f64455474645g13/6666ff54665fffffffff745f64e45f46645feeeeffe6667fc6645fcf655",
  "ff577fff4f45ffffffff6755f66667f75575544465f445eff4446f6d4f656fffffff6665c4cf654464654f",
  "66f76eeeefe464654c4465444cefff44f55ffffff54565c444654f44f5444cf5f444fff676ffe574f5ffff",
  "ffff44ffc44cf54464f546f6f76f66f76cfcfdcef6f76444ffdfcefddffffff545f5cffffff7444545f555",
  "f446dfcfffffff45656g18/66f676667676ffffff4644f4c444744544f5fcf45dffffff5474dce7f676ff4",
  "cf4f44cff444cfce64ef455fff7ffffffffccfc46ccf4c6cef4f66ff6e6fef6664cfccfccfcc44cf5ff5ff",
  "5ffffff555cfff6fef67d555555555f555dfd555df5g18/55d755575555ffffffff7f7757dd55d75755555",
  "5f5f77f77ffffff55555d55555f75f47444f47f54fffc44f4f454f676fffffff4f47e4cf47446fc7466f67",
  "6e6f6f646fc7cd4f4f44ff4f7f5f575ffffffdcfcfc44ff74"]

/-- Packed bitset 20 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask20 : Nat := sunMask% [
  "74445544445f464cfdffffff5f4657fffffff4645d45c4554f4f556667f7eeefff564455f4f4554444fff5",
  "4555ffffff54f45f666f77775ff5575f5f575ffdff7ff757ff57fffffff75f5d57df55775f55f77f77f77f",
  "7777ff77d75ff5575ff5f75f5dffffff575f5dffffffffccdcf4445ff44cfff445f4f44656fffffffcccdc",
  "fefefff6f45ff67676f66676f64fd4f66676f444f5f44655fffffff4555cf44454g110/445dff445fff4ff",
  "dff44f5ff6677ffffffffccddffcf55ff4455ff667fff677fff455fff4455ff44f5ff44f5ffffffff545df",
  "f4c55f5755dfffffff57dfdfdfdfdf577f7fffffff5755ff5f55ffffdfff7f777f77777f77777f5755ff57",
  "ff7f5755g15/7555g108/7446f64444ff544cfc4444f45446f6fffffff555fdefeefe4644f66666f6f777f",
  "74644ffffffff6544f5f555f5g12/4444f47444f54644ff445cfccdccfc7666f6fffffffcccfc44c4f4666",
  "6f66766f6eeeefe4644f4c444f4fffffff64cf5ffffff5454fcf444f4755f7f54445f554cfc5445f654465",
  "eg12/74e45f5664f6feeefff66f7656445fffccdcfffffffccfddffffff5454dc5644577555555f555fff5",
  "dfd5555f75557d7fffffff5575d5fd5755755557f77f7f777f7575555d55555fffffff555f5ffffff77777",
  "fdddddd744d5c446d7f4f4cfc555dfd544e5efffffff5fc5c44cc5c465c5dffffffe66eff464c5cc44c5c4",
  "44cfdf55f5dffffff545d5c444c5cfccfdd5f555f444dff4445f7544757fffffff6677f44c755dfcddd667",
  "777eeefff66455fd555555445f5f64555ffffff5f555d4445557f44ff4454ff444cfff644ff5446g14/44c",
  "fff5755ff6666ffe666ff4644ffcdccff44f4fff666ffffffff56f4ff4f44fff6f67ec4445fc6fcfcc4f4f",
  "cd5575ffffffff4565cd5d55dc6465ce6667ef6667ee7667effffffe666g14/d4545cc6455ff445d5d55fd",
  "fd55dfdd5f5f5d447defffffff445ffe4f7dcc645d4e667fee667f6c6f5f4e667ffc445f5f445f5ffffffd",
  "455dcc445d47444544456df454cfcddddfdf44656fffffffcccdc44c556564454666676e66676464454d44",
  "45cg19/55f5f64455474645g13/6666ff54665fffffffff745f64e45f46645feeeeffe6667f46645fcf655",
  "ff577fff4f45ffffffff6755f66667f75575544465f445eff4446f654f656fffffff6665c44f654464654f",
  "66f76eeeefe464654c44654444efff44f55ffffff54565c444654f44f54444f5f444fff676ffe574f5ffff",
  "ffff44ffc44cf54464f546f6f76f66f76cfcfdcef6f76444ffdfcefddffffff545f5cffffff7444545f555",
  "f446dfcfffffff45656g18/66f676667676ffffff4644f4c444744544f5f4f45dffffff5474dc67f6767f4",
  "cf4f44cff444cfc664ef455fff7ffffffffccfc46ccf4464ef4f66ff6e6fef6664cfccfccfc444cf5ff5ff",
  "5ffffff555cfff6fef675555555555f555dfd5555f5g18/55d755575555fffffff77777575555d75755555",
  "5f5f77f77ffffff55555d55555f75f47444f47f54fffc44f4f454f676fffffff4f47e44f47446f47466f67",
  "6e6f6f646fc7cd4f4f44ff4f7f5f575ffffffdcfcfc44ff74"]

/-- Packed bitset 21 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask21 : Nat := sunMask% [
  "7f6677ffeeff6f6effffffff7f77f7fffffff6667fefeeffffffff6ef7f7ffffff7777f7f6f7777777fff7",
  "77f7g19/75ff5ff7fff775ffdff7ff75ffff7fffffff75f7dffffff77fff5ffff77fffffff7ff7fd7ffff5",
  "75ff5f7df7dg20/cefcffccfffffffffccdf4g13/ccefcg16/76fffffff66ff6f6fe76f45cf5f5fff5g13/",
  "4ec74g110/455dff67ffff6fffff4ff5ff6ff7ffffffffefddffcf75fff755g14/7f5ffff555ff67f7ff55",
  "f5g14/6d5dfd7d5dfffffff57dfdfdfdfdfd7ff7g13/5fd7ffffdfff7ff77g15/d5ff57ff7f57dg16/7d55",
  "g216/7544f5ffffff64fcfccdccfc7666f6g12/44f5f46ff6f667fff6ffffffcfccfcddf7f5fffffffffdg",
  "21/55f7ffffffff54efff447f6fc4g16/ee67ff6fef7fefefffffffff6f65ffffedcffffffffdfdg14/66e",
  "7777f55f5f55ffffffff7777f7dddg10/5575dffffff57f5d5g12/575555d5f555ffffffffddfdg18/77ff",
  "7f6fffff6ffefe777fff767efefffffff7fe7ee7fe7ef6fe7g13/effefefffffffe7effff7f7g13/667e7f",
  "fdffdd5ff5fffdfdff44f5ff5cg16/44f77ddffdfde6f7ffffffff66f55fd5f55d5df5fdf7f55dg12/4ffd",
  "5dfff7ffefffff6efefff6f6ff7ff6g15/6ffff77f7ffe6g10/66ffffeffffff6f6fff7f7g14/6ffefff7f",
  "67edf4effe6fcfcc4f4fcf557fffffffff4ff7cddd57ff7f77dfff77fffffffe7667effffffe666g28/eg1",
  "0/ddffddffffdddfffefffffffccfffecfffccefdffeffffeffffffeefdfceeffffddcdfdfddffdg12/dce",
  "fdfffffffcff6ff654cfcdddffdf446f6fffffffccedc46cdffdefddc66f776ffffff46455cf4f45cg24/7",
  "5fd557564g14/6666ffdeeeg10/76ff66e6fff6f4ffeefeffffffffcf76ffeff5fffffffff5f7g14/666ef",
  "fffffff4ff6ff6ffeff4f7ffffff6feffffffff76fe5ff7f5cffefcg12/df67f4dff6f4g11/5g12/4feef4",
  "f55fdf7fefff744fff77fffff74g11/5fff5dcfffffffff7g11/dfdfffffffff544ffffdffdg20/76fff7f",
  "7fff7f7g10/676feg18/66f67e66f67eg13/ef67e67f6ffffff7g13/e7fe7eff6cffff4efffcccffefcfff",
  "55g12/eeff46cfffc6fffff6g16/cffcfff44dg134/7dfc746ffcff7ffffd5cfcff5dfff7fffffffefe7e4",
  "cfc7f5eff746efe76ffffff6efd7cdffcf4cffcfffdfd75g12/4cff7f"]

/-- Packed bitset 22 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask22 : Nat := sunMask% [
  "fffff7fffffffffeg21/ef6g14/7ef7f7g13/ef7f77ff7fffff7f7g23/5g17/7dffff7g42/dfffffdg10/d",
  "g23/dfffdg63/efef6fdfffffffff5g13/dfdf5g245/7g29/7g47/7g228/eefefeffffff7efef6g12/7dfd",
  "ff6ffef66ffff6g13/dfff5fffffffffdg41/7f7g25/efef7fffefffffffffef6fffffefcg29/77g17/7ff",
  "7f7fdg22/5ff5f5g54/7fffff7g17/7g77/7g11/7ff7ffffffff5ff5g20/7ff7ffdfffffeff7ffffffff6f",
  "fdffdff5ff5ff5fffff5g14/6ffdffffffffefffffeefeffffffff7ff6g23/7ffeg12/effffeffffffff6g",
  "20/6g18/efefeg19/cfffffdfffffffffdg15/efefffffffffeg39/dffffdfffffddg11/cfffffdffffcef",
  "fffeg11/eeffffeeffffdffffffdg17/cg10/eff7g17/6f6fffffffffefffffdfffffdfd6ffff6ffffffef",
  "fdfcfffffcg24/7ffdf57dg16/7ff7g20/7g11/eeg19/5g11/7g14/eeg19/effdffffffffefefffffffff6",
  "fffff7ffdffefcg12/dff7f4fffff4g11/5g17/4g114/7g18/ef6feg18/6ef6fe6ef6feg15/7ff6ff7g39/",
  "dfcg23/eff7fffffcg23/cffcfffdg136/7dfff57ffdg14/5dfff7fffffffffeff7dfdff5efff4fefef6g1",
  "1/cdffffddffdfffdfdf5g12/7dffff"]

/-- Packed bitset 23 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask23 : Nat := sunMask% [
  "7f77f7fffffffffeg21/e7eff7ffff7ffffff7e77f7feffffff7ff7fef6f77f76ffff77f7g12/7f7ff7ff5",
  "ff5ffff7fdg10/75ffff7ffffffffdffdffffff7fff7fff7f7ffffff7fffff7dffff55f5ff5ffdf7dg20/d",
  "fdffcf45ffcecfffec7f6fdf7f7fffffffcccdeg14/7f7ffff677fe6ff6fef676fdd7f7fef6f7g14/e776g",
  "112/dffff7g16/77g12/dfffdffffff5dg10/7ffff75fffffddfffffffff75g16/5fdfff77g22/77f7g15/",
  "7g11/7f7ff77f7fffffffff7ffff7ff7g23/7g222/6f76ffeefefeffffff7e66f6fffffffcecfc7df5f5ff",
  "ffff6f66f6feeefffffffffdf4f4fffffffefcg22/df7g14/ec7f6fec6g18/7ffef6f6ffeefffefff7fef4",
  "fffffcddfffffffecfdg15/c5777fd5d5g12/7f77f7dddg10/d575dffffff5ff555ff77f7ff77f7df55f5d",
  "df575ffffffff77f7g14/ddfd7ddd5f7d7f7fdffcffff5fff5d5eg11/c5fffdd7f5ffc5g10/efffffcffdd",
  "fcdffffefffd5f5g13/7f7f7ffddfddff555fddedffdfd7g15/e677ffdf775dffffdeef7f7ffffffeeddff",
  "ddf555dc55f7fe4555g12/ed4d5dfff5ffecfcffccfcg11/6g15/dfffffff5ffeeffffeef6fffef6ffcdfc",
  "ff5df5g20/6ff5ffffffffecdedfeefefefefefeg13/cffdcfddfffcffedcg12/effefeffffffeeg35/d5f",
  "ffddffffdfffffdcg11/c4ffffdffffceffffeeefffee6fffceffffeeffffdc4ffffc5g15/edcfffffffff",
  "eff6ffffffffdfdfffff66f6ffffffffccdcffffffdffddd6f6776ff6f77cfcdfcfffffeg24/6f65547d75",
  "7g13/7ee7fffc6g11/7f5f7df57ffefdffeeefffef6f7fffffffcff75ffffffffef55g13/efeffffd7755f",
  "c6e5fdcfeffde66fedcf6f6fffffffe66fffdf77fdef654fe7f77feeeffdefef4feff54fceefffcff55g13",
  "/d6774g108/7dfff5ffdfffdcedfefffffffed6f6g18/6ef6766ef676ffffffeecff4dff5f56fe7fffcff5",
  "dg20/5dfffdcffffdfcffefceff5dg12/eefffffdffcffeffff6fffffffffef6effeffcfffd5dffff5g129",
  "/7dfff77cffffdcfffefefffe5cfffeg12/7dffff5efff47efff6fefff7fefffcdffffcdg10/5g12/7dfff",
  "f"]

/-- Packed bitset 24 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask24 : Nat := sunMask% [
  "7g14/eg21/efeff7ffff7ffffff7ef7f7feg11/ef7f77ff6fffffff7g12/7ffff7fffff5g17/7dffff7g35",
  "/7fffff7dffff5dg10/dg43/dfff7g33/ef7fffff7fefef6fdfffffffff7g17/7g117/7g17/7g23/5g17/7",
  "fffffdg11/5g47/7f7g15/7g11/7f7g270/7g17/7ffff7g12/7dfdffffffff7ffff7g17/5fffffffffdg41",
  "/7f7fffeg25/7g11/7fff6fffffefdg27/7f77g17/7ff7f7fdg11/dg10/5ff5f5fff7f7fffff7fffff7ddf",
  "5f5fffffffff7f7g18/7dffff7dg16/5dg59/dg16/7ffffffdfffffff7g11/7g15/ef7fffff7ffdfffffee",
  "f7ffffffffeeffffdff7ffddf7fffff7g14/eg11/efffffeefeg11/6g23/7ffeffffffefefffeffffeffff",
  "ffff7g20/6ff7ffffffffedffffeefefeg19/cg15/dg15/efeffffffeg42/dffffdfffffddg11/cfffffdf",
  "fffceffffeefffffeffffcefffffeffffdefffffdg17/dg10/eff7g17/6f7fffffffffeg11/dfdg11/7eff",
  "dfdg30/6ff5f57dg16/7ff7fffeg16/7ff7ffffffffeeg16/eff7g11/5g14/effffffdfffffdfffffefeff",
  "dfffffdcf6fffffffffef6fffdf7ffdef6g14/deg11/cfffffdg17/df7g110/7g12/cfdfefffffffef6feg",
  "18/6ef6fe6ef6feffffffeefffcdff5fd6ff7fffdfffdg25/dfffffdfcg23/efffffdffcffeg20/effcfff",
  "dg137/dfffffdfffffcfffeffffffdcfffeg13/dffffdefffcfefffefefffffffffcdffffddg10/dg13/df",
  "fff"]

/-- Packed bitset 25 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask25 : Nat := sunMask% [
  "g42/7ffff7ffffff7efff7feg11/effff7ffeg20/7ffff7fffff5ffffffdg10/7dg23/7g16/7ffffffdfff",
  "f5dffff5fffffdg33/cfffff7f7g39/6f7fefffffefffefffffffff7g17/7f7g117/7g65/dg11/5g65/7g1",
  "1/7f7g23/7g249/7g33/df5g11/7g17/7f5fffffffffdg41/7f7fffeg25/7g21/cg29/5f7g225/7g11/7g2",
  "3/7fffffffffef7fffffffffefffffff7fffeg34/ecfdffccfcg11/eg15/dfffffff5ffeffffffef6fffef",
  "fffcdfcff5dg22/7ff5ffffffffecffffeefefeg30/cffefeg24/eg143/eff6ffffffffdg29/dffdg14/cg",
  "35/7ffdf5fdg16/7ffffffdg16/7ff7ffffffffeeg16/cg14/5g21/dfffffeffffdeffffdfffffddg17/df",
  "7ffdefffffeg10/defffffefffffcfffffdg17/df7g110/7dfff5ffffffdcfdfeg11/eg24/6ef6f6ffffff",
  "eeffffdffdfd6ffffffdfffdg25/dfffffdfcg23/efffffdffeffeg23/dfffdg148/dffffeg30/dffffeff",
  "fffeg12/dffffddg10/dg18/"]

/-- Packed bitset 26 in the quad geo2r03pos z certificate. -/
noncomputable def certificateQuadGeo2R03PosZMask26 : Nat := sunMask% [
  "g47/7fffffffff7f7feg11/ef7f7fff6g25/7g23/7dg16/dg23/7g12/dg10/dg27/7g11/7f7g39/7f7ffff",
  "fffff7f7fdg25/7f7g117/7g59/7g17/7g49/7g29/7g307/df7g29/7g51/ef7f7fffeg21/efff6fffffffe",
  "fff7fff7g15/eg19/7f7g133/dg59/dg31/7g11/7g23/7fffffffffef7f7fffffffefffffff7fffcf7g32/",
  "effffffdg13/7g15/dfffffff7fffefffffef7fffef6ffffffffddf7g20/eff7ffffffffeffffffefefefe",
  "g21/cffffffcffefeg12/effefffffffffeg142/eff7ffffffffdg46/7cg38/7f5g19/efffffdg17/df7ff",
  "fffffffeg16/eg12/ef7g14/eg18/cfffffeffffddg17/dffffdefffffefffffeffffdeg11/cfffffcg17/",
  "dg125/efffeg11/6g25/ef6f6ffffffeeg13/7fffeg35/dfeffffffffdg14/effffffffcffeg27/dg153/e",
  "g35/efffffeg48/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R03PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R03PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R03PosZMask2
private noncomputable def m5 : Nat := certificateQuadGeo2R03PosZMask3
private noncomputable def m6 : Nat := certificateQuadGeo2R03PosZMask4
private noncomputable def m7 : Nat := certificateQuadGeo2R03PosZMask5
private noncomputable def m8 : Nat := certificateQuadGeo2R03PosZMask6
private noncomputable def m9 : Nat := certificateQuadGeo2R03PosZMask7
private noncomputable def m10 : Nat := certificateQuadGeo2R03PosZMask8
private noncomputable def m11 : Nat := certificateQuadGeo2R03PosZMask9
private noncomputable def m12 : Nat := certificateQuadGeo2R03PosZMask10
private noncomputable def m13 : Nat := certificateQuadGeo2R03PosZMask11
private noncomputable def m14 : Nat := certificateQuadGeo2R03PosZMask12
private noncomputable def m15 : Nat := (sunMask% ["g2592/"])
private noncomputable def m16 : Nat := (sunMask% ["g2592/"])
private noncomputable def m17 : Nat := certificateQuadGeo2R03PosZMask13
private noncomputable def m18 : Nat := (sunMask% ["g2592/"])
private noncomputable def m19 : Nat := (sunMask% ["g2592/"])
private noncomputable def m20 : Nat := certificateQuadGeo2R03PosZMask14
private noncomputable def m21 : Nat := certificateQuadGeo2R03PosZMask15
private noncomputable def m22 : Nat := certificateQuadGeo2R03PosZMask16
private noncomputable def m23 : Nat := (sunMask% ["g2592/"])
private noncomputable def m24 : Nat := (sunMask% ["g2592/"])
private noncomputable def m25 : Nat := certificateQuadGeo2R03PosZMask17
private noncomputable def m26 : Nat := certificateQuadGeo2R03PosZMask18
private noncomputable def m27 : Nat := (sunMask% ["g2592/"])
private noncomputable def m28 : Nat := certificateQuadGeo2R03PosZMask19
private noncomputable def m28c0 : Nat := certificateQuadGeo2R03PosZMask20
private noncomputable def m29 : Nat := certificateQuadGeo2R03PosZMask21
private noncomputable def m30 : Nat := (sunMask% ["g2592/"])
private noncomputable def m31 : Nat := certificateQuadGeo2R03PosZMask22
private noncomputable def m32 : Nat := (sunMask% ["g2592/"])
private noncomputable def m33 : Nat := (sunMask% ["g2592/"])
private noncomputable def m34 : Nat := certificateQuadGeo2R03PosZMask23
private noncomputable def m35 : Nat := certificateQuadGeo2R03PosZMask24
private noncomputable def m36 : Nat := certificateQuadGeo2R03PosZMask25
private noncomputable def m37 : Nat := (sunMask% ["g2592/"])
private noncomputable def m38 : Nat := certificateQuadGeo2R03PosZMask26
private noncomputable def m39 : Nat := (sunMask% ["g2592/"])
private noncomputable def m40 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [169385, 22346, 77, 79445, 167118, 72368, 135840, 28890, 17219, 212, 76855, 176241, 134062,
    79680, 64063, 84403, 64983, 336, 59264, 221317, 31268, 67997, 33639, 59456, 41054, 24076,
    50437, 164183, 42407, 66020, 81488, 120550, 222459, 218944, 124897, 227387, 200637, 22624,
    78294, 7545, 141244, 183696, 59850, 119821, 25489, 17776, 137685, 100736, 18305, 45019,
    112374, 1312, 120864, 173959, 71015, 68310, 68415, 44966, 66129, 120784, 51106, 198063,
    201689, 207346, 167232, 141826, 120641, 41177, 68137, 189826, 70725, 189847, 170182, 69185,
    34500, 755, 102147, 81153, 24202, 59752, 7190, 59858, 43478, 96408, 45259, 73022, 64314,
    129423, 60742, 86228, 59664, 119805, 189190, 45158, 134132, 179134, 28574, 79876, 117777,
    102493, 162301, 102688, 222666, 192364, 46574, 192378, 1762, 134322, 3014, 79618, 1818,
    121733, 61347, 52420, 86292, 192464, 164408, 180549, 204032, 1907, 157257, 134295, 28923,
    180808, 115214, 2923, 64232, 105929, 194503, 61030, 41266, 46026, 152166, 9275, 18621, 98955,
    137891, 40667, 9010, 167881, 60371, 84643, 60821, 42433, 198064, 43642, 52438, 137840, 136600,
    34629, 125495, 125504, 35272, 79775, 92025, 72485, 69454, 129896, 99362, 96424, 84695, 101719,
    46678, 172822, 92338, 206468, 254831, 88061, 52571, 53647, 32555, 164768, 54421, 92877, 34879,
    172986, 10321, 9525, 164841, 135940, 122150, 90164, 34937, 35211, 10689, 11771, 29018, 77451,
    115678, 211338, 38764, 237462, 190008, 100443, 26435, 160365, 2826, 141866, 45354, 65421,
    125538, 2223, 167331, 91448, 138114, 149363, 141405, 47338, 182319, 100458, 61618, 33786,
    251006, 182405, 52611, 65258, 206876, 53665, 3054, 118481, 35745, 118499, 98047, 198898, 3205,
    195528, 84983, 82333, 10149, 147691, 164790, 47044, 217016, 42258, 66939, 106050, 47587,
    74302, 87911, 11938, 115426, 66237, 11392, 3927, 61915, 159093, 175897, 157373, 157484,
    156637, 121049, 73653, 195078, 35898, 18766, 212431, 69685, 60672, 152111, 106808, 67057,
    19565, 38703, 54284, 10765, 44073, 54332, 65603, 127994, 84778, 8498, 108537, 105843, 180827,
    163773, 189991, 238996, 30026, 174696, 32498, 114509, 65514, 41430, 80057, 141418, 187963,
    96649, 11230, 96345, 11290, 11934, 185341, 35053, 24694, 180967, 67005, 176891, 54484, 97612,
    39069, 43693, 109034, 61890, 85734, 195436, 147973, 102560, 125369, 254771, 200255, 60593,
    65565, 23556, 31076, 90799, 142029, 89943, 229464, 137941, 32700, 88239, 122362, 86797,
    108160, 102635, 1980, 32158, 19938, 151174, 170506, 47498, 201748, 40084, 96771, 245082,
    192624, 52354, 114231, 26920, 90156, 205589, 114610, 115893, 209609, 119406, 109630, 232996,
    205612, 218707, 183821, 195656, 78138, 192670, 134970, 254847, 12421, 62268, 54895, 54908,
    190446, 142485, 152330, 12469, 254855, 71807, 118372, 170944, 12495, 242413, 211037, 214485,
    78519, 27112, 254867, 109816, 185598, 136414, 12719, 242865, 195741, 55105, 82977, 227551,
    181186, 126002, 254890, 165283, 90247, 106867, 209922, 4625, 4649, 224078, 142734, 85311,
    194349, 254900, 128072, 142779, 245880, 181293, 254917, 254929, 229919, 245256, 130839,
    159917, 254950, 120153, 254967, 251652, 152531, 142963, 251749, 248783, 36353, 171161, 138856,
    127224, 62392, 83207, 55528, 36432, 110175, 110179, 229527, 36464, 143020, 83297, 69854,
    126143, 181383, 143061, 79523, 126158, 67271, 116367, 165577, 83486, 55657, 4971, 122810,
    254978, 254998, 116393, 106908, 131075, 227660, 83596, 211354]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [116446, 255008, 13691, 204412, 232449, 107618, 27346, 231452, 171385, 165674, 165685, 106133,
    239285, 199296, 195941, 255034, 239296, 238929, 152997, 55879, 218825, 255049, 203560, 229973,
    139257, 255062, 224146, 56039, 237795, 48201, 169692, 236215, 177456, 160952, 196047, 158043,
    110760, 106562, 163160, 240585, 5374, 48321, 171529, 211477, 255083, 43092, 207957, 146028,
    118798, 143889, 255092, 204653, 37064, 32884, 206142, 21458, 223104, 80238, 23738, 237908,
    123479, 171745, 128246, 166086, 230028, 173303, 224842, 80289, 144209, 255118, 177656, 255133,
    56723, 177700, 14758, 243356, 194161, 104447, 166109, 246042, 153528, 252135, 196295, 94443,
    255151, 161469, 118959, 72151, 226013, 178882, 111394, 132244, 191365, 163218, 48959, 106234,
    150822, 42153, 211784, 224931, 211149, 75708, 6179, 166277, 97740, 43236, 75735, 191402,
    37507, 255155, 27571, 249684, 255181, 248924, 242559, 216153, 23782, 94713, 182764, 211924,
    146152, 255192, 144539, 23804, 239746, 94863, 156084, 195153, 40366, 70084, 57407, 231565,
    202672, 75979, 172123, 37771, 39535, 128403, 175716, 191601, 238087, 156156, 98643, 49269,
    111710, 255210, 255219, 27716, 255239, 254108, 156189, 240307, 85431, 136706, 255257, 161760,
    158176, 218114, 222316, 144850, 233177, 186858, 210978, 140081, 178053, 158228, 133387,
    191842, 161811, 154379, 199871, 105300, 106332, 250336, 231611, 58026, 58236, 112108, 145109,
    21867, 206186, 253677, 89260, 200777, 21893, 248208, 248671, 255270, 255290, 251831, 106344,
    146375, 133724, 166899, 207302, 200000, 220988, 133839, 255302, 222030, 76626, 223487, 244020,
    248946, 233910, 38307, 162169, 43388, 50052, 22104, 50065, 255321, 255342, 167068, 222085,
    41960, 159408, 95764, 162237, 16748, 124771, 255355, 196852]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [6798]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6798]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [25006, 25022, 68776, 33541, 30862, 65820, 33561, 163980, 17419, 28455, 225219, 70308, 163989,
    170019, 50345, 25098, 28399, 64951, 435, 25060, 28401, 42040, 17343, 65009, 17095, 29208,
    50421, 6968, 91510, 163663, 17153, 6930, 44333, 95941, 217310, 59153, 97888, 7077, 63854,
    40862, 44397, 70690, 187736, 146628, 81315, 80684, 43428, 65777, 22541, 28067, 38897, 7561,
    24100, 23167, 64264, 38639, 173992, 17987, 147555, 136728, 29403, 7338, 118441, 51471, 25339,
    59973, 90673, 22865, 17691, 168403, 60195, 91635, 91713, 17366, 120570, 50830, 200677, 98913,
    70981, 40997, 65175, 59833, 76920, 141779, 50655, 40899, 31974, 146919, 44872, 1229, 7650,
    525, 84324, 17832, 34377, 51406, 170118, 40280, 118285, 17679, 65100, 155774, 189719, 100163,
    1305, 38582, 33744, 86072, 168820, 178346, 77122, 24552, 25594, 51258, 155117, 66644, 80841,
    170230, 95963, 7780, 71108, 91651, 44860, 25451, 50771, 159085, 22981, 91759, 29518, 149244,
    86220, 26001, 80854, 9249, 174669, 125338, 93053, 41128, 1024, 70750, 7972, 189732, 44840,
    42420, 1475, 77183, 18524, 183041, 79933, 136855, 189949, 23353, 98021, 109582, 34798, 176664,
    26111, 77333, 241799, 114554, 3248, 128969, 122013, 43756, 226419, 127680, 61232, 99738,
    118342, 88280, 176901, 8439, 23195, 25910, 174287, 7949, 121117, 86367, 86385, 86310, 179040,
    194477, 66294, 77200, 34722, 92010, 25654, 154638, 1725, 188682, 106555, 19809, 170338, 97595,
    87765, 9341, 66827, 26123, 20010, 78060, 78083, 32284, 87834, 65501, 66895, 96332, 138510,
    74244, 187840, 105910, 136910, 216911, 52824, 46247, 9491, 53924, 158576, 19395, 136834,
    135932, 11421, 35557, 53070, 2530, 54075, 71307, 53205, 150581, 114432, 30236, 54203, 122115,
    53370, 41608, 122396, 38864, 188894, 164681, 50888, 84458, 127160, 61306, 187909, 87738,
    18487, 184873, 102335, 51664, 146436, 136783, 117625, 25764, 46431, 2840, 8769, 24593, 175926,
    32446, 155400, 19789, 32034, 86432, 19283, 99538, 80028, 167953, 52606, 74216, 147894, 164748,
    11025, 214413, 98786, 46881, 194245, 129664, 175880, 26740, 99582, 200971, 185376, 35497,
    54432, 96718, 3813, 11317, 54478, 130056, 172964, 52950, 2478, 3493, 91020, 53090, 69657,
    54099, 126922, 11520, 127176, 20403, 26316, 71651, 175356, 141134, 121705, 20482, 134900,
    180039, 4249, 255366, 181215, 165278, 228894, 83014, 177159, 235552, 163010, 242944, 218767,
    206530, 255382, 202278, 67253, 118620, 177333, 79669, 205731, 13775, 189281, 13831, 251247,
    241839, 107871, 242073, 163846, 255404, 72035, 93848, 210359, 159664, 43063, 107683, 137159,
    204812, 146616, 148502, 242963, 48802, 104429, 113121, 243166, 132161, 189166, 174845, 153643,
    112759, 144358, 166298, 144410, 27588, 144447, 198458, 63230, 117423, 75818, 111552, 132741,
    123955, 57369, 100104, 212920, 111608, 124091, 230223, 33197, 168245, 241739, 253590, 177983,
    163902, 133229, 246904, 155054, 196628, 89241, 221980, 95570, 206203, 89315, 149075, 255412,
    214213, 220749, 162057, 201743, 231773, 222107]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [70283, 59103, 39800, 42304, 59116, 25033, 25046, 158443, 77899, 39831, 29121, 70588, 167155,
    25164, 22382, 101928, 40227, 137700, 151683, 40294, 180716, 22615, 66273, 1247, 34217, 95865,
    129291, 91783, 7138, 59404, 25427, 120840, 91543, 43914, 70341, 40028, 170268, 168042, 187412,
    128993, 31918, 25388, 86480, 96062, 84809, 237568, 129403, 78016, 101709, 70856, 179372,
    114484, 89921, 79016, 185171, 169012, 159150, 60699, 73442, 107405, 236369, 194956, 154257,
    172215]
private theorem eq5 : m4 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [30845, 63772, 77899, 25046, 158443, 184555, 44176, 22382, 22389, 42320, 39831, 86129, 17051,
    25033, 100707, 126, 180716, 98118, 167155, 86191, 59250, 22473, 1197, 198720, 38649, 66273,
    137700, 40294, 40227, 66066, 151683, 214788, 169960, 120840, 1247, 34217, 162912, 168042,
    187412, 92493, 107405, 59426, 31918, 68806, 1112, 91795, 70341, 8131, 164298, 184992, 201881,
    24630, 179372, 96498, 114484, 3163, 184297, 230393, 107333, 160473, 64525, 96889, 102927,
    122370, 251404, 169133, 94268, 132491, 221807, 174385, 248649, 140072]
private theorem eq6 : m4 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [31754, 59103, 44099, 39800, 40413, 197483, 29121, 63834, 22279, 63772, 25046, 22397, 25033,
    25164, 77950, 6886, 63992, 50796, 68457, 210083, 7008, 22473, 129291, 156357, 91783, 7956,
    66273, 175841, 91543, 47288, 129441, 40650, 31918, 60187, 7679, 96062, 237568, 129403, 19018,
    121180, 210911, 24623, 52124, 46056, 179372, 20098, 3163, 211199, 178374, 102927, 32715,
    93606, 146882, 222131, 104509, 5941, 117398, 174385, 89000]
private theorem eq7 : m4 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [31754, 63772, 22382, 197483, 22397, 42320, 77950, 86129, 70617, 744, 210083, 7008, 59988,
    25557, 198720, 6958, 22459, 1197, 128629, 129291, 156357, 45818, 154648, 22473, 68806, 91543,
    72859, 102120, 129387, 44664, 174579, 24623, 96498, 95876, 120840, 137808, 23203, 188803,
    52124, 179372, 20016, 3117, 107333, 31918, 60187, 38606, 7956, 125068, 84809, 237568, 129403,
    193460, 184992, 201881, 193485, 45932, 40650, 170374, 9388, 3163, 89921, 211199, 178374,
    92812, 119905, 160473, 64525, 112568, 10728, 145734, 168507, 190906, 93606, 56226, 104354,
    104509, 132491, 208324, 218023, 255435, 213943, 102037, 238137, 126640]
private theorem eq8 : m4 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [63772, 22382, 22389, 100707, 158443, 126891, 33559, 163980, 225219, 42320, 170019, 28399,
    64951, 44221, 28401, 44325, 44252, 22473, 6958, 72412, 29208, 59426, 86129, 81315, 17095,
    98118, 217310, 17153, 167155, 146628, 31918, 184562, 40227, 7338, 22724, 1197, 25557, 79713,
    169960, 45195, 1112, 197504, 214728, 125017, 119690, 59833, 90903, 184170, 118441, 25339,
    91635, 24332, 22865, 141261, 51471, 65100, 70981, 95993, 71108, 72859, 124916, 39850, 234074,
    146927, 792, 44664, 151683, 140297, 24556, 50641, 84324, 50840, 154605, 1305, 44840, 17448,
    124893, 51258, 69041, 128621, 120739, 34377, 17691, 23203, 68806, 112345, 91795, 44632,
    198720, 17832, 167866, 200677, 170118, 8072, 113315, 100163, 33744, 33675, 40294, 68479,
    120840, 118285, 7780, 40997, 1229, 8131, 78680, 189227, 117734, 127754, 216104, 138357,
    155137, 20158, 93053, 38606, 25388, 91651, 25910, 184873, 125176, 136783, 226468, 2126,
    107752, 97595, 98021, 174669, 51593, 151881, 187412, 121412, 215965, 26107, 96498, 78083,
    3163, 26712, 26740, 46970, 92453, 41305, 107333, 11421, 53205, 32360, 113616, 95876, 1247,
    44860, 25451, 115342, 134483, 66326, 170300, 8796, 9153, 51541, 42587, 134659, 97991, 79933,
    42592, 92095, 184992, 201881, 193485, 39012, 138398, 160410, 25829, 20114, 11025, 134723,
    117849, 46881, 174558, 64246, 99582, 175307, 81960, 71534, 54470, 35545, 119905, 68669, 43742,
    26858, 117908, 54075, 62007, 112530, 202057, 30236, 112568, 71651, 53370, 41596, 35671,
    122396, 195446, 141134, 32380, 189728, 121142, 115470, 193460, 77200, 121219, 172885, 24593,
    175065, 141928, 45434, 9805, 46124, 29811, 114484, 11824, 46957, 200971, 168055, 88109, 73942,
    164614, 92812, 121997, 170542, 172964, 39087, 128987, 158576, 160473, 64525, 190115, 187396,
    54120, 11520, 10467, 67055, 35170, 109472, 31090, 102605, 121620, 3573, 121705, 134900,
    255455, 251404, 82743, 188030, 77576, 202132, 54997, 181079, 255366, 177079, 255464, 255483,
    160533, 199110, 193841, 231068, 181215, 4564, 228880, 171072, 255502, 135986, 12869, 160682,
    142857, 120140, 209673, 237618, 218763, 206901, 135188, 219468, 235939, 243789, 255517, 13240,
    55595, 255532, 227600, 13440, 255544, 218786, 168507, 93535, 255564, 222898, 239325, 114801,
    255404, 56226, 168871, 122866, 43771, 255572, 30396, 116844, 135439, 62727, 101804, 144107,
    255597, 173810, 246020, 212633, 123616, 131872, 101882, 243925, 228965, 245669, 48802, 243166,
    239536, 5875, 171839, 37394, 213809, 216805, 75672, 233049, 153643, 94538, 41700, 166298,
    215396, 132491, 221807, 41715, 27594, 144447, 171975, 15262, 15268, 132573, 191437, 99299,
    255607, 57262, 72218, 37660, 211936, 117423, 57369, 75967, 40723, 243067, 57538, 218023,
    105047, 193012, 154155, 70181, 175452, 105133, 102037, 255619, 245867, 140072, 89241, 58339,
    183115, 89315, 220749, 255633, 76515, 162057, 156275, 223503, 84054, 135815, 126782]
private theorem eq9 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30845, 25006, 33541, 25046, 25022, 17419, 39831, 126795, 28455, 30862, 44176, 180716, 126,
    70308, 17051, 163663, 95941, 7077, 31463, 70617, 91713, 65777, 29403, 6968, 136728, 173992,
    162912, 141779, 60144, 40280, 85827, 38897, 193207, 17204, 64264, 70750, 34217, 159085,
    137700, 87627, 70341, 17871, 66066, 160003, 243, 25060, 63823, 17742, 1172, 25594, 29518,
    156562, 214788, 136855, 170230, 121284, 190219, 72646, 187736, 38582, 102176, 23195, 50771,
    7587, 69135, 86220, 41204, 164298, 179861, 80854, 180954, 34798, 77333, 53924, 35557, 163377,
    69362, 86155, 7972, 17987, 65175, 31974, 50830, 42420, 149244, 86385, 51965, 146436, 66294,
    32446, 106555, 23353, 173777, 241799, 100418, 20218, 44030, 11317, 230393, 90986, 92493,
    52931, 179774, 135932, 209593, 3974, 2530, 43756, 226419, 127680, 96889, 118803, 23143, 93421,
    99738, 122370, 188894, 12266, 74482, 255661, 62308, 165278, 162792, 177159, 71911, 249462,
    255678, 177333, 111386, 198458, 132741, 124091, 230223, 248649, 33197, 178135]
private theorem eq10 : m9 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [70272, 30845, 44104, 16804, 39795, 50281, 96, 30862, 29130, 6816, 25046, 28455, 63825, 17051,
    44286, 95941, 162912, 65801, 6968, 17204, 40434, 63823, 29668, 59141, 18255, 29484, 70341,
    29518, 193207, 85827, 78720, 7972, 193592, 81485, 84638, 31974, 50830, 141845, 34798, 134810,
    180920, 61219, 73672, 190219, 26316, 11732, 25060, 72646, 17717, 22936, 70750, 102176, 59577,
    66682, 41204, 151986, 92209, 115494, 9464, 90986, 216278, 2562, 107405, 115971, 82916, 210922,
    202234, 83420, 246980, 208673]
private theorem eq11 : m9 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [31754, 33541, 17419, 25022, 197483, 6816, 133, 30862, 455, 63992, 42013, 70690, 50421, 63823,
    42040, 28547, 70308, 95941, 70617, 435, 65009, 30881, 59153, 22541, 136728, 60260, 91713,
    80684, 65777, 60187, 173992, 874, 6968, 25060, 64264, 42018, 25734, 187736, 31465, 17987,
    40899, 198266, 91543, 50810, 156357, 168403, 23195, 129291, 175803, 31974, 156582, 66644,
    129403, 91759, 86220, 170219, 80854, 136855, 77950, 28067, 70750, 38639, 84458, 127160,
    174287, 29518, 149244, 99351, 79782, 24623, 189949, 52124, 26123, 241799, 3117, 74244, 128969,
    35557, 226419, 60195, 86191, 7972, 168820, 237582, 7949, 2804, 8769, 73494, 34722, 120415,
    176719, 32446, 154634, 23353, 45932, 121368, 92367, 20016, 92662, 187840, 105910, 81905,
    52982, 3493, 122005, 125750, 43756, 127680, 93359, 11600, 107077, 88280, 128653, 41608,
    205729, 116514, 119608, 62618, 101299, 56161, 93848, 43063, 165877, 153358, 204812, 139461,
    132161, 104509, 230150, 94506, 255693, 230223, 33197, 245463, 253590, 238137, 196628, 135713,
    207194, 231773, 38330]
private theorem eq12 : m9 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [70272, 44104, 16804, 25022, 29130, 63825, 28164, 44176, 59141, 6816, 78720, 63823, 44286, 6968,
    167194, 65801, 86155, 42032, 17051, 164081, 50810, 80723, 85827, 127434, 31974, 156582,
    117599, 72646, 7182, 60260, 173992, 70347, 70617, 163, 120715, 59577, 129291, 96053, 84638,
    50771, 174287, 2704, 41193, 41204, 155462, 87699, 180259, 112478, 53899, 86759, 102929, 73672,
    10716, 17717, 66682, 19649, 102351, 194477, 136807, 10857, 206424, 99351, 119880, 178415,
    34722, 192329, 108895, 121368, 138100, 145558, 203447, 151530, 173777, 92209, 167988, 26608,
    157314, 127176, 39215, 115760, 60578, 53158, 216278, 26332, 246348, 103171, 82916, 248735,
    185659, 210916, 160148, 130908, 79208, 205729, 116514, 236378, 236440, 245318, 56161, 230054,
    207194, 234357]
private theorem eq13 : m9 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [70272, 16804, 44104, 63772, 6816, 100707, 22397, 29130, 63825, 28401, 115035, 22796, 176255,
    44286, 50345, 197, 72646, 85827, 17051, 184566, 67997, 72412, 29467, 7059, 243, 25126, 17268,
    184440, 549, 170035, 200664, 90903, 105882, 24276, 155683, 51402, 134078, 69185, 128621,
    59577, 44750, 38606, 43478, 71108, 45195, 7190, 81485, 50892, 146927, 1112, 70347, 120832,
    33748, 59664, 34500, 18255, 66129, 60260, 112345, 60013, 66020, 119690, 84638, 25910, 178337,
    17717, 113174, 69402, 1166, 22761, 206488, 42207, 213250, 115470, 108537, 99351, 8796, 79773,
    141866, 176798, 102510, 69462, 84691, 155137, 46678, 206468, 79884, 81668, 41204, 184873,
    9640, 31687, 9655, 112478, 47273, 10857, 25766, 175291, 119880, 60435, 121219, 172885, 113842,
    24597, 113867, 175926, 134659, 108891, 38681, 40667, 184815, 96472, 26051, 167988, 52611,
    149390, 206876, 92453, 42523, 9464, 73942, 24673, 121981, 82379, 3331, 71534, 109360, 20257,
    99069, 119905, 54080, 20388, 187396, 149464, 102560, 119055, 11550, 102929, 118803, 115660,
    73672, 28271, 122133, 64577, 3581, 113502, 192649, 147992, 122209, 141144, 51636, 117734,
    136807, 1998, 134483, 192329, 169488, 47327, 180285, 251006, 90752, 82166, 20114, 11005,
    10007, 46177, 164790, 47069, 35049, 109337, 159130, 53914, 23515, 68170, 11317, 86759, 159024,
    71625, 156637, 112558, 254771, 115760, 121059, 32330, 23549, 10467, 109158, 176303, 67072,
    125853, 11732, 107405, 251780, 32360, 108200, 140397, 88032, 246348, 71375, 134465, 158539,
    157314, 101228, 70446, 41326, 91327, 71330, 44073, 32765, 82147, 117947, 142438, 232996,
    157529, 54689, 227517, 224318, 145795, 229893, 193828, 248731, 159872, 228880, 229402, 154832,
    36353, 243899, 171189, 245798, 185789, 143002, 184106, 193166, 130908, 138875, 255704, 229525,
    83297, 13248, 181391, 122720, 69858, 143142, 222148, 74947, 27264, 116416, 254543, 227660,
    152863, 110374, 233369, 235569, 236440, 107626, 93489, 93535, 255715, 143504, 224146, 68260,
    171502, 48222, 241855, 251998, 255732, 186228, 5355, 202433, 156907, 255404, 250820, 99966,
    176544, 224681, 193530, 161120, 241706, 144031, 171614, 176040, 131676, 144080, 176064,
    210827, 217175, 212587, 240617, 126275, 21458, 255753, 48453, 67457, 211636, 144107, 48527,
    56572, 48654, 177586, 80289, 213929, 175456, 255239, 49480, 141726, 99205, 240307, 85431,
    220574, 255774, 160199, 255777, 126550, 158260, 186995, 21761, 98717, 126582, 105413, 182061,
    67795, 255797, 255815, 245777, 198190, 39619, 146269, 220749, 58643, 172542, 206845, 238263,
    127295, 85537, 200042, 228819, 162057, 236183, 255302, 255828, 76600, 253322, 187207, 223503,
    22046, 58772, 145304, 65766, 38370, 124615, 22104, 208673, 133939, 159564, 90616, 90637,
    90851, 255851, 253697, 255860, 16748, 242235, 16780]
private theorem eq14 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -1, 2) (1, 1, 0) c14 =
  m14 := by decide +kernel
private noncomputable def c15 : List Nat := [6798]
private theorem eq15 : m14 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [6798]
private theorem eq16 : m14 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [167118, 39795, 22346, 22382, 135840, 28890, 158443, 59141, 127342, 29208, 65801, 31274, 59426,
    225219, 221317, 167194, 31918, 59264, 22724, 80723, 72859, 198720, 222459, 127434, 17448,
    164081, 51166, 79713, 24552, 173959, 86228, 73022, 59752, 78720, 95993, 7780, 200677, 1305,
    96408, 89686, 219116, 127754, 25388, 112374, 120715, 81488, 18001, 18386, 19649, 121142,
    102686, 45354, 109099, 19966, 175967, 18770, 24797, 115779, 112568, 32700, 10716, 113616,
    28574, 100163, 68806, 40997, 69163, 115342, 84643, 60384, 1907, 193460, 206424, 164519, 51541,
    108942, 97595, 214813, 91352, 152166, 80915, 26107, 96498, 78083, 226600, 164760, 74305,
    112530, 125369, 165057, 203157, 26902, 216278, 65565, 67055, 195078, 82505, 102605, 88231,
    42097, 102633, 11771, 195446, 130144, 121705, 84770, 66682, 115311, 167881, 71139, 180549,
    125504, 2126, 32415, 176803, 98021, 164490, 38838, 203449, 187412, 183784, 92338, 101018,
    92209, 51877, 138138, 238996, 19938, 114484, 176729, 101133, 66879, 168054, 42673, 79069,
    180965, 195544, 245082, 43693, 54120, 109472, 114231, 175992, 42127, 35671, 53439, 127994,
    157519, 26999, 67108, 192670, 255483, 136414, 125992, 86855, 248783, 210922, 255875, 223691,
    246455, 255900, 130937, 106908, 148396, 128685, 255544, 188936, 139151, 185972, 255062,
    235599, 36940, 250372, 14281, 104110, 75278, 146034, 169836, 135439, 251678, 216956, 187527,
    129110, 246020, 48633, 15659, 205209, 15717, 146204, 85966, 199818, 63636, 255633, 192080,
    234357, 124497, 201564, 76564, 58725, 162118, 248099, 85597, 196796, 50121, 87598, 255906,
    90658, 149815]
private theorem eq17 : m14 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [6798]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [6798]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [50281, 22259, 169385, 72368, 96, 22473, 28164, 63823, 6968, 146628, 50462, 218944, 207336,
    8046, 42032, 120552, 24076, 44840, 129291, 50810, 7182, 44966, 1123, 44860, 65175, 40294,
    17691, 78778, 50494, 164018, 91863, 45259, 78294, 23236, 96463, 1013, 68415, 59658, 59833,
    91689, 134132, 70725, 34722, 114358, 65421, 8976, 24694, 125699, 39215, 18766, 11600, 108160,
    95963, 51110, 102176, 45148, 45156, 120864, 179134, 38764, 60371, 60821, 66169, 100443,
    192491, 157257, 136600, 115214, 164599, 170469, 174669, 51593, 26608, 47044, 39069, 92495,
    11520, 60578, 53205, 150581, 142029, 31090, 53370, 53473, 26339, 32380, 82916, 12719, 254890,
    250928, 143020, 79208, 83439, 255532, 103662, 205729, 168152, 249037, 236378, 204778, 225199,
    14477, 255935, 247673, 255619, 166899, 200000, 207194, 201651, 76586, 222016, 76626, 233910,
    156332, 255323, 133981]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [63758, 22259, 188250, 30862, 50418, 96, 33588, 50462, 28164, 193028, 167140, 24058, 8046,
    65014, 22473, 17388, 184657, 137409, 87407, 207336, 44816, 29484, 65872, 29668, 17691, 50494,
    66275, 73105, 120810, 64140, 23236, 24354, 7182, 168819, 238965, 42040, 1123, 17617, 91689,
    84467, 78884, 80775, 2767, 145496, 77068, 178446, 90009, 121091, 74126, 175373, 127193, 95963,
    101976, 164018, 1013, 7468, 91863, 45148, 59833, 81441, 127167, 51935, 209251, 66169, 140349,
    107048, 9120, 145558, 9286, 85697, 164599, 170469, 26066, 150352, 102515, 64471, 182401,
    194596, 224420, 169505, 96713, 127647, 92495, 60637, 35625, 112404, 11600, 26316, 74155,
    53473, 32380, 207034, 82916, 190693, 20779, 83439, 103662, 205729, 177407, 236378, 139091,
    226562, 48230, 169803, 204778, 255935, 95135, 133038, 76096, 254109, 255619, 105143, 196807]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [63758, 39795, 30862, 25033, 135840, 22382, 96, 188254, 50418, 158435, 24058, 65801, 167140,
    59141, 50462, 167194, 167818, 29210, 77945, 78720, 193028, 28164, 146628, 86144, 127342,
    59264, 225219, 50494, 65014, 184661, 22783, 64083, 127434, 236649, 84390, 112959, 17388,
    29484, 17448, 44523, 164081, 225279, 210076, 150993, 87657, 30910, 79713, 1123, 73105, 64140,
    238663, 238965, 219116, 23236, 42040, 7248, 81441, 24552, 29668, 189185, 87407, 66275, 134132,
    24354, 70879, 7956, 95993, 91863, 168819, 78632, 120719, 127167, 80775, 19649, 121142, 146436,
    206424, 156797, 77068, 96713, 180965, 10716, 113616, 86201, 7468, 112374, 45148, 91689, 84467,
    78884, 86285, 141845, 102686, 185280, 164519, 66746, 203773, 203449, 101016, 109099, 150352,
    233928, 178446, 61625, 194596, 224420, 168054, 88109, 114322, 30104, 176883, 26316, 74126,
    175373, 53473, 95876, 60195, 100163, 96043, 174495, 164018, 29913, 51935, 120920, 60369,
    209251, 77200, 125470, 9120, 9153, 187704, 198865, 241190, 81535, 182268, 79592, 91352, 9286,
    85697, 164599, 51877, 138138, 179371, 101026, 102515, 64471, 61606, 182401, 176729, 164743,
    42681, 169505, 174075, 127647, 195544, 198762, 109462, 60637, 35625, 198842, 175992, 42097,
    46317, 82600, 130144, 68684, 146458, 93141, 255949, 12669, 136414, 125992, 122481, 126003,
    207605, 160698, 190693, 83439, 138953, 103662, 255967, 171287, 180340, 83527, 190847, 177374,
    20845, 13589, 177407, 36940, 255978, 14281, 232055, 79350, 246622, 207045, 169803, 204778,
    146034, 250603, 139375, 14450, 187527, 254494, 33259, 95135, 205209, 199818, 202799, 254609,
    95388, 23851, 27825, 58836, 247040, 85654]
private theorem eq22 : m14 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [6798]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [6798]
private theorem eq24 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [64965, 68971, 22259, 59426, 137409, 31918, 72859, 8046, 44239, 222459, 17691, 28574, 28619,
    170263, 31492, 91838, 65872, 59752, 44816, 40997, 17617, 207336, 72798, 159576, 90924, 176803,
    164760, 95963, 68806, 1013, 25388, 1375, 59831, 18386, 173959, 255990, 125504, 145496, 97595,
    145558, 183544, 151881, 93004, 11600, 71656, 32380, 213445, 255483, 237733, 205729, 143673,
    250372, 255935, 243107]
private theorem eq25 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [39814, 31274, 44141, 64965, 31226, 68971, 22259, 44859, 8046, 68031, 30920, 68317, 120633,
    51276, 44239, 63935, 31492, 91838, 128600, 170263, 28619, 1055, 120795, 17617, 18926, 1142,
    113308, 159576, 65872, 43506, 86039, 1013, 914, 1375, 17525, 87692, 77962, 212349, 9712,
    60900, 101003, 92272, 145558, 151881, 40074, 141892, 86668, 11018, 226600, 173083, 127489,
    54449, 192444, 222672, 198924, 93004, 86607, 109491, 107076, 73733, 32380, 62560, 237733,
    250874, 13968, 250372, 224842, 40183, 146520, 105801, 50265]
private theorem eq26 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [6789]
private theorem eq27 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 1, 2) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [70272, 22259, 6816, 187297, 29130, 63825, 68971, 135840, 39898, 59426, 28164, 197, 44272,
    225219, 167194, 22724, 169952, 25252, 41989, 420, 172721, 72412, 29461, 63941, 17051, 78720,
    42040, 167838, 29573, 33993, 64983, 184440, 118999, 40493, 17525, 72859, 134148, 91574,
    156582, 7427, 549, 80723, 238662, 90673, 43478, 1123, 22638, 17448, 525, 222459, 70973,
    146919, 65872, 59831, 50888, 87657, 17766, 60742, 164018, 1013, 95993, 1024, 91689, 51173,
    1166, 17717, 112374, 45148, 87435, 184418, 17691, 167268, 25347, 34124, 73022, 8046, 60151,
    84390, 97532, 34353, 44816, 1112, 188665, 120715, 65195, 219116, 101976, 51110, 81462, 91838,
    51103, 81488, 129332, 117625, 157408, 198064, 157257, 195517, 203447, 175562, 51877, 135981,
    119970, 127754, 219169, 77183, 213267, 99351, 192491, 25764, 160367, 188786, 127800, 121842,
    113331, 43653, 109069, 145558, 214813, 86256, 51576, 164599, 170469, 137475, 141892, 96463,
    180285, 145623, 64194, 1496, 60371, 87709, 194477, 102686, 51681, 237588, 112478, 107048,
    8769, 114354, 42614, 24643, 152166, 35020, 46693, 151881, 39027, 109099, 34601, 184460,
    117726, 184834, 9619, 255990, 66169, 1963, 119880, 145496, 151827, 66746, 38838, 182268,
    183784, 47313, 25849, 53647, 20042, 176729, 224420, 157314, 9479, 233240, 30104, 68170,
    164828, 160473, 192614, 11392, 3475, 53070, 159093, 82445, 54075, 106014, 222672, 201789,
    112558, 203157, 24797, 11600, 82505, 121091, 42097, 113058, 216326, 69390, 32380, 150303,
    92010, 188562, 142155, 92376, 96498, 86611, 19938, 19966, 188843, 119899, 146531, 101133,
    113218, 52668, 47420, 78083, 11005, 54405, 96579, 84974, 200196, 35430, 107776, 96641, 215858,
    47069, 109127, 106050, 146976, 42681, 180965, 173083, 86759, 141979, 147960, 107795, 127896,
    82009, 34875, 168725, 90036, 43742, 61915, 2508, 85119, 122044, 101729, 167893, 54120, 198924,
    200255, 60578, 26902, 67055, 234100, 170632, 152112, 112568, 10629, 88239, 42127, 28271,
    77110, 190153, 43563, 85767, 54315, 82115, 108200, 26339, 213074, 151530, 225623, 52579,
    250998, 86683, 84896, 142299, 120054, 52241, 96594, 194245, 53796, 41292, 41479, 82379, 53884,
    176745, 178468, 54042, 35613, 31090, 102633, 173216, 39254, 127994, 67108, 205589, 205612,
    78445, 256003, 85221, 109816, 242047, 192733, 125915, 190483, 125921, 12669, 254276, 195741,
    125992, 254295, 228880, 155173, 229402, 12808, 224098, 177222, 135118, 114692, 180572, 190632,
    225851, 20617, 249462, 245256, 142883, 245622, 148211, 90385, 254967, 152531, 171169, 255875,
    127226, 160698, 184092, 219468, 130900, 207758, 62427, 74804, 244861, 143020, 152610, 126142,
    143046, 148289, 200337, 152706, 171271, 131029, 126180, 157801, 227623, 219582, 83527, 180613,
    205729, 207789, 110374, 249037, 231453, 189281, 110474, 140723, 207809, 173279, 202376,
    255715, 32822, 224506, 145951, 62618, 119512, 93606, 157931, 70834, 107871, 99832, 48155,
    110718, 157982, 238343, 168163, 209840, 237383, 242351, 143673, 202433, 244637, 177511,
    215309, 237524, 244655, 256018, 116848, 21331, 14208, 245345, 207997, 14255, 199389, 176544,
    250372, 153267, 169803, 37231, 256040, 249938, 69960, 79407, 212587, 111085, 242380, 123322,
    5624, 161333, 255935, 212890, 144151, 129110, 256063, 196233, 213929, 95135, 67725, 76096,
    254109, 166543, 101517, 241731, 156189, 249272, 199802, 226097, 137300, 199818, 214057,
    199831, 242142, 135665, 256071, 220823, 150427, 256080, 87188, 95279, 111850, 147264, 145000]
private theorem eq28c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1, 0)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [67776, 58107, 40832, 249829, 126601, 249994, 245833, 245777, 172455, 256111, 206788, 221965,
    97813, 133632, 16377, 246145, 218882, 89271, 256115, 255266, 147289, 256140, 162009, 91270,
    245743, 192062, 63636, 58623, 58643, 87568, 133760, 85561, 234357, 172576, 201554, 192108,
    256149, 187164, 38324, 16651, 242206, 242220, 149149, 58836, 95686, 198499, 85597, 196807,
    84184, 90637, 90851, 99231, 178234, 39757, 23939, 85654, 145430, 114148, 149204, 105801,
    202993, 50265]
private theorem eq28c450 : m28c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1,
  0) c28c450 = m28 := by decide +kernel
private theorem eq28 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -1, 2) (1, 1, 0)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat :=
  [63772, 22397, 22279, 100707, 43921, 50418, 22473, 42013, 22718, 31918, 148, 29388, 7091,
    180711, 184566, 217310, 86129, 28401, 44325, 67997, 64063, 120329, 59358, 29208, 22761, 95963,
    95876, 134078, 1305, 537, 189811, 44750, 7182, 65175, 84809, 134177, 140297, 24556, 25408,
    51166, 183228, 7190, 120810, 42419, 200677, 23203, 140314, 17945, 25557, 45156, 170171, 28574,
    46389, 17776, 17617, 30910, 18305, 119690, 84638, 18001, 183696, 34377, 23317, 91352, 206468,
    79713, 45195, 170073, 25910, 102147, 73260, 38764, 121744, 121142, 125176, 180549, 176798,
    97595, 155137, 51593, 92338, 113616, 69088, 19649, 115470, 2767, 52010, 69462, 174669, 105843,
    9805, 8976, 138142, 182405, 66879, 185176, 126972, 159181, 145734, 68806, 40997, 112345,
    96053, 78680, 23273, 134483, 121219, 28130, 134659, 122276, 198865, 98021, 137580, 96472,
    102732, 182319, 96517, 82168, 26608, 20158, 164760, 100416, 121981, 182333, 46262, 159130,
    136914, 20257, 183317, 119905, 173098, 44038, 20294, 234528, 43831, 30148, 9544, 10422,
    129708, 197585, 106435, 224397, 41326, 190278, 32324, 216278, 35629, 209580, 198843, 114231,
    102605, 175992, 10716, 192649, 32360, 195446, 157519, 81668, 198544, 8796, 172885, 24593,
    51541, 174498, 52611, 20114, 93194, 3117, 200947, 192429, 225054, 61156, 26712, 73617, 28240,
    164790, 99588, 200971, 114322, 71534, 53899, 163408, 54484, 43693, 19375, 172970, 92495,
    128987, 53011, 90091, 39215, 10467, 195078, 53256, 54547, 87484, 35671, 29901, 88032, 82147,
    117947, 205807, 231235, 218726, 82940, 200307, 229893, 256169, 255483, 136414, 256191, 248735,
    193287, 185659, 251434, 242060, 110025, 217570, 177200, 160622, 126019, 195839, 254929,
    122639, 169659, 171231, 20779, 190794, 122720, 83439, 85923, 110273, 222812, 103662, 237671,
    74947, 195914, 90468, 255544, 250874, 235971, 75091, 152997, 239378, 240525, 48230, 255732,
    56161, 255404, 235359, 227765, 224600, 143851, 256193, 168756, 169763, 244346, 146034, 126275,
    144107, 251678, 216956, 221244, 56633, 135597, 141726, 133042, 255619, 218137, 76220, 238137,
    221208, 89160, 228090, 174968, 196744, 106344, 58450, 220749, 249399, 201649, 206845, 76564,
    241401, 222016, 187205, 222042, 223503, 256216, 205505, 176228, 76707, 50067, 196796, 133981,
    80660, 162705]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -1, 4) (1, 1, 0) c29
  = m29 := by decide +kernel
private noncomputable def c30 : List Nat := [6789]
private theorem eq30 : m29 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -1, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [44104, 63758, 16804, 24058, 22382, 96, 188250, 25126, 30862, 87407, 176255, 127342, 22796,
    50462, 44239, 7063, 72646, 90903, 17388, 7780, 25388, 2673, 200668, 30880, 59264, 73105,
    159576, 43506, 168819, 66020, 81441, 78884, 72798, 64140, 29668, 72938, 51276, 128621, 69174,
    155683, 73093, 23236, 115035, 33588, 50494, 28619, 32079, 60260, 113174, 1375, 59752, 213250,
    141866, 9712, 84691, 73942, 7728, 38886, 59652, 127434, 238965, 51636, 51935, 42207, 10857,
    192329, 79592, 90752, 149390, 96713, 46317, 175373, 96047, 81485, 60013, 178337, 173959,
    51402, 69163, 1881, 84643, 2089, 125504, 77068, 32415, 19193, 46678, 187412, 73573, 92453,
    169505, 35049, 3331, 67012, 23515, 115734, 195544, 187396, 254771, 112404, 190220, 74126,
    122209, 96917, 53473, 140397, 127193, 82916, 227517, 165392, 222747, 246455, 193162, 248840,
    171502, 143706, 99966, 37122, 256239, 204778, 211636, 48633, 133038, 250691, 186995, 98735,
    187019, 27825, 149815]
private theorem eq31 : m29 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -3, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [6789]
private theorem eq32 : m29 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -1, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat := [6789]
private theorem eq33 : m29 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -3, 8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 24 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [63758, 63772, 22397, 30862, 100707, 24058, 50418, 115035, 42013, 22718, 68786, 44239, 184566,
    22796, 188250, 59358, 217310, 50462, 50494, 50337, 17268, 87407, 33588, 29210, 2673, 247328,
    699, 127434, 44605, 17388, 22783, 95963, 84638, 140297, 68317, 225279, 164240, 28619, 59652,
    22761, 51276, 140244, 78667, 78884, 200668, 72798, 158483, 64140, 29668, 43506, 128621, 81153,
    233161, 18337, 7190, 168819, 81441, 59577, 159576, 42419, 72938, 238965, 189185, 23203, 23236,
    25557, 73105, 102133, 23022, 8072, 7728, 914, 1375, 178337, 127167, 7893, 206424, 95876,
    96010, 17617, 89686, 69088, 233211, 69174, 213250, 121142, 209251, 193460, 212349, 10857,
    146838, 125470, 19193, 206468, 96043, 79713, 65313, 81485, 60013, 34440, 89757, 86285, 51935,
    60384, 192329, 122276, 79592, 221019, 155137, 138138, 99588, 24673, 20294, 9544, 174495, 7468,
    1055, 45195, 119690, 19649, 1881, 164519, 134465, 9153, 141866, 9712, 176798, 77068, 98021,
    81535, 61040, 69462, 137580, 179516, 96472, 184823, 61625, 182401, 90752, 81800, 3117, 210109,
    214819, 28240, 96713, 2457, 192444, 195544, 159024, 92495, 44038, 53011, 218652, 185176,
    26841, 101252, 106435, 151244, 52342, 41326, 112404, 198843, 145734, 96917, 53473, 176921,
    127193, 88032, 25910, 51406, 134483, 19070, 2089, 34793, 70775, 175763, 150352, 73573, 52611,
    190173, 20114, 194596, 136869, 192429, 61156, 142388, 101228, 73942, 79069, 114322, 67012,
    115734, 20257, 149434, 176883, 53943, 169527, 3442, 180898, 3490, 256251, 115633, 11964,
    30148, 117908, 163439, 204050, 96908, 20388, 121035, 118807, 93004, 35625, 54533, 73672,
    175992, 71656, 10716, 113502, 74126, 46317, 73733, 140387, 141117, 82147, 220876, 232996,
    227517, 213445, 136414, 256191, 169133, 214963, 12844, 254523, 160597, 155521, 237618, 245798,
    143002, 248840, 190794, 83439, 143142, 4900, 83498, 149502, 256270, 254543, 190847, 250874,
    116507, 253392, 188583, 75091, 201817, 239325, 256273, 171502, 252618, 255404, 177489, 235359,
    227757, 93913, 224600, 237844, 256193, 223036, 99966, 37122, 232055, 79350, 208037, 254562,
    126275, 237325, 211636, 14450, 253477, 213898, 135614, 243107, 133038, 250691, 136690, 252876,
    105143, 196494, 57876, 232645, 57982, 30709, 160199, 254609, 23851, 98707, 249983, 111973,
    146259, 27825, 196716, 174968, 208567, 98740, 256299, 256317, 196744, 95661, 149024, 145188,
    239609, 149041, 166881, 50067, 87598]
private theorem eq34 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -3, 4) (1, 1, 0) c34
  = m34 := by decide +kernel
private noncomputable def c35 : List Nat :=
  [44104, 16804, 193028, 167818, 29388, 72646, 96, 146628, 7059, 25126, 28401, 176255, 30910, 537,
    184657, 170171, 120795, 90903, 207336, 73093, 30880, 65014, 113174, 120810, 134138, 63935,
    200677, 155683, 59752, 125176, 175291, 28574, 46389, 7182, 33748, 60260, 84467, 24552, 41204,
    121219, 176803, 9286, 149390, 164760, 121981, 32360, 175373, 71108, 40997, 91863, 66020,
    96053, 70347, 51636, 81668, 42207, 1998, 84691, 183544, 101719, 46177, 92453, 42523, 109337,
    127489, 119905, 126972, 254771, 192624, 12008, 176303, 192649, 35694, 147992, 29901, 12083,
    200307, 229893, 255483, 252577, 246455, 193162, 20779, 122720, 240524, 256239, 246622, 227153,
    131676, 204778, 146034, 217175, 144107, 48633, 254494, 233801, 21761, 221208, 198190, 49962]
private theorem eq35 : m34 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -5, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [44104, 16804, 39814, 44141, 25033, 193028, 64965, 167818, 96, 86144, 30920, 31226, 146628,
    7059, 25126, 76864, 59287, 28401, 176255, 72444, 147556, 184661, 78700, 158435, 120795, 84467,
    68031, 65014, 64083, 179088, 24552, 236649, 128600, 31191, 63935, 60260, 44859, 29484, 179183,
    101960, 51448, 87692, 121219, 92272, 213241, 203773, 9286, 149390, 73962, 3829, 26372, 7182,
    33748, 18255, 18043, 91863, 1065, 113174, 1142, 134132, 70347, 42207, 2933, 81613, 32250,
    225311, 64471, 86668, 46181, 151048, 52835, 127489, 54449, 197625, 119905, 39066, 254771,
    211247, 107076, 147992, 93141, 151370, 229893, 122481, 12790, 251432, 193162, 240524, 204778,
    217175, 254494, 202799, 233801, 255803, 247040]
private theorem eq36 : m34 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -7, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [6789]
private theorem eq37 : m34 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -5, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [44104, 16804, 33530, 197483, 39814, 44141, 193028, 169390, 114164, 17114, 167818, 167790,
    86144, 30920, 180711, 38533, 76864, 59295, 70690, 63868, 72444, 30880, 537, 134138, 17943,
    146628, 26372, 610, 64083, 120552, 148, 29484, 65175, 7521, 90905, 179088, 149995, 63935,
    7182, 120795, 1065, 101960, 189801, 163692, 92272, 52209, 197625, 31191, 44859, 120810, 51364,
    121733, 42207, 87692, 64363, 2139, 45477, 81613, 9286, 121398, 187434, 182319, 65475, 151048,
    196945, 127489, 46258, 3829, 54484, 47605, 39066, 52952, 192624, 54183, 32179, 176303, 108191,
    68685, 219445, 252577, 122481, 165283, 256325, 127016, 211057, 86982, 181587, 227153, 204778,
    5673, 254494, 197309, 233801, 221208, 49962]
private theorem eq38 : m34 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -7, 8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [6789]
private theorem eq39 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -1, 4) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat := [6789]
private theorem eq40 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -3, 4) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,3,4) (1,1,0) R03.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,1,4) (1,1,0) R03.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,7,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,5,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,7,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,5,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,3,4) (1,1,0) R03.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,3,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,1,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,3,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,1,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,1,4) (1,1,0) R03.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-1,4) (1,1,0) R03.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-3,4) (1,1,0) R03.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-1,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-3,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-1,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-3,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-1,4) (1,1,0) R03.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-5,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-7,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-5,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-7,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-3,4) (1,1,0) R03.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,1,2) (1,1,0) R03.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-1,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-3,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-1,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-3,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-1,4) (1,1,0) R03.union m28 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-5,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-7,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-5,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-7,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-3,4) (1,1,0) R03.union m28 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-1,4) (1,1,0) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-3,4) (1,1,0) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done34
    done39 done40
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,2,4) (0,0,1) (1,1,0) R03.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done28

theorem complete : Certified 17 23 dirs17 dirs23 (1,2,4) (0,0,1) (1,1,0) R03.union 0 :=
  done0

end Sun273568.Quad.Geo2.R03.PosZ
