/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R00Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R00.NegX
/-- Packed bitset 0 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask0 : Nat := sunMask% [
  "5ff7311ff7ff7ff73bbfff371ff711ffffff1ffff1fff73f9fff99fffffffff73f1ff7939fffb91fff111f",
  "f711dffff5bffff9ffffff5ff973fff9ff3ffb333ffdf35ffd771fff37fffff3fffb3f9fff9f5ffddf1ff9",
  "1fffffff9ff99b1fff13fffffffff9133ffd131ffbf35ffd311fffff3ffbf31ff5111ff1111ff3351ffff1",
  "fff33f9fff9d5ff1953ff11f1ff1b3fff9f91ff1191ff115bff11f3ff1311ff3ff7ff1391ffffffffb3b1f",
  "f519ffffff1ff13d1ffffdfff33fdfffddfff3bf1ff31f1ff3dbffffff1ff1191ff119fff119fff55d1ff3",
  "f95ff1311ff5ff3ff3733ff5315fff75ffffff1ffff1fff33fdffffd5ff3b5ffffff5ff1b39ff9f91ff931",
  "1ff131g12/1ff7f1g111/131fff1ffffffffbffd11bff911bff335bffff1fff33fbfff99fff5f5ffffffbf",
  "f193bff99dbff333ffffffbff191bff111bff3f1dff9ff9ff9ffbffffb9ffd999ff99b9ff9bd9ffffdfffb",
  "bfffffffdff99dbff99f9ff99bffffff9ff999dff9999ff999bfff999ffbf9fffbff1ff3ff7ff3f71ff7f1",
  "1ffff11ffffd1ffff1fff3fffffff95ff3f51fffff1ff3f39ffbff1ff3f11ff3f19ff3f93ff3f59ff7ff7f",
  "f1319ff1ff3ff3333ff7333ff3331ffff55ffff5fff33f9fff995ff1b5ffffff1ff193dff9d9ffffff1ff1",
  "719ff1ffbff99d1ff3f15ff9f17ffdffffffff5ffd11dff9115ff93d5ffff1fffb7fffff997ffbbf5ff9ff",
  "5fff9bdff9995ff9115ff9f1dff91bfff9bd5ffbf1fffff11ff1ffbffbfb1ff5f11ff1f3ffffff1ffff1ff",
  "f3fffffff95ff1f75ff1fffff1f3dff9f99ff9f9bff3f39ff1f13ff1f11ff3f15ff1711fffff3ff7331ff5",
  "111ff1311ff1351ffff1ffff3f9fffdbffffff1ff11fffffffbffbbb1ff1351ff9119ff15f3ff1119ff3f1",
  "5ff133fff1ffbffbbf1ff5159ff9991ff1351ffff1fffbbf9fffdb5ff1959ff99f1ff1f39ff9991ff111ff",
  "ffff9ff15f3ff11f5ff3f17ff3b73ff3ff7ff77f3ff7373ff337bffbbg11/bg10/3bf3ff37f3ff3b7bffbb",
  "fbff3373ff33fbff33f3ff3373ffff77ff3fb3ff3ffffffff7ff7f33ff3b3bffbbf3ffff3fff3bfffffff7",
  "ff3b73ff33f3ff3b3ffffbb3ff33f3ff333bff3333ff373ffffffdffbbdffffffbffbbf9fff9f9ffb9d9ff",
  "bbd9ffffdfffbbf9fff9ddffb9d9fff9f9fff9fffffff9fff9d9ffb9dffffffbfffbf9ffbfd5fff31fffff",
  "f3fff3f1fff11ffffff5fff751ffff1ffff3f9fff995fff953fff1f9fff939fff9fffff115fff559fff11b",
  "fff9f9ffff9dff13f3ff3ff7ff3371fff11ffffff1ff1359ffff9fff33fffffff5ff1953ff33fffffffdff",
  "ddd1ff1151ff1139fff193fff111ff3f15ff1311ff1ff3ff3331ff5111ff9111fff37fffffffff33fbfffb",
  "b5ff3951fff1f9ff1939fff991ff1193ff3339ff1117ff3335ff3f1"]

/-- Packed bitset 1 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask1 : Nat := sunMask% [
  "9f9fdfccfccfffffff88fccfcccccf8a8ccfffffffca8cffe98ccffffffff8accfaaaeefe88cdfffffffef",
  "ffefa98ccfeeg12/dedc0f1552ffffffafdff80ff4184f141fffffff2f36336fd45c4fd6d5ffbfba2fbe32",
  "2f54184f55f42f3632ff151fefbffb0f1ef41ff784002540ffffff0f1500ffffff00f504ffffff46454461",
  "85f9ffffff18f50066ef66f005180005f0f6272201fd0fe32f32060df42ff6841115dfffffff00048080f4",
  "8a000480ffffff0304c0618f8af084d15544f02fa7a26184880025f02626e20114ff622fb2042cf4ff8e9e",
  "g12/888e988c8eb8g12/eecefdfb8e98a88e99d88ed8aaaebaf9bf99898ff8feaefefffffffaafbb8c8efc",
  "g108/0f06f50204f5ffffff0004f1aff6fb1115f1ffffff0205f561a4f922f6f3544ff537b7f36445fd040",
  "5f326b6f30f04ff666ff7040ef54f06444044f0ffffff41f440400448d15575ffffff420440618448f884d",
  "172266273b77f600448c88df866366f49044fe22f724f0cfc0fa60f4fc640ffffff048e10048e88g13/6a6",
  "6265f608ffffff14e6002ff622a4a6081d97f126b6a20f8f0ff6ef3f048ef4ff86f4988cc8g12/888c88g1",
  "2/8bfc8863948cf08495ffffff22a62222af2b80a5ffffffff01841f63af32f48cf4g108/8f46440f4f54f",
  "fffff0f4f011ff4084f4500ffffff0f5400ffffffffcf9f1f44012fe6222ff66a0f45f02fe6222f6faffff",
  "fba4f4ff4g108/8faefcg13/c8e8cffffff0406f4ffffff06064065f60a0c86d1g12/2626ea0407ff666ff",
  "605060f672f32040ef44f2e04422444ffffff43144f46840eg12/4f1406f3f4fc4f84f552048fe2a626ea8",
  "d8fffffff6626264f042f62ff36460cf46f8684c8c6c0ffffff40868045c6884286a0ffffff5b979561878",
  "860c695588680e2aee275d7dd5197f177b7bb51d79f62afb244aef4af9eccg12/b99db9ecdfccf9bf9bfff",
  "fffaadc88f99d99a89c99bf9c88abbeaaffffffe89df8aebeaab9bc8feabfbfffffffef0604600440fffff",
  "f60141074444e600600ffffff73151565850860849170250062a6a264c65c6115f06626a261040ffa2f326",
  "40cf41f971f0a94d4ffffff88944f4c948ag12/0a9400ffffff089f911996282abe622e94092ab7f27ff77",
  "7f9942f6fff760c9cf44f46ccg12/54c44d44444c44c6fcffffff56c44c75f4ff44c4dd7c446ce6e66e644",
  "45c4455fc66e66e5555ff777f7f454cff"]

/-- Packed bitset 2 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask2 : Nat := sunMask% [
  "9f9fdfccfccfffffff88fccfcccccf8a8ccfffffff8a8cffe98ccffffffff8accfaaaeefa88cdfffffffef",
  "ffefa98ccfeeg12/dedc0f1552ffffffafdff80ff4180f141fffffff2f36336fd45c4fd6d5ffbfba2fb632",
  "2f54184f55f42f3632ff151fefbffb0f1ef41ff704002540ffffff0f1500ffffff00f504ffffff46454461",
  "85f9ffffff10f50066ef66f005180005f0f6272201f50f632f32060df42ff6841115dfffffff00048000f4",
  "8a000480ffffff0304c0618f8af084d11144f02fa7a22104880025f02626e20114ff622fb2042cf4ff8e9e",
  "g12/888e98888eb8g12/eecefdfb8e98a88e99988ed8aaaebab9bf99898ff8feaefefffffffaafbb8c8efc",
  "g108/0f06f50204f5ffffff0004f12ff6fb1115f1ffffff0205f561a4f922f6f3544ff533b7f36445fd000",
  "5f32636f30f04ff666ff7040ef54f06444004f0ffffff41f440400448515575ffffff420440618448f084d",
  "172266273b77f600448c88df866366f41044f622f724f0cf40fa60f0fc640ffffff048610048608g13/6a6",
  "6265f608ffffff14e6002ff62224a6081597f126b6220f8f0ff6ef3f048ef4ff86f4988cc8g12/888c88g1",
  "2/8bfc8863940cf08495ffffff22a62222af2b00a5ffffffff01841f63af32f48cf4g108/0f46440f4f54f",
  "fffff0f4f011ff4080f4500ffffff0f5400ffffffffcf9f1f44012fe6222ff66a0f45f02f66222f6f2ffff",
  "fba4f4ff4g108/8faefcg13/c8e8cffffff0406f4ffffff06064065f60a0486d1g12/26266a0407ff666ff",
  "605060f672f32040ef44f2604422444ffffff43144f42040eg12/4f1406f3f4fc4f84f552040f62a626ea8",
  "d8fffffff6626264f042f62ff36460cf46f868440c6c0ffffff40868041c6884286a0ffffff53979561878",
  "860c69550868062a6e275d7dd5197f177b7b351d79f62afb244aef4af9eccg12/b99db9ecdfccb9bf9bfff",
  "fffaadc88f99d99a89c99bf9c88abbeaaffffffa89df8aebeaab9bc8feabfbfffffff6f0604600440fffff",
  "f60141074444e600600ffffff73151561850860849170250062a62264465c6115f066262261040ff22f326",
  "40cf41f971f0a9454ffffff08944f08940ag12/0a9400ffffff089f911996202ab6622a94092ab7f27ff77",
  "7f9942f6fff760c9cf44f464cg12/54444d44444c4446fcffffff56444c75f4ff44c4dd74446c66e66e644",
  "45c4455fc66666e5555ff777f7f454cff"]

/-- Packed bitset 3 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask3 : Nat := sunMask% [
  "bfffdg14/affcfecffef8affeffffffffafffff9bfeffffffff8bfffafbfefe8ffdfffffffefffeff9bfff",
  "eg35/4fffbf4fbfbfffffffff7fffffffffcfffffffbfff2fbfbfaf7fbf6fffff2f3fbfff3fffefbfff0ff",
  "fff3fffa6g14/3feeffffff22ffa6fffffff67ff7ebbffbffffff3afff366ffeefabfff2f3ff3f63faaf3f",
  "fbfef7ff6263fffafff8g14/bfffdffffff08g11/bfff5e9ff9afafffb7ffff72fffa269ff9f2ffff06eff",
  "e2f9ffff6fffb2g25/afffeg19/efffdffffffecffffdcfffdaeffbaf9bfbg25/ccfffcg108/0f7ff5g24/",
  "1fbff1fffffffbfffdf9bff9eafffb5cfff73fbff36f7fffafbffbg12/efffff0cfff5g108/0fffcg14/6b",
  "fdc44ffcag17/2fdffc8g11/1ffffffa5bfcfbfbff166bfe3ffbfcfffffff55bff5fffff5g18/efff8cg17",
  "/cefbf8cf8bfffffffff2effe63fbfafafbg17/bfb6f5bff4g112/ccg14/7fdd7fffd94fffe4ffffffff7f",
  "f0g22/e2efffef2f7ff0affffbff7fefffffff4f7ff4g138/eefffefffffff77ff6effffeeeg16/767fff6",
  "f7g15/7f7ff6f67ff67f7fb5g13/33ffff7ffbg20/bfffddfbfffdbbffff7bfb7fbbfbfffffff773fb7ff3",
  "fbg13/effffcg13/8fffcddfffbcafff8fffffffbfffdedffffe8ffffdcfffdeffffag11/9fffffbf9ffff",
  "fffffaccfffcafffcg14/dbffdecffccf9bffbfffffffafff8f9bfbbf9bffbfffffdbfffeaffffffffbff9",
  "eeffeef9bf8fefbg11/7f8g14/8ffdc747fce60bfa0fffffffbffffedbfa8f9fffb78bff1eebfaa64ffdf6",
  "f3ff0e63ff2f9ffffff7fb2757ff5dg18/9bg22/bfffbffffffdbbfffbfbffbffbfffbfbf9fbfbffbfffff",
  "ff9bfbg13/cfffecg13/4ffed44ffef66fffeg11/cg13/cfffde6ffee75ffff6fffff66ffeef5ffff7ffff",
  "f5fffff"]

/-- Packed bitset 4 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask4 : Nat := sunMask% [
  "g162/dg11/bfbfffbf7fbg15/3g15/3ffff6g14/7g27/eg24/ebg27/3fbg130/eg27/dg25/bbfbg25/efff",
  "fcg108/4ffff7g41/dg13/dfff77ffff77f7g27/6eg112/1g23/7g22/2fdg22/bdbg17/bg39/efff8g18/c",
  "efffcffbbfffffffff2fffee3fbfag27/bffcg132/7g22/2g23/bg30/7g161/eg23/7eg29/efff6ffffb5g",
  "14/7fffffffbg39/bff7ffbg17/3g142/dg27/8fffffff9bffbfffffdbffffbg19/dbfbg17/ag14/dffdff",
  "fffcg20/dg11/dffffeeffaffeffdg14/dg35/dg27/bffffffdg13/bfffffbg17/bfbg13/cfffecg13/eff",
  "ef4fffeg18/cg25/dg28/7fffff"]

/-- Packed bitset 5 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask5 : Nat := sunMask% [
  "ffffdg14/affdfefffefafffeg14/dffeffffffff9ffffefffeff8ffdg14/dg70/dg11/2fffffafffbg35/",
  "a7g25/eg33/3fffffffeg17/7g143/ag46/aeffbbfbffbg25/dffffdg113/7g24/bffffbg19/bfffbg12/6",
  "g29/3ffff7g127/7fffdfffffbg19/dg22/e5g28/5ffffdg24/efff8dg18/efffcffbg10/2fffe7ffffeg2",
  "6/7fff5g372/eg23/76g38/b5g13/7ffffffffbg32/bfffffffff7fbg161/dffffefffcdfbg23/9fffffff",
  "ffdbg24/dffcg17/ag14/cffddfeffcfeeffebg12/edffeffffffbfdfff9eeffabecffdg14/dg35/9g34/d",
  "g39/bg17/edg13/4ffedceffefeeg34/eeffef75g28/5fffff"]

/-- Packed bitset 6 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask6 : Nat := sunMask% [
  "g116/bdfbffffffffdffdg18/3fffb3ffffff5fdff7ffffffbffffbbfddbfff75f53f37f3ff3g11/1ff53f",
  "f7g14/7fd5f5g24/6g18/effffff17ff3f9df1fefffbfdg10/7f1g113/ag15/cccfddg54/9fbff9feg16/a",
  "e8ffdg108/5f47fffeecg32/dffdfdfdffff7ff7f7ffffff7ff7f77f45ffdf55f77ffff7g12/7e5g111/5f",
  "ffffffeffdffffff5fdff5g23/36g25/afff9f9ff9eebffbff8g10/eag45/9fffff6fffdffb9fffffffff2",
  "befefbfafef8fag11/ag11/8g113/eeg14/cfcg24/dfbffffffffdg11/effbbffeff8ffffbefefffffeg14",
  "2/eg22/7ffff7eg23/7ffeffffffffee7ff7g18/7f3ffffbffcfffffff4ff6g20/5ff78ffff6ff5ff7ffff",
  "ffffeaffafffbfeffffffffe37bfff5g10/e1g114/eg15/dddg25/9fffffff99dbbffffffbbfffbg12/aeb",
  "fbbffbfbg121/df97ffffbfdfffffffdddg24/7bbffffffdfdff7fffffffbffffff97bffff7f3g20/9fffc",
  "ffeg15/ef4cdg18/5fffcdffffff5df5dg16/4dfffffff6ff7g14/6fffff"]

/-- Packed bitset 7 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask7 : Nat := sunMask% [
  "g180/bfffbfffffff3f3fffffbg11/bfff7g17/7g29/eg29/7ffff5fefffffdg10/7g131/ecefdg79/efef",
  "fdg108/5ff7g41/dfdffffff7ff7g14/7f6fffff7ff7g18/7g113/5g17/7g28/bg26/afffbfbff9eebffbf",
  "fag67/dffbbg15/bfbfefafbg23/bg375/eg23/7g11/ee7ff7g39/6g54/effffffffe7fbfff7g10/eg115/",
  "eg15/dfdg25/9fffffff9bdbbg24/aebfbbffbfbg121/dff7g15/dg25/7fbffffffdffff7g14/bfbffffff",
  "bg24/cffeg15/efcg25/dg28/dfffffff6ff7g14/6fffff"]

/-- Packed bitset 8 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask8 : Nat := sunMask% [
  "g180/bfffbfff7fffbf37ffffbg33/7ff7g52/7fff7ffff5g134/bg15/ddg58/9fbff9g18/bfbffdg108/5",
  "ff7g50/7ffff7g12/7f7fffff7ff7fffff7g126/5g17/dg29/7g29/9fbff9ffbffbffbg11/bg58/bbg15/b",
  "fbfffffbg11/bg11/bg183/bg215/7g13/7ff7g39/7g35/7g177/dg35/bbdbbg24/bfbfbbffbg123/dfb7g",
  "15/dg54/bfbffffff3g20/bfffdg86/7g20/"]

/-- Packed bitset 9 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask9 : Nat := sunMask% [
  "g164/dfffffffffbfffffbfdfbfffffff3f37ffffbg11/5fff7ff7g14/7ff5f5g24/6g25/1g14/bfdg10/7",
  "f1g129/ecffddg78/efcffdg108/5ff7g45/dfffffffff7ffffff7ff7f77f6fffffffff7ffff7g12/7f7g1",
  "11/5g17/7ffff5g50/ag11/bffbff8g10/eag55/dffb9fffffffff2befefbfafeg15/ag11/8g399/7g13/7",
  "ff7g18/7g17/6ff6g32/5ff7ffffffffeaffafffffeg10/7bg130/eg15/dfdg33/99dbbffffffbbfffbg12",
  "/bfbfbbffbg142/dg47/bffffff9fbg27/9fffdffeg15/efcfdg52/dfffffff7ff7g14/6fffff"]

/-- Packed bitset 10 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask10 : Nat := sunMask% [
  "g155/3g11/7g12/bfffbffffff5bf3ff3ffbg11/bff5g18/7g59/7ffff5fffffffdg10/7g115/bg16/dg58",
  "/9fbff9g23/dg108/5f77g41/dfdffffff7ff7f7g12/7f7g14/7g12/7g113/5g17/dg28/bg26/bfff9fbff",
  "9ffbffbg73/bbg15/bfbfff9fbg23/bg156/dg26/bg190/7g24/7g13/7ff7g253/dg27/9fffffffbbfbbg2",
  "4/bfbfbbffbfbg121/dfb7g14/ddg25/7fbffffffdg19/bfbffffffbg24/dg46/dffffffddf5g29/7g14/7",
  "fffff"]

/-- Packed bitset 11 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask11 : Nat := sunMask% [
  "bfffdg14/cfcdfcfeccfafbfeg10/dfffdecdffffffffbbfffefaeefe8acdg13/adag18/eg14/eg32/dffd",
  "g11/2ffeffaf7fbg15/3fbfffffffff3fff3fff8eg16/d5ffffffaeffeeg11/defefffffffff3ffff3ffff",
  "fffeaf9g13/a7g10/26ag129/eeeffecfeeg27/9bfbbfbbffbeffffefbbf9g25/cfeffcg108/0ff7g14/65",
  "6cf5efffffbbfffbfffffffffdfdfdfffffbfffb777ff73fb7f36f65fdg12/ag11/173ff5g108/1ff6g14/",
  "77fff53fbg20/2eg11/bffffb7ffff7aca6g14/bfafffffffff06ag27/afaccg18/eeffcdffbbddfffffff",
  "2fa6e6bbafeg13/a7ag10/7aff6g371/eeg23/7e7eeeg30/7fffbg13/7777fffff79g16/7f7ffffffdffff",
  "ffbfffffff7b7fbg18/7fffffffffdffffdg111/eg15/dfdffefffcffbbffbg15/dfff9bddbbfbffbbfbff",
  "bg18/bdbfcg140/df7g23/7f1g12/7ff7fb7fbff2ffb6fdg14/bfafffffff4ffff55ff6ceg12/74eccd4f6",
  "ccfeeeffeg30/eeffee6c64ddg24/4f7fff"]

/-- Packed bitset 12 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask12 : Nat := sunMask% [
  "ffffdg14/effdfcfffefefffeg31/efffeffcffdg13/edg70/dg11/6fffffeg19/7g19/ceg16/dffffffff",
  "efffeg29/7fffffffeffdg14/7g142/eefffeg42/effffeffffdg25/cffffeg180/6g17/eg11/77fff7g12",
  "6/77g27/6g24/edg28/5g29/efffcg18/eefffdfffffdfffffff6fffe6ffffeg30/7g372/eg24/efffeg77",
  "/7g23/7g20/7g142/dffffefffcg62/dffdg140/dg82/dfffffffffeeg12/74ffefcfffefeefffeg30/eef",
  "fef7dg28/4fffff"]

/-- Packed bitset 13 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask13 : Nat := sunMask% [
  "g19/cfcdfcffdeg37/efefeffcfcg16/eg69/dg11/7g37/7fff7g22/7g24/eg24/eg28/7g131/eeffffcfe",
  "g28/dg46/cfeg111/7g65/7ff7f77ff7g26/7g113/7g17/7ffff7g24/eg24/df6g16/efffffffff6eeg27/",
  "efefcg23/dfffffdfffffff6fefeg21/eg11/eg399/7efeg32/7g17/7ff7fffff7dg73/dg132/dfdffefff",
  "eg206/dg82/dg24/cfcffeffdeg43/7cf4g26/6fffff"]

/-- Packed bitset 14 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask14 : Nat := sunMask% [
  "ffffdg14/effdfcfffeg37/efffeffcg16/eg83/7g45/cg18/7g49/eg161/efffecg30/dg46/cffffeg108",
  "/7g22/7g47/77g29/7ffff7g108/7g22/7g48/ecg28/4eg28/efffcg23/dfffffdfffffffefffeg19/eg38",
  "9/eg24/efffeg101/7g163/dffffefffeg65/eg140/dg51/eg30/cfffffffffcg14/cffcfefffeg37/efff",
  "ee6cg28/6f7fff"]

/-- Packed bitset 15 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask15 : Nat := sunMask% [
  "g19/effdfefffeg20/dg16/efbfeff8ffdg14/dbg69/dg11/bfffffbfffbg15/3g11/3fff3g22/5g24/eg2",
  "4/ebg27/3fbg129/eefffecg30/dg17/bbfbg25/effffcg108/4g46/dfdg16/7ffff77f7g27/7g113/1g17",
  "/7ffff57fbg20/3g24/bdbg17/bg11/bg27/efbfcg19/efffdffbbfdfffffff2fffefffffeg27/bg375/eg",
  "23/7eg34/7g17/7fffffffffbg25/dg15/bg21/7g142/dffffefffeg26/9bffbffffffbffffbg19/dbg142",
  "/dg27/bg20/bfffffbg33/dg18/cffcd4fffeg43/7dffdg25/6fffff"]

/-- Packed bitset 16 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask16 : Nat := sunMask% [
  "g113/d9fbffbg17/dg17/bffffffdffffdg12/bfffbffffffdbfbfbbffbg14/dg43/eefffefeg23/efffef",
  "fffefeeffeg128/aeg14/a8efdfcfeffeg13/eeeffffffdfecffdffdg11/9bf9fbfbff9g18/eeeefcg108/",
  "dfeeffceecg35/dfdffffffeefefffdg11/deg17/edffffffffeefeg110/9fafffcfeefeffffff9dbfffee",
  "eefeg17/bedfeg20/bdafffbfbff9aebffbffag39/efffcg19/efffcffbbfbg13/bbbfafafbg10/dffdfff",
  "ffffffbg113/eeffcfeffeffffff8fefffdffdg17/cfag24/bfffffbffffbefeffeffeg142/ceedg21/eef",
  "deffedffceedg15/efffffffffeeeffeg12/eeeefeffbfbffafeeefffffffbbeeffeeeeeg15/eg10/ag16/",
  "bafeffffffffeafbeffag10/eeefffffefdeafffaffffffeafeffdffffdg13/bfffdfffffff8fefdg23/9f",
  "ffffbg12/eefefcfffeeg13/bdbdg21/afdf8ffffffaabfbbfffffdg18/aebfbafdbdbg16/e8ffafeeffff",
  "fffeaffdffefecg23/dg23/dfeffffffeffbfffff8g13/dfbf9f9bbfdfffffff99bdfffffddg14/bfffbff",
  "ffffdfffddg14/bf9fbfbffbfffffffdbdbg13/dffecdg13/efccfcfffcg14/efcfcfdfdffcefcdffdfffd",
  "fffffffdffdfffffffeffffeg15/cff"]

/-- Packed bitset 17 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask17 : Nat := sunMask% [
  "g113/dg41/bg24/bg10/dbfbffbffbg14/dg48/eg29/effffffefffeg128/ag15/eceg24/eg32/bfbff9g1",
  "8/eeeffcg108/dfeg42/dfdg55/eg112/dg17/dg29/eg25/bfffbfbff9aebffbffeg70/bbg23/bg23/bg11",
  "3/eeg14/dg26/cfeg24/bg11/efeg148/eg28/effeg32/eefffeg17/eg219/eg43/afffffffbbffbg24/be",
  "bffaffbg231/dffeg15/effeg24/cffffffdffddg17/dfffffffeffffeg18/"]

/-- Packed bitset 18 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask18 : Nat := sunMask% [
  "11f19ffffffff9fb8ff2f59f44f7cf62fbef62f1cf23f7bf89f9affafbfff0f38fa2f3af88f9af11f19fff",
  "ffff00f5ff46f7ff00f18f80fd2fffffffbffbbfffffff44ff6ff2fb6f60f9ef22ff3f89f9afccfdefbafb",
  "af22fb2f00f92f11fdffffffff00fd3f03ff6f00f9affff180fffffffdfb8afff7b3fff333f6fb6afff340",
  "f6ffa2fdf998fffffff4f501f6f322f4f100f5ff91fffffff6fffff6f302f4f940afff2fffffffefffcaff",
  "ff91ffffff6ffffe6fff663fff22afff9affff987fff452fff222fff103fff91g11/82fff023fff00f1f11",
  "fffffff99fb9ff2f7afffffff62fb6fe0f14f26f72f89f98fc8f98f90f10f22f32f00f10f33fbbfffffff0",
  "4f50f02ff0f4ff54f8ff9c8ffffffaffbfafffd888ffb98fffbeafff9caffffaa9ff988fff98f9ff98beff",
  "faa8ff988dff9d9ffffff8ffd888fff8adffdcc02f5f0g13/1f5f1ffffff62fbfa60f9f022f7f2cdfdfecc",
  "fdfcg12/06f1f033f3f3ffffff00f5fc13f3f300f1f033f73fffffffbbfbbbf2f7a2ffffffe2fb6a66f362",
  "62f722ffffffeafbae32f3232ff72f66f76633f3b3ffffff22f72a22f3222ff3222ff3f2ffffffcffbfaf6",
  "fff00cf3f2ffffffe4f3f026fff29dfbf9ccfbfcffffff26f3f244f7ff15f3f1ffffff04fff1ffffff0cfb",
  "f0f5f555g13/4f5cf44f76477ff7f6ef76666f766cffdccccffcc5ff5456ff7674ff5c477f7f7ffffff46f",
  "d44ffffdf55f555affffcffffffaffbfaffff800ff300effb6a6ff1402ff723affbaacff9881ff1052fffe",
  "a0ff1001ff591ffffff8ffdfa0ff3020fff00f4f54cffffffcdffcef4f5c444ff4666ff7eecfdcc66f766c",
  "ffdcdeeffee56ff45e6f76644f74455f5d5ffffff46fd4f46ffce44f54472f113fffffffffb8af0f5f2b9f",
  "b8e72fb6a70f14f32f726b9fd8af8f98a30f10376f766ffffff33ffb3ffffff30f54233f31330f10222f33",
  "2ffffffabfbaaf3f7b7f2f32272fb6e62f362abffaaabfbeeeafbaa32f323ffffff66f76633f3bbg12/32f",
  "332f3f333f1fb11fffffff9fb9bf5f79ff1f311f3fb7bfffffffff733f9fb99f9ff99f9ff9ff3f733f1f31",
  "1f1f39g10/73ff3f353g114/80f18fffffff89fbdef0f58f80f784e2fbeef0f1c5e6f7ef99fbfdc8f9cc90",
  "f185a2f3f6fffffff9f1b5ffffff90f5f482f3868ff1f610f10fffffff89fb8ff8f58000f30066fb6a64f5",
  "4466f7f689f9a8c8f98818f18322f3a200f30013f1f1ffffff00f5100af3020ff120g12/c9ff8af8fdf8ff",
  "ffffeafbeaeafbeaffffff8ff988c8ff889ff989ffffff88f9f999f999ffffffbeffaaceffceccfddd80f1",
  "0cffffffa9fb8ef0fd8588fb8c66ff6e60f144g18/10f14566f76620f11411f195ffffff11f5f5ffffff00",
  "f90c"]

/-- Packed bitset 19 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask19 : Nat := sunMask% [
  "ffffdg14/effdfeeffcfefffefffffffeg23/efffeffdg16/eg11/efffffffff7g26/effff7fffff66ff7f",
  "fdffffddg10/6fff7fccg22/cfffff6cffffffffc6fffffffdffcefffff7fffffffefffeg29/7fffffffeg",
  "26/5ff4ffffffffefffffffefffcg13/eg21/dfffffdfffffffeffffeg23/eeg23/ddffdffeffeg19/eeff",
  "eg14/dffffeeffefdg17/cfffcfffffdfcg118/7g13/7fff7g18/76fff7g24/7g23/7fffff77fff7g113/6",
  "ffffffcffffff6fff7dg16/7f6fff6fffffffdg16/4cg16/eg11/4cffffffffdg14/dffffceffeeg12/eef",
  "feeffffcefdffdfffffff6fff6f4g17/effffeffffdf5dfff7g221/7g11/efffff6fffffeg12/7ffff6g12",
  "/7ffff77ffff6g23/e7fffff7ffff6g12/efffeefffffffefffefffffeffffffefffeeefffeeg19/efffeg",
  "22/7g11/57fffffffdffdg11/dg18/7fdffdffdffdffdffffffff77g28/5g127/cdffdef4ffefceffcefef",
  "feefffff7fffffffdg10/dg10/6g18/dfffffcfffdfefffffffff7fffffffdfffffffffd7dfffdfffffff7",
  "ffff77ffff7g12/dg11/5g17/dfffff5fff5f5ffff7g12/edffcefdg10/efffeg13/effffeffffffdg12/d",
  "g20/efcfffdfcdffffffffcfffffffefffefffffcfcfffcfefffef7g29/6fff6f6g17/dg11/4fffff"]

/-- Packed bitset 20 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask20 : Nat := sunMask% [
  "g30/efffeg31/efffeg19/eg83/7fff7g25/dg16/eg11/eg17/eg29/7g34/dg127/dfffdg49/efffeg19/c",
  "fffcg342/effffffeg59/eg17/eg11/6fffffffffdg19/cfffeeg22/ceg12/6fff6feg27/df5g238/eg11/",
  "eg30/7ffff77ffff6g48/efffeg12/efffffeg12/effffeg23/eg263/effffffcfffeeffffeeg24/dg10/6",
  "g18/dfffffdfffdfeg77/7g29/7g117/efffffffefffefffffffefffefefffeg31/efffef6g29/6fffff"]

/-- Packed bitset 21 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask21 : Nat := sunMask% [
  "ffffdg19/efffcg37/efffeffdg16/eg11/eg71/7fff7g42/efffffffdffceg47/7fffffffeg29/6g178/e",
  "g35/cg185/7g29/77fff7g113/effffffdg59/6cg16/eg11/4g29/efffeg23/defdffdfffffff6fff6g19/",
  "eg11/5ffff7g276/7fffff7ffff6g52/eeg30/effffeg19/efffeg43/dg41/dg14/77g157/dg10/cfffeff",
  "effeeg193/dffdeg12/efffeg13/effffeg48/cfffffffffcg11/efffffffefffcg37/6fffef6g29/6ffff",
  "f"]

/-- Packed bitset 22 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask22 : Nat := sunMask% [
  "g24/efffeg37/efffeffdg16/eg11/eg71/7fff7g42/efffffffdfffeg47/7fffffffeg26/7ff7g125/dff",
  "dg49/efffeg19/efffcfffffdg218/7g117/eg49/dg16/6cg16/eg11/6g29/efffeg24/efdffdfffffff6f",
  "ff6feg17/effffeffffdf7g281/7ffff77ffff6g24/7fffff7ffffeg16/eeg17/eg12/effffeg19/efffeg",
  "88/dg41/dg128/dfffeffffffefffeffeffeeg35/eg157/dffceg35/eg19/dg26/dg23/efffffffefffeg3",
  "7/6fffef6g29/6fffff"]

/-- Packed bitset 23 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask23 : Nat := sunMask% [
  "ffffdg14/effffefffcfefffeg31/efffeffdg16/eg71/dg11/6fff7feg29/6fffffffffcefffffffdffce",
  "g13/efffeg29/7fffffffeg29/6g124/ddffdffeg46/eeg167/7g52/7g29/77g124/cffffff7g52/6cg28/",
  "5g29/cfffeg23/cefdg10/6fff6g31/5g244/eg36/7ffff77ffff6g48/efffeeg30/efffeeg19/efffeg34",
  "/7g65/77g156/ddg10/cfffcg42/eg18/dg45/dg92/dffdg85/dfffffffffefffffffefffefffffefcfffe",
  "feg35/efff6f7g17/dg11/4fffff"]

/-- Packed bitset 24 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask24 : Nat := sunMask% [
  "g30/efffeg31/eeffeffdg16/eg12/dfffff7g46/effffffdg10/77ff7g25/effffff4ffeffffff6g29/eg",
  "27/757fffffff7f7f6g22/cff7ffdg139/eeffeg26/df57f66ff6f66g16/efffcfffffff7fffdg110/eg29",
  "/eg146/7ff6fff6g16/eeg17/effffffeg11/eeg29/dg16/ecg16/eg11/effffffdfff7g18/efffeeg23/e",
  "fdffdffffd577ff77f6ff7f6g12/efffeeffffdf7dg28/efffffeg17/efffffffffdffff7ff7fffef6ff7g",
  "14/efffffffffcfefffcg110/6fff7g10/eeg10/eefeffeg25/7ff7f77ff7e6g22/efffffff76ffeefffff",
  "6ffffffefffeg11/eeffffeeg12/effffefffffffff777fffffffff7f6g88/dfffffdffff7f7fff7g24/dg",
  "128/dfffeg10/eeffffeeg27/7dfeff7f6g24/efffcfeffffef5g11/dg47/dffdfffffff77fff7g24/7g18",
  "/dffceg13/effeg28/ddffffffffcg20/eeffffcffdffdg109/"]

/-- Packed bitset 25 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask25 : Nat := sunMask% [
  "g66/efffeg19/eg18/7g64/7fff7g42/6g58/57g34/eff7g202/efffcg342/effffffeg59/eeg16/eg11/e",
  "g10/7g18/efffeeg23/effffdfffffff7ff77feff7g14/efffeeffffdf7g334/7ffffffefffeg12/efffff",
  "eg12/effffeg23/eg88/dg41/dg132/eg10/eeffffeeg28/dffff7g30/efeffffeg64/dfffffff7g29/7g2",
  "1/cg47/dg29/efffffcg115/"]

/-- Packed bitset 26 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask26 : Nat := sunMask% [
  "g30/efffeg31/efffeg19/eg130/7g58/57g220/eg23/cg342/effffffeg59/eg17/eg11/eg10/7g18/eff",
  "feeg28/dg11/7feg27/dg228/7g11/eg11/eg30/7ffff77ffff6g30/7ffffefffff7ffffffefffeg11/eef",
  "ffffeg12/eg28/eg94/dffffff7g28/dg132/eg10/eeffffeeg28/dffffff6g28/cfeffffeg64/dfffffff",
  "7g29/7g221/"]

/-- Packed bitset 27 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask27 : Nat := sunMask% [
  "ffff9g11/9fffff9fefffcf6fffeg13/efffag11/afefffafffffbg13/6fffffeg27/bfffffffcfffeg25/",
  "cfffffffffafefffafefff2f7g11/dfff3fcfffff4fffffffff83g10/cbffffbbg40/11ffff2bffffc9fff",
  "ff3g16/dg11/2g11/dfffffb9ffffff7g17/efffdfffffff7fff676fffe3ffffff7ffff3g11/9efff9b7ff",
  "ffbg12/dfffffffffeg31/cfffffdfff6f6fff2f6g17/4fff6fffffff7g118/1g17/9ffffffeffffbg18/e",
  "g17/effff5fffffbffffffeffffdffffffeffff9g120/cg10/9cffffbg18/dffff9g18/eg10/3ffffff4ff",
  "ff9ffffff4ffff9ffff55g18/efffedg18/efffcdg12/6fff677fffc57g21/df7ffffdg113/dffffffdg10",
  "/deg35/5ffff5effff76ffff5fffff7ffffff6fffffcfffff4fffffffff93g10/8bfffffbffffaf7g29/7f",
  "ff83g12/7ffff7ffffff7fffcfffffbbfffffbffffbbffffffefffafffffbfffffab7g17/efffefeg17/7f",
  "ffe77ffffbg16/bbfffffbffff35g10/bfffffbfffffbg24/dg16/37ffff3g17/3g125/cfffffffcfffdff",
  "fffbfcfffcdg18/dfffffdfffffdfff8deg23/dffffdcfff9fcfffffffff0fffffffefff8fffff89ffffcf",
  "6fff6bg12/efffa9g10/8fefffab6fff45fffff3ffffff6ffff7efff9b6ffff9g12/dfffdffffffbg11/bg",
  "18/dfffffdffffdg11/9fffffbg10/bbdfffdfdffffdffffedffffffefffefffffedcfffed6fffeg25/5ff",
  "fe5efffe77ffff77g11/5ffff5ffffff5fffff"]

/-- Packed bitset 28 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask28 : Nat := sunMask% [
  "g132/dg29/dg35/dg11/5g10/3g17/bg40/dg11/ddg34/7g18/9ffffff7g21/dfffffff7fffff7ffffbfff",
  "fff7ffffbg11/9ffffff7ffffbg66/7g35/7g118/3g17/bg53/7fffffbg23/bg131/9dffffbg23/9g29/bf",
  "fffffdffff9ffffffdfffffffff75g23/dg22/ddg22/d5g22/dffffffdg221/3g11/bfffffbg36/7fffdg1",
  "3/7ffff7g10/dg12/bfffffbg71/7fffffbg23/bffff77g65/7ffff7g17/7g149/ddg18/dg11/dfffdg35/",
  "dfdfffffffff7g17/d9ffffff7fff7g18/9g10/dffffffbffff77fffffbg16/df7ffff9g132/dg65/dg11/",
  "5fffff"]

/-- Packed bitset 29 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask29 : Nat := sunMask% [
  "ffffdg17/dfefffefefffeg17/eg13/efffeg19/eg71/dg11/efffffefff3g17/3fefffff6fffffffff83g",
  "16/bbg41/1g10/cg35/ag18/dg28/dg13/eg28/defffbg73/efffbg19/cg130/3g24/effffbg36/eg17/eg",
  "148/9dffffbg42/eg17/4ffff9ffffff5g10/5g18/efffedg18/efffcg13/6fff67ffffeg25/7ffffdg221",
  "/7g54/7ffff7g24/7g65/efffeg23/eg35/35g22/bg41/37ffffbg17/3g125/eg17/bfcfffcdg30/dffffd",
  "g24/dfffffefffbg11/2g17/9dffffcfffffebg16/eg17/abffff5dg12/7ffff7ffffbb7g59/dfffffdfff",
  "fdg11/9g16/bfffffffdffffdffffeg17/efcfffefefffeg31/efffeg19/5g11/5fffff"]

/-- Packed bitset 30 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask30 : Nat := sunMask% [
  "g30/efffeg17/eg13/efffeg19/eg71/cg17/eg23/cfffff4g10/7g58/57g17/7g28/eg11/dg35/dg13/eg",
  "53/dfffffffffeg47/eg19/dfffeg126/7g222/cg11/cg47/eg17/cg11/cg10/7g18/efffeg23/dg13/6ff",
  "fefffffff7g21/df7g226/7g10/eg11/eg31/7ffff7g12/7ffff7g10/eg25/efffeg11/eg19/efffefeg57",
  "/77g65/7g148/efffffffcg15/cg31/dfffdg31/cfffdfefffffffff6g17/efffffcf7fff6g17/eg11/dff",
  "fffeg29/df7g117/efffffffefffefffffefcfffefefffeg31/efffeg19/dg11/5fffff"]

/-- Packed bitset 31 in the quad geo1r00neg x certificate. -/
noncomputable def certificateQuadGeo1R00NegXMask31 : Nat := sunMask% [
  "ffffdg17/dfffffff7g101/dg29/dg47/5g10/3g17/bg59/bg47/9g28/dfffffff7fffff7ffff3ffffff7f",
  "fff3g11/dffffff7g226/1g77/bg23/dg131/9dffffbg23/9g29/3ffffffdffff9ffffff5g10/5g23/dg22",
  "/ddg12/7ffff7ffffdg25/7ffffdg113/dg17/dg47/7g30/5g10/7g54/7g17/7ffff7g137/5g65/7g22/7g",
  "125/dg19/dfffddg30/dg51/5g17/d9ffffff7fff7g18/9g17/bffff7ffffff3g11/7g11/dg113/dg17/dd",
  "ffffdg30/7g17/7g11/dffffdffffff5fffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R00NegXMask0
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := (sunMask% ["g2160/"])
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := certificateQuadGeo1R00NegXMask1
private noncomputable def m6c0 : Nat := certificateQuadGeo1R00NegXMask2
private noncomputable def m7 : Nat := certificateQuadGeo1R00NegXMask3
private noncomputable def m8 : Nat := (sunMask% ["g2160/"])
private noncomputable def m9 : Nat := certificateQuadGeo1R00NegXMask4
private noncomputable def m10 : Nat := certificateQuadGeo1R00NegXMask5
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R00NegXMask6
private noncomputable def m13 : Nat := certificateQuadGeo1R00NegXMask7
private noncomputable def m14 : Nat := certificateQuadGeo1R00NegXMask8
private noncomputable def m15 : Nat := certificateQuadGeo1R00NegXMask9
private noncomputable def m16 : Nat := certificateQuadGeo1R00NegXMask10
private noncomputable def m17 : Nat := certificateQuadGeo1R00NegXMask11
private noncomputable def m18 : Nat := certificateQuadGeo1R00NegXMask12
private noncomputable def m19 : Nat := certificateQuadGeo1R00NegXMask13
private noncomputable def m20 : Nat := certificateQuadGeo1R00NegXMask14
private noncomputable def m21 : Nat := certificateQuadGeo1R00NegXMask15
private noncomputable def m22 : Nat := certificateQuadGeo1R00NegXMask16
private noncomputable def m23 : Nat := (sunMask% ["g2160/"])
private noncomputable def m24 : Nat := certificateQuadGeo1R00NegXMask17
private noncomputable def m25 : Nat := (sunMask% ["g2160/"])
private noncomputable def m26 : Nat := (sunMask% ["g2160/"])
private noncomputable def m27 : Nat := certificateQuadGeo1R00NegXMask18
private noncomputable def m28 : Nat := (sunMask% ["g2160/"])
private noncomputable def m29 : Nat := certificateQuadGeo1R00NegXMask19
private noncomputable def m30 : Nat := certificateQuadGeo1R00NegXMask20
private noncomputable def m31 : Nat := certificateQuadGeo1R00NegXMask21
private noncomputable def m32 : Nat := certificateQuadGeo1R00NegXMask22
private noncomputable def m33 : Nat := certificateQuadGeo1R00NegXMask23
private noncomputable def m34 : Nat := certificateQuadGeo1R00NegXMask24
private noncomputable def m35 : Nat := (sunMask% ["g2160/"])
private noncomputable def m36 : Nat := certificateQuadGeo1R00NegXMask25
private noncomputable def m37 : Nat := (sunMask% ["g2160/"])
private noncomputable def m38 : Nat := certificateQuadGeo1R00NegXMask26
private noncomputable def m39 : Nat := certificateQuadGeo1R00NegXMask27
private noncomputable def m40 : Nat := certificateQuadGeo1R00NegXMask28
private noncomputable def m41 : Nat := certificateQuadGeo1R00NegXMask29
private noncomputable def m42 : Nat := certificateQuadGeo1R00NegXMask30
private noncomputable def m43 : Nat := certificateQuadGeo1R00NegXMask31
private noncomputable def m44 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [24152, 33661, 44, 33667, 24165, 33687, 33707, 33717, 33732, 33751, 33769, 33784, 33805, 33813,
    33830, 33841, 33865, 33882, 33888, 19476, 33909, 33924, 33936, 33964, 33979, 33991, 34009,
    23996, 34029, 34032, 34063, 30846, 34065, 34085, 34110, 34122, 34134, 34144, 34162, 15547,
    34185, 34203, 34212, 34224, 34243, 14209, 34265, 34285, 34301, 34319, 14278, 34330, 34350,
    34356, 34377, 34396, 34408, 34416, 34446, 34449, 34479, 34488, 34498, 34514, 34531, 34557,
    17400, 34563, 34582, 34592, 23576, 34609, 34638, 34640, 34671, 34687, 34692, 34716, 34735,
    34740, 34763, 34768, 34794, 26300, 34807, 34828, 34837, 34857, 34867, 34887, 34900, 20182,
    34925, 34933, 34954, 34972, 34980, 35007, 35010, 35026, 35045, 35069, 35082, 35100, 35117,
    1770, 35126, 35139, 35163, 1850, 19091, 35180, 35185, 35202, 35227, 35237, 35252, 35279,
    35282, 35305, 35313, 35335, 35359, 35368, 35389, 35407, 35418, 35429, 35452, 35464, 35483,
    35500, 35505, 35525, 35550, 35554, 35581, 35592, 35604, 35620, 20982, 35647, 35655, 35673,
    35689, 35708, 35714, 35731, 35744, 35773, 35788, 35795, 35821, 35829, 35845, 35866, 35887,
    35897, 35918, 35927, 18171, 35936, 35964, 35983, 35996, 36013, 36027, 20809, 36036, 36060,
    36073, 15279, 36086, 36106, 36119, 36136, 36144, 36165, 36185, 36196, 36211, 36228, 36240,
    36264, 36279, 36303, 36305, 27529, 36334, 36342, 36352, 36369, 36399, 36407, 36420, 36436,
    36457, 36464, 36482, 36510, 36515, 36534, 36546, 36564, 36591, 26967, 36595, 36619, 36631,
    36649, 36667, 36676, 36694, 36711, 36734, 36747, 36753, 36777, 36796, 36801, 36816, 36836,
    36850, 36878, 36892, 36897, 36923, 36935, 36946, 36961, 36990, 36997, 37020, 4272, 37035,
    37043, 37058, 37075, 37090, 37116, 37124, 37139, 37156, 37180, 37197, 37200, 37228, 37240,
    37258, 37268, 37284, 37298, 37320, 37336, 37348, 37360, 37378, 37396, 37422, 37426, 37441,
    37458, 37486, 37500, 37506, 37528, 37545, 37564, 37583, 37586, 37611, 37631, 4986, 37637,
    37650, 37676, 37685, 37704, 37720, 37739, 37747, 37765, 37788, 37798, 37809, 37826, 37848,
    37857, 37878, 37902, 37908, 37924, 37943, 37963, 30994, 37968, 37984, 38005, 38023, 38032,
    38048, 38067, 38080, 38110, 38126, 38130, 38150, 38162, 38177, 38203, 38214, 38235, 38249,
    38269, 38281, 38292, 38315, 38330, 38343, 38354, 25007, 38380, 38391, 38400, 38422, 38444,
    38461, 38470, 38485, 38496, 38513, 38534, 38546, 38574, 38586, 38605, 38611, 38635, 38645,
    38659, 33512, 38681, 38703]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [5495]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5495]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [5495]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 20 m4 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [5495]
private theorem eq5 : m1 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [17072, 38716, 31494, 38734, 33671, 21960, 38750, 38762, 38779, 33769, 38793, 38804, 31511,
    38822, 33830, 32494, 5713, 38838, 22106, 38848, 13868, 38875, 38890, 34498, 38901, 38920,
    34735, 38929, 38948, 38961, 38980, 26075, 39003, 39017, 39039, 39046, 39069, 39074, 39095,
    39115, 39131, 34479, 35026, 39143, 39158, 39180, 33241, 39198, 22621, 39210, 39222, 39235,
    39260, 39277, 39295, 39300, 39317, 39337, 39350, 39362, 6984, 39379, 34671, 39400, 39411,
    39433, 19979, 39445, 39467, 6945, 39480, 39503, 39508, 39520, 34377, 39548, 39557, 17570,
    39577, 6805, 39587, 39604, 39627, 39641, 39651, 39673, 39685, 39699, 39717, 6659, 34301,
    39740, 34638, 39759, 39761, 21623, 14209, 34142, 39780, 39806, 39812, 39831, 39844, 6513,
    18840, 6328, 39861, 39885, 39896, 39914, 39923, 39939, 39960, 39977, 39984, 40011, 40023,
    40040, 40053, 40067, 40089, 40101, 40115, 40142, 40158, 40169, 40177, 40194, 40210, 40233,
    40254, 40263, 20619, 40285, 40288, 40319, 7883, 40326, 40347, 40357, 40376, 40387, 40401,
    40431, 40442, 40451, 7249, 15577, 40478, 40486, 22826, 40508, 40525, 40534, 40545, 40566,
    40591, 40594, 40610, 35773, 40628, 40655, 40669, 40682, 40695, 40718, 40721, 8439, 24632,
    9183, 40748, 27168, 40756, 40773, 40793, 40813, 40823, 40836, 40861, 40864, 40892, 40903,
    36240, 40924, 40934, 26967, 40944, 40972, 40981, 26355, 40996, 41011, 41026, 41049, 41068,
    41073, 41093, 41113, 9084, 36449, 41135, 41139, 41160, 41173, 41195, 41214, 41226, 41242,
    41261, 41269, 41284, 41308, 41327, 41340, 8113, 41345, 41361, 41390, 41405, 41415, 41437,
    41440, 41462, 41475, 41496, 41513, 41533, 41545, 41559, 17680, 36279, 41573, 41596, 41606,
    41630, 41646, 32870, 41663, 41674, 41692, 41699, 41715, 35389, 41742, 41749, 41773, 41785,
    35468, 41792, 41813, 41824, 41840, 41856, 41873, 8053, 41892, 41905, 41922, 41940, 8762,
    41959, 41972, 41993, 42007, 42024, 42038, 35647, 42061, 42078, 42089, 42105, 42125, 42136,
    42159, 42173, 42179, 42194, 42210, 42238, 42243, 42256, 42277, 42288, 42308, 42331, 42349,
    42352, 42373, 42384, 42402, 42422, 42432, 9830, 42457, 42469, 42490, 42508, 42513, 42530,
    9964, 42556, 42566, 42576, 42594, 42623, 42630, 42654, 42661, 42675, 42697, 42709, 42734,
    42747, 42760, 42777, 42790, 42801, 42820, 42841, 42860, 42866, 42882, 42898, 42921, 42928,
    42945, 42965, 42981, 43003, 43016, 43036, 43051, 43069, 43073, 43092, 43112, 43122, 43137,
    43163, 43180, 43191, 43211, 43216, 43242, 43254, 43268, 43281, 28070, 43301, 36694, 43324,
    43332, 43347, 43374, 43388, 43404, 43417, 43436, 43452, 43471, 43487, 43499, 43510, 43523,
    43543, 43564, 43575, 43589, 43610, 43627, 43636, 43654, 33053, 43671, 43691, 43696, 43720,
    43732, 28421, 43758, 43762, 43787, 43793, 43810, 43839, 43843, 43867, 43875, 43892, 43911,
    43925, 43942, 43958, 43969, 43992, 44003, 44018, 44032, 44052, 44073, 44095, 44110, 44123,
    44141, 44146, 37139, 44160, 37197, 44183, 44192, 44214, 44238, 44247, 44268, 44272, 44288,
    44310, 44333, 37396, 44346, 44355, 44382, 44391, 44401, 44424, 44445, 44452, 44466, 44489,
    44505, 44524, 44537, 44556, 44561, 44588, 44606, 44614, 44629, 44644, 44670, 44678, 44703,
    44706, 44725, 16580, 44737, 44757, 44782, 44791, 44809]
private theorem eq6c0 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-2, -1, -1) (0, 1, 1)
  c6c0 = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [44822, 44838, 44848, 44873, 44885, 44900, 44914, 44940, 44957, 44962, 44991, 44997, 45015,
    45039, 45045, 45061, 45077, 45089, 45113, 45135, 45141, 45161, 45169, 45193, 45204, 45217,
    45242, 45252, 45273, 12684, 45288, 45304, 45317, 45336, 45348, 45373, 45376, 45402, 45416,
    45424, 12854, 45452, 45470, 45484, 45490, 45507, 45520, 45542, 45565, 45577, 45586, 45604,
    45629, 45639, 45656, 45669, 45683, 45709, 45726, 45733, 45758, 45762, 45785, 45799, 45813,
    45836, 45850, 38609, 45867, 45874, 45899, 45907, 45929, 45938, 45956, 45978, 18656]
private theorem eq6c450 : m6c0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [45985, 46001, 13558, 46028, 46034, 25396, 33936, 46062, 46075, 31313, 17327, 46087, 46105,
    46127, 46128, 21946, 46159, 46162, 23959, 46176, 46197, 46215, 5782, 46232, 33717, 46242,
    46256, 34396, 46272, 46300, 46318, 46333, 46340, 46353, 22605, 46382, 46394, 34408, 46400,
    19964, 46430, 46434, 14278, 46462, 46469, 46482, 46504, 763, 46526, 46537, 31781, 34350,
    34085, 46553, 800, 31653, 46569, 46583, 46597, 46613, 31085, 34007, 46625, 46649, 46669,
    46680, 46700, 46717, 46731, 46748, 46761, 46771, 46797, 14975, 46804, 35100, 46830, 46840,
    46848, 46875, 46895, 46908, 46927, 46931, 46946, 46962, 46979, 47005, 47010, 47034, 47046,
    47070, 47086, 47098, 47109, 47127, 20983, 47145, 36334, 47164, 47178, 47188, 47211, 47224,
    47245, 47250, 47273, 47286, 47299, 47326, 47328, 47348, 14773, 30933, 47370, 35845, 47379,
    35286, 47398, 47414, 47429, 47447, 35418, 2537, 47471, 47472, 47502, 47515, 47533, 47536,
    47556, 47582, 47588, 47602, 47630, 47633, 47663, 47668, 47687, 47708, 34609, 653, 47719,
    47737, 47747, 26270, 47775, 47790, 47802, 35139, 47811, 47838, 7897, 47845, 47863, 47874,
    20799, 47889, 47913, 47924, 47944, 47955, 47972, 47995, 48012, 48016, 48032, 48048, 48064,
    36305, 48090, 48105, 48121, 48130, 48150, 48166, 27615, 48177, 48195, 48217, 48231, 48254,
    48257, 48278, 48298, 48312, 48333, 48347, 48352, 48375, 48384, 48401, 10638, 48427, 48441,
    48457, 48476, 48485, 48500, 48516, 48531, 48547, 48575, 48588, 48605, 48608, 48627, 48650,
    48667, 48687, 48693, 37545, 48711, 48732, 48738, 48762, 48772, 48785, 48802, 48816, 48836,
    48853, 48878, 48893, 48902, 48925, 37984, 48942, 48956, 48963, 48987, 48999, 49021, 49035,
    49053, 49065, 49078, 49093, 49113, 49126, 49147]
private theorem eq7 : m6 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [5495]
private theorem eq8 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [5526, 49167, 19407, 17166, 49181, 17128, 49197, 49208, 31466, 49230, 21929, 33909, 22086,
    25414, 49243, 17516, 13689, 22314, 49253, 19477, 22564, 49269, 1058, 49283, 49301, 21602,
    49317, 49338, 49350, 17309, 25608, 49363, 6561, 25940, 49391, 49396, 49421, 49433, 49446,
    19986, 8896, 19613, 49462, 49479, 49489, 24116, 20082, 49512, 49530, 49548, 49553, 49574,
    49594, 20280, 49601, 49631, 49636, 19557, 49648, 49666, 49687, 49699, 49712, 49730, 49757,
    49762, 49779, 49793, 49820, 49839, 49845, 20711, 49862, 32113, 49887, 2865, 49890, 49916,
    49935, 49944, 49952, 49979, 49984, 50014, 10483, 50021, 50045, 50051, 50068, 50090, 50101,
    50118, 50136, 50154, 50165, 50183, 21381, 50206, 50209, 50229, 50240, 50263]
private theorem eq9 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 20 m9 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [33661, 17166, 50277, 49181, 49167, 19407, 50302, 19386, 18735, 49197, 31466, 13689, 33909,
    50307, 50331, 25414, 29715, 49283, 50350, 50356, 49396, 25940, 22314, 50379, 6561, 6962, 8896,
    20058, 21974, 49363, 50398, 24241, 34285, 49730, 50413, 49462, 49648, 34640, 50423, 49699,
    50434, 50461, 50464, 19986, 49762, 49553, 50490, 49601, 49887, 50511, 50519, 50537, 49712,
    49530, 49793, 50548, 1721, 50575, 50580, 36420, 49862, 27407, 32113, 50601, 49916, 50609,
    50633, 50646, 50662, 50677, 50703, 50051, 50090, 50118, 50136, 50709, 50165, 50722, 50179,
    21381, 50736, 50753, 50772, 50792, 32452]
private theorem eq10 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -1, -3) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5495]
private theorem eq11 : m7 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -3, -1) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [22419, 17166, 46001, 49171, 18714, 17118, 5526, 50286, 49197, 17128, 49208, 25396, 22086,
    50811, 25414, 46215, 49243, 46127, 46075, 19437, 17309, 23737, 50824, 31466, 31312, 46394,
    50840, 324, 46159, 50856, 33909, 50879, 49636, 19477, 46180, 21602, 50889, 46323, 17956,
    22564, 50900, 1058, 50916, 49350, 17708, 50938, 50953, 23820, 50965, 49338, 50983, 51000,
    50434, 22314, 51017, 51025, 31614, 51051, 6561, 51056, 51078, 20058, 31343, 25608, 46458,
    47687, 47708, 51096, 46625, 51111, 49433, 31849, 51132, 46482, 46340, 49489, 46613, 51139,
    51158, 49574, 51168, 51187, 49699, 6386, 14077, 25940, 49530, 49793, 51209, 47775, 17667,
    47379, 49839, 51222, 47533, 51246, 36330, 18859, 32648, 49712, 20082, 49512, 51260, 51274,
    47299, 20124, 51285, 51303, 1468, 20157, 51318, 17815, 51338, 49820, 47838, 51352, 49594,
    35286, 47845, 49860, 51369, 51386, 51399, 51417, 51425, 51453, 51461, 17913, 2865, 51483,
    24774, 8896, 51499, 51508, 20983, 49979, 51523, 51543, 49631, 49648, 47154, 22449, 34007,
    49757, 51565, 7156, 47719, 50548, 51568, 51584, 51601, 51622, 51646, 51654, 35278, 51674,
    51685, 51702, 47884, 51719, 51736, 51752, 20799, 51760, 2745, 15829, 51776, 36212, 51793,
    51812, 51832, 51849, 22875, 51868, 51878, 18246, 51891, 51919, 51930, 51945, 50609, 49944,
    2246, 51959, 51981, 51985, 52012, 52031, 52037, 52055, 52070, 10483, 52085, 52098, 36923,
    18438, 52124, 52128, 52155, 52171, 52177, 52197, 52209, 50126, 50154, 48547, 50183, 21381,
    52228, 52253, 48802, 48816, 52268, 52284, 48902, 48963, 48987, 52297, 52315, 52323, 52351,
    52361, 52380, 52399, 52403, 50240, 52422, 52444, 50263, 52449]
private theorem eq12 : m6 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, -3, -3) (0, 1, 1) c12
  = m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [46028, 52470, 50302, 13558, 33936, 46105, 52492, 52499, 46128, 19613, 49259, 49462, 31085,
    31781, 33258, 49421, 52516, 17448, 49269, 46353, 6861, 52533, 33964, 34408, 52550, 47326,
    52571, 52581, 36305, 800, 46731, 49666, 50453, 52599, 47286, 52618, 52626, 52652, 52671,
    35845, 52674, 47913, 49890, 52688, 52706, 50229, 52735, 52750, 52758, 52768, 52799]
private theorem eq13 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [24147, 19387, 46028, 52470, 13558, 22293, 52499, 49259, 52492, 17240, 13755, 46105, 31085,
    49462, 5577, 18870, 52801, 52820, 24323, 52839, 52849, 52871, 52581, 17255, 5755, 52887,
    25790, 52904, 52918, 50564, 52652, 52671, 52941, 22373, 52948, 52966, 52988, 52758, 52995,
    33212]
private theorem eq14 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [19407, 19387, 13558, 50302, 21908, 17240, 52492, 17355, 19613, 46105, 31085, 6861, 52839,
    49687, 53014, 47326, 52571, 53036, 52581, 36305, 25790, 23995, 53055, 50461, 19986, 52599,
    47286, 52654, 49898, 53068, 22196, 53086, 52966, 52988, 52758, 52768]
private theorem eq15 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [24147, 46028, 19362, 52470, 33936, 13558, 52499, 49259, 52492, 5577, 13755, 33719, 18870,
    53102, 52801, 49421, 52820, 46128, 20480, 53109, 47326, 52849, 52581, 17255, 17448, 800,
    49269, 52904, 52918, 53127, 52618, 53151, 52626, 53158, 47913, 37124, 52735, 52799, 53175,
    33212]
private theorem eq16 : m12 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [22419, 17166, 46001, 49181, 50302, 13558, 19407, 49167, 46028, 49197, 25396, 17327, 22086,
    53192, 49283, 33936, 25414, 31466, 50356, 46105, 33717, 50824, 46232, 29715, 46215, 17309,
    22564, 33909, 19613, 17365, 46128, 17516, 46159, 50900, 22314, 34336, 33258, 52839, 49363,
    51051, 20058, 6861, 30847, 52533, 49687, 13995, 6561, 6116, 46430, 31357, 51078, 21946, 47154,
    31085, 50423, 53201, 25940, 24241, 46613, 31849, 19986, 47286, 49793, 53222, 49699, 46748,
    46340, 53244, 50434, 49530, 53256, 53265, 47370, 24457, 8896, 49648, 47687, 46482, 22449,
    50398, 34007, 53290, 49712, 51139, 49730, 53297, 50461, 53320, 47719, 49762, 50548, 47299,
    46848, 34900, 53337, 35278, 35286, 27407, 49601, 53350, 47533, 53371, 51158, 46680, 51132,
    51209, 51601, 47326, 7717, 47379, 35923, 20670, 53385, 35418, 20799, 49887, 53399, 51425,
    53412, 47582, 50519, 49952, 47668, 49631, 51000, 51285, 51568, 51303, 51584, 53438, 53441,
    49839, 53456, 36420, 47447, 49862, 53485, 51736, 51399, 53501, 53516, 53524, 15829, 51222,
    32147, 53538, 35525, 53559, 51793, 53575, 47924, 22875, 53590, 53610, 47556, 49898, 49916,
    48012, 48016, 49979, 53626, 50633, 22373, 53633, 53663, 53670, 53687, 48150, 50646, 53698,
    53717, 53737, 53750, 52037, 53761, 53782, 53799, 53810, 53837, 48333, 48347, 53845, 53862,
    53086, 10483, 53884, 48457, 53890, 50090, 53908, 50118, 50709, 48547, 53924, 50165, 48648,
    50722, 50179, 21381, 53946, 53963, 53969, 50753, 48987, 50229, 52399, 38457, 52758, 38491,
    32452, 49147, 53991]
private theorem eq17 : m6 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, -1, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [54003, 45985, 46034, 54021, 18735, 46242, 50307, 46333, 32520, 34640, 46649, 50350, 46127,
    49462, 50331, 46537, 46462, 50379, 1096, 54043, 46318, 54056, 46583, 14975, 47211, 50511,
    46394, 47178, 54079, 46625, 46669, 54081, 54096, 31296, 54122, 49757, 54134, 50601, 54149,
    50014, 48231, 50677, 48485, 50136, 48588, 54161, 50792]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [54003, 50286, 54021, 49208, 46242, 32520, 54180, 46323, 19459, 50840, 54204, 17118, 19387,
    23737, 54043, 49338, 50331, 46075, 46394, 46127, 49636, 25608, 1096, 54216, 54224, 49512,
    54240, 33964, 17355, 50889, 46458, 19651, 51111, 49489, 52571, 17956, 21602, 1058, 51056,
    54081, 49757, 20124, 35744, 47838, 49594, 51417, 54257, 51919, 22196, 51543, 54276, 48231,
    54291, 54309, 48485, 54326, 54339]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [54003, 45985, 46034, 54021, 49208, 46062, 50307, 19387, 54204, 17118, 50331, 46242, 32520,
    50889, 51111, 50350, 54360, 49489, 54224, 30129, 54240, 17708, 17355, 13805, 46462, 1058,
    54043, 34593, 54368, 46434, 31343, 1096, 442, 46669, 54081, 31296, 54134, 54384, 47838, 54400,
    50511, 54416, 54437, 54451, 50677, 54309, 48485, 48588, 54339, 54161, 54464, 54494]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45985, 46034, 17118, 5526, 49208, 46075, 49243, 23737, 46323, 49350, 46242, 50889, 49338,
    46176, 25608, 46935, 46127, 17956, 21602, 46394, 49489, 50490, 51246, 49636, 17708, 31343,
    46458, 1058, 46569, 49512, 49594, 800, 46537, 47182, 32648, 17749, 46625, 46669, 34609, 14975,
    49757, 47211, 47775, 1468, 17667, 49820, 47838, 47845, 47874, 47502, 49935, 36305, 51543,
    54507, 50014, 48231, 48476, 54309, 48485, 48588, 48608, 48785, 48802, 48816, 50240]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [2, 17166, 46003, 46028, 52470, 5526, 17128, 49197, 49283, 46162, 49230, 46127, 33751, 49243,
    52499, 49636, 127, 21929, 46128, 31466, 31313, 33936, 49253, 33905, 46159, 46199, 46176,
    46075, 19557, 19477, 50840, 50889, 46286, 22314, 49269, 54526, 52492, 50938, 54539, 46353,
    54545, 46394, 54574, 31614, 18887, 49338, 49350, 49317, 46323, 6561, 52516, 49433, 46613,
    49301, 49462, 51025, 49479, 49396, 21602, 17448, 47164, 49666, 54581, 25940, 49489, 49574,
    46931, 800, 46731, 51017, 50953, 6386, 54606, 54620, 46504, 49512, 54639, 49793, 22018, 54654,
    54666, 31653, 46625, 49712, 47250, 51274, 53109, 21946, 49648, 53102, 54679, 47182, 54701,
    22691, 51260, 49548, 54704, 47273, 47299, 35100, 54724, 47775, 54741, 54762, 47326, 52618,
    20157, 47429, 49860, 54771, 54788, 51868, 51959, 36330, 51168, 54815, 54079, 49699, 49757,
    54831, 54846, 51584, 54855, 54878, 51622, 54895, 49594, 20280, 51674, 47447, 54903, 47884,
    20799, 54914, 36204, 8039, 51793, 54936, 54959, 47502, 47515, 54962, 54980, 51483, 51930,
    47972, 47109, 54997, 55016, 55037, 8896, 20423, 49952, 55049, 55062, 55076, 51543, 35671,
    49631, 55099, 48121, 55116, 50014, 48150, 55134, 55138, 55154, 3493, 55172, 48252, 48257,
    55193, 48278, 55205, 55222, 55245, 48384, 50021, 55254, 55264, 48427, 55283, 36779, 36923,
    55310, 55320, 55331, 55350, 48516, 50118, 50154, 53930, 50165, 37124, 50183, 48836, 48878,
    55360, 48942]
private theorem eq22 : m6 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, -3, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat := [5495]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [13558, 18714, 55387, 19362, 49171, 22419, 25414, 55397, 22086, 55415, 17255, 50856, 55425,
    46215, 50900, 22564, 17118, 51000, 23737, 51056, 18870, 55454, 51187, 50916, 55466, 55484,
    55489, 47747, 51211, 51318, 51425, 50824, 17309, 324, 46340, 52801, 34007, 51111, 53127,
    55509, 55529, 55547, 53151, 55566, 55573, 51812, 47533, 18244, 55596, 47633, 2246, 52581,
    48105, 48130, 52037, 55610, 55626, 48547]
private theorem eq24 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [5495]
private theorem eq25 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [5495]
private theorem eq26 : m22 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [33661, 49167, 13558, 49181, 13614, 38771, 24165, 50356, 46232, 33717, 17273, 55633, 55650,
    55674, 46062, 46215, 55686, 46242, 55708, 17327, 55722, 46105, 13868, 33909, 38848, 55740,
    55757, 50307, 55765, 55789, 49462, 55799, 39115, 17522, 39260, 55816, 55837, 55848, 30755,
    34029, 55856, 39740, 49730, 46400, 39400, 55873, 22157, 25744, 55890, 50398, 34007, 55917,
    25795, 55921, 55940, 55960, 34285, 39131, 55971, 47178, 46318, 49687, 55988, 56008, 56022,
    47154, 34640, 34350, 46613, 46434, 21974, 31085, 47687, 56039, 34396, 56063, 17556, 56074,
    34203, 50379, 35010, 56094, 56097, 38920, 56126, 56142, 56159, 56175, 34446, 14209, 34746,
    5853, 34679, 51078, 38980, 54079, 56178, 56206, 56218, 56226, 53438, 40525, 56254, 56258,
    56285, 34925, 35866, 56288, 56311, 56322, 56339, 54122, 26250, 40359, 56354, 26270, 56376,
    35082, 56399, 32857, 56401, 56418, 56445, 8297, 56453, 47326, 41646, 1494, 56476, 56492,
    20182, 40996, 26444, 47370, 15710, 35368, 35923, 47046, 47070, 41135, 27407, 56508, 56527,
    41622, 56536, 56545, 40442, 56568, 47286, 50548, 56577, 15577, 56607, 40115, 56614, 46848,
    35744, 47802, 56624, 35763, 56649, 56656, 56687, 20619, 36366, 56700, 56709, 41699, 56733,
    56743, 36420, 41113, 56767, 47447, 56783, 41742, 56794, 56802, 35418, 49601, 20799, 56824,
    56842, 56860, 36073, 56872, 56892, 41444, 49890, 41955, 47096, 56906, 48016, 56913, 56935,
    56945, 36228, 35647, 56961, 3303, 36334, 54134, 56984, 46804, 56999, 57020, 32003, 57032,
    50575, 57045, 41087, 57064, 18171, 35936, 35964, 57077, 51736, 57097, 57111, 47471, 57130,
    30195, 57140, 36119, 57162, 41242, 57180, 8074, 57193, 57200, 41533, 57231, 57232, 47633,
    57260, 57276, 57289, 50633, 40946, 57302, 57317, 57335, 19135, 41824, 57354, 53538, 57364,
    57377, 57396, 40864, 57408, 47663, 26967, 2969, 57430, 53663, 57449, 42277, 57462, 57476,
    57489, 57516, 42373, 57534, 57544, 57565, 57576, 57586, 42422, 48177, 57607, 48195, 57626,
    57646, 57658, 57671, 57690, 50646, 57704, 57720, 57737, 57754, 48254, 57761, 57781, 57805,
    57808, 48312, 57825, 43180, 57855, 57862, 57872, 57903, 57911, 48375, 57921, 36619, 57946,
    57957, 57971, 43324, 57993, 36747, 48427, 58014, 43487, 58026, 36878, 48441, 48457, 48476,
    58045, 58050, 43636, 58069, 58088, 58107, 58116, 58137, 58159, 58168, 53890, 58180, 58193,
    58212, 58237, 43992, 58252, 48547, 48588, 58262, 58274, 58293, 58312, 58328, 58339, 58360,
    58381, 58399, 11637, 58413, 58426, 58443, 58449, 37378, 44302, 58478, 58493, 37398, 58505,
    58519, 48693, 44391, 37500, 58542, 58547, 58560, 53946, 58578, 37586, 58598, 58608, 58631,
    58640, 37747, 58664, 58672, 58692, 58707, 32371, 58723, 58742, 58766, 58768, 58785, 58805,
    58821, 58847, 58861, 58872, 58895, 50736, 58904, 58921, 58943, 58958, 38075, 58966, 38088,
    58985, 58992, 59011, 59028, 59041, 59058, 59082, 59096, 38233, 59114, 48999, 59125, 59149,
    59155, 12684, 59172, 59197, 59212, 59230, 45376, 59238, 16773, 59250, 59273, 59292, 59304,
    38400, 59323, 59334, 52758, 45476, 50792, 45639, 59349, 49043, 59371, 59380, 59403, 49065,
    59419, 59438, 59451, 59466, 59485, 59500, 45899, 59514, 59535, 13516]
private theorem eq27 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private noncomputable def c28 : List Nat := [5495]
private theorem eq28 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, 3, -1) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [54003, 45985, 50302, 38734, 54021, 46001, 19407, 33671, 30774, 18771, 25414, 54240, 29715,
    21946, 50350, 5713, 33830, 29765, 59549, 29743, 54204, 59552, 18735, 38795, 13805, 23959,
    59578, 59584, 59606, 33841, 50331, 31272, 38804, 39295, 39337, 49283, 46462, 31683, 39180,
    49396, 39433, 31357, 51111, 39627, 59622, 46482, 53222, 53244, 31296, 40285, 34498, 52839,
    1096, 54043, 34479, 49363, 54056, 59645, 24241, 59661, 49762, 20058, 38888, 49478, 59666,
    54096, 40040, 59687, 59697, 59723, 47737, 59734, 51209, 51303, 46979, 59744, 49839, 40011,
    7883, 59760, 59784, 35278, 35286, 59801, 49887, 59818, 41496, 59826, 42210, 36240, 49952,
    41596, 46300, 59844, 59860, 46748, 50461, 47299, 59886, 51285, 49553, 59890, 51568, 59918,
    53337, 23936, 59920, 59942, 20670, 59964, 59968, 59995, 46717, 8439, 60003, 27088, 47086,
    60029, 60038, 40748, 50601, 60061, 60070, 47582, 48012, 60082, 60100, 50519, 60112, 40934,
    60138, 54437, 53626, 60154, 60161, 42288, 42331, 60177, 60194, 60219, 42402, 60231, 43036,
    60245, 60256, 48333, 48352, 60282, 53884, 43589, 48506, 50051, 50090, 53908, 60298, 60316,
    44141, 60330, 60340, 60367, 60371, 45373, 60392, 60411, 49147]
private theorem eq29 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, 1, -3) (0, 1, 1) c29
  = m29 := by decide +kernel
private noncomputable def c30 : List Nat :=
  [44, 19386, 55386, 60419, 17166, 60444, 6659, 17072, 46669, 53290, 25648, 39198, 60458, 29701,
    54224, 60465, 46537, 60481, 478, 60509, 34212, 36036, 60521, 8896, 60536, 46256, 34638, 34356,
    60545, 46649, 60561, 60584, 50464, 60596, 15023, 54384, 35335, 36436, 60609, 60624, 60649,
    4642, 38546, 32452, 45850, 38609]
private theorem eq30 : m29 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 3, -5) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [19387, 49197, 60419, 22419, 17166, 22104, 60657, 53290, 46669, 17072, 53192, 17516, 17365,
    34377, 6561, 39198, 60677, 54368, 54224, 38822, 60701, 54360, 34593, 22449, 60509, 30129,
    60521, 33769, 39685, 38901, 50423, 14379, 49699, 6116, 39831, 60584, 54384, 60713, 60730,
    60747, 60609, 60755, 8896, 60536, 60776, 60784, 53799, 48347, 60809, 43969, 53924, 50165,
    60830, 60836, 38546, 32452]
private theorem eq31 : m29 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 1, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [32680, 19386, 60419, 17166, 22419, 23730, 22104, 60657, 53290, 17072, 60852, 17365, 29849,
    60867, 25648, 6561, 23633, 54368, 29701, 60458, 34212, 54360, 34593, 30129, 36036, 33769,
    13649, 60701, 19822, 14379, 22588, 478, 60561, 60895, 50464, 49507, 60898, 60747, 60609,
    60755, 8896, 60926, 60941, 60945, 60960, 32452]
private theorem eq32 : m29 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 3, -7) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [19386, 49197, 17166, 46127, 13689, 22104, 17200, 6659, 53290, 46669, 17072, 53192, 17516,
    17365, 34377, 6561, 39198, 46583, 60458, 18840, 40053, 33769, 38822, 39831, 46649, 14975,
    40067, 46256, 39685, 34638, 46537, 38901, 50423, 14379, 60584, 50464, 47211, 49793, 40326,
    60730, 36449, 41173, 60609, 27168, 53837, 48347, 60984, 43969, 50709, 4642, 50165, 38546,
    32452, 38609]
private theorem eq33 : m29 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 1, -5) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [54003, 17072, 50302, 5536, 32680, 19386, 60419, 19407, 54021, 60444, 25414, 33671, 17166,
    54240, 50350, 30772, 29715, 54204, 5677, 49283, 19459, 23730, 13805, 60852, 18735, 61004,
    61010, 61027, 29849, 61051, 61056, 34064, 38804, 60701, 61078, 61096, 14335, 19758, 31683,
    60458, 19979, 23959, 61104, 49396, 39337, 59584, 29858, 25648, 61124, 51111, 61145, 50537,
    46979, 50331, 61163, 34356, 46462, 49478, 1096, 49363, 60481, 59645, 61180, 61197, 15023,
    39958, 59744, 14252, 52839, 61202, 60674, 46748, 19864, 61216, 61240, 54096, 31296, 61249,
    50464, 49507, 59697, 61269, 59890, 35452, 60755, 61289, 8896, 59844, 61305, 61327, 34772,
    60545, 34243, 61331, 61350, 61368, 61388, 50461, 61400, 42089, 39918, 51209, 61423, 33452,
    61437, 61455, 27081, 35278, 59942, 41692, 59964, 61467, 61475, 59995, 36436, 27088, 61501,
    50601, 23068, 60609, 18199, 61515, 53524, 61520, 41496, 59826, 60082, 50519, 47120, 61538,
    61561, 54437, 61571, 60161, 61597, 60536, 60926, 61607, 60177, 61626, 60219, 61633, 61663,
    48333, 19220, 53862, 61669, 61695, 60649, 61711, 53884, 28217, 60960, 4272, 43958, 50090,
    60340, 61724, 61738, 61757]
private theorem eq34 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, 3, -3) (0, 1, 1) c34
  = m34 := by decide +kernel
private noncomputable def c35 : List Nat := [5495]
private theorem eq35 : m34 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 7, -5) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31489, 61764, 38734, 38795, 46001, 5693, 33830, 39433, 29701, 1058, 34498, 61788, 23529, 31272,
    38888, 34593, 478, 53244, 40040, 49762, 61798, 33258, 54360, 22588, 31357, 24241, 54368,
    51132, 47299, 60898, 59920, 20670, 40748, 61821, 42288, 61824, 60941, 60231, 60256, 48352,
    60945, 61855, 32452]
private theorem eq36 : m34 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 5, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [5495]
private theorem eq37 : m34 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 7, -7) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [44, 45985, 38734, 55386, 59552, 46001, 38795, 61857, 39433, 61878, 33830, 46537, 34498, 61890,
    38888, 20078, 478, 49820, 34479, 49762, 47299, 61913, 41770, 40748, 53626, 42288, 48352]
private theorem eq38 : m34 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 5, -5) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [44, 45985, 50277, 31241, 38726, 17072, 33667, 19386, 46001, 33830, 19476, 60444, 46256, 50350,
    18735, 32494, 46127, 60458, 6659, 46583, 34301, 46537, 34563, 61934, 46340, 39198, 46669,
    34498, 34609, 38888, 39180, 46353, 46649, 31511, 34735, 33979, 34144, 59624, 60561, 61217,
    34212, 33769, 46462, 46482, 47708, 34479, 653, 34449, 47086, 36464, 61950, 61962, 34638,
    34582, 38961, 39003, 39017, 46748, 59697, 40053, 61979, 46830, 61998, 51303, 46895, 40562,
    50580, 1850, 40630, 62001, 30933, 46979, 49820, 59758, 7883, 35282, 35335, 41692, 36449,
    40748, 50601, 62017, 42210, 60138, 62043, 31781, 39759, 54815, 38948, 50464, 42089, 47211,
    62053, 47245, 47719, 62067, 62086, 40067, 62105, 8982, 40478, 62122, 46875, 62131, 62154,
    40594, 40233, 26431, 46962, 41663, 49853, 40718, 62169, 61461, 61475, 36436, 9183, 35620,
    62189, 40934, 48278, 48333, 48347, 22245, 43242, 62194, 62222, 62237, 48401, 43388, 43404,
    62241, 62258, 62275, 43510, 36897, 43589, 48500, 4642, 48605, 37298, 62297, 44333, 37441,
    37545, 37564, 37583, 44489, 62314, 62325, 37637, 11883, 44614, 38162, 38203, 48987, 45273,
    62338, 38546, 62355, 62383, 49113, 45850, 49147, 38609]
private theorem eq39 : m27 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-4, 1, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private noncomputable def c40 : List Nat :=
  [24152, 55399, 50302, 55386, 33687, 33805, 59606, 34110, 30846, 50331, 62385, 59584, 34122,
    6159, 61890, 33751, 61010, 21580, 34716, 34377, 34063, 33991, 34319, 31296, 61423, 35279,
    62412, 61305, 62422, 31683, 1096, 34592, 34557, 26075, 60481, 61145, 53201, 49553, 50413,
    1770, 62432, 53337, 61913, 36305, 62461, 61597, 44141, 62470, 38214, 62494, 62505, 62526]
private theorem eq40 : m39 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 3, -1) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [38716, 50302, 21946, 19407, 38750, 59606, 46159, 62537, 29715, 62546, 38795, 59549, 22314,
    50331, 62571, 39577, 25414, 59552, 31683, 39433, 62385, 49363, 39300, 39831, 39685, 39295,
    39627, 40101, 20670, 27168, 31466, 38804, 59844, 1096, 38943, 26075, 46333, 14975, 50461,
    40040, 49762, 49553, 50413, 32045, 40263, 53337, 35278, 59920, 59942, 8439, 60029, 36240,
    42432, 42469, 48352, 3848, 53862, 50703, 48485, 50051, 62584, 60298, 44141, 62600, 44606,
    62610]
private theorem eq41 : m39 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 1, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [54003, 54021, 50302, 54240, 54204, 59549, 49283, 62556, 55386, 34110, 38795, 39433, 51111,
    62385, 61878, 5677, 49363, 60481, 34122, 17200, 61010, 59606, 62412, 39295, 31296, 15023,
    60070, 36036, 61597, 38804, 59844, 34716, 62627, 31683, 1096, 59645, 59886, 49553, 53337,
    59964, 61913, 60029, 60609, 60521, 36240, 60112, 54437, 62461, 62643, 48352, 3848, 53862,
    44141, 62666, 62494, 62505, 62512]
private theorem eq42 : m39 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 3, -3) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 20 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [24152, 55399, 55386, 38716, 46176, 33805, 38750, 38795, 21946, 39300, 30846, 62385, 46159,
    62537, 34122, 5677, 46162, 21580, 34716, 46469, 46333, 39295, 62673, 33991, 39587, 31296,
    27168, 39685, 34377, 34330, 34514, 52887, 62700, 34557, 60481, 61423, 40177, 35831, 35202,
    40263, 7897, 35279, 62711, 36240, 62461, 44110, 62723, 44141, 62749, 38214, 38380, 62505,
    62526]
private theorem eq43 : m39 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-8, 1, -1) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [5495]
private theorem eq44 : m0 ||| fastAccum 4845 maskTab 14 pool (0, 1, 3) (-2, -1, 1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,3,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,1,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,3,1) (0,1,1) R00.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,1,3) (0,1,1) R00.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done1 : Certified 17 19 dirs17 dirs19 (0,1,3) (-2,1,1) (0,1,1) R00.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-1,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-3,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-1,-3) (0,1,1) R00.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-3,-1) (0,1,1) R00.union m7 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,-1,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-5,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-7,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-5,-7) (0,1,1) R00.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-7,-5) (0,1,1) R00.union m12 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,-3,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-1,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-3,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-1,-7) (0,1,1) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-3,-5) (0,1,1) R00.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,-1,-3) (0,1,1) R00.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-5,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-7,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-5,-3) (0,1,1) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,-7,-1) (0,1,1) R00.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,-3,-1) (0,1,1) R00.union m6 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 17 19 dirs17 dirs19 (0,1,3) (-2,-1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done28 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,3,-1) (0,1,1) R00.union m27 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq28
    sp28
private theorem done30 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,3,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,1,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,3,-7) (0,1,1) R00.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,1,-5) (0,1,1) R00.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq33
    sp33
private theorem done29 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,1,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,7,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,5,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,7,-7) (0,1,1) R00.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,5,-5) (0,1,1) R00.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done34 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,3,-3) (0,1,1) R00.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done40 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,3,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,1,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,3,-3) (0,1,1) R00.union m39 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 19 dirs17 dirs19 (0,1,3) (-8,1,-1) (0,1,1) R00.union m39 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done39 : Certified 17 19 dirs17 dirs19 (0,1,3) (-4,1,-1) (0,1,1) R00.union m27 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq39 done40 done41
    done42 done43
private theorem done27 : Certified 17 19 dirs17 dirs19 (0,1,3) (-2,1,-1) (0,1,1) R00.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done34 done39
private theorem done44 : Certified 17 19 dirs17 dirs19 (0,1,3) (-2,-1,1) (0,1,1) R00.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done0 : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,0,0) (0,1,1) R00.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done44

theorem complete : Certified 17 19 dirs17 dirs19 (0,1,3) (-1,0,0) (0,1,1) R00.union 0 :=
  done0

end Sun273568.Quad.Geo1.R00.NegX
