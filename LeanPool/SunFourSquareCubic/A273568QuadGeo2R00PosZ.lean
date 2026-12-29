/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R00Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R00Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R00.PosZ
/-- Packed bitset 0 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask0 : Nat := sunMask% [
  "99ffff46c6ffffffff809fff00c2ffffffff0ac3ff4282ffffffff3882ff58a2ff1193ff8083ff8082ff88",
  "8eff1bb3ff54f6ffc4c6ff11ffff76d7ff33bfff9a9fff30f3ff1393ff18dbff5093ff10f3ff1893ff1093",
  "ff1f9ffff4d7ffb8b7ff1097ff53b3ff54f7fffffffff3f7ff46f6ffffffff00ffff88faff1ff3ff88f2ff",
  "66f2ff00f2ff19f3ff10g11/0f3ff80f2ff40f6ff93f7ff55f6fff4f6ff3ffffff6cfff368fff20dfff64c",
  "fff77dfff38cffff08fffaf9fff388fff388fff3g11/a09fff2f8fff3fbfff75ffff64cfff55f7ff6ff6ff",
  "00g10/00f2ff93f3ff09f2ff50f2ff22f2ff3af2ff10f2ff11f3ff0ff3ff80faff00f7fff7f3ff76f6ff44",
  "ffff11f7ff4fc6ff319fff019fff01a2ff13d3ff8fcaff4182ff8193ff1f8fff55c6ff1197fffffffff19f",
  "ff0196ff57f7ff57f7ff45c6ffbdffffeecfffeccfffaf9fffa8cafffb9bffa8caffe88affa8bfffbf8aff",
  "f88afff99bffffffffaa8affffffffbbbbfffcfeffeeceffffffff6edfff00bg10/09aff9bfbff2bf2fff0",
  "b2ff009fff989aff149afff19bff2fb3ffa092ff0096ff13b3ff76f6ff55d7ffb3f7ff47feff04ffffc2ff",
  "ff89faff33f3ff2af2ff4ff2ff00f2ffffffff34f2ff11f3ff11f3ffffffff88fefff3f3ff55f7ffdcfeff",
  "13f7ff56c6ff66ffff33bfff2082ff5fd7ff28c2ff40f2ff08f6ff1882ff91b3ff55d7ff0083ff8082ff00",
  "86fff3b3fff6f6ffdddfff91ffffc6c6ff808fff809fff8282ff9397ff99d3ffc08aff88baffba82ff9082",
  "fff5d7ffa383ff919bff8986fffff7fff4f6ffc4cfff51f7fff6d6ff5f8fff409fff008fff1393g14/0492",
  "ff3aaaff1083ff999bff00c3ffffc6ff1197ff13bbffdffeff45c6ffffffffe6e6ff22efff2fffffaaeaff",
  "33f3fffbf3ff62e2ffffffff3ae6ff32e2ff33f7ff22efffa2e2fff2e6ff33f3fffeffff66e6ff11f7ff46",
  "f6ff22afff089fffffffff13f3ff48c2ff60f2ffffffff1883ff30c2ff119fff159fff8082ff23a6ff57f7",
  "ff54f6ff44c6ff15f7ff46d6ff2fcfffff9ffff482ff1793ff0cc2ff75dfff2496ff1d93ff1482ff159bff",
  "ffffff848fff1cc6ff17bbff54f6ff75d7ff13f7ff67e7ff82ffff229fff12a6ff1397ff2ae6ff4286ff4f",
  "dfff9a9eff1686ff1397ff0287ff8b8effffc6ffffffff56f6ff56c6ff5ff7ffffffff4f8fff6fbfff4fc2",
  "ff7fbfff4fc2ffffffff4f92ffffffff5faaff5f93ff6f8fffcf82fffff6ff5fb7ff7ff6ff4fd6ff11ffff",
  "46g10/809fff119fff139fff39ffff62afff80dfff188fff108fff33bfff008fff808fffa2afff53bfff54",
  "ffff4ccg111/3ff7ff6fe6ff7fffff3fbfff2fafffffffff2fe2ff6fa2ffaff2ffffffff3ffbff3fbbff2f",
  "a3ffeff6ff6fe7ff3fb3ff7ff6ffffe6ff1ff7ff4fd6ff4fffff1f9fff0f92ff1ff3ff1ff3ff4ff2ff0fb2",
  "ff1ff2ffffffff9f93ff0f93ff9f9bff1f96ff1fb3ffffffff4fd6g218/11f7fffffffff98fff109fff519",
  "3ff33b3ff5cc6ff72a2ff1092fffcc6ff33f3ffd193ff1083ff908fffbfa6ff13b3fff6f6ffffffff"]

/-- Packed bitset 1 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask1 : Nat := sunMask% [
  "99ffff46c6ffffffff009fff00c2ffffffff0ac3ff4282ffffffff3882ff58a2ff1193ff0083ff8082ff88",
  "8eff1bb3ff54f6ff44c6ff11ffff76d7ff33bfff9a9fff30f3ff1393ff18dbff5093ff10f3ff1893ff1093",
  "ff1f9ffff4d7ffb8b7ff1097ff53b3ff54f7fffffffff3f7ff46f6ffffffff00ffff88faff1ff3ff08f2ff",
  "66f2ff00f2ff19f3ff10g11/0f3ff80f2ff40f6ff13f7ff55f6fff4f6ff3ffffff6cfff368fff20dfff64c",
  "fff77dfff38cffff08fff2f9fff388fff388fff3g11/a09fff2f8fff3fbfff75ffff64cfff55f7ff6ff6ff",
  "00g10/00f2ff13f3ff09f2ff50f2ff22f2ff3af2ff10f2ff11f3ff0ff3ff80faff00f7fff7f3ff76f6ff44",
  "ffff11f7ff4fc6ff319fff019fff01a2ff13d3ff8fcaff4182ff0193ff1f8fff55c6ff1197fffffffff19f",
  "ff0196ff57f7ff57f7ff45c6ffbdffffeecfffeccfffaf9fffa8cafffb9bffa8caffe88affa8bfffbf8aff",
  "f88afff99bffffffffaa8affffffffbbbbfffcfeffeeceffffffff66dfff00bg10/09aff9bfbff2bf2fff0",
  "b2ff009fff989aff149afff19bff2fb3ffa092ff0096ff13b3ff76f6ff55d7ff33f7ff47feff04ffff42ff",
  "ff89faff33f3ff2af2ff4ff2ff00f2ffffffff34f2ff11f3ff11f3ffffffff88fefff3f3ff55f7ffdcfeff",
  "13f7ff56c6ff66ffff33bfff2082ff57d7ff28c2ff40f2ff08f6ff1882ff11b3ff55d7ff0083ff8082ff00",
  "86fff3b3fff6f6ffdddfff91ffffc6c6ff808fff809fff8282ff9397ff99d3ffc08aff88baffba82ff9082",
  "fff5d7ffa383ff919bff8986fffff7fff4f6ffc4cfff51f7fff6d6ff5f8fff409fff008fff1393g14/0492",
  "ff3aaaff1083ff999bff00c3ffffc6ff1197ff13bbffdffeff45c6ffffffff66e6ff22efff2fffffaaeaff",
  "33f3fffbf3ff62e2ffffffff3ae6ff32e2ff33f7ff22efffa2e2fff2e6ff33f3fffeffff66e6ff11f7ff46",
  "f6ff22afff009fffffffff13f3ff48c2ff60f2ffffffff1883ff30c2ff119fff159fff8082ff23a6ff57f7",
  "ff54f6ff44c6ff15f7ff46d6ff2fcfffff9ffff482ff1793ff0cc2ff75dfff2496ff1d93ff1482ff159bff",
  "ffffff848fff1cc6ff17bbff54f6ff75d7ff13f7ff67e7ff02ffff229fff12a6ff1397ff2ae6ff4286ff4f",
  "dfff9a9eff1686ff1397ff0287ff8b8effffc6ffffffff56f6ff56c6ff5ff7ffffffff4f8fff6fbfff4fc2",
  "ff7fbfff4fc2ffffffff4f92ffffffff5faaff5f93ff6f8fffcf82fffff6ff5fb7ff7ff6ff4fd6ff11ffff",
  "46g10/009fff119fff139fff39ffff62afff00dfff188fff108fff33bfff008fff808fff22afff53bfff54",
  "ffff4ccg111/3ff7ff6fe6ff7fffff3fbfff2fafffffffff2fe2ff6fa2ff2ff2ffffffff3ffbff3fbbff2f",
  "a3ffeff6ff6fe7ff3fb3ff7ff6ffffe6ff1ff7ff4fd6ff4fffff1f9fff0f92ff1ff3ff1ff3ff4ff2ff0fb2",
  "ff1ff2ffffffff1f93ff0f93ff9f9bff1f96ff1fb3ffffffff4fd6g218/11f7fffffffff98fff109fff519",
  "3ff33b3ff5cc6ff72a2ff1092fffcc6ff33f3ff5193ff1083ff908fff3fa6ff13b3fff6f6ffffffff"]

/-- Packed bitset 2 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask2 : Nat := sunMask% [
  "ffffff66e6ffffffffe0bfffffcfffffffffefc3ffeecfffffffff7cf7ffffb7ffffffffea8bfff4f2ffe8",
  "9fffffb3fffcffffe4c7fffbffff77fffffbfffffbdffffbffff7fffff7bfffff3dfffffffff7bg18/dg10",
  "/3dg136/6efffffcfff66dffffecfffffdfff7acffff3bfffefdfff7affff7f9fff7g11/e7ffff6g17/76c",
  "ffffdfffffff6fffdg11/cfefff7ffff7ff7ff77g10/7ef3ff7ff6ff75f3ffeffbffedfaffe4f7fffff3ff",
  "fffeff64g118/eeffffeg12/afefffbg10/eafaffffbffffffefffffffffbfbg11/bg11/bfffffefffefef",
  "fffffff6effffebg11/7bg17/b2ff609ffffcg11/1dbffffffffeefafff8fefffbbffffffeff75dffffbff",
  "fff7ffffefffffebfffff9feffffffff6af2ff6ffafff0f2ffffffff7ff6ff75f7fffbfbg15/3f3fffdg17",
  "/eg11/3fffff5g11/afbfff4fbfff8fffff8fbfffffffff5fffffafffff4fbfff1fffff3fbfffffffffdff",
  "fffbfffff7ffffe9ffffe4fffff2g11/bffffe8ffffecfffffeg16/ebfffff5fffff9g11/cffffeffffffd",
  "fffffef6ffffffff60fffff0g23/dffff7efaff7ff7fff9fbffeafbfffff7fffffffff3fbffffffff65f6f",
  "fffffffe6f6fffbffff6ffffffaeefff7fffffbf3ffe2e2ffffffff7af6ff7feeff73ffffeaffffe6f2fff",
  "2f6fff3f3fffefffff6e7g14/efefffeedfffffffff77ffffefc6fff6f6ffffffff7ef7fffff6ff77g10/e",
  "6f6ff67f6fff7fffffefefff7d7fffdg10/eg12/7feff7fffff6df2ffffffff75g19/bffffffffe5fffffd",
  "fffff7fbg20/efffffebg11/afefffbdffffefefffbdfffefdffffbfffffffefffffffffadfffeffeffffd",
  "efffffffffefefffedg17/afffffbfffffcfff7fffff6fcg11/9g11/afff7fffffffag27/6fdg225/6ff6f",
  "fffffff7fbfffffafffffffff6ff6ff6fafffeff6ffffffff7fffff7fffffefafffeffeff6ff7g17/6g11/",
  "eg10/dfffffdg18/efffffefffffeg10/dfffffdg29/dg233/cg11/9fff7g13/a2ffff9afffff6ff7ff7ff",
  "ffd7ffff8bg11/6g11/effffffff"]

/-- Packed bitset 3 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask3 : Nat := sunMask% [
  "ffffff66g10/e0g34/7dg16/eag10/eeg17/5g10/77g46/7g30/7g148/eg24/7g11/bg10/7g11/e7ffff6g",
  "17/77fffffdg11/dg11/cg34/7g11/efffffedffffeeg16/7g119/eeffffeg12/eg77/eg10/6effffebg11",
  "/7g22/70g17/1g11/efffffeg16/75fffffbfffff7ffffeffffffbg22/6ffffff0g16/75fffffbg251/dff",
  "fffeg41/dffff7g17/eag28/65g11/7g23/7g11/7g10/7fffff7ffffff7g11/7fffff7g40/eeg10/77ffff",
  "eg30/7g16/67g52/7fffffeg11/7g65/efffffebg11/afffffbfffffeg17/bg17/affffeg24/eg346/7g17",
  "/efffff6g23/7g395/7g77/"]

/-- Packed bitset 4 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask4 : Nat := sunMask% [
  "g54/7dg17/bg11/bg11/dfffff5g10/77g22/7g12/7g10/7g30/7g149/6fffffeg11/efffff3g11/bg23/7",
  "g23/6fffffdg11/dg11/cfffff7g10/7g17/7g11/efffffedffffe6g16/7g119/eeffffeg12/afffffbg11",
  "/bg23/bg35/eg10/6effffebg11/7g22/7g18/1g10/effffffafffffbg10/75fffffbfffff7ffffeffffff",
  "bg22/6g23/75fffffbg23/dg17/eg11/3fffff5g11/efffff6g11/9g11/dfffffag17/3g11/dg11/7ffffe",
  "9ffffe4fffff2g16/e8ffffeg23/ebfffffdfffffbg11/cffffeffffffdfffffeg11/0g34/7g12/dfffffa",
  "g28/65g11/7g10/7g24/7g10/7fffff7ffffff7g17/7fffff7g28/efffffeeg10/77ffffeffffff6g10/7g",
  "36/7fffffefffff7g16/eg12/7ffff7fffffeg11/7g30/7g11/7g22/efffffeg12/eg47/effffeg18/efff",
  "ffeg40/eg293/6g11/7g17/efffff6fffffeg17/7g17/6g377/7g29/7g47/"]

/-- Packed bitset 5 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask5 : Nat := sunMask% [
  "f9g16/bfbg15/bffffffbbbffffffff39f3ff5df7fffffffff9b3fff1f3ffffffff3fb3ffd5f7ffd5f7fff",
  "9ffff76d7ff73bffffadfffffffff5bbfff5cdbff519fff52fbff5affffdf93fffffffff4d7fff8f7ff77f",
  "7ff73b3g20/7g11/55g10/3fffff9dffff77ffff9fffff1dffff15g17/7ffff77fffff7fffffdfffff5g17",
  "/6cffff4dg11/dffffccffff09g10/8g23/1g23/cdffffdg11/0g17/7fffffffbfff5fffff2f2fffaf2fff",
  "afag15/8fafff7f7g11/efffcfffffbffff6fe7ff33bfff13bfffffffff13ffffefeafff3abff83f3fffff",
  "fff57e7g15/3ffff67f6fffff7ff57f7ff67f6ffffffffeeffffeccfffafdg10/bdfffadcfffe8cag11/ef",
  "ff9cag14/eg18/cfeffeefeffffffffeedfffc8g16/dg12/ebaffeaffff98fafffc9g15/a9ffffeefeffbb",
  "bbffffffffdddffffbffff67ffff7fffffc2g10/3fffffaefbff4ff3ff22f3ffffffff36fbffffffff37f3",
  "ffffffffeeg10/55f7fffffffffbfffff6f7fff6fffff3g17/cfafff6f2fffaf6fff8fffff1f3fffffffff",
  "0f3fff0f2fff6f6fffff3fff7f6fffdfffffdfffff7d7ffa2ffffc09fffffffff93ffff9ddfffc09effcef",
  "fffbeffff98f6ffffffffa3f7ff99ffffeff6fffff7fff4ffffc4dffffdfffffef7ff5fffff40g11/3g16/",
  "9effff3afafff0f3fffffffff0f3fffff6ffffffff3ffbffdffeff45f6g11/7ff3fffff3g26/bffffffff3",
  "ff7ff3ff3ffffffffbfffffbff3fffff7ff3ff3g15/9ffff77ffff33bfff59dg15/5ddbff75f7ffffffff1",
  "ff3ff35d3ffffffff559fffb3f3ff77f7fffffffff5ffffd5d7fffdffffeedfff2fcg15/179fff0cfaffff",
  "ffff37f7ff1df3ff54c6g14/c4fffffeffff37bbff76g16/efffffcfffffeg11/dfdfffffeeffdfdfffcff",
  "fffdffeg14/cfcfffcffeg17/eg22/afff7fbfffffffff7fbfff4fceffffffff4ff2ffffffff5fbeffffff",
  "ff7f8fffcffag10/b7ff7ff6ff4fd6g224/6fe7ff7fffff3fbg15/2ffaff6fafffaff2ffffffff3ffbffff",
  "ffff2fa3ffeff6ff6ff7ffffffff7ff6fffff7ffffffff6fd7ff4fffff1fdg21/4ffafffffaffbffbg14/0",
  "f93ff9ffbffffffff3fb3ffffffff4ff6g232/8g15/3g13/a2fffff2ffffffff3ff3ffffffff1f8bff9fff",
  "fffff6ff7ff3fffff6ffffffff"]

/-- Packed bitset 6 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask6 : Nat := sunMask% [
  "g43/bg10/7dg17/9fffff3g17/dfffff5fffffbffff77g11/bg10/7g12/3g10/7bg17/7fffffbfffff7g14",
  "9/6g17/efffff3g11/ag23/7g23/efffffdg11/dg17/7g11/7g11/eg29/7g136/eeffffedg17/bffffedff",
  "fff9g34/eg18/cffffeeg10/eeffffebg34/eg29/ebfffffefffffbg11/dfffffbfffff7g10/ebg16/eeff",
  "ffeg30/7g23/dg17/eg11/3g17/efffff6g11/8g17/0fffff0fffff7g17/dfffffdfffff7fffffbfffff0g",
  "23/0g11/eg17/3fffff9g17/cfffff4fffffdfffffeg10/70g34/7ag17/0g28/75g22/7g35/7fffff7g90/",
  "7g10/7fffff7g12/7fffff7g23/7fffffdg10/eg17/7fffffecg10/7fffff7dg22/e4fffffefffff7fffff",
  "eg22/eg35/eg29/eg65/eg41/eg251/6g11/7g17/efffff6fffffeg35/6g29/6g11/7g23/6g59/6g251/7g",
  "29/7g47/"]

/-- Packed bitset 7 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask7 : Nat := sunMask% [
  "g18/bg17/bffffffbfbffffffff39ffff5df7fffffffff9fffff3f3g14/ddffffd5f7g33/bfffffdfbffff",
  "fffffbfbfffbfffffff3fffffffffdfffff9f7fffff7fffbf3g20/7g11/5dg16/9dg10/bfffffddfffffdg",
  "22/7g36/7cffff6dg11/dffffecfffff9g10/ag47/edffffdg11/5g17/7fffffffbfffffffff2f2fffafff",
  "ffbfag21/7f7g21/bffffefffffbbffffdg11/9bfffffffafffffffffbg10/dg18/bffffeffeg14/effeff",
  "ffffffefffffefefffag12/bffffafefffebfag11/efffbeag14/eg23/eg11/eedfffc9g16/dg12/ebaffe",
  "g12/cdg15/abffffeefefffbbbffffffffdddffffbffffe7g10/c7g16/aefbffffffffaaf7g20/b7g22/dg",
  "12/bg11/7fffff7g17/cfafffefafffff6fffffffff1f3fffffffff8fffff4f7fff6f6fffff3fffffffffd",
  "fffffdg17/4g11/3g11/8fffffefffffefffffag11/3fffff9g17/dfffff4fffffdfffffef7ffdfffff55g",
  "28/9effff7afag15/0fffffff7g11/bffffffffddg13/7ffbfffff3g35/3ff7ff3ff3ffffffffbg14/7fff",
  "ff3g15/bffff77ffffbbbfffdfdg33/5ff7ff37g10/d79fffb3f7g20/d7d7fffdffffefdg39/37ffff5df7",
  "ff55c6g14/c7g11/7g28/cg17/dfdfffffeeffffdfffcfffffdffeg14/cfcfffcg43/efffffbg11/bfffcf",
  "eeffffffffeff6ffffffffdg17/cffbg10/b7ffffffffdff6g224/6fe7ffffffff3fbg21/efbfffaff6fff",
  "fffff3g11/bfafffffffff6ff7g17/7ffffffff7fdfffdfffff5fdg21/dffefffffeg22/dfffdg14/7ffff",
  "ffff7ff6g232/8g15/3g13/bffffffaffffffff3ff3ffffffffbfbfff9ffffffff6fffffbg14/"]

/-- Packed bitset 8 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask8 : Nat := sunMask% [
  "8ff8966f7ec28f24891f319f1f31b00f20a27ff2af2f22a13f31930ff0844f64c00f7f8f0f20a48f30962f",
  "2f902f2ff44f64c00f21affdb11fd5f7df95311f9db99f9f317f97f31fdf331fd5f55fb5311f9df1ff9531",
  "ff9f3f9f9533bf95711f97719fbd3f1f9fb9df95f1780fa0f6ff76f2af22fd1f71f15fb9ff2f26f04f22f2",
  "0ff0feafaaf10f20f00f20f00f2ff8ff28f08f30f62f22ff2f2fff8fa8ff2f24f20aa2164f7656c6677f57",
  "7f533f31320660f2422f124222322320530a2ff6f6665ffffff20230fa8bb997222012af6f120f215207f0",
  "3f0fa00fffffffc0200fffffff1f313f04f04f7333bf11b11f232f2f2e222f88a88f0f2f0fffffff80301f",
  "113f1fffffffffeaff0724200fa0f66f76c28f20091f31191f31300f280f4f620a0f200f2f20830f30044f",
  "64404f6f000f24208f31146f2f013f7f500f281c4f64624ce0064f7f6ffffffbddb993ff333204b002442f",
  "420624032726138c20020422022f2f0205206a8cf89g12/20f2002f5f02fccedfeccfffecfefffffffffdf",
  "fdfccceffccceffeeefffeefeffdccedfcccedfdffeffcecedffeefffccceg14/ccdedf028e0064476428f",
  "204951ff111fbf3001202060662ffffff0a1202118280000a1020f2f035133708f301d99bf91202ff10f20",
  "0g114/809e006457e42a3f2391131115f313001200f51220f01f000a1f0010d66000524044f6f40092028c",
  "9b89d8ba881a12f001f20000720210fa0f7cf7643ff240d1f331ffffff10f20014f2f830f20012f25450f2",
  "0810f2f1dcf6f4f0f20298fb89d1f3001ffaf010f20011f20208ab00ffffff28f3409113f1d9fb9b200304",
  "040f212f0b0406130c10830008030001f3f0104f020f0383404300064ff0f0ff004f574613dff17777f53b",
  "1f919317bf17ff93ffffff5717b17757d5131f911b979137b7b313f7f11317931f179153ff915f57f5f3ff",
  "93935793418a00654774f91280ffffff11f3130102f0f50228ffffff1313131182000502000ff2f00f0242",
  "09f3114d46f62302f02ff200ffffff0f8e00ffffff3f17399f17191ff7130f06002f26222f06008f9fc81f",
  "f751ff8f880ff6f00f8f020ff701ffffff1f06f02ff6f80f56032aaa016e47642a06209b13113ff3f30a0f",
  "000e0220faaaaa4e7664ffffff0f1f000af2f04ec6560a1b01ffffff0a82f02af2000af202g108/008f006",
  "447e4a88a88ffffff11f333888afc44022220022402134056c65cf88ff822faf288cf8a0803114c0210020",
  "7f000f2000052060f8af06f47667f03409ff3511fff534f03f0ff1a602f0a500ff24affffff0f4248fff2f",
  "01f93d31f13514f42420f02f14ff6444fd242188a20764f6478f22091133155f777ffffff9caaaf380a201",
  "21264fcfba8988ba810f2f0900222191331520f201202f054fff41052a2008a07e457e628020f91335311f",
  "3930002f3555f77b88e8a1313f311b31344cec601f2ff226662ffffff40020a02f2f200f202f0520280fff",
  "8f44ff4ffffffb11fff51fff344cff4444ff5200ff1ca9ff8ffffff880ff040ffff400ff208fff1400ff00",
  "20ff00ffff00f5ff2f28a0064cf64f88200d5d75511f753f0820804a228208200139311188f0013931f82f",
  "2f032aa2a088701e2b22f22aaf200f24f00d20a"]

/-- Packed bitset 9 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask9 : Nat := sunMask% [
  "ff0964f76c28f20891f319f1f31b00f20a27ff2af2f22a13f31910ff0844f64c00f3f8f0f20a08f30940f2",
  "f902f2ff44f64c00f21affdb11fd5775f95311f9db99f9f313f95f11fdf331fd5f55fb5311f9df1ff9531f",
  "f9f3f1f95333f95311f95311fb53f1f9fb99f95f1300fa0f6ff76f2af22f91f31f11f31ff2f22f04f22f20",
  "ff0faafaaf10f20f00f20f00f2ff0ff20f08f30f62f22ff2f2fff8fa8ff0f20f20aa0164f7656c6657f577",
  "f531f31320220f2422f120222322320130a2ff6f6665ffffff20230fa8bb9970220122f2f120f211207f03",
  "f0fa00fffffff80200fffffff1f313f00f00f73333f11311f232f2f2a222f88a88f0f2f0fffffff80301f1",
  "13f1fffffffffaaff0520200fa0f64f76428f20091f31111f31300f200f4f22020f200f2f20010f30044f6",
  "4400f2f000f20208f31140f2f013f3f100f20144f64620ca0064f7f6ffffffb9db993ff3332043002442f0",
  "20420032522130c20020422020f2f0205202a8cf89g12/20f2002f5f02fccedfeccfffecfedffffffffdff",
  "dfccceffccceffeeefffeefeffdccedfcccedfdffeffcccedffeefffccceg14/ccdedf008a0064476428f2",
  "00911ff111f3f3001202040222ffffff02120211820000021000f2f011133308f301d99bf91202ff10f200",
  "g114/009a006457642a3f2391131111f313001200f51220f01f00021f0010922000120044f6f4001202889",
  "b89d89a881212f001f20000520210fa0f74f7643ff20091f311ffffff10f20014f2f030f20012f21010f20",
  "010f2f154f6f4f0f20298fb8951f3001ff2f010f20011f202008b00ffffff28f3009113f199fb9b0003000",
  "40f212f030002130010830000030001f3f0100f020f0303400300020ff0f0ff004f5746139ff17757f53b1",
  "79193179f13ff93ffffff1717b17757d51317911397913337b313f7f11317931f179153ff915f57f5f3ff9",
  "3135793018a00654774f91200ffffff11f3130102f0f50220ffffff1313131182000102000ff2f00f02020",
  "9f3114546f60302f00ff200ffffff0f8e00ffffff3f17119f17111ff7130f06002f26222f06008f9f881ff",
  "711ff8f880ff6f00f0f020ff701ffffff1f06f00ff6f00f56030a8a016e47642a02009b13113ff3f30a0f0",
  "00e0220faaaaa4e5664ffffff0f1f000af2f04e46560a1301ffffff0a02f00af2000af202g108/008f0064",
  "4764a88a88ffffff11f313888af804022220022002130054c654f88ff822f2f2888f8a0803114002100203",
  "f000f2000052020f8af06f47663f03409ff3511fff530f03f0ff12602f02500ff242ffffff0f0240fff2f0",
  "1f13531f13514f02420f02f14ff6440f5242108a2074476438f22091133155f777ffffff9c8aaf30022012",
  "1220f8fba8988ba810f2f0100222191331500f201202f054fff4105222008a0364576628020f91131311f3",
  "130002f3555f77b88a8a1313f311931344464601f2ff222222ffffff40020202f2f200f202f0520200fff0",
  "f44ff4ffffff911fff11fff3444ff4444ff5200ff18a9ff8ffffff000ff000ffff000ff208fff1400ff002",
  "0ff00ffff00f5ff2f08a0064cf64f88200d5d75511f313f08200048220208200139311108f0011931f00f2",
  "f032a22208830162b22f22a2f200f20f00d202"]

/-- Packed bitset 10 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask10 : Nat := sunMask% [
  "f9ffdb77f7fd39f3db9ffb5ff7ff5ff3fffbfffffffbfbfbffffff39ff595df7fdfffffff1fffbfbf37b77",
  "f7ff33f3ffd5f7fd55f7ffffdf53ffdffffbff73ffdbdff9fb57fbff71ffffffffdffdfbf351fbdf5fffd3",
  "5ff9fff9fdd77ffbf773fff77ffbf3f3fffffffddffffbff7f7g11/d5ffff15ffdff3ff7fffffffbbfffff",
  "bffff19ff5f91ffdf33ffffdfffffbfff7f77ff7ff3fffffdfffff7ff7ff9ae73fffffffceef7f5fffffbf",
  "bdbffffdfffffffffbefbfafadff8ag16/0af4ffbfffbf7fe6g14/cffcff9fe77fffffffcf3f7fffffffff",
  "bdfffff57fffffff9ffdff2f2f6faf276f9fafff0f2fefffffffaf37ff7f7g11/efff4f65ef9feff6ff7ff",
  "39f3ffd5ffff91fffff3g10/aafbfff2f2fff8f3ff44f7ff14f6fffffffffaf3ff66f6fff3f7fff4f6fff4",
  "f6g111/dceffeecfffecfefffffffffdffdfdg12/eefffffffffdccedfcccfdffffeffcfcffffeffffeeg1",
  "6/dddfdffb9f5fe7cfefb9f35f959fff99fbff939f5g13/baf35fbfa3ef808b5fb0f3ffb7b37ffafbeg14/",
  "7f76g117/9e77efdfedafff679f9f5f9fff579fbf55ffffffff9ffe9fffcc9fd6f5aff66ffff7fdaff766a",
  "fffeffffefeffffffcfff4cdfff46f9fedf7ef7f47ff7c7d5fbffffffff13ffd9fffffffcfedcfff6d458f",
  "2cff0f2ffdef6fcfff3c6bag10/3ffaf3dffeccddffdeffbf7g13/bfbbfffffbfb3fff77ffffffafabfe7f",
  "f7ffbfbbfa2fa37f3ffffbbfef72fffffffff77e2ffff2g13/bdff77ffff53b9ff39fdg25/ddffffff1f97",
  "d13fbff73bfffb5f97d3bff7f37g19/d7d7fdae7367c7f4ff9aebffffff9dfb73g18/17fff31d937105826",
  "41ff2f8cfc766afff73fffefef7e2f26ff67cg10/dfffffffffdg15/dfdfdfffffffffdfdddfffccg12/df",
  "fffccfdfceefffeg13/effefffffeeffbaf5bffffff7fceff9fbb5f3ffffb1b9f59fffffffbeafb5ff66df",
  "fffff1f9f4d5ff6fd5fd75fbffbeffffffffba6fb7ff65d7ff66g219/cef3efe7f6fff7ff9fff5f9fff53g",
  "12/af8bd89ff24affffff8ffa4cfff6f89f93d3ffffffeff76fffffffcff6ccffd7f6ff8f737fcfe47ff27",
  "39fdb7f5ffff7g12/bf8af89ffa64fffbeg13/9fa362bff37fffffee3fa2f25ffffc7ff6e6g113/bf6fff6",
  "fffffff7bffff3fff7f7fff7ffffffbfbffffafffaffffffaabffff2ffffe2bfffaafff3e6fffeabbffbg1",
  "1/6ff8f53feffeffc8f43fdff7ffdff53ffdf79fffffffc8fd8ffff51fc8f70ffff5ffefff9febffaffff6",
  "bfeff6ffeaffafeff4fffffff"]

/-- Packed bitset 11 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask11 : Nat := sunMask% [
  "g18/dg77/dg19/dg11/dg30/bg10/dbg29/bg10/dg155/bg11/bg102/afffffefffffbg41/effffffffeg3",
  "8/bfffffbffffffffeg23/eg20/eg116/efdfffeg17/dg26/effffdg21/eg17/dfdfffffffffefeg21/bg1",
  "7/bffbg20/bg151/dg11/9g23/bg120/afffffbg26/bffbffdfffffdg23/bg11/bg41/bg47/bf9fff9g37/",
  "bfffbg17/bg25/dfffffffffeg41/9fffffffbbffeg17/bg14/bffeg41/dfdg15/dg47/eg29/9fbfffffff",
  "ffbg17/dg11/bg11/dfdfffbg13/bg237/efefffffffffbg23/efbfffbffeffffffffbffbffffffffbfbff",
  "fffffffeg31/dfffffffff9g26/afffffefffffbg14/9fbfffbffbffffffffbfbbg11/eg232/cg17/dg23/",
  "eg51/"]

/-- Packed bitset 12 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask12 : Nat := sunMask% [
  "g18/dg46/dg30/dffffdg11/bg11/bg33/bg11/bg19/bg134/affbg38/befbfffedfffbg19/cffffffbfff",
  "feg17/cg52/efffffafffffbg42/dfffffffeg35/effbfffffbfffffbg26/eg20/eg116/efcfffeg43/eff",
  "fffcfffffffffcfcfffffffffeg17/dfdfffffbfdfefcfefbfffdfff9g27/bffbdfffefefffcfffffffffb",
  "g151/dffdffffffdg29/dfffccg10/eg24/effffffcfffecg17/effffeg40/aeffffbg12/eg16/effdfffe",
  "edg23/bg40/affefffffffffbg16/eeffffeg24/bfffff9g87/dg49/9fffffffbbfffffbg48/dfffffffff",
  "dg37/ccg56/bffbg16/dg22/bfbg26/dfdg23/ddg227/befeffeffffff9fffdg19/efbffabffeeafffffff",
  "ffbecffffff9fbfdfffffffefffeg18/effffffffdfecfffffb9g26/afaffffeffffbg14/9fbfeffffbfff",
  "fffeeg15/efeg180/eg11/efffffeg19/efdbffffffffcffbg38/effag23/bffffefffeffeffffcfffffff"]

/-- Packed bitset 13 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask13 : Nat := sunMask% [
  "f9g16/bffffff7g17/bfbffffffff39ffff5df7fffffffff1fffffbf3g14/ddffff77g17/bg11/9fbg21/b",
  "fbfffbfffffff3fffffffffdfffffff7fffff7fffbf3g15/bffff7g11/d5ffff55g23/bffffd9fffff1g16",
  "/bffffff7fffff3fffffdfffff7fffff9g11/deffff5fffffbg29/aag16/0ag28/efffffdfefffffffffdg",
  "29/dfffff2f2fffafffffbfafff0f2g15/7f7g11/efffef6fff9feff6ff7ff39fffff5ffff91g16/abfbff",
  "f3fbffffffff45f7ff9g12/bffff67f6fffbf7fff7f7fff7f6g116/eedfffedg11/dg17/eg17/cdffffffe",
  "g14/eeg23/bffffe7cffffdffffd7bfff9ffbg20/baf7ffbfa3ffbfabffb0f3ffb7bg24/7g119/effffdg5",
  "4/6fffff7g17/eg21/dfefffef7ff7fffffd5g34/7afafff1f3ffdefeg20/3ffag32/bffffffffbg23/7ff",
  "bfffff3ff3ff3fffffbg14/7ff7g18/bffff7fffffbb9fff9fdg33/9f9fff3fbfff3fffffdf9ffffff7g23",
  "/7fffdffffefcg18/bg20/17ffff1d93ff45c7ff9ffbffffffffeg12/7fbff7g55/dfffdg17/dfffffcfdf",
  "ffeg17/effefffffeg16/efff9fbfffbg26/6ffffffff9fbfffdff7ffdfdfffbffbg10/b6fffff6fffff6g",
  "221/effefe7ffffffffbfffffbg17/afffffbff6ffffffffbffffffffeffbfbfffffffffeff7ffffffffef",
  "f6fffff7ffffffff7fdfff7fffffdfdfff5g20/efffffeg38/7ff7ffffffff7ff6g232/8g29/dg11/cg17/",
  "bg17/bg15/"]

/-- Packed bitset 14 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask14 : Nat := sunMask% [
  "fffffb7ff7ffffffffbffbg23/bg17/7g19/bfff7g14/7g223/ag11/eef7fffffffffbfbg15/eg10/ag19/",
  "4ffffffbfffe6g17/eg29/dg22/6fffffe7g10/6g11/7fffff7g17/67fffffff6ff7ff7ff3g26/affbffff",
  "f2g11/7ff7ff7g11/3fffff6fffff7g11/6g116/efffffeffeg12/dg27/dfdfffdffffffeffcfdffffffff",
  "feg29/efefefbff75fffbfffdg23/bff75fffa7efffdfdffff7ffbfbf7fffffeg17/7g229/7ff7f67ff7e7",
  "fffbg35/2effff7ffdffefeffffeg16/effdffffeffffffffbg17/bbfffffbfbg21/7ffffbffbfff7g23/7",
  "7g31/bffffb9g64/bg26/bg24/bg20/9fffffff9bffffdfffdfffffdfdg18/bg28/dg37/dcg17/cffdffff",
  "fffeg22/eefffaffbffffffffeeffffbbg23/afffff6g10/dffffffefdffdg17/a6fffffffdfff6g220/ef",
  "f3efe7f6fff7ff9fff5fdfff53g12/afffff9ff65afffffffffecffff6fc9fbfdfffffffeff76g16/7feff",
  "eff77fefe67ff2f39fdb7f5ffff7g12/bffaff9ffa7ffffbeg15/af6ffff37fffffeg13/7ff6eeg218/aff",
  "3ffffffffaffbffff7fffff5bg23/bff8f70ffffdfffffffffbffffffffbffff6fffafffffff6fffffff"]

/-- Packed bitset 15 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask15 : Nat := sunMask% [
  "ffffff7ff7fd7ff7fddff7fdg24/5ff7ddfffffffff7fdg18/7ff7ff7fffffdff7dd5ff7fffffff3ffffff",
  "fffbfbfffffffffbf7g21/3g11/7g19/3fffffffff3f7g11/7g108/bfbff3ffffffff7f77ff7ff5fffbdg1",
  "3/afaafbg16/6fffffff2f3f4fffbffb7f6e6f7ffffd6ffe55ffffcg29/5g15/bfffffb2ffffe27fffdg18",
  "/3fffff3g11/efffff65fdfffff6ff7ee6ff243fff777fffbf3g12/affafffff2fbfff34ffff646ffffff1",
  "fff5ffff3736ff2f21ff7fffff2c7fff6f6g114/efcfffeffeg12/dg15/effffffeffffcfdfffcefffffff",
  "fcfcfffffefffefeg23/bffffff7effff75fffbg29/175fffa6efff5e5fffffffff3f7g15/2ffffff67g12",
  "1/efdfecffffffdf7f555fff57g18/5f7f44fff7f7fff666ffffff4fdf4fffffeffffefe5ffff44ff6647f",
  "7ff79fffff7ff7e67ff767fffbfbg18/bffffbffff77fff26ffff7g12/6g10/3f3fffef79ff276dfffffff",
  "bff7g14/13f1fffbfbg14/bbffff57ffffdffaff47f6ffffffff5g11/e7f6ff6ff0fffff4ff57f69ffffbf",
  "ffffdbfffd99g64/bg11/dffffdfffffdfdfffffff77g14/dffb7g19/9f337fff93ffff777fffffffdf5f7",
  "ffff37fff77ffff73ffbff3g10/bg11/bffffffffbffffdbg14/afffffbfc8g20/afcfffffebffffffffae",
  "fffffefefffeeg222/7efcfecefcecdg24/efeeff5f57f5ffc6dcg12/cfffcfff6f7f6f6676ffffff6ff6f",
  "45ff64f9fbff3ef4ff6ff1fcf9fff59dfff53g12/afaffa9fff4ag11/cffffff9fbfdfffffffef6f629f2f",
  "f1ffffffdfdff6dffff77f4ff47ff2f19f53f15ffff7g12/bfaafafffffffffbf9g14/afffff33ff7f6ff2",
  "g12/7f56f6bfbff7ffffff3fa26fffb3f37ffff3g12/bfaffaffffffffb773ffeef6ffffff7fef7fffffff",
  "7fe26f7ff2g11/666bffffbfffff7g17/7g12/bg10/bg11/7g17/7effff7affff3fffff7fffff7g108/"]

/-- Packed bitset 16 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask16 : Nat := sunMask% [
  "g17/ddg29/dffffdg11/dg30/dffffdg11/bg21/bg23/bg31/bg134/bffbg21/bdg16/afbg28/cfffbffbf",
  "ffeeg10/eddffffcg29/dg22/ag10/dg36/effffffdg11/effffeeg10/bg17/bfffffag12/eg16/bfffffe",
  "g11/beffffeg116/efcg42/eg10/cfffffffffcfcg35/bfffffffefffffdfffbg31/dfffffffffdg29/eg1",
  "31/dffdffffffdfffffdfffdg19/dfffccg33/efeffffffcfffecg22/eg59/eg16/efffffefeg26/dfffff",
  "fbfbg15/bg16/cg11/dg17/eg33/9g81/dfffffdg25/dffbg20/9g23/dg23/bffbg60/cg23/cg22/eg230/",
  "efcfecffcecdg24/efffffdffffdg18/cfffcfffffffeffefeffffffeffffcdffedffffffbefcffeffffff",
  "9fffdfdfffdbg12/efbffa9fffcag18/dfbfdfffffffefffeeg12/dffffeg15/efd9fffffdg20/afag26/b",
  "fffffbbfffffffeg15/efeg192/efffffeg125/"]

/-- Packed bitset 17 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask17 : Nat := sunMask% [
  "ffffff7ff7g38/5ff7dg10/7g20/7g11/dff7fffff7g29/bf7g21/3g11/7g19/3fffffffff7g13/7g110/b",
  "g17/7ffffffbg19/bg26/7fdfffbffbff7g13/d5g34/dg21/b3g10/dg24/7g18/dg10/7g17/bf3g21/bfbg",
  "18/dffffffff3fbfff7g11/3f7fff7f7g116/dg53/dfffffffffdfdg35/bg17/bg29/17dg21/3g17/7ffff",
  "ff7g233/7g79/7fffff7fffff7g26/7ffffffbg17/bffff7g12/7f7ffffffff7g12/7ffff7ffffffff5ff7",
  "7f7g18/bg81/dfffffdfffffffff77g14/dffbg20/9f33g11/7ffffffffdg13/77fffff7ffbff3g10/bg26",
  "/bg20/bfdg21/bfdg295/5f57f5g18/dfffdfff7fff7f77ffffffff7ff7f55ff7dfffbfffff5ff7g12/dff",
  "fd3g17/b9fffdg19/dfbfdg15/7ff7ffffffdffff7g18/bf7fffdg20/bfbg32/3bff7ffff7g12/7f57f7g1",
  "19/7g17/7g23/bg11/7g17/7fffff7g11/7fffff7g108/"]

/-- Packed bitset 18 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask18 : Nat := sunMask% [
  "ffffff7g41/7g53/7g10/7g57/7g19/7fffffffff7g124/bg11/7ff7ff7ffffffbdg16/ag18/efffffffff",
  "7fcfffbffbff7eeg17/cg29/dg22/6ffffeaffffdg18/7fffff7g17/6dfffffffeff7effff6eg25/affbff",
  "fff2fffff7effff7efffffffdffffffff3fffff6fffff7ffffffeffff6g116/effffffffeg12/dg22/eg10",
  "/deffffffffcfdfffffffffeg33/effff7dfffbg30/7dfffa7efffdfdfffffffff3g17/2g231/9fffff7ff",
  "7fffff7e7fffbg20/bg14/2eg17/eg16/effdffff6g11/7g14/1bfffffbg17/bfffff7fffffffeffc7g10/",
  "7g12/7f6g14/57f6bg15/df9g89/dg26/bg20/9fffffffbbg14/dfdg18/bg66/ccg20/efcfffffeg22/eeg",
  "325/9ffff7ef6ff6ffffdf9fffffdfffd3g12/afffff9fffcag11/cffffff9fbfdfffffffefffeeg14/dff",
  "6dffff77f6ff6fff6ff9f5bff5ffff7g12/bffag11/bfbg20/b3ffff7ff7g12/7ff6f6g324/"]

/-- Packed bitset 19 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask19 : Nat := sunMask% [
  "ffffff7g41/7g53/7g32/bg23/bg11/7g19/3fffffffff7g124/bg17/7ff7fffbg36/eg15/bffbff6feg69",
  "/b7g10/dg18/3fffff3g17/7dfdffffffff7g11/7fffffbg14/bffbfffff3g12/eg16/3fffff3ffbff7fff",
  "fffcffff7g138/dg33/dg21/eg43/bg29/57dg39/2g252/bfbg71/7fffff6g26/77fffffbg17/bffff7g12",
  "/7f7g21/7ffff7ff7fffff5ff77f7bg17/bg81/dfffffffdg23/dffbg20/9ffbg41/bg16/bg20/bffffdbg",
  "22/eag28/ebffffffffaffffffffeg270/5f57f5g26/6fffff67feffffff6fffff5ff7df9fbfffff7ff7g1",
  "2/dfffd3g12/afffff9fffceg30/efefeeg12/dfdff6dfffff7f7ff7ffffffbf73ffdg17/bffbg34/3ffff",
  "ffffbg12/7f57f6g20/bbfbg41/6g21/3ef7ff3g12/e6g216/"]

/-- Packed bitset 20 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask20 : Nat := sunMask% [
  "ffffff67fffb91ff5900fff9f0ff4d4dff4f9dffdff0ff59ffffff00fffd50ff494fffcdf8ffd982ff59aa",
  "ffebe6ff6f8cffcd00ff69dbffff77fff3dfff5151fffd71ff5151ff53fdffd951ff535ffff973fff355ff",
  "51fffffff9ffd9f1ff5177ff73f3ff7fddffddffffff88ffef2fff638ffff118ffc928ff411fff538cffcb",
  "08ff4508fff9c8fff9f8fff9ffffff88ffe9aaff632aff63aeffefaeffef08ff69aaffef6fff6fc5ff4f44",
  "ff4fa0ff4f09ff4f9cffcf00ff4fffffff00ffff10ff5f0fffcf88ffcf80ff4f22ffffe6ff6ffeffcf00ff",
  "efcffffff6fff3c1fff15ffff9f0fff1c1fff3eefffb62fff340fffbc6fff150fff9ffffffcfffffc1fff1",
  "62fff3eaffffcffffd4ffff1fcffef26ff6f89ffcf00ff4f66ff4f11ff4f8fffcf11ff5f00g10/10ff4ff0",
  "ffcfffffff80fffff2ff6faaff6f9cffef20ff6f88ffffe6ffeb81ffc980ffcfa0ffc981ffdb8cffc9c0ff",
  "cf95fff9ccfffdd1ffedf2ffeb8ffff980ffc9ffffffa2ffefacffcd80ffe999ffff26ff63c1ff41ffffff",
  "24ff4105ffc3ffffff00ff4310fff9ffffff10ff4110ffc188ffc9a1ff4532ff63a2ff6f8dffcd11ff71a8",
  "ffeff6ff6bc5ff5502ff49g12/8cffc900fff120fff9affff1ffff6300ffc399ffd980ffc12aff63bfff7f",
  "8cffdd88ffe998ffff36ff63d5ff4111ff5d30ff5199ffcb9cffe914ff4110fff910fff198ffd95cffc1fa",
  "ffeb90ff4132fff3f2ff6fffffef19ff618cffefa6ff6381ff4101ff6f20ff4f41ff43afffeb40ff41ccff",
  "fd66ffff10ff4100ffc1aaffeb98ffcdbbfffbf6ff6ffcffcd00ff61dcffef2eff7fffffff00ff4f2fff4f",
  "45ff4fccffcf19ff5f34ffff02g10/88ffcf88ffcfc2ff4fb3ff7faaffeffcffcf11ff7f8cffef6effe795",
  "ff792ffffb24ff6145ff678cffe984ff6544fff914ffff1dff7104ffe18cffe986ff61a6ff63a6ff6g11/6",
  "38affef26ff6b8bffc942ff69eafffb03ff438effc9f2ff41fffff94ffff312fff1ffffff8affd982ff41e",
  "affeba2ff6f8effdd83ff6388ffef26ff6f81ffc1ffffff60ff4f21ff438cffcfffffff01fff944fff510f",
  "f418afff988fff9c0ff4322ff63a2ff6faeffef4cff65ffffff76ff67c5ff67ffffff64ff47fdffcfccffc",
  "f55ff574fffff44fff754ff4744fff7ccffefc4ff4766ff67f7ffffccffcff4ff6788ffeffffffff3ff638",
  "0ff49e4ff45a3ff63ccffcda8ffc980fff9f9fff190fff180ffc1b8ffc9ccffcffffffff6ff6f8cffcddff",
  "f65g216/8fffef2fff6b8fff4f0fff4d2fff4f8fffcf8fffcf0fff498ffff92fffff9fffd90fffc99fffc9",
  "ffffff2fff6bffffff8fffcd8fff69cfffef6fff67ffffff5fff4f6fff454fff47ffffff4ffff5cffffdef",
  "ffff7fff6f4fffc5cfffddcfffdfffff67efff6fcfffcd6fffe7g108/88ffff26ffff81fff110fffb64fff",
  "5c9ffff8cfff988fff910fff9ffffff10fff100fff1ccfffd80fff123fff3a2ffffacfffd54fff5afffeg1",
  "3/2fff49ffffff2fff43effffd2fff436ffffd2ffff13fff416ffff1afffc9afff552fff6befff6fafffed",
  "ffff6f"]

/-- Packed bitset 21 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask21 : Nat := sunMask% [
  "ffffff67fffb91ff5900fff9f0ff4d45ff4f9dffdff0ff59ffffff00fffd50ff494fffcdf8ffd982ff59aa",
  "ffebe6ff6f8cffcd00ff69dbffff77fff3dfff5151fffd71ff5151ff53fdffd951ff535ffff973fff355ff",
  "51fffffff9ffd9f1ff5177ff73f3ff7fddffddffffff88ffef2fff638ffff118ffc928ff411fff538cffcb",
  "08ff4508fff9c8fff9f8fff9ffffff88ffe9aaff632aff63aeffefaeffef08ff69aaffef6fff6fc5ff4f44",
  "ff4f20ff4f01ff4f9cffcf00ff4fffffff00ffff10ff5f0fffcf88ffcf80ff4f22ffffe6ff6ffeffcf00ff",
  "efcffffff6fff3c1fff15ffff9f0fff141fff3eefffb62fff340fffb46fff150fff9ffffffcfffffc1fff1",
  "62fff3eaffffcffffd4ffff1fcffef26ff6f89ffcf00ff4f66ff4f11ff4f8fffcf11ff5f00g10/10ff4ff0",
  "ffcfffffff80fffff2ff6fa2ff6f9cffef20ff6f88ffffe6ffeb81ffc980ffcfa0ffc981ffdb8cffc9c0ff",
  "cf95fff9c4fffdd1ffedf2ffeb8ffff980ffc9ffffffa2ffefacffcd80ffe999ffff26ff63c1ff41ffffff",
  "24ff4105ffc3ffffff00ff4310fff9ffffff10ff4110ffc188ffc9a1ff4532ff63a2ff6f8dffcd11ff71a8",
  "ffeff6ff6bc5ff5502ff49g12/8cffc900fff120fff92ffff1ffff6300ffc399ffd980ffc122ff63bfff7f",
  "8cffdd88ffe998ffff36ff63d5ff4111ff5d30ff5199ffcb9cffe914ff4110fff910fff198ffd954ffc1fa",
  "ffeb90ff4132fff3f2ff6fffffef11ff618cffef26ff6381ff4101ff6f20ff4f41ff43afffeb40ff41ccff",
  "fd66ffff10ff4100ffc1aaffeb98ffcdbbfffbf6ff6ffcffcd00ff61dcffef26ff7fffffff00ff4f2fff4f",
  "45ff4fccffcf11ff5f34ffff02g10/88ffcf88ffcfc2ff4f33ff7faaffeffcffcf11ff7f8cffef66ffe795",
  "ff792ffffb24ff6145ff678cffe904ff6544fff914ffff15ff7104ffe18cffe986ff6126ff63a6ff6g11/6",
  "38affef26ff6b8bffc942ff69eafffb03ff438effc9f2ff41fffff94ffff312fff1ffffff8affd982ff41e",
  "affeba2ff6f8effdd03ff6388ffef26ff6f81ffc1ffffff60ff4f21ff438cffcfffffff01fff944fff510f",
  "f418afff988fff9c0ff4322ff63a2ff6faeffef4cff65ffffff76ff67c5ff67ffffff64ff47fdffcfccffc",
  "f55ff574fffff44fff754ff4744fff7ccffefc4ff4766ff67f7ffffccffcff4ff6788ffeffffffff3ff638",
  "0ff49e4ff45a3ff63ccffcda8ffc980fff9f1fff190fff180ffc1b8ffc9ccffcffffffff6ff6f8cffcddff",
  "f65g216/8fffef2fff6b8fff4f0fff4d2fff4f8fffcf8fffcf0fff490ffff92fffff9fffd90fffc99fffc9",
  "ffffff2fff6bffffff8fffcd0fff69cfffef6fff67ffffff5fff4f6fff454fff47ffffff4ffff5cffffdef",
  "ffff7fff6f4fffc5cfffddcfffdfffff67efff6fcfffcd6fffe7g108/88ffff26ffff81fff110fffb64fff",
  "5c9ffff8cfff988fff910fff9ffffff10fff100fff1ccfffd80fff123fff3a2ffffacfffd54fff5afffeg1",
  "3/2fff49ffffff2fff43effffd2fff436ffffd2ffff13fff416ffff1afffc9afff552fff6befff6fafffed",
  "ffff6f"]

/-- Packed bitset 22 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask22 : Nat := sunMask% [
  "ffffff67fffff3ffff60fff9ffff4dg13/efffdffffff7dffff77ff5ffffffff8ffdbffffffeafffbffff7",
  "ffdfffdf1ff7fffffff77ffffffff7ffffffd75ff5ffffffffdfffff5ff7fffffff7fffffffffdffffffff",
  "dffdffffffff7ff7fffff7fffffdg116/bffffffff6fe7ffcfffffffeeffffefffeffefffff3ff7fffffff",
  "fbffff7bff5f7fffdfeaffcfefff6f62ffffffff7fffffcf72ffeffffffff6fff7e5ffff7ffffbfcfffde5",
  "fff3fffffbf7fff366fffbfffff37eg10/efffffeffff9e6fff3g12/6g114/dffffeeffffedg11/cfffbed",
  "ffffeffffffdfffffdfffbfdg15/bg31/cfffbffffff66ff67e3ffefffffff77fff37fffc3g11/370fffdf",
  "ffffff2ff4f75ffd1g10/ed72ffe3f3ffffffffcd71fff9fbfffff7ff6fe7ff5ffbg23/0ffff60g14/ef75",
  "ffdff9ffdfefffef6aff6ffffffffcffdffffffffdfffffefffff7ffff73ffff71fffffdg11/4ffff72fff",
  "f79fffffaffff7dg16/7ffffff3g11/9g11/7fffff1ffdff1fffff2ffdff5ffdffffffffafffffcg11/2ff",
  "dff5fffffag11/bg11/cffdff8fffffdfffffeg11/0ff4f6fff5f65ff4ffffffff9ff7f7dffff7g12/dffd",
  "feaffefefff6ffffffffbfffffcffcg13/7ffffffdffff7ffffbfdfffbf7ff7ffdfffbf5ff7fffffff7dff",
  "ff7fff7ff5fffbg10/7ff7fffbf7ff7g11/7bfbg16/eag10/6bff4feffffffeff7fffffff7fffff7ag14/d",
  "g20/effdffbg16/e7ffeffffffff6ff6f7fff63eeg10/77fffb7ffff776ff6fffffffeeffffffff6ffeffe",
  "bf7ff7ffeffff6eff6fffffff76ff6fe5ff6fffffff74ff47fdffcffefffff5ff776ffffffdffff76ff4f7",
  "5ffffecffffefff77f6ffe7f7fffffcffcff4ff6g17/6fffff59ffff45ffffffeg10/9g11/3g10/d1ffffe",
  "befffeg11/7g11/6g227/7fffff7fffff7fffff7g18/bfffffbg17/bfffffbg11/bg24/6fff6fffffff7ff",
  "f6f6ffff56fff6g12/5effffdffffff7fff7f7ffff5efffffefffffffff6g13/6fffeg240/9ffffff6ffff",
  "3eg10/3fffffdfffff5g11/5eg10/56ffffbg18/"]

/-- Packed bitset 23 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask23 : Nat := sunMask% [
  "ffffff67g10/e0g23/eg10/7dfffff7g11/8g10/eag17/7g10/77g35/7g10/7g30/7g131/bg41/3g11/bff",
  "ff7bffff7g11/efffffeg17/77g17/dg11/eg22/7g11/7eg10/eg11/eeg16/6g119/eeffffeg90/eg10/66",
  "ffffebg34/70g16/75g17/ag16/77fffffbfffff7ffffeffffffbg46/75g16/6ag239/dfffffeg11/0ffff",
  "6g24/dffff7g12/dffffeag40/7ffffffdg17/7fffffdfffff5g10/7dffff7ffffff5g17/7g40/eg11/7ff",
  "fffeg101/7fffffeeg10/77g23/eg28/6eg11/effffeg12/eg11/eg23/eg11/effffeg24/eg40/eg419/6f",
  "ffff7g17/eg23/eg359/"]

/-- Packed bitset 24 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask24 : Nat := sunMask% [
  "ffffff67g10/eg24/eg10/7dffff7g12/8g10/eag11/dfffff5g10/77g17/dg11/dfffff5g10/7g18/dg11",
  "/7g131/bg22/eg12/efffff3g11/bffff7bffff7g11/efffffeg17/76g17/dg11/cfffff7g11/7fffff6g1",
  "1/eg23/6g136/eeffffeg12/eg10/eg66/eg16/ebg53/dg17/afffffbg11/dfffffbfffff7ffffeg36/0g1",
  "7/5fffffbg10/6ag29/eg10/7fffff71g17/4ffff72ffff79fffffbffff7dg16/7ffffff3g11/dg11/7fff",
  "ff9g11/6fffff7g11/afffffcg17/5fffffbg11/bg11/cg11/dfffffeg16/6g24/dffff7g12/dffffeag17",
  "/bg22/7g36/7g10/7fffff7ffffff7g17/7fffff7g34/eg11/7fffffeffffffeg10/7ffffffeg35/eg22/e",
  "g12/6ffff7fffffeeg10/77ffff7g30/efffff7fffffeg17/effffeg12/eg22/eg24/effffeg18/efffffe",
  "g40/eg41/eg359/6g11/7fffff6fffff7g17/eg23/eg29/6g251/7g77/"]

/-- Packed bitset 25 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask25 : Nat := sunMask% [
  "ffffff77fffb91ff5f75fffff7ff5dffffffbg17/31ffff59g17/3fff9bbfffbffffffddffdd77ff7fffff",
  "ff77ffffffff7fffffff71ff535bfff3fdfffbffffff5ffffb73fff37g18/9ff5377ff7ff3ff7g14/dffff",
  "6fffe7ffffff1cffcffcffd57fff578cg10/8cfffdccfffdfcg16/aeffe76eff6faeffefffffef6eff6ffb",
  "g11/5ff4ff4ff4ffaffffffffdffeg17/0fffff1ff5g14/5ff5ff3ffffffff7ffffffffeffeg14/1g11/0f",
  "ff9f3fff3fffffbfffffff2fffbf6fff3f8g23/3fffbg24/efffff8bffff9fffffeeffff9bffffcg11/aag",
  "11/eg16/8afffffafffffbfffffeffffeefffff9ffffe6ffeba5ffffa4ffdfa8fff9a3ffdbadfffdffffff",
  "f5fffbecfffdf1ffeff2ffebffffffbfffc9g12/ecffcdeeffeff9g10/c9ffcffffffffdffdddg17/dffff",
  "dfffffff8ffcff9ffcdffffffabffefbaffefbaffefcfffcdfffffffbfffff7ffefc5ff5f97g17/cg10/20",
  "ffffafffffffff6ff0ffcffffffff0ffcf2aff6fbfff7fcfffdffffffffbfffffeffebd7ffff37ffff30ff",
  "799bfffb9cg10/30fff954ffff99ffff5cffefffffff91ff6f32fffbf2ffffffffef7fff6ffdfffff6ffef",
  "f1fffff5ff6ff6ff4ff3ff5g14/cfffff6fffff0ff4ff0ffcffffffff8ffcffbfffffeff6fffffcff6ff6f",
  "fdffff6eg10/44ffcf2fffcf57ffdfcg11/34ffffeg11/ceffcfffffffc6ffdfffffffaaffefffffff77g1",
  "0/7fffffbfff7f3fffffbffffbffff77bffffbffffff7fffff3fffff3fff7f3ffff3g22/7g14/bffff77ff",
  "fb8bffcfceffefffffff03ff5f8efff9g12/4ffff332g16/a2ff63ffffffe6ffffceffddf7fffff9ffffee",
  "ffff8fffcfffffffeaffefabffdbg12/a9fffbccfffddcffcfaafff9ffffffcaffcbbaffebfag10/eeffeg",
  "11/efcfffeg11/dg19/cfffffcfffffdfffcfdg11/cfffcg13/cfffcfffffeg23/4fffff45ffffffcg22/1",
  "9fffff8fffd1ffffffcfffcg11/6fefffcfffff6g223/6fffebdfffdfffff5f2fff5g19/8ffffb2fffff9f",
  "ffdf0fffc9g12/2fff6fffffffcfffcdg12/6fffe7ffffff5fff4f6ffff54fff5g13/cffffdefffff7fff6",
  "f4fffc5ffffffcfffdfffffefefff6fffffff6fffeg235/2fff4fffffff2fff73effffdffffffeffffdfff",
  "ff53fff5feffff1ffffffafff7d2fff6befff6fffffedffffff"]

/-- Packed bitset 26 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask26 : Nat := sunMask% [
  "ffffff77g10/7g35/7dffff7dg23/bg11/dfffff7g10/77g17/9ffff7bfffffdg16/7bffff7g23/77fffff",
  "3g125/bg11/7g11/eg11/eg17/bg47/eg17/5g11/cfffff7g17/6g11/eg23/7g131/dffffeeffffedg11/c",
  "g10/eg12/dg11/dfffffeg35/eg16/ebg11/dg35/cfffff9g17/afffffbg17/bfffff7ffffe5g34/e0g17/",
  "0g16/eag23/bfffffefffff7g11/0g23/0fffffdfffff9fffffcg17/2fffff3g23/7fffff1g11/6fffff7g",
  "17/cg11/0fffff0g17/bg17/efffffdfffffeg16/7fffff77g16/7dg17/eg23/bg34/7g35/7fffff7g48/b",
  "g10/ebffffeg11/73ffffeg17/7fffff72g29/7fffffefffff7g16/eg12/eg35/efffffeg10/effffffeg3",
  "4/eg35/eg29/eg65/eg41/eg251/6g17/6g23/eg35/6g29/6g11/7fffff6fffff7g17/eg53/6g251/7g29/",
  "7g47/"]

/-- Packed bitset 27 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask27 : Nat := sunMask% [
  "ffffff77fffbffffff7ffffff7ff5dffffffbg17/39ffff5dg17/3fffbbbfffbfffffffdffdd77ff7fffff",
  "ff7fffffffff7fffffff7dff5f5ffff7fdg10/5fffff7ffff77g18/dff577g24/dffff7g12/dg14/5f9dg1",
  "0/bfffffddfffffdg16/bfffff7fff7g13/7fff7ffbg11/5fffff4ff4g11/dffeg17/ag23/dff5g20/effe",
  "g14/5g15/9f7fff3fffffbfffffff6fffbfefff3g25/7fffbg24/efffffbbffffdg11/9bg16/abg29/bg22",
  "/eg18/dfffffdffdffffffffbffdffdg23/9ffeffbg14/cg14/dffcfffffeg13/c9g11/dffdfdg17/dg12/",
  "cffcff9g10/abffefbaffefbbg17/bfffff7ffefe5ff5f97g28/aaffffbfffffffffeff0g16/bbg14/dfff",
  "fffffbg11/7fffff7fffff1g11/cg11/2g11/9fffffcg11/5fffff2fffffbg17/dg20/6ff7ff5ff3ff5g14",
  "/efffffefffff2ffeff1g11/8ffcffbg14/cff6ff6ffdffff7eg10/55ffefffffff57ffdg13/3eg16/deg2",
  "2/bg29/bfff7f3g10/bffff77bffffbg12/3fffff3fffff3ffff3g37/bffff7ffffbabffefceg40/3eg16/",
  "aaff63g13/eg11/dffffeeffffafffeg31/bffffbddfffddcffefbefff9ffffffceffffbeffebg28/efcff",
  "feg31/cfffffdg11/dg11/cfffcg17/cfffffeg23/5ffffffdffffffcg22/19fffffdffffdffffffcfffcg",
  "17/dfffff6g223/effffbg10/7fbfff7g19/affffbbfffffbg10/bg12/efff6g11/eg13/6fffe7ffffff5f",
  "ff6f7ffffdg18/cffffdg12/dffff5ffffffcfffffffffeg13/6fffeg235/7fff6fffffff3fff77fffffdg",
  "11/dfffff73fffdg13/bfffffbfff6g11/edffffff"]

/-- Packed bitset 28 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask28 : Nat := sunMask% [
  "f3fb7373fff3b3fb7377ff7f77fff733ff7333ff73fbfbffffffff73ff7ff7fff737fb73bfff7f33fb7333",
  "fb7bg12/33ff73420073626fefc10043c4864e400246422f424000d2cfcccfdb99dbffffff5191f340604a",
  "440f4f4004424f40fa40004g13/00f05f6636efc000cff4104f50004ff2046f00014f98c8cf9888cf41004",
  "f0188cf00424f020f6f22226f32626f00814f8cafef260f4ff0005ffffffff44447f44f4cf888d8fedcccf",
  "020f2f8c8cffffffff30040f180c0fffffff00f4ff11151f0424efff57ffffffff88fc840845562a6efc0f",
  "f4544a04c42c444428f4440f066ccc8cffaafee63ee665199dd40f0c4ffffff6fa66640c0fe40a84f458f6",
  "fe4804410f05f6ff6ef80f04f75f55f40f0ff02f44ff4f64f8af9dfb8f8ef45f44f01f0cf1ff14f00ff4f0",
  "0f04ff4f24ff1f15ff4ff4f64f44fff88dbfbbefaf9f8fbfd88cafbaafafb8ccff98cfef9e8cff999dbf98",
  "8caf988eaf9dccaf99fcff9f8caf9e8faf9b9dffd8fcbf998ee0191ff6637efc010ff8c98cff4544f4e54f",
  "f00504ff8d8cf9898cf41124f2190cff0504f001fef22326f00584f22326f04ff4f649f4f80f05fe326efa",
  "0104f842a4fc0004f821f4f80004fffffffb88ccfcf024f9191dff0404fb32f6f808f4f88404f80004f8f0",
  "f5fb800cf1000796227ea80066b0500f8f000f8fa04480000488ac8cf9888c845c4fc1391d9004049222f6",
  "f00024a00404e08004f850f48b1115dg108/0400716226e2880141054048ffffff06466000404888cfdf9a",
  "8ff841204f0180cfcaecc8400f4f000850ffffff80004f84ff40b99fd90f0071ffffff8f8aef1f13f94f00",
  "604f44640f00608fc8ef9f98e8cf9ce80f80ef0f40f10f0f6fff11f10fc06a4f1f6f8f0f60ffffff280051",
  "6a2ee28800418cc8c8fffffffa1440080f4088c8cffffffff901480988cf0f42400f0f4f0a0040ffffff4f",
  "004f4c0f402b6f628c8ffbeeafee8d89e98c89f8eeabeaae8de8ffffff8ec9ff9cfde8cd89f88f89e88cc9",
  "e88c8fefcecded9cc9eafcc9ffafafeaac89ff0100d5ffffff8000c10630c84f20d00284f04020c0b9d9df",
  "988fc84102cf0fc1c08040f2080fcf0100c02f62eaf000ff060ff22000c2f400516226f38100f18c88c940",
  "0041021445f0104188caefbaaaebf100410180e1c45455140f4f8cf8c900504b00f24f444f5574f44d101f",
  "fff22ff2ffffff351ff9408ff022aff2222ff3a8cfffd8fff8ffffff018fff204ff020ffff110ff00f4ffa",
  "0f0fff040ff0200ff000e0517267ea88c8cd8ccfc8d15171aaeefa00cf4088c9cf98cacc41f040ffffff44",
  "466608ff4f226373f0404a00404f044f4f205040810451e626f2f315df842648c1045093f555ffffffaaee",
  "ef988cc8e1044f898cc8904440800f4f9115d180454aa22fff840f40a404f00f0f516f66e2ffffff0f524f",
  "4f0a50ff06582f0fc08fcaff9f8acfef02c08f8ac88fcbc9ff0f4f0f12422f424b2f226f0f8f402f424200",
  "00f16227e2a63a630402c8402440224440113f5188cccfffffff5111510188c01151f3444f5ff11ff10060",
  "4a00004f040fe0230840g108/4580556726e2ffffff27266ef555550704400500f0cfcfcf9d88c84504600",
  "580d8276a63050f4f0f00f805404f45004f050f41ffffff"]

/-- Packed bitset 29 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask29 : Nat := sunMask% [
  "f3fb7373fff3b3fb7377ff7f77fff733ff7333ff73fbfbffffffff73fb7f77fff733fb733fff7f33fb7333",
  "fb7bg12/33ff73400053622fefc1004344004a400042420f42400052cfcccfd999dbffffff5191f3404042",
  "400f4f4000424f40fa40004g13/00f05f6236ef80004ff4104f40004ff2044f00014f98c8cf9888cf41004",
  "f0180cf00404f000f4f22226f32626f00014f8c8fcf200f4ff0005ffffffff44445f44f4cf888d8fedcccf",
  "000f0f8c8cffffffff10040f180c0fffffff00f4ff11151f0404afff15ffffffff88fc840805562a6efc0f",
  "f4544804c408044428f4440f044c8c8cffaafee63a2665191d540f044ffffff6fa26640c0fe40804f458f4",
  "f60804400f05f6ff6ef80f04f55f55f40f0ff02f44ff4f44f88f9df98f8cf45f44f01f0cf1ff14f00ff4f0",
  "0f04ff0f04ff1f15ff4ff4f64f44fff88dbfbbefaf9f8fbfd88cafbaafafb8ccff988faf9c8cff999dbf98",
  "8caf988caf9d8caf99fcff9f8caf9c8faf999dffd8fcbf998ca0111ff6237ef8010ff8c98cff4544f4654f",
  "f00104ff8d8cf9898cf41104f0190cff0504f001f4f22326f00504f22326f04ff4f201f4f80f05fe326ef8",
  "0104f84004fc0004f821f4f80004fffffff9888cfcf004f9191dff0404fb32f6f800f4f80404f80004f8f0",
  "f5fb0004f0000596227ea8000490500f8f000f8f2044800004888c8cf9888c84544fc1191d9004049222f6",
  "f00004800404a00004f050f48311159g108/0000516226e2800141050048ffffff02044000004088cfdf98",
  "8ff841004f0180cf88c8c8000f4f000050ffffff00004f04ff40b99fd90f0071ffffff8f88ef1f11f94f00",
  "604f44640f00608fc8ef9f98e8cf98e80f80ef0f40f10f0f6fff11710f406a0f1f6f0f0f60ffffff080051",
  "6a26e28800418c88c8fffffffa1440080f4088c8cffffffff901400980cf0f40400f0f4f080040ffffff0f",
  "004f0c0f402b2f628c8ff9eeafea8d89e98c89f8eeabea8e8de8ffffff8cc9ff9cf9e8cd89f88f89e88cc9",
  "e88c8fefcccded9cc9eafc89ffafafeaac89ff0100d1ffffff8000c10410c84f00d00204f00000c099d9df",
  "988fc84100cf0f81c00040f0000fcf0100c02f62eaf000ff040ff02000c0f000516226f38100f18c88c940",
  "0041021441f0104188c8cfbaaaebf100410180c1445455100f4f88f8c900504b00f04f444f5574f445001f",
  "fff22ff2ffffff151ff9400ff0222ff2222ff388cfff98fff8ffffff018fff004ff000ffff110ff00f4ffa",
  "0f0fff040ff0200ff00040516267e288c8c98ccfc8515151aaeefa004f4088c9cf98c8c841f040ffffff44",
  "444400ff4f226373f0404a00404f044f4f205040810451e226f2f1155f840448c1045093f551ffffffaaee",
  "ef988cc8c1044f898cc8904440800f4f91155180454aa22fff840f40a004f00f0f516f26e2ffffff0f124f",
  "4f0250ff06500f0f408fcaff9f8acf4f02408f8ac88fcbc9ff0f4f0f12400f424b2f226f0f0f402f024000",
  "00f16227e2a23263040048400040020440111f5188c8cfffffff5111510180c01151f1444f5ff11ff10040",
  "4a00004f040f40210040g108/0500516726e2ffffff27226af555550704400500f0cfcfcf9d88c84500400",
  "580d0276263050f4f0f00f005404f05004f050f41ffffff"]

/-- Packed bitset 30 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask30 : Nat := sunMask% [
  "fbff7377fff3b3fb73fffffff7fff7ffffffbffffffbfbffffffff73ff7ff7ffff3ffff3ffff7f33fbf3bb",
  "fbfbg12/77g113/9ff7f6fffeff1ffcff4ff4f55ffdffffffffcffff98ffffbaffffc9ffcff5ffcfffffff",
  "82ff6f22ffeff2ff6ff2ff6ffcffef66ff6ff9ee7ffffffff56e4ff46f4ff9fbg10/eafffffbdffffffff3",
  "efcff5fecffffffff07f4ff9ff5ff27a6fffff7ffffffffeffeff9ce75fffffff1fff5f5fb5fffdf7dffff",
  "fffffbfffddbdffafffff3ef77fddffff0f2f5g13/3f3g15/ef67ffdfeffefffff89fafffdffffddg11/cf",
  "eff8afbffbag10/dffeffbfffffccffff98fbfffefefffbfffffcffffeefeffffcafbfffffbfdfafbfd8ac",
  "fffbffbfffffffd8efff9eadffffbdbfdcefffdceeffbfeebf99ffffffacbfbfffbfffffffdcfcffffeeff",
  "9dbffeebfefc99afffffffffddfdffffffffcdffffefaff9ffadfc9dbcffddecff8dfffffffffabbfefaaf",
  "fefbabfefccffcfeeffeff9fb7fe72fefa1f34fff2b6ff33b7fffffff8c9bffffffffbaffdfefe3efd5fff",
  "fff63cfb73f6ff0ff4fbb7bffbf337fcfcf5fffffffffee797fb7fb9faf6b9f33ffff7ff9ffffff9faafd9",
  "feaff9ffaf95fe6ff5ff7ff5f66efffbfef5ff66fbf62ff3f32g10/7f7g110/dfaf97ef7f3dff7c5d5facg",
  "13/9cfaf999ffdf9afff9d9facff5f7dfdefecdd0ffcf10fad1fffffffef6eg16/bg14/bf33ffffbbfbfff",
  "fffbffbfbg17/b7ff7ff3f73fbbf3g12/77f7fff7g14/bce756e2fe38b8ec98ecg21/9bcedfffffffffd75",
  "95fceff3f66e38f1f4f0a2641ffffff6f3e6ffe4f47ff7f7ffdeffbefafff8f8be9ffffffffbbg20/9ffff",
  "bcdcff9dfcfefafcbe9cddfffcfeffdffebebg12/effffffffefdffffffdf5fddefffef5f7fd5ffffffcfe",
  "effffdfdfdfffddg12/df4ef7cfdfff4ffec5g12/4f4fffff7eefffcaf1f7f7fff30ef1ff8afff31bf1fff",
  "fffff9efbfbcafffbfefff3c2f1ffd6fff75ffdf79ffffffafffffffff7f2fff75ff5f7f6ffffdffff66g1",
  "0/55fffdffffdfffffffeeffffceffffefffdffffff55cfff74fffdf4ffff55fffdff6fffffffff5ddffd7",
  "67g113/cef1ef27f3fff7df9f265fdf1f51g12/afefff9ffedbefce4fdffecf9f46c5g12/ef676faf3fffc",
  "f4f45ff77ffffcf737f6fe7ffffff9f524f5f1bd1g12/9fcaff9ffaffffffefffffff9fcbc9ff1f6f1f325",
  "fff6feb3f336fffffff7ff6eg218/ddaf5g12/afb66ffddf57ffffff8d9af9cfdfff9ffaddefff73dff7df",
  "affaebafbf6f8fb2f9eff66fefba6ffddf65ffffff"]

/-- Packed bitset 31 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask31 : Nat := sunMask% [
  "ffffff77fffbg13/7g17/bg10/7bg20/7ff3fffbg18/77g113/9ff7f6fffeffffffffcffdf5dffdg13/98f",
  "ffffaffffc9fffffdg10/9fffff2affeffeff6ffeffeffdffef6eff6ffbff7ffffffff5fffff4ff4ffbg29",
  "/bg17/0ff4ffdff5ff7ff6fffff7ffffffffeffeff9g11/5fff5g25/dfffffafffffbfff7fffffff0fff5g",
  "13/7g23/dffffefffffb9fffffdg22/aaffffbag10/dg18/8fffffefffffbfffffcfffffeg17/dfffffdff",
  "dg20/9ffdffffffffdffffffffeffbg14/cg14/dffcfffffeff9g10/c9g11/dffdg14/effffdg12/dffcff",
  "8g10/abffefeeffffbbg17/bff7ff7ffefe5ff5g31/baffffeg17/b7ff7ff8ffcg13/cfff5g11/7ffffffb",
  "g64/efffff6g23/7g110/dffff7efff3dfffc5d5ffeg19/9fffdfbefffdfbg10/defffdd0ffcfdfffd5g10",
  "/eg31/bg10/bg30/7fffff3ffffbbg15/7f7fff7g14/bffff7ffff38bffc98eg26/dg13/7g11/9fffdf2af",
  "fe3ffffffeffffffeffdffffffffdffffefffff9ffff9g30/9ffffbddfff9ffffefbffff9cfffffcffffdf",
  "fffeg31/dfffffffffeg23/dfdg17/dfffffcfffffcfffcg13/efffffffffeg18/3g11/bg29/1g11/dg29/",
  "dg228/effffbg10/7fffff7g13/afffffbffffbeg29/efff6fffffffefffeg11/7f7fffe7ffffffdfff6f5",
  "g17/dfffffdg17/dffffdffff7fdfffffffffef7fff6fffffff7fffeg239/6g19/dfffff9ffffdfffff7df",
  "ffdfbffffbbfffef9ffffdffff6fffff6fffff6dffffff"]

/-- Packed bitset 32 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask32 : Nat := sunMask% [
  "ffffff7ffffffffbfbg27/bffffffff7fff7fffffff3ffffbffff7ffffffbg18/7g119/6fffeg11/4f5fff",
  "dg25/efffcfffffcfffffffefffefffffefffff6g11/efffff6g16/e7fffff6g22/bg18/eg11/6g10/e6g1",
  "7/effffff5g11/5g10/7g15/dfdfffffffffef77ffdffffff2g17/7g17/67g219/dfffefffeg17/dg19/df",
  "ffdfffffffffdg19/efeg21/efffffffef6feffff74g35/dfefe7eg10/7ffbf7f7fffffefffffffbf7ffff",
  "fff7g229/7ff7f7fff7e5dffaeg19/bg10/ddffaeffff7ffdffefdffffeffffbfbfffffffffeg34/3bg37/",
  "bfff7fffffffbff3g12/77g24/dg10/d99g27/dg19/bffffbbg10/bg16/dg55/9fffffdfdfffffdg50/dff",
  "ffffffdffdffffeg21/dfdfffffddg28/eg22/eefffcff5ffffffff0ef1ffdg23/dafffffeffffdff5ffdf",
  "fffffffdfffffffffbg11/6fffffff5fff6g220/eff7ef67f7fff7df9ffe5fdfff5g13/afefff9ffedbefc",
  "f4ffffecffff6f5g12/ef776g16/7ffffcff77f6fe7ffffff9f5a6f5g17/bfcaff9ffaffffffefffffff9f",
  "fbfdff3f6ffff37fff7feg13/7ff6eg219/dff5g16/6fffff5g23/ddffff77g11/bffbf7ffffffbffff6ff",
  "fbfffffff65ffffff"]

/-- Packed bitset 33 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask33 : Nat := sunMask% [
  "ffffff7ffffbffff7g19/bg17/7g28/bbffffbg12/7g119/7g15/dfffffdg49/7fffffffff7g13/7g21/7f",
  "ffff5g59/dfffff7g36/dg11/dg197/bg10/dg30/bg28/dbfffffbg10/dg55/bg41/bg33/5g65/dfbfffff",
  "bfffffdfffdg18/bg17/dg23/9g168/7ffff7ffffffdfffdg13/dg29/dg59/bg17/bffffbg48/7g23/7fff",
  "ffffffdd9g41/dg17/7g11/7fffffffffdg24/dg30/9fffffdffff9dg17/dg10/bg54/dg11/dg17/dg58/7",
  "g23/bg17/3g275/bffffdfffff7fffff5g19/9g11/dfffdf9ffffdg16/7fffffffdfffddg12/7ffff7ffff",
  "ffdfff7f7ffffdg18/dg17/dffffdffffffdfffdg19/7g239/bg17/dg11/9ffffdffffffdfffffbffffbff",
  "ffffdg22/dffffff"]

/-- Packed bitset 34 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask34 : Nat := sunMask% [
  "ffffff7ffff3fffff7g36/7g11/3ffff3g11/3bffffbg12/7g119/7fffffffffdfffffdf7fffdg59/7g13/",
  "7g21/5fffff7g59/dffffbg22/dff5g11/dfffb7fffdf7dg32/dffffff3g17/3g17/7g112/dg19/dg33/df",
  "ffffdg19/dg73/bg31/bfffffffffbfbg23/7ffffff75g40/7g11/7g12/dfbfffffbf77ffffff7g15/bffb",
  "ffffffbf33g26/bg32/7ffffffff3f37g10/7g114/bfd7ff7f3fff7f7dffbdg30/9dffbffffffffdg16/3g",
  "27/bg16/33g37/bg64/dd9g63/dg73/9fffffdg32/bg34/5g33/dg17/dg16/7g12/7f7fffff7fffffdbf7f",
  "fffffff5ff7g38/dff3ffdg30/3ffff7ff7fff7g68/7g29/7fffff7g121/37fbffffdffff7ffff5f5g19/9",
  "fffffffdfffffffdf9ff7fdg14/7f7g15/77ffffdfff7f7ff7ffffffdf577f7f5ffdg18/9ffbg14/9ffbfd",
  "ffffffff37dfff7g15/7ff7g220/dffdg20/dfdg22/bg17/bfbg20/bbg14/"]

/-- Packed bitset 35 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask35 : Nat := sunMask% [
  "ffffff7ffff3fffbf3ffff7ffffff7g15/bffffffff7fff7ffffff73ffff3g10/73g18/7ffff7g108/bfff",
  "ff6f77effff2cfffdf4f5fff5g15/cfdfffeeef6fc24fffcecf8ffag10/626fff6f6fffe34f8fffef6f4f4",
  "g16/e47ffff4dfffffdg15/ag18/cg18/bfffa6fffff7g11/cfdfcffdg18/5fdf55g15/bdfffaffeffeefe",
  "ffdffd4ff2fcfffffffff6fffff3ff6faa7fefbfffeff676g110/cg19/cg21/efdfffffffffdfdfffcg19/",
  "efffeg11/efcg13/efbfefffffffafbbeg25/bfbfefefbfeg21/bfefafffefbfbbefefffffefffef9fffff",
  "ef67effff64fffeeffdfdg23/dfdfefe6eg10/6g12/efbfffff9f6e4fffef7fffcfcfffffff7f37fbffefe",
  "faf22feg18/afeaffbfaafefffffffff7ff2ff2fbffffffff666fefeffe2f266faf2fffff7f7g114/dfff7",
  "effff765fffae8g29/dfffaeg10/efcfffffffffa7afffffffffe6ffffff4g11/dg14/13fdfffff5g14/db",
  "ffffdffffffffdffd7fffff3f5g15/77fff7f7fffff75ffffffbfffffffffeeffffc99ffeccg18/bffedg1",
  "6/ecfbffefafffffffffeeeffffffdfffcfffffceffffee9fdfffffbg39/9fffffdf9bffffdg24/bfffffb",
  "ffffbg11/effdffffffff5ffbffffeaffffddg14/dfdfff8fc8g17/affffffff6fe2ff6feaff2fffff0ff6",
  "ff6fe7g108/dfdfffffeg11/dfffdg19/eg17/eg17/efffffefffffefff5fcfff7fefffdfeffdffffffffc",
  "eedffffffdf5ff5g12/efcfffffcfcdcff645ffffffeffef7ffffffff6f77ff666fffffffefff4feff647b",
  "fefffef2ff2ff9fdfffffffdf5f55g12/afefff9f8fcaef8f4fffffccfffff5g12/ef6f6ag12/ef4ff69fc",
  "ffd7f6ff2ffffff9f52ff5f5ff5g12/bfcaff9f9afffff3f8ffffff9ffbfdffffffff3fffbf6ffbffffff9",
  "f8ff47f46f6ffefff7f37f3ff3b63afafea7fff77g24/7fb373fffef63ff3g14/aff26f6f2f6fffffff6f6",
  "e66g216/"]

/-- Packed bitset 36 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask36 : Nat := sunMask% [
  "ffffff7g15/7g22/bg12/7fffffff3ffffbg10/7bg18/7g119/7ff7effff7efffff4f5fffdg28/76fffffc",
  "fbg14/7efffff6ffff7ffffffefffff6g17/57ffff6g22/bg18/eg18/bfffb6g17/effffffdg22/5g16/bd",
  "ffffffeffeffeffdffdfff3fefffffffff7fffff3g17/77eg110/eg59/eg19/eg17/eg13/eg11/eg65/eg2",
  "3/9fffffefffeffff74fffffffdg27/dfffe7eg10/7g20/bf6fffffff7g232/7fffff7e5fffbeg30/dfffb",
  "eg12/cfffffffffbfbg17/4g26/33g41/7fffff3f7g15/77g19/bg15/dd9g27/dg19/bffffbg28/dffffff",
  "fdg47/9ffffffffbg52/eg11/7fffffffefffffdg17/dfffffd8g17/eg10/e3ff6feag14/6feg325/bfeff",
  "fef6ff6ffdfdfffffffdfff5g13/afefff9fffdaffff6fffffcdg18/ef6f6g15/effe9fefff7f6ff6fffff",
  "f9f53ff5g17/bfcbff9ffffffffbffffffff9ffbfdffffffff3fffff6ffbg12/7f77g326/"]

/-- Packed bitset 37 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask37 : Nat := sunMask% [
  "g45/bg37/bg18/7g113/bfffffffffeg11/cfdfffdg17/dfffffeg11/cg16/7ffffffeffff3ffdfffeffff",
  "fcg23/edg40/cg18/bfffbeg17/cffffffdg40/dfffeffeffffffffdffdg15/7g23/7f6g130/dg23/dg15/",
  "cg19/eg17/eg13/eg11/eg65/eg73/dfdg39/6fffffeg246/beag29/dg47/4g11/dg14/57g22/dbffffdg1",
  "1/d7g28/7ffffffff5ffffffbg17/9fffdg19/bfffdg53/dfffffffdg47/dg44/bg37/effffdg17/dfffff",
  "eeg26/efefffefeeffafffffeffeffffeg267/dfddg26/6fffff67ffffffffefffcffff7cfbfffffefeffe",
  "g12/dfffdg13/bfffffdfffceg11/cg18/ef6feag14/dfff9ffffdffeffeffffff9f73ff5g17/bfcbg38/b",
  "f6ffbg12/7f77f7g18/afafeag41/6g18/affbef6g13/7fe6g216/"]

/-- Packed bitset 38 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask38 : Nat := sunMask% [
  "ffffff7ffff3g10/7g43/3ffff3g11/3g141/7g12/5fffffdg17/dg10/77fffffdg16/7ffffff7ffff7dg1",
  "1/7g23/5g22/bg37/bfffbffffff7g15/dffdg20/df5g16/bdg15/dffdfff3g17/3ffffbb7g10/77g111/d",
  "g19/dg23/dg15/dg63/bfbg27/bfffffffbg23/bfffffffffbfbg72/7g11/7g22/7f7fffff7g15/bffbfff",
  "fffbf33g20/bffbffbg41/3f37g10/7f7g114/dfff7g11/bg31/dfffbg25/bg17/7g27/3g47/3g24/7g31/",
  "9g23/bfffdg19/bg23/dfffdg61/9g38/bfffffbg42/dg15/dfdffffffbg17/bg11/3g17/7g210/7fffff7",
  "g139/5f5g13/bfffff9fffffffbf7fffffddfffffdg14/7f7g15/7fffffdfff7f7ff3ffffff9f53ff7f5ff",
  "dg12/bfdbff9ffbg14/bffbfdg12/bf7g15/7f77ffffffff7f37f3ffffffbfbfff7g31/b373ffffff3ff3g",
  "14/bffb7f7f3fffffffff7f7f7g217/"]

/-- Packed bitset 39 in the quad geo2r00pos z certificate. -/
noncomputable def certificateQuadGeo2R00PosZMask39 : Nat := sunMask% [
  "g11/bg54/bffffbg11/bg142/efffffffffdfdg21/cfdg15/dfcfbg19/efefffefcg11/eg23/cdg21/bg37",
  "/bfffbg18/effffffdg20/dg19/dffffffeffffffffdffdfffbfeg20/abg13/eg130/cg21/efdg15/cg19/",
  "efffeg13/eg13/efffefffffffaffbeg59/efffffefbfffefffffffeg15/eg81/efffffefffffeg224/dg1",
  "5/be8g29/dg17/cg22/effffffeg11/dg15/bfdg20/dg24/bfdg46/eeffffff9fffccg18/bfffdg19/bg15",
  "/efffffffdfffcfffffefffffeeg48/dg38/bfffffbg37/effffdg17/dffffffeg17/effffffffefefffef",
  "eeffaffffffffeffffeg117/eg11/dg23/eg17/eg17/efffffefffffeg11/eg137/dfdg13/bfffffdffffe",
  "g10/dcg18/efefeag12/efeffffffffdffeffaffffff9ffbffffdg15/bfcbg20/bffbfdg12/bfeg11/effe",
  "g24/afafeag41/ebffbg14/affbefefafefffffffefffeeg216/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R00PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R00PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g2592/"])
private noncomputable def m3 : Nat := (sunMask% ["g2592/"])
private noncomputable def m4 : Nat := certificateQuadGeo2R00PosZMask2
private noncomputable def m5 : Nat := (sunMask% ["g2592/"])
private noncomputable def m6 : Nat := (sunMask% ["g2592/"])
private noncomputable def m7 : Nat := certificateQuadGeo2R00PosZMask3
private noncomputable def m8 : Nat := certificateQuadGeo2R00PosZMask4
private noncomputable def m9 : Nat := certificateQuadGeo2R00PosZMask5
private noncomputable def m10 : Nat := (sunMask% ["g2592/"])
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R00PosZMask6
private noncomputable def m13 : Nat := certificateQuadGeo2R00PosZMask7
private noncomputable def m14 : Nat := certificateQuadGeo2R00PosZMask8
private noncomputable def m14c0 : Nat := certificateQuadGeo2R00PosZMask9
private noncomputable def m15 : Nat := (sunMask% ["g2592/"])
private noncomputable def m16 : Nat := (sunMask% ["g2592/"])
private noncomputable def m17 : Nat := certificateQuadGeo2R00PosZMask10
private noncomputable def m18 : Nat := certificateQuadGeo2R00PosZMask11
private noncomputable def m19 : Nat := certificateQuadGeo2R00PosZMask12
private noncomputable def m20 : Nat := certificateQuadGeo2R00PosZMask13
private noncomputable def m21 : Nat := certificateQuadGeo2R00PosZMask14
private noncomputable def m22 : Nat := certificateQuadGeo2R00PosZMask15
private noncomputable def m23 : Nat := certificateQuadGeo2R00PosZMask16
private noncomputable def m24 : Nat := certificateQuadGeo2R00PosZMask17
private noncomputable def m25 : Nat := certificateQuadGeo2R00PosZMask18
private noncomputable def m26 : Nat := certificateQuadGeo2R00PosZMask19
private noncomputable def m27 : Nat := certificateQuadGeo2R00PosZMask20
private noncomputable def m27c0 : Nat := certificateQuadGeo2R00PosZMask21
private noncomputable def m28 : Nat := certificateQuadGeo2R00PosZMask22
private noncomputable def m29 : Nat := certificateQuadGeo2R00PosZMask23
private noncomputable def m30 : Nat := certificateQuadGeo2R00PosZMask24
private noncomputable def m31 : Nat := (sunMask% ["g2592/"])
private noncomputable def m32 : Nat := (sunMask% ["g2592/"])
private noncomputable def m33 : Nat := certificateQuadGeo2R00PosZMask25
private noncomputable def m34 : Nat := certificateQuadGeo2R00PosZMask26
private noncomputable def m35 : Nat := certificateQuadGeo2R00PosZMask27
private noncomputable def m36 : Nat := (sunMask% ["g2592/"])
private noncomputable def m37 : Nat := (sunMask% ["g2592/"])
private noncomputable def m38 : Nat := (sunMask% ["g2592/"])
private noncomputable def m39 : Nat := (sunMask% ["g2592/"])
private noncomputable def m40 : Nat := certificateQuadGeo2R00PosZMask28
private noncomputable def m40c0 : Nat := certificateQuadGeo2R00PosZMask29
private noncomputable def m41 : Nat := certificateQuadGeo2R00PosZMask30
private noncomputable def m42 : Nat := certificateQuadGeo2R00PosZMask31
private noncomputable def m43 : Nat := certificateQuadGeo2R00PosZMask32
private noncomputable def m44 : Nat := certificateQuadGeo2R00PosZMask33
private noncomputable def m45 : Nat := certificateQuadGeo2R00PosZMask34
private noncomputable def m46 : Nat := certificateQuadGeo2R00PosZMask35
private noncomputable def m47 : Nat := certificateQuadGeo2R00PosZMask36
private noncomputable def m48 : Nat := certificateQuadGeo2R00PosZMask37
private noncomputable def m49 : Nat := certificateQuadGeo2R00PosZMask38
private noncomputable def m50 : Nat := certificateQuadGeo2R00PosZMask39
private noncomputable def m51 : Nat := (sunMask% ["g2592/"])
private noncomputable def m52 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [28, 16800, 33524, 23956, 100713, 52, 44117, 39833, 82, 70563, 115039, 6869, 120490, 97491,
    120498, 120525, 87406, 40420, 17009, 120539, 44254, 483, 346, 361, 50526, 375, 161, 6991,
    25174, 527, 50701, 120558, 95904, 7452, 617, 120572, 591, 17458, 7692, 120584, 24274, 790,
    97861, 34242, 120593, 24352, 43908, 120616, 91554, 120632, 120649, 97544, 120656, 120679,
    18331, 45185, 903, 120691, 43486, 71116, 985, 120707, 1136, 43820, 120730, 120337, 18260,
    43511, 120745, 18144, 95995, 1088, 1266, 45085, 118279, 86187, 120761, 120773, 921, 98162,
    32077, 1104, 120798, 60309, 120814, 120825, 101974, 120838, 120848, 120872, 18078, 98149,
    86166, 96207, 120885, 120364, 117718, 120905, 119974, 120922, 120940, 100832, 113353, 2252,
    92081, 46483, 120957, 120960, 120984, 120998, 121023, 121032, 121047, 53170, 121065, 121074,
    86592, 121095, 40160, 53397, 88300, 101856, 100192, 121111, 43586, 60789, 121133, 114314,
    121140, 121165, 2761, 84653, 19019, 1959, 121176, 121196, 42459, 121208, 121229, 121232, 2167,
    2900, 121256, 121269, 2992, 19166, 2278, 121286, 121300, 45436, 121313, 121341, 100999,
    121352, 42639, 98023, 121366, 121391, 89777, 101010, 121395, 121418, 121427, 121447, 2445,
    121457, 121481, 121499, 3846, 92837, 121511, 40148, 121525, 121536, 121557, 19468, 121574,
    24768, 86777, 119056, 121595, 121605, 121628, 121645, 54217, 3590, 86787, 53388, 121662,
    121664, 86108, 121683, 121707, 96395, 47709, 121727, 121729, 121758, 121773, 86411, 121787,
    121797, 121814, 1915, 9095, 9113, 1940, 121838, 115187, 100809, 121846, 8816, 2859, 121856,
    45703, 121884, 98240, 39005, 121903, 23042, 121919, 19843, 121926, 81617, 121940, 8633, 32467,
    47027, 101222, 42677, 121965, 96747, 121979, 44028, 26222, 3359, 121991, 46291, 42737, 3943,
    122003, 3972, 10355, 122022, 53100, 122040, 122053, 87999, 32686, 122073, 114220, 122090,
    122108, 122125, 32713, 122141, 122158, 122169, 19561, 122187, 122199, 122223, 122232, 18861,
    122244, 2695, 9670, 122264, 122273, 122292, 66344, 122316, 89838, 97672, 115738, 2489, 122329,
    122342, 26868, 100817, 122360, 122374, 122390, 122403, 122419, 122438, 122462, 122476, 4518,
    122490, 90267, 122496, 122519, 122536, 119252, 118006, 90337, 122556, 122566, 13004, 122583,
    122594, 122623, 122637, 122652, 83278, 13228, 83303, 122656, 122684, 122691, 122715, 122728,
    122740, 122755, 122773, 122798, 122802, 122822, 122838, 88893, 122863, 13530, 122870, 29325,
    122887, 98832, 122897, 5479, 122922, 122930, 122957, 122966, 122991, 123007, 21307, 123009,
    123034, 123044, 123071, 123078, 123095, 123117, 123121, 123150, 123159, 123175, 123184,
    123213, 123225, 56526, 123235, 123256, 123273, 123288, 123297, 123320, 123343, 123351, 123365,
    123382, 123401, 123409, 123431, 123440, 5681, 123456, 5704, 5718, 123487, 123500, 123504,
    123535, 123540, 123559, 123579, 123595, 123609, 123620, 48975, 41694, 123636, 123661, 123678,
    123689, 123702, 123714, 123742, 123759, 123763, 123790, 123803, 123812, 6350, 123835, 123845,
    123866, 123886, 57256, 123888, 123915, 123930, 123944, 123965, 123972, 123998, 124008, 124020,
    124032, 124049, 124065, 124093, 124101, 49185, 124118, 124137, 111685, 124156, 124162, 97266,
    43334, 95027, 6775, 41838, 124186, 124196, 124222, 124230, 124246, 124258, 124272, 49898,
    124294, 124307, 124323, 124347, 124352, 124379, 105519, 124387, 89189, 124413, 124420, 124445,
    124458, 124471, 76519, 124480, 124499, 124522]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [124542, 124552, 124564, 124582, 124593, 124623, 124624, 97442, 124653, 124664, 124683, 124695,
    124707, 124723, 67935, 124738, 124765, 124781, 124785, 42294, 87356, 124802, 124820]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [6790]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 24 m2 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [6790]
private theorem eq3 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [42310, 40407, 118215, 95800, 97478, 16944, 86159, 22477, 296, 77912, 40870, 44171, 91502,
    86135, 81334, 22455, 28048, 80678, 124838, 124848, 401, 263, 17327, 124864, 29206, 44192,
    78721, 207, 124888, 39854, 124911, 8213, 72803, 124920, 124936, 8047, 124958, 124968, 38653,
    32001, 44949, 124985, 71056, 95920, 27980, 50976, 124999, 125021, 17206, 114275, 1376, 39989,
    125028, 101922, 118256, 1778, 34564, 43499, 45265, 125052, 95874, 86066, 1204, 125060, 17439,
    125084, 125093, 88221, 82508, 95953, 1028, 1044, 125109, 91865, 1231, 44920, 1248, 91431,
    117738, 117757, 125134, 125142, 51597, 68168, 20394, 101936, 25380, 86202, 1233, 125156,
    81707, 86391, 125178, 71378, 125188, 125215, 8508, 125223, 125247, 81718, 125263, 125273,
    125282, 125309, 125316, 86330, 19220, 125342, 42260, 53777, 35525, 92820, 125354, 2474, 42763,
    125371, 24469, 87486, 78113, 125387, 125393, 82605, 103004, 125413, 89685, 65384, 125436,
    2710, 125440, 96241, 125461, 125477, 125497, 125518, 2108, 3693, 125527, 125548, 52040, 46509,
    125561, 125572, 45846, 19173, 51761, 125596, 2318, 100792, 125613, 125617, 85702, 125637,
    69487, 125659, 96459, 125678, 120432, 125689, 20188, 99592, 47585, 79027, 125705, 86565,
    31010, 82384, 73996, 3435, 125723, 11387, 61823, 29878, 3484, 31033, 125741, 28158, 125756,
    125761, 2517, 82044, 92960, 125786, 125800, 125818, 112418, 20409, 93379, 65268, 125827,
    125842, 71680, 35693, 46331, 35225, 109517, 86801, 125870, 119946, 125884, 125895, 88484,
    125917, 4431, 125927, 125939, 125960, 125983, 125984, 126004, 126027, 126042, 126053, 126076,
    126094, 126097, 126120, 110185, 79213, 126139, 126150, 126167, 126188, 4973, 5033, 126198,
    126218, 126239, 126249, 126263, 126279, 126295, 126305, 57097, 126333, 126345, 6357, 126360,
    126369, 126392, 126413, 126425, 126435, 126454, 15439, 126476, 126480, 126499, 126518, 126534,
    126556, 126573, 126578, 126605, 126618, 38237, 126624, 126650, 41932, 126663, 105704, 126682,
    126692, 126711, 58934, 126731, 126747, 126759, 50189, 126778, 50204]
private theorem eq4 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [6790]
private theorem eq5 : m4 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [6790]
private theorem eq6 : m4 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [59089, 44109, 39817, 24008, 63884, 16941, 126785, 40517, 65139, 31186, 60291, 126809, 31436,
    126829, 126844, 51210, 89937, 50308, 44933, 86051, 45166, 126852, 80774, 126867, 126894,
    22847, 45009, 44838, 126903, 46091, 126918, 3607, 126943, 100154, 7968, 91639, 45041, 18356,
    86469, 17622, 1062, 38730, 45173, 34948, 29950, 86304, 46663, 126944, 73541, 126964, 71672,
    73720, 76982, 46316, 74140, 126976, 127006, 118353, 127022, 127034, 127049, 13367, 79671,
    127066, 86979, 127072, 89347, 90626, 127098, 50168]
private theorem eq7 : m4 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 24 m7 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [59089, 44109, 40775, 78197, 63884, 22614, 65139, 126785, 126809, 50308, 31186, 127114, 113155,
    89937, 127121, 96035, 44933, 45009, 80774, 126918, 18711, 127143, 100167, 86051, 80751, 45166,
    44838, 127162, 29950, 127172, 39211, 71672, 127184, 118295, 44993, 100154, 7968, 45041, 34948,
    127213, 92267, 126944, 18697, 76982, 10729, 74140, 127218, 127242, 127022, 127034, 13367,
    79671, 127066, 127250, 127273, 127293, 127300, 127323, 127098]
private theorem eq8 : m4 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [23979, 67966, 95800, 24046, 296, 126867, 86159, 63943, 40775, 29206, 86135, 50308, 180, 63884,
    22477, 384, 40854, 263, 22614, 127114, 127340, 22708, 17113, 22455, 17327, 127347, 127371,
    113155, 127384, 118997, 127400, 127421, 90899, 127428, 51171, 8310, 44727, 115149, 51383,
    114927, 43445, 91639, 86253, 127448, 95874, 101950, 34564, 1340, 1248, 118231, 39989, 118752,
    100167, 1028, 29216, 91865, 112372, 114275, 100405, 84767, 10729, 127464, 95953, 80708, 18223,
    118256, 1326, 127162, 125178, 117757, 2921, 100189, 45827, 127480, 51597, 32054, 127495,
    35525, 92820, 68168, 127143, 93017, 11765, 127512, 109517, 4104, 35698, 125870, 118295, 34114,
    24302, 1160, 45108, 71378, 125247, 127523, 96241, 99404, 127545, 127564, 125572, 45846, 47308,
    45899, 98264, 127575, 125316, 101725, 127591, 127608, 20188, 10175, 99592, 99602, 89993,
    127616, 127645, 40577, 127657, 29865, 127668, 66240, 69350, 30158, 34910, 54065, 127692,
    127172, 82454, 82494, 127699, 127725, 35196, 54237, 71680, 85773, 32721, 95894, 91700, 118780,
    127732, 125215, 127748, 127769, 127785, 91968, 64211, 100985, 127802, 127815, 2122, 125527,
    52040, 127825, 51761, 127846, 100792, 79802, 125613, 92267, 125631, 52535, 125342, 47585,
    92808, 127869, 127875, 127898, 127906, 101737, 91466, 92956, 125800, 119024, 127930, 3563,
    127951, 47226, 118338, 127964, 127977, 127992, 128000, 125884, 128020, 4473, 128045, 128053,
    128066, 126027, 126053, 128091, 128099, 127218, 36406, 86907, 128118, 126188, 128128, 4963,
    128152, 128167, 128190, 127250, 5536, 128193, 120253, 128215, 128226, 128240, 128258, 128277,
    128295, 126305, 128307, 101818, 43277, 128328, 128343, 126413, 126425, 128352, 63336, 128374,
    15439, 126476, 128392, 117437, 127273, 128409, 128424, 6559, 106292, 6574, 128435, 128449,
    49344, 117505, 97284, 128467, 83853, 128495, 37912, 95419, 128507, 95448, 95459, 87234,
    128513, 58521, 128538, 128550, 87311, 128571, 126650, 126663, 126682, 126688, 50033, 89537,
    16672, 126731, 126747, 126759, 128586, 126778, 50194]
private theorem eq9 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat := [6790]
private theorem eq10 : m9 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6790]
private theorem eq11 : m9 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [59089, 44109, 42310, 40407, 118215, 16944, 97478, 78197, 77912, 124911, 68823, 39854, 124936,
    80774, 207, 72803, 124968, 71056, 128596, 8047, 31186, 124848, 80721, 96006, 45041, 96035,
    1778, 1231, 1233, 45265, 1376, 60079, 128613, 32001, 29950, 126918, 125371, 44993, 1044,
    45121, 125109, 125060, 125156, 128625, 125188, 81718, 1970, 125477, 125518, 2108, 125548,
    125309, 126944, 125659, 96459, 125678, 88221, 93379, 90152, 128655, 35689, 35225, 125393,
    82605, 86801, 126094, 126139, 127022, 126167, 128665, 128675, 128703, 128710, 126499, 126534,
    128733]
private theorem eq12 : m9 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 24 m12 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [59320, 68823, 95823, 77912, 67980, 28546, 44192, 124864, 59421, 45261, 128736, 124936, 207,
    81334, 40870, 97824, 45041, 100748, 124911, 80774, 100154, 115181, 43422, 72803, 39854, 71056,
    128753, 128775, 7968, 45247, 510, 80721, 124999, 28027, 43438, 96006, 91836, 128790, 96035,
    68833, 40317, 96402, 7572, 41067, 128596, 19213, 128813, 128826, 4092, 72755, 44993, 24322,
    1231, 25916, 60079, 42351, 128613, 125028, 60780, 128835, 32455, 46517, 125678, 54457, 68150,
    106002, 126918, 39219, 128854, 128872, 61218, 128891, 93110, 92530, 119190, 44920, 125060,
    96063, 120390, 73281, 2796, 117617, 45629, 1970, 125461, 1626, 71430, 128897, 98207, 125477,
    125518, 128917, 46545, 96158, 28532, 46058, 128933, 125659, 128949, 46733, 93251, 73934, 2459,
    31010, 128973, 101836, 128985, 128997, 90152, 102003, 128655, 112455, 129019, 129035, 129048,
    129057, 126139, 127022, 128665, 129079, 129088, 21385, 128703, 129112, 129123, 129137, 100240,
    128710, 15457, 129158, 129172, 129194, 58079, 95405, 129209, 129225, 76549, 129232]
private theorem eq13 : m9 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c14c0 : List Nat :=
  [95800, 24009, 33526, 117534, 100, 97491, 40854, 7031, 176, 203, 7150, 27949, 6991, 16961,
    95937, 120525, 127421, 63943, 437, 7167, 22455, 97824, 361, 43438, 28546, 97894, 80703, 95874,
    95953, 1160, 118279, 22915, 120798, 91857, 96402, 1326, 129263, 129269, 97840, 129293, 17529,
    120616, 119005, 127428, 127384, 95894, 120848, 90899, 536, 113155, 91612, 80708, 45108, 43422,
    95859, 17384, 129305, 124968, 97934, 1340, 17442, 120558, 31807, 129325, 60282, 17458, 22967,
    18144, 41067, 128775, 1189, 129330, 129350, 128613, 23220, 124936, 7935, 18223, 60309, 129373,
    96238, 118231, 50767, 17834, 115053, 65882, 124999, 28027, 129389, 105884, 97861, 34554, 8347,
    96115, 129397, 786, 95920, 129417, 91700, 115149, 96063, 118752, 34114, 60780, 121758, 121133,
    119550, 128917, 51743, 9201, 38809, 129433, 129440, 100792, 91906, 97597, 98023, 129468,
    129475, 86260, 19240, 46710, 96175, 117692, 2722, 129498, 129511, 29245, 18986, 127732,
    125215, 102678, 1936, 129528, 115226, 43543, 118330, 32434, 120984, 45827, 47308, 92188,
    19728, 92267, 101068, 96430, 86431, 101725, 127593, 18611, 46684, 101010, 101085, 129547,
    114342, 129556, 86384, 125178, 1970, 128835, 129583, 1626, 115187, 19116, 2921, 100832,
    127213, 120957, 99234, 129592, 98264, 127573, 129609, 23418, 127608, 32467, 129626, 129633,
    32261, 93192, 92637, 32519, 100422, 98033, 96600, 129650, 96322, 129668, 129683, 52974,
    105999, 96872, 84739, 10312, 122342, 93320, 129698, 129717, 11507, 99693, 127699, 129734,
    28267, 54217, 129757, 118338, 85773, 129774, 4092, 44075, 119583, 93065, 112455, 129780,
    93110, 129797, 121729, 129810, 129835, 91963, 129852, 100985, 129870, 127802, 129875, 8824,
    127815, 2122, 2193, 129898, 77235, 101097, 115518, 129912, 129935, 81777, 29252, 129943,
    73581, 129954, 96291, 129972, 129994, 130009, 61138, 96585, 115416, 96312, 119565, 114553,
    130027, 102847, 130033, 28215, 96631, 66479, 73877, 81251, 93251, 96682, 99592, 2459, 127645,
    54457, 92808, 112527, 118530, 127875, 121991, 130058, 106066, 101240, 130064, 3943, 122331,
    10426, 127692, 130085, 96900, 126964, 100848, 125800, 127172, 18697, 130099, 23545, 130125,
    19523, 121097, 119038, 54237, 3563, 10729, 53445, 130138, 112447, 118353, 130146, 121707,
    92530, 101707, 100811, 98207, 130166, 3710, 130186, 3061, 96572, 47546, 93245, 115726, 20169,
    3260, 97672, 71510, 96715, 96731, 96751, 115556, 127661, 127869, 92472, 3854, 10251, 130202,
    130219, 128985, 130232, 125756, 91466, 96891, 10491, 108139, 128891, 66620, 24814, 130241,
    96956, 130267, 101043, 3092, 130284, 96688, 34848, 89993, 26222, 10193, 29863, 130288, 130306,
    130331, 119049, 24749, 19515, 101856, 117920, 12120, 130344, 130363, 130374, 130385, 130408,
    130428, 130444, 62221, 130462, 130467, 106819, 130493, 103327, 130501, 54841, 4193, 116056,
    130521, 130531, 130555, 4229, 130561, 130583, 118368, 27114, 130592, 130615, 130625, 130649,
    130666, 130684, 130697, 4473, 130704, 130721, 130744, 130764, 130768, 130789, 20604, 118006,
    130809, 128053, 126027, 130831, 130845, 130851, 13004, 129035, 130876, 62370, 130885, 130898,
    130927, 130935, 130946, 130968, 130990, 116351, 130999, 131014, 4864, 131031, 131045, 120183,
    55635, 131059, 131081, 93473, 131096, 131111, 116505, 101771, 80140, 93521, 131135, 131149,
    116570, 96986, 131166, 131183, 131199, 131214, 131226, 131247, 131249, 131269, 5214, 131280,
    131303, 93591, 131315, 131334]
private theorem eq14c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c0 = m14c0 := by decide +kernel
private noncomputable def c14c450 : List Nat :=
  [131353, 131371, 131379, 131392, 131411, 131431, 131454, 93698, 98460, 116736, 131469, 131485,
    131498, 131518, 131522, 122922, 118786, 131550, 122957, 128152, 131561, 108403, 43156, 131578,
    129088, 131597, 131600, 108426, 131626, 75249, 131639, 21413, 104102, 131651, 131672, 94092,
    131690, 131701, 131720, 131728, 94097, 123288, 128193, 131758, 131775, 98061, 131779, 116991,
    5649, 123442, 111158, 131793, 131821, 131832, 131846, 131866, 14613, 131878, 131896, 131913,
    27490, 131929, 131951, 131964, 131970, 131996, 132009, 132028, 132039, 132048, 101779, 132071,
    132091, 114832, 132110, 132127, 111319, 132134, 132158, 5915, 132173, 132189, 28290, 132204,
    5923, 33055, 132217, 75645, 132238, 132240, 132265, 98065, 132277, 132303, 132318, 101437,
    132326, 101444, 132347, 132364, 132373, 123638, 132393, 123689, 132404, 132417, 132442,
    132457, 132474, 132489, 132501, 21561, 132517, 31629, 40348, 132543, 132557, 21578, 94643,
    132567, 132578, 94726, 123803, 104780, 132598, 132622, 132633, 132652, 132667, 132680, 132694,
    132705, 132726, 128352, 132737, 132766, 63336, 40354, 63351, 132779, 132785, 132803, 132831,
    94923, 132835, 15457, 124079, 6465, 132860, 132879, 132892, 129174, 98651, 97263, 6660,
    111685, 132901, 132914, 132929, 97276, 97284, 132957, 6724, 132963, 132983, 132995, 133019,
    95129, 133024, 88913, 133050, 133059, 133080, 133100, 133104, 133134, 101527, 133147, 133161,
    133168, 133189, 133206, 28350, 133227, 133245, 133252, 133270, 133282, 133297, 133322, 133343,
    133354, 133365, 133385, 133399, 133410, 133436, 133453, 133458, 33378, 105333, 133473, 133489,
    58079, 124186, 128495, 37912, 23847, 49874, 95419, 30739, 95452, 16202, 95459, 133506, 133533,
    133540, 133564, 27820, 133574, 129209, 133592, 95484, 105523, 133611, 133619, 133642, 133650,
    133674, 133682, 16389, 133703, 124420, 133718, 133736, 124458, 133753, 133774, 133788, 133807,
    133810, 133833, 133847, 129232, 133861, 126682, 133877, 133896, 133911, 126688, 22095, 124623,
    133925, 133943, 133966, 124653, 133973, 133999, 33505, 16740, 134006, 134021, 59082, 134039]
private theorem eq14c450 : m14c0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0)
  c14c450 = m14 := by decide +kernel
private theorem eq14 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -1, 2) (1, 1, 0) (c14c0
  ++ c14c450) = m14 := (fastChain eq14c0 eq14c450)
private noncomputable def c15 : List Nat := [6790]
private theorem eq15 : m14 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [6790]
private theorem eq16 : m14 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [22215, 44119, 54, 29134, 72359, 23956, 70563, 22303, 120539, 95823, 24046, 24111, 40775, 17256,
    120498, 17113, 126867, 50308, 6869, 120490, 22477, 63860, 134054, 102094, 127114, 44385,
    22614, 127371, 68798, 127340, 64005, 384, 22708, 263, 296, 25618, 134076, 17500, 114301,
    68058, 24352, 128596, 71116, 45185, 115181, 134089, 72796, 134109, 113185, 89740, 97507,
    134118, 346, 1309, 1104, 33762, 591, 134136, 8009, 101950, 100167, 44949, 70942, 91554,
    134158, 101958, 84354, 25579, 7452, 134170, 64325, 18331, 134185, 100748, 134203, 125084,
    34242, 127400, 78682, 97880, 45081, 24302, 38604, 134221, 39989, 28645, 43456, 107037, 120632,
    112330, 86253, 120649, 44993, 68833, 29216, 91639, 98149, 97544, 120872, 7502, 617, 117554,
    118295, 100405, 43573, 114927, 118256, 120814, 124985, 60083, 121140, 71430, 134237, 134254,
    134258, 134285, 28532, 19213, 109223, 53160, 43445, 34579, 117757, 127785, 1915, 127523,
    99377, 134289, 120409, 121269, 46483, 134315, 23042, 134332, 97565, 127480, 68487, 125637,
    134341, 134363, 134383, 134387, 114998, 101169, 73898, 32686, 10532, 102003, 11700, 11765,
    32352, 102650, 134404, 134423, 120838, 119353, 134437, 115319, 134461, 127564, 134479, 134487,
    121846, 2880, 122292, 52040, 98008, 96158, 42249, 125312, 134509, 121940, 125342, 46733,
    134524, 101673, 117817, 52585, 9410, 134535, 134555, 96549, 11105, 134565, 92675, 68864,
    102856, 134588, 134604, 26756, 47027, 10175, 2435, 108988, 125705, 44020, 66997, 39073, 2489,
    118744, 134622, 107354, 84767, 128872, 60680, 134633, 127143, 100817, 127951, 47226, 121664,
    54260, 122187, 127512, 118780, 73281, 8718, 134652, 1674, 134657, 96269, 121286, 134672,
    121395, 134697, 11821, 134715, 46120, 81209, 101112, 117827, 20058, 106763, 47414, 134733,
    41408, 61162, 134745, 115541, 134764, 134778, 117885, 120432, 100500, 40106, 33855, 121979,
    127616, 121499, 68168, 3862, 44034, 127898, 134797, 66240, 40148, 53100, 10456, 53170, 127725,
    134808, 121628, 134819, 122141, 96369, 134838, 127964, 86108, 121683, 134863, 134875, 134888,
    134908, 134923, 134931, 134957, 115929, 88359, 134972, 103305, 12414, 134989, 134998, 116074,
    42131, 135020, 135033, 135048, 103457, 135064, 109806, 128000, 122419, 128020, 55127, 128045,
    135080, 135088, 36170, 129019, 135114, 128066, 135123, 135140, 135152, 135172, 13112, 135194,
    129048, 135204, 122715, 122769, 135227, 116639, 5145, 118069, 135240, 100210, 135252, 119518,
    135270, 135282, 135310, 135317, 93716, 135337, 135346, 135371, 123009, 94003, 94027, 123078,
    135377, 128190, 135405, 135417, 56526, 135435, 97063, 123382, 120253, 135451, 80362, 135459,
    113290, 48975, 135483, 94563, 135500, 123714, 135508, 135525, 104689, 27581, 100240, 135538,
    128307, 117362, 101818, 43277, 128343, 135566, 111593, 123944, 135575, 6574, 135593, 49418,
    135604, 135616, 89011, 135635, 135649, 15882, 135669, 135688, 135698, 135721, 135728, 49898,
    95405, 135752, 97386, 135773, 135791, 128513, 105519, 124499, 135802, 95694, 50033, 97424,
    89537, 135817, 135825, 38446]
private theorem eq17 : m14 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [9, 45, 28, 16800, 25174, 68823, 67966, 23979, 100713, 135852, 17009, 39833, 115039, 161, 7041,
    97478, 7968, 128738, 7572, 31774, 40420, 34036, 112842, 112941, 135859, 63884, 247, 67980,
    135874, 43486, 42351, 95904, 120337, 42361, 135903, 375, 966, 31488, 120691, 72625, 120761,
    1217, 18049, 135908, 120730, 121838, 45703, 122264, 45363, 100189, 105933, 135924, 135942,
    96193, 17967, 998, 95995, 1073, 96008, 17971, 921, 903, 1292, 1174, 135963, 121773, 135969,
    117732, 28118, 92134, 2154, 125527, 2957, 45394, 79802, 9462, 40577, 121481, 92816, 10355,
    19432, 121536, 53375, 127464, 4104, 20479, 4518, 135998, 136013, 136024, 37073, 114883, 97199,
    136036, 43334]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [9, 45, 67966, 6822, 23979, 108755, 63925, 135852, 6895, 31774, 135859, 7055, 59172, 22596,
    59346, 7016, 17223, 17009, 17163, 25128, 17967, 96131, 7348, 117576, 40420, 135884, 59417,
    966, 7572, 95904, 112941, 120691, 72625, 67980, 29457, 105823, 128738, 34036, 136053, 120730,
    247, 17276, 135903, 96193, 18241, 31945, 69094, 136072, 97478, 17092, 59980, 43486, 31488,
    7784, 69013, 903, 18049, 25916, 42351, 135963, 102452, 117732, 9661, 125247, 108026, 81177,
    60437, 136086, 19766, 33797, 10964, 46990, 23108, 135924, 127464, 39297, 95995, 1073, 96008,
    7192, 1174, 127162, 18078, 120390, 121727, 31681, 92134, 128897, 2154, 25785, 2181, 136099,
    43961, 92206, 3050, 11064, 136116, 35486, 102443, 101222, 9462, 136134, 92816, 10355, 19432,
    42391, 53375, 20479, 109903, 136152, 136013, 108292, 21154, 93922, 136163, 136176, 120270,
    136192, 97199, 97736, 136220, 136225]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [28, 16800, 100713, 6822, 25174, 68823, 17009, 44192, 136242, 86159, 67980, 120656, 161, 80774,
    63884, 375, 59421, 72755, 45041, 51086, 40420, 7572, 59608, 96006, 43486, 1028, 32077, 136271,
    1136, 136287, 61197, 87406, 95995, 903, 127162, 72803, 125028, 120691, 100189, 121366, 69468,
    32054, 128813, 96207, 119190, 18356, 921, 112339, 18078, 120730, 120337, 121773, 136300,
    91968, 42459, 3693, 92081, 46545, 79802, 105943, 19220, 136307, 42677, 40577, 35524, 106002,
    24768, 10567, 128826, 96035, 7184, 80721, 136329, 1645, 128897, 125527, 120998, 23339, 2309,
    121919, 122316, 121391, 46058, 128949, 47061, 20188, 10355, 121536, 128997, 121047, 19468,
    115762, 136338, 136354, 93424, 128655, 53397, 127464, 136376, 88300, 122403, 136386, 136404,
    136427, 4518, 127218, 83502, 136446, 29325, 136163, 136462, 123117, 128167, 56496, 123225,
    136477, 120270, 128258, 123702, 129137, 136487, 128710, 117437, 117440, 136496, 128424, 72308,
    129198, 43334, 41838, 124244, 124323, 136514, 128507, 58521, 128550, 136540]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [45, 39816, 68783, 6822, 44225, 63925, 108755, 100713, 97478, 97618, 44452, 29151, 59172,
    105823, 107149, 50422, 50382, 63790, 50511, 135884, 17163, 136242, 31774, 31241, 67980, 59285,
    17276, 59346, 101922, 59980, 25128, 17092, 17967, 7572, 1136, 7348, 59608, 120351, 117576,
    97977, 63884, 22596, 96193, 72755, 59481, 7823, 44265, 60048, 18356, 18049, 29194, 31945,
    33797, 46990, 31488, 136271, 72915, 76924, 78004, 68436, 125028, 117732, 81177, 45361, 101984,
    19766, 128933, 92645, 46202, 136552, 99624, 135924, 128655, 29476, 120390, 136300, 136568,
    119967, 136579, 136596, 119884, 128897, 3693, 2154, 136620, 46545, 79584, 121391, 101191,
    136625, 72510, 93209, 28233, 52768, 136650, 136658, 102443, 47061, 9462, 136134, 35524,
    115753, 47632, 11720, 71709, 39297, 115853, 103336, 136683, 136427, 5134, 93922, 136176,
    120270, 49055, 123702, 114883, 97736, 136487, 95053, 102045, 136694, 136712, 67803]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [45, 6822, 22215, 6845, 33548, 72359, 67958, 29134, 97478, 115037, 95823, 22303, 50308, 17223,
    63925, 97618, 17163, 22651, 22477, 31774, 63860, 59285, 40775, 40230, 22728, 7055, 59172,
    33633, 17276, 17092, 31241, 108755, 67980, 63790, 63978, 22596, 135884, 460, 59417, 6869,
    64025, 59346, 59980, 134054, 18356, 72442, 79615, 42238, 76924, 17500, 125084, 134170, 33724,
    68058, 25128, 17967, 136732, 33762, 7348, 31866, 31945, 31873, 97977, 97507, 68833, 134221,
    28645, 136053, 78682, 60097, 99000, 136738, 97522, 25916, 100405, 81141, 59481, 101681,
    117576, 33671, 97880, 96193, 44993, 29216, 18331, 18049, 7502, 107037, 43908, 97906, 84354,
    117554, 64295, 1104, 33746, 38637, 7653, 59963, 19213, 97565, 136752, 46733, 102003, 998,
    95995, 31488, 34579, 60048, 97544, 120390, 102452, 136777, 91930, 71428, 101984, 96158,
    134332, 19766, 134341, 51602, 79638, 99549, 136792, 47414, 101169, 11076, 102410, 107965,
    3754, 10077, 35524, 118744, 92988, 32352, 68093, 72915, 17748, 119353, 117714, 8684, 119967,
    8491, 9661, 136579, 127785, 136801, 108026, 1647, 134237, 120409, 101645, 52040, 136818,
    134254, 98008, 109223, 9812, 96185, 26070, 66818, 26114, 101673, 71466, 134387, 101112, 10964,
    9426, 101123, 68864, 96643, 20246, 3761, 26819, 32635, 136846, 44008, 134838, 47632, 128655,
    96035, 68428, 7192, 136300, 78398, 117732, 115319, 127523, 1570, 99377, 1589, 92134, 2154,
    45361, 25785, 92045, 92073, 136861, 92206, 92280, 96453, 101030, 86609, 52585, 20058, 90762,
    32291, 136879, 96549, 101191, 134565, 93209, 136895, 52768, 136903, 47027, 120432, 96351,
    100500, 42527, 3786, 99624, 109350, 136134, 136924, 136936, 96790, 68168, 19402, 69350,
    101737, 96369, 11708, 121683, 71709, 134863, 20494, 93149, 134908, 136945, 88359, 136970,
    103336, 136683, 134998, 64646, 136987, 135064, 109903, 135080, 136152, 137005, 137008, 135114,
    137038, 137046, 101754, 137056, 137075, 108292, 137093, 100210, 137116, 80195, 110673, 135337,
    93922, 137127, 137137, 5481, 136163, 135435, 97063, 137152, 94116, 120270, 137178, 101374,
    135459, 94338, 137195, 137205, 117138, 101460, 94563, 137225, 123702, 137234, 136487, 101894,
    100240, 137250, 101818, 137265, 137293, 95053, 95064, 95098, 137308, 137316, 137332, 137349,
    137360, 49816, 137378, 33428, 101569, 95694, 50033]
private theorem eq22 : m14 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [9, 6803, 54, 6895, 64005, 24046, 137395, 127371, 17256, 127114, 126867, 22708, 39989, 7572,
    95904, 7784, 72625, 29457, 22614, 7252, 34036, 17864, 34522, 40420, 120691, 125247, 43934,
    7016, 137421, 118295, 134423, 120838, 71116, 7797, 136072, 135963, 60450, 96526, 73898, 38604,
    96008, 91639, 96219, 34338, 96131, 96021, 86253, 120730, 124985, 10839, 2880, 97989, 134285,
    134524, 101663, 117817, 9410, 101165, 35486, 137439, 10155, 101222, 43671, 10175, 2435,
    127898, 43996, 135924, 10355, 19432, 134622, 42391, 53375, 10693, 4157, 116125, 122403,
    137443, 128045, 110003, 21154, 123714, 136225, 97219, 137467]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [31747, 33940, 50284, 39816, 6813, 54, 64011, 6895, 24046, 22315, 126867, 40420, 127371, 91500,
    22614, 59608, 33607, 7252, 50661, 95904, 91739, 65903, 101622, 59555, 34522, 29457, 96008,
    96021, 91979, 2941, 24642, 9292, 96526, 2435, 43996, 53375, 72755, 59640, 7797, 100154, 96219,
    33691, 25587, 100969, 91886, 2880, 60450, 134285, 8572, 71249, 42249, 137481, 92360, 101663,
    92393, 96503, 93161, 101165, 11105, 101222, 53835, 67014, 31741, 71314, 93645, 21154, 137502,
    137507, 67693, 95105, 95159, 102045, 15773, 135728, 105404, 137520, 95343, 137538, 95524]
private theorem eq24 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [44119, 39816, 54, 33940, 17256, 100713, 44225, 64005, 50511, 50422, 50382, 22614, 137395,
    127114, 22708, 120351, 98764, 135842, 126867, 44452, 137421, 101922, 126785, 101936, 59608,
    39989, 7572, 34522, 101622, 29457, 134423, 24302, 25579, 120490, 120838, 118256, 59640, 64134,
    50661, 59555, 68436, 86253, 100969, 24642, 117817, 26159, 101165, 127898, 134797, 134622,
    47226, 101974, 72755, 100154, 121816, 71395, 2880, 3693, 92063, 24395, 137558, 47295, 137576,
    134524, 65485, 92645, 64245, 71314, 115753, 11720, 4140, 115853, 109806, 128020, 128045, 5145,
    137585, 49055, 123714, 97736, 27581, 137507, 135566, 102045, 128507, 105519, 137603]
private theorem eq25 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [50284, 39816, 27935, 6813, 16853, 33940, 25118, 100713, 17256, 22315, 44225, 50422, 63884,
    44452, 50511, 101936, 101922, 91500, 33607, 22616, 7572, 59608, 98764, 101958, 68436, 50661,
    24302, 118256, 30965, 112949, 120351, 65903, 100969, 9871, 7797, 33691, 96131, 59555, 17864,
    17770, 101622, 9013, 32192, 71249, 40671, 137626, 11826, 98364, 101974, 72755, 50852, 31348,
    50869, 7668, 25587, 135963, 71395, 91979, 92063, 99412, 98240, 24395, 99479, 45867, 24642,
    9288, 92360, 92393, 65485, 102756, 101165, 28233, 67014, 66567, 90032, 109429, 137643, 71314,
    115753, 32755, 4157, 137648, 5573, 137502, 97736, 33878, 101493, 102045, 15773, 16040, 128507,
    95524]
private theorem eq26 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c27c0 : List Nat :=
  [59089, 44109, 64933, 72357, 52, 44117, 95800, 127371, 50308, 101922, 77912, 44163, 31186,
    91502, 86159, 120508, 120515, 59216, 78277, 127114, 207, 33586, 17256, 44379, 7167, 44406,
    44192, 50382, 22583, 118689, 39854, 7452, 124911, 50701, 137677, 44558, 44600, 137689, 50941,
    59539, 65139, 117604, 44727, 137696, 72803, 65185, 81141, 137721, 113155, 137737, 124936,
    91865, 137750, 128753, 44838, 60282, 1264, 137762, 80751, 32077, 44920, 129330, 45041, 60097,
    137787, 60245, 97920, 81053, 80774, 137800, 45009, 100154, 45187, 101974, 1164, 86202, 114275,
    44856, 125060, 137816, 44993, 71116, 136271, 18356, 137839, 120872, 134423, 118279, 128625,
    120825, 60079, 112372, 89687, 101950, 96241, 107096, 45629, 127545, 134289, 137852, 2818,
    91968, 125518, 125527, 100999, 137860, 97597, 137880, 137899, 137917, 96439, 137929, 126918,
    121576, 10499, 134806, 89937, 137939, 78113, 10772, 96913, 82605, 118353, 120390, 121111,
    137961, 79886, 117718, 125436, 121758, 117747, 136578, 137979, 86304, 137986, 46417, 1645,
    138000, 125477, 127815, 45703, 60911, 60922, 45750, 138029, 138041, 46517, 125561, 125572,
    45846, 138049, 138076, 138089, 79802, 121366, 138108, 92267, 19220, 80883, 84876, 46680,
    138124, 128949, 138134, 138145, 78069, 138164, 138176, 138198, 46220, 47527, 101204, 136650,
    138216, 126964, 65521, 121063, 61197, 127725, 122090, 100881, 138228, 90152, 138252, 138271,
    138273, 90162, 47207, 10669, 11720, 85773, 138298, 130146, 119946, 4140, 61362, 71378, 51496,
    121797, 125223, 84656, 117617, 64211, 138318, 77228, 138334, 45733, 52040, 52054, 138351,
    2278, 127825, 51761, 46570, 138359, 100792, 91906, 125613, 138382, 122316, 121391, 126944,
    127591, 46058, 121940, 138394, 89866, 80016, 138409, 138423, 9965, 52658, 138434, 47397,
    47414, 138452, 81854, 3074, 117863, 138474, 81245, 120058, 138492, 80036, 138502, 66479,
    46974, 2418, 125800, 71631, 122108, 122125, 121595, 107085, 71672, 127951, 122360, 127964,
    122374, 4072, 128826, 60716, 138521, 125870, 125413, 121773, 86383, 25993, 138537, 138544,
    138565, 46630, 52535, 46120, 138583, 66853, 137624, 118505, 93227, 119024, 122169, 138599,
    122199, 79135, 136683, 138615, 4187, 138626, 138647, 138659, 138673, 138695, 138709, 138735,
    138746, 138753, 138778, 138786, 109806, 138802, 82900, 138827, 138838, 126053, 126076, 138860,
    127218, 126097, 36406, 138873, 130927, 138891, 138901, 138913, 127022, 138928, 126167, 138954,
    128665, 126188, 120179, 90461, 138972, 128128, 79671, 122812, 138979, 138994, 122838, 27294,
    139010, 128675, 139029, 139042, 139066, 139077, 139103, 139114, 139121, 139147, 13785, 139167,
    139178, 139188, 47903, 5134, 79295, 139215, 135240, 139228, 131269, 139246, 131379, 139263,
    131431, 139275, 139292, 139301, 128703, 126249, 139313, 139328, 139349, 123225, 139360, 5536,
    139388, 139396, 123320, 123351, 116994, 80263, 120243, 139411, 139437, 104196, 48678, 68924,
    139446, 113105, 139463, 139483, 136192, 131998, 62954, 139502, 139511, 139532, 139539, 139552,
    48806, 137195, 139573, 139591, 139606, 139628, 139646, 139663, 139664, 139682, 124008, 15439,
    126476, 139697, 126518, 139718, 127273, 128409, 139728, 139752, 128424, 139760, 139783,
    124118, 139796, 139822, 124137, 129158, 129194, 139838, 139845, 139869, 139873, 49287, 139902,
    49321, 139905, 49344, 139926, 128465, 139946, 139957, 139976, 139993, 140006, 100293, 101511,
    87120, 140029, 140039, 133282, 140055, 140066, 140095, 140107, 49799, 133453, 87210, 140113,
    140131]
private theorem eq27c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0)
  c27c0 = m27c0 := by decide +kernel
private noncomputable def c27c450 : List Nat :=
  [140158, 128550, 58653, 127293, 133788, 140161, 133837, 84038, 58765, 89487, 140178, 126682,
    140194, 126692, 140217, 133925, 84252, 127102, 124695, 126759, 124755, 140239, 59035]
private theorem eq27c450 : m27c0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0)
  c27c450 = m27 := by decide +kernel
private theorem eq27 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 1, 2) (1, 1, 0) (c27c0
  ++ c27c450) = m27 := (fastChain eq27c0 eq27c450)
private noncomputable def c28 : List Nat :=
  [42310, 40407, 97478, 100713, 118215, 40241, 87406, 63884, 44265, 39833, 78551, 90, 115039,
    89670, 63862, 84407, 29457, 43399, 140247, 127121, 44416, 44310, 59454, 126785, 68823, 161,
    41104, 44254, 527, 120558, 140265, 51236, 140281, 34242, 120649, 51214, 126809, 140303, 71056,
    76940, 1028, 119793, 32001, 140312, 68013, 140332, 7825, 134118, 59367, 98162, 45265, 78004,
    129397, 97491, 45603, 95953, 73141, 38730, 1376, 129293, 96035, 86051, 120773, 45173, 134221,
    59518, 125316, 88221, 82508, 118256, 44933, 44949, 45121, 985, 45166, 97544, 125156, 126903,
    8508, 125263, 85702, 101020, 96459, 28233, 39211, 96193, 31509, 86187, 125109, 45136, 125093,
    60789, 81707, 125215, 140344, 125548, 140355, 125134, 86330, 121926, 51597, 125342, 125637,
    125659, 32467, 89846, 86535, 125678, 46107, 140379, 80010, 79653, 11104, 115541, 73876,
    125786, 65268, 82079, 40160, 109517, 88300, 140394, 127184, 122244, 86164, 91431, 125440,
    125178, 117738, 29950, 125188, 125247, 9113, 2812, 19071, 100809, 140413, 8816, 60884, 2167,
    121256, 121269, 121884, 100832, 140420, 120998, 125309, 47308, 45885, 121023, 140440, 121300,
    121341, 24649, 125617, 46663, 129626, 46762, 140460, 9375, 69287, 70376, 46797, 19998, 53626,
    140464, 82189, 46148, 140493, 101137, 101177, 3728, 140504, 61725, 98033, 89908, 136552,
    41426, 35453, 86721, 70403, 140523, 122073, 125371, 112418, 24469, 93379, 62024, 125827,
    125842, 2570, 73720, 74140, 32721, 122223, 82608, 103004, 96395, 134989, 140531, 140556,
    140571, 140588, 140593, 74748, 110185, 128118, 79213, 126139, 122715, 126150, 122773, 13367,
    4973, 4988, 140619, 140634, 122822, 127066, 140652, 140656, 13608, 140672, 140700, 140713,
    140729, 47876, 140744, 140758, 140776, 140786, 123175, 140802, 140817, 123213, 56526, 126263,
    126279, 140839, 140859, 123944, 140878, 126454, 126534, 140890, 140907, 140918, 140940, 49630,
    140950, 140973, 83717, 140978, 140997, 141009, 141038, 135721, 141055, 124420, 124445, 141065,
    124480, 126650, 41932, 105704, 124582, 126711, 124653, 50168, 50204]
private theorem eq28 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 3, 4) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [16800, 28, 24008, 39817, 22477, 31436, 124864, 78324, 24274, 70563, 18338, 124968, 16941,
    126829, 126844, 8043, 86592, 6869, 1044, 86066, 1231, 141077, 43511, 136242, 141103, 38622,
    1088, 903, 1898, 125142, 121047, 47174, 141118, 993, 95995, 96006, 1204, 43499, 44983, 81476,
    59687, 60309, 1136, 121729, 2710, 34948, 89777, 69487, 73541, 121557, 32713, 35693, 2605,
    38695, 35225, 101856, 141135, 141137, 83170, 86979, 5033, 122859, 141153, 124623, 141179,
    141192, 58934, 90626, 126731, 42294]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 7, 8) (1, 1, 0) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [16800, 28, 40854, 40276, 22477, 63943, 24274, 124864, 124968, 70563, 6869, 120539, 91554,
    86592, 124848, 95874, 1088, 1044, 43511, 121047, 60630, 128854, 119190, 43486, 86066, 903,
    1231, 141211, 69487, 20394, 128997, 32713, 125393, 95894, 993, 95995, 1104, 1136, 121729,
    114314, 127564, 73541, 60616, 35693, 38695, 53416, 122652, 127242, 141221, 122859, 123256,
    132803, 124499, 127323, 124623, 141179, 58934, 126731, 42294]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 5, 8) (1, 1, 0) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat := [6791]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 7, 8) (1, 1, 0) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [6791]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 5, 8) (1, 1, 0) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25018, 27935, 100713, 24047, 44265, 136242, 87406, 22614, 40854, 68823, 89670, 6869, 22477,
    44229, 63884, 44385, 40775, 44310, 63943, 120539, 127421, 64005, 59320, 63862, 59454, 141234,
    120490, 134089, 91554, 134185, 100740, 127340, 84354, 141253, 51383, 790, 8050, 106398, 8310,
    91788, 80708, 96006, 141273, 89740, 96207, 96035, 45121, 45261, 73141, 78004, 101958, 101681,
    119190, 68833, 44949, 98149, 98162, 97544, 91700, 82494, 53416, 141289, 95953, 24302, 43445,
    118256, 45247, 141211, 136329, 8508, 71095, 99404, 1970, 46536, 101020, 125659, 115541, 28233,
    73876, 141302, 115656, 128854, 54260, 122223, 74179, 47673, 103004, 141321, 45081, 18223,
    72755, 95894, 1189, 125093, 129558, 119353, 118780, 127769, 121814, 2122, 3693, 2167, 121269,
    100832, 136818, 127213, 100189, 120984, 32467, 125678, 29815, 25841, 10944, 73423, 69519,
    134733, 101177, 61725, 52702, 136625, 86088, 92675, 141333, 69320, 134604, 2400, 141352,
    88183, 128997, 136354, 84767, 73677, 121628, 11708, 71680, 86108, 32721, 118295, 100405,
    114314, 125454, 125215, 9670, 9113, 42459, 100809, 8816, 141367, 121856, 121884, 92081,
    120998, 45899, 121286, 134315, 117640, 23042, 101725, 141384, 128933, 127608, 125342, 134341,
    134715, 141395, 85723, 101112, 115533, 3728, 141420, 130274, 99033, 122073, 100817, 128891,
    122141, 122158, 102003, 3563, 47226, 127977, 127992, 88412, 116074, 74665, 141438, 116153,
    116162, 85779, 141450, 130592, 122583, 128091, 13112, 141466, 87518, 128118, 126139, 122715,
    4848, 122769, 55585, 83472, 4963, 141483, 140619, 140634, 122822, 127066, 140656, 141494,
    140700, 101771, 80140, 141513, 141522, 141542, 140776, 21385, 135377, 123213, 94092, 135417,
    56526, 141559, 123256, 123288, 48495, 123401, 108709, 48526, 123442, 5681, 94128, 119525,
    128240, 128258, 132009, 128710, 132803, 141583, 136496, 49185, 129172, 128435, 128449, 141587,
    141606, 97276, 135604, 140890, 141619, 135649, 140973, 141637, 133436, 49816, 141650, 128538,
    124420, 76519, 124499, 126663, 90586, 124653, 50194, 124785]
private theorem eq33 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 1, 4) (1, 1, 0) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [16800, 28, 40407, 42310, 97478, 40241, 118215, 40276, 39833, 120558, 29206, 527, 43511, 120649,
    44254, 126809, 34242, 128613, 32001, 51214, 70563, 127121, 43456, 91639, 1136, 95874, 45603,
    45136, 45166, 45265, 1376, 18078, 71056, 128596, 69487, 125786, 121047, 44933, 1104, 120848,
    120773, 125109, 1248, 125156, 121729, 125178, 117738, 125247, 125548, 45827, 125309, 45885,
    121023, 121300, 125637, 86535, 86777, 112418, 82508, 73720, 129774, 74136, 88300, 82608,
    127184, 141676, 128167, 140802, 126279, 123998, 141055, 126650, 124582, 124623, 124664,
    124802]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 3, 8) (1, 1, 0) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [17113, 29206, 117534, 39833, 27949, 68371, 161, 126785, 17244, 1340, 141681, 120649, 44254,
    78551, 95937, 84407, 1136, 120558, 119005, 43511, 95995, 91836, 527, 7823, 34242, 128790,
    120656, 32001, 993, 1326, 43456, 44495, 134118, 68058, 80703, 91639, 115181, 128775, 95874,
    29216, 96115, 25916, 50821, 128613, 78682, 60780, 134764, 122187, 47693, 34114, 1104, 40317,
    45166, 65171, 18078, 79710, 129397, 128596, 125247, 71430, 2900, 134258, 19213, 114403, 28215,
    11880, 121047, 19523, 134633, 77410, 127143, 127930, 113955, 112455, 100167, 120773, 985,
    96238, 121140, 125178, 127748, 1915, 2796, 136596, 68357, 98207, 2880, 2252, 98240, 24395,
    32455, 140420, 45827, 121023, 121300, 129440, 96158, 98023, 34800, 46733, 129912, 35359,
    115698, 46202, 70403, 134588, 93245, 127172, 86777, 118338, 129774, 93110, 12414, 116060,
    135064, 36388, 129048, 129057, 93473, 135282, 131392, 128167, 56496, 123559, 128277, 123579,
    141702, 132705, 63336, 123998, 132937, 141722, 141738, 129225, 126650, 129232, 124623, 124664]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, 1, 8) (1, 1, 0) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [6791]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 3, 8) (1, 1, 0) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [6791]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 1, 8) (1, 1, 0) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [6791]
private theorem eq38 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 3, 4) (1, 1, 0) c38 =
  m38 := by decide +kernel
private theorem sp38 : fastSparse 18 24 m38 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [6791]
private theorem eq39 : m27 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, 1, 4) (1, 1, 0) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c40c0 : List Nat :=
  [100713, 39816, 72359, 101922, 44181, 95823, 40775, 50422, 44225, 44250, 50382, 59168, 50511,
    67980, 97824, 120508, 127340, 22614, 44452, 50526, 63862, 80703, 17256, 95937, 68371, 120327,
    43438, 45081, 101974, 96035, 118256, 33746, 141758, 45247, 97536, 96115, 137839, 141764,
    118673, 134089, 125052, 59608, 137721, 100748, 141253, 118295, 128625, 107037, 91554, 44505,
    84354, 43445, 1189, 141784, 126809, 97906, 59481, 7823, 120351, 45261, 70942, 59555, 124911,
    136732, 18331, 64134, 59539, 128790, 78682, 60097, 45108, 120707, 141799, 51086, 64325,
    120649, 128596, 24302, 141820, 18356, 96063, 7502, 101958, 51354, 73131, 141836, 114301,
    117604, 25355, 98764, 59963, 134118, 68058, 96402, 134136, 119793, 125028, 44723, 100405,
    91788, 96238, 101681, 72755, 120390, 120364, 89749, 129810, 141853, 119550, 2743, 60809, 8766,
    52000, 136596, 115187, 128897, 100809, 141864, 77032, 19213, 138108, 121391, 96175, 81678,
    118780, 114314, 119967, 117789, 129498, 117804, 117747, 2765, 60386, 121816, 71395, 80790,
    101707, 141881, 91963, 1970, 127545, 61441, 107949, 3693, 45729, 97565, 46643, 109223, 125342,
    134341, 68860, 141894, 61067, 129547, 129556, 119353, 136568, 71378, 64379, 127769, 96241,
    137852, 127564, 141913, 101043, 24395, 141934, 134258, 45827, 46536, 60989, 91906, 127573,
    105943, 125659, 89841, 9871, 114398, 90930, 117817, 52585, 138583, 115689, 134387, 120432,
    93271, 71510, 120089, 141941, 141954, 117891, 141971, 141984, 125723, 71284, 115753, 100316,
    107836, 142004, 54162, 136354, 142023, 102003, 142044, 68202, 11720, 128655, 86108, 142053,
    112455, 81290, 96942, 115672, 93110, 47693, 142068, 38914, 45632, 142091, 115226, 142106,
    136861, 51769, 45899, 121286, 142127, 142130, 134315, 117640, 129475, 126944, 142145, 101097,
    33803, 137626, 47414, 134733, 142164, 92645, 101177, 96587, 115698, 46202, 114515, 138502,
    130027, 130274, 92718, 96643, 99033, 134604, 11880, 19331, 96680, 92457, 26222, 35524, 68150,
    96790, 130288, 109374, 96812, 130058, 92472, 119913, 44034, 128985, 92911, 101240, 85008,
    68885, 136846, 142184, 142197, 137643, 119922, 142211, 35132, 142230, 128997, 119041, 122073,
    121557, 142252, 64552, 136338, 60616, 134808, 61218, 100831, 11708, 47226, 10708, 142267,
    53416, 138298, 113955, 121683, 108094, 101856, 118330, 47295, 142279, 96158, 100794, 129912,
    85723, 140493, 142297, 120010, 32519, 46877, 118505, 61736, 92661, 120042, 120062, 120074,
    52730, 47535, 114553, 141420, 141356, 142315, 134778, 117885, 47076, 3835, 101836, 93295,
    142331, 112554, 53194, 127930, 65615, 26365, 142336, 93149, 142362, 99234, 73425, 117841,
    86088, 142371, 130033, 69318, 52768, 66479, 142394, 47061, 127885, 100856, 65564, 61210,
    118353, 109602, 142410, 115853, 142419, 54644, 134923, 142434, 134931, 142459, 142470, 12414,
    136683, 4195, 116074, 64646, 74665, 141438, 142487, 142509, 67149, 142517, 142540, 54955,
    116157, 116162, 142547, 69714, 135064, 142569, 142576, 122419, 142596, 142622, 136427, 130699,
    122476, 137443, 128045, 142630, 135080, 71843, 142643, 109972, 142656, 142672, 142698, 116216,
    142706, 142726, 142738, 130811, 142753, 83040, 135114, 68223, 142775, 142794, 142808, 130817,
    142820, 142833, 142863, 118038, 142873, 142893, 142901, 142924, 142935, 142953, 138827,
    126053, 142967, 142991, 122637, 143000, 143012, 129057, 143030, 143054, 143059, 122680,
    122715, 143076, 143097, 143110, 127022, 122740, 122769, 62478, 143134, 126188, 143140, 143158,
    143183, 55653]
private theorem eq40c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  c40c0 = m40c0 := by decide +kernel
private noncomputable def c40c450 : List Nat :=
  [71968, 143191, 143204, 13579, 143222, 62587, 116434, 143244, 139066, 110413, 143251, 143270,
    116519, 143293, 143304, 143319, 131183, 143338, 143357, 143367, 131226, 118069, 114780,
    137093, 135240, 143384, 143396, 131271, 135252, 62616, 143412, 143432, 143448, 143467, 131371,
    143472, 78253, 70844, 143502, 143518, 143535, 106161, 48138, 103894, 143543, 143567, 143572,
    143598, 143615, 101312, 143624, 143633, 143663, 36988, 143677, 68291, 48306, 72030, 143688,
    143708, 143724, 143735, 56228, 143755, 143769, 143783, 143801, 143816, 143830, 118786, 143853,
    143862, 143873, 128152, 143891, 123005, 67427, 143912, 136462, 143933, 143946, 143959, 129088,
    143977, 21385, 143999, 144000, 135377, 144023, 56496, 116922, 144034, 144048, 127250, 144078,
    144090, 21446, 78259, 139374, 48416, 144109, 144126, 136477, 48549, 144140, 120253, 119525,
    144147, 129104, 144164, 48581, 104196, 114938, 120270, 128279, 144178, 144204, 144219, 94225,
    144236, 144248, 132009, 139532, 144271, 101779, 144275, 137195, 144303, 112642, 80485, 144315,
    132347, 49055, 123636, 144334, 144336, 144354, 123702, 114883, 144383, 123714, 129137, 132442,
    144392, 137234, 136487, 144406, 101894, 144417, 115085, 144441, 144454, 100240, 94744, 132622,
    120299, 144479, 144492, 94795, 144510, 101818, 43277, 100944, 144526, 144543, 144556, 144571,
    108523, 144577, 132705, 111591, 144598, 63316, 37696, 117437, 144617, 144626, 144651, 144665,
    144676, 144689, 117440, 111612, 144718, 128409, 144735, 136496, 94974, 144738, 144752, 105063,
    128467, 49360, 144780, 144788, 135604, 133048, 63453, 101511, 144812, 133182, 140890, 144818,
    144832, 144854, 144877, 133320, 144891, 144904, 144913, 144937, 144957, 137360, 49816, 144961,
    16040, 144980, 111870, 49860, 145002, 49872, 95401, 145010, 145032, 67803, 101905, 145046,
    145056, 128513, 145082, 145097, 58297, 101569, 145111, 145135, 21916, 145149, 145165, 145177,
    145184, 114130, 145202, 145228, 145245, 141738, 58653, 22003, 145252, 124542, 145270, 145283,
    145302, 145319, 145337, 95694, 145359, 145363, 97446, 145382, 145396, 50113, 145416, 145426,
    16770]
private theorem eq40c450 : m40c0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1,
  0) c40c450 = m40 := by decide +kernel
private theorem eq40 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -1, 2) (1, 1, 0)
  (c40c0 ++ c40c450) = m40 := (fastChain eq40c0 eq40c450)
private noncomputable def c41 : List Nat :=
  [6822, 54, 44119, 68783, 33526, 64933, 31186, 63790, 127114, 117534, 24047, 65022, 40854, 361,
    120515, 59320, 136242, 50308, 6869, 127371, 63884, 22453, 145447, 105823, 120539, 384, 63943,
    120490, 29151, 127421, 22708, 44385, 64005, 44310, 44265, 66051, 134109, 29613, 28027, 128613,
    65185, 105884, 32077, 91836, 1264, 34157, 127384, 117554, 86253, 124999, 105856, 134076,
    44379, 44993, 24124, 34579, 44558, 129417, 51224, 96207, 119190, 1028, 29194, 90899, 118231,
    136287, 50701, 113155, 31807, 23220, 145467, 60282, 134221, 145482, 72803, 134185, 119005,
    127400, 117593, 41067, 41341, 18223, 1160, 91531, 137737, 78004, 125084, 68436, 80721, 91612,
    124936, 89740, 68833, 96006, 1104, 29216, 91865, 112372, 120825, 44600, 50767, 97507, 95894,
    91700, 106398, 80820, 95953, 136271, 18162, 140312, 60780, 102678, 128835, 134479, 68357,
    145500, 32455, 134332, 128949, 10473, 80708, 33762, 136329, 117692, 127732, 125188, 28742,
    2818, 64211, 134237, 127802, 101984, 136818, 120960, 125572, 98008, 141384, 46058, 101020,
    99584, 35515, 145514, 134622, 129698, 106439, 71631, 53301, 54229, 118338, 54260, 145525,
    93451, 39297, 134423, 120838, 125089, 79624, 136300, 125215, 121797, 2796, 9113, 98207,
    120409, 145548, 134254, 137558, 127213, 46545, 138359, 138565, 98264, 145556, 92342, 101673,
    46120, 134383, 113403, 52702, 3074, 136552, 81237, 102429, 46210, 77360, 26756, 53776, 100500,
    145578, 99602, 145588, 127645, 66997, 128973, 109385, 29265, 134797, 96872, 52307, 10312,
    118744, 145606, 82494, 128854, 128872, 18793, 134633, 119024, 138273, 122158, 3563, 11765,
    128826, 141321, 145617, 136578, 119884, 127815, 23339, 145632, 34800, 101725, 145661, 51887,
    134524, 134715, 25841, 9965, 78069, 96549, 96572, 98033, 136625, 138474, 72510, 26171, 47511,
    28233, 136650, 81251, 79057, 128813, 92820, 145672, 19371, 130219, 127898, 54508, 145688,
    2489, 44008, 3943, 103066, 61963, 101737, 101250, 127692, 10499, 53209, 127725, 121628,
    121097, 145698, 122141, 145719, 127964, 93424, 85773, 145742, 130146, 145745, 4187, 116060,
    135020, 145774, 145785, 118603, 130592, 109806, 128000, 136386, 145801, 136404, 55067, 125960,
    145811, 4635, 145832, 128053, 83058, 145841, 127218, 145867, 116351, 4848, 145880, 83472,
    120161, 74959, 145888, 93473, 141494, 101771, 80140, 141522, 93539, 145907, 145935, 5134,
    145949, 145962, 100210, 110592, 67324, 145972, 131379, 145989, 43067, 146010, 146018, 94027,
    126249, 104104, 146038, 48495, 146056, 136192, 146074, 146083, 113290, 117138, 48984, 101444,
    94542, 94563, 123689, 146111, 129123, 146119, 98559, 132517, 146132, 117349, 146154, 139591,
    128352, 15439, 128392, 146172, 141583, 146186, 118198, 139783, 97276, 141722, 141619, 133227,
    146194, 133282, 135649, 141637, 133385, 146209, 15926, 133436, 76315, 146231, 58079, 126556,
    111848, 79554, 95419, 111920, 146248, 146265, 135773, 129209, 105519, 146281, 146301, 146314,
    146332, 95560, 133642, 133650, 84006, 146349, 58521, 146357, 146369, 146389, 129225, 146411,
    146421, 126682, 126688]
private theorem eq41 : m40 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -1, 4) (1, 1, 0) c41
  = m41 := by decide +kernel
private noncomputable def c42 : List Nat :=
  [44109, 59089, 95800, 22215, 22583, 29206, 59216, 161, 126867, 87406, 27949, 128753, 44192,
    43511, 22477, 17244, 44406, 34114, 1136, 7935, 78277, 17529, 50821, 71116, 80751, 44949,
    91639, 45041, 120814, 134158, 19468, 86159, 100154, 44838, 141211, 34242, 137762, 129397,
    121111, 29933, 71095, 99404, 134764, 101950, 100167, 44856, 98130, 60309, 60079, 137787,
    97920, 114342, 60789, 146434, 91968, 42459, 2880, 92081, 47308, 79802, 122316, 134509, 114403,
    80036, 73877, 2400, 65521, 53270, 122187, 95874, 50561, 43456, 121758, 121773, 121140, 1915,
    19060, 1674, 125527, 138334, 120998, 129440, 45436, 127480, 138145, 52658, 61725, 3092,
    126918, 127172, 130099, 127699, 61197, 93347, 96369, 129774, 10772, 82605, 141289, 146457,
    79135, 138645, 141450, 146467, 138786, 122583, 13112, 146493, 131334, 131392, 131431, 128167,
    94092, 94097, 128193, 32981, 123401, 80263, 123583, 68924, 131951, 146498, 139628, 128710,
    124008, 15457, 132860, 128435, 97263, 135635, 140066, 135669, 133354, 49799, 124499, 85599,
    146527]
private theorem eq42 : m41 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -1, 8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [44, 24009, 29134, 22215, 176, 22596, 97618, 95800, 118215, 108755, 437, 68798, 16965, 102094,
    114172, 7031, 6991, 22303, 7150, 137421, 59354, 126867, 143, 25128, 27949, 17092, 17155,
    59405, 97491, 17965, 31241, 59285, 59982, 50821, 45041, 17529, 50661, 117576, 97977, 97934,
    22477, 63925, 34114, 101936, 43422, 17384, 296, 60048, 60309, 18049, 25579, 42360, 3343,
    10420, 70737, 38637, 34338, 120814, 39989, 28645, 129397, 127748, 99377, 61479, 1728, 43960,
    96453, 146533, 93209, 125705, 2459, 96900, 129774, 69013, 42193, 121758, 2880, 128917, 96269,
    146557, 45867, 47308, 129440, 98023, 129609, 134509, 96430, 121394, 93192, 3092, 52247, 73877,
    136903, 99624, 33855, 127616, 109350, 146563, 121499, 10193, 68168, 109018, 54217, 4033,
    32352, 32748, 27114, 146585, 146599, 118396, 5214, 131334, 114809, 131431, 93698, 117020,
    104323, 146609, 48975, 97263, 133354, 124186, 111817, 95484]
private theorem eq43 : m41 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -3, 8) (1, 1, 0) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 24 m43 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [31752, 44, 44109, 59089, 22583, 29206, 27935, 25018, 95800, 137405, 59216, 77912, 91502, 50400,
    44192, 118215, 993, 141683, 50821, 143, 78277, 91595, 72725, 108588, 146626, 22477, 44294,
    27949, 137411, 80751, 79710, 118689, 31944, 97920, 146654, 44406, 70737, 44903, 137762, 33968,
    60048, 45152, 137816, 146661, 137787, 99404, 114364, 138351, 1730, 2278, 138537, 146533,
    146679, 59982, 101936, 59986, 100154, 7975, 91641, 45024, 45095, 25565, 44856, 44838, 1571,
    42459, 68103, 99479, 120998, 45867, 46604, 146698, 122316, 146704, 96453, 138145, 61097,
    52658, 52247, 115537, 2400, 138216, 10702, 62094, 47673, 141289, 120238, 93698, 146725, 80263,
    75472, 146751, 146764, 49799, 146777]
private theorem eq44 : m41 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -1, 8) (1, 1, 0) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 24 m44 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [31752, 44, 27935, 25018, 22215, 97618, 22596, 137405, 50302, 143, 146626, 50414, 16965, 63925,
    17155, 50393, 59382, 59216, 59354, 31241, 59982, 50661, 118306, 97977, 78277, 137421, 17240,
    44903, 118689, 50821, 108588, 137762, 33968, 27949, 28048, 102094, 141683, 72725, 137787,
    146788, 44294, 146654, 59405, 101936, 60208, 146809, 29559, 42360, 118215, 59285, 17965,
    70737, 80751, 18233, 60048, 40317, 29476, 44838, 79710, 146823, 61479, 112363, 18580, 43960,
    146698, 109061, 19868, 96453, 125678, 146533, 64245, 3343, 10420, 43749, 32352, 141289,
    100154, 91641, 45024, 45095, 50569, 141211, 60079, 146834, 81176, 92063, 99479, 45867, 129440,
    66184, 45956, 138382, 98023, 70880, 61097, 52658, 79734, 117863, 52247, 115537, 136903, 47099,
    53833, 73967, 146853, 109018, 10702, 62094, 146864, 120238, 146893, 114809, 123009, 62803,
    104323, 146609, 146498, 112773, 97263, 146905, 146764, 105326]
private theorem eq45 : m41 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -3, 8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [44, 22215, 6822, 33548, 6845, 33526, 27927, 68783, 118215, 91500, 117534, 63790, 6869, 59382,
    22596, 108755, 59354, 63884, 63978, 143, 22453, 17092, 40854, 33607, 64025, 50414, 16965,
    72400, 59405, 59285, 25128, 97618, 27949, 22303, 22651, 63925, 137421, 17240, 17181, 50308,
    22728, 17155, 17965, 145447, 60309, 33691, 42238, 79615, 38637, 134221, 29613, 72477, 28027,
    145467, 31241, 59982, 34579, 129325, 70971, 50661, 117554, 117576, 42360, 70976, 29216,
    125084, 68436, 146915, 117651, 100969, 18144, 41067, 146788, 40317, 91700, 43908, 17384,
    72422, 117593, 97977, 118752, 101936, 68833, 1104, 60048, 60282, 90899, 95859, 81141, 50767,
    91612, 97507, 23238, 22915, 44993, 50852, 76924, 17834, 60780, 117692, 136801, 2796, 118338,
    70737, 100154, 7975, 91865, 18049, 33762, 8483, 127732, 99377, 134237, 98207, 61479, 99467,
    32453, 109061, 98023, 137576, 101673, 101165, 73877, 108971, 99584, 53813, 98364, 47611,
    52908, 42279, 100524, 3943, 146937, 39297, 28076, 34338, 59797, 52421, 102678, 119864, 127523,
    9113, 118716, 134479, 120409, 112363, 98008, 134332, 45438, 100995, 98264, 96430, 51853,
    141384, 19868, 121394, 51610, 136752, 66818, 81209, 129935, 71466, 47440, 61703, 118530,
    29265, 26819, 66531, 66567, 32635, 118744, 52323, 117906, 101737, 43749, 129698, 4033, 145719,
    129774, 95874, 28621, 50569, 115305, 117732, 112472, 129852, 92063, 45380, 45395, 101984,
    136818, 99479, 1728, 45867, 66184, 108620, 134509, 92342, 40671, 96453, 61083, 29815, 101112,
    96549, 117774, 3074, 98033, 101191, 35406, 93209, 47483, 146957, 146969, 96631, 28233, 136903,
    146990, 100500, 99624, 145588, 109350, 136134, 10193, 147006, 92919, 10312, 90032, 85115,
    61963, 71314, 54237, 93424, 62079, 145742, 32748, 130146, 96956, 117920, 147011, 71781,
    147029, 147045, 4473, 130721, 147060, 116235, 147085, 116351, 4848, 93473, 101771, 137075,
    102021, 100210, 93591, 131315, 131334, 147096, 131431, 147115, 118127, 147124, 122922, 146018,
    116819, 94003, 137152, 117020, 147148, 99129, 104323, 146056, 147158, 146498, 147168, 48808,
    112773, 147197, 94563, 132404, 104624, 43234, 118411, 137250, 147201, 101493, 137265, 146186,
    118198, 97263, 147217, 146905, 147244, 147263, 133227, 133385, 105326, 146231, 124186, 111817,
    147274, 23847, 129209, 146301, 147291, 147296, 84006, 147319]
private theorem eq46 : m40 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -3, 4) (1, 1, 0) c46
  = m46 := by decide +kernel
private noncomputable def c47 : List Nat :=
  [54, 24009, 44119, 16853, 361, 95800, 176, 7150, 22708, 7031, 6991, 63943, 135842, 120539,
    64005, 115053, 97934, 136242, 137395, 437, 135884, 97491, 124864, 96193, 17529, 78004, 50821,
    118247, 73051, 28048, 120838, 18223, 29194, 127371, 95953, 134423, 17577, 17442, 28645, 7348,
    22967, 99000, 89740, 65379, 134524, 134715, 134383, 96872, 66590, 92988, 3563, 34114, 118279,
    95995, 136777, 134487, 1626, 3710, 32434, 47308, 46545, 92206, 127593, 32291, 93192, 23108,
    134797, 24732, 96900, 54217, 47709, 147330, 141450, 109806, 118396, 147346, 145935, 5214,
    67324, 131379, 114809, 147360, 48984, 141637, 133436, 105519, 95484]
private theorem eq47 : m46 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -5, 8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [6813, 24009, 67966, 50284, 33940, 16853, 65823, 95800, 361, 40762, 176, 7031, 22477, 7150, 437,
    96193, 115037, 97491, 40230, 63945, 17529, 50821, 115053, 118231, 28645, 7348, 95953, 18223,
    31348, 107924, 99000, 25342, 97934, 52974, 50964, 72442, 17442, 118306, 59819, 118247, 31849,
    78398, 32192, 71249, 52132, 107965, 54435, 122331, 34114, 118279, 50869, 30965, 7653, 7668,
    31362, 65379, 51929, 102697, 117617, 91941, 92134, 1626, 2154, 32434, 92090, 92206, 146698,
    26070, 86609, 129994, 102756, 32291, 93192, 26743, 68168, 115432, 109429, 24732, 92988, 71714,
    115813, 54841, 141450, 55340, 118396, 32807, 114809, 147391, 94116, 49172, 49836, 147393]
private theorem eq48 : m46 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-1, -7, 8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [31752, 50274, 44119, 50302, 22708, 24047, 135842, 120490, 361, 120539, 136242, 64005, 118689,
    78004, 50821, 18233, 33968, 28048, 63943, 25925, 72725, 73051, 31849, 78277, 137762, 125678,
    50393, 223, 135884, 134423, 120838, 95894, 50964, 32077, 146809, 18499, 146698, 35515, 113935,
    41341, 96006, 91641, 72915, 118426, 119812, 118306, 137787, 140312, 89740, 145500, 46545,
    120420, 53558, 134715, 81229, 146533, 134383, 61097, 52658, 79734, 80966, 52702, 117863,
    46210, 147422, 73967, 52954, 118734, 134797, 96872, 52307, 92988, 53364, 10702, 146864,
    147434, 119602, 131379, 62803, 105106, 140066, 133410, 133436, 49836, 95356]
private theorem eq49 : m46 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -5, 8) (1, 1, 0) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 24 m49 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [2, 16853, 6813, 24009, 50284, 44119, 22714, 50302, 24047, 136242, 40762, 78277, 115037, 120490,
    63943, 17529, 40230, 25925, 7348, 118689, 118247, 25342, 98922, 17442, 73051, 28048, 91641,
    119812, 65379, 51933, 92090, 26556, 81229, 46210, 113935, 10702, 34114, 50964, 95995, 17577,
    72442, 118426, 31362, 99000, 79624, 147448, 102697, 18499, 32192, 145500, 51565, 99439, 46545,
    32291, 11066, 117863, 70908, 26743, 53776, 96854, 118734, 115432, 106088, 92988, 115813,
    147459, 147473, 109693, 145745, 116110, 27132, 116192, 116262, 55340, 118396, 147346, 147391,
    62803, 117308]
private theorem eq50 : m46 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -7, 8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat := [6791]
private theorem eq51 : m40 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -1, 4) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R00.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [6791]
private theorem eq52 : m40 ||| fastAccum 5865 maskTab 15 pool (0, 1, 3) (-3, -3, 4) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R00.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,3,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,1,4) (1,1,0) R00.union m1 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,7,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,5,8) (1,1,0) R00.union m4 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,3,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,3,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,1,8) (1,1,0) R00.union m9 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,1,4) (1,1,0) R00.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-1,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-3,4) (1,1,0) R00.union m14 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-1,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-3,8) (1,1,0) R00.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-1,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,1,3) (3,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-5,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-7,8) (1,1,0) R00.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-3,4) (1,1,0) R00.union m14 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,1,3) (1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done29 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,7,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,5,8) (1,1,0) R00.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,3,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,3,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,1,8) (1,1,0) R00.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,1,4) (1,1,0) R00.union m27 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done38 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,3,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,1,4) (1,1,0) R00.union m27 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq39
    sp39
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done33
    done38 done39
private theorem done42 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-1,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-3,8) (1,1,0) R00.union m41 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq45
    sp45
private theorem done41 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-1,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq41 done42 done43
    done44 done45
private theorem done47 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-5,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-7,8) (1,1,0) R00.union m46 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq50
    sp50
private theorem done46 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-3,4) (1,1,0) R00.union m40 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq46 done47 done48
    done49 done50
private theorem done51 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-1,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (0,1,3) (-3,-3,4) (1,1,0) R00.union m40 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R00.flagTab_ok eq52
    sp52
private theorem done40 : Certified 17 23 dirs17 dirs23 (0,1,3) (-1,-1,2) (1,1,0) R00.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done46
    done51 done52
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done40

theorem complete : Certified 17 23 dirs17 dirs23 (0,1,3) (0,0,1) (1,1,0) R00.union 0 :=
  done0

end Sun273568.Quad.Geo2.R00.PosZ
