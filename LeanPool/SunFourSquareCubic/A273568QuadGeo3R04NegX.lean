/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R04Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R04.NegX
/-- Packed bitset 0 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask0 : Nat := sunMask% [
  "f5fcf4f138f011fcf1f3b8f0033cf02bbafaf5fcf4ff3af70138f0b9bff96d7ff5ddfcfc8138f401f8f0f9",
  "b8fcf9fafe2f3ff209b8f1ffffffff3aff9fb8f90fb8f80f3cf82fbefa5ffdf4fff8f40f38f0afbff90f38",
  "f2ffffff0f7ef44f7cf40f3cf01ff8f4ffffff0fb8f166fcf4f038f4b8fcff21b8f4227cf4ffffff74fcf4",
  "ff38ffa8b8fce8bffdffffff647cf420f8f42078f428fff6f0fff42f3ff6afb8f4ccfcfcfefcfcdcfcfdcd",
  "fefcfefcfceefffedffcfffffcfceefcfcefffffccfcfccffcfccdfcfcccfcfccffcfecdfcfceffffecffc",
  "fcfffffff038f6b038f121b8f0223cf0fffffff4fcf4fff8f42138f0a8bff9223af2647cf420f8f4ffffff",
  "aaf8f820f8f62f3ff22cb8f04ffcf4f0fcf0f2fef341bcf14f3efc62beff54fcf4ffbdfd5f3cf0edbffdff",
  "ffff447cfc403ef440fcf0623ff253fdf5ffffff48bcf076fef7f47cf554fcf5fffcf91a7cf1ffffff54fe",
  "f5ff78f55878f1ffffff1078f1ffffff1078f5f078f199fff930f8f5bffffb3afafb44fff7f2fff2f0b8f3",
  "03b8f302bdf233bffa5ffcf6ffb8fe08b8f2afffff0fb8f244fdf6f0b8f622faf601b8f680f8f62fbff208",
  "b8f2effcf4fff8f83f7ff13ff9f12ffcf02ffafe7ffcf5fffff42ffff0afffff2f7af0ef7cf4ff7bffff7d",
  "f52f78f02ff8f62f7ff22ffff854fcf4f67ef6d47ff577fef6567ff476fefefffffffffcfc547cf4ffffff",
  "55fcf4df7cfc767ff6547df4547cf476fef67ffff75cfcf5e4fffcf03ff8757ffd21bff8ffffff22bffb74",
  "fffeff3ffc20bff8a8bff9283ff86f7ffc303ffc203ff8313ffd21fffc2f3ffa2fbffag109/4fef4ff3af0",
  "f03ff1fffffffabef8f2befaf4fef4ff3af4ff3afff8bff9f1fff1fcfefcf13af4f8faf0f03ff0f0faf4ff",
  "fff6fffef4fcfffff8f8fff9b8fffdb8fffa3efffbbffffffcffff78fffc7cfff8g11/cfcfff838fffc7ff",
  "fff3afff8fcfffffffff8b8ff44fdf4f03df0547df52fbfff133df122bffa54fdf6ff3ff4803df0e8bff92",
  "13df0ccfdfc003df4g12/22fff7afbffa0abdf0ddfdfdffffffdcfcfd99b9ff8abcf8aabafaffffffffb8f",
  "c88b8f9bdbfff88b8f8eefeff89b8fe88b8f888b8f8acf8fdafbffa88f8f8f4fdf4f8fff410fdfd01fdf48",
  "afdfc23ffff54fdfffffdf400fdfca8fffd10fdf444fff402fdf600fff444fdff00fff42fffff4cfdf4edf",
  "cfcf9b8f0fffffff1b9f123fcf0f3bafe75fefcffb8f421b8f0ffffffa9b8f865fcf4f1baf421b8ff29bff",
  "131f8f72fbff629b8f46cfcf4fc38f41838f509b8fc0a3dfcfffffffcfef4fff8fc8f38f4affffd0a3af44",
  "c7cf50938f4083cf40878f408f8f42f3ff64cfcfc44fcf4ffffff1438fff5b8f0063cf426bafa55fdf5ff3",
  "ffffcb8fffcbff90538f1447cf41438ffffffff66fef6cdfcfcafbffa8cb8f066fff6f039ff30b9f923bbf",
  "22f3df0a6bbfaf4fff4ff3bfc6039f2acbff93139f1647df5a03df42039f02039f0ffffff2f3ff228b9ffd",
  "5fdfdf039f89039f9a3bffaaa7df8ffffffd4fdfeffffff8039f8a8bff9af3bffc57dfcc439fe803bfc883",
  "9f8ffffffef7ffe88bbf8ccfcfcfcfcfcbabafb89b9f88bfcf8aabg11/bafeafb8f8ffffffaabafffcfcfd",
  "ccfcfe88b8fc88b8f888fcfcbfbffbf8b8f8fffffff138f0dfbcf951b9f163bcf0ffffff77fef7ff38fc45",
  "7cf4ffffff63faf2457cf44138ff4378f04178f451fff46f3ffffffff45dfdf5fd7df5f139f111b9f1f33f",
  "f333bffb5dfdf5ff3bf51139f1f9bff91139f9557df5333bf71139f11139f1bffbf73f3ff35dfdf546fcf4",
  "f0b8f010b8ff01b8f002bcf023fafa54fcf4ffb8ff00f8f0a8bff904b8f046fcf400b8f402b8f488f8f9ff",
  "f8f42fbff208b8f85ffff4ff3aff1f3af11ffaf11f3ef0bffeff5ffef4ff3af41f7af0bfbff91f3af0ff7e",
  "f41f3af4ff3af03f3afffffaf53f3ff21fbaf05ffdf5f47cf4ffffff45fff4cefcfc66fefedcfefcff7ff4",
  "f47cfcg12/547cf4fc7cf4f4fcf4c4fdf444fcf46f7ff6ffffff4ffcf4ff3ff2ff7cf52fbaff8f3cf02fba",
  "ffdffcfcffffff0f38f0effffdffffff4f7cf40f38f41f3ff10ff8f40ffcf66f3ff22ffaf2g108/"]

/-- Packed bitset 1 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask1 : Nat := sunMask% [
  "f5fcf4f138f011f8f1f1b8f0033cf023bafa55fcf4ff3af70138f0a9bff9457ff5cdfcfc0138f401f8f0f9",
  "b8f8f9f8fc2f3ff209b8f1ffffffff3aff9fb8f90fb8f00f3cf02fbafa5ffdf4fff8f40f38f0afbff90f38",
  "f0ffffff0f38f44f7cf40f38f00ff8f4ffffff0fb8f164fcf4f038f4b8f8fd21b8f4223cf4ffffff74fcf4",
  "ff38ffa8b8fca8bffdffffff647cf420f8f42038f420fff4f0fff42f3ff62fb8f4ccfcfcfcfcfcdcfcfdcd",
  "fcfcfefcfceefffedffcfffffcfcccfcfcefffffccfcfccffcfcccfcfcccfcfccffcfccdfcfceffffecffc",
  "fcfffffff038f03038f121b8f0223cf0ffffff74fcf4fff8f42038f0a8bff9223af2647cf420f8f4ffffff",
  "a8b8f820f8f42f3ff228b8f04ffcf4f0fcf0f2fef341bcf14f3cf062beff54fcf4ffbdfd4f3cf0e8bff9ff",
  "ffff447cf4403cf440fcf0623ff251fdf5ffffff48bcf076fef7f47cf554fcf5fff8f9127cf1ffffff54fc",
  "f5ff78f51078f1ffffff1078f1ffffff1078f5f078f198fff910f8f5bffffb3afaf344fff7f2fff2f0b8f3",
  "01b8f302bdf222bffa5ffcf6ffb8fe00b8f2afbfff0fb8f244fdf6f0b8f622baf200b8f200f8f62fbff208",
  "b8f26ffcf4fff8f83f7ff13ff9f12ffcf02ffafa7ffcf5fffff42f7ff0afffff2f78f06f7cf4ff7bffff7d",
  "f52f78f02ff8f42f7ff22ffff054fcf4f67ef6547ff577fef6567ff476fefefffffffffcfc547cf4ffffff",
  "54fcf45f7cf4767ff6547df4547cf476fef67ffff75cfcf564fffcf03ff8747ffd21bff8ffffff22bffb74",
  "fffcff3ffc203ff8a8bff9203ff86f7ffc203ffc203ff8313ff921fffc2f3ffa2fbff8g109/4fef4ff3af0",
  "f03ff1fffffffabef8f2bafaf4fef4ff3af4ff3afff8bff9f1fbf1fcfefcf03af4f0faf0f03ff0f0faf4ff",
  "fff2fffef4fcfffff8f8fff8b8fff9b8fffa3efffabffffffcffff38fff838fff8g11/cfcfff838fffc7ff",
  "fff38fff8f8fffffffff8b8ff44fdf4f03df0547df52fbfff133df122bffa54fdf4ff3ff4003df0a8bff90",
  "03df0ccfdfc003df4g12/22fff7afbffa08bdf0ddfdfdffffffdcfcfd89b9ff8abcf8aabafaffffffffb8f",
  "c88b8f9b9bfff88b8f8eefeff88b8fc88b8f888b8f888f8fdafbffa88f8f8f4fdf4f0fff410fdf501fdf48",
  "afdfc22ffff54fdfffffdf400fdf4a8fffd00fdf444fdf400fdf400fdf444fdff00fdf42fffff4cfdf4edf",
  "cfcf1b8f0fffffff1b9f123bcf0f3bafa75fcf4ffb8f421b8f0ffffffa9b8f865fcf4f1b8f421b8ff21bff",
  "121f8f52fbff229b8f04cfcf4f838f41838f509b8f40a3df4fffffffcfcf4fff8f40f38f4affffd0838f44",
  "c7cf50838f40838f40838f408f8f42f3ff64cfcf444fcf4ffffff1438fff5b8f0063cf026bafa55fdf5ff3",
  "ffffcb8fffcbff90438f1447cf40438ffffffff66fef6cdfcfcafbffa0cb8f066fff6f039ff3039f123bbf",
  "22f3df022bbfa74fdf4ff39f42039f0a8bff93139f1647df52039f42039f02039f0ffffff2f3ff228b9ffd",
  "5fdfdf039f89039f9a3bffa823df8ffffffd4fdfcffffff8039f8a8bff9af3bffc47dfc8039fc8039f8803",
  "9f8ffffffef7ffe88b9f8ccfcfcfcfcfcbabafb89b9f88abcf8aabg11/bafe8fb8f8ffffffaabafffcfcfd",
  "ccfcfc88b8f888b8f888f8fcafbffbf8b8f8fffffff138f0dfb8f951b9f1433cf0ffffff77fef7ff38f445",
  "7cf4ffffff63faf2457cf44138ff4138f04138f041fff46f3ffffffff455fdf5f57df5f139f111b9f1f33f",
  "f333bffb55fdf5ff39f51139f1f9bff91139f1557df5333bf71139f11139f13ffbf73f3ff35dfdf544fcf4",
  "f0b8f010b8ff01b8f002bcf022bafa54fcf4ffb8ff00f8f0a8bff900b8f044fcf400b8f400b8f088b8f9ff",
  "f8f42fbff208b8f05ffff4ff3aff1f3af11ffaf11f3ef03ffaff5ffef4ff3af41f3af0bfbff91f3af0ff7e",
  "f41f3af4ff3af01f3afffffaf53f3ff21fbaf05ffdf5f47cf4ffffff45fff4cefcfc66fefedcfcfcff7ff4",
  "f47cf4g12/447cf4f47cf4f4fcf444fdf444fcf46f7ff6ffffff4ffcf4ff3ff2ff7cf52fbaff0f3cf02fba",
  "ffdffcfcffffff0f38f0effffdffffff4f7cf40f38f41f3ff10ff8f00ff8f42f3ff22fbaf2g108/"]

/-- Packed bitset 2 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask2 : Nat := sunMask% [
  "g117/affbffaff7ffcfeffffff3ffefa7ffff6fffef63ffaf2bffffb9ffff6ffffff9ffeffffffff1ffef2",
  "1ffcf6g13/7fffff4fffffafffffdfffff2g11/4g11/8fffffcg11/4fffff0fffff8fffff8g22/ddfdfcff",
  "fffffefeffedfffcffffffeffffedffffffffcfceefefeffffffcefffcffffffcdfcffecfefceffefeddfd",
  "fdffffffcffcfcfffffff9f8ffbbfbffffffffabfffefffffffdfffdffffffabfaffe9fff9abfffefffefc",
  "a9f8ffffffffabfcfaa9f9feffffffbfffff4ffff7f0fcfffafeffe7fef74ffffe66fefff4fff6fffdff5f",
  "fef6fdg10/74fefec1fefffffeff62fff673fff7ffffff4ffcf677fff7f4fcf57ffeffffffff5afff5ffff",
  "ff54fff5fffcf57afaf3g11/5ffffff90f8fffcfefdffffff30f9g11/bfbd5fffff3fffff3ffff77fffff7",
  "ffff33g16/1dffffbfffffdfffff5dfffff1ffffbfffff53ffff9g11/9fffffeffdf4ffffffbfffff7ffff",
  "5fffff42ffafeg11/42ffff0ffffffaffff4fffffffffbfffffffdffffff2ff8ffffffff6ffffc5ffdf6f7",
  "fef7ffffff77fff657fff677fefefffffffffdfeddfefeffffffd5ffffdffefef7fffffdfffefffffff7ff",
  "f6fffffffffcf7fdfffcf8fff97fffff6ffffcffffff3efffb7dfffefffffca8ffffaffff9affffd7ffffe",
  "bafffffafff83bffff29g10/affffag109/dfffffffafffeg17/afffffcfffffffefffffafff8fffffdfff",
  "ffefefff9fafffffffff9fffffcfag11/efffdfffff8f8fffbfafffffffffafffffbg17/cfffff8g11/cfe",
  "fff8f8fffcfffffffag17/efffdfdfff0ffff76g10/33ffff66ffff75g10/b8fffffdffffa1g10/e6fdg14",
  "/22g16/ddfdfffffffffefefffdfdff8bfffdeefffefffffffffcfc8afaf9fdffff88fffdffffff89ffffa",
  "cfaf898fffcacfffdffffff8ffff8g108/edfdfefbfaf3g12/67fff6f3fafe75g10/21faf2g11/efffffff",
  "1ffffa9faff3ffff339fff7ffffff6ffcf6fdfdfcfefbffbafbffffffff8afffcfffffffcfffcfffffcdff",
  "ffcfffffffbfffdfeffff89f9ffabffffaafbg14/cffdfc5ffff7ffffff3ffffffffcfe8fffff2ffafa7ff",
  "ff7g18/9fffffdffefe9ff8ffffffff6ffefecffcg11/cf267fffef6ffffbafbff6fffff2ffffcfffffffc",
  "fffdfffffc60fffaacffffb1fffd74fffdedfdffa8fbf831g16/2ff9fffdfffff9fffffaffffefffffeag1",
  "0/dg11/d9g10/effffffdffffccffffe8ffffc8g16/cg12/dfdfdbffeffedfdfcaffffdag14/efebffef8f",
  "fffffaffffffdfefdfdffffadfefcaffdf8adfffdfffffffffdf8fffffffff9f9ffffff7ffdfd6ffffcg15",
  "/dfc4ffffcffffffeffffedffffcefffffeffbf94ff9ff5ffffeg12/dffdfdfffdf7fffbff7ffdf5fffff7",
  "ffffff5ffff5fffff51ffbf3fffff99ffffd5ffffdbffbffbffbf95ffdf5fffbf7ffffff5ffdf5f7fffff7",
  "fffff3fffff7fff7f3fff7f3fffbf7fff7fffffff3fffbg11/7fffff7f7fffffbfffffbg22/dg11/7g11/d",
  "g11/dg11/5g23/dg29/dfffff5ffdf5f4fcf5ffffff65fff4cefffc77fffffcfffcfffff4fffefcg12/56f",
  "ef4fcfcfffcfefcd5fdf57dfdf5g12/cg10/7ffffff7fffffcffffe2ffaffdg11/8ffaf6g12/5ffef68g11",
  "/4ffdf60ffcffffffffaffafag108/"]

/-- Packed bitset 3 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask3 : Nat := sunMask% [
  "g120/bfffff7ffeg14/7g17/bg10/7fffffffffeffffffff7ffeff7g42/ag11/eg17/eg11/eg17/ag139/e",
  "ffbffbg43/beg11/effeffffffffeffeffeg11/bg14/effffffffeffff77g12/efff7g24/7effffeffefff",
  "ffeffffffff7g24/7fff7g25/7fff7g65/bg18/77fffff7g40/7g17/73g16/bg23/7ffff7g36/effff7g24",
  "/6g24/7g10/77g41/7g29/7g27/b7g23/7g17/efffffeg22/b7g17/bffffbg163/bg59/bfffffffbffffff",
  "fffbg29/ag31/bg189/eg45/bg115/bfff7g12/77g10/7g44/bff7g35/bffbffffffffbag11/eg23/bffff",
  "feffffefffffafffffeafbg32/bg11/bg59/efffffeg16/bg15/bff6fffff3g12/eg23/3ffff7fffffefff",
  "ffbffbfbf3g16/bffbfffffffffbg10/effffffbg34/eg11/efffffefffffeag34/bfffffefffffbg35/eg",
  "23/eg22/bg11/bg60/efffffeffbfbeg41/7ffff7g12/7ffff7g17/bffffff7g11/bfffff7g30/7g15/7f3",
  "g199/ef7g54/7ffff7g18/7g28/7ffffff7g52/7g12/7fffff7g11/bffffbg108/"]

/-- Packed bitset 4 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask4 : Nat := sunMask% [
  "g120/bffafffffffeffffff7ffeg13/effffffbffffbfffff6ffffffdffeffffffff7ffff25ffdg21/cfff",
  "ffafffffdg17/6g17/eg11/eg53/efefffdfffcg23/efefefeffffffdefffcffffffddfdfffdfefcfffefe",
  "ddfffdg19/dfcg14/bg23/bbfeg17/efcg12/bffcfefdfdfeg21/dg13/7dfffff7g17/7g17/7g23/7g11/d",
  "ffdfffffffff5fffffffeg21/5g35/dfefffdfefffffffff5fdg21/7g11/7g10/37g16/3g17/7ffffff7ff",
  "ffbg52/5fffff5g17/cfffff3g11/4g17/dfffffffffcg13/dfffffffffeg20/7ffeg13/eg12/ddffffdff",
  "efeg11/eg21/cf7fffffffcffff7g10/cffffff3efffb7ffffefffffcbfffffbffffbfffffd7ffffeg12/3",
  "fffff7dg10/bffffag117/bg41/bfffffffffdg11/dg17/dg23/afbfffbfbg39/ag17/cfdg155/efffffff",
  "fdffffdfeg15/ebffbfbfffffffbg10/dfffffbcffff9ffffcfcfffdffffff9ffff8g132/7ffff7f7ffff7",
  "5g35/7fffffdffff7ffff7g12/7ffdf7g120/bg11/bfffff3ffffb7ffff7g33/dffffffff7g22/3fffffff",
  "6fffffag10/3ffffdfffffffcfffdfffffd7afffbfffffffbffff76fffffdfdffb9fbfd3g17/3ff9g15/eg",
  "58/dcfffffeffffdg17/dg14/dfdbg11/bffffdg18/bffffag19/dfffffdfefcbffdf9fdfffdfffffffffd",
  "fafffffffff9f9g11/dg23/cfffffeg12/dffffcfffffffffbf9dff9ffdg348/4fffdfffffff7fff6dffff",
  "dfffffffdfffcfffff4fffefeg12/56fef4fcfffffdfefcdffff5g69/bg19/7g15/df7fffdg122/"]

/-- Packed bitset 5 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask5 : Nat := sunMask% [
  "g120/bffeg17/eg13/7ffffffbg10/7g18/7ffef37g18/7fffff6fffffag11/6g11/6g17/eg11/eg53/efe",
  "g45/eg19/eg38/bffbg71/eg27/7g11/7fff7g13/7fff7g24/77g22/77g10/7ffff7f7fffff6fff7g13/eg",
  "11/6fff7fffff7g17/7g41/bg19/7fffff7ffffbg35/7g11/bfffff7g46/7fffffffffeg31/7g24/7ffeff",
  "ffffff7fffff7g10/7g11/7fffffffffeg81/effff7g17/befffb7g29/7g16/b7g17/bffffbg223/afffff",
  "bfbfffffffffeg29/ag173/efeg15/eg29/eg16/bffafffffffffeg10/bffffbg119/7g12/77g10/77g46/",
  "7ffff7g12/7ffff7fffffffeffffbafbfffffffffeg11/eg23/bg16/bg41/3g17/bffffb7g47/7g22/3fff",
  "ffff6fffffafbffffffff7g12/eg16/bffffffbffff77g10/bffbfbg18/3ffbg15/ag11/eg94/bg68/efff",
  "ffffbg17/bg11/bg69/bff7ffbff7g28/7g24/7ffff7fffff7g11/bffffff7g11/bg256/7g11/7feg21/7g",
  "18/7ffff7g17/7g48/bffag50/7ffff77ffeffffffffbffbg110/"]

/-- Packed bitset 6 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask6 : Nat := sunMask% [
  "g129/efefffffffffefffffff6fffefeg17/6fffffffffeg17/df6g19/dfffffbfffffdfffff6g11/6g11/",
  "8fffffcg11/6g155/9fcffbbg10/bbfffeg18/abfafffdfffdeffffffffefcf9f8ffffffffeffdffadf9fe",
  "ffffffbg14/cffffffffeffef77ffffe7ffffffcfffeffffff5ffefffdg10/7efefefdfefffffeff6fffff",
  "7ffff7ffffffdffcfefffffff5fdfdg12/dffffdffffff55fff5fffffd7bfff3g18/ddg16/37g15/bg18/7",
  "g11/3g17/3g17/7ffffff3g10/7fffffbg35/7ffff5ffffff3ffbfeg11/cfffff0ffffffeg14/bg14/2ff9",
  "g13/dg115/dfff9ffffffeffffcffffffbffffbg11/cefffffeffffdeffffdfffffeg11/abfffffag11/bf",
  "fffag117/eg27/efffffffefffffag17/efffffag15/efbg11/efffffffff9fcfffbfbfffffffffbg23/ef",
  "ffff8g11/cfefffcf8g39/bg17/bg11/dg11/cfffffdffffeg11/eefdg14/eeg40/9g10/efffffffffefc9",
  "afaf9fdg16/cfffffaffffag18/9ffff8g132/77fff7fffbff7g11/3ffbfbg19/3fffffffbffbg20/dg122",
  "/bg17/bffffbg39/9g17/dg11/dfbg12/bffbffefffffbffffcg11/dfffffceffffag11/dfffffdeffdffb",
  "ffbfabg17/bff9g15/bg11/bg10/dg11/d9g22/ccg10/cg17/dg12/dffffbfffffeffffebffffdg18/bfff",
  "faffffffeg12/dg10/afffffadfffdg11/8g11/bg11/dfffffcg17/ceffffcg12/dffffcfffffffffbfbef",
  "fbffdffffeg240/7g11/dg47/dg29/dg16/dg12/dffffc7g10/cfffffcfffefcg12/5ffef4g12/dffdff7f",
  "fff7g30/7fffffdg11/dg11/9ffbf7g18/9g11/5fffff1ffdffffffffbffffbg108/"]

/-- Packed bitset 7 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask7 : Nat := sunMask% [
  "g15/efffffeg11/eg10/7g15/efffffdffcfffffcffeffffffffcg14/effeg14/bffbg29/bffffffffbfff",
  "ffbg11/dg13/bfffdg11/9fb9fffffffff13affbbfefffdfeffeg14/dffff7effafbafffbbg15/aff8g15/",
  "5g10/bfb9g11/cfffefefffdfeg26/eefefffffffffdfdffffffffddfdffedfefffffcffcdg24/bcg14/ag",
  "23/af3effffffffaffffffffcg20/ag14/cfffffffff5fdfffffffffdg30/7g16/dfdfffffffff5g10/d7g",
  "10/dffdfffffffff57efffffeg21/dffffff7efffb7ag11/bfffffffffbfafff5fefffffffff5g13/effff",
  "fffff3g24/bg15/afbfffffffffaffffff5fffff9bfffa3ffffffbfffag13/bg36/eg29/bg11/bg41/eg14",
  "/dg35/dfffffdf7eg17/eg14/dffcfffffffff03g23/bg11/bfffffbfffffbffffdffffff7fffffbg16/5g",
  "133/afffbg17/ebefffeffffffbfffffbbg17/effffbag15/eg23/afbfffbfbfffdg12/bg11/7bffff7fff",
  "feg11/cfdfffebbg28/bg10/efffffeg16/eefffffeg10/eefffffabffffbg161/cg11/dg11/7fffffcfdg",
  "15/efffff4fdfff4fffffefffff4fffffffdffdg11/dffdfffffffffdfdg21/7fffff5g41/5g25/dffffff",
  "fffc39ffbafbffffffff8g23/affbffffffff8afbffff7fff8fbfffa8g22/cffdg26/bfffffbfbbg10/bg1",
  "1/bg11/7dffffb9g28/bg10/5fffffeg23/cg11/e3g12/bffff7ffffdbffff5fbffffbg18/9g26/ag12/eg",
  "10/afbfffffbg15/ccfdg10/bdg14/cg12/cfeffbafaffffffff8g19/bbffafbaffffffffaag10/ecfefff",
  "cfefffff9ff8g14/9fffffffff9fdg27/7ffffff3bffef7fffffffffe3fbffddfdfffffffff3fbfffff9ff",
  "f5g256/dg35/dg41/dg12/cg16/cffffff7fffffcg13/eg14/d5fcfffefcfff4g10/e6g66/3bg16/7cffff",
  "bg12/cg17/eg110/"]

/-- Packed bitset 8 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask8 : Nat := sunMask% [
  "g120/bffbg38/bfffffbg29/dg11/bff9fffffffff5fffffbfffffdg35/bg35/7g29/efefffdg59/dfefff",
  "ffdffddg25/cg14/bg23/bffeg17/cg35/cfffffffffdfdfffffffffdg49/dg20/dg14/dfffffffff5ffff",
  "fffeg21/dfffffffefffbfag27/dfefffffffff5g13/eg50/bg11/bg17/bg62/eg29/bg53/eg14/dg35/df",
  "ffffdffeg45/cg53/dg163/afffbg17/efefffeg13/bg17/eg45/afbfffbfbfffdg35/eg275/dg11/dg17/",
  "dfdg21/dfdg15/dfffffffdg17/dg33/7fffff5g41/dg25/dg140/bffbg35/dg45/7fffffeg23/cg11/eg1",
  "3/bg15/dfbg23/bg26/bg12/eg10/bg68/effbffeffffffffbg23/bffeffffffffbg18/dfefffffdffdg14",
  "/dfffffffffbg55/bffdffdg11/bfffff9fffdg347/cg16/dffffff7fffffcg13/eg14/dffcfffffffffcg",
  "11/6g67/bg17/eg17/dg17/eg110/"]

/-- Packed bitset 9 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask9 : Nat := sunMask% [
  "g15/efffffeg11/eg35/effffffffeg26/eg14/bg41/bg60/bfffffbg41/bbg47/bg120/eg40/7g39/eg14",
  "/eg118/7efffffeg28/7effff7g22/bg31/eg34/bg27/eg13/bg15/ag13/bg226/a7g23/bg11/bg11/bg17",
  "/bg150/bfffbg17/ebefffeffffffbg24/effffbg16/eg23/afffffbfbg16/bg11/7bfffffffffeg17/ebg",
  "29/bg10/efffffeg23/eg17/ag167/eg53/eg17/eg300/bg17/bg29/bg135/ag12/eg34/eeg41/efeffbaf",
  "affffffffag19/bbg15/eg11/efffffefeffffffffbg14/bg46/bbg14/eg20/bg357/eg16/eg12/eg31/ef",
  "ffeg16/eeg66/7g165/"]

/-- Packed bitset 10 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask10 : Nat := sunMask% [
  "g12/7ffcfffffeff7ffffc7ffeg14/cffcfcffffff6ffffdfffcfcdffeffeffffffffdfcfffeg11/eg14/9",
  "ff9g14/7g14/bffffffffbffffb7ffff7ffffffdg11/3ffdf3dffdg21/cfffcf8fffffdfffefffffdg11/c",
  "fffffff8fffff8fffdfffffff6fffdg17/ef4fffcg11/dg115/2f8feb2g10/22fff0fffffff6fdf4ffffff",
  "2bf8f1fefffde6fffff6fcf4f2f8ffffffffaff9fe26f9f6ffffffbff8g11/cfcffffffcdfef5effffc6ef",
  "eg13/d5ffcffedfffdffffff7efcfcfcfefffefeff6ffff67ffff7ffffffdffcfffffffff5fcfffffcffff",
  "ffff9bg10/55fffffffaff7bfag11/dffffffff99fag14/35f8ffffffff7ffefffffffff2g10/7ffffffbf",
  "fff3g17/2ag10/effffff6fffff2ffffeeffffafffffaeg10/bg14/8g13/dfffffffffbfefffdfdfffffcf",
  "ffff9g21/bg31/9g12/d5ffff7ffff7ffffff7g16/dddfdfdffffff55fff5dffffff7g10/5ffff577fff7f",
  "fffff5ffdf5fffffffag10/effffcffffffbffffbfffffefffffcaafffaa9fff9edfffcfffffebg11/bfff",
  "fdag11/bffffag117/af8fbg17/efefafefffefffffdfffbfffffffbfffffdfffefcfffafffefefafffff9",
  "fefafcg19/8f8fff9f8fffffeg23/afffefcfffcg17/efag39/afdf8dcfdffeffffffbfff9ffffffdcfffe",
  "fffffedcfdf8fafffffffffedffdfcccfdg44/ddfeffffffff8afffaaefafafffffffffbfc99fbf9fdg13/",
  "effcffeffaefffa9ffff8affaffffffff9ffaf8fffffff8fffcfffdfffdfff6fafffcfffffff4fdfffffff",
  "4fefffcf8fffff4fdfcf4fff4f2fffffefffefffdfff4fff4fffffffffdf6g24/77fff7fffbff75fffffff",
  "ff73df9fbg13/5fdfff3fbffffffffbffffbg12/7ffdf7g131/5ffffff3ffbfb7ffff5fffffffff9ffffff",
  "fb7ffdf57ffdf5fff9ffffffff7ffffffffdfdffffffbffff1fffffffafffff8ffffefffffaffff8ffffff",
  "fcfffcfffbfce8f9fafcfffdfffdfffeffffedfdffaefbfaag17/bff9g13/8baffffeffffeaafffaffffff",
  "feg10/aafffaaffffdg11/cccg10/8ffff8g12/dffffcfffffffcfffcbaffffeffffe8ffff8g18/affffaf",
  "fffffeefffffefffffcfffffefffe8ffff88cfffcg11/8fffffffbfbfaffffffddfffdfffffcg15/bfcedf",
  "dfcg12/ddfdfcfffffffffbfbcff9fffdfffeg127/efffef6g11/6fff3fffffffefff6fffffffefff2feff",
  "fff6fff6f6fff6f6fffffefffefffffbg30/5fffff5fffffdg11/7g11/5g11/7g23/7g17/dg12/eg10/ddf",
  "fffceffff7ffffffcg13/cg14/54fcfffcfffffefeffdffdff66g34/7fffffdffff3ffffffdg11/9ffbf7g",
  "18/9ff9ffffffff5ffdf7bg11/3ffff3g108/"]

/-- Packed bitset 11 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask11 : Nat := sunMask% [
  "g24/7fffff7g17/cg11/eg11/dfffffeffffffffdg79/bg33/dg27/afffffdg35/cg11/eg157/8fffeg10/",
  "aafff8g18/effefffffffdeefffffefefcfaf8ffffffffbff9feaef9feg21/dffffffffddfff7ffffff7g1",
  "7/5ffffffdg17/dg10/7fffff7ffff7g21/dg14/9bg10/55g10/7g23/d9g16/3g35/7g11/3g17/6eg10/ef",
  "fffffefffff2g16/ag40/dfffffffffbfeg11/cfffffdg21/bg50/7ffff7g36/d5g11/7g10/5fffff7ffff",
  "7g237/ag21/efffefefffefffffdg11/bfffffffffefcfffafffffffafffff9fefbfcg21/8fffbfbfffffe",
  "g27/efffffcg17/efag43/9feg11/bfff9fffffffdfffffffffedcfffcg11/edffffcccfdg159/dfffffbg",
  "29/9fffffdfffffdg19/dfffdg40/77fff7fffbff7g11/7g24/3fbffffffffbffffbg149/dffffffbffbfb",
  "fffffdg29/dfff9g17/dfdg131/9bag10/abfffag29/dg11/cg12/9ffff8g30/bfffffeffffeaffff9g18/",
  "effffeg19/dg10/bffff8adfffdg21/bfbffffffdffffdfffffcg17/ceffffcg12/dffffcfffffffffbfbf",
  "ffbfffffffeg133/6g11/6fff3fffffffeg11/efffefffffff6fff6fefffef7fffffffffefffffbg30/7ff",
  "fff5g17/7g47/7g149/7fffffdffffbffffffdg11/dffff7g18/dffbffffffff5ffdg128/"]

/-- Packed bitset 12 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask12 : Nat := sunMask% [
  "g15/efffffeg11/eg35/efffffeffeg26/eg56/bffffbg29/bg31/ag41/bg35/eg133/efff6g10/eg12/6f",
  "ff7ffffffeffef7feffffe6fffffffeg20/aefff7fffffffffeg97/7g36/bg48/bg16/bg65/eeg10/eg12/",
  "eg16/ag92/bg97/7g29/7g237/bfbfbg17/efefffeg21/bfffffffffefffffag13/bfeg29/bfbfffffeg23",
  "/bfffffefffeg17/efag43/bfeg23/eg11/efffffag207/7fffffffefffff6fffffffff7g19/efff7g11/7",
  "g37/7g69/7g149/7g29/7fffbg31/3g132/ag12/eg10/eeg39/bg30/bag10/ag23/eg12/eg11/efffffeff",
  "fffffffbbg16/bg11/bg33/bffeg32/bfbg173/7g23/7fffff7g17/bg150/eg12/eg13/eg17/efffeg16/e",
  "eg69/7g53/7g108/"]

/-- Packed bitset 13 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask13 : Nat := sunMask% [
  "g120/bffbg14/7g23/bffffbfffff7ffffffdg16/3g25/cfffcfafffffdfffefffffdg11/cfffffffaffff",
  "feg15/dg19/4fffcg11/dg115/bfcfeg12/affffbg18/abfeffffffffeffffffffefcg12/bffdfeaffdfef",
  "fffffbg14/dfdfffffffdg10/7g16/d7g17/7ffffdg12/7ffff77g14/dfffffffff5fefffffeg21/dfffff",
  "ffefffbfag21/9fag15/5f8g11/efffffffff6g40/2eg10/eg12/affffeeg10/ag40/dg23/cfffffbg21/b",
  "g31/dg60/ddffffdg28/7ffffff7ffdf7g225/ag21/efffbfefffefffffdfffbfffffffbfffffdfffefcff",
  "fag13/9fefefcg19/afbfffbfbg33/efffffeg17/efbg39/efffefeg15/bg19/efffafefffffffffefffff",
  "eg151/8fffcfffffffdfffffffffdfffffffcfffffffff4fffffefafffffcfffcfffff4fffffffefffefff",
  "dfffffff7fffffffffdf6g36/75fffffffff7g54/7ffdf7g138/3ffbfb7ffff7g33/9ffffffff7ffffffff",
  "dg13/3g120/befffffffffeaffffbfffffffeg10/aefffeg17/dg12/9ffff8g17/cg11/cbg10/e8ffff9g1",
  "8/affffag19/dfffffffffe9ffff98g16/8fffffffbfffag17/dg17/ceg17/dffffcfffffffffbfbdff9ff",
  "fdfffeg240/7g11/dg23/7g35/7g30/eg16/cfffff7ffffffcg13/eg14/5ffefffefffffefeffdfffff66g",
  "67/bf7g33/df7g17/7g108/"]

/-- Packed bitset 14 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask14 : Nat := sunMask% [
  "g30/7g29/eg17/eg41/bffbg14/7g23/bffffbg61/ag211/eg14/2ffff3g30/effffffffefffffefffffff",
  "fbfffff2ffff7g144/bg48/bg16/bg90/6g10/bfffffaeg25/eg65/bg93/7fff7fffffff7g16/7ffff7g23",
  "7/bfbfbg17/eg27/bfffffffffefffffafffefefbfffffbfeg37/eg33/eg17/efag43/bfeg41/bg17/eg28",
  "6/7g36/3g10/bffffbg167/7g17/bg15/bg152/bag10/affffbg54/bffffbg30/bag10/affffbg43/eg10/",
  "bffffbbg28/bg69/bfbg193/6fff7g13/efffffffffbg30/7g23/7g208/3g45/bg140/"]

/-- Packed bitset 15 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask15 : Nat := sunMask% [
  "g108/3a32fa2a33faabbafffa3ff66ef6f6babafa2a33ff2f3bf22a3ff2ffffff6f77ffffffff6f32f66f7",
  "ef66b32f27ef6fe2a32fb2af2f2fa33fafe77f6fa33fffabffafe77ffffbbfafa33f2fffffffabffbfaf3f",
  "2fe77f6fafffafff3f3ff77f6fa33f6fffffffaf3f2fa3bf33272fbffffff2a72ffffffff6676f7aafafb2",
  "273f33f73f72a7ff32ff3f36e77f73ffff36f72f3f372f362f2f376f6ff2272f32272ffafbafbffffffaff",
  "affffbafaeffefeafbfffafbbfbefffffafbffefffbfaeffffebffffaefbafbeffefeeffefefffefeafbaf",
  "aafbafa2f32ff2232ff22b2ffff72f266f6f6aabafa6677f62f33fa2b3ffa22f3ff6677f6bafffa6fb2f2g",
  "12/76f6ffffffff233af22372fa667ff62273fff676f66676f7eefefef67ff22f73f2g12/6677f6befffa6",
  "f72f2ffffff6376ff76f6ff22f2fa3272f23f3fffffffff33f3fff333ff7777ffbbbbff3f33ffbf33ff3bg",
  "10/7f77ffbbffff7fb3ff3f33ff7333ffffffffbb33ffffffff227aff22f2f22672fffb73f3f676f6eefef",
  "effffffff7ffe2a7ff2f2f3f2e677f6337fff6f72f22772f66272fef6f6fe6676f62272fa2333fa223ff2a",
  "afafff232f266f6f6aabafa2233f2efbbfa2a3ff222f3f26677ff3ffff26f72f2273ff2fffffff6f6fe223",
  "6fffabafbf272faf272f2f276fffffffff676f6fafafaf27bf2fff3f2fafffffffbf2f677f7f27ff2fff6f",
  "6f372f2f372fff6fefef2f2f2f272f26676ff667ff66676fff676f6ffffffeefefe6677f66ff7f67f7ff76",
  "6f7feffffff767ff77f77f767f6f66676f676f6fe6676f6667ef7f272faf333f32232ffffffffeffeffaab",
  "afa3e33f6ff33f22a3ff226fbf2777ff7327ff26f76f6ffffff6636f2fefffe2232f62232f222b3ff22b3f",
  "faabbfffabbff6ef7fffabbfff2b3ffffffffeeffff22f3ffffffff7fffff7fb3ff23b3ff66f3ff77f7ff2",
  "2b7ff66ffff2632fe6676f66632ffff32f6eefefeaabefe3f37f72f33f73a7ff622f3f6f6f7febafffe7f7",
  "6f62332fff2f2f676f6ff2a72feg12/a2f2ffe232fff332f2e776f7aafafaffffffef33f3af3ff3a6f3f2e",
  "eg12/32f2a3f2f2e332f2f6f7fea236f2g114/2232fa3232f26676fff33bf3677ff7fafafa6233f22f33f2",
  "2a7ff2ffffffe777f6b67fff6f3ff22332f27ff2f27ef6fe2632f2223af2f232fa2632f22232fff23ffff6",
  "76f6aabafa2233f2af3ff22f3ff2ffffffe677f6327ff26f32f223f2f26a32f2fefefef6f6f66232f2afbb",
  "fe2f33f22f33ffff33ff6f77ffbfbffa3f33ff2ff3f3ffbff62ff3f27f77f7bffffa6fb3f2ffffff6f73f2",
  "7ff7ff2f33f22ff3f2ffffff2272f2f272ffffffff6676feaafafaf273f22f73f26a7ff222f3ff6777f67f",
  "7ff26ff2f22f72f2f373f376f6fe3372f22272fafa3fff2a72ff2a32fffa32ff6e76ffaafaff2f77ff6ff7",
  "ff2a3fff2af7ff6e77ffff7fff6f32ff2b32ffeaf2ff7ef6ff2a36ff2af2ffffffffeffefeabbafffbbafa",
  "effeffabfeffafbbfaafbbfaafbffaabfbfaeffffebbfffaefbefafffafaebbafafffefeabbafeabbafa2f",
  "32fb3f32f22f72ffff32f26f76f6afbfff2f33f22f33f22f3ff23ff3fa6f77f63f7ff26f32ff2f32f26f32",
  "f27ff6fe2f32f2ffffff3333fb3f33f333f3fff333f3f777ffbbbbfb7f77f73f3ff37f7ff733f3f37777f7",
  "337ff37f33f3bbbbfb7333f3ffffff7777f7fffffff3f3fbf333f3fb33fff333f3f777f7fbfbfbffffffff",
  "33f3ff7ff3ffffffff77fff37ff3ff33f3f333f3ff33f3f7fffff333f3f777ff223aff6232f2g12/6676f6",
  "efbaffaa37f22f33f22a3ff626fbf2667ff6327ff26ff2f2g13/6fffe2232f2a232f26332fe6332fef232f",
  "ff23af6e676f7fabaff6333f66f7ff66a3ff6ffffff6677fe727ff66f32f66332f66232f676f6ff6232f66",
  "232f6a6b2fa2632f6fffffff632f26676f6aebaff2633ffafbbfa2e3ffaffffff6677f6b67ff37f3ff2273",
  "6f3663ff276f6fe2632f2a632faaabafa2232f22632g10/76f6aabffa2233f26f77f62a3ff273f3f3f777f",
  "7327ff26f36f2677ef6623ff276f6fe2a32f22232f2"]

/-- Packed bitset 16 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask16 : Nat := sunMask% [
  "g108/3a32fa2a33f2abbafffa3ff66e76f6babafa2a33ff2f33f22a3ff2ffffff6f77ffffffff6f32f66f7",
  "6f66b32f27ef6fe2a32f32af2f2fa33fafe77f6fa33fffabffafe77fffbbbfafa33f2fffffffabffbfaf3f",
  "2fe77f6fafffafff3f3ff77f6fa33f6fffffffaf3f2fa33f33272fbffffff2272ffffffff6676f7aafafb2",
  "273f33f73f72a7ff32ff3f36677f73f7ff36f72f3f372f36272f376f6ff2272f32272ffafbafbffffffaff",
  "affffbafaeffefeafbfffafbbfbefffffafbffefffbfaeffffebffffaefbafbeffefeeffefefffefeafbaf",
  "aafbafa2f32ff2232ff2232ffff32f266f6f6aabafa6677f62f33f22b3ff222f3ff6677f6bafffa6f32f2g",
  "12/76f6ffffffff2332f22372fa667ff62273fff676f66676f7eefefef27ff22f73f2g12/6677f6bafffa6",
  "f72f2ffffff6376ff76f6ff2272f23272f23f3fffffffff33f3fff333ff7777ffbbbbff3f33ff3f33ff3bg",
  "10/7f77ffbbffff7f33ff3f33ff7333ffffffff3333ffffffff2272ff22f2f22272fff373f3f676f6eefef",
  "effffffff7ff62a7ff2f2f3f26677f6337fff6f72f22372f66272f6f6f6fe6676f62272f22333fa223ff2a",
  "afafff232f266f6f6aabafa2233f2afbbfa2a3ff222f3f26677ff3f7ff26f72f2233ff2ffffff76f6fe223",
  "6fffabafbf272faf272f2f276fffffffff676f6fafafaf273f2fff3f2fafffffff3f2f677f7f27ff2ff76f",
  "6f372f2f372fff6f6fef2f2f2f272f26676ff667ff66676fff676f6ffffffeefefe6677f66f77f67f7ff76",
  "6f7f6ffffff767ff77f77f767f6f66676f676f6fe6676f66676f7f232faf333f32232ffffffffeffeffaab",
  "afa3233f6ff33f22a3ff222f3f2777ff7327ff26f76f6ffffff6236f2fefffe2232f62232f222b3ff22b3f",
  "faabbfffabbff66f7fffabbfff2b3ffffffffeeffff22f3ffffffff7fffff7fb3ff23b3ff62f3ff77f7ff2",
  "2b7ff66ffff2232fe6676f62232ffff32f6eefefeaabefe3f37f72f33f73a7ff622f3f6f6f7f6bafffe7f7",
  "6f62332fff2f2f676f6ff2272f6g12/a2f2ffa232fff332f2e776f7aabafaffffffaf33f3af3ff3a2f3f2e",
  "eg12/32f2a3f2f2e332f2f6f7fea236f2g114/2232fa3232f26676fff333f3677ff7fafafa2233f22f33f2",
  "2a7ff2ffffff6777f6327fff6f3ff22332f27ff2f276f6fe2232f22232f2f232fa2232f22232fff23ffff6",
  "76f6aabafa2233f22f3ff22f3ff2ffffff6677f6327ff26f32f223f2f26232f2fefefef6f6f62232f2afbb",
  "fe2f33f22f33ffff33ff6f77ffbfbffa3f33ff2ff3f3ff3ff62ff3f27f77f7bffffa6f33f2ffffff6f73f2",
  "7ff7ff2f33f22ff3f2ffffff2272f2f272ffffffff6676f6aafafaf273f22f73f22a7ff222f3ff6777f63f",
  "7ff26f72f22f72f2f373f376f6fe3372f22272f2fa3fff2a32ff2a32fffa32ff6e76ffaafaff2f77ff6ff7",
  "ff2a3fff2af7ff6e77ffff7fff6f32ff2b32ff6af2ff7ef6ff2a36ff2af2ffffffffeffefeabbafffbbafa",
  "effeffabfeffafbbfaafbbfaafbffaabfbfaeffffebbfffaefbefafffafaebbafafffefeabbafeabbafa2f",
  "32fb3f32f22f32ffff32f26f76f6afbfff2f33f22f33f22f3ff23ff3f26f77f63f7ff26f32ff2f32f26f32",
  "f27ff6fe2f32f2ffffff3333fb3f33f333f3fff333f3f777f7bbbbfb7777f73f3ff37f7ff733f3f37777f7",
  "337ff37f33f3bbbbfb7333f3ffffff7777f7fffffff3f3fbf333f3f333fff333f3f777f7fbfbfbffffffff",
  "33f3fb7ff3ffffffff77f7f37ff3ff33f3f333f3ff33f3f7f7fff333f3f777ff2232ff2232f2g12/6676f6",
  "afbaff2237f22f33f22a3ff622f3f2667ff6327ff26ff2f2g13/6fffe2232f22232f26332fe6332f6f232f",
  "ff232f66676f7fabaff6333f66f77f66a3ff6ffffff6677f6727ff66f32f66332f66232f676f6ff6232f66",
  "232f62632fa2632f6fffffff632f26676f6aebaff2633ffafbbfa2e3ff2ffffff6677f6367ff37f3ff2273",
  "6f3663ff276f6fe2632f22632f2aabafa2232f22232g10/76f6aabffa2233f26f77f62a3ff233f3f3f777f",
  "7327ff26f36f26776f6623ff276f6fe2232f22232f2"]

/-- Packed bitset 17 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask17 : Nat := sunMask% [
  "g12/00512401538012df441f110fffffff1313514c5564f01100e45f4500110280131faffbea00f13f20f1",
  "00ffffff98ff88g12/98f8a80192f0f29f403fb2f364df4610fa00089900009144c5df4480910000901fff",
  "ffff00901f00f500g18/eddddd205032e91210329f51ff5454a89ffc645456a899b9f0f110ecdfdca05810",
  "2010dfbfbbfa20521f24ff10ffffffb8f898g114/211419a0513031f331329f50bf98d8ffffff7454562a3",
  "11f311111e67f7620101020509fffbafa21101f20f110ffffffb8fcf9ffffff09140b0a54220912021a9f4",
  "25f5546081f461911130c110f48102ffd5f5f281f0208121fafbaea08101f3ff333ffffff9cf88affffff5",
  "11519f5577191171f9b9ff93f3733555ff59b9d99191731g12/11ff1131151fffffff999d9f3bf733fffff",
  "f99ff99g12/00d06f01f2cff7df5f1f95ffffffff98f8cf0895ff04906fcfdf4f04904f40925fffffff01f",
  "05faafbffffffff98f8cfffffff8ffcaf4ff22f1fff10ffff621ff1028fff450ff0000ff3000ff208cfff4",
  "f0ff004fff01faffeea2ff23f0ff1f2fffffffff999ffffff411469c8dce9411a61ffffff5f1140663ff64",
  "01040ffffff4031f4c55f446f366262327fefbaea41f05f42f1c0g18/899c89ccdfec899b88ff9fd99f998",
  "8999fdd8898f8eabbaa889888ffffff88d8888998bfafbeea9b9d9f88f988ffffff98f998ffffff899fffd",
  "cdcec111608ffffff1f1000201f4f0010001d1131f01208c45f4404100004129fafbfea88989f20f180fff",
  "ffff9f999ffffff01d469f8daa823f22a12df585fdf0800df4f48d0098af1080ff008c5df5e02d0088fd01",
  "faffeea10d21f00f108ffffff98f888ffffff6914ff48522fff120fdf9f4fdf9c8f4d1f6f4f544f5e554f4",
  "8100fffffff58f00f48301fffffff4810g14/daf88fffffff0194c940d0e8ffffff129fc81f94cf249fcc2",
  "2b6ea9891c8f1d1d9c4dfcc4090c880d4dfafbafaffffff00f1c8g18/03f619ffffff11f311129f501f121",
  "01f5f5f023210181390005210c45f542f1a1000561fafbffa001f1g25/63362f22f22f23322f32bf6f3f32",
  "2ff23f6f22322f2ab32f22b22ffe7f6f6e766f22f23fefbaef22323f22f32ffffffffeffefffffff11951d",
  "99d9b91993f113ff511f91131f9f55ffffff1f9111119111d7df5511911151911fffbbfb199f1g13/9bf99",
  "9ffffffafbeabaafaaa999ac89adfc8dff888889fcc99f999dcddccffffffeeffeffa9f899898bfffffff8",
  "8989f88f988ffffffdcfcccfffffff554fff8ffa8f11220f29f7fff7464f11f75f01830f8fda9f33226f55",
  "f75f01220f1303ffffaeff6323ff0f9a0fffffffdfdfdffffff899ca988d8fa89bae89f9fc8ffdccc889fc",
  "c889888c8d988ffffffddffdd8f988888989fafbaea88989ff8f98fffffffdcfcccffffff0337092071602",
  "3332f129f401f1100001f450f110019f1918f1100ffffff0f910044555fafbbfa00113f00f102ffffff9cf",
  "9f8ffffff899f8b8bdfaaffffff9f9fc89f9f8889ffcd89ff8d899f88f9df88efffeeefffee999fdfbfbff",
  "b89df9f89ff9fffffffb9ff88ffffffafbebfaffaaa8f9a88dfdfcc9f9889ffbfcc8f9888cfddccafbaaaf",
  "fdfcc8f9888g12/8f989f8fff88fffffffff989g114/75764f3056223132f2729f423f121f383f4f341222",
  "38930a3012f2f45f5638120a3113ffffbefaba9a9fb8fbcaffffffb8faaaffffff119f0b5455ec1b13f832",
  "bf6a9f1108323ffe141128fa110810f118f6ff7ef2332a545d5fffffff10911f10f308ffffff98f9f8ffff",
  "ffcf544d045022ffffff16df401f1040241f44041044fe1500ffffffd55f55ffffff341fffffffff04111f",
  "04f100fffffffef888ffffff19159bf151f3111393139ff31f11f3111fdff333b31b1397ffffffd5ffd713",
  "11931191bfffffff55d5df11f19fffffff99fd9bffffff031f098f5828039f00929f401fff00a23f67ffff",
  "ff0a9941023800c65f45023c00021a3fbfbbfb22181f0ff960ffffffbafa88"]

/-- Packed bitset 18 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask18 : Nat := sunMask% [
  "g12/005120011300129f401f110fffffff1111114c5544f01100c45f4500110000111fafbbea00f11f00f1",
  "00ffffff98ff88g12/88d8a80192f0f29f403fb2f344df4400f000089100009000c4df4400910000901fff",
  "ffff00901f00f100g18/eddcdd205030211210329f517f5454a89ffc645454a89999f0f010ecdfdc201010",
  "20101fafbbfa20101f20ff10ffffffb8f898g114/21141920503031f311329f50bf9898ffffff645454281",
  "11f311111e67f7620101020101fffbafa20101f20f110ffffffb8f8f9ffffff09140b0850220912021a9f4",
  "25f5446081f4619111308110f08100ffd5f5f081f0208101fafbaea08101f3bf333ffffff98f88affffff1",
  "11519f1553111171f9b9ff93f3733555ff5999d99191511g12/11ff1111151fffffff999d9f33f733fffff",
  "f99ff99g12/00d06f01f24ff7df5f1f91ffffffff88f8cf0891ff00904fcfdf4f00904f00905fffffff00f",
  "05faafbffffffff98f8cfffffff8ffc8f0ff02f0fff10ffff621ff0000fff450ff0000ff1000ff000cfff4",
  "f0ff000fff01faffaea2ff23f0ff1f0fffffffff999ffffff411449c8d8e9411241ffffff5f1040623ff64",
  "01040ffffff4010f0c45f446f326262327fefbaea40f05f40f140g18/899c89ccdfec899a88ff9fd99f988",
  "8999fdd8898f8aabbaa889888ffffff88988888989fafbaea99999f88f988ffffff98f998ffffff899fffc",
  "cdcec011200ffffff1f1000001f4f001000191111f01000c45f4400100000101fafbfea88989f00f100fff",
  "ffff9f999ffffff01d409f8d8a823f22a12df581fdf0800df4f00d00908f1080ff008c4df5c00d0080fd01",
  "faffaea00d01f00f108ffffff98f888ffffff4914ff48502fff120f5f9f4fdf988f481f4f4f544f4c554f4",
  "8100fffffff48f00f48101fffffff4810g14/d8f88fffffff0194c900d0e8ffffff129fc81f90cf009fcc2",
  "2b2ea0891c8f191d9c4dfcc0090c80090dfafbafaffffff00f1c8g18/01f619ffffff11f311129f501f121",
  "00f1f5f001210081310001210c45f540f121000121fafbffa001f1g25/23362f22f22f23322f32bf6f3f32",
  "2ff23f6f22322f2a332f22322fe67f6f66766f22f23fafbaef22323f22f32ffffffffeffefffffff119519",
  "99d9b91193f1139f511f91111f9f55ffffff1f9111119111d5df5511911111911fffbbfb119f1g13/99f99",
  "9ffffffabbeabaafaaa899a889a9fc89ff888889fcc99f999ccddccffffffeeffeff89f8988989fffffff8",
  "8989f88f988ffffffdcfcccfffffff554fff8ffa8f11220f29f7fff5464f11f75f01030f8f9a9f23222f55",
  "f75f01020f0103ffffaeff2323ff0f120fffffffdfdfdffffff899c8988d8f8899a889f9fc8ffdccc889fc",
  "c889888889988ffffffddffdd8f988888989fafbaea88989ff8f98fffffffdcfcccffffff0115090051202",
  "3332f129f401f1100001f450f110019f1110f1100ffffff0f110044555fafbbfa00111f00f100ffffff98f",
  "9f8ffffff899f8989dfa8ffffff9f9fc89f9f8889ffcd89ff89899f88f99f88efffeeefffee899f9fbfbff",
  "b899f9f89ff9fffffff99ff88ffffffafbebfaffaaa8f9a88dfdfcc9f9889ff9fcc8f9888cfddccafbaaaf",
  "fdfcc8f9888g12/8f989f8fff88fffffffff989g114/75564f3052223112f2329f423f121f301f4f301202",
  "3813023012f2f45f563012023113ffffbafab89a9fb8fb8affffffb8fa8affffff111f0954556c1113f832",
  "bf6a1f1108323ffe101108f8110810f118f6ff7ef2332a54555fffffff10111f10f108ffffff98f9f8ffff",
  "ff4f544d045020ffffff169f401f1000041f44041000fc1100ffffffd55f55ffffff041fffffffff04111f",
  "04f100fffffffcf888ffffff11159bf151f3111393139ff31f11f3111fd7f333b3191193ffffffd5ffd711",
  "119311119fffffff5555df11f19fffffff99f99bffffff031f090f5820031f00129f401fff00223f67ffff",
  "ff0a1901021800c65f4502180002181fbfbbfb02181f0ff900ffffff9af888"]

/-- Packed bitset 19 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask19 : Nat := sunMask% [
  "g14/55fffdf7fff6dffffff7fffffffff7dffffd55fffff7fffe5ffff555fffff7g11/7fffef7g29/dfdfd",
  "d6fcf6dg10/efff6f6ff4ffffffff7f766ffdf57f5fff5fff45ffffffff7f67ffcf544g20/ddg24/77ffff",
  "fff4df7ffdddg10/dffff55d77fffdg10/7f7g135/5ffdffff7dffff7g23/7g15/7f76fffff7g14/7f7fff",
  "fff4g21/6effff5fffff66fffffcffff77fffffefffff5ffff5fffff66g11/5ffffe5ffffeeffff4dffff7",
  "7g23/ddffff75fd775ffffffdfff777fd7ff7ffffdfff7777g13/5fff5fff57g10/ddffff777g26/d57fff",
  "f7cff7dfdffff7fffffffffcffcffff7fffff66fffdf4ff5df7ffff65ffffffff7fcfffeg38/ddffffffff",
  "f7d7fffff5fffffffff7d5ffffeeffffcg10/4dffffefefff6g148/dfccffdfddffffddfdffddfcg13/eee",
  "g15/cfffffeeeg10/cdg26/dffffddefcg11/dfcdfdffcdfeffddffffffeeefedfffffdffdfffeffffffee",
  "fffedffcffcg21/dfedffdffdffff6effdfddffff5dffdfdfffff4fffff7fffff6effdfdeffdffdg10/eff",
  "fff5ffffffcg21/cffff5f7fffffffffdfefffffffff5fffffff6fffddfffffeeg10/77ffff6g10/75g28/",
  "ddfdffddfdg10/ceg10/efffffeffddddfffffffffdfccfdddddfffcdg17/ecg22/dffffffffdff5ff7fff",
  "ffff7ffffffdff6ff7ffd57fff7f6fffe7fffff5f5ffffe5g89/eg35/eg131/effffffffdffcdg10/dg11/",
  "dffdddddfffffffeffeg10/dg58/dg10/ddffffeg14/efffdffffddg13/effffffffeffeeg157/effeffff",
  "feg44/effeeg20/dfcg15/dfcfffffddfdffcdfdffcg11/eeffffeeg10/dg11/dfffffdg34/efcffffceg1",
  "0/eeffffcffffdddfffeeeffffccfffdddg15/efffffffcg128/7eefff777fff7ff7ffffe7g10/eg10/77g",
  "11/77ff77g11/efffffefffffffeg20/dfcfff57g12/effff75fff7fffffdf6fff575ffff7ffffff7fff77",
  "ffffff5g11/5ffff7g130/d5fffffffffdd7dff7dff7fff7fffddfdff7g20/d7fffffffffdfffffffff7ff",
  "dffff7g122/"]

/-- Packed bitset 20 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask20 : Nat := sunMask% [
  "g21/7g21/7fffffff7fffff7g17/7g11/7fffff7g29/dfffddffdg22/dg10/7ffffff7g10/55g14/df57g2",
  "1/ddg24/7ffffffffcdfffffddg172/5ffdffff7g45/7ff6g29/4g21/eeg10/eefffffcg11/eg34/edffff",
  "efffffeg36/7fff77dg11/7ffd7ff7ffffdfff77g23/77g10/ddffff777g27/d7fffffffffdfdg14/cffcg",
  "10/effffff6g10/eg11/cfffeg38/ddfffffffff7fffffff5fffffffff7g24/dffffffefff6g148/dffcg1",
  "1/dfdfffdfcg13/efeg15/efffffeg13/dg128/dfedffdffffffffeffdffffffffdffdfffffffeg11/eeff",
  "fffeg16/eg12/cg21/cffff5f7fffffffffdfefffffffff5fffffff6fffddffffffeg16/eg11/5g29/dfff",
  "fddg12/cg22/dg12/eg10/cdg17/eg23/dffffffffdg13/7ffffffdff6ff7ffffffff7f6ffff7g12/e5g12",
  "5/eg174/dg80/dg16/eg14/eg23/effffffffeffeeg238/eg35/eg11/efffffeg64/efcffffcg12/effffc",
  "ffffffdfffeffffffeg22/efffffffcg128/7eg10/7ff7ffffeg11/eg10/7g12/77g15/efffffeg30/cfff",
  "f7g17/7g17/7g12/7g11/5g11/5ffff7g130/d5fffffffffdf7ffffdg10/dfffff7g49/7g122/"]

/-- Packed bitset 21 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask21 : Nat := sunMask% [
  "g12/c5fdef4dffcf57dfceff7f6ffffffff7ff7g13/ec7fddfcddfed4ff5fefffefcdfdffffff4cg25/dfd",
  "g21/7fffffdffddfffffffdfffdg13/5fddffffffff7fffffffddg23/dffcdffffd5f5ff6dg16/4df5g20/",
  "cdffff5ffdg11/7fffff5g129/7cdfe4dfffffffff76dfd6g18/6f7ffffddfdde67ff6fcfcfff4fcffffff",
  "ffeffddf6efd76g129/dfdf5ffffffffdfdg11/55fff5ffffdd7f7ff7g19/5fd5g13/7fff77g25/6ffef7f",
  "ffeff7g17/effef6fffffeeffefefffeffefffff6g10/e7ff7feeg25/cff6fffff5fff5cg10/6fdfff5ddf",
  "ffdcfffffccfffffefffeg10/c5fffffffefffff4ffdg140/cffffcg11/eddfffdffffffeffffecddffdg1",
  "8/effffedfffffcffffdg131/dfedeeffffeeeg11/efeffeffedfcg11/cdffffdffefefcfffefffffeffff",
  "ffdffefffcg21/cff4c5eefff5e4g10/eefffffffdfde4fffffffccdfcg14/efeffffffffedfdg29/dfdcc",
  "ddeg11/dffffffffcffdefeffeedffffcffdfddeefffedfddfcccfddg13/cffdccg30/5ffff756dff6ff7e",
  "feffffffd6ff545ffff7dddfdffe7ff6fffefed5fe5ffffffff7ff7g27/7fff67ffef6f7fefffffffff7fe",
  "ff7ffffffffef6fffffefffefff7fffffffffeg11/e7ffff6fffeg25/ddddffffffff57ffd7ffff7f7fff5",
  "fffffff5ffff7ddffdfffffffddddfff7g10/ddffdg147/5e64ffdfffff7e6effff75ffdf7g11/efff5ff5",
  "fffefcfffc7g11/7ffffdecg24/cffdffcfffecdfffceffffeedfffccdfffcccffffeffffffdfffdddffdf",
  "dcffddfefffeeeffdg30/ddeeg14/eeffffffdcffcddfffdfffffffcfdfcdffffffffdffdccffdfffffffc",
  "dg32/dfffffefffffffdfffceffffeeg12/effffeg10/effffffffdffdfffffffcdffdfcfffdg31/dfdffd",
  "ffdfceg10/eedfffcedffffcffffefffdfcddfddfcg22/ceg133/efffffffff77effe7ffff7ffeffeffeff",
  "6f7ffffefffffffefff6fefffeg11/eg34/df55ffff5ffffff7g10/77ffffd5ff7ffffffffdffdg14/5ff5",
  "ffffffff5ff5f5g134/ddfffffff5ddfff57dff7fffffffdffdfffffffdffff7g18/d5fdffffffffddfddf",
  "7g125/"]

/-- Packed bitset 22 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask22 : Nat := sunMask% [
  "g13/dfdfffdfffff7ffffffffeffffffff7g17/cg11/6ffffffffeffdfdffffffeg26/dfdg21/7fffffdg3",
  "1/dfffffffff7fffffffdg27/dffffffff7g20/4ff7g26/7g14/7fffff7g150/eg35/eg29/eg131/dfdg23",
  "/5fff5g11/7g19/7fd7g18/7g34/eg20/effeg11/efffffeffffffff6g11/7ff7ffeg39/dg10/6ffffffdg",
  "11/cg10/eg10/d7g162/cg13/dg45/eg143/dg28/efffffeg11/eg16/efffffeg13/cg21/cg24/eg11/6g1",
  "1/eg16/eg11/dg29/dfffdfdg45/efffefffffffefdg19/eg37/7g17/6ff7eg13/efffefffffff7fe7g89/",
  "eg26/7ffffffffeg26/dfdfffffffff7ffffffff7fffff7g12/7g19/7g11/dg163/eeg23/eg16/eg18/eeg",
  "27/dffffffecg10/efffffedffffeeg27/dffffffeefffdg57/dffedg16/eg14/eg11/dg153/dffffeeg10",
  "/eeffffeefffffcffffefffffedg28/eeg143/7ffffe7g10/efffff6ffffffeg11/7g17/eg100/7g11/7g1",
  "36/dg19/7g45/dg140/"]

/-- Packed bitset 23 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask23 : Nat := sunMask% [
  "g12/efffffefffff7ffffeffff7g25/eg17/eg15/7g86/7g77/eg50/7g130/effeg11/7ffff6g30/effffe",
  "fffffffffeffffffffefffffeffffeg156/77fff7g48/7ffff7g55/eg11/eg17/6g10/efff7feeg25/eg24",
  "/7fffff7ffffffeg419/efffffffeg31/efffffefffffffffefffeg21/efffefefffffeg23/efffffffffe",
  "g17/efeg45/eg29/eg28/eeg59/efffefffffefffffffefffeg13/efffeg184/7f7fff7g32/7g182/77g23",
  "/7g22/7g139/eeg15/eg24/eg29/eg52/eg54/eg52/eg17/eg47/eg133/eg10/7effffffff7ffffffffeg1",
  "7/efff6g17/eg36/7g23/7g203/7ffff7g186/"]

/-- Packed bitset 24 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask24 : Nat := sunMask% [
  "g12/dffdff6fffff5fffffffff7g11/7g13/eg11/dfffffeffffffffdffffff7g28/dg77/dg27/dfffffdf",
  "ffff6g68/7g130/cfffdg11/efffeg18/effffffdfffdeefffefcfcfffcfcffffffffeffdffeefdfeg129/",
  "dfdg24/55fff5fffffd7ffff7g19/dg16/7fff77g30/7g24/effff6fffffefffffeffffffefffff6g10/ef",
  "ffffeeg38/7dg10/7ffffffdg11/cg21/dg158/cffffcg11/eddg10/efffffedfffdg18/effffedfffffcg",
  "136/dg23/efefffffeg25/efcfffefffffefffffffffefffcg21/cfffdg41/cg17/efeg43/dfdfdg25/efe",
  "fffeg11/deffffedffdfccefdg14/eg41/dffffffffefefffffffefffedffffffdfffffefffefffeffdffe",
  "g69/7g47/7g35/dfdffffffff77fff7ffff7f7fff7fffffff7ffff7g19/7g11/dg153/dg10/7fffff7dfff",
  "f7g18/5fffffdfffdg17/dfdg24/dfffffefffffdffffefffffedffffddffffccffffeffffffdfffffdffd",
  "fdcffdffeffffeeffdg49/effffffdffffdg12/effffdg11/dccg10/cdg70/effffeg19/dg10/efffffeg3",
  "5/dffffdfffffeg12/dffffedffffcg41/eg144/7efff7ffff7ffefffffeff7ffffffefffffffefff6feff",
  "feg11/eg36/5g23/7fffffdfff7g187/7fffffdffff7g18/dffff7g30/dffdff7g125/"]

/-- Packed bitset 25 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask25 : Nat := sunMask% [
  "g34/eg59/eg50/7g47/7g42/7f7g20/eg50/7g129/7g53/7g190/7g113/eg29/6g14/7ffeg50/6g40/eg43",
  "1/efffffeg35/eg63/efeg93/eg11/eg20/eg38/7ffffff7efffffffffeg17/e7g10/7fefffffffff7ff7g",
  "39/7g11/7feg23/efff7g22/7ffffffffeg47/7fffff7g32/7g182/7g21/7g25/7g167/eg95/efffffeg10",
  "1/eg11/eg17/eg35/eg149/eg11/eg92/7g11/7g47/7ff7g152/7g47/7g142/"]

/-- Packed bitset 26 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask26 : Nat := sunMask% [
  "g12/dff5ffc5f7efd7ffffffff6ffffffff7f77fddf57ffdf57fe4ff6fd4f56fcff77fefffeff6f7fff6f7",
  "6fffffffdg20/dfff5f6fcf7ffe4fff6fff5fff6f7feecfffffff5f5e4f5ffe6fffffffff4fffffffff5f6",
  "fff5f5e4g19/dg11/dff7ff6ffffffff7ffcg11/dfffff4ff7ffefffff5g17/4g139/cfdfffdg13/cg17/e",
  "fffdffffffffeffffefffcfceffcg11/cffeffdfcg11/dfffffffff4fffff5ffeff666dfff6efff77fddff",
  "66fdf57fdff57fecf46ffffffffcff66cffe7ffffeeefef4fffff777ffffffdffeeeffffffd7f5fdfff7ff",
  "f5f77fdffffdfff77fd5fff5fffdfdfff777g21/5g17/777ffffffdffffdg12/dff5ffc7f6eff7fffffff7",
  "fffffffffcfefffff7ffeff46fcfff6fdcf4fffff6fffffffff7f4ffeeg10/dffeeg23/75fffff6fff76ef",
  "ffff5g10/75eff66cefff6g10/57ffffefefff6ffeff5g13/dfffffff7f6ffdffdfff7ff6g10/7ffffffff",
  "f4f66ffffffff5f5fff5ff6ffff66ffff77ffffeeffdfcfff7f7eg20/dfdfddfffffcdfffcfffffdffffee",
  "ddfffffcfdfcffffffecffedg18/efffeeffffffcdffecffffffdffffeg117/6fdg13/7fffdfffffef4ff6",
  "ffcf66fffff7ffff76dfdfffef6f6effff67ffffefff4fffff4f76cfffffffffeecfffffffdfcffdff7g12",
  "/7fffffffdfff7fffffffdfffffecf47fffffffdcf4fffff47ffffffffcf4g14/dffefffffffff5f7fddff",
  "5fffffffff6fffcfff6fffffffcfefffeddfdfdf5fdfdc5fffcd4fcfccff4g14/c4f7fcg31/dfffdg11/ef",
  "ffffffefefefdfffdfdfefefcfffcfffffcfffefffffffeg42/e7fffff6ff6fffff7ff6ff7ffeffeffff7f",
  "fe6f76ffeff6ffef76fffff7ffffffff6f7fffef76g22/7ffdffdffffffffd7ff77fff77fffff7fffffffd",
  "ff5f7fff7g17/5g26/dg23/ddffecdeffefffffeffeffeefdfdfdfffdfdffffffeeffefffffffdg12/cfdg",
  "14/dfffecfffffffffdg23/eeeg21/eeg11/eefffeg11/efffffdeg25/dffdffcfffecg10/eedfffedffff",
  "ecdffdffffffffdffffddffdedcffdffefffeefffdfffffdefffffffdfffecfffffff7g10/e7ff6ff7ff77",
  "ffffffdfff65ffff6cddfff5efff65ffffffdfff74cfff7ffffffff4ffffc4ff66ffffffdffffcfffffffd",
  "g20/edffffeffffffffdffedfdfffdfdffecefffeeffffeeg18/edg15/cfffffffffeffffffffdffffddff",
  "fecg10/eefffcefdffdfdefffefffffecdffdfdg15/cffcffffeg127/5g11/5fff7f7ff67ffff7ffdffeff",
  "5ff6efdff7ffffffff5ff76ffff6eg11/eg22/efffffffdfffffdff7g17/77g11/7dfff77ffffffdffff7f",
  "fff77fdfff7g13/dff7fdffffffdffffdg114/dff5ffffffffdff7ffdffff7fff7ffdg14/7f7g18/dff7g1",
  "4/dff5g122/"]

/-- Packed bitset 27 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask27 : Nat := sunMask% [
  "g19/dffffd7g17/7ffffdffdffffffffedfffffdfdffdfffffeg50/efefffffffffefffffff6fffefeg17/",
  "6fffffffffeg19/eg19/dg11/dfffff6g29/cg11/5g157/cg19/cg21/dffffffffeffffefffcfffffcg11/",
  "dffeffdfeg127/7fdfdg17/dffffffd5fff5fffffdfffff7g21/dg117/7g45/5g11/efffffdg11/5efffff",
  "eg14/dg14/effdg140/cffffcg12/ddfffffefffcffffffedfffdg18/effffeffffffcg134/eg19/dfffff",
  "efefffffeg15/dfffffffffefffffefffffefffffffffefffcg19/dfcg26/dg17/ecg10/dcfcfffffeg11/",
  "dg27/dfffdg17/dg13/efffefffdfdfdfffdeffffefffdfceffdg14/eeg51/efffffffefefefffffdfdfff",
  "ffefffeg60/eg18/7g16/eg30/7g47/7fff7g21/df7g21/dg173/efeg35/efffeg17/dg32/eg16/edffffd",
  "fffffcdffdffffffffdffffddffdfdcffdfffffffefffdg56/dffffdffffffdffffdeffffdg11/dcg12/dg",
  "29/dg21/dg60/edg34/dffffdfffffcg18/dffdfdg12/dffdfdg18/dffffeg143/7fffff7g35/6fffffeg1",
  "1/eg96/dg167/dffff7ffffffdg16/7g18/dg143/"]

/-- Packed bitset 28 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask28 : Nat := sunMask% [
  "g15/dfffdfffff7g17/7fffffffdfffffffffcfffff5fdg21/eg31/dfffdfefcg13/7fffeffffeg11/eff5",
  "g13/cfffffffff7fefffdfdeg35/7g11/7g32/5g177/cg35/eg29/eg131/dg17/dfffffff5fff7g11/7g21",
  "/dg18/77g34/eg20/eg13/eefffffeg10/efffffffff7fefffeg39/dg10/effffff5g11/5ffffefffffeg1",
  "0/dg11/eg151/cg13/dfffffcg39/eg11/dg131/dg28/6fffff6g11/effffffeg29/cg21/cg65/eg11/cg3",
  "1/dfffdg35/dfffffffffdfffcfffdfdfffcg15/dfffcg31/dg23/eg13/efffefffffffffdfffeg69/7ff7",
  "g17/eg17/7ffffffff7ffffffff6g28/dg18/7fffff7g10/df7g21/dg174/eg23/eg35/eg28/dffffffedg",
  "10/efffffedffffeffffdg17/dfffffdg11/dfffffdeg53/eg17/eg166/eg13/dffffecg10/eeffffeffff",
  "dfdffffefffffedfffdfdg15/efffffffeg143/7ffffe7g10/efffff6g18/6ffff7g12/eg58/7g11/7g23/",
  "7fffff7g148/dg19/7g186/"]

/-- Packed bitset 29 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask29 : Nat := sunMask% [
  "g25/6fffeffffeffffffff7g20/effffffff7g11/7fffffeffeeg25/dfffffdfffdf7g11/7fffffdffdfff",
  "fffff7g20/5g14/dff5g21/dffffd5fffff7g11/7f7fffdffff4df7g15/dg25/7fffff7g129/5fddfddf7f",
  "fffffff6fff6ffdfddg19/7ff77ff7ff6fffffff6g11/dfffffcfffeg133/d7f7fff7f5g14/57ff7ffffdf",
  "ff7ff7g19/7ff5ffffffffdffdfffff77g28/7g26/effeg10/effffffeffffffff6fefffffffff7fffffeg",
  "38/d4g10/4ffffff5g22/eg10/e5ffffffeg155/cffdg10/dfffdfdfffefffffffffefeg15/efffffefeg1",
  "1/dg128/dfedffdffffffffeffdfdfffdfcdffdfdfffffcffffffeffffeefffffeg16/efffffdffffffcg2",
  "1/effff5f7g17/efffffffffdf6g11/6g16/eg45/dg14/dg33/dfeffffffffefedg17/eg32/dff5df7dfff",
  "ff7effff5f5ff6ff7ffffffff7feffff7g10/7fe5ffffffff7ff7g27/7fefffffffff7fefffffffff7feg2",
  "3/efff7g22/7ffffffffeg26/ddg10/7ffdfffff5fffff77g11/7g19/7ff5ffffffffdffdg152/7dfffff7",
  "e65f77f77f7df76fffffff7fe6fff5ff5fffffff7fe7ffffeeff7ff7ffeffecg33/eecg16/ccffffeeffff",
  "fdg21/edffffeeeg10/cg129/dfcg17/cfffdfcdfffffdfdffcg11/eeffffeeg10/dg11/dfffffdg22/eg1",
  "1/eecffdfceg10/ccffffcefffffcffffefffffcdg28/ccg130/efffffffff7ff7ffffe7g10/6fffff66ff",
  "fffefffff7ff7ff7g17/eg34/dffdg11/7ffffffffdff7fffff5g29/7ff5ffffffff5ff5ffdg132/dffffd",
  "dffffdffdff7dff7ffdffffddfdff7g41/7g130/"]

/-- Packed bitset 30 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask30 : Nat := sunMask% [
  "g29/eg13/7g83/dfffdg22/dg29/5g14/dff7g21/dfffff7g19/7ffffffffcdg17/dg25/7fffff7g129/5f",
  "fdffff7g45/7ff6g25/cfffeg136/7fff7g16/d7ff7ffffdfff7g25/dg11/dfffff77g28/7g26/effeg10/",
  "effffffeg10/eg15/eg39/4g17/5g33/edffffffeg155/cffdg10/dfffdg17/eg21/efeg11/dg130/efffd",
  "ffffffffeffdfdffffffdffdfdfffffcg11/effffffeg16/efffffdffffffcg21/effff5f7g27/df6g11/e",
  "g16/eg60/dg33/dfeg10/edg17/eg32/dg20/dff6ff7g10/effff7g12/e5g125/eg255/dg17/dg12/eefff",
  "dg18/eeg11/eeg236/dfcg17/dffffffdfffffdfdffcg11/eeffffeeg10/dg11/dfffffdg22/eg11/efcff",
  "ffceg10/efffffcg11/efffffcdg28/ccg140/7ff7ffffeg11/eg21/7ff7g52/dg32/5g32/5g11/5ffdg13",
  "2/dg10/dffffffdg10/dfffff7g172/"]

/-- Packed bitset 31 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask31 : Nat := sunMask% [
  "g25/7ffffffffeffffffff7g29/7g11/7ffffffffeg135/7fffff7g11/7f7ffffffff6g44/7fffff7g129/",
  "7g49/7fff7g190/7g113/eg29/6g17/eg50/6g40/eg390/eg23/eg58/eg24/eg23/eg16/eg105/eg20/eg3",
  "8/7ffffff7efffffffff6g18/7g10/7fe7ffffffff7ff7g27/7fefffffffff7g11/7feg27/7g22/7ffffff",
  "ffeg47/7fffff7g32/7g200/eg16/eg18/eg34/eg18/eg34/efffffeeg143/eg23/eg101/eg11/eg17/eg3",
  "5/eg131/eg17/eg11/eg92/7g11/7fffff7g29/7ff7ffffffff7ff7g152/7g17/7g41/7g130/"]

/-- Packed bitset 32 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask32 : Nat := sunMask% [
  "g25/7g17/7g41/7fffffeg35/dg23/dffdg29/dg17/dg21/dfffff7fffff7g13/7ffffffff4df7g41/7fff",
  "ff7g129/dfffffdg221/7f5g14/57fffffffdfff7g25/5g17/7g56/effeg17/effffffffefefffffffff7f",
  "ffffeg38/dg11/7g29/eg10/e5g176/dfffffdg31/eg148/dfefffdg11/dg11/dfdfffffcg11/eg29/dg28",
  "/effff5g29/df6g11/eg16/eg60/dg33/dfeffffffffefedg17/eg32/dff5ff7dg11/5f5ff6ff7ffffffff",
  "7ffffff7g12/e5g39/7g11/7g37/efff7g22/7ffffffffeg27/dg13/dfffff7fffff7g44/dffdg153/dg17",
  "/dg13/efffdg31/eg53/cfffffeg29/dg17/eg129/dfcg17/dg14/dffcg11/efffffeg11/dg11/dfffffdg",
  "22/eg11/effffffcg11/efffffcg11/efffffcg29/cg131/eg17/eg11/efffff6g71/dg65/5g11/5g135/d",
  "g10/dfffff7dg10/ddffff7g41/7g130/"]

/-- Packed bitset 33 in the quad geo3r04neg x certificate. -/
noncomputable def certificateQuadGeo3R04NegXMask33 : Nat := sunMask% [
  "g43/7g20/eg29/eg89/7g45/7fffff7g13/7ffffffff6ff7g41/7fffff7g129/7fffffff7g45/7g167/7f7",
  "fff7g17/7g85/7g26/effeg26/eg17/eg80/eg10/eg221/eg180/eg11/eg58/effffff7g29/6g11/eg16/e",
  "g96/effffffffefeg18/eg59/7g15/7g12/eg12/7g27/7g11/7g41/7g31/eg47/7g41/7g197/eg22/eeg11",
  "/eg34/eg18/eg34/eg18/eg238/eg11/effffffeg11/efffffeg11/efffffeg29/eg149/eg11/eg110/7g3",
  "2/7g11/7g170/7g172/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := (sunMask% ["g3240/"])
private noncomputable def m2 : Nat := certificateQuadGeo3R04NegXMask0
private noncomputable def m2c0 : Nat := certificateQuadGeo3R04NegXMask1
private noncomputable def m3 : Nat := certificateQuadGeo3R04NegXMask2
private noncomputable def m4 : Nat := certificateQuadGeo3R04NegXMask3
private noncomputable def m5 : Nat := certificateQuadGeo3R04NegXMask4
private noncomputable def m6 : Nat := certificateQuadGeo3R04NegXMask5
private noncomputable def m7 : Nat := certificateQuadGeo3R04NegXMask6
private noncomputable def m8 : Nat := certificateQuadGeo3R04NegXMask7
private noncomputable def m9 : Nat := certificateQuadGeo3R04NegXMask8
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := (sunMask% ["g3240/"])
private noncomputable def m12 : Nat := certificateQuadGeo3R04NegXMask9
private noncomputable def m13 : Nat := (sunMask% ["g3240/"])
private noncomputable def m14 : Nat := certificateQuadGeo3R04NegXMask10
private noncomputable def m15 : Nat := certificateQuadGeo3R04NegXMask11
private noncomputable def m16 : Nat := certificateQuadGeo3R04NegXMask12
private noncomputable def m17 : Nat := certificateQuadGeo3R04NegXMask13
private noncomputable def m18 : Nat := certificateQuadGeo3R04NegXMask14
private noncomputable def m19 : Nat := certificateQuadGeo3R04NegXMask15
private noncomputable def m19c0 : Nat := certificateQuadGeo3R04NegXMask16
private noncomputable def m20 : Nat := (sunMask% ["g3240/"])
private noncomputable def m21 : Nat := (sunMask% ["g3240/"])
private noncomputable def m22 : Nat := (sunMask% ["g3240/"])
private noncomputable def m23 : Nat := (sunMask% ["g3240/"])
private noncomputable def m24 : Nat := certificateQuadGeo3R04NegXMask17
private noncomputable def m24c0 : Nat := certificateQuadGeo3R04NegXMask18
private noncomputable def m25 : Nat := certificateQuadGeo3R04NegXMask19
private noncomputable def m26 : Nat := (sunMask% ["g3240/"])
private noncomputable def m27 : Nat := (sunMask% ["g3240/"])
private noncomputable def m28 : Nat := (sunMask% ["g3240/"])
private noncomputable def m29 : Nat := certificateQuadGeo3R04NegXMask20
private noncomputable def m30 : Nat := certificateQuadGeo3R04NegXMask21
private noncomputable def m31 : Nat := certificateQuadGeo3R04NegXMask22
private noncomputable def m32 : Nat := certificateQuadGeo3R04NegXMask23
private noncomputable def m33 : Nat := certificateQuadGeo3R04NegXMask24
private noncomputable def m34 : Nat := certificateQuadGeo3R04NegXMask25
private noncomputable def m35 : Nat := certificateQuadGeo3R04NegXMask26
private noncomputable def m36 : Nat := (sunMask% ["g3240/"])
private noncomputable def m37 : Nat := certificateQuadGeo3R04NegXMask27
private noncomputable def m38 : Nat := (sunMask% ["g3240/"])
private noncomputable def m39 : Nat := certificateQuadGeo3R04NegXMask28
private noncomputable def m40 : Nat := certificateQuadGeo3R04NegXMask29
private noncomputable def m41 : Nat := certificateQuadGeo3R04NegXMask30
private noncomputable def m42 : Nat := certificateQuadGeo3R04NegXMask31
private noncomputable def m43 : Nat := certificateQuadGeo3R04NegXMask32
private noncomputable def m44 : Nat := certificateQuadGeo3R04NegXMask33

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat := [8093]
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-2, 1, 1) (0, 1, 1) c1 = m1
  := by decide +kernel
private theorem sp1 : fastSparse 18 30 m1 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c2c0 : List Nat :=
  [20091, 69894, 69908, 203125, 69929, 35174, 129786, 27310, 228175, 58976, 75804, 70034, 33424,
    51816, 28379, 234885, 35853, 183656, 38849, 59083, 224060, 25650, 28836, 49944, 228179, 49485,
    70169, 49492, 223961, 374, 32739, 59209, 45722, 28466, 456, 59336, 8772, 288614, 275741,
    92795, 109801, 28447, 74686, 143456, 80391, 144162, 150939, 85322, 74727, 70359, 49806,
    256037, 248626, 9324, 79340, 21241, 102896, 228228, 118226, 9706, 9725, 104473, 1083, 217480,
    136748, 33669, 25753, 271064, 185624, 236545, 85604, 21504, 77147, 102387, 906, 207135, 9347,
    79357, 181723, 48105, 96025, 50888, 145535, 28876, 77388, 80300, 10022, 28723, 60436, 92432,
    144333, 214157, 59935, 228268, 36128, 36733, 168837, 120072, 116074, 70709, 151105, 85404,
    74846, 288945, 245978, 48060, 143754, 26094, 48525, 122321, 25859, 107555, 277491, 131075,
    59958, 60127, 45961, 207722, 110385, 60464, 212088, 1311, 131108, 39505, 60016, 74821, 198680,
    1357, 94599, 217203, 20979, 136669, 257580, 212570, 93396, 75182, 26144, 39985, 110459,
    110559, 143056, 77454, 130341, 239927, 191229, 86180, 129942, 141375, 199447, 120368, 286543,
    53429, 286549, 60620, 10402, 110644, 22352, 188303, 63054, 85839, 61387, 271244, 71336,
    256542, 157821, 228320, 182106, 228387, 217517, 129409, 22430, 48831, 21921, 22462, 154103,
    240238, 30213, 172325, 123966, 288704, 75428, 62071, 112119, 142717, 182116, 102924, 116561,
    180956, 72219, 259694, 156805, 197679, 203457, 4435, 86774, 169137, 13723, 54227, 96200,
    151352, 204433, 100744, 60762, 175234, 218664, 137190, 92742, 190716, 76206, 190573, 263181,
    110446, 131199, 151982, 180648, 253676, 77479, 3394, 229519, 110691, 165516, 75350, 29025,
    257619, 51211, 26636, 224332, 231002, 35701, 212587, 27863, 146270, 171906, 146996, 191249,
    182046, 232373, 111374, 85991, 100777, 289033, 97012, 33819, 172072, 86407, 291661, 254016,
    86880, 54856, 104795, 48158, 63271, 124405, 55163, 40285, 2754, 111061, 48966, 182192, 179310,
    204894, 55424, 146437, 263212, 26970, 175580, 87063, 166117, 311392, 271917, 232287, 219415,
    175822, 111950, 211929, 121808, 100691, 216918, 54102, 208236, 175599, 276788, 108648, 77359,
    34387, 136275, 55550, 112006, 169159, 62971, 208660, 55693, 55722, 317844, 83109, 168092,
    75287, 33700, 75298, 146815, 216322, 61966, 71323, 120527, 268321, 101713, 224368, 104692,
    130421, 11968, 22549, 213582, 185136, 112182, 80685, 96431, 163440, 204784, 189812, 119908,
    146324, 214458, 62334, 103366, 87304, 80992, 248839, 83745, 188358, 35357, 108975, 179317,
    243924, 193843, 48172, 2819, 26886, 225047, 252780, 77684, 61704, 4218, 232495, 81056, 232164,
    205816, 13498, 2877, 100989, 182331, 179041, 237710, 158106, 175385, 72234, 139024, 147259,
    86688, 48309, 112529, 248400, 188527, 152604, 86108, 101014, 12833, 26281, 232590, 22123,
    218261, 103538, 23707, 112705, 158765, 268742, 129712, 61024, 248784, 86860, 278004, 230935,
    219623, 205083, 138590, 111452, 197637, 185797, 131929, 224789, 29888, 138701, 237676, 97371,
    242181, 72837, 47800, 206582, 111692, 41444, 272365, 40878, 72930, 109003, 222372, 144571,
    111187, 4411, 193265, 242090, 197244, 55598, 105476, 306289, 64049, 81230, 158874, 257008,
    290567, 132151, 139121, 306616, 300467, 319766, 73104, 296036, 87450, 237303, 257051, 307840,
    232630, 139223, 306774, 319791, 316074, 257335, 73174, 273513, 225419, 246455, 109388, 319803,
    287562, 236244, 290872, 105972, 282903, 319813, 174074, 197144, 42400]
private theorem eq2c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1)
  c2c0 = m2c0 := by decide +kernel
private noncomputable def c2c450 : List Nat :=
  [220121, 305993, 312486, 266908, 257941, 246530, 257957, 174127, 233011, 319833, 159779, 252839,
    42537, 203721, 200582, 235984, 172773, 192960, 15070, 238145, 319847, 304615, 258858, 87973,
    302702, 33067, 73430, 106449, 88023, 209229, 246636, 81429, 190795, 112758, 310240, 112810,
    125595, 279582, 24214, 259717, 223243, 289285, 314580, 170231, 66174, 56254, 137582, 225978,
    310748, 289307, 319868, 84342, 317172, 43170, 113149, 205410, 302375, 276858, 133476, 193638,
    6448, 66617, 238335, 319873, 235841, 249350, 113199, 233529, 215153, 283002, 141987, 244144,
    285549, 220537, 277772, 292085, 148873, 160604, 43676, 16121, 82577, 149019, 78619, 286452,
    319891, 173132, 295381, 122802, 160787, 316978, 319908, 240758, 38113, 16439, 265853, 67387,
    67491, 265874, 161033, 215330, 67505, 209847, 290439, 78697, 309460, 73765, 278581, 136474,
    229929, 173186, 126686, 191133, 167032, 315489, 277032, 140830, 114258, 201648, 255173,
    293521, 114348, 149230, 44186, 28197, 273016, 44246, 319927, 305687, 17053, 189089, 283989,
    187631, 17063, 210120, 68023, 288724, 277220, 282177, 315077, 168315, 68132, 44389, 260199,
    7790, 205729, 149454, 149465, 295750, 210194, 264776, 291631, 317244, 285111, 171050, 309000,
    68317, 44601, 234180, 90107, 258460, 276011, 319940, 215776, 84672, 114923, 236874, 58086,
    17957, 202295, 202306, 101893, 179931, 299490, 290614, 289665, 303530, 68710, 162127, 288301,
    316301, 18208, 317334, 315895, 211688, 211699, 106760, 196187, 221453, 245612, 99787, 150253,
    185498, 202984, 69455, 150321, 127908, 310421, 196252, 156236, 309094, 171650, 285837, 282507,
    173647, 203017, 99952, 107331, 268174, 118056, 315373, 289795, 211004, 50735, 25144, 74485,
    79112, 319966, 256446, 270999, 256596, 153948, 107407, 203073, 203101, 319975, 319984, 178918,
    74504]
private theorem eq2c450 : m2c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1)
  c2c450 = m2 := by decide +kernel
private theorem eq2 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-2, -1, -1) (0, 1, 1) (c2c0
  ++ c2c450) = m2 := (fastChain eq2c0 eq2c450)
private noncomputable def c3 : List Nat :=
  [51543, 198460, 47102, 74547, 51571, 32292, 123741, 70024, 51734, 145181, 25761, 8236, 95182,
    214113, 192673, 20298, 59158, 59258, 150803, 8535, 59235, 51708, 70053, 45743, 188999, 398,
    79825, 20561, 130975, 51901, 79188, 144404, 107447, 20654, 50777, 217109, 47181, 39200,
    261483, 135302, 218170, 294340, 230409, 168125, 20802, 163120, 70553, 8819, 95159, 204654,
    47193, 92388, 92410, 184472, 70757, 137141, 36579, 109349, 95831, 71115, 107504, 180608,
    211909, 20401, 165782, 71006, 60397, 95204, 231946, 273757, 21581, 203360, 60255, 27542,
    154789, 198781, 1665, 22180, 47406, 26324, 237027, 52871, 9445, 204629, 224140, 52409, 92460,
    49520, 21151, 211201, 38881, 1619, 207960, 124582, 198896, 119846, 130573, 41482, 46207,
    171947, 59759, 151220, 183665, 9163, 75138, 248769, 3121, 157701, 21720, 27774, 2123, 204735,
    71126, 206767, 229316, 55892, 172451, 276380, 121750, 3918, 111029, 93711, 111570, 252749,
    87044, 224953, 97597, 223469, 111874, 280260, 63697, 112690, 110300, 1255, 9059, 70813, 84874,
    32799, 280378, 216284, 86132, 168943, 71818, 248677, 21871, 52997, 286397, 36842, 77989,
    246071, 184506, 3439, 61064, 53490, 234931, 40130, 199196, 206085, 249286, 180773, 74962,
    146309, 199022, 252269, 86361, 95498, 93609, 217305, 199492, 211353, 63759, 214417, 97044,
    12043, 2695, 40625, 117207, 147082, 30467, 83736, 55413, 169115, 35740, 72262, 41009, 254104,
    87095, 13590, 37115, 72332, 55571, 22922, 30614, 197629, 13700, 123141, 93375, 39850, 52513,
    48562, 104557, 185747, 154867, 31984, 231992, 83478, 173836, 61276, 118327, 55756, 29222,
    129961, 145817, 122099, 206770, 61467, 72627, 29597, 263769, 180930, 29060, 27844, 10730,
    104665, 147535, 54625, 62057, 11940, 30272, 62092, 91601, 137851, 234968, 135432, 224605,
    124307, 12271, 203601, 62357, 124757, 62404, 63896, 117279, 12362, 79438, 34359, 21623,
    155044, 41499, 80033, 61801, 147391, 78252, 13663, 63613, 73043, 54139, 12906, 63716, 55696,
    71655, 11641, 93844, 14095, 296930, 284279, 138047, 141732, 143869, 139252, 214652, 310868,
    315781, 300481, 230528, 14505, 248179, 225407, 317049, 208917, 98190, 214865, 282878, 298719,
    320001, 132595, 314043, 73338, 304977, 132861, 246549, 209173, 15074, 301977, 42581, 5871,
    65960, 31008, 88057, 65980, 176591, 24142, 242600, 303658, 211995, 194787, 15586, 43266,
    211473, 66768, 291127, 197827, 262210, 285555, 67049, 67072, 277570, 320027, 258218, 133692,
    297138, 309930, 271731, 38091, 16406, 241477, 294508, 180852, 67531, 16501, 307109, 216696,
    287352, 315030, 211589, 114308, 50567, 276219, 210214, 308029, 210229, 293645, 253025, 277902,
    227156, 174528, 260295, 134693, 78791, 295482, 267637, 149949, 82389, 38371, 320040, 134816,
    184787, 227355, 202969, 99819, 284248, 150382, 222580, 288594, 193666, 150567, 287079, 320062,
    299238, 128960, 234800, 45593, 268043, 157481, 163112, 251872, 256020]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, -1, -1) (0, 1, 1) c3 =
  m3 := by decide +kernel
private noncomputable def c4 : List Nat :=
  [35102, 75777, 47078, 8120, 8211, 115854, 207104, 8202, 198000, 47599, 51562, 76683, 273885,
    32660, 230863, 20466, 79845, 20629, 35547, 25833, 32351, 20967, 142825, 25624, 25785, 244571,
    253914, 100247, 198790, 20320, 8490, 214134, 48326, 47131, 198504, 51946, 118215, 46234,
    21494, 92305, 76783, 50904, 91319, 21404, 48073, 36378, 77111, 82754, 50030, 137811, 52759,
    95274, 77123, 120328, 304940, 189978, 72996, 4463, 203332, 151099, 206340, 76111, 142681,
    52853, 91475, 85572, 76766, 253535, 138194, 100495, 246046, 206054, 71410, 80622, 130778,
    229278, 146918, 185166, 191333, 30300, 193328, 144113, 103344, 136810, 168502, 152287, 306348,
    257742, 37685, 136131, 158830, 105434, 239950, 51068, 51086, 4591, 185985, 142617, 301341,
    277642, 170983, 255416, 92668, 202360, 204084]
private theorem eq4 : m3 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -1, -1) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [217021, 207104, 35857, 32226, 115854, 184055, 8211, 25369, 25359, 8288, 8202, 25479, 109784,
    20955, 145141, 20466, 25489, 48326, 92313, 165449, 102345, 51946, 69984, 76711, 20967, 76127,
    198790, 75851, 93021, 217082, 48073, 224219, 9477, 222173, 76783, 79635, 100247, 21218, 80238,
    110094, 47131, 229173, 70608, 129305, 22148, 102354, 102728, 36599, 145448, 52759, 240800,
    93001, 33592, 204983, 110507, 208176, 41463, 224043, 39285, 253519, 9516, 118215, 21113,
    230674, 52921, 123883, 110306, 141224, 145619, 253535, 120328, 91377, 2003, 158147, 53400,
    11743, 151481, 3521, 27814, 86286, 30316, 103344, 136810, 276774, 246256, 37685, 151756,
    198716, 205875, 82459, 52747, 9150, 218540, 61165, 131151, 124172, 208004, 77392, 1956,
    137126, 21779, 26005, 158176, 276484, 11065, 135417, 118339, 131411, 61487, 80622, 10526,
    11815, 310019, 172289, 146288, 172336, 86387, 23408, 193328, 144113, 46133, 147046, 167239,
    27875, 261607, 62433, 199289, 111860, 169120, 172623, 151729, 253456, 37709, 34369, 147318,
    154203, 105434, 142565, 306284, 55552, 206693, 248573, 185985, 30775, 320078, 109661, 191693,
    254427, 155461, 148300, 159869, 320080, 279611, 214034, 242849, 31116, 155693, 320108, 260689,
    220604, 92073, 148995, 160814, 140623, 170762, 149681, 277295, 215697, 230073, 212957, 103831,
    103854, 82164, 320120, 273466, 31633, 171770, 19979]
private theorem eq5 : m3 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -3, -3) (0, 1, 1) c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [35102, 75777, 217021, 47078, 31648, 115854, 8202, 184055, 25359, 47599, 45693, 141, 8288,
    20466, 69984, 109784, 20967, 35547, 25624, 244571, 142825, 100247, 80372, 25785, 51946, 76783,
    9477, 8490, 46234, 92305, 129305, 48073, 9914, 77111, 76092, 118215, 145448, 145619, 77123,
    74747, 189978, 61487, 3521, 198994, 54558, 306348, 75851, 151124, 9516, 28672, 151099, 203248,
    52853, 21267, 240187, 156829, 29115, 38802, 218540, 138194, 120328, 49591, 274243, 146103,
    71410, 151481, 129165, 11815, 172289, 222402, 173885, 23308, 111383, 208176, 185166, 208478,
    30316, 144113, 248830, 261607, 62433, 276774, 152287, 246256, 86644, 37685, 172623, 154203,
    163771, 142565, 306284, 4463, 239950, 208396, 185985, 191693, 167499, 190046, 311746, 276611,
    148300, 197749, 277642, 149681, 130753, 234271, 103831, 82164, 171770, 58923]
private theorem eq6 : m3 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -1, -3) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [207104, 35857, 51566, 32226, 20220, 185615, 25359, 184055, 230863, 47599, 20439, 48326, 25489,
    45710, 92313, 25833, 20320, 100217, 74560, 20629, 76711, 25315, 116010, 273885, 32660, 47119,
    32351, 142825, 39404, 198790, 47131, 70071, 198504, 253914, 231908, 203332, 76127, 21404,
    154623, 110094, 217082, 79635, 214134, 229173, 9516, 243883, 41463, 224043, 82754, 48444,
    50904, 49555, 82459, 52343, 120328, 31958, 110507, 103142, 179335, 50030, 151099, 142681,
    91319, 110306, 145619, 77123, 137126, 204983, 244589, 151910, 29507, 313904, 143807, 249393,
    237066, 189978, 151481, 229549, 181700, 86387, 103344, 136810, 276774, 237014, 136131, 154203,
    55552, 22864, 144719, 253519, 8882, 198716, 116774, 206340, 1132, 1286, 52747, 128318, 9150,
    85572, 253535, 138194, 61165, 22983, 246046, 26005, 137232, 23008, 207090, 146103, 3521,
    130778, 223668, 237521, 310019, 102068, 146288, 22575, 185166, 193328, 207141, 53958, 217192,
    79717, 260500, 30578, 147244, 34369, 111957, 105434, 142565, 207202, 51068, 62926, 78263,
    51086, 248573, 4591, 83895, 152740, 30775, 36251, 82052, 109661, 64975, 291018, 197735,
    176450, 301341, 91936, 209368, 226089, 31108, 67063, 220604, 43682, 78589, 223042, 88781,
    148995, 133784, 16362, 293451, 215579, 179856, 227103, 256328, 120162, 212957, 298859]
private theorem eq7 : m3 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -3, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private theorem sp7 : fastSparse 18 30 m7 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [21, 240046, 25359, 20189, 207104, 35861, 32292, 74551, 184055, 25369, 51571, 277654, 76666,
    20298, 192673, 25479, 51584, 212485, 109784, 8484, 342, 79188, 20654, 69984, 8288, 25489,
    145141, 223, 20580, 20522, 8317, 92313, 50753, 48041, 102345, 35227, 217109, 79635, 224043,
    51754, 59235, 196965, 100217, 217082, 1210, 20818, 280364, 230409, 198479, 203187, 70553,
    49962, 39404, 70242, 20401, 50777, 165780, 48073, 59872, 165449, 51946, 224219, 50816, 222693,
    33592, 253519, 22148, 1132, 71006, 207819, 31958, 39463, 129305, 154623, 110094, 70862, 9477,
    79232, 92410, 116774, 204136, 82657, 21218, 26324, 80238, 70670, 102354, 102728, 52747,
    203360, 194204, 70757, 198781, 92460, 49520, 52717, 123883, 82459, 212525, 94479, 52871,
    253535, 9009, 198896, 21874, 27774, 131411, 165852, 93711, 246297, 30578, 73002, 41482, 34369,
    9516, 96240, 47406, 28672, 198716, 21113, 1286, 70813, 52921, 211201, 123104, 48572, 145619,
    156829, 70612, 207166, 1956, 151839, 206603, 40423, 11674, 204983, 131811, 72565, 158176,
    53247, 53254, 276484, 135856, 11743, 74929, 53440, 206767, 151481, 301206, 3521, 61986,
    180930, 124625, 172289, 184457, 207141, 117207, 206148, 4931, 236158, 276774, 117279, 131977,
    138442, 223091, 260533, 252741, 46447, 41463, 223469, 37709, 199723, 219705, 112563, 12691,
    142565, 152625, 248573, 112690, 33548, 94508, 33188, 141255, 39850, 47348, 171947, 21387,
    145448, 59737, 76024, 240800, 237027, 141224, 9163, 1665, 85584, 240187, 145954, 208004,
    77392, 1726, 166154, 1737, 86132, 192746, 26005, 158147, 53400, 72611, 216880, 169251, 184510,
    61408, 235732, 145817, 1838, 206512, 189316, 40130, 61487, 223668, 27814, 29631, 26697, 55783,
    131484, 11294, 180773, 116202, 147046, 167239, 53999, 302784, 182180, 55293, 212181, 62357,
    83736, 223073, 214373, 246113, 199289, 217192, 237753, 224825, 135461, 218130, 165879, 193488,
    213724, 5024, 22018, 12488, 229621, 144583, 260506, 27904, 35740, 164002, 172623, 111884,
    207461, 151756, 124545, 112608, 26976, 61801, 254104, 37101, 280260, 306284, 13615, 207203,
    41550, 62924, 55552, 235610, 23668, 73043, 5091, 269327, 54204, 185213, 41143, 30627, 14505,
    196452, 289161, 85030, 214865, 155461, 73338, 200537, 291018, 152990, 169954, 248940, 176514,
    133063, 133092, 172879, 242849, 226248, 264290, 226263, 31116, 281972, 235837, 285525, 242905,
    192165, 142762, 193314, 88713, 286261, 320108, 307072, 56810, 38091, 275110, 92181, 293451,
    313023, 315030, 261446, 50567, 275375, 114416, 270324, 293604, 68048, 201960, 179856, 149681,
    256328, 293645, 157359, 287495, 307788, 320140, 82164, 221487, 293916, 270974]
private theorem eq8 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, -3, -3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private noncomputable def c9 : List Nat :=
  [51543, 31648, 217021, 32226, 28395, 45743, 198460, 115854, 25761, 74632, 241883, 204629, 71115,
    8202, 47131, 59191, 398, 47181, 75851, 21533, 26346, 1619, 27542, 9920, 109349, 198790,
    143807, 36842, 192874, 20802, 150887, 85338, 184472, 21131, 230674, 138231, 26143, 120328,
    49591, 50035, 2092, 286397, 32519, 29597, 63900, 246256, 79717, 87044, 147318, 83895, 208917,
    31199, 320149]
private theorem eq9 : m8 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -5, -5) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [8093]
private theorem eq10 : m8 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -7, -7) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [8093]
private theorem eq11 : m8 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -5, -7) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [35093, 74530, 32226, 48290, 224024, 79181, 74560, 8162, 51566, 45743, 398, 20311, 8281, 184430,
    48326, 59191, 36521, 76138, 261084, 28395, 47131, 32351, 145261, 92489, 52511, 443, 70543,
    48444, 150887, 203248, 208103, 230674, 70926, 28579, 203418, 35682, 144309, 157755, 169234,
    110736, 241410, 146288, 96555, 78180, 97379, 213732, 124990, 13663, 83895, 109661, 254428,
    142622, 125453, 253005, 123683, 78800, 320168]
private theorem eq12 : m8 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -7, -5) (0, 1, 1) c12
  = m12 := by decide +kernel
private theorem sp12 : fastSparse 18 30 m12 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat := [8093]
private theorem eq13 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, -1, -3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [51543, 207104, 32226, 35861, 74551, 51566, 32292, 25315, 74560, 184055, 70024, 25761, 51730,
    70090, 107447, 192673, 20298, 212487, 20580, 214113, 25489, 20654, 79829, 8281, 48326, 47131,
    92313, 51897, 102345, 100217, 20538, 116010, 45743, 70071, 95831, 398, 20955, 47119, 79188,
    59235, 35227, 39200, 76711, 20802, 150887, 20401, 39404, 79635, 129305, 217082, 8882, 123883,
    165780, 204654, 32351, 50777, 229173, 224219, 211909, 137934, 60331, 224043, 95159, 110094,
    196965, 253519, 185043, 92388, 9516, 76127, 77004, 154623, 100315, 131055, 224140, 70757,
    1132, 203360, 1665, 60389, 75119, 51754, 80238, 39687, 92489, 85372, 52759, 198790, 48444,
    39463, 47406, 116774, 49555, 21131, 92460, 145448, 211201, 94479, 9009, 31958, 252269, 41463,
    12691, 94508, 85387, 82459, 52747, 52343, 145619, 137126, 2003, 198896, 11674, 204983, 71818,
    158147, 110507, 137232, 10369, 2121, 313904, 143807, 249393, 151481, 199196, 229549, 172336,
    116516, 86387, 30316, 214232, 207141, 142725, 217192, 30578, 97597, 219705, 158726, 154203,
    112690, 21207, 110300, 123141, 96240, 154789, 203248, 33241, 1569, 38881, 9150, 45981, 240187,
    229299, 85633, 11006, 72565, 29507, 276484, 135856, 174849, 116415, 286397, 36842, 74929,
    77997, 216880, 169251, 184510, 3439, 26204, 61064, 206520, 3521, 11180, 180284, 104651,
    237521, 229316, 95496, 199492, 103142, 22575, 138024, 132060, 104743, 12043, 37406, 117207,
    103344, 136810, 236150, 199289, 35740, 41482, 237014, 111874, 34369, 254104, 105434, 13663,
    55552, 22864, 30614, 248573, 83895, 152740, 198716, 21113, 1286, 59699, 47348, 9163, 48572,
    156819, 253535, 61155, 207166, 3121, 185747, 1737, 246046, 198939, 182015, 60940, 26005,
    131815, 173836, 61276, 272336, 236119, 23008, 1808, 207090, 135417, 85812, 168167, 205032,
    131411, 235732, 206770, 189316, 174898, 2380, 29597, 310019, 26697, 10730, 181700, 54648,
    146288, 93609, 95543, 272396, 122583, 163579, 62092, 116555, 193328, 111029, 302784, 55293,
    51366, 259085, 276774, 117279, 62723, 79717, 158715, 260506, 266450, 211962, 13570, 33963,
    41550, 62926, 146591, 146607, 51086, 23668, 206693, 5099, 54139, 41143, 138047, 64151, 309133,
    30775, 320078, 303797, 36251, 35752, 105539, 200003, 97903, 82692, 137425, 317049, 289161,
    208974, 109661, 73338, 291018, 301955, 209109, 253275, 159869, 248940, 42581, 176514, 206849,
    73418, 133092, 65980, 176591, 172879, 66004, 278309, 242600, 211993, 298040, 279611, 186660,
    179588, 209368, 186718, 186725, 242849, 226248, 31116, 50391, 281972, 258073, 285521, 242905,
    67063, 260689, 220604, 43682, 92073, 282002, 320181, 223042, 88781, 201428, 133784, 311130,
    160814, 226445, 38091, 16362, 310811, 293451, 43968, 113698, 140623, 262381, 216696, 170967,
    315030, 165601, 264817, 179856, 227103, 256328, 283356, 78800, 267637, 58075, 81711, 212957,
    103854, 19454, 243855, 298859, 270974, 171696, 150567, 320062, 320120, 255979, 123408, 273470,
    293944, 192571, 163018, 150597, 128960, 45593, 171770, 58876, 157481, 249165]
private theorem eq14 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, -3, -1) (0, 1, 1) c14
  = m14 := by decide +kernel
private noncomputable def c15 : List Nat :=
  [25259, 20189, 8162, 49818, 58957, 48290, 219205, 8288, 8405, 150803, 51571, 59262, 38718,
    118598, 20561, 241884, 20439, 261483, 144404, 145576, 20637, 71107, 168125, 247941, 188999,
    47181, 123600, 184919, 294340, 102599, 110306, 95204, 8236, 47599, 52871, 207960, 39766,
    216284, 51708, 52920, 116050, 128318, 243883, 121643, 154867, 244589, 151910, 27814, 30272,
    251905, 36986, 199666, 97516, 136141, 73043, 144719, 82754, 206340, 198781, 21151, 84874,
    171947, 59737, 32799, 138194, 27542, 80492, 124189, 60495, 263721, 280378, 198887, 11047,
    266721, 61467, 72627, 11294, 104665, 54625, 172451, 112208, 204319, 203601, 124757, 252741,
    41009, 93844, 310868, 308557, 176450, 125453, 242655, 43266, 320197, 66768, 78589, 148978,
    136461, 215352, 307109, 255090, 210229, 174528, 78791, 84667, 92192, 134816, 90465, 184787,
    304215, 45647]
private theorem eq15 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -5, -1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35093, 75782, 240046, 20189, 48290, 8162, 219205, 8288, 49818, 28395, 25479, 277654, 25778,
    8464, 20637, 184919, 51584, 76666, 198479, 109784, 123600, 102354, 69984, 145141, 26324,
    76138, 212525, 33592, 20522, 206340, 102599, 70670, 52871, 243883, 9477, 40423, 27814, 78180,
    124990, 73043, 145261, 52717, 52602, 116050, 204136, 218540, 129089, 144309, 3175, 194159,
    157755, 246071, 53440, 110736, 229269, 29631, 221740, 75443, 53999, 93711, 96555, 260533,
    252741, 12636, 97516, 207461, 280260, 142565, 54204, 214852, 254428, 169954, 142622, 125453,
    307109, 255090, 89781, 270324, 84667, 270562, 134816, 287030]
private theorem eq16 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -7, -3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [20189, 8162, 49818, 198460, 25359, 25369, 8288, 28395, 150803, 8317, 25479, 69984, 51571,
    145141, 51946, 165449, 109784, 137141, 144404, 48073, 71115, 180608, 33592, 93021, 247941,
    51584, 198479, 74632, 47181, 294340, 184472, 26324, 102599, 8236, 51708, 102354, 204136,
    52871, 95204, 9920, 9477, 36986, 222173, 10061, 70670, 110306, 218540, 70612, 154867, 11743,
    27814, 61986, 249286, 288701, 231448, 2695, 93711, 246297, 97516, 11586, 73043, 54204, 52717,
    70813, 171947, 59737, 27542, 208004, 253946, 29222, 53400, 246071, 61467, 221740, 104665,
    216416, 122550, 63759, 172451, 214321, 147046, 167239, 124757, 260533, 252741, 207461, 147318,
    280260, 142565, 319340, 303579, 225195, 221839, 125453, 112775, 209383, 78504, 142762, 88715,
    320108, 307072, 307109, 180342, 277149, 89781, 270324, 210229, 293645, 174528, 277295, 78791,
    299238, 31633, 234800]
private theorem eq17 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -5, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 30 m17 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [35093, 75782, 47073, 25259, 20189, 20206, 219205, 8162, 8484, 58957, 49818, 38718, 25479,
    198479, 241884, 145576, 20637, 247941, 79618, 294340, 28395, 193430, 184919, 76138, 33592,
    123600, 168774, 243883, 20522, 8405, 206340, 102599, 39860, 84874, 8952, 121643, 221740,
    230275, 78180, 54204, 82754, 145261, 52717, 52602, 110306, 52489, 59737, 128318, 32799,
    204136, 129089, 39766, 124189, 60495, 206603, 157755, 260729, 110736, 27814, 306268, 217294,
    54625, 224567, 251905, 219041, 124757, 260533, 199666, 97516, 311609, 41499, 136141, 124988,
    83873, 96906, 55658, 97745, 287641, 292649, 142622, 125453, 287755, 215352, 255090, 277139,
    320209, 89781, 270324, 183070, 215696, 84667, 134753, 304215, 320227]
private theorem eq18 : m14 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -7, -1) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19c0 : List Nat :=
  [35102, 20091, 69894, 47102, 198460, 8202, 74561, 141, 45693, 28836, 150803, 107447, 35547,
    51778, 76683, 33438, 69984, 27379, 123741, 224060, 145181, 102553, 70053, 25660, 48034, 398,
    188999, 59235, 51901, 79825, 8490, 150869, 45722, 39459, 95901, 76783, 196961, 25624, 115984,
    253515, 258822, 50777, 100247, 80372, 48396, 217122, 59790, 71115, 70630, 224140, 60016,
    231970, 21581, 21494, 311446, 36566, 138217, 184472, 118215, 39755, 26324, 203248, 116311,
    171947, 1619, 74745, 236060, 229252, 60274, 1357, 9196, 46234, 48073, 84824, 239371, 79357,
    181723, 142660, 188962, 110300, 46199, 74821, 217203, 1646, 52513, 26080, 91475, 76092, 79340,
    93371, 48470, 118242, 95274, 48572, 93396, 36599, 91354, 36642, 77363, 9059, 60127, 224115,
    137811, 77123, 22180, 1443, 29115, 71082, 52853, 84874, 70783, 71283, 230448, 11144, 271236,
    136605, 218549, 129409, 247979, 71468, 120103, 171906, 157701, 157754, 124592, 129961, 94608,
    241916, 10113, 259520, 271445, 10490, 61487, 3501, 53055, 61986, 29025, 29597, 22462, 54575,
    124625, 61135, 75414, 268321, 54625, 61147, 198700, 52409, 75193, 50933, 218664, 237577,
    40401, 154867, 76206, 190563, 146103, 136312, 282833, 116453, 34025, 50851, 184549, 120496,
    94652, 249286, 96148, 147535, 278004, 191249, 23308, 124879, 11940, 172387, 85991, 163579,
    55875, 214419, 137937, 55892, 91601, 208478, 191333, 138613, 86436, 36962, 224605, 206533,
    53958, 55187, 93711, 30467, 26821, 62433, 152287, 56025, 169115, 72996, 37685, 87063, 147259,
    223469, 86688, 248400, 77739, 100691, 87105, 197629, 169159, 37823, 2996, 87159, 4626, 185985,
    63716, 55696, 131790, 21708, 53490, 116864, 48769, 154698, 172289, 30215, 119036, 11876,
    34084, 63759, 141404, 96431, 105027, 163440, 169570, 12043, 117006, 229366, 63142, 119883,
    144541, 108950, 62357, 203623, 175510, 40724, 119237, 63335, 54090, 246256, 243926, 244598,
    72149, 278146, 40301, 62497, 124490, 204902, 108868, 62568, 103454, 4218, 147601, 208325,
    229462, 240949, 83262, 61745, 257742, 86635, 21623, 175822, 151729, 41009, 131759, 111950,
    249906, 179175, 104942, 163771, 13590, 5057, 4506, 208396, 23668, 4591, 97728, 62971, 56078,
    112046, 73084, 63699, 30654, 37155, 218703, 253946, 138495, 137190, 235015, 241408, 27844,
    62057, 185393, 217305, 194058, 207141, 260417, 217953, 182192, 261607, 83201, 62461, 268761,
    119258, 72187, 21979, 199135, 199321, 119930, 138999, 211400, 61721, 151670, 244826, 111745,
    229621, 163716, 156715, 155044, 259694, 219415, 22819, 174750, 208236, 155360, 239950, 94396,
    63613, 29399, 218261, 139089, 306303, 297738, 300450, 272400, 14095, 289080, 64114, 64199,
    282549, 223114, 141732, 143869, 307842, 256687, 14155, 158954, 225195, 286424, 214652, 125081,
    199986, 310868, 73138, 315781, 214682, 105582, 225215, 75617, 97999, 219888, 249202, 167499,
    190046, 258910, 65437, 87844, 320246, 320257, 316926, 305993, 300651, 256128, 254479, 250176,
    194670, 148300, 209164, 291987, 209173, 174130, 250204, 197757, 301761, 159902, 108338,
    320279, 320289, 301977, 73407, 88006, 285205, 207222, 65980, 320308, 258026, 160077, 46603,
    92643, 312198, 157119, 24142, 266981, 73759, 215330, 122836, 31238, 140630, 95552, 195385,
    170808, 174474, 287910, 209910, 76456, 94998, 287352, 270096, 215520, 134211, 114216, 89543,
    255165, 257634, 44117, 117789, 114329, 281102, 179758, 305668, 89732, 260139, 286888, 34773,
    238867, 264640, 134437, 320325, 7742, 220915, 201856, 284036]
private theorem eq19c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1, 1)
  c19c0 = m19c0 := by decide +kernel
private noncomputable def c19c450 : List Nat :=
  [279870, 220965, 296603, 201937, 17390, 320346, 320361, 255416, 89974, 127046, 255455, 303249,
    256317, 309000, 149681, 202007, 189619, 227142, 247421, 297354, 48255, 34847, 258450, 291244,
    171098, 255692, 134737, 114923, 303360, 134777, 301632, 320376, 257538, 24819, 17887, 82389,
    106595, 202293, 312049, 278838, 187977, 299788, 90406, 202360, 165096, 183088, 181349, 230073,
    217864, 103831, 253735, 120191, 314608, 103899, 165121, 122962, 178215, 285060, 207268, 69031,
    101374, 216005, 90703, 291268, 318510, 150029, 153705, 320394, 184290, 241578, 309225, 316349,
    69252, 320406, 197885, 45201, 69358, 99620, 267862, 239841, 101495, 239867, 35453, 216132,
    181502, 107124, 101981, 193176, 285784, 192508, 99819, 127857, 69511, 101576, 309094, 320429,
    127944, 153865, 302568, 150510, 193666, 150567, 192549, 299238, 99996, 204084, 293944, 91044,
    69743, 156312, 320441, 228090, 234800, 108534, 100196]
private theorem eq19c450 : m19c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1,
  1) c19c450 = m19 := by decide +kernel
private theorem eq19 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-2, 1, -1) (0, 1, 1)
  (c19c0 ++ c19c450) = m19 := (fastChain eq19c0 eq19c450)
private noncomputable def c20 : List Nat := [8093]
private theorem eq20 : m19 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, 3, -1) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [8093]
private theorem eq21 : m19 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, 1, -3) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat := [8093]
private theorem eq22 : m19 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, 3, -3) (0, 1, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 30 m22 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat := [8093]
private theorem eq23 : m19 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, 1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c24c0 : List Nat :=
  [74547, 207104, 69902, 35857, 51562, 25315, 74560, 32660, 25761, 230863, 70024, 51708, 20298,
    45710, 75861, 8236, 45722, 47129, 28838, 70071, 130975, 47119, 48326, 92305, 20637, 48485,
    49492, 206545, 25660, 51897, 47599, 188999, 8405, 33548, 116010, 36510, 85160, 240078, 198030,
    142825, 20828, 79635, 8643, 184409, 74672, 129812, 82754, 39472, 32347, 231908, 273885,
    256037, 253914, 52693, 93396, 203351, 261483, 104463, 253515, 294340, 52920, 21404, 32799,
    168067, 229173, 203332, 253535, 9009, 9324, 93375, 217201, 21151, 91319, 46207, 110306, 85387,
    77123, 9508, 47406, 91355, 52759, 110068, 214157, 36566, 224140, 151124, 92388, 144182, 857,
    144447, 144333, 9883, 1286, 240807, 837, 906, 70572, 272329, 168125, 85560, 71107, 60397,
    253262, 32460, 237495, 93059, 102766, 198790, 780, 1210, 9725, 60208, 296844, 243883, 181678,
    38727, 59956, 181509, 96025, 1132, 145576, 131102, 150969, 194223, 9901, 288241, 288945,
    70783, 31802, 142681, 9832, 151099, 101685, 45926, 1255, 77004, 39755, 206340, 151946, 11047,
    196386, 1808, 204735, 234931, 245547, 10490, 301204, 26248, 156973, 54625, 21113, 280378,
    91416, 168092, 244589, 86180, 29507, 61276, 199447, 231823, 53301, 254050, 207090, 131200,
    241255, 241791, 53437, 206729, 29247, 143807, 172255, 63040, 184506, 145791, 77499, 222705,
    74945, 256542, 281573, 53540, 123926, 39951, 258768, 182106, 206085, 29597, 23139, 231002,
    10558, 22428, 30213, 152173, 116301, 128277, 123980, 191249, 168854, 146288, 224264, 91522,
    75182, 46277, 166634, 175234, 60809, 198887, 216284, 40401, 1737, 22983, 75245, 71818, 151982,
    272336, 33644, 266721, 199160, 191068, 216322, 3439, 282835, 175626, 208077, 137096, 173967,
    94652, 38830, 240238, 86860, 173857, 181700, 36895, 172451, 116555, 12043, 163859, 303761,
    199625, 41387, 179110, 86547, 124350, 136810, 138975, 124757, 260500, 147244, 266450, 97597,
    237014, 235586, 146503, 101014, 241635, 105468, 112002, 203248, 61165, 151356, 124189, 21704,
    137190, 29469, 131407, 181938, 130341, 197045, 166161, 110768, 219165, 11180, 72627, 104692,
    231443, 246379, 103142, 137937, 86387, 213138, 131499, 104745, 185859, 276732, 290733, 230843,
    2493, 184580, 105074, 63166, 242059, 12112, 13235, 237643, 55044, 53902, 77558, 63267, 124405,
    111029, 13312, 175510, 62404, 55413, 239516, 141622, 206582, 50287, 274238, 100950, 151645,
    232269, 117407, 240455, 83262, 86618, 72996, 87063, 259690, 136141, 91715, 192910, 71616,
    62937, 5099, 269323, 144719, 12906, 54168, 41163, 208427, 158765, 12952, 152740, 60495,
    198939, 86361, 72699, 251905, 53726, 228961, 214232, 137333, 158318, 158350, 97234, 246099,
    185925, 63247, 23464, 48158, 103344, 204697, 32967, 12328, 107895, 259608, 78175, 54090,
    256997, 26896, 129404, 23586, 117353, 205816, 22028, 2877, 103470, 253383, 152451, 11535,
    27943, 211929, 223439, 13570, 96778, 12752, 216918, 206677, 116696, 97695, 12833, 51086,
    77783, 62991, 63697, 112690, 288963, 100687, 116990, 245133, 117011, 277308, 40621, 53848,
    3837, 100920, 3853, 91654, 144127, 168178, 208216, 138735, 218130, 285959, 165749, 168518,
    211962, 61780, 4513, 51068, 81177, 41576, 30686, 214529, 87450, 30746, 257051, 181077, 125055,
    256687, 36251, 35744, 290360, 139247, 105539, 306774, 305265, 82052, 97903, 320450, 236219,
    249983, 219827, 143887, 237979, 317032, 168603, 310147, 205225, 64509, 208879, 194482, 64565,
    242420, 194549, 242432, 179391, 225419, 176105, 108122]
private theorem eq24c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1, 1)
  c24c0 = m24c0 := by decide +kernel
private noncomputable def c24c450 : List Nat :=
  [254260, 249313, 232780, 81358, 159485, 109661, 64975, 257359, 320001, 248655, 259465, 220121,
    173601, 304966, 308606, 254492, 319833, 250177, 98666, 320474, 156580, 159977, 228486, 172841,
    301992, 253878, 106449, 88057, 91936, 65980, 15217, 301352, 209269, 5924, 15254, 133104,
    142440, 186617, 276018, 91991, 88199, 112810, 254620, 242655, 34615, 254635, 265660, 73574,
    297055, 176659, 186749, 313768, 289307, 286673, 226089, 300733, 193293, 267120, 128527, 6138,
    269644, 300741, 310277, 160413, 209448, 236894, 306973, 66504, 133312, 226203, 160424, 320490,
    269798, 137630, 133405, 274763, 125843, 140096, 284924, 320504, 66534, 216624, 320513, 6414,
    304644, 81526, 133476, 50391, 285516, 200979, 254717, 258077, 176821, 276184, 211473, 24321,
    126014, 32173, 193025, 302413, 306702, 28022, 177146, 300820, 192292, 133569, 160530, 320542,
    311521, 24443, 43557, 254877, 313395, 254886, 16011, 292068, 320553, 120133, 94014, 253789,
    92021, 312577, 264484, 197827, 261118, 297133, 320027, 262284, 311112, 88738, 201322, 223042,
    237245, 309930, 201330, 265474, 282040, 175052, 246948, 261024, 113509, 263304, 320568,
    247030, 312969, 272842, 34700, 261394, 117621, 238569, 38091, 319910, 28180, 136461, 135602,
    294508, 177383, 56882, 140642, 307109, 314928, 320585, 216696, 282101, 16549, 277611, 252020,
    170983, 218067, 259400, 57157, 320598, 258269, 57274, 238745, 320623, 284931, 258982, 57355,
    57372, 296323, 231257, 278695, 313023, 260877, 211589, 283918, 49200, 165601, 184780, 44135,
    261335, 275327, 16974, 89621, 287237, 126840, 119477, 38262, 286888, 281162, 265958, 216728,
    47885, 264598, 315546, 7671, 258399, 287983, 68082, 255343, 179825, 260161, 320637, 223573,
    75729, 290472, 234079, 127007, 201894, 245742, 295750, 114635, 44467, 245097, 243249, 260717,
    149568, 251277, 292321, 149678, 17505, 247394, 17577, 315098, 227114, 223481, 90076, 191144,
    195859, 245596, 258460, 320642, 293688, 114903, 74097, 149910, 114927, 120162, 269185, 251345,
    251374, 288070, 190290, 24823, 234271, 286998, 240007, 92668, 181349, 212809, 134816, 184131,
    167728, 320669, 311219, 264881, 312799, 31510, 305825, 270699, 300165, 271397, 259130, 183268,
    58536, 90671, 45028, 284944, 181430, 255869, 27153, 320394, 263009, 178392, 19040, 101442,
    221377, 227640, 320676, 320696, 19235, 276631, 320714, 184010, 185490, 284248, 309885, 304215,
    234689, 243851, 127969, 188897, 273388, 188919, 251816, 253210, 25144, 162983, 192582, 198392,
    256446, 35073, 178827, 196309, 107407, 185582, 320724, 271032, 234879, 212368, 211112, 319984,
    228139]
private theorem eq24c450 : m24c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1,
  1) c24c450 = m24 := by decide +kernel
private theorem eq24 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-2, -1, 1) (0, 1, 1)
  (c24c0 ++ c24c450) = m24 := (fastChain eq24c0 eq24c450)
private noncomputable def c25 : List Nat :=
  [81880, 204282, 25259, 58957, 20220, 69929, 8165, 94364, 165454, 84, 20320, 51755, 76683,
    198504, 272305, 224031, 75918, 82183, 51804, 32872, 79225, 51734, 49459, 35654, 204294,
    198000, 224064, 219205, 70543, 118598, 207919, 228206, 70169, 108570, 8490, 100217, 39272,
    8900, 8471, 9043, 196984, 214113, 81940, 245954, 153985, 28597, 143736, 171821, 308128, 60196,
    48003, 180622, 8564, 100238, 92404, 49555, 76127, 27574, 183673, 26381, 198526, 190547, 8882,
    52409, 92715, 96048, 116801, 46234, 1075, 123841, 102553, 76111, 92460, 39860, 70934, 48562,
    241884, 104519, 224176, 93324, 52375, 50030, 71082, 110005, 52510, 1896, 21286, 32888, 230409,
    236545, 217149, 222222, 184919, 145215, 151151, 52343, 52513, 52871, 84825, 39727, 100495,
    85633, 261575, 54367, 241410, 147535, 53749, 144513, 206104, 211193, 21241, 228230, 154359,
    70813, 145466, 76003, 151194, 25969, 51338, 75249, 151910, 119848, 30043, 259551, 110507,
    85775, 2121, 286529, 120091, 36771, 10680, 11929, 29724, 224589, 169587, 185197, 53821,
    242152, 138642, 97202, 109548, 86937, 219404, 112312, 103260, 104768, 107826, 185389, 95650,
    30433, 53958, 181039, 87277, 248381, 12351, 246267, 302878, 147174, 4380, 229621, 179055,
    79713, 219705, 145606, 116237, 45938, 92489, 128318, 85626, 85572, 120629, 25996, 279293,
    1707, 129333, 205916, 22249, 145971, 190573, 269291, 72565, 151437, 23037, 54339, 52997,
    49608, 11253, 194446, 61609, 141523, 204782, 296880, 131626, 80684, 212151, 169571, 182124,
    83624, 34187, 213362, 32945, 34217, 55933, 29788, 54931, 82031, 248364, 124716, 34275, 87247,
    32079, 212637, 72809, 92614, 279506, 2674, 263466, 86976, 4957, 40770, 152269, 205923, 208325,
    142305, 119933, 235753, 242218, 12456, 111187, 78225, 199353, 260542, 96700, 232286, 154166,
    61800, 156556, 320749, 320756, 139184, 200013, 214682, 73161, 302284, 105793, 14343, 236646,
    248884, 169813, 64991, 275890, 310572, 14675, 318926, 66174, 228502, 289955, 139848, 56300,
    198214, 139966, 165956, 298092, 226213, 278411, 240747, 316475, 51320, 209661, 133596, 140358,
    252303, 278467, 130140, 43647, 307059, 220662, 149023, 18284, 211688, 58329, 221169, 320782,
    320799, 18482, 221228, 212859, 249488, 202640, 272096, 69100, 99490, 216061, 216076, 320807,
    290257, 202982, 282467, 180190]
private theorem eq25 : m24 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, -1, 3) (0, 1, 1) c25
  = m25 := by decide +kernel
private noncomputable def c26 : List Nat := [8093]
private theorem eq26 : m25 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -1, 7) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [8093]
private theorem eq27 : m25 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -3, 5) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [8093]
private theorem eq28 : m25 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -1, 5) (0, 1, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 30 m28 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [79156, 35172, 80359, 20582, 245, 70264, 92987, 51922, 236040, 75821, 79232, 25434, 107447,
    95813, 52232, 20401, 59165, 52439, 92702, 80492, 184430, 184060, 20258, 141208, 20663, 85309,
    74854, 137783, 175198, 217294, 229410, 28453, 51972, 59385, 59687, 104218, 185631, 93417,
    311441, 83145, 85777, 146823, 253985, 154738, 244006, 240163, 91634, 241729, 51876, 59262,
    123141, 1408, 70926, 21259, 39687, 35895, 120437, 265272, 145707, 83478, 61915, 154887,
    138311, 10581, 190724, 45870, 86878, 93618, 163434, 172483, 54782, 110996, 116632, 83657,
    142300, 168488, 204845, 104752, 124675, 72780, 2669, 280481, 232250, 213159, 193499, 199336,
    105318, 188527, 256648, 30773, 105523, 172704, 142596, 235142, 94317, 209470, 318005, 218360,
    260552, 257516, 264441, 314135, 293806, 294853, 178328]
private theorem eq29 : m25 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -3, 7) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [81882, 203125, 20206, 35172, 69929, 58957, 20220, 25259, 32226, 75804, 38718, 70034, 20582,
    51754, 92987, 76711, 28379, 107447, 39200, 51730, 32749, 59235, 49459, 59262, 234885, 184430,
    109801, 92702, 219205, 20439, 20401, 51922, 398, 192701, 185615, 51785, 100217, 217056, 20663,
    20721, 76830, 28597, 45743, 50777, 39687, 28466, 145216, 8589, 59336, 48444, 35610, 79618,
    95159, 241884, 203175, 217082, 104447, 48003, 8882, 231196, 104473, 1083, 80492, 216259,
    95831, 79232, 245954, 184919, 269035, 168837, 218197, 77147, 204654, 60331, 275741, 100238,
    76111, 59699, 59579, 165782, 204115, 214113, 20654, 85322, 21131, 92460, 145535, 33241,
    212088, 198680, 47348, 38881, 1665, 48572, 25969, 174733, 154623, 131055, 94183, 74846, 39729,
    110507, 137232, 20802, 50739, 154789, 60127, 118226, 1357, 85372, 85604, 26381, 39727, 100744,
    26005, 72565, 276484, 33700, 75298, 123141, 50888, 49555, 48060, 39860, 85355, 211201, 28876,
    122321, 236545, 92742, 85633, 151910, 40045, 259551, 85812, 268742, 168167, 33819, 179335,
    116774, 79340, 21241, 102896, 1311, 207722, 131108, 120072, 116074, 52343, 128318, 76766,
    190716, 118587, 83478, 129942, 213480, 23008, 10369, 2121, 286543, 54367, 36842, 48817, 21921,
    241410, 224368, 146996, 288704, 240574, 142717, 97012, 199543, 37406, 144513, 206104, 80721,
    4380, 182331, 35740, 86774, 23721, 55693, 76127, 45961, 92489, 70709, 45981, 94479, 218664,
    83109, 145723, 169221, 246046, 74913, 135417, 174849, 198059, 205032, 224332, 237521, 10567,
    190724, 23173, 217294, 93609, 93618, 61609, 11968, 213582, 185136, 289033, 62139, 137851,
    172483, 182124, 197220, 34187, 199845, 242152, 244006, 229283, 104752, 104768, 188482, 212637,
    12220, 172104, 86585, 30433, 48966, 236150, 182192, 179310, 217192, 229608, 232164, 194350,
    165879, 123469, 199321, 224850, 12456, 240580, 291868, 111187, 179041, 199353, 79717, 199666,
    155318, 97516, 41499, 48190, 146554, 61800, 188527, 147390, 41550, 13663, 199764, 78263,
    169137, 22864, 146607, 75578, 146631, 41143, 239465, 112705, 320749, 287467, 64151, 73104,
    109035, 296036, 30773, 307840, 200003, 94758, 232680, 159150, 308539, 242389, 214764, 14351,
    320827, 159274, 208974, 249552, 225753, 266908, 159752, 209109, 176450, 87929, 164403, 198165,
    73418, 125453, 207258, 242600, 125593, 56254, 139799, 133219, 225978, 66386, 319868, 141950,
    6153, 94419, 284645, 94881, 125859, 43170, 218338, 215282, 192287, 181539, 277772, 148995,
    311130, 195295, 293379, 226445, 7071, 275947, 140566, 213209, 310811, 180570, 227437, 282346,
    293806, 227793, 150237, 202984, 251703, 309067, 310421, 227924, 25119, 128960, 45593, 45647]
private theorem eq30 : m24 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [204282, 8136, 51543, 79156, 20320, 165454, 20792, 198504, 70169, 8484, 224064, 222166, 49485,
    20608, 76914, 150803, 118598, 8471, 211193, 150838, 21286, 168803, 108564, 21259, 35895,
    183673, 26080, 28629, 180622, 50030, 59640, 1896, 52871, 100495, 145971, 143057, 296880,
    32324, 76782, 153985, 193430, 70934, 110005, 26073, 45938, 145466, 207306, 76003, 1707,
    190616, 185720, 190573, 129703, 129107, 95496, 234947, 224589, 144210, 217545, 91634, 103260,
    80689, 72809, 80992, 246267, 34367, 298636, 156556, 139252, 14407, 105929, 282878, 310748,
    248975, 240747, 259838, 287813, 213510, 298857]
private theorem eq31 : m30 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [35093, 228158, 47073, 198479, 79156, 49944, 8162, 51543, 8484, 70090, 49818, 102345, 70001,
    25489, 70169, 35227, 104426, 374, 193430, 21006, 184055, 8952, 217272, 85129, 49485, 102599,
    26080, 145619, 158726, 25740, 96240, 145372, 145448, 52747, 76136, 91193, 60762, 190573,
    180284, 310019, 95543, 230275, 217545, 80992, 35357, 41463, 124988, 12691, 254104, 208236,
    122212, 23668, 96906, 248573, 32586, 139223, 233011, 248940, 185440, 132951, 273280, 298859]
private theorem eq32 : m30 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [8136, 228158, 51543, 20320, 49944, 35227, 102345, 150803, 70169, 70090, 25489, 223961, 49485,
    374, 92432, 118598, 104426, 28486, 47417, 1443, 288614, 150838, 207960, 143056, 198781, 84874,
    145466, 52513, 26080, 52871, 211909, 145971, 22997, 151427, 253676, 296880, 41463, 41009,
    131759, 208236, 276788, 20979, 52747, 1569, 156819, 29474, 190573, 141375, 236119, 146815,
    72596, 129107, 310019, 95496, 219623, 55892, 103260, 72789, 182074, 142725, 36225, 80992,
    199289, 34367, 80787, 232287, 254104, 55535, 232336, 32586, 306616, 139223, 139252, 310868,
    82692, 105929, 291018, 274023, 233011, 279611, 310748, 320197, 31116, 193638, 66768, 67063,
    67072, 43682, 180332, 238608, 90465, 184787, 296639, 310642, 298859, 128142, 203101]
private theorem eq33 : m30 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [35093, 204282, 21, 20320, 70001, 79156, 8484, 25489, 35227, 224108, 104426, 8162, 32304, 8471,
    150838, 108564, 25740, 183673, 47073, 224064, 115892, 153985, 193430, 76136, 1896, 21286, 790,
    168803, 76782, 9242, 102599, 21259, 207306, 76003, 8952, 52871, 166154, 100495, 145971, 86146,
    217272, 10581, 310019, 217545, 12105, 63791, 240163, 103260, 80689, 41463, 298636, 236646,
    249544, 213510, 218470, 69411, 310642, 298857]
private theorem eq34 : m30 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [81882, 51543, 8136, 240041, 35172, 69929, 58957, 20320, 224031, 76683, 75804, 150803, 198504,
    277661, 49944, 192673, 51816, 198000, 59258, 118598, 39200, 36378, 45743, 20802, 32749, 95831,
    50777, 107447, 304248, 49485, 70169, 20439, 51967, 59235, 28486, 185615, 8490, 79845, 231196,
    275741, 104447, 60127, 288614, 100238, 92460, 104473, 1083, 204654, 92410, 76111, 145466, 790,
    48535, 180622, 94183, 32324, 85322, 198781, 85604, 207960, 80292, 48060, 26080, 230409,
    283138, 207135, 236545, 214134, 52409, 104488, 49555, 76127, 84874, 1443, 59640, 38881,
    190716, 398, 123141, 151151, 198680, 207722, 52513, 21286, 183665, 76766, 45830, 261627,
    100495, 261575, 2123, 151443, 36842, 77479, 212587, 35326, 232287, 41009, 131759, 110300,
    50030, 154789, 79340, 102896, 145535, 228228, 154359, 143752, 45961, 120072, 48562, 122321,
    52871, 167285, 145971, 31984, 77454, 75249, 269291, 83478, 85812, 60620, 52997, 129107,
    204184, 11253, 241410, 93609, 31871, 62092, 199521, 111469, 277355, 103260, 188482, 222671,
    245139, 80703, 72809, 53958, 119908, 48966, 185797, 83736, 41499, 80787, 203457, 199764,
    169137, 70813, 1311, 1665, 85572, 75138, 71235, 151811, 283534, 185720, 190573, 110446, 30043,
    53279, 151427, 286529, 29060, 289886, 62057, 83577, 103169, 204782, 199823, 142717, 62139,
    137851, 163440, 212151, 204784, 182124, 119194, 144513, 185197, 213362, 244006, 112285, 54931,
    103246, 251925, 29818, 34275, 72780, 33842, 37458, 12220, 4941, 212163, 219692, 80970, 183757,
    203601, 111061, 62342, 80992, 77625, 29888, 34359, 169115, 197679, 48309, 121808, 105434,
    49106, 197236, 78252, 55550, 78263, 22922, 101048, 55612, 216370, 83931, 112705, 105476,
    37868, 14095, 306764, 296036, 139184, 290336, 239532, 14147, 139252, 200013, 310868, 73161,
    194465, 5192, 276092, 289136, 143688, 14351, 172673, 64555, 105929, 147804, 282878, 298719,
    147858, 14675, 197144, 169875, 274023, 233011, 65638, 284855, 87929, 164441, 132919, 198165,
    250246, 190795, 242600, 66174, 175016, 296187, 56254, 310748, 209368, 264275, 320845, 43266,
    320197, 287813, 258053, 233474, 235841, 206878, 81539, 66768, 262210, 305466, 43676, 88753,
    220662, 149023, 126307, 213209, 310811, 201531, 216953, 18208, 211688, 180570, 243580, 104415,
    102270, 282344, 249492, 31536, 69100, 18808, 188174, 150062, 259040, 217891, 290257, 153770,
    150382, 180190, 38669, 203017, 99952]
private theorem eq35 : m24 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat := [8093]
private theorem eq36 : m35 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [20091, 203125, 20206, 25259, 20220, 32226, 51571, 223961, 145181, 51754, 234885, 241884, 92702,
    76711, 100217, 48444, 51730, 20401, 245954, 8882, 168837, 211909, 154623, 60255, 59336, 39729,
    70034, 28379, 214113, 217082, 116801, 77147, 185624, 59679, 9059, 212088, 20979, 52343,
    211201, 165782, 204115, 92432, 100744, 92742, 85633, 143056, 110507, 137232, 253676, 95496,
    240574, 35740, 54227, 184919, 50888, 118226, 59699, 85355, 70709, 128318, 9163, 28876, 218664,
    154867, 169221, 151910, 118587, 72565, 141375, 23008, 33700, 146815, 129712, 104651, 21921,
    154103, 10260, 185393, 217305, 11968, 185136, 97012, 97044, 291661, 36986, 111570, 236150,
    79717, 26970, 146554, 61801, 208236, 22864, 63613, 146607, 41143, 287467, 73104, 109035,
    30775, 139223, 319791, 82692, 291018, 209109, 301341, 73418, 125453, 125593, 225978, 319868,
    43165, 193638, 148995, 295833, 180332, 202984, 310421, 298859]
private theorem eq37 : m35 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat := [8093]
private theorem eq38 : m35 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [204282, 203125, 20206, 20220, 84, 25259, 165454, 32226, 51754, 51804, 108564, 35654, 70034,
    8471, 224064, 272305, 219205, 241884, 92702, 222166, 92987, 79225, 76711, 8589, 8882, 211201,
    28629, 100217, 51922, 211193, 59336, 28597, 46234, 207919, 245954, 104519, 80492, 196984,
    10810, 153985, 184919, 35895, 85355, 52343, 1896, 116801, 95997, 77399, 100744, 51338, 110507,
    93618, 206104, 214113, 70934, 110005, 45938, 76003, 70439, 92489, 131108, 151194, 70709,
    128318, 28876, 205916, 169221, 92742, 85633, 151910, 118587, 259551, 72565, 33700, 54367,
    21921, 190724, 146996, 179279, 240574, 11968, 234947, 296880, 224589, 144210, 37377, 291661,
    242152, 229283, 124716, 280481, 248381, 246267, 260542, 79717, 61800, 188527, 156556, 320749,
    30775, 82693, 242389, 275890, 125593, 139799, 289955, 56300, 319868, 240747, 259838, 316475,
    164659, 148995, 18284, 239030, 202984, 310421, 25119, 253228, 298857]
private theorem eq39 : m35 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [81882, 204282, 79156, 203125, 38696, 25259, 35172, 58957, 20206, 25434, 69929, 20220, 32226,
    20320, 165454, 92987, 20258, 236040, 20582, 49459, 92702, 219205, 59262, 184430, 39200, 51730,
    76711, 20401, 107447, 76782, 20792, 59165, 51922, 28597, 79232, 8471, 185615, 48444, 20608,
    20721, 8579, 108564, 20663, 21286, 216259, 48003, 184919, 150838, 143736, 80492, 222166,
    204558, 8882, 39687, 153985, 76915, 131055, 168803, 50739, 245954, 100238, 59514, 35895,
    95997, 1083, 39727, 95831, 207919, 145466, 47348, 45961, 183673, 241884, 204654, 26381,
    175198, 100217, 214113, 224064, 59687, 203367, 92489, 1665, 123841, 45743, 211193, 33241,
    74820, 59699, 207306, 131108, 59640, 52343, 1896, 76766, 28876, 116801, 104218, 110507,
    276484, 85777, 54367, 237044, 163434, 103260, 123141, 52375, 145535, 100350, 39860, 110005,
    74854, 45938, 21259, 76003, 85353, 38881, 25969, 52871, 92742, 85633, 143057, 129703, 40045,
    259551, 86207, 236564, 29217, 138311, 36842, 259552, 217272, 48817, 253985, 45870, 217294,
    204782, 144513, 206104, 240163, 30433, 179055, 79717, 199666, 41463, 219705, 21241, 102896,
    1408, 70934, 70813, 26073, 76127, 218197, 85626, 94479, 85572, 173511, 1707, 190616, 145707,
    22249, 145971, 246046, 31988, 74913, 151910, 118587, 213480, 85775, 2121, 151427, 268742,
    224332, 237521, 10567, 190724, 241410, 10680, 224368, 86878, 54648, 93618, 61609, 103169,
    84997, 157967, 172483, 224589, 144210, 182124, 83624, 197220, 53821, 83657, 34187, 213362,
    12105, 242152, 244006, 229283, 97223, 82031, 104752, 91634, 34275, 104768, 212637, 80689,
    241729, 182065, 237736, 279506, 183757, 280481, 12351, 232164, 289070, 142305, 119933, 235753,
    205119, 124505, 224850, 12456, 105318, 34367, 298636, 232286, 22819, 61800, 188527, 156556,
    320749, 64151, 30773, 164095, 200013, 64366, 236646, 142596, 14407, 235142, 249544, 275890,
    14675, 225753, 266908, 176446, 256962, 125593, 289955, 6153, 311000, 287776, 295293, 94881,
    148590, 133596, 6846, 195134, 292657, 130140, 307059, 314135, 293806, 213510, 227793, 202982,
    74335, 227899, 25119, 298857]
private theorem eq40 : m24 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat :=
  [198504, 8165, 94364, 82183, 75821, 184060, 76683, 330, 204294, 198000, 51804, 51972, 224031,
    75918, 145215, 154359, 180622, 35654, 190547, 52510, 185631, 196984, 286529, 257436, 154738,
    112312, 147174, 228206, 141208, 198526, 20767, 59385, 50030, 116237, 71082, 70926, 109996,
    48562, 60196, 311441, 265272, 224529, 157914, 310017, 147535, 194446, 169571, 2669, 2674,
    242218, 111187, 299055, 290336, 172704, 319489, 5388, 174074, 94317, 260552, 140358, 317223,
    220662, 212859, 247817]
private theorem eq41 : m40 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [35093, 21, 198504, 70001, 32304, 8484, 234885, 104447, 224108, 311441, 28466, 85309, 244406,
    79340, 76136, 165782, 94183, 74846, 310017, 47073, 20654, 59235, 50888, 212088, 8952, 77147,
    156856, 157755, 41258, 146996, 217545, 199845, 131827, 111187, 155318, 172704, 87929, 180570,
    165201, 282346, 218470, 310642, 247817]
private theorem eq42 : m40 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [21, 198504, 82183, 70169, 8484, 204294, 198000, 51972, 47974, 234885, 150803, 104447, 104473,
    311441, 141208, 35654, 50030, 154785, 94183, 74846, 61883, 198526, 59235, 145216, 116237,
    70709, 48562, 60196, 77399, 26005, 53279, 286529, 157914, 199845, 33842, 185389, 72809, 2674,
    175487, 242218, 111187, 172704, 320852, 87929, 320877, 180570, 212859, 282344, 253228]
private theorem eq43 : m40 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [35093, 21, 198504, 82183, 75821, 47974, 184060, 35165, 330, 234885, 8484, 204294, 190547,
    145215, 185631, 74846, 77399, 112312, 156528, 47073, 20654, 10061, 116237, 70926, 154359,
    311441, 87185, 221602, 157755, 10166, 310017, 217545, 199845, 2669, 2674, 147174, 319489,
    174074, 165201, 212859, 222886, 218470, 247817]
private theorem eq44 : m40 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R04.flagTab = true := by decide +kernel

private theorem done1 : Certified 17 29 dirs17 dirs29 (2,1,4) (-2,1,1) (0,1,1) R04.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq1
    sp1
private theorem done4 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-1,-1) (0,1,1) R04.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-3,-3) (0,1,1) R04.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-1,-3) (0,1,1) R04.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-3,-1) (0,1,1) R04.union m3 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq7
    sp7
private theorem done3 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,-1,-1) (0,1,1) R04.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq3 done4 done5 done6
    done7
private theorem done9 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-5,-5) (0,1,1) R04.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-7,-7) (0,1,1) R04.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-5,-7) (0,1,1) R04.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-7,-5) (0,1,1) R04.union m8 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq12
    sp12
private theorem done8 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,-3,-3) (0,1,1) R04.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq8 done9 done10
    done11 done12
private theorem done13 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,-1,-3) (0,1,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done15 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-5,-1) (0,1,1) R04.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-7,-3) (0,1,1) R04.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done17 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-5,-3) (0,1,1) R04.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-7,-1) (0,1,1) R04.union m14 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done14 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,-3,-1) (0,1,1) R04.union m2 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done18
private theorem done2 : Certified 17 29 dirs17 dirs29 (2,1,4) (-2,-1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done8 done13
    done14
private theorem done20 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,3,-1) (0,1,1) R04.union m19 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,1,-3) (0,1,1) R04.union m19 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done22 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,3,-3) (0,1,1) R04.union m19 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,1,-1) (0,1,1) R04.union m19 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq23
    sp23
private theorem done19 : Certified 17 29 dirs17 dirs29 (2,1,4) (-2,1,-1) (0,1,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq19 done20 done21
    done22 done23
private theorem done26 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-1,7) (0,1,1) R04.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-3,5) (0,1,1) R04.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-1,5) (0,1,1) R04.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-3,7) (0,1,1) R04.union m25 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done25 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,-1,3) (0,1,1) R04.union m24 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq25 done26 done27
    done28 done29
private theorem done31 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-5,3) (0,1,1) R04.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-7,1) (0,1,1) R04.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-5,1) (0,1,1) R04.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-7,3) (0,1,1) R04.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,-3,1) (0,1,1) R04.union m24 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-1,3) (0,1,1) R04.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-3,1) (0,1,1) R04.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-1,1) (0,1,1) R04.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-3,3) (0,1,1) R04.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,-1,1) (0,1,1) R04.union m24 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-5,7) (0,1,1) R04.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-7,5) (0,1,1) R04.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-5,5) (0,1,1) R04.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (2,1,4) (-8,-7,7) (0,1,1) R04.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 29 dirs17 dirs29 (2,1,4) (-4,-3,3) (0,1,1) R04.union m24 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done24 : Certified 17 29 dirs17 dirs29 (2,1,4) (-2,-1,1) (0,1,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq24 done25 done30
    done35 done40
private theorem done0 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,0,0) (0,1,1) R04.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done2 done19
    done24

theorem complete : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,0,0) (0,1,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo3.R04.NegX
