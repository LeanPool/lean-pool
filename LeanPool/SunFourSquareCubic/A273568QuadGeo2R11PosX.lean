/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R11Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R11.PosX
/-- Packed bitset 0 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask0 : Nat := sunMask% [
  "8fec8fffacc8ffac88ccad88feacf89efcc88cbc88fefc8acfac88ffffffaeaeaabfbfbbececccaeaeff9c",
  "afc8ececcceeefaafefcec2f2402f8f4406f340021a580f2240033bd11203c082a2c0861a40860a6802024",
  "82f6a622e46c47313dffaeaeaa202420faafaa67fc545f2422faaeef5f754410a504f226f2ffffff303c00",
  "9aad8a51a40050e48014242fbeeeaaf67e6f113fff94ac8270af1472af26f7ff553f2622f0244f4f240000",
  "a500f33593133d1f813c008aac88c1a40042a68002240026ff22647c450f64fff426023337f362ff2246fc",
  "44bff7fff575ffdf75f591f5fffbfdfd937ff591fff59bfdfdf9fff5d1f5ffffffffbffff7f57ffdf377ff",
  "b575f5f175f5f3ffffdffdf5g108/afbc9bffffffff34316df57cf634103f3cf0acbc98273e3e75b41864b",
  "49024341076f632647fd4ffffffacfc9824743066bf3266fc542f2722f32663ef66f623a7a2f32622fffff",
  "f273f2f733f3b63f62263e6a22f3626f7b73f677ef7ffffff2726232ba62363af22fffffffff702f1f4405",
  "ff4f411f500f3f6201ffc0499fc8833fe2a51ff0051f48111f40037f62a75fc447df4ff55ff4431f44073f",
  "f26f7fc442f644af926416f65c266e54dfaacc8332e622ffc40ffffff61a44062a7f228246067ee66646c4",
  "420f4ff2c244020244062af6266fc448f3403f034f14f3c2100b541f67c45123c0145fcf512bd0f4fb4054",
  "0b481013401a6b623647cf52236ff4434f92f34816abff346fc450ff402f46f4c4f240444e5f4f22601122",
  "c00f6be22ffffff45ec4f40a4f022262f26a62f646c44ffffff042603ffffffeaafaa4ffc442ff6a2f02f4",
  "04f64106fed44f2242032aef2223e2f022c0f41a400ffffff4464f426a622646cf4g12/206450f2af22cef",
  "ccc9f6412f426c2cfac8af4af02f6364a162c02663eb2467c4f55e446ffffff84240626a62276ee66042ff",
  "f042402a4240266af2246fc460f251ff825506fa73232af3ff2a514f22d30003d12022d1841a51041bdf01",
  "0251026a73f6c6d544465fff4251822259f62af32c6fd5f1f2f02ff7f405f6f0499af88f32f2f13ff00113",
  "f00132f18f1af2055efc4112f0037af22756fc4b72fff152f0233ff227faf2257ff64g108/0f24f2f56444",
  "5f355918a500f224001a2c00003c00426c0851b5f1c8ac8840240026a73264ff44f026ff55755f2f644062",
  "af2246ff445f6456f474445f644474f5f4fe666f566f44547c4c566e4cffffff57f5d5f4656476e77f7f7d",
  "f5ffffffd46c54746454ffffff56fc448f2f02f424404f240004a580f62500162c80143c08066c0855bd11",
  "c4a4800424482ea6726f6c4415b5ff042404ececcc76af23cffcccfffffffcadd96f2501acad89ff251537",
  "2d81b63fa7262d09f5a50f74e5e524250126f72b676f45ffffff242705acaf8966af2366fd45ffac8af8ae",
  "f8efac8fa8ad88ffac88faac88aabc88ffffffe9af8aefafc8ececccaeaeaafdfdddececffaeaeaaa9fc8a",
  "efafaeeefecc3f37fffd7fffdfbfbf19ff3ffb373f9fff3f193fff1b3fff59f73fd9bfbfffffff3ff7bffd",
  "ff7f5f77ff1f373f3d373ffbbf3f5fffffcfecfef324444f644f05a500f33722132c00013c20032e08ffff",
  "ffc9bcc82124f46fe7f6edeecc11f5ff07fc2129ac487fff3347fc64"]

/-- Packed bitset 1 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask1 : Nat := sunMask% [
  "8fac8fffacc8ffac888cad88feacf89efc888cbc88fefc88cfac88ffffffaeaeaabfbfbbececccaeaeff8c",
  "af88ececcceeafaafefccc2f2402f0f4406f340020a500f22400333d11203c00222c0861a40060a4802024",
  "00f6a622646c453135ffaeaeaa202400faafaa67fc541f2402faaeef5f754410a500f226f2ffffff103c00",
  "9aad8851a40050a48010240fbeaeaaf67e6f113fff142400302f1072af22f7fd552f2622f0244f4f240000",
  "a500f33511133d1f013c008aac8841a40040a48000240026ff22647c450f24fff424003337f362ff2246fc",
  "44bff7f7f175ffdf75f591f5fffbfdfd937ff5917df593fdfdf1fff5d1f5ffffffffb7fff7f57ff5b377ff",
  "9575f5f175f5f3fff7d7fdf5g108/afbc9bffffffff341165f554f634103f3cf0acbc98273e3a65b41064b",
  "49024341026b632647f54ffffffacbc9824341066bf3266fc542f2722f326636f66f623a722f32622fffff",
  "f233f2f333f3b63f62263a6a22f3622f7b73f677ef7ffffff27262323262363af22fffffffff502f1f4405",
  "ff4f411f500f3f4001ffc0099fc8833fe2a51ff0051f48111f40037f62275fc4455f4ff55ff4431f40073f",
  "f22f7fc442f2442f024416f254064e545faacc8332e622ffc40ffffff61a44062a7f220244067e666646c4",
  "420f4ff24244020244062af6266fc440f3403f034f14f340100b501f67445123c0145fcf5023d0f4fb4014",
  "0b48101340126b623647cf52236ff0434f12f340162bff346fc450ff402f46f444f240044e5f4f22401122",
  "c00f23e22ffffff45e44f40a4f022262f26a62f646c44ffffff042401ffffffeaafaa4ffc442ff622f02f4",
  "04f24104fe544f22400322ef2223e2f022c0f41a400ffffff4464f426a622646cf4g12/202410f2af22cef",
  "ccc0f2412f42442cfac8af4af02f63402162c02263e32467c4f45e446ffffff04240226a622666e66042ff",
  "f04240224240266af2246fc460f251ff025506f273222af3ff22510f22d10003d10022d1841a51041b5f00",
  "0251026a73f646d544465fff4251020251f62af3246fd5f1f2f02ff3f405f2f0099af88f32f2f13ff00113",
  "f00132f18f1af0055efc4112f0037af22756f44332fff152f0033ff227faf2257ff44g108/0f24f2f46444",
  "5f351100a500f22400122c00003c00022c0851b5f1c8ac8800240026a73264ff44f024ff55755f2f240062",
  "af2246ff445f6456f474445f644454f5f4f6666f566f44547c44566c4cffffff55f5d5f4654476e77f7f7d",
  "f5ffffff546454746454ffffff56fc440f2f02f424404f240004a500f62500162c00043c00062c0855b511",
  "44a48004240026a6326f6c441535ff042400ececcc66af23cffcccfffffffcadd96f2501acad89ff251137",
  "2d01263f23262d09f5a50f64e5c524250126f723656d45ffffff242501acad8966af2366fd45ffac8af8ac",
  "f8efac8fa8ad88ffac88faac88a8bc88ffffffe9af88efaf88ececccaeaeaafdfdddececffaeaeaaa9fc88",
  "efafaaeefccc1f37fffd7f7fdfbfbf19b73ffb373f1fff3f193fff1b3fff59f73f59bfbfffffff3ff73f7d",
  "ff7f5d77ff1f373f39373f7bbf3f5fff7fcfecfef124404f644f01a500f33722132c00013c00032c08ffff",
  "ffc9bc880124f06fe7f6edeccc11f5ff05f4012124007fbf3347fc44"]

/-- Packed bitset 2 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask2 : Nat := sunMask% [
  "cfecdfffffffffbdffcffdbfffadff9ffddfaffcg11/ddg15/bg11/eeffbg38/6bfeffffffff5dffffddg1",
  "4/9f5fffdg11/ef6ffeffcdffdfdffafffbffcffbg13/dffffbfffffffff5ddfffffffff7fbffffffbffff",
  "d9ffdfbg10/dg10/efbg12/bffddbffffdg13/bfb7bbfffdffffbdf99fb5bffff5bfffffffdffdfd9ffdf9",
  "ffb5bbffffbbg18/9g13/bffbg15/7ffff75fffff7ff9ff5fffffdffdf7fffffffffdffdg34/77ffbffdg1",
  "28/bfbffbfffffffff7bbfff7ffff77g22/bfbg16/7ffff7g251/6fffff66ffff77ffefefffffefffbf7g2",
  "2/bg12/eeffffffffbbffffbg131/aff59bff7fddff75fdfff5ffff379f9ffd9fffbg17/bffbg12/ef7fdg",
  "34/7bbfc3fd9ff75f9fffdffff37bfffffffff3ffffffddff9bff9g13/ef7fbg38/66fffff6fffffeg10/7",
  "7fffffffffefeffdffffffdf7g22/eeffddg11/dg342/bffffd7dddff3ffdfbbfbfffbd9fff3dddf93dfdf",
  "fffddfffffff9bf9g20/9fffffffddg141/3ffbffffffff6ffd9f3ffffeffffbfffffffbffbg13/eaffbef",
  "6fffbfbfffaffffdfcfffdg19/dfddfff77g10/7fddfffdfdff7g30/7ffff7g40/aaefbffbcfffcafffffb",
  "dffffbffbfabffdfffffff9bffbg21/dffffeefffffffffdg18/37ffff7fffffbg11/7g10/93g10/bf7fff",
  "bbg23/77fffffffffdbg22/bffdfff7fdffdffbfff3fbbg17/bfffffff9bfdg15/efdg12/bfdbfdbg12/"]

/-- Packed bitset 3 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask3 : Nat := sunMask% [
  "cfecg14/dfffbfffafffdffffffffeg44/bg38/6ffeffffffff7g23/7g17/6ffeffefffdg11/dg16/dg14/",
  "dddfffffffff7fbffffffbffffdg27/eg14/bffddfffffdg15/bffbfffffffffdfdffb7g28/b7fbg24/dg1",
  "3/bffbg21/dffffffffbg11/dg53/bffdg130/bffbg15/7ffff77g22/bfbg16/7ffff7g251/7fffff76fff",
  "f77ffeg13/7g36/effffffffbbffffbg131/effd9bff7fddff75fdfff7ffff37ffdffddg39/7fdg34/7bbf",
  "ebfd9ff75g10/37bfffffffff7g10/bbffbg15/7fbg38/67fffff7g16/77fffffffffeg13/7g22/efffddg",
  "11/dg349/ddg15/bfbfff7ddfff7dg39/bfffffffddg141/7g11/6fffff7ffffeg29/eefffff6fffbfffff",
  "bg32/ddfff77g17/dfdff7g30/7ffff7g40/aaefffffcffffeg16/bfffdfffffffbg41/dg18/bg34/dg11/",
  "bg41/dbg22/bffffff7fdffdffbfffbfbbg44/eg14/bfdbffbg12/"]

/-- Packed bitset 4 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask4 : Nat := sunMask% [
  "cffcdg10/dffffffbfffafff9fffffeffeg11/ddg15/bg11/eeffbg38/6ffeg14/dg17/5g15/ef6ffeffcf",
  "ffffdfffffffffeg16/dg14/5ddfffffffff7fbffffffbffffd9ffdfbg10/dg10/eg14/bffddbffffdg16/",
  "7g13/dg24/dffdfdfff5g74/bffdffffffffdf7fffffffffdffdg34/7ffffffdg128/bffffbg15/7g30/bg",
  "21/7g257/effffff7ffefefffffffffbg24/bg22/bfffffbg131/afffbbff7fddg14/3fff9ffd9fffbg17/",
  "bffbg14/7fdg34/7bbfcffddfff5fffffdg23/ddff9bff9g15/7fbg39/eg22/7g10/efeffdffffffdg29/d",
  "g11/dg348/7g19/bfff3g22/bbfbg183/6fffff3ffffeg12/bg16/eafffef6fffffbfffeg30/dffdg24/df",
  "f7g30/7g45/aaffbfffcfffeefffffbfffffbffbfffffdfffffff9g25/dffffeefffffffffdg53/dbg10/b",
  "f7fffbbg24/7g10/bg22/bffffff7fdffdffbfff3fbbg17/bfffffff9bfdg15/eg14/bfdbfdbg12/"]

/-- Packed bitset 5 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask5 : Nat := sunMask% [
  "dfecg11/dffffffbfffafff9g37/bg15/bg38/effeg50/effeffeg32/dffffbfffffffff5fdfffffffff7f",
  "bg11/dfffdg23/eg14/bffddbg21/7g13/dfff7fffff5g14/dffdfdg30/dg47/bffffffffdg14/dffdg38/",
  "bffdg128/bfbffbg15/7ffff77g22/bfbg16/7ffff7g264/7ffeg59/bfffffbg131/bfffbbff7g17/3fff9",
  "ffd9fffbg35/7fdg34/7bbfe3fd9fff5fdffffffff37bg16/ddffbbffbg15/7fbg38/66g11/eg10/77ffff",
  "fffffeffffdg31/eeffdg12/dg368/9fff3fffff3g49/dg153/6fffff3ffffeg34/ef6fffffffffeffffff",
  "dg26/dg15/7fddfffdfdff7g30/7g45/aaffffffcfffceffffffdffffbffbfffffdfffffffbbg24/dg15/d",
  "g18/bg34/dg11/bg42/bg22/bffffff7ffffdffbfffbfbbg17/bg26/efdg12/bfdbffbg12/"]

/-- Packed bitset 6 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask6 : Nat := sunMask% [
  "cffcg10/bfffffffbfffafffdffdffaffeg11/ddg15/bg15/bg38/6ffeg32/5g15/ef6g14/bffffffeg16/",
  "dg14/dddfffffffff7ffffffffbffffdg16/dg10/efbg12/bffddfffffdg30/9fff5g29/5g43/bg21/dfff",
  "fffffbg11/dg56/dg133/bfffffffff7bbfff7g28/bfbg21/7g257/66ffff77ffefffffffeg28/bg12/eef",
  "ffffffffbffffbg131/eff59bff7fddff75fdffffffff3fbfdffddg21/bffbg14/7fdg34/7fffdffddfff5",
  "fffffdg27/9bff9g15/7fbg62/7g10/eg41/dg11/dg348/7fffff3g13/bfffffffff7g16/bbfbg20/bg162",
  "/eg10/eg29/eefffffeg40/dfddfff77g17/dfdff7g30/7ffff7g40/baefffffcg10/bg14/dfffffff9g25",
  "/dg15/dg30/bg22/dg17/bbg34/dbg22/bffdfff7fdfffffbfff3fbg27/bg17/eg16/dbfdbg12/"]

/-- Packed bitset 7 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask7 : Nat := sunMask% [
  "dfffcg11/bfffffefffffff9fffcg11/dfcfffcg13/bfffbfefffefffffff9fffcfffffcfffffbfffffefa",
  "fffaafffffcefff88ffffefffff88ffffddaffff8afffcfffff98efffeeafffffffffaaefffcfffffffaff",
  "faaffffacffffaaffffdfdg11/dfffddffffdffffffbffffffbffff9g11/bffffdf9fffffbg17/9fffdbg1",
  "6/dd7fffaaffffef4ffff8f3fffff7ffbfffffffeffffecbffe8c3ffa8ebffbbcbffa86fffbb6fffedg13/",
  "3fffbfffffff7ffeg13/dg12/bffff93g10/dg12/9g10/bffffff5g17/1g124/bfffdbg10/b9fdg10/3fff",
  "f9fffff9ffffff75ff99fdff9bbdff99ffffff75ffddg13/5fffd7ffffbf7ffdd2fffeaf3fffbeffffefbf",
  "fbff7ffaaffffff2g11/ebffabffffff2ffffeffffbfeg11/6fffabffffff6ffffag13/1ffc85ffffcf1ff",
  "fffbffaf1fff8cffffffbfffea53ffc8dbff8ffffff8f7ffae75ffceffffff5fffdff1fff87fffaef7ffcc",
  "g10/ef6fffefffffefffffff33ffeag12/77ffffeafffa2affea77ffff66ffeeffffff6fffeaf2ffeaffff",
  "fff6fffecfff8ff8ffff4fffaff8ffcffeffdf5aff8fffffffdaffcf5fff8fcfff8f4fff8fefffaf6cg10/",
  "4fffffffff8feffffffeffcf2fffabf4ffcdg13/2ff8912ff8ffffffbffffff6fffcfc8fffa33ffbf26ffe",
  "f6fffccffffff0fff8bffffffefffabffffcc2fffbaf4ffdc4fff98ffffdffffffff6fffaffffff8affcf4",
  "1fff8ffffff55fffdf6ffaa64fffeg13/0ffd8ffffaafeffdcfffffeg19/6fffe77fffffffffeceffcf55f",
  "fceffffffc4ffce66ffee77g10/4fffcef6ffce6fffefffffff8ffffffafff8effffbfffffff2fffcf3fff",
  "88ffffafafff8c3fff8cbfffaf2fff8a6fffffefffcg11/8f2ffffeffffafeffff1fff8affffffdffffcff",
  "fffff3ffaf53ff8a1fffffdbfff8f1ffa8fdffceffff8f37ffea7fffecffffff1fff8ff3fffb7fffaaf7ff",
  "ecg113/ef7ffcc7ffffdfeffeff2ff8f5aff8c5fffffdeffddffffffdaff8edaff8cf6ffbef6ffddffffff",
  "5fffdfffffff7ffffeffffff5fffdff4ffce7fffccf4fffffeffefdeffdcdffffdg19/4ffeffefffffffff",
  "dg13/6ffdcfffffff6ffcfffffaffcffccffff88fcff8ffeff88ffff89fffffefeffeeffffbbfcfffafcff",
  "fffefffaffffccg10/acfcffccfffffbffffccfffffffdffdbg10/9fffff9d37ff99bfffffbfffd9f5ff9f",
  "ffffffbdff9937ffbbg12/3fffbfffffff7fffbbf7ffdffffffffbfffag17/dfafffafffffefffffff9fff",
  "afffffbfffffffefffefdfffdg11/af9fffafffffefffffdg12/dg12/bg16/9fffff59fffffbg10/3fffff",
  "fdg10/1g30/bffffffffdffdff9ffbffbbffffdffffffbfffffbg13/9g11/dg17/9ffdbffffbbffffff"]

/-- Packed bitset 8 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask8 : Nat := sunMask% [
  "dfffcg11/bfffffefffffffbg15/dfffffdg13/bfffbg13/bfffffffffcg55/ag17/efffffffffbfefffdg",
  "17/bg13/dg15/ddg18/bffff9g16/dfffffffbg17/bfffdbg22/eeg11/dg18/effffecfffedg12/effffee",
  "fffffefffedg72/dg173/bffffbg10/bbg40/bbg48/afffeffbg11/bffffffffbg31/efffffffffbfeg15/",
  "bg26/bfffbfffffffbffffffffbfbg11/bffffbfffffffbffbg11/bg59/efffffffbffffbg19/afffeg12/",
  "eeffeg12/afeffebg120/bfffbbg24/bg24/9fffbffffffbfffffffffddffffffbffffbg25/dffddg30/9f",
  "ffdffdg20/bbfdg17/dffdg54/ecfffeffdffdg13/eefffeg12/efffdeffffcg121/dfffdg12/dg18/dfff",
  "ffdffffdfdfffffdffdg18/dg148/eefffffffeffefffffbg26/affbefeffeffeffbefeg34/dffffffcfff",
  "efffffdg18/dg24/efffffefffffffffdg17/dg67/cfffffefffffefffbfffffdg11/dg25/dffdg17/ddg1",
  "6/ddg67/bfffag17/dfffffbfffffefffffffdfffffffffbg13/dfffdg11/afdg71/bg59/bg11/dff9ffff",
  "fbbg17/bg25/dg17/dffdbg12/"]

/-- Packed bitset 9 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask9 : Nat := sunMask% [
  "9ffc8g10/dffefffefffacfa9fffdbaffc8afffcdacfefceffffffefeffebfbfbfffffffffaeffbfffdaff",
  "edcg28/eefabffaffffccfbffd9fbffd9fbffefffffcdffaff8feefffffefeafeffccfbffdfffffffffefd",
  "ag13/dffffbfffffffffdedfffffffffefbffffffbfbfc99feddbdfeeg10/efefbfeefffffeefffffffbff",
  "ddbffffdg17/efffefefffefedceedeffffdfffffdffefffeedeffedcfedeefefffeceedecfffffffffdfd",
  "efedg43/d9ffdfffffdfdg12/dffdfdg29/dffffffbg10/dg120/bfbfbbg12/eg13/bffbfebebafffefeff",
  "fefefebfbbfffffffefeffeg11/aeffbafeffbbg12/bfbfeffbafffffeeffabafbffffeag19/effeeffbff",
  "afefffffffbfbfeffeg12/bg23/ebf9ffc8fffcfdf9ff8fffffaa9ffddd9dfc88bbfeeadfffcef9ff8ddff",
  "dccfffeaefffcccfffcfffdfffdfdfdcdg22/efffffffefffefffffffbg17/effefffag16/effeefaffeff",
  "beg26/affbffffffffeffbffeg11/bg11/efffffefffffafffffefffffeg37/bfffbbg20/bff9bfbf9fffb",
  "fbbg10/dff9bff9ffffffbfffbfffffddg30/bffeabfcffdcfffcfdfffdffffbeaeg12/9afccfcdfccffff",
  "fffccfdfcafffaag19/cffdg13/dffffbffffceffeecffeafdfffbecag12/defeefddfefeffffffcceffef",
  "ebeefffeeeeefbfffeeffdafdefcbg338/bffffdefccfffffffbafafffff8fffbfb9fffffffbffe9ffffff",
  "f9bf98fdefcfffafbefdfffcfffffffdffdg142/cg11/dffffbdfffcbcffffeg10/cfffffefdg10/edffff",
  "bdfffffdfffcedg21/dffdg17/ddfffdfdg25/dfddg45/bdfbffaffafffcffffeffffffcfcffbdf9fffefc",
  "ffffffffeg24/dfdffeeg28/bffffdg47/bbg35/bg15/dffffffbg10/bdbf9fffbfbbffffff9fbfbbfbfff",
  "bfffffff9bfdffdg11/dffdfffffffbfffbffdbfdbg12/"]

/-- Packed bitset 10 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask10 : Nat := sunMask% [
  "dffcdg10/dg10/afff9fffdg31/bfbfbg13/bg41/efffffffffdfbfff9fbg30/effffffffdg31/dffffbff",
  "fffffffdfdfffffffffefbg11/99ffddbg18/bg17/bffddbg36/dffffffffdg14/dg92/dfdg12/dffdfdg3",
  "6/bg131/bfbffbg32/bffbg42/bffffbg18/bfbffffbafffffffffabag47/bfbg17/bg24/bfdffd8fffcfd",
  "fdffbfffffbffffdddfdfff8fffefbg22/befffffffffcg44/eg59/afffffbg131/bfffbbg20/bff9bfff9",
  "fffbffbg34/dg34/ebbffffdcfffcfdffffffffbebeg15/cdg24/ag47/efffeg26/dffeg32/eg10/eg361/",
  "bbfbfffff9fffbffdg11/dg40/dg159/bffffeg98/ddfffdfdg80/affffffdffffeffffffdg13/eg33/dff",
  "fffeg28/bg213/"]

/-- Packed bitset 11 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask11 : Nat := sunMask% [
  "fffccfffbddfffafafffefafffaffffffefffffeg10/bd9g15/bfbfffffffffeeg40/bfffafadffffag15/",
  "afffffffbdfffffeffefbfffffbeg10/bdffafbeffffbg15/dffffffbfffffffdddf9fdddg12/bdfdf99ff",
  "dfbffffffdfffdfbfffffbffffbg12/bffddbfdfffdg12/bffeaafffdfffffff8g18/dffcfc9ffd89fffd9",
  "ddfff9ebffefabfffaffffcedg12/bffffbg12/bffffffffdg32/dffdg41/dg128/bffffbg10/bbg32/bfb",
  "fffffffbfbffbg262/eafbffdfffedcaffffffffeefabbefefeffcfbg12/ebeffeaafeefffeeeeefedfefe",
  "fdffbffedaeeffcbg120/afffabfdefdcffedecffffffffafbfbaaffaffbg15/c9affaaabfaffffffffcff",
  "ccffffffaffffbg25/dffddfffd9ffffdddg11/bffffff9ffd9ffdfdf9g16/bbfdfffdg35/eg25/eeffffe",
  "fffecffffffdg17/eeffefffffffcefffffffffedg16/dg10/cg17/efffffedffffefffffcfffffdfffffe",
  "fffffeg11/eg30/9fff8affffdeffffccb9af88ffafbffbffea9ffff89fffb8f9bfbbddefcefbbfaaffafa",
  "affefecffafffbfbfbabfffbg124/efefffffeffbffffeffeefffebefabeeeeabefeefffefffbfffebffbe",
  "eabeaeffbfbffffffffebeg26/dffcfffdfdfeffeffcffffffffeefffeeffedcfcfddffffcg13/efffffee",
  "ffffffdfdg17/dg26/affafdbff9ffeffeffaffbdcfffccffff8fdbff9fdefffeefffffeaffaefeffcfdbf",
  "ffefbffcg25/dfdddffffffefedcdffffffffefeffeffffeffdddfffddfffefeffffffffeffffefeffffff",
  "fffefffddecffcdg19/9aff8ffaccffcafc8ffbffffafeeafefffefffffff9ffdbffafcbfefeeffffffffd",
  "fdfdffecffffbefafdffcbg26/bfbg11/bffffffff9bg16/bbfbg11/bg17/bffdg23/bffdfffefdffdfd9a",
  "ffbfbefbeeg21/9bedbfffefeffeffefdeeg13/bfdbfdbg12/"]

/-- Packed bitset 12 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask12 : Nat := sunMask% [
  "fffcg10/bfffffffefffbg12/eg28/bg11/eg45/eg32/dg181/9g18/dffdfdfffffffffdbfffffbg36/bg2",
  "1/dg222/bbg32/bfbg275/eg21/eg28/beg22/eg14/eg125/abffefddffededffffffffafbg27/affbg16/",
  "cg38/dffddfffd9ffffddg26/dfff9g17/bg73/eg41/cg11/dg124/bfff8bffffdffffffdbfff8fffafbff",
  "fffffbffffdffffffffbfbbffefdg17/edffag149/bg22/bg17/bg52/dffcfffdfdg26/dcfcg35/dfdg17/",
  "dg29/bfdg17/eg11/dfff9g17/beg42/dfddg10/ddg68/dffdg20/baffbfffcg10/bg22/9fffbg19/dfdfd",
  "g13/dg30/bfbg38/bbfbg32/dg23/bffdfffefdfffff9fffbfbg26/9bfdbg13/dg17/dbfdbg12/"]

/-- Packed bitset 13 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask13 : Nat := sunMask% [
  "91ff3191ff17b3ff33dfff1fd5ff55d9ff9df5fff593ff7f99ffb9d9fff5f1ffff99ff99b9ff99ffff3bb9",
  "ff1191ff9191ff1f9fff31f3ff73d9ffdf73fff35fff5f55ff5dd9ffddf9ffff53fffff9fff951fff571ff",
  "ffd9ffdfdfffd9ffffff59ff55d9fffdf1ff5577ff7355ff7513ff37g10/9f55ff5599ff9dfbfff9fbffbf",
  "ffffff55fff5ddffff99ff9f99ff99ffff1f9dff9991ff1133ff3711ff31d3ff7f5fff7f73g10/5dff7ff9",
  "fffff3fffffbff7fdffffff1ffff51ffffdfffffddg11/bff7fd3ff7f51ffff51ff7f11ffb115ff9577ff7",
  "7ffffbf55ff5599ffbdf9ffff77ff7f99ffb9ffffff13g20/7319ff1191ff1511ff1d11ff3f55ffff55fff",
  "f33ffff1fffff55ffff99fffff1ffff13ffff99ffffddffff9fffffb9ffff99g10/19ffff91ffff33ffff9",
  "9ffff11ff3111ff1533ff339fffbf55ff5599ff9df1fff113ff3f99ffbf51ffff55ffffbbffff99ff99fff",
  "f1119ff19d5ff5511ff1511ff7f1ffff31ffff77ffff79fffffdffff7g11/3ffffffbffffbffffff1fffff",
  "9ffffb9ffffbfffff33ffff39ffff35fffff9ffffb31ff331fff1ff3ff333fff3f77ff77fffffff5fff713",
  "ff3fddffff51fff7ffffff99ffbb99ff9fffff775fff57b3ff1b1fff1719ff3311fff111ff1d7fff779fff",
  "9fffffff99ff9ff1fff1ffffffb9ffb97ffff711ffff99ff9999ff99ffffff19ff31b7ff3311ff1511ff31",
  "fffffff9ff9d33ff33ffffff75ff55fdffddf3fff3b3ff3ffffffd71fff5ffffffb9ff9bb9ff9bffffffb9",
  "ff11b1ff1135ff1533ff3199ff3fd1ff1fbfffff9fff1fd5ff5f99ffbfffffff93ff3f99ffbff3ffff93ff",
  "ff99g14/3f99ff1f99ff1f99fffff5ff7f1bfff199fff53bfff3fffffffdffff99fffdf9fff15fffff99ff",
  "fd59fff559g10/99fffffffff599fff199fff13ffff799ffff11ffb111ff1fffffff1fff1ff7ff779dff9d",
  "f9fff9f7ff7f99fff9ffffff11ffff99ff9999ff99ffffff7dff5591ff1511ff1511ff319fffb9ffffff37",
  "ff335fff5f55ff55ffffbfffffff17ff3fbfffbb5dfff5ffffff9dffd99dffd9ffffff1dff119dff1155ff",
  "1535ff31f1fff115ff5577ff773fff7f5fff55bbfffff5fff513ff7fffffff51fff5ffffff99fff999ffdd",
  "ffff775dffd1f3ff7391ff55f1ff7133ffff33ffff33ffff1fffff55ffff99fffff1ffffbbffff99ffff51",
  "fffff9ffff99ffff9dg10/19ffff91ffff99ffff55fffff3fff75bfff7b3fff75fffff57fffffbg10/1fff",
  "ff9fffffdffff713ffffbbfffffbg10/5bfff7dffff713fff713fffff1ff7ff1ff5ffbff7fffff5ff7ff7f",
  "fdffdff9g23/1fffff9ffdff9ffdfffff5ff9ff5ff5ff5ff9ffdff3ffff9bfffb5fff5733ffb39fffff57f",
  "f5f9fff9ff3fff313ff3f9bffbb53ffff17fffffbff9b9bfffbffffff9bffbf93ff3377ff571fff3311ff3",
  "111ff1533ff331fff1f55ff5599fffdf9fffd13ffff99ffb951fff533ffff99ff99ddffffffff113bff339",
  "1ff9111fff711ff3119ff7119ff153bff333fff3f5dff5599ff9dfbfff19bff3f9bffb959fff71fffff9df",
  "f9999ff99ffffd519ff199dff11f9ff1519fff131ff3911ff1d33ff339fffff77ff7799ff9dfffffdfffff",
  "f99ffbd77fff751g20/5719ff3191ff1111fff511ffb151ff7533ff3733ff33dfff9g18/933ff3f99ffb9d",
  "ffffdbbffff99ff9999fff9fffff119ff11b9ff9911ff1555ff75"]

/-- Packed bitset 14 in the quad geo2r11pos x certificate. -/
noncomputable def certificateQuadGeo2R11PosXMask14 : Nat := sunMask% [
  "91ff3191ff17b3ff33dfff1fd5ff55d9ff9df5fff593ff7f99ffb9d9fff5f1ffff99ff99b9ff99ffff3bb9",
  "ff1191ff9191ff1f9fff3173ff73d9ffdf73fff35fff5f55ff5dd9ffddf9ffff53fffff9fff951fff571ff",
  "ffd9ffdfdfffd9ffffff59ff55d9fffdf1ff5577ff7355ff7513ff37g10/9f55ff5599ff9dfbfff9fbffbf",
  "ffffff55fff5ddffff99ff9f99ff99ffff1f9dff9991ff1133ff3711ff3153ff7f5fff7f73g10/5dff7ff9",
  "fffff3fffffbff7fdfffff71ffff51ffffdfffffddg11/bff7fd3ff7f51ffff51ff7f11ffb115ff9577ff7",
  "7ffffbf55ff5599ffbdf9ffff77ff7f99ffb9ffffff13g20/7319ff1191ff1511ff1d11ff3f55ffff55fff",
  "f33ffff1fffff55ffff99fffff1ffff13ffff99ffffddffff9fffffb9ffff99g10/19ffff91ffff33ffff9",
  "9ffff11ff3111ff1533ff339fffbf55ff5599ff9df1fff113ff3f99ffbf51ffff55ffffbbffff99ff99fff",
  "f1119ff19d5ff5511ff1511ff7f1ffff31ffff77ffff71fffff5ffff7g11/3ffffffbffffbffffff1fffff",
  "9ffffb9ffffbfffff33ffff39ffff35fffff9ffffb31ff331fff1ff3ff333fff3f77ff77fffffff5fff713",
  "ff3fddffff51fff7ffffff99ffbb99ff9fffff775fff57b3ff1b1fff1719ff3311fff111ff1d7fff779fff",
  "9fffffff99ff9ff1fff1ffffffb9ffb97ffff711ffff99ff9999ff99ffffff19ff31b7ff3311ff1511ff31",
  "fffffff9ff9d33ff33ffffff75ff55fdffddf3fff333ff3ffffffd71fff5ffffffb9ff9bb9ff9bffffffb9",
  "ff11b1ff1135ff1533ff3199ff3fd1ff1fbfffff9fff1fd5ff5f99ffbfffffff93ff3f99ffbff3ffff93ff",
  "ff99g14/3f99ff1f99ff1f99fffff5ff7f1bfff119fff53bfff3fffffffdffff99fffdf9fff15fffff99ff",
  "fd59fff559g10/99fffffffff599fff199fff13ffff799ffff11ffb111ff1fffffff1fff1ff7ff779dff9d",
  "f9fff9f7ff7f99fff9ffffff11ffff99ff9999ff99ffffff7dff5591ff1511ff1511ff319fffb9ffffff37",
  "ff335fff5f55ff55ffffbfffffff17ff3fbfffbb5dfff5ffffff9dffd99dffd9ffffff1dff119dff1155ff",
  "1535ff31f1fff115ff5577ff773fff7f5fff55bbfffff5fff513ff7fffffff51fff5ffffff99fff999ffdd",
  "ffff775dffd1f3ff7391ff55f1ff7133ffff33ffff33ffff1fffff55ffff99fffff1ffffbbffff99ffff51",
  "fffff9ffff99ffff9dg10/19ffff91ffff99ffff55fffff3fff75bfff733fff75fffff57fffffbg10/1fff",
  "ff9fffffdffff713ffffbbfffffbg10/5bfff7dffff713fff713fffff1ff7ff1ff5ffbff7fffff5ff7ff7f",
  "fdffdff9g23/1fffff9ffdff9ffdfffff5ff9ff5ff5ff5ff9ffdff3ffff9bfffb5fff5733ffb39fffff57f",
  "f5f9fff9ff3fff313ff3f9bffbb53ffff17fffffbff9b9bfffbffffff9bffbf93ff3377ff571fff3311ff3",
  "111ff1533ff331fff1f55ff5599fffdf9fffd13ffff99ffb951fff533ffff99ff99ddffffffff113bff339",
  "1ff9111fff711ff3119ff7119ff153bff333fff3f5dff5599ff9dfbfff11bff3f9bffb959fff71fffff9df",
  "f9999ff99ffffd519ff199dff11f9ff1519fff131ff3911ff1d33ff339fffff77ff7799ff9dfffffdfffff",
  "f99ffbd77fff751g20/5719ff3191ff1111fff511ffb151ff7533ff3733ff33dfff9g18/933ff3f99ffb9d",
  "ffffdbbffff99ff9999fff9fffff119ff11b9ff9911ff1555ff75"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R11PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R11PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R11PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R11PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R11PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R11PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R11PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R11PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R11PosXMask8
private noncomputable def m9 : Nat := (sunMask% ["g2592/"])
private noncomputable def m10 : Nat := (sunMask% ["g2592/"])
private noncomputable def m11 : Nat := (sunMask% ["g2592/"])
private noncomputable def m12 : Nat := certificateQuadGeo2R11PosXMask9
private noncomputable def m13 : Nat := certificateQuadGeo2R11PosXMask10
private noncomputable def m14 : Nat := (sunMask% ["g2592/"])
private noncomputable def m15 : Nat := (sunMask% ["g2592/"])
private noncomputable def m16 : Nat := (sunMask% ["g2592/"])
private noncomputable def m17 : Nat := certificateQuadGeo2R11PosXMask11
private noncomputable def m18 : Nat := certificateQuadGeo2R11PosXMask12
private noncomputable def m19 : Nat := (sunMask% ["g2592/"])
private noncomputable def m20 : Nat := (sunMask% ["g2592/"])
private noncomputable def m21 : Nat := (sunMask% ["g2592/"])
private noncomputable def m22 : Nat := certificateQuadGeo2R11PosXMask13
private noncomputable def m22c0 : Nat := certificateQuadGeo2R11PosXMask14
private noncomputable def m23 : Nat := (sunMask% ["g2592/"])
private noncomputable def m24 : Nat := (sunMask% ["g2592/"])
private noncomputable def m25 : Nat := (sunMask% ["g2592/"])
private noncomputable def m26 : Nat := (sunMask% ["g2592/"])
private noncomputable def m27 : Nat := (sunMask% ["g2592/"])
private noncomputable def m28 : Nat := (sunMask% ["g2592/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [33545, 118219, 59127, 28373, 50291, 50326, 6865, 6900, 39895, 50341, 50364, 196878, 30893,
    41987, 163657, 7004, 407, 25070, 50403, 22641, 50495, 493, 50447, 44413, 50502, 168884,
    108813, 26383, 60055, 50559, 42403, 909, 45205, 98977, 7266, 63889, 50787, 59505, 29408,
    229763, 17490, 91560, 7325, 50604, 22879, 28090, 72391, 34069, 50741, 189703, 51008, 44498,
    25414, 197543, 127353, 84376, 50713, 42187, 72839, 50841, 25470, 50992, 176593, 44611, 175261,
    50755, 51123, 28109, 28958, 51248, 51075, 115137, 65992, 51046, 31962, 151816, 72923, 17734,
    50857, 184644, 108830, 50988, 51347, 24245, 51143, 51029, 839, 118241, 51420, 64334, 68846,
    1004, 78343, 51269, 50969, 173979, 51289, 187687, 22907, 51321, 51450, 18275, 788, 28726,
    8289, 41032, 18319, 84509, 42370, 18032, 28177, 51203, 51487, 184701, 119354, 31544, 87681,
    19651, 19796, 52179, 23382, 61505, 218671, 203485, 52406, 8689, 51978, 214452, 3668, 51519,
    164288, 85682, 9146, 113201, 113342, 24220, 9721, 51731, 26520, 150555, 71262, 51820, 78786,
    51840, 8621, 73364, 51859, 128950, 179240, 51616, 187922, 51898, 51638, 244148, 129812, 18950,
    216100, 33742, 28752, 25770, 34654, 52463, 175906, 113865, 51530, 77065, 2971, 35298, 52060,
    52070, 140424, 66797, 1736, 47296, 51803, 8907, 45936, 45961, 52137, 52147, 42625, 77243,
    52522, 170472, 170490, 46696, 183787, 125639, 52549, 163765, 87796, 65464, 119740, 174535,
    66434, 54406, 52250, 52757, 79022, 52800, 107835, 147819, 53148, 115782, 54245, 29749, 43554,
    69384, 41090, 51920, 52444, 184480, 52009, 100433, 61416, 23305, 151905, 174605, 51545, 10903,
    138321, 174318, 45787, 45411, 24386, 120970, 193483, 8867, 45447, 163731, 52115, 46597,
    142151, 53622, 52563, 52586, 33798, 78952, 52218, 73606, 77290, 96289, 53657, 130011, 53686,
    54389, 72497, 217444, 87880, 159592, 53731, 30075, 53770, 52740, 52777, 11192, 10100, 204068,
    99579, 92423, 3294, 52848, 234861, 53945, 68183, 99637, 53001, 52316, 35090, 52341, 71323,
    19455, 60589, 53225, 19475, 121591, 53317, 53427, 118359, 176905, 39293, 82631, 66728, 51552,
    52467, 34746, 149358, 102225, 151165, 53610, 19980, 53637, 198882, 52630, 54361, 192590,
    120001, 52681, 46185, 53727, 82295, 41422, 35380, 136884, 195520, 109292, 11883, 10123,
    152059, 47571, 119750, 53830, 53853, 151049, 52828, 46255, 53877, 53900, 3832, 52867, 74001,
    43972, 52964, 52303, 71293, 190322, 42743, 71585, 71607, 163379, 53082, 39182, 54111, 107373,
    229111, 54133, 192634, 35591, 35186, 53292, 18830, 60701, 53337, 216331, 54211, 53369, 129745,
    86100, 53449, 127458, 54572, 77475, 246336, 32763, 2894, 79792, 54345, 114523, 66971, 182327,
    39044, 109379, 130050, 120096, 52915, 28997, 53989, 53040, 54054, 30162, 72545, 96897, 54092,
    54524, 74061, 234104, 54207, 82562, 53382, 53395, 3649, 54326, 206349, 222555, 54617, 207444,
    54633, 188910, 225725, 227463, 114636, 243255, 205838, 152236, 234913, 189565, 261604, 106835,
    79143, 54826, 157623, 54837, 54857, 54864, 54883, 236626, 119424, 54946, 245609, 262106,
    55011, 55039, 256165, 255485, 157642, 55077, 262967, 55142, 55158, 55178, 234946, 156008,
    177155, 213597, 142673, 36239, 137000, 90295, 4695, 152484, 232372, 55349, 181281, 55370,
    190664, 228288, 55395, 103583, 55462, 110099, 13161, 160144, 257300, 55526, 219512, 130917,
    162453, 199211, 55539, 55557]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [207121, 148347, 55577, 217708, 209377, 211058, 209163, 264378, 55610, 222145, 55641, 222836,
    222855, 116371, 149495, 256263, 90491, 240473, 74981, 212165, 221632, 261406, 168146, 55727,
    27351, 20933, 116546, 258652, 75043, 119611, 143313, 5073, 5110, 75119, 55834, 47953, 231949,
    193355, 55862, 55877, 259549, 55897, 160874, 55925, 119265, 55958, 48086, 213716, 162800,
    214701, 156836, 177419, 249522, 249540, 160901, 106172, 99830, 42884, 233449, 48294, 56080,
    42948, 56118, 232034, 193950, 103966, 56154, 56163, 56181, 48339, 169715, 264648, 165901,
    56442, 232052, 56464, 131655, 56511, 176341, 240593, 244366, 249572, 171675, 255592, 161348,
    111183, 56608, 48668, 216593, 62792, 56687, 252719, 62808, 227987, 255127, 62884, 56729,
    228551, 14751, 249172, 220395, 94322, 56774, 243944, 137204, 80467, 56799, 56844, 56848,
    62990, 225099, 94427, 264897, 56921, 56940, 249634, 248475, 228639, 258813, 174857, 57013,
    57082, 234642, 132555, 57098, 57116, 249752, 15287, 57178, 221832, 57194, 37618, 218452,
    57276, 147208, 194588, 194012, 169245, 132669, 235147, 72237, 57302, 57321, 57370, 184386,
    166445, 57446, 209070, 57487, 257734, 15496, 57542, 154114, 15549, 100693, 111683, 37847,
    57644, 156514, 49419, 186802, 57695, 184024, 227854, 242594, 133058, 158163, 250688, 77760,
    222384, 245003, 76133, 57754, 196509, 188197, 247565, 85953, 214052, 238560, 205277, 57840,
    57861, 57888, 57932, 57946, 57980, 144943, 215560, 205345, 76258, 188231, 58009, 33362,
    249810, 105319, 58022, 58035, 105375, 58073, 156660, 166712, 260620, 83864, 235201, 182053,
    234315, 158279, 258177, 172452, 58159, 202861, 89202, 58278, 58298, 38055, 58310, 58367,
    178203, 16461, 163590, 58425, 58437, 218259, 259103, 58524, 203063, 58576, 38235, 58639,
    58666, 76541, 16591, 205469, 58702, 200059, 127310, 58723, 58741, 105681, 58776, 249860,
    222052, 187666, 242209, 202949, 58848, 187217, 38393, 206978, 68596, 58879, 207325, 58911,
    58940, 58956, 241153, 67927, 234774, 163098, 76809, 238515, 59043, 59056, 59078]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [22273, 64931, 187309, 16843, 33945, 63749, 197479, 63801, 39819, 44132, 22326, 44113, 22387,
    22226, 63760, 28457, 28443, 59376, 124878, 44204, 124850, 22722, 59408, 179028, 59254, 68785,
    355, 59244, 102082, 63813, 471, 65797, 150455, 59343, 167837, 184551, 70569, 76898, 25262,
    63840, 59292, 192210, 22432, 25369, 22423, 64014, 44316, 59466, 212452, 22510, 137408, 65781,
    167691, 78545, 29571, 44890, 65128, 59177, 27943, 149848, 29369, 59142, 135879, 198207,
    201841, 65946, 118264, 70645, 180727, 59593, 34299, 60085, 44699, 25552, 24534, 44978, 33684,
    25920, 65955, 7853, 25712, 72456, 107178, 65884, 42430, 24167, 26393, 71050, 7176, 60256,
    34568, 164210, 66026, 127154, 60028, 40931, 136273, 50916, 106614, 162773, 193559, 31513,
    80747, 72433, 38899, 100395, 34185, 168427, 59893, 59971, 60181, 118273, 24311, 66131, 65852,
    1134, 118417, 45141, 60007, 40895, 126813, 235533, 31375, 113846, 156793, 189595, 193684,
    66502, 107348, 60209, 65923, 172807, 22837, 188647, 22956, 1342, 90709, 65974, 147492, 203870,
    51997, 60441, 61452, 168834, 71182, 187697, 151838, 66743, 121271, 108597, 45772, 71199,
    115246, 60976, 73525, 73795, 149340, 34987, 26021, 134328, 107765, 184504, 174020, 20104,
    81066, 61158, 26714, 92744, 136906, 41308, 67023, 130292, 74292, 197621, 164821, 53038,
    108125, 64536, 97686, 35127, 87991, 87466, 71226, 66597, 2660, 127188, 90743, 18209, 66003,
    66277, 41143, 193588, 60758, 84478, 41008, 60373, 84663, 213201, 45318, 174290, 28134, 9171,
    92052, 38947, 174648, 138068, 8880, 107750, 121905, 42251, 64460, 9261, 32223, 137870, 60489,
    84683, 66393, 154644, 208791, 182391, 201990, 45561, 32473, 66831, 47345, 26143, 138577,
    61628, 46828, 185368, 10984, 114429, 69539, 3165, 66462, 134739, 35470, 77402, 134762, 146989,
    92799, 40102, 19352, 23514, 29857, 47608, 66127, 26282, 145512, 61841, 66579, 194120, 113466,
    82450, 67045, 11639, 67084, 86811, 77465, 224312, 67206, 148231, 67269, 249917, 110462,
    230892, 257272, 67312, 77708, 240579, 110771, 234557, 208999, 67471, 230515, 21502, 146610,
    62938, 104398, 48851, 161508, 235058, 261741, 161661, 94877, 234273, 67676, 15519, 49301,
    70681, 161878, 166771, 145176, 264983, 166877]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [6804, 25014, 141102, 137392, 22490, 95832, 25150, 6940, 68316, 120578, 193569, 25939, 67999,
    461, 44792, 8278, 16918, 292, 120628, 31446, 141370, 45912, 101938, 68080, 29641, 51163,
    168904, 32022, 11606, 114225, 92527, 47240, 69066, 160016, 120706, 129256, 119544, 108922,
    19033, 45803, 198333, 159807, 46770, 33788, 142301, 179214, 102528, 102862, 33839, 32588,
    113411, 115593, 74324, 11942, 3933, 11451, 85110, 82052, 138226, 109548, 130880, 36626, 5192,
    55972, 216130, 230033, 64822, 48838, 72220, 113683, 161897, 16284, 174327, 105586]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [50384, 31298, 141102, 137392, 274, 25168, 67999, 461, 59663, 137821, 8039, 68133, 96110, 59936,
    19586, 68000, 31525, 17771, 60165, 8075, 141370, 45912, 101938, 68080, 59694, 128636, 59852,
    7408, 124926, 113154, 60787, 163681, 108936, 71210, 59637, 59991, 170068, 69066, 50574,
    160016, 60294, 120706, 45180, 129256, 91710, 60320, 45359, 42584, 92186, 219165, 69475,
    189985, 192520, 33788, 46906, 102862, 113653, 115593, 184068, 11451, 231783, 61958, 114255,
    151537, 130880, 20752, 36626, 237714, 257846, 55972, 216130, 163866, 48838, 263816, 72220,
    33896]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [31298, 6804, 137392, 274, 22490, 17325, 6940, 44340, 40252, 67999, 461, 68316, 44792, 59936,
    44186, 16918, 137821, 68133, 292, 50514, 91686, 113154, 168904, 17771, 8238, 45912, 39835,
    38536, 68080, 170068, 128636, 120628, 115298, 141370, 159106, 108936, 92113, 33839, 92527,
    7964, 59637, 120706, 129256, 70966, 29641, 8039, 163681, 108922, 42584, 31699, 167768, 92186,
    189985, 192520, 33788, 179214, 102528, 102862, 46979, 32588, 115593, 73984, 10282, 85110,
    61958, 93317, 82052, 114255, 11606, 93446, 109548, 60729, 47240, 130880, 20752, 36797, 237764,
    183614, 55972, 265876, 224802, 230033, 107561, 72220, 33896, 6715, 174327]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [50384, 25014, 141102, 25168, 95832, 44367, 25150, 22662, 22594, 67999, 461, 120578, 8278,
    96110, 38488, 292, 59663, 8039, 16918, 59392, 42072, 7408, 32022, 68624, 60165, 141370, 28409,
    63882, 101938, 59694, 60294, 31446, 65200, 68367, 45912, 71210, 64432, 142301, 114225, 41134,
    59991, 69066, 160016, 207332, 51163, 68133, 60787, 119544, 200161, 35274, 42584, 92186, 69475,
    46770, 33788, 46833, 179214, 46906, 102862, 32588, 92839, 184068, 74324, 11942, 11451, 163426,
    26296, 24455, 138226, 11606, 256344, 151537, 47240, 36626, 237714, 216130, 191055, 68745,
    163866, 68767, 131958, 179788, 48838, 70058, 68528, 113683, 161897]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [59100, 44110, 16843, 33945, 76877, 59155, 64014, 44316, 149848, 59142, 31434, 225588, 31460,
    59370, 59343, 167837, 59301, 17111, 40252, 22594, 179028, 59254, 59189, 95815, 59376, 124850,
    59443, 321, 59244, 102082, 59593, 34299, 44890, 65128, 59466, 212452, 60085, 44699, 168427,
    59893, 59663, 137821, 126816, 117586, 69213, 97535, 25521, 24291, 45052, 60256, 31358, 164210,
    1380, 59802, 134072, 173704, 31850, 59754, 59788, 41342, 59971, 118273, 45141, 45155, 50574,
    59694, 125057, 60007, 128636, 45180, 113046, 51367, 8421, 184676, 60181, 60047, 107677, 24311,
    59645, 59999, 7461, 84599, 71058, 60128, 81467, 170068, 108772, 164142, 7212, 60278, 60294,
    60313, 60787, 163681, 61375, 136301, 60361, 203751, 60441, 98195, 164561, 34987, 247479,
    114480, 29828, 113227, 174020, 61104, 101150, 201762, 86085, 47494, 61158, 73881, 92722,
    47004, 53163, 60613, 61184, 35604, 74133, 130142, 4069, 195594, 27970, 61280, 91710, 127154,
    60320, 60028, 60345, 108907, 137960, 60778, 203862, 45318, 190052, 61452, 141370, 108599,
    92052, 108936, 45764, 115246, 61002, 174648, 45912, 71210, 107750, 107765, 8601, 81547,
    129485, 189272, 9279, 60538, 102309, 96167, 119229, 134689, 220623, 198238, 29250, 9940,
    185368, 20159, 207410, 10005, 61667, 61695, 102781, 107952, 93212, 93229, 47542, 134762,
    248439, 52784, 90779, 60627, 150584, 10536, 71226, 11641, 71669, 53413, 173229, 32742, 77465,
    2660, 80070, 108215, 193588, 60758, 129497, 197771, 162333, 60373, 60399, 84663, 192318,
    61433, 168834, 151838, 66743, 42584, 9171, 60956, 60976, 1751, 92186, 73525, 149340, 121905,
    78938, 9240, 129467, 46041, 173048, 121403, 61062, 235513, 192520, 61628, 20029, 10984,
    164939, 46906, 66462, 61759, 77402, 96665, 114255, 60595, 61213, 230862, 195044, 113942,
    151537, 115453, 62064, 62083, 47658, 188888, 259346, 147469, 62118, 54666, 188001, 246387,
    62186, 62197, 260891, 182541, 78229, 188918, 62252, 214840, 114643, 147020, 27087, 30276,
    249883, 178543, 31405, 260184, 103451, 62325, 249890, 152360, 36393, 77649, 88735, 74907,
    159507, 204397, 62582, 67302, 249917, 235977, 152892, 232451, 249924, 139169, 226347, 230892,
    114010, 158677, 47980, 139211, 135249, 257272, 55919, 67312, 183624, 55972, 56012, 143491,
    223047, 68732, 232222, 37209, 62736, 80266, 62755, 81132, 216553, 137182, 225959, 62853,
    146610, 232781, 62938, 62947, 62970, 250977, 178862, 48838, 188264, 118136, 148551, 48851,
    56909, 253234, 63061, 80559, 233050, 257988, 235058, 226897, 249218, 106280, 126526, 226939,
    264098, 111625, 240780, 163275, 63651, 187249]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [63749, 197479, 63801, 39819, 22226, 63760, 64953, 40763, 68961, 63779, 63813, 471, 63882,
    38536, 71002, 193032, 59500, 127118, 50384, 124878, 44204, 31298, 184551, 70569, 22510,
    137408, 28672, 69118, 80695, 64053, 25262, 63840, 100395, 34185, 29369, 135879, 90881, 7551,
    50916, 106614, 193081, 114315, 101938, 68080, 25920, 25712, 179101, 65347, 159106, 64432,
    71050, 7176, 72433, 114281, 24534, 38899, 33684, 129323, 7491, 184269, 101653, 52671, 81066,
    47409, 142293, 184279, 33831, 69571, 92744, 47565, 188647, 34568, 90709, 66026, 64352, 193634,
    2786, 61376, 141885, 187697, 64431, 73795, 114387, 138577, 81801, 84891, 184504, 46833,
    157297, 26714, 134739, 66473, 242779, 46979, 250925, 10691, 220865, 240381, 12370, 65631,
    109715, 103484, 148231, 67269, 240485, 217850, 153269, 208999, 149527, 151720, 238855, 49301]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [6792]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [6794]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [6792]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [15, 63801, 44132, 22226, 63760, 44113, 38536, 63783, 59301, 22673, 31298, 40763, 70569, 179028,
    124878, 59376, 67999, 63813, 471, 44204, 167837, 59370, 64014, 59244, 137392, 22423, 50514,
    59408, 59144, 274, 40252, 22510, 150455, 137408, 22531, 17325, 68826, 192210, 63840, 25262,
    80695, 34040, 135879, 59466, 44890, 212452, 70915, 70339, 19586, 40931, 34299, 176625, 193559,
    68785, 40868, 168427, 91734, 81332, 170068, 66026, 7551, 29495, 24234, 24167, 8039, 59880,
    59443, 71050, 91837, 44978, 25712, 90881, 229779, 44699, 118264, 172807, 38891, 1342, 127154,
    70931, 179101, 59605, 34185, 106614, 151003, 71066, 60181, 7176, 66131, 114281, 59690, 33684,
    7491, 31375, 70966, 100395, 7907, 51193, 59893, 60047, 68080, 7461, 45141, 25920, 65955,
    147492, 59852, 113154, 189796, 59921, 31559, 115350, 59971, 64124, 72433, 1134, 90709, 128636,
    137821, 84478, 59802, 115298, 163681, 114315, 84663, 203870, 141370, 187697, 42584, 159106,
    71210, 185368, 68805, 24311, 65923, 59645, 193588, 81467, 50574, 60294, 120706, 18471, 60399,
    198786, 2842, 60441, 127812, 159782, 71182, 151838, 66743, 121271, 108936, 92186, 66181,
    101653, 81224, 47349, 114387, 174020, 214401, 3165, 46221, 86085, 96621, 71494, 134739, 33839,
    233245, 74292, 66502, 99649, 53038, 85106, 61958, 117911, 97686, 156633, 61231, 71226, 66597,
    10691, 71690, 188888, 39308, 45020, 60256, 50726, 129256, 7853, 60778, 119203, 193634, 29152,
    61376, 227410, 51997, 61433, 61452, 45359, 108597, 121886, 38947, 64431, 68106, 31699, 120952,
    61002, 174648, 138068, 26021, 8880, 107750, 121905, 192520, 69492, 33788, 142171, 52695,
    31321, 10020, 93212, 35435, 66462, 35470, 66473, 46979, 92744, 136906, 96665, 47015, 108964,
    71509, 92799, 69584, 35529, 115593, 197621, 71558, 3491, 118750, 66579, 11467, 180001, 119389,
    113466, 163426, 107348, 114255, 82450, 53157, 211234, 61184, 35604, 10536, 112414, 11641,
    71669, 46308, 53413, 47658, 109532, 2660, 162381, 46340, 155257, 209626, 228228, 62197,
    240381, 237614, 109715, 249883, 178543, 36004, 138751, 103449, 118598, 62325, 249890, 234941,
    12688, 55134, 67206, 67222, 252468, 137025, 148222, 148231, 130880, 169648, 67269, 249917,
    174760, 230892, 99266, 36797, 217848, 237764, 183614, 55972, 186103, 244945, 119765, 116732,
    68273, 110736, 143656, 72023, 153177, 265876, 203112, 153269, 56450, 214540, 208999, 37209,
    69961, 230686, 230515, 67507, 225959, 62847, 62853, 193404, 146610, 232781, 62970, 104384,
    250241, 233050, 198446, 257988, 108479, 67632, 255198, 72220, 15373, 253549, 246182, 49301]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [187309, 22273, 6804, 22270, 6832, 184551, 22490, 72380, 59254, 28443, 44316, 59343, 22722,
    78733, 124850, 59177, 28457, 44340, 29369, 29571, 59292, 40229, 39819, 292, 149848, 31223,
    355, 118417, 91686, 60028, 68316, 129384, 193684, 28608, 22837, 38899, 60007, 7261, 180727,
    72464, 65128, 64151, 60373, 64352, 127563, 65439, 107765, 61104, 179214, 73984, 10632, 92527,
    46370, 22432, 65781, 86061, 80747, 164210, 50880, 72460, 113846, 168834, 28134, 183250, 9171,
    92052, 192510, 142143, 30036, 120077, 10047, 242779, 41308, 40102, 103055, 108125, 82052,
    67084, 86811, 93446, 184534, 224312, 147065, 235977, 240485, 68496, 161504, 235058, 6715]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [6794]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat := [6794]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [6794]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [13, 39819, 22326, 63760, 22226, 22387, 63882, 68965, 17111, 68979, 50384, 64953, 184551, 59254,
    44204, 124850, 461, 63813, 471, 124878, 59343, 31460, 44316, 102082, 141102, 25369, 22722,
    59392, 149848, 25168, 22594, 137408, 65797, 22510, 7117, 44367, 40516, 22432, 25262, 63840,
    64053, 155722, 29369, 212452, 65128, 59466, 39985, 184237, 68000, 136273, 59593, 66047,
    162773, 25190, 355, 59720, 59893, 28054, 34568, 60294, 90881, 90901, 43464, 69082, 26393,
    68133, 321, 7176, 25552, 65343, 25934, 7551, 84513, 60085, 65946, 22837, 22956, 69017, 60028,
    189101, 79463, 100395, 50916, 65347, 25321, 60136, 24311, 71050, 118417, 24534, 129323,
    128632, 184269, 126813, 207332, 34185, 155105, 168427, 180199, 101938, 107677, 84599, 60007,
    7853, 25726, 65974, 7408, 124926, 69171, 65142, 69157, 9668, 118273, 1118, 65852, 188647,
    38899, 59663, 59694, 1380, 41008, 60787, 65200, 193081, 60373, 108936, 45772, 92186, 73795,
    45912, 64432, 134762, 60181, 72759, 60209, 59999, 60758, 170068, 160016, 60313, 45180, 26405,
    162333, 42584, 78919, 69440, 167928, 155828, 73525, 149340, 34987, 26021, 73814, 134328,
    71210, 155347, 26143, 247479, 64479, 138577, 74212, 69535, 142301, 184279, 69543, 69306,
    157297, 61158, 66931, 41308, 130292, 86757, 184068, 74320, 87967, 64536, 107348, 250925,
    244596, 113666, 113942, 226455, 42529, 2660, 90743, 68430, 45092, 164210, 69066, 65955,
    137960, 64352, 162289, 51680, 2786, 84556, 141885, 213201, 127544, 61402, 200161, 45318,
    190052, 174290, 28134, 121271, 9171, 92052, 71199, 115246, 1751, 219165, 71452, 107765, 66421,
    69290, 176407, 198238, 61628, 46828, 84891, 69513, 20104, 81066, 46833, 114997, 164939, 46906,
    47478, 102862, 92761, 96749, 69584, 159631, 66995, 29857, 69609, 73984, 47608, 66502, 242807,
    61174, 61841, 118750, 11451, 92939, 121540, 35127, 90779, 26906, 40786, 23139, 32186, 195044,
    71226, 67084, 151537, 64604, 74139, 130142, 195594, 77465, 80070, 47680, 108215, 119392,
    231322, 243281, 62197, 240381, 260891, 206360, 182541, 78229, 62252, 262119, 109715, 249883,
    224180, 77590, 224312, 199076, 69729, 162790, 69756, 244546, 69807, 160652, 148231, 67269,
    36626, 156386, 110447, 249924, 114010, 201376, 158677, 193330, 139211, 160833, 55919, 67312,
    77708, 183624, 250193, 234142, 216130, 230800, 234195, 231476, 208999, 69983, 256656, 151722,
    68767, 131958, 179788, 14821, 48838, 48851, 5962, 235058, 107007, 244735, 240018, 63238,
    176381, 128309, 209031, 70062, 169854, 70092, 202689, 234273, 139738, 238855, 70160, 21694,
    161723, 163275, 49301]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [64931, 22273, 25014, 63740, 97474, 70569, 95832, 94, 179028, 28457, 64014, 167837, 70639,
    59408, 59376, 27943, 28443, 22662, 135879, 78545, 127419, 76908, 63801, 16918, 59142, 42005,
    68785, 66131, 127154, 42072, 120578, 168406, 113846, 172807, 1090, 72433, 45141, 22851, 70645,
    183730, 44890, 162933, 193634, 84663, 157293, 108597, 24617, 92722, 32588, 163426, 31084,
    114225, 88314, 192210, 167691, 22927, 31513, 60256, 41234, 107182, 163708, 77053, 60976,
    138068, 65232, 193684, 107750, 121905, 170721, 84707, 81801, 66902, 67023, 66205, 11942,
    53038, 145512, 82450, 67045, 256344, 180216, 67206, 180587, 99790, 110462, 230892, 68745,
    149527, 148551]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [6792]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [6792]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [6792]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [31749, 59090, 44096, 44154, 136, 44166, 33556, 44186, 38488, 44256, 44457, 64014, 28386, 59227,
    44316, 40252, 40281, 22594, 167191, 17330, 212796, 167820, 189646, 33599, 17253, 44374,
    120324, 29143, 7133, 64990, 44396, 51008, 44498, 237581, 39843, 137664, 648, 140292, 44547,
    81150, 44630, 44650, 25217, 174274, 120640, 96084, 44787, 51307, 44812, 8168, 113046, 60114,
    164165, 8285, 28202, 184676, 44730, 201958, 8081, 44771, 59764, 45276, 17746, 44890, 65128,
    68430, 45113, 167323, 45020, 44853, 50574, 45180, 120807, 60055, 45098, 25560, 50728, 45205,
    44986, 86045, 44938, 44831, 1016, 46392, 44906, 29224, 7978, 173991, 44917, 45004, 22942,
    1042, 44960, 45248, 25442, 45616, 52444, 45285, 203870, 2823, 92228, 179741, 45337, 77229,
    46444, 210898, 45772, 112871, 174318, 151861, 45855, 45862, 45427, 19751, 23374, 46720, 92219,
    42665, 19874, 41000, 45052, 31358, 45226, 46415, 77197, 45318, 34654, 178402, 145497, 45721,
    53503, 2205, 47296, 174648, 45872, 189959, 169003, 73220, 45996, 24654, 45478, 52520, 46698,
    187431, 46745, 46102, 74205, 46140, 46153, 61652, 3067, 47445, 46195, 68654, 64251, 32667,
    129002, 53208, 112414, 31085, 73664, 71662, 71669, 138284, 47189, 46326, 12094, 46371, 47680,
    108215, 216860, 43630, 66726, 52007, 100433, 121198, 46428, 42450, 125517, 51544, 45359,
    120402, 45372, 46448, 2189, 45740, 45781, 45411, 34740, 46496, 189868, 46556, 8590, 164544,
    219165, 45935, 45446, 46623, 138562, 45980, 158980, 201342, 45462, 46666, 80888, 40647, 46677,
    46716, 8952, 182391, 39038, 46064, 45561, 101074, 46086, 192398, 46784, 192520, 77979, 155496,
    46828, 46169, 146682, 114508, 46906, 65513, 200958, 47530, 35470, 2395, 213048, 54092, 107835,
    65542, 121575, 214755, 150584, 210803, 160462, 121087, 142026, 121102, 82562, 29749, 39961,
    129768, 35229, 82592, 122237, 32742, 175345, 46352, 237060, 184884, 146847, 121169, 73172,
    100989, 129857, 125482, 141368, 79926, 52093, 45811, 174632, 47283, 52111, 45894, 45914,
    45491, 96417, 47312, 179505, 9310, 45551, 19890, 176407, 46805, 47349, 52657, 134734, 46848,
    69543, 120059, 31321, 47555, 81260, 201784, 11579, 32190, 19475, 11613, 195044, 28602, 81270,
    142037, 47658, 39293, 46336, 176916, 47235, 47743, 249012, 179821, 173238, 152907, 249047,
    209424, 235987, 257519, 47953, 206077, 47980, 249057, 48009, 48037, 143445, 250549, 48086,
    146880, 239928, 227064, 62655, 227197, 236090, 108422, 225356, 128171, 183423, 176341, 14344,
    214557, 216844, 104141, 100624, 123271, 227359, 217886, 48406, 249112, 98048, 75420, 48505,
    48515, 67486, 94139, 230686, 48611, 48668, 48687, 48707, 48735, 137182, 227997, 14653, 249147,
    209863, 249159, 131927, 94274, 249172, 80490, 153505, 248346, 132136, 48883, 48921, 48937,
    223966, 248365, 215949, 205065, 212770, 75850, 199684, 202652, 144599, 41774, 250641, 70092,
    234513, 215468, 70105, 209501, 209070, 101501, 76010, 124084, 40820, 39539, 49241, 136046,
    179677, 49338, 37847, 154178, 239103, 205166, 144783, 49392, 156514, 49449, 133015, 173461,
    49481, 155652, 133144, 49514, 49567, 249287, 205907, 218121, 140042, 133266, 238560, 254642,
    173511, 49653, 140959, 15867, 49734, 214088, 49802, 49813, 141037, 196640, 33400, 202779,
    220577, 145234, 234323, 245536, 146380, 146406, 172589, 201553, 76583, 237024, 176222, 105701,
    173643, 158360, 58784, 76694, 231169, 246992, 140222, 22098, 90612, 232722]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [50165, 198515, 76783, 50217, 50236, 87335, 124804, 263906, 50266]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat := [6792]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 24 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [6792]
private theorem eq24 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (4, -3, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat := [6792]
private theorem eq25 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (4, -1, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [6792]
private theorem eq26 : m22 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (4, -3, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [6794]
private theorem eq27 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat := [6792]
private theorem eq28 : m0 ||| fastAccum 5865 maskTab 15 pool (5, 3, 3) (2, -1, 1) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 18 24 m28 maskTab R11.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,7,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,5,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,7,5) (0,1,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,5,7) (0,1,1) R11.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (5,3,3) (4,3,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,3,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,1,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,3,1) (0,1,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,1,3) (0,1,1) R11.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (5,3,3) (4,1,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,7,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,5,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,7,1) (0,1,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,5,3) (0,1,1) R11.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (5,3,3) (4,3,1) (0,1,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,3,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,1,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,3,5) (0,1,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (5,3,3) (8,1,7) (0,1,1) R11.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (5,3,3) (4,1,3) (0,1,1) R11.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (5,3,3) (2,1,1) (0,1,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done23 : Certified 17 23 dirs17 dirs23 (5,3,3) (4,-1,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 23 dirs17 dirs23 (5,3,3) (4,-3,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (5,3,3) (4,-1,-3) (0,1,1) R11.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (5,3,3) (4,-3,-1) (0,1,1) R11.union m22 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 23 dirs17 dirs23 (5,3,3) (2,-1,-1) (0,1,1) R11.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done27 : Certified 17 23 dirs17 dirs23 (5,3,3) (2,1,-1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 23 dirs17 dirs23 (5,3,3) (2,-1,1) (0,1,1) R11.union m0 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done0 : Certified 17 23 dirs17 dirs23 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done27 done28

theorem complete : Certified 17 23 dirs17 dirs23 (5,3,3) (1,0,0) (0,1,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo2.R11.PosX
