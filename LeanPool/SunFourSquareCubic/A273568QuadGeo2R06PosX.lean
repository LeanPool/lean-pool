/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R06Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R06.PosX
/-- Packed bitset 0 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask0 : Nat := sunMask% [
  "3818001d0300f9080g12/27f2b2a5900f8ffab9818800098000898889999d99g12/118ff055d44431880f8",
  "9a811ffffff23f1b421a0fcg12/27f084a9fc8c35b235a1e84621b30569f005f3a48465e64cffffff39b0f",
  "4ffffff31a00fa3b0159db0849bf030ddf4c4g12/bff0809bb84099b231ffffffbfb2229fb8019bb680g12",
  "/99b0f0ddf446b9b00fbbba73c5f4c445f4744ff4cdg12/4ff4c4c5ff5545f775e7fe6f45f4444df455c5f",
  "4d445ff4cffffff55f4f5ddfcec7ff66f45f455098ff011c830919391g12/05f090c7d64401a231ff8800f",
  "fffff098401898c8845eff4ffffff1180f055f44435804f45a211f3f2a233e232abeaag13/67f6e6a3b22a",
  "33a633a3aa6a63a2222ba2fbffffff67e667g12/77f76733f33f3ff33311f19919f0f855f4fdg12/9df888",
  "91f48811f23d91f848ffffff1df00f91f48855f64cffffff91f0f855f44c39f91f11f019fff6c467e7f6c5",
  "c6c4g12/45f6c4ffffff4dd7f5c5eed445cfc44dc6c5ffffff4fe6c4ffffff55c6f455dfd475d7df45eed5",
  "0fafff2beff2898ff8g12/0dfff0fbbff3498fff8ffff02baffeffffff898ff0fdeffeffffff198ff0ddff",
  "f4b98fff09aff911919311f33399999bg13/5ff93919513119333d5dd571191f31991139195fff5f7f7g12",
  "/55d55739913fffb313c98afce9caffc9aaf8g13/dfff8cd9ff8c98af9cffefcc9aaf8c99af9c98ef9cdee",
  "fdffffffdf8afcdddefcfbaaffdfbbff0f80888dc8b827afaag12/05f088e3f22a018239b3aa2a1399fb89",
  "88898f84f855f75dffffff1188f8fddfcf73800f01e21f65cfc4c5df7cddcfdcg18/cdffccffffffc5cf44",
  "f5cf444dcf65f5cfc645ef56ffffffddcffc55df4475cfcf45ff5509808489c8bcg18/05f084abf2a65193",
  "35818804f1f5150f8025898484g12/1191ff55d44433e62f45e455f98081f5c47ff3aaabg13/5f4c5f1900",
  "1ff8239f98801f18201f980f1ff8489f5e745fffffff1f0f1f7ffe7f3a2fff9a89905f0fa45f0732591f2g",
  "12/05f1e2f59262458273858a7205e2620d8063a584e24fe666ffffff15c0f6d5d46635a06f85b073d99dd",
  "bffffffc9888ag12/cdf88ec99a8ac98ffbffffffc988fafdcccfc98c8fcdeeceffffffd988fedddceef98",
  "8aff9a8fb9191959fd5b11195d1g24/1193b19fd991fffffffd9195919591ddf7d5ffffff3fb3f3f5d5d5f",
  "fffff11b1915fd5f51fd1f11f91f9g12/1ff1fb9f91f11f9ff9ffd9f11f91f31fb1f1ffd5f1dffffdfffff",
  "f1ff1f15fd7f7ff91ff3fb3fbcdcccf45c4f445c4c4g12/45f5cfc5f444f5d775f5dc4445c4444dcf45fff",
  "fff45f645ffffffddddfdfddcec75c4ff55f555019fa001c130018090g12/0df081919f00319f31919b351",
  "18082098001818f8045e644ffffff11c5f055d44c35848f01a61145c4c445c47445c6c4g12/55fcc4fffff",
  "fcdcefdc5cc44fdccdc4dc4f5fdccec45e744ffffff55c6fc55d444fdcecfc5e55501c08f01ca3401f284g",
  "12/25f0848dd0f4f1c23585ec8441c00f09c00591c58645e644ffffff19c0f455f44431c04f4fe47501808",
  "2c1c43047c4c4g12/15ff918ff00001833191991101840009820391848445e644ffffff1182f055f4c4fdc",
  "fcf03a111"]

/-- Packed bitset 1 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask1 : Nat := sunMask% [
  "1818001d0300f9080g12/27f2b281900f8ffab9818800018000898889999d99g12/118ff055d44431800f0",
  "1a011ffffff21f13421a0f4g12/25f084a9f88c31b235a1a80621b30529f005f1a48465e644ffffff31b0f",
  "4ffffff31a00f21b01599b08099f030ddf4c4g12/9ff08099b00099b231ffffffbbb2229fb00199b680g12",
  "/99b0f0ddf446b9b00fbbb23345f4c445f4744ff4c5g12/4ff4c4c5ff5545f775e7fe6f45f4444df455c5f",
  "4d445ff44ffffff55f4f5ddfcec7ff66f45f455018ff011c030119391g12/05f090c5d644018231ff8800f",
  "fffff098001898c8845eff4ffffff1180f055f44431800f01a211f3f2a233e232abaaabg12/67f6e6a3b22",
  "233a233a3aa2223a2222ba2f3ffffff67e667g12/77f76733f33f3ff33311f19911f0f855f4fdg12/9df88",
  "891f00811f23991f808ffffff19f00f91f48855f64cffffff11f0f855f44c31f11f11f019fff6c467e7f64",
  "5c6c4g12/45f6c4ffffff45d7f5c5ced445cfc44dc6c5ffffff4fe6c4ffffff55c6f455dfd475d7df45e6d",
  "50f8fff2beff2898ff8g12/0dfff0fbbff3098fff8ffff02baff2ffffff898ff0fdeffeffffff198ff05dd",
  "ff4b98fff09aff111919311f13399999bg13/5ff93919113119333d5dd571191f31991139195fff5f7f7g1",
  "2/55d55731913fffb313c98af8c9caffc98af8g13/dfff8c99ff8c98af9cffaf8c98af8c99af9c98ef9cde",
  "efdffffffdf8af8dddefcf98affdfbbff0f808889c8b823afaag12/05f088a3f22a018239b3aa2a1191fb8",
  "988898f84f855f75dffffff1180f8dddfcf31800f01a21f45cfc445df74ddcfdcg18/cddfccffffffc5cf4",
  "4f5cf444dcf65f5cfc645ef56ffffffddcffc55df4475cf4f45ff5501808489c8bcg18/05f084a3f226119",
  "335818804f1f1150f8025818484g12/1191ff55d44433a22f45e455f18081f5c47ff3a2a3g13/5f4c5f190",
  "01ff8231f18801f18201f980f1ff8481f5e745fffffff1f0f1f7ff67f3a2fff9a89905f0f205f0730591f2",
  "g12/05f1e2f59262058273858a720582620d80638584e24fe666ffffff1580f255d46635806f05b073d999",
  "9bffffffc9888ag12/cdf88ac99a8ac98ffbffffffc988fafdcccfc98c8fcdeeceffffffd988fadddceef9",
  "88afd9a8fb1191911fd1b1119191g24/1193b19f9991fffffff9919191959155f7d5ffffff3fb3f3f5d5d5",
  "ffffff11b1915fd5f51fd1f11f91f1g12/1ff1f39f91f11f9ff1ff99f11f91f31f91f1ff95f1dffffdffff",
  "ff1ff1f15fd7f7ff91ff3fb3f3cdcccf45c47445c4c4g12/45f5cfc5f444f5d775f5dc4445c4444dcf45ff",
  "ffff45f645ffffffddddfdfddcec75c4ff55f555019fa001c130018090g12/05f081919f00119f31919b31",
  "118002098001818f8045e644ffffff1181f055d44431800f01a21145c4c445c47445c6c4g12/55f4c4ffff",
  "ffcdcefdc5cc44fdccdc4dc4f5fdccec45e744ffffff55c6f455d444fdcecf45e55501c08f01c03401f284",
  "g12/05f08481d0f4f1c23581c80401c00f09c00591c58645e644ffffff11c0f455f44431c00f4fe4750180",
  "8201c03045c4c4g12/15ff918ff00001833191991101800009820391848045e644ffffff1182f055f444fd",
  "cfcf01a111"]

/-- Packed bitset 2 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask2 : Nat := sunMask% [
  "g35/7g26/dfdffffdddg20/d5f5ffff6ffffdffffffff6g23/ag11/7fff3fffffffffbf3f7fff3fffefeff",
  "fefffffffff3g140/7g20/eff7g11/77g10/d5cffffdfeffddeg15/7fffffdfdffffffeff5g47/7g16/dfd",
  "fffffdg15/d9g10/b3g12/efffe7g23/7g13/3fffffffff3fag14/e7e7g16/7ffff33g13/3ffbg20/bg11/",
  "7fff3g13/7fff5fffffeg13/9ffbffdffdffffffff9ffbg10/eg24/7fefffffffff7g10/efdcg26/d7ffff",
  "dffdffdg15/2feg21/effff7ffffff7g23/cfeff5ffeg11/effffffff7bf9fff4feg12/bg25/3g20/bffb3",
  "ff33fdff5g26/3fd1ffffbbg37/bg27/bffdg23/dffffffffbffdg11/afcg21/aff3fag18/5ffdffffdfff",
  "ffe5feg12/dfc9ffffdfffff91ff1fe3g112/efeg28/3g24/bffff77feffffeg12/7fffffffff7f7fef6ff",
  "ff7g10/d7g35/7g17/7fffff7fffff7f7g76/73g10/7fffff7fffffe7ffffe6g16/77ffff7g37/effbg22/",
  "b9fbffdfdfeffddfffeg11/cdffffddg77/3g11/7f7ffffff7ff3ffffd5f7ffffff7fb1g10/d7g44/dffdf",
  "ffff7fffff7f5g12/dffdfffff7f7ffd5ff7ff7ffefefef7fdg37/7fffffff4fff7f7fdf7g19/dfdfffffd",
  "fffffdg42/7f7g21/5ffffff7g22/dfffff57dg122/efefffcbg23/3f6g10/77ffffffffe77ffff3dfffff",
  "c6ffefe6ffffffffc1fffff577ffdf7ffff5ffffffffefc7g20/bffffbfffffffff3f3ffffff8fad983ff3",
  "bffff5c4fff7f7ffffff9fd3ff5ffff5ffdfef4fa3ff"]

/-- Packed bitset 3 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask3 : Nat := sunMask% [
  "g35/7g26/dfdffffdg22/d5f7g18/7g218/7g23/7g23/dfdfffffffffdg35/5g64/dfdg22/dg134/3g23/b",
  "g53/bg17/bg38/7g25/dg35/dg18/bg59/dffffdg30/dg61/bfffbffffffff5g29/dffffbg69/dg23/dg11",
  "/dg11/bfdg21/bg26/dffffdffffff5g14/dfddffffdfffff9dff1g146/7g71/7g10/dg60/7g346/d5f7ff",
  "ffff7fb7g11/7g44/dffdg11/7fdg12/dffdfffff7ffffdfff7ff7g56/7g29/dfdg245/dg62/7g14/ddfff",
  "ff5f7fffffffffdg56/dfbffdg30/dffffdg12/"]

/-- Packed bitset 4 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask4 : Nat := sunMask% [
  "g35/7g26/dfdffffdfdg20/d5f5ffff6g13/6g23/bg11/7fff7g11/7g25/bg140/7g23/7g11/77g10/d5ff",
  "fffdffffdg35/5g47/7g41/dg10/b7g55/bfffffffff7g36/7ffff77g13/3g23/bg11/7fff7g17/dg19/bf",
  "fffffffdffffffffbg38/7g11/7g12/dg27/dfffffdfffffdg15/ag59/cffffdg14/eg11/dfffcg65/bfff",
  "ffdff5g26/7fd5ffffbg38/bg78/afdg21/bff7fag21/dg11/5g14/dfcdg10/ddff1fe7g143/7g62/7fff7",
  "ffff7g10/d7g35/7g23/7g85/bg46/7g79/eg133/d5f7ffffff7fbg11/d7g44/dffdg13/5g12/dffdfffff",
  "7ffffd5ff7ff7g48/7fffffff6fff7g273/dg24/7g23/7g13/7g14/cdfffff5ffffdffffffdffffffffeg4",
  "7/cfeddg10/dg20/dfffffffffefffffff"]

/-- Packed bitset 5 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask5 : Nat := sunMask% [
  "g35/7g26/dfdffffdfdg20/d5f5fffffffffdffffffff6g23/bg11/7fff7g13/7fff7fffffffffeg150/7g",
  "23/7g11/77g10/d5g10/dg35/5g89/9g10/b3g17/7g23/7g13/3fffffffff7g16/e7f7g16/7g19/3g23/bg",
  "11/7fff7g13/7fff5g19/bffbg14/bffbg35/7g11/7g12/dg55/2g28/7ffffff7g23/dffff5ffeg11/efff",
  "fffff7ffffff4feg12/bg50/3ff3fffff5g26/7fddffffbbg37/bg27/bffdg23/dffffffffbffdg11/afdg",
  "26/eg26/dffffff5feg12/dfcdg10/9dff1ff7g143/3g29/77g31/7fff7ffff7g10/dg36/7g17/7fffff7f",
  "ffffff7g171/bg32/efffffffeg11/eg84/3g11/7f7fffffffffbffffd5f7ffffff7fb1g10/d7g44/dffdf",
  "ffff7fffff7f5g12/dffffffff7ffffdfff7ff7g48/7fffffff6fff7f7fdf7g76/7f7g21/5ffffff7g22/d",
  "fffff5fdg128/dg26/eg11/7g15/7fffffff6ffeff6ffffffffcdfffff5ffffdffffff5ffffffffeg47/cf",
  "fddg10/dfcg18/dffffdffffefffffff"]

/-- Packed bitset 6 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask6 : Nat := sunMask% [
  "g35/7g33/dfdg20/d5f5g42/bg15/bg11/7g25/3g140/7g23/7g23/d5g10/dg17/7fffffdfdfffffffff5g",
  "89/dg10/bg123/3g77/bg17/bg38/7g24/dg28/7g26/bg59/dffffdg24/bf9fffdg71/dffdg26/7ff5g122",
  "/bfdg21/bg23/5ffdg26/dfddffffdfffffd5ff1g197/7g11/7g19/d7g263/dg11/dg17/dfffffdg106/d5",
  "f7ffffff7g14/7g44/dffdg13/5g12/dffdfffff7f7ffdfff7ff7g334/dg49/7g12/7g14/d5fffff777fff",
  "ffffffdg10/dg45/dfffdg36/dffffffdfffff"]

/-- Packed bitset 7 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask7 : Nat := sunMask% [
  "ffffff03d7f00ff7c1g12/bffffaaf9def8fffffa19f74ffffff89dfdf9bfdfdg12/11dff055d544ff9d6f",
  "fdbdd9ffffff67f7g20/bfffffbbffef77ff7fe7ef6fffffff6bff7ffff7ffffefffffffff3ff7g15/7f77",
  "fffffff9bfff1dfffddg12/bfffdf9bfffb9dg16/9fff5fbbfff7g17/7ffff77b9ff7fffff7fffffffd5f5",
  "f7dff7ddg12/dfffddddffffd5f77ff7ff7ffffffffdff5ffdfdfffdffdfffffffddfffdddfdfdfff7ffd5",
  "f55ffffffff5fdf5f7f7d5g17/bffdffff5f77ffffd75g13/dfffdfdfff5fffffff5d5f5f5fdf5ffff7ff5",
  "b751ffffff77e7ffefffeg17/efabbfef37e77fa3af6fffffff3beg11/e7eg13/77f76f3ff77f3ff77ffff",
  "fff19f5fc57f7fdg12/9dfdefffffff35ff7f91fdfcffffff1fff5fb3f7fefdffccffffff91f7fcddf5ff3",
  "fff7f9ffdf9ffffff67f7fef7f7g14/ddffceffffff6df7ffd5fff6ffffff5dffdg10/7cfffffff57fff75",
  "7ffd67fffff67fff7ffffff2feff39ffff9g12/dffffdffbffb5fffff9ffff5g12/8ffff5ffefffffffff9",
  "fcff1dffff7bf9fff4ffffdffffff99fffb9bfffbg16/dbg13/7ff77ffffff39df5f91fffffdfff7g18/7d",
  "dfffffbf73ffffffefefffcffff8g17/8cfdffbcfcg15/cfdfffcffffdffeffdg12/dfdfffffffffdg11/8",
  "fddfd2fffeeg12/bffdccffffff2fe77fbfef6effffff8fcdff9ff5ffffffddffffffffcdfefffffffffdf",
  "f1fe75fffffffc5dffcdfffddg18/cdffeeffffffc5cf64fffffffdcf7ffdfffefdffdefffffffdcffe55f",
  "f447ddfff77ff77ffffffa9cffcg19/dfffcabfffe75dfffa7affeffffffafefffadfffdg12/71ffff75df",
  "fc3bffff65effdfffffff7d5fff7g17/dfdddfbffffffd77ff9dd75fffffff9ddfffffffffdffd5fffffff",
  "5fdf5fffffffbf7g15/7fdf7f7fff7g13/dfdeffdffeffffffff7ff7ffffffffdff7ffffdf7ffffe7fffff",
  "ffdfff7f7fd77fdfdeff5fd77g12/dfffdbg12/dffddfcffffacg20/ddfcffdg14/dffdfedffffefffdfff",
  "ffdg14/57ffd1g32/ddf5fffffffddddfd1f5f5fffff7ffffff7ff7f3f5d5d5ffffff77bfd1ffffff5fd5f",
  "dg18/dffdffffffff7fffffffddf5ffffff5g10/7fffffdffffff5ff5f55fd7f7ffd5ff7ff7ffffffff65c",
  "g22/dffdfedffeffdff7ff5df7fffffff6fcf7g11/dffffffffdfffffddffffddfff75ff5fffffff0ff5f8",
  "03f7d8g12/9dfdd9bbfffaffffff97fffdffffff09fddf91fffefdf7fcffffff11f5f855f5df7df5ff0ff7",
  "dg13/c7f7d4g12/dffdccffffffcdcfffedcdecffffff4dcdfffdfdfcfde7cfffffff55c7fc55d5fffddff",
  "fd5f555ffffff91cfff17ffcg13/bdfdcf9ddffff5cf7fffedeffffffff9fd5ff5fdffffefcfffffff19cf",
  "ff55fd4ff9fd7fdfff7fffffffc5e5fff7f7cg13/ddffdfcffdefc5e7ffd5fdffffffffcdefdff5f5fffdf",
  "7cffffffff7f7fff5f5fffdffefc7f5df"]

/-- Packed bitset 8 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask8 : Nat := sunMask% [
  "ffffff5ff7f45ffffdg17/eg26/dfffdffdfdg12/dfdffcg10/6ffffdg32/bg11/7g17/7g13/efffffffff",
  "bg140/7fffff7fdg27/7g18/5ffffdg19/dg15/5g13/7fff7f5g27/7g25/dg14/ddfdg14/bff1ffffffffe",
  "g65/e7g23/77g13/1ff7ff5ff7g14/bg11/7g17/3fff5ffff7g14/9g11/7fffff9g20/7g29/7g68/2feff3",
  "9ffff9g24/7g23/cffff5ffeg11/cffdffffffbf9fff5ffffdg11/b9ffffbg42/3fff7fdg29/7fdfffffbf",
  "fbg12/dg22/bg30/dg35/dg11/8fdffd3ffffeg17/eg24/bfddfffff5g16/cdg11/dff1fe7g206/7fffff7",
  "g13/d7g35/7g17/dg13/7g21/7g19/7g59/7fffff7g29/7g17/bg48/eg22/eg134/d7g32/7g28/7g12/dff",
  "dfdffffffffd5ff7ff7ffffffff7fdg105/dffffd5ff7fdg42/7g35/7ff5ffdg121/cfff3g17/bg32/dfff",
  "ffdffffefffffffffbfcg27/dff7fffff7g29/7g23/5fffff7g24/efcff5ff"]

/-- Packed bitset 9 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask9 : Nat := sunMask% [
  "ffffffcffffccffffdg17/eg14/dg11/dffffffdfdg12/dfdffcg15/dfdg42/7fff7fefef7fffffff7g23/",
  "7g21/7fffffffdffff1dffffdg46/5ffffff7g34/7fffffffdffff7fff7g14/dffffdfffffffff7g43/dff",
  "fffffff7ffdff5g11/dfdfff7d5g17/bg10/7ffffd7g18/dfffff5ffffffffd5f5g14/b751g12/eg31/eg1",
  "5/7g14/7g20/7ff7ff7ff77fffffff5ffffd5ff7fdg12/dffdffffffff7fff7g13/7fff5ffff7g17/7ffff",
  "ffff7fffffdffffdffffff6ff7fefff7g19/effffff6fffffdg11/7g23/5ffff7ffffff7fffff6ffff7g11",
  "4/dffffbdffffbg34/7fffffff7fdf5fdg10/7g18/7fffffffbf73g12/dg49/dfffdg47/cffdfd6ffffeg1",
  "5/dfcffffff7ff77fffef7fffffffffdg14/dg21/dff5ff77fffffffcffffddfffddg30/cfcf7fffffffff",
  "df7g12/effffffffcffeffffff7g128/5g23/dfdfffffffff7ffffddg10/ddg13/5fffffffffdf7fffffff",
  "ff7g79/7fffff7g29/7g12/dfffdbg12/dg11/eg21/dfcg17/dffffeg132/dff5g23/dg16/ddg32/dff5g1",
  "1/dg14/6g45/7fffffff7g41/7fff7fffffff5ff5f84ff7d8g12/dffdf9g24/7ffddffffffefff7fcfffff",
  "ffff5fefffffffff5g23/7dg13/dffdffffffffefefffeffdffffffff7fddfffffdfeffe7ffffffff5fc7f",
  "eg12/dff557g12/5g33/7ffffdg11/d7ffffdg14/dfdg15/dfff7fffffffcff5g20/dg11/eff7ffdffdg17",
  "/5g17/7g14/dff5df"]

/-- Packed bitset 10 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask10 : Nat := sunMask% [
  "ffffffcffff88ffff9g12/bffffaff9fffffffffafbffeffffff9fffffdffdfdg12/9fdffcg14/bffdffff",
  "ff6g23/bg11/7fff7fefefffffffff7fff7fffffffffefffffffffbg29/9ffff1dffffdg12/bg10/bg18/d",
  "fff5ffffff7g24/bg17/dfffffdff7g29/77g17/7ffffdg14/dffffdg12/dff5g11/dfffff7f7g17/bg15/",
  "dg34/ddg12/7fffb7f3fffffffff7g65/7g23/77ffff7ffffffff1ffffd5ff7fdg12/bg11/3fff7g13/3ff",
  "f5ffff7g26/7fffff9ffff9ffffffeffffeg23/eg17/eg30/dg142/b9ffffbg17/bg28/5fdg10/7g18/7ff",
  "fffffbffbg17/bg17/bffdffbg24/dg35/dg11/8ffffd2ffffeg17/eg30/dff5g16/edg11/dff1ff7g227/",
  "5g35/7fffffdfdg23/7fffffffffdfdfffffffff7g72/7ffffff7fffff7g29/7g41/ag24/eg22/eg135/5g",
  "40/ddffffffff5g23/dg14/5ff7ff7g52/dfffffffff7fff7g49/4ff5f90ffff9g12/bffffbfffffbfffff",
  "f9ffffdffffff3g14/7ffffffff9ffdfdfffffffff5ff0ff7g161/dg17/dg29/dg47/dfffff7ffdffdg17/",
  "5fffff7g26/dff5ff"]

/-- Packed bitset 11 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask11 : Nat := sunMask% [
  "ffffff47d7f44ff7fdg17/eg26/dfffdffdfdg12/dfdffc7ff777fffffffdfdfffffffff7f7g20/bg11/7g",
  "26/7g14/3ff7g15/7f7g117/5fffffff7fdg25/5f7g21/dfdg15/dfffdfdfdfdfffffff5f5fffffffff5ff",
  "f5f7f7f5g17/bfffffff5f7g21/dfffdfffff7fffffffdddfdf5fdf5fffffff5fff1fffffff7eg34/7f7g2",
  "8/e7g15/7f77ffff77g13/19f7ff57f7g14/9dfdffffffff75g16/bfffdfb3f7g14/91f7ffddfdff3fff7f",
  "9ffdfffffffff7f7fffff7g29/7g18/dg20/7fffff7ffdffffffff7g10/effffbdffff9g12/dg11/dg23/c",
  "ffffdg12/dffffddg11/cffffdffffff99fffb9bfffbg42/bfdfdf91fffffffff7g18/7dffffffbffbffff",
  "ffefefffcg49/dfffcfffffffeg15/dfdfffffffffdg11/8fdffd2ffffeg15/dfeg24/bfdg26/effffffff",
  "fdff1ff7ffffffffc5dffcdffffdg44/dg23/effe55ff5f7dg45/eg49/bg18/eg10/7f7g35/7g17/dg13/7",
  "fffffff5fdf7fffffffff7g15/7fff7f7g57/7fffff7g11/7f7fff7fffffff7fff7g17/bg12/dffdffffff",
  "ffdg21/dfcffdg14/dffdfeg15/dg14/57fff1g45/ddg12/7ffffff7ff7fff5d5d7ffffff77bff1ffffff5",
  "fd7g20/dg53/5ff5ff7ff7ffffffff7g11/77g84/dfffffffff77g10/dffffccffffcg12/dffdg37/eg18/",
  "dffddffffdg38/dffdffffffffddg18/dffffdfdfcffe7ffffffff55cffc55d5fffdffffd5f5f5ffffffff",
  "dg24/dg29/dfffffdg14/dfdfff5fff7fffff7fdg11/cfe7fff7f7g14/ddg10/d5f7g18/dff5g17/7f7fff",
  "5f5fffdffffc7f5ff"]

/-- Packed bitset 12 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask12 : Nat := sunMask% [
  "ffffffdffff8fffff8g12/bffffaffbfefffffffbfffeedffddf9fdddfdffdddg12/9fdg13/efdfbdfffff",
  "fff2ffff6g18/bffffefffffe7fff77efefeeafbf7f7fff7fffffe6ffeffeg29/7g114/5ff5fdfff5fdg22",
  "/7f7ff77fffffff5ffd5fffff5fdffddg13/dg11/7fff7f5ff5g17/7f7g21/777fff77ffffdg18/dg15/dd",
  "g11/57g16/6fffffeg17/efffff77g15/b7g16/e6g23/77ffff7ffffffff1ff5fdfff5fdg12/bffefbffff",
  "ff3ff77fbffeffffffff3ff75ffff7eg16/eg11/dff1ff6f9ffffffeffffefff6feg15/efeg12/cfeefcff",
  "efdg25/dfceg11/7ffdffffdffffff2ffff3fffff9g20/bff37fffff8ffffdffafffffffffcfeff5ffeg11",
  "/cfffffffffbfffff5ffffdg11/bfffdfbg17/bfff77b7ff777ffffffdfbfff3fd55fdff5g26/3ff5ffffb",
  "ffbg15/eg19/affbffbfffffbg18/cfeeg29/effdfbfffffffff8ffffcfffffeg15/efefffffe3ff7fffff",
  "fff9ffdffbfffffdfe4fcg14/ccg11/dff0ff6g116/bg23/bffffffff7ffffffffbfbfffffff7ffff77g19",
  "/bg11/7ff77f7ff7g11/5g35/77ffffdfdffff5ffff5fffff5ddfffff7fffffffffdg11/7g19/7fffff7g2",
  "2/67fffff7g10/7fffff7fffffe7fffff7g22/7ffffff7g33/efefffefafffffbg18/effefffffefefffff",
  "ffffeg137/5f9fffffbg17/bffffff7ffffbffddfd5fb5ff5ff5fffff7f5g12/dg14/5ff7fb7fbg15/dg31",
  "/7ffdcef6fee7f7fdf7g10/ef7ffffffffddg19/5ffffffeff5f1fffff1g12/bffffbffff73ffffffbffff",
  "dfff4dfbfff7g10/ef7ffffffbffdg11/4g125/ef4fff6f6g21/6f6fffff7ffecfdffe4fffff5ffffeff6f",
  "feff6ffffffffccg11/5fffff4f7ffffffdff5f7fff4f4g21/6e6fff7f7dffdffdfecdfffffffffe4c4ffe",
  "6f6g22/efdff5f5"]

/-- Packed bitset 13 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask13 : Nat := sunMask% [
  "g35/affbg13/eeg50/bfffffffff3g23/bg11/7fff7fefffefffffff7fff7fffffefffeg147/7ff7fffff7",
  "g26/7ff7g50/7fffff7ff7g17/7f7g21/7f7g57/7g17/7fffffeg17/effffff7g16/7g16/e6g23/77g13/3",
  "g23/bg11/3fff7g13/3fff7g22/eg14/bffeg17/eg34/eefeg60/6g34/77g31/eg11/eg15/7g44/7ff7ff7",
  "g10/bffffff7fffff7g26/7fffffffbg38/affbffbg24/efeeg29/effffbfffffffffag10/eg15/efeg32/",
  "eeg16/eg15/bffeg140/bffffffff7ffffffffbg14/77g19/bg11/7ff77g52/7g17/7fffff7fffffff7g70",
  "/6g17/7g11/eg70/efffffefeg24/effefffffeg11/eg137/7g53/7fffff7g29/7fffff7g56/6fff7f7fff",
  "7g60/3g17/bffff77g15/6ffffff7g10/ef7g147/efffff6f6g21/6f6fffff7ffeeg11/7ffffefffffeff6",
  "ffffffffeeg11/7fffff7g17/6f6g21/6e6fffff7fffffffffeg11/6ffffe6f6g22/efffffff"]

/-- Packed bitset 14 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask14 : Nat := sunMask% [
  "g11/afffffag12/bffffaffbfefffffffbfffeeffffffbg23/bg19/bfffffffff3g23/bg11/7fff7fefefe",
  "fafbf7f7fff7fffffefffeg156/7g29/77g53/7ffff7g17/7f7g81/7g17/7g46/b7g17/7g23/77ffff7fff",
  "fffff3ffffffff7g14/bffffbffffff3fff7g13/3fff7ffff7eg31/bffffbffffffeffffefffffeg17/eg1",
  "7/eg173/bfffffbg17/bffffff7ff77fffffffffbfffffff7ffff7g34/bffbg35/afffffbg24/eg47/ag10",
  "/eg17/eg33/7g16/eg15/bff7g227/7g35/77g11/7g18/7g21/7g25/7g22/eg29/e7fffff7g29/7g41/ag2",
  "4/eg158/7g32/7g11/7ff7ff7g38/7fffff7g54/ef6fef7f7fff7g49/eg10/3g17/bfffffbffffffbfffff",
  "fff7ffbfff7g12/7ffffffbg14/7g131/7g41/7g41/7fffff7g42/eg27/efeg29/efffffff"]

/-- Packed bitset 15 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask15 : Nat := sunMask% [
  "g11/bfffffag12/bffffaffbfefffffffbfffeeffffffbg43/bfffffffff3ffff6g29/e7fff77efefeefff",
  "fff7fff7fffffefffeffeg144/7ffffffff7g26/7ff7g50/7fffff7ff7g17/7f7g21/7f7g75/7g29/77g16",
  "/7g17/7g24/7g13/3g23/bffffbffffff3fff7ffffeffffffff3ff77ffff7eg16/eg14/3ff6ffffffffeff",
  "ffefffeg35/efeg201/7ff7ff7g17/7fffff7g34/bg38/affbffbfffffbg51/effffbfffffffffaffffeff",
  "fffeg15/efefffffeg27/eg16/eeg14/affeg263/77g11/7ffff7g55/7fffff7g22/67fffff7g22/efffff",
  "f7g63/efefffefefffffbg18/effefffffeg11/eg139/bfffffbg29/bffffff7g49/bg50/7fffeefeffeff",
  "7fff7g12/7g47/3g22/7g16/6ffffff7g10/ef7g285/eeg16/eg16/eeg24/efffffff"]

/-- Packed bitset 16 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask16 : Nat := sunMask% [
  "g35/eg26/dfdffffdfdg14/dg13/effffdffffffff2g23/bg11/7fff7g11/7f7fff7fffffffffeg147/dff",
  "5fffff5g29/77g10/d5fffffdffffdg14/dg17/dff5g17/7f7g27/7g40/ddg11/7g17/7g47/7g16/e7g23/",
  "77g13/1ffdfffffdg14/bg11/3fff7g13/3fff5g37/9g20/7g19/eg22/dg55/2g10/9g24/7g23/cffff5ff",
  "eg11/cg15/5ffffdg15/dg38/dfffff3ff7fffff5g26/7ff5ffffbg38/bg30/dg35/dfbfffffffff8g10/e",
  "g17/eg21/dg11/5g16/cdg11/dff1ff7g173/77g31/7ff77f7ff7g11/5g35/7g12/dffff7g13/7g47/7g46",
  "/7ffffff7fffff7g29/7g66/eg158/5g44/dffdfffff7g20/dg14/5ff7ff7g56/6fef7f7fdf7g60/5g39/5",
  "ffffff7g12/7fffffffffdg143/7g40/e7fffff7fffffff6ffeff6ffffffffcdg17/7f7ffffffdff5fffff",
  "5g29/7ffffffffdfeddg10/5ffffe7g24/efffffff"]

/-- Packed bitset 17 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask17 : Nat := sunMask% [
  "efffefffffffeg17/7ffff7ffffffcffffdg21/dfdg12/dfcfff5fd575ffffffefeg12/7bg19/3g11/3ff7",
  "bg10/77g10/7g14/3g11/bfbfbfaff7g113/dddfff7f7g33/7g12/5g10/5g17/5fffffdfdfffffffff5ff9",
  "f9ffdbfdfb1g33/7g25/dg12/dfddffffffffbfbfffdffff1g108/bfffdf3g23/bg11/7g41/bffffffffdf",
  "f3fff5fbffdffffffdffff7g35/7g12/dg28/7fffffff7ffffdffffff7ffffffafeffabffffag12/bffffb",
  "ffffffcfag21/8ffffcg12/df9fffdfffffbf9fffcffffd9f9fdfffff77bffffbg17/3g30/dg29/7ffffff",
  "fbffbdg16/bg17/bg11/bffffffdg11/dg23/dg11/dfffff9fddf9afdfb9affffag17/ag18/5g29/5fcdg1",
  "0/ddff1fe7g110/afag27/3g11/7fbfbg19/affff6g12/3fbfff7fffff7fefff6feff7ffefefffc7g34/87",
  "bfffffffffc7eg10/7g28/b7ffffadfffffffbfffff3g23/3ffffffffaffbffffffffeg12/df7g21/df7ff",
  "adffffbdf3dffdfbg11/ag24/cg11/cg11/cffdg14/dffdffdffdg14/df9dddffffbdfffffbg29/bg36/7f",
  "f7ffffd5f7ffffff7fbff1dfddfd7ff7f7g18/7g11/5g11/dfdg12/df5g12/5ff5fffff7f7ffdfff7ff7ff",
  "cfffef7fdg21/7g13/dfffffffff4fcf6g25/dfffffffdfffffcg117/cfcfcdffdffdg18/7ffff7ffffffc",
  "fcffdg10/dg10/dfcg12/5fcfff5fddffffcfdfdff5f5efedefffcf74g32/cffdffffff6fff6g10/df7g12",
  "/7fddfffffd75ffdf7feffdf5dfdfdfefcfffeg29/cg13/cfdfffffffdg19/eg11/dfdfcfffff"]

/-- Packed bitset 18 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask18 : Nat := sunMask% [
  "g35/7g33/dg22/d5f7g21/7bg19/bg11/7fffbg10/77g10/7g14/3g20/7g119/7g59/dg17/5fffffdg11/5",
  "g86/dffdffffffffbfbg123/3g35/7g41/bg11/bfffffbg92/7g26/afeg57/8g29/bf9g44/7g30/dg29/7g",
  "125/afdg26/eg18/7g29/dffdg10/ddff1g179/effffeg12/7fffff7fffff7fefffeg13/d7g95/dg100/ad",
  "g50/dg11/eg11/cffdg14/dffdffdffdg24/bg81/d5f7ffffff7ffff7ffffff7ff7g32/dg26/df7g12/5ff",
  "dfffff7f7ffdfff7ff7g334/cf7g43/6fff7g10/dg14/7fddffffff77ffffffeffdf7ffffffefcg93/cfff",
  "ff"]

/-- Packed bitset 19 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask19 : Nat := sunMask% [
  "g30/7ffff7g48/dfdfff5fd577g21/7g20/bg11/7fffbg37/7g20/7g119/7f7g75/dfffffdg11/5fffffff",
  "fbffff3g72/dfddffffffffbfbfffdffff3g114/3g23/bg11/7g41/bg11/3fff7fbg14/7g90/dffffff7ff",
  "ffffaffffag84/bfbfffeg101/7fffffffbffbg35/bg78/afdffbg23/ag48/7g14/dff1feg141/7g53/3ff",
  "fff7fffff7fffff6feg12/7g36/bg52/7g158/dg41/dffdg104/7ff7ffffd5f7ffffffffbff3ffffff7ff7",
  "g20/7g53/5ff5fffff7ffffdfff7ff7g248/7ffff7ffffffdg41/5fcfff5fdfffffdfdfdff5f7ffffffffc",
  "g75/7fdfffffff7fffdf7feg11/efeg33/dg57/dfcfffff"]

/-- Packed bitset 20 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask20 : Nat := sunMask% [
  "g35/7g33/dfdg14/dfffffd5f5g21/7g20/bg11/7g26/7g14/3g20/7g119/7g35/7g23/dg23/dfdfffffff",
  "ff5g13/7g33/7g40/ddg10/bffffffff3g114/3g23/bg11/7g41/bffffffffdff7fffffbg50/7g41/7g26/",
  "afeffbg30/dg23/8ffffdg24/bf9fffcg40/7g30/dg29/7fffffffbffbg35/bg78/afdff9g23/ag50/cdg1",
  "0/ddff1fe7g140/3g35/ag17/3fffff7fffff7fffff6feg11/d7g35/7g73/3g23/bg35/7g23/7g11/3g66/",
  "eg125/7ff7ffffd5f7ffffff7fbff1ffffff7ff7g20/7g40/5g12/5ffdfffff7f7ffdfff7ff7ffffffff7f",
  "dg21/7g61/dfffffdg233/cg60/df7g12/7fddfffffd75ffdf7ffffff5ffffffefeg33/dg23/dg35/cffff",
  "f"]

/-- Packed bitset 21 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask21 : Nat := sunMask% [
  "g30/7ffff7ffffffdg41/dfcfff5fd577g21/7g20/bg11/7g41/3g17/aff7g119/7f7g75/dfffffdg11/5f",
  "fffbfffbg79/ddffffffffbfbfffdffffbg114/3g77/bg11/bfffffbg112/7ffffffaffffeg72/dfbfffdf",
  "ffffbfbfffffffffbfbfffffff77g84/7g10/bg35/bg72/bffffbafdfbg24/ag48/7g13/dfff1g113/bfbg",
  "27/3g11/7g41/3fbfff7fffff7fefffeffff7ffffefffe7g34/eg60/dg46/eg53/eg51/dg41/dffdg67/bg",
  "44/d5f7g11/3ffffff7ff7g20/7g53/5ff5fffff7ffffdfff7ff7g218/efffeg25/7ffff7g48/7fffff7ff",
  "fffffeffffffff7efffffffcf7g33/eg39/7fdfffffff7fffffffeg11/efeg77/eg15/cfffff"]

/-- Packed bitset 22 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask22 : Nat := sunMask% [
  "g109/22g22/22bfefafbbbff2b3af22b3ff6ef7eff6ffef33bfbfffffff33f7bf33f3bf2fb3ffffffffa2f",
  "3fff3b3bf1d1fffffffff0d316f1f919f4e55ff8fdfef2e333f6e33effffffffd554f1d1f1f6c554f1df59",
  "f1d511f0c190g13/4c971f101fffffffff01316f5f11df02114f8f9befa2736f2233eff8115ff675ff111f",
  "5f44554f06ffff1f515f80994fffffff0019ff6091dg13/1f312f1f15bffa136faffbaf2ab32f2a33af6c5",
  "56ffc5d6f1f1f3f4d556f1ff5af197f3f48112fffffff68f5ff481f3f101fffffffff89b9ff1f11ff0f15f",
  "fffffff223fff2633ff44dffff557ff111fff45ffff4ff5fff15fff0215ffffffff1111ff4011g14/7f77f",
  "f7f33ff3f33ffbfbbff3f33ff7ff3bfffffffff77ff3f3fbf7f7fffbfffbfff73bf7f77g10/33ff7f77g21",
  "8/20g11/1f1bf9ff19f02f15fffffff22f3ff22f3bf50f15ff4f55f13ffff46f55ff0f59ff1fffff4f55ff",
  "fffff00ffff48f11f9f9fffffffff9ff9bf9fb9bf9b99ff9fd9bfbbbbbfbbbfbffffffffdfdffdddfffddd",
  "fffd9fdbf99dbbf9999bfffffffbbbbffd9fbbf455fffffffff65756f5ff5ff46554fefddefeeffef6677e",
  "fc4554ff6554f557f5fffffffc4f5dfd5555g13/445fff44555fe67fffffffffc5756ffff7ffcf75ffdffd",
  "eff6776fe677efe677effc756fd57g10/4f5eff5757ff4756g13/d5f5g110/011fffffffff4135af7f15ff",
  "2337ef8f9dafffffff3337bf0115cff555cff51f9fcfddcfffffff1955df01158fffffff0115fff337bf00",
  "bg21/06f15fafbbbf32b3ff22bbbff091fff6f55f55df5f44dd5ff0f5df31df5f01955fffffff0f91ffc19",
  "11f003fffffffff01f1af3ff1df0231cf9fb9af2237af223fafff3fcffc75df113f9ff475cf08f58f11f1f",
  "ff475cg13/54319f405fffffffff81ff6f1f5fdf06df6fffffff627f6f2a7fef00df4ff4ff4f515f5fccdf",
  "cf10ffcf115f5f00ffcfffffff005fff445f7f00g10/0531ff3f11ff0211ff8fd9ff3233ff2633ff0011ff",
  "f475fff1ffff645fff00f5ff1f51ff0011ffffffff0411ff62f3ff201g10/d7f6f3f119f22f14faf9daf22",
  "33ff2637af201f4ff4554ff11f1f66776f20f58fb9d9bf31311fffffff2011ff68191f8f9g15/9f9d9f8f9",
  "fcfaffbag13/afbbefffddcf9f9fffcfddcf8ffd8fdfffffcfddcfffffffcfddffcf99ffff5g10/1712fff",
  "51bffbd9fffffffffbffaff27baff0517ff4f57ff37f3ff4556fffffffffd13ff1512fffffffff51fff051",
  "3f333g10/33g10/777ffbffbff33f3ffbbbbff3333fff777ff337fff7777ff33ffffb373ffbbbbffffffff",
  "7777ff7333ff45g11/33f3f5f1f9fffffffcff9bf62333feabbbf41115ff4555fffffff44555fc0f59f535",
  "11f40111fffffff4c55ff71115"]

/-- Packed bitset 23 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask23 : Nat := sunMask% [
  "g109/22g22/22bfefafbbbff2b3af22b3ff6ef7eff6ffef33bfbfffffff33f7bf33f3bf2fb3ffffffffa2f",
  "3fff3b3bf1d1fffffffff0d316f1f919f4e55ff8fdfef2e333f6e33effffffffd554f1d1f1f6c554f1df59",
  "f1d511f0c190g13/4c971f101fffffffff01316f5f11df02114f8f9bef22736f2233eff8115ff675ff111f",
  "5f44554f06ffff1f515f80994fffffff0019ff6091dg13/1f312f1f15bffa136faffbaf2ab32f2a33af6c5",
  "56ffc5d6f1f1f3f4d556f1ff5af197f3f48112fffffff68f5ff481f3f101fffffffff89b9ff1f11ff0f15f",
  "fffffff223fff2633ff44dffff557ff111fff45ffff4ff5fff15fff0215ffffffff1111ff4011g14/7f77f",
  "f7f33ff3f33ffbfbbff3f33ff7ff3bfffffffff77ff3f3fbf7f7fffbfffbf7f73bf7f77g10/33ff7f77g21",
  "8/20g11/1f1bf1ff19f02f15fffffff22f3ff22f3bf50f15ff4f55f13ffff46f55ff0f59ff1fffff4f55ff",
  "fffff00ffff48f11f9f9fffffffff9ff9bf9fb9bf9b99ff9fd9bfbbbbbfbbbfbffffffffdfdffdddfffddd",
  "fffd9fdbf99dbbf9999bfffffffbbbbffd9fbbf455fffffffff65756f5ff5ff46554fefddefeeffef6677e",
  "f44554ff6554f557f5fffffff44f5df55555g13/445fff44555fe67fffffffffc5756ffff7ffcf75ffdffd",
  "eff6776fe677efe677effc756fd57g10/4f5eff5757ff4756g13/d5f5g110/011fffffffff4135af7f15ff",
  "2337ef8f9dafffffff3337bf0115cff555cff51f9fcfddcfffffff1955df01158fffffff0115fff337bf00",
  "bg21/06f15fafbbbf32b3ff22bbbff091fff6f55f55df5f44dd5ff0f5df31df5f01955fffffff0f91ffc19",
  "11f003fffffffff01f1af3ff1df0231cf9fb9af2237af223fafff3fcffc75df113f9ff475cf08f58f11f1f",
  "ff475cg13/54319f405fffffffff01ff6f1f5fdf06df6fffffff627f6f2a7fef00df4ff4ff4f515f5fccdf",
  "cf10ffcf115f5f00ffcfffffff005fff445f7f00g10/0531ff3f11ff0211ff8fd9ff3233ff2633ff0011ff",
  "f475fff1ffff645fff00f5ff1f51ff0011ffffffff0411ff62f3ff201g10/d7f6f3f119f22f14faf9daf22",
  "33ff2637af201f4ff4554ff11f1f66776f20f58fb9d9bf31311fffffff2011ff68191f8f9g15/9f9d9f8f9",
  "fcfaffbag13/afbbefffddcf9f9fffcfddcf8ffd8fdfffffcfddcfffffffcfddffcf99ffff5g10/1712fff",
  "51bffbd9fffffffffbffaff27baff0517ff4f57ff37f3ff4556fffffffffd13ff1512fffffffff51fff051",
  "3f333g10/33g10/777ffbffbff33f3ffbbbbff3333fff777ff337fff7777ff33ffffb373ffbbbbffffffff",
  "7777ff7333ff45g11/33f3f5f1f9fffffffcff9bf62333feabbbf41115ff4555fffffff44555f40f59f535",
  "11f40111fffffff4c55ff71115"]

/-- Packed bitset 24 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask24 : Nat := sunMask% [
  "g110/3g23/2ffefffffbff2ffaffef7fffef7fffffffff3g11/7f7bffff7bffff7g15/bffbffd7g10/d7d7",
  "fffffffff75g12/bfff7g16/dffffff7ffffdf59ffd751fff7fbg14/dffffff5g11/7f7fffffffff5f4fff",
  "ffefff7fefff7fffffdg17/dg13/5g15/5fffffdfdg16/dbffffffffbff7fffffbffbf7bffbfffffdd77ff",
  "fffffffdfbffd55fffff5fff97f3fff777g14/9dfbfff5g23/dg17/77ffffdg11/dg12/7ffff5fffff7g11",
  "/5fffffdg17/7g23/77fffff7g22/7fffffffbfff77bfff77g10/7g226/1g11/1fdbg26/afffff6f77ffff",
  "ffff3fffff6f5fff4fd9ff1fffffff77g14/eg19/dg10/ddffffdg28/ddffffddffffdfffffddg22/dffff",
  "f55g10/57d6ffffffff6754fffddeffeffefff77fff6f74ffffffff5ffdffffffff4f5dg21/dffffdfddff",
  "7g11/5fd7g10/7fffffdg11/7fffeffeffffffff5g13/5eff5ff7ff6ff6g14/dfdg111/55g10/17dbg17/b",
  "ffffffffb77fff9dg10/7ffbg20/7f7g10/7ffffbffbg26/6f77fffffbff2f7fffafffff2f7fffffffff7f",
  "ffff6ff7ff6f7fff3ff7fffff7g20/bg13/dbffffffffaffcffffdbffaffaffaffffffffeffffffffbff9f",
  "fefdcffffd8ffbfdfffeffeg14/efd9ff37g10/3ff6ffffffff6ff6g14/afffff6ff6ffffffff3fffffeff",
  "fff6ffeff37f7ff6ffefffffffff7ffffefffff5g12/7dfffffffff755ffffddfff7ffffff7ffff5d7g15/",
  "5fffffffdfffff7ffff77g10/dg10/55g22/eff4fffdffff777ffff77g15/7dfdff6776ff5f5cffdddg16/",
  "5ffffcdddg27/dfcfffffag17/efffffffffdfffffdfcfffff8g11/efffffffffdfffffddffff5g10/d7dg",
  "10/ddg12/effe7ffffcd77g14/cd76g15/776fffffffff5g10/bg11/3g11/7g11/3f7fffbfffffbf7fffff",
  "ffff3fffff7fffff7fffff7g29/5g31/dbffffffffafffff1df5g14/4f55ffff59ff3575ff6773ffffffff",
  "f5ffff9ddd"]

/-- Packed bitset 25 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask25 : Nat := sunMask% [
  "g110/3g23/2g17/ef7fffef7g23/7g27/bffffff7g23/77g16/7g23/7ffffff5dfffffffff7fbg21/5g11/",
  "7f7fffffffff7f7g15/7fffffdg47/7fffffdg19/bffffffffbffffffffbffffffffbffffffd77g26/97ff",
  "fff777g14/9dfbfff5g72/7ffff5g17/5fffffdg17/7g30/7g22/7g11/7fffff77g249/bfdbg32/ef77fff",
  "fffffbfffffefffffffdg11/7g15/eg71/dg11/dg29/75g10/77f6ffffffff7777fffddg10/77fffeffcff",
  "ffffff7ffdg10/5dg21/dffffffddg14/dfdg33/effeg22/5effffffffeffeg129/7g10/1fdbg17/bfffff",
  "fffb7ffff9g11/7ffbg20/7f7g10/7g37/7g22/7g18/7g17/7g34/dbg16/dbg29/dfffffcffffdg12/eg16",
  "/dg111/dg13/dfffffffff77fffffddg15/ddg16/5fffffffdg10/7g11/dg10/5g23/eg19/7g15/7ffdg10",
  "/5dffdg23/efddg29/efffffbg33/dfffffffcg21/dg11/5g10/d7dg27/eg23/cdf6g15/776g20/bg41/bg",
  "17/bg79/dg16/dg16/efffffffdffffdg23/ddf"]

/-- Packed bitset 26 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask26 : Nat := sunMask% [
  "g143/bg47/bg23/bg74/dfdg72/eg41/dg75/dg24/dg112/dg17/dg91/bg254/bffbg26/afffffeg11/bg7",
  "3/dg107/ddfffddg18/dg22/ddg21/dg58/effeg22/deg155/bg17/bffffffffbfffff9dg13/bg77/bffbf",
  "ffffafffffag23/eg67/dfffbg23/bg13/dfffffffffeg156/ddffffddg16/dg47/dg37/dfffdg47/dg17/",
  "dg35/dfdfffffbg41/cg21/dg49/effeg44/eg56/bfffffbfffffbg91/dg18/dg22/dg31/"]

/-- Packed bitset 27 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask27 : Nat := sunMask% [
  "g143/bg10/7g29/7fffff7bg23/bg45/7g23/7ffffff5fffd75ffff7g35/7f7fffffffff7g11/7fffff7ff",
  "fffdg31/5g15/7g24/dbffffffffbffffffffbg14/dd77g15/75fffff7fffdff3g20/bg79/7ffff5fffff7",
  "g11/5g23/7g30/7g35/7bfff7g11/7g238/bfdbg32/ef77ffffffffbfffffef5g18/7g14/eg19/dg51/dg1",
  "1/dg41/77dfffffffff777ffffdfeg14/ef74g20/6f5dg21/dg58/effeg22/5eff5fffff7g143/1fdbg17/",
  "bffffffffb7ffff9dg13/bg20/7g12/7g34/eg17/efffffef7g15/eff7ffff7ffffff7fffff7g52/dfffbg",
  "29/efffffffdfffffffffeg144/7g11/57ffffdg16/dd7g15/7g13/7ffff7g11/dg34/effffffdfffff7g2",
  "5/dff6776ffff5cfffdg22/eg72/dg29/dg22/d7g25/effefffffef7g15/cff6g15/7f6g160/dg16/dg16/",
  "efdg28/dffffffff"]

/-- Packed bitset 28 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask28 : Nat := sunMask% [
  "g110/bg23/affeg14/eg38/bg23/bg15/7g60/dg10/7g23/5g11/7f7fffffffff7f7g21/dg47/5g119/5g5",
  "9/dg35/5g23/7g65/77bfff77g237/3g11/3ffbg32/6f77ffffffffbg17/bfffffff7g81/dg17/dg30/5g1",
  "0/77g10/7777fffddg41/5g22/dg36/7g21/effeffffffffdg13/5fffffffffeffeg128/77g11/7fbg26/b",
  "fffff9dg13/bg33/7fffffffbg26/6ff7g14/afffff2f7g27/3g29/bg14/bffffffffbfffffffdffffffff",
  "fbffffffffeffffffffbffbg10/dfffbffffffffeg20/37g10/bffeg11/6g14/afffff6ff6ffffffffbg23",
  "/7ffefffffffff7g10/7g23/7ffffffddg16/dg24/dg10/7g11/dg10/57g22/effefffdg46/ddg17/7g71/",
  "dg35/dg11/7g11/7g28/efffffdd77g34/7efffffffff5g10/bg11/3g29/bfffffbf7g57/7g31/dfffffff",
  "ffefffff7dg24/5ffffdffff6g12/7ffffffff"]

/-- Packed bitset 29 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask29 : Nat := sunMask% [
  "g139/eg31/bfbg31/efffffffbfbg13/efbg15/cfffffefbbffeg17/dg12/dfdffdfffffffbg17/bg33/dg",
  "13/bfffffbdg10/bfffffffffdfffffdffdffffbg17/bg33/efffffeg11/efddffffffffdfdfffffffffdf",
  "fdg20/eg47/efbfffffbbg14/df9fffffffffcffdffffdfffffbg17/bg65/bfbg34/bg237/bffbg25/eaff",
  "fffdffdfffffffdbg76/dg29/dg17/dg20/bg20/eg23/efffffeffffffdfdcg20/cfddfdfdddg13/ccdg21",
  "/efffeg13/dg11/eeffffefffefffffffdg12/efdeg155/ag17/effffffffbbffffbbg11/bfbg21/bfffff",
  "ffffd9dfffffbfbg31/eg11/eabbfff9ddffffffffdfdfdffffffffeffffffdfdg13/cfdbg128/efffeg25",
  "/efffffffffeg43/eg200/bbfffbg11/dfffffffbg31/efffeg13/efbfffffffffdf9fffffffffefffeg21",
  "/dg22/bffeg20/bfffffefbfffffdfffffffffbg37/bg45/bfbfffbbffffbbg35/bg51/cffdffefffffeef",
  "fffedfddg19/ccfdffdfdddg13/dedffffffff"]

/-- Packed bitset 30 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask30 : Nat := sunMask% [
  "g173/bg39/bfbg39/bg34/dfdg10/bg65/bfffffbg35/bg17/bg54/dg23/dg70/bg36/dffffdg126/bg267",
  "/ag17/bg145/bg59/dg23/dg22/dg25/eg26/effffffffeg20/efdeg237/dg52/abffffbg23/eg158/eg35",
  "/eg244/bbg23/bg51/bg25/eg21/dg52/efffffffdg93/bfffffbbffffbbg35/bg54/dg39/efdffffdg17/",
  "dffffffff"]

/-- Packed bitset 31 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask31 : Nat := sunMask% [
  "g139/eg31/bfbg39/bg15/eg17/cfffffffbfffeg17/dg12/dfdg10/bg71/bdg10/bg23/bg17/bg33/eg17",
  "/effdffffffffdg11/dffdg70/bfffffbg17/bg41/bg102/bg267/ag16/dbg76/dg29/dg17/dg20/bg50/e",
  "g35/dg17/cg23/efffeg13/dg11/eeffffefffeg20/effeg298/dg21/eg154/eg29/efffffffffeg43/eg2",
  "00/bbg23/bg31/eg17/eg11/dg15/eg47/eg20/bfffffffbfffffdg47/bg45/bg177/"]

/-- Packed bitset 32 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask32 : Nat := sunMask% [
  "g173/bg31/efffffffbg15/eg17/dfffffffbfffeg30/dfdg10/bg71/bdg26/dfffffffbg17/bg33/effff",
  "feg11/efddffffffffdg11/dffdg68/efbg33/cg13/bg17/bg370/affffffffdfffffffdbg196/efffffff",
  "ffcg23/dfdfdfdg13/cfdg25/eg13/dg11/eeg29/effeg277/eg18/9g10/dg12/effffffdg15/cfdg431/d",
  "fffffffbg31/eg17/eg11/dg37/dg160/bbffffbg88/cffdffefffffefffffedg22/ccfdffdfdg15/dfdff",
  "ffffff"]

/-- Packed bitset 33 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask33 : Nat := sunMask% [
  "g139/eg31/bfbg39/bg15/efbg15/cfffffffbfffeg30/dfdg10/bg51/dg19/bg11/bfffffffffdg13/bg1",
  "7/bg149/bfffffbg17/bg144/bg237/bffbg26/ag16/dbg76/dg29/dg38/bg20/eg23/eg38/dg20/cg23/e",
  "fffeg13/dg11/eeffffefffeg20/efdeg155/eg79/dg54/abffffbfdffffffffdg12/eg154/eg29/efffff",
  "ffffeg244/bbg23/bg49/eg27/eg82/dg93/bg12/bg35/bg51/cffdffefffffeeffffeffdg20/cffdg31/"]

/-- Packed bitset 34 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask34 : Nat := sunMask% [
  "g135/bfffffbfbfffbfffffbg37/bfffbg17/bfbg40/7fffe7g22/c7dfffdf5fffd77ffff3g16/cg18/7f6",
  "g17/efff7fefff3fffff1dg18/6fffffffff5d5fffbfefffffffff5fffff9fdg17/effffffffa3fffffffa",
  "ffbb7fffffffffc556g11/bfff55fffff5efffff3g20/adfbg39/3g36/7ffff5fffff3g11/5g23/7g11/bf",
  "ffffbffffff7fffff7bg34/7bfff7g11/7g240/7g27/affbffafd5ffffffffbfffffeff5g14/eff7g14/ef",
  "fdg26/bg14/bfffffbg20/dfffffdfffffdffbg20/9ffbg14/77g10/edfffffdfefffffeffe7ffffe5f4g2",
  "0/6ffdff77f7g15/5ffffedfdg14/7f7eg17/eg10/7fffef7eg22/5eff5fffff7g17/dg125/77g10/33fff",
  "ffbfbffffffffb3fbff91fdg11/9fffdfdg15/3g11/5g34/6ffffffffbff3b7fffabfbff8f7g15/4df7fff",
  "fffff7df7ff7ff7fffffffffdffffddg29/bfffffbffffbffffffbg16/bfffffeg17/eg17/ebg125/77fff",
  "ffffffe7g16/e7ffffa77g15/67ffffeg11/67g11/7ffffag18/7f6g15/9fbg10/7g18/dfff7f6fffffcff",
  "fdfbfff3f3fffffffffdfffff9fbg27/9g23/bg17/dg29/dfffff9g18/77g20/bffaffeffbffaf7fffffff",
  "ffbfffffcf56g17/2g44/77g10/3f7fffbbffffb37g15/777fff7fffff777ffffbg11/7ffffbg37/dg15/d",
  "dg16/cfffffcfdg22/dffffddff"]

/-- Packed bitset 35 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask35 : Nat := sunMask% [
  "g191/bg23/bg45/7g28/dfffffdffffff7g35/7f7g21/7fefff7fffffdg31/5g15/5g25/effffffffaffff",
  "ffffaffff7fffffffffcf76g15/75ffffffefffff3g63/7g41/7fffff7g11/7g23/7g24/7fffff7g35/7bf",
  "ff7g11/7g268/afffffeg11/bfffffeff5g17/7g59/bg26/dfffffdfffffdffbg23/bg14/77g17/dfeffff",
  "feffffffffeff4g20/6g47/7g35/ef7eg23/eff5fffff7g143/77g19/bffffffffb7ffff9dfdg11/9g21/7",
  "g11/5g34/eg13/7fffffffffef7g15/eff7g11/7fffff7g86/eg17/eg144/7g11/7g24/7g15/7g17/77g53",
  "/dg31/dfff7f6fffffcfffffffff7f7g45/dg41/dg29/dg25/7g23/affefffffef7fffffffffbfffffcf56",
  "g17/2g160/dg15/ddg16/cg30/dffffffff"]

/-- Packed bitset 36 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask36 : Nat := sunMask% [
  "g141/bg71/bfbg44/eg23/dfdfffdfdg10/bg65/bfffffbdg34/bg17/bg19/eg17/afffbg10/dfdeg11/bf",
  "fffdfffffdg507/affffffffdffffffffbfffffeg107/dg164/eg58/deg281/bg14/9g17/cdg29/dg409/d",
  "g21/dg59/bg17/dg29/dfffffbg46/eg25/deg178/dg15/dg17/cfffffcfdg22/dffffffff"]

/-- Packed bitset 37 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask37 : Nat := sunMask% [
  "g135/bfffffbfffffbg43/bg21/bfbg44/e7g22/eg18/bg16/eg48/bfffff9dg46/dfffffbg19/efffffff",
  "fa3fffffffbfffbg10/dfdg12/bffff7ffffffeg26/ag42/7g41/7fffff7g11/7g23/7g11/bg18/7g36/bf",
  "ff7g11/7g240/7g27/bfffffbfddffffffffbffffffffdg17/7g86/dg161/7f7eg17/eg41/effffffff7g2",
  "63/eg41/eg14/7fffff7g249/77g10/7g40/7g17/77g11/7ffffbg20/7g65/bfffbf7g45/9g23/bg17/dg2",
  "9/dfffffbg18/77g26/efffffbg11/bg187/dg15/dg17/cfffffeg24/dffffffff"]

/-- Packed bitset 38 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask38 : Nat := sunMask% [
  "g135/bfffffffbg47/bg21/bfbg68/dfdfffdfdg10/bg65/bfffffbg30/dffffbg17/bg53/dg17/ddfffff",
  "dg70/bg41/dfffffbg47/bg55/bg284/affffffffdffffffffbfffffeg107/dg80/eg11/cg20/effdg21/d",
  "g84/deg237/dg43/bffffffffabffffbg17/eg440/dfffffbfffbg11/dfffffffbg27/dg23/bg17/dg29/d",
  "g46/bfffffeg17/bfffffffdeg74/bfffffbbffffbbg90/dg15/dg17/cfffffffdg22/dffffffff"]

/-- Packed bitset 39 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask39 : Nat := sunMask% [
  "g109/abg22/aabfefefffffffffefeabg15/bbbfbg13/bfffbg21/bfbg15/bbffbfbfffffffffdfffffbfb",
  "g21/bdg13/dg10/bg21/deg16/dfffffdeffefdfffffffffeffefffffcg10/ddg10/dg12/effeg129/9g17",
  "/9fffff9dg10/bfffffbg17/9g12/dffffdg17/9g29/bfffbfbbffffffffbfbg21/bfbfbg16/bbg16/bg22",
  "4/bag11/bffbffffdbg20/afffffeg10/9bg23/cg10/8fffffffffbf9g11/bfffffbffdff9ff9ffdfffffb",
  "g23/ddg16/bffbff9dg10/bffbfffffbffffdfffffffffefffffdffdffffffffefddffeg11/eg23/cffdg2",
  "0/cfdg10/eg22/cffdffdffdffffffefeeffffeeffeg22/deffffffffcffeg127/899g11/bfbfffbfffbbg",
  "17/bbfffa99g11/bfbg15/dfffafbfffffffff9f9fffffbfbg25/befbffffffffbbbffffabbfffag28/bg1",
  "7/bfbbffffffffc8g10/bbffbfbffdffcaffefdffdfffbffafeaffffffffefffffffd9ffbfffffffdffdff",
  "fffffffcffeg31/afffefbfffffafffeg13/efffffafffeg23/eg11/efffffffbg11/dg23/dffdffdfddg1",
  "6/dg35/dfffffffffdfddffffffffb9bg15/bf9fbfbbffffffdfffbbbg39/bfdbbfbdbfbg15/bbbfff9g21",
  "/efdfffeg17/afbfffffffffbf9fffffffffefffefffffffffdfefffffffefddg10/dg18/dffffdg13/eff",
  "efffffddg37/efffffffffddfffffffffbg11/bbg21/bbfffffbbbfffbbg54/bffcg13/bfbfffffbffffff",
  "fcffdffffffffeefbffef9g21/cffdffffdbbfce9fbg15/bbf"]

/-- Packed bitset 40 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask40 : Nat := sunMask% [
  "g133/bbbg13/effebg17/bfbg13/bfffbg21/bfbg15/bg21/bg38/dg62/dg41/dg15/eg129/9g24/dg34/9",
  "g12/dg22/9g33/bfbbffffffffbg25/bg18/bbg16/bg224/bbg11/bg35/eg10/dbg23/eg10/cfffffffffb",
  "g28/9g33/dg23/dg13/bg10/dfffffffffeg17/efddffeg35/cg23/cfdg10/eg25/dffdffdfffffffffeff",
  "fffeffeg22/dfffffffffcffeg127/ag15/bg26/bbffff9dg11/bfbg15/dfffeg19/bfbg25/bg11/bfbfff",
  "fafbfffag28/bg19/bbffffffffc9g10/bfffbg13/dffdfffbffafebffffffffefffffffdbffbfffffffdf",
  "fdfffffffffdg34/afffefffffffbg17/efffffffffeg35/eg19/dg26/dffdfddg16/dg35/dfffffffffdg",
  "12/dg30/dg47/dffffdg24/9g23/dg23/bg11/9g23/dg11/dg35/dg13/effffffffddg37/efffffffffdg1",
  "0/bg11/bbg22/bfffffbbbfffbbg57/cg13/bg15/cffdffffffffeefbffffdg21/cffdffffdbffce9g17/b",
  "ff"]

/-- Packed bitset 41 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask41 : Nat := sunMask% [
  "g139/efffffffffeg21/bfbg13/bg25/bfbg15/bg15/dfffffffbg22/dg13/dg10/bg51/dg41/dg205/bg1",
  "2/dg22/bg73/bg34/bg237/bg29/ag16/dbg23/eg10/efffffffffbg13/bg17/dg29/ddg16/bfffff9dg13",
  "/bg20/eg23/eg38/dg20/cg41/dg44/dg156/bg26/bbffffbg12/bfbg19/bfbfffffffffdfbfffffbfbg44",
  "/abg53/bbg128/ag29/efffffffffeg88/dg110/bbbg39/bffbbg23/bg197/eg32/bbg21/bbg12/bg87/cf",
  "fdffffffffeeg28/cffdffffffffdeg21/"]

/-- Packed bitset 42 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask42 : Nat := sunMask% [
  "g171/bfbg17/bg21/bfbg15/bg60/dg10/bg275/bfffffbg17/9g12/dffffdg17/bg47/bg23/bg36/bg237",
  "/bffbg26/ag17/bg23/eg121/bg40/ddg41/dg22/dg61/eg22/deffffffffeffeg141/bfbg26/bbffff99g",
  "11/bfbg21/bg11/9fffffbfbg44/abbfffbg48/bbg132/eg35/eg23/eg171/dg47/dg77/bg11/9g13/eg21",
  "/dg52/eg44/eg56/bfffffbbbfffbbg90/dfffffffffeg31/dffffdffffeg21/"]

/-- Packed bitset 43 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask43 : Nat := sunMask% [
  "g149/efffbg17/bfbg13/bfffbg21/bfbg15/bbffffbg17/bg22/dg13/dg33/eg16/dg11/dg18/dg22/dg1",
  "2/eg132/bg59/bg12/dg52/bg15/bfbg25/bg34/bg224/bbg11/bffffffffbg37/dbg23/cg10/cffffffff",
  "fbg62/dg23/dg13/bg26/dffdg11/dg38/dg23/dg41/dfffffffffeg11/eg35/eg127/abg41/bbffff9g12",
  "/bfbg19/afbfffffffffdfffffffbfbg44/abg53/bbffffffffc9g10/bbffbffffdffffffffdffdfffbg14",
  "/efffffffd9ffbfffffffdffdfffffffffdg34/afffffbg23/efffffffffeg35/eg19/dg29/dg65/dg218/",
  "dg29/dg18/effffffffdg49/dfffffffffbg11/bbg22/bg12/bg57/cg13/bfbfffffbfffffffcffdffffff",
  "ffeefbg26/cffdfffffbbfcebg17/bff"]

/-- Packed bitset 44 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask44 : Nat := sunMask% [
  "ffffff1ff5f00f17f0ff1ff19f9df88fbdfa0f97f9ffffff2f9ff44f75ff4f3ff04f55f45f55f43f37f31f",
  "d5f1ffffff0ff5f00f3ff0ffffff0ffcf0ff3cffff7d538facd88facf80f3c486fae6f0faf44cf7f4f0f2f",
  "524fff444f6cf4ff3d515f6c41g14/3d51ffffff8ff4f08f14f0ff15518ffcc88facd98f1f48afa67fff9d",
  "f7cf644f8f2f50efe766ff44f49f9dd99f4462ffffff8ff440cf4c44ffffff0ffff00ff440fffd51cffcc8",
  "8ffcc90ff4482ff76f0ffc45cff44f0fff504ff54ffffff49ff5f19fffc8ffffff0ff4410ff440ffffffff",
  "f5ffffd540ffdf51ffaffeffade8fff76effffffff8d44ffe54fffffffffc74fffcdfcff9551ffc540ffff",
  "fffff54fff8544ffffff2ff6ffafbeefff377g13/2f36ffafafefffffff6f667f2f2f7f7fffff6ff6ff3f3",
  "77f3ff66fffffff3ff77f3f377fffffff1ffff51f5444ff55519fccc8bfeeeaffffff3fef6fffccfc5f64f",
  "f3f6f505f454cffffff1f5551df5444ffffff1ff5531f4440ffffffcffcfccffcccfffdddcfffcceffeeef",
  "ffdddefffeffffcfcffffffcffffceffdcccffdfcdffddddffcccffffffdffdddeffeeeg114/bffdf9bfbd",
  "d9ff9d53ff9dd9bfbdd93ffd5f7fbf7f3f9d55ffffdfffbf51ffdd557ffdf5ffffff7fff55g14/9d51ffff",
  "ff0ffef0fff640ff5f59cffec88feee80f5f49afeeeg15/7f50cf57f45f57f51f57713f4644ffffff0ff64",
  "f0f5654ffffff0ff4f40f3454ff3555ffffffcfecdc8fbcdc2fa67f1fac54dff45fffffff4f7556ff64f53",
  "f377fffecdcffffff0ff4540f2454ffffff8ffff05f5f40ff5f518fffc88fefc80f5f48ffffffffef446f6",
  "f4fff6f50fffff44ffffc1f5f591f4f42ffffff0ffff0ff5f51g114/1ff5f53f1551ff1559bfbffb9fbdd9",
  "1f1559bfb77f9f9d555fff5f3f7f517f55555f5df5ffffff1f5551ffffff1ff5f1g12/6ff6g12/77efeeee",
  "efeefe6ff66e6fe76f6fef6f6fee6f7fef766fe7e67ff7f77ff7f77fefe6ffffffeffeee6fe666ffffff8f",
  "fff89fbfdbffbff9ffaec88ffec88fbef8afeeeg13/cfefdccfefcccfeefcffffffffeeccffffffafffc88",
  "ffecg115/4ff4f0ff5442fffd59af9dc88fbcc80f14482fb6ef0f9c445f744f0ffff94f554f4f54f41f155",
  "19f7640ffffff0ff4602f1660ffffff4ff4f7ffffffff15578fcccb9fbccb1ff55b2fb7ff0f9c474f664f4",
  "f6f574f45474f44f79f15531f46d3g12/0f0463ffffff4ff4f01ff7f1fff5d58ffcf88ffcc90ff45ffffff",
  "f2ffe664ff44f1fff5ffff5f44ff4f41ffff51ff440ffffff4ff4440ff458g12/9f9553ff95738f8eca8fa",
  "ccaff94caafafef4f8c4f4fe45f4faf5f4fcdf64fc4ff1f95571fc4f2ffffff9fff521f8442g129/ddfcff",
  "ccfdfefcfcffccfeffeefdffddfdffccfefefffffedcfcfecffdffdffdffddg10/ccfdffddf"]

/-- Packed bitset 45 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask45 : Nat := sunMask% [
  "ffffff1ff5f00f17f0ff1ff19f9df88fbdfa0f97f9ffffff2f9ff44f75ff4f3ff04f55f45f55f43f37f31f",
  "d5f1ffffff0ff5f00f3ff0ffffff0ffcf0ff3cffff7d538facd88facf80f3c486fae6f0faf444f7f4f0f2f",
  "524fff444f6cf4ff3d515f6c41g14/3d51ffffff8ff4f08f14f0ff15518ffcc88facd98f1f48afa67fff9d",
  "f7cf644f8f2f50efe766ff44f49f9dd99f4462ffffff8ff440cf4c44ffffff0ffff00ff440fffd51cffcc8",
  "8ffcc90ff4482ff76f0ffc454ff44f0fff504ff54ffffff49ff5f19fffc8ffffff0ff4410ff440ffffffff",
  "f5ffffd540ffdf51ffaffeffade8fff76effffffff8d44ffe54fffffffffc74fffcdfcff9551ffc540ffff",
  "fffff54fff8544ffffff2ff6ffafbeefff377g13/2f36ffafafefffffff6f667f2f2f7f7fffff6ff6ff3f3",
  "77f3ff66fffffff3ff77f3f377fffffff1ffff51f5444ff55519fccc8bfeeeaffffff3fef6fffccfc5f64f",
  "f3f6f505f454cffffff1f5551df5444ffffff1ff5531f4440ffffffcffcfccffcccfffdddcfffcceffeeef",
  "ffdddefffeffffcfcffffffcffffceffdcccffdfcdffddddffcccffffffdffdddeffeeeg114/bffdf9bfbd",
  "d9ff9d53ff9dd9bfbdd93ffd5f7fbf7f3f9d557fffdfffbf51ffdd557ffdf5ffffff7fff55g14/9d51ffff",
  "ff0ffef0fff640ff5f59cffec88feee80f5f49afeeeg15/7f50cf57f45f57f51f57713f4644ffffff0ff64",
  "f0f5654ffffff0ff4f40f3454ff3555ffffffcfecdc8fbcdc2fa67f1fac545ff45fffffff4f7556ff64f53",
  "f377fffecdcffffff0ff4540f2454ffffff0ffff05f5f40ff5f518fffc88fefc80f5f48ffffffffef446f6",
  "f4fff6f50fffff44ffffc1f5f591f4f42ffffff0ffff0ff5f51g114/1ff5f53f1551ff1559bfbffb9fbdd9",
  "1f15593fb77f1f9d555fff5f3f7f517f55555f5df5ffffff1f5551ffffff1ff5f1g12/6ff6g12/77efeeee",
  "efeefe6ff66e6fe76f6fef6f6fee6f7fef766fe7e67ff7f77ff7f77fefe6ffffffeffeee6fe666ffffff8f",
  "fff89fbfdbffbff9ffaec88ffec88fbef8afeeeg13/cfefdccfefcccfeefcffffffffeeccffffffafffc88",
  "ffecg115/4ff4f0ff5442fffd59af9dc88fbcc80f14482fb6ef0f9c445f744f0ffff94f554f4f54f41f155",
  "19f7640ffffff0ff4602f1660ffffff4ff4f7ffffffff15578fcccb9fbccb1ff55b2fb7ff0f9c474f664f4",
  "f6f574f45474f44f79f15531f46d3g12/0f0463ffffff4ff4f01ff7f1fff5d58ffcf88ffcc90ff45ffffff",
  "f2ffe664ff44f1fff5ffff5f44ff4f41ffff51ff440ffffff4ff4440ff458g12/1f9553ff95738f8eca8fa",
  "ccaff94caafafef4f8c4f4fe45f4faf5f4fcdf64fc4ff1f95571fc4f2ffffff9fff521f8442g129/ddfcff",
  "ccfdfefcfcffccfeffeefdffddfdffccfefefffffedcfcfecffdffdffdffddg10/ccfdffddf"]

/-- Packed bitset 46 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask46 : Nat := sunMask% [
  "g12/afbg15/bfffffafbfffffffffafbfffefffffffbg33/efffffffbfffffffff3ffff2ffbg11/affebff",
  "ffa3fbffa7fff7fefeffeefff7f7fff7fffffff7feff6g26/bff3ffffffeffef6g12/effefeffffffeffff",
  "efff7ffffffffefe6ffffffffefe7eg15/eeeg13/efeef7ffffff7ffffffff7g20/7fff7f7ff77g49/7ff7",
  "7ffff7g11/7fffff7f7ffffffffbffffffffbfff7g18/7g40/77fffbg12/6ffaffeg20/bff7ffbg17/bfbf",
  "ffffffffeff6g20/bff77fffb7ffffffff3fffffbff6g14/bfffebffffff3fff7fffeeffffefff3fff7fff",
  "e7eg16/eeg13/3fe6fbg11/efffefeffffffeffffefffeeeg15/efeg34/eg138/bbfbffbffffffffbfffbf",
  "fffb3fff7f7fff7g15/bf7g39/bff3g17/affffffeffefefffeeaefffebg24/eg29/effeeg13/2ff6f6aff",
  "6f6g15/efeeffffeffffffffeefffffeg11/7ffffeeg10/eeffffffff6ff6ffaffeffffffffeffffafffff",
  "bg17/ag14/effeffef7g13/6ffffeffffffffefffffffff2g10/3g117/7ffbg11/bg17/bff77fbfffff7ff",
  "f7f3fff7g31/3ff7g14/6g17/eg11/6fff6f7fffffefffffefff7fffffffefffef7ffff7g10/efffffffef",
  "ffef6ffff7ffffffaffffeg14/bfffbffefaafbefabg23/efefffefeefeffffffffeeg134/7ffffbfffff3",
  "ffffffffbffffffffb7fbffb7g11/7fffff7g11/7ffff7g26/bffbg24/effeg14/7ffffffffeefeffeffff",
  "ff7fffffffeffff7g27/eg11/6g17/efffffefffff67g16/6ffffff7ffff7fffff6g23/6g248/effefffff",
  "fffeffeeg16/eg10/efefefeeg24/efffffff"]

/-- Packed bitset 47 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask47 : Nat := sunMask% [
  "g14/bg15/bg17/afffffeg49/bfffffffff3ffff6ffbg14/eg12/7fff7fefeffeffff7f7fff7fffffff7fe",
  "ff6g29/7g114/7g35/7g53/7g28/7ffffffffbg31/7g41/7g107/7g13/3g23/bfffebffffff3fff7fffeef",
  "fffefff3fff7fffefeg16/eg14/3ffefbg11/efffeg13/eg21/efeg176/bg11/bg15/7g61/bg36/efag63/",
  "eeg13/affffefffff6g15/efeg38/eeg10/eeffffffff7fffffaffeffffffffeffffeg41/effeg15/7ffff",
  "effffffffefffffffff3g10/3g154/7fffffff7fff7f7g35/7g88/7g22/effffff7g26/bffffffeg32/efe",
  "fffffeeg10/eeg139/bfffff7g24/7g11/7fffff7g46/bg27/eg23/eeffffeffffff7g12/7g39/eg54/7g1",
  "0/eg272/effeg29/eg16/eg25/efffffff"]

/-- Packed bitset 48 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask48 : Nat := sunMask% [
  "g14/bg35/bg11/bg198/7g23/7g181/bg68/bg18/eg46/bg12/6g23/7g43/bg10/7g17/7ffff7g37/bg15/",
  "efeg11/efffeeeg194/bg47/bf7g39/bffbg17/eg15/eeag63/eeg22/6f6g15/efeg14/eeg22/eeg10/eeg",
  "11/6fffffeg37/ag14/effeg23/eg29/bg153/77g17/7g34/7g108/eg75/efffffeeg10/eeg287/eg12/7g",
  "40/eg29/efffffeg30/7ffff7fffff6g23/eg251/eg47/eg24/efffffff"]

/-- Packed bitset 49 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask49 : Nat := sunMask% [
  "g14/bg15/bg17/ag191/effefeg36/efefeg15/eg67/7g165/bg141/bffffbffffff3fff7g13/3fff7g37/",
  "7ffffbg15/effffffffeffffeg21/efeg204/7g21/7g76/efag63/eeg24/eg15/efeg14/eg23/eeg10/eef",
  "fffffff7ffeffeffeg37/ag17/eg18/7ffffeffffffffefffffffffbg10/bg132/bg23/bg15/7g31/3g53/",
  "7fffffeg17/efffff7ffff7g22/ef6ffff7g26/bg15/bg23/efffffffeeg10/eeg170/7g17/7g74/eg14/7",
  "ffffffffeg12/7g12/7g27/eg66/7g10/eg23/eg298/eg25/efffffff"]

/-- Packed bitset 50 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask50 : Nat := sunMask% [
  "g14/bg15/bfffffeg11/afbg53/bfffffffff3ffff6ffbg11/affebffffeffffff7fff7fefefffffffff7f",
  "ff7fffffff7feffeg29/7g11/7g33/7g23/7g37/7ffffff7ffffffff7g24/7f7ff77g49/7ffffffff7g17/",
  "7f7ffffffffbg12/7g59/7ffffbg12/6fffffeg23/7g35/6g23/7fffff7ffffffff3ffffffff7g14/bfffe",
  "bffffff3fff7ffffeffffffff3fff7ffff7eg16/eg14/3ff6fbg11/efffefeg11/efffeeeg15/efeg173/b",
  "ffbffbg17/bffff7f7fff7g17/7g39/bff3g17/affffffeffeffffffeaeg29/eg32/eeg13/affffffff7f6",
  "g15/efeg14/eg18/7ffffeeg10/eeg14/bg11/effffefffffbg35/eg18/7ffffeffffffffefffffffff3g1",
  "0/bg117/7g14/bg17/bff77fbg11/3g35/3ff7g48/6g36/7g22/effffff7g26/bffffffefbeffefeg24/ef",
  "efffffeeg10/eeg170/7g17/7g43/bg27/eg26/eg12/7g52/6g30/7g23/7g10/6g23/6g248/eg11/effeeg",
  "27/efeffffeg24/efffffff"]

/-- Packed bitset 51 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask51 : Nat := sunMask% [
  "g137/efffefffffefffffeg31/efffffbfffefbg17/bg34/dfffffffffe6ffff9dg10/3fffffe7ffff7fff",
  "ff9dffffe6g11/7ffffccg17/ddag15/dfbfffdfbfffffffffddg12/bg15/df9fffffafffffffffdfffffd",
  "f9g16/daffffffffaffeffeffbg14/dfdg24/eff9f53g20/8g18/eg23/6g41/7fffff6g11/7g23/7f7g28/",
  "7g17/73g17/3fff7f7fffffffff7g23/cdeg10/dcfffefefffdfdg23/dfffdddfffffffffdddfffffeffff",
  "fffffdfffffeg124/bfdbg16/dfffffffffbfffffbfddffffffffbf5ffffff5g17/7g17/dg16/d2fffffff",
  "ffedcffeefafffff9ffeg23/d7fdffffffffd7f1fff7f7fffffffff7ffffdffdg14/74f6g14/ecfefffcfc",
  "ffeefffffdfdg20/6fffff77g17/5fffffcg16/5f7ag14/effag16/dg24/eff5ffbff7ffbg14/dffbg122/",
  "15fbffffffffbffffffdfbfff7fbffb7fffffdfdffffffff7ff9ffddfdg14/77fbfffffffff5g34/efffff",
  "effffffffeg23/7ffeff7g11/7ffeff6g45/efffffefffffeffffeeg22/eg17/eeg17/eg125/47ffffffff",
  "fbdfffffcg10/bfffff9dg16/557fffffffff9fffff76g11/5ffffbeg30/dffffdfbg28/57fffdd7ffffff",
  "fffd73fffff3g15/cg29/cg36/dffff5g29/5fffffcg16/9553fffffffffedefffffffffcfaffafffffbg1",
  "1/bf5fffcfffffeffffff55fffe7fag154/dfffefdffffefffffefffffdg16/efdg28/dfffffdff"]

/-- Packed bitset 52 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask52 : Nat := sunMask% [
  "g278/7fffffeg17/eg12/7fffffeg139/efffffbg41/effbf7g40/eg23/7g41/7g17/7g25/7g28/7g17/7g",
  "18/3g15/7g23/efeg11/efffefeg242/bf7g60/eg15/efaffffffffeg38/bg123/7g22/7g20/ag41/effff",
  "fbg146/3g11/bg35/7ffbg33/7g91/7g63/effffeg23/eg17/eeg143/eg17/eg36/7g16/eg17/eg66/77g1",
  "6/77g21/eg29/eg41/7g35/eg17/7g48/7g16/77g172/eg28/eg39/"]

/-- Packed bitset 53 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask53 : Nat := sunMask% [
  "g266/dg17/eg35/deg41/dg11/ddg30/dfffffefffffffffdfffffdfdg17/eg17/bg14/dfdg24/eg45/eg2",
  "3/6g41/7fffffeg11/7g25/7g28/7g18/bg17/3g15/7g268/bfffffbfddffffffffbg44/dg41/bg26/dg14",
  "/bg20/dg125/7f7eg17/eg16/dg24/eff7g23/dg302/7g51/eg11/efffffeg22/eg17/eeg143/67g16/eg5",
  "3/eg11/7g41/dfbg47/bfffffbg15/eg29/dg41/dg29/dfffffdg18/77fffffffffeg11/cfaffefffffbg1",
  "1/bg11/efffffffdffffffag160/dffffeg11/dg16/eg30/dfffffdff"]

/-- Packed bitset 54 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask54 : Nat := sunMask% [
  "g278/7g36/7g151/bg44/bf7g40/eg65/7fffffeg11/7g25/7g28/7g17/73g17/3g15/7g274/bg11/bf7g6",
  "0/6g26/eg36/7f3g15/7g130/7g20/ag41/efffffbg323/7g69/eg40/eeg143/e7g16/eg53/eg17/eg37/b",
  "g28/77g16/77g21/eg124/bf77fffffffffeg16/afffffbg13/7fffffffffefffffff7g241/"]

/-- Packed bitset 55 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask55 : Nat := sunMask% [
  "g191/bg23/bg45/7g16/3g11/7fffff9dg22/ddg18/dg22/dg11/dg31/dg21/dfdg16/dbffffffffafffff",
  "fffbg14/dg26/eff9f53g20/8g42/7g41/7g17/7g23/7f7g28/7g36/3g15/7g238/bfdbg35/dffffffffbf",
  "fffffff5g35/dg16/dbg10/dg12/bg26/dg11/dffbg20/dg17/77f6g15/dfeffffffffeffffffdfdg20/6g",
  "24/5fffffdg19/bg17/ag41/eff5ffbg20/dg125/1ffbffffffffbg17/b7fffffdfdg11/9g68/eg38/7ffe",
  "ff7g11/7ffeg89/eg17/eg144/7g10/bdfffffdg16/ddg16/5g30/5g41/dg31/7fffff7g33/dg29/dg41/d",
  "g29/dfffffdg16/9fd3g10/dg12/affafffffbg11/bfffffcg12/d5g161/dfffffdg16/dg16/efdg28/dff",
  "fffdff"]

/-- Packed bitset 56 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask56 : Nat := sunMask% [
  "g14/bg15/bg17/bfbg45/bg187/efeg15/eg12/7fffffeg126/7g12/effffebg14/bffeg23/eg22/eg19/b",
  "ffeg26/bfbg15/bfbfffffffff7ff6g23/7g20/bf7f77ffffffbfffffbffffbffffff3fff7g13/3fff737f",
  "777g25/7ff7fbg21/efeg10/eefffefeg69/eg122/bfbg15/bffffbffffff7fffffbfbg11/bf7bffffff7g",
  "50/776g12/bffeeaffffffbg22/bff77ff7f77g20/3ff7eg22/efeg15/efeffffffffbfffffag23/eeg10/",
  "eeffffffff7ff7f6fffeg16/7ff7g12/bffffag14/effeg18/7ffffeg152/3f77ffffffbfffffbg17/bg13",
  "/7f737f777g25/3ff7f3g48/7g23/7fffff7g27/eg49/bg31/eeg10/eeffffffffbg134/e7g16/efffffff",
  "f7g17/7fffff7fff7ffffeg11/eg17/eg26/bffeefbg11/3fffffbffeg12/777fffff7g14/eg17/eg26/bf",
  "fefffffeeg25/3fff7ffff7ff7ff6g11/eg17/eg14/bff77fffffffbg17/bg17/7fff7fffffff7ff7g20/b",
  "g193/eeg24/efffffff"]

/-- Packed bitset 57 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask57 : Nat := sunMask% [
  "g14/bg15/bg17/bg235/efeg15/eg145/7g103/bg49/bg57/bfff7fffffffbfffffbffffbffffff3fff7g1",
  "3/3fff7g58/eg13/eg75/eg122/bfbg15/bffffbffffff7fffffbfbg11/bf7bg58/7eg15/efag29/bfffff",
  "f7g85/bg45/7g46/ag14/effeg18/7ffffeg162/bg23/bg15/7g31/3g53/7g29/7g27/eg49/bg31/eeg11/",
  "eg143/eg26/7g17/7g14/eg11/eg17/eg29/effbg11/3fffffbffeg12/77g39/eg29/efffffeg41/eg348/",
  "efffffff"]

/-- Packed bitset 58 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask58 : Nat := sunMask% [
  "g302/eg12/7g236/bg29/bg29/7g26/7g20/bffff7ffffffbfffffbg11/3fff7g13/3fff737ff7g26/7ff7",
  "g25/eg15/efeg210/bffffbffffff7fffffffbg11/bffbg59/6g24/bg22/bfff7ff7g23/3ff7g130/7g20/",
  "ag36/7ffffeg152/3g15/bg31/7fff7f77g26/3ff7g190/eg12/effffffffbg134/e7g49/7g20/eg17/eg2",
  "9/effbg11/7fffffbg15/77g39/eg26/bffeg32/3g26/eg17/eg14/bff77fffffffbg17/bg17/7fff7ffff",
  "fff7g251/"]

/-- Packed bitset 59 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask59 : Nat := sunMask% [
  "g14/bg15/bg17/bg47/bg187/efeg15/eg145/7g12/effffeg15/bg49/eg19/bg29/bg19/bfffffffff7g1",
  "72/eg198/bfbg15/bffffbffffff7fffffbfbg11/bffbg58/7g48/bg185/ag36/7ffffeg168/bg35/7g29/",
  "3g53/7g23/7fffff7g27/eg49/bg31/eeg11/eg143/e7g58/eg11/eg17/eg29/effbg11/3fffffbg15/77f",
  "fffff7g32/eg29/efffffeg41/eg11/eg32/bfff7g25/bg17/7fff7fffffff7g243/efffffff"]

/-- Packed bitset 60 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask60 : Nat := sunMask% [
  "g14/bg35/bg233/efeg15/eg145/7g18/bg87/eg46/bg36/7g54/7g17/7bfff7g29/7g23/efeg11/efffef",
  "eg69/eg124/bg20/bg14/bg11/bf7bg59/eg15/efag29/bg141/7g43/ag41/eg154/7g47/7g34/7g108/eg",
  "81/eg11/eeg143/eg17/eg53/eg17/eg29/eg36/77g39/eg29/eg36/7ffff7g54/7g47/7g251/efffffff"]

/-- Packed bitset 61 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask61 : Nat := sunMask% [
  "fffffffffdfcff9ff9g17/aff9ff9ffffffff9ffcffffffffbff9ffddfcfffffcfffffbfffffbfffffffff",
  "dffffbff9g11/effbg11/affafffffaff3ffaffef7fffef7fffffffff2f7fffff7eff6ffeff3f7bff6f7bg",
  "14/bffbfffffffff5f5g15/dddfffddfff1ffbfff7g16/3f55fff777ff77fdff9dd9ff7773fffffffff5g1",
  "9/5fff7d5g11/dfffdfffff55dfff77ffffd7g11/7fffffdg12/5g15/7fffffddg10/5ffffd7d3ffffffff",
  "bffffffdfbfff77g10/d77g26/97d3g15/5ffff9ddg15/bg23/37ffffag17/2g12/7ffff37fffff77g10/7",
  "ffffbg14/5ff57f4g17/affffffffef7g15/6f5fff55dcffffffff5f51ff7776fffffffff5ffffcdd9g11/",
  "effffdeg10/dcfffffefffffdg11/cg11/dfffffdfffffcfffffdg143/dffbffbg16/dfffffdfffff7fffd",
  "f75ffffffffbf5fffdff5fffff5g10/77g14/9ff9g16/d8g10/d8fffffaffdfd9ffeg19/d9ffdffcfffffd",
  "ffdff9g20/dg12/5f5fff7f6g15/ddeffffffffefffffed74g20/effdffffffffeffefffffffffdffffffd",
  "dg11/4ffdfd9g17/ag14/ef74ffffffff6f71fffff4fffffcffff59fffffbg14/dfdg118/5f5ff1fd9ffff",
  "ffffbffbfffddfff1d59ffb77fff9d75ffffffff7f51ffffffff7ff5ffffffff7f77fffffffff7g47/77ff",
  "ff7ffffff7g12/7fff7f7fff7f7fff7f7fffff7g29/cffffdbffffffffaff8ffffdbffbff8ffeg17/efddf",
  "fefdffffffcffffffffeffeg16/dg118/5fffff7g10/bdfffffdffff15ffffbfffffddg16/5g12/7ffff77",
  "g11/5g17/df7g14/effffffdfffffd5fffffffffdd77ffffffff6f57ff4d57fffff7fffdfffffff7g14/ed",
  "g11/5fffff7g17/ddffff7g24/dffff5fffff7g11/7g11/5fffffdg16/d7d7ffffffffefdefffffeffdffe",
  "ffefffffef7g11/5fffcdf6ffe7fffff557ffe7f6g14/dddg136/ddfffffdg16/dg10/efffffeddg10/dg1",
  "7/dfffffddf"]

/-- Packed bitset 62 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask62 : Nat := sunMask% [
  "fffffffffdfcff9ff9g17/aff9g11/bffeg23/eg21/dffffbffdg11/effbg20/efffffeffff7fffeg13/7f",
  "fffffeffeffeg26/bg12/df5g26/bffbfff7g23/7f7g27/dg19/dfff7g25/dfff77g17/7g34/7fffffdg11",
  "/dffffd7d7g17/bg15/dg47/5ffffbfdg76/7g23/7g19/dfff7fdg17/bg10/7g17/5ffff7g29/dfffffff9",
  "g11/effffdeg17/eg17/cg176/bffbg22/dg23/5g12/7g26/bffbg16/d8g17/affdff9g29/cg45/dfdfff7",
  "f6g17/eg14/edg22/eg11/eg12/dg19/cffdfd9g32/effcg17/efffffeg28/dg118/5g28/ddddfff77ffff",
  "dfdg10/5g34/7g79/7fffff7g41/eg23/bffbffag26/eg17/eg138/5fffff7g22/ddg10/ddg47/5g59/dg1",
  "2/7g40/dg11/5g65/7g23/5g275/dg16/eddg34/ddf"]

/-- Packed bitset 63 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask63 : Nat := sunMask% [
  "g137/eg16/7g17/7g18/bg23/bg27/dg13/bfff7g16/3f5ffff7ffff7fffff9dd9fffffbg33/7d7g21/5df",
  "fff7fffffdg18/dg12/dg15/7fffffdg18/dbffffffffbffffffffbg15/df7g26/9ff3g20/9dg83/7g17/7",
  "g23/7g30/7g35/7bg15/7g238/bffbg44/bf5ffffff5g35/dg16/dbg17/bfffffbg22/dfffdg11/dffbg20",
  "/dg18/7f6g15/dfeffffffffefffffef74g20/eg24/dfffffffdg14/dfdbg32/ef7eg23/effff5bfffffbg",
  "14/dg125/1fdbg21/dddffb7fffffd7dffffffff7f59g33/7g60/7g18/7g11/7g58/dfffffffffeg19/dff",
  "fefdg15/eg144/7g11/dfffffdfffffdg10/ddg16/5g30/dg41/dg30/5ffffd57fffffffffdg23/dg66/df",
  "fff5g29/5fffffdg16/d7d7g23/effefffffef7g11/dfffcff7fffffffffd5ffffffeg160/dg16/dg16/ef",
  "dg28/dfffffdff"]

/-- Packed bitset 64 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask64 : Nat := sunMask% [
  "g137/eg16/7g17/7g12/eg29/bg38/7ffffff7g23/7g29/7g23/7g23/77ffff77g52/7g34/bffffffffbg6",
  "8/bg41/77ffffeg17/3g36/7g22/7g31/7g17/7g60/eg11/efffffeg194/bffbg44/bf7g60/ag11/efffff",
  "affffffffeg20/bg57/7f6g17/effffffffefffffeg23/eg50/bg17/ag14/effeg23/eg152/7g23/7f7fff",
  "f77g15/7f7g34/7g48/7g111/eg23/eg17/eg155/bg41/7g103/77g111/7g29/7g23/7g48/7g219/eg39/"]

/-- Packed bitset 65 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask65 : Nat := sunMask% [
  "g152/ef7fffef7g11/7fffffffff7fffff3fffffff7g15/bg14/5g22/dffffffbg20/7f5ffffff7ff7ffdf",
  "fffffff7f7bg29/7fff7f7g21/dfdfff77fffff7g11/7g18/5g15/7fffffdg11/5g25/bg15/d77g26/97f3",
  "g20/9ddg39/bfffffeg17/3g18/7g17/7g23/7g30/7g17/7ffff7g13/bfff77g30/eg23/eg41/eg152/bff",
  "bg34/77ffffffffbf5g39/bffbg16/dg21/dg41/dg23/dg12/dfffffff6g15/dfeffffffffefffffef74g2",
  "0/effdg21/dffffffddg14/dfdbg32/ef7eg10/7g12/efffffbfffffbg16/dg118/5fdff3ffbg15/ddfffd",
  "dddfff77fff9dfdffffffff7f5fffffffff7ffdffffffff7f7g10/7g79/7g11/7g35/cffffdbg16/dbffff",
  "f8g22/dg24/eg135/5fffff7g17/dffffddg10/ddg35/7g11/dg17/dg23/dfffffddg21/7f5g16/dg22/ed",
  "g11/5g54/dffff5g17/7g11/5g22/d7dg18/efffffeffefffffeg18/df6g14/e7f6g14/dddg143/dg16/dg",
  "17/dg11/dg23/ddf"]

/-- Packed bitset 66 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask66 : Nat := sunMask% [
  "f645e7465466f64667g12/444ce6g12/444576ffffff775d7fffffff7f546646456644446e5f5577ffffff",
  "fcccfeffffff67e776ffffff63a2f263aa2663eff2ffffff73b22f63a222ffffff73bb3bffffff7ff33363",
  "f3226fe2fa77b3b76ff2a267b2f25111f373f3335f131751111353111f5f5dd7ffffff51f53f511133ffff",
  "ff51591fffffff715f13ffffff55555f7f33b75df1f37777f7f444f7f555f7ff46f7f4c4f6f644f6f46ff6",
  "fffffff4e4fff464f6fffffff77g10/444feff45f7fcecfef5ddf7fff4f6f444ff5111d35111335313137f",
  "3373ffffff737bf3ffffff55133f511933ffffff511d1bffffff7151f37f33b353555b5511177ffb335539",
  "f34004c3400fa6465ec6448022460f064c4fc6ffffff70402f400062ffffff51191bffffff604002420f22",
  "40494a5531175cf1224405f34301c3408022464646400102f2000f404cc2ffffff544f6fd11133ffffff51",
  "191bffffff60c802461122c0444a55113f7fff334408f2401ac340f02352132b41f0037210f74f58c3ffff",
  "ff58102f40182fffffff51191bffffff605003469523f151db55111f4cf0136410f36232e3601022421202",
  "4f554fea98af455cc6ffffff50102g26/0508262112251515b551117ccf98b44f4f6533fd7591f33531f13",
  "5f1f13733f3g19/773f73ffffff519f5bffffff715f935f9f33515f5f551f175dff33773ff351c0df50a0f",
  "f528ad250889b5f889651c8d2ffffff5084bf5884f6fffffff1999bffffff70c0925a81b252c0de5791975",
  "cf09a5490f35ff1d36f40226f42024f48024f4006ff68c2ffffff5f513fcfeaaaffffff5f5d1bffffff6f4",
  "0f2ff61226f626adfdfbfcff8fa4f40ff44cccf44c46657d75744c4f646c54644ccc6ffffff5fcf6f66e66",
  "6ffffff5fddffffffff64c44646f5f6ffcc4e55d5576cf4c6ffffffe88ffbf0fffaf20fffe8bffaefcffe6",
  "1fff2ffffff700fff622ff2ffffff7fbffbg12/620ff2606ffa771fff6efff2640ff27222e3f02022ceaa8",
  "ac4e6f6cba88f4068c2ffffff50202fd8afaaffffff557d5fffffff626222f221f240f84b7fff37cdf0024",
  "422f26bfaf3633af2f33bff632afa732ff6636af2ffffff7f2fff632afaffffff737bfbffffff636af6636",
  "bf2f7fefe773bf7effafaf73af2c814efffffff4a921b485c0e6a332f5c58ceffffffd8102f4830fafffff",
  "f59391bffffff69500fcf112aca504effffff4cf00a6c10fe4000c7c004224202026000025af006f26aeff",
  "fffffd888eff00026g18/62622266676662424a5511174cf202440ff25111df53113fdbfb9f51111f535f5",
  "f515ddffffffff1113ff1713fffffff513f1fffffff71515f53117f51515f7733bffdf99f5551ffe600cf7",
  "6102efffffffe888ee6021e6648cefffffffe002f77113g20/6420ee6092eeecade77911f6ef00e6600fec",
  "c88cbcf88afcaaa9ac9888acaa88eccc9caffffffd999bfeafaabffffffd9d99bffffffe8e8fafffffffcc",
  "ccfdddd9fccfccfffffff4402c3600ff2ff0202ffffffd319174048caffffff50006f464c66ffffff511ff",
  "bffffff60410262232251484a55111f5cf0124400f2d99dfbff193f531b7b511f33ffffff715df7ffffff5",
  "1193f531933fffffff1193bffffff715933ffffff515b7b551f775dfd775519f36420ff44646f46221ffff",
  "fff46212f4478cfffffff76222f5571ffffffff55391fffffff74f00f46212f44604f55311f6cf64f4620f",
  "f"]

/-- Packed bitset 67 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask67 : Nat := sunMask% [
  "f445e7445466f64667g12/444ce6g12/444576ffffff555d7fffffff7f546646456644446e5f5577ffffff",
  "fcccfeffffff67e776ffffff63a2f263a22663eff2ffffff73b22f63a222ffffff73bb3bffffff7ff33363",
  "f32263e2fa77b3376ff22267b2f25111f373f3335f131351111353111f5f5dd7ffffff51f13f511133ffff",
  "ff51191fffffff715f13ffffff55555f7f33375df1f37777f7f444f7f555f7ff46f7f444f6f644f6f46ff6",
  "fffffff464fff464f6fffffff77g10/444f6ff45f7fcecfef555f7fff4f6f444ff5111d35111335313137f",
  "3333ffffff737bf3ffffff51133f511133ffffff51191bffffff7151f37f333351515b5511177ff3335531",
  "f34000c3400f22465646400022420f06444fc6ffffff50002f400022ffffff51191bffffff604002420f22",
  "40414a5531175cf1224401f34101c3400022464646400102f2000f4048c2ffffff544f6f511133ffffff51",
  "191bffffff60400242112240404a55113f7fff334400f24012c340f02352132341f0035210f74f58c3ffff",
  "ff50102f40102fffffff51191bffffff605003421123f1515b55111f4cf0134410f36232e3401022421202",
  "4f554fca98af455cc6ffffff50102g26/0500242112251515b551117ccf98b44f4f6511fd3511f33531f13",
  "5f1f13733f37g18/733f33ffffff511f1bffffff715f135f1f33515f5f551f175dff33773ff35180df5080",
  "bf5282925080935f809651c8d2ffffff5080bf5080f2fffffff1999bffffff70c0925281b250c0da559197",
  "5cf0925490f35ff1d34f40224f42024f40024f4006ff68c2ffffff5f513fcfeaaaffffff5f591bffffff6f",
  "40f2ff61226f626adfdfbfcff8fa4f40ff44c4cf44c46657d75744c4f646c54644ccc6ffffff5fcf6f66e6",
  "66ffffff5fddffffffff64c44646f5f6ffc44e55d5574cf446ffffffe88ffbf0fff2f20fffe8bffaefcffe",
  "61fff2ffffff700fff622ff2ffffff7f3ffbg12/620ff2606ffa751ff76efff2640ff27222e3f02022caaa",
  "8a4466f6cba88f4068c2ffffff50202fd8afaaffffff557d5fffffff626222f221f240f04b77ff374df002",
  "4422f263faf3633af2f33bff632af2732ff6636af2ffffff7f2fff632af2ffffff733bfbffffff636af263",
  "2bf2f7fefe773bf76ffaf2f73af24810efffffff4a121b48100a6a332f5858caffffff58102f4830faffff",
  "ff59391bffffff69500f4f112a48504affffff4cf00a4c10fa4000c340002242020240000252f006f26aef",
  "ffffffd888aff00022g18/62622266676640424a5511174cf202440ff25111df51113fdbfb9f51111f531f",
  "1f5159dffffffff1113ff1313fffffff513f1fffffff71511f53113f51515f77333ffdf99f5511ff6600cf",
  "76102efffffffe888e66021e6648cefffffff6002f77113g20/6420e66012eeecade77111f6ef00e6600fe",
  "c888cbcf88afcaaa9ac9888acaa88ec8c9caffffffd999bfeabaabffffffd9999bffffffe8e8fafffffffc",
  "cccfdd999fccfccfffffff4002c3400ff2ff0202ffffff5311174048c2ffffff50002f444466ffffff511f",
  "fbffffff60410262232251404a55111f5cf0124400f2d999fbff193f531b33511f33ffffff5159f3ffffff",
  "51193f511933fffffff1193bffffff715933ffffff515b7b551f375dfd775519f34420ff44646f46221fff",
  "ffff46212f4478cfffffff76222f5531ffffffff55391fffffff74f00f46212f44604f55311f4cf20f4420",
  "ff"]

/-- Packed bitset 68 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask68 : Nat := sunMask% [
  "ff7feff77776g20/eg17/eg34/d4ffeffd5f7fffffffdfdfffffffff7e7fffffffff3g11/3g18/ag28/3f7",
  "fffffffff7f7fffffffff7f7fffdfff7f3ffbffffffff1ff93g11/7fffffffdg51/7fffff3f7fffffdddff",
  "f777f7fffffff7fff7fffffff5g11/dg36/57fffdfdffffddfffffff7f5f5ffff7ff7f37f33g10/7ffffff",
  "ff37ff3fffffffddg35/37fff755fff5f7f7ffff73f5fff3g109/bfff3f7ff77g10/73fffffff3g17/bg29",
  "/7fffff3g14/77fffffbff1fd3fbf7bbfffffff9ff9fffffffff7ff3g44/d7fffb57ffff57dfffffd7fdf7",
  "f7fffffffafffag19/dffeefffffffcg35/a9ffff9dffbfdfffffdfffbfcfffeg110/cfffffeg14/bfffff",
  "fffeffaffffffffcg35/d7ffffc7feffd7fffff7fafffffffffdf3ffffbbfffffffffdb3fffffffffde2g4",
  "5/dfffff7fafffffffffdfeffffffffdfdff6ff76g32/cffffeeg28/7ffffffeffefffffffdg11/aaffbg2",
  "5/3fffafffffffeeffffeag28/23ffff37ffff7fffffefff6f7fff6fa6fe7f667f7fffffff5g24/affffaa",
  "g34/4fdfbfffffffff7f7f5f7f3fffffff7g11/7g12/eg11/efffffeg28/7fffff7fffff7g19/deg16/ddf",
  "fffffffcfdeffffffffcg37/dfffafdfffffffffeffeefcg11/bffbg20/37g10/ddffffbg30/77fffbfffb",
  "f555d7fffffff7fff3ffddffff777g11/5g10/dg47/5fffff5ffff77g11/5g219/e4fe7f67ff6g21/dg46/",
  "7ffff74g10/efffef7f7f7fffdffffff7g11/7g10/dg52/dfffffdfffffff7ffffdfffcfffffeff7g20/dg",
  "11/eg41/ef7fffff7fffcff5ffeffff"]

/-- Packed bitset 69 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask69 : Nat := sunMask% [
  "g32/eg53/cfffffd5f7g43/7g71/7f7g111/dfdg39/dg41/dfdfffffdfffffff7f5f5fffffffffbffbg32/",
  "ddg41/dffffdfffffffffbfdg113/bfffbg79/3g21/bffffd3fbg27/bg49/bffffffffdffffffffdfff7ff",
  "fffffefffeg19/dg11/cg41/bdffffdfffffdfffbfcfffeg143/bg65/bfffffffffdfbffffbg24/bg51/7g",
  "22/dfdffefffeg74/eg10/dg11/abg88/7fffffefffef7fffefaffe7feeg35/ag40/4g15/7fdg48/eg66/d",
  "g27/dg11/eg41/afdg15/cg35/7g11/ddg46/5d5d7fffffff7fff3ffddg83/5fffff7g11/7g219/effffff",
  "fffeg73/7eg10/efffefff7f7g86/dg22/cg83/eg11/efffffeffff"]

/-- Packed bitset 70 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask70 : Nat := sunMask% [
  "g85/d4ffeffd5f7fffffffdfdg81/bg29/dfff7g37/dg51/7fffff7fffffffdfdg39/dg36/5ffffdfdffff",
  "ddfffffff7f5f7g219/bfffbg25/7g47/7fffff3g27/3g74/d7ffff5fffff57dfffffd7fdf7f7g43/cg35/",
  "afffff9fffbfdfffffdfffffcg114/cg41/eg35/dfffffcfffffdg18/df7g27/dg118/dg34/7ffffffeffe",
  "fffffffdg11/aeffbg25/7g47/27ffff3g11/efff6fffffffa6ff7g38/ag40/4fdfbfffffffff7f7fff7f3",
  "g44/eg66/dg27/dg11/eg37/dfffffdg15/cg48/dg35/77g10/55f7g11/7fffdg29/dg47/7fffff5ffff77",
  "g232/dg30/dg52/cg14/efff7f7g33/dg71/dfffcg29/dg11/eg41/efffffff7fffdfffffeffff"]

/-- Packed bitset 71 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask71 : Nat := sunMask% [
  "g86/cffeffd5f7fffffffdfdg33/7g71/7f7g111/dfdg39/dg41/dfdfffffdfffffff7f5f5g33/7g11/ddg",
  "40/7d5fff5fff7ffff77f5fff3g109/bfffbg25/7g53/3g14/7g12/3g79/bffffffffdfffffd7fdfff7g43",
  "/dg41/9fffbfdfffffdfffffcg223/dg30/eg64/dg94/effefffffffdg11/aag82/bg11/efffefffffffae",
  "ff7g38/ag40/4fffbfffffffff7fffdg48/eg66/dg27/dffeffffffffeg43/dg15/dg47/ddg46/5d5d7fff",
  "ffff7fff7ffddg83/5fffff7g11/7g219/ecg82/7cg10/efffef7f7f7fffdg82/dg13/7ffffffffcg29/dg",
  "11/eg41/eg11/cffdffeffff"]

/-- Packed bitset 72 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask72 : Nat := sunMask% [
  "ffffeg80/ddfffffd5f7g31/bg11/7g47/3f7fffffffff7f7fffffffff7f7g111/dfdg27/7g48/d7fffdfd",
  "ffffddfffffff7f5f7g219/bfff3g79/3g26/d3g13/9ffdg58/7fffbd7ffffdfdffffffffdf7f7g79/bbff",
  "ffbfffffdfffffdfffbfdg211/7fafffffffffdf7g81/7g64/dg34/7g17/dg11/afffbg73/2g17/efff6ff",
  "fffffafff7g13/dg24/bg40/4g13/7f7f7f7g113/deg16/ddffffffffdffeffffffffeg37/dfffffdg15/c",
  "g48/dg36/7g10/d5f7g15/dg77/7fffff5fffff7g11/5g315/efffef7f7g107/dfffcg29/dg53/eg11/eff",
  "fffeffff"]

/-- Packed bitset 73 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask73 : Nat := sunMask% [
  "g134/abffffeg11/bbg16/bbg15/bfbg23/bg17/3b7f9fbdbffffffffdg18/7g10/dbfffffffffdffd7fff",
  "fffff5g18/7f7ff65g10/77f7f5f5fefffffffdeg11/efffffeg22/5f5ffff5dfffdedfefffffffff5fff7",
  "g113/b45fffffffffe7ffffff17fffcfdg14/eefffff4g11/dbfffffffffeffdg22/1fffef7fff7d5fffff",
  "ffff7f7fff7f37bff99bfffddg16/11g10/99fbg14/113bf755g12/bfffffffff1bg10/73fbfff1fbff99f",
  "fffdg17/99g10/9ffbfffffffff5ffff9ffbffd1g11/5fffff3f3feg11/efffeffffdffffdg15/eg31/ddf",
  "fffffffdfdfffffffffdfddffeg114/dg19/dfffdf9fffdg17/dg11/dg13/dfffdfbfffdg13/dg10/5g10/",
  "77ffffff5g10/ddg27/dg12/5ffff757g16/dfffff7ffffeg16/7fffeffeddffddddfffffffffefffffe7g",
  "21/cf557f7f5ffffeffefffffffcf5fffffffff8cg10/27ffffffffaffcffefdg18/6g14/bg13/35ffbf57",
  "g10/efffffffff3f23g16/6f7ffffbffffcfdg10/bbffffbg22/efffff731fbf0f9g11/7fffff3f3g26/ef",
  "feffeg11/affffffbg27/3fbfbf7fffefffffffffbfffffffff89g10/bbfbbfaffdeffbffffddfdfffffff",
  "febg17/bffbfffffffdffdfff9fbfffdg22/72g10/ebfbff7f77fffffbeg13/eafffff2g22/6f777f7777f",
  "f7f7feg10/bff6fff7f575g15/5f75fffffdffdfddg15/75g24/5ff7f77ff5f5fffffffffdffdff7g115/9",
  "g17/dfefffddg16/bfffffbg11/9fbg21/dg11/ddg22/7g10/dddffffddg15/ddg30/7g16/5dffff7f7fbb",
  "g10/33bfbffff7bg20/bbffffb9g33/77g12/dfff7fbf3f475fffffffffefbg15/cfddffffffffeebffff7",
  "5g21/cfd5ffffdbff469g11/7fffffbff"]

/-- Packed bitset 74 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask74 : Nat := sunMask% [
  "g187/bg47/9ffdbg49/dffd7g33/5g15/7f7g53/dfffffffffdfdg11/5fff7g133/5g28/5g11/dg13/dg28",
  "/7fff7f5g15/7f77bfffffffffdg17/5g11/dfbg15/5g18/bg28/dfbg27/dg10/9ffbfffffffffdffff9ff",
  "fffddg17/7f3g75/ddffffffffdfdfffffffffdfddg165/dg11/dg13/dfffdfffffdg24/5g18/7g10/dg28",
  "/dg12/dg51/7g31/7g21/cfdfffff5fffffffefffffffdf5fffffffff8g29/dg18/6g14/bg13/35ffff57g",
  "20/3f2g19/7g22/bfffffbg30/5fff4fdg11/7fffff7f3g44/eg34/7fffff7fffeg19/8g20/dffffffffdf",
  "fdffffffffeg21/bfffffffdffdg75/bg31/77ff77fffff7g12/bffffff7f7f5g17/75g10/ddg16/5g24/7",
  "ffff7fff7f5g15/7g115/dg17/dg41/dfbg33/ddg40/dg16/ddg47/dfffff7f7g22/7g21/bffffffdg57/4",
  "f7g27/cffdffffffffefffffff7g21/cff5ffffffff6g22/"]

/-- Packed bitset 75 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask75 : Nat := sunMask% [
  "g134/bbffffeg11/bbg17/bg15/bfbg23/bg17/bbffbfbg10/dg29/dg10/dffdg33/eg16/dg12/eg17/eg3",
  "8/eg147/9ffffffdg21/cg11/dbg12/dg52/bfffffbbg34/bfbg34/bg333/dg23/df9fffdg17/dg11/dg19",
  "/bg47/dg10/ddg40/dg59/dfffdfdg41/dfffffdfffffffeg127/abg23/bg17/bbffffbg30/bfffafbg17/",
  "bfbg26/effeffeg11/ag44/efffffffffbfffffffffc9g10/bbfbbffffffffbffffddfdg27/bffbfffffff",
  "dffdfffffbg27/eg10/ebfbg11/beg13/eafffffag22/eg15/eg19/dg29/dfdg17/dg33/dfdfffffffffdg",
  "121/dg17/dfffffddg34/dg36/dg33/ddg22/ddg57/bbg11/bbg35/bg57/cg13/bg15/cffdffffffffeeg2",
  "8/cfddffffdbffcf9g17/bff"]

/-- Packed bitset 76 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask76 : Nat := sunMask% [
  "g134/ag52/bg44/bff9ffdbg49/dffdg34/dg15/dfdfffffffffdg41/dg13/dg11/dg117/bg11/efffffff",
  "dffffeg17/efffffcg11/dg10/effdg22/dfffeg32/bg53/bbg16/bg28/dg29/dg35/dg11/dg252/bg21/d",
  "g11/dg17/dfbfffdg24/dg18/dg10/ddg27/dg36/dg10/eg20/efffffffdfddfffffffffefffffeg25/dff",
  "ffdffffeffeg127/ag42/bfffffbg30/dfffefdg19/bg26/eg17/ag34/bg29/cg11/bffbbfaffdefffffff",
  "dffdffffffffeg21/bfffffffdffdfffffbg27/ag10/ebfbg11/beg13/eafffffag22/eg15/eg13/eg37/d",
  "dg16/dg35/dg12/dg118/dg17/dfeg39/dg23/dg11/ddg57/ddg47/dfffffffffbbg11/bg29/bfffffbg58",
  "/cg29/cffdffffffffeeffffffdg21/cffdffffdbffeeg21/"]

/-- Packed bitset 77 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask77 : Nat := sunMask% [
  "g134/bbg17/bg17/bg15/bfbg23/bg21/9ffdg50/dffdg34/dg71/dfffffdfffffdg11/dg137/9ffffdfdg",
  "15/efffffcg11/dbg12/dg52/bffff99bfffdg17/99g10/99fbg15/9g18/bg10/bg11/bfbffffffff99fff",
  "fdg17/99g10/9ffbfffffffffdfffffffbfffdg11/dfffffbfbg13/eg13/dg15/eg31/ddg20/dfddffeg13",
  "4/dfffff9g53/bg58/dg28/dg12/dfffffdg49/efffdfffdfdg41/dfffffdfffffffefffffffdg11/9g24/",
  "dffffdg33/bg19/dg21/bfag42/bbffffbg30/bfbfefbg19/bg26/effeg14/ag34/bfbfbfffffeffffffff",
  "fbfffffffffcg11/bffbg14/dffdffffffffeg21/bfffffffdffdfffffbg39/bfbg12/eg14/ag44/eg19/d",
  "fdg27/dfdg17/dg33/dfdfffffffffdg121/dg17/dffffffdg16/bfffffbg11/9fbg33/ddg33/ddg22/ddg",
  "47/dg22/bbfbg33/bg57/cg29/cffdffffffffeg29/cffdffffffffefbg17/bff"]

/-- Packed bitset 78 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask78 : Nat := sunMask% [
  "g14/57f7g30/d54f7fffffffffdfffffffff7ff7774755ffdd4f7e5f5577fffffffdcdg27/3affff3g11/7",
  "f77ff7ef7g22/77ff3f7fffff7fff7bffffff7fff7b7ff59fff3ffffff5fffd7ffffff7bffbf7fffdfffff",
  "ff7fff7g17/7ffffffff9ffd3ffffff5dff5f7ffff77ffff77ffffff575f7ffffffff57f7g13/dg11/7f7g",
  "16/7g10/5ffffffdffffdfdfff5ddf7fff5f7f555g14/7b37b3g12/73fff3fffffff7373fd31d7fffffff7",
  "ffd3bffffff71f7f37f37ff57555f55f5f77ffff7553df3f025ffffffffd67fffffffffeeag15/76677fc0",
  "2d7fffffff7f3dffffffff60f77f46bffff0fd7f55f57f7df5ff4425ff53f5fbffffff57f7fffffffff3f7",
  "bf53fdfbffffff77ff7fdffd3fffffff7ffd3fffffff73ff7b5ff5ffd3f57f5ff5ff7fffbfdffdff46fff3",
  "fffffffff7bbffffff76fff75fffd3ffffff7ef73fd4ff3g11/3bffffff6ff75f5ff7fff7ffdf55f71f6ff",
  "7df64fff36a3ff3ffffffdabffaffffffeabfff5dfff7ffffff7f3g28/afffb7a7fff597ffb5d3ff7ecfff",
  "f4dffff533ff7ffffff531f93ffffff73bfbg20/77f7fffffff7fbf7fffffff7fffd37fbfffdddfdf551f1",
  "f7dfff77fbff3dfd7ffffffffdfffdfffffff7fffbg13/7ff7bfdfdg11/dfbfffffff7fffdfffd7ff5fd7d",
  "fdfd7df7ff7bf7fdfffdff5f7ffffff6f57d7ffffffeffffffffdd7ffffff7f777fdg11/7f5f7fffffff6f",
  "f7f7g18/effdff5f57ff66efffffffffdfdfdg27/ef7fe6efffffffff7fdfffffffff6cff5746ffffffcfd",
  "effffff7dfff7fffffff8cffbfffffff65g11/effef5g11/77ffff66g14/bg13/25ffff17ffff7dffffeff",
  "f6f64ff3f277f7fffffffebf9bg13/8fddbfffffffe373ff8bfbfffffffff7f7ffffffff2f7f3f6f5fff4f",
  "d5bfffffffff7ffffb7f3fbfffbg19/3eff7f3fff3ffffffff2ffff32g11/7ffbfffffff3fff7f37ffff7f",
  "ffff7fff7g12/d9fdffffffffdbff9bffffffeeffbfddffdffffffffeg21/bffffffe9ffdffffdffdffddg",
  "14/cfdffc00df7ffffff4a1fd6fffffffaf7b6f2g11/eaffff04d3g19/62ff77e677ff7f677e551517fff7",
  "96440ff757d5ffffffffdfffdfffffff77ffff57fddffffffff77f7ff77d7fffffff7fff7fffffff7fff5f",
  "7ff7ff57f55f7777fffffdff777fffe64g21/e6efff76g11/eff7ff77f7g20/6ff5feedfffffffdfffdfdf",
  "6effdfffdfffddfdfbffffffcaff9affffffeaffbedcfddbg10/bffbffbg10/dbbffffffecfffbfffffffc",
  "fddfddfd9ffcfddfffffff5f57g10/57dg12/75ffddfffffffffefffdf5d7fffffff7f5g15/7f7fff5f4d5",
  "e5f57ffffffdf5f55f7d9bdffffffff579g15/79fdffffffff77bf3fdffdg11/d3fffffff75ff7fffffffd",
  "9dfffd59f7ffdffffd5dfff6435ffffffff4637g14/5cffdfffffff76f7bfd57dffffffff7f3f3ffffffff",
  "4ff5fcebdfff667ff77f5fffcffdf463dff"]

/-- Packed bitset 79 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask79 : Nat := sunMask% [
  "g48/d54g11/dg12/77fffffffdd4ffe5fd577fffffffdfdg33/7g11/7f7ffffeg25/7ff3f7fffff7g15/7b",
  "7ffddg82/ddfffffffff7g13/5fdf7g37/7g41/dfffffdfdfffffffff5f5g32/77g11/7f7g17/dfbg11/77",
  "f37ff5755ff55f5f77fffff553ff3f73g40/7f7fff33g29/bg10/7f77ffff7fffffffff3fdfbg24/57fdff",
  "ffffff77ffffdffdg24/7f5fffffd3f5ff5ff5ff7fffffdffdfffffff7g39/7g29/7fffff7fff7fffff5ff",
  "dfffffdff7fff7g44/bg44/bg12/efffff533ff7g43/77g26/7g12/55ff5f7dffffffbffbdfdg45/dg13/d",
  "g17/dfffdfdfffdfdg11/dfffdffdg29/dg28/dg12/7g23/dff5fd7ff66eg45/e6eg11/dg10/eff7746fff",
  "fffeffeffffff7dg11/beg28/7g11/7fffff76g28/37ffff37ffff7g11/77ffff27ff7g38/b7fff8bg22/e",
  "fff7fffffff4fdg11/7ffffbffffbfffbg43/3g15/bg11/7f3fffff7fffff7fff7g12/dffdg27/dg11/eg3",
  "7/dffdffdg15/cfdffd11df7g38/bffff17dg25/7f777ff7ff7fffddddffffffff73ff75g29/5ffdg16/7d",
  "g26/7ff7ff5ff5ff7f77ffffffff7f7g111/dffffbg24/dffdg29/dfbg24/dffddffffddfffffff5f5g27/",
  "5ffdg10/efffdf5dg10/dg15/7f7fff5f4fff5f57ffffffff7f77f7dffdg29/dg17/dg24/7fffffffdffff",
  "fdfff7fffffffdfffff64fdg26/5dg10/76f7ffd5fdg21/eff7fcefdfff6f7ff77f7fffcffdf46fdff"]

/-- Packed bitset 80 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask80 : Nat := sunMask% [
  "g134/ag52/bg24/bg20/7g55/dffdg34/5g11/7f7g55/5g11/dfdg11/5fff7g113/165fffffffff67g11/e",
  "g16/eeffff06g12/dfffffffffcg11/0fdg11/5fff677g15/7f7g11/7fffffdg29/dg17/5fff7f5g35/7g6",
  "5/7g17/7g286/dg13/dfffdfffffdg24/5g10/77g17/dg28/dg36/dffff77ffffeg41/effff6eg11/dg13/",
  "5ff7ffffffeffefffffffdg119/27g41/bffff8bg28/7f5fff4fdg11/7fffff7fbg26/eff7g14/efffffeg",
  "28/7fffff7g23/9g11/bfffbg13/dffdffffffffeg21/bfffffffdffdg26/efffff32g10/abffeg11/6g13",
  "/eaffff26g22/6fffff777ffff7ffeg13/63ff7f7g31/ddg14/7fdg24/dffff7fff7f5g15/77ffff64g23/",
  "eg16/efffff77g22/7ff5fffdg16/eg13/dg59/dg23/dg11/ddg10/7g11/7g28/efffffddg34/cdfeg10/d",
  "ffff7f7fbbg11/bg29/bg58/7fffff47g28/cffdffffffffefffff57dg21/cff5ffffdfff66g10/dg10/"]

/-- Packed bitset 81 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask81 : Nat := sunMask% [
  "g139/bg11/7fffff7ef7g23/7ff3g23/7bffff9g14/dg56/dg11/dffdg20/7f5g11/7f7g27/7g53/7fff7f",
  "5g15/bf7g15/bfffbfffffff7f7fffffd7g10/dfbfffffffdf7f7ffb7fff7d55g14/5bdf3f525g39/767ff",
  "f12d7fffffffff3dfffffffffdf77fffbg18/5ffffb5fff3f5fffffffff7f7g15/bfdfffffffff7g37/5ff",
  "f7f57g16/dg17/7g18/dg14/5g25/7dffff7fff7ffdg14/7fff7g109/37g10/3ffd3g31/77f7fffffffffb",
  "g13/d7g19/dffffffbff3g62/dg17/dfffffdg24/5g11/7f7g15/dg10/77g16/5g12/7f7g21/dffffd7fff",
  "7eg13/dg32/7eg11/dg10/dff57f7ffffffcfdefffffffdg119/377g12/dbg13/dfddfffffffff37fff9bg",
  "11/7g14/7fffffff5fddg10/7g57/7g27/7f7g41/bffdbg13/dffdg38/dg14/dg14/dfffff33g14/7g26/b",
  "ffff37g26/7ff77ffff77g15/73ff7f7dg30/dfffffffff77ffffffdg33/7f5g11/dffff7ffff74g46/77g",
  "25/5fffdfffffffdg54/bg13/bg13/dfffffffffdg11/dfddffffffffdfdg10/77g11/7dg17/dfffffffff",
  "efffff5d7fffffffff5g17/7fffff4d5eg14/55f7f9bdfffffffff7g17/9g12/bffffffdg21/dg11/9dg10",
  "/dfffff5dffff57g28/dffdffffffff7f7fff57dg21/dff5ffffdfff77g10/dfffffffdff"]

/-- Packed bitset 82 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask82 : Nat := sunMask% [
  "g158/eg28/bg24/bffffdfff7g105/df7g25/dg48/dffffdfdg11/5f7f777g111/77g46/57dg21/dg11/7g",
  "11/df5fffffffff7fdg29/dg17/dg11/dg17/5fff3f5g12/bg12/3g37/efffffcg15/bfffffffff7fffff7",
  "g21/efff3g85/dg11/dg120/dg59/dg17/dfffffdg24/df7g27/dg28/dg12/7g23/dg10/eg46/6eg22/cff",
  "dff7ffffffeffefffffffdfff7fffffff8cffbg25/dg17/66g14/bg13/35ffff57g10/efff6ff7ff3f27ff",
  "7g38/bffffcbg22/ef7f7fff5fff4fdfbfffffffff7fffff7f3g44/effff7g29/7fffff7g53/dg11/eg21/",
  "bfffffffdg29/efffff51dg40/bffff57g26/7f777fffff7g12/9ff73ff7fffdg29/dg16/7dg24/5ffff7f",
  "ffff5g16/7g116/bg57/dfbg33/ddfffffffffdg30/dg16/5dg28/7fffff4ffeg14/77f7g33/dg17/dg57/",
  "4fdg27/dg11/efffff5fdg21/cff5ffffdfff6g11/dfffff6ffff"]

/-- Packed bitset 83 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask83 : Nat := sunMask% [
  "g62/ddg11/cfffffffffdf4feffd5f7fffffffdfcg22/e6feg19/bfeg19/bg10/77fbf77g10/7f7fffffff",
  "ff7f3fdfff7fbffbbfffffff1ffdg11/dg38/dffd7g17/7fffff7f7fff7fffdf7g13/7f7g53/dffff5dfff",
  "dfdffffddfffff5f7f7f7g131/5g22/ddg30/dg15/75dg10/7fffbfdf3g13/2276affffffffccfffffffff",
  "eeg17/ddfffffffffcfcefff153ff1fcfaf55fffffffb7f6fcf7fffef3ffffbbfffffffffddbffffffffdf",
  "dfffffffff9cg16/9fbbfffffffffc7fff9f3ffff5ffffd5dfffffd7fff4f3g10/bbg10/eg22/cg29/ddff",
  "bbffffffdffffffdffdff9bfdg134/dfffffffffcfdg27/9fbg11/dfffdfbfffffffffdfdfffffdg10/df7",
  "g27/dg28/ddg11/dfffffdg29/eg16/effeg20/cg28/cfccff7f5fffffefefffffffcf4f7fffffff8fffbg",
  "25/dg11/bdg20/bg13/35ffbf1fffbffdffffefff6fffffbfafff3g13/5f7g21/aacg31/7ffb5fbf4fcfbf",
  "ffff7fff4f6f7f6f3g44/eg30/efff7fffff7fffff7fffffffefffffffff9g20/cefffffffdffcffffffff",
  "ag21/bfffffffdffcfffffbbg19/cg48/dg31/77ff777ffff7ffff55f7ffff9g10/dg16/375g10/ddfffff",
  "fffbfdg30/7ffbb77ffbf5ffff77g11/dg113/dfbffffbfffffffffacg10/cg12/dg16/ddbbg28/dffffcc",
  "g40/dg42/77ffff7g16/cfefff6f7fffffbg14/3f7bfffffffffdg10/bdg46/7ff7fffff7fffdf7fcfeg27",
  "/dffcffffffffeg29/dff5fffffbff6fefff7f7fffffffff6feff"]

/-- Packed bitset 84 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask84 : Nat := sunMask% [
  "g85/dffffffd5f7g33/7g59/7g11/7g11/7g113/dg15/7f7g58/5ffffdfdffffddfffffff7f7f7g223/7g1",
  "3/7ff7g62/7ffffff7g20/7g16/dg57/dffffff7ffffdddg10/5f7g97/dfffffdg223/df7g181/7f7g15/d",
  "f5fffffffffeg77/77ffff7g11/efff6fffffffefff7g13/5f7g21/eg41/4fffffffff7fff5f7f7f7f7g13",
  "0/dg11/effffffffeg59/cg48/dg35/77g10/55f7g15/dg17/75g22/dg35/7fffff5ffff77g11/dg319/ef",
  "ff7g24/7g22/dg59/dfffcg83/eg17/effff"]

/-- Packed bitset 85 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask85 : Nat := sunMask% [
  "g62/ddg11/cfffffffffdf4feffd5f7fffffffffeg47/eg19/bg13/bg27/bg19/9ffdg11/dg38/dffd7g33",
  "/df7g13/7f7g53/dffff5dfffdfdfffffdfffffff7f7g133/5g22/ddg30/dg15/75g11/7fffbg17/3f77g5",
  "7/37fffffffff77fffffffbg12/7g26/dg11/bg17/9ffbfffffffffdffff9ffffff5fffff5fffffff7fff7",
  "f3g45/cg29/ddg10/dfffffffffdffdg228/7g27/dg28/dg12/dfffffdg29/eg69/cfcfffff5fffffefeff",
  "fffffdf7f7fffffff8g29/dg12/dg20/bg13/75ffff1fffbffdg14/bfafff7g38/bg32/7ffb5fff4fdg11/",
  "7f6f7f7f3g44/eg30/efff7fffff7fffff7fffffffefffffffff9g29/dffdffffffffeg21/bfffffffdffd",
  "g75/dg31/77ff77fffff7ffff55f7g15/dg17/75g10/ddg10/dg35/7fffff5g131/dg17/dg10/cg12/dg16",
  "/ddfbg28/dg112/cfefff6g24/7g10/dg11/dg63/cg29/dffdffffffffeg29/dff5ffffffffefeg15/efef",
  "f"]

/-- Packed bitset 86 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask86 : Nat := sunMask% [
  "g85/dfffeffd5f7g91/bg47/9ffdg11/dg76/df7g13/7f7g58/5ffffdfdfffffdfffff5f7f7f7g219/bg17",
  "/3f77bg57/7fffffffff7ffffffffbg12/7g15/dg23/dg34/dffffff7fffff5fffffff7fff7f3g45/dg41/",
  "dfffffffffdffdg147/eg61/dg16/df7g27/dg47/dg99/efffff7f5fffffffefffffffdf5f7fffffffag77",
  "/37ffff3g15/7fffffbfafff7g15/7g21/eadg35/5fff4fdfbfffffffff7f7f7f7f3g44/eg64/9g20/dfff",
  "fffffdffdffffffffeg59/eg48/dg31/77ff77g10/55f7ffff9g10/dg17/75g10/ddg10/dg30/7ffff7fff",
  "ff5g149/dg10/eg61/dffffddg40/dg65/dfefff7g24/7g10/dg11/dg49/7fffff7fffff7fcg29/dffdfff",
  "fffffeg32/7ffffffffefffffff7fffffffffeffff"]

/-- Packed bitset 87 in the quad geo2r06pos x certificate. -/
noncomputable def certificateQuadGeo2R06PosXMask87 : Nat := sunMask% [
  "g85/dfdfeffd5f7g139/dg83/7fff7fffdg15/7f7g58/7dfffdfdfffffdfffffff7f7f7g237/77ffeg67/7",
  "7g20/7g74/dffffff7ffffd5g11/7f7g45/dg41/dg241/7g75/dg49/eg49/efffffff5fffffffeffffffff",
  "f7fffffffffeg77/77ffff7g23/efff7g15/7g21/eg33/7fff5fff4fffffffff7fff7f6f7f7f7g79/7ffff",
  "f7fffff7g17/dg150/dg31/77fff7g10/d5f7g15/dg16/77g23/dg35/7fffff5g312/77g27/7g22/7g24/d",
  "g46/7g16/cg41/eg41/eg17/effff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R06PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R06PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R06PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R06PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R06PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R06PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R06PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R06PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R06PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R06PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R06PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R06PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R06PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R06PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R06PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R06PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R06PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R06PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R06PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R06PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R06PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R06PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R06PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R06PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R06PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R06PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R06PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R06PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R06PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R06PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R06PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R06PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R06PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R06PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R06PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R06PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R06PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R06PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R06PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R06PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R06PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R06PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R06PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R06PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R06PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R06PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R06PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R06PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R06PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R06PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R06PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R06PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R06PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R06PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R06PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R06PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R06PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R06PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R06PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R06PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R06PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R06PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R06PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R06PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R06PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R06PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R06PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo2R06PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo2R06PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo2R06PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo2R06PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo2R06PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo2R06PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo2R06PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo2R06PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo2R06PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo2R06PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo2R06PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo2R06PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo2R06PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo2R06PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo2R06PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo2R06PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo2R06PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo2R06PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo2R06PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo2R06PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo2R06PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [24996, 23971, 77903, 22248, 23966, 6885, 6908, 76857, 25161, 188255, 168393, 44215, 31200,
    7025, 31302, 6926, 28463, 40500, 17131, 78308, 167735, 85839, 59278, 33994, 135889, 31914,
    64055, 173949, 22355, 59398, 45094, 25558, 45174, 25718, 44492, 225615, 59575, 81366, 78580,
    179185, 183704, 157032, 78567, 22776, 170039, 513, 210791, 203020, 140296, 97850, 44598,
    154588, 168942, 65848, 164046, 134223, 189095, 136283, 34071, 87642, 77922, 164050, 115118,
    31925, 106608, 141818, 45134, 19588, 38566, 31341, 31494, 66287, 71054, 17575, 31987, 41238,
    114283, 120878, 137773, 60148, 34397, 38707, 25903, 87665, 180201, 167745, 8419, 60254,
    174490, 7982, 108589, 34433, 22901, 187385, 164169, 41072, 128761, 206409, 17678, 188292,
    25610, 200856, 65025, 857, 120687, 31848, 87418, 90711, 194045, 118245, 25736, 147522, 73064,
    188806, 113869, 24212, 146827, 195485, 19175, 149344, 163741, 85853, 19655, 79894, 200881,
    129519, 1467, 164314, 168018, 212344, 19669, 19017, 155389, 91993, 102216, 77059, 1692,
    225144, 183678, 121319, 52187, 227424, 198810, 19232, 51594, 96468, 160324, 96243, 79917,
    134232, 2857, 2955, 164691, 60913, 106034, 216880, 52487, 78928, 42613, 19777, 138369, 24652,
    164606, 179515, 241009, 89869, 86528, 42669, 9954, 10001, 46920, 109282, 53832, 109370, 44036,
    169534, 10788, 25750, 102456, 1394, 73265, 89881, 29790, 41386, 218602, 66697, 151974, 227418,
    60430, 43646, 106553, 146699, 129465, 219095, 60525, 84693, 175772, 240297, 92313, 89854,
    167970, 149380, 184496, 222409, 82245, 61677, 54383, 2365, 200948, 35401, 11143, 89975,
    159594, 114521, 47561, 105959, 24679, 53862, 164981, 230397, 69601, 158940, 105976, 20350,
    209585, 71615, 145605, 187398, 23539, 216280, 32176, 157388, 180918, 112410, 175988, 102623,
    100553, 88011, 4057, 170651, 113962, 81109, 3657, 42774, 115668, 96953, 4137, 42557, 183235,
    73388, 53573, 77252, 66419, 201164, 25840, 78050, 117836, 81841, 207414, 26640, 69310, 183266,
    141344, 93241, 216897, 73929, 41469, 53781, 66969, 40098, 136129, 29715, 32604, 85862, 162991,
    157336, 53023, 28144, 91007, 3987, 28576, 92954, 2553, 114197, 129727, 20392, 54118, 142005,
    167358, 90773, 53180, 234493, 92997, 19479, 209581, 18771, 62020, 10618, 109172, 82075, 41563,
    145723, 78382, 41609, 54272, 74131, 53437, 46330, 54307, 126984, 29010, 112581, 91034, 195353,
    41276, 73630, 92728, 224173, 3443, 164636, 225290, 87948, 66556, 182290, 103051, 4006, 159101,
    125746, 218387, 52349, 200231, 122117, 169077, 74188, 229808, 263849, 180026, 257034, 195614,
    115895, 198946, 190394, 103217, 152230, 193773, 165142, 109651, 243878, 170925, 148034, 30282,
    138723, 88448, 12479, 64657, 177050, 159193, 257502, 103462, 245601, 242029, 155940, 200294,
    242850, 229881, 251140, 198669, 39373, 232821, 160531, 195757, 36105, 249432, 130749, 248737,
    263868, 179327, 142662, 167436, 39405, 116193, 192767, 12852, 256817, 160646, 4735, 223673,
    221561, 209329, 194892, 210008, 198377, 12948, 127023, 255533, 165579, 55608, 128129, 243339,
    152770, 222851, 79223, 190835, 246532, 247109, 152855, 249909, 152882, 232457, 157101, 163301,
    64731, 171367, 71999, 181406, 75028, 107843, 253399, 98426, 79265, 228918, 257517, 47930,
    114782, 159287, 204478, 101265, 241263, 75183, 255066, 5284, 56016, 199315, 48097, 171458,
    259698, 157107, 143560, 236226, 143573, 160938, 56084, 227695, 215927, 157131, 196033, 232044,
    32837, 163844, 153181]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [248180, 48349, 169734, 159527, 225073, 116770, 234988, 67420, 257527, 174120, 116816, 223009,
    159463, 228474, 257552, 62665, 161084, 37090, 248609, 161165, 139315, 233520, 14336, 254010,
    165959, 214547, 161201, 107872, 242382, 246006, 216948, 186335, 230523, 222368, 128244,
    219735, 104225, 56654, 258711, 212218, 177621, 81298, 94258, 232771, 27496, 228549, 14747,
    144269, 260261, 48829, 244405, 48832, 132108, 189626, 75592, 132219, 166142, 181701, 104506,
    174849, 198416, 6078, 230549, 15047, 94505, 166281, 144356, 257202, 210024, 258746, 211840,
    248891, 144388, 200766, 233628, 263885, 151673, 236472, 263895, 57040, 259573, 236344, 244704,
    236292, 157070, 6344, 24924, 107022, 108520, 205045, 250904, 15418, 189397, 70082, 201101,
    214628, 113687, 214358, 107573, 249796, 104970, 154005, 155609, 6526, 70172, 212093, 57553,
    240770, 220055, 260579, 49271, 178952, 256535, 191735, 257626, 247545, 133011, 154266, 88923,
    218073, 105131, 149719, 101533, 33288, 15731, 77784, 237186, 95239, 89021, 255259, 257634,
    111787, 236175, 199830, 77806, 186856, 205267, 144915, 197672, 215558, 155069, 197695, 140118,
    241126, 158251, 97371, 202809, 191883, 137529, 145027, 124333, 240987, 230293, 135777, 197733,
    111999, 79438, 162024, 228784, 21969, 166918, 228805, 30775, 201555, 210681, 218276, 231685,
    39723, 247259, 231037, 253333, 162137, 209144, 147401, 220997, 244835, 124576, 84101, 89514,
    222340, 187259, 238523, 235829, 244793, 189076, 124800, 162900, 263916]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 50277, 39801, 22219, 16859, 97476, 48, 167131, 69, 187316, 44278, 64949, 188724, 107137,
    31762, 158454, 63916, 114167, 44261, 44301, 91488, 17208, 7045, 39825, 17091, 63846, 63936,
    50487, 22434, 29382, 78727, 229, 22655, 50476, 44323, 7105, 27956, 42036, 59436, 68987, 50349,
    22726, 29450, 198726, 70957, 108762, 44200, 167150, 81327, 22751, 50686, 7298, 239196, 87617,
    70929, 198061, 97909, 63815, 43440, 45215, 112838, 127426, 42345, 220846, 29595, 22821, 19575,
    72913, 168811, 34225, 34429, 17238, 28616, 120759, 86467, 911, 67987, 18211, 1030, 164199,
    97867, 59933, 24057, 78751, 91852, 8135, 164242, 155681, 172923, 68327, 65160, 40453, 86076,
    91680, 1384, 95912, 28950, 179216, 117544, 129395, 44689, 91769, 184716, 207246, 233157,
    42199, 86375, 1516, 160355, 2822, 46511, 174652, 52524, 106755, 74268, 44050, 211325, 39252,
    66261, 31505, 81450, 127158, 78894, 720, 66652, 170101, 198278, 60142, 174416, 61298, 179975,
    73477, 9109, 217088, 77204, 18496, 121192, 107212, 155486, 154658, 180893, 99008, 194066,
    154676, 218378, 9257, 92274, 60528, 38687, 99262, 125675, 109237, 61708, 79829, 66450, 73858,
    3262, 147949, 42266, 47595, 34863, 19356, 179549, 164970, 54046, 122135, 11671, 18835, 7731,
    95875, 60207, 86183, 78811, 7263, 115045, 60087, 68461, 121107, 197553, 121719, 150288,
    184837, 2732, 2750, 151599, 213207, 26443, 122287, 61503, 18564, 174635, 46621, 108097,
    121335, 92252, 32209, 188831, 60481, 34784, 203999, 203454, 101033, 130176, 192533, 47377,
    69511, 96297, 190184, 84969, 64482, 32578, 47033, 20182, 92776, 3798, 121977, 182329, 147413,
    114333, 30123, 10223, 54472, 115589, 53947, 46301, 152158, 19403, 190316, 53999, 115624,
    69341, 90061, 66589, 71341, 118840, 3571, 47625, 53441, 165084, 71351, 102662, 31593, 180655,
    27069, 165108, 194826, 198986, 12419, 69788, 251165, 242883, 142756, 67218, 223848, 78172,
    90485, 74970, 13623, 146867, 120192, 263622, 178723, 155746, 196000, 106170, 103895, 193915,
    56077, 227767, 5430, 226711, 251676, 229446, 177710, 220397, 56949, 215389, 37515, 243010,
    235156, 232115, 216831, 193193, 169284, 184030, 227846, 133214, 203400, 49659, 172292, 205285,
    260597, 196606, 83849, 254138, 126544, 105406, 166710, 214184, 145015, 259880, 95690, 124609,
    38395, 58938, 126739, 16695]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [31756, 28371, 33983, 95809, 77914, 16870, 59226, 27929, 39787, 79692, 149825, 146624, 72366,
    76894, 27939, 118211, 155764, 95980, 175824, 798, 7156, 45075, 170048, 41120, 25922, 91732,
    193043, 44725, 174406, 138118, 251778, 78549, 146648, 183216, 18190, 17966, 200701, 91638,
    120788, 141753, 187339, 73746, 34631, 138304, 46437, 19133, 214389, 79966, 115502, 167963,
    117875, 43669, 211207, 217106, 66227, 98220, 197599, 227295, 56047, 251312, 199763, 97351,
    148951]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [28371, 27929, 33983, 120, 27939, 146624, 39787, 169381, 79692, 149825, 42332, 189695, 76894,
    167799, 72366, 7156, 189711, 178, 28439, 16975, 102075, 45075, 176599, 34310, 174279, 798,
    178302, 78549, 170048, 18034, 25922, 189789, 174406, 108955, 192548, 119748, 251778, 107663,
    17966, 200701, 108807, 44806, 8205, 18483, 78824, 157414, 1944, 34631, 9150, 19132, 42635,
    115502, 147774, 46283, 151184, 52283, 66227, 98220, 39113, 215307, 177923, 57810, 205319,
    97351, 23841]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [42332, 146624, 27939, 120, 169381, 79692, 149825, 189695, 7156, 146648, 167799, 72366, 189711,
    178, 7014, 170152, 174406, 28439, 16975, 45075, 95980, 51099, 147490, 34310, 175824, 798,
    78549, 18028, 170048, 50956, 18034, 25922, 19133, 46575, 43669, 251778, 127110, 70606, 84405,
    17966, 200701, 108807, 41120, 91638, 141753, 18095, 44806, 189789, 19621, 78020, 42635,
    184782, 79966, 115502, 140506, 39045, 35833, 211207, 158572, 66227, 98220, 125844, 56047,
    103884, 201436, 251312, 211867, 177923, 227881, 228745, 24949]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [31756, 22285, 28371, 95809, 120, 27929, 39787, 30848, 118211, 146624, 16870, 27939, 76894,
    42332, 189695, 146648, 175824, 174279, 798, 168880, 44359, 107663, 18190, 41120, 40324, 22843,
    193043, 174406, 7927, 138118, 119748, 43669, 6938, 78549, 183216, 70736, 38901, 44806, 188745,
    8205, 73746, 71408, 84849, 79966, 167963, 117875, 217106, 98220, 197599, 93463, 56047, 217872,
    154026, 233179, 97351, 23841, 148951]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [169381, 6807, 16859, 28371, 72366, 38490, 31188, 44261, 44463, 16975, 167150, 170027, 68327,
    102075, 63936, 17090, 27939, 50441, 76902, 50349, 22655, 28439, 42332, 27957, 67987, 22751,
    87404, 107663, 38552, 29570, 184608, 22726, 398, 24106, 44359, 193205, 108762, 17119, 44322,
    63815, 87617, 40446, 17249, 86348, 27995, 642, 129267, 156710, 7384, 17149, 90686, 189711,
    34225, 163282, 59601, 42345, 43503, 72874, 97909, 22551, 176617, 145461, 19575, 91680, 146662,
    187752, 18095, 179216, 44752, 95875, 43440, 168811, 45215, 45139, 44806, 189789, 170170,
    34429, 18034, 25206, 50584, 720, 40618, 34310, 51217, 127110, 40453, 1122, 174446, 8135,
    248485, 60142, 24525, 164242, 91769, 231864, 156570, 25994, 2822, 159780, 92252, 363, 108807,
    70736, 987, 115153, 8189, 198279, 9062, 9109, 99341, 91964, 185286, 2059, 19062, 24605, 19082,
    154658, 19132, 195390, 42635, 46002, 203999, 97947, 125675, 79640, 222161, 140491, 80973,
    117761, 112573, 53361, 211297, 80808, 155431, 60207, 8205, 60347, 78824, 227396, 9694, 1944,
    134489, 175573, 225215, 175910, 187830, 99427, 164914, 25670, 65118, 163715, 19755, 46621,
    108097, 160346, 164477, 61050, 66404, 119223, 115478, 212325, 219212, 47340, 82222, 102533,
    197817, 25863, 119756, 174706, 115624, 157079, 155869, 125781, 88196, 23125, 24773, 24457,
    109474, 71341, 134837, 34929, 208842, 121709, 11801, 71073, 61298, 187910, 86504, 150288,
    184837, 135983, 8697, 8481, 2750, 125225, 1555, 1624, 43539, 214398, 32438, 61008, 34784,
    9853, 170740, 130176, 26135, 96516, 11070, 109118, 47447, 61708, 69551, 35365, 84969, 84982,
    141334, 147949, 11275, 73910, 200972, 66956, 151051, 182329, 115562, 164622, 82371, 233243,
    30123, 11308, 96826, 175318, 26803, 52283, 183578, 61819, 185393, 164853, 26886, 102941,
    93356, 24470, 121678, 145728, 164685, 88351, 244931, 194826, 82754, 188914, 62284, 117969,
    263935, 71797, 232319, 4576, 69788, 122560, 223848, 27228, 185912, 79678, 152804, 77687,
    47786, 185961, 221638, 231256, 143278, 146867, 20992, 188416, 257864, 233416, 183102, 143479,
    131452, 257889, 36878, 196000, 201408, 228386, 100581, 233468, 158780, 225121, 215307, 42986,
    116804, 165830, 56391, 263122, 229991, 104071, 123061, 115020, 233511, 176031, 224673, 176562,
    72082, 67441, 37261, 215790, 27452, 225195, 131712, 226711, 107685, 217872, 251676, 259043,
    262793, 108438, 56546, 166049, 257780, 180669, 118942, 216793, 14628, 56819, 195191, 139639,
    224988, 263946, 104904, 201615, 191558, 216012, 106517, 139745, 117472, 139987, 197306,
    176143, 154342, 144821, 180455, 57810, 203400, 205319, 216046, 144990, 166720, 111861, 24949,
    16154, 76352, 252914, 220196, 58620, 76560, 196759, 159482, 235294, 221046, 58938, 239176,
    210716]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [39, 39801, 22256, 22219, 48, 64949, 95807, 69, 97476, 149825, 44301, 114167, 7045, 63916,
    172727, 24057, 44200, 31762, 42036, 79692, 17238, 50476, 7298, 31280, 178, 59436, 112838,
    70606, 229, 107137, 28950, 29382, 22610, 18141, 7156, 50487, 78727, 7799, 911, 78176, 203858,
    178302, 146649, 66652, 164323, 179975, 217088, 46423, 107212, 69264, 179244, 44050, 71351,
    102662, 93463, 40864, 66261, 17966, 31505, 1030, 86076, 86467, 91852, 1382, 201255, 238962,
    136076, 184716, 207246, 233157, 65380, 168961, 26443, 121192, 122287, 61503, 99008, 228176,
    46575, 121335, 92274, 70776, 140381, 9350, 92622, 149417, 190186, 86081, 101230, 74268,
    179521, 47595, 10223, 151184, 90061, 11480, 122135, 18835, 53441, 130243, 227650, 131105,
    114008, 155746, 151423, 232115, 161774, 158295, 233128]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39, 22260, 40412, 22219, 22325, 95807, 187302, 22337, 28899, 63912, 229, 318, 31762, 196876,
    70606, 112838, 59438, 7045, 34015, 6989, 59447, 168922, 70576, 167822, 7730, 31781, 129380,
    23246, 39901, 59256, 118267, 25546, 8226, 146649, 118297, 22843, 136076, 207215, 24152,
    137836, 51418, 174416, 136589, 198778, 130015, 10266, 11949, 127966, 88040, 93463, 18027,
    86181, 44896, 118421, 98962, 7241, 91666, 117572, 178359, 120398, 65206, 121192, 188793,
    222631, 68468, 176826, 201334, 220619, 81818, 26638, 101146, 93202, 86081, 138208, 226632,
    46249, 10205, 68175, 151184, 173106, 193714, 188865, 29759, 38691, 97958, 93077, 152253,
    110044, 227654, 152868, 131105, 116621, 155746, 13878, 210337, 103910, 263962, 261513, 56318,
    262680, 5642, 153409, 67708, 222307, 226142, 141007, 37908, 242150, 42175, 89648]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [39, 22256, 48, 22325, 69, 64949, 22337, 187302, 95807, 149825, 167188, 44301, 44188, 114167,
    42036, 63916, 24057, 79692, 318, 40863, 63848, 31762, 196876, 172727, 107137, 59438, 184161,
    28950, 60089, 6989, 33632, 24152, 70578, 6969, 167814, 7156, 911, 120828, 29619, 78727,
    188655, 100149, 86076, 25546, 149928, 25932, 201255, 66652, 198778, 121192, 46423, 157292,
    207215, 10266, 11949, 77431, 71351, 102662, 118421, 137836, 73106, 7241, 44880, 136076,
    174251, 207246, 174416, 178367, 120398, 121107, 217088, 26443, 127814, 2983, 189864, 46575,
    121335, 127570, 70776, 26638, 101146, 120005, 190186, 179253, 47066, 3878, 53947, 173106,
    137632, 188865, 212943, 216342, 194256, 207452, 155746, 103884, 216134, 27467, 223194, 112897,
    197258, 232115, 120312, 118667, 139974, 254138, 140206]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [39801, 22219, 97476, 187302, 114167, 44301, 16950, 80679, 7045, 63912, 33983, 29382, 40986,
    44200, 50466, 17084, 229, 70576, 172727, 22434, 42036, 17238, 31280, 6989, 28616, 7298,
    112838, 76894, 59447, 22610, 78638, 8172, 31364, 137683, 1598, 39825, 167822, 120496, 170132,
    7014, 22843, 134124, 39893, 118297, 911, 1382, 18108, 184716, 203858, 60481, 121360, 178302,
    7730, 18027, 44896, 115175, 7405, 201255, 137717, 51418, 183200, 179975, 77204, 113375,
    162308, 46423, 101655, 43669, 35041, 86019, 93463, 146649, 34015, 66261, 22821, 40542, 7799,
    118421, 98962, 136076, 233213, 207246, 233157, 120398, 65206, 228176, 121335, 9257, 42654,
    140381, 46763, 151163, 81818, 92622, 226632, 101230, 74268, 179521, 20193, 214749, 52865,
    151184, 11949, 66530, 242809, 69341, 165059, 61223, 65266, 11650, 38691, 194256, 35710,
    125862, 130243, 227654, 13623, 131105, 258132, 210337, 216476, 131620, 257577, 180407, 263978,
    161770, 49835, 37908, 242150, 42175, 22180]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [39, 169381, 22256, 28371, 72366, 48, 97476, 69, 95807, 63916, 64949, 102057, 137414, 188724,
    189695, 31762, 38490, 6989, 114167, 44261, 107137, 170027, 50349, 44188, 28439, 50487, 78727,
    63848, 178, 44301, 108762, 29382, 24057, 149825, 70606, 42332, 167150, 127110, 318, 172727,
    42036, 79692, 27957, 63936, 7156, 196876, 167188, 17249, 68987, 29450, 22434, 70578, 68327,
    229, 107663, 7731, 25922, 189711, 239196, 44322, 81327, 50686, 642, 42345, 157206, 97909,
    8412, 24351, 188655, 34225, 18095, 179216, 29619, 28189, 251625, 22751, 65160, 1030, 18034,
    164199, 24525, 1122, 45236, 187752, 28950, 51033, 248485, 207246, 84397, 43440, 40453, 86076,
    86467, 102184, 43503, 164242, 238962, 60089, 189789, 184716, 231864, 51217, 8122, 2822,
    157292, 17966, 22952, 45263, 73106, 8135, 720, 34310, 91769, 121107, 31684, 164323, 9150,
    174581, 154658, 125675, 47423, 149417, 3878, 39974, 78751, 95875, 31505, 86183, 120788,
    118421, 81450, 170101, 178367, 168961, 150288, 178307, 86288, 198778, 26443, 121192, 46423,
    180893, 125305, 31725, 65118, 121335, 42635, 218378, 203454, 140381, 192533, 120005, 3798,
    19356, 109353, 234660, 175316, 53947, 157079, 211297, 44050, 43863, 232864, 71351, 102662,
    22821, 91852, 28682, 66652, 8205, 8448, 197553, 207094, 121815, 217088, 1944, 170308, 122287,
    43539, 61503, 2983, 99008, 25670, 46575, 19755, 34784, 70776, 31576, 203999, 52524, 119223,
    26131, 11019, 61708, 25863, 73858, 190093, 66956, 200916, 47129, 179549, 147413, 114333,
    164970, 10205, 10223, 35833, 158572, 90061, 137632, 35565, 217406, 163381, 125844, 212943,
    66622, 115945, 244931, 219266, 12419, 109824, 242877, 83018, 122508, 69788, 55313, 69805,
    27228, 223904, 233311, 98380, 214296, 101763, 20992, 173284, 225314, 227676, 155746, 103884,
    103895, 207852, 201408, 42910, 56077, 32860, 100581, 56289, 5430, 251676, 108438, 27467,
    56819, 197258, 113780, 232115, 238045, 220035, 117472, 118667, 139974, 227846, 83654, 144821,
    196606, 141007, 205319, 254138, 16116, 24949, 214184, 259880, 233128, 140206, 58938, 39737,
    203850]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [30844, 44278, 30915, 158454, 218, 29595, 22655, 63815, 34004, 17208, 147490, 78549, 7105,
    141753, 174406, 84405, 22726, 911, 233157, 40863, 67987, 50476, 59789, 1146, 174416, 17775,
    184837, 19621, 78020, 38687, 3262, 39045, 77431, 17238, 45075, 66261, 18028, 38632, 18350,
    149928, 987, 120828, 7263, 1384, 19646, 8697, 19133, 194066, 172923, 154676, 2300, 127837,
    92252, 169485, 86422, 185297, 20182, 68159, 162363, 211207, 190316, 54046, 3980, 53441,
    180655, 194826, 138701, 202136, 71811, 130635, 259906, 130759, 88547, 178586, 223848, 177376,
    177710, 211907, 33175, 260597, 228745, 27864, 95665, 16695]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [30844, 16859, 22325, 31188, 22337, 146631, 50441, 63815, 22655, 39901, 44459, 6969, 34429,
    102075, 17149, 41336, 911, 40863, 149928, 198279, 137778, 78824, 92252, 179244, 77431, 70736,
    100149, 91638, 38632, 987, 233157, 172917, 145647, 169485, 86422, 170740, 19982, 73420,
    101146, 147774, 174706, 30121, 10266, 11949, 183578, 173106, 149442, 216342, 127970, 81285,
    194826, 188914, 193797, 254305, 223848, 177376, 27864, 95665]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [30844, 100706, 22325, 22337, 146631, 84337, 122, 158454, 30915, 78549, 34004, 17200, 91409,
    196911, 102075, 84405, 17149, 911, 7263, 233157, 86355, 134442, 41336, 141753, 38724, 17775,
    78020, 174477, 77431, 40863, 70630, 66261, 18028, 43482, 70736, 100149, 38632, 149928, 78811,
    129262, 22960, 184837, 2732, 84548, 2300, 127837, 105892, 169485, 86422, 185297, 147774, 3262,
    30121, 86766, 211207, 10266, 11949, 173106, 149442, 216342, 127970, 180655, 130759, 88547,
    207653, 177376, 246882, 27864, 95665, 85627, 16695]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [16859, 39801, 22219, 44278, 102075, 27939, 7105, 44459, 120, 29595, 44200, 16975, 63815, 70957,
    34429, 22655, 17238, 7045, 67987, 78549, 84405, 17149, 50476, 45075, 70736, 911, 7263, 59436,
    22726, 45215, 1146, 174416, 233157, 1662, 38687, 19982, 74227, 74268, 3262, 53441, 66261,
    120759, 1384, 44806, 129395, 78824, 51961, 9109, 107212, 19132, 108955, 194066, 61008, 92252,
    60528, 170740, 185297, 26638, 147774, 20182, 92776, 147949, 47595, 174706, 18835, 251778,
    165084, 194826, 223848, 146867, 257889, 193915, 215307, 251312, 262795, 139745, 57810, 203400,
    260597, 16695]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [39, 22285, 39801, 22219, 27929, 16859, 39787, 28371, 97476, 44144, 118211, 69, 64949, 188724,
    189695, 16975, 91488, 44301, 22798, 7045, 27939, 17090, 29382, 39825, 22610, 42332, 146624,
    170027, 229, 50476, 120, 50349, 172727, 107663, 40864, 22655, 17238, 63815, 22726, 193205,
    911, 7298, 127426, 72837, 178302, 7014, 76894, 72913, 198061, 31280, 59436, 102075, 67987,
    22843, 45215, 127166, 189711, 145461, 28439, 44359, 18027, 18211, 28616, 79461, 176599, 44752,
    68327, 146649, 7711, 18141, 798, 60142, 29595, 151808, 17149, 19575, 1382, 78894, 70929,
    163282, 204003, 66652, 44806, 193043, 43652, 174652, 96183, 47447, 22821, 91852, 18095, 66045,
    51418, 98998, 8205, 7927, 136803, 73476, 157414, 9109, 121217, 154658, 19132, 107758, 77233,
    93463, 78751, 120759, 78638, 25206, 184225, 170101, 188745, 174416, 233157, 60347, 61298,
    51916, 51961, 179975, 77204, 1944, 160355, 61503, 99427, 42635, 9257, 38687, 8940, 198331,
    142157, 119223, 79640, 26135, 52621, 192548, 69511, 119748, 43669, 47595, 39113, 40142,
    193715, 42387, 122135, 62060, 122219, 211325, 35710, 130243, 60205, 108807, 117572, 136334,
    197567, 121719, 40628, 60776, 18483, 192472, 2822, 182368, 228176, 121335, 92252, 164477,
    60481, 121360, 82164, 192533, 47377, 96297, 74227, 92622, 11033, 61708, 92753, 101230, 74268,
    92776, 147949, 11275, 179521, 182329, 214443, 52283, 66530, 217106, 168729, 167393, 3469,
    61917, 197599, 122063, 118840, 38861, 3571, 82086, 47250, 125862, 194826, 54731, 198986,
    188914, 185548, 4576, 69788, 251165, 122560, 257707, 199164, 223848, 131087, 77687, 244074,
    13623, 47786, 30342, 131123, 114008, 188416, 116666, 198398, 212549, 196000, 169703, 168550,
    215307, 143838, 250573, 165830, 5519, 226711, 217872, 5642, 180407, 191215, 171804, 151064,
    163336, 14836, 153468, 14851, 30550, 195191, 218450, 43842, 225498, 216831, 63372, 139798,
    27700, 148805, 166552, 180455, 203400, 215498, 148925, 49835, 49843, 23841, 259880, 196759,
    58854, 203848, 76813, 50245]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [169381, 48, 16866, 70294, 30848, 135854, 22434, 50285, 44278, 168880, 7105, 221313, 50452,
    24057, 108762, 124868, 43441, 220846, 174279, 59933, 68987, 95961, 65160, 18190, 40324, 86467,
    97909, 91769, 184716, 73746, 108097, 218378, 242809, 71341, 81327, 34015, 70736, 34536, 69009,
    96412, 38901, 50686, 95912, 179216, 164242, 150288, 9097, 71408, 18498, 213207, 122287,
    188831, 29662, 203999, 125675, 84563, 164798, 117875, 20182, 11286, 33848, 147413, 98220,
    130236, 44050, 74116, 227767, 193193, 49659, 166710, 126702, 16695]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [169381, 67952, 6807, 70294, 50285, 22434, 50452, 30848, 44322, 221313, 31364, 50441, 51400,
    70576, 124868, 22751, 43441, 162308, 108762, 44463, 167822, 40542, 86467, 98962, 90686, 97909,
    164242, 34310, 233213, 174279, 8189, 65118, 71341, 194256, 118421, 86348, 18108, 183200,
    91769, 150288, 19145, 61008, 102292, 46006, 125675, 184296, 117875, 20193, 242809, 53361,
    257889, 158710, 36878, 158780, 263122, 117472, 111861, 162144, 178265]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [169381, 6807, 48, 50277, 22434, 72366, 79692, 7105, 44463, 50487, 63936, 24057, 22751, 95875,
    34225, 60087, 174279, 138461, 44322, 43441, 90686, 97909, 179216, 164242, 34310, 91769,
    184716, 65118, 211297, 108762, 68987, 70736, 86467, 91680, 95912, 40618, 189789, 207246, 8448,
    150288, 18496, 175573, 122287, 180893, 108097, 46002, 203999, 170356, 125675, 238998, 190184,
    20182, 174706, 46301, 44050, 88351, 257889, 155746, 106170, 227767, 151423, 232115, 174204,
    144821, 49659, 166710, 252914, 16695]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [167131, 67952, 6807, 70294, 50285, 63970, 30848, 50452, 168880, 221313, 31364, 50441, 29492,
    70576, 124868, 68987, 43441, 96412, 25216, 162316, 127112, 6938, 59201, 167822, 68817, 95961,
    18190, 40542, 40324, 98962, 34310, 183200, 65119, 218378, 194256, 183216, 34118, 69009, 50856,
    38901, 18390, 22863, 95912, 164234, 18108, 25506, 68461, 73746, 71408, 122287, 160346, 102292,
    46002, 92294, 170356, 84563, 82265, 117875, 20182, 98350, 242809, 10822, 93143, 200276,
    171088, 90485, 257889, 36878, 158793, 227767, 251036, 249573, 117091, 94771, 16045, 111861,
    162144, 126694]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [167727, 22260, 16817, 187302, 16859, 22337, 22325, 22394, 25047, 31762, 102062, 107137, 122,
    38490, 76857, 22582, 22661, 80677, 78314, 134055, 124879, 68323, 31200, 17410, 72629, 63912,
    22532, 167731, 28390, 31242, 67981, 155299, 167822, 17249, 193205, 22355, 98, 120332, 50441,
    27957, 59438, 39893, 59256, 25558, 44855, 7241, 96075, 118305, 50576, 225615, 180732, 137682,
    72878, 98941, 50805, 176601, 59544, 22820, 23158, 72795, 187754, 179951, 8226, 59952, 8095,
    118267, 43473, 22843, 45256, 8172, 145461, 44896, 184577, 167283, 8382, 17612, 25206, 168922,
    184667, 114294, 125071, 18408, 70343, 129380, 66653, 60089, 65130, 211168, 65101, 70978,
    25628, 60254, 86232, 18095, 102129, 140325, 219117, 7838, 134428, 23178, 24525, 128626, 91658,
    86195, 24152, 1122, 112369, 98962, 18370, 65040, 91804, 87665, 108535, 18564, 23048, 189971,
    174674, 22856, 60426, 198073, 156780, 188793, 3694, 150501, 176826, 112357, 2991, 176447,
    170440, 156752, 214369, 25670, 138079, 121319, 170345, 155247, 19229, 42213, 84879, 151531,
    92574, 89869, 92874, 118733, 173106, 26851, 185345, 90775, 26911, 243720, 122081, 121085,
    134627, 28606, 29790, 29934, 65206, 9701, 34967, 92236, 159780, 136623, 68468, 225144, 43549,
    73185, 23331, 29808, 64467, 129951, 230403, 46835, 26670, 61710, 193252, 102789, 138179,
    101185, 98324, 190205, 185147, 11275, 115562, 3852, 152066, 130201, 3465, 180132, 195579,
    99670, 26281, 90067, 221385, 39212, 18715, 100875, 78868, 251646, 65561, 10546, 178367, 89883,
    119975, 8733, 78844, 10899, 23404, 66404, 141404, 46115, 130176, 69498, 96512, 29836, 113217,
    73412, 46161, 53661, 47447, 200125, 106707, 102808, 10069, 73630, 11166, 154753, 115542,
    69577, 46991, 150075, 73892, 226632, 47032, 81906, 66976, 53875, 159627, 30121, 11308, 230397,
    90025, 43690, 42689, 31385, 208821, 52328, 243856, 224396, 69653, 70440, 125781, 109443,
    12015, 102941, 102602, 203934, 78504, 178311, 137567, 187439, 101672, 82178, 140490, 47402,
    65498, 41438, 31313, 10087, 253391, 98356, 40584, 35833, 113655, 26803, 106077, 32305, 197780,
    87469, 18808, 229836, 243289, 213338, 232130, 257667, 182521, 183826, 90205, 116207, 67196,
    192767, 171089, 214967, 178618, 160610, 114701, 36281, 247808, 71932, 257707, 242435, 159635,
    12978, 185790, 20749, 114730, 219523, 127237, 203236, 192815, 241895, 85917, 202294, 113973,
    20880, 225878, 242457, 197861, 116631, 103822, 103837, 181498, 183168, 145975, 215244, 36883,
    258121, 210337, 79338, 143573, 48290, 153167, 168550, 93888, 245912, 21255, 162521, 122882,
    234988, 143839, 158974, 29041, 257552, 202451, 241914, 256225, 139295, 263994, 248609, 165948,
    200440, 171627, 239650, 184045, 217209, 252070, 123252, 111194, 212218, 249141, 179601,
    209861, 62957, 148535, 48798, 75527, 132108, 75592, 63014, 196285, 67596, 112716, 213818,
    166168, 63104, 230105, 194566, 15070, 224116, 238445, 174172, 123748, 258007, 260574, 218961,
    107544, 37547, 137519, 98888, 37630, 176080, 228117, 70048, 223243, 161643, 230602, 264015,
    250904, 210533, 23817, 243820, 15416, 226907, 208394, 124028, 173440, 29103, 132839, 186696,
    106517, 264029, 264044, 30646, 252860, 133131, 49593, 230930, 203402, 210876, 57865, 220169,
    160057, 83774, 49727, 205319, 264056, 158251, 208505, 186984, 128490, 31160, 136513, 203677,
    233118, 58145, 21798, 95486, 67855, 37997, 258043, 133633, 251703, 261008, 178180, 248212,
    239512, 147303, 245734, 192071, 264077, 238254]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [249392, 261432, 166947, 220237, 126643, 234596, 76652, 210782]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 28371, 6805, 72366, 77889, 50315, 28883, 6989, 59406, 97833, 70578, 17131, 50396, 44463,
    44215, 50349, 168393, 34015, 184608, 31781, 17119, 164054, 6926, 607, 87642, 40490, 996,
    34225, 97909, 31980, 115034, 59447, 135889, 86035, 17781, 34560, 50568, 642, 172775, 107190,
    22655, 19588, 206409, 44752, 170076, 137836, 198279, 33677, 113623, 22924, 45139, 81475,
    174446, 34524, 24652, 70736, 91577, 1555, 134489, 92132, 26135, 183578, 61819, 7745, 8759,
    180813, 19062, 179737, 53525, 129465, 160083, 184782, 254822, 30006, 170391, 25840, 65466,
    117836, 130015, 185034, 69217, 41306, 35041, 174706, 54488, 11351, 40112, 109028, 90088,
    145613, 120398, 9657, 136589, 2750, 81579, 9694, 125225, 96243, 128904, 71176, 60913, 187830,
    32438, 99427, 45777, 195485, 201334, 42635, 46002, 8930, 149260, 8629, 19275, 146528, 78050,
    30996, 10962, 185128, 100424, 87866, 69551, 217445, 147651, 200203, 80980, 238686, 84982,
    210110, 2373, 102846, 141948, 74296, 96824, 53023, 167393, 136833, 20362, 263849, 229123,
    194826, 165142, 225796, 237088, 55343, 126024, 118894, 141541, 159287, 236063, 160165, 5284,
    157989, 103952, 224564, 161004, 263962, 43769, 68919, 229203, 14692, 6346, 43842, 225498,
    67708, 186826, 140945, 220149, 256072, 176175, 144945, 166651, 239632, 166720, 147267, 37949,
    235429, 16400, 173603, 16473]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [95807, 22219, 141088, 146631, 42001, 30887, 22751, 22726, 107663, 27939, 6908, 41995, 42332,
    8065, 25610, 59942, 60173, 6969, 102075, 17575, 34310, 174249, 63815, 45016, 120801, 182933,
    167745, 84420, 213147, 7730, 95875, 118297, 1012, 45215, 184165, 28682, 60831, 24591, 43652,
    97947, 207215, 9853, 170740, 200106, 2365, 92403, 28144, 28439, 127110, 173949, 65935, 18034,
    45134, 25546, 87418, 90711, 59659, 50835, 180201, 137778, 150288, 29235, 1467, 43646, 146827,
    28131, 183678, 155838, 73351, 9220, 146699, 61517, 19232, 129549, 89854, 119223, 46763, 26105,
    174698, 98317, 216905, 147949, 46249, 31016, 32594, 66515, 98804, 157079, 193714, 167898,
    21160, 158819, 247939, 57902, 197672, 261785, 175515, 148930, 135777, 145204]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [8, 67952, 136245, 169381, 44144, 95807, 189644, 167179, 117527, 299, 59416, 6908, 42332, 6969,
    95950, 168880, 24117, 31504, 184165, 17641, 81343, 34067, 140270, 28709, 60211, 182933, 42421,
    10833, 24591, 46157, 24438, 345, 95875, 18906, 50542, 7799, 25546, 98133, 65176, 129364,
    34310, 23206, 174249, 150288, 29235, 73746, 134302, 9150, 193656, 60967, 53769, 193714,
    200217, 106008, 228214, 176310, 229419, 48105, 212571, 13977]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [169381, 95807, 136245, 22690, 146631, 100706, 189644, 59416, 31277, 95950, 42332, 25159, 90729,
    31504, 33983, 127110, 6969, 34168, 102075, 81343, 157032, 184165, 156364, 8065, 120801, 34071,
    183000, 184247, 140305, 6908, 28439, 95875, 17966, 8271, 45215, 65176, 50835, 34310, 105861,
    10833, 24591, 26471, 200189, 207215, 46157, 20134, 92403, 24438, 200217, 60211, 164027, 59995,
    18034, 25546, 87418, 149928, 102191, 987, 59659, 98133, 167216, 174249, 150288, 18972, 60831,
    43646, 18537, 9150, 79761, 193656, 183678, 19232, 89854, 46136, 179253, 142378, 53769, 187954,
    89989, 46249, 92831, 32594, 127676, 128984, 182290, 142334, 193714, 103051, 195948, 5190,
    238935, 224348, 131418, 158723, 207852, 13977, 159937, 153429, 253517, 248565, 226118, 154370,
    175515, 124219, 135777, 201527]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [67956, 22219, 22372, 70294, 136245, 42001, 44152, 95809, 141088, 33983, 98122, 6904, 168880,
    17064, 65935, 7405, 101964, 163930, 84420, 60173, 81343, 79720, 17641, 24565, 112939, 169502,
    213147, 102075, 95950, 24117, 45215, 65176, 72904, 140270, 42421, 34310, 23206, 43652, 162760,
    42687, 61962, 106008, 19445, 28439, 327, 30937, 31504, 42382, 7799, 125114, 90711, 188659,
    25610, 137778, 29235, 73746, 42442, 190034, 9150, 39931, 129549, 89854, 46763, 20132, 113910,
    35813, 147949, 128974, 71537, 105976, 98804, 28144, 190118, 228214, 251866, 20532, 185685,
    169703, 260540, 247939, 107696, 57902, 133356, 156666, 49835, 148930, 258753]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [8, 41977, 23976, 67956, 169381, 77889, 6807, 33550, 50315, 136245, 44152, 28406, 42332, 167179,
    22655, 168880, 299, 95837, 188273, 43406, 50392, 59406, 6908, 44463, 6926, 7081, 97833, 44303,
    95950, 247332, 34225, 34067, 25159, 81343, 17463, 184165, 44380, 28490, 179843, 97909, 126824,
    59447, 17264, 41336, 7799, 17781, 119004, 28709, 8273, 345, 22924, 86035, 31504, 1226, 125006,
    28196, 95931, 178410, 24117, 45244, 45139, 77121, 201260, 172775, 70859, 157254, 134302,
    179737, 8588, 22803, 7745, 25546, 125114, 19588, 98154, 129364, 243709, 43626, 92132, 9150,
    34667, 73794, 175587, 194741, 92886, 147968, 53153, 113623, 7730, 68095, 50967, 170066,
    170100, 106395, 8355, 69156, 137968, 127741, 81577, 52015, 180813, 53525, 45791, 173736,
    60967, 195485, 42467, 228176, 91917, 176861, 30996, 84880, 46157, 20134, 61670, 185034,
    198905, 195535, 179757, 84984, 30065, 53769, 3235, 200972, 121466, 74309, 179984, 217382,
    61931, 85062, 30173, 106008, 200231, 32176, 228214, 116295, 210219, 219492, 176310, 262433,
    236063, 68264, 212571, 157989, 217142, 137592, 144009, 80336, 149608, 258785, 41649, 14981,
    27550, 5996, 264089, 211803, 118185, 171934, 205028, 191448]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [39, 68976, 6969, 70294, 70578, 168393, 6989, 137404, 140270, 98122, 44314, 34310, 174249,
    34015, 17961, 174491, 996, 17641, 42421, 105861, 66154, 192239, 146435, 187830, 147866, 98245,
    130015, 80980, 154722, 10223, 193714, 255736, 6080]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [6841, 33528, 68976, 70294, 127422, 137404, 17028, 17590, 81327, 159076, 174249, 98122, 44314,
    42421, 189767, 96244, 66090, 184910, 25436, 50955, 174491, 65317, 50867, 105861, 66154,
    225672, 117731, 146435, 19153, 134702, 72498, 52231, 93275, 53803, 86560, 233219, 90047,
    53045, 140514, 10457, 217461, 260808, 121094, 229856, 254911, 43132, 247156, 116952, 101407]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [63798, 72366, 6969, 95807, 137404, 17590, 6989, 81327, 24106, 91514, 102075, 31277, 137773,
    174249, 9639, 65316, 201686, 34433, 105861, 66154, 51499, 179803, 24591, 187830, 98245,
    115262, 134702, 72498, 52231, 53803, 42686, 233219, 23114, 26217, 10223, 61826, 90047, 193714,
    10457, 260808, 30233, 62020, 217187, 176298, 121094, 88390, 254911, 142960, 13159, 244854,
    141541, 186057, 224525, 247156, 208978]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [33528, 68976, 22372, 70294, 168393, 100380, 6989, 17028, 25436, 140270, 98122, 44314, 24251,
    34310, 189767, 188806, 184910, 61830, 34015, 50955, 174491, 65317, 50867, 17641, 8159, 66154,
    192239, 79627, 136589, 73746, 187830, 134702, 130015, 52231, 154722, 86560, 183578, 53045,
    140514, 217461, 260808, 30233, 229856, 254911, 199212, 43132, 237520, 208978, 6080]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [39, 6805, 72366, 95807, 169381, 77889, 50315, 28883, 6989, 33983, 70630, 59406, 146631, 217305,
    97833, 189644, 42332, 95950, 44152, 17131, 22690, 6969, 137404, 59416, 188273, 6908, 22803,
    44303, 25159, 327, 79692, 81327, 81343, 34067, 31781, 8065, 31277, 34225, 135889, 8271,
    149928, 179843, 183000, 50835, 17781, 184165, 97911, 40490, 170191, 108762, 17064, 102075,
    31504, 102191, 81368, 137773, 172775, 113623, 22924, 86035, 170076, 174249, 18289, 95875,
    45236, 98133, 160023, 34433, 105861, 140305, 33677, 107277, 170391, 46136, 61819, 66258,
    60211, 45139, 50568, 65176, 129364, 120801, 10833, 146841, 24591, 53525, 42467, 164485,
    129465, 207215, 225641, 146528, 117836, 46157, 20134, 185034, 65505, 183266, 26217, 127676,
    74296, 96824, 24438, 200217, 59995, 45134, 25546, 91577, 34524, 150288, 18972, 9657, 2750,
    52015, 157254, 9150, 180813, 179737, 92003, 187830, 209318, 92118, 45886, 179715, 206510,
    46002, 254822, 155352, 176861, 78050, 10962, 136559, 217445, 35386, 200203, 80980, 238686,
    179757, 84984, 102844, 53769, 141344, 3235, 200972, 89989, 35041, 92831, 10223, 20289, 142334,
    109028, 193714, 61931, 30173, 85116, 90088, 88390, 237088, 246563, 120194, 195948, 262433,
    145946, 226655, 236063, 27419, 131467, 262450, 177623, 14692, 230128, 146121, 171938, 208272,
    191448, 248565, 168277, 256072, 205950, 124219, 235429, 209264, 133649, 201527]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [28371, 100706, 136245, 168880, 70606, 6926, 44463, 70578, 91514, 164054, 44215, 87642, 90729,
    127110, 996, 81475, 174446, 642, 179182, 17119, 119199, 70736, 96124, 28692, 134489, 81608,
    26135, 183578, 188241, 22655, 17966, 18034, 87418, 198279, 117750, 136589, 81579, 125225,
    136782, 19062, 183678, 195485, 201334, 159007, 200189, 82238, 178459, 179253, 2373, 41306,
    174706, 9476, 32594, 11351, 263849, 154804, 258283, 157989, 153429, 205028, 166754]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [8, 63798, 25038, 168880, 23976, 136247, 33550, 100706, 44380, 17463, 44459, 201686, 6926,
    179182, 43406, 299, 91514, 17590, 98154, 28406, 59447, 201260, 28692, 28709, 72997, 194741,
    68664, 68095, 7799, 38900, 106395, 9639, 81577, 43626, 134302, 98245, 1718, 195485, 8588,
    175587, 152133, 25840, 82238, 90047, 195617, 91105, 186057, 212571, 153429, 264089, 171934,
    205028]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [63798, 25038, 100706, 136247, 44188, 33550, 44380, 184552, 114167, 127110, 7175, 183732, 70578,
    6949, 299, 40500, 44459, 70606, 44317, 147510, 90729, 43406, 59447, 98154, 179182, 134202,
    91514, 96015, 201260, 28692, 72997, 198279, 24351, 134491, 81608, 194741, 28406, 188241,
    17966, 7799, 29534, 87418, 38900, 117750, 1991, 3717, 19145, 1718, 152133, 82238, 30050,
    178459, 74524, 212571, 153429, 264089, 171934, 133011, 260611, 259429]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [8, 136245, 68976, 168880, 33550, 167179, 17463, 44380, 6926, 70578, 44463, 17264, 117527,
    43406, 299, 59447, 98154, 642, 28709, 178410, 28406, 17119, 70736, 1226, 201260, 8588, 194741,
    183578, 68664, 22655, 345, 7730, 68095, 7799, 38900, 198279, 9639, 136589, 81577, 125225,
    43626, 134302, 92132, 195485, 175587, 19732, 25840, 53803, 92478, 68264, 212571, 157989,
    103956, 264089, 171934, 205028]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [8, 22372, 70294, 67956, 6805, 136245, 31302, 22655, 44152, 95837, 42001, 168393, 17028, 6989,
    299, 43406, 50392, 25161, 70578, 168880, 6904, 6926, 17119, 44463, 81343, 7081, 97833, 140270,
    44314, 100380, 22551, 126824, 28709, 34067, 124847, 50570, 642, 40950, 24251, 172775, 8159,
    98122, 59447, 95950, 97909, 17961, 7799, 17781, 118994, 28490, 34560, 89682, 72904, 247332,
    206409, 17641, 170100, 23206, 173685, 192239, 28196, 327, 34015, 7745, 68095, 125114, 45139,
    42421, 34310, 112939, 198279, 73746, 45302, 175587, 18587, 7730, 174491, 30937, 50542, 65317,
    65176, 129324, 121163, 9694, 125225, 33737, 134302, 92132, 9150, 188806, 179737, 151933,
    92075, 66348, 173736, 60967, 92118, 19732, 170607, 140514, 89940, 11633, 22924, 79720, 996,
    31504, 79627, 29235, 136589, 1529, 73476, 8759, 70859, 187830, 195485, 42467, 228176, 163715,
    155352, 170740, 130015, 165010, 179756, 69217, 28217, 11174, 141306, 3235, 147949, 121466,
    128974, 71537, 47152, 99062, 20289, 106008, 19445, 200227, 73657, 254779, 24457, 260800,
    256342, 121629, 107084, 134826, 145709, 93038, 228214, 251866, 165142, 88685, 210219, 207222,
    67233, 222576, 240408, 202233, 77653, 261375, 152709, 79294, 236061, 229419, 5216, 80203,
    103952, 143674, 5353, 260540, 153199, 237520, 247939, 56417, 239433, 108428, 37126, 144009,
    208978, 224747, 260037, 107696, 27550, 6080, 211803, 150223, 257822, 260855, 202648, 245066,
    104923, 256464, 189426, 144692]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [77889, 44215, 117527, 24106, 78206, 59406, 99317, 63903, 137717, 44301, 102075, 120496, 7405,
    34225, 24565, 29639, 43652, 45215, 81475, 96243, 32438, 30982, 90978, 50856, 170076, 25610,
    248249, 157232, 1546, 180813, 2213, 195390, 8574, 142273, 46763, 78050, 20144, 198905, 170684,
    35813, 42687, 136940, 127678, 74296, 93283, 28144, 20362, 122113, 121647, 206575, 179570,
    169703, 162503, 29315, 5996, 248866, 123715, 255695, 43842, 176379, 123859, 225498, 113687]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [23976, 169381, 33528, 33550, 77889, 42332, 63876, 78206, 59406, 137717, 99317, 50955, 44303,
    34225, 184910, 8588, 44380, 1226, 7405, 17463, 189767, 95931, 243709, 34667, 73794, 53153,
    18906, 50856, 108773, 125006, 8355, 8313, 31542, 26417, 180813, 178410, 175058, 8574, 142273,
    194741, 20144, 198905, 154722, 53769, 19312, 86560, 74309, 53045, 109427, 147968, 217461,
    229856, 246436, 199212, 207940, 162503, 123094, 210412, 80336, 5996, 123715, 171934]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [39, 23976, 169381, 33550, 77889, 42332, 44215, 50315, 188273, 59406, 17463, 44303, 44380,
    22803, 129364, 34225, 184165, 95931, 34667, 8588, 18906, 86035, 170076, 8355, 31542, 9657,
    243709, 43626, 53525, 78050, 194741, 46157, 198905, 53769, 74296, 212571, 5996, 171934]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [23976, 33528, 30848, 78206, 29709, 38531, 99317, 17459, 137717, 17913, 44301, 120496, 912,
    7405, 193566, 29639, 189767, 95925, 184910, 8588, 44380, 64048, 7121, 45215, 18055, 24565,
    8313, 180813, 43652, 34667, 84402, 68812, 50856, 50867, 248253, 243709, 73302, 2213, 195390,
    175058, 8574, 142273, 45925, 96148, 30982, 46763, 77318, 20144, 198905, 170684, 35478, 217014,
    86560, 93283, 53045, 109437, 122113, 151266, 121647, 90395, 206575, 207940, 225963, 250972,
    97125, 248866, 123715, 113687]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [39, 22256, 169381, 72366, 28371, 100706, 95807, 22337, 22325, 72629, 98, 31762, 38490, 64966,
    189681, 6989, 318, 70578, 188241, 108762, 40500, 146631, 17131, 40863, 6908, 107137, 63936,
    44459, 70606, 44322, 6969, 59163, 27957, 59398, 135889, 102075, 122, 78664, 17249, 17149,
    127110, 7025, 42332, 24525, 43503, 174446, 27995, 81381, 203012, 184161, 239196, 106541,
    187752, 97911, 91577, 164054, 40490, 17966, 43440, 34071, 180722, 50835, 129380, 168922,
    18279, 95875, 86035, 100149, 96124, 167745, 31848, 1012, 86181, 189819, 157206, 96088, 45134,
    17678, 8211, 8226, 164199, 86348, 28682, 34473, 183732, 164242, 34310, 25736, 120703, 33677,
    90729, 59952, 107190, 174249, 248485, 198279, 118764, 8065, 41336, 18034, 25546, 7241, 1122,
    164027, 120788, 45050, 87418, 91658, 98133, 137836, 149928, 118421, 8448, 102476, 134491,
    3690, 188831, 120828, 178359, 71073, 1394, 73265, 18972, 81751, 129519, 1495, 76949, 180548,
    9694, 91933, 146841, 100439, 188793, 127814, 222631, 194481, 92003, 169485, 46002, 81608,
    174678, 89869, 107289, 101090, 69498, 11019, 120005, 155431, 212943, 136374, 93051, 11801,
    213077, 39324, 1820, 89881, 150288, 214773, 202011, 187830, 209318, 183678, 154647, 19232,
    206456, 207215, 241009, 9853, 19982, 146528, 26131, 176861, 129963, 53702, 224438, 120037,
    200203, 120065, 41424, 77363, 138208, 47561, 92403, 40098, 74296, 10266, 11949, 61819, 61844,
    103051, 117915, 72551, 78120, 71341, 138592, 10733, 20422, 38691, 74131, 26346, 121192, 43539,
    2983, 46575, 169001, 70776, 125675, 222161, 96516, 73420, 101144, 54383, 11132, 178459,
    115417, 176275, 25863, 71488, 179253, 246365, 11166, 141334, 115542, 136657, 47066, 200972,
    66956, 98356, 147413, 127650, 168013, 30121, 162989, 230397, 92856, 173099, 195059, 128984,
    61792, 173106, 178475, 109028, 39129, 163381, 170616, 52320, 195429, 243860, 88011, 122145,
    121660, 211297, 53401, 77431, 216342, 127970, 217052, 170247, 18591, 93168, 46197, 193254,
    93202, 70911, 146983, 66976, 26217, 233243, 10205, 10223, 19372, 109013, 11351, 11420, 149442,
    193714, 85098, 145532, 108089, 185443, 62140, 130357, 229836, 236695, 232130, 257667, 244931,
    88372, 103217, 154804, 231334, 255655, 160489, 178526, 185548, 243320, 88462, 152333, 36012,
    243396, 180232, 204216, 170978, 165206, 36080, 194303, 55126, 199088, 249432, 4553, 71874,
    24834, 207653, 254305, 256817, 160646, 4735, 55343, 231401, 13313, 185852, 150636, 255533,
    4920, 233311, 231436, 221143, 128129, 244866, 255000, 217748, 190835, 255545, 190889, 185959,
    168150, 146867, 27349, 119727, 131164, 255716, 183727, 20992, 165696, 116621, 188584, 238530,
    47994, 103837, 236063, 250551, 69917, 253430, 75197, 36883, 103884, 207852, 236210, 42910,
    56069, 216134, 13977, 103973, 32860, 239246, 104008, 206600, 180077, 158819, 198105, 123295,
    177566, 251676, 48484, 208070, 32985, 27467, 111144, 257782, 119280, 123563, 156047, 153429,
    258711, 177623, 94232, 94250, 258354, 149592, 194164, 139561, 171821, 112651, 56819, 98888,
    135546, 253517, 197725, 98637, 128322, 161643, 230602, 264106, 6539, 105049, 124134, 97247,
    6631, 117472, 258017, 172187, 21714, 118665, 105102, 63428, 111741, 197306, 67756, 250687,
    248565, 105142, 255767, 33320, 49679, 140945, 220169, 156222, 83752, 15892, 174895, 105282,
    158251, 24949, 37949, 257927, 33418, 33425, 68562, 241150, 101585, 178164, 215725, 38142,
    150882, 38395, 222340, 255317, 263362, 58901, 84183]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [39737, 84237, 50163, 203850, 253710, 22156, 239176, 124800]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [30844, 48, 23966, 24996, 77889, 149825, 6926, 28439, 24057, 44188, 44261, 50349, 17200, 76857,
    30915, 168358, 196876, 44301, 78314, 188724, 63916, 31302, 44215, 167735, 31277, 59341, 50487,
    44598, 217298, 189711, 22776, 8412, 91409, 179947, 78727, 170066, 50686, 87642, 8419, 24351,
    101623, 22434, 70630, 22751, 225601, 23165, 66287, 120801, 149218, 124906, 59684, 25932,
    81450, 22960, 8135, 720, 69105, 8189, 8205, 207246, 178384, 64055, 81327, 78751, 40453, 59659,
    73106, 18095, 29619, 115153, 60254, 178307, 79579, 19214, 218378, 7731, 174490, 31505, 31997,
    91638, 38632, 45244, 102456, 121107, 81695, 115308, 86288, 2750, 195485, 25670, 134307,
    198749, 39910, 34784, 86422, 174477, 200189, 42654, 3815, 190154, 81109, 119568, 70736, 45016,
    44956, 65316, 29790, 1467, 160324, 51499, 125225, 118323, 106553, 19755, 216880, 46621,
    203999, 9283, 152133, 78956, 81841, 185130, 150382, 225042, 2373, 190093, 53768, 216905,
    100507, 182418, 121486, 234660, 164981, 3878, 158572, 28144, 157079, 41563, 18835, 53437,
    38878, 126984, 32361, 80068, 164685, 102662, 91362, 85881, 183846, 251140, 130759, 88547,
    142662, 12852, 207772, 88751, 88818, 152804, 70499, 246538, 177376, 216649, 157070, 197258,
    107022, 260309, 113780, 6526, 232115, 70172, 191649, 49271, 100125, 139937, 191735, 87124,
    144821, 111787, 199830, 144915, 205321, 178068, 199875, 124333, 67794, 30756, 252952, 140206,
    27864, 208669, 67898, 70253, 172675, 167697]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [22220, 167116, 97476, 137414, 51033, 68987, 64033, 513, 234027, 84397, 25161, 42036, 38724,
    42345, 134129, 196911, 59878, 120687, 78022, 159768, 84405, 34004, 164008, 188655, 90711,
    51165, 65025, 86355, 129465, 86528, 7130, 65160, 78811, 91852, 25750, 197553, 134442, 170256,
    200881, 207094, 71125, 89822, 180893, 192361, 8894, 149417, 185297, 120061, 46920, 147774,
    3262, 169508, 53947, 3443, 209876, 217406, 39258, 112581, 71351, 36017, 135083, 83018, 116211,
    12920, 116415, 139571, 6711, 68944]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [167727, 22220, 16817, 68774, 6805, 59256, 17119, 28883, 6949, 167814, 234031, 25159, 72667,
    164008, 7632, 50801, 31781, 134131, 86355, 159768, 66258, 22843, 50568, 68043, 10833, 164446,
    192361, 121021, 60466, 120061, 179757, 3852, 183578, 200217, 69633, 54936, 177142, 173891]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [22220, 16817, 167116, 68774, 6805, 59256, 63984, 137414, 167814, 513, 64033, 180755, 25159,
    31781, 78022, 159768, 164008, 91858, 234031, 42345, 134131, 196911, 86355, 2762, 192361,
    173221, 66258, 91852, 81649, 51165, 8326, 68043, 134442, 207094, 71125, 164446, 97573, 129465,
    86434, 149419, 185297, 120061, 179757, 182282, 53812, 169508, 35521, 209876, 69633, 102004,
    20433, 54936, 177142, 135083, 142756, 231524, 65712, 253944, 213903, 68944, 145342, 218936]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [6805, 17119, 24031, 17090, 137414, 167814, 64033, 513, 170039, 25161, 22355, 42036, 42345,
    31781, 65025, 120687, 86528, 987, 90711, 120398, 89822, 42635, 109370, 91852, 50568, 137778,
    25750, 197553, 207094, 71125, 180893, 179716, 71202, 129465, 170740, 10962, 120061, 46920,
    30065, 24679, 157336, 35062, 3852, 53947, 3443, 183578, 209876, 112581, 71351, 198971, 194826,
    82723, 188914, 54936, 264119, 135083, 83018, 116415, 6711, 213903, 88923, 254138, 111999]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [167727, 77889, 187302, 25047, 16817, 6805, 28883, 50315, 76857, 114167, 167814, 95950, 124879,
    44317, 31277, 59416, 59256, 70630, 44188, 68323, 67981, 91514, 184552, 189644, 6949, 63916,
    72667, 44303, 25159, 81327, 17064, 327, 50487, 34225, 179947, 140325, 97833, 31781, 193205,
    113623, 91804, 81356, 128747, 72795, 120801, 225615, 137682, 50805, 184247, 79692, 17410,
    22355, 65316, 160023, 135916, 24351, 30953, 8271, 22843, 45016, 50568, 229781, 219117, 118267,
    112369, 102191, 65168, 60089, 105861, 140305, 76933, 125433, 24591, 64467, 85116, 18906,
    59995, 17781, 7632, 45244, 170076, 59659, 10833, 51499, 200721, 180813, 19085, 34967, 53525,
    19229, 170391, 46157, 82238, 185034, 183266, 80037, 32604, 35064, 3852, 106077, 180132,
    137646, 200217, 90088, 60211, 128626, 25206, 98941, 156568, 29790, 29934, 117750, 157243,
    2750, 60426, 45622, 172894, 68468, 170440, 92118, 121021, 129465, 39910, 219095, 26590,
    200189, 151531, 152133, 98774, 130176, 117836, 46136, 106755, 140490, 119737, 30050, 138179,
    26177, 82311, 80980, 179757, 84984, 102844, 53769, 152038, 141344, 47032, 100507, 89989,
    35041, 113655, 53927, 158572, 183578, 26281, 20362, 188900, 74524, 229732, 55146, 69741,
    116207, 237088, 110340, 112597, 143311, 195948, 262433, 186086, 99809, 158723, 29041, 14692,
    195262, 133011, 70554, 238375, 168277, 256072, 258578, 205319, 147267, 38059, 97818]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [30844, 149825, 38532, 188724, 68774, 24083, 234031, 164008, 31302, 78314, 167735, 187732,
    24031, 168358, 30915, 22751, 112338, 87642, 91409, 86434, 6878, 44215, 996, 91858, 118232,
    159768, 81212, 78050, 69633, 28439, 184573, 78743, 174490, 66287, 69008, 18095, 86288, 79579,
    125225, 195485, 31725, 106553, 45439, 60466, 34784, 86422, 120435, 85862, 98804, 239856,
    209645, 177142, 252908, 30756, 135777, 173891]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [63798, 25038, 22394, 149839, 44152, 68774, 164008, 137404, 33983, 59438, 96015, 211168, 188273,
    78314, 30915, 31200, 28390, 217305, 167731, 179182, 66653, 168358, 22751, 112338, 91522,
    147510, 22690, 7175, 118232, 18095, 108817, 172775, 87648, 156780, 189971, 69633, 6878, 80677,
    23158, 66287, 69008, 98962, 98982, 248577, 73261, 136782, 45886, 19839, 35386, 106707, 20289,
    24438, 209645, 177142, 171089, 227675, 203793, 131467, 191448, 173891]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [30844, 25038, 63798, 188724, 22220, 149839, 68774, 22394, 164008, 234031, 167731, 7566, 31302,
    147510, 168358, 30915, 22690, 112338, 1246, 6878, 22751, 118232, 108817, 87648, 91409, 81212,
    69633, 78743, 66287, 69008, 136739, 51633, 79579, 159768, 125225, 136782, 31725, 45439, 60466,
    86422, 80023, 20289, 98804, 24438, 239856, 209645, 177142, 171089, 178821, 256693, 180701,
    173891]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [16859, 22394, 149825, 188724, 28390, 31302, 167735, 78314, 22690, 72878, 17119, 642, 66653,
    59438, 70736, 25558, 987, 87642, 147510, 44215, 183031, 996, 45256, 87648, 156780, 189981,
    78050, 195583, 28439, 80677, 23158, 23178, 98962, 18095, 65206, 125225, 43646, 179737, 26471,
    1718, 195485, 31715, 106553, 45886, 89854, 187439, 106707, 154753, 69217, 72512, 41306,
    174706, 96826, 24438, 239856, 171089, 110746, 63133, 176080, 135777, 250355]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [30844, 179085, 22220, 24992, 16817, 6805, 77903, 68774, 28883, 149825, 44188, 6878, 59256,
    24083, 28439, 188724, 30915, 24057, 6949, 168358, 196876, 167814, 63916, 167735, 31302, 59341,
    31277, 25159, 70630, 22960, 31781, 179947, 44303, 50487, 234031, 50801, 164008, 225601,
    149218, 128747, 8412, 187732, 22751, 134428, 66287, 120801, 124904, 81413, 91409, 184573,
    22843, 45016, 65316, 91858, 134131, 720, 8326, 86434, 45025, 72437, 59659, 65176, 118232,
    24351, 159768, 86422, 26590, 9283, 200189, 72667, 40453, 7632, 112338, 1360, 128626, 73106,
    86355, 2762, 79579, 192361, 60466, 39910, 34784, 61566, 69633, 102004, 173221, 78743, 174490,
    8271, 25903, 50570, 68043, 136739, 178384, 10833, 81695, 115308, 203479, 78393, 160324, 51499,
    125225, 45824, 31725, 65433, 105892, 129465, 219095, 225630, 134516, 78956, 184510, 106755,
    119737, 84958, 120061, 183266, 179757, 102844, 53769, 130279, 35813, 47032, 100507, 182418,
    35521, 26281, 137646, 200217, 11972, 90096, 41567, 246340, 74524, 239856, 193781, 54936,
    12465, 183846, 28789, 209645, 130749, 177142, 88547, 142756, 222364, 202575, 107022, 232115,
    15552, 205182, 85388, 168277, 205319, 252908, 135777, 173891, 226238, 70253]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [167116, 38532, 48, 23966, 50349, 22776, 76857, 17200, 61272, 44598, 217298, 22434, 196911,
    8419, 60254, 78022, 42654, 173070, 64055, 7731, 180755, 31505, 78811, 8135, 66050, 8189,
    101623, 29790, 118323, 106553, 218378, 78050, 185297, 33823, 182282, 169508, 121510, 157079,
    190154, 20433, 80076, 195453, 251140, 132055, 231524, 253944, 87124, 220792, 67898]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [25038, 187302, 67981, 25047, 184552, 1246, 76857, 327, 17090, 22690, 22355, 97833, 219117,
    30953, 45439, 31504, 7566, 66050, 140305, 76933, 51633, 29790, 159446, 42467, 92275, 170391,
    80023, 173066, 140490, 33823, 187946, 120435, 24678, 113655, 106077, 175339, 86578, 121510,
    129773, 29902, 157394, 194256, 24811, 80076, 195453, 132055, 195262, 43284, 197471, 49326,
    180701, 210577, 154393, 67898, 85616]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [29133, 167116, 38532, 23966, 68822, 184552, 17200, 1246, 327, 59472, 219117, 217298, 22434,
    196911, 115153, 78022, 42624, 81538, 7731, 180755, 61272, 31505, 78811, 66050, 140305, 204037,
    38940, 1739, 29995, 80023, 185297, 33823, 187946, 120435, 47091, 169508, 175339, 121510,
    190154, 129773, 20433, 29902, 80076, 142535, 132055, 231524, 220792, 85616, 16700]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [167727, 38532, 67981, 23966, 50349, 78314, 76857, 184552, 44598, 217298, 22434, 219117, 60254,
    64055, 7731, 23165, 70736, 8135, 66050, 115153, 8189, 140305, 51633, 23250, 29790, 1739,
    140490, 182282, 141344, 113655, 157079, 251140, 145068]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [167727, 16859, 77889, 187302, 6805, 28883, 50315, 76857, 167814, 31277, 78314, 68323, 196876,
    167735, 17119, 50349, 168393, 64055, 78580, 34225, 44215, 72878, 31302, 59575, 137682, 642,
    70736, 225601, 157032, 31781, 97490, 193205, 22751, 22843, 170076, 59684, 120801, 87642, 7838,
    24351, 28439, 1360, 188292, 8205, 24152, 50568, 18095, 60089, 8271, 45016, 25558, 987, 59659,
    156568, 212344, 996, 98941, 146699, 189981, 34784, 64467, 78050, 195583, 40453, 10833, 180813,
    24591, 172894, 175918, 168838, 146827, 129465, 203999, 200189, 89854, 187439, 130176, 201156,
    117836, 222409, 183266, 2373, 89989, 41306, 174706, 130300, 98804, 182290, 157079, 90088,
    60347, 120398, 29790, 184837, 203477, 125225, 60426, 96243, 43646, 51528, 102218, 79761,
    164691, 32438, 195485, 25670, 31715, 92118, 106553, 121021, 42635, 197452, 9820, 53573,
    119223, 71461, 10962, 3052, 165020, 88091, 138179, 102418, 26177, 11143, 84982, 102846,
    152038, 69217, 28230, 141344, 32604, 3852, 26776, 180132, 183578, 20362, 90096, 194826, 82754,
    188914, 237088, 83055, 181259, 139197, 143323, 173284, 197861, 195948, 101265, 193380, 251267,
    160165, 143479, 5284, 99809, 258121, 27419, 21160, 196098, 69984, 14692, 148535, 245676,
    63133, 232971, 157070, 43842, 197314, 89021, 220511, 210577, 205319, 144945, 166720, 30756,
    135777, 245592, 240944, 16342]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [24996, 23971, 48, 23966, 149825, 44261, 64949, 44188, 31188, 114167, 22434, 63916, 188724,
    79692, 17575, 183704, 29450, 42345, 180201, 44880, 50487, 44956, 29619, 65025, 8189, 2822,
    77059, 70630, 22355, 45025, 45244, 90711, 25932, 44598, 115153, 60254, 207246, 157292, 86528,
    78956, 9954, 81841, 24679, 22655, 81327, 1030, 66287, 31997, 65316, 45215, 114283, 73106,
    25610, 137778, 46419, 19062, 91993, 19755, 218378, 127570, 39910, 61050, 73388, 170740, 25840,
    26638, 109118, 30065, 216905, 164981, 3878, 3443, 137632, 12852, 163301, 257864, 239014,
    255066, 155746, 199315, 112897, 197258, 183680, 107022, 111787, 111999, 252952]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [16817, 25047, 149825, 91514, 124879, 22394, 59416, 189644, 97833, 70630, 59256, 44303, 66653,
    65316, 114167, 59438, 67981, 156364, 50487, 22355, 34168, 50805, 31980, 140325, 17781, 81356,
    179951, 105861, 170191, 63916, 22655, 113623, 23158, 118267, 45244, 90711, 72795, 140305,
    60254, 34967, 179737, 53525, 159007, 170391, 46157, 82238, 11275, 137646, 200217, 60211,
    23178, 59995, 86195, 112369, 45139, 91804, 98962, 81475, 160023, 128626, 219117, 25236, 65206,
    19062, 159780, 68468, 170440, 180935, 201334, 45517, 39910, 173052, 8629, 141404, 98774,
    65466, 140490, 46835, 142378, 179757, 187954, 154753, 42525, 35041, 96826, 53927, 35064,
    85116, 90205, 171089, 143311, 5182, 211379, 131418, 158723, 157989, 29041, 95173, 256072,
    133375, 262942, 161816, 154370, 186984, 124219, 203677]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [30844, 24996, 149825, 16817, 44180, 25047, 59416, 24083, 24031, 30915, 189644, 63916, 59256,
    67981, 70630, 188724, 65316, 45025, 50805, 8189, 50487, 179947, 44598, 91409, 59995, 59601,
    115153, 53525, 170391, 82238, 200217, 184573, 66258, 118267, 66287, 91638, 7632, 112369,
    45244, 128626, 219117, 60254, 207246, 81695, 68468, 19755, 218378, 39910, 86422, 173052,
    78956, 46157, 140490, 179757, 107022, 199875, 250157, 203677, 173891, 226238]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [25047, 23971, 31188, 124879, 44261, 16975, 59447, 63815, 398, 41995, 63912, 27939, 59256,
    140325, 180201, 44814, 137778, 67981, 22355, 65935, 219117, 60254, 107663, 22924, 17781,
    59601, 44880, 145461, 77059, 118267, 31341, 174490, 44896, 90711, 50805, 70978, 34967, 28131,
    180935, 170391, 86528, 170740, 35401, 11275, 3465, 24706, 28144, 59438, 22655, 146649, 23178,
    17575, 45215, 45139, 98962, 128626, 25206, 72795, 25610, 60173, 65206, 78415, 9062, 66160,
    134457, 1555, 19062, 91993, 159780, 68468, 163715, 19755, 201334, 97947, 160083, 220619,
    25840, 140490, 130015, 101154, 216905, 147949, 42525, 96826, 158940, 224173, 3443, 53023,
    31049, 125746, 188416, 239014, 211379, 143453, 131452, 255066, 157989, 67708, 133131, 111787]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [67952, 6807, 22219, 70294, 40412, 39825, 63912, 44301, 6989, 80679, 39893, 6926, 40500, 50349,
    17119, 70576, 68323, 31200, 31302, 7047, 44463, 44359, 76902, 29570, 193205, 22610, 102075,
    146649, 34015, 167822, 18350, 7214, 174446, 120878, 7384, 100380, 63903, 50799, 97911, 607,
    135918, 101964, 31980, 184608, 72837, 140270, 140296, 156710, 50584, 137717, 34191, 154588,
    77922, 1260, 642, 97850, 72874, 119011, 179951, 662, 65351, 7711, 70929, 43414, 31364, 50882,
    25206, 1360, 118297, 40542, 30939, 65935, 7799, 70326, 7982, 188659, 7678, 25718, 183200,
    176617, 30953, 18027, 50967, 118421, 24251, 34310, 145461, 60173, 7730, 31494, 51245, 120349,
    22980, 189789, 76933, 69129, 8337, 78621, 24565, 18108, 29639, 8172, 8205, 114294, 137778,
    44752, 45215, 98962, 155785, 51313, 25628, 51418, 136076, 8697, 71380, 60383, 125225, 160083,
    160400, 121401, 42654, 1820, 60776, 65206, 129519, 77204, 99331, 142082, 159780, 184978,
    121872, 192351, 100185, 8530, 45925, 168990, 121319, 163715, 160346, 164477, 138369, 24652,
    213147, 8940, 45545, 129549, 184837, 218602, 151599, 73476, 212344, 91937, 9109, 19669,
    162308, 185286, 188793, 9701, 130259, 2969, 43652, 228176, 42635, 195353, 96445, 125660,
    19275, 152011, 170684, 86730, 119756, 90978, 159030, 151184, 61962, 87989, 65264, 136589,
    1555, 51993, 19025, 52015, 61400, 180813, 19062, 121213, 163373, 154658, 187830, 150501,
    43549, 176826, 66348, 195390, 65118, 106034, 51789, 3010, 201334, 46006, 73388, 192567, 92622,
    189605, 222401, 47447, 84953, 100464, 69551, 2365, 35401, 190205, 178370, 66477, 46975, 10127,
    42687, 109310, 31016, 74277, 30121, 71537, 85060, 122016, 216314, 179265, 145613, 109443,
    53187, 234493, 129728, 228158, 11633, 53298, 183597, 106813, 112573, 121678, 108188, 19563,
    145728, 35710, 82610, 88040, 246340, 92557, 93143, 2059, 108041, 119223, 170740, 102740,
    218619, 77303, 138461, 109249, 164754, 115700, 185034, 87878, 80980, 152061, 147941, 20193,
    73929, 41469, 214749, 115562, 136940, 46283, 96824, 92478, 90023, 11333, 52283, 42704, 167393,
    105976, 98804, 40120, 183578, 90088, 151246, 19445, 200227, 165059, 73657, 18715, 142253,
    53140, 65538, 170550, 109474, 122113, 137947, 10618, 107084, 138278, 53361, 127966, 40172,
    10695, 76977, 4057, 80808, 212929, 29010, 194256, 175355, 43887, 190249, 130243, 93120, 79917,
    1624, 25816, 79640, 73400, 219202, 46763, 26105, 65466, 174698, 78073, 61118, 46835, 82265,
    134539, 10060, 141334, 185233, 198840, 41567, 112577, 27020, 74369, 82676, 247071, 119236,
    228214, 235712, 248280, 165142, 82764, 185548, 147010, 243320, 71797, 116146, 211027, 103462,
    150097, 12532, 12573, 229247, 122401, 151350, 198669, 71832, 221524, 55168, 254886, 207603,
    155978, 160544, 263858, 171068, 167436, 156489, 39405, 116193, 71874, 192767, 214986, 210202,
    147073, 221561, 83107, 69819, 209329, 232204, 126036, 103569, 198377, 207222, 251917, 240408,
    210251, 237658, 181359, 261375, 110213, 64681, 264143, 83356, 185852, 138929, 23660, 131025,
    150626, 74912, 259808, 83505, 122830, 116415, 145898, 180617, 159217, 13562, 228918, 79294,
    222875, 55836, 229337, 55966, 80203, 131452, 198398, 214695, 210333, 258685, 221683, 36878,
    36883, 239379, 153115, 157989, 186193, 215747, 5353, 169703, 244625, 131467, 14077, 42986,
    153199, 171549, 135331, 116770, 29315, 158803, 131530, 43769, 256927, 175194, 208971, 159052,
    21292, 37087, 21337]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [56391, 247939, 257552, 68722, 169989, 99956, 199403, 169761, 204701, 75283, 208995, 183409,
    106952, 131716, 123252, 75341, 107872, 242382, 107685, 196212, 30476, 5590, 171679, 108449,
    186339, 222368, 171763, 198401, 114939, 224861, 99116, 227969, 234237, 161405, 107696, 258711,
    177621, 209861, 48776, 228549, 139517, 144269, 48798, 75527, 201456, 48829, 153468, 132126,
    217945, 236114, 150747, 181690, 161493, 166142, 153565, 30550, 173362, 194564, 197653, 14983,
    6025, 6080, 6106, 199565, 171892, 173390, 147185, 6185, 166281, 258744, 6213, 118185, 210477,
    174172, 37513, 226875, 151673, 257822, 236472, 215911, 63133, 161604, 118415, 63190, 94738,
    231986, 238558, 153769, 157070, 228117, 191458, 216202, 230203, 139639, 37683, 23817, 226907,
    117439, 199699, 182810, 262267, 94940, 106517, 257601, 189424, 133007, 235182, 148805, 154266,
    28335, 177972, 226101, 28344, 33320, 249308, 176143, 140018, 77806, 57829, 220134, 140073,
    238946, 83714, 220511, 220149, 182838, 189047, 246119, 214122, 95275, 250149, 37882, 49835,
    166720, 196660, 148930, 126572, 16154, 97769, 249985, 159360, 231212, 258181, 76435, 259936,
    146242, 33425, 202863, 49991, 235801, 256096, 264145, 95519, 258753, 224265, 21859, 16397,
    95594, 205387, 149014, 209103, 254151, 240096, 58479, 245550, 166918, 234048, 133855, 76560,
    218276, 89463, 192115, 187670, 218517, 247002, 76728, 27901, 222340, 255317, 196777, 28367,
    198642, 206260, 58996, 218587, 189076, 59051, 238325]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [167727, 27929, 50285, 23971, 22285, 28371, 118211, 16859, 30848, 44180, 39787, 24001, 95809,
    168880, 30887, 22663, 101924, 25161, 22486, 28449, 41995, 24106, 76894, 6885, 31914, 59256,
    124868, 28899, 59201, 40984, 108, 168393, 78287, 50452, 63815, 28439, 169966, 398, 107663,
    135889, 115175, 127386, 179185, 127402, 178302, 29382, 7014, 23189, 44532, 141689, 127112,
    22355, 363, 86035, 90711, 18390, 22551, 167745, 22655, 85839, 38707, 164187, 86060, 106543,
    25569, 188292, 17135, 173949, 189095, 207078, 193043, 113588, 134070, 208777, 50441, 65951,
    1382, 78894, 71034, 31925, 198331, 29595, 59950, 90728, 192472, 52479, 86528, 54383, 43441,
    50856, 206409, 189855, 188745, 198279, 33662, 147522, 86504, 41386, 134646, 18997, 216880,
    121915, 19777, 51838, 45525, 82543, 68087, 45134, 27974, 60015, 66045, 60225, 117572, 95845,
    178385, 60347, 121719, 96243, 129837, 102216, 216055, 204003, 142104, 45386, 99427, 43965,
    23375, 92252, 227424, 129611, 140491, 221373, 192582, 52683, 117875, 179521, 53824, 66556,
    53023, 242809, 195583, 43839, 173136, 108121, 11599, 244600, 180918, 121593, 121603, 82075,
    60207, 108809, 174416, 41092, 160324, 77173, 112468, 1944, 19017, 113375, 1692, 213216, 2215,
    61503, 60454, 92155, 174652, 169502, 9849, 53573, 140381, 98298, 66826, 66419, 96297, 92647,
    46183, 53704, 183013, 216905, 74268, 92403, 43669, 92776, 41286, 92461, 130323, 142205, 20342,
    71595, 61917, 19413, 87953, 82032, 102926, 30188, 82473, 122075, 128858, 138238, 185471,
    194826, 198986, 188914, 257502, 110044, 180568, 130859, 210008, 122560, 199164, 160135,
    138824, 91166, 152576, 238540, 159266, 5275, 199315, 244953, 99845, 119788, 225073, 251036,
    5519, 140782, 176031, 257577, 239660, 104129, 14601, 236104, 14628, 163336, 56819, 14836,
    75592, 218450, 94771, 43842, 225498, 233676, 201615, 231559, 153954, 139987, 63502, 255766,
    196489, 180455, 106322, 140118, 239812, 261041, 241150, 111999, 166802, 16335, 231659, 258062,
    145204, 38204, 220196, 146399, 263714, 223479, 89439]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [65811, 24996, 77903, 23966, 39801, 6938, 97476, 40864, 188724, 261, 106608, 17149, 25216,
    38531, 146624, 78308, 22821, 1336, 29492, 78936, 59436, 63970, 229, 59398, 127413, 183216,
    34118, 38566, 96045, 87418, 60148, 60254, 151975, 73746, 62020, 18190, 40324, 69009, 38901,
    91852, 120823, 127166, 137708, 85673, 164234, 200856, 25506, 168018, 60426, 71408, 129856,
    121870, 73515, 218378, 102292, 246327, 142157, 20182, 98350, 47595, 52349, 9582, 102623,
    54731, 247835, 257889, 186137, 250382, 131620, 153428, 98496, 94945, 243103, 254205, 166552,
    241126, 111861, 252321]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [16817, 77903, 22372, 39793, 98122, 187302, 17064, 17189, 167735, 81343, 22532, 95837, 59447,
    118267, 31781, 33679, 175871, 2553, 31242, 22821, 225601, 81142, 24264, 233213, 65130, 197524,
    60254, 151974, 69653, 38531, 17410, 996, 44923, 60068, 137708, 23206, 41154, 128761, 248249,
    29157, 60426, 8759, 129856, 10899, 68468, 18564, 127476, 125329, 246327, 35340, 98350, 41306,
    10281, 130078, 222682, 181271, 210219, 108323, 27374, 107994, 235368, 56417, 116959, 172007,
    243103, 161858, 156666, 111861]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [16817, 24996, 77903, 23966, 39801, 98122, 40864, 97476, 31242, 261, 106608, 17149, 134124,
    146624, 78308, 59447, 22821, 78928, 17410, 167735, 59398, 38566, 87418, 44923, 225601, 81142,
    17641, 65130, 91769, 60254, 175871, 151974, 221385, 62020, 87665, 18408, 233213, 200856,
    60148, 73261, 227396, 60430, 71408, 10899, 68468, 142157, 53781, 47595, 41484, 142005, 203236,
    257889, 131620, 244349, 148792, 15818, 241126, 144990, 111861]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [16817, 22372, 59114, 23966, 97476, 163974, 98122, 39801, 188724, 25182, 17189, 261, 40864,
    95837, 17410, 146624, 22821, 51014, 51145, 175871, 38531, 183216, 34118, 68812, 96045, 44923,
    225601, 24264, 233213, 29157, 73746, 218378, 142157, 221385, 64055, 327, 996, 69009, 1336,
    38901, 125164, 137708, 40950, 65130, 197524, 108535, 8759, 1974, 73515, 10899, 68468, 19199,
    77085, 127482, 102292, 246327, 9832, 138440, 98350, 20254, 47595, 185382, 168060, 42689,
    222682, 82480, 145869, 108323, 27374, 250382, 116959, 243103]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [167727, 16817, 22260, 16859, 187302, 22372, 30848, 24001, 25047, 6904, 95809, 64973, 78206,
    168880, 22663, 31762, 38490, 76857, 33983, 42001, 72629, 28899, 168393, 44152, 22655, 124847,
    81343, 17340, 218, 25161, 17410, 76894, 136245, 95837, 28390, 59256, 16950, 59438, 22582,
    78287, 120496, 17064, 17249, 22532, 64976, 50392, 22496, 27957, 38531, 163930, 98122, 17135,
    78314, 59201, 63815, 174491, 72906, 22551, 59544, 31242, 327, 7405, 40950, 87642, 8382,
    225601, 126824, 172775, 18055, 31781, 201981, 112939, 197524, 198279, 31481, 59447, 68812,
    23178, 42382, 91658, 65168, 125071, 7241, 180732, 102129, 23206, 17913, 169470, 29709, 7745,
    22820, 68424, 44923, 44855, 160028, 187340, 24264, 78757, 51378, 65130, 210090, 33677, 128761,
    169502, 162760, 23158, 125114, 96119, 33772, 233213, 192239, 28196, 60254, 41386, 10899,
    92075, 121888, 2331, 39910, 89825, 128974, 109437, 53063, 12046, 118267, 68095, 184591, 65317,
    87665, 65040, 89682, 178385, 248249, 151974, 81577, 64381, 73746, 96243, 113375, 60902, 68468,
    112869, 2991, 19732, 18587, 248386, 102243, 23404, 39935, 130015, 99608, 96717, 127630,
    167376, 47152, 93283, 168729, 87953, 185345, 69653, 222682, 192639, 71220, 93038, 121647,
    43441, 50856, 206409, 70978, 90728, 178367, 121719, 89883, 121748, 29235, 119975, 9694, 8759,
    175052, 78844, 92132, 66104, 2213, 18564, 24639, 8574, 92252, 150036, 102304, 246327, 155352,
    84713, 46161, 26153, 77318, 20132, 53704, 35466, 28217, 46991, 226632, 113433, 52829, 164608,
    10205, 35833, 113655, 190098, 42689, 10249, 53023, 195579, 26851, 137920, 90775, 229462,
    251866, 257707, 210219, 215113, 222576, 203236, 152635, 151710, 85907, 236063, 143463, 120230,
    179570, 194540, 210337, 79312, 119788, 168540, 30382, 232542, 56417, 37126, 246610, 239650,
    184045, 236104, 188473, 239989, 197947, 199540, 132377, 248866, 180424, 250138, 223243,
    126397, 208340, 206744, 132839, 154254, 184149, 264056, 156666, 260616, 186984, 214175, 37908,
    31160, 58153, 21798, 182881, 33464, 16400, 178180, 182156, 90571, 260458, 261432, 166947,
    89390]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [28371, 50285, 23971, 25182, 22355, 41995, 17189, 167731, 108, 193043, 28172, 30887, 107663,
    197545, 175817, 28439, 169966, 28449, 50441, 7121, 7089, 363, 40984, 118283, 996, 115175,
    34327, 127112, 398, 60258, 90711, 60225, 117572, 216055, 98278, 92776, 217014, 99670, 71595,
    60597, 18897, 60015, 78892, 81163, 59950, 151891, 86504, 40010, 227396, 1944, 19044, 24396,
    43965, 19777, 78040, 35478, 117875, 216905, 74268, 98350, 41306, 28144, 53045, 190118, 254779,
    74344, 119066, 224197, 238540, 108298, 145985, 116959, 43842, 233676, 139987, 111861, 33443,
    258043, 258771, 87572]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 22394, 22337, 22325, 124879, 28469, 98, 150462, 299, 64048, 7089, 17028, 28709, 189767,
    50441, 7121, 22355, 115175, 34327, 60225, 175058, 34667, 134428, 912, 7229, 8023, 151933,
    184896, 12015, 134055, 95950, 38712, 18897, 996, 43473, 100146, 42406, 50867, 91804, 129324,
    247332, 137968, 2776, 115369, 198073, 134302, 60913, 189864, 34992, 69498, 47402, 35478,
    217014, 3350, 230397, 152066, 130201, 3407, 53045, 102602, 203934, 21306, 107445, 108428,
    247155, 116959, 179601, 211803, 150223, 99303, 144692]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [8, 28371, 22337, 141088, 22325, 124879, 17149, 107663, 28439, 7033, 67981, 167731, 175817,
    22355, 50441, 134428, 115175, 134055, 91804, 18095, 25610, 1944, 64408, 24396, 12015, 996,
    50542, 43473, 81475, 129324, 60225, 170417, 198343, 198073, 134302, 69498, 78050, 47402,
    35478, 41306, 230397, 152066, 130201, 99670, 28144, 52328, 224386, 90129, 102602, 203934,
    107445, 108428, 249141, 112673, 43842, 225498, 233676, 144692]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [8, 25182, 299, 150462, 178, 193043, 28439, 64048, 107663, 17036, 25482, 7089, 17189, 7229,
    17902, 7121, 398, 115175, 60225, 134055, 363, 40984, 1785, 60258, 117572, 8023, 216055, 60913,
    99473, 184896, 217014, 216289, 12015, 169966, 38712, 18897, 118283, 91804, 81475, 129324,
    45174, 78892, 22856, 34327, 86505, 40010, 231296, 2776, 115369, 170419, 198073, 1944, 134302,
    68102, 163741, 9368, 137622, 159820, 98350, 170535, 197619, 3407, 53045, 60597, 85195, 167446,
    122671, 145985, 157965, 107445, 108428, 116959, 264169, 246076, 258387, 37483, 211803, 150223,
    259258, 15234, 99303, 43842, 233676, 144692]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [16817, 77903, 28371, 16859, 187302, 31762, 141088, 30887, 42001, 167735, 16950, 28899, 17135,
    22355, 22532, 24106, 41995, 17149, 59278, 28439, 168393, 59256, 22655, 17249, 59447, 363,
    28552, 63815, 17084, 33994, 78580, 22726, 398, 17090, 135889, 85839, 44215, 17410, 31242,
    107663, 96133, 112838, 27957, 18408, 44492, 96075, 25499, 87642, 168942, 50441, 182933, 71034,
    81142, 22551, 31781, 7405, 44855, 225601, 189711, 164050, 167745, 34397, 65951, 60068, 180732,
    87614, 188292, 197524, 198279, 22820, 118267, 90711, 98163, 59659, 51170, 175817, 59950,
    128761, 23178, 45134, 203020, 78757, 28196, 41154, 60254, 59438, 7745, 25558, 91658, 102129,
    207078, 192239, 7241, 187340, 34514, 233213, 65130, 1944, 109058, 169502, 19232, 67987, 60207,
    996, 81475, 18095, 17641, 42421, 25750, 86504, 41386, 60426, 96243, 8759, 28131, 10899,
    155838, 52136, 19777, 52185, 164606, 225634, 134345, 89854, 183235, 102533, 197817, 66556,
    208821, 193715, 69653, 142005, 26911, 53180, 4137, 108807, 206409, 60347, 29790, 184938,
    29235, 1467, 151974, 9694, 29157, 1529, 168018, 19017, 190034, 99427, 24396, 25670, 61008,
    92252, 189981, 172823, 125329, 30014, 47340, 130015, 80973, 117761, 46991, 53832, 41306,
    225288, 99633, 20286, 53023, 61792, 115624, 10374, 106453, 185393, 221385, 70457, 121085,
    11650, 122145, 77104, 11721, 11729, 39233, 91034, 164685, 120398, 187910, 89883, 227396,
    92132, 60913, 68468, 19132, 45386, 214398, 112357, 138039, 195485, 92118, 163749, 163741,
    146699, 41276, 66419, 64467, 78050, 54383, 53704, 113910, 98790, 138205, 11143, 86081, 73630,
    102846, 226632, 47032, 216905, 92403, 170590, 92461, 151051, 200918, 40098, 82371, 167390,
    233243, 32594, 230387, 92856, 26803, 3469, 195583, 109028, 28144, 243856, 187398, 24457,
    175988, 134837, 188865, 42056, 53401, 32734, 53486, 185471, 4576, 257707, 224197, 203236,
    127023, 83410, 90424, 128129, 79678, 4940, 77687, 83564, 238540, 108298, 236063, 257889, 5284,
    13878, 158710, 236226, 258132, 210337, 107994, 215307, 122882, 257527, 56318, 5519, 56417,
    247630, 228498, 181614, 176031, 246610, 165948, 107464, 262680, 217872, 128244, 236104, 14628,
    14836, 174789, 177784, 264183, 29063, 174849, 172007, 6346, 43842, 223243, 225498, 233676,
    206744, 211964, 201615, 256464, 191558, 257618, 139987, 148792, 49400, 83605, 63502, 245152,
    15818, 236175, 178044, 133356, 197672, 176175, 259638, 239812, 241126, 111861, 37908, 155674,
    182881, 215694, 67853, 166802, 258043, 58332, 95558, 178180, 145204, 220196, 21969, 146399,
    258781, 172555, 261432, 22010, 89390, 241405, 210694, 262217, 210768, 202917, 196759, 175695,
    174344, 124609, 42175, 38415, 84154, 135813, 126758, 77881, 202981, 264202, 162900, 158419,
    59080]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [50285, 23971, 30848, 72366, 33983, 25161, 167150, 188255, 28449, 114167, 6908, 76894, 50466,
    28172, 40986, 38552, 59201, 78308, 98122, 78287, 120496, 169966, 44532, 76857, 86060, 127386,
    40446, 29382, 22751, 31914, 27974, 31848, 106608, 40491, 19814, 6885, 59406, 42036, 89696,
    178302, 86035, 51400, 7025, 31341, 115175, 78894, 24264, 200856, 77173, 112468, 158986, 7014,
    38707, 174490, 1012, 911, 118239, 513, 42345, 60148, 147522, 23375, 78928, 121335, 227424,
    39935, 179521, 89989, 107343, 82543, 29771, 64055, 173949, 43441, 38566, 18897, 66287, 87418,
    87665, 60225, 23206, 91769, 73064, 160324, 129837, 113375, 188806, 32438, 183678, 142157,
    66826, 73561, 43669, 92776, 53781, 41286, 66956, 66969, 31733, 44036, 130201, 3443, 19379,
    168729, 20350, 54050, 100875, 138238, 180918, 62020, 82075, 145723, 208842, 10794, 39279,
    199315, 239406, 201408, 257154, 104071, 248192, 200542, 15848, 24949, 76352, 218181, 16335,
    254242, 89439, 162144, 76813]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [167727, 22260, 22372, 22337, 24001, 95809, 22325, 72366, 25047, 136245, 22496, 25161, 44152,
    33983, 120496, 6904, 95837, 17064, 22582, 134055, 17340, 38490, 50396, 78287, 72629, 127110,
    50805, 169470, 33677, 76857, 80692, 137836, 78314, 67981, 64976, 59406, 115175, 22856, 112939,
    124847, 18055, 68424, 43473, 91804, 128626, 72904, 118239, 90728, 34967, 248386, 23404, 39935,
    162760, 152066, 130201, 12015, 93038, 121647, 24525, 24152, 125114, 87665, 117572, 23206,
    219107, 84420, 73064, 178367, 2732, 119975, 42442, 113375, 78844, 92075, 32438, 2991, 150036,
    102243, 92574, 69498, 20132, 35330, 154753, 81906, 128974, 93283, 190118, 185345, 224386,
    164853, 90775, 62020, 203934, 251866, 185685, 210219, 167484, 151710, 85907, 179570, 37126,
    259864, 264056, 156666, 233118, 166947, 162082]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [167727, 22260, 22248, 23971, 22337, 25047, 72366, 22325, 170027, 6908, 22582, 59201, 38490,
    50396, 28390, 40446, 28449, 127110, 64055, 76857, 22751, 8226, 78308, 59406, 174490, 34225,
    71062, 59952, 42332, 7033, 95875, 128626, 168922, 173949, 31341, 86035, 73064, 34967, 24152,
    137836, 117572, 147522, 106553, 248386, 152066, 130201, 157079, 54118, 157388, 82543, 38707,
    1012, 184577, 24525, 87418, 87665, 18074, 174416, 1394, 150288, 43646, 32438, 2991, 183678,
    23404, 84879, 89869, 69498, 140490, 65498, 35365, 98324, 66956, 42525, 35833, 202039, 44036,
    66515, 190118, 54050, 224386, 180999, 164853, 100875, 128865, 106030, 135238, 143463, 239406,
    201408, 21160, 168763, 104071, 236884, 151064, 235145, 200542, 197314, 146765, 154342, 57865,
    216046, 156666, 24949, 246142, 218181, 112048, 58620, 263714, 105669]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [167727, 50285, 22260, 23971, 22372, 95809, 25047, 24001, 30848, 136245, 25161, 33983, 28449,
    6908, 78287, 95837, 28172, 38490, 120496, 17064, 169966, 40984, 44532, 127386, 127112, 218,
    40446, 28390, 59201, 72629, 169470, 76894, 31914, 208777, 64976, 124847, 81343, 66287, 115175,
    227108, 158986, 7014, 173949, 90728, 167908, 64408, 2331, 23375, 150036, 78040, 39935, 222682,
    82543, 93038, 121647, 50452, 23158, 18897, 68424, 42382, 65317, 50856, 44923, 78894, 118239,
    60225, 24264, 23206, 210090, 73064, 121719, 121748, 119975, 160324, 113375, 78844, 179802,
    112869, 217120, 102243, 23404, 246327, 84713, 142172, 35330, 35365, 117875, 43669, 92776,
    41286, 113655, 44036, 26254, 168729, 109437, 20342, 11599, 254779, 60597, 82075, 181271,
    210219, 215999, 168540, 257158, 200538, 156666, 218181, 38204]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [167727, 39793, 50285, 23971, 28371, 30848, 22372, 65811, 24001, 25104, 25182, 95809, 168880,
    72629, 38490, 150462, 6904, 33983, 25161, 42001, 101924, 17036, 28449, 6885, 24107, 22532,
    17342, 81343, 98122, 76894, 124847, 59201, 28439, 40984, 31243, 17189, 17248, 120496, 127112,
    38531, 168393, 398, 167854, 163930, 197545, 28172, 17410, 16950, 59447, 327, 96133, 40950,
    59544, 127386, 225601, 31925, 141689, 107663, 22820, 90711, 7405, 51014, 40446, 127402,
    193043, 43441, 65951, 98163, 23189, 31781, 175817, 169966, 86060, 115175, 44923, 60015, 363,
    164187, 42382, 125071, 51145, 69187, 95837, 68095, 50860, 65130, 192239, 128773, 170419,
    17135, 7745, 68812, 68424, 78892, 60068, 137708, 115045, 60225, 24264, 23206, 233213, 60124,
    197524, 169470, 81163, 42199, 192472, 66104, 46511, 193695, 180952, 169502, 129611, 92776,
    61931, 222682, 151264, 121593, 18897, 65317, 1382, 18398, 89682, 18094, 207078, 117572, 28196,
    178385, 90728, 248249, 41386, 40010, 121748, 231296, 73746, 129837, 19044, 179802, 61462,
    216055, 10899, 45386, 216881, 23375, 19777, 150036, 127476, 227424, 78040, 23404, 51606,
    137622, 53704, 134561, 35466, 52746, 117875, 201751, 216905, 217014, 42482, 99608, 113433,
    190098, 10353, 11583, 11599, 254779, 108807, 118267, 174491, 184591, 50867, 34327, 85673,
    44689, 33679, 8448, 121719, 180467, 29157, 1529, 77173, 108535, 176693, 1944, 113375, 8759,
    92132, 60902, 60913, 68468, 2213, 61503, 92075, 189864, 92118, 52487, 19199, 102243, 246327,
    99539, 150358, 60551, 9368, 84713, 47340, 73561, 73833, 35340, 84730, 138205, 10138, 74268,
    98350, 200973, 92461, 120093, 127630, 23505, 96796, 230387, 113655, 42689, 10249, 10281,
    93283, 179773, 109028, 61917, 19413, 43839, 87953, 30188, 71629, 122075, 221385, 60597, 74344,
    52381, 93038, 121647, 82666, 238913, 195747, 235753, 55353, 167446, 150622, 160135, 210219,
    20704, 145869, 36544, 238540, 108323, 137089, 216160, 120230, 145985, 27374, 179570, 21053,
    249526, 239364, 177455, 194540, 119788, 30382, 98470, 118790, 123061, 202451, 169746, 246610,
    224731, 116959, 14601, 56683, 236104, 220442, 80336, 197947, 104745, 99303, 218450, 43842,
    232832, 233676, 249224, 94945, 243103, 154254, 33374, 239812, 161858, 156666, 114107, 214175,
    58153, 33443, 58274, 16335, 97812, 258043, 146399, 261432]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [70280, 27929, 16859, 64949, 108, 22285, 118211, 97476, 39787, 124868, 59118, 41995, 29382,
    59256, 22663, 173948, 84436, 134070, 175871, 188724, 63815, 85839, 28068, 183216, 34118,
    86035, 189855, 17902, 29595, 127806, 179521, 53824, 63970, 7089, 40324, 996, 69009, 206409,
    66045, 59950, 195205, 112390, 218378, 102292, 9832, 98298, 92647, 47595, 68883, 82543, 20674,
    110515, 110703, 99845, 197119, 58071, 220196]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [59256, 124868, 41995, 108, 16817, 17064, 136245, 22663, 173948, 64976, 50671, 187302, 22551,
    178302, 218, 51084, 17902, 22655, 30887, 96195, 18200, 118283, 25482, 84436, 60254, 134070,
    7089, 180760, 38712, 42228, 23178, 72906, 86505, 119975, 179521, 119066, 59438, 28390, 7121,
    28068, 23158, 60207, 100169, 50542, 7229, 198279, 59950, 128761, 96243, 112390, 168838, 99473,
    184896, 9832, 185019, 155352, 243794, 10205, 216289, 3407, 101238, 137920, 55203, 157965,
    210337, 165787, 122941, 264056, 58071, 237496, 87572]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [16859, 22285, 114167, 108, 41995, 124868, 118211, 16817, 17064, 136245, 59256, 22663, 29382,
    50671, 187302, 64976, 22551, 218, 22655, 30887, 22355, 118283, 106543, 60254, 134070, 175871,
    7014, 7089, 42228, 23178, 72906, 17902, 128761, 151891, 53824, 173136, 119066, 63815, 23158,
    60207, 100169, 206409, 59950, 86504, 96243, 24396, 92155, 92252, 51838, 39910, 213247, 9832,
    185019, 66419, 221373, 35478, 29715, 44036, 101238, 108298, 236063, 110703, 99845, 165787,
    139987]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [70280, 16859, 114167, 64949, 50290, 59118, 418, 22285, 118211, 17064, 136245, 124868, 187302,
    29382, 41995, 39787, 128784, 18200, 84436, 134070, 64976, 28068, 42228, 118283, 72906, 134097,
    17902, 29595, 146784, 127806, 119066, 173948, 7089, 34118, 23158, 100169, 40324, 50542, 7229,
    65040, 231859, 187905, 86505, 112390, 218378, 213247, 70884, 51889, 9832, 98298, 185019,
    92647, 179521, 47595, 3407, 101238, 68883, 110703, 197119, 257963, 58071, 233799, 87572]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (3, 0, 1) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,7,7) (0,1,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,5,5) (0,1,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,7,5) (0,1,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,5,7) (0,1,1) R06.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,3,3) (0,1,1) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,3,3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,1,1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,3,1) (0,1,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,1,3) (0,1,1) R06.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,1,1) (0,1,1) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,7,3) (0,1,1) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,5,1) (0,1,1) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,7,1) (0,1,1) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,5,3) (0,1,1) R06.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,3,1) (0,1,1) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,3,7) (0,1,1) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,1,5) (0,1,1) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,3,5) (0,1,1) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,1,7) (0,1,1) R06.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,1,3) (0,1,1) R06.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (3,0,1) (2,1,1) (0,1,1) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-1,-1) (0,1,1) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-3,-3) (0,1,1) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-1,-3) (0,1,1) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-3,-1) (0,1,1) R06.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,-1,-1) (0,1,1) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-5,-5) (0,1,1) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-7,-7) (0,1,1) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-5,-7) (0,1,1) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-7,-5) (0,1,1) R06.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,-3,-3) (0,1,1) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-1,-5) (0,1,1) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-3,-7) (0,1,1) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-1,-7) (0,1,1) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-3,-5) (0,1,1) R06.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,-1,-3) (0,1,1) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-5,-1) (0,1,1) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-7,-3) (0,1,1) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-5,-3) (0,1,1) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-7,-1) (0,1,1) R06.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,-3,-1) (0,1,1) R06.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (3,0,1) (2,-1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,7,-1) (0,1,1) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,5,-3) (0,1,1) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,7,-3) (0,1,1) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,5,-1) (0,1,1) R06.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,3,-1) (0,1,1) R06.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,3,-5) (0,1,1) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,1,-7) (0,1,1) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,3,-7) (0,1,1) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,1,-5) (0,1,1) R06.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,1,-3) (0,1,1) R06.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,7,-5) (0,1,1) R06.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,5,-7) (0,1,1) R06.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,7,-7) (0,1,1) R06.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,5,-5) (0,1,1) R06.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,3,-3) (0,1,1) R06.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,3,-1) (0,1,1) R06.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,1,-3) (0,1,1) R06.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,3,-3) (0,1,1) R06.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,1,-1) (0,1,1) R06.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,1,-1) (0,1,1) R06.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (3,0,1) (2,1,-1) (0,1,1) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-1,7) (0,1,1) R06.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-3,5) (0,1,1) R06.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-1,5) (0,1,1) R06.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-3,7) (0,1,1) R06.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,-1,3) (0,1,1) R06.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-5,3) (0,1,1) R06.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-7,1) (0,1,1) R06.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-5,1) (0,1,1) R06.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-7,3) (0,1,1) R06.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,-3,1) (0,1,1) R06.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-1,3) (0,1,1) R06.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-3,1) (0,1,1) R06.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-1,1) (0,1,1) R06.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-3,3) (0,1,1) R06.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,-1,1) (0,1,1) R06.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-5,7) (0,1,1) R06.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-7,5) (0,1,1) R06.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-5,5) (0,1,1) R06.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (3,0,1) (8,-7,7) (0,1,1) R06.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (3,0,1) (4,-3,3) (0,1,1) R06.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (3,0,1) (2,-1,1) (0,1,1) R06.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (3,0,1) (1,0,0) (0,1,1) R06.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (3,0,1) (1,0,0) (0,1,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo2.R06.PosX
