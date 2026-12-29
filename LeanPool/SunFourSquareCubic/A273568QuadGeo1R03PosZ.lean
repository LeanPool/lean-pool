/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R03Pos Z -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R03.PosZ
/-- Packed bitset 0 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask0 : Nat := sunMask% [
  "ffffff575fd793fb91171f9b131b91ffffff139f9fd31f91fb9b99333bb3131b91ffffff131b91331b9513",
  "9bb1577ff5131bbf9fbb99fffffff6ff46c64fc64fff46ffffff464f5746ff4fc74f4557df55766fe6464f",
  "44ffffff575fdd6ecf444fcf5d575ff5464g15/021af2821aff061af2125af5131bf342daff8f3ff8fffff",
  "f32faf2121af0221af1131bf1223aff46faf1c27af0021eff8afaf8ffffff8388838a9889070a979f0881f",
  "fffff02a88fa22fa30a0981322aa30228812288851319f1ba888d0f88910208a1820a8f8eb889ffffff0f0",
  "8968f0880ff0a8f1f08814f0892ff88ag10/8903f2aa3fff8f02f08801f19913f0f948ff8995f5df52f2aa",
  "g13/37191bffffffbf9b9f37199b77191bf7999fbfbfbb7f5d5d3f3b3bffffff37191d3719ff371b9d3799",
  "19f7f9397f5d7fbfbd99ffffff531d1ff30c0fffffff5b0ccf435c9fc38c0fcbff0fcbac8f732e2f43fc0f",
  "63af2f5f1d1f634d2fffffff430c2f4f2c0fcbac8ffffffff2f80ff6fc45fefa03f2ff81f2f89ff6fc6ff2",
  "ff0ff6ff03f2fa23f2fa2ff6fc4ffbfdf1f2f8f5f2f811faf8a9faf80ffaf889ffffffdfddff8bf8fa8f8a",
  "fb9b88fd8b88fa8b8afffb8ffccbf8f8fbaafa8b88f8af98fc9b9bffffffffcfccffffffff8b88ff8bf8f8",
  "ffffff63fa22a3fa22ffffff33faa3f3fbbfaffaafe7ff667bfb3333fa2f67fe76ffffffbffbbfaffb2723",
  "fa3323fa2223fa2fabfaaaffffff430812c3f839cf8abbffffff43081243881fc30f504b6810fb6a32430a",
  "106308ff575d5563081443ff11c3f8304308dffba8f8ffffff030a02830e00270a42138a8f9b8a9a838a0f",
  "a3af22030a12777e66032ac0270a01131b3f230a0f23aa3b030a20030a0f8baea8fffffffbf99bffffffff",
  "eb8aff6cd5f36812f3f9fff36f00f3e800f37b3ffffffff36808f77df5f36804f7ec11f3f931f7fc4g13/a",
  "22e3faf2fa2e66e22bffebfa22e33a2ae2fff2fa2a66ff2ba2e22ffffffa32e26f33f33e66e66feee77e2f",
  "e22a2fe2faaaeaag121/24908fffffffac9fbf2eb3ffffffff64f4ef26b2ff27b2af2fffafffffff35919f",
  "ffffff7effffae9eafa490ffeeb88fffffff31f13c24f108ecf9affffff020f1246cf5f820f10ffffff322",
  "f32020f51a30f90575f55260f54aaafbb222f33160fffcaaf9fffffff222f62a20f04260f66f2ffa3aa8f9",
  "aaaaf8fb20f00e2ff0032af62ffffff224f00331f1f220f04g18/baafa8g12/caab8ce62f02d32b81c22b1",
  "2c2ab0fffffffd26b01f22b2fd33b31f62f24d37bf5e22b24c2ab91d22ff0f22b0g115/"]

/-- Packed bitset 1 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask1 : Nat := sunMask% [
  "ffffff575fd793fb91171f93131b91ffffff139f9f931f91fb9b99333bb3131b91ffffff131b91331b9513",
  "9bb1577ff5131bbf9bbb99fffffff6ff46c64f464fff46ffffff464f5746ff4fc74f45575f55766f66464f",
  "44ffffff575f55664f444fcf55575f75464g15/021af2821aff061af2125af5131bf302daff8f3ff0fffff",
  "f32faf2121af0221af1131bf1223aff02faf1027af0021eff8afaf8ffffff0308838a9889070a971f0881f",
  "fffff02a88fa22fa3020981322aa30228812208851319f1ba888d0f88910208a1020a8f8ab889ffffff0f0",
  "8968f0880ff0a8f1f08810f0892ff88ag10/8903f2aa3fff8f02f08801f19913f0f948ff8995f5df52f2aa",
  "g13/37191bffffffbf9b9f37199b37191bf7991fbfbfbb7f5d5d3f3b3bffffff37191d3719ff371b1d3799",
  "1937f939775d7fbfbd99ffffff531d1ff30c0fffffff530ccf435c1f438c0fc3ff0fcbac8f732e2f43fc0f",
  "632f2f5f1d1f634d2fffffff430c2f4f2c0fcbac8ffffffff2f80ff6fc45f6fa03f2ff81f2f817f6fc6ff2",
  "ff0ff2ff03f2fa23f2fa2ff6fc4ff3fdf1f2f8f5f2f811faf8a9f2f80ffaf889ffffffdfddff8bf8fa8f8a",
  "fb9b88fd8b88fa8b8afffb8ffc8bf8f8fbaafa8b88f8ab98fc9b9bffffffffcfccffffffff8b88ff8bf8f8",
  "ffffff23fa22a3fa22ffffff33faa3f3fb3faffaafe7ff6633fb3333fa2f67fe76ffffffbbfbbf2ffb2723",
  "fa3323fa2223fa2fabfaaaffffff430812c3f831cf8abbffffff43081243881fc30f50436810f36a32430a",
  "106308ff575d5563081443ff1143f83043085ffba8f8ffffff030a02830e00270a42130a8f9b8a9a038a0f",
  "a32f22030a12777e66032a40230a01131b3f230a0f23aa33030a20030a0f8baea8fffffffbf99bffffffff",
  "eb8af76cd5f36812f3f9fff36f00f36800f37b3ffffffff36800f77df5f36804f3ec11f37931f7fc4g13/a",
  "22e3faf2f22a66e22bffebfa22e33a2ae2fff2f22a26ff2b22e22ffffffa32e26f33f33e66e66f6ee77a2f",
  "e22a2fe2faaaeaag121/24908fffffffac9fbf26b3ffffffff64f4ef26b2ff27b2af2fffafffffff35919f",
  "ffffff7ef7ffae9eaf2490ffeeb88fffffff31f13824f108ecf9affffff020f1246cf5f820f10ffffff322",
  "f32020f51230f10575f55220f54aaafbb222f33120fff8aaf9fffffff222f62a20f04260f66f2ffa3aa8f9",
  "aaaaf8fb20f0022ff00322f62ffffff224f00331f1f220f04g18/baafa8g12/caab8ce62f02d32b81c22b1",
  "2c2ab0fffffffd26b01f22b2fd33b31f22f24d37bf5e22b24c2ab11d22ff0f22b0g115/"]

/-- Packed bitset 2 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask2 : Nat := sunMask% [
  "ffffffffdfffdffffdffdfffd7g11/7ffdg12/df77ff757fffdffffff5fdfddg12/d77ffddfdfffdffffdg",
  "12/cfffc6g13/66ff7c7ff4ffffffff7ff55g18/dfffddg11/dd77ffdg19/a9ffaffffffffdfffbffffdff",
  "ffff67g22/73fffaafdff93f1ff1fffffff7fff1e67ffcf23fffaefffefffffffbfffb8ffc89fffa9f9ff8",
  "fbffffff03ff9fffffff8aa989f22ff3fffff9fb9ccdg18/0208a9b2faff8fb88dffffffffbffeafffa2ff",
  "afeg31/7f6feffffffaafbfebff3ffbg10/bb7fffff7f7g20/bfffffffffb9ff7f9ff77ff7ff7fb9ffffff",
  "f7ffd5d3ffb3bg15/9g15/7f9797ffdffbffdg10/ddfffffd5g15/7fffffffdg19/7g31/dfff7f7g125/df",
  "fffffafafffbffdbfafdfbaafbcg11/cffaf8fffaffcffff8ffffffdfdg21/db9bffcbfafdfffffffbfefa",
  "affaafffffffbffbfbfffbbffffeeg13/bbfffffffffeffffffbffbg12/bbffffffbffaffabfeaefffffff",
  "b9fffdfffb9ffbbfbffffffff3f3f7bff1fffffffdf7f5dfbfbff5bfffdff9bff5fff5g38/b8ffaffff00f",
  "f9bdbf3faffbffeba83faffffffff032a12g18/1ffb3ffffffff7ff3b030a281b1aff9bffbdg20/ef8afff",
  "cfdfb6ef2fbg12/ec24f37f3ffffffffbffc8ff7ff7fffffff7fdf1f3ff3df7fcg25/3ffeeeebfffffaf2e",
  "7ffffe6fffffffff7ff7ffbe63ffffffafbeeeffff73g12/effe7ag136/4dfffffffafffbf2ef3g14/a6f2",
  "fff7f2bf7fffaffffffff5f19fffffff7fffffaefefff5ffffeef8dg128/8fefffffffabeffag12/e3ff48",
  "33af6fffffffabffc83f9g27/bbefeeg12/cfffdcffefceffffffe66f76c7g10/df7f75f6ef6fd7fffdfff",
  "ffcg17/dd6fffcg120/"]

/-- Packed bitset 3 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask3 : Nat := sunMask% [
  "g17/dfffffff7g11/7ffdg14/7fff777g10/7fdg16/77ffdffdg21/efffc6g13/77fffe7ff7g48/df7g27/",
  "eg24/77g22/77fffeffffff7f7ff7g11/5f77ffdf6g26/eg19/77g17/efff7g37/6g21/eefffe6g56/7g58",
  "/7g11/7g53/7g48/7fffffffdg55/7f7g146/dg89/eefffeg48/eg59/dg14/7f7fffff5g24/dffffff7g51",
  "/44g18/eg61/7g44/eg34/cfff7ff7g13/7fffff7g27/7g14/7f7fffff7g17/efffffffeffffefffff7g15",
  "4/5dg13/7ff7g39/5g31/dg183/dg45/effffcg17/ee7g17/6ff6g12/cg17/df7fffdg120/"]

/-- Packed bitset 4 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask4 : Nat := sunMask% [
  "g25/7g11/7g17/7ffff77g29/77g27/efffeg14/76fffe7ff7g50/77g23/bffbg12/bg41/bfffff3f3ff3g",
  "14/7fffffffffbg16/bbfffbbffffffbffbfbfffffffbffbfffffffbbbbbbg11/bfbbg21/bbbbbbg20/bff",
  "eafffa2g36/7fffefffffffafbffbff3ffbg12/7g28/bg13/7fbfffffffff7fbg51/7fbfbffffffbg37/7g",
  "27/7g170/afafffffffffeffffaaffeg14/bfbg51/bg11/efaaffaafffffffbffbfbfffbbg30/eg36/bbff",
  "bfffffffffbfffffffbbg14/3f3ffbff3g19/7bfffffffbff7g43/bffaffffaafffffffbfaffffffbg13/b",
  "bbbbbg18/bffbbg12/bbbbbbbffffffbbffbg34/efffbg14/bff7ff7ffffffffbffefff7g10/7fffffbffb",
  "g30/7ffffffbfffffff2e7fffff7g16/e6fffffffafbeeefffff3g17/bg136/7ffffffffbfffbf3ff3g14/",
  "bffbg21/7fbbfffffff7fffffbg14/bg140/beg20/b77ffefffffffabfffabfbg27/bbg16/effffeg14/ef",
  "ffe7g17/6ff6ff7g29/7g124/"]

/-- Packed bitset 5 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask5 : Nat := sunMask% [
  "g95/dg11/dg12/dfffd7g13/7fff7d7ffdg48/dd7fffdg19/bfffbg17/dfffffff7g39/bg11/9f7fffdg13",
  "6/b3g53/bg17/bg43/7fffff7fffff7g21/bg35/dg28/7g23/dg199/dbfffdfbfffbdg65/dbg11/bfffbff",
  "ffbg12/bffffbg80/bffffdfffb9fffffbg10/7g20/bg68/77fffffff7g11/7g92/9bfffffdfffff3fbg32",
  "/ddg17/dfffffdg71/bg17/3g16/7g137/5dfffffffbfffbf7ff7g23/3g47/9dg143/bg34/d9g48/dffffd",
  "ffffdffffffff7ff7fd7g17/7ff7g31/d7fffdg120/"]

/-- Packed bitset 6 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask6 : Nat := sunMask% [
  "ffffffffdg11/dfffd7g29/7ffffd7g28/dffffdffffffdg17/dfffdg14/77ff7d7ffdffffffff7ff75g18",
  "/dg16/ddffffdg19/b9ffbffffffffdfffbffffdfffffff7g23/3fffbbfdfffbf1ff3g11/5fffffdg19/bf",
  "ffbbfffbbfffbbfbffbfbfffffff7g10/bbbbbbfbfffbfffffbfbbg21/bbbbbbffffffffbbbg13/bfffb3f",
  "fbg44/bbfbffbff3g13/bbg43/7fbfff7ff7ff7fb9g10/d5dbffb3bg15/dg17/9f9fffffffffdg10/ddfff",
  "ffd7g15/7fffffffdg51/dg131/dg12/bffdffffdffbbfbdg11/dffbf9g20/dg27/dffbfffffffffbfffbb",
  "fffbfffffffbffbfbfffbbg19/bbg16/bffbg12/bg14/bffbffffffffb9fffdfffb9ffbbfbffffffff7f7f",
  "fbff9fffffffdf7f5dfbfbffdffffdff9bffdfff7g38/bbffbffff33ffbbfbf3fbffbfffbbb3fbffffffff",
  "bbbbbbg18/bfff3g12/bbbbbbbg34/9bfffffdfb7ff3fbg14/35f3ff3ffffffffbffdfff7ff7fffffffffd",
  "fdfbffbdg36/bfffffbf3g20/7fffffbffffffbfbfffffff73g17/bg136/5dfffffffbfffbf3ff3g14/b7f",
  "3ffffffbf7fffbffffffff5f3g14/bg14/9dg128/9fffffffffbffffbg16/59bfff7g11/d9bf9g45/dfffd",
  "dffffdg11/77d7g10/df7f75f7ff7fd7fffdg24/dg125/"]

/-- Packed bitset 7 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask7 : Nat := sunMask% [
  "ffffffd7dff7d7ffd5dfdfff5ffff5ffffff57dfffd75ff5fffffff7ffff57fff7g19/7fff5d77ffdfffff",
  "fdg16/7c7ffdg14/76fffc7ff4ff74f65ffdffff7ffeee76ffeffffffdfdfddg11/dd75ffdg18/dbbff39f",
  "ffffbe9ffb1fdff5fbbfffffffffdffffeffffffbbfffeffffffbafff91f9ff13efffffffff5dafff8ffff",
  "ffbffffdffffffdbfffb8af88b8ffa9f9f1af1fffffffabf8fe67fef0ab9817affaf133df1fa988f33bbf3",
  "bf988dffbb918218a9g18/effbf6affeeaffaaaf3faafbff6abfffaaag10/bbf3ffaaffffff3afaafaff3b",
  "b33f7fb7ffffffff7g22/799fbg12/779bfff7ff7ff7fb9fffffff7fdd5d3ffb3fffffffbf999ff7ddff37",
  "db9df7ff5df7f93bffffffbfbdfdffffffdfddfff7fd5g15/7fffdfdfdfdfffffdfffdfffffff57fdfffff",
  "fff5f5dff775f7fffffffdfdg13/dg115/dfdfff8ffafa9f9bffdfcefdfbaaff8b8ffffffffcdbfbf9g12/",
  "bf9bfddfdg27/9bfbfdfffffff3fffaa3fa6fffffff3ffafbf7fbbfaffaafffffff7ffb3b33ffff67feg11",
  "/bbffffbaffffb3ff3fb2affffffbbfbbffffffffb99ffdbf8b9ef9abbffffffff3e3ffb9f1fffffffcffc",
  "5cfbfa3e4bbef8fbd8ff5f5d5def98ddg19/bb9fdffffffcb8bfaf3fe00bf9bdb138afffbfebffffffff7e",
  "f76039a127ffe6e032ef0ffffff1b5b3f3f0a0ff7fbfb930a28ffffff9bbfbdfffffffbf9fbffffffffeb8",
  "bff6ef5f36e7ffbffffff6f64ffe922f3fb3ffffffffbe988f77ff7f76a05f7ffd5f3f93dg18/eaaffffff",
  "fffeeffaabfffffff2e3faaae2fff6ffefffff7fafe2fffffffabaeaefb3f33ee6e6fffffffeefefag133/",
  "2ff0dfffffffafffff2ef3ffffffff64f6ef2ef2ffffffef2fffefffffff35f1ffffffff7fffffaefeeg10",
  "/9dg114/e2afffaaff0cee8feff2fffbfaefbfaaaf8ff6cf6fe6ff8832ff6fffffffeaef88339f9ff6cf1g",
  "20/bg17/afbaeeeefaaf36bf3ffffffe2eb2ffffffffaeb33f2fb2ff37ffbfeefag14/7fbf7f27ffag120/"]

/-- Packed bitset 8 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask8 : Nat := sunMask% [
  "g11/7g25/7g17/7ffff77g58/eg18/76fffe7ff7g14/7fffff7g54/bff3ffffffbfbffbbffffffbbg38/b3",
  "fbff3g24/bg17/bfffbbffffffbf3bfbfffffffbbfbfffffffbbbbbbg13/bbbbg19/bbbbbbg23/ebffffbf",
  "faeefbfaefbff6effffag15/7ffeefffffffffaffaff7ffbg39/bfbg13/7fbfffffffff7g16/7g38/bfbff",
  "ffffbg21/7g15/7g27/7g11/7f7g153/effafafffbfffffefffbaaffefag12/bfbg49/bg15/aaffeefffff",
  "ffbffbfbfffbbg25/eg27/bg13/bbffbfffffffffbfffffffbbefbafbffffffff3e3ffbbf3fffffffeffef",
  "fffffff6bfffffbfbff7f7g41/bffafffebebfbbfbfffefffbffbg13/bbbbbbffffffabfffaffffffbffbb",
  "g13/bbbbbbffffffbbffbg21/efafff6effff6efffbg12/efafffff7ffffffffbefafff7g16/bffbg21/eg",
  "13/bbbfffffff2e3fffef3g16/e6fffffffffaeaeffffb3g17/bg136/bffffffffbfffff3ffbg14/bffbg2",
  "1/7fbffffffff7fffffbg14/bg127/efefeffffffffbeg15/effffa77ff7fffffffebefea3fbg28/bg21/e",
  "efefeeg12/e7eg10/eeffff6ff6ff7ffffffeg16/7fff7g126/"]

/-- Packed bitset 9 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask9 : Nat := sunMask% [
  "g36/77g22/77g29/7g71/7fffee7g29/7g63/eg11/efffffffeffff7ffff77eg11/efffeg203/7g31/7g17",
  "/7g11/7g16/7g24/7g11/7g76/7g11/7fffff77g172/eg10/eg87/effffffffeg23/eg107/7g11/7g170/e",
  "g87/eg39/efffffffefeg20/eefefffffffffeg167/7g41/7g137/7g17/6g17/6g11/7g16/7g60/7g11/7g",
  "17/6fffff7fffffeg17/7fffff6fffeg120/"]

/-- Packed bitset 10 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask10 : Nat := sunMask% [
  "fffffff7dff7g12/dffff7ffffffffdg16/7ffffd7g28/dffffdffffffdg17/dfffdg19/dfffdfffffffff",
  "dg21/dg16/ddfdffdg19/bbffbbg16/5g36/bffff9bffffbg11/5fffffdffffffbg12/bfffbbffffbfffbb",
  "ffffff7fffffffbbfbfffffffbbbbb3fbffffb3fffbfbbbffffffffbfbbbfffffffbbbbbbg24/bffffbffb",
  "g17/bg27/bfbffbfffffbbfffbg34/9fbg13/7g11/7fb9g10/d5dbffb3g16/dffb7fb9g10/9fbffffffbff",
  "dg10/ddfffffd5g19/dfdfdfffffffdfffdfffffffdg11/dffdfff75f7fffffffdfdg131/dfffdffffbfff",
  "bffdffffdffffffdf9fffffffffdffbf9g48/dffbfffffffffbfffbbg41/bbg19/bg11/bbg13/bbffbffff",
  "ffffb9bffdffff9ff9bfbg13/b9f9fffffffdfff5dfbfbbfdffff9ffffffdfff7fff9bdg32/bbbfbf7ff7b",
  "ffbbfbf7g22/bbbbbbg18/bffbffff3b3ffffbfbbbbbbbffffffbbbfbg22/b9bfffff5fffffffbg14/37f3",
  "fb3ffffffffbfbd9fffffff7ff5ffffff5fbffbdg49/bbfbg14/bffbfffffffbbbfffffffbbg17/bg133/7",
  "ff5dg31/bff3ffffffff7g14/3g14/bg14/9dg115/bg12/9g31/d9bbg11/bffd9bfffffffdf5g20/bg41/7",
  "g14/77f7ff7ff7g154/"]

/-- Packed bitset 11 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask11 : Nat := sunMask% [
  "fffffff7g10/dfffff5ffff5g30/57g23/7fff5fffffdffffffdg17/cg47/eg11/dg16/dfffffdg24/dfff",
  "fffefffffffff5g37/efffddfffff7efffffffff5fefffcg11/dg12/eefcg11/ef7fffffffeg11/efffdfe",
  "ffff57fffffefcg11/cfdfffff5g101/7g33/dg15/7g11/7g13/dfd7g14/dfff7fdfff7fffdg33/dfff7fd",
  "g32/dg11/57g10/dffdff77g153/efffffffffeg87/7ffffe7feffffffff7ffeg11/eg14/77ffff67g33/e",
  "g21/dg41/dfdffffff5g11/dg10/dg21/dfdg13/7fefffffffff7feg23/efffffefff7g19/eg97/cg11/df",
  "ffffdfffffdg30/eefffeg31/efeg171/7fffdg67/7fffffffffeg126/efffffeefffcfffffffeg22/eeff",
  "fc7eg23/eg41/efffeeffffeg13/7g17/6fffff7fffffeg17/7fffffefffeg120/"]

/-- Packed bitset 12 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask12 : Nat := sunMask% [
  "ffffff74f5ffecfcfc54f4fcg12/c4fffff5fff54ff4f4ffffff55f5f546f4f4ffffffccfcfc55fff544f4",
  "fdffffff44fdfff7fffdfff7fffffefcg18/d7f7ffc7f6f4cffefde7fff4c7f6fdd7f6f4d7f6f4ffffffd7",
  "fff5d7f6f4ffffffd7f7f4ffffff5dffffddfdfdfcfdfcfcf4f6g12/5ffcfcffffffdcfcfcffffff5efcf5",
  "7cf4f47efef65dfff5dcfcfcffffff5cf5f47dfff5ddfdffecfcfcffffff66f6f6ffffffecf4ff44f4f6fc",
  "f6f4ecfefe44f4f5ffffff44f4f445f4f455fff546f4f4ffffff77f7f7ffffffcff5ffdffdffeff4f6cff5",
  "f6ffffffcfffffcff4f6cff4fffff6f6g11/6fff6f6cff6f6dffff7eff4f6g13/5fffd44f5ffccfcfff6f6",
  "fe66f6feffffffc4f4ff44f4fe44f4fc44f4fc5ffffd4ef4fffffffff5f7fd77ffff66f6ffffffff44f5fc",
  "f5ffff5ff5ffccfcfe46f4f74cf4f6fffffff4f5ff54f4f644f4f6ffffffccfcff46fffe44f4ff44f4f655",
  "fff75dg10/44f5f6f5fff5c4f5ffccfcfcccf4f4c4f4f4ffffffe4f4ffe4f4f4c4f4f6c4f4f4f4fcf5ffff",
  "ffc4f4f4c4fffcd5fff5f4fef4ffffffc4f5fc75ffff46fdffeefefe56fcfc44fcfcffffffc4fcffccfcfc",
  "44fcfccdfcff45fcfd46fcfc44fcfc44fcfe55ffff44fcfcffffff46fffc7ffff7f7f5ffeefcfeffffff66",
  "f6f6ffffffcff4ffe6f6f646f4f646f6f646f4f7fffcfef6f4f64ef4f75ffff7cef4f6ffffff46f5f677ff",
  "f755f5ffddfdfd55f5f5g12/d5f5ff55f5f575f5f5f5f5f5d5f7f5dffdfd55fff555fff555fff5g12/55f5",
  "f575fffdf4f5ffcdfcff64f4fc46f4fcg12/66f6fe45f4fc44f4fe44f4ff46fcfc44f4fc44f4fcffffff44",
  "f4fcffffff44f5fefdfffdddfdffcffffccffcfdg12/ccfcffccfdfcddfdffddfdfdffffffcefcfcccfffc",
  "ccfcfcddfffdccfcfcg13/5fff7c4f5ffffffffd5f5ffe6f7f6g15/6fedff5f7e4f4f7c4f4fff7f6f6c4f4",
  "f6c4f4feddfff7c4f6f7ffffffcff5feg108/75fff54ff5ffddfdfd45f4ff45f5f4g12/45f4f445f5f445f",
  "4f445f4f5cffcfc4df4f4c5f4f657fff76ffef6g12/7ffff54fffffeffffe4ffff44ffffcffffffefffffc",
  "ffff44ffff4ffffff4ffff54ffff44ffff44ffff47fffffcffffcffffff4ffff475fff5e7ffffccfffc55f",
  "ff544fff4ffffffddffff44fff644fff4c4fff56ffff7ffffff44fff4f4fff655fff554fff5g25/efefe6f",
  "f6f666f6f6fffffff7f7ff66f6f666f6f666f6f677f6ff66fffeeefefe66f6f677ffff76fff6ffffff66f7",
  "f6f5fffd4ff5ffdffdfd4ff4f455f4f4fffffff5f4ff45fcf445f4f445fff445f4f5f7f5f545fff44dfcfc",
  "5ffff575f4f4ffffff55fff4"]

/-- Packed bitset 13 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask13 : Nat := sunMask% [
  "fffffff5fdffffffffddfdg15/5fffff7fff5g12/d5ffffdffdf5g13/dfff5f5fffdffffffddfdfff7g13/",
  "eg27/7fffdffffffe7fffee7ffffdffef4dffefcg11/df7fff5g18/7dffffddfffffefffffffff6g12/5ff",
  "ffcfffffffefffefffffffefff5fcfff47efff7fdfff5fcfffcfffffffdfffd7dfff5fdfdffecfcfcfffff",
  "ffffef7fffffffcfeg14/eefefe44fcf7ffffffd4fef645fcf5fffff5f6fff4g24/dffdffffffffdg46/7f",
  "ffff7dffff7fffff7fffff7g13/5fffdf4fdffcdfcffffffff76fefefffffff4fefffcfffeffffff6ffeff",
  "ffffff5ffdfffffffff5fffdf7fffff6g10/ddfffdfdffff7ffdfffcfcff46fcff5cfefffffffff4ffff74",
  "g16/ccfdffffffffd4fcff44fdfffffffffdg11/dfffff7fff7ecffffccfcffecfcf7d4fef7fffffff4fef",
  "fe4fff7fffffff7fffff6fef7ffffffccfcf7ccfffff5fffffcg10/ddfdg17/efefffffffffefeg17/eg27",
  "/efeg30/7ffff7f7fffffffefeffffff7ffef7fffffffffefff7fff6ffffff77fefe77g13/ef6fffef7g11",
  "/6g13/7fff775fdffffffffddfdg15/5g17/7ffffddg10/d5fff5fffffdg18/dffdfdf5fffff5fdfffdfcf",
  "ffdfcfff7feg15/7g11/7fefff5fcfff7fcfffdfcfff5fcfffffffff5g11/dfdfffffffffdg10/cffeg15/",
  "dfffffffffcg18/dffefcedfffccdfffdfdfffdfffffcg13/dffffeg11/ddg27/efffffffefeffcefcffff",
  "ffffccfcffcefcfffdfffffeg10/dg113/75fffdffffffddfffdffffff55fffeg12/55fffcg18/dffffcfd",
  "fffcfffffff7fffffffffeg18/6fffffeffffe6ffff6fffffeg30/6fffff6ffff6efffff6ffff7g24/75ff",
  "f5e7ffffecfffc75fff7f4fff4fffffffdffff64g10/e6ffff6ffff7fffffff5fff4f4fff7fffffff4fff5",
  "g25/efffeeffffe76fff6fffffff7fffff6fff6fffffff6fffe77fffff6ffffeeg11/7fffff6fff6g13/5f",
  "fffefffffdffffdcffff7d5fff4fffffff5ffffcdfff4ffffffe7fffec5fff7f7fff5c5ffffcffffdfffff",
  "df5fff4ffffffddfffd"]

/-- Packed bitset 14 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask14 : Nat := sunMask% [
  "fffffff5g10/dg24/7fff5g12/d5g23/dfff5g65/dg11/eeg11/dg41/7dg21/7g12/dffffcg11/efffffff",
  "efff5fdffff7efff7fdfff5g13/dfffdfffffffdg19/ef7fffffffeg22/44fff7fffffff7ffffddfcfdfff",
  "ff5g42/dg53/dffff7g31/dfdg14/77g11/5g16/7g11/7ffdfffffffff5fffdg18/ddfffdffffff7g30/7g",
  "40/77g34/eg16/7g15/effeffff7g30/eg56/eg87/7g16/7ffef7fffffffffeg15/7fefe77g21/7g31/dfd",
  "fffffffffdfdg15/dg22/ddg10/ddfffffffffdg18/dffdfdfffffffdfdfffffffffdfdfff7feg15/7g13/",
  "efff5g11/dfdfffffcg21/dfdfffffffffdg10/dg28/cg18/dffffcffffffcdfffdfdfffdg24/eg40/efff",
  "ffffefeg20/eefeg159/dg17/5fffeg37/7g136/eg11/7dfffffcfffdfffffffdfffffdg11/eg17/dfffff",
  "cg53/6fff7fffffff7fffff7g11/6fffff7fffff6g17/7g40/dffff7d5fff7fffffff5fffffdfff7ffffff",
  "f7fffff5fffff7ffffddg28/ddffff"]

/-- Packed bitset 15 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask15 : Nat := sunMask% [
  "fffffffdfdffffffffdffdg25/5g12/ddfffffffdf5g13/dg82/eg10/6fffffeg36/7dfffffdg15/6g12/7",
  "ffffdfffffffeg11/efff5fdfff47efff7fdfff5g13/dfffdfdfff5fdfdfffcfcfefffffffffef7fffffff",
  "dg16/eefefe4cfcfffffffffcfff67dfcf5g39/dffffffffdg84/dg11/dfcg21/cfffffdg10/7g11/7ffdf",
  "ffffffffdfffdg19/dfffdg123/dfffffdf7dg14/eg23/ef7fffffffffcf7eg46/efffffffffefeg45/efe",
  "g30/7ffff7g11/eg21/eg17/eff7g14/efefffff7g31/dfdffffffffddg17/dg22/ddg11/dfff5g27/dfff",
  "dfffffdfdfffdfdfffdfdg39/dfdfffffdfffdfdfffdfdg21/dfdg20/dg47/dffffcfffffddffffdfffffd",
  "g234/7g23/5dfffeg12/7dg22/dffffcg144/7dfff5effffffcfffd7dfff7fcfffdfffffffdffff7g12/ef",
  "fff6ffff7fffffffdfff7fffff7g48/7eg21/7fffffffefffe7ffffffefffffeg35/dg21/7fdfff5ffffff",
  "fdfffffdfff5g13/dfffffffff5fdg15/dg13/dfffd"]

/-- Packed bitset 16 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask16 : Nat := sunMask% [
  "fffffffdf5ffffffffdff5g15/dfffffdfff5g12/ddf5fffff5f7g13/dfffffdg11/dg13/7g35/7g14/eff",
  "6fffff6f6g17/7fffff7fffffffff7f7fffffffdffffddfdfffffdfffdfcfeg12/7ffdfdfffffffefeffff",
  "fffffefef7fcf4f47ffef7fdfff5fcfffefffffffdf5f57dfff5fdfdffedfcfcfffffffff6f7fffffffdf7",
  "g14/eefefeccf4fffffffffcf4ff6dfcf5fdfffffffff6g24/dffdffffffffdffdg17/dg13/7g29/7g30/c",
  "efcg21/ef6g14/7fffffdfffffdff5g11/7fdfffffffeg10/7ffffdg13/efefeffffffeffefefffffffeg2",
  "3/efefffffffffefeffeeg40/cffcfffff5f7cffffefffffffff6fffffdg11/7fffffef7fffffffff4f6eg",
  "10/7fffffefffffffff7g17/efeffffff7ffefeg27/efffffeg11/efe7ffeg20/7fffff7ffff7g18/7ff6f",
  "6fffffffffefffff7f7fffffffefeffdeg11/ef4f6fff4f7fffffffeg10/7ff5f7fffff77df7ffffffff5f",
  "f5g15/df7ff7df5f5fffffffff7f7ddg11/dfff55ffffffdfff5g12/7df5fffdfffffcf5fffdfdfffff5ff",
  "fff5g17/7fffffffffefffffcf5fffffdfffcf5fffef7fffffffffcg11/df7fffffffdfffdffcffffcg27/",
  "dg20/cffcfefffffddffffdfffffdfffffeg228/7g11/ddfdff5fffff4df5f4g12/7df5f7g18/cffcfefff",
  "ffffdf4g32/6fffffeffffe5ffffd4ffffcg17/dg12/cfffffdffffeg11/dg18/7ffffd7ffff5eg10/d7ff",
  "ff56g17/7ffff7g11/7effff7g11/7fffff7fffff7fffff7g36/6ff6g11/7fffff7f7ffffff6ef7f6fff7f",
  "ffefffffefefe6ff6f7fffffffefff6ffffff7ff7fffdfffdfff5fffffdfdfff5fffff5f5fffffffdf7fff",
  "dfff5g11/7fdf5f7fff7f7fdfffffffdfffffff5fdg11/dfff5"]

/-- Packed bitset 17 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask17 : Nat := sunMask% [
  "fffffffdf5ffffffffdff5g21/dfff5g15/7fffff5f7g13/dg31/7g35/7g17/7fffff6f7g49/dg15/eg12/",
  "7ffffdfffffffeg11/efff7fdfff57ffff7fdfff5g13/dfffdfdfff5fdfdfffdfcfefffffffffeffffffff",
  "fdf7g14/eefefeeef6fffffffffcffff6dfcf5g39/dffffffffdg98/cg21/eg16/7g14/5g11/7fdg23/dg1",
  "23/dfffff5f7dg14/6fffffdg11/7fffffef7fffffffffcf7g11/7g35/efffffffffefeg51/eg26/7g38/e",
  "g15/efefffeg11/ef6fffffeg20/7ff7fffffff77ff7ffffffffdg18/dffff7dfdf5fffffffff7f7g13/df",
  "ff5dg26/dfffdfffffdf5fffdfdfffffdg23/7fffffffffefffffef7fffffdfffcfdfffef7g21/dfffffff",
  "ffdg11/eg48/dffffefffffddffffdfffffdg234/7g23/ddfffeg12/7df5f7g18/dffcfeg42/6g11/5g10/",
  "cg17/dg12/efffffdffffeg11/dg18/7fffff7ffff5eg11/7ffff7g18/7g16/7fffff7g11/7fffff7g78/6",
  "eg17/eg28/7ffffffdg27/dfffffffdg21/7fffff7fffff7fdg15/dg13/dfff5"]

/-- Packed bitset 18 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask18 : Nat := sunMask% [
  "fffffffff5ffffffffdff7g21/dfff5g15/7g21/dg67/7g17/7g25/7g15/7f7g12/ddfdg11/cfeg12/7ffd",
  "fdfffffffefefffffffffefffffdf5f57ffff7fdfff5g13/dfdfdfdfff5fffdffedfcfcfffffffffeg26/e",
  "efefefefefffffffffcffff6dfcf5fdg34/dffdffffffffdffdg61/7g30/cffcg38/7g28/dg23/dg131/7g",
  "41/7g11/6g11/7g35/efffffffffefeg33/eg17/eg26/7g38/eg15/efefffeg11/ef6fffffeg20/7ff7g11",
  "1/dfffffef5fffdfdg11/dg17/7fffffffffefffffff7fffffffffcf5fffeg352/7g17/5fffffcdfdfeg36",
  "/cg12/dfcg32/6g11/dffffdfffffeg53/dg23/d7ffff5eg17/eg17/7ffff7g17/7g11/7fffff7fffff7g7",
  "2/6eg17/effff7g30/dg71/dg15/5g13/dfff5"]

/-- Packed bitset 19 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask19 : Nat := sunMask% [
  "74645444447f666efe4f44ff54465efffffff6f45c55d555464474666676e6e77e464454e6f6ff5444f5f4",
  "4455ffffff5f567cfffffff4c4f444c45f444cfd4444f4g19/4c454df5555666676e6667646f454ccccdcf",
  "cccfdf44455ffffff76fe7e555555feccdc5fd45f54fcfc54f4f655c656fffffff4c45d5fe554f6c45f76e",
  "ef6f6e676f6c454f5d55554d4f7f4c455ffffff5fd55d5cc454f444f4c5cfdfcc4cfcffffffd446d6fffff",
  "ff555dd44e4d44644d46666f6e666f66666f6f4cfd4444cf5f44cf7ffffff5cd5dc4544f6f4ecf466feff4",
  "46cff4c6cff546ff6fffffff46cfcf4g10/e66efeg12/ec6eff446cf5fceefdffffff567cfc446cf476f67",
  "6ffffff44fcfc66f6f654f656fffffff4f45df4f45446f454f6fe76e6f6767ff5f5e4f454f5f7f5fff455f",
  "fffff54f4fcccfcdcffffff54cc5fc4ccfc44c4f454c656fffffff4c45c75df5566cc5466e676eeeffefff",
  "fffc4e5df44f4fff4c655fffffff6f67effffff7f447e4f465f4f4dfe4f44f65f465effffffff445e4fc45",
  "6cfccde7f777fef6676ff4c5fcf4456ffffffff46f7g12/5f4f5effffffefeeffefeffeefeffeffeefefff",
  "fffffeefeefeefeffffffeffefeffffffeffefeffeefeffeefffffeg11/effffffff7444d47666fff4cdfc",
  "7444f45c46d7fffffff44ddcffffff5644d4f66ef6feefffdfccdcd444d4fffffff444f5ffffff54f4dc54",
  "44f474f47e44f47f557dfdc46cff546e76g12/44ecf4466474666676eeeffeceecffc47f744664g14/5474",
  "fcceecfcg109/cdedeccdfdfccfefeccdeffdcdedefffffffcdedecedfdecededeg12/dedfdeccdfdfccde",
  "fffcfedg13/ccdedefeeeffeeeeffefeefeeeeefeffeg10/eeeffffffffefeeffeeeefeeefefefeeefeeee",
  "effeeeefffeeefffffffffefefeeeeffe764454666f7f464cfc4644f4766676fffffff6f45d4fc4544656f",
  "5666e76e6667657f7f7ce44544644f5f64455ffffff56745c464574755d5f454c5g13/55ce56fffffff54f",
  "5f45cc54476c5fffffffe76e764f4c5cc5fc5ffffffff76c75ffffff5f5c7f554c547444d444f4ff444cfc",
  "4444f5f446f6fffffff44cdf44c4d7d755d56666f6e666fff644d4c444d54444f5f446d7ffffff5454dc44",
  "44d47c5f556f7f7f4cdffd4c5ff5dc5f57fffffffc5f7d4fdf554e5fd7fefff7fe7ff7fe5ffffc5f554f5f",
  "f7fc5fd5ffffff5d5f5dffffff77667666667ff66efeffffff766676fffffff7777f77f77777f777666676",
  "f7f777666e7eeefffefffffffeeeffffffff76f67e666676755f555f5fff555ffd5f5ff555ff57fffffff5",
  "5f5d55df55777f77777f77f77f7757df55dd5f5fdddffdff7f7fffffff557ffd555f55"]

/-- Packed bitset 20 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask20 : Nat := sunMask% [
  "ffffffdf57ffffffffcf76ffdffefefffffff6f6fcd5d7f5effef6g13/6f6d4e6f6ffd456f7f577f5g19/7",
  "f4fffffffff44cg27/4f474dff57fe6f676ffffffd7f755ddfdddffffffffd55dg12/d57d55ffffff5ffff",
  "f74fefe54f6f6ffc6f6g12/5ff776fff65f76fef6fffffff6ce56f7f77754fff7f5d757g12/5cee56f544f",
  "4dfdfffec4cfefffffff446f7fffffffd57ddffffff46ffd466f6f6g13/4fff6ccccfdf5ddf7g21/dfffff",
  "ffff57dffdd7fffd5fff7fffffff7fffff5g11/7g17/dffffd57ff7fdg17/5fdf7fffefeffffffecfcffff",
  "ffffdcfefffffffffcffddfcfcfccefcdcfefefefffffffffdfffdfcfcfdfffdffffddg12/ccfffcffffff",
  "7feefff6eefef6e6f67ee6f6fffffff6e67e77ff7766ff76g19/6f7ff66f6fff7f777g18/7f6f7fefeeff6",
  "f6fff6f66f77fe6g10/66ffffe6f7effefffff77g13/eff6g10/77f7g12/7f6f7fffffffffefffffeffeff",
  "efffffeefeffffffffefffffeeg31/effeeg26/7ff6f6fff6fff7fffeg23/effffff77f6f6f7fef6g15/6f",
  "eg25/7fef6fffffffff5ffffffffddfdff5d7ff7g12/ddfdfd7ff575g48/dffdfdg109/ddedecfffffedfe",
  "fecfdeg15/ddedeffdffedfffdg13/dfdffeedffdfcddffffdg17/dfedffffeg14/eefefeg30/eefeg159/",
  "55fdg20/5fff6fffffff5ffdff5cff4f7ffdg15/7fdcfdffdffffffff7g17/56fd7g108/7dff556fffff6c",
  "dffd7ddffffcdff7fffffffddf7defdfff6effd7fefff7fffffffedffffcffdd7fdff7fdffd5g20/effeff",
  "fffffe6ffeffffff7667f6fffffff7777f77f77777f777f6f776ffffff666fffeeg28/eeeffe755fff7fff",
  "ff7f5fff5f5ff755fff7fffffff55fff5ddff777fff777fff7ffffff57dff7ddffffdfdfffff7g15/557ff",
  "7"]

/-- Packed bitset 21 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask21 : Nat := sunMask% [
  "fffffffff7ffffffffdff7g17/7fffffff5fffff7g15/7f5ffffffddf7fffdf7fdg72/effff6g11/7g42/7",
  "ffffffdg15/6g12/7g12/eg11/efff7fffff77efffffdfff7g13/cfffefdfff5ffffffecfcfefffffffff6",
  "f7fffffffdf7fffffffffefffdg19/cfff6fdfcfffdfdf7g33/dffffffffdg80/dg14/ecfcg21/cfffffdf",
  "dg23/dg32/ecfffcg108/7fffffefffffeffffffff7f77ff7g11/6ffffffffeffefffff7g14/eg14/7f7g1",
  "2/7g22/efffffffffefeg78/7g47/7ffffffffeg17/6g41/5fffffffffdffff5ffff7g13/dfdfd7ff5f5g5",
  "1/dfdg120/effffeg21/effffffffdg17/dffffeeg89/eefeg187/6g13/dfff5g23/cg144/7ffff56g11/7",
  "g10/7g18/6ffff7fffff7g17/dg11/7g31/efffeffffff7eg22/7ffffffefffeffffff7effffeeg35/dfff",
  "f7g11/7fffff7dfff7fffffffdfffffdffff7fffff7ffff7g11/7fdg28/7dfff7"]

/-- Packed bitset 22 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask22 : Nat := sunMask% [
  "fffffffd557fffffffdf77g17/dfdfdf575dff575fffffffff77fffd5f5ffffffdd55f5fdf57dg27/77fff",
  "ffffee66f6g21/777fffffffe6676fef677eef6f6fffffffeefffff77f7g14/7777ffffff7fff5fdcfcfe5",
  "ef7f6dddefeffffffffd45f7ff577fef45ffefefffff777fef6f6fffddf7ffef7fcf657g13/ddddffdf5f5",
  "edffdfccfcfefffffffef6f7fffffffdf7ddffffff4efffdeefefeeef6f7fffffffcffd66cfcf5fcfcg21/",
  "dfdffffffffddfdffffffffddfff7g26/7g28/dg17/dfdg17/cg24/dffffdg14/effffffffdfdeffcfefff",
  "ffdfffeg14/efffdcg112/7fefeeffffeffeff6ef6g14/6efeffffffeffefeff7fffffef77ff6effeffef6",
  "ffffffff6ef7g14/7f7fffffffffeffffffffeffefffffeefeffffffffeg42/efffffeg20/7ffffffeg40/",
  "7efffffefefffeg11/ef6fffffffffef6g14/7ff7fffff7ff7ff5ffffffffdfffff5ffff7g12/7ffff77ff",
  "5757ff777g18/dg26/dg114/dfffffdfcffffeg21/edeffffffdfffdg13/dffffecfffdfcffffffffedg17",
  "/deffffffefeeffffffffeeeefeg30/eeeefeeefeffffffffeefeffeeeefffeeeg152/ddfff6fffffffd5f",
  "ff7dfdf5cffcdfffffffeffeffcffcfcg14/7dg14/7f7ff6ffffff6cg10/4e5ff5fdfff6fffffffc5fdfff",
  "ffffdfffd5ffffffee7fffffdff4ccffdf4ffff5fe7ff7g12/7d5fd57fff556fff7fffffff7fdff5g14/df",
  "fd7fdff56ffff7fffff7fffff7ffdfffffff55ffdff7ffffd5g42/7e6g11/7f7f7fff7f7fff7f6e6f7ffff",
  "f7fef6fffeeg35/dffffff5g11/7ffffdfff7fffffffd5f7g11/77g14/dff5fdff7fffffffff7g16/d5f75"]

/-- Packed bitset 23 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask23 : Nat := sunMask% [
  "fffffffdf5ffffffffdff7g31/7fffffffff7fffff5f5ffffffddf5fffdf5g29/7g35/7g17/7fffff7f7g1",
  "5/7g17/7f7ffffff7ffffffdfdg11/efeg12/7ffdf7fffffffefefffffffffefef6fffdff7ffefffdf7f7g",
  "13/dfdfffdfff5fdffffecfcfefffffffff6f7fffffffdf7g14/eefefefef6f7fffffffcffff6dfcfffdfd",
  "g35/dffffffffdg80/dg17/cg29/dg23/dg32/effffcg131/7g24/eg23/effff7g11/7g35/efffffffffef",
  "eg51/eg26/7g47/7efffffefefffeg11/ef6g26/7ff7ffffffff7ff7ffffffffdfffff5ffff7g12/7ffff7",
  "7ff5f57ff7g47/dg122/effffeg30/dg17/dffffeefffffdg28/eg240/ddfff6g12/7dfdf7cffcg14/cffc",
  "fcg15/dg128/7ffff56g11/7ffff7g23/d6ffff7fffff7fffff7g11/5g11/7g42/7eg16/7fffff7fffff6e",
  "g16/eeg35/dg23/dfff7fffffffdg15/7g17/7fdg29/dfff7"]

/-- Packed bitset 24 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask24 : Nat := sunMask% [
  "fffffffdf5ffffffffdff7g26/dff5g11/7g14/ddfff5fdf5g29/7g35/7g17/6ffeg20/7g17/7f7g12/dff",
  "cfefffffffffefefffffffffefffffdf7fffffffffeg17/dff7ffff7g21/dfffdfff7fdffffedfcfefffff",
  "ffffeg26/effefefff6fffffffffdffff6dfff5fdfdg32/ddfdffffffffddg59/dg37/cg56/effefefffff",
  "dg149/efffff7g41/7ffffffeffff6g47/efffffffffefeg51/eg26/7g47/7ffffffefefffeg11/ef6g26/",
  "7ff7ffffffff7ff7g32/7ffff77ff7f77ff7g506/ddfffeg18/cffcg11/effcg47/6eg10/dffffdfffffeg",
  "31/eg10/ceffff5ffffdg18/7ffffd7ffff56g11/7ffff5g23/dfffff7g11/7g11/5fffff7g78/eeg10/ef",
  "ffffeeg35/dg51/7g19/dg29/dfff5"]

/-- Packed bitset 25 in the quad geo1r03pos z certificate. -/
noncomputable def certificateQuadGeo1R03PosZMask25 : Nat := sunMask% [
  "g117/7ffffffffeef6f7g21/7g15/ef6f7eef6g17/7g17/7f7g15/efefffff7fffefefffffffffefffffff",
  "7fff6fffffeg11/6g17/6g26/eg34/dg15/efefffeg14/edfffffdg35/dg11/dg59/dg17/dg19/eg56/eff",
  "ffefffffffffeg145/efffff7g48/effff6g47/efffffffffefeg51/efffffeg75/efefffeg23/ef6g17/7",
  "g49/7fff7f7fff7g506/ddfffeg18/cffeg11/eg158/eg16/5g17/dg11/7g11/7g97/eg10/effffffeg63/",
  "7g23/7g54/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R03PosZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo1R03PosZMask1
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R03PosZMask2
private noncomputable def m5 : Nat := certificateQuadGeo1R03PosZMask3
private noncomputable def m6 : Nat := certificateQuadGeo1R03PosZMask4
private noncomputable def m7 : Nat := certificateQuadGeo1R03PosZMask5
private noncomputable def m8 : Nat := certificateQuadGeo1R03PosZMask6
private noncomputable def m9 : Nat := certificateQuadGeo1R03PosZMask7
private noncomputable def m10 : Nat := certificateQuadGeo1R03PosZMask8
private noncomputable def m11 : Nat := certificateQuadGeo1R03PosZMask9
private noncomputable def m12 : Nat := certificateQuadGeo1R03PosZMask10
private noncomputable def m13 : Nat := certificateQuadGeo1R03PosZMask11
private noncomputable def m14 : Nat := certificateQuadGeo1R03PosZMask12
private noncomputable def m15 : Nat := (sunMask% ["g2160/"])
private noncomputable def m16 : Nat := (sunMask% ["g2160/"])
private noncomputable def m17 : Nat := certificateQuadGeo1R03PosZMask13
private noncomputable def m18 : Nat := (sunMask% ["g2160/"])
private noncomputable def m19 : Nat := (sunMask% ["g2160/"])
private noncomputable def m20 : Nat := certificateQuadGeo1R03PosZMask14
private noncomputable def m21 : Nat := certificateQuadGeo1R03PosZMask15
private noncomputable def m22 : Nat := certificateQuadGeo1R03PosZMask16
private noncomputable def m23 : Nat := (sunMask% ["g2160/"])
private noncomputable def m24 : Nat := (sunMask% ["g2160/"])
private noncomputable def m25 : Nat := certificateQuadGeo1R03PosZMask17
private noncomputable def m26 : Nat := certificateQuadGeo1R03PosZMask18
private noncomputable def m27 : Nat := (sunMask% ["g2160/"])
private noncomputable def m28 : Nat := certificateQuadGeo1R03PosZMask19
private noncomputable def m29 : Nat := certificateQuadGeo1R03PosZMask20
private noncomputable def m30 : Nat := (sunMask% ["g2160/"])
private noncomputable def m31 : Nat := certificateQuadGeo1R03PosZMask21
private noncomputable def m32 : Nat := (sunMask% ["g2160/"])
private noncomputable def m33 : Nat := (sunMask% ["g2160/"])
private noncomputable def m34 : Nat := certificateQuadGeo1R03PosZMask22
private noncomputable def m35 : Nat := certificateQuadGeo1R03PosZMask23
private noncomputable def m36 : Nat := certificateQuadGeo1R03PosZMask24
private noncomputable def m37 : Nat := (sunMask% ["g2160/"])
private noncomputable def m38 : Nat := certificateQuadGeo1R03PosZMask25
private noncomputable def m39 : Nat := (sunMask% ["g2160/"])
private noncomputable def m40 : Nat := (sunMask% ["g2160/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (0, 0, 1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [136489, 5538, 19363, 61765, 134142, 55424, 13783, 31562, 29749, 110144, 22298, 46212, 85620,
    61008, 59591, 141521, 21613, 25519, 81183, 130772, 61054, 86119, 183765, 33904, 31524, 84988,
    33898, 13831, 17446, 62695, 137016, 5970, 61311, 14113, 5998, 54686, 5842, 49316, 34409,
    97547, 6064, 19728, 23599, 24373, 46326, 14368, 1585, 815, 38889, 97511, 1072, 25843, 34596,
    91596, 49727, 158040, 104633, 15546, 92322, 130837, 166025, 165149, 96536, 51061, 23624,
    14039, 149281, 157453, 97534, 66045, 39500, 31307, 34482, 22445, 49360, 62947, 17584, 140087,
    137061, 113805, 171869, 61338, 25834, 80710, 50433, 56087, 50970, 81188, 62421, 96558, 39008,
    97446, 111477, 54615, 162175, 188875, 81852, 71815, 51136, 34259, 144724, 14135, 149152,
    104640, 189691, 6666, 101478, 168488, 95226, 114812, 181600, 101489, 60870, 6393, 184683,
    46362, 19761, 26008, 6534, 86589, 150183, 52806, 90938, 145817, 41008, 92518, 42088, 97892,
    135755, 62145, 40544, 90499, 195820, 124203, 76955, 147914, 51629, 114747, 102211, 153925,
    21773, 87431, 135118, 52596, 135262, 67729, 119615, 68864, 168889, 147833, 199076, 204218,
    35061, 54721, 54845, 141758, 8286, 131161, 30158, 1819, 101742, 149016, 54871, 103961, 97787,
    175456, 72748, 81965, 51645, 51657, 14793, 24577, 15692, 99004, 127789, 92701, 63931, 66236,
    1932, 94808, 150835, 98280, 8729, 126163, 54989, 118122, 155630, 60115, 61570, 137427, 82360,
    165204, 39995, 22923, 114842, 78352, 196652, 174801, 80777, 63296, 63055, 66059, 67042,
    162933, 59791, 153800, 96648, 20631, 9010, 53161, 137307, 70965, 166747, 112000, 140341,
    150598, 47864, 27091, 60740, 49602, 23008, 159514, 9160, 3096, 158376, 2602, 20768, 109311,
    96560, 134452, 159548, 30294, 92722, 99113, 95583, 51450, 41346, 186461, 32195, 8746, 71055,
    91389, 30069, 174049, 134489, 155075, 64307, 19155, 41593, 176877, 93053, 35704, 131222,
    176828, 31871, 113961, 35926, 63395, 41704, 195836, 140279, 47037, 140762, 164858, 82249,
    168856, 22839, 23831, 141891, 161228, 95329, 51456, 80805, 105928, 86232, 153298, 19013,
    98335, 47581, 101663, 82493, 158779, 48089, 24795, 86252, 111903, 27355, 147880, 105519,
    95773, 35488, 53500, 66436, 15290, 20870, 99095, 164795, 64274, 102418, 73554, 15966, 48049,
    66607, 60141, 109417, 203868, 49987, 109425, 116009, 150987, 61609, 42363, 116035, 206210,
    163192, 60193, 64439, 213816, 95392, 9850, 96477, 60238, 112389, 142196, 211176, 116152,
    213832, 204274, 91817, 177473, 132201, 181950, 132223, 99316, 213853, 106346, 109458, 178648,
    142335, 189979, 43037, 213862, 27934, 132387, 156160, 116453, 103576, 213872, 57832, 186142,
    136280, 205154, 33347, 123262, 119326, 28028, 181435, 190785, 16272, 213891, 10626, 95024,
    119017, 74024, 58013, 170608, 149747, 78535, 213909, 165716, 88526, 169516, 185133, 163605,
    43507, 156354, 163642, 213744, 213934, 148808, 86100, 151650, 198303, 179626, 96150, 191558,
    213951, 211134, 195195, 160206, 127182, 213960, 86312, 185239, 43846, 213975, 132915, 176281,
    91439, 192142, 171375, 162342, 130656, 190181, 86360, 112993, 151984, 212468, 44311, 197802,
    177755, 62605, 187886, 37431, 119400, 182357, 142916, 95132, 212544, 89127, 158967, 162022,
    37629, 187911, 133172, 94305, 167425, 123714, 205861, 213998, 214006, 214023, 214034, 182457,
    214053, 133360, 28938, 100326, 200060, 107702, 159307, 33167, 165776, 123823, 28959, 171402,
    136552, 75453, 211448, 178258]
private theorem eq1c0 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 1, 2) (1, 1, 0) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [214071, 130199, 24974, 214086, 107814, 89373, 175274, 172942, 124905, 172989, 113115, 85738,
    90854, 176535, 95196, 123933, 30586, 75740, 100723, 206151, 45086, 75814, 174294, 84303,
    75892, 12371, 5449, 89602, 170360, 154883, 214107, 195641, 204051, 202655, 214112, 214143,
    160882, 193920, 108116, 70304, 111127, 84506, 202022, 71338, 214148, 65304, 143354, 124039,
    171021, 65325, 68401, 111368, 78744, 200636, 170470, 65638, 13022, 166328, 32388, 29457,
    179308, 212852, 171566, 124086, 207799, 103620, 214173, 23417, 45738, 71803, 183304, 173454,
    147747, 175416, 202424, 70622, 101054, 167673, 198686, 65803, 184389, 45839, 134111, 199703,
    214186, 29637, 45926, 103272]
private theorem eq1c450 : m1c0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 1, 2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 1, 2) (1, 1, 0) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [5502]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 3, 4) (1, 1, 0) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5502]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 1, 4) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [19406, 17145, 19390, 46008, 101213, 13843, 50876, 134215, 25193, 96620, 25483, 49244, 130732,
    19450, 50359, 339, 136947, 187347, 78901, 84965, 33257, 61066, 71894, 130527, 33869, 62756,
    19428, 180222, 46049, 86542, 50849, 21905, 21951, 71997, 96850, 46476, 34569, 80686, 39311,
    5688, 14236, 46533, 1159, 46463, 34478, 148992, 65924, 136922, 19891, 97644, 87158, 150057,
    54812, 38923, 31726, 54355, 477, 34150, 51161, 14426, 22160, 20061, 71377, 39726, 19857,
    14221, 61317, 31926, 5886, 6409, 24262, 19658, 78143, 135967, 19784, 20087, 6039, 13940, 6054,
    68700, 46485, 39539, 127405, 18904, 21598, 47752, 46936, 1518, 101744, 72607, 115801, 187471,
    14934, 34344, 34549, 54064, 39037, 6026, 22587, 115491, 14070, 31635, 18048, 7023, 137162,
    127798, 35801, 78329, 119806, 34937, 144455, 159605, 63514, 35579, 175601, 41898, 192419,
    154415, 82351, 176792, 105791, 30452, 31064, 76657, 19813, 14282, 46316, 61137, 19639, 97402,
    17569, 19699, 26297, 143656, 46871, 135806, 50573, 97761, 183756, 22465, 26458, 87508, 171978,
    63847, 71588, 118779, 202939, 51726, 159023, 146015, 91361, 114202, 164778, 26783, 166081,
    195257, 101836, 41311, 105998, 15854, 30307, 126152, 137220, 20973, 102343, 98859, 2909,
    120148, 130301, 159409, 26975, 169072, 139971, 8932, 8212, 47173, 6218, 131121, 166548, 49794,
    170726, 76786, 86189, 60909, 154315, 8268, 98009, 90956, 131406, 17664, 122870, 72826, 24596,
    8456, 110835, 82263, 2572, 36468, 53487, 66348, 149576, 164864, 2761, 82404, 141176, 186670,
    102298, 2147, 2180, 73026, 103546, 73515, 47105, 166149, 87836, 47620, 47131, 61567, 51963,
    53619, 155739, 137442, 77493, 86275, 80368, 149631, 9658, 69468, 155943, 149691, 69498,
    110692, 198048, 145184, 60791, 9929, 177513, 214201, 158108, 83016, 203786, 50700, 211107,
    16240, 43411, 142455, 182126, 28142, 129683, 151582, 48478, 115365, 211084, 160273, 189167,
    151982, 11642, 94186, 209596, 58406, 214217, 182316, 113061, 194775, 142976, 62324, 149991,
    5081, 139663, 123745, 121444, 78627, 48754, 166047, 194908, 177869, 187227, 133578, 173008,
    44890, 212560, 75585, 173100, 152370, 115172, 187980, 193872, 65037, 190374, 168185, 211161,
    76200, 118679, 190500, 147656, 32586, 198990, 65739, 100974, 147728, 84805, 181582, 164618,
    76350, 118050, 128073]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 3, 4) (1, 1, 0) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54011, 30712, 45999, 32672, 60427, 30727, 126843, 46044, 101336, 81624, 30768, 25903, 142,
    19411, 76557, 76569, 105243, 72135, 68619, 199040, 56117, 85045, 134179, 34533, 50923, 25625,
    72619, 5794, 38845, 1221, 19944, 66078, 111460, 56015, 183417, 94692, 22495, 141702, 76686,
    96871, 115627, 66132, 17281, 19580, 145740, 46078, 31265, 19719, 21982, 34526, 33578, 144942,
    62868, 174761, 26543, 14648, 33448, 18969, 25317, 81972, 121814, 154206, 68888, 63918, 122936,
    124784, 30331, 93112, 196876, 126271, 171311, 151446, 158824, 127141, 23267, 178070, 210837,
    210933, 52779, 157320, 139198, 195368, 134077, 70653]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 7, 8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [23501, 49196, 60427, 33712, 30727, 150011, 110, 126843, 50808, 78262, 5663, 67569, 134179, 142,
    145740, 14058, 145334, 5906, 76557, 46297, 21982, 31794, 25625, 162880, 68619, 39731, 72619,
    85045, 19719, 34526, 129904, 111460, 103724, 91336, 50489, 7781, 15244, 109223, 93112, 175969,
    77177, 66078, 38910, 119545, 94692, 62868, 67847, 176049, 159401, 121814, 200141, 47851,
    68888, 1888, 112036, 26699, 69174, 68552, 163146, 85236, 42649, 182336, 156775, 44903, 178070,
    157320, 173957, 139198, 118013, 70653]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 5, 8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [24154, 33651, 17154, 30712, 45999, 31245, 17111, 55637, 161531, 76490, 76557, 49196, 5606,
    38812, 31265, 59626, 34533, 105243, 72135, 68619, 199040, 19580, 39196, 125301, 97695, 22041,
    6192, 56274, 164836, 150498, 7781, 188892, 66132, 68888, 1257, 59644, 72223, 126140, 119740,
    26391, 26237, 105368, 121656, 35265, 200141, 70947, 53461, 47851, 161868, 3074, 122936, 85236,
    36629, 190654, 127141, 23267, 75991, 192270, 208660]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 7, 8) (1, 1, 0) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [24154, 49196, 101336, 161531, 54249, 76490, 67569, 31265, 81784, 77177, 199040, 18133, 21982,
    17991, 105243, 72135, 162880, 125301, 39731, 114123, 54645, 22041, 59644, 55819, 26391, 26237,
    154206, 68888, 112036, 105529, 38910, 72223, 98600, 119740, 145417, 176049, 159401, 119062,
    66132, 35265, 82152, 200141, 70947, 53461, 47851, 109223, 73319, 159522, 21673, 71411, 134964,
    73575, 2241, 106733, 36629, 171311, 203557, 127141, 214229, 100661, 23267, 192270, 174722,
    157320, 214247]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 5, 8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [17145, 49196, 46008, 101213, 134215, 126843, 25191, 49244, 25483, 103371, 130732, 33861,
    136947, 187347, 50359, 67569, 33257, 78262, 13771, 180222, 21905, 134179, 21951, 5906, 80686,
    5822, 21982, 145334, 71997, 96850, 134863, 67779, 39297, 65924, 119563, 103724, 38937, 33976,
    162880, 178408, 195226, 46297, 97644, 77177, 17638, 94692, 49443, 39752, 22041, 114797, 39816,
    30842, 14221, 130860, 22666, 18048, 17999, 71543, 113785, 101268, 103751, 19699, 53300, 6054,
    155407, 31794, 47173, 54064, 14520, 18908, 6218, 101261, 92077, 21598, 78141, 47752, 20061,
    38910, 6369, 137162, 105603, 86064, 50573, 1518, 159401, 175969, 68700, 161536, 55819, 149434,
    17569, 131121, 53315, 141803, 54143, 49794, 98600, 91336, 176049, 78329, 72607, 135323, 19116,
    7939, 1888, 105529, 159023, 176792, 35619, 176084, 30452, 14282, 7197, 67847, 26297, 40114,
    119740, 97761, 17664, 171978, 63367, 67874, 66289, 118779, 109223, 20683, 85929, 202939,
    112036, 51726, 27410, 68552, 26783, 166081, 2765, 195259, 101836, 35579, 124784, 98781,
    101856, 137220, 27234, 163155, 154415, 85674, 82351, 98859, 60097, 47131, 105791, 137394,
    52878, 130301, 159409, 93025, 71077, 51253, 54714, 166548, 131146, 39978, 97914, 145417,
    27050, 122870, 82152, 200141, 70947, 47851, 109202, 206257, 36400, 146054, 8456, 21777, 82263,
    163129, 145910, 73319, 81317, 51230, 2180, 80328, 137349, 14870, 27495, 98864, 47620, 163107,
    57410, 67345, 20401, 145061, 139964, 158067, 51963, 2962, 53619, 51530, 21016, 68182, 200949,
    131901, 196862, 159718, 149691, 69498, 214261, 214279, 199104, 9870, 125331, 214296, 127475,
    193515, 52015, 214201, 183901, 197775, 214311, 88272, 169414, 214325, 138225, 50700, 88446,
    151396, 171311, 36713, 176164, 177596, 151582, 203557, 115365, 211084, 28288, 52694, 160273,
    4579, 43900, 156478, 112934, 156548, 151978, 115099, 81373, 157898, 212601, 176922, 83945,
    37643, 117234, 84067, 139663, 123745, 214341, 78627, 48754, 187032, 16573, 96607, 170051,
    156775, 194908, 139722, 177871, 100432, 205402, 44903, 214358, 173100, 152370, 129189, 100661,
    100714, 78685, 104442, 59089, 45215, 117609, 50226, 214383, 204719, 121478, 214396, 168185,
    144792, 211161, 45554, 195079, 214408, 170954, 205497, 157320, 147728, 181582, 173957, 213283,
    168786, 77831, 128073]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 1, 4) (1, 1, 0) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [23501, 19406, 19390, 110, 30727, 50808, 13843, 5663, 54249, 33712, 130527, 145740, 142, 50849,
    14058, 78901, 62756, 5886, 97623, 76557, 34569, 148992, 136922, 61066, 1159, 25625, 6131,
    14426, 19428, 86542, 46533, 34344, 39539, 19658, 19784, 22160, 57004, 7739, 5688, 6039, 34549,
    23557, 129904, 24262, 39726, 68619, 122639, 161838, 47289, 47797, 101744, 35801, 211, 31064,
    13940, 46463, 19719, 54812, 22587, 6678, 119545, 39485, 135676, 135806, 50489, 141176, 15854,
    73026, 169072, 17390, 87158, 31926, 34526, 46485, 61137, 19639, 127405, 98101, 121803, 2494,
    87508, 72826, 15244, 9079, 36468, 53487, 67270, 143719, 91361, 114202, 122936, 98719, 53523,
    41311, 186670, 102298, 192419, 87836, 85236, 187471, 26975, 155739, 139971, 187572, 122068,
    27738, 102602, 42649, 177513, 126376, 83095, 214425, 11642, 197481, 142976, 62324, 149991,
    164081, 120537, 121444, 154118, 136787, 133578, 212560, 193872, 193915, 179172, 65739, 100974,
    139198]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 3, 8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [54000, 23501, 13524, 33656, 50295, 17157, 38713, 30707, 5520, 80, 97333, 142, 96622, 151,
    78901, 33822, 105202, 39726, 31346, 150257, 130541, 91656, 19428, 14058, 13940, 62626, 889,
    5886, 24262, 14603, 26687, 13717, 50825, 5688, 46069, 46533, 87158, 19719, 34660, 95476,
    60480, 46409, 129904, 22758, 63130, 72878, 15244, 73634, 150939, 174021, 213725, 193872,
    65739, 108592, 108626, 186368, 104550, 214446]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, 1, 8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [24154, 5520, 161531, 19390, 101336, 117, 76490, 13843, 32525, 54249, 50849, 86542, 13717,
    78901, 62756, 19857, 97623, 46049, 148992, 199054, 65873, 339, 1159, 46463, 31926, 46476,
    5886, 59644, 141195, 51161, 67618, 6039, 46533, 34569, 6026, 72135, 31635, 119506, 31748,
    19428, 87158, 25207, 105243, 39434, 24262, 125301, 158019, 19784, 39731, 22160, 101744, 35801,
    18133, 13940, 38923, 34344, 39037, 135806, 96999, 46936, 131406, 183746, 23004, 192419, 5688,
    76657, 130800, 54812, 46485, 19639, 125398, 170726, 26458, 87508, 171984, 35265, 159605, 2572,
    36468, 143773, 146015, 91361, 164864, 57139, 21673, 141176, 131459, 81704, 196821, 73026,
    73575, 14922, 2241, 169072, 139971, 211107, 142455, 148185, 104890, 142871, 214217, 194775,
    157914, 142976, 62324, 149991, 120537, 121444, 133578, 173008, 214229, 193915, 153635, 65739,
    84805, 210906]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 3, 8) (1, 1, 0) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [54000, 13524, 33656, 19390, 62863, 96622, 151, 77862, 25447, 5520, 33712, 134202, 97333, 54249,
    46069, 50825, 33822, 62387, 31834, 67618, 5688, 105202, 59644, 103658, 39434, 31748, 23557,
    34783, 39539, 105243, 24262, 158019, 150257, 92783, 130541, 30106, 19719, 25909, 39037,
    130945, 141779, 91656, 49788, 105479, 23106, 73634, 17390, 34569, 25207, 34660, 5886, 46409,
    94717, 7021, 148367, 14603, 171984, 72878, 15217, 95819, 57139, 154282, 154291, 41276, 131459,
    47979, 73575, 24752, 131635, 26975, 80368, 82504, 213725, 213512, 211107, 43411, 151877,
    154990, 214450]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, 1, 8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [54000, 13524, 33656, 49196, 5520, 19363, 21905, 92219, 17276, 13771, 97333, 96622, 141535,
    33822, 33898, 13839, 130758, 84988, 211, 19462, 46409, 437, 136979, 165624, 71543, 149848,
    101410, 18047, 103724, 127760, 31834, 103751, 94692, 150103, 53362, 198850, 85001, 61347,
    31307, 32610, 150257, 78141, 150163, 121734, 168488, 80666, 77177, 34660, 60480, 23557, 18816,
    96930, 68700, 34703, 19927, 23599, 39008, 22016, 145334, 80686, 134863, 105202, 5890, 5906,
    25909, 137016, 49360, 54064, 95226, 19728, 96558, 22041, 92322, 34526, 31794, 17390, 5970,
    60548, 134955, 92586, 87314, 135104, 137162, 148367, 137127, 47289, 8977, 79297, 8241, 147880,
    141758, 125843, 201380, 26328, 162922, 137115, 124674, 187451, 191752, 105843, 81973, 32914,
    104662, 105837, 14583, 82018, 14603, 49788, 109175, 174073, 57004, 131146, 101727, 154556,
    111759, 98659, 27050, 19116, 154370, 67874, 15191, 82152, 67937, 94851, 140363, 36097, 141895,
    53523, 135741, 150793, 15290, 55595, 173900, 174049, 67345, 35619, 139964, 68157, 23106,
    98963, 68182, 1385, 63130, 119615, 39978, 199076, 1436, 95683, 34835, 98027, 176828, 166434,
    202474, 122897, 15138, 130579, 109202, 144963, 7939, 120111, 9060, 142006, 35488, 73346,
    154282, 153835, 154291, 53500, 161186, 2723, 162131, 124755, 35595, 51929, 97804, 137367,
    55007, 134489, 73562, 98898, 24752, 92996, 57224, 90224, 131611, 9609, 131635, 130301, 181011,
    105590, 161235, 104745, 66607, 67480, 24795, 87763, 33322, 60149, 73634, 95864, 137240, 35702,
    67847, 66059, 62705, 122912, 150722, 115863, 98719, 137349, 110507, 68605, 21016, 202945,
    150939, 197068, 127958, 203868, 109425, 131901, 196862, 82705, 159718, 149672, 42620, 198161,
    198185, 198700, 191225, 161929, 123142, 214311, 213858, 128337, 43042, 192485, 210453, 102712,
    198584, 213725, 205218, 48280, 104588, 214475, 57832, 16129, 10311, 99671, 83095, 214485,
    208539, 214507, 203983, 198280, 193638, 67512, 114363, 190016, 78501, 151380, 151396, 106741,
    91918, 36679, 184086, 36713, 16272, 106804, 210275, 203471, 151446, 153619, 201580, 90297,
    198303, 138394, 203344, 96150, 58100, 4287, 116799, 174694, 134625, 83519, 214514, 88848,
    169820, 48544, 184136, 130357, 144256, 128965, 199991, 4804, 4845, 133060, 151877, 188779,
    214531, 74768, 214546, 192128, 37125, 156548, 180037, 154990, 100191, 194694, 181141, 45172,
    144654, 171425, 140223, 38197, 59103, 214564, 133736, 184608, 117607, 50226, 195641, 206572,
    120600, 202655, 59109, 207333, 66784, 207358, 214577, 139818, 164440, 157064, 52342, 203290,
    110560, 200925, 100838, 59316, 113574, 213158, 84760, 103620, 168241, 84770, 13218, 206039,
    147747, 173957, 70622, 101054, 168786, 148333, 32438, 182907, 61754, 104550, 108787, 67406,
    199739, 59509, 203803, 65870]
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, -1, 2) (1, 1, 0) c14 =
  m14 := by decide +kernel
private noncomputable def c15 : List Nat := [5502]
private theorem eq15 : m14 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, -1, 4) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 20 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat := [5502]
private theorem eq16 : m14 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, -3, 4) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 20 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [30707, 134142, 25447, 110144, 22298, 46069, 126843, 187347, 62863, 183765, 50825, 29749, 55414,
    61008, 151, 13717, 134202, 77862, 71997, 29784, 14520, 85620, 33257, 184683, 103658, 140327,
    91596, 158040, 86119, 162880, 30811, 62387, 49727, 25996, 94717, 6534, 130945, 81852, 71815,
    25967, 67779, 140087, 18904, 113805, 5822, 50373, 186147, 6666, 14113, 97644, 39752, 19719,
    24373, 17999, 14368, 34783, 55819, 158019, 186098, 97547, 25207, 66079, 108979, 105266,
    129577, 135323, 21773, 147846, 57287, 150183, 34409, 62421, 22445, 25843, 26069, 76752,
    130541, 53315, 158499, 49794, 39993, 63296, 17664, 25316, 139325, 98240, 213389, 66289,
    109223, 30069, 64274, 64307, 105791, 90703, 48049, 49972, 98488, 26980, 174924, 27355, 184652,
    21982, 38910, 23920, 1585, 42088, 40408, 40114, 90130, 40242, 15132, 63055, 67233, 145903,
    9515, 200141, 63388, 47851, 139368, 63414, 140341, 63424, 7991, 81317, 95819, 57139, 79405,
    63574, 90670, 19013, 64175, 131809, 48011, 47131, 145061, 52878, 111881, 118215, 51963, 51977,
    93025, 61599, 82504, 8234, 109417, 212413, 93190, 214602, 64395, 64416, 42377, 149691, 204274,
    64683, 71460, 132201, 190951, 109502, 132430, 151341, 27997, 18423, 187714, 10626, 151463,
    86879, 203477, 116878, 96746, 90335, 214618, 177639, 83529, 209979, 118393, 86912, 109673,
    134649, 214633, 107204, 156478, 160404, 174550, 96240, 109729, 79837, 193849, 170360, 213629,
    120590, 214383, 114667, 205497, 214651, 23417, 29549, 113635, 170514, 195175]
private theorem eq17 : m14 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, -1, 4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat := [5502]
private theorem eq18 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, -1, 8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [5502]
private theorem eq19 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, -3, 8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [38713, 17171, 136489, 55424, 90627, 50324, 17145, 80, 46212, 31566, 97302, 25483, 55693, 39434,
    67618, 5688, 105243, 139266, 81183, 34482, 60870, 1072, 29897, 19699, 18048, 34634, 96850,
    155407, 181600, 31748, 81965, 6064, 5998, 38889, 46326, 97448, 34259, 50970, 1366, 39925,
    105603, 14870, 73575, 1061, 47173, 91255, 26297, 22923, 31871, 113961, 63367, 171984, 53161,
    101836, 159548, 35579, 171169, 47979, 47581, 27495, 98436, 48067, 40938, 71077, 177351,
    213832, 127475, 88272, 205154, 213891, 149390, 94020, 200183, 123601, 169911, 112934, 181158,
    210131, 135546, 52300, 156970, 167657, 175416]
private theorem eq20 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, -1, 8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [49214, 53, 17171, 25136, 17145, 90627, 141142, 18794, 111233, 80, 134148, 101468, 21564, 29773,
    70730, 49356, 17446, 76844, 66022, 72223, 119480, 97302, 34634, 31790, 31721, 66085, 23580,
    14348, 87342, 92643, 148044, 141846, 82076, 96090, 1061, 155403, 6084, 18021, 14672, 31871,
    63231, 111965, 47408, 81737, 53458, 137307, 195241, 20292, 9584, 155807, 159538, 57179,
    131459, 55020, 98436, 32212, 170835, 62179, 40938, 71077, 24134, 126231, 202987, 213834,
    127475, 174608, 213475, 178584, 202808, 114944, 205154, 36640, 213891, 177571, 177596, 125519,
    58251, 117166, 123601, 210118, 210131, 144656, 12578, 156970, 205986]
private theorem eq21 : m17 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, -3, 8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 20 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [49214, 30707, 25136, 18794, 25447, 80, 110144, 50324, 134148, 126835, 50825, 46069, 187347,
    90627, 61034, 62863, 141142, 134202, 31265, 29749, 21564, 77862, 29773, 151, 14520, 140329,
    19719, 14348, 103658, 97302, 5728, 200007, 72340, 76844, 49379, 90527, 34043, 18904, 49356,
    101468, 94717, 171045, 137084, 66079, 130945, 17503, 30811, 70734, 72223, 187279, 186155,
    39754, 29865, 34783, 1585, 87342, 46297, 62421, 50373, 31721, 153262, 66085, 6084, 119480,
    6666, 186098, 108979, 105266, 131340, 129577, 144859, 79405, 159538, 57263, 81821, 31790,
    25207, 53315, 92643, 57017, 195612, 25316, 63231, 63055, 140508, 111965, 35358, 148044,
    141846, 81737, 147846, 213389, 137307, 82076, 161179, 110810, 20292, 95819, 57139, 154387,
    71412, 69003, 66577, 52878, 82504, 1061, 23920, 17991, 42088, 97892, 24532, 14672, 39993,
    131217, 46859, 90130, 32064, 119172, 105385, 98240, 35249, 81292, 59949, 9515, 137465, 200141,
    47408, 35914, 53458, 47851, 63414, 141611, 140341, 105868, 139383, 118768, 128149, 166096,
    8608, 200827, 64175, 140442, 98327, 66527, 102381, 112086, 32212, 49972, 150712, 62179, 40938,
    26980, 2993, 32265, 118135, 27355, 8234, 126231, 202987, 64416, 207648, 204282, 69817, 190951,
    67131, 205713, 114944, 53842, 48354, 36640, 213891, 177571, 186817, 151463, 119341, 125519,
    200753, 164975, 127582, 214660, 136455, 143931, 118393, 117166, 11384, 113354, 59043, 144656,
    213629, 140605, 120590, 12578, 156970, 205986, 214686, 126758, 66917, 164470, 214693, 188109,
    153556]
private theorem eq22 : m14 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, -3, 4) (1, 1, 0) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat := [5502]
private theorem eq23 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, -5, 8) (1, 1, 0) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat := [5502]
private theorem eq24 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (3, -7, 8) (1, 1, 0) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [17171, 50341, 53195, 53, 33257, 111233, 29784, 80201, 50891, 65900, 184683, 97547, 55998,
    85620, 97644, 56046, 55819, 158019, 155807, 61008, 150183, 5822, 24373, 23580, 140087, 81852,
    70938, 18076, 61450, 166127, 57179, 34634, 14113, 993, 21982, 38910, 66022, 171928, 22745,
    25996, 180237, 193266, 24435, 102180, 31871, 135323, 23672, 63424, 9584, 32148, 136044, 2765,
    131459, 30069, 171115, 105791, 66537, 61599, 24134, 127475, 71460, 178584, 132430, 18423,
    3827, 156179, 57920, 10626, 214618, 58251, 212286, 123601, 79837, 170360, 190376, 170370,
    211541, 65402, 76063, 157113, 23911]
private theorem eq25 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, -5, 8) (1, 1, 0) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [38727, 17171, 31490, 50341, 53, 53195, 61162, 23754, 29782, 80201, 23528, 50891, 65900, 17456,
    49311, 97385, 52559, 85620, 56046, 23580, 14181, 52813, 90892, 120879, 18076, 55693, 55771,
    70938, 63165, 180237, 102180, 145620, 155807, 166127, 61599, 814, 49271, 34634, 993, 153207,
    49477, 53231, 66022, 7050, 193266, 24435, 122749, 23672, 63424, 32148, 136044, 131459, 171115,
    105791, 194297, 109160, 69084, 68171, 24134, 213447, 71460, 151123, 10209, 132442, 83143,
    138299, 111330, 119002, 202570, 190376, 70414, 191859]
private theorem eq26 : m22 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (1, -7, 8) (1, 1, 0) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 18 20 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [5493]
private theorem eq27 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, 1, 2) (1, 1, 0) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [54000, 17171, 5520, 153137, 50300, 53195, 110144, 13717, 97333, 61008, 13771, 46212, 25447,
    97302, 33808, 187347, 134202, 33898, 86542, 90627, 32485, 372, 139281, 29782, 31743, 17598,
    14520, 477, 184683, 54541, 76671, 34634, 50373, 155403, 71377, 5728, 49360, 79182, 108884,
    72070, 125398, 62387, 200006, 31834, 155426, 137084, 53300, 67618, 23557, 14181, 103687, 437,
    96758, 6613, 34328, 1061, 158019, 14390, 46485, 23920, 24373, 149848, 31293, 119480, 56173,
    39496, 97644, 97547, 5927, 23580, 55819, 6579, 56114, 140327, 85855, 18838, 81800, 54084,
    22016, 72223, 94692, 849, 993, 153262, 5822, 66079, 186155, 161770, 34526, 17968, 76786,
    154315, 129928, 61450, 191752, 842, 124186, 115542, 97892, 7021, 40434, 135755, 1366, 155457,
    137127, 67836, 149863, 129577, 3035, 24435, 26459, 32908, 124674, 17664, 105843, 25316,
    124474, 52863, 49271, 21982, 18076, 108979, 141719, 135118, 105266, 54143, 14603, 92643,
    34784, 35119, 26328, 176824, 125965, 102109, 159386, 81973, 63315, 87318, 111705, 191321,
    26308, 90130, 31871, 70947, 130579, 53458, 47033, 61484, 141611, 110810, 140341, 105868, 9584,
    154291, 155807, 35571, 64122, 22876, 150858, 14467, 131560, 195428, 171169, 134489, 98436,
    131630, 189574, 109160, 124292, 57287, 115852, 93025, 81737, 67929, 147846, 159590, 115745,
    92701, 41708, 139368, 63414, 73243, 87448, 139340, 20292, 148051, 87805, 112242, 69181, 32127,
    68925, 24624, 1960, 61966, 79405, 148737, 136044, 158204, 131789, 82314, 71768, 214710, 51842,
    118188, 3215, 3239, 162584, 85674, 105939, 20973, 102322, 96090, 55020, 41532, 98898, 90224,
    131635, 51512, 111881, 174102, 49972, 62179, 57264, 79048, 61599, 21016, 71434, 41045, 20647,
    147929, 164858, 9050, 109252, 124740, 143773, 188121, 212989, 146080, 2690, 153839, 63553,
    36150, 148756, 57379, 131459, 2121, 2146, 18237, 8089, 47946, 126144, 63698, 51929, 55007,
    155075, 77474, 194297, 2241, 40938, 41624, 24134, 110870, 71102, 126231, 106100, 82681,
    214602, 145671, 97076, 180324, 64395, 119238, 143839, 82773, 9888, 102561, 42550, 127475,
    64683, 137849, 214725, 88145, 161929, 213475, 178584, 134873, 106318, 66716, 174991, 213853,
    151203, 116320, 214749, 102684, 194436, 128337, 199234, 126416, 213721, 116453, 211096,
    116484, 104836, 185081, 83095, 18423, 3827, 67512, 146553, 85682, 184517, 191818, 151396,
    23173, 157717, 95015, 10603, 186817, 83240, 79002, 154447, 78535, 160002, 36818, 116695,
    48478, 74143, 60814, 206378, 162727, 214763, 151694, 132651, 214777, 136682, 198299, 203344,
    145598, 151727, 90335, 132787, 178847, 142651, 140685, 99770, 145241, 175059, 213975, 175072,
    117013, 214618, 136739, 88848, 118393, 109673, 58251, 80612, 125709, 104981, 199991, 123601,
    74743, 96240, 107280, 45172, 79837, 133736, 194993, 213629, 140605, 190376, 156970, 117616,
    67525, 205986, 214143, 45245, 196340, 12670, 59196, 125245, 144792, 179164, 16799, 77732,
    214686, 45423, 201998, 52743, 126758, 66917, 125276, 79876, 157113, 89698, 164470, 154162,
    33566, 196615, 121157, 45554, 120720, 143521, 214406, 174320, 214797, 117795, 84733, 212852,
    214810, 65717, 136403, 127694, 183281, 167659, 181332, 165879, 214829, 206039, 214847, 85510,
    147768, 122592, 214863, 193016, 201942, 25119, 195183, 45922, 23911, 214875, 84954, 103272,
    13510]
private theorem eq28 : m0 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, -1, 2) (1, 1, 0) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [17145, 19363, 49196, 17111, 85620, 96622, 151, 55702, 50324, 55693, 21905, 17342, 145735,
    32525, 81183, 180222, 67569, 153729, 71997, 31524, 54064, 33861, 30811, 60548, 46297, 61338,
    113805, 96930, 31794, 68700, 34660, 425, 81852, 49727, 18048, 59644, 19639, 139266, 34259,
    39485, 131121, 134863, 134959, 113785, 71815, 186098, 39008, 94717, 131103, 150257, 136155,
    15193, 33294, 25909, 34783, 5970, 18021, 108865, 149152, 698, 85001, 6666, 56087, 20061,
    19927, 66022, 17991, 22041, 78141, 92783, 60605, 130541, 15016, 81965, 87508, 5890, 1585,
    39037, 18908, 19968, 97865, 148353, 135323, 47000, 67233, 7991, 41276, 97037, 163107, 25207,
    62421, 38910, 53315, 137162, 49788, 39978, 67757, 98600, 63030, 26486, 137464, 36400, 8456,
    9060, 95819, 35595, 24509, 162191, 158753, 27234, 163155, 87626, 51898, 19013, 113920, 173900,
    105791, 110501, 77145, 170835, 98488, 174924, 73611, 144219, 71077, 26069, 1385, 67042, 21773,
    171724, 200141, 63388, 15730, 47851, 109202, 66289, 155543, 109223, 63424, 202939, 159605,
    174860, 23008, 23831, 53487, 2586, 2626, 73319, 57139, 154282, 96560, 148511, 51230, 8677,
    24698, 30058, 80328, 97236, 131855, 73480, 119219, 2219, 137349, 64175, 92996, 68605, 90840,
    120148, 82504, 27355, 137240, 68178, 149631, 196862, 177351, 214886, 64416, 60193, 213440,
    190951, 174608, 214910, 180368, 109512, 172277, 151341, 213512, 10544, 187714, 177596, 169530,
    36854, 203557, 132667, 4249, 96746, 184548, 161723, 104890, 43900, 53910, 148560, 94041,
    123546, 160404, 174550, 151877, 207900, 100195, 170360, 205960, 210118, 168185, 200601,
    103112, 52342, 110560, 160959, 129373, 161011, 89805, 162844, 13051, 170954, 13218, 214651,
    29549, 173957, 70622, 113679, 185941, 162848, 113727]
private theorem eq29 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, -1, 4) (1, 1, 0) c29
  = m29 := by decide +kernel
private noncomputable def c30 : List Nat := [5493]
private theorem eq30 : m29 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, -1, 8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [33656, 49214, 13524, 53, 21564, 29749, 33257, 31265, 18794, 92219, 80, 50891, 17446, 84988,
    29773, 29897, 13974, 54229, 65872, 141535, 80201, 18816, 17276, 19462, 70730, 103658, 19690,
    815, 49356, 14348, 87342, 23106, 34703, 165628, 71543, 103751, 131146, 147880, 102180, 27050,
    191287, 63231, 154370, 64007, 150183, 31790, 76844, 77177, 96558, 60480, 15513, 55998, 40408,
    70938, 63165, 119615, 24532, 101713, 26575, 201380, 47839, 90096, 41712, 161179, 162131,
    57179, 124755, 69003, 69375, 32212, 35619, 181011, 32265, 118135, 109425, 202987, 171739,
    208431, 88117, 214311, 116425, 114944, 205154, 53842, 210273, 214917, 134649, 214633, 83692,
    117166, 112934, 37125, 156548, 113363, 183270, 195641, 120590, 214383, 152686, 108775]
private theorem eq31 : m29 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, -3, 8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 20 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat := [5493]
private theorem eq32 : m29 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, -1, 8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat := [5493]
private theorem eq33 : m29 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, -3, 8) (1, 1, 0) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [19363, 49214, 53, 49196, 21564, 29749, 96622, 85620, 151, 13839, 55702, 55693, 92219, 18794,
    5777, 31524, 29773, 141142, 31265, 17276, 180222, 32525, 17342, 50891, 80201, 55771, 65900,
    1585, 39461, 7007, 29832, 46297, 60548, 113785, 39485, 131121, 14348, 131103, 186098, 31790,
    96930, 13974, 46409, 49356, 51061, 32610, 814, 76844, 1095, 30811, 5970, 136567, 55998,
    126851, 103658, 34125, 91581, 33294, 56046, 60488, 165628, 94717, 6666, 78141, 14454, 20061,
    29865, 34660, 53231, 62919, 66022, 39008, 22041, 52813, 187279, 46643, 150257, 130541, 57017,
    97915, 147880, 131351, 102180, 51019, 5890, 25909, 70734, 15513, 17991, 34783, 207632, 411,
    85001, 101997, 148353, 63165, 180237, 199076, 101713, 87403, 8322, 135323, 30935, 53333,
    122749, 32914, 19116, 140508, 47839, 15191, 98240, 41276, 35595, 18856, 25207, 13962, 17503,
    78862, 60885, 61250, 70938, 53315, 62055, 87342, 137162, 70836, 201380, 166434, 15090, 27050,
    40313, 67233, 40332, 137465, 213389, 161179, 166127, 179539, 73787, 78986, 85077, 82562,
    56940, 35619, 22392, 77177, 62421, 26069, 49788, 119615, 165679, 51586, 131217, 46859, 187451,
    66059, 26486, 111965, 90096, 148044, 144963, 73674, 155543, 78429, 9060, 63424, 51724, 23008,
    159518, 121331, 143719, 63528, 95819, 57139, 154282, 98268, 184888, 161186, 124755, 69003,
    8677, 24698, 51456, 124784, 110495, 27234, 101619, 141914, 119978, 8738, 109126, 119219,
    66527, 171115, 69375, 110507, 90703, 66537, 77145, 170835, 52577, 32265, 118135, 60529, 68171,
    8234, 82617, 202991, 171739, 64416, 60193, 99213, 151123, 88117, 190951, 198700, 123142,
    214910, 69904, 43037, 132353, 10225, 67131, 106630, 156179, 123329, 187714, 210275, 57994,
    185166, 177060, 86894, 214660, 165746, 161722, 145256, 99797, 196903, 104890, 43900, 53910,
    172634, 117166, 151877, 113363, 183270, 84433, 114618, 200601, 214936, 214957, 52342, 152686,
    214973, 214984, 65608, 194230, 141582, 13051, 170954, 188052, 195148, 71362]
private theorem eq34 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, -3, 4) (1, 1, 0) c34
  = m34 := by decide +kernel
private noncomputable def c35 : List Nat :=
  [33656, 13524, 17145, 25136, 21905, 80, 65872, 141535, 61162, 84988, 31721, 72106, 894, 19462,
    18816, 23599, 425, 15016, 49311, 34703, 31794, 81852, 131146, 98600, 154370, 145334, 54064,
    103751, 139266, 47000, 144859, 19719, 14251, 96558, 6084, 171928, 18904, 39978, 24532, 105385,
    141846, 109202, 8608, 105791, 73634, 71460, 214311, 116425, 114944, 53842, 213891, 138299,
    143931, 160404, 174550, 156548, 170360, 117609, 38245, 120590, 103112, 110560, 160959, 59316]
private theorem eq35 : m34 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, -5, 8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [33656, 13524, 25140, 23528, 31490, 21905, 80, 23754, 50341, 5749, 25424, 119580, 59568, 31721,
    17456, 894, 81656, 141535, 19462, 49311, 61162, 72106, 101372, 72340, 126835, 23599, 103751,
    50973, 154370, 23719, 34703, 92322, 145334, 34739, 54064, 144944, 144191, 18904, 47000,
    144859, 49477, 6084, 49379, 52559, 49546, 52595, 39978, 168508, 24532, 204212, 165374, 141846,
    135868, 73371, 82559, 166110, 112086, 73087, 73634, 213447, 205218, 193574, 209928, 94041,
    156548, 154990, 144656, 117609, 38245, 120590, 103112, 59316, 199696, 175429, 191859, 153556]
private theorem eq36 : m34 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-1, -7, 8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 20 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat := [5493]
private theorem eq37 : m34 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, -5, 8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 20 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [33656, 13524, 17145, 17120, 161531, 25162, 25140, 31490, 5749, 136494, 23528, 119580, 61162,
    65872, 31721, 1209, 25424, 81656, 118836, 46089, 59568, 49311, 50305, 101534, 902, 6075,
    72106, 34384, 6881, 23719, 145735, 145330, 34739, 70783, 17456, 530, 97448, 144859, 34703,
    134859, 14251, 49477, 137017, 6084, 49379, 425, 120879, 63019, 49546, 52595, 68726, 105385,
    135145, 82559, 49964, 213447, 171604, 165929, 28730, 205967, 144656, 38245, 120590, 203431,
    59316, 119140, 120695]
private theorem eq38 : m34 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, -7, 8) (1, 1, 0) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat := [5493]
private theorem eq39 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, -1, 4) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat := [5493]
private theorem eq40 : m28 ||| fastAccum 4845 maskTab 14 pool (1, 2, 4) (-3, -3, 4) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,3,4) (1,1,0) R03.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,1,4) (1,1,0) R03.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,7,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,5,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,7,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,5,8) (1,1,0) R03.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,3,4) (1,1,0) R03.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,3,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,1,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,3,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,1,8) (1,1,0) R03.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,1,4) (1,1,0) R03.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done15 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,-1,4) (1,1,0) R03.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,-3,4) (1,1,0) R03.union m14 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done18 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,-1,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,-3,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,-1,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,-3,8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,-1,4) (1,1,0) R03.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,-5,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (1,2,4) (3,-7,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,-5,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,-7,8) (1,1,0) R03.union m22 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,-3,4) (1,1,0) R03.union m14 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done14 : Certified 17 19 dirs17 dirs19 (1,2,4) (1,-1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq14 done15 done16
    done17 done22
private theorem done27 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,1,2) (1,1,0) R03.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done30 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,-1,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,-3,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,-1,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,-3,8) (1,1,0) R03.union m29 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done29 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,-1,4) (1,1,0) R03.union m28 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq29 done30 done31
    done32 done33
private theorem done35 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,-5,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,-7,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,-5,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,-7,8) (1,1,0) R03.union m34 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done34 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,-3,4) (1,1,0) R03.union m28 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq34 done35 done36
    done37 done38
private theorem done39 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,-1,4) (1,1,0) R03.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (1,2,4) (-3,-3,4) (1,1,0) R03.union m28 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done28 : Certified 17 19 dirs17 dirs19 (1,2,4) (-1,-1,2) (1,1,0) R03.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done34
    done39 done40
private theorem done0 : Certified 17 19 dirs17 dirs19 (1,2,4) (0,0,1) (1,1,0) R03.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done27 done28

theorem complete : Certified 17 19 dirs17 dirs19 (1,2,4) (0,0,1) (1,1,0) R03.union 0 :=
  done0

end Sun273568.Quad.Geo1.R03.PosZ
