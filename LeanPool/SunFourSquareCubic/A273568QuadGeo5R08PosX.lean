/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R08Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R08Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R08.PosX
/-- Packed bitset 0 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask0 : Nat := sunMask% [
  "afafaf8f9cff998caf89ccaf89aebfffffff89aeaffdcfefff8eef999dbfffffff9bbdbfabaeafffffff8b",
  "9cafc98cafab9dafffffff8d8cafffffff888c8f223fff80840ff1040fc8aebg14/00fcff00f6f11151fff",
  "ffff911fff26262f00164f03150ff4048f21170fffffff08860fcccccfc8fccfd9fddff00c4f62a66fc8fe",
  "ffffffff4f064ff00f4ff2266fd99ddfffffff5315ff62367f40f64f62144f4004cff01f4fffffff489cff",
  "ddddff898e8f00163ff0160f9b9f9f98afbfffffff0246fff88fcff88f8f11171fffffff119f1f22262f18",
  "970ffa160f4106af20f6ffffffff4fd66fdfdfdf9ddd9f19555f99551f3f551ffdffbfffffff1d571ff9ff",
  "5ff957ff19559fffffff9955ff3b773f19571g13/39551fffffff19d51fdddddf8fbc8f803f1fffffff00a",
  "40ff8aebffffffff02efff02f4ff0370f19bd9fffffff35351f66e66f00360f02340fffffff20342ffffff",
  "f4ce64fcceccfdcdcdf76767fc4557f54f45ffcfeffffffff66767ffffffff4765f5555ffffffff55555f6",
  "7767fccdedf46df5f4c56df6f54dfffffff4cf45fffffffafafaf223fbfaaafaf22f6afaaaebfffffff3b3",
  "7bff22feffe76ef3737bfffffff3f37bf222faf2337af2237aff326af6776efffffff2aa6afffeeeffffff",
  "f11941f87840f47cc4fcdefffffffff2ba62ff18f4ff9860f3595ffffffff11dd5ff7e76fc5d64f03940f4",
  "5c4cf21940fffffff09f40fedfccffcfccf74545ffc444ff4444ffceeffffffff74664ff44f4ff5464f7f5",
  "55g13/76676f74564f765c4f7557dg13/7cc44ffcdccfaaafbf00141f80051f408c1f88bebg14/00f5ffff",
  "fff119d1fffffff11f51f22263fcf161ffa9c9ff226ff20151fffffff2bf63fccdcdfc88c8f44f45f80841",
  "ff20c0f8faebfffffff888e8fff2f6ff0060g13/dddddf22ff2f00160fffffff62a6ag14/9840fccfccff8",
  "fc8f889c9f98461fffffff99bfffffffff2e266ff80f4ffc060f3ff73fffffff59f51f2a262f28160f0a1c",
  "0f4f04cf28f40fffffff2a840fcdcdcf888c8f00141ff5f40f0106fffceeffffffff10270ff13f5ff44f5f",
  "11155fffffff11351f62262f19171f02144f42448ff1151fffffff19951fecccdfffffff623fbfd00f8fc8",
  "8f8fc9afbfffffff400f0ff04f4ff02f0f511f1fffffff511f1f622f2f763f2fc21fff610fff701f0fffff",
  "ff4c8f0fcccfcff98f8f111f1f998f8f150f0f99afbfffffff152f0ff10fcff10fff119f9fffffff333fff",
  "332f3f99bfaf1f1f1f510fcg13/198f0fddcfcg121/8acc8f02d41f82440f0245ff8aeebfffffff424e1ff",
  "f6f6ff2460f93553fffffff1b551fa3663fffffff0f540f4f448f26d40fffffff0ac48fcecfef9e8c8f1f5",
  "51f90044f322e2f98aeffffffff1f260ff0ff4ff5371ff3377fffffff111d1f32262f10160f12140f50148",
  "f3f140fffffff1ca51ffeeeff8cac8f1f341fcc240f2f240f8caebfffffff446e4ff62fffff260f1535fff",
  "fffff55351f26f62f4576cf26340f44a48f2f748fffffff8ca44fcceccfaebeef26367fa63fef04144fccf",
  "effffffff04174ff41f4ff4164f1515dfffffff35155f273fef26366f06f44fcc94cf24144fffffff1d955",
  "fccdccffd9d9fffffffec8c8fec8d8ffcafbfffffffee8e8ffc9fdffc8e8g14/d9fbffffffffc9e8fee9c8",
  "fefcc8feddcafffffffeccccfeccccf88fcaf08153fec446f08042f8aafffffffff084f2ff91f7fff0eaf5",
  "d557fffffff191f3f2bf6af4cd66f1b1fff4845af39153fffffff6ccf6fccccefddcccfcddcdfc5464g19/",
  "454e5ff76f6ff5465f5f555g14/77f6fffffff47544fcf46cf6d5f4fffffffcdcccfcfecef"]

/-- Packed bitset 1 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask1 : Nat := sunMask% [
  "abafaf8f9cbf998caf898caf89aebfffffff89aeaffdcfeffb8eaf999dbfffffff9bbdbfabaeafffffff8b",
  "9cafc98cafab9dafffffff898cafffffff888c8f223fff80040ff1040f88aebg14/00f4ff0072f11151fff",
  "ffff111fff22262f00160f03150ff0048f21170fffffff08860fcccccfc8fccfd9fddff0044f62266fc8fe",
  "ffffffff4f064ff00f4ff2266fd99ddfffffff5315ff62367f40f64f42144f4004cff01f4fffffff4894ff",
  "ddddff898e8f00163ff0160f999f9f98afbfffffff0006fff88fcff88f8f11171fffffff11171f22262f10",
  "170ff2160f4106af20f6ffffffff4fd66fdfdfdf99dd9f19551f99551f1f551ff9ffbfffffff19571ff9ff",
  "5ff957ff19551fffffff1955ff3b773f19571g13/39551fffffff19d51fdddddf8fbc8f003f1fffffff002",
  "40ff8aebffffffff026fff02f4ff0370f11351fffffff11351f66666f00360f02340fffffff20342ffffff",
  "f4ce64fcceccfdcdcdf76767fc4557f54f45ffcfeffffffff66767ffffffff4765f5555ffffffff55555f6",
  "7767fccdedf465f5f4456df6f545fffffff4cf45fffffffafafaf223fbfaaafaf22f6afaaaebfffffff333",
  "7bff22feff676ef3337bfffffff3f37bf222faf2337af2237aff326af6776efffffff2aa6afffeeeffffff",
  "f11941f81840f45c44fcdefffffffff23a62ff18f4ff1860f1195ffffffff11951ff7e76f45d64f03940f4",
  "5c4cf21940fffffff09f40fcdfccffcfccf74545ff4444f74444ffceeffffffff74664ff44f4ff5464f7f5",
  "55g13/76676f74564f76544f7557dg13/7cc44ffcdccfaaafbf00141f80051f00041f88bebg14/00f5ffff",
  "fff11151fffffff11f51f22263f0f161ffa9c9ff226ff20151fffffff2bf63fccdcdf888c8f44f45f80041",
  "ff0040f8faebfffffff888e8fff2f6ff0060g13/dddddf22ff2f00160fffffff6226ag14/9840fccfccff8",
  "fc8f889c9f98061fffffff99bfbfffffff2a262ff80f4ff8060f3ff73fffffff19f51f2a262f08160f0a14",
  "0f4f048f28f40fffffff0a840fcdcdcf888c8f00141ff1f40f0106fffceeffffffff10270ff13f5ff44f5f",
  "11151fffffff11351f22262f11171f02140f42048ff1151fffffff19951fccccdfffffff623f3fd00f0fc8",
  "8f8fc9afbfffffff400f0ff00f4ff02f0f511f1fffffff511f1f622f2f723f2f421fff410fff701f0fffff",
  "ff488f0fcccfcff98f8f111f1f998f8f110f0f99afbfffffff112f0ff10f4ff10fff111f1fffffff333fff",
  "332f3f99bfaf1f1f1f510f8g13/198f0fddcfcg121/8acc8f02541f82440f0245ff8aeebfffffff02461ff",
  "f6f6ff2460f13553fffffff13551f23663fffffff0f540f4f448f22540fffffff0ac40fcecfef988c8f1f1",
  "51f90040f32262f98aebfffffff1f260ff0ff4ff1371ff3373fffffff11151f32262f10160f12140f50148",
  "f3f140fffffff18a51ffeeeff8cac8f1f341f84240f0f240f8caebfffffff44664ff62fffff260f1535fff",
  "fffff15351f26f62f45764f06340f44248f2f340fffffff0ca40fcceccfaebeef26367fa63f6f04144fccf",
  "effffffff04174ff41f4ff4164f15155fffffff15155f273f6f26366f06f44f4414cf24144fffffff1d955",
  "fccdccffd9d9fffffffec8c8fec8d8ffcafbfffffffec8e8ffc9fdffc8e8g14/d9fbffffffffc9e8fee9c8",
  "fef8c8fed9cafffffffec8c8feccccf88fcaf08153fcc446f08042f88afffffffff080f2ff91f7fff062f5",
  "d557fffffff191f3f2bf62f4c566f1b1f3f4805af39153fffffff4ccf6fccccefddcccfcddcdfc5464g19/",
  "45465ff76f6ff5465f5f555g14/77f6fffffff47544f4f46cf655f4fffffffcdcccfcfecef"]

/-- Packed bitset 2 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask2 : Nat := sunMask% [
  "ffffffff9dg14/bfffbg21/8g17/bdg16/bdbfffffffefbdafffffffdfedeg32/bffbg20/9g16/99ffffff",
  "f7ffbfffffbbfddfffffffbff7bffffffffbffbffffddfffffffdffddg13/eg14/6dg25/dffdffeg14/6cf",
  "eff4ffffffefffffffcfffffdffdffffffff9f9g15/bfbfbfffffffff47g10/9g15/9fffbfafeeefbff7ff",
  "ff7fff4ff7ff2g11/cfdfffdfdfffffffffbg59/bg11/3bf7g14/3f7fbg175/7f77g27/dfdff7f77g14/5f",
  "ffff7ffdg285/eefffffffff7f77g10/eg27/7f77ff7e7eef7ff7g15/eefeffefeefffffff9f9dg14/bfbg",
  "45/3f77ffffbefffa9cg21/bffffdfdcffffffffdffddg25/dcdfdg25/ddddffffffff2b37ffffffff6ef7",
  "g15/dcf8g16/d9g14/bg11/ef7fffffffffdg17/9fd9ffeg19/5g15/affbg15/bg16/eefffffffff7f7g11",
  "/7g17/bfff6e66ff7f37fffa37ff7ff7g15/bbffffeeeg158/7f6g10/bg16/bbbfffff6ffffbffff3f3fbg",
  "20/bag165/dg12/bg16/dbfdg17/dffdffffffffdg44/baefffffffff7fe6fffffffffdg16/9dbdff3ee6f",
  "fbaf6ff3fbfff5dffff3fbcg15/eeeffffffff9fbf9g15/afbg21/2g17/bfbf6ef6ff6f7fff6f3cbf4ef4f",
  "f2f74ffffffffccfddfccfcdg25/eg11/5f57dfffffffff5g21/6f7fef6f77ffeffccffff5ff7f54ffffff",
  "ffdffddfdffccg27/eg40/ddg11/bfffff9dbfeffcfffdddffffffffeccdefecccefffffffffbg16/aag11",
  "/4g28/9dfbffff6effef6fffffffffcfffff99fbg14/ccfefffffffdfddg26/ddcedg43/ef7effcffeffed",
  "dg15/efecff"]

/-- Packed bitset 3 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask3 : Nat := sunMask% [
  "ffffffff9g19/bg57/bfbfffffffefbfafffffffffefeg32/bffbg49/bfffffbg11/bfffbffffffffbffbf",
  "ffffdfffffffdfffdg13/eg15/dg31/eg15/eg11/efffffffcfffffdg11/9g17/bfffbg43/afffffbg17/2",
  "g11/efffffdg11/bg71/3bg16/3f7fbg175/7f7g33/7f7g21/7g341/7f7fff7f7feg29/efffffffdg19/bg",
  "45/7f7fffffbg33/dg11/dfffdg25/dddfdg37/7f7g28/dcf8g135/bg17/efffffffff7f7g33/6f7fffff3",
  "fffff3g22/bbfffffeg197/7fffffffff3f3fbg296/bg53/bffff7g61/afbg43/eg11/efbfbfffffffff7f",
  "ffffffffcdffdfcdffdg37/5f5fdg31/7f7fff7f7fffefffefffffff7g11/dfffdfdfffcg27/eg81/edcfe",
  "g32/beg11/dg37/eg20/9dfbg14/ddfefffffffdfdg77/7g10/ddg17/efff"]

/-- Packed bitset 4 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask4 : Nat := sunMask% [
  "ffffffff9dg14/bfffbg58/dffffffffefbdag44/bffbg49/bfffffbbfdffffffffbff7g26/dffddg13/eg",
  "14/6dg31/eg27/eg13/dg11/9g17/bg53/bff7g14/ag17/dg84/bf7g16/7g179/77g34/7g323/77g40/77f",
  "ffeffeg28/effffffff9ffdg14/bg47/bf7ffffffefffafcg29/effffffffdg71/ab3g48/d9g14/bg13/7g",
  "88/bg29/7g33/ef7fffff3ffffag228/6fffffffffbfffbg296/ag12/eeg34/e6fffaf6g16/bg16/eeefff",
  "fffffdfff9g15/efbg43/eff6ffefffffeffebfffffffeff6g14/cffedg25/eg11/df5fdg31/ef7fefef77",
  "ffeffccfffffffff74g14/dffddg81/bfffffffbg39/bg16/aag11/6g37/effef6g15/bbfbg14/eg10/dfd",
  "dg77/eg10/dg17/ecff"]

/-- Packed bitset 5 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask5 : Nat := sunMask% [
  "afbfaf8f9fffffbfafffffffcfbfbg27/dfffffffffdfffffffffbfffffffff9fbfcf9fafefffeffffffff",
  "fbfefffffffe8ffffbafffffaffafffffffc8ffbg37/9ffffffeffafffffff9bffbffeffcfb9ff8fffffff",
  "a8ffafffffdfcfffcfdfffdfffffeg49/dfffffeg11/efffefdfffdfffffcfffffffcfffffdfffff8fffbf",
  "17ffbff7ffafffffffbfffbg26/5g10/9fffffafffefbfffffffffefcdffaf25g14/efdg11/bb7fffff7g1",
  "3/bfffffffbfffbfffffffff7g21/3bffbf7g17/3b7fbg19/bfbf9fa23f9g14/cbfbffffffff8bg11/3fdf",
  "fdg10/bfbfff66ffffbbbfbf733fbfffffff22ffaffffffffcffefecffcfffffff777ffff77g21/777g13/",
  "dffd7g11/7fdf777fffffffff77ffffddffdf7f7fdfffffffdg11/afffaf22ffbffaffafffffffaaffbfff",
  "ffff3bffbg14/7g16/2fffaf33ffbf22ffeffbffag13/aaffafffffefffffff139fffffbfaffffffffdg10",
  "/2bbfafffffffffbffff59fffffffffdfdfdff7ffeff7g10/cddfcfa99f8fffffff89ffafedffcffeg12/7",
  "feffffffffeg10/767feg15/7g21/777fffff7feg26/effefeeffff57fffff63fffffffffcfbg29/bfffff",
  "ffffdfffff777fffffbffffeg10/e41fffffffffefffffeeffffccdfcf46ffdffebg21/889fag25/dfdfdf",
  "ffffff333fbfffffffeabfag14/9ffaffffffff8ff8f8a9f9ffaffbfffffff99bfffffffffeeffefffffff",
  "ff9fdg13/dfffdfffffffbfbfbg14/aff9fffffffaabfafcddfcfcfbfaf423f9ff7ffaffffffffcg10/543",
  "f9fffffffff7fdff33fffffffff5f3fff627fbf7b3fbf423fefcaff8g13/dfbfbfefffdfffffffe2bfbff2",
  "ffafffffffd9bfbfffffffc19f8fffffffffbfdff1dg11/9fdfefffaffffffff29fffe99g21/ccdfcffbbf",
  "af33ffbffbbfafffffffbbbfbfffffff37bfafffffffff7ffff3bfffffffffbfbffff37fbfbbffbf3f3fbf",
  "ffbfeg17/eg131/8ffffffff2ffbfffffffdaffbffffffff2ff9g11/dff3g10/dfffdg17/afdfffffefffc",
  "fffffffcaffaffeffefdeffcffffffff23fefffffffd8bg11/3f8fffffffff3fdff3bfffffffff5f7fff73",
  "7fbff33fbf523fffd8bf8f7f3f8ffffffffebfbffeffffffbfdfff3f9ffe3fbffffffffcbfbffffffff47f",
  "dfffffffff3fdff53g11/7ffff6fffff77fffff3fbffcbfffff7f9ffffffffcbffffcffdfbebfeffffffff",
  "63feffffffffeg10/0c1fefffffffff1fdfff3fffffffff3fbfff377fff373fff8effefccdfcf64ffcffff",
  "fff9d9fffccdfcffddg10/effeffffffffcg10/eedfeg43/efdfffefdfefeddfefffffffecdfefffdfefc8",
  "ffafaaffffffffefffffff8abfffffffff88dfafffffffff9ffffddfffffffff9f9fffabffeg13/d9dfffb",
  "d9fbffffffffcdfffccdfefffffffdfdffff77g21/55dfdg32/7g10/7f5fffdfdfdf7d5fdfffffffdddfff",
  "dfffff"]

/-- Packed bitset 6 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask6 : Nat := sunMask% [
  "ffffff9f9fffffbg13/bg57/bfbfffffffefffefffffffffbfeg13/bg18/bffbg37/9g17/bbg10/bfffbff",
  "fffffbbffbg13/dfffdg55/dfffffeg15/eg11/efffffffcfffffdg11/9g17/bfffbg37/9fffffafffffbg",
  "17/2g15/efdg11/bg71/7g17/3f7fbg211/7f7g21/7f7fffffffffdg21/bg74/bg23/bffag15/bfffffbg2",
  "5/eg35/eg20/bbfaffffffffbffafffffeg37/7f7feg37/7f7fffff7feg29/efffffffdfffffffbg11/bg4",
  "5/7f7fffffbg27/efffffeg11/dfffdg25/cddfeg25/dfdfdfffffff3b3g28/dffag163/7f7g27/7fbfff6",
  "f7fff7b3fff6b3feg21/bg195/bfbffffb7ffffbffff3f3fbg239/ag19/efffag32/bg40/5ffffffbfffff",
  "bffff7g49/bg11/bfbg51/7fffffbfbfffffffff7g57/5f5g27/7fffff7fffff7f7fffefffefffffff7g11",
  "/dg47/efffeg43/efdg21/eddfefffdfeg26/bbg10/ddg29/dffffbffeg20/d9fbg14/ddfefffffffdfdg2",
  "7/dddfdg45/7g10/ddg21/"]

/-- Packed bitset 7 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask7 : Nat := sunMask% [
  "ffffef8fffffffffbg11/bg47/bg11/bg11/eg11/eg127/efffefdfffdg61/eg15/eg11/cfffffffdfffff",
  "dfffffag23/bg47/afffffbg17/ag17/dg12/bg20/bfffffffbg41/7g18/bg178/77g34/77g26/dfffffff",
  "dg11/afffefaaffbffeffbfffffffaaffbfffffffbbg40/33ffff76g22/eaffbg13/9g29/2bffeg32/7ffe",
  "g19/a9ff9fffffffc9ffafedffcffeg34/76ffeg37/77ffffffffeg26/effeg121/efffefcfffdg25/afff",
  "eg37/3fffbg29/ag13/9fff9fffffbfffffffbg53/bfffbg17/9g25/eaffbfffffbg19/77g34/62ffff7bf",
  "fbf62ffeg23/bg14/affbffeffbffffffffbffbffffffff3g38/eg38/cffcg245/effffffffeffbfffffff",
  "fbffbffffffff3g50/ag11/effffffffeffeffffffffeg11/eg11/ag47/bfffff3fffff2g23/efffffeg20",
  "/bg11/bffffffff7g35/7fffff7ffffffffbg11/9g17/dfffffeg31/6fffeg31/7fffff7fffffcfffeffff",
  "fffefffdfffffffdfffffcfffcg14/eg11/eg10/eg47/eg33/effaffeffag17/ag11/affeg32/bffeg20/d",
  "ffbg14/cg10/dg30/7g35/7g46/"]

/-- Packed bitset 8 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask8 : Nat := sunMask% [
  "ffafaf8f9g15/bfafbg43/bfbfbfffffffdfbfbfffffffaf9fafffffffffcfeg127/eaffefdfffdg13/eeg",
  "14/cg31/eafffffbfffff2g11/8ffcfffffffcfffffddffffafffff8g17/bg47/2fffffbg17/2g11/effff",
  "fdg33/bfffffff3f7g39/3bg16/7b7fbffffffffbg166/777g33/777g21/7fffdg260/eg24/efffffffff7",
  "67feg37/7f7ffff65feg20/ecfeffedfdfeeafbfdfff9g13/efbg45/7f3fbfff3g27/efffffefffffeeefe",
  "fcfffdg25/989feg31/72ffef333g28/98f9fccffdfffffff9fff9g13/bg11/bg35/bfffbfbg33/bffffff",
  "feaafafefbfbg25/7f3g33/623fef7b3fff623feffffffff7ffbffffffffbbfbg44/5g38/eff7fffffeg23",
  "/cffcffcffdffbafbfffffbg25/756feg32/32fbffbffff3f1fbg20/dcfefffdg124/affag32/3g38/bg11",
  "/affffffff7g10/eaffaffffffffeeg22/ag12/2g34/a2ffff33ffff61g11/3g10/caffffeeffffeafffdf",
  "bf9g13/efafbfffffff56ffdg31/66ffff77ffff6fbf9fffffff6g11/eeafffceefdfefffeg19/eg11/5f5",
  "fcg31/7f7fff7f7fffcfffcfffffff7f7fdfffffffdfffdfcfffdfffbfbg21/bfbg11/dg39/bfffefbfbg1",
  "9/eccfcffffffffaffafffbg16/aag10/9cfeg32/bffeffffffffbg11/99fbg14/cdfffffffffdfdg27/dd",
  "cfdg32/7g12/7g10/ddfdg15/efff"]

/-- Packed bitset 9 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask9 : Nat := sunMask% [
  "ffefefff9g15/bg73/bfefffffffffefeg127/efffefdfffdg13/eg47/eg27/efffffffcfffffdfffffaff",
  "fff9g17/bg53/bg17/2g11/efffffdg33/bg307/7g264/eg107/eefeffffffffeafffdg19/bg45/7f7ffff",
  "f3g45/dg71/3f3g29/9fdfdfffdg11/9g65/bg284/befbfffffbg63/6fbfffffff3fffbg21/efeg128/bg1",
  "07/bg11/eeg22/ag12/eg35/effffbg18/bg16/eefffffffffdfff9g17/bg43/6fffff7fffff6fff9fffff",
  "ff6g11/efffffcfffdfefffeg19/eg47/7f7fff7f7fffefffcfffffff7f7fffffffffdfffdfdfffdfffbfb",
  "g21/bfbg51/bfffefffbg19/eccfeffffffffaffafffbg16/aag11/eg37/eg20/bbfbg14/eg10/dfdg29/e",
  "g59/dg17/efff"]

/-- Packed bitset 10 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask10 : Nat := sunMask% [
  "ffffefcfdg63/bg11/dg15/eg11/eg127/efffefdfffdg13/eg47/eg27/cfffffffcfffffdfffffag23/bg",
  "47/2fffffbg17/ag17/dg83/7g18/b7g178/7g62/dg260/eg35/6ffeg44/67feg26/eg10/dg17/eg47/7f7",
  "g33/efffffefffffefffefcfffdg29/eg31/7fffef3f7g29/dfbfcfffdfffffff9fff9g13/bg53/bg47/ef",
  "ffbg61/637fff7b7fff62ffeg23/bg44/7g38/eff7g29/dffeffcffdffbg35/7ffeg32/bffbffbg32/eg16",
  "4/3g38/bg11/bffffffff7g10/eeg11/eg23/ag47/b7ffff37ffff65g11/7g10/cfffffeg14/9g17/bffff",
  "ffff7g35/7fffff7ffffffffbg29/dg205/eg36/affeg20/ag11/bffeg32/bffeg20/bffbg14/eg10/dfdg",
  "64/7g12/7g33/"]

/-- Packed bitset 11 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask11 : Nat := sunMask% [
  "ffbfef9f9g19/bg47/bfffffffffbfffffffffefbfag11/eg127/efffefdfffdg13/eg15/dg31/eg27/eff",
  "fffffcfffffdfffffafffff9g17/bg47/afffffbg17/2g11/efffffdg33/bfffffff7f7g39/3bg16/7f7fb",
  "g175/7f7g33/7f7g21/7g264/eg34/7f7g39/7f7ffffe7feg26/efffffeffffdg19/bg45/7f7fffffbg39/",
  "eeffefdfffdg25/dcdg39/3b3g28/ddf9g127/efbg33/7f7g33/6b7fff7b3ffffa3g23/bg130/bbfbfffff",
  "bg25/7f7g34/b7fbffbffff3f3fbg23/eg131/bg71/bg11/bg23/bffffffffeg23/ag47/b7ffffb7fffff3",
  "g11/3g10/cbffffeffffffbfffffbf9g15/bfbg57/bfbg20/efffffeffdfffffeg31/5f5fdg31/7f7fff7f",
  "7fffefffefffffff7g11/dfffdfcfffdg85/eg23/ecdfeffffffffaffag20/abg11/dg34/bffeg20/99fbg",
  "14/cdfffffffffdfdg27/dddfdg45/7g10/ddg21/"]

/-- Packed bitset 12 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask12 : Nat := sunMask% [
  "ffffffffdg15/bg47/bg25/dfefffffffffdfeg127/efffefdfffdg13/eg47/ebfffffbfffffbg11/9ffef",
  "ffffffcfffffddffffafffff8g17/bg53/bg17/2g11/efffffdg714/edfefffdfdfffffffdg65/7f7fbfff",
  "7g27/efffffeg11/dg65/7fffff3f7g29/dfdfdfffdfffffffdfffdg61/bfffbg272/cffdffcffdffbg71/",
  "bffbffbg29/ddfefffdg124/ag35/bg70/eeg11/eg23/ag47/b7ffffbfffffe5g11/7g16/efffffeffffdf",
  "ff9g17/bffffffffeg40/7fffff6fffbfffffff6g11/eeffffceffdg367/dfdg77/7g33/"]

/-- Packed bitset 13 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask13 : Nat := sunMask% [
  "a2fbeb81fb41g10/99a2f32382f10180f14780f5f1ffffffe4f5458ff901c6f5c5a0f123b3ffb398f107ff",
  "fffff0f105f1f121caf9c9g126/32fbea11fb19ffffff9ffff832f32a33f108f4f14cf8f108ffffff55f54",
  "cfff90854f5fc32f11a33f33bf8f12dffffff98f10c11f12a98f98f51f93d26fbfaf4f908ffffff0fff1fb",
  "6f32206f110f4f5458cfb88ffffff44f7445ffd4ccffddc34f54abffbfbfcf104ffffff84f10405f1248cf",
  "98804f9043fffeabbfb22ffffff3fff767ff7663bf322ffffff3bf722ffffff7fffe63ffb22ffffff3bf33",
  "33bf3337bf3a7ffffffbbf326fbf323ffffff3ffb2633fbff10fd14ffffff1fff14bafbbe9affbc98f9dc1",
  "0f114ffffff5cf5541ff91454f57474f55633f33718f114ffffff90f11f33f136d8ffbc98f99cffffff51f",
  "b51ffffffdfff9977f33353f91173f377g18/5ff951f5f55573f333f3f3bb79ff15ffffffd1f115f3f931d",
  "fff9dffffffa2fffa20ff81ffffff6fffd422f3af3bf19120f5c420f180ffffff64ffc4fffba075f5d539f",
  "f9333f3b36cf5c4ffffffe4fff421f5a1e8f9af31f9973ffbfb04fd08ffffff4fff5c22f3225ff10f00f14",
  "440f9f0ffffff44f54c1fff5144f55464f5463bf3734ff544ffffff80f11481f12189f98864fd4466fffeb",
  "8f998ffffff2fff102ff32f26f94122f366g12/65f54f3ff900fcfdcfa8f10273f73328f10fffffffa0f30",
  "4f1f130a8f98828f90466ffea54ff08ffffff4fff306fff2266ff2244ff4454ff00ffffffccfffc4ffff04",
  "4ff6664ff0277ff33g13/4ff4445ff30ccffc866ffae63ffea01ff00ffffff0fff11ffffff07ff2089ffec",
  "23ff22ffffff45ff440fff0845ff4431ff0233ff330dff04ffffff83fff449fff089ff889dff8c3ffbfb1d",
  "f919ffffff1fff113ff33f3ff1111df1551ff111g12/5ff911fdf5553df1133ff337g12/9df3155dfd759d",
  "fd991df91573fffbe8f98affffff4fff12ffffffd2f10244f146d1f313ffffff44f7576ff9025cf5f660f1",
  "0f7bf33f48f106ffffffc0f10651f133dffd9b53f917f2fbea22fb22g10/9823f32202f14211f15f8ff300",
  "ffffff77f7770ff900ffffff6ff10233f33g19/89f9aa88ff8f00f90422fbeeg12/0fff50aaffea02f5400",
  "0f14401f342ffffff44f54fffffff44f746e8f9cf33f37708f544ffffffaff3668ff9f888f9c8f3f94423f",
  "beag12/0fff3022f32202f10288fffc4ff100ffffff46fff40fff9044f54420f90233f33348fd04ffffffc",
  "0f5041ff12098f98800f91462fbea62fbaaffffff7fffb3faffaa66f3a2f2f3f662f3a3ffffffe6f7eefff",
  "bb266f7e672f3a2ffffffeaf7a6ffffffe2f3a663f3a2eafbaaffffff26ffea80f9f1ffffff2fff3262fb2",
  "20ff90400f9c4e6ff66ffffff44ff462fff2244fd44f1f997f7ff7708f9ffffffffaff90441f9a088f9882",
  "4fd0623fbfff1f910ffffff0fff1023f33f0ff31067f77f89f99affffffc5f5f48ff99867f77621f3f677f",
  "7f70fff14ffffff89f11401f13089f9dc01f91f2ffbea0ffbf8ffffff0fff18f2f32effffff02ff4c00f10",
  "affffff5cf54c0ffd0c64f76e31f91b33f33b08f18cffffff80f10cffffff99f99b00f90c7fffef74fd45f",
  "fffff6fff5f76f76766f54564f555fcf545ffffff66f5f56ffdf564f56564f54777f7776cf545g18/ecfdc",
  "d64fd45aafbeaecfdecffffff8fffb8faffaaaaffaa88ffec88f9affffffffcfdecbff9bddcfdeca8f9aaf",
  "ffbbbd9f9bdffffff88fdaccff9a888ffa8c8fdac3ffbff99f9ddg12/37f37713f5d59df9dd15f15ffffff",
  "f55f5551ff95d55f5f531f15ffffffff9f175ffffff91ff5731f975d9f9dd33fb77"]

/-- Packed bitset 14 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask14 : Nat := sunMask% [
  "a2fbeb81fb01g10/99a2f32382f10180f14780f1f1ffffffc4f5458ff901c6f545a0f123b3ff3398f107ff",
  "fffff0f105f1f1218af989g126/32fbea11fb19ffffff9ffff832f32a13f108f0f14cf0f108ffffff55f54",
  "cfff90854f5fc32f11a33f33bf8f12dffffff90f10c11f12a98f98f11f93d26fbfaf4f900ffffff0fff1f3",
  "6f32206f110f4f5458cfb88ffffff44f7445ffd44cffddc34f102bffbbbfcf104ffffff84f10405f1208cf",
  "98804f9043fffea3bfb22ffffff3fff327ff7663bf322ffffff3bf322ffffff7ff7663ffb22ffffff3bf33",
  "33bf3333bf327ffffffbbf326fbf323ffffff3ffb2633fbff10f914ffffff1fff14bafbbe9affbc98f9dc1",
  "0f114ffffff54f5541ff91454f57474f55633f33718f114ffffff90f11f33f13698ffbc98f99cffffff51f",
  "b11ffffffdfff9973f33353f11173f377g18/5ff911f5f55573f33373f33359ff15ffffffd1f115f3f131d",
  "fff99ffffff22fffa20ff81ffffff6fffd422f3af33f19120f1c420f180ffffff64ffc4fffba075f5d531f",
  "f9333f3b36cf5c4ffffffe4fff421f1a1a8f9af31f9973ffbfb00f900ffffff4fff5422f3221ff10f00f14",
  "400f1f0ffffff44f5441fff1144f55464f54633f3334ff544ffffff80f11401f12189f98864fd4466fffeb",
  "8f998ffffff2fff102ff32f22f10122f366g12/65f54f3ff900fcfdcf20f10233f33328f10fffffffa0f30",
  "4f1f130a8f98820f90466ffea54ff00ffffff4fff306fff2266ff2244ff4454ff00ffffffccfffc4ffff04",
  "4ff6664ff0277ff33g13/4ff4445ff30ccff8866ff2623ffea01ff00ffffff0fff11ffffff03ff2089ffec",
  "23ff22ffffff45ff440fff0045ff4431ff0233ff3309ff04ffffff83fff401fff089ff8899ff8c3ffbfb1d",
  "f911ffffff1fff113ff33f1ff1111df1551ff111g12/1ff911fdf5553df1133ff333g12/9df3155df5759d",
  "f9991df91573fbfbc8f98affffff4fff12ffffff52f10240f14651f313ffffff44f7574ff90254f5f660f1",
  "0f73f33f48f106ffffffc0f10651f133dff99b53f917f2fbea22fb22g10/9823f32202f10211f15f0ff300",
  "ffffff77f7770ff900ffffff2ff10233f33g19/89f9aa88ff8f00f90422fbeag12/0fff50aafbea02f1400",
  "0f14401f342ffffff44f54fffffff44f746a8f9cf33f37308f144ffffffaff3668ff9f888f9c8f3f94423f",
  "beag12/0fff3022f32202f10288fffc0ff100ffffff46fff40ffb1044f54420f10233f33308f104ffffff8",
  "0f1041ff12098f98800f91462fbea62fba2ffffff7fffb3faffaa62f3a2f2f3f662f3a3ffffff66f7e67ff",
  "bb266f7e672f3a2ffffff6af3a6ffffffe2f3a663f3a2eafbaaffffff22fbea00f9f1ffffff2fff3222fb2",
  "20ff90000f94466ff66ffffff44ff462fff2244fd44f1f91377ff7708f9ffffffffaff90401f92088f9882",
  "0f90623fbfff1f910ffffff0fff1023f33f0ff31067f77f89f99affffff45f5f48ff99867f77621f3f277f",
  "7f70fff14ffffff81f11401f13089f99801f91f2ffbea0ffbf8ffffff0fff18f2f32affffff02ff4c00f10",
  "affffff54f54c0ff90844f76e31f11b33f33b08f10cffffff80f10cffffff99f99b00f90c7fffef74fd45f",
  "fffff6fff5f76f76766f54564f555f4f545ffffff66f5f56ffdf564f56564f54777f7776cf545g18/ecfdc",
  "d64fd45aafbeaccfdecffffff8fffb8faffaaaafbaa88ffec88f9affffffffcfdec9ff9b9dcfdeca8f9aab",
  "bfbbb99f9bdffffff88f9ac8ff9a888ffa888f9ac3ffbff99f9ddg12/33f37713f15599f9dd11f15ffffff",
  "f55f5551ff95555f5f531f157fffffff9f175ffffff91ff5731f17599f9dd33fb77"]

/-- Packed bitset 15 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask15 : Nat := sunMask% [
  "ffffffcg17/afffag43/abffafffffffdg15/ag11/eg128/bffea95ff7g13/bffffafffffff7ff6eg30/bb",
  "fffab3ff7bf9g11/9ff6effffff99ffffddffffag10/8g12/bffffbg42/3ffffabffffbfffffcffffff9ff",
  "ff4ffffffaffff8cffffcffffeeffff7g17/eeg42/3bff33g19/bffeeg17/efbfffff5ff35g13/bffbg44/",
  "7ff7ff3ff7ffdff7dfffffff3ff3ffffffffdfffdfdfffdffffff77ff73g25/7fff7g41/b7fff77g11/dff",
  "ffffdg11/affffa6fffb3g12/afffag12/eg36/3ffff76fffe6ffffffeg11/efffbg14/dfffcg12/abffaa",
  "fffffffbffeeg30/efffeeffffffdfffefffffff89ffbcffffff89ffbcedfffcfefffffeg29/6ff6g35/eg",
  "32/effeffeg10/5dffb9g12/efffeag10/eg31/7fffb3fffff7g13/cffe4ffffffcfffe8eg11/5g65/3fff",
  "3f3fff7g13/bg15/bfdg10/b9dffbdg12/bg47/bfffb3bfff77g12/9fffb5g13/dfffdg126/26ffb6g12/b",
  "bffbbfffffff3ff7g31/6fff6233ff7g25/8dffbfccfffcfbfffeg18/bbffeafffffff7ff6g32/bfffffbg",
  "29/dffecfffffcg121/effeag22/aafffffff2fff6g34/b3fffffffaffa6fffffff7ffeefffffffeffeeff",
  "fffffeg23/ag11/2g35/bfffff7fffff8g23/8fffffeffffbbffffffff3g13/abffbffffffff7ff7g32/3f",
  "fff77ffff2fff3fffffff8g11/abffffeg129/effcfffdg60/eg11/edffedg24/ecg130/ddfffdg73/dff7",
  "g19/ddfffdffffff"]

/-- Packed bitset 16 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask16 : Nat := sunMask% [
  "ffffffeg17/ag47/bbg170/efbg17/bg12/7ff6g31/bbffffb3ff7ff9g11/9ffeg14/dffffag23/bg53/bg",
  "10/dffffffbffff5ffffffeffffdeg282/7fff7g59/dg295/7ff7g68/effeg31/eg47/7fffb7fffff7g24/",
  "efffefeg77/3fff7f3fff7g109/bfffb7ffff77g193/7g38/77f7ff7g26/dfffffcfffdg37/7g35/bfffff",
  "bg29/dffedfffffdg121/eg39/7g34/b7g10/b7g19/eg11/eg23/ag11/2g35/bfffff7fffff8g29/efffff",
  "bg23/bffbffffffff7ff7g32/3ffff77ffff6fffbfffffffeg11/ebffffeg485/"]

/-- Packed bitset 17 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask17 : Nat := sunMask% [
  "g28/eg47/eg23/eg11/eg131/eeg23/eg10/6eg30/bfffffbfff7g17/eeg18/ag23/bg47/3ffffebg10/cg",
  "11/cffffffeffffdeffffdg72/3bffb7g19/bg29/5ff75g16/bg44/7ff7ff3ff7ffdg11/bffbffffffffdf",
  "ffdfdfffdffffff77ff77g25/7fff7g42/7ffff7g11/dg18/affffefffff7g12/afffag49/3ffff76fffe6",
  "g18/efffbg14/dfffdg13/bfffeg47/eg18/affffcffffffe9fffdedfffcg127/dfffdg12/efffeeg10/eg",
  "35/bg20/cffecffffffefffedeg132/dfffdg12/bg53/bg17/bfffbdg13/dfffdg126/37fff7g12/bbffbf",
  "fffffff7ff7g31/7fff67g36/ecfffcfffffeg18/bg12/7g71/dfffdfffffeg124/eg23/befffffff6fff6",
  "g34/bffffffffbffaeg11/eg10/effffffffeg23/ag11/6g35/bfffff7fffff8g23/afffffefffffbfffff",
  "fff7g14/bffbffffffff7ff7g32/3fffff7ffffffffbg20/bg134/effdfffdg73/dffedg24/ecg131/dfff",
  "dg73/dg23/dfffdffffff"]

/-- Packed bitset 18 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask18 : Nat := sunMask% [
  "ffffffcg65/bbg10/dg15/eg11/eg131/efdg33/6g41/7g17/efffffffdfffffdfffffag23/bg47/3fffff",
  "bg10/dffffff9ffff5ffffffeffffdcffffdg97/bg179/7fff7g59/dffffffdg11/afffffefffbg13/afff",
  "bg49/bfffffefffeg19/efffbg44/bffeg35/eg19/89ffbfffffffc9fffdedfffdfeg35/6ff6g74/eg10/d",
  "fffbg13/eg51/bg31/efffefeg11/dg65/7fffbf3fff7g29/bfdg11/9fffbg13/bg53/bg17/9fffbdg148/",
  "bg14/bffbffffffff3ff7g35/e7f3ff7g26/dffbffcfffdfbg35/7g35/bfffffbg29/dfffdg154/bffffff",
  "ff3fff7g34/bg11/bffffffff7g11/eg11/eg23/ag53/7fffffag23/8fffffefffffbg23/bffbffffffff7",
  "ff7g32/3fffff7ffffffff3g20/bg214/effffdg25/dg130/dg81/7g31/"]

/-- Packed bitset 19 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask19 : Nat := sunMask% [
  "g24/eg47/eg171/eg32/7ff6g32/bfffff3ff7ff9g11/9ff6ffffffff9fffffdffffag10/bg12/bffffbg4",
  "8/bffffbfffffeg23/befffffffffeeg22/eeg42/3bffb3g19/bffeg18/efbg23/bffbg44/7ff7ff7ff7ff",
  "dfffdfffffffbff3ffffffffdfffdfdfffdg11/bg25/7fff7g41/bfffff7g30/affffafffffbg12/afffag",
  "12/eg36/bfffffefffeeg22/bg167/6g71/eg31/efffebg10/eg35/bbg19/cffeg11/e9g150/bg47/bfffb",
  "bg199/7g38/76f7ff7g32/cfffcfffffeg18/bffffafffffff7g71/dfffdfffffcg121/eg26/bbg11/6g34",
  "/bbg10/beg31/eg23/ag11/6g35/bfffff7fffff8g29/efffffbg23/bffbffffffff7ff7g32/3fffff7fff",
  "fffffbg20/bg134/eg320/dg34/"]

/-- Packed bitset 20 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask20 : Nat := sunMask% [
  "a7ffef8fff6g17/2f8fffeg20/7ff7fffff7fcfffffa3ffafbfffbffbff3g11/aff7g136/3fffee1fff7dg",
  "16/7ebfffecffff6cg17/dffff7c5ffffc3ffffe3fff7fffff6dg10/ec3ffffe9fffffdffffd27fffeffff",
  "2cg12/b7ff3f8fffbcg19/5fffdffff7ccffffebfffeebffffffdff2cffffff85fffc27ff2ecdffedcfffe",
  "c3fffffbbffb7g12/7ffff7bfffbg37/3bffb7ffffb77bffb7fffffffbfff7fbffb7g12/bfffff30ffb4g1",
  "2/beffbe9fffbcg19/cfffeffff74fffffc76fff633ff3719ff3fffffffb2ffbf33ff37dcfffddcfffcfff",
  "fff55ff77g18/dffffdf7fff7g30/77fff7f7ffff7dff75fffffffdfff5f7ff77dg11/a2fffe22ffa7g12/",
  "23ffafffffbfaag17/6fff6fffff67ffff73ffff733ffb77effe6g12/67fff7eaffbfffffff3fffff15ff6",
  "cg13/3ffaedfffaf81ff6cg13/5fffcffff7dcffffcf7ffeefbff7g13/81ffbca3ff2f89ffededffec66ff",
  "febbffbg13/2fff2fafffefa2ff66g13/7ff7fffff76ffffffaaffae73ff37afff6g26/effeeeeffeedcff",
  "aeg12/efffaeefffaeccffeg14/efffefffffdcffffeffffbg20/cffecffffbecfffedeeffef67ffee43ff",
  "26g18/8fffaf8bffeeg16/76ffff7e4ffff7ffffff33ff37g12/8ffff66bfff6fbffafffffffbfffff9dff",
  "bdg12/bfffffffffbdg35/dffffffbfffbg17/bdg12/ddfffd7fffffe8ffaeg22/aec4fff6g13/7ff77fff",
  "ffe5ffff662ffaf7bff3f6aff26g12/73ff37dfffbfdg11/22ffa6g12/33ff37bffffe91ff7g14/7ff77g1",
  "2/6fffag25/abffaeffffffccffecf3fffeg18/bbffff9ffffcd5g17/7g15/efbffffbbffff1bfff4fffff",
  "fbg11/ddfffdfffffe23ffeg19/2bffffafffafaeg17/6g16/2affafffff7f6eff2fffffffe6ffefbfff3f",
  "bfffaffffffff3ffeeg19/affaeffffaef2fff6g13/7g15/7ffffbefffffffbffbg11/e6f3ffa6ffffefff",
  "fffffeffeg20/2ffefdfffafd4ffeg14/6g10/5fffffffffbff7ffff58g14/bf73ffaffaffbffeg29/3ff3",
  "fffffbff7ff7g14/7g17/3fffff7ffffffff3ffffffffbffbff7ff7ffbg10/3fffee2ffffeg13/eff6efff",
  "fff8aff6cg13/efffeffff7c7fffff3fffbf3bff3f88ffafffffffcdffecffffff99ffffeeffeeffffeffe",
  "ffeg24/deefffdg23/dg18/ecffedg18/ecffeffdffffaaffefecffeg14/affafafffaf88ffeg25/dfffff",
  "aaffafffffbg13/88ffbfefffaff8ffafccffefffffffddfffdg18/dffffdddfffdg16/7dffff7f7ffffdf",
  "7g11/dff7dffffffddffff77ff7fddfffdffffff"]

/-- Packed bitset 21 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask21 : Nat := sunMask% [
  "efffefcg21/bfbfffeg37/bfffbg11/bg11/ag143/efdg27/eg47/7fffff6g11/efffffffdfffffdfffffa",
  "g23/bfffffbg41/bfffffbg17/8g11/efffffcfffffbffffffbg22/bg51/bg14/bg29/9ffbg17/bg44/7ff",
  "fff3ff3ffbff7ffffffff3ffbffffffffdfffffdg10/dg30/7g70/dg11/afffffafffbg13/afffbfffffff",
  "ag41/3fffff7fffeg19/efffbg13/ddg26/efabffeg35/eg19/89ffbfffffff89ffffedffeffeg32/eff6f",
  "f6g47/6g26/effeg121/efffefcg23/bfffefafffeg37/3fff3g29/bg13/9dffbg13/bg53/bfffbg17/bg1",
  "3/ddg10/e8ffbg26/6g34/63ffaf7bff3f6aff6g19/dfffbg14/affbg14/bffbffffffff3ff7g35/ag38/c",
  "ffeg245/eg23/bfffffeff2g38/bg11/bg11/eg11/effffffffeg23/ag53/7fffffag23/afffffeg29/bff",
  "bffffffff7ff7g32/7fffff7ffffffff3g11/bffffffffbg134/effeg28/eg47/eg30/dffffaaffefeeg17",
  "/affbfbfffefaaffeg31/abffeg19/9dg16/ccg10/ddg65/7g14/7g19/ddg10/"]

/-- Packed bitset 22 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask22 : Nat := sunMask% [
  "g73/bffag23/ag143/eeg29/eg53/dg10/eeg17/deg54/5g41/dg10/efffffeg12/bffbg61/7bffb7ffffb",
  "7g13/bfff7g25/5fff5g43/dg17/7g11/dg11/bffbffffffffdfffffdfffdffffff77ff77g25/7fff7g42/",
  "7ffff7g11/dg18/effffe7ffff7g47/7g18/7fffb77fffe6g18/efffbg14/dfffdg43/dfffeg17/eg18/e9",
  "ffbcfffffff9fffdedfffcg175/efffeg37/cffecffffffeffffdeg132/dffbdg70/bg17/bdg13/dfffdg1",
  "0/bg24/efffffeg30/efffafffffbfefffaeg22/bg13/73ffb7g25/7ff7g14/7ff77g12/7fffag37/ecfff",
  "cfffffeg29/ef7g35/bfffffbg29/dfffdfffffeefffeg32/eg17/6g16/eeffeffffffffeffefffffffeeg",
  "26/eg30/ef6fff6g34/befffffffbffbg11/eeg19/effeg32/6g17/6g20/bff7fffff8g23/afffffeg41/7",
  "ff7g14/7g17/3fffff7ffffffffbg11/bffffffffbg167/eg47/cffedg25/dg44/eg31/efffag19/eg96/7",
  "g11/dfffdg19/dfffdffffff"]

/-- Packed bitset 23 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask23 : Nat := sunMask% [
  "fffffff7g46/e7f7ffeg26/7g11/7fff7g140/eag31/6ff6eg16/eefffff8ffffff33f77f33f37ff8f1fdf",
  "ffffff9f3ecb1f1ffb9f9fff9fffdaefffbfdf9fbg42/76f7fe7g17/bffbfbfcf3fefffffffcfffe75ffff",
  "bcf9fbaef9fffffffbg48/7ffff7g12/3bf7b33bf3b37ff7f7fffffffff7e6fbf3g13/efbfffff5fd75g53",
  "/5fffffff7f77ff7f33ffdf1f5fffffffbf33ffff5fff9ffbdf9fdfdffffff77fb73g25/7f7f7g37/bf3fb",
  "7bfff7fffffffbfbfdf3fbg14/affffafffff1g29/eg12/6fffe7g18/3fffb36fffe6g12/3ffffffff9bfb",
  "ff9ffbffffbfdfffdg29/eg17/efffffdffffffeffffebffbfbg12/affdfcfdfdffb9f9f9fdfdfcefffffb",
  "ffdg29/76g13/6ff76f7g11/afffeg28/5ffbg18/dfff9g42/eefffeeg11/effffag19/cffecg11/9eg125",
  "/bffffbfdfdfdg53/bffffffbfffbbbffbbg13/bdfbbdfdfdfffffffffdfdfdg126/37ff77g25/7f77g13/",
  "77f7f7g12/7fff23g24/b9fdffffffffe8fdfcfefffeg31/6f7f6g30/effffff7f3f7g12/aff3f6fffffff",
  "cfdfdfffbfeefffeg49/66ffff6g11/efffeffff77ffefdefffffffeef77g10/dfffefffffeffeg34/7f6g",
  "15/7fefffff2fffffff7f7bbfffffffbf7aefffffffff7eeg19/effeefffdf1g25/6fff6g13/6ffeffffff",
  "6fffffff3fff7f7fff7f8g15/df1fdfffafbbbfefdfffbfffffff97g26/7f77g14/7f7g15/3fffff7f7fff",
  "fffbg10/93ffbf1fffbg167/eg17/eg29/cffedg24/ecfdg129/dfdfdg42/7ff7g27/df7g15/5fffffdfdf",
  "dffffff"]

/-- Packed bitset 24 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask24 : Nat := sunMask% [
  "g244/ebg31/7ff6g38/3fb7ffbf9fffffffffbfbeffffffffbf9fffbffffaffffffffbfbg66/bffbfbffff",
  "feg21/9fbaff9g102/eg18/efbfffff7ff75g67/7f77ffff1fdfffffffbf33ffffffffbffbdfbfdfdg37/7",
  "f7f7g39/3fbfffff7fffffffffbg20/affffafffff9g29/eg36/bfffffefffeeg22/bfbff9g13/dg29/eg5",
  "4/ag12/bfffdfffffceffffffffdg29/76g176/effeg12/9g135/dfdg69/bg14/bfffbg16/dfdg157/7g76",
  "/eafffcfeg35/6f7g41/bg14/aff3fffffffffefffdfffbffefffeg80/efdffffffffeef7g15/efffffeff",
  "eg34/7f6g43/bf7aefffffffff7g21/eg35/6g41/7fffffag29/efdfffbfffffff97g26/7f77g38/7fffff",
  "fffbg20/bg219/dg24/effdg131/dfdg101/dffffff"]

/-- Packed bitset 25 in the quad geo5r08pos x certificate. -/
noncomputable def certificateQuadGeo5R08PosXMask25 : Nat := sunMask% [
  "g244/eag66/73ff7f73ff7ffffffdfffffffbffeefffffffbg10/eg96/dg16/eg10/bg66/7bffb3g49/5ff",
  "75g61/7ff7ff7ff3ffdg11/bffbffffffffdfffdfdfffdg37/7fff7g41/b7ffff7g11/dg18/effffbfffff",
  "7g66/7fffb76fffe7g22/bg12/bfdfffdg29/eg30/effffefffffbg17/cfffffff9fffdfffffcg217/cffe",
  "cg11/dg208/bg14/dffbdg13/dfffdg126/77ff77g25/7ff7g31/7fff23g37/dfffdfffffeg31/7g41/7g2",
  "9/dfffdfffffeefffeg67/efffefffff7ffeffeffffffffeg17/effffffffeg36/6g34/bbfffffffbffaeg",
  "10/eeg19/effeg32/6g35/bfffff7fffff8g23/afffffefffffbffffffff7g26/7ff7g32/3fffff7ffffff",
  "ffbg11/bffffffffbg167/eg47/cffedg24/ecg131/dfffdg73/dg23/dfffdffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R08PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R08PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R08PosXMask2
private noncomputable def m3 : Nat := (sunMask% ["g2880/"])
private noncomputable def m4 : Nat := certificateQuadGeo5R08PosXMask3
private noncomputable def m5 : Nat := (sunMask% ["g2880/"])
private noncomputable def m6 : Nat := certificateQuadGeo5R08PosXMask4
private noncomputable def m7 : Nat := certificateQuadGeo5R08PosXMask5
private noncomputable def m8 : Nat := certificateQuadGeo5R08PosXMask6
private noncomputable def m9 : Nat := (sunMask% ["g2880/"])
private noncomputable def m10 : Nat := (sunMask% ["g2880/"])
private noncomputable def m11 : Nat := certificateQuadGeo5R08PosXMask7
private noncomputable def m12 : Nat := (sunMask% ["g2880/"])
private noncomputable def m13 : Nat := certificateQuadGeo5R08PosXMask8
private noncomputable def m14 : Nat := certificateQuadGeo5R08PosXMask9
private noncomputable def m15 : Nat := certificateQuadGeo5R08PosXMask10
private noncomputable def m16 : Nat := certificateQuadGeo5R08PosXMask11
private noncomputable def m17 : Nat := certificateQuadGeo5R08PosXMask12
private noncomputable def m18 : Nat := (sunMask% ["g2880/"])
private noncomputable def m19 : Nat := (sunMask% ["g2880/"])
private noncomputable def m20 : Nat := certificateQuadGeo5R08PosXMask13
private noncomputable def m20c0 : Nat := certificateQuadGeo5R08PosXMask14
private noncomputable def m21 : Nat := certificateQuadGeo5R08PosXMask15
private noncomputable def m22 : Nat := certificateQuadGeo5R08PosXMask16
private noncomputable def m23 : Nat := certificateQuadGeo5R08PosXMask17
private noncomputable def m24 : Nat := certificateQuadGeo5R08PosXMask18
private noncomputable def m25 : Nat := certificateQuadGeo5R08PosXMask19
private noncomputable def m26 : Nat := (sunMask% ["g2880/"])
private noncomputable def m27 : Nat := certificateQuadGeo5R08PosXMask20
private noncomputable def m28 : Nat := certificateQuadGeo5R08PosXMask21
private noncomputable def m29 : Nat := (sunMask% ["g2880/"])
private noncomputable def m30 : Nat := (sunMask% ["g2880/"])
private noncomputable def m31 : Nat := certificateQuadGeo5R08PosXMask22
private noncomputable def m32 : Nat := certificateQuadGeo5R08PosXMask23
private noncomputable def m33 : Nat := certificateQuadGeo5R08PosXMask24
private noncomputable def m34 : Nat := (sunMask% ["g2880/"])
private noncomputable def m35 : Nat := certificateQuadGeo5R08PosXMask25
private noncomputable def m36 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [20, 31124, 53763, 47242, 30245, 35449, 43527, 134865, 7376, 111879, 53782, 53801, 43562, 96068,
    85540, 53843, 53813, 53916, 214244, 85780, 45774, 68898, 30257, 53967, 27416, 54122, 54134,
    54214, 71588, 71601, 54239, 47582, 119335, 24181, 7861, 54245, 54265, 54185, 33662, 54425,
    18988, 109479, 7772, 8268, 8085, 47981, 54294, 106145, 42502, 1182, 189869, 135243, 54703,
    54790, 211867, 30438, 54985, 64414, 26485, 54749, 226724, 54668, 150402, 180308, 100861,
    30589, 216040, 44100, 54028, 54723, 126856, 1163, 21190, 19302, 54848, 54629, 54550, 54906,
    19251, 183266, 212333, 253800, 161336, 64717, 33962, 141842, 65419, 54469, 70766, 8571, 54956,
    189159, 54833, 135160, 54876, 30574, 27693, 54484, 54352, 7694, 27387, 64721, 905, 78925,
    48351, 54412, 48035, 114142, 41639, 55833, 223412, 161954, 212529, 55155, 55180, 190702,
    55507, 55199, 55209, 55276, 55290, 188808, 55976, 55619, 198305, 55989, 49006, 55299, 76205,
    25217, 155469, 84747, 55811, 56243, 145150, 210887, 55846, 96119, 55097, 218331, 55365,
    190516, 55446, 55525, 55946, 57706, 48935, 56588, 216619, 55606, 181692, 151908, 55663, 2315,
    56058, 56645, 42865, 88141, 49903, 35644, 56096, 113848, 55683, 46621, 56172, 56184, 56719,
    107757, 80320, 101629, 57898, 181608, 152055, 102800, 169824, 57978, 49567, 151090, 57251,
    184445, 216744, 57445, 66052, 56453, 83909, 57514, 38076, 190865, 57619, 56527, 55398, 55417,
    56553, 106638, 55247, 177005, 56095, 56678, 56694, 242445, 49164, 171976, 56752, 65714,
    190644, 50724, 12962, 56390, 66669, 69885, 57935, 57941, 3405, 272616, 12298, 56969, 210930,
    58133, 58172, 11394, 220130, 11409, 182589, 133188, 194462, 57132, 20932, 57209, 57276, 57292,
    119192, 58325, 58345, 57372, 20985, 175668, 58380, 177201, 58389, 58405, 57456, 156746,
    235629, 46981, 233362, 57600, 12859, 45727, 57653, 187682, 9473, 200936, 9166, 152312, 80369,
    58608, 84852, 169699, 175538, 166041, 168614, 218370, 80140, 120531, 57008, 132866, 72193,
    80540, 58069, 58090, 190663, 109757, 24814, 58217, 58250, 93854, 57222, 58742, 37470, 57306,
    58293, 57343, 206919, 58357, 206838, 57401, 57411, 12670, 98854, 58425, 58469, 34734, 58494,
    37522, 36827, 46185, 110215, 84705, 57587, 177387, 222916, 58569, 44040, 113981, 55260, 56902,
    194994, 69901, 58682, 58693, 49677, 122545, 50853, 247950, 110904, 12806, 87768, 44804, 59065,
    207255, 154914, 80892, 284660, 242212, 59212, 170339, 225828, 218484, 59221, 59232, 168930,
    289677, 59321, 254872, 59338, 59354, 38344, 229899, 293115, 289924, 181243, 162295, 59388,
    235859, 59404, 59417, 177759, 207368, 277272, 250367, 172967, 164729, 182353, 59434, 164420,
    254926, 133365, 162391, 210953, 277307, 199089, 146285, 59487, 283272, 268891, 197798, 59561,
    201527, 80962, 59612, 222226, 270208, 59669, 14089, 59706, 293044, 222604, 244576, 239719,
    59730, 172616, 80995, 261321, 185084, 59763, 59830, 59852, 67518, 59856, 222263, 268994,
    59930, 59952, 171846, 238973, 142033, 269892, 60057, 60074, 5218, 268157, 60092, 99563, 60102,
    146626, 73905, 286529, 121149, 207919, 60428, 293063, 5254, 60483, 236068, 60534, 185547,
    60579, 60636, 60654, 264589, 272867, 263357, 215277, 173858, 60710, 60729, 51554, 60755,
    245021, 60783, 178525, 60838, 120197, 60906, 60920, 237476, 116209, 60986, 137870, 60992,
    61018, 107237, 61107, 61126, 61157, 246859, 61173, 255096, 81887, 235083]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [61206, 234276, 61279, 241456, 61290, 116385, 285441, 15432, 51663, 138058, 51680, 61344, 61395,
    153380, 175723, 61414, 226260, 51823, 233472, 147277, 267663, 147282, 61644, 104248, 39699,
    232187, 204072, 234480, 221486, 61749, 130914, 253887, 165345, 61795, 208657, 61809, 52320,
    61881, 147720, 52411, 61893, 259845, 61936, 61964, 132519, 61976, 259724, 108000, 75924,
    104696, 138474, 62106, 124837, 62163, 124884, 62186, 118945, 236487, 228776, 29319, 138658,
    62218, 62230, 253387, 120380, 117247, 238398, 253398, 62319, 62355, 32451, 258612, 62412,
    62416, 124999, 117277, 153736, 32484, 193518, 29388, 225732, 289762, 7196, 270808, 225047,
    17117, 160535, 205125, 62826, 62848, 257144, 234849, 62873, 197082, 83148, 86939, 62901,
    275947, 62921, 62928, 186973, 199505, 289544, 63094, 192404, 63132, 163233, 270536, 45320,
    214855, 63155, 163259, 83341, 125337, 110792, 63198, 23453, 63216, 221826, 279326, 87089,
    250969, 161254, 259540, 110809, 63280, 117860, 239766, 239589, 263544, 274150, 245677, 225787,
    192526, 63327, 285963, 63339, 63375, 288481, 209582, 63401, 17827, 63445, 139339, 172628,
    230926, 83456, 68638, 276013, 141660, 63551, 63556, 63576, 282351, 292491, 243998, 263553,
    63635, 63648, 85468, 53645, 63683, 85479, 63769, 187467]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [210823, 23891, 7307, 23861, 63820, 35865, 23910, 132545, 68825, 24019, 68757, 64291, 63914,
    45678, 63930, 30313, 31342, 68806, 209, 71494, 74408, 69545, 47420, 63980, 68832, 63985,
    180269, 64108, 64038, 76468, 7570, 281, 27337, 64016, 64224, 307, 69173, 134888, 47356, 30405,
    134781, 188539, 7559, 64764, 258962, 64316, 100293, 100650, 121441, 193988, 192637, 134978,
    70703, 64138, 183848, 68933, 45443, 89150, 71674, 7796, 35405, 71663, 27536, 68972, 27631,
    209791, 64560, 35623, 8599, 8180, 69644, 24572, 71904, 1261, 64918, 70977, 24433, 33930, 1006,
    106292, 19060, 48066, 68954, 8238, 71935, 71836, 71850, 64441, 215953, 42830, 64586, 71861,
    114156, 66364, 72243, 20146, 8416, 77103, 204404, 48289, 113489, 33637, 210542, 149261,
    175445, 64803, 47870, 24456, 54941, 88932, 77174, 171478, 1575, 161490, 71960, 197597, 69705,
    49794, 223336, 37785, 162071, 47056, 65401, 30528, 72092, 26408, 47876, 65084, 1560, 66252,
    131870, 77242, 127509, 21368, 24762, 69750, 182445, 65017, 66441, 189549, 58626, 50414,
    172115, 20801, 80662, 11357, 122701, 184349, 69978, 70037, 12561, 66015, 114537, 89741,
    192849, 126092, 72794, 41571, 77789, 154849, 72828, 50590, 69184, 83942, 69072, 118424,
    151067, 260955, 165274, 233694, 74429, 230861, 34185, 109661, 151813, 141949, 220280, 85889,
    155390, 189278, 77555, 80361, 184616, 209917, 12977, 66767, 80443, 72493, 74461, 42561, 44529,
    4093, 122149, 72537, 72214, 58109, 122348, 183038, 58118, 72234, 2782, 58191, 12448, 44702,
    66906, 25442, 85013, 37889, 70122, 69530, 72282, 111716, 142951, 102601, 72803, 235322,
    242493, 150936, 183063, 72885, 166739, 162324, 172698, 222248, 123356, 271037, 185128, 185186,
    262894, 254099, 78041, 233006, 5271, 14744, 250522, 187779, 126164, 171732, 278685, 264304,
    247925, 208223, 208264, 78629, 249464, 39482, 34891, 6181, 75903, 121348, 196878, 263182,
    70427, 268775, 121373, 68185, 217796, 282900, 110572, 249732, 105052, 195154, 73418, 255355,
    125279, 139096, 40536, 174624, 171834, 189793, 174725, 68681, 287716]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat := [7266]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [63800, 70595, 23874, 68784, 26139, 64176, 176222, 81, 47905, 36475, 48380, 8804, 73619, 18555,
    77050, 182401, 64336, 33875, 46523, 727, 8533, 155600, 859, 7672, 73589, 31634, 65226, 69820,
    72642, 181528, 53824, 31425, 73749, 64848, 78477, 73782, 106593, 69376, 237096, 110878, 28832,
    206946, 58792, 22193, 57577, 43325, 170513, 73882, 74617, 15480, 216510, 209383, 70533,
    108940, 53605]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [7266]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [78312, 70595, 68784, 214877, 26139, 23989, 64176, 47905, 36475, 149140, 47471, 233213, 109874,
    25031, 154519, 53824, 7672, 259751, 46523, 100840, 216068, 78407, 78814, 70725, 220020, 94327,
    47955, 75002, 31206, 73749, 74432, 34292, 96725, 108642, 20778, 109731, 69050, 36033, 64451,
    87197, 139972, 70749, 688, 8930, 72113, 106593, 69376, 49573, 45863, 212632, 80506, 3713,
    181528, 77705, 28832, 120122, 227179, 43325, 170513, 146322, 266333, 74617, 193870, 45114,
    216016, 98191]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [63804, 23901, 35865, 63855, 63820, 63903, 63914, 7489, 105912, 53893, 63946, 18555, 64108,
    64010, 76468, 74408, 64224, 64176, 307, 64016, 70644, 18807, 193261, 63999, 182401, 7559,
    27204, 64053, 27259, 188539, 64038, 183805, 64336, 64138, 33972, 18638, 48323, 566, 187489,
    64896, 64259, 31425, 8804, 89150, 64940, 24333, 70977, 100744, 8545, 48096, 8180, 209791,
    106292, 64630, 141856, 64560, 64441, 8533, 183848, 48147, 87421, 113489, 8238, 26408, 19060,
    27536, 64451, 64918, 64803, 24456, 257370, 107727, 33930, 66192, 48005, 54564, 19748, 88084,
    47866, 42830, 65226, 65401, 48188, 70914, 65059, 223399, 151868, 78407, 49024, 49048, 212717,
    44192, 120906, 50387, 181528, 169879, 229756, 195666, 206946, 42688, 859, 8416, 77153, 180344,
    48089, 64959, 65468, 55114, 31634, 79574, 1575, 114156, 57689, 65535, 86030, 49794, 48897,
    48453, 3094, 49824, 65200, 206061, 56664, 56153, 181725, 65654, 264281, 65017, 223334, 29857,
    87637, 80317, 114773, 203847, 169676, 71246, 2747, 66819, 72642, 231537, 177181, 114644,
    66857, 216728, 65984, 140781, 11505, 66918, 66930, 66022, 89741, 222503, 67050, 66115, 22186,
    67088, 99216, 41575, 80602, 102600, 50926, 72802, 67162, 50559, 45821, 181085, 66281, 77240,
    106573, 66337, 66364, 204651, 21301, 65584, 21368, 120497, 20499, 66399, 66441, 55323, 165431,
    95003, 65699, 122077, 66528, 80000, 2555, 34606, 66649, 195617, 66748, 66767, 80443, 2782,
    145737, 57160, 96921, 12507, 3774, 44702, 80547, 66001, 37889, 67007, 67013, 58436, 67061,
    85025, 67120, 110194, 57577, 90642, 216959, 215067, 270186, 195969, 194493, 229876, 255845,
    67423, 201626, 67487, 78004, 185203, 273735, 67527, 81340, 252996, 81345, 175144, 172806,
    232887, 155125, 5431, 171732, 74617, 278685, 73949, 78143, 67750, 67766, 67820, 67852, 15480,
    143310, 191700, 67871, 233406, 74283, 126263, 249501, 224683, 68015, 52227, 285636, 188900,
    199720, 249561, 258932, 285459, 240468, 107371, 68115, 255779, 269308, 204123, 35021, 212125,
    68245, 68268, 68284, 256853, 216510, 179298, 68378, 209383, 125502, 284858, 68518, 107553,
    68540, 159494, 68607, 253735, 255453, 293547, 118151, 105623, 68681, 31119, 154446, 68726,
    63734, 76455]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [23874, 68784, 23861, 68757, 132545, 68825, 81, 68806, 7307, 29711, 26139, 53982, 68832, 64204,
    176222, 45678, 180269, 31342, 47356, 69173, 42813, 24941, 30405, 68972, 68985, 100650, 209,
    64764, 69007, 53824, 7672, 1261, 27631, 69545, 134888, 68933, 48066, 192637, 48380, 7796,
    33593, 54941, 77050, 8599, 69072, 33637, 64330, 8930, 54921, 69241, 69689, 48653, 69416,
    70037, 27337, 69184, 204404, 8959, 69644, 118424, 45696, 73782, 197597, 69705, 55548, 235275,
    69820, 184616, 37156, 237096, 72493, 58118, 11357, 31720, 75363, 184349, 96938, 66906, 12561,
    66946, 69530, 58792, 111716, 142951, 22193, 77789, 70188, 235322, 242493, 254099, 279005,
    78041, 247925, 249464, 75903, 263182, 40155, 121373, 68185, 189793, 70533]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat := [7274]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [7274]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [47216, 68784, 132545, 74669, 47265, 70595, 42357, 70630, 7307, 105886, 69050, 134888, 180269,
    45678, 68832, 514, 69173, 83740, 113575, 26139, 24941, 36033, 47356, 54034, 78888, 70748,
    70870, 31342, 64072, 8959, 70890, 48066, 69007, 233213, 24034, 7672, 1094, 70703, 71962,
    27337, 69184, 68933, 8599, 70896, 204404, 8930, 54941, 37618, 48577, 128843, 37768, 49744,
    135623, 53824, 70725, 73732, 94327, 78433, 79618, 131870, 160681, 69770, 69404, 37156, 70083,
    73825, 80208, 111716, 135602, 11835, 67317, 170244, 235322, 156452, 254821, 220826, 260369,
    279556, 142259, 196695, 265025, 235090, 15984, 82796, 263954, 17918, 285564]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat := [7266]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 20 24 m12 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [63800, 210823, 23901, 68784, 26139, 70595, 7307, 63820, 35865, 74669, 132545, 24019, 23910,
    105886, 63914, 30405, 18555, 180269, 45678, 69050, 68832, 29686, 31342, 233213, 74408, 69173,
    64176, 53824, 27337, 64072, 47356, 307, 134888, 74835, 36033, 64764, 63985, 64038, 259751,
    7559, 89150, 113489, 71666, 70703, 68933, 27631, 113575, 47905, 193988, 69203, 27536, 70977,
    135195, 73749, 64560, 64138, 8599, 7672, 48323, 204404, 48066, 1261, 64918, 36235, 175499,
    70870, 64441, 69072, 71935, 46523, 31425, 8529, 74432, 33930, 71960, 78407, 27259, 70725,
    1006, 64451, 8930, 74899, 64693, 54941, 42830, 8315, 69241, 1575, 114156, 131870, 69705,
    65226, 212717, 75363, 75376, 69184, 94327, 64940, 64959, 171478, 31634, 79618, 76244, 77240,
    106593, 127509, 120605, 155390, 184616, 96725, 11387, 72234, 69909, 3713, 216728, 181528,
    66918, 157023, 169879, 206946, 41571, 135623, 64630, 8238, 75091, 57689, 74185, 56609, 136407,
    65654, 128780, 36729, 27984, 75327, 80000, 66767, 80443, 3362, 58109, 58118, 145737, 30976,
    69978, 223533, 70083, 70122, 89741, 67088, 111716, 142951, 75062, 11835, 84207, 235322,
    216959, 254821, 146141, 229876, 43325, 172187, 170513, 235975, 172698, 218893, 146322, 219899,
    201626, 271037, 220826, 185128, 137486, 254099, 207698, 246048, 78041, 137764, 172806, 75690,
    248327, 111171, 155125, 224255, 74617, 247925, 289794, 238158, 249464, 15480, 264407, 73962,
    249561, 15984, 269681, 68041, 285459, 186416, 257853, 68222, 68245, 174336, 263954, 195154,
    153748, 189793, 125502, 17797, 68603, 63483, 285564, 274199, 76134, 105623, 287716]
private theorem eq13 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (4, 1, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private noncomputable def c14 : List Nat :=
  [23982, 68757, 70630, 41291, 23989, 64108, 68825, 205921, 76495, 134781, 83740, 76188, 134907,
    63980, 258962, 187526, 68806, 149140, 188539, 71663, 68972, 209791, 24433, 30313, 76468,
    64016, 27301, 25031, 121441, 35623, 50590, 43952, 84975, 7796, 34292, 83845, 76556, 184349,
    80208, 69545, 73732, 65401, 19060, 8180, 220020, 47963, 154519, 139972, 64803, 47752, 139867,
    161490, 109661, 77705, 12561, 28832, 72828, 185186, 266333, 171732, 278685, 196878, 120769]
private theorem eq14 : m13 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 3, 7) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [32793, 63855, 42341, 70630, 64108, 64010, 83740, 205921, 54034, 70890, 76188, 25000, 70748,
    149140, 64016, 187526, 76468, 188539, 70896, 84961, 78888, 798, 37618, 49744, 182401, 859,
    106292, 87411, 76268, 154519, 183805, 48577, 76546, 20008, 67050, 80208, 73732, 65401, 19060,
    1094, 64336, 49120, 66441, 169676, 76394, 140781, 12593, 195666, 135602, 270186, 144197,
    273735, 171732, 278685, 196695, 6402, 62450, 285266]
private theorem eq15 : m13 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 1, 5) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [63855, 68757, 64010, 64108, 68825, 81, 68806, 182401, 45443, 30313, 258962, 76468, 183848,
    209791, 69545, 64016, 188539, 8180, 68972, 24433, 154519, 859, 192637, 64336, 7796, 64803,
    195666, 72794, 65401, 19060, 24456, 161490, 66441, 223334, 69376, 11357, 184349, 66857, 3774,
    66906, 140781, 12561, 222503, 67050, 110194, 57577, 175144, 171732, 278685, 78629, 45114,
    130963, 121348, 196878, 40155, 121373, 68185, 249732, 216510, 209383]
private theorem eq16 : m13 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 3, 5) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [32793, 23982, 63855, 42341, 111627, 68757, 70630, 41291, 205921, 134781, 83740, 70890, 25000,
    76188, 76785, 187526, 43952, 182401, 70896, 27301, 25031, 76268, 258962, 50590, 71663, 84961,
    154519, 68972, 29820, 34292, 127594, 83845, 76556, 177057, 80208, 112372, 73732, 65401, 1094,
    215729, 64336, 7796, 54034, 47752, 71861, 161490, 48577, 49120, 87229, 20008, 77705, 180662,
    21080, 72828, 89822, 279005, 266333, 6402, 245901, 218089]
private theorem eq17 : m13 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, 1, 7) (0, 1, 1) c17 =
  m17 := by decide +kernel
private theorem sp17 : fastSparse 20 24 m17 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat := [7266]
private theorem eq18 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (2, -1, -1) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat := [7274]
private theorem eq19 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (2, 1, -1) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c20c0 : List Nat :=
  [47216, 68784, 26139, 210823, 18385, 74669, 63914, 180269, 105886, 78684, 78703, 63985, 18555,
    78741, 78752, 27259, 182401, 53824, 74408, 78768, 64053, 69050, 64038, 78812, 88743, 78837,
    47680, 47710, 200270, 113575, 54034, 169462, 78867, 206244, 78892, 78941, 151601, 225923,
    78973, 220232, 183604, 176397, 47640, 47654, 222376, 79148, 214299, 79196, 33643, 903, 69609,
    48323, 1094, 30558, 19102, 78979, 132573, 48351, 79084, 70985, 45529, 64560, 64441, 8529,
    27744, 79178, 161336, 64768, 19384, 69035, 64876, 89150, 69203, 94327, 70748, 79097, 79114,
    54537, 54668, 54906, 237218, 205748, 187489, 183934, 8571, 141842, 64723, 19251, 70870, 31425,
    7672, 64918, 126872, 71788, 176517, 100246, 69184, 78905, 200196, 64614, 48294, 65413, 54701,
    65401, 64414, 180344, 70914, 160681, 206667, 66364, 71029, 25138, 79382, 216619, 55606, 56095,
    79270, 88141, 79290, 49120, 79776, 28402, 79311, 55323, 20008, 266381, 165431, 141954, 171976,
    155390, 49260, 80317, 92604, 159862, 79809, 79333, 78433, 210887, 55833, 218331, 31634, 79574,
    79593, 184164, 268081, 55417, 79628, 190545, 37618, 79673, 78407, 79369, 9473, 48953, 112180,
    214333, 56058, 79434, 128843, 49903, 49904, 45998, 41687, 79464, 95003, 84747, 9784, 56243,
    49288, 34495, 163915, 120634, 79989, 203847, 50250, 206999, 151506, 168004, 86324, 184445,
    169879, 80207, 86539, 25605, 66140, 38076, 154849, 129313, 155473, 49744, 41639, 79353, 46871,
    247991, 56553, 142493, 79706, 142196, 55276, 242445, 46621, 204702, 79475, 26670, 75132,
    75139, 69840, 80345, 65743, 56826, 204584, 83860, 197541, 71181, 216157, 69500, 75192, 77544,
    50677, 80000, 66649, 80377, 256066, 80042, 50270, 89361, 272616, 4107, 56969, 80140, 80506,
    79541, 10483, 25575, 199603, 73825, 11636, 238008, 90365, 80208, 46168, 111716, 226769, 80252,
    11764, 72802, 57577, 58529, 107105, 79644, 65535, 80320, 80627, 57814, 49372, 169791, 69469,
    94366, 79942, 149294, 145650, 163842, 227030, 166100, 66661, 50284, 50288, 3405, 80467, 89416,
    173495, 50787, 34667, 50442, 87245, 49662, 72193, 100306, 161736, 58069, 140781, 80547,
    169226, 41534, 66918, 267505, 195786, 157024, 89741, 75275, 71091, 80565, 220446, 12694,
    89745, 22193, 56498, 102600, 240795, 33734, 50926, 90413, 79417, 173385, 20669, 154627,
    120919, 80057, 37266, 58693, 93953, 122545, 136521, 236917, 140862, 65359, 67212, 22312,
    80735, 197713, 215764, 80769, 170184, 177543, 262545, 122850, 277201, 145964, 59008, 80822,
    212802, 231066, 156452, 80876, 256440, 80892, 207266, 171567, 133323, 80901, 129665, 254821,
    225830, 262413, 256464, 229876, 255845, 266844, 80981, 218552, 81062, 226177, 137468, 59830,
    81129, 81146, 81173, 81194, 81215, 164949, 207698, 246048, 220859, 270311, 204315, 38743,
    25768, 172995, 67562, 137675, 214536, 81296, 81318, 81340, 142033, 269634, 195395, 133915,
    253019, 102974, 81360, 289976, 156493, 279614, 181904, 249156, 269464, 81411, 103113, 292862,
    81481, 60279, 273763, 275046, 81500, 282391, 81515, 173361, 81561, 103200, 212071, 256177,
    289071, 81593, 60483, 60504, 275058, 158045, 158049, 155125, 219145, 153044, 231764, 81686,
    14773, 255911, 81724, 230111, 120764, 25846, 277966, 81749, 81772, 204961, 5578, 218660,
    210246, 60697, 81776, 266246, 275673, 289341, 51628, 238158, 73949, 197857, 71379, 81814,
    81829, 137927, 81887, 81897, 86891, 121261, 70298, 81973, 138058, 167195, 293133, 214612]
private theorem eq20c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c0 = m20c0 := by decide +kernel
private noncomputable def c20c450 : List Nat :=
  [67871, 226260, 51824, 82003, 82070, 189605, 229289, 126263, 244520, 76965, 67875, 61492,
    252773, 61567, 82175, 241617, 82192, 258530, 15835, 202429, 82284, 174195, 104248, 73962,
    68015, 61712, 199724, 258932, 82361, 82377, 232852, 82405, 281245, 272254, 52409, 82467,
    82499, 82515, 16080, 104354, 180914, 187996, 208700, 158733, 232585, 126369, 227875, 82566,
    138269, 252645, 286085, 52501, 160829, 82639, 217639, 174282, 158801, 288046, 6754, 219972,
    219614, 224868, 68226, 124927, 62240, 82726, 68241, 82736, 35763, 121784, 228795, 82762,
    271422, 82796, 62416, 52618, 82815, 258952, 82828, 121515, 127005, 82837, 230573, 150075,
    156148, 232449, 174381, 237940, 82858, 82879, 167523, 7085, 156187, 52787, 213729, 255300,
    71455, 225047, 52889, 291595, 264046, 240012, 82976, 83004, 151330, 62625, 53022, 83045,
    32552, 274951, 53075, 110765, 293559, 254158, 288431, 231169, 291410, 91632, 53136, 199228,
    83125, 253534, 86939, 264219, 261830, 163177, 83209, 99627, 83260, 234952, 83278, 197162,
    236702, 117775, 236708, 266078, 98475, 83418, 17797, 139339, 17918, 83428, 287844, 291620,
    253735, 83456, 166190, 83484, 245754, 245761, 73491, 68683, 221966, 87144, 83587, 53692,
    85479, 41136, 105713, 254203, 98608, 274060, 98629, 76455, 88007]
private theorem eq20c450 : m20c0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1)
  c20c450 = m20 := by decide +kernel
private theorem eq20 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (2, -1, 1) (0, 1, 1) (c20c0
  ++ c20c450) = m20 := (fastChain eq20c0 eq20c450)
private noncomputable def c21 : List Nat :=
  [63804, 47242, 63820, 31124, 53763, 7307, 70595, 23901, 7341, 35449, 42341, 111627, 23982,
    53782, 111879, 205921, 43562, 53801, 70630, 68898, 18772, 35470, 83702, 27337, 53916, 181476,
    36033, 214244, 83740, 233213, 29672, 73547, 43132, 41291, 69173, 25000, 7376, 45774, 27631,
    64175, 21190, 64940, 154519, 176467, 84961, 259751, 54134, 73732, 1163, 43952, 27301, 76211,
    76785, 226724, 30581, 24034, 70890, 70896, 135243, 54956, 8959, 189159, 76268, 54749, 70766,
    83763, 75091, 215729, 26485, 54469, 206020, 8930, 205767, 55027, 56719, 76556, 53843, 109857,
    83942, 8238, 194817, 74899, 85769, 85734, 8315, 33930, 1575, 66281, 48577, 65226, 65604,
    215654, 87229, 28027, 112372, 54484, 113489, 77038, 19302, 200472, 57689, 55619, 55663,
    136407, 56186, 83845, 48780, 27984, 58600, 201026, 57795, 107868, 122492, 129029, 184616,
    96725, 225995, 157023, 121583, 57514, 206946, 34734, 192651, 64451, 175499, 171478, 211416,
    233694, 76244, 200669, 120605, 200429, 69404, 243156, 80652, 87703, 112964, 190644, 49511,
    96362, 89331, 122647, 69978, 58325, 127281, 70083, 226062, 83929, 142951, 11835, 58569,
    120690, 151117, 84188, 59085, 170244, 154914, 201275, 146141, 144197, 84218, 201626, 238918,
    155753, 60092, 137764, 67622, 231616, 221145, 78143, 110366, 84394, 15480, 84410, 153380,
    290911, 51989, 124442, 164972, 153651, 227787, 162700, 73270, 120346, 196695, 202514, 235090,
    52320, 68041, 147720, 124884, 62186, 228763, 174336, 186622, 228120, 263954, 270521, 285266,
    250991, 75993, 291352, 194148, 70506, 289311, 117643, 199505, 154263, 84955, 164185, 285564,
    29567, 63635]
private theorem eq21 : m20 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (4, -1, 3) (0, 1, 1) c21 =
  m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [70621, 23910, 18359, 132545, 24019, 45745, 45678, 74835, 30405, 85593, 64072, 48066, 64764,
    47560, 798, 73749, 193988, 53813, 47905, 71663, 204404, 1261, 43775, 169894, 68933, 25031,
    70703, 85713, 47752, 71861, 161490, 71960, 106593, 92997, 75376, 175668, 1182, 78925, 27536,
    69072, 54122, 78852, 85669, 29820, 114156, 212529, 55180, 69705, 34292, 127594, 180662, 21080,
    136708, 72828, 89822, 122943, 170601, 161021, 245308, 171257]
private theorem eq22 : m21 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -1, 7) (0, 1, 1) c22 =
  m22 := by decide +kernel
private theorem sp22 : fastSparse 20 24 m22 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [18359, 45745, 64098, 64008, 27181, 26165, 69550, 53813, 36027, 7437, 43775, 84608, 48188,
    131399, 68813, 33972, 160563, 48096, 85717, 43093, 70703, 87411, 7696, 78852, 85669, 257355,
    144363, 67162, 66192, 78925, 161244, 1661, 86030, 204669, 127594, 84812, 102061, 173478,
    96713, 66906, 235629, 58805, 46185, 110194, 50559, 135602, 259011, 84880, 99299, 80850,
    134075, 170624, 97782, 22557, 97833, 67654, 68268, 52944, 85397, 53732]
private theorem eq23 : m21 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -3, 5) (0, 1, 1) c23 =
  m23 := by decide +kernel
private theorem sp23 : fastSparse 20 24 m23 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [70621, 18359, 132545, 45678, 64098, 64008, 64072, 30405, 54122, 48066, 47560, 64764, 253800,
    33972, 43568, 798, 84608, 160563, 68933, 204404, 24181, 187526, 55683, 66052, 53813, 859,
    64896, 87411, 1261, 70703, 85628, 114156, 71962, 55180, 175668, 135602, 1182, 66192, 78925,
    27536, 78852, 212529, 1661, 96679, 37768, 67050, 67061, 46185, 67162, 216959, 122943, 265658,
    220826, 211682, 231146, 153748, 52944, 85397]
private theorem eq24 : m21 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -1, 5) (0, 1, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [23910, 45749, 45678, 74835, 18952, 64008, 27181, 30405, 106055, 85593, 64072, 47560, 70712,
    18579, 43775, 798, 69550, 43568, 160563, 25031, 131399, 85717, 43093, 7437, 33972, 84608,
    47905, 71663, 32956, 8639, 169894, 68935, 193988, 85669, 71861, 71960, 106593, 96713, 175668,
    68813, 48096, 66192, 78925, 27536, 33577, 76586, 70703, 46800, 54707, 29820, 257355, 83801,
    127594, 21080, 136692, 58805, 136708, 259011, 93308, 269711, 52944, 85397, 171257]
private theorem eq25 : m21 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -3, 7) (0, 1, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat := [7274]
private theorem eq26 : m20 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (4, -3, 1) (0, 1, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [63804, 63820, 7341, 18359, 23901, 78711, 111879, 127068, 53893, 105912, 204263, 43562, 64098,
    64008, 84608, 53916, 206308, 181476, 73547, 33972, 78784, 53935, 27273, 7390, 53813, 64175,
    128592, 53843, 30257, 160563, 45774, 78852, 85628, 24034, 87382, 64016, 135243, 510, 54629,
    106292, 134219, 141856, 54469, 21190, 113489, 47545, 34085, 30581, 87404, 48096, 8180, 131399,
    64896, 192651, 26485, 54749, 226724, 8804, 857, 24539, 48188, 64451, 64940, 70780, 73732,
    66192, 8238, 189159, 8930, 24679, 161244, 257355, 26306, 135201, 19060, 168480, 85209, 43989,
    85734, 92626, 1575, 183848, 78925, 48035, 87516, 133937, 66281, 222868, 56031, 206061, 120859,
    56719, 107868, 57867, 209851, 11505, 157023, 85025, 57514, 67162, 92804, 87411, 33629, 71141,
    54412, 77038, 151868, 87525, 24688, 233694, 168573, 86030, 106573, 55933, 48901, 48453, 55968,
    48577, 65226, 55663, 2315, 140600, 114043, 120605, 9166, 223334, 29857, 87637, 258235, 55731,
    101636, 46948, 225599, 75163, 50074, 87461, 121552, 79913, 122492, 102061, 167988, 57898,
    49542, 37768, 273634, 225999, 156849, 127281, 66930, 25483, 57401, 156746, 98854, 222503,
    195666, 22186, 34734, 42688, 120125, 46185, 26695, 50559, 135602, 58569, 873, 235524, 84725,
    65474, 161438, 55132, 55155, 1661, 57706, 127227, 55199, 169625, 56041, 212717, 65017, 48780,
    164824, 65274, 83808, 155469, 87667, 243156, 111356, 233715, 173478, 198477, 65811, 190644,
    195524, 100268, 69885, 66694, 89331, 122647, 28232, 172157, 66906, 12593, 229756, 235629,
    79557, 67077, 86563, 36827, 102609, 80615, 37584, 177472, 267810, 204722, 225674, 250232,
    87772, 59065, 170244, 44821, 87776, 215067, 207255, 201275, 73889, 288747, 70243, 97782,
    129881, 142259, 59980, 141164, 60092, 175144, 67622, 217175, 67654, 60245, 249911, 123774,
    14712, 61124, 78143, 175626, 103655, 67766, 61206, 219774, 103742, 84414, 253113, 51823,
    293571, 211682, 52227, 196695, 52266, 195356, 61809, 52320, 52396, 202799, 261662, 231146,
    62281, 260556, 68268, 186622, 117277, 263954, 249879, 285936, 189623, 52944, 194148, 85397,
    17302, 199505, 167743, 209582, 156325, 154301, 285564, 169174, 68614, 63551, 160374, 100400,
    285971, 143950, 105623, 63648, 154446, 47000]
private theorem eq27 : m20 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (4, -1, 1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private noncomputable def c28 : List Nat :=
  [20, 31124, 42341, 35449, 42357, 7307, 47265, 45678, 70595, 53782, 68898, 43132, 70630, 53801,
    18772, 109107, 36033, 64072, 54134, 53763, 23961, 69173, 29672, 54122, 24181, 70766, 253800,
    83702, 83740, 8599, 70890, 48066, 439, 27337, 64138, 1182, 54956, 154519, 76546, 233213,
    70896, 204404, 54484, 8959, 84961, 85769, 33930, 55846, 114156, 55683, 169676, 66052, 121583,
    214244, 109857, 27536, 19302, 219847, 56609, 56645, 56186, 215654, 76205, 50697, 58325,
    175668, 70083, 67050, 11835, 57653, 67317, 84207, 59085, 216959, 201626, 238973, 51663, 15480,
    234480, 202514, 265025, 249561, 147720, 204123, 82697, 285266, 186752]
private theorem eq28 : m27 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -1, 3) (0, 1, 1) c28 =
  m28 := by decide +kernel
private theorem sp28 : fastSparse 20 24 m28 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat := [7266]
private theorem eq29 : m27 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -3, 1) (0, 1, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [7266]
private theorem eq30 : m27 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -1, 1) (0, 1, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [43034, 31124, 18340, 45745, 42341, 27181, 26165, 69550, 70595, 106007, 53763, 43830, 18772,
    107768, 47446, 70630, 53801, 29672, 83702, 36033, 85129, 23961, 205921, 85713, 33565, 27367,
    33509, 25000, 439, 214244, 54956, 76268, 259751, 68813, 43132, 70890, 84961, 100961, 7696,
    74936, 85669, 85769, 18610, 8959, 54296, 215729, 93883, 64653, 33930, 76860, 1765, 65604,
    28157, 90372, 233213, 8599, 70896, 54484, 74888, 29757, 41625, 85939, 175857, 200590, 87229,
    88537, 114237, 56773, 87703, 84812, 114274, 28027, 96713, 66556, 50697, 96725, 102793, 69978,
    58293, 58325, 110156, 140034, 85276, 42922, 58805, 110194, 84902, 99299, 283127, 22557, 97833,
    50961, 231616, 216281, 202514, 126568, 228763, 228120, 245308, 291352, 164185]
private theorem eq31 : m27 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -3, 3) (0, 1, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [47242, 63810, 70595, 18340, 23901, 7341, 42341, 23982, 27181, 111627, 45749, 30286, 111879,
    70630, 107675, 7437, 83702, 69550, 33509, 119118, 53916, 68813, 27233, 70712, 18772, 7376,
    53801, 64008, 45774, 84608, 85610, 180237, 233213, 33972, 206308, 73547, 36033, 43132, 29672,
    205921, 160563, 85593, 64175, 25000, 43775, 27367, 32956, 188232, 19012, 43952, 7696, 154519,
    47631, 24034, 48188, 84961, 36027, 21190, 176475, 85669, 42393, 73732, 25031, 131399, 259751,
    85717, 226724, 8639, 48096, 8959, 85820, 74888, 87197, 189159, 76268, 8930, 30581, 43093,
    70890, 66192, 64896, 83942, 128050, 64451, 54749, 85829, 118402, 85734, 205767, 227048,
    200338, 48577, 34292, 155469, 28010, 12075, 48063, 92804, 70896, 54296, 27388, 64940, 19174,
    85769, 204393, 31557, 161244, 92630, 257355, 86028, 65226, 190574, 136407, 164841, 127594,
    87229, 76556, 88537, 55731, 79892, 134004, 58630, 78925, 45684, 96024, 688, 70780, 84725,
    200472, 163863, 9431, 1661, 106573, 9977, 180477, 161529, 211261, 215654, 48770, 84812, 84828,
    96713, 96761, 49573, 222471, 21635, 108642, 162067, 225995, 159880, 70021, 144363, 85276,
    169894, 83909, 21080, 67079, 58805, 90372, 142951, 42708, 58569, 1006, 54484, 41625, 215729,
    83801, 161389, 85961, 111964, 85861, 10696, 86041, 55619, 141891, 1810, 168531, 65654, 176121,
    189234, 161789, 87667, 201026, 220399, 80652, 102717, 87703, 106836, 96725, 96751, 37179,
    71225, 65893, 102793, 89331, 122647, 259005, 212008, 80096, 86377, 181216, 49632, 21870,
    69978, 58325, 12578, 140034, 57400, 156747, 79557, 38033, 94179, 86563, 110194, 120690,
    259011, 84880, 268643, 84902, 194479, 283127, 84218, 207512, 170624, 175410, 22557, 97833,
    99544, 84304, 170688, 231616, 51012, 176071, 86828, 118769, 262599, 192972, 170851, 221145,
    61124, 227787, 216281, 202514, 104347, 164095, 263132, 150673, 265897, 228763, 269711, 226515,
    228120, 186648, 105036, 270521, 75993, 221677, 291352, 52944, 85397, 250855, 195318, 86927,
    272354, 87036, 287099, 98208, 228835, 164185, 40802, 171361, 87132, 53732]
private theorem eq32 : m20 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (4, -3, 3) (0, 1, 1) c32 =
  m32 := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43516, 7307, 31124, 87177, 53763, 18952, 181476, 27301, 48390, 43568, 94119, 27337, 32863,
    71663, 70703, 214244, 54956, 27631, 19408, 55027, 32828, 56719, 27414, 109857, 33577, 76578,
    19302, 190446, 76785, 206020, 189362, 71861, 184616, 86338, 220427, 172115, 68898, 69173,
    71904, 8238, 46800, 121925, 253801, 47876, 33930, 204669, 83845, 107868, 129029, 72521, 20801,
    120047, 210930, 65991, 136692, 136708, 80850, 170278, 283524, 213095, 51989, 164972, 120346,
    6570, 194148, 171257]
private theorem eq33 : m32 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -5, 7) (0, 1, 1) c33 =
  m33 := by decide +kernel
private theorem sp33 : fastSparse 20 24 m33 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat := [7274]
private theorem eq34 : m32 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -7, 5) (0, 1, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [63804, 7307, 43034, 31124, 53763, 181476, 47446, 26165, 27301, 100961, 48390, 141856, 261019,
    43562, 53813, 18610, 222139, 78852, 85759, 26485, 55027, 44116, 54956, 87411, 28312, 1575,
    175857, 55663, 225599, 107868, 214244, 76785, 54469, 47780, 204669, 189424, 200590, 83845,
    126895, 66556, 58293, 110156, 157023, 235629, 136692, 97782, 103000, 50961, 67654, 264632,
    51989, 164972, 215410, 194148, 285564]
private theorem eq35 : m32 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -5, 5) (0, 1, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R08.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat := [7274]
private theorem eq36 : m32 ||| fastAccum 6555 maskTab 15 pool (4, 0, 4) (8, -7, 7) (0, 1, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R08.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,7,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,5,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,7,5) (0,1,1) R08.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,5,7) (0,1,1) R08.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (4,0,4) (4,3,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,3,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,1,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,3,1) (0,1,1) R08.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,1,3) (0,1,1) R08.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (4,0,4) (4,1,1) (0,1,1) R08.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done12 : Certified 19 23 dirs19 dirs23 (4,0,4) (4,3,1) (0,1,1) R08.union m1 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq12
    sp12
private theorem done14 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,3,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,1,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,3,5) (0,1,1) R08.union m13 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq16
    sp16
private theorem done17 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,1,7) (0,1,1) R08.union m13 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq17
    sp17
private theorem done13 : Certified 19 23 dirs19 dirs23 (4,0,4) (4,1,3) (0,1,1) R08.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq13 done14 done15
    done16 done17
private theorem done1 : Certified 19 23 dirs19 dirs23 (4,0,4) (2,1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done13
private theorem done18 : Certified 19 23 dirs19 dirs23 (4,0,4) (2,-1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (4,0,4) (2,1,-1) (0,1,1) R08.union m0 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq19
    sp19
private theorem done22 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-1,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq22
    sp22
private theorem done23 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-3,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq23
    sp23
private theorem done24 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-1,5) (0,1,1) R08.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-3,7) (0,1,1) R08.union m21 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq25
    sp25
private theorem done21 : Certified 19 23 dirs19 dirs23 (4,0,4) (4,-1,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done26 : Certified 19 23 dirs19 dirs23 (4,0,4) (4,-3,1) (0,1,1) R08.union m20 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq26
    sp26
private theorem done28 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-1,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq28
    sp28
private theorem done29 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-3,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-1,1) (0,1,1) R08.union m27 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-3,3) (0,1,1) R08.union m27 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq31
    sp31
private theorem done27 : Certified 19 23 dirs19 dirs23 (4,0,4) (4,-1,1) (0,1,1) R08.union m20 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq27 done28 done29
    done30 done31
private theorem done33 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-5,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq33
    sp33
private theorem done34 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-7,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-5,5) (0,1,1) R08.union m32 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (4,0,4) (8,-7,7) (0,1,1) R08.union m32 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R08.flagTab_ok eq36
    sp36
private theorem done32 : Certified 19 23 dirs19 dirs23 (4,0,4) (4,-3,3) (0,1,1) R08.union m20 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq32 done33 done34
    done35 done36
private theorem done20 : Certified 19 23 dirs19 dirs23 (4,0,4) (2,-1,1) (0,1,1) R08.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq20 done21 done26
    done27 done32
private theorem done0 : Certified 19 23 dirs19 dirs23 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done18
    done19 done20

theorem complete : Certified 19 23 dirs19 dirs23 (4,0,4) (1,0,0) (0,1,1) R08.union 0 :=
  done0

end Sun273568.Quad.Geo5.R08.PosX
