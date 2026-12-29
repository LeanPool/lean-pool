/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R09Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R09.NegZ
/-- Packed bitset 0 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask0 : Nat := sunMask% [
  "a627fff4061f8cfc8f151f3f160f0fac8cef8c9ccf05840f8cf42f6e262fffffff36ffff5d57ff044f0fcc",
  "ac9f1f551f15f5ff26662fffffff654f4g121/d5c54f45c44fcdfccf4dc65f47cf4f67e67f4dc44f4de44f",
  "ddd5ff6fe67f55cc5f55ff5f4dc6ff67fe6f45c44f5fd75f75ddfff5cc4fffffff4fcf4ff0210f30f00fa8",
  "f88fffffffaeafff64646f20204f20f00fb935ff662a3ff0281f20ff0f6822ffffffffa021ff7f715f2026",
  "ff20600fffffff646fcfa23f2f22bf2fbaffaf733f3ff63f2f223f6ff23fef66ff6fffffff663f2f22ff3f",
  "33ff3fe2ffff2f7fff6a3f2f3fff3f2f3fff227f6g13/aff32f0f002ffff8bf1f133f0f0f2faf006f8f8fe",
  "f1ff1bfffffff6f222f2f083f0fff2fffffff1f402f0f602f1f553f1f1g15/cf4f6f8021ff00200f89f8cf",
  "00121f260f0f01246f00004f00f48fa8042f66f66f00081f2fff2f4202ff40400f44002f1f511f4644ff2a",
  "f22fffffff444f4faaabaf22222fffffff22223ff62f6faabfef22226faaaeafee666feeafaf222e3f32ff",
  "2f72f2ff2262afafefaf3f733f2226ff22622fffffff66ef6ff2232fffffffeafaef66667f6e2f2f666fff",
  "622f6f62a2ffeb262fffffff6e2a3ffffffff2f2ff62622f62222ffff33f6226ff6f622fffffff666f6fcc",
  "999f44101fecff9f44121f47ff1f4410ff449fdf44901fdcf53f66323fc4181f44ff1f4412ff44521f4f10",
  "1f5f511ff45fff44501fffffff667f7ff1014f11511f99f98f01021fffffff030f6f01404f01f84f8984ff",
  "67232f09081f6fffffc98eff01400f01004fff733fffffff81400fffffff676f7ff23f2f00510f88fc8fff",
  "ffff571f1f88d8ef44544f10900fffd46f66322f00191fffffffd113ff02502f00100f1f511f889cff40ff",
  "0fffffff4c5f4f88f1ff0ff02f98fcaf88f2ff0effaf1bf17f0cff6f28f22f88f42f6ef22ff9f8ff08ff2f",
  "48f2ff08ff2f88f06f7ff33f2bf6ff08f02fffffff4cffff91030f8f022g13/860f0fa2226f80024f90920",
  "f8806ffe62f2f880a1f8aff8fc04fff80c20f80022f9ff31fa116ffc4664g13/80311f88f88f8ff88ff006",
  "5f06ff0f00846f00004f0fff0fc98fafeeafaf00fa1f11ff1f4002ff22662f00020f1f5f1f0f0fff00548f",
  "ffffff444f5f80010f00801f88f88fffffff062f0f20006f080f6fa0800f8904ef66222f0008ff02ff0fc0",
  "02ff0240g14/0004ff22622fffffff444fffa2232ffffffff8fcaf00023f062f2f02006f00006f91913f8c",
  "042f77333ff0087f20ff2f4002ffffffff64446fffffff6e66g20/bbfbffffffff88f8bf88fa9f8eff9f88",
  "faffa8f8df88f89f88fcbfeefbbffafabf8cff9fcffaffffffff88f89ffffddf88fcff88f99ffffffffeff",
  "ff8f010f1f003ffff88f0ff21f0f0f1fff226f0ff06f0f820f8f042f6f222f0f083f1fff9fff02ff0f400f",
  "ff544f5ff55f6ff4ff4f402fffffff4f4f4f80810f10021fffffff02031f464f4f00006f080f4fffffff89",
  "062f66223fffffff33ff3f5913ff0f408f88888f1f511fffffff04408fffffff444f4faa89af80002f88f8",
  "afa22fffc64f6fc0006fa26a6fffa02f9b553fef222fa22a3f88ffafc0f2fff0f22fa090ff9f513fcf0fff",
  "80402fffffffd45f6fcf4fffff4f4fcfffcf4f4f5fdf5f5f4f4f6f4fff4f4fcfffcf7f6fefffefff6f5f4f",
  "ff4f4f4fff4f4f4f6f6f6f5f5f5f4f4g21/d11b7f40023fffffff400a3f4e0fff48027f40026fd0a66ffff",
  "fff66f22f511bff42ff2f6002ff40422ff2022f5f533f4006ff40f22fffffffcccfefffffff03020f8ffa8",
  "f41421f073f8f01026ff1026f11820ff9062f7f373f01faff89ff8f4142ff01520f01020f1f571f2106ff0",
  "1f20ffffffff54f4f88898f88888fccfccf88caffae8fcf9888efbbbbff88888f888cafeeaaaf888a9ffff",
  "fffc88aff88c88f88888f9ff99faaaeff8cc8ffffffffcecfcf80417f11511fffffff88f21f8fcfdf0041f",
  "f40605f00c11f88443f66663f88c99f00ff1fc8caff405fff00e0ff9f519f0064ff22623fffffff4f4f7f8",
  "a8b8fffffff98f89fccc65f979f1fccccef80804fb3b37f88842fe6ea3f80af1f84ff0fc182ff80c00f919",
  "11fbfffff9195fff2e22fffffffc5efff8f410fffffff8ff9ff0f021f6f4f4f2f04ef1f40cf0f800f9f9db",
  "f7f222f4f4d5f0fff0f4f03ff1f511f0f200f1f511f1f15ff8f402fffffff4f4f4g122/88d8f11040f98fc",
  "8f91f71f561f8f10446fffffff988c8f9a052f7f263f100c1f78ffff50f6ff98cc8f10148f1f5f1f1004ff",
  "54c44fffffff545f4f"]

/-- Packed bitset 1 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask1 : Nat := sunMask% [
  "a627fff4041f8cfc8f151f1f060f0f8c8cef8c8ccf04840f8cf42f66262fffffff26ffff5517ff044f0f8c",
  "8c9f1f551f15f5ff26662fffffff444f4g121/c5c54f45c44fcdfccf45c65f47cf4f67e67f45c44f45c44f",
  "ddd5ff67e67f45cc5f55ff5f45c6ff67f66f45c44f5fd55f55d5fff5c44fffffff4fcf4ff0210f20f00fa8",
  "f88fffffffaeafff64646f20204f20f00fb935ff66223ff0281f20ff0f6022ffffffff2021ff3f711f2024",
  "ff20600fffffff646f4fa23f2f223f2faaffaf333f3ff63f2f223f6ff23f6f66ff6fffffff663f2f22ff3f",
  "33ff3f62ffff2f7fff223f2f3f7f3f2f3fff227f2g13/aff32f0f002ffff8bf1f133f0f0f2f0f006f8f8fe",
  "f1ff13fffffff6f222f0f083f0fff2fffffff0f402f0f002f1f513f1f1g15/4f4f6f8001ff00000f88f88f",
  "00021f060f0f00006f00004f00f00f88042f66f66f00081f2fff2f4002ff00400f00000f1f511f4444ff22",
  "f22fffffff444f4faaabaf22222fffffff22223ff62f2faaafef22226faaaaafee666feeafaf222a3f22ff",
  "2f62f2ff22622fafafaf3f733f2226ff22622fffffff666f6fe2232fffffffeafaaf66667f662f2f666fff",
  "622f6f62a2ffea262fffffff622a3ffffffff2f2ff62622f62222f7f733f6226ff6f622fffffff666f6fcc",
  "999f44101fccff9f44121f46ff1f4410ff441f5f44901fccf43f66323f44181f44ff1f4412ff44501f4f10",
  "1f5f511ff41fff44501fffffff667f7ff1010f11111f89f88f01021fffffff010f6f01004f01f00f8904ff",
  "67222f01081f0fffffc98aff01400f01000fff733fffffff01400fffffff676f7ff23f2f00100f88f88fff",
  "ffff171f1f8898ef44544f00900fff546f66322f00191fffffff5113ff00500f00100f1f511f889cff00ff",
  "0fffffff445f4f88f1ff0ff02f88f8af08f2ff0eff2f19f17f08ff6f08f02f88f42f6ef22ff8f8ff08ff2f",
  "48f2ff08ff2f08f02f3ff33f2af6ff08f02fffffff4cffff80030f8f020g13/860f0fa2226f80024f80820",
  "f8806ffe62f2f800a1f80ff0fc00fff80420f80020f9ff31f8006ffc4464g13/80011f88f88f8ff88ff002",
  "1f06ff0f00006f00004f0fff0f888fafeeafaf00f81f11ff1f4002ff22622f00000f1f5f1f0f0fff00400f",
  "ffffff444f5f80010f00001f88f88fffffff060f0f00006f000f4f00800f88042f66222f0008ff00ff0f40",
  "02ff0040g14/0004ff22622fffffff444fffa2232ffffffff8f8af00023f060f2f00006f00006f11913f88",
  "042f77333ff0083f00ff2f4002ffffffff44446fffffff6666g20/bbfbffffffff88f89f88fa9f8eff9f88",
  "f8ff88f8df88f89f88fcbfeefabffafabf88ff9fcffaffffffff88f89ffffddf88fcff88f99fffffffeeff",
  "ff8f010f0f001ffff88f0ff21f0f0f1fff226f0ff04f0f800f8f042f6f222f0f081f1fff1fff02ff0f400f",
  "ff444f5ff55f4ff4ff0f400fffffff4f4f4f80010f00001fffffff00021f464f4f00006f000f4fffffff88",
  "042f66223fffffff33ff3f5113ff0f400f88888f1f511fffffff00400fffffff444f4f8889af80002f88f8",
  "afa22fffc64f6f80006fa2226fff802f99153fef222fa22a3f88ffafc0f2fff0f02f8000ff9f513f8f0fff",
  "80402fffffffc44f6fcf4fffff4f4fcfffcf4f4f5f5f5f5f4f4f6f4fff4f4fcfffcf4f6fefffefff4f5f4f",
  "ff4f4f4fff4f4f4f6f6f6f5f5f5f4f4g21/d1133f40023fffffff40023f460fff40027f40026f40822ffff",
  "fff66f22f511bff40ff2f4002ff40422ff0022f5f533f4006ff40f22fffffffcccfefffffff01020f8ffa8",
  "f01021f070f0f01026ff1024f01820ff9062f7f333f01faff89ff8f4102ff01420f01020f1f531f0106ff0",
  "1f20ffffffff54f4f88898f88888fccfccf888aff8e8f8f8888efbbbbff88888f888cafeeaaaf88889ffff",
  "fffc88aff88c88f88888f9fd99faaaeff88c8ffffffffcccfcf80411f11511fffffff00f21f8ecf9f0040f",
  "f00405f00c01f88443f66623f88c99f00ff1fc8caff004fff0040ff1f511f0044ff22623fffffff4f4f5f8",
  "8898fffffff88f89fc4c65f979f1fccccef80804fb3b33f88842fe6a23f808f1f80ff0fc082ff80c00f919",
  "11fbfffff9195fff2e22fffffffc4cfff8f010fffffff8ff8ff0f021f4f4f4f0f006f0f004f0f800f9f9db",
  "f6f222f4f4d5f0fff0f4f03ff1f511f0f000f1f511f1f15ff0f400fffffff4f4f4g122/88d8f10040f98fc",
  "8f11f71f160f0f10046fffffff988c8f98042f7f263f100c1f10ffff50f6ff98cc8f10040f1f5f1f1004ff",
  "54444fffffff544f4f"]

/-- Packed bitset 2 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask2 : Nat := sunMask% [
  "f76fffff6g23/eeeg10/eefffffffff66effffffff6ffffff77fff6ffeffeg11/7f7fff77g375/e33fef2f",
  "ffffbaffefffbffff63g11/bg15/eeffefbfffffbbffffeg12/effefffffff2f3ffff3g19/7ffff2ffffff",
  "effffbfffffbfffffeeffffag18/7ffffbeg16/eg419/bbg10/76g10/bbffffffff7fb2ffffbeffffffff7",
  "f7fffffffff7g13/7g147/6fffffffffefffffff7fffffeffeef6ffeffbffaefffffff6fffeg22/eef6fff",
  "eg37/6g11/effeff7ffffffff7ff6fffffeffeg26/6ff6g20/6ff6g22/33ffff3g17/efefff6eefff22fff",
  "fbbg14/bffbffbfffffffeg24/6ffff7g137/6fffefefffeffeefffffff7f6fff6f66ef6fffffeffeeffff",
  "fff6f66efeffeff6ffffffff7ffffeg15/6ff6ffff7g15/e3f7eg10/eefefffff77efef6fe6ef7ff3g23/a",
  "ff6bffef7ff7g20/6fe6g21/bg10/aafaffffffffbffffffffeffaffaffabfafffffffffefffffffafffff",
  "fffeg12/ag10/affeffbg17/efbfef3f3g23/7fff2fffffafbfefffffffefbfffeg13/7fffffffeg43/737",
  "g11/efffffffff6f67g21/766g16/77g27/77g15/efffeg13/eg14/eefeffeg17/7ffeffeffeeffeffffef",
  "fffffffeeg10/eg144/b3fff7bbg11/bffffe2fffffeg10/aafffffffff6effefffffff6effefef6ffffbe",
  "feffaeg10/b2ffffbg22/ef7g11/efffffffffefefefffefffffefefffffffff7fffffffffefffefefefff",
  "ffffefefffeffffffff7fffff7g256/eaabg11/bffefeefff7ffffffeeffefa2g14/effaffffbfffffffff",
  "efeffffafafffbg292/bfffff7f3fff7f7fffffffffbfbg15/bfbfffffffff7ff7ffffffff7g11/3g23/"]

/-- Packed bitset 3 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask3 : Nat := sunMask% [
  "f77fffff6g23/eeg22/66eg15/77fff6fffffeg11/7f7fff77g376/b7fff6ffffffeg12/3g11/bg28/bfff",
  "feg12/eg10/6f3ffffbg528/76g20/7fbaffffbeffffffff7f7g23/7g147/6g17/7fffffeffeef6ffeg14/",
  "6fffeg22/eff6fffeg37/6g17/7ffffffff7ff6g35/6ff6g20/6ff6g22/b3ffffbg17/efefffeeefffb6g3",
  "4/eg24/eg146/efeg15/7f6fff6f66ff6g17/6f66ffeffeff6ffffffff7ffffeg15/7ff6ffff7g16/7f7g1",
  "1/effffffff7fefefffffff7ff7g23/eg11/7g20/6fe7g32/affaffffffffbffffffffefffffag23/eg38/",
  "bg25/3g47/bg69/777g21/6f67g22/66g16/77g62/eg14/eeg22/7ffffffffefffeg13/eeg162/bg17/2ff",
  "fffeg34/effefff6ffffbeffffbg11/b2ffffbg24/7g29/eg17/7g17/eg13/eg310/7g39/afffffbg394/"]

/-- Packed bitset 4 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask4 : Nat := sunMask% [
  "f77fffff6g23/eg23/66fffffffffeffffff77fff7fffffeg11/7f7fff77g376/37fff2g13/bfffff3g27/",
  "eg11/bfffffeg12/eg10/2f3ffffbg516/bg11/7g21/7fbfffffbfffffffff7f7g23/7g147/7g17/7g11/7",
  "g17/7g29/7g53/effeg11/7ff7g35/6ff6g20/6ff6g22/33ffff3g17/efffff6effff66g26/bfffffffeg2",
  "4/eg146/efeg15/7f6fff6f66ff7g17/6f66ffeffeff7ffffffff7g20/7ff6ffff7g16/7f7g20/7fefff7f",
  "f7g29/eg11/7g20/6fe6g21/bg10/aefaffffffffbffffffffefffffeg23/affffffffeg12/ag16/bg19/b",
  "g29/7g23/bg17/7g52/77g21/ef67g22/66g16/77g27/77g48/eg23/7ffffffffeefffffffeffffffffeeg",
  "160/7fbg23/eg21/7g11/6effffef6ffffbfffffbeg10/b2ffffbg22/eg65/eg24/7fffff7g736/"]

/-- Packed bitset 5 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask5 : Nat := sunMask% [
  "f77fffff6g47/6eg16/77fff6g17/7f7g381/b3fff6ffffffag11/eg12/bg28/bg28/6f3ffffbg550/7fbf",
  "ffffbfffffffff7f7g23/7g180/eg41/eg44/6g17/7g11/6g35/6ff6g20/6ff6g22/b3ffffbg17/eg11/b6",
  "g34/eg24/6g146/efefffeffeffffffff7f6fffffffff6g23/effeffeffffffff7g20/6ff6ffff7g16/7f7",
  "g14/efffff77efffffffff7ff7g23/effefffff7ff7g20/6fe7g32/affaffffffffbg14/ag23/ag38/bg31",
  "4/7fffffeg177/b3ffffbbg17/2g40/effffff6ffffbffffffeg10/b2g29/7g29/eg17/7g17/eg306/eg14",
  "/eff6g14/effeg14/effffffffeg302/7fbg33/bfbfffffffff7ff7g20/3g23/"]

/-- Packed bitset 6 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask6 : Nat := sunMask% [
  "f77fffff6g23/eg23/66fffffffff6ffffff77fff6g17/7f7g381/b7fff6fffffbfffffffbffffe3g33/bf",
  "ffffbbg28/2f3ffffbg19/7ffff2ffffffeffffbfffffbg30/7fffffeg436/bg11/7g21/7fbfffffbfffff",
  "ffff7f7fffffffff7g13/7g147/7g29/7g17/7g29/7g41/6g26/7ff6g35/6ff6g20/6ff6g23/3g29/effff",
  "f2g26/bg32/6g146/efeffffffeg10/6fff6f66ff6g17/6f66ffeffeg11/7g20/7ff6ffff7g16/7f7g21/7",
  "efff7ff6ff7ff3g23/afffbfffffff7g20/7fe6g21/bg10/affag17/efffffag15/efffffffaffffffffeg",
  "23/bfffffbg23/7g29/2g17/efbg69/777g11/efffffffff6f67g22/66g16/77g27/77g72/7g183/bfffff",
  "bbg16/effffffeg22/eg10/eeffffff6ffffbffffffeg10/b2g27/eg23/eg66/7fffff7g259/bg11/bffff",
  "eg11/efffffa3g17/bffffbg11/effffffbg296/bfffffff3fff7f7g27/bfbfffffffff7ff7g20/3g23/"]

/-- Packed bitset 7 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask7 : Nat := sunMask% [
  "f7f7fff50g11/9ffff70fffffefffffdcg16/26fffffffff6ffffff77fff5fffffeeg10/7f5fff77g11/eg",
  "123/dff5ff6fffffeffcg10/cfff6fe6ff4ff4g14/6fe6ff5fefff5fffffcfefffffffff6fefffffffff7f",
  "ddffffdfffffffff4fefffffffff3ffffffffeg14/7f64ffffe4ffffffffbf3fff762bffff29ff76ffff7f",
  "22g20/33f6ffb37fffffffff7ffffff3ffff2bffffbfffffffbfffff3g27/66ffff7fffffbfffffeg12/e7",
  "fffffffff2f3fff737g23/2g11/9fffff1g11/cg23/2g23/6g34/df9ff99ffffbffbffbffbffff9fffdg17",
  "/bfbg11/b9ffbfffffffbg21/dfddg14/dg251/cfdfffffffffdf9fffffffff4f7fff4g11/dfffff6fbfff",
  "ff3fff5fffff5f7fffffffff6f7g11/5g15/6ffffff3f7ff3f7fffbfffffbfbg11/6fff7f77ffffffffafb",
  "fff67f7ffafaeg10/aefffff7ff7f7g15/b37fffffffff6fefffffffff55dg16/7dfffdfddff7ffdg14/77",
  "ffff1fbdffffffffdfbbffffffff7g12/b9dg14/5fdfffdff9ff6fffffdffdffcffaffffffffdff5ff4g35",
  "/4ff2g20/6ff6ff5g11/5ffffffff7ffcf1g17/1fffef7effcf56ffffffff8f5fffefffff8f7aff9g32/6g",
  "20/dbfdff99ffffdg17/dfdfffdg11/dfffffffbffffffbff9fffffdffffffbfffffbg10/9f9fff9fdffff",
  "fffffdddfffffffff0f8ffffffdg10/2fff6f44ff4g17/6f26ff0ffeffffffffdff7fffbfdg14/0ff4ff33",
  "7fffffffff6eeffffff7g16/eafff7efff7ff6g14/bg14/ag11/2g20/7fe6g21/bfbffffffffaffag14/cf",
  "feffeffeffffffffcffffffefffffffaff9fffffcffeffffffffeag10/affeff9g12/effffdff3ff1fffff",
  "fffbff9g13/eeff4ffeffffffffef7fff6f2efffffeff9fffffff22fffffbffff7g15/5f7fffffffff4fef",
  "ffd7f5ff574g11/efffffffff4f44ff6g13/5fff6f67g14/7f77g26/577fffffffff4ecg15/cffefffffff",
  "ff7dfffffccg14/dfdfffffe6ffefeeffffffffdffefff5f7ffeeg10/cfcfffd5g10/dddg123/d9ffff7b3",
  "g16/effffffcfffffdg15/6effff5f3fff5effff6f2ffff9fffffb6g10/b0fff59g10/dddfffffffffefff",
  "ffcfffffcffffff7ffffeg29/cg11/cffffffdg16/e7ffffd5g139/7ff737fffffffffeffeffffefff6fe7",
  "ff6f6effffffffbf7fffef66ffefefff36ffffefeaffffffff7bg10/33f7ff377fffffffffeffffffbfbg1",
  "1/9ffffcffff7dfffffcdffffc5g15/6fbffffbg11/e3fffbf9fffbg11/395fff7g12/eg244/dfdfffffff",
  "f9ffdff9fffffff1fff5f55g26/1ffdff7fffff5ff7fffffdff7b7fffffffff13d7ff55dfffffffff5ddff",
  "f"]

/-- Packed bitset 8 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask8 : Nat := sunMask% [
  "f7fffff76g23/eg23/66fffffffffefffffff7fff7fffffeg11/7f7fff77g270/eg16/76fffff7g15/7bff",
  "ffffbfff7g29/7f6g21/3ffff2g13/bfffff3g27/eg11/bfffffeg23/2f3ffffbg24/6g29/eg23/6g437/b",
  "g11/7fff7g17/7fbfffff3fff7fffff7f7g23/7g147/7g29/7g17/7g29/7g53/effeg11/7ff7g35/6ff6g2",
  "0/6ff6g23/7ffef7g21/ef7effff76g22/7fffbg32/eg146/afeg17/2fff6f66ff7g17/6f26ffaffeg11/7",
  "g20/3ff6ffbf7g18/7g26/7ff7g29/ag11/7g20/7fe6g21/bfbffffffffeffag14/effefffffeg15/effff",
  "fffeffffffffeg12/ag40/bg47/efbg17/7g65/eg11/66g22/6g17/77g27/77g48/eg23/7ffeffeg11/eff",
  "f7f7fffeg10/eg149/7bg17/effffffeg21/6eg10/7effffef6ffffbfffffbeg10/beffffbg22/efffffeg",
  "12/7ffffeg29/eg11/eg24/7fffff7g139/7fffb7fffffffffeffeffffefff6fe7ff7feg21/efefff7g18/",
  "bg10/33f7ffb77g495/"]

/-- Packed bitset 9 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask9 : Nat := sunMask% [
  "fff7ffffeg11/bfffffefffffeg23/aeg17/7g10/eg12/7g140/dff5ffffffffeffeg10/efffefeeg22/e6",
  "ff7fefff5fffffcfeg21/7ffdg14/4feg18/eg17/cg22/afffffadg35/6g26/2g13/bfffffbg33/7fffffb",
  "fffffeg23/afffff7g25/eg53/eg23/eg36/9ff9fffffbffbfffffbffffbg36/dffbg29/dffdg14/dg251/",
  "cg11/dfbfffffffffeg25/bfffffbfff7g47/6g155/dg29/5g11/dg41/5fffffdffbg17/affffffffdg41/",
  "4ff6g20/6ff6ff5g11/5g11/cg23/effeg26/cffeffdg32/eg20/dffdff9fffffdg17/dg32/bff9fffffdg",
  "23/9fffff9g23/0feffffffdg10/afffefecg26/0ffeffffffffdff7g20/8ff4ff3g11/6g80/7g20/7ff7g",
  "23/bg11/bg14/dg41/dg29/dg17/dffbff9ffffffffbff9g13/eeg22/aefffffeff9g14/bg20/dg11/cfef",
  "ffdff5g28/eeg41/7g26/dg11/dfeg15/dffeg16/ecg22/e7ffefeeffffffffdffefffff7g14/cfffffdg1",
  "1/dg125/dfffff7g59/5fffff6feg27/dg11/dg11/efffffcfffffcg11/eg29/cg11/cg23/efffffdg140/",
  "7g14/effeffffefffefeg27/efefff3g29/3ff7ff3g11/eg368/dffffffff9ffdff9fffffffbg33/1ffdff",
  "7fffff5ffffffffdg14/3fffff5g11/dfffff"]

/-- Packed bitset 10 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask10 : Nat := sunMask% [
  "f7fffff76g17/efffffeg23/66fffffffff6ffffff77g21/7f7fff77g138/7ffffffffeg13/efffefe6ffe",
  "ff6g16/e6g14/efeg11/eg154/3ffff6fffffbfffffffbfffffbg28/eg10/bfffffeg23/2ffffff37g23/2",
  "g11/bfffffbg11/eg23/3g23/eg413/bg11/7g23/bfffff3fffffffff7f7fffffffff7g161/7g29/7g38/b",
  "ffffffff7g41/6g11/effeg11/7ff6g35/6ff6g20/6ff6g23/7ffeg23/effeffeff6ffffffffag11/bffbg",
  "35/6g146/efag17/afffef66ff6g19/26ffaffeg11/7g20/2ff6ffb77g40/7effffff6g29/ag11/3g20/7f",
  "e6g21/bfbffffffffaffag14/effeffeffeg23/affffffffeg23/affeffbg23/7g29/6g19/bg17/bg51/77",
  "g12/efffffffffef66g16/7fffff67g16/77g27/77g48/eg23/7ffeffeg11/effffffffeg11/eg149/7g18",
  "/eg29/eg11/effff6f6g11/eg11/eg27/eg23/eg41/eg24/7g145/7fff37fffffffffeffeffffefffefe7f",
  "f6fefffffffffbf7fffff66ffeffffff6ffffefeag20/33f7ffb77g16/bfbg16/eg11/efffffeg16/efbff",
  "ffbg11/ebfffbfbg15/bbg279/bfffffffbfffff7g27/bg11/7ff7g20/3g23/"]

/-- Packed bitset 11 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask11 : Nat := sunMask% [
  "fff7ffffag11/bfffffafffffeg23/a6g17/7g10/eg12/7g16/eg126/7ffffffffeg13/efffefeeg22/e6f",
  "fffefffffffffefeg39/6feg18/eg17/eg14/bfbfffffag39/3ff6g14/7g11/2g13/bfffffbg39/bfffffe",
  "g23/ag31/ag17/bg35/ag23/eg399/eg13/bfffffffffeg25/bfffffbg21/6g29/6ffffffff7ff3g11/bfb",
  "g11/eg15/bfbffffff7ffafag11/aefffff7ff7g29/6feg78/bg65/eg50/6ff6g20/6ff6g14/7ffffffff7",
  "ffeg41/ag11/bffbg35/eg146/2fag17/afffefeeg26/affeg11/7g20/2ff6g41/bg41/bg11/bg47/bffff",
  "ffffeffag14/effeg14/eg14/affffffffeffeffffffffeg11/eg26/3ff3ffffffffbffbg13/eg15/effff",
  "fffaefffffeffbfffffffbg39/6feg11/eg11/efffffffffefeg42/7g38/efeg18/eg16/eeg22/e6ffefee",
  "g11/eg20/eg149/7g65/6feg51/efffffefffffeg11/eg29/eg11/eg23/eg146/7g14/effeffffefffefeg",
  "27/efefffffffffefeag20/3ff7g14/eg377/bfffffbfffffffbg33/bg11/7ff7g20/3g23/"]

/-- Packed bitset 12 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask12 : Nat := sunMask% [
  "efefffff66g14/7fef6fffffffeefeeg11/7f6fe6g14/7f77ff66efffeffeffffffff77f7g152/efffefef",
  "f67fffef6g11/6fefeeefffffffefe6g12/7fefefffeffeffffe6g33/eefef7ff2ffaffaefffffffbeag15",
  "/eefeefbf7fff66fffffffa7feaff6f7fb3g20/66f6g20/efffff6fbfffbfffffffbg17/bg17/bfffbffff",
  "fbg57/efffa2fffffaffbfbfffbfbf7g13/bffbffffffff7ff6ffbfba7fbg13/e27f7fe2eg151/eeefef67",
  "f2ffffffff2fe27ffeff6fffffff2f726feeeeefff6fffeeefffafff7fb3ff7f7ff7ffeafag14/6ee6ffbb",
  "g154/7fbf7g15/bfffffbfffffffff7fbfffffbf7fffffff7f3fffffffff7fbg35/effff77ffffbffffffa",
  "g22/bg11/76fffffbg11/afffffefffffbg16/bg25/3g18/7g16/ag18/7g10/bfffff2g17/eg21/effff6f",
  "f7g11/7ff6eg10/6ffffffafeffefffff6ef7ffffffffefffff6ff6fffaff7ffffeffffffff6bf6g29/2g1",
  "5/eff6g10/26ffbfbffbg17/bag11/ef67g13/bbf6g148/bbffbffbffffffffb7bfffffffff3fff7g13/77",
  "33ffbfbbffb7ff7ffff3ffbg17/3ff7ffbg18/effeg13/3fe27f37ff6fffffff37737fffffffbf6f7f7777",
  "fffffa7fb3ff6f7ff3g20/7ee6g32/affaffffffffbg11/aefaffbafaffffffffeffffffffaffafffffeff",
  "ag11/bffffffffaafeffbbg16/efffef7g15/7fefefffffffff6fff6fefefefffff7fefefffffff7ffffff",
  "fffefffefffffffffeg155/eg10/eg21/6feg17/6fffffefffeffeffffeg11/eg159/3bg11/afffeeaffff",
  "fffffeeffeffag10/e6g18/2fffe2ef7fffafeffffffff3ag27/ef3g15/afbfeffffffff72fffbbffeffff",
  "fffff7fffffffffabffefffefffa3ff7fffbfeffffffff3afffbbg136/eefffffbfbffffffffeffeffeg17",
  "/eeffffbfffffeefeffefffffeeffffeffbffeaffffeffbffffffffaafeffbbg16/efeg12/bffffe67ffff",
  "f7fffffffefaf7fffbfffefaf7feffaffffbf7fffffffefaafffff27fffb3g10/b7g266/7f67ffffffffbf",
  "f77f7fbg15/bfaeefbf2f7fffffffbfbfffffffff7ff6ffbfeeg14/3g23/"]

/-- Packed bitset 13 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask13 : Nat := sunMask% [
  "ffffffff6eg16/eg29/eeg21/6g19/7g380/efffff6fbfffbfffffffbg39/bg299/efefff67faffffffff3",
  "ff3g14/2f72g20/ag11/7ff7ffebfag14/effeg158/7fbg33/7fbg15/7f7fffffffff7g236/ag44/6g14/7",
  "ff7g11/6g17/6ff7ffffffffefffff6ff6g20/6ff6g29/ag29/6g59/6g176/7g38/7g20/7ff7g21/eg16/3",
  "fe2ff3g11/3f73g14/7777fffffaffffffff7ff7g20/7fe7g32/affaffffffffbg14/ag23/affeg29/effe",
  "ffbg17/efffff7g29/6g17/eg23/eg218/7fffffefffefffffffeg171/bbg17/ag47/6ffffaffffffag10/",
  "bag29/7g29/eg17/7g17/eg285/efeg17/eeg16/ag15/effeg14/efeffffffeffffbg291/bff7ff7fbg33/",
  "bfbfffffffff7ff7g20/3g23/"]

/-- Packed bitset 14 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask14 : Nat := sunMask% [
  "ffffffff6g17/eg12/eg16/e6g16/77fffeg17/7f7g152/efffffeff6ffffeg15/efeeg10/e6g14/efeg11",
  "/eg159/6fbfffbfffffffbg39/bg67/affffffeffffbfffffbg30/7ffffbeg17/7g164/6g11/3ff3g14/2f",
  "72ffefeeg14/ag11/7ff7fffffag14/6fe6ffbg155/7g53/7g11/7g200/bg29/bfffffbg44/6g14/7g14/6",
  "ffffffffeg11/7ffffffffefffff6ff6g20/6ff6g59/2fffffbffbg50/6g176/7g19/77g17/7g20/7ff7g3",
  "8/3fe2fff7g10/3ff3g23/afffbffff7ff3g20/7fe7g32/affag20/affaffbbfbg17/affefffffeg23/aff",
  "effbg23/7g29/6fffffeg254/7g189/bbg16/eafffffffffeffffffag11/eg18/2ffffaffffffeg11/ag27",
  "/eg59/eg30/7g277/bffffe6g14/efafffffffffefbffffffaffffbfffffffffefebfffffag284/7g11/bf",
  "f7ffffbg15/bfbfffbf3fffffffffbfbfffffffff7ff7g20/3g23/"]

/-- Packed bitset 15 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask15 : Nat := sunMask% [
  "g486/6fffffbg47/bg67/eg15/bfbg33/bfbg177/efffff67g10/3ff3g14/2ff3g14/efffffeg11/7ff7ff",
  "effbg14/6ff7g162/7g31/7g17/7g242/bfffff3g44/6g17/6g11/6g11/efffff6g11/efffff7g87/6ffff",
  "fffbg18/bg28/bbf7g176/7fff7g29/7ffff7g20/7ff7g38/3ff3ffbg11/3ff3g10/efff7f77fffffbffff",
  "ffff7ff3g20/7fe7g32/ag11/bg14/bg23/bffefffffeffbg26/bg17/efffef7g15/7fefefffffffff6fff",
  "6g203/eg52/7g12/eg176/7g18/afffffffffefffeg13/e7g18/2fffefffffffafefffffffffag29/7g19/",
  "efffffffffeg17/7g10/bffffffeg13/effffffff3fffffbg256/efeg35/afffffffffefafffeg17/efag1",
  "1/bg291/bff77f7fbg23/bf7fffffffbfbfffffffff7ff7ffbg17/3g23/"]

/-- Packed bitset 16 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask16 : Nat := sunMask% [
  "ffffffffeeg16/eg12/eg16/eeg20/efffffeg167/efffffeff6g20/efeeg11/7g14/efeffffffeg44/7g4",
  "8/7g16/7g53/6fffffbg25/bg21/bg67/eeg16/bg35/bag17/effffeg159/6ff6ffffffff2ff2g14/2ff2f",
  "fefeeg10/efffeg11/7ff7ffeffag14/6fe6g158/7g53/7g103/efffffbg11/ag28/bg91/bfffffbg44/6f",
  "f7g11/7g14/6ffffffbfeffeffffffff7ffffffffefffff6ff6g20/6ff6g29/6g29/2fffbfbffbg18/bg29",
  "/bf6g152/bg13/bfffffffff3g25/bffff7fffffff7ffbg17/3ff7g38/3ff2g14/3ff3g10/efffff77ffff",
  "faffffffff7ff3g20/7fe6g32/ag23/affafffbfag17/affefffffeffag23/effbbg22/7g19/efffffffff",
  "6fffffefeg33/eg218/7g189/7g18/afffffffffeffffffbg11/7g18/2fffefffffffeg11/ag27/eg36/bg",
  "22/ebg29/3ffffbg155/effeg20/efffffbffffffffeffefffffefffffeffbffffffffeg11/abfefffbg37",
  "/eg16/afffffffffefaffffffaffffbfffffffffefaafffffag16/bg279/bff7ffffbg17/bfffbfbffffff",
  "fffbfbfffffffff7ff7g20/3g23/"]

/-- Packed bitset 17 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask17 : Nat := sunMask% [
  "fff7fff627ffffffff37bffffeafffaeafffaebeffafafffbff6fffea6ffffffffb6ffff7f77ffafffffef",
  "efffffffff37f7ff3777ffffffff777g126/7ffffffffefffffeff6ffffefffe7e6ffffe6g16/e6ffffeff",
  "ff7ffffefe6ffeffeffffeg10/7fffff7g22/32feffaffafffffffffeffffe67effa62afffafbffbb3ffff",
  "62ffff2fafffeffff6a2bffffffffaf6fffffffff23feg14/777fffffffff2fbfffbfffffffbfffffbfffe",
  "f7fffffbfffeg23/bg11/afffff6f7g17/7g18/7ffff26fffffaffffb7ffffbg11/affffffbg10/67ffff2",
  "ag17/2ffff6g171/2fe2g14/2f62ffafefffeff6ffffefffef6effffffff7ff3ffeffag14/2fe6ff3ff3ff",
  "ffffff7g131/eeffffefffff66fffff7ffffe6ffffeeg17/6ffffeffffff6ffff6eg29/7g10/77fffffff7",
  "ff3f77ffbffbff23a2ffffffffb32fff3773ffffffffbbaefff7f3ffebabfffffffffbaeffeff2ff3g17/b",
  "377ffffffff777fffffffff7bffffbg12/7bfffbbffff77ffffbbbbfffffffff7fffff3g12/bbfffffbff3",
  "g11/bbbg15/7ffffffff7ff2ff7ffbffeffaff6ffffffffbff7ff2fffffag14/6ffffffffbfffff6ff6ffb",
  "g17/2ff6ff3g20/7ffaff6g15/6g10/a6f2fffafbffaaf6fffffffffbfbffbefffff2ffffaff2ffeg12/3f",
  "6fff7f7g137/7ffaaaeffeffefffffffff6afffaf26ff2e2fffafaffffbffffff26ffe3feg10/77ffaff6g",
  "14/2fe6ff3377g17/7g14/33a2fff7ffffbff6ff37b3fffbffffbeaefff7b3fffaaafffeffff77b3g20/7f",
  "e6g32/affag14/abfeffaffaffabfbffabfefffffbfffbfaffbfffffeffaffffffffag11/affeffbbfbg20",
  "/3g11/3fffffffefffffafff2fffffafafffefeg11/efffbfffffffbfffag23/7g11/7g11/76eg10/6e7ff",
  "ffffffe666ff6eg10/ef66fff66efffffffff7ffff7f77g26/7777ffffffff777g11/77g21/337ffb77bff",
  "ffbbffbbf7ffff33fff33bfffffffff3f3ffffffffbg13/bfffbbfbfffffffff77g11/7fffefffff6fefff",
  "ffffffef6fff7fffffefefffff7g11/6fffffffff6f6fffeg17/6feg27/6eg17/eefffee6fff6e7ffffeg1",
  "1/effffff7ffffeffff6e6fffefffffff6g11/efff7g23/aff7ffaffafffffffff7ffffebf6fffffaffbbf",
  "ffffbf6fffff7ffe3faffbfffffe3ffffaffag15/3f6ffbff3fffffffff7g127/7ff3377ffffffffaaf2ff",
  "ffefffe267ff666fffaaffffbffffff666ffeeeffff6ffffeaeaffffffffafefffffffff23f6ff3373g29/",
  "effeeeefffffffffeeeffaeaaffffffffaaaffffeffffeaafffbfffffebabffaffaffbg11/bbbffffffbg2",
  "60/33f7ffbfffffbbf7ffffbfffb377ffffffffbbbfffbb37ffff37fff73fffffffff7ff7ffbg17/3bbfff",
  "77f7fffffffff7ffff"]

/-- Packed bitset 18 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask18 : Nat := sunMask% [
  "fffffff76g17/efffffeffffffeg16/e6fffffffff7ffffff77g21/7f7g152/effffffff6ffffeg30/7g14",
  "/efeffffffeffffeg39/7ffffffffeg17/efffffffffeffffbf7ffff62ffffffafffeffff7f3bg20/77feg",
  "26/6fbfffbfffffffbfffffbg39/bg37/7g23/2ffffffeffffb7ffffbg11/ag18/7ffff3eg17/7ffffeg17",
  "1/afeag14/6f72ffafeg11/efffef7fffffffff7ff7fffffag14/2fe6ff3g155/7g53/7g55/7g22/76g17/",
  "bffff7ffffffbg11/ag28/37g21/7g29/7fffffbffbg29/bfffffbff7g41/6g14/7g11/7ff6g20/6g14/6f",
  "f6g20/6ff6ff7g23/eg29/eff2fffffbffag17/bg14/bg17/6g146/efaffffffefffffffffeafffef66ff2",
  "fffffafbg11/26ffeffeg11/7g20/2ff6ff377g35/e2fff7fffffff6fffffffffbffffbg14/afffeffff7f",
  "f3g20/7fe6g32/affag14/effeffaffaffbbfbffag14/affbfffffeg23/affeffbg23/7g25/efff2fffffa",
  "fafffeg17/bfffffffbg51/77eg11/e7ffffffffe766g14/ef7fffff6g15/7f77g26/777g46/7g25/7g207",
  "/effffefeg10/eg11/eg11/effffef6g11/eg11/eg27/eg23/eg41/eg24/7g149/37fffffffffeffeffffe",
  "fffe767ff7f7fffeeffffbfffffff66ffeffffff6ffffefeag20/23f6ff337g33/efeeg10/eeffefaeffff",
  "ffffeg13/bfffffffffefebfffffag16/bg267/7g11/bff7ffffbfffff7fffffffffbfbg27/7ff7g20/3ff",
  "fff7g17/"]

/-- Packed bitset 19 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask19 : Nat := sunMask% [
  "fff7fff7ag11/bffffeafffffeg11/ag11/a6fffffffff6ffffff77g10/eg10/7f7fff7g139/7ffffffffe",
  "g13/efffefe6g22/e6ffffefffffffffefeg11/eg39/33fffffffeg15/77efffffffffafbffbf3fffff2g1",
  "0/effff7f2bg20/33feg14/7g11/2fbfffbfffffffbfffffbg39/bg61/2g17/bg35/2g23/eg399/efffffe",
  "g17/eg83/7ffffffff7ff3f7fffffffffbfabffffffffb32g15/bfbffff7f3ffefabg10/affffff3ff7g17",
  "/b3g10/7g30/7ffffbbg10/bbg11/7g19/bg21/bg28/eg11/effeg11/7ffffffffeg29/6ff6g20/6ff6ff7",
  "g20/7ffag38/bffag14/bg17/3g17/6g146/abaffffffefffffffffeafffaf26ffffffffafag15/effeg11",
  "/7g20/2ff6ff73g36/aaffffffffbffefffffffffbg18/aafffefffffffbg22/eeg32/affag14/abfeffff",
  "ffffbbfbffeg14/affbffffffffeffffffffeg11/afffffbg23/3g11/bg13/efffffffffafafffeg13/eff",
  "fbfffffffbg27/7g11/7g11/77g22/e777g14/ef7ffff7g16/7f77g26/7g11/7g36/77g23/77g17/7g189/",
  "eg17/eg18/7ffffeffff6f6g23/efff7g23/efffffeg12/7ffffeg29/effeffffffffeg24/7f6g143/7ff7",
  "3g10/effeffffefffe367ffffffffaag12/66ffefeffff6ffffefeaffffffffefefffffffff23f6ff37g34",
  "/eg13/eg15/eg13/bfffffffffefeg291/bbg10/bfffffffbfffb377ffffffffbbbg11/b7g14/7ff7g20/3",
  "bffff77g16/"]

/-- Packed bitset 20 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask20 : Nat := sunMask% [
  "ffffffffeg17/efffffffffeeg18/eeg20/efffffefeg165/efffffeff6g16/eg18/7g14/efeffffffeg44",
  "/7ffeffeg24/efffffeffffff7ffff7fffffffefffeffff7f7g21/67feg15/77fffffffff6fffffbffffff",
  "fbg17/bg27/bg17/eg43/eeg10/bfffffbg11/ag23/bag17/affffeg171/2ff2g14/2ff3ffefeg11/efffe",
  "f7effffffff7ff7ffeffag14/6fe6g14/7g143/7g53/7g41/7g24/baag28/affffffbffffbbg10/affffff",
  "eg21/bg22/7fffffbg23/77g17/7g19/bfffffbff7g12/bg16/7g11/eg14/7g14/6g20/6g14/6ff6g20/6f",
  "f6g26/eff6g26/e6f2fffafbffag17/beg10/aff2g15/3f6g176/3g19/b7g17/7ffbg17/3ff7g38/bbaag1",
  "4/bfbbfffbffffbfafffffbffffffafffefffffffbg22/eeg32/ag23/affafffbfbg17/affbffffffffag2",
  "0/afffffbbg22/7g19/efffffffff2fffffefag21/bfffffffbfffag35/7g162/7g19/7g17/7g39/7g22/6",
  "feg15/7fffffefeg27/efefffeg67/efffffffffeefffffeg11/eg18/6fffefffffffeg11/eg27/eg36/bg",
  "16/efffffbg11/eg18/3ffffbg12/7g142/abfag20/eaffffbffffffefeffeffffffeffffeffbffffffffe",
  "g11/abfffffbg34/efeeg14/efafffffffffeg13/bfffffffffefabfffffag16/bg267/77f7ffffffffbff",
  "7ffffbg17/bfffbfbfffffbfffffbfffffffff7ff7g20/3g18/7ffff"]

/-- Packed bitset 21 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask21 : Nat := sunMask% [
  "fffffff66fffffffff7ffffffeafffag11/bfbfffbffeffffaeffffffffb6ffff7f7fffafffffefeffffff",
  "fff37g163/6ffffeg30/7fffffffff7ffffefeeffeffeffffeg10/7fffff7g22/76g23/67g10/effffff7f",
  "fff76ffff7fefffeffff7f7g11/7fffffffff77feg16/7fffffffff6g13/bfffffbfffeg11/eg23/bg11/e",
  "fffffeg43/e6g11/7ffffbg29/e7ffffbbg17/2ffffeg171/afeag20/afefffeffeffffefffef6efffffff",
  "f7ff3ffeffag14/2fefff7ff3ffffffff7g131/eg11/66fffff7g29/7ffffeffffff6ffff6eg29/7g10/7g",
  "23/afaeffffffffbbeg15/bbbefffffbffebabfffffffffbaeffeg23/bbg41/7g16/bbg11/7g19/bfffffb",
  "g44/eg11/bff7ffffffffbg11/ag14/6ffffffffbfffff6ff6g20/2ff6ff3g23/eff6g15/7g22/abf6g21/",
  "3ffffaff2ffeg12/3f6fff7f7g164/bfbg11/bffffbg11/3g13/7ffbff7g14/3ff7fff3f7g32/bbaafffff",
  "fffbg12/bffffbebefffffffffaaafffeg30/eeg50/abg10/bbfbffeg12/bfaffbffffffffag20/afffffb",
  "bfbg20/7g11/3fffffffefffffefffffffffafafffeg13/efffbfffffffbfffag23/7g11/7g11/76g13/7f",
  "fffffffe67g15/ef77fff77g10/7ffff7f77g26/7ff7ffffffff7g13/77g21/77g24/7fff7g11/7f7g40/7",
  "g21/6fefffffffffef7fffffffffefeg17/6fffffffff6f6fffeg73/7g10/eg28/ef6fffeg19/eg27/eff7",
  "g20/eg11/bffffffbf7fffff7ffebfaffbffffff3ffffaffag15/3f7ffbffbg140/77f7ffffffffaafbfff",
  "fefffe66fffffffffaaffffbffffff767ffeeeffff6ffffeaebffffffffefefffffffff23ffff73f3g32/e",
  "efefffffffffeeg15/aeg10/eeafffbfffffefafffeffeg284/77f7ffffffffbbf7ffffffffb3g10/bbfff",
  "fbbf7fffff7fff7g10/7ff7g20/3bffff77f7g14/"]

/-- Packed bitset 22 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask22 : Nat := sunMask% [
  "ff3f58223f502afff02a6fdf223ff232ff7ffffff3f27f70f32f59faafd8eafff062ff5133bff9bbffdf22",
  "ff50222f522a6f56222f7fa22ff2a22f70ff1ff1224ff1228ff8aacffff28ff8bfcg14/02b1ff8b20ff17b",
  "fff062fff1331ff3331ffbea8ff3a22ffa2a2ff0636fffa2fff2f24ff0ff1f5f7f0f40728fffff0fcff28f",
  "f0764f4ffffff1f31f7c730f48f20ff0f2fff072ff4cffcff3733f717f8f44764f487a0f52f2af4ffa0f40",
  "f21fffffff5122ffff6efff56effcf2ffff132ff6ffffff122ff4133ff5f32ff4962fff56aff6323fffff3",
  "fff122fff12fff612aff4122ff4ff2ff41b3ffffff1ff0230ff0338ff13b1ffff30ff4774ffffffff0239f",
  "f0230ff8bb8ff173fff063fff0630ff1339ff1239ff0630ff02f0ff1232fffe74ff0a30ff0ff3f52f22f60",
  "22aff02f2fcf333ffafaefcffffff03f3f4ffffff8322f6072fff8faffcf23aff5333f59aaafc0222f402a",
  "2f60f22f4fbfbf5ffffff9ff9fd8aa9ff8ba8ffaeaafefaa8ff8bacfeffffff9fbdfdeefefecbacfdfeaff",
  "f8ebffc8ab8ff9bb9fd9aa8fd9aa8fccfecfcffffffffa8fc9bb9fd0ff5f5ffffff076cff8baefcf32cff1",
  "335f5ffffff8badfc033cf48324f4072fff073ff40334ff9bbdfd132cf4032ff403aff56326f6fb24f44b2",
  "4f46ff7f7d775f5ce6cff46e4fcf77dg14/c665f446fff4c764f4466ffff66fff46f6ffffffff576df4cee",
  "cfc46e4f44f66f6ff64f44e65f4ffffff8f62f4466fff12a0fcf320ff0724f4ffffff0a21f40330f48321f",
  "f462fff062ff5f238ff3733f73268f406f0f403a0f4f223f4fa20f4afabfe5ff5f51a60f4ffffff02a0fcf",
  "fffff032fffffffff0231f402b0f483f2f40e2fffffffff0230ff1331f5133df52a22f6f2aff4022ff4fa2",
  "2f62a28f4ffffff827ff4f27fffc6fefff37bff8b7ef4ffffff927ff4fffffff37eff867fff8f7ff4827af",
  "fb37bf792faf6827af482faf4fffffffa7af48a7af43ff1f502a1f402f8ff82a0fcfae8ff83a4f5ffffff2",
  "2a3f6ffffff8fa8f4ffffff17bff502f0ff1fbff5f2a8f402a1f402a0f412a2f4faa0f40ae0f41ff1fd133",
  "1fd1f3bff1bb1fdf3ffff1335g10/31fd1f31fdffffff1f3fff573ffd1331ff1331fd9bb9fd57fffdf3b1f",
  "d5333fdfb31fdbbb9fd1ff5f51331f59bbffff3b1fdf335ff5775f5g12/33b1f59bbffd37ffff173ff513f",
  "5ff3373f7bbbfff9fbffd13b3f51733f5ff7ff51b31f56ff7f70224ff122cffaaacfcff24ff0f24f4fffff",
  "ff22ff44675fcffffff06g10/1f35ff1335f5ffffff0224f482e4f42226f6faf4f40a64f4ffffff9bb9fdf",
  "fffff9bb9fdfbf9ff9ffdfdffffff9bb9ff9bb9fd9bb9fd9fbfffdfbffd9bb9ff9bb9fdffffff9bb9fd9bb",
  "9fd9bbbfdfbbbfd9ff9fd0ff3f5ffffff03faff03f2fefbf2ff03f6ffffffff13f3f503faf4ffffff17fff",
  "f0ffff4f3feff13f3f593fbff03f2f403fff603f2f4fbf2f4fbf2f40ff1f71260f60238ff1ff0fef6f6ff0",
  "324ffffffff222ff76674f68320f7f6afff162ff61230ff1331f71228f60a20f6ffffff0222fffa30f60ae",
  "0f74ff5fd4667fcff6dff46e5fff665ff4765fcg12/4675fcc7f5fc46ffff466ffc6e77ff5f75fddeedfc4",
  "665ffffffff4667fcfe67fe4e65ffaff3f782f0ff9228ffa2a2fef664ff8324f4ffffff9221f4c674f4933",
  "2f4862fffffffff82f2ffd7f5f5f228f48230f4c2aff58262f4ffffff9b31f58ff9fd9bb9fdffffffceeff",
  "cfaa8ff8bbcfcffffff8ea9fcg12/8eafffceaffc8ab8ff9bb9fd9aa8fc8aa8fcaaaafeaaabfcfbbbfffff",
  "fff4ffff54e6ff46e6g10/effffff7ff5ffffffce6ff4fefffcdf7ff5df7fff4e6ff44e7fffff7ff55f7ff",
  "54e6ffe4eeff4cf6ff4fe6ff65f7ff58ff1fdaf22f68329ffc7effcf738ffc32ff4ffffff9321f4c330f48",
  "324f48f2fff8f2fffffffff9339f5f338f48320fca3a2f6832af6fbf1f48b60f40ff1f50220ff0228fff6a",
  "4fcff30ff0724f4ffffff0725f44230f4fba8fe8eafff462ff4ffffff1335f5123cf40220f402a0f4fffff",
  "ffa20f40a20f60ff7f70262f61b7fff02f2fefaeaff0366f6ffffff0263f6ffffff9366f6066fff066ff60",
  "a72ff5f73f7126af64262f602e2f706f2f6fafefe0f62f7ffffff8fecff8aacffdeecfffbacffcfecfefff",
  "fff9aadfe8afcfe8baffe8eafff8faffe8abcff9bbdff9bacfebaacfe8aacfe8eaefefeacfeaaaeg122/5f",
  "f5f526faf602f8ff46f5fcf2f2ff23f6ffffffff0ff1f602f0f483f0f406ffff06fff413f1ff1bf1f5ffff",
  "ff0ff0f452f0f442fff5fbf1f50af1f4fff1f59af8ff1228ff12f0fcff30ff1324f5ffffff9aa9fc9ab8fc",
  "9320f416ffff362ff616ffff1331f51228f41220f632a0f456e6f4fa28f49aa8fc"]

/-- Packed bitset 23 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask23 : Nat := sunMask% [
  "ff3f50222f5022fff02a2fdf222ff232ff7ffffff2f23f70f32f58faafd8eafff062ff51333ff9bbffdf22",
  "ff50222f502a2f52222f7fa22ff2a22f70ff1ff0220ff0228ff8aa8ffff20ff8bfcg14/0230ff8320ff173",
  "fff062fff1331ff1331ff9aa8ff2222ff22a2ff0222fffa2fff0f20ff0ff1f5f7f0f40728fff7f0fcff20f",
  "f0724f4ffffff1731f50730f48720ff072fff072ff4cffcff3733f717f8f44764f407a0f50f22f4ff20f40",
  "f20fffffff5122ffff66fff56effcf2ffff132ff4ffffff122ff4133ff5f32ff4162fff162ff4323fffff3",
  "fff122fff12fff412aff4122ff4ff2ff41b3ffffff1ff0230ff0238ff13b1ffff30ff4774ffffffff0231f",
  "f0230ff8bb8ff173fff063fff0230ff1331ff1238ff0230ff02f0ff0232fffe74ff0a30ff0ff3f52f22f60",
  "22aff02f2fcf333ff8faefcffffff02f3f4ffffff8322f4062fff8faffcf232ff1333f59aaafc0222f402a",
  "2f40f22f4fbf3f5ffffff8ff9fd8aa8ff8aa8ffaaaafefaa8ff8bacfcffffff9fb9fdeefefe8ba8fcfeaff",
  "f8eaffc8ab8ff9bb9fd9aa8fd8aa8fccfecfcffffffffa8fc9bb9fd0ff5f5ffffff032cff8bacfcf324ff1",
  "335f5ffffff8badfc0334f48324f4072fff072ff40334ff9bbdfd132cf4032ff403aff52326f6fb24f40b2",
  "4f46ff7f75775f5466cff46e4fcf775g14/4665f4467ff4c764f4466ffff66fff46f4ffffffff566cf4cee",
  "cfc46e4f44f66f4ff64f44e64f4ffffff0f20f4466fff02a0fcf220ff0324f4ffffff0221f40230f48320f",
  "f062fff062ff5f230ff3333f71228f402f0f402a0f4f222f4fa20f4afaafe5ff5f50220f4ffffff02a0fcf",
  "fffff032fffffffff0221f40230f483f0f4062fffffffff0230ff1331f51339f52222f6f2aff4022ff4fa2",
  "2f60a20f4ffffff827ff4f27fffc6fefff37bff837ef4ffffff827bf4fffffff37aff867fff8f7ff4827af",
  "fb37bf7927af4827af482faf4fffffffa7af48a7af41ff1f502a0f402f8ff02a0fcfaa8ff03a4f4ffffff2",
  "2a3f6ffffff8fa0f4ffffff17bff502f0ff1fbff5f2a8f402a0f402a0f402a2f4faa0f40aa0f41ff1fd133",
  "1fd1f39ff13b1fdf3ffff1335fdfffffff331fd1f31fdffffff173fff173ffd1331ff1331fd9bb9fd57fff",
  "df3b1fd1333fdfb31fd9bb9fd1ff1f51331f59bbffff3b1fdf331ff5775f5g12/1331f59bbffd37ffff173",
  "ff513f1ff3333f7bbbfff9bbffd13b1f51333f5ff3ff51b31f52ff7f70224ff022cff02a4fcff24ff0f24f",
  "4fffffff22ff44674f4ffffff06g10/1f35ff1335f5ffffff0224f402a4f42226f6faf4f40a24f4ffffff9",
  "bb9fdffffff9bb9fdfbb9ff9ffdfdffffff9bb9ff9bb9fd9bb9fd9fbfff9fbffd9bb9ff9bb9fdffffff9bb",
  "9fd9bb9fd9bbbfdfbb9fd9ff9fd0ff3f5ffffff03faff03f2fcf3f2ff03f6ffffffff13f3f503f2f4fffff",
  "f07ffff0ffff4f3f2ff13f3f513faff03f2f403fff403f2f4fbf2f4fbf2f40ff1f70220f60228ff0ff0fef",
  "6f6ff0324ffffffff022ff64674f68320f6f62fff062ff60230ff1331f71228f60220f6ffffff0222fffa2",
  "0f60a20f74ff5fd4665fcff6dff46e5fff665ff4765fcg12/4675fcc7f5fc46ffff466ffc6677ff5f75fdd",
  "eedfc4665ffffffff4667fcfe67fe4e65ffaff3f782f0ff8228ffa2a2fef664ff8324f4ffffff8221f4c67",
  "4f48320f4862fffffffff82f0ffd7f5f5f228f48220f482aff58222f4ffffff9b31f58ff9fd9bb9fdfffff",
  "fceeffcfaa8ff8bacfcffffff8aa9fcg12/8eafff8eaffc8ab8ff9bb9fd9aa8fc8aa8fcaaaafe8aaafcfbb",
  "bffffffff4ffff54e6ff46e6g10/effffff7ff5ffffff4e6ff4fe7ff4df7ff55f7fff4e6ff44e7fffff7ff",
  "55f7ff54e6ff44eeff44f6ff4fe6ff65f7ff58ff1f5af22f68328ffc7effcf320ff832ff4ffffff8321f48",
  "330f48320f4872fff8f2fffffffff9331f5f328f48320f4a3a2f68322f4fbf0f48b20f40ff1f50220ff022",
  "8fff2a0fcff20ff0324f4ffffff0221f40230f4fba8fc8eafff062ff4ffffff1331f51228f40220f402a0f",
  "4fffffffa20f40a20f40ff3f70262f6137fff02f2fefaeaff0366f6ffffff0263f6ffffff8362f6066fff0",
  "66ff60272ff1f73f7126af60262f602e2f702f2f6faeafe0f62f7ffffff8facff8aacffceecfffaacffcfe",
  "cfeffffff8aadfe8afcfe8baffe8eafff8eaffe8abcff9bbdff9aacfe8aacfe8aacfe8aaefefaacfeaaaeg",
  "122/5ff5f522f2f602f8ff46f4fcf2f2ff23f6ffffffff0ff1f402f0f483f0f406ffff06fff413f1ff13f1",
  "f5ffffff0ff0f402f0f402fff5fbf1f50af0f4fff1f59af8ff1228ff12f0fcff20ff1324f4ffffff9aa9fc",
  "9ab8fc9320f416ffff362ff612ffff1331f51228f41220f412a0f45666f4fa20f49aa8fc"]

/-- Packed bitset 24 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask24 : Nat := sunMask% [
  "fff7ffffaff7ffffffffbffdffafffffeg18/7f5ffaeffffafffffaff7ffbbfffffffdffeffdffffffffb7",
  "g10/afffffeg123/dff5ffffffffcffeg10/ecg26/cfe4ff7fefff5ffff7cffcfffffff77g14/dg10/efff",
  "6feg35/eg15/bffff5ffaff7bfafff7fbff73fbg35/affd7g11/2g11/bfbfffffbg27/afffff7fffffbfbf",
  "ffafbg21/3g28/7ffag14/dffbg35/afffffaffdg11/5ffeffdg23/dffffffbff9ff9fffff9ff9ffbffbff",
  "ffbdffdg23/dffdffffbfffbfbffdbfbfffffffffdffffdffffffdffdg143/7ffffffffeffeffdfeffdfff",
  "dg20/cffffdffffffefeg12/6ffffffff5feffdfffffffff7g14/7feg11/eg11/ag11/eg23/afffffaffff",
  "fafffffbg11/eg23/ag12/5f51ffff7ffffff9fbbfdffffffdg17/9ffdfdfff3f7bfbfffffffff9fbdffff",
  "f1f55ffff5g24/7ffff7g30/dffffdg24/9g11/9ffbffffffffdffff7fffffffffbg13/dfffff7bff9ffff",
  "ffff9ff9fffffafffffcffdffdg20/9ff9g14/0ff0g20/0ff0g14/7g11/9fbfffbg20/dg14/9ffdfdfffff",
  "fbfffffdfbg12/dfdfffffdffffffffbdg10/bfffffffff9ff5ff9fffff9g17/dg23/9fbfffffffff9fbff",
  "f1ff5fffff7g14/1fbg27/0faffffffdffffbefdffa4ffcfecfdg15/5fdffffff0g11/1ff5fffffff5g12/",
  "8ff4g14/6feff7ffffff9fbg11/bbfdg27/dfdffffffffbfffffbfff9ff9fffffdfdg12/bfbdg13/dfffff",
  "ffffbffffffffeffafffffafffffeffcffeg14/cffefdffffffdfffffdffffdfffefffffffddg11/eg23/9",
  "ff1ff1fffffaffaff9ffffffff6ffffeeg14/eff4ffefa8ffffafff9fbfffffbffffff1g32/6fefffdff5f",
  "d5feg11/efffffe5ffcfedfdg12/effffdeg17/6ff7fffff5fddfeffdg24/6fefffbffbffffffff9ffag11",
  "/7ffffecg14/cff4ff9fb2ffafafffffffff8ff2fffff5g14/cg143/dffff56feff7eg22/dg17/dfffff7f",
  "fffff5feff56g10/dfffff5ffffffcg17/7g11/affff7fffbffcg11/cffffdg15/4f5affcff8g20/bf7fff",
  "ff5ffffffaff2g19/7g120/bff7ffffffffbfffffaffaffffeeffefeg27/2fefff3fffffaffaffffffff7f",
  "efffffffff3ff3g14/6g368/5f5ffffff9ffdff9ffffdffb7fffffdfdg12/bfffff9fb5ff1fffff3fbfff1",
  "ffffffffdfd7ffff7ffffff3fb7g10/bffdffffff"]

/-- Packed bitset 25 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask25 : Nat := sunMask% [
  "g57/eg41/7g140/dg11/effeg41/4ff7fffff5g32/dg146/2g59/bfffffag23/bg149/9fffffbffbfffffb",
  "g35/dffffffffbfffffbg23/dffdg155/eg32/eg11/eg14/7g23/7g146/bg11/bg29/bg23/bg107/dg11/d",
  "ffbg59/dfffffag50/4ff2g20/6ff6g26/dg59/dg32/dg20/dfffff9fffff9g53/9fffff1ffffffff7g14/",
  "1g29/0ffffffffdfffffeg38/0g11/1ff7g20/8ff4g260/dfffff9ffffffffbff9g29/effffffffaffffff",
  "ff9g14/7g38/dg47/eg26/7fffff5g50/9ffag41/2ffag11/8ff2fffff5g14/cg143/dfffff7g59/5fffff",
  "eg23/cg41/dg41/dg191/bfffffbffag38/6fffff3g29/3ff7g392/9ffdff9g38/5ff1fffff3fffff1ffff",
  "ffffdg14/3ff7g20/"]

/-- Packed bitset 26 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask26 : Nat := sunMask% [
  "g11/7g11/dg29/7fffeg25/dg156/dg26/eg26/effcff7fffff5ffff7g11/7g15/dg73/7g17/7g41/dg12/",
  "2g11/bg47/bfffffag52/7g17/dg47/dg11/dg29/dffffffbfffff9fffff9ff9ffbffbg35/dffffffffbff",
  "fffbg23/dffdg158/dffffdg51/7g23/7g145/dg51/bg17/dfffff9fdg108/dffbg37/dfffff7g15/9ffff",
  "fafffffeg44/0ff0g20/0ff0g26/dg59/dg14/dg17/dg26/9fffff9g41/9g17/5g23/1g29/0ffffffffdff",
  "fffeg29/7ffffffff0g11/1ff5g20/8ff4g43/dg117/bg61/dg51/bg41/9g23/dg38/dffffddg20/7g47/7",
  "fffff5fdg48/9ffbg38/9ff3ffbg11/8ff2fffff5g14/cg143/dffff7g60/5ffff7eg16/7ffffffcg41/dg",
  "41/dg22/7g35/7g138/bffafffffeg32/2fffffbg29/3ff3g398/bffffffff7g26/9ff5ff1fffff3fffff5",
  "ffffffffdg14/3ff7g20/"]

/-- Packed bitset 27 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask27 : Nat := sunMask% [
  "ffffffffag11/bfffffafffffeg18/7ffffaeg28/eg12/7g10/ag129/dg11/cffeg10/eeg28/e6ff7fefff",
  "5fffffcffeffffffff7g14/dg10/eg57/bfffffffafffffafff7fffff7fbg35/ag15/2g13/bfffffbg33/7",
  "fffffbfffffeg23/3g31/ag17/bg35/bg23/eg348/7ffffffff7g14/7g28/eg11/ag11/eg23/bfffffag23",
  "/eg23/ag15/1g23/dg17/bffffffff3ffbfbfffffffffdfbffffff1ff7g65/dg29/bg11/dffbg44/bg11/9",
  "ffdfffffafffffeffdffdg38/4ff2g20/2ff6g26/9g41/bg11/bfffffdg65/9g17/dg25/bg15/5ffffffff",
  "7g14/1fbg27/0feffffffdfffffeffffe6ffcfecg17/7ffffffff0g11/5ff7g20/8ff4g40/bbg40/bg12/b",
  "g56/effag14/cffeg14/effeg14/dffffffffeg20/eg23/9fffff1g11/9ffffffff6ffffeg15/eff6ffffa",
  "affffefff9fffffffbffffff1g44/5feg11/efffffe7ffcfedg14/eg23/7ff7fffff5g38/bg11/dffeg11/",
  "7ffffecg22/b3ffafafffffffffcff2fffffdg14/cg143/dg65/5fffff6g23/eg29/eg11/cg11/cg20/6ff",
  "ffffffcg35/eff6g140/bg17/affaffffeeffefeg27/6fefffbfffffeffaffffffff7fefffffffff3ff7g3",
  "98/9ffffffff7fffffdg23/7ff1fffff3fffff5ffffffffdff7g11/3ff7g20/"]

/-- Packed bitset 28 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask28 : Nat := sunMask% [
  "g11/7g11/dg29/7g17/7g11/dg156/dg26/cg29/dff7fffff5g32/dg73/7fffff7g11/7g41/dg12/2g11/b",
  "g47/bfffffag23/3g28/7g17/dg47/dg11/dg303/dg47/7g13/dfffffffff7g145/5fffff7g45/bf7g15/d",
  "fffff9f5fffff5g29/7g60/bg11/9ffbg23/bg19/7g21/afffffcg29/9g14/0ff0g20/0ff0g26/9g59/dg1",
  "4/dfdfffffdfffffffffdg92/5g23/1g29/0g14/efffff4g23/7ffffffff0g11/1ff5g20/8ff4g26/9g14/",
  "bfdg57/dfdg12/bffdg41/afffffeg32/dg14/efffffffdg12/eg50/7g23/7fffff9g23/9g38/dffffddg2",
  "0/7g44/7ff7fffffdfdfffffdg30/bg56/3ffag11/8ff2fffffdg14/cg143/dffff5g60/7ffff7eg10/dff",
  "fff5ffffffcg41/dg32/7f7fffdffdg22/7g35/7g138/bg41/2fffffbfffffag23/3g401/bffffffff7g20",
  "/bffffffff5ff1fffff3fffff5ffffffffdg14/3ff7g20/"]

/-- Packed bitset 29 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask29 : Nat := sunMask% [
  "g11/7g11/dg27/bf5fffbg13/5fffbfffffffdfffffdfffffffffeg11/bfffffeg122/dffffdg42/dffffd",
  "ffffff7fffff5ffffdffffff7fffff5ffffdffffffdg16/dg53/dfffff5fffff7g11/7g41/5g12/2fffffb",
  "fffffbg23/efffffbg17/3fffffafffff7fffff3g11/3g143/bfffff8ff9ff9ff9ffaffafffff8g17/dfdf",
  "ffffffffdffffffff9ffffdag11/9ffdfdffffffcffcg25/7ffffff3fffff9ffffdg24/9ffff7bffff78ff",
  "fff9ffffdg41/dg24/cffffdfffdg20/dffff5fff5f7g12/5ff7ffffffffdffdfdffffff6ff7g19/7g11/7",
  "g35/dfffff5g35/dg23/5g186/9g11/9ffbg20/9ffbg13/dg18/9ff9fffffafffffcg26/9ff9g14/0ff0ff",
  "dg17/0ff0g26/1ffdff1g38/9fdffffff3fffff5ffffd3ffbff5ffdfd9ff9fdfffffffffdg25/53ff1f79f",
  "fffffffbfdg24/bfffff9g16/55ff5g20/1ff3g13/5g12/0ff4fffffdg35/5ffffffff0g11/1ff5ff5g17/",
  "8ff4g11/5fffff6ffffffff9ff9g11/bfdg18/dffdg32/dff9fdg12/9ffdg25/7ffffff7ffbfffffafffff",
  "ag14/dffffddffbfdffffff5g14/eff5ffff5fffbffffffff6g14/3fffffff7fffffffff1fffff9g11/7g2",
  "3/7f7fff1f7g11/7fffffffff9f7fffdf7g27/7f7dffffddg11/dffffffff5g25/dg18/7ff7ff5ffdffdff",
  "dfdg21/7g20/9ffbg29/dffffffff9ff3ff9g11/8ff2ffdffdfffff8ffffffffcg23/bfffffbffbfffffff",
  "feffffffffbg68/affag11/bffffffffdffff5g36/cg10/dg12/dffffdeg16/5g23/7ffffff9fffffbff3f",
  "fffffffdg35/bff5f79g20/bf7g27/1f7fff7f79fffffbff8g11/efffff9g14/cffdg11/9ff8g17/dffffd",
  "dffcffffffff9ff9g11/bfffffeffffffffeff3ffffffffbffafffffag32/2fffffbfffffaffaffffffff3",
  "ffaffffffff3ff3g17/6g247/56ffff77fffffcffffdg18/efffffdffffdg42/5g16/5fffff7g18/bffeff",
  "fff7g14/dffdffbfffff9ff5ff9fffffbfffffdfffffdffdffbffcffffffffbff7g11/dfffffeff"]

/-- Packed bitset 30 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask30 : Nat := sunMask% [
  "g11/7g11/dg27/bf5g21/bfffffffdg15/eg313/5fffff7g11/7g41/dg12/2g11/bg47/bfffffag173/9ff",
  "fff9ff9ffaffafffff8g29/dffffffffbffffdag23/cg161/dffffdfffdg20/dffffdg18/5ff7g20/7ff7g",
  "332/dg40/dg21/9fffffafffffcg44/0ff0g20/0ff0g26/dg44/9fdg12/dffffffffbfffffdg17/dg26/bf",
  "ffff9g41/9g17/5ff5g20/1ff3g26/0g53/0g11/1g23/8g29/9g14/bfdg57/dfdg12/9ffdg25/7g15/bfff",
  "ffbg20/dffbfdffffffdg22/dg161/dg21/5g25/dg21/7fffffdg50/9ffbg38/9ff3ff9g11/8ff2fffffdg",
  "14/cg148/7g60/dg71/dg41/dg58/7g138/bffafffffag32/2fffffbfffffbffbg20/3ff3g265/5eg11/cg",
  "29/dffffdg65/7g18/bffefffff7g20/bfffff9ff5ff9fffffbfffffdffffffffdg14/bff7g20/"]

/-- Packed bitset 31 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask31 : Nat := sunMask% [
  "g11/7g11/dg27/bf5fffbg13/5fffbfffffffdg15/eg11/bg181/dg17/dg41/dg65/7g11/7g41/dg12/6g1",
  "1/bg47/bfffffag23/3g149/8g11/affafffff8g38/9fffffag23/cg28/7g12/9ffffdg24/9ffff7ffffff",
  "8fffff9ffffdg41/dg24/effffffffdg20/dffff5fff7f7g12/5ff7g11/dffffffff6ff7g19/7g53/5g59/",
  "dg239/dg27/efffffcg26/9ffbg14/0ff0g20/0ff0g26/dg44/9fdg12/dffffdfffbfffffffdfff9g37/53",
  "ffff7fffffffffbfdg30/dg16/55ff5g20/1ff3g13/dg12/0g53/0g11/1g23/8g29/9g14/bfdg57/9g14/9",
  "ffdg25/7g15/bfffffbg20/dffbfdffffffdg22/dfffbg23/bg133/dg12/dffffffff5g25/dg18/7ff7fff",
  "ffdfffffdg86/9ff3g14/8ffffffffdfffff8ffffffffcg148/7g120/bg11/dg41/9g58/7bg20/efffff9g",
  "32/8g22/dfffcffffffff9ff9g11/bg26/bg41/2g11/bg23/3g269/eg11/cg29/dffffdg59/dfffff7g21/",
  "efffff7g29/7g29/cg11/7g11/dffffffff"]

/-- Packed bitset 32 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask32 : Nat := sunMask% [
  "g23/dg27/bf5fffbg13/7fffbfffffffdg15/eg307/dg11/7g11/7g41/5g12/2g11/bg23/eg23/bfffffag",
  "23/3g143/bfffff8g11/affafffff8g17/dfdfffffffffdffffffffbffffdag14/dfdffffffcffcg167/dg",
  "20/dffff5g18/5ff7g11/dfdfffffffff7g19/7g300/9g11/bffbg23/bg13/dg27/efffffcg29/9g14/0ff",
  "0g20/0ff0g26/dg44/9fdg12/dffffdfffbfffffffdfff9fdg102/5ff5g20/1ff3g26/0g44/5ffffffff0g",
  "11/1ff5g20/8ff4g11/5g14/9g14/bfdg21/dg35/9g14/9ffdg25/7g15/afffffag14/dffffddffbfdffff",
  "ffdg14/efffffffdfffbffffffffeg14/7fffffff7g27/7g23/7f7fff9f7g21/9f7fffff7g30/dffffddg2",
  "0/5g25/dg18/7ff7fffffdfffffdfdg21/7g53/dg11/3g14/8ffffffffdfffff8ffffffffcg143/dffff5g",
  "36/cg10/dg17/dg17/5g30/dfffffbg11/dg38/5f79g22/7g29/7fffff7g126/eg11/bg41/2fffffbfffff",
  "ag23/3g404/efffff7g29/5g29/cg11/7g11/dffffffff"]

/-- Packed bitset 33 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask33 : Nat := sunMask% [
  "g23/dg27/bfffffbg13/5fffbfffffffdg15/eg11/bfffffeg289/dg11/7g11/7g41/5g12/6g35/efffffb",
  "g17/3fffffafffff7fffff3g11/7g143/bfffffcffdffffffffaffafffff8g17/dfdg18/9fffffag11/bg1",
  "1/cg28/7g12/9ffffdg24/9g11/cfffff9ffffdg41/dg33/dg20/dg23/7ff7ffffffffdffdffffffff7ff7",
  "g19/7g47/dg65/dg201/bg20/dg16/dg27/efffffcg29/bg14/0ff4g20/4ff6g26/5ffdg41/9ffffffff7f",
  "ffff5fffff7ffbff5fffffdff9g80/bg23/5ff7g20/5ff7g26/4g53/4g11/1fffff5g17/cg44/bfdg21/dg",
  "32/dff9g14/dffdg25/7g15/afffffag19/dfffbffffffffdg14/eff5ffffdfffbffffffffeg14/3ffffff",
  "f7g27/7g23/7fffffbf7g11/7fffffffffdfffffdg29/7fffffffdg12/dffffffff5g44/7ff7ff5ffdffdf",
  "fdg23/7g65/3g14/8fffffdffdfffff8ffffffffcg41/eg77/eg14/bg50/eg70/7ffffffbg17/dg38/7f7d",
  "g52/7fff7f7bffffffffcg11/efffff9g14/effdg14/cg17/dfffffdffcffffffffdffdg11/bg14/eg11/b",
  "g41/6g11/ag11/3g11/7g269/eg11/cffffdg18/efffffdg47/5g16/5fffff7g21/efffff7g29/7g29/cg1",
  "1/7g11/dfffffeff"]

/-- Packed bitset 34 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask34 : Nat := sunMask% [
  "9ff7ffc6e7ffffffff1fb7fff6a3ffb77fffffffffbfafffaf36ffffaaffcfafff36afff373bff9fffffff",
  "efffffffffbfffff66f2ffff66ffffffff9ff1ff5fe4ffffffffcfecffffecff9bfcg14/a3f7ffff63ff57",
  "ffff176fff13f1fff7f7ffbfe8ffffffffa3efff87f6ffff6fffffffffdff7fff7f6fefffffffff6feffec",
  "ffc7e4g11/dg10/e6ff4fefff57ffffcffcfff7ffff7ffcfeffffffd7fdff6ffefeffeefe5ff5fffffff57",
  "6g22/b33ff6fffffffaeffcb33ff7ff2ff6f62fff7eaff6323fffffffffbf6fffffffff3ffff4b2fff4ffe",
  "ffc7f7fffffffff6g11/3fbfffffbfffef7fffffffffag17/7f7fff3f3fffafffffbfffff7g11/2fffff3f",
  "ffffff7g12/3f7ffe6f7fffffff2f2fcf3b3g15/bfbfcfffffff323f6f73fffffaffdfffffff3f3f5ffeaf",
  "cg15/3g134/dffdfdg12/8feeffffecff9f7ff5ffffff8fedfceffef7fffef6cfefffff7ff41ff5ff9ffff",
  "dg12/0feffd6ff6f6fff4f45f75f4g25/7fdg14/dffffff7fff7fffffff77fffffffffd7f7ffffffff5f7d",
  "f5fffffffff7f77ff7f7ff75f55f7ff5ffffffcg11/56fffff7g22/e7fffff7fffff6ffff56fffffeg22/c",
  "ffffff6fffffeg13/5f55ff5f5ffffff33b5fdffffff933fffffffffdffdfdbbbffff3f3f7ffbfffffffff",
  "9bbdffd3f1f51f7df5fffffff3fff7b3fff7ff77f77f7df7ffffffdffff5g13/3fbff9b7ff5ffffff9bfff",
  "dfffffff77ffff77fff9f7ff59b7bfff3fbf79ffbf7ffffff9bfbfdffffffff7ff5fffff5fff5fdfffdfcf",
  "fffff8ff0fcfffcffaff6g23/afeffffff1ffffd0ff0ffdffffdfffcfdffffff2ff0ff1ffffefff4fffff5",
  "fcdff7fdd7f5ffffffff9ff1fdf3g22/bff7g14/dffffdfbffffd7f7fd9ff9fdfffffff3f5fdd7f3fdfff7",
  "fdfffdfffff5g15/3b3fff3b5ffdf75g16/bffffbbfff77g10/57f5ffb3f7ffbg11/13b3ffdffbffff7fff",
  "5f75fffff7ff46e4ffffffffaaacffffe4ff8f24f5ffffffffaffcf777ffffffff47g10/1f37ff93f5f5g1",
  "2/8fe4fc62f6f6fef4f55f75f4ffffffdffdfdffffff9bbbfdfbf9ffbffdfdffffff9bbdffbbbg11/bffff",
  "fbfff9fb9fffbf9fdg12/bbbdfdfffbfffffffdffffffbff3f7g12/d3f2fffbf2ff83f6ffffffff9bfbfda",
  "3feffffffffd7ffff9ffff4fffeffdffff59ffbffffffff83fff6c7f6f4fff6f4fff7f69ff1ff56f4fefff",
  "fff1ff0fefff6ff83efffffffffaaafffe6f6fff7a2fff6afff9fbffff2b0ff93f1fffffafeg12/42f2fff",
  "ef4fe5ff7fffff7ffcefffcfffffff6f5fff6f5ffc775fcg12/eff7fff7f7fff6ffff777fff6f77ffdff5f",
  "ddffdfdg12/4ff7feff77fe5ef7ffbffbfffef4g15/6f4ffe334g10/a9fefffffffbf3f7f6afffffffff82",
  "ffffd7fdf5ff68ffffffffc3aff582f2f5ffffffdf75f5g11/dffffffeeeffcfabfffabbffeffffffeebff",
  "cg13/eaffffeaffcaebfffbbfffdg12/abaffebffffdg12/dffff5g26/7ff5ffffffcefffffeffffff7ff7",
  "df7ffffeeffeee7ffffffff5dffff5ffffffcfeff4cffff4ffffffdffffdffffffeff7f6ffffffc7fffef7",
  "f8ffc3fff4ffffff9ffdfff3f6f7f3f6f6cfffff9g11/93f9f5g12/a3f3f68ffaf6fffdfdfff5f6g120/9f",
  "ffffc6g10/02ffffffefff836fffffffffaaeg10/3efff466fff966fff8ag10/1f6fffffffff03ffff06ff",
  "fffeffff5f7g21/defcfffbbcffdfecg14/aafffffbffffeeafff9fafffffbdffbbffff9ffdg15/efefffe",
  "eefffeg247/5f5dffdffffffff13f5fdfff5ff9375fdffffff9bfffdbbfffffff7ff57ffff3f7fff17ffff",
  "dbfdfddf7df5ffffff3bf7f557f7f5ff7df5ffffff"]

/-- Packed bitset 35 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask35 : Nat := sunMask% [
  "bff7ffffefffffffffbfbfffffafffbg11/bfafffbfb6ffffaeffffffffbfffff7g13/efffffffffbg146/",
  "7g22/eeffefeeg22/e6ffffefffffffffeffeg38/7g53/bfbfffffafffffafffffffff7fbg21/3g17/7g11",
  "/6g13/bfffffbfffeg11/ag23/bfffffeg11/7g11/2g31/eg17/bg29/efffffbg23/eg348/7ffffffff7g1",
  "4/7g14/7g128/7ff7g23/bfbg15/bfbffffff3ffffbg11/bffffff3ff3g29/7g35/bg44/bffffffffbg14/",
  "bg23/7g14/affefffffeffbg41/6ff6g20/2ff6g23/7g44/bff7g29/7ffbg38/7g52/bg15/7ffffffff7ff",
  "bg11/3fbg15/7g11/6feg11/eeffffe6ffafeeg10/effffff7ffffffffeg11/7ff7fffff7g14/aff6g14/7",
  "g25/bbffffffffbg31/bg12/bg47/bg17/affffffffeffeg11/bffeffeg23/eg20/eg23/bff3ff7g11/bff",
  "ffffff6ffffefffffffffafafffeff6ffffaaffffefffbfffffffbffffff3g32/7g32/7ffeg17/eff7g20/",
  "6ff7fffff7g32/7fffffbffbg23/7ffffbeg10/abg11/3ffffafffffffffeg23/eg215/eg23/eg29/eg11/",
  "effffffffeffeg11/bffffffff6fffff7ffeg20/bg14/aff3g140/bg17/afffffffefffafefffffffffafe",
  "g11/efffefefffffffffeg11/3fefffffffff3g17/7g31/bfffffeg15/ag13/bg21/bg278/7g14/bffffff",
  "ff7ffbg11/bfffffbffffffff7ffffffffbfffff7g23/3ff7g20/"]

/-- Packed bitset 36 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask36 : Nat := sunMask% [
  "g57/bg17/bg35/eg295/dg11/7g11/7g41/dg12/6g11/bg23/ag17/7fffff3fffffag11/7g11/3g46/dfff",
  "3g17/bfdfffffffffbg13/dg11/dfffffdg297/dg47/7ffffffff5ffff5fffffffff7g19/5g270/dffffdg",
  "36/9ffbffffffff9g14/bg19/5fffffdg15/efdfffcg29/bg14/0ff0fffffffdg12/2ff0g26/dg41/bg17/",
  "dg17/9g62/5ffdffdg38/5ff5g20/1g29/4g14/efffff4ffdffdg17/7ffffffff4g11/1ff7fffffdg14/8f",
  "f4g11/4g14/dg14/bfdfff9g17/dg26/9ff9fffff9fdg12/bffdg13/dg11/7g15/afffff2ffdg11/dffbfd",
  "g12/dfffffdffff5fffefffffffdg12/eg14/6fffffff79fffff5g20/7g23/7fffffbffffffff9ffffffff",
  "3fffff9g29/7g14/dg20/5ffdffdfdg15/7g20/6ff7fffffdfddffffdg21/7ffffffffbg32/dg11/9g11/3",
  "g14/8ffffffffdfdg12/cg143/dffff5g29/dffffffdg40/5fffff5ffffffcg29/eg11/cg11/dffffdffff",
  "ff9ffdfffff7fffff7f7cg22/7g12/ag14/dfdg132/cg11/8g11/dg11/ag17/4fffff9fffff8g11/1g11/1",
  "g401/bffffffff7fffffdffffffff9fffffbffffffff7ff5fffff3fffff5g11/dg11/3ff7g11/dffffffff"]

/-- Packed bitset 37 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask37 : Nat := sunMask% [
  "bffffff7efffffffff7ffffff7affff7g10/bfafffbf3fffffag15/777g11/efffffffffbfffff77g16/bf",
  "f7ff7ff7g10/eeffffeeffbffeg14/aff7ffff67fff7g10/77f7fff7g16/a7efffb7g23/7g18/efffe7eg2",
  "3/eg15/effffff7g17/7g28/76g22/b33ffefffffffafffeffffffff2ffeffaffffefffe7b3fffffffffbf",
  "7fffffffff3g17/7f7fffffffff6g13/bfffffbfffef7fffffffffag19/7fffbg17/7g38/7fffff6g11/7f",
  "fffb7g28/37ffff3g26/eg168/bfeeffffeeg14/afeffeeffffffffefeefeffffffffe7ff7g20/2fefff7f",
  "f7ffffffff7f7g129/eg11/76fffff7g29/7fffff7fffffefffffeg29/7g36/bfffffffffbbbg15/bbbg11",
  "/bg10/bbffffbffffbg17/bbg41/3g16/bbg11/77g16/b7ffff3ffffbg38/7fffffffeffffffbff6fffffe",
  "ffaff6g23/effffffffbfffff6ff6g20/2ff6ff3g20/7fffff7g11/7fff3g22/bff7g21/bg10/bg12/3f7f",
  "ff7f7g137/7ffeeeeffffffffbaeefffff6ffbf77g10/effefff7ffffffffe7g12/77fff3g16/afe6ff73f",
  "7g32/bbbffffbg17/bg18/bg16/bg40/bg18/bfefffbfeffabfeffffffffbfffffaffeg14/bffffefffeff",
  "ffffffbg11/abg22/bff7ff7ff7feffffff3ff7fffff7fff3efffffffffabag11/a7fff7efffbffffff3b7",
  "fff3fffffffffeg12/77f7ffffffff7g12/efffefffffffff7fff6f7ffe777feg12/eff7fff7g16/6f77g2",
  "6/7ff7ffffffff7fffffbffffffff7g17/7fff3f7g10/bg12/7fff7bg10/3fffff7g18/bg17/7g23/effff",
  "fbfffafbffeffffffeg19/affffffffeefbg77/7g10/eg12/7fffff7fffffffffef7g21/efeg27/eff7feg",
  "13/7feffeffffeffffffbffffffbf6fff7f7ffefffffbg12/3g16/a3f7ffbg137/bfffffe6g10/32ffffff",
  "efffe76fffffffffaag12/efffeeeffffeffffeag10/bfefffffffff23ffff77g10/7f7g22/efeg10/eeg1",
  "4/aeg16/bfffffffbfffffffffbg278/7g14/bbf7fffff7ffb3f7ffffffffbbffffbbfffffff7fff7g10/7",
  "ffffffbg16/3bf7ff77f7g14/"]

/-- Packed bitset 38 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask38 : Nat := sunMask% [
  "bfffffe7g17/7bffff7g10/bfafffaf3fffffffffefafffffefff373fffbfffffffefffffffffbg13/6fff",
  "ffffffbfffff7ff7g10/eeffffeeffbg17/aff7ffff77fff7ffffffefff37f7ffffffffbffeffffffffag1",
  "3/7g35/eg35/eg16/7g70/bb3g10/aeg11/7ff7ffaffffeafff333fffffffffbf6fffffffff3g17/7g11/6",
  "g13/bfffffbfffff7fffffffffag19/7fffbfbg41/7g18/6fffffffffafeffffb7g15/bg17/73g16/7fff7",
  "g174/bfeeffffeeffbg11/afefffeg11/efeg15/bg17/ag14/6f77f77f7g25/7g35/77g10/7f7ffffffff7",
  "g14/7g10/77f77f7ff7g19/eg47/efffffeg35/eg173/bg22/bfffffbb7ffff3fff7bg25/7ff7fffff7g18",
  "/bffefffffeg38/bfffff2ff6g11/effffffff2ff6g17/7fffffffff7f7ffffffffbffffff3g22/bff7g21",
  "/bg10/bg14/7g11/7g33/3b7ffff77g16/bg21/77f7ffb3g16/3ff7g14/7f77fffffffffeeefffffffffae",
  "efffffeffbg13/eg27/bfffffbbg16/bffeg11/eg26/bg23/bbbffffbg12/bfffffbg27/bg28/7g13/bfef",
  "ffbf6fff3f7g14/ebfefffffffff7g13/efffffff7g12/eg16/7fff7ffbfffff76f7g17/7ffbbg11/aag12",
  "/7fff6afffbfbffff2b7ffbbg29/ef7ff7ff7ffffffffeeg17/6f7fff777g14/eff7fffffffff6g10/6f77",
  "g34/77ffffffffbffffffff7g15/7fffffbf7g23/7fff7g10/b3fffff7ffffff7g29/7g155/7ff7ffffffe",
  "efffffeffffff7ff7ff7g11/7ffffffff7g61/7fffffffff7ffffffbffffffff6fffff7f7efffffbg12/7f",
  "ff7g12/ag20/7g128/e6g10/baffffffeffff77g27/ef6ffffeffffaag10/3f6fffffffff2g12/effff7f7",
  "g22/efffffbfeg20/aag16/bfafffffbfffbbffffbg24/eeeg267/bfffffff7fff3f7fffffffffbfffffbf",
  "ffffff7fff7g17/bfffffffff7fffffffff7g13/7ffffff"]

/-- Packed bitset 39 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask39 : Nat := sunMask% [
  "3ffffdcffffdffffff8ffffdg11/7ffffffbfffff9g11/cfffff5ffff53fffff9ffffdfffffffffeffaffe",
  "g11/efffffeff3fffff5ff6ffffffffeffffffffcff9ffdg14/9ff5fffff7ff5fffff9fffffbff7fffffff",
  "fbffcfffffeffaff6g31/eg11/eg47/eg23/eg17/eg36/bffff7g11/eg11/7ffffff7ffff63g11/7g11/3f",
  "fff6g11/6g12/4ff6ffffffff9ffdfffff5fffff5ffffffff8fffff9ff5ffffffff5fffff1fffff0ff4ff5",
  "ffdff1ffdffcffcff1ff7g11/5ffffffff3fffff7ff6ffffffff9ffeffffffffbg11/9g23/dffffffffeff",
  "dffffffffefffffeg26/bfffffcg11/affefefffcffdffdffffffffdffdfdg18/9ffffcaffeffbfffff9ff",
  "cfdffffffcffcfeg18/7ffff7g12/9ffffffffdff9ff5f5g12/9ffdffffffffcfffff9ffffcffffff9ffff",
  "dffffffcffffcg15/5f4fffdf7ffffffdff5g17/dg14/dfffffdg23/5ff7ffffffff5ffdfddffdfdfff7f7",
  "fffffffff5f5fff5f7fffffffff6fdg15/cg19/dfffffffff7g13/5fffcfffffff7fffdfdfffefdfff4f5f",
  "ffffffffcfdg173/cg18/9ffffcbffeffffffff9ffffffffefcdffefcfffffffffefcfffeg20/8ffcfefff",
  "cffdff5g32/1fffff2ff6ff7ffffffffcfeffffff2ff4g13/eg12/5ff5ffffffff9ffdffffffffdg20/5ff",
  "ffffff7fffff5fffff3ff5ff5fffff9ffdg11/7g11/7fffffdg23/dffffffffdffdg14/bg23/5ff5ff7g11",
  "/dfffff1ff7g26/4ff4g17/4ff9ff5g26/4g11/1ff5ff1ffdffffffffcffcff8ff4g11/4fffff4g20/9fff",
  "fdfffdg14/9ffdfffffdffffffffdg10/ddffdffdffdfdg12/9ffdg13/dffffff7ffff5g15/efffff6ffdf",
  "f7ffffffffdffffdg12/5g14/eff5ffff5ffffffcffefd6ffff6fffffffff6f5fff6f77fffff5ff5feg15/",
  "7ff9ff5g17/7fffff7f7ffffff1ffff61ff7ff9ffdf71ffff6cffdg17/7fffff7ff7ffffddffffdffffffd",
  "ffdfffff5ffdff5fdg15/5fffff7g14/7ff7ff5ffdffdffdfdg21/7ffffffffbfffffeff4g11/effffffff",
  "bff5g11/dg11/7g14/8fffffdffdfffffcffcfffffcg20/dg20/eg23/bg17/eg11/affeffbg11/effeffaf",
  "fefeg23/dg29/5ffffffcg28/cg12/dffff5cffffedffffdg11/6fffff7bffffdg12/cffffcffffffdffff",
  "5ffffff9ffdfddff5fffff7f7cfffff9g16/7fffffffffefeg15/5f4fff4g11/4g11/efffff5fffff5g11/",
  "dg41/cfffffefffff4g11/5fffffcffffffffeg11/ag23/eg17/6fffffbfffffafffff7fffff3g11/3g269",
  "/6ffefeffffffcffdfcfffefffff7ffffffffeffffedg10/7g12/dff5ff5ffdf5g12/5ff4f4g15/5f7g21/",
  "efffff6fffff5g17/dfffff7g29/cfffffcfffff6g11/cffffffff"]

/-- Packed bitset 40 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask40 : Nat := sunMask% [
  "g111/effffffffbfffff5g41/bg11/5fffff9fffffbg11/bg11/bg202/7g11/7g54/4g11/9g23/8g17/5ff",
  "fff1fffff8fffffdfffff3g11/1g268/7g12/9g29/9g11/cg10/dg41/dg33/dg20/dg23/dff7ffffffffdf",
  "fdfdfffffffff7g19/7g312/bg23/dg16/dg27/cfffffcg44/2ff6g20/2ff4g26/dg44/dg14/dg11/dffff",
  "f9ffdg80/bg23/5ff5g20/1ff7g26/4g53/4g11/1ff5ffdffdg14/8ff4g11/4fffff7g25/dfffdg14/9ffd",
  "g32/dffdfdg12/bffdg25/5g15/efffff6g14/dffffdg12/5g14/efffffff5g12/6g14/6f7fffff7g27/7g",
  "23/7g23/7fffffdf7fffff7g27/7ffffffffdg11/dffdfffff5g23/5g20/7ff7ffdffdffdffdfdg21/7g53",
  "/dg11/7g14/8fffffdffdfffffcffffffffcg148/dg36/cg28/dg12/dffff5g30/bg17/dffffdg18/9ffdf",
  "ffff5fffff7f7dg22/7g27/dfffff7g23/efffffdg17/dg41/cg38/eg11/ag23/eg17/6fffffbfffffag11",
  "/3g11/3g404/efffff7g29/7g29/cg11/6g11/cffffffff"]

/-- Packed bitset 41 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask41 : Nat := sunMask% [
  "g71/dg27/eg11/efffffeffbg47/bg17/bfffffbg11/bg214/7g53/7g12/7ff7g11/dfffff5g14/afffffb",
  "ffdg14/bfffff2ff4ff7ffdff3ffdffffffff7ff7g11/5ffffffff3fffff7g11/bg23/bg77/bg17/bfffff",
  "fffcg17/dfdg18/bfffffag11/bffdfdffffffeffcg20/7ffff7g12/bg29/bg11/efffffbffffdg41/5g33",
  "/dg44/7ff7g11/dfdfffffffff7g19/7g47/dg23/dg17/dg11/dg11/dg227/dg11/dg33/cg38/bfffff2ff",
  "6g20/6ff6g26/7ffdg41/dffffffff7g11/3fffff7fffffbffdg80/bg26/7g23/7g26/7ff7g50/6g11/3ff",
  "5ffbg17/eff6g11/4fffffeg25/dg18/bffdg35/dg17/dg20/7ffff5g21/6g19/dg27/eff7ffffdg12/6g1",
  "4/6f5fffff7g27/7g29/7f7g15/7fffffdfffffff7g30/7g26/5g23/5g20/7fffff7ffdfffffdfdg21/7g5",
  "3/dg11/7g14/affffffffdfffffcffffffffeg119/effeg25/dg36/eg28/dg17/5g23/7ffffffbg22/dg18",
  "/bffdfdfffffffff7f7g51/5f7g15/dg17/dg17/dg41/cg11/dg38/bg23/eg17/6g23/3g281/7g16/dg54/",
  "7ffffdg12/7ffffdg45/7g29/7g29/cg23/cffffffff"]

/-- Packed bitset 42 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask42 : Nat := sunMask% [
  "bg41/bfffffbg11/eg11/3fffffbg17/bg23/bfffff7ff7g17/dffbffdg14/bff5fffff7ff7g11/bff7fff",
  "fffffbffdffffffffag94/eg41/eg53/eg11/7g11/eg29/7g11/eg12/7ff7g17/dfffff5ffffffffafffff",
  "fff5ffffffff7fffffbfffff2ff4fffffdfffffdffffffff3ff7g11/5ffffffffbffffffff7ffffffffbg2",
  "3/bg215/bffffffffdffbff5fdg12/bg11/eg10/cffffffbg32/5f4fffdf7g27/dg47/7ffffffff7ffdfdf",
  "ffffffff7f7fffffffff5f5g107/7g185/dg18/bffffdbg11/bg28/dg24/bffdfffffcg38/bfffff2ff6g1",
  "1/cffffffff2ff4g26/7ff5ffffffffbffdg29/7g20/bffdffffffffbffdg11/7g11/7g41/dg14/bg26/5g",
  "20/bff7g29/dg17/dffbffdg38/bffdffbffdg14/bffeg11/cfffffdg20/bffffdfffdg14/bffdfffffdg2",
  "3/dfffffdfdg12/bffdg13/dg11/5g21/6fffff7g13/dg12/7g14/efffffff5g12/6ffff6g11/5g12/7ff5",
  "g17/7ffbg26/7ffffffffbffffffff7ffbffdf7fffff6g21/7g19/dg15/5fffff5fdg15/5g20/7ffffffff",
  "dfffffdfdg21/7g17/5g20/bff5g11/dg11/7g14/affffffffdfffffcffffffffeg20/dg44/bg29/afffff",
  "bg17/affffeg23/dg29/dffffffeg58/dg18/bffffdg17/dg11/dffffffbffdfffff5fffff7f7ffffffbg1",
  "6/7g27/dfdfffdg11/5g17/5fffffdg11/dg41/cg11/7g11/5g26/bg41/6g23/3g422/6fffff5g17/dffff",
  "f7g29/cg23/cffffffff"]

/-- Packed bitset 43 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask43 : Nat := sunMask% [
  "3g41/bfffffbg11/eg11/3fffffbg17/eg23/bfffff7g41/bg23/bg11/bg11/eg118/eg17/eg65/7g36/7g",
  "16/eg12/7ff7g11/dg11/7ffffffffafffffbff5ffffffff7fffffbfffff2ff4ff7ffdffffffffefffff7f",
  "f7g11/5ffffffff3ffffffff7ffffffffbg23/bg32/eg17/eg26/bg17/bffffffffeg17/dg20/bfffffaff",
  "fffbfffffbffefdffffffeffcfeg36/bg14/7g14/bg17/bffffcg23/cg15/5f4fffdg11/5g62/7ff7g13/d",
  "fffdfdfff7f7fffffffff5f5g15/7fdg15/eg29/7g13/dfffcfffffff7fffffdfffefdfffffdfffffffffc",
  "fdg192/bffffcfffeg23/efcfffffffffefcfffeg20/bffffffffeg38/bfffff2ff6g20/6ff6g26/7ff5ff",
  "ffffffbffdg29/7g20/3ff7ffffffffbg14/7g68/bg26/7g23/7g92/bffdffbffdg11/cfffffeg11/cffff",
  "fcg25/dg18/bffdg25/dfffdfffffdg17/dg13/dffffff7ffff5g21/7fffff7g41/eff7ffff5ffffffeffe",
  "fd6ffff6fffffffff6fffffeff7fffff7g20/7g29/7ffffffffbffffe3ff7ffbffff73ffff6eg29/7g10/d",
  "g15/7fffff7g17/5g20/7fffff7ffdfffffffdg21/7g17/5g23/7g11/dg11/7g14/affffffffdfffffeffe",
  "fffffeg20/dg44/bg17/eg11/afffffbg11/efffffeffffeg23/dg36/eg47/effffeg17/6ffffffbg22/dg",
  "18/bffdfffff5fffff7f7g23/7g27/dfdfffdg11/7g17/7g17/dg53/dg11/5g26/bg41/6g17/7fffff3g42",
  "2/7fffff7g17/dfffff7g29/efffffdg17/cffffffff"]

/-- Packed bitset 44 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask44 : Nat := sunMask% [
  "cfececffecccdfffddfffffffaafe88baf8c8aa8ef9aa88abbbfbb8aaafa8ba88f8aaacecab8988fa8f8cf",
  "a88a8aa8888fa8998aa88affffff9bbf99cfececffffff9bbf9903f20fffaff0232f1007206fffffff23a6",
  "2f0b26f2f3600f8ba88d4330148f20f00f20004764f403f2022b2f22ffffff133f93dffdfdffffffdfffdd",
  "82f200faaf22fffffff3286f8aa888ffffff9333ff93311fcaa89cc67c44ff20f0g12/82a008822804ffff",
  "ff93bf11efefee66ff6effffff66ff66feefee666f66666f6fffffff666f6667fff6ffffffeeefee7f7ff7",
  "6f6ff6ef6f66666f6666ef66g13/77f77ffeeee6fe666bfbfbffff2f6ffafae2fff262f23efbffaeeg12/2",
  "ff23fbfbfbfffb226ff32f6afaaaf2f6326ffffff6f2226ffffff3f3f37dfececffe6759fbfbd1ff335ffa",
  "f2f9faf261fa06f9facafbfaeae1fa2f61fa02fbfa8ecffb1f71ff0f41ff0f41fa0245fff641fa02ffffff",
  "f9fffbddffdfddffddddfffddbfffbbfffff9dfffdf9ff9ff9ff999bfffbbffffffbffbbffffbbfffffff9",
  "ff9f9fff9ffdff9999ff9999ff999ffffff9fff99ffffff666676bbbffb22f222f2ff26aabfaa22226faaa",
  "aaa222622222af266666ffabeae733333ef22f22f6a2226223267e666223222ffffff333f33cfeffc4664f",
  "69bbff90afff0f2aff0ffffff0222ff8aa8f83626ff1333ff0222ffceecfcf231f00f60f40f20f00222f02",
  "2a2f24221f0ffffff333ff9cffffdceffdd9bffdd02ff51f2ff7126ff7302ffff8afff9f7ff7f02fff303f",
  "f5f8effdf62ff730ffff98fffd90aff51ffff55f2ff73ffffff33fff3cfececdffddd9bbfd98afac8fafff",
  "88aefd98aa8ff9afcc8baaeeaceeefe8aa8cf8eaafccab8c8afaafa8fa8d89aa8d8ffffff8aa8ccffffffb",
  "bbffbfffdfd5f75559bff9913f311f3bf31dfffdd133fffdffdddffffff5777f7ffffff9bb99ddbb9d93ff",
  "3f31f3f1977755513bf15133111ffffff3b3ff1cffcfc4ff7449bff9993f311f2ff6013ff310ff06ffafa8",
  "822f6f222f2f232f00f8af8fe42f0000ff8f0fff40002ff002ff00006f400ffffff13ff91cffced4ff44f9",
  "bfffd46f644f2ff208aff8806f0ff8af88822f62226fff2ffffff8af8fcf2f0800ff4ff0ff00402f80002f",
  "00246f444ffffff1fff11cfefec466f44dfffddf2ff40feffec023f00023f6fffffff222f62023ff2062f0",
  "f8faf8c423f000f2ff00f2f00022f4202ff40faaf88fffffff33f11fffdfddffdff9bbfb9dffffdf3ff313",
  "3bf351bb17f9bb9b933f73353b3f353b13f9bbbbd7bb1311fb1f1ffffff13b13113b13ff3b131ffffff33b",
  "f3bcffcedceeccdffffff03f20ff3aff1022f0103306f8ba88932262f0326f7faa88f8aa88d42f0010ff0f",
  "1ff20f10a204122a009g12/1fff11cffffcc6ffdc9bff99f2ff98f2ff388aff18a6ff7ffafff8f7ff7fa3f",
  "ffa92ff1f8aff9fc2fff8dffffd8fff1882ff1882ff1882fffcffffffb3ff3bcfefefcfefccffffddcfffc",
  "cffefecefefcccfffefefefeeefeffeffffffffefcfcfefccffffcdcfeffccfefcccfefdcffffffdfffddf",
  "fffffdfffddffffff4f6446fffffff2f210f6ff64022f80ffffff8aaf882226668aaaff02200faabaae533",
  "1110f2ff01f31914220400fa000072400ffffff13ff11dffdffffffff9fffbg11/7f933f9fd339g14/93b3",
  "ff93319f9bb99fd3311fffffff9fb11f93311fbbbf1ff3311fffffffb33f3ffffffff6e6459fbf9902f220",
  "f3bf31222f6002326f8aaa88aaaeaa022aff13331ffaaa8ceabaaa0f22f01fff118a2300ffffff022205ff",
  "fffff33f3fcfefeef66f469bbf9bc6fff2f2af22822f02c66f6f9fff8effffff822ff2822f2f8aaf8ec23f",
  "12af2fffcf2f02f22f02ffaf4ad3fff3ffffff937f53ffffffeef4449bbf9ffffffff2af208f2f04c6217f",
  "8af88fa327229f22f282f80f8aa8bce23000ff20f0af222a822f0082af0082f000ffffff937f51g120/cff",
  "efc4666449bbfff8afa8af2afa1476f6453337fffffff3737332622ff02228f8eea8ccaba8a8faaf80f23f",
  "0ffffff02af00622322fffffff77f55efeeefcfecdfffbf998ffec8ffffa88faf888fafef9fa888afafaa8",
  "feafbafaeafcfeccccfb8f98fb8f89fa9888faf8c8fb888afaaaag12/cfffec56ff6d9bffb946ff6cfeff7",
  "c46ff6c02ff6f8affa822ff3a02fffa02ff2fcaffae42ff281ffff84fff6c8affa802ff2813ff39ffffff1",
  "3ff39fffcef4e654fffffff2afaaffaaf2f0a2f2f0a206f8fa8bf2a662f0af6ff8a200ffab88f4b31ff2f2",
  "0ff0ff00f6e666f0fa00f4f6c4fffffff9b3f1fdffdfd57f5559bffd99bf711f3fff113ff9933f17f9bf99",
  "933f73313fffb17f1ff9bf99d5bf1131ff1f9ffffff33ff7313f11117f111fffffff3ff33"]

/-- Packed bitset 45 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask45 : Nat := sunMask% [
  "cfececffecccdfffddfffffffaafa88aaf888aa8ef8aa888bbbfbb8aaafa8aa88f8aa88ccab8888fa8f88f",
  "a8888aa8888fa8898aa888ffffff9bbf99cfececffffff9bbf9903f20fffaff0032f0003206fffffff2326",
  "2f0322f2f3200f8ba88d4330000f20f00f20004764f403f000232f22ffffff133f11dffdfdffffffdfffdd",
  "82f200f2af20fffffff2206f8aa888ffffff9333ff93311f8aa88cc67444ff20f0g12/82a000822000ffff",
  "ff933f11efefee66ff66ffffff66ff66feefee666f66666f6fffffff666f6666fff6ffffffeeefee777ff7",
  "6f6ff66f6f66666f6666ef66g13/77f77ffeeee6f6666bfbfbffff2f6ffaf262fff262f226faffaaeg12/2",
  "ff22fbfbbbfff3226ff22f6afaaaf2f2226ffffff2f2226ffffff3f3f37dfececffe4649fbfbd1ff335ffa",
  "f2f1faf241fa06f9fa8afbfaeae1fa2f61fa02f9fa8acffb1f51ff0f41ff0f41fa0245fff641fa02ffffff",
  "f9fbfbddffdfddffddddfffddbffbbbffffb9dfffdd9ff9ff9ff999bfffbbffffffbffbbfbffbbfffffff9",
  "ff9f9fff9ff9ff9999ff9999ff999ffffff9fff99ffffff666666bbbffb22f222f2ff22aaafaa22226faaa",
  "aaa2226222222f266666ffaaaae7333332f22f22f222222222266e666222222ffffff333f33cfeffc4664f",
  "49bbff902fff0f2aff0ffffff0220ff8aa8f82226ff1333ff0220ffceecfcf230f00f20f00f20f00220f02",
  "2a2f20220f0ffffff133ff1cffffdceffdd9bffd902ff51f2ff7122ff7302ff7f8affd9f2ff7f02fff302f",
  "f5f8affdd62ff730ffff18fffd902ff51ffff51f2ff73ffffff33fff3cfececdffddd9bbfd98afac8fafff",
  "88aafc88aa8ef8af8c8aaaeeaceeefe8aa8cf8aa8fccab8c8afaafa8fa8c88aa8c8ffffff8aa8c8ffffffb",
  "bbffbdffdfd5775559bbf9913f311f3bf31dfffdd133fffdffdddffffff5777f7ffffff9bb99ddbb9993ff",
  "3f31f3f1157755513bf11133111ffffff133ff1cffcfc4ff4449bff9913f311f2ff2013ff110ff06ffaf88",
  "822f6f222f2f202f00f8af8fc42f0000ff0f0fff00002ff000ff00002f000ffffff13ff11cffcec4ff44f9",
  "bfff946f644f2ff208aff8802f0ff8af88822f62202fff2ffffff8af8fcf2f0000ff0ff0ff00002f00002f",
  "00046f444ffffff1fff11cfefec466f44dfffddf2ff00feffec022f00022f6fffffff222f22022ff2022f0",
  "f8faf8c423f000f2ff00f2f00022f0002ff00faaf88fffffff33f11fffdfddffdff9bbfb9dffffdf3ff311",
  "3bf3113b17f9bb9b933f73313b3f313b13f9bb9bd53b1311fb1f1ffffff13b13113b13ff3b131ffffff33b",
  "f33cfecedceeccdffffff02f20ff2aff1022f0102206f8aa88922262f0222f3faa88f8aa88d42f0010ff0f",
  "1ff20f102200102a001g12/1fff11cffffcc6ff5c9bff99f2ff18f2ff3882ff1882ff7ffafff8f7ff7fa2f",
  "ffa82ff1f8aff9fc2fff8dffffd8fff1882ff1882ff1882fff8ffffffb3ff3bcfefefcfefccdfffddcfffc",
  "cffefeccfefcccfefefefefeeefefeeffffffffefcfcfefccffffcdcfeffccfefcccfefccffffffdfffddf",
  "fffffdfffddffffff4f6444fffffff2f200f6ef64022f00ffffff8aaf882226228aaaff02200faaaaae533",
  "1110f2ff01f31110220000fa000022000ffffff13ff11dffdffffffff9bff9ffffffff7ff7f933f1f9331g",
  "14/9333ff93311f9bb99fd3311fffffff9f311f93311f93bf1ff3311fffffffb33f3ffffffff666449fbf9",
  "902f200f3bf31022f0002226f8aaa88aaaeaa0222ff13331ffaaa8ceabaaa0f22f01fff11022200ffffff0",
  "22201fffffff33f3fcfefeef66f469bbf9b82fff2f2af22822f02c66f6f8fff8affffff822ff2822f0f8aa",
  "f8ec23f028f2fff8f2f02f22f02ffaf0293fff3ffffff933f13ffffffc664449bbf9ffffffff2af208f2f0",
  "082206f8af88fa226228f22f282f00f8aa88cc23000ff20f0af2222822f0082af0082f000ffffff933f11g",
  "120/cffefc4666449bbfff8afa88f2af20466f4413337fffffff3337332222ff02220f8aaa8ccaba888faa",
  "f80f22f0ffffff02af00222222fffffff77f55efeeefcfeccfffbf998ffa88ffffa88faf888fafef8fa888",
  "afafaa8faafbafaaafcfeccccfb8f98fa8f88fa8888faf888fa888afaaaag12/cfffec46ff6c9bffb946ff",
  "6cf6ff6c46ff6c02ff6f8affa822ff2a02fffa02ff2f8affac42ff280ffff84fff6c8affa802ff2813ff39",
  "ffffff13ff39ffecef4e644fffffff2af22ffaaf2f0a2f0f0a206f8fa88f2a262f0af2ff0a200ffaa88f4a",
  "30ff0f20ff0ff00f6e666f0fa00f4f644fffffff1b3f1fdffdfd57f5559bff9913f311f3fff113ff1113f1",
  "7f9bf99933f73313fff313f1ff9bf99d53f1111ff1f1ffffff33ff3313f11113f111fffffff3ff33"]

/-- Packed bitset 46 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask46 : Nat := sunMask% [
  "g120/efefeffffffffbbfffafffefffbffffbg16/efeg12/bffabaffffbffffafebffafabeffffffffbfff",
  "fabeg33/eff76g15/ef6fefefeffffffff7f7ffffffffefefffeg25/efffefeg13/7ffffffff7g47/7g16/",
  "7fffff7f7g34/77fffffefff6fefffbfbg23/ag21/bfffffbfbg11/7g23/efffffffff7f7fffffefefffef",
  "7fbfbfffbfffffffbf7fffbg27/bfbfffbfafeg13/3g17/bfeg141/67f77fffffff2ff36fffff6ffbffff2",
  "fe36fefebefef67ffffefffe7f7ffffffff73ffffefebg16/eg15/7f7f7g139/7fff7g49/7g41/7fffffff",
  "eg10/bfffffffbfffffffffbg11/bfffffbefffffeffffbbbffffaffffbffffffefffffabg161/7ffbffff",
  "fbff7fffffffff3ffffaff7fffbffffabf7fff7f7fff3f7ffaffffff3g13/77fffffffbfffffeg12/7g13/",
  "7eg17/7ffbffff6ff3ffebfbefabff7g13/bbfffff3ffff6ff7ff6ff76fffffffbbffffeg149/bfbg21/3f",
  "b37fffffffbffffffff3ffffb3ffbfbfffffffff3g17/bfbg21/efffeg13/2ff36fffaffff73fff3fb37ff",
  "febefbfa77fff37fffffbffafafff77g24/eg15/7fff7fffffffe7ffffbg18/bffffaffffffbg11/7fffff",
  "3ffffafffffeg24/bffffabg11/7ffffefffeg17/efffefffffffffefffefefefeg225/7g24/7g15/7g173",
  "/7ef7g15/affffbbfffefffeg14/7g22/efffffffaf6fffffffffag34/bg14/efff7fffffeffffbffeffb6",
  "f7fff7ffff3fffffbeffff3ffffff6fffff6g10/beffffbg11/77g123/efffff77f7ffffffffaffbffffff",
  "fff7ffff7g11/bff7fff7f7ffabfbffefffffebg10/effbffffffffbbffffebfbg14/efefffefefffffbg2",
  "3/afffffbbffafaffffffbffafbfffffffffeffffffffbffbfbbg10/bfffffebg267/bffffbff77fffffff",
  "fbffffbffffffffbfffbf77fffffffb7fffffbffff7bffffbffbg14/bg23/"]

/-- Packed bitset 47 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask47 : Nat := sunMask% [
  "g258/eff77g17/7fffefeffffffff7g10/eg31/eg76/7g70/6fffffbg47/bg67/efffbg13/bg33/bfbg21/",
  "7g161/67g10/2ff3g14/2ff3ffeg17/eff7g14/effbg291/bg29/bg12/eg23/efffffeg189/eg11/efffff",
  "f7g10/eg62/7eg32/bfbefbg18/bg13/7g14/bbg154/bg23/3ff37g21/b3g14/bg17/bfbg39/3ff3g14/3f",
  "f3ffffffffbfafffff37fffffbg34/eg33/bg23/ag29/eg35/bg17/efffeg31/efffefefefeg250/7g189/",
  "7g18/afffffffffefffeg14/7g22/efffffffafefffffffffag59/effffbffefff7f7fff7g10/bg12/6fff",
  "ffeg10/beffffbg256/efefffffeg29/efffffbbffffbffffffbffeg20/bffffbbg290/bff77g22/bfffff",
  "f7fffffffbg17/bg41/"]

/-- Packed bitset 48 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask48 : Nat := sunMask% [
  "g120/efefeg13/eg29/efeg15/eg11/eg59/efff7g15/ef6fefefeg25/eg25/eg76/7g16/7g49/efff6fef",
  "ffbg25/ag89/efffffffffbfffffffbf7g33/bg21/7g161/67f7ffffffff2ff3g14/2ff3ffefffffeg11/e",
  "7f7ffffffff73ffffeffbg176/7fff7g49/7g49/eg18/bg34/effffbbbfffffffffbg12/abg161/7g11/7g",
  "14/effffffbffffeffffff7f7fff3f7ffeffffff3g13/77g40/7eg17/7fffffff7ffffffbfbefbg18/bfff",
  "ff3ffff7ff7g14/bbg154/bg23/3fb77fffffffbg13/b7g14/bg17/bfbg25/eg13/3ff37g13/3fb37fffff",
  "ffbfaf7fff37fffffbg34/eg57/affffffbg17/bffffeg30/bffffbbg16/efffeg31/efffefefefeg250/7",
  "g189/7g18/afffffffffefffeg14/7g22/efffffffef6fffffffffag64/bffffffff7ffffffff3fffffbff",
  "fff3g23/bg142/eg17/affbg26/bg11/efffffefffffebg10/effbffffffffbbfffffbfbg16/eg35/affff",
  "fbbffefafffffffffefbfffffffffeffffffffbffffbbg10/bffffffbg272/bff77g29/7ffffffff7g10/7",
  "fffffbg17/bg23/"]

/-- Packed bitset 49 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask49 : Nat := sunMask% [
  "g120/efffeffffffffbbfffffffeg25/efeg12/bffebg10/afebg20/abeg36/7eg19/efefeg57/eg70/7g6",
  "6/efffffffffbfbg45/bfffffffbg63/bg47/bfbfffffag15/bg17/bfeg171/7g24/7g311/bfffffffbg21",
  "/bfffffbffffffeffffbfbffffeg11/eg171/bg23/eg11/abfffff7fffff3ffffeg35/eg53/7ffffffbfbe",
  "fbbff7g14/bg10/7ff7g14/bbg154/bfbg21/3ff3ffffffffbg13/b3ffffbfffffffff3g17/bfbg153/bg2",
  "3/ag29/eg35/ag17/efffeg17/eg17/eg475/efffeg14/7g22/efffffffbf7fffffffffag34/bg24/effff",
  "bffeffb7f7fff7ffffbfffffbeg11/6g16/beg261/efeg11/bg23/efffffbbffffbffffffbffeg20/bg22/",
  "ebg267/bffffffff7g13/bffffffffbfffbf77g14/bg10/bg41/"]

/-- Packed bitset 50 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask50 : Nat := sunMask% [
  "g120/efefeg17/eg25/efeg12/bffeg11/efebfffffbg14/efeg37/6g15/ef6fefefeg25/eg31/eg70/7g1",
  "6/7fffffff7g34/77fffffeg35/eg29/bg35/eg83/afeg33/eg171/7ff7g11/7fffffffff7f7ffffffff73",
  "g40/7g239/7g36/bg11/bfffffbefffffeffffbfbffffeffffbffffffeffffffbg183/3ffffeffffffbfff",
  "febf7fff7f7fff3f7ffeg20/7g14/eg60/bfbeffbff7g14/bfffff3g13/77ffffffffbg178/7ff7g17/7ff",
  "fff7ffffbg29/bg177/effffffbg11/7fffff3ffffeg30/bffffebg11/7ffffefffeg35/eg470/bbfffeff",
  "feg14/7g22/efffffffff7fffffffffag64/bfffffbff7ffffffff3fffffbfffff3g23/bfffffbg11/7g12",
  "4/eg59/ebfbffefffffeg14/bfffffffffbffffebfbg16/eg35/efffffbbffffbfffffffffeg11/effffff",
  "ffbfffffbg16/ebg276/7ffffffffbg13/bfffbf77ffffffff7fffffbffff7g47/"]

/-- Packed bitset 51 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask51 : Nat := sunMask% [
  "efeeffffeeg15/eafffafffefaebfffbfbfffbfbffffeaeffffbeefbeaeffeebeffafffffefaeffffffffa",
  "ffeg14/bfbfffefeeeeg12/6ff66fffbffaafaffa2fa66fffffffafa76g10/66fffaeef7ff7f7aff6f62fa",
  "66f6fe6ff2fff66afef66g30/effe66g13/7ee6ffefeeffffffff7ffffffff7fffffffeefef6fffef6g12/",
  "e6eeeee6ee66fffffff7ff7fefeffe76ff6eg13/eeffee67f66f6ff6fffffffff7ff7f7fff6fffffffeefe",
  "e7f7ff7effff6ef6f666f7fff66ff76g13/77fffffeffe6feff6g11/7ffaffeaffff6afafffbg23/bfbfff",
  "fffff6fffff6efeg17/6ff6ffffff3fffffffeefeffe677ffffff3ff777ffbf7fffffffbffeefbg13/a7f6",
  "ffb6ffbfaeeeffffffbff6ff3ff6f63ff6efffffff3ff77fffffffbg133/eefeffffff32f663faff6ebfff",
  "fa32e76fbaeeeafa6666feeefaf6766ffafeee73f7f3fffefaffffffbfefff77e667727666ffffff7b7f73",
  "g120/efffffeeg10/66ff73f6ff7be6ff73ffffffeeg11/6fff3e7ff7ffeffff6efff3effffbfffffb6fff",
  "ffffff77f6ff77ffffff77fffbefeeeeg12/aafeeafefffebaeffbaaaeffbafeeabaaeeafeeffeeabfefff",
  "aefeeabefaaffefaafaefabfaeffffffffaaeeeeffffffbfbg123/effefeg12/b3f773f2ff7eb3ff732ff6",
  "fffafefaaafefef6f6f2f3f7ffbafefe6ff6f2fffff3fff6772fffff2ff67626f676ffffffbbfffbffffff",
  "6ff6efffffff6ff666f2ff6affffff66f6ffaafeefaafe6ag12/bafefef3fff2aff6ffaff6662ffeeff3f6",
  "6666fee6ffffff3fff7g146/3fffbbfbff73bb7ffffbffbfbf7f7ffbffbf3b7ffbbbfff7fb7f3bff7f7fff",
  "fff3fb7ff3bb7fff3g19/eeffeeeefffffff37f6fff7fffbf6ff6337b77fffeeffbeae6ff737f7febeefbe",
  "aeeg15/2fff3f37ff3ea66g24/eeg12/bfffff3ff7aafff7fa7ff7ffbfffaffff7ff7fffff3ffffbbfffff",
  "ffffbffffffafff7affffffa3fffea3fffefffffff3ff7befefefffffeeg11/effefefefefeeefffefefef",
  "eeg16/eg13/eg11/efeg175/7ffb3ffff3g18/b7fff337fffffffff3f7ffffffffbfb77fffbfffbbbf7ffb",
  "g10/b33f7g11/77ffffff2fff62ffbf7fafbf622fff6fefeffebfafeaffffffff3f7fffefeeefbffaaffff",
  "affffffafafefffffff7f7f77ffffffff3f7ffffffff6ff6g12/2ffaffaee7f66e6efefffffeffffffff62",
  "ff2f33f7fffffffff3ff2efffffefef66ffafefffaf6efffff7fffffffbg10/eff666g13/affeeafffe6f7",
  "f77faafeefebf762fff7f3e2feefbafefee2fff2fffef2g10/eff2ffe6affe66fffffff3ff73g120/effff",
  "f666e6fffffffaafeebffefefe76fff73bf7fffffffbf3ff3f626ffeabfeffeeeefeabffbffffffafaffbf",
  "fffff22fff7626767ffffffff7f77efeeg14/affefbfffffaefeffeafafffbfbffbafaffaffffffefbffff",
  "feefeefbefbeffefebfaffeafafffbfbfffffeeg260/77f777ffffffbbf773fffffbb3fffbfbffffbbfffb",
  "bbf77bfffffbf7f7fffbffff7ff7f3bff7fbffffff7fffff3bff7737f777fffffff3ff77"]

/-- Packed bitset 52 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask52 : Nat := sunMask% [
  "g120/eg17/effeg26/efeg12/effffefffffffffeffeg14/efffffeg35/effeg23/efffffffff7g16/efff",
  "fffffeg14/efeeffeffeg12/7ffffffff6ff7g15/eg28/7g11/eefff7f7fffffffffef6fffffffff66g17/",
  "77fffffffff6feg57/bfbg15/efeg27/7g13/ee7fffffff3fffffffbf7g33/beffbfag12/eff7ffeg160/e",
  "effffffff3ff6ffffff7g15/eefffff6ffffefffff76ffffffff7ff7fffffeg14/7fe6g14/7f7f7g139/7g",
  "53/7g41/7g24/bfefffffffffbeg12/efffbaeffffeffffbbfffffaffffbbffffffeffffeeg152/eg17/b3",
  "f7fffffffff3g11/afeffaafefff6f6fff3f7ffbeffff6ff6g11/67fffffff2ff6ffeefeg23/6g18/7g14/",
  "afeffaaff7g13/befffff3ffffeff6ffeff6fffffffff3f6ffeefeg190/bfffffb7ffbfbfffffb7ffbg17/",
  "3fb7g38/37f6g26/beae7fff37fffebeffbeag27/7ee6g63/bg17/bffffbg29/afffffabg16/eg25/eg15/",
  "efeg252/7g15/7f7g39/7g14/7fffffff6fffffffff7g13/efeg23/efffefffffeg48/6ff7g15/eg28/6g2",
  "2/efffffefef7fffffffffeg27/eg36/bffffebff7ffffffff2ffffbefffff2g23/2ffffag12/7ff7g121/",
  "efffff77g10/aag11/7g16/bffffff6f7ffeefffffeffffeag10/eg11/22ffffeag37/eg10/eg15/afafff",
  "ffffffefbfffffffffefbffffffeg16/bffffffeg272/bff7fffffffff7g16/bff77ffffffff7f7fffffff",
  "f7ff7g20/3g23/"]

/-- Packed bitset 53 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask53 : Nat := sunMask% [
  "efffffffeg17/bg17/bfffbffffffeafffffbffffeefffffbfffafffffefefffffffffbg23/effeg14/7ff",
  "6g26/efe7g11/7ffffefff7ff7ffeff6ff6fefffffffffefffffeg72/7g16/eg24/7ffffe7g22/76g23/67",
  "g22/7g11/eefff7f7fffffffffef6fffffffff66g17/77fffffffff6g59/bfbg15/efeg36/efffff6fffff",
  "fff3ff7ffffbg29/b7fffff7ffbfbfffffffffbff6ff3g173/3ff6g22/eg11/effffff6ffffffff7ff7fff",
  "ffeg14/7fefff7ff6ffffffff7f7g123/efffffeeg10/76fffff7g16/eeg11/7ffffe7fffffeffff6eg29/",
  "6g10/77fffffffeg14/bg12/beg15/bbaeffffffffebbfffffafffebbefffffeffafeg15/abfeg137/eg14",
  "/bff7g35/6ffffffffbfffff6ff6g20/2ff6ff3g23/6ff7g11/6fff3g22/abfeg14/bffffff3g10/ag12/3",
  "f6ff67feg159/bffffffbg11/bffffbffffffbffffbg12/bfffbg17/bfbffffbg34/bffeg22/efffbeaeff",
  "fffffffebefffeag17/eg10/eeeg45/3g17/bg17/3ffffbg29/a3ffffa3g11/7ffffeg31/efffffffffefe",
  "g33/eg192/bg25/7fff3bg10/3f7ffffffffbg12/bbg16/77g29/bg15/efefffffbg11/bfffffefffefbff",
  "feg48/7g23/e7g22/6g18/7fffeg19/eg27/eff7g15/bg17/affffebf7fffff7ffe2feffbeffffe2ffffff",
  "feg15/2ffffag137/efffff66g10/bag11/76g15/bffffff66fffeafffffeefffeag10/afefffffffff22f",
  "fff72g12/7ffffffeg17/eg10/eg15/ag13/bfffffefffefbfffeffeffbg20/eg260/77f7ffffffffbbf7f",
  "ffffffff3g16/bbf7fffffffff7f7ffffffff7ff7g20/3fffff77f7g14/"]

/-- Packed bitset 54 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask54 : Nat := sunMask% [
  "g122/eg15/7fff6g15/b7g10/e7g11/6fffffeef7ffffffff6ff7fa66g15/efeg35/6g15/ef6ffefeeffff",
  "ffff7g16/eefffffffeg15/eeeffffeeeg11/7fffeffff6ff6g20/effffffff6g14/7g16/7fffffeffffff",
  "f6g10/eg17/77fffffefff7g31/ag29/bg15/eg19/efffffffff7g45/eg27/bfeg177/eeffffffff72ff7g",
  "15/e7fffeeeeffe67ffffeffff7f6fffffeff73fffffffeg16/eeg14/7fff7g139/7g95/7fffffefefeg14",
  "/affeffffffffaeg10/afefffaaefffeefffeaffffffaeffeaffffeffeffefaeg152/eg18/3g11/3ffffef",
  "fffffafeffeafefff6f6fff3f7fffffeg17/6g14/effeg23/6eg28/6ffffffffeaff7g16/efffbg10/eff7",
  "6ffffffffbfeffeefeeg171/bg59/bg39/77g18/b77fffffffffbf7fff77g68/eg29/effffffbg11/7ffff",
  "f3g35/bffffebg11/7ffffeg302/7g66/7fffffff7g17/efff6fefffffffbg19/efefffffeg48/6ff7g20/",
  "effefefffeg14/6g22/eg19/ag64/bfffffbff7ffffffff2g11/2g23/ag17/7ff7g121/efffff66eefffff",
  "ffffag12/efffffbg11/bffff6a6ffeaffffffeeffeeg10/efag10/afffffag18/eg35/afffffbfffefag2",
  "1/effffffffeffffag11/bfffffeeg273/bg11/3g17/bf7fffffffff7f7ffffffff7g47/"]

/-- Packed bitset 55 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask55 : Nat := sunMask% [
  "g122/eeg14/7fff7fffffffffafffffee7fffffffffa77g10/6fffffeff7ffff7fff6f67ff67f7fe6fffff",
  "ff6ffff7g35/7g15/ef7ffeg11/7g17/efff6g19/eeffefeff7g11/7fffeffef6ff7g20/67fffffff7g14/",
  "7fff7g14/7ff7fffff6ff6f76ffffff76ff7g14/77fffffefff7g29/efag29/bffffffff7fffff7ffeg27/",
  "7g14/effffffff7fff77g15/eg17/7f6fff7ffffbeg11/6fffff6f67ff6ffffffff7ff77g141/eefefffff",
  "f7fff7g15/e77fffeefaffff7fffeefafff6fffffefe7ff7f7fffefag12/7fee7g13/7fff73g120/eg18/6",
  "fff7g19/eg11/7fff3e7g11/efffbeffffbfffffb6fffffffff77f6ff7fffffff77fffbefeg20/bfffffff",
  "aefffefaffffafffafaaffffeeffeeaffffffafffeabffefffffaefeffag26/bg126/efeg17/3g12/eff6f",
  "ffffefaeffefffff6fffff7fffffeff6ff6f2fffff3fff6ffffffff6ff6f66ff6g23/7ffffffff7fff77g1",
  "5/6ffffffffebff7g16/efefbfffbffffffeffff6fffffffbf6766efeg12/7g153/bfffffbg35/bg23/bg5",
  "9/bg11/bg17/bg29/bg26/eeg12/bg16/effffffbfffafffffff7fffff3g15/bffffffeffffeffffffe3ff",
  "fee3g11/3ffffefeffffffffeg30/efeg47/eg178/bg25/7fffbf7fffffffffbf7g12/7ffffffffbbffffb",
  "g11/bbf7g24/bg12/efffffefeffeffag17/efffefbffaeffffaffffffefeg34/7ff7g12/7fffffffeff7f",
  "eg18/6eff6f7g15/eeg13/efffffff7eg28/7eg28/7ffafffffbff7ffffff3f2fffffffffeg11/2g13/2ff",
  "f6ffff7ffffffffbff7g121/efffff66g11/ag12/efffffbf7fffffffff3ffff66fffeaffffffefffeabff",
  "fffffffefefffffffff62fffffag12/7f7fefeeg28/efffefafffffffffefag17/eefeefbffffffefeg21/",
  "eg260/77g11/bfff3fffffff3g15/bfbf7fffffffbf7f7g13/3g24/77g16/"]

/-- Packed bitset 56 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask56 : Nat := sunMask% [
  "g123/deg17/4g11/dfffeg11/a77g10/1fffff9cffffffeffe1feffb57g15/affeffffffffbg25/eg15/eb",
  "effbebeffffffff3bbfffffffffbbbg10/2bg22/abg10/bffbfffffeg34/7ffffffff7ef7ff7g24/7fffff",
  "ff7g26/77f7g64/3ffffbg12/bg22/bbg46/bg35/afeeg32/ag158/ag15/7fffffffaf7fffffbfffaf7f7f",
  "ffffffef3fffffffffag35/bg23/9g15/bg10/ag17/edfdfbfff9ffedfdg19/babg10/bff9fffffdg17/bg",
  "23/9ffff7g17/dg12/9fffffbg11/dg21/deg17/cbfffffffbffdffffffffbfffbfbefffffeffffbf9ffff",
  "effffbfff9ffeffbfffdg27/bg129/cg17/bfffffff3fffffff7efffffc8f3fffff7f3fbf3f1fffff9feff",
  "fff9fffff9fff5g19/eg16/eg26/bffdffff3fffbfbebf3ff7ff7fffbfffffffbfbfdf3fff9fffffffff77",
  "g18/dg10/7bg23/8g25/beg20/cfbfff9fffff9g13/bffffffeffcfffffffbfff9g39/3fffffdffffff7ff",
  "ff3fbfff9ffffbffdffffffffb7fbg14/bg146/cg16/dg11/dffffffffbfff8f7fffff3fffff3fffffbffd",
  "ff3fff9fffffdfffffbfffffffbfffffbg11/3ffffffffeg18/cg16/eg27/eg50/dg159/bg23/1ffffbbg2",
  "8/bffffffbg157/afffffffbbfffffffeffffffefffffffbaffafbg15/effffffffbffbffffffffbg16/bf",
  "ffbg34/dffffffffbfffff33f7fffbffbfbfffffbbffff3fff9ff3ff9g13/bfffdfbfffdfffffff37f7bg1",
  "25/dg17/bg15/bg21/bfbfffffbg11/bf9g13/bfffdfbfbg13/dg23/cg14/efffffa9f8ffbffffffbg19/9",
  "fff9fcfffdg10/b9fdffabg45/7g11/bfffffbfffffbg17/3g23/bg17/3g129/dg16/79fffffff3g13/bd9",
  "f3f77ff3fffbf7f3fffbfbfdfbfffbfff7g23/bfdg12/"]

/-- Packed bitset 57 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask57 : Nat := sunMask% [
  "g124/eg17/eg27/ag12/bfffffbg10/ebg22/eg37/eg21/efeg57/eg64/7fffff7g24/7g34/7g67/3ffffb",
  "g12/bg106/afeg33/eg538/bfffffbefffffeffffbfbffffeg11/eg34/bg173/3fffff7fffff3g104/efff",
  "ff7g34/77g190/3g28/bg12/7g581/7g216/eg15/ag41/bg64/bfffff33f7fffbffffbfffffbbg11/7g16/",
  "bfffffbg11/3g282/efffffabffffbffffffbg23/bg22/ebg276/7g26/3f77ff7g11/bfbg11/7g38/"]

/-- Packed bitset 58 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask58 : Nat := sunMask% [
  "g142/6g15/eg11/a77g10/7ffffffeffffffeffeffeffff7g15/effeg34/eg15/efefffefeg57/eg20/eg3",
  "4/7g11/7ff7g24/7g34/77f7g64/7ffffbg119/bfeeg191/bg15/7fffffffag11/af7f7fffffffef3fffff",
  "ffffeg35/bg143/bg28/7g30/bfffffbg34/eg17/ebfffffffbg11/bfffbfbefffffeffffbffffffeffffb",
  "ffffffeffbg31/bg129/eg17/bfffffff3fffffff7fffffffafbfffff7f7fbf3f7fffffffefffffbfffffb",
  "fff7g19/eg51/7g12/7g34/77g29/7g160/7g12/7ffff7fbg20/b7g16/bg146/eg37/bfffafffffff7ffff",
  "fbg15/bg11/bfffffffbfffffbg11/3g27/eg279/7g199/ag16/eg15/affag17/eg20/bg16/bg47/bfffff",
  "bff7ffffffbfbfffffbfffff3fffbfffffbg13/bfffffbg11/3ff7bg143/bg37/bg21/bg13/bfffffbg39/",
  "eg14/efffffbffbffbg26/bfffffeg20/eg46/7g11/bfffffbg23/3g23/bg17/3g146/7bfffffff3g15/bf",
  "bf77ff7fffbf7f7fffbfffffbfffbg42/"]

/-- Packed bitset 59 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask59 : Nat := sunMask% [
  "g142/cg11/dg15/ag12/9g16/e9feg20/affeg55/bebefffffffffbbg22/2bg22/abg19/eg43/7effff7g5",
  "9/7ff7g64/7g88/bg71/bg158/ag23/ag11/ag23/eg35/bg125/dg17/bg23/bg41/bg11/dg21/deg17/cff",
  "ffffffbffdffffffffbfffffbefffffeffffbfbg16/eg34/bg129/cg17/bg22/cafbfffffffffbfbg21/9g",
  "23/eg46/dffff7g47/77g18/dg35/cg25/beg32/dg13/bffffffeffcfffffffbfffdg45/dg34/b7fbg161/",
  "cg16/dg11/dg12/ag41/bg53/eg279/7g199/afffffffbbfffffffeffffffeffffffffaffag38/bg20/bg4",
  "3/bfffff33fffffbffffbg18/3ff9g13/bfffdfbfffdfffffff3ff7bg278/efffffa9ffffbg30/9feg15/d",
  "fdffabg45/7g17/bg65/7g155/bg17/3f7fff7fffbg60/"]

/-- Packed bitset 60 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask60 : Nat := sunMask% [
  "g142/4g11/dfffeg11/a77g10/5g13/effe5g22/affeffffffffbg41/efeffbefeffffffff7bg23/2g23/a",
  "g11/bffffffffeg44/ef7ff7g59/77f7g64/7g160/bg158/ag15/7fffffffag11/af7f7fffffffff3fffff",
  "ffffbg35/bg23/bg26/ag22/bfffbffedg21/bag11/bffbg47/bffff7g30/bfffffbg52/cbfffffffbffdf",
  "fffffffbfffbfbefffffeffffbg18/effbg31/bg129/eg17/bg22/cafbg11/bg15/bfffffbg23/eg16/eg3",
  "4/7g12/7g34/77g29/7g24/eg25/beg22/bg23/bg17/bg49/dffffff7ffff7fbg20/b7fbg178/dg11/dfff",
  "fffffbfffafffffff7fffffbg15/bg11/bfffffffbfffffbg11/3g27/eg279/7g34/bg164/eg16/effffff",
  "effffffffaffafbg15/eg20/bg16/bfffbg34/dffffffffbfffffb3f7fffbffbfbg11/7ffffff3ffbg19/b",
  "g11/37f7bg143/bg37/bg35/bfffffbg54/efffffbfffffbg26/bfffdg16/bdffffag46/7g11/bfffffbg2",
  "3/3g23/bg17/7g155/bg17/bf77ff7fffbg13/bfffbg42/"]

/-- Packed bitset 61 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask61 : Nat := sunMask% [
  "g142/6fffffffffafffffa6efffffffffa67g10/6fffffeefffff76fff6f7ffe66fffeef6ffff77ffef6ff",
  "fffffffbff3g38/af6ffabfaffffffff73g11/bffffe7f76ff2g23/ef6ffffffffbbff7ffeffef6ff6g20/",
  "67fffffff6fffffffffef6ff7fff7g14/7ff7ff7ff7ff6f66f7fff7f7ff7g14/77f77ffeffffff7g24/2ff",
  "fa7fffffeeg16/7ffffbfbfffbf67fff6f7ffeeeg15/ee7g53/efffffefffbfag15/bfeeg17/effffeeg22",
  "/bg128/7667efffffff2ff73g14/a7fffeaeaafaa72fffaefaf6f6ffffbeaef3ff37ff26f3ff6f22fefeba",
  "f7ff77f2g12/bffbfffffff777fffffffffbfff3g14/a6fffffffffe2g17/eefef23ff2ff66f7g13/bbff7",
  "f2e7fffffffff33ffbg19/6fff7fffffff6ff7ffffffffefffbffff7ff6fff7f7g11/6ff7bfffffbfffffb",
  "fefff3fffff7f7ff7ffffffff7fff3ffeffeg16/ebfffffffaefffffaffffaffeafaafeffeeffefaffffff",
  "affffabfeeffaffbffeffaffbffbg19/bbg126/efefff7fffffffff3fff3g15/6effafeaafafefff6f6f3f",
  "3f7fffffefeffffa2fffef3fff6eg14/6f6eg16/eeffff7effffffffeff67g15/6fffffffffeff6ffefff7",
  "fffffffffefffffff7fffffffff76g11/7fffff7g11/77fffffff66ffefffffff6fff7g14/bg10/aag20/e",
  "f23ff2ff6ff7ff6ff2f6aff2f3fff7ffeg10/3bffbg32/bf3fffb7g11/73fffb7g16/bfbfffb7g16/bf3ff",
  "fff7g32/7ff3ffffffff77fffffb77fffffbfffb73fff77f7g26/77ffffbff7f7bf3g17/73fffffeg28/7f",
  "fffffffbfffafffffff7fffff3g15/ag11/af7fffbf3ff7ff3g11/3ff7fffeffffffffeg68/eg11/effeg1",
  "75/bffbg26/bf7fffffffffbbg13/3fffbffffbbffffbg11/bbf3g10/77ffffffffbffbbg15/76ffefeeef",
  "abfaffffffffbf7fffffeaffbbfaaff37fbfffffffebfa6fffffffaf7eg20/6ffeg12/7fffffff6ffeffff",
  "fefffffbffffffff6aff2f3g15/6g13/6afa3ffbg16/3g14/7g23/3fffbffffbffbffb3f7fff3ff3f3ffff",
  "ffbfbff33f73ff3ff3g13/7bfb7ffff7ffffffff37f73g125/ef66eeefffffffafffbffffffffefffffb77",
  "fffffffff3ffff626fffaffffffeeeefeffeeffbefbff67f2fffffff3ff77faefeg15/eeg28/afbfffafff",
  "ffbfbbffafbfffeeg10/eefefffffbffbeffffefbaffffbfffbfffffeeg21/6g11/eg11/6ff6fffffeffaf",
  "ffafafffffffffaf3g11/3ff2afffffbffff6effffaaf3fffff7ff7ffffffff3ff3bg139/bfff3fffffff3",
  "g11/bfffbfbf7fff7fffbf7f7fffffffffbfff3g25/7g16/"]

/-- Packed bitset 62 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask62 : Nat := sunMask% [
  "g142/6g15/eg11/a67g10/6fffffeeffffffefff7ffffe66g15/efeg51/efeffaffeffffffff73g16/efff",
  "eg26/efefffffffffbffffffffef6ff6g20/67fffffff7g11/7ff7g24/7fffff6f6eg25/77f7g39/efffff",
  "feg17/7ffffbg18/eg16/eg55/eg27/bfeeg17/eg159/6fefffffffafffbg15/7fffefefafef7fffffffaf",
  "7f6fffffefef3fffffffffbg35/bg19/bfffbg26/ag22/bfffbffeg23/eg11/bffbg52/7g30/bfffffbg29",
  "/bg22/ebfffffffaeg10/afffbfaafffffeffffaffffffaffffaffffffaffbffeffbg25/bbg128/eg13/3f",
  "ffbg15/6fffafffafafefff6f6fbf3f7fffffefefffffbfffffbfff6g17/eg18/effff7eg28/6fffffffff",
  "eff7ffeg13/eg17/76g29/7g50/bg23/bfffbg11/bfffffffbg17/bfffbg32/bg47/bg17/bg40/7g19/77f",
  "ffffffffbf7fff77g40/bg19/7bg43/bfffafffffff7fffffbg15/bg11/afffffffbfffffbg11/3g15/eg2",
  "89/bf7fffffffffbg14/7ffffffffbbg30/77g12/bg15/76ffffefeffbg12/7fffffeeffffffaff37fbg43",
  "/effeg20/effefffffeg14/eaffafbg15/eg20/bg16/bg14/7g32/bfffffbff7ffffffbf3g11/3fffbffff",
  "fbg31/3ff7bg127/efefffffffffafffbg31/efffffafffffffefffefffffffffbfffffbfffffffbfffffa",
  "g54/efffffbffbffbffffffeg19/bffffffffeg11/bfffffeeg21/6g11/eg11/6ff6fffffeffafffafbfff",
  "ffffffaf3g11/3fffafffffbffff6efffffffbg17/3ff7bg139/bfffbfffffff3g15/bfbf7fffffffbf7f7",
  "fffffffffbfffbg42/"]

/-- Packed bitset 63 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask63 : Nat := sunMask% [
  "g142/7fffffffffafffffaeg10/a67g10/6fffffefffffff6fffef7fff67fffeef6fffff7ffff7g51/af7f",
  "fabg10/77g16/e7ff6g28/7ffffffffbbfffffeffff6ff7g20/67fffffff7fffffffffeffff7fff7g14/7f",
  "f7fffff7ff6f7ffffff7f7g17/77fffffeg35/a7fffffeg17/7ffffbfffffbff7fffef7g22/7g81/bffeg1",
  "7/efffffeg152/66fefffffff3ff7g15/e7ffffeefafbef7fffeefaf7f6fffffefff3fff7fffefbfffffff",
  "ffefaf7ff7g26/777g28/a6g10/2g22/7bffbfffef7g17/7f7f7fffffffff73ffbg19/6fff7g19/effffff",
  "ff7ff7fff7f7g11/efffbfffffbfffffbfffff3fffff7f7ff7ffffffff7fffbffeg20/bfffffffaefffffa",
  "ffffafffaffffffffeffefaffffffaffffabffefffffbffeffag25/bbg126/eg15/3fff3g15/6fffafefaf",
  "ffffff6f6fff3f7fffffefffffff2fffef3fff6g17/6g23/7g12/77g15/6g12/7ffeg13/eg18/7g11/7fff",
  "ff7g11/7ffffffff77g10/7g53/77ff3fffff7fffff3f7fff3f3fff7g13/3fffbg32/bfffffbg35/bg23/b",
  "g59/b7g10/bfffff77g34/bff7f7bg55/7ffffffffbfffafffffff7fffff3g15/bg13/7fffbf3fffff3g11",
  "/3ff7fffeffffffffeg80/effeg175/bg29/bf7fffffffffbg14/7fffbffffbbg16/bbf7g46/effffbg18/",
  "efffffffbfffffbffffffffbg34/7g15/7fffffff7g27/bf3g29/7bff3ffbg16/bg14/7g41/7ffffff7g23",
  "/7g17/7ffff7g11/7g128/6g11/ag12/efffffbf7fffffffff3ffff66ffffaffffffeffffeg12/eg10/3ff",
  "7ffag18/eeg34/affffffffbffag17/eefefffffffffeffffeffeffffffffbffffffeg21/6g11/eg11/6ff",
  "7g12/afbfffffffffaf3g21/bfffffefffffaf3fffff7ff7ffffffff3fffbg139/bfff3fffffff3g11/bff",
  "fbfbf7fffffffbf7f7fffffffffbfff3g25/7g16/"]

/-- Packed bitset 64 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask64 : Nat := sunMask% [
  "g142/7g15/eg11/a77g10/7g13/efff7g10/effeffffffffeg11/bg41/efeffbffeffffffff7g21/eff2g2",
  "3/eg11/bg53/ef7g63/7f7g64/7g96/eg54/eg163/bfffbg23/ag11/ag13/bfffffffffbg11/eg23/bg19/",
  "bfffbg26/ag22/bfffbffeg16/bfffffbeg11/bffbg47/bffff7g30/bfffffbg53/bfffffffbffffffefff",
  "fbfffbfbefffffeffffbg18/effbfffffbg25/bg143/bfffbg19/bffeag13/bg15/bfffffbg40/eg34/7g1",
  "2/7g34/77g29/7g20/7g29/beg22/7fffbff6fffff7ffbffeffefbg17/3fffbg32/bg19/7ffff7g22/b7g1",
  "6/bg175/7ffffffffbfffafffffff7fffffbg15/bg11/bfffffffbfffffbg11/3ff7g93/effeg207/7g28/",
  "bfffffbg60/76fffffffffbg12/7g13/bfff7fbffffffffbg86/bfbg30/bfffffbg16/bg38/7ffffffffbf",
  "ffffb3f7ffffffbfbg18/3ffbg31/37f7bg139/bfffbg15/77fffffffff3ffff7e7fffbg35/bfffffbeg53",
  "/efffffbffbffbg26/bg20/bfffffeg46/7g11/bfffffbg11/3g11/bg23/bg17/3g155/3g17/bf7fff7fff",
  "bf7f7fffffffffbfffbg42/"]

/-- Packed bitset 65 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask65 : Nat := sunMask% [
  "g158/e6g10/a6g11/6g13/6fffff7ffe6ffffeefeffffffffeg11/bffbg38/eg16/77g20/eff2g23/eg11/",
  "bg35/7g17/effffffff7g17/7g38/7g12/7g28/effffffeg17/7g13/7g26/eeg103/efffffeg152/eefeg2",
  "6/e7fffffefafbafffffeefaf7f6fffffffff3fff7ff2ff3ff6ff2fffefafffffff3g23/777g28/e6fffff",
  "ffffe2g22/2fffbff6ff7g13/bbffff6e7g10/3ffbg43/eg11/6fff7f7g11/efffbfffffbfffffbfffffbf",
  "ffffff7g47/aefffffeffffafffbffffffffeffffag18/effbffeffbfffffbg20/bg126/eg39/afffaffff",
  "fffefefffbg15/bfffffbfffeg17/eg17/efffff7g29/6g15/eg71/77g41/bg22/7fff3ff7ff7ff7ffbfff",
  "ffffbg18/bffbg32/bg47/bg17/bg60/7g10/bfffff77g34/bg70/bfffafffffff7fffffbg15/bg17/bfbf",
  "ffff3g27/eg68/eg11/effeg207/7g28/bfffffbg17/bg46/efefffabg10/bg11/bfffbfffffbffffffffb",
  "g86/bfbg30/bffbffbg80/7g23/7g163/66g23/eg17/3ffff66ffffag11/effffffbffbff7ff3fffffffbg",
  "25/eg34/effffffffbffag29/bfffffeffaffffffffbfffffeeg21/6g23/6g11/afffffbg11/3g11/bg23/",
  "bfffff7g167/3g11/bfffbfbfffff7fffbf7f7fffffffffbfffbg25/7g16/"]

/-- Packed bitset 66 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask66 : Nat := sunMask% [
  "2f6fffa22fffaaafbffeefff32af7f62ff3f222f3faaafbf2a2f3fa2af3f62af3ffeefff333f3fa3ff3f63",
  "ef3fa2af3f2baf3feaffbf236fbf33ff3f2fe6fa2f263abaafbafeeeff76e67e22273a23fe3bffffff2a26",
  "3fbf273a62263ffabefb22363fa3fe3a22763b22a63aa22f3aaafebf2266ba33373b2f6f32ffffff666f76",
  "ffbfbb32af322a6f32f22f33fbbfbb2e2fffa22f3f622f3ffaaffb267f3fa3ffb2337f3366ef76222ff2ae",
  "ffbf32fff2f33f373f6f32326f32326f32ffffffb2ef32326f3a32ef3fbaefba7e6f7ff26f32faefbffaef",
  "fa3b7f3fbbff32b26f3afeef76326f33baffbfbaffba337f33ff66332a36f3baafbbbabebbffeeff2a2733",
  "2b6633aafebb2a267faa26336e667fbaaefb2f367febfe332a663f2ae7333b3733aaffbf3a67f3ffffff2f",
  "767ef23636f63f36befebf3ab736aabfbe2a363faafebe2afeffa236fff3f73fbabefeaabeffa3fe362a76",
  "f622f63f333737bbffbf627eb6b337372f66baffffff22afbabebebb3fb6baeeefffaaaebbafaebb2a26bf",
  "ffffff6226bfbeaefa2276bfabfeba3266faf2f6be6666feffffff2266ba3337bbffffff3b66f2332f32bb",
  "eebfffa6323f3733b32733bbaeba3baf3ff326b277667fbbaefa33f73fb3fe32336732b3a632332e3ffbfe",
  "bf33f6b23337332f7f32262632b73f33ffffff76a632ffffff2ea633aeaebb3e26bfb73f3ff626ffffffff",
  "26377fe7fe7626e63226a632262632aefebf2666b23737f32ff73f26f63226fff2fefeff37fe32ffffff27",
  "f637fefffe3ef63fb7f77366ff3fbefefbfefe3fa7fe32fefeba2ff63226f637aefebfaefebabfffbbafef",
  "fabaafbbaaafbaffafbbfaafbaaaafbfaaaffbbaafbaaaafbfaaafbaeaaffffaafffeabfbfbbffbaefefba",
  "bbffbbaaafbaaaffbfaaefbabbbfbbbfe732b22632f22ff2baaebbf2a732fe6776b22633baaefaba263fb2",
  "2632ffffffbaaefab2367ff3fe32b37737f2a676ffffffbafebfb266f2bbf7f3ffe67efaa6be26affabaae",
  "bb32a63a22b73a22b63baaeeba6aa63fa2e63affffffbabefb2ab63ffffe3aa2e67bffffff22a6faaffebf",
  "22eebf77f77f3f7733262732ffffffbaaebb32ae36eaafbab62633ffffff2b263fa2263f6f263ffeeefe22",
  "373fffffff226e32fffffff22632aefebf22e6b233373f7f7f333337f3ffffffbbbfbf33b7733337333f37",
  "33bbbfbbbfbfbfbb373b73373fffffff73373ff7ff7773773333bf7333f733bbffbf337fb333373bffffff",
  "baeefffeefffbaaebfbafebfbfbfbfbaaebffaaebffaaebfbafebffaaebfbaafffbabebfbbfeffbafebfba",
  "aebfbaaebfbafebfbaeeffbbbfbf2f66f2aaaebaf22fbfbaaebb3aa6b2ffffff2336b3aaaebb2a26ffe666",
  "f6f236bfbaaefa6336bfe3feb22266bf22a6b22226b2eefeff2266b273f7b32f6ff2ffffff226f36fbafbb",
  "3aaf322f2f7f262f33babfbaaaafbfb33f33622f3fbafffaff3f3fb3ff32626f3f22affa226fb2aaffff22",
  "6fb2333fbfafefbaaaafbaeefffebaafbbbfefbaaaefbaaaffbbaaafbbffffffaaaffffaafbfbfbffbbabf",
  "bfabffbaaaffbaeaafbaaaeffaaeffbfaaefbabbbfbbff7632aafeba2f3f32bfbebf76f6766277b222363b",
  "ffffff2bf63fa2fef2f236bfffffff2a363faffe32abfebe22b63affffffaffebf2276b2333773bf663af2",
  "36faa6ff32faaebbf2a636eaf7b2af6e33ffffffeef67fbaf632f2263fffffffa2363fa3fe32a2663faabe",
  "faee6676eafeffaaeebabb3733ffeeffbbbfbbaabfbabaaebfbaafbaaaafbaaabebbaaaebabaaebfffffff",
  "eaaebfbaaefaaabebfabffbaffffffaaaebbafaefabfffbfaaeffaffffffaf6632b33f3fa2af32ffeeffbf",
  "a632e67f76aa2f33aaaebaaaaebfb337f3f33fffffffffaf363fa3ff32ffffffa2a632a22672effeffb377",
  "b3b33773afff36aaf736a2ff36fafebfb2ff3fa2f736a2f637aafeffaaf67ff2f636e2fe3fbafefeffffff",
  "b3fe36ffffffe6f6f6a2ffb6affebfbbfffffbf73fff6633ff2633ff2f33ffeeffffa633ffafbbff2633ff",
  "eeffff267fff263bff263fffffffff373fffff33ffeebfffa673ff6677fffebfff77b3fff7332f6f3f22ff",
  "ff333f3fbaafbf3aaf3f666fff222f3fffffff2a2fffa22f3f6a2fbfbaafff22bf3fafff3f226ffff6ef7f",
  "222f3ffaffbf66ffff333f3f2f66f2ffffff262ff2babefb32a6f2232ff2262ff3bbbffb2a26g14/baaefa",
  "223effb3fef62666f233f7f32f26f2aefeff2266f33737f36f6676666e76aaffbafeeeff3fa6f22227f232",
  "263fbfeeba2b263fb32f3262263ffaaefa2f363fb3ffb2eaeebe32a632ffffffbaffbf2266b3333ff36f66",
  "f32226f32ffff3baaefb32aef32227f3aaaefbaaaefb2b2fffee66f7f226ffbebefb223effa3fef3aafefb",
  "2fa6f3fa26f3abfeff2ff6f37337f32f66ff2267f2f6fff6baeefb32e6f22267f2faf6ffaaeefa2ae6ffaf",
  "f6f26266ffbaeeff22fefff3fff2a26ff2e6eff62266f2aafeff326ff6ffffff"]

/-- Packed bitset 67 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask67 : Nat := sunMask% [
  "2f6fff222fffaaafbffeefff32af3f22ff3f222f3faaafbf2a2f3fa22f3f622f3ffeefff333f3fa3ff3f22",
  "6f3f22af3f222f3faaffbf226fbf33ff3f2f66fa2f263aaaafbafeeeff76e67e22273a22f63bffffff2a26",
  "3faf263a62263fbaaefa22363fa3fe3a22663a22a63a222f3aaafebf2266ba33373b2f6f32ffffff666f76",
  "bfafbb32af32222f32f22f33bbbfbb2a2fffa22f3f622f3fbaaffa223f3fa3ff32337f3366ef76222ff2aa",
  "ffbf22ffb2f33f333f6f32326f32326f32ffffff32ef32326f32326f3fbaefba7e6f7ff26f32faefbfbaef",
  "fa327f3fb3ff32326f32f6ef76326f32baffbfbaffba337f33ff66332a26f3aaafbbbaaebbffeeff2a2733",
  "2a2633aafebb2a263faa26336e667fbaaefb2f363fabfe332a663f2aa6333b3733aaffbf2a66f3ffffff2f",
  "7636f23636f23f36babebf32b636aabfbe223637aafebe2af6ffa236ff73f73fbabefeaabeffa3fe362276",
  "f622f636333737bbffbf2276b63337372f66baffffff222fbabaaebb3fa6baeeefffaaaebbafaeba2a26bf",
  "ffffff6226bfbaaefa2236bfa3feba2266faf2f6ba6666feffffff2266ba3337bbffffff3326f2332f32bb",
  "aebfffa6323f3733332633bbaeba3b2f3fb3263277667fbbaefa33f73fb3fe3233663233a63233263fbbfe",
  "bf33f6b23337332f6f32262632373f33ffffff36a632ffffff262633aeaeba2e263fb73f3ff626ffffffff",
  "26363fe7fe7626663226a632262632aefebf2666b23737f32ff63f26f63226fff2fefeff36f632ffffff26",
  "f633eefffe2ef63fb7f73366ff3fbefefaf6f63fa7fe32fefeba2ff63226f632aefebfaefebabfffbbafef",
  "faaaafbaaaafbabfafbbbaafbaaaafbfaaaffbaaafbaaaafbfaaafbaeaafffbaafffaabfbfabffbaafefba",
  "bbffbbaaafbaaaffbfaaefbabbbfbbbf6632b22632b22ff2baaebbb2a632f66776b22633baaefaba263fb2",
  "2632ffffffbaaefab2363ff3fe32b37733f2a632ffffffbafebfb266f2b3f7f3ffe67ef2a63a22affabaae",
  "bb32a63a22a73a22a63baaaeba2aa63fa2a63affffffbaaefa22b63ffffe3a22e63affffff22a6faaffebf",
  "22e6bf77f77f3f7733222632ffffffbaaebb32a632aaafba222633ffffff2a263fa2263f6f263ffeeefe22",
  "363fffffff226632fffffff22632aafebf2266b233373f3f7f333337f3ffffffbbbfbb33b7333337333f37",
  "33bbbfbbbfbfbfb3373373373fffffff33373ff7ff7733773333bf33333733bbffbf3377b3333733ffffff",
  "baaefffeefffbaaebfbafebfbfbfbfbaaebfbaaebffaaebfbafebffaaebfbaafffbabebfbbfebfbafebfba",
  "aebfbaaebfbafebfbaeebfbbbfbf2f66b2aaaebaf22fbfbaaebb32a6b2ffffff2226b3aaaeba2a26bfe666",
  "f6f226bfbaaefa2236bfa3feb22266bf22a6b22226b2eefeff2266b233f7b32f6ff2ffffff222f32baafbb",
  "32af322f2f3f222f33aaafbaaaafbfb33f33622f3fbafffaff3f3fa3ff32226f3f22aff2222f32aaffff22",
  "6fb2333f3fafefbaaaafbaeeeffebaafbbbfafbaaaafbaaaffbbaaafbaffffffaaaffffaafbfbbbffbaabf",
  "bfabffbaaaffbaaaafbaaaafbaaaffbfaaefbabbbfbbff7632aabeba2f3f32bfbebf76f676223732223633",
  "ffffff2af63fa2f6f2f2363fffffff22363faffe32aafeba22b632ffffffaffebf2276b2333733af6632f2",
  "26f2a2ff32baaebbb2a632a2f732af2633ffffffeef67fa2f632f2263fffffffa2363fa3fe32a2663faaae",
  "fae66676aafeffaaeebab33733efeeffbbbfbbaaafbabaaebfbaaebaaaafbaaaaebbaaaebaaaaebfffffff",
  "eaaebfbaaefaaabebfabfebaffffffaaaebaafaefabbffbfaaeebaffffffaf6632b3373fa22f32ffeeffbf",
  "a632e66f76a22f33aaaebaaaaebfb337f3f337ffffffffaf363fa3fe32ffffffa2a632a22632effeffb377",
  "b3b33733afff36a2f636a2ff36bafebfb2ff3fa2f736a2f637aafefeaaf63ff2f636e2f63fbafefeffffff",
  "a3fe36ffffffe6f676a2ff36affebfbbfffff3f73fff6633ff2633ff2f33ffeeffffa633ffafbbff2633ff",
  "eeffff263fff2633ff263fffffffff363fffff33ffeebbffa633ff6677fffebfff77b3fff7332f6f3f22ff",
  "ff333f3fbaafbf32af3f666fff222f3fffffff2a2fffa22f3f622f3fbaafff223f3fafff3f226ffff6ef7f",
  "222f3faaffbf66ffff333f3f2f66f2ffffff222ff2baaefb32a6f22227f2222ff3bbbffb2a26g14/baaefa",
  "2236ffa3fef22266f233b7f32f26f2aafeff2266f23337f36f6676666676aaffbafeeeff3fa6f222273222",
  "263fafaeba2a263fa22f3262263fbaaefa2f363fa3ff32aaeeba22a632ffffffaafebf2266b2333ff32f66",
  "f32226f32ffff3baaefb32a6f32227f3aaaefbaaaefb2a2fffe666f7f226ffbaaefb2236ffa3fef3aafefb",
  "2fa6f3f226f3aafeff2ff6f33337f32f66ff2266f2f6fff6baeefb32e6f22267f2f2f6ffaaeefa2a66ffaf",
  "f6f26266ffbaeeff22f6ffa3fff2226ff266eff62266f2aafeff226ff2ffffff"]

/-- Packed bitset 68 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask68 : Nat := sunMask% [
  "2f6fffef6g11/efff76af7ff7ff3fffffffbeafbf2f2f3ffeafffefaf3ffeefff773fbfafffbf7fef3faea",
  "fff2faf3feeffbfffffffbfffbf2fe6fb7f777fffffffffeeff7fe67eafefbg13/2f673fff67fafff73fff",
  "fefb7f77bfeffe7e3f763fafeefaaf6f3eeg17/2f6fbbg14/bffb7fef7ebb7f3bfffffffbffbbfffffff73",
  "fffffbf3ffffffbfffffff3ffbfbfffbbffffff232ffeafffbffffffff3bf3fffeffb766f77g12/baefbab",
  "27f3afffffffaefbafffffff76ff2fbefbffeeffa7b7fffbfff3fbf6f3afefffe32g16/337fbfff66f76f7",
  "6f7ffffffffbfffffeeffaf27f7ffffffaffffbffffffffaefbefe77fbfbffbfff6ffeffef3ff67bg31/2f",
  "76fff67677ffffffbefeff3eb737g12/aeffbefffffff637fff7f73fbebeffffffffb7fe36bffffeaefebf",
  "ffffffbfffbfffffffbfbfbg139/bfeeffffae36bfbfbbffffffbfafba7fff3ffffefaffefffffaefa7ff7",
  "bffffeb2ffffffbfafba7f2ffffffebg20/777f7g12/77bff3g14/bfbb3fbfbffffffff7b7ffffffff77b7",
  "fffffff73ff7b3ffffffbf77b7bfffbfffffff3f3ffbaff7ff6ff676fffffffefeff37fe72g13/efffefef",
  "6fff7f7ffe7ffffbefefbfefeffaffef2fffefaaffefafff777feg10/bffffbefeffffeeg11/affbffffff",
  "aaefbfffffffbaffbaaaafbffefffaeaafffffbfffeabfbffbffbaffefbabbffbfeafffeaaffbfffffffbb",
  "bfbfbfffbbg19/bbfbbg12/bbbffbg18/bfbffbfbbffffbffbbbfffbg13/bbffbfffffffbbfffbfff6ffff",
  "fffeffffffbefefb36fe3eg12/aeffbafffffffffeffffffffbefefb6ff6bffffe3afff67fffffff2ff6fe",
  "affebffffffff7f77f3ff7b37ff7g14/3bffb7g18/3bf7bg10/7fffffffffbf7bfffffffbffff7fffffffb",
  "f7f7bfffbfffffff3bf7bfffffbg20/bbfffbb373g13/bfbffffff7g14/7777fff7ffff7ff7bfbbbfff33f",
  "7fffbffbfffffff33b77ffffffffeeeffffffffbfeeffbffebfbfbfbfffffffffafbffaag10/affbffeeff",
  "fffbfbfbbfeffbfffbffaaebfbfaebffafebg13/bg17/bfbfffbfffbg13/bfffbfbfbg11/bfbfbfbg13/bf",
  "bfffffbfbfbfbfbfbg19/affff3g13/bfffbbbff72afff7fffffffbbfffaabffbffffffff3ff3fbffffaff",
  "ffbff7ff77ffff3ffbfffaa3ffb6abg11/3ffbfafeffbfffffeffffffbbfffbbfeffeabefffffffffabaff",
  "bffffffffafffffefffbfbffbffffffabfffbbffffaebaffeg18/bbbfffffffffeefffeffffffbfbfff76f",
  "776eaffbag12/2ff77ff6fff2f2f7ffffffff6b37bfafff32bfffbfaebfbfffffffafffbfffffff33f773b",
  "f77bbff77g15/3b737fbf7bg22/7f3f3b7bffffffff3f7bff7ff77fff73fbbbffbff7f77g12/bb3733g19/",
  "eeeffbabfbbaag10/eeeffefaaebfffffffeaafbffeaefaebbebfabfffaffffffaaafbbffffffbfffbg15/",
  "7ff7g14/effffffff6ee7f76ffffffeefffffeeffff77ff7f7g10/ef7fffe7ff76ffffffeeeffeef7f7eg4",
  "2/b2ff3fffffb6ffffffaaffffaaf67ffff6f6eaff3fbefefefffffff3feb6ffffffeefffea2ffb6affebf",
  "fffffffbf77fffefbfffe7g11/efffff63fffafbfffffffffefffffa67fffaeffffafbg17/3fffeebfffae",
  "ffffe67g16/73f2f7fbf66g10/baffff7fefffe66g15/2efffffeafffeaafbffeefffeabfbfffffff3f6ff",
  "fffffff22ff3ffag10/333f3fafeeg14/bafefbbafefaefaffaffffffbbfffbaaag15/bfaefaeabfffbbfe",
  "febffffbbbfffbffffffbffeffffffffbfbfffefeeffefeefeffffffffeeffffeefeefeffeffffffbfffbb",
  "bfbfffffaffaefafbfffaefbefbfbfffffbaffeefebfaebfffffffbfffbfffffffbfbffb7f77ffff77g14/",
  "7bbfffbbb7ffffffffbbbfff3bbffffff7fffbf7ffffbfff7b3fffbbg18/37ffbg11/7b37fffff7ff77f7f",
  "fffffffbbfffb7ff7f3b3f7fbffffffbbfffb3bf7fffff7fbf7f7ffbfffff7bfffffbg16/3bf7f7bbg16/"]

/-- Packed bitset 69 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask69 : Nat := sunMask% [
  "afffffef6g11/effff7affff7g10/bfafffbf2fffffafffefafffffefff773fffafffffffefffffffffbff",
  "fffeg17/aff6g16/eeffffeeffbg17/afe7g11/7ffffffff7ff7ffeffeffbffeffffffffafefffeg43/eff",
  "eg25/7g40/e7efffeg12/7g10/76g17/efffef77ffeg19/76ff6fffffffeeffe7f7g11/6fffffffff76g17",
  "/77fffffffff6f7g11/bfffffffffeg11/ag23/bfbfffffffffefffffff7g33/bff6ffff76f7ffffffbfff",
  "ffffb7g14/bg13/37fffff7ffbfbg12/ef6bffffeg12/bg155/bfeeffffeefeg12/bfeffefffffffffefef",
  "feffffffffe7ff7fffffefeg12/7feffffffeg134/efffffeg12/efffff7fffeg13/eg11/7ffffe7fffffe",
  "fffffeg15/eg11/7feg136/bg24/bg16/bbg22/bffffffbg10/bg38/6fffffffeffffffbffefffffefeg27",
  "/effffffffbfffff6ff6fffffffefffeffffffff2ff6febg17/bff7ff7ff7g15/bg22/bbf7g21/bg10/bg1",
  "2/bf7g170/bfbg11/bg16/bg12/bfffbg17/bffffffbg34/bfbg27/bfbg11/bfffbfbg27/bfbg21/bffff7",
  "g13/bfffffbfffeag11/bfffffeg12/3ffffbg29/a3fff6abg11/7ffffeg10/eg14/effeefefffffffffef",
  "eg11/efffffeg15/eg10/eg36/effffeg13/6f7feeffffeg12/eff7fff6fffff6f7ffffffff6f77ffeffff",
  "6g18/eg11/77ffffbg26/7fffbg25/7fff3b7fffffffff3f7g40/7g23/efffffbfffag19/bg11/bfffffaf",
  "feefbfffaffffeg18/bg22/7g23/eff7ff7g19/77ff7f7g10/ef7ffffffff6g12/effffeg43/2fffffffff",
  "6ffffffbeffffaaf6fffff7f7eaffffbefffefffffffffef6g12/a2fff6affeg134/afffff66g10/baffff",
  "ffefffe76g22/eefffeaeffffeefffeag10/bfefffffffff22fffffag10/777ffffffeg14/bafefffbffff",
  "ffaffeg12/aag16/bfaffeffbffffffefebg20/eg257/7ff77f7ffffffffbbfffffff7ffb3g10/bbffffbb",
  "f7fffffffff7f7ffffffff7g23/3bf7f7g18/"]

/-- Packed bitset 70 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask70 : Nat := sunMask% [
  "afffffef7g16/7bffff7g10/bfafff2f3fffffffffefafffffefff773fffbfffffffefffffffffafffffeg",
  "17/afffff7f77g16/eeffbg17/2ff7ffff77g14/7f77ffffffffbffeffffffffafefffeg17/bg25/effebb",
  "7g10/bg11/77fffffbg16/3ffffbg11/afafffag23/76g17/afffebb7g10/aeffeffffffff7ff7ffefffff",
  "effefb7g11/6fffffffff3g17/7g11/6f7g11/bg11/7fffffffffag23/bg53/bg17/bfffffffb7g14/bg12",
  "/777fff7ffffbg12/7fff7bg17/bg163/eefeg12/bfeffe7g13/effffffffeg26/eg28/777g15/7g22/7g1",
  "2/7g11/7f7ffffffff7g14/7f7g12/7f7g14/eg17/eg17/eg41/eg11/7g181/bg22/bffffffbfffffbffff",
  "bg46/effffffbg10/eg36/bfffff6ff6g11/effffffff2ff6ffbg17/bfffff7ff7g15/bg22/3ff7g21/bg1",
  "0/bg14/7ffbg11/7g36/b37g14/bfbg21/77f7fff7g16/3ff7g14/7g32/effbg13/eg33/bbg16/bfeefffb",
  "g34/bg23/bg19/bg21/bg11/bfbg21/ag18/bfffffbfffebg11/bg18/7ffffbffffefffffff7fff7g12/af",
  "fff6eg17/ag10/eg14/effebbg11/bag17/efffbg11/bbfffffffffeg55/7f7g20/7ff7fff7fff7f7g10/7",
  "f77fffffff7g36/bffffffff7g15/7fffffbf7g23/7fff7g11/3fffff7g36/7g28/ebfffbg18/ebg10/eaf",
  "ffffefffefbfffbg23/bg46/eff7fffffffffeefffffeffffff7ff7g14/7ffffffff7g12/eg48/2g16/bff",
  "fffaff6fffff7f7efffffbg12/7fff7g12/bffff7ag25/e7g17/6g16/efffffb6g10/ag23/eg11/e6g20/e",
  "fffff66g10/bbffffffeffff77g27/efefffffefffeag10/3f6fffffffffag17/7f7g21/bffffffffefeff",
  "bg15/aeg16/bfefffffbfffffffffbg294/bfffffff7fff3f7fffffffffbfffffbfffffff7fff7g17/bg19",
  "/7g20/"]

/-- Packed bitset 71 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask71 : Nat := sunMask% [
  "g122/eeg23/7ffbfeg17/e7g11/7fffffeff7ff7fffffeff3ff6g10/effeg61/bg11/7g40/b3affebg12/b",
  "bfffffefff76g23/67ffeg19/7fff7g14/7g11/6fffffffff76g18/7fffffefff7f7g21/ag11/bg25/bg17",
  "/7g59/b7g14/bg14/7fffff7ffffbeffffffffbffef7bffffeg12/bg11/bg167/bfeffafffffffffefafff",
  "fffffeefe7ff7fffffefbg12/7feffffffeg21/777g15/7bffbg14/bffbffbg22/7b7fffffff7g12/bff7f",
  "7g12/bf3ffbeg28/bg13/eg11/7ffffe7g11/effffaffffbfffffbg11/7feg10/bffffbefeg27/bbefffff",
  "ffffbbfffag11/eebffffffbfffebbffffffffbffeffag12/abg10/bfbg28/bbffbg38/bffffbg10/bg17/",
  "bbg10/bbfffbfffeg38/effffafffffffffeg14/6ff6fffffefbfff6ffffffff2ff6feaffeg20/7ff7g15/",
  "bg47/bg10/bffff7fffffffbf7f7g12/7g155/bfbg11/bg29/bfffbg17/bfbg63/bfffffffbg17/bg27/bf",
  "bg46/bfffbag11/bbfffag13/3g21/7g12/a3fff6ebg11/bffffefeffffffffeg18/eg11/efeg44/eg175/",
  "bf7fffbg25/7fff3f7fffffffff3g13/7g26/bbbg29/bffbag11/efeffeffag17/efffefbfffaffffbg18/",
  "bg72/7fff7f7g21/7g61/3fffffffffeffffffaaffffeff6fffff6f6eafffffffefefffffffffef7g12/a2",
  "fff6ag12/bg124/efffff66g22/efeg22/eefffeaffffffefffeabfffffffff3f6fffffffff22g18/7fffe",
  "feeg25/befaffeffffffbffffbefag17/eefeeffffffffeg20/bffeffffffffbfbg62/aeg11/eg10/bffff",
  "feg24/bffffbffffffff77g15/bbg15/bfbffffbfffffff7fffbffffffbffffbffffbg36/bg10/77g19/7f",
  "bb3g10/bbfffbfbf7fffffffbf7f7g32/3bf7f7bbg16/"]

/-- Packed bitset 72 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask72 : Nat := sunMask% [
  "g122/eeg22/eefeg20/6fffff7g12/effff7ffffffeg10/eefeffeffeg18/2f6g23/effebb7g22/77g39/b",
  "7affeag23/766g16/effffff7g22/7fff7ffffffffeffeff7g11/6fffffffff76g16/7ffffffff6ff7ff6g",
  "17/effbg11/ag17/eff7g11/6fffffeg38/3f77g22/b7g28/77fffff7g20/bfffffbg11/bg11/bfbg149/a",
  "ef6g12/bfaffeg20/eefefffffffffef7ffffffbffffeffaffffffeg21/777g15/7bff7g14/bfffffbg22/",
  "7fffffffff7g15/7f7g14/3fffbff7ff7ff6feg15/efeg17/efffffffff7g17/effbffefffffffebffefff",
  "ffff7g12/bg198/bg10/bg17/bbg10/bbfffffff7fffffffeg13/6fffeg42/6ff6fffffefffffeffffffff",
  "2ff6febffeg14/3ff7ff7ff7g15/bfff7g43/bf7ffffffffbffff7fffffffff7f7bg11/7bg34/bb3g17/bg",
  "21/77f7g16/bfff37f7g14/3bbg33/bg30/bg16/bg17/bffffffbg58/bfffffffbg39/bfbfffbfbg21/eg2",
  "8/6bg11/bg18/3fffffffffeg23/ea7fff6ebg11/bffffefeffffffffeg14/effeg14/eg44/effeg52/7f7",
  "f7g18/7ff7fffffffff3f7g14/bffff7bfffffbfbfffffffffbg17/bg24/7fffffbg25/7fff3f7ffffffff",
  "f3g16/bg23/bbg34/bbg17/aag10/bffffffefffebbfffag11/aeafffffffffbg46/7ff7g28/7g12/7ffff",
  "ffff7g78/bfffffeff6fffff7f7effffffffefefffffffffef7ffffffeffffebffff7affeg41/7g23/7g47",
  "/7g20/2f7fff6eg18/eg33/eaffffffeffffag10/3f6fffffffffaeg18/7fffffeeg23/efeffbfffffffff",
  "bfffffeebg17/eefefebg15/bg11/bffeffffffffbfbg11/effeg14/effeg20/bfffffffffeg25/effebfa",
  "g21/bfbfff7f77ffff77g15/bbg15/bbbfff7bg11/bf7fffffffffbffffbg36/bfffffff7g23/7fff3g11/",
  "bfffffbg11/7f7fffffffffbg29/bg16/"]

/-- Packed bitset 73 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask73 : Nat := sunMask% [
  "2fffffe7g16/73ffff73g10/bfffff2g11/ebg10/33ffffbbg11/bffffefffffebfffff3ffffbbffff2fff",
  "ff6ffeg14/7ffefe33g16/2eg10/77fffffbfeff32fefff7ffffbfffffbbfefeeffffeeefffff3g10/ag24",
  "/7fffebbg16/effffff3g23/3ffffbfffffeffffeeffffeeffffff3fffeg12/76g16/b2fff73bg23/3fff7",
  "g11/efbffffbg17/7ffff7bbfffffbfffe3bg10/7ff6g23/7ffffffffaffeff3ff6ffffffff6fffffbffef",
  "f2ff6g14/afffff7ff7g11/7ffffffff3g17/bfffffbfffffbg11/bafeg15/3ffffbbfefffafefff7ffffb",
  "fffffbafeffffffffbbfffff2feffbbg142/bffffffff6f63ff7g14/3g17/bffefeffffffbffff7bffffeb",
  "ffefeg15/6f67g12/7f7g15/7fff7g18/7ff7fff7fffff7g10/77g10/7g11/7ff7f7fffffffff7f77fffff",
  "bfffff7ff6feg12/bffefeg18/7ffffffff7ff7g14/efffffff7fffffebffeff7ffff7fffffffffefebg12",
  "5/bg41/bafeffbffeg14/bffffebafefffbffffbffffffefefeffffffbafffffafefebbg11/efffeffffff",
  "bfffffbefffeg25/7g10/bfffff2ff6g11/effffffff6ff6feaffffff6g10/3fffff7ff7ffffffffbbffff",
  "37fff7g21/7g20/33f7ffffffff3ffff7fffffffff7f7bffffff7f7ff7bg23/bg11/bg16/bffffffbg17/7",
  "f7fff7g10/bbfffffff7g14/bbg23/bg10/bg30/affffbbffffbbffffbbg11/afefffffeffbbfffffffeg2",
  "6/bfffffbbg16/bbffffbbg17/bfffffbg16/bbg17/bg10/2g18/bffff3bfff63g11/bg17/73ffffbbfffe",
  "fffffff7fff7fffffffbfffe6ffff6effffff7ffff3bffffaffffffefffeg17/eg13/ag11/bfffffeffffb",
  "ffffffeg10/bffffeeg10/efffffffbffffbbg22/bfffff77f7f7g18/3ff7fff7fff7f3g10/3fffffbffff",
  "7bg17/bffffff3f7f7ffffffbffffff6f6fffffffffbfffff7fffffbf7g21/bf7fff2g10/a2ffffb3fffff",
  "ffeffaaffffefffffeeg10/bbg34/bbg10/bbfffffeg10/eafffffbffffaaffffbbg10/aaffffeffffebff",
  "ffffbg10/ag23/bffff6g12/abfffffbfffff3fffff3g10/bffffff3fff7ffffffabfffeefffffeffffff3",
  "fff7fbffffag23/b2fffff7g10/bfffffaff6fff3f7f7effffffbfefefffffff7fff7ffffffeffefefffff",
  "7affffffbfffffbg13/7g17/7f7g21/7fffff7g17/7fffffff7g15/7g11/7f7g12/6g11/bbg10/77g23/bf",
  "fff6fffffbbfffff3g10/3g24/7fffffbg22/bbffffb2fef6fbg10/bbffff2af7g14/bffefff6fffff3fff",
  "73ffff7bbg10/affffff6f6f73g11/6ffefeg18/3ff7g14/3ff7fffffff76g22/7fffefebg11/bffffffff",
  "6f73g11/e6f6g14/36fef7g12/beffff2g10/7fffffffffeff37ffffbffff7g15/6f7eg36/bfffffaf6fff",
  "3f7fffffffffafefffafffffff7fff2fffffffefff2fffff3g23/afffff2g10/"]

/-- Packed bitset 74 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask74 : Nat := sunMask% [
  "2ffffff7g17/3fffff7g10/bfffff2g11/eg11/33ffffbbg11/bffffeg12/bfffffbffff2fffff7g20/eff",
  "bg17/2g11/7g11/3g11/bffffffffeffeg102/7g15/eg49/2ffffbbg27/7g11/efbg22/7ffff7g13/bg10/",
  "7ff7g23/7ffffffffafffff7ff6ffffffff7fffffbfffff3ff6g14/eg20/7ffffffff3g17/bg23/bg18/7f",
  "fffbg12/7g11/efeg164/bg29/3g22/effffffbffff7g11/eg15/7f7g13/7f7g15/7g35/7g10/77g10/7g1",
  "4/7f7fffffffff7g17/7g17/eg29/7g17/efffffff7fffffefffefffffff7g180/bag22/bffffebafefffb",
  "ffffbffffffefefeg13/bfffffbg22/bffffffeg40/bfffff2ff6g11/effffffff6ff6g20/3fffff7ff7ff",
  "ffffffbbfffff7g25/7g20/bbf7ffffffffbg14/7g15/bg35/bg16/bg24/7f7fff7g19/7g15/bg34/bg30/",
  "eg10/bfffffbbg11/afefffffeg38/bg23/bg77/eg24/bg35/7fffffffffefffffff7fff7fffffffbffffe",
  "ffff6g13/bffffeg42/ag17/eg11/eg10/bffffeeg18/bfffffbg22/bffffff7f7g20/3ff7fffffffff7g1",
  "0/3fffffbfffffbg24/bf7ffffffffbffffffff7g15/7fffffbf7g23/7fff6g10/a2g13/effeaffffeg18/",
  "bg64/eeg10/abffffbbg10/eag17/bg10/eg41/eg40/7ffffffeffffeg17/7ffffffag24/2g16/bfffffaf",
  "f6fffff7f7eg18/7fff7ffffffeffffeg13/bfffffbg13/7g17/7g23/7fffff7g41/7g11/7g26/bbg11/7g",
  "28/6g12/3g10/3g53/bbfffffbfefffbg16/aag16/bffffffefffffbffffbffffffbg173/efeg14/bfffff",
  "ag23/3fffffbg20/6g39/bfffffff6fff3f7fffffffffafffffafffffff7fff6g11/6fffff3g29/bg10/"]

/-- Packed bitset 75 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask75 : Nat := sunMask% [
  "3g23/7g17/bfffff3g23/3fffffbg17/eg23/bfffff7g17/7ffeffbg17/3g11/7g11/bg11/bg11/eg118/e",
  "g17/eg30/bfffffbg28/7g11/effffffbg17/7ffff7g11/eg12/7ff7g23/7ffffffffafffff7ff7fffffff",
  "f6fffffbfffff2ff6g14/efffff7ff7g11/7ffffffff3g17/bg23/bg230/7g14/7g22/eg11/7g11/eg17/6",
  "g15/7g89/7f7fffffffff7f7g15/7g17/eg29/7g17/efffffff7fffffefffeg17/efeg192/bffffebffeg1",
  "7/efeg15/efeg24/bfffffbg41/bfffff2ff6g11/effffffff6ff6g26/7ff7ffffffffbfffff3g26/7g20/",
  "3ff7ffffffffbg14/7f7g66/bg26/7g23/7g50/bg41/bfffffbg14/efffffeg11/eg26/bg23/bg77/7g23/",
  "7g35/7g35/6ffff6g102/bffffeg11/eg36/bfffff7ff7g44/3fffffbfffffbg26/7g17/7g23/7g23/7g14",
  "/ag14/effefffffeg83/eg11/eg17/efffffeffffeg113/eg17/7ffffffbg41/bfffffbff7fffff7f7eg22",
  "/7fffffffffefeg33/7g17/7g23/7g47/7g11/7f7g24/bg41/6g23/3g53/bfffffbffeg20/bg17/bg17/bg",
  "26/eg152/7g34/7g23/7g63/6fffff7g23/7g62/"]

/-- Packed bitset 76 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask76 : Nat := sunMask% [
  "6g23/73fffff3g10/bfffff2g29/bg17/eg12/3ffffbbg31/efeg39/eg23/efefffffeg18/eg28/ebbg16/",
  "effffff7g23/3ffffbg16/efffffffbg17/7g16/b2fff7bg24/7fff7g11/efbffffbg17/7ffff7g12/3bg1",
  "0/7ff7g23/7ffffffffafffff7ff6ffffffff6ffffffffeff3ff6g35/7ffffffff7g23/bg59/bfffffbg23",
  "/bg152/ef6g18/7g20/efeg11/7fffffffffefeg31/7f7g15/7fff7g21/7fffffffff7g11/7g25/7f7ffff",
  "fffff7g14/7ff7g17/efeg27/7g17/efffffff7fffffebffefffffff7g12/bg197/bbfffffbffffbg24/bf",
  "fffbbg28/befffeg42/2ff6g11/effffffff6ff6feg18/7fffff7ff7g14/3ffff7g42/bbf7ffffffffbfff",
  "f7fffffffff7f7g12/7bg35/bg16/bg24/7f7fff7g10/bbfffffff7g14/bbg34/bg30/bg10/bbffffbbg11",
  "/bg52/bg17/bfffffbg41/bg29/eg23/bbfff6bg11/bg18/3fffffffffefffffff7g11/bfffefffff6ffff",
  "fff7ffffbbg33/eg13/bg17/eg22/bffffeg19/bffffbbg28/77f7f7g18/7ff7fff7fff7f3g10/3fffffbf",
  "ffffbg24/3f7f7g37/bf7g23/7fff3g10/b3fffff7g10/bbg22/bbg35/bg17/eg10/eag10/ebfffffbg10/",
  "eag17/bg39/7g31/7g17/7fff7g25/7fff7g30/bg17/bfffffaff6fffff7f7effffffffefeg11/7ffffffe",
  "ffefefffff7g45/7f7g21/7g31/7g15/7g11/7f7g12/7g53/eg12/3g10/3g24/7fffffbg28/befefeg12/b",
  "fffffaeg19/eg20/bg23/bg35/bg17/bg11/eg28/ebg23/bg12/7f7g14/37g22/2g20/effbfffffbg68/7f",
  "ff3f7g15/afffffff7fff2fffffffefff2fffff3g40/"]

/-- Packed bitset 77 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask77 : Nat := sunMask% [
  "7g23/73ffff73g10/bfffff3g29/bbg16/eg12/bfffffbg31/efeg39/efffffeg25/eg43/7fffefbg47/3g",
  "21/efffffffbg34/b2fff73g28/7g11/efbffffbg17/7ffff7fffffffbfffffbg10/7ff7g23/7ffffffffa",
  "ffeff3ff7ffffffff6ffffffffeff3ff6g14/efffff7ff7g11/7ffffffff7g23/bg65/bg176/7f6g18/7g2",
  "2/eg11/7fffffefffffeg31/7f7g15/7fff7g21/7g21/7g25/7f7fffffffff7g17/7g17/efeg27/7g17/ef",
  "ffffff7fffffefffefffffff7g209/ebafefffbffffbffffffefffeg19/bg28/befffeg42/2ff6g11/efff",
  "fffff6ff6g20/7fffff7ff7g14/3g47/33f7ffffffff3ffff7fffffffff7f7g49/bg16/bg24/7f7fff7g10",
  "/bffffffff7g50/bg30/eg10/bbffffbg12/afefffffeg44/bbg16/bbfffffbg40/bbg17/bg35/bfff6g31",
  "/7g17/7g11/bfffffffff6g47/eg13/bg17/eg22/bffffeg19/bfffffbg28/7ff7g44/3fffffbfffffbg24",
  "/bf7g15/7g25/7g23/7fff6g11/2g13/efffag71/bg16/eeg10/ebfffffbg29/bg39/7g31/7g29/bg17/bf",
  "ff7fbg46/bfffffbff7fffff7f7effffffffefeg11/7ffffffeffefeg51/7f7g45/7g23/7g11/7f7g66/eg",
  "12/3g10/bg59/bafefefbg10/bbffffbbg19/efffffffffbffffbfffffbbg34/7g41/7g10/7g23/7fffffe",
  "g37/7f7g14/bg23/bg23/bg72/af6fff3f7g15/bfffffff7fff6fffffffefff2fffff3g40/"]

/-- Packed bitset 78 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask78 : Nat := sunMask% [
  "g152/affefffeg10/26g11/6fffffeffff76fffffeffff76ffffaefaff2ffeffffffff7fffffffffeg29/2",
  "bfffff3afffffffff7f2ffff77fff7bg17/7g16/b32ff6bfffff3ffff3g12/766g21/767ffef6eg11/6fff",
  "f7fff7ffffffffeffeff7ffffffff7ff6ffffffff7766g15/7f7ffffffeff7f77g20/2affffabf7fffefef",
  "fffffffaeeefb6ef7ffffafffffbefffffef3ff77g14/eeffff3b77f3g42/bff7g23/7ffffbfffffffffbf",
  "fff7bffff7bfffff3ff7f7bfffff7ffff7bfbg33/efffffbfbfffbfbfff6f36ffffffff6ff7ffffbefffff",
  "fffaffeffff76g20/bfffff3g13/eefeg24/b3a7ffbfaefafbafffffeefa77f6ffffaefef3f7fff7fef3bf",
  "effab7fef2fffffffbfefffbfffbg12/e676feg24/afa6fffffffffe2g21/e637ffeffef7g12/a626f6eef",
  "fffb777ffbf3ffbeg35/b7fffffefffffeffffb7fff767g11/effffaffffbfffffbaffff3f6fff7efffffb",
  "ffffbbffffbeg29/aaefffaaafffbafffaffffffeeeffeeaffffffafffeabfffbffffbefeffabg11/aafff",
  "fbbfffbbfbg39/bbbg34/bg10/bg17/bbfffffbffffbffffbfffefffff6feg24/a2f6ffeafefaffffffa6f",
  "6g14/eff6fffffefbeff6ffffffff67f6feaffeff33g18/e7g26/bea6g14/eeeeg10/eefefbb7ffffffffa",
  "feff2fffffffff6f6ffffff3bf7ff7g11/777g21/7b3fffbfbg11/bg22/777fff7fff77ff7f3f7bff733f7",
  "f7ffffff337ff73fbffbg30/bfbfffbfbfffffbffffbg11/bg11/bbfffbg11/bfffffbbbffffbfffffbg46",
  "/b7b7ffbfffffffb7fff777g10/bg10/7fff3ffffffbfbff7g12/bf77g38/afffffafffffbbfffafffffff",
  "7fff3f3fffffffffefffffff7fffbffffffe7fffaa3fff6ebffffbffff7bg11/effffeg18/effffeffffff",
  "eg11/eg34/efffffeg60/b3f7ffffffff7ff7fffffffff3f7g14/bffff3bfffffb7bfffffffffbfffffbbf",
  "ffb7g36/bffffbg14/7fffff7fff3f7fffffffff3bfffffffffbff7ffbfbffffff7ffffffffbbffffbfbg3",
  "3/eaffffeafeffeaaefafaaefffffffffbffffffeeffebbeffeffffbffffffeeaffbg13/bfffbg37/7g10/",
  "bg11/bffffbf3g12/bffff7fff3ffffffbfbffbb3bfffffffffb3fff3ffbffbfffffffff7feg30/affeffe",
  "ff6fffff6f6fffefffffefefffffffffef7ffffffeffef6affff6afffffbg19/7g30/7g10/77g22/7fffff",
  "fff3g11/3ff77f7ffffffff77f3fffffbefffff6eg22/efefffaaafffffffff6affffa66fffeaffffffeff",
  "feabfffafffff2f6fffffffff22g10/77ffffff7fffeffeg26/efaffeafafffbffffbefag17/eefeefbeff",
  "fffeffffeef2bffff3bfb6f6affeffbff7ffbfbfffefffff76eg21/66effeb7b7ffffffff6bafffbfeffa6",
  "3f7g14/b7fffbefeffeb6affag12/bbfffb3fbffbfffffff777g26/bfffffbbbfff7b7ffffff7fff3f7fff",
  "fbffffbffffb7g22/bbffff3ff7g14/77g22/33fffffbffffbbfffbfbfffffffff3f7f7fffffffffbfffff",
  "7g11/7fffff7f7f7bbffffb7fff7ffffff"]

/-- Packed bitset 79 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask79 : Nat := sunMask% [
  "g152/affffffeg10/a6g11/7fffffeffff76fffffeffff76ffffeefeg62/ag16/77g40/bbg28/6g23/67g1",
  "7/effff7fff7g14/7ffffffff7ff6ffffffff7f7g18/7g11/77g29/7fffffeg17/7ffffbffffffefffffef",
  "7ff77g100/bg179/eefeg26/afffffaefafffffffffefafff6ffffaefffff7fffffef3fffffffffefaffff",
  "fffffeg21/777g28/b7g10/3g22/7b7fffffff7g17/7g14/3ffbg151/aefffffaffffafffaffffffffeffe",
  "faffffffbffffabffffffffbffeffag26/bg41/bg64/bg15/bfffeg35/6fffefefafffffff6f6g17/7ffff",
  "fefbfff6g17/eg23/7g29/6g15/eg13/efefff7g13/6g11/7g68/bg22/77g17/bffff3g18/bg35/bfffffb",
  "fffffbg29/bg23/bg59/bg11/bg17/bg23/bg70/bfffafffffff7fffff3g29/7fffbf3fffffbg27/eg77/e",
  "g181/bg25/7fff3f7fffffffff3g13/7g28/bg46/eeefefaaefffffffffbffffffeefffbbefffffffbffff",
  "fffeaffbg55/7g29/7g67/7feg33/efffff6fffff6f6fffefffffefefffffffffef7g11/6fffff7g101/bg",
  "11/bg23/bfffffffeg24/efffffbg16/eeffffaffffffeffffabg11/6g10/3g18/7ffffffeg28/afffffaf",
  "fffffffbffag17/eefefffffffffefffffffbg15/eg10/bg62/ag23/bfffffeg29/bfffffffff7g39/bfff",
  "ffff7fffbffffffbffffbg53/7g23/3g11/bfffbfbfffffffffbf7f7fffffffffbg27/7g18/"]

/-- Packed bitset 80 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask80 : Nat := sunMask% [
  "g159/eg10/6eg17/effff7efffffeg11/efaff7g21/eg29/3bfffff3ag16/7ffff7g35/b73g29/6g21/7f7",
  "fffffeg20/7ffffffffeffeff7g11/6fffffffff7f7g15/7ffffffffeff7ff7g20/3fffffeff7fffffeg14",
  "/6ff7g11/efffffeg74/bff7g23/7g19/7bfffffbg23/bfbg161/ag18/efbffffffffeefefffffffffef3f",
  "feffafffefag31/777g26/bff7g10/3g22/7bffffffff7g12/bf77f7g12/bf3ffbeg59/6g17/ag11/ag23/",
  "bg198/bg10/bg29/bffffbfffefffffefeg24/befeg15/efeg17/efffffefbfffeg41/7g26/bfb7g33/bb7",
  "ffffffffbffff7fffffffff7f7g12/7g36/bffffbg36/7f7g20/b7f7g14/bg35/bfbfffbfbg10/bg11/bg1",
  "1/bbfffbg17/bg65/bfffffffbg39/bfbg57/bfffffbfffffbg12/7fff7f3fffffffffeg23/af7fff7g12/",
  "bg16/eg77/eg181/bffffbg20/7fff3g11/3g16/bg60/bfffffag11/aag10/bffffffefffebbfffeffffbf",
  "fffffeebffbg85/7g21/7g78/bfffffeff6fffff6f7g21/ef7ffffffeffffebffff7g26/7g30/7g10/77g3",
  "1/3g11/bff77g19/befffff6eg28/aaeg16/eefffeaffffffeffffaffffafffff7g11/37g18/7fffeffeg2",
  "8/bfffefefffbfffffefag17/eefeefbg14/bbffffbg18/bfbg11/eg27/bfbfffffffffefafffffeffbeg2",
  "2/bffeffebfbg21/bfbffbffffffff77g26/bffffffbffff7b7ffffff7fffbg11/bffffbg47/77g22/33ff",
  "fffbg11/bfffffffffbf7f7fffffffffbg46/"]

/-- Packed bitset 81 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask81 : Nat := sunMask% [
  "g159/eg10/aeg29/effff7ffffffefeg62/ag16/7fffffbg36/bg53/7g17/effffffff7g23/7g11/7g20/7",
  "g11/77g35/eg17/7g10/bffffffef7g207/7g11/7g64/eefeg26/ag10/bafffffeefaf7f7fffffffff3fff",
  "ffffef3ffeffafffefag31/777g29/6fffffffffe2g22/6bffffffef7g14/bff7g14/3ffbg151/aefffffa",
  "ffffafffaffffffffeffefag11/efffffffffbffeffag26/bg122/bfffeg39/afefafffffffefeg23/efbf",
  "ffeg40/e7g28/e6g15/eeg29/effeg37/77g29/bg11/bg22/7fffffffff7fffff3f7fffff7fff7g14/bffb",
  "g32/bfffffbg35/bg23/bg59/b7g10/bfffff77g34/bff7g67/bfffafffffff7fffff3g29/7fffbf7g33/e",
  "g259/bg29/3g11/3bg88/efffffabg10/bg11/bfffffffffbfffffffebg86/bg32/bffbffbg20/bg59/7g2",
  "3/7g17/7g101/bg11/bg23/bfffffffeg24/efffffbg16/66ffffag11/eg12/6g10/7g18/7ffffffeg28/a",
  "fffffaffffffffbffag30/effffeffaffffffffbg28/6g23/7g17/bfffffffffaf3g21/bfffffefffffag2",
  "3/bfffffffff7g47/7g93/3g17/bfffffffff3f7f7fffffffffbg23/7fff7g18/"]

/-- Packed bitset 82 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask82 : Nat := sunMask% [
  "g128/6effffbg11/eefeff3ffffffeg10/2effff7ffbfffffffffefbff3efffffefffffffbffbefaff6ffe",
  "ffffffff7fffff3fffeg23/b3affabbfffff3ag11/effff3fffff3ffffffeffbfffffff3ffffbffffbffff",
  "ffffeffeffffffbffffbg14/6g21/7f7fffffeg20/7ffffffffeffeff7ffffffff7ff7fffffffff7f6ff7g",
  "12/7ffffffff6ff7ff6ffbg17/3ff7ffeff6ffaffeff7ff6fffff6ff6ffffffffeff2ff6fffffef7g24/3f",
  "f7f7ffffff7ff7g10/bfffffffff3fb7ffffffffbff7ffffffff7g35/bfffffbfffff7f77ffffffff7f7ff",
  "fbf3g27/bfb6faffffffbfbg11/3fffffffffeg13/77ffaffefbbffefag26/3ffbg12/7fbg11/a6f2fffff",
  "fffag29/eefafffffffffef37f6ff2fffef2g17/bg13/7f7g15/7f7f7fffffffff7g10/b7g21/7ffffffff",
  "f7fffffbfffffffff7f7fffffffff7ffffbffb6fffff6ff6ffbg14/effffffffbffeg17/7ffeg14/effeff",
  "effffffffaffeg14/bfffffbg139/bg10/bfffbg41/bfbfffffbffffbg23/bbffffbbfffbfff6fffefefe3",
  "fbfffffffff36bffaffffffa6f6g15/6e6g13/b6ff6fffffefbffeeffffffff6ff6feffffff37g10/7ff7f",
  "f7ff7g14/3fbff7ffffffbf37g15/b7g15/3b37ffffffff3f7ff3ffffffff77f7g12/7g36/3f7ffbff7g33",
  "/7f7fff7g10/bbfffffff7ffffffffb3ffffbg35/bfbg10/bbffffbg11/bg10/bbbfffbbg11/bg16/bg25/",
  "bfffffffffbbg16/bbbffffbbg39/bbbg15/bbg10/eg23/bffff2bfffffbeffffbg12/7fff7f2g17/7g10/",
  "e2fffffffff6ffffffb7ffffbbg15/eg17/effffffbfffffbbg17/ag21/bbffffafaffffeg11/bbffffbbf",
  "ffbg24/77f7f7ffffffb337g11/7g20/3fffffbffffbbfffffbg17/3377f37ffffffff7g21/6fffffff7ff",
  "ag12/ef7fffaf7fff2g10/a2ffffe7g10/aaffffeg11/bbg41/bfffffafffffbbffffaafffffffffeaffff",
  "ffefffebbfffebg10/eabffbg13/bfffbg20/bg12/7f7f77fffbb3fffbfbffffbbffffbfffbf7g10/bf37f",
  "ff3fff3ffffffbbbffbff77ffffffffb3f7f3fb3g39/bfffffbffffffff6fffff6f7fffffffffefeffffff",
  "fffef7ffffffeffef6effff6ffffffbg19/7fffffbg12/7f7fffffffff7g10/bg24/7fffffff3ffffffffb",
  "ff3ff77g10/77f3fffffbffffff6effff3g11/7aefffffffffaaeg16/eefffeaffffffeffff2ffffag29/7",
  "7fffffb7ffffffeg10/bfffffffffbefef2bfbffbefffffbffffffeag17/eefeafbg14/3bffff3ffeefeff",
  "ffffbfffffbfbfffffffff6f6ffebg11/7fe7f63fb7fbbf37ffffffff7f2fffffeffbg11/bg11/3ffeffeb",
  "fbg15/bffffb3f3ffbefffffe666ffbg11/baaeffffffffaaeefffbafff7b2ffffee6fffafffffffeffbbf",
  "fffaffeg38/6ff6ff666g16/2f6f333f7fbfafefffffffffaeffffff7f3f2ffffffeefff2fefff3fff7bfe",
  "ffbe6g16/bf7ff7ffffff"]

/-- Packed bitset 83 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask83 : Nat := sunMask% [
  "g128/6effffbg11/eefeff3ffffffeg10/2effff7ffbfffffffffefbff3efffffefffffffbffbefaff6ffe",
  "ffffffff7fffff3fffeg23/b3affabbfffff3ag11/effff3fffff3ffffffeffbfffffff3ffffbffffbffff",
  "ffffeffeffffffbffffbg12/7f6g21/7f7fffffeg20/7ffffffffeffeff7ffffffff7ff7fffffffff7f6ff",
  "7g12/7ffffffff6ff7ff6ffbg17/3ff7ffeff6ffaffeff7ff6fffff6f76ffffffffeff2ff6fffffef7g24/",
  "3ff7f7ffffff7ff7g10/bfffffffff3fb7ffffffffbff7ffffffff7g35/bfffffbfffff7f77ffffffff7f7",
  "fffbf3g27/bfb6faffffffbfbg11/3fffffffffeg13/77ffaffefbbffefag26/3ffbg12/7fbg11/a6f2fff",
  "fffffafffffffff7g19/eefafffffffffef37f6ff2fffef2g17/bg13/7f7g15/7f7f7fffffffff7g10/b7g",
  "21/7fffff7fff7fffffbfffffffff7f7fffffffff7ffffbffb6fffff6ff6ffbg14/effffffffbff6g17/7f",
  "feg14/effeffeffffffffaffeg14/bfffffbg139/bg10/bfffbg41/bfbfffffbffffbg23/bbffffbbfffbf",
  "ff6fffefefe3fbfffffffff36bffaffffffa6f6g15/6e6g13/b6ff6fffffefbffeeffffffff6ff6fefffff",
  "f37g10/7ff7ff7f77g14/3fbff7ffffffbf37g15/b77g14/3b37ffffffff3f7ff3ffffffff77f7ffffff7f",
  "ffff7f7g34/3f7ffbff7g33/7f7fff7g10/bbfffffff7ffffffffb3ffffbg35/bfbg10/bbffffbg11/bg10",
  "/bbbfffbbg11/bg16/bg25/bfffffffffbbg16/bbbffffbbg39/bbbg15/bbg10/eg23/bffff2bfffffbeff",
  "ffbg12/7fff7f2g17/7fff7ffffffe2fffffffff6ffffffb7ffffbbg15/eg17/effffffbfffffbbg17/ag2",
  "1/bbffffafaffffeg11/bbffffbbfffbg24/77f7f7ffffffb337ffffffff7ff7g20/3fffffbffff3bfffff",
  "bg17/3377f37ffffffff7g21/6fffffff7ffag12/ef7fffaf7fff2g10/a2ffffe7g10/aaffffeg11/bbg41",
  "/bfffffafffffbbffffaafffffffffeaffffffefffebbfffebg10/eabffbg13/bfffbg20/bg12/7f7f77ff",
  "fbb3fffbfbffffbbffffbfffbf7g10/bf37fff3fff3ffffffbbbffbff77ffffffffb377f3fb3g36/7ffbff",
  "fffbffffffff6fffff6f7fffffffffefefffffffffef7ffffffeffef6effff6ffffffbg19/7fffffbg12/7",
  "f7fffffffff7g10/3g24/7fffffff3ffffffffbff3ff77f7ffffffff77f3fffffbffffff66ffff3g11/7ae",
  "fffffffffaaeg16/eefff6affffffeffff2ffffag29/77fffffb7ffffffeg10/bfffffffffbefef2bfbffb",
  "efffffbffffffeag17/eefeafbg14/3bffff3ffeefeffffffbfffffbfbfffffffff6f6ffebg11/7fe7f63f",
  "37fbbf37ffffffff7f2fffffeffbg11/bg11/3ffeffebfbg15/bffffb3f3ffbefffff6666ff3g11/baaeff",
  "ffffffaaeefffbafff7b2ffffe66fff2fffffffeffbbffffaffeg38/6ff6ff666g16/2f6f333f7fbfaf6ff",
  "fffffffaeffffff7f3f2ffffffeefff2fefff3fff7bfeffbe6fff7g12/3f7ff7ffffff"]

/-- Packed bitset 84 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask84 : Nat := sunMask% [
  "g128/6eg16/eefefffffffffeg10/6effff7ffbfffffffffefbff7efffffefffffffbfffefaff6ffefffff",
  "fff7fffffffffeg25/effebbfffff3ag11/effff7g15/bfffffff3g18/effeffffffbffffbg14/6g21/7f7",
  "fffffeg20/7ffffffffeffeff7g11/7fffffffff7f6g15/7ffffffff6ff7ff7g20/3ff7ffeff7ffafffff7",
  "ff6fffffeff6g11/3ff6fffffeg26/3ff7ffffffff7ff7g22/b7ffffffffbg47/bfffffbg17/7f7fffbfbg",
  "149/a6f2ffffffffag29/eefafffffffffef3ffeffafffefag17/bg13/7f7g15/7fff7fffffffff7g10/bg",
  "22/7fffffffff7fffffbfffffffff7f7fffffffff7ffffbffb7fffff7ff6g17/eg47/efffffeffffffffbf",
  "feg14/bfffffbg150/bfffbg41/bfbfffffbffffbg24/bffffbffffbfff7fffefefeg13/6fffaffffffa6f",
  "6g15/6f6g13/b6ff6fffffefbfffeffffffff6ff6feffffff37g10/7ff7g22/bff7ffffffbfb7g16/7g15/",
  "bb37ffffffffbf7ff7ffffffff77f7g12/7g36/bg76/bbffffbg35/bg30/bg10/bbffffbbg28/bg53/bfff",
  "ffffbg39/bfbg15/bg40/2g25/7fff7f2g17/7g11/efffffffff6g29/eg17/eg31/eg27/eg55/7f7f7ffff",
  "ffb3f7g11/7g26/bffffbbfffffbg17/bf77f3fffffffff7g29/7ffbg20/7fff3g10/b3fffff7g10/bg60/",
  "bfffffafffffbbffffaag10/bffffffefffebbfffebg10/eebffbg13/bfffbg35/7ff7g28/7g12/7ffff7f",
  "ff7g14/7g10/7fff7ff7g39/bfffffbffffffff6fffff6f7g21/ef7ffffffeffefefffff7ffffffbg19/7g",
  "18/7f7fffffffff7g43/3g11/bff77g10/77f3fffffbffffff6eg28/aaeg16/eefffeaffffffeffff2ffff",
  "ag29/77ffffff7ffffffeg23/ef2ffbfffefffffbfffffffag17/eeffffbg14/3bffffbg12/bfffffbfbff",
  "fffffffefeffeg18/bfbfffbfbg11/afffffeffbg11/bg11/bffeffebfbg21/bfbffbffffffe666g15/aae",
  "ffffffffafeefffbafff7b6ffffeeefffafffffffeffbbffffaffeg41/6g21/ef6fbf3f7fffafeffffffff",
  "fafffffffffbf6fffffffefff2fefff3fffffffffbg30/"]

/-- Packed bitset 85 in the quad geo6r09neg z certificate. -/
noncomputable def certificateQuadGeo6R09NegZMask85 : Nat := sunMask% [
  "g147/efefffffffffeg11/efffffffbfffffffffefbfffeg13/bfffefafffffeg43/3fffebbfffff3g17/3",
  "g15/bfffffff3ffffbffffbg11/effffffbffffbg36/7g28/7g11/eg24/7ffff7g12/7g11/7ff7g23/7fff",
  "ff6ffaffeff7ff6fffff7ff6ffffffffeff2ff6g32/bff7ffffffff7g23/bg59/bfffffbg17/7fffffbg15",
  "2/7f2g41/ag11/37ffff2fffffag17/bg13/7f7g15/7fff7fffffffff7g11/7g21/7fffffffff7fffffbff",
  "fffffff7f7fffffffff7g14/7ff7g17/eg29/7g17/eg14/bffeg14/bfffffbg150/bfffbg41/bfbfffffbf",
  "fffbg23/bfffffbbfffbg24/36fffefffffff6feg15/7f7g13/b6ff6fffffffbfffeffffffff6ff6feffff",
  "ff37g10/7fffff7ff7g14/3g14/7g32/3bf7ffffffff3ffff3fffffffff7f7g12/7g36/bf7fffff7g33/7f",
  "7fff7g10/bbfffffff7ffffffffb7ffffbg35/bg12/bg28/bbffffbg12/bg16/bg35/bbg16/bbfffffbg40",
  "/bbg16/bbg39/2fffffffeg23/6g17/7g11/bfffffffff6fffffff7g39/eg13/bg39/bbffffag18/bbffff",
  "bbg28/77f7f7fffffff3f7g11/7g20/3fffffbfffffbfffffbg17/b3f7f7g39/7g21/bf7fff6g10/a2ffff",
  "f7g16/eg11/bg42/bfffffafffffbfffffeg10/eeg10/ebfffffbg29/bfffbg35/7fffffffbg17/bfffff7",
  "g10/bg17/bbfffbg12/b3fff3fbg46/bffffffff6fffff7f7fffffffffefeg11/7ffffffeffefefffff7ff",
  "ffffbg38/7f7fffffffff7g35/7fffffff3g11/bfff7g11/7f3fffffbffffff7g30/bg22/eg12/3ffffbg2",
  "9/77fffffbg28/befefbfffffbffffffbffffffeg19/eg19/bbffffbg12/bfffffbg11/7g23/3ffffbg12/",
  "7g10/bg11/bg11/3fffffebg23/3ffffbfffffff7f7g14/bbg17/bfffffbg22/bbg71/af6fff3f7fffafef",
  "ffffffffafffffff7fff6fffffffefff2fffff3g40/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R09NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R09NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R09NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R09NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R09NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R09NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R09NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R09NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R09NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R09NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R09NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R09NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R09NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R09NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R09NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R09NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R09NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R09NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R09NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R09NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R09NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R09NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R09NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R09NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R09NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R09NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R09NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R09NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R09NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R09NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo6R09NegZMask30
private noncomputable def m30 : Nat := certificateQuadGeo6R09NegZMask31
private noncomputable def m31 : Nat := certificateQuadGeo6R09NegZMask32
private noncomputable def m32 : Nat := certificateQuadGeo6R09NegZMask33
private noncomputable def m33 : Nat := certificateQuadGeo6R09NegZMask34
private noncomputable def m34 : Nat := certificateQuadGeo6R09NegZMask35
private noncomputable def m35 : Nat := certificateQuadGeo6R09NegZMask36
private noncomputable def m36 : Nat := certificateQuadGeo6R09NegZMask37
private noncomputable def m37 : Nat := certificateQuadGeo6R09NegZMask38
private noncomputable def m38 : Nat := certificateQuadGeo6R09NegZMask39
private noncomputable def m39 : Nat := certificateQuadGeo6R09NegZMask40
private noncomputable def m40 : Nat := certificateQuadGeo6R09NegZMask41
private noncomputable def m41 : Nat := certificateQuadGeo6R09NegZMask42
private noncomputable def m42 : Nat := certificateQuadGeo6R09NegZMask43
private noncomputable def m43 : Nat := certificateQuadGeo6R09NegZMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo6R09NegZMask45
private noncomputable def m44 : Nat := certificateQuadGeo6R09NegZMask46
private noncomputable def m45 : Nat := certificateQuadGeo6R09NegZMask47
private noncomputable def m46 : Nat := certificateQuadGeo6R09NegZMask48
private noncomputable def m47 : Nat := certificateQuadGeo6R09NegZMask49
private noncomputable def m48 : Nat := certificateQuadGeo6R09NegZMask50
private noncomputable def m49 : Nat := certificateQuadGeo6R09NegZMask51
private noncomputable def m50 : Nat := certificateQuadGeo6R09NegZMask52
private noncomputable def m51 : Nat := certificateQuadGeo6R09NegZMask53
private noncomputable def m52 : Nat := certificateQuadGeo6R09NegZMask54
private noncomputable def m53 : Nat := certificateQuadGeo6R09NegZMask55
private noncomputable def m54 : Nat := certificateQuadGeo6R09NegZMask56
private noncomputable def m55 : Nat := certificateQuadGeo6R09NegZMask57
private noncomputable def m56 : Nat := certificateQuadGeo6R09NegZMask58
private noncomputable def m57 : Nat := certificateQuadGeo6R09NegZMask59
private noncomputable def m58 : Nat := certificateQuadGeo6R09NegZMask60
private noncomputable def m59 : Nat := certificateQuadGeo6R09NegZMask61
private noncomputable def m60 : Nat := certificateQuadGeo6R09NegZMask62
private noncomputable def m61 : Nat := certificateQuadGeo6R09NegZMask63
private noncomputable def m62 : Nat := certificateQuadGeo6R09NegZMask64
private noncomputable def m63 : Nat := certificateQuadGeo6R09NegZMask65
private noncomputable def m64 : Nat := certificateQuadGeo6R09NegZMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo6R09NegZMask67
private noncomputable def m65 : Nat := certificateQuadGeo6R09NegZMask68
private noncomputable def m66 : Nat := certificateQuadGeo6R09NegZMask69
private noncomputable def m67 : Nat := certificateQuadGeo6R09NegZMask70
private noncomputable def m68 : Nat := certificateQuadGeo6R09NegZMask71
private noncomputable def m69 : Nat := certificateQuadGeo6R09NegZMask72
private noncomputable def m70 : Nat := certificateQuadGeo6R09NegZMask73
private noncomputable def m71 : Nat := certificateQuadGeo6R09NegZMask74
private noncomputable def m72 : Nat := certificateQuadGeo6R09NegZMask75
private noncomputable def m73 : Nat := certificateQuadGeo6R09NegZMask76
private noncomputable def m74 : Nat := certificateQuadGeo6R09NegZMask77
private noncomputable def m75 : Nat := certificateQuadGeo6R09NegZMask78
private noncomputable def m76 : Nat := certificateQuadGeo6R09NegZMask79
private noncomputable def m77 : Nat := certificateQuadGeo6R09NegZMask80
private noncomputable def m78 : Nat := certificateQuadGeo6R09NegZMask81
private noncomputable def m79 : Nat := (sunMask% ["g3600/"])
private noncomputable def m80 : Nat := certificateQuadGeo6R09NegZMask82
private noncomputable def m80c0 : Nat := certificateQuadGeo6R09NegZMask83
private noncomputable def m81 : Nat := certificateQuadGeo6R09NegZMask84
private noncomputable def m82 : Nat := certificateQuadGeo6R09NegZMask85
private noncomputable def m83 : Nat := (sunMask% ["g3600/"])
private noncomputable def m84 : Nat := (sunMask% ["g3600/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [16, 90900, 9121, 27585, 108, 144237, 50726, 27782, 119941, 98396, 178, 143027, 249193, 9372,
    83099, 80533, 9266, 127146, 30012, 29891, 48163, 22490, 242786, 27936, 63355, 9523, 219474,
    38306, 76207, 242821, 22923, 163069, 267318, 9686, 137200, 131345, 37583, 90954, 246965,
    302001, 203562, 120140, 120084, 183166, 265237, 256880, 9840, 134827, 170159, 151935, 55182,
    134071, 153122, 143054, 170099, 10121, 1184, 80804, 54529, 81036, 30139, 64634, 55811, 51145,
    230677, 91925, 55881, 188681, 37594, 91740, 23951, 64238, 296417, 27894, 23861, 10047, 118908,
    161565, 183013, 258534, 183504, 265253, 31392, 248693, 55709, 129447, 31813, 302539, 261263,
    225020, 80437, 76529, 127563, 76838, 250452, 196359, 261441, 241055, 247012, 55468, 41341,
    82190, 51161, 248908, 143117, 240247, 64388, 197431, 23522, 134897, 48444, 1413, 10869,
    131776, 155296, 224960, 28380, 104524, 27740, 23708, 55900, 23120, 114350, 50992, 160492,
    91761, 80797, 109728, 64331, 55755, 134619, 76771, 265775, 104998, 251122, 155660, 65170,
    232669, 272476, 41562, 222341, 170579, 171098, 293939, 173382, 171124, 53317, 133645, 137473,
    56801, 4376, 65446, 195329, 38834, 56585, 57895, 262321, 137823, 121217, 12463, 293955,
    176502, 28585, 80828, 307459, 34536, 243254, 98808, 154208, 137977, 226247, 119104, 207056,
    161244, 200215, 114227, 258603, 170568, 65247, 89745, 80657, 1847, 247072, 243277, 225757,
    184190, 147239, 243418, 42102, 87394, 2557, 32233, 249340, 2649, 57836, 83680, 42179, 251731,
    188953, 24433, 152119, 134991, 297387, 252348, 201465, 29065, 50399, 202496, 173518, 127854,
    316763, 173815, 121595, 309697, 175714, 57966, 232708, 295152, 251779, 161680, 198244, 58838,
    93825, 58441, 221834, 39535, 173870, 86097, 211856, 148058, 165650, 112846, 220242, 53485,
    293856, 293983, 3026, 110263, 4173, 4186, 294992, 145040, 253115, 78608, 123182, 24826,
    270162, 66339, 225189, 195541, 112997, 235847, 12931, 25033, 272965, 92540, 137627, 243229,
    92574, 92073, 89738, 37354, 171071, 66486, 2296, 56240, 313371, 78071, 12244, 290826, 65356,
    261725, 303293, 266319, 297312, 257375, 2088, 220067, 145812, 163238, 65980, 224455, 127815,
    143155, 11945, 12430, 307474, 189114, 231494, 234928, 84201, 250329, 104021, 281807, 200269,
    270958, 3659, 43408, 119132, 93118, 4530, 118255, 3708, 143239, 93172, 138193, 260895, 224081,
    115262, 106203, 226464, 49700, 50464, 121697, 106296, 84281, 121726, 114653, 177004, 290656,
    78451, 211904, 121793, 219856, 42738, 138975, 115384, 66215, 249439, 66230, 291029, 67119,
    33781, 52115, 81484, 188743, 67204, 243399, 203810, 177426, 152256, 251836, 35026, 102773,
    206412, 166640, 15544, 293284, 263013, 33813, 24965, 49757, 102566, 68466, 136659, 207345,
    115603, 293221, 24234, 219914, 82294, 215959, 92591, 89953, 349949, 3301, 65260, 31546,
    258422, 84132, 165313, 101032, 197455, 58181, 260769, 106082, 192334, 32028, 148303, 186265,
    289264, 14649, 324459, 166311, 52012, 87550, 66922, 3874, 132076, 138926, 163645, 59032,
    25740, 29199, 43589, 257929, 24696, 118336, 211372, 4128, 13716, 252475, 123147, 190321,
    176685, 152092, 300144, 68342, 29373, 284633, 92501, 216137, 283163, 4344, 236119, 39211,
    122252, 159235, 192352, 216181, 138938, 223740, 136302, 290172, 15058, 69317, 342759, 241761,
    148545, 263581, 156969, 216370, 240490, 267027, 312690, 358354, 300688, 100139, 341913,
    287419, 201027, 359068, 103068, 69558, 171742, 49760, 210956, 265498, 329957, 308937]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [295322, 87798, 16168, 209464, 227336, 148723, 253736, 16232, 300751, 184361, 349402, 70106,
    300778, 257422, 44283, 53592, 49092, 350499, 300789, 157074, 198616, 154630, 216702, 318781,
    319394, 192953, 300822, 252494, 192979, 300838, 16741, 300863, 167482, 309000, 335585, 227762,
    296655, 334478, 216892, 167552, 167585, 266182, 102289, 300867, 313427, 70499, 186671, 116932,
    84617, 257305, 29448, 213881, 291459, 333071, 174365, 139940, 204355, 300392, 163801, 149517,
    300908, 297234, 220621, 190606, 227959, 101999, 313296, 54253, 44805, 117061, 132689, 228078,
    359451, 295561, 271581, 300947, 182362, 266483, 178896, 328447, 291878, 270630, 268321,
    209633, 208468, 289497, 249863, 71543, 45336, 6610, 345691, 149781, 332083, 146404, 217278,
    259458, 193631, 6969, 220726, 350619, 224260, 306644, 301033, 132798, 135528, 84776, 304974,
    174462, 167950, 301078, 301768, 128852, 217445, 135562, 7228, 193759, 45674, 289625, 323723,
    228433, 182442, 283423, 179026, 134726, 285888, 26575, 323121, 347796, 290452, 301139, 357567,
    100195, 298463, 298467, 288146, 285976, 18152, 212751, 187191, 7340, 289736, 230236, 254540,
    174609, 46035, 174639, 248079, 103238, 26628, 7578, 283552, 187284, 275533, 332702, 152812,
    217806, 124434, 303678, 150337, 301178, 168473, 289817, 270810, 295756, 308088, 150557,
    286158, 359137, 60912, 245606, 252070, 249987, 271973, 153075, 61026, 8045, 79660, 311294,
    297081, 314201, 358043, 311612, 301212, 228887, 61217, 299952, 288272, 194145, 179695, 311304,
    143752, 264401, 310820, 204976, 96795, 8351, 205000, 61496, 264502, 330055, 334309, 168840,
    265621, 239481, 332737, 8582, 301237, 301270, 266356, 329617, 301286, 35441, 134460, 310263,
    194271, 46958, 85026, 353402, 319685, 190965, 332198, 340082, 313531, 179934, 301365, 245909,
    351272, 174930, 311506, 285020, 298960, 293763, 182678, 301402, 97220, 130823, 180093, 245975,
    97328, 294959, 221219, 97379, 175009, 301415, 180146, 142051, 205393, 33341, 188210, 40039,
    97646, 99471, 74279, 310364, 142145, 282759, 352809, 255371, 327492, 234594, 360103, 282425,
    180565, 310393, 296269, 224299, 194735, 142312, 176155, 301491, 242627, 172537, 314411, 74663,
    246557, 299185, 126572, 250240, 85180, 86249, 237620, 27223, 342040, 332297, 153898, 29670,
    27259, 322754, 240018, 255771, 248581, 281605, 102145, 142652, 181084, 205568, 255853, 286727,
    301568, 297359, 246714, 80081, 188430, 246749, 333528, 265730, 111822, 335431, 319924, 142788,
    169737, 142821, 142858, 33451, 35248, 50162, 75197, 293096, 133516, 117653, 301616, 246820,
    151842, 310879, 142950, 263152, 295066, 169890, 169923, 48140, 103746]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [37172, 40775, 90912, 75458, 29847, 127018, 54811, 27488, 52751, 82, 37830, 63118, 29825, 75473,
    9076, 49498, 27473, 29874, 80193, 38284, 103773, 22655, 164316, 98415, 119871, 50909, 27575,
    27772, 54877, 229978, 109571, 435, 40914, 48214, 91437, 127325, 27620, 113784, 53924, 118895,
    38348, 63285, 55055, 22692, 63177, 54899, 103794, 91482, 224958, 91441, 31500, 102378, 232532,
    54579, 184824, 133629, 237272, 99606, 305895, 231396, 85835, 267253, 315095, 10655, 37329,
    85335, 170228, 86031, 76685, 297361, 28132, 104951, 84077, 257064, 779, 33555, 197262, 173110,
    63763, 51114, 215170, 164683, 202462, 263221, 85428, 9950, 41008, 164695, 23352, 99616, 76042,
    55806, 266921, 170362, 188688, 223607, 129517, 53079, 252298, 80754, 55791, 54051, 10854,
    81071, 41298, 86716, 219758, 98782, 65652, 77428, 94193, 171500, 82200, 136673, 28034, 23672,
    100964, 219592, 64034, 41392, 56178, 944, 41522, 164904, 98653, 117950, 65704, 53060, 24342,
    185888, 128102, 183220, 196632, 41728, 263249, 236008, 65580, 104716, 41767, 101070, 14220,
    166322, 231518, 177494, 41821, 36081, 289289, 12699, 130379, 133786, 338094, 317297, 106739,
    90391, 68394, 15112, 297565, 24935, 122834, 77824, 284818, 118152, 14135, 80490, 23845, 63994,
    114159, 48343, 170429, 248752, 236826, 147200, 188871, 102597, 265349, 77266, 117972, 147069,
    160568, 28988, 25261, 266076, 286862, 80698, 137739, 173441, 272339, 57057, 100025, 131508,
    241246, 112184, 104747, 263347, 250505, 222571, 186045, 122211, 250467, 43398, 68519, 247577,
    248986, 36041, 112708, 234958, 33763, 138231, 101798, 225149, 101813, 165759, 106357, 198311,
    53198, 249418, 238225, 278617, 216083, 67193, 42885, 39101, 85982, 263461, 221642, 248750,
    106816, 112981, 66411, 155987, 261523, 289216, 4798, 90445, 115624, 43067, 4327, 161988,
    207792, 221883, 265510, 214123, 87820, 313381, 253785, 256973, 313902, 107399, 167319, 253900,
    192973, 195652, 107509, 119652, 52285, 113250, 342140, 44681, 197317, 160074, 162093, 116994,
    54235, 289930, 313126, 283897, 282274, 332442, 275810, 296041, 143798, 351556, 311496, 110937,
    142356, 312869, 324129, 325250, 21409, 199716, 267219, 108891, 151750, 313607, 265034, 318667,
    80039, 353248, 312922, 252259, 229847, 169788, 21872, 356157, 40741, 279653, 297285]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [75396, 22369, 75452, 48196, 85365, 34746, 111939, 708, 143018, 103405, 75858, 793, 940, 38159,
    76514, 127002, 33569, 82060, 155670, 101087, 89974, 252536, 206052, 214967, 260706, 100912,
    38199, 89379, 252454, 155845, 146885, 104640, 296880, 4750, 13873, 220372, 313035, 83174,
    80359, 49542, 236688, 243062, 82229, 900, 253155, 309674, 81287, 37705, 130540, 154328,
    122396, 222492, 105584, 153207, 156369, 156654, 171646, 171702, 92469, 290187, 14047, 332849,
    58664, 135381, 148599, 253658, 84538, 70364, 113271, 26710, 311319, 260179, 317224, 313736,
    74504]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [22261, 22350, 75396, 22369, 75452, 30034, 34746, 38371, 80231, 214893, 48196, 143018, 83188,
    22565, 80359, 76260, 155670, 191738, 170160, 214967, 100912, 243014, 41137, 65068, 54644,
    30413, 68200, 4750, 220372, 159660, 80748, 243062, 153575, 41203, 219637, 82229, 38199,
    155851, 146891, 81287, 197740, 11395, 262350, 153207, 171646, 92469, 290187, 106801, 14047,
    58664, 70364, 113271, 162057, 345989, 260179, 47146, 79830, 277543, 317907, 313736, 337435]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [54795, 22261, 75402, 37565, 22369, 48196, 22612, 48227, 34746, 85365, 708, 104431, 88458,
    127002, 940, 38159, 38371, 75715, 111939, 103405, 76514, 290781, 252454, 104113, 206052,
    127221, 75874, 40453, 38199, 89379, 49913, 65068, 89974, 104640, 12743, 13873, 313035, 49542,
    56208, 236688, 219637, 82235, 129958, 253155, 155845, 309674, 25216, 81287, 156654, 166481,
    106662, 162561, 253658, 84538, 247838, 311319, 277543, 266617]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [22261, 75396, 99559, 9441, 48196, 30034, 48227, 38371, 50768, 214893, 793, 9245, 75715, 82060,
    54018, 104113, 127221, 49913, 252454, 191738, 31254, 75874, 40453, 114171, 152018, 10385,
    65068, 89974, 104640, 4750, 313035, 9288, 56208, 243062, 153575, 219637, 82229, 25216, 200907,
    262350, 297654, 127678, 68200, 156369, 171646, 106801, 38209, 57544, 14047, 162561, 237341,
    135381, 113271, 162057, 345989, 283982, 260179, 79830]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [22261, 75396, 37830, 63118, 29847, 80193, 82, 119871, 50909, 50768, 49498, 27575, 40914, 91482,
    48214, 91427, 219453, 27473, 98415, 54840, 199, 29874, 22772, 80231, 54899, 104113, 9227,
    9245, 91441, 50815, 262, 214893, 54937, 82060, 435, 103773, 109520, 27628, 119813, 22565,
    48196, 9288, 229978, 30034, 38348, 22655, 127325, 38371, 38295, 164316, 82156, 118895, 55055,
    31095, 219518, 40963, 85335, 230840, 22965, 41008, 252298, 170051, 9950, 170191, 188688,
    203578, 223570, 76685, 170160, 100797, 37329, 214913, 173110, 10107, 82229, 54018, 31500,
    23629, 10655, 82200, 64034, 10084, 793, 100896, 155508, 86031, 105082, 55959, 155276, 164683,
    1218, 257064, 153575, 170362, 1628, 64140, 971, 80490, 56120, 87362, 104975, 99616, 76042,
    243014, 265749, 12699, 191738, 237341, 104951, 113793, 144859, 152018, 266921, 87095, 34527,
    11025, 129517, 64764, 165175, 2194, 159027, 98768, 155851, 272823, 114316, 284163, 163320,
    130379, 131543, 13630, 119768, 53491, 128558, 171500, 89810, 303419, 133786, 78581, 68200,
    249151, 90391, 67496, 134324, 284826, 135381, 103496, 80748, 51673, 28034, 91011, 51114,
    215142, 23352, 23672, 127989, 23254, 41203, 81071, 114159, 263221, 64403, 213734, 165214,
    98653, 24342, 326510, 226366, 2479, 248771, 25210, 146475, 133721, 243468, 56417, 155893,
    137774, 173441, 87186, 41728, 114322, 28266, 263249, 101610, 14220, 67866, 121690, 152214,
    53198, 42704, 68136, 238225, 115369, 177035, 263482, 224188, 67193, 14871, 265439, 203370,
    305911, 94020, 171646, 67266, 152280, 171650, 181811, 24892, 148223, 248750, 68865, 15112,
    132166, 220372, 14095, 305270, 166669, 123299, 261523, 14133, 243062, 76330, 120614, 219637,
    56178, 80604, 248752, 147200, 210615, 164904, 265349, 77266, 54644, 147069, 242243, 1825,
    81191, 207214, 66519, 267354, 261478, 101545, 102871, 83492, 100310, 222035, 57786, 28988,
    197809, 128102, 154295, 272339, 51864, 131508, 81320, 203332, 65580, 112184, 123004, 13554,
    101798, 114634, 262350, 14715, 225149, 135288, 301664, 148135, 123042, 154383, 249418, 138311,
    278617, 127678, 68804, 216083, 186295, 39101, 85982, 177663, 138809, 106801, 112983, 14047,
    135352, 43067, 58664, 77924, 116175, 171793, 44097, 261322, 216523, 273181, 302265, 70364,
    248819, 70419, 107632, 44681, 352558, 363063, 160074, 26229, 257990, 295049, 340194, 6695,
    59905, 313465, 149865, 361308, 302397, 208609, 298239, 344536, 360139, 149983, 320962, 278828,
    245194, 357460, 46216, 168500, 32970, 311670, 72568, 199075, 299975, 125187, 46682, 264536,
    308266, 168818, 8552, 283897, 205045, 302316, 164164, 344913, 282274, 158670, 96946, 332442,
    288962, 296041, 163972, 61836, 9018, 311496, 37056, 47550, 199669, 307121, 142356, 200695,
    312869, 151582, 299157, 267219, 108891, 136035, 265011, 265034, 118804, 169619, 252257,
    344760, 201270, 246780, 85246, 88344, 279653, 29787]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [37172, 52751, 75473, 22350, 75452, 9076, 29825, 75458, 127018, 109571, 103794, 113821, 83188,
    232532, 242858, 184824, 75826, 10903, 41137, 53924, 27772, 297361, 202462, 224958, 31477,
    242802, 113784, 225844, 103992, 23591, 31448, 237272, 23577, 231396, 23845, 64177, 54579,
    154062, 223607, 65068, 236826, 53079, 30413, 77428, 36081, 105562, 159660, 80754, 55806,
    63994, 240210, 80496, 170429, 219758, 243130, 155670, 121356, 138030, 243328, 196632, 57057,
    128141, 121512, 81287, 197740, 236008, 263347, 33763, 51526, 243628, 253206, 165759, 198311,
    166407, 106739, 92469, 221642, 84388, 106816, 297565, 77824, 160689, 4798, 115624, 118152,
    147759, 293930, 214123, 266329, 253900, 263907, 294123, 113271, 313736, 325250, 199749,
    302457, 255655, 318667, 80039, 312922, 337435, 199998, 229847, 219284, 356157, 297285]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [43, 29813, 75439, 52, 52751, 127135, 22350, 91407, 29825, 103794, 99536, 80281, 37844, 113821,
    242858, 104424, 31477, 41137, 242802, 103992, 23591, 75826, 91759, 243091, 23577, 33629,
    22509, 63504, 31448, 219576, 243119, 196747, 86701, 196286, 30413, 30108, 159516, 39718,
    121883, 160689, 25973, 159660, 173312, 252683, 11114, 170388, 83344, 80496, 243233, 176455,
    12132, 128020, 120956, 260863, 243328, 137389, 65458, 121171, 234958, 166322, 171352, 51526,
    243628, 272871, 130002, 106403, 78518, 68172, 24935, 30309, 25990, 147759, 293930, 214123,
    207963, 273218, 94736, 81776, 306596, 209669, 312383, 310063, 53707, 61768, 302365, 210589,
    126721, 279647]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [37172, 54811, 52751, 9076, 127135, 75458, 127018, 109571, 33629, 48227, 9441, 232532, 172803,
    31172, 184824, 297361, 146692, 127221, 231396, 53924, 27772, 224958, 49913, 251585, 63285,
    22692, 197262, 31254, 301661, 237272, 223607, 63763, 84077, 54579, 170135, 236826, 53079,
    36081, 56208, 23845, 222235, 63994, 89711, 170388, 779, 219758, 93563, 42019, 176455, 53060,
    160568, 138030, 336786, 121512, 35952, 77428, 241246, 41767, 234958, 33763, 253206, 198311,
    32484, 106739, 221642, 106816, 122827, 297565, 24935, 122834, 115624, 118152, 4327, 293930,
    214123, 178190, 253900, 197317, 279504, 316580, 61768, 110937, 325250, 255655, 80039, 194895,
    229847, 339665, 40741, 297285]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [37172, 43, 29813, 52, 127135, 91407, 35277, 22350, 75458, 37844, 127018, 127221, 297361, 23591,
    33629, 82213, 104424, 99945, 75826, 223607, 196747, 31477, 41137, 103477, 159516, 9441, 63504,
    31335, 109976, 236826, 105562, 122827, 159660, 173312, 56208, 98597, 76137, 54579, 48473,
    243233, 176455, 138030, 65458, 121512, 234958, 131429, 48762, 51526, 243628, 114605, 130002,
    106403, 78518, 112896, 84388, 39718, 122834, 276458, 25973, 147759, 293930, 184329, 178176,
    207963, 273218, 70640, 81776, 53707, 61768, 313736, 318115, 279647, 182955]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [37172, 54795, 90916, 75458, 127018, 82, 37565, 63118, 37830, 9076, 80193, 49498, 22428, 54867,
    169966, 27473, 75629, 63158, 91427, 48214, 48227, 103773, 127103, 109571, 55055, 235487,
    91441, 33555, 9441, 50224, 127325, 31111, 38371, 22612, 199, 9227, 27772, 75715, 231396,
    53924, 9500, 22692, 38348, 63285, 75858, 241175, 100832, 127221, 224958, 88458, 31500, 99606,
    75746, 22664, 31254, 301661, 184824, 133629, 267253, 146692, 305895, 251585, 55077, 137233,
    197262, 275217, 279725, 54018, 37329, 10385, 9950, 82131, 223607, 86031, 120387, 129496,
    290781, 170135, 54899, 100750, 297369, 99616, 315095, 31095, 173110, 56208, 104951, 87362,
    63763, 872, 104304, 76598, 28034, 40453, 219625, 114171, 170362, 89711, 196720, 49913, 226273,
    65652, 136673, 56237, 55791, 219592, 134935, 56168, 23899, 219637, 81071, 64035, 1754, 209230,
    41522, 211297, 121358, 51239, 196812, 153268, 200825, 114322, 101589, 65580, 13104, 137570,
    88750, 41821, 265401, 171500, 222604, 130564, 225844, 129564, 100964, 236622, 64357, 219758,
    93563, 98653, 265349, 77266, 104640, 53060, 24342, 147444, 82613, 138030, 146475, 247397,
    56417, 302079, 185568, 320539, 77428, 101070, 104747, 14220, 4480, 357035, 234958, 243624,
    289289, 53198, 3015, 238145, 127895, 78555, 133786, 241007, 305911, 283150, 13873, 177441,
    177663, 24892, 221642, 68394, 15112, 90409, 67450, 14074, 118152, 23845, 55806, 64706, 98786,
    154160, 147200, 89974, 210615, 42019, 207039, 65704, 147069, 50336, 185888, 25216, 220052,
    28988, 266076, 258880, 11725, 196632, 35778, 100023, 131508, 11331, 236008, 241246, 112184,
    41767, 210758, 122211, 14510, 14563, 77579, 136737, 128344, 315202, 247577, 240300, 78354,
    166322, 166845, 138231, 130088, 101798, 328069, 253206, 225149, 12699, 13630, 198311, 66963,
    225046, 105562, 249418, 89810, 137894, 147695, 12743, 156369, 39101, 85982, 248784, 222064,
    172913, 118947, 90391, 106801, 106816, 112981, 122827, 251101, 38209, 57546, 162561, 237331,
    202646, 113017, 59134, 210252, 57608, 165133, 4327, 88585, 105903, 207779, 351598, 250399,
    99164, 118538, 44076, 167075, 280013, 116175, 332351, 116242, 178175, 178190, 69962, 69998,
    157028, 26061, 256973, 157053, 84555, 302265, 116609, 192973, 227497, 107509, 350101, 167447,
    267991, 295391, 81672, 238735, 70419, 301712, 342140, 157220, 5863, 280257, 259358, 163837,
    247838, 168600, 125207, 150695, 322593, 130754, 206894, 302316, 33123, 282274, 183743, 47146,
    35487, 194390, 97259, 163974, 304998, 351556, 8947, 206907, 237842, 142095, 188252, 260427,
    234562, 324427, 214227, 287070, 184516, 267302, 199716, 135984, 108891, 142466, 80039, 248533,
    281361, 301936, 229847, 142772, 339665, 21886, 48111, 169909]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22261, 75402, 54811, 27488, 22369, 38284, 75473, 52751, 29825, 22655, 27620, 103794, 40915,
    119871, 143019, 55188, 118895, 49542, 164316, 229978, 103405, 708, 104431, 225909, 10655,
    172803, 111939, 237272, 940, 65204, 104113, 206052, 127346, 215170, 236688, 226168, 63955,
    153575, 232617, 12509, 132157, 313035, 113784, 82200, 100938, 164695, 98524, 1429, 76443,
    63988, 89379, 129517, 156036, 137992, 155845, 104625, 53079, 76911, 39275, 170707, 173441,
    159600, 248750, 81625, 4840, 253658, 221883, 253785, 161023, 302192, 162093, 311319, 125402,
    277543, 266617, 151750, 252259]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22261, 54811, 27488, 38284, 52751, 27575, 22655, 127135, 48196, 119871, 50768, 63363, 50909,
    9506, 40914, 164316, 118895, 99559, 214893, 229978, 49542, 435, 27620, 237272, 170228, 10655,
    104113, 30034, 113784, 214913, 76042, 65204, 82200, 85335, 164695, 215170, 153575, 76685,
    92618, 33763, 64689, 63955, 127989, 54051, 129517, 170429, 336461, 41728, 35952, 238225,
    219889, 297654, 67139, 67193, 175619, 42885, 248750, 253658, 88785, 221883, 87820, 8552,
    332442, 252259]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22330, 27510, 54811, 75402, 214790, 27488, 75473, 38284, 52751, 172803, 22448, 75761, 102514,
    9300, 214906, 103405, 100702, 9506, 27670, 49542, 225987, 940, 119995, 38288, 55188, 104431,
    279739, 10516, 30982, 184610, 40915, 111939, 113784, 109617, 88399, 127346, 249233, 129958,
    326532, 175619, 132157, 81586, 15514, 313035, 52726, 164695, 130288, 34860, 215170, 1429,
    164746, 89379, 35742, 226181, 65204, 262162, 336461, 170707, 81280, 12509, 200777, 67781,
    132112, 78501, 39570, 222492, 159600, 105654, 181877, 81625, 90445, 14184, 216342, 253785,
    162093, 308186, 33394, 40666, 213674, 109478]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [22261, 27510, 127135, 50768, 22448, 119871, 48196, 31017, 9300, 27699, 214893, 52726, 49542,
    100694, 164316, 63273, 9506, 104431, 104113, 99559, 49485, 63363, 435, 40915, 30034, 172803,
    85335, 63649, 170250, 64470, 12509, 143019, 88399, 215170, 971, 129517, 112340, 222282,
    219889, 175619, 81586, 281498, 9245, 1546, 127346, 28061, 91011, 249233, 1429, 54051, 89570,
    89379, 129958, 262162, 336461, 41695, 57855, 81280, 222492, 32484, 105654, 248750, 262278,
    203462, 81625, 87820, 329988, 316943, 235896, 332442, 284053, 350321, 40666, 21590, 252259,
    338557]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [37172, 22261, 75458, 127018, 82, 37830, 63118, 80207, 49498, 169966, 119871, 99559, 54877,
    48196, 50768, 164225, 48227, 100694, 127135, 109571, 9441, 63363, 9288, 214893, 33629, 9500,
    164316, 38371, 30034, 104113, 435, 9506, 118895, 127315, 9245, 172803, 127221, 50260, 31172,
    219518, 146692, 23221, 219453, 40894, 313287, 301661, 104239, 162340, 275217, 279724, 297361,
    111505, 120387, 49913, 10655, 85335, 170160, 64470, 31335, 23899, 23278, 54018, 971, 76685,
    23629, 251585, 82200, 225844, 223607, 129517, 152018, 170362, 89711, 37343, 76598, 104930,
    127989, 54051, 153575, 41203, 98768, 210615, 99945, 105082, 56208, 56237, 51114, 155276,
    257064, 81071, 219758, 236826, 65654, 272823, 57855, 191844, 336786, 137570, 37424, 253206,
    53491, 105562, 128558, 89810, 25870, 221619, 56120, 104951, 249233, 55806, 159027, 165214,
    188871, 146475, 133721, 258880, 243468, 260761, 53364, 51864, 42330, 197756, 241246, 14220,
    258820, 243624, 41840, 13630, 238225, 219889, 303419, 127678, 137894, 68182, 67139, 230007,
    68200, 32484, 265439, 146046, 106592, 67266, 42913, 177663, 181811, 118947, 221642, 90391,
    248750, 106801, 112981, 213767, 67496, 54193, 43067, 103496, 136673, 91011, 101100, 215142,
    23254, 219637, 54579, 137652, 98786, 154160, 147200, 92632, 117917, 77266, 39217, 191838,
    138030, 128102, 183220, 249100, 121512, 101589, 101610, 29076, 112184, 13470, 234958, 138231,
    121690, 225132, 25684, 262350, 177610, 135299, 148135, 166400, 249418, 232917, 166424, 127895,
    29244, 211929, 147687, 105619, 14884, 230132, 67301, 67355, 13939, 290913, 92480, 156542,
    122827, 84005, 132166, 162561, 220372, 290431, 237331, 39113, 4284, 202646, 59134, 165133,
    163657, 221883, 314834, 184329, 87820, 212107, 178176, 113171, 69998, 192804, 207963, 253879,
    273218, 360081, 248819, 300442, 330498, 238735, 79059, 352558, 70640, 94809, 317568, 167775,
    116994, 26229, 257990, 306765, 299990, 33081, 150695, 279504, 298846, 168865, 73194, 158662,
    332442, 205144, 333429, 354584, 125691, 47045, 229266, 97259, 163974, 27043, 321213, 324001,
    332793, 301859, 318115, 169524, 262648, 176172, 293193, 142466, 194895, 109113, 225973,
    308549, 210729, 252259, 301936, 142677, 27314, 229847, 339665, 113640, 240115, 313202, 88344]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [27473, 9076, 29874, 91427, 50909, 55055, 103773, 31111, 40914, 48214, 27620, 91441, 50224, 199,
    54899, 27575, 9227, 38348, 31254, 63158, 229978, 197262, 241175, 224958, 31500, 22655, 231396,
    22692, 23023, 86031, 53924, 27772, 214913, 173110, 9950, 23478, 100797, 63285, 184824, 243014,
    170228, 305895, 10385, 31095, 99616, 76042, 1218, 133786, 75715, 75874, 84077, 266921, 63802,
    170135, 2194, 112340, 211297, 104640, 121358, 196812, 200825, 56417, 137774, 241200, 236241,
    166322, 33763, 42704, 171500, 94020, 171646, 24892, 15112, 118152, 58664, 28034, 87362, 23352,
    23845, 40453, 222235, 10854, 56168, 87095, 127704, 77252, 1754, 248752, 92618, 226273, 65704,
    53060, 147069, 57057, 131508, 28266, 65580, 41767, 240870, 130088, 289289, 12699, 198311,
    53198, 115369, 297654, 191738, 78581, 67193, 85982, 68865, 106816, 113017, 134324, 170975,
    4327, 14133, 293930, 88785, 116175, 44097, 116242, 107399, 84555, 302265, 347710, 70419,
    197317, 5863, 332826, 168600, 352615, 8552, 206894, 351556, 158806, 194704, 267302, 110937,
    142356, 265034, 248599]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [52, 29847, 27473, 91427, 50909, 98415, 103773, 48214, 27620, 199, 27575, 22655, 54899, 38348,
    9227, 38295, 82213, 229978, 31500, 91441, 170191, 22565, 31047, 80358, 23022, 9950, 214913,
    173110, 230832, 104424, 100797, 31095, 184824, 236069, 196747, 164688, 1218, 793, 103477,
    76040, 164683, 266921, 1628, 76137, 127704, 48473, 114106, 939, 305895, 248752, 176455, 56417,
    137774, 12506, 159567, 42704, 171500, 15112, 39718, 28034, 87362, 55959, 23352, 222235, 98597,
    10854, 87095, 53029, 64034, 219576, 82229, 243247, 92618, 147069, 114322, 28266, 42307,
    104009, 131429, 12699, 53198, 78518, 115369, 258867, 191738, 78581, 112896, 39629, 67193,
    94020, 173608, 68865, 40554, 305270, 276458, 58664, 14133, 116175, 171793, 110547, 257970,
    311841, 295049, 332826, 199075, 53707, 361163, 168818, 8552, 294441, 347041, 316856, 96946,
    274184, 61768, 61836, 9018, 142356, 151582, 264972, 361105, 265034, 266009, 74771, 248607]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [54795, 22428, 37565, 75629, 63273, 91427, 49485, 31017, 22456, 103773, 127103, 82213, 55055,
    48214, 231396, 199, 9227, 38348, 50224, 197262, 63649, 52726, 143019, 31500, 224958, 305895,
    63158, 22664, 53924, 54899, 63285, 75715, 88399, 170250, 112045, 64706, 173110, 9950, 57637,
    87362, 10782, 129958, 10385, 31095, 196378, 1754, 112340, 93563, 226273, 211297, 104640,
    41695, 81297, 104009, 265401, 222604, 115369, 130564, 118152, 197627, 28034, 28061, 10169,
    23845, 40453, 56168, 89570, 64035, 170135, 42019, 53060, 82613, 11725, 153268, 114322, 11301,
    235781, 148030, 131429, 52026, 101798, 289289, 225046, 154383, 171500, 133786, 148317, 12743,
    85982, 24892, 290492, 112974, 68865, 106816, 262278, 251101, 203462, 57546, 129710, 113017,
    105853, 4327, 91161, 280013, 311814, 116175, 348226, 266329, 116242, 154607, 84555, 304151,
    333814, 347710, 294122, 49138, 227899, 157220, 5863, 259358, 254041, 241440, 168600, 125207,
    235896, 284059, 169177, 337988, 351556, 206907, 184516, 267302, 310443]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 3, -8) (1, 1, 0) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [52, 257010, 75625, 22456, 49485, 103773, 9206, 63273, 82213, 63158, 80358, 170191, 753, 202435,
    31047, 214913, 9950, 190036, 63285, 52789, 236069, 100797, 279052, 129958, 64706, 75874,
    57643, 104424, 160500, 23478, 127704, 939, 103477, 176455, 164688, 80761, 40453, 23053, 1452,
    48473, 196378, 10385, 1754, 165231, 112340, 226273, 104640, 263428, 128113, 11725, 290798,
    2712, 48691, 81297, 236241, 104009, 91102, 41911, 270361, 112974, 10169, 23845, 129564,
    222235, 215155, 87095, 243247, 160945, 92618, 258731, 28266, 201645, 41767, 240870, 148030,
    131429, 132051, 226935, 66980, 115369, 196856, 191738, 148317, 112896, 39629, 171594, 177160,
    106663, 305934, 148205, 118407, 290492, 90409, 40554, 191808, 170975, 342745, 16101, 285610,
    54689, 297983, 257970, 244484, 287703, 86499, 49138, 241440, 361163, 235896, 19332, 347041,
    19557, 97036, 284059, 169177, 20148, 315915, 61702, 61768, 129084, 281327, 310443, 264972,
    266009, 332650, 21828, 248599]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [22261, 52, 75438, 102194, 22313, 63118, 22565, 178, 219419, 100777, 50768, 172803, 54956,
    82213, 50815, 37844, 260, 104096, 22861, 100666, 91419, 119841, 219453, 40886, 33629, 9288,
    169970, 119961, 76089, 76193, 127325, 34836, 9419, 89253, 80358, 23022, 219490, 170160,
    170038, 162340, 170191, 63752, 102389, 274763, 104239, 9686, 9700, 214913, 55292, 215066,
    9598, 301661, 279724, 134897, 196747, 23264, 103496, 31294, 56120, 127989, 248904, 64531,
    34527, 243091, 83344, 939, 971, 246976, 10655, 37329, 248693, 103477, 31813, 161565, 296417,
    111505, 64238, 27902, 100797, 55346, 297606, 10376, 129517, 112001, 10121, 104424, 48473,
    225909, 120286, 155067, 31654, 240207, 135060, 98597, 30169, 76137, 176304, 50992, 80559,
    105082, 51709, 155276, 76330, 120614, 34297, 266024, 23120, 51673, 1035, 215142, 76808,
    222235, 63930, 64634, 129447, 55806, 143117, 127457, 56178, 37903, 113793, 104951, 153575,
    219637, 114151, 170388, 80604, 265343, 165275, 35916, 49682, 56574, 101589, 35952, 340158,
    202510, 173504, 104712, 12506, 64764, 215609, 185432, 165214, 65133, 238029, 117917, 159158,
    261717, 266319, 185909, 191838, 120853, 243468, 54617, 50373, 92809, 56972, 65458, 220096,
    247165, 39301, 28266, 109844, 65560, 262321, 121171, 122011, 66906, 260881, 165585, 171354,
    4220, 156542, 68409, 40554, 39718, 276445, 237341, 191812, 15575, 170975, 173312, 14184,
    213734, 170533, 243247, 215226, 98782, 161593, 98808, 154222, 36134, 114218, 112361, 176455,
    247292, 77266, 3301, 80657, 266407, 39168, 225753, 84122, 173382, 144147, 171124, 66519,
    143144, 153315, 65356, 248771, 272904, 102871, 100310, 120810, 88902, 65826, 200312, 28238,
    247397, 188953, 230033, 260761, 163238, 183220, 51796, 65446, 56936, 37925, 137774, 85609,
    185294, 195329, 38830, 121965, 11908, 129628, 77429, 316763, 236241, 35980, 53403, 138042,
    119145, 201648, 258748, 132371, 122897, 138449, 240845, 290801, 198197, 29127, 186177, 66096,
    192151, 119180, 230080, 101312, 131429, 91102, 249501, 221834, 210704, 29179, 159567, 165650,
    210866, 267513, 134303, 78399, 110251, 118314, 106403, 42704, 53491, 128558, 4128, 68182,
    147725, 224188, 256937, 173285, 67303, 101390, 165067, 67355, 105689, 152280, 171650, 190170,
    138769, 118407, 106720, 248750, 112981, 165092, 25926, 104042, 166669, 114964, 181848, 247658,
    202646, 25033, 77110, 14133, 283163, 48997, 236119, 147200, 155650, 92618, 66486, 215425,
    326510, 64913, 236575, 152038, 170579, 81179, 293947, 87017, 256901, 30226, 131153, 290477,
    146951, 226366, 83492, 220095, 11786, 11395, 132309, 135110, 39345, 226742, 67632, 14269,
    105183, 128266, 307540, 293896, 122175, 238088, 106203, 240423, 306002, 258820, 66920, 14684,
    262350, 335499, 14715, 225149, 114653, 2939, 2953, 216064, 171464, 220242, 53485, 123042,
    253427, 293983, 78518, 48844, 191738, 78581, 68172, 4186, 295000, 112896, 105619, 12757,
    67139, 81484, 82665, 297724, 36443, 32472, 188743, 89037, 51617, 14957, 146046, 256947,
    253130, 272491, 221629, 105774, 154403, 12863, 177663, 106801, 84388, 15557, 243852, 284818,
    14149, 340411, 146901, 262267, 101166, 258110, 154260, 86385, 183276, 101524, 234985, 247485,
    66067, 102728, 267567, 210641, 226478, 68628, 225791, 130002, 257929, 211906, 115343, 121793,
    115369, 127678, 67119, 247603, 173911, 68216, 123065, 215594, 12795, 123182, 13856, 39101,
    153023, 85982, 243825, 25870, 115444, 13939, 329762, 207538, 160721, 279128, 154459, 156751,
    197040, 238372, 278897]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [275879, 294044, 263506, 347998, 297814, 84434, 192686, 297850, 69586, 295269, 312066, 297871,
    244234, 167075, 167091, 54489, 259152, 212107, 201785, 257140, 297894, 110547, 69998, 227390,
    192804, 216595, 297910, 297920, 291208, 182027, 157034, 164113, 262408, 5479, 297957, 297983,
    318781, 70231, 319394, 222850, 118611, 212257, 178365, 248819, 195689, 330498, 182177, 216854,
    85775, 167585, 266182, 298041, 157170, 247770, 190523, 220605, 244579, 157202, 26175, 208240,
    295441, 281548, 160074, 182251, 336900, 333071, 244604, 204355, 44732, 247829, 257990, 295049,
    81776, 332826, 17138, 101991, 157301, 160109, 301743, 240570, 247860, 186771, 327400, 70901,
    247891, 294170, 293663, 190643, 344353, 212390, 59390, 298169, 251286, 298188, 298208, 17299,
    296545, 337089, 217169, 281841, 261069, 258142, 6811, 283347, 29538, 193631, 265561, 321767,
    235289, 124347, 168313, 163020, 245075, 187206, 140762, 259751, 160266, 284723, 357460, 7675,
    60172, 303678, 273863, 294275, 242495, 298634, 287140, 61193, 298677, 241636, 53691, 199075,
    298688, 179695, 311304, 61439, 295952, 298719, 361163, 310820, 298729, 330033, 298764, 168717,
    280853, 52344, 46682, 264538, 294421, 168772, 361282, 317810, 350835, 282224, 298846, 125402,
    125437, 224685, 346132, 19629, 85011, 229140, 141451, 85026, 282274, 73360, 158670, 96946,
    290050, 272001, 30736, 277381, 305660, 169050, 323936, 205144, 282495, 241894, 303089, 335908,
    330864, 19945, 141633, 248432, 49220, 264735, 340862, 162509, 206602, 206539, 169177, 292537,
    221139, 311506, 256815, 97220, 335076, 61754, 235592, 33191, 61768, 163972, 299002, 290123,
    237719, 97324, 338418, 321213, 73768, 200609, 352279, 136510, 141966, 272096, 199577, 108523,
    281237, 129076, 296259, 301859, 328223, 353348, 126308, 269695, 135895, 133266, 272186,
    281327, 74557, 261680, 308484, 142370, 277738, 176186, 151435, 110959, 246528, 299139, 246547,
    126600, 359842, 110989, 196566, 355239, 225590, 27223, 21557, 357793, 299248, 74758, 299306,
    301537, 74893, 142623, 328159, 281605, 21828, 286723, 301568, 353671, 246714, 296358, 29708,
    188402, 188430, 299333, 275675, 272231, 52491, 142823, 88300, 256007, 299356, 210589, 126735,
    182955, 126761, 281644, 211293, 109370, 62938, 310879, 129342, 279653, 299420, 103756, 328267,
    210746, 102191, 22231]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [43, 80193, 29813, 35277, 75396, 82018, 37830, 29847, 27593, 9121, 22350, 27473, 48163, 27575,
    134114, 50909, 91407, 27628, 119871, 55027, 22809, 435, 242821, 54368, 50726, 29874, 22772,
    38371, 98415, 22490, 127146, 38295, 82087, 103433, 214893, 219474, 29891, 63320, 164316,
    30034, 38333, 104113, 54937, 235952, 9840, 85335, 9946, 31203, 302001, 163300, 48196, 63504,
    86825, 55219, 164428, 27978, 246965, 37881, 75703, 183158, 183013, 80244, 219518, 51161,
    23254, 31477, 23485, 41203, 91740, 82379, 197431, 76040, 55881, 338663, 64602, 23352, 1413,
    75826, 109976, 86701, 76529, 159516, 159660, 104975, 23672, 51145, 129464, 64034, 219576,
    57685, 33813, 284633, 25973, 53523, 76771, 82313, 28360, 87362, 91011, 55959, 152018, 37594,
    188688, 82229, 10084, 165173, 117900, 243229, 197281, 161244, 98653, 114227, 147069, 258603,
    207378, 30220, 146577, 207214, 165313, 41660, 87394, 154295, 57895, 201465, 42307, 29076,
    224081, 166322, 49700, 51526, 243638, 132076, 166863, 68612, 152214, 171500, 291025, 68865,
    207337, 15544, 293284, 132166, 102548, 195541, 14095, 102566, 276458, 67496, 285046, 261523,
    43067, 243749, 58664, 114993, 135381, 147759, 155259, 127563, 114350, 64177, 188681, 1628,
    10869, 76838, 307459, 92591, 266932, 243130, 89953, 207038, 54644, 65291, 12132, 81191, 84132,
    184190, 308651, 170628, 128020, 247104, 176783, 101545, 252696, 163320, 56801, 120843, 82417,
    147117, 2088, 51470, 48691, 128141, 56585, 243513, 203332, 263249, 101610, 185331, 28587,
    309697, 284519, 144963, 78240, 105996, 191892, 101782, 13564, 320568, 243818, 195480, 171431,
    276412, 131543, 13630, 225041, 53198, 91133, 238225, 4173, 263482, 68200, 33781, 68812,
    216093, 102773, 67414, 15112, 220372, 121883, 29410, 12941, 24206, 215959, 148723, 212167,
    139595, 53592, 49092, 116582, 107632, 161409, 268056, 29448, 167818, 227959, 103132, 217073,
    299719, 193289, 348018, 313465, 208551, 290615, 149865, 45450, 209669, 295715, 174609, 268606,
    248079, 7589, 259781, 311237, 259793, 323748, 100211, 60131, 7647, 158124, 60207, 72568,
    19189, 96602, 299952, 280787, 288272, 199147, 205000, 296005, 133048, 125357, 332737, 283897,
    344913, 347313, 314258, 97328, 9018, 252508, 62226, 260326, 126251, 351486, 20513, 224299,
    194735, 30807, 47550, 151582, 183803, 22006, 246820, 75234, 62918, 142993]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [54774, 16, 54784, 119887, 143027, 127135, 199, 232092, 80281, 55055, 99536, 119813, 41008,
    82156, 22509, 113820, 40830, 22624, 256880, 103992, 10498, 22655, 49482, 120084, 55607,
    155508, 31500, 164683, 31448, 100896, 80496, 313371, 25210, 293221, 1218, 170362, 109728,
    23522, 41137, 23577, 243254, 202470, 251122, 24342, 147239, 146475, 67866, 123004, 24935,
    261747, 30309, 25990, 77906, 216523, 44752, 168500, 61287, 174719, 264502, 33202, 180146,
    279647, 356157, 246842]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [54774, 54784, 40830, 119887, 54840, 232092, 34746, 49482, 102340, 55055, 50235, 30944, 33643,
    9838, 22624, 22509, 113820, 80281, 99536, 22655, 246951, 103992, 55607, 164683, 10498, 53029,
    127704, 120256, 223554, 83120, 27695, 81036, 23820, 27878, 23050, 63805, 250417, 202434,
    41137, 123004, 152183, 115573, 39742, 43745, 25990, 99102, 23004, 80754, 252667, 103905,
    32174, 1218, 219625, 215155, 23708, 23403, 52966, 50410, 23522, 80496, 235732, 92603, 137993,
    78037, 247072, 38168, 11711, 105027, 197740, 153480, 102264, 216117, 145592, 247669, 67575,
    105896, 44752, 323370, 292003, 61287, 174719, 34722, 246245, 356157, 333668, 246842]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [16, 75458, 119887, 127135, 232092, 249193, 40828, 37583, 219456, 22655, 256880, 54840, 144237,
    160907, 9838, 753, 9441, 120084, 215155, 53029, 127704, 80804, 64388, 120383, 36199, 230677,
    170362, 1291, 313371, 303293, 53364, 39742, 293221, 99102, 9372, 81036, 164683, 1218, 23708,
    109728, 55900, 54579, 23522, 159027, 243254, 165231, 137977, 137993, 80643, 265345, 247072,
    147239, 197809, 146475, 128102, 123004, 114605, 78451, 24694, 14047, 49757, 216523, 273218,
    168353, 258093, 194010, 300015, 264502, 8582, 180146, 318115, 333668]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [54774, 257010, 54784, 40828, 119887, 127135, 232092, 75458, 50235, 34746, 30944, 80281, 104147,
    22624, 33643, 22655, 113820, 83202, 164248, 246951, 23820, 55607, 127704, 219456, 252667,
    27878, 63805, 63815, 1291, 109657, 202434, 195286, 123004, 39742, 99102, 27695, 28707, 103905,
    215155, 23403, 250417, 23522, 183845, 235732, 78037, 98675, 1883, 38168, 11711, 105027, 29088,
    176819, 319150, 128390, 102264, 332854, 105896, 44752, 257501, 258093, 34722, 213230, 246245,
    356157, 333668, 246842]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 54774, 80193, 82018, 54784, 35277, 52744, 22369, 27593, 232092, 22350, 48267, 242821,
    119873, 54877, 38371, 27628, 22809, 412, 55027, 34746, 54368, 246903, 30012, 85352, 22737,
    113820, 164248, 30944, 102340, 98415, 103433, 242879, 50726, 33643, 219518, 48196, 54937,
    86825, 302001, 163300, 30034, 235952, 119707, 55219, 9840, 197431, 22624, 246959, 83202,
    246965, 31477, 160461, 80244, 64034, 164512, 109657, 55365, 34755, 219625, 250417, 202434,
    56237, 55989, 86701, 27695, 82313, 56200, 252667, 104975, 24292, 23820, 89330, 27878, 76040,
    76346, 35829, 41203, 55881, 188688, 127704, 76838, 185813, 159660, 84058, 28360, 91659,
    320516, 104940, 103905, 32174, 23352, 23672, 1413, 101117, 215155, 10443, 1177, 53029, 82379,
    50410, 146581, 295099, 278694, 159516, 13564, 132077, 102264, 152183, 156270, 39742, 216117,
    25973, 135381, 83310, 91011, 260731, 39136, 55607, 243062, 51145, 75896, 75826, 1452, 64177,
    23708, 219576, 10084, 165173, 238007, 12121, 207378, 2405, 28199, 57685, 261410, 31726,
    176769, 41660, 87394, 82409, 134991, 172892, 201465, 320539, 76983, 29088, 144963, 249309,
    202593, 232739, 267594, 51526, 243638, 166863, 68613, 15544, 101824, 24965, 195541, 14095,
    90417, 243749, 58664, 114993, 247669, 99102, 28399, 55959, 101100, 1061, 10456, 1466, 235670,
    76370, 188681, 37594, 1628, 10869, 23403, 88681, 102591, 155807, 243229, 92603, 226269, 82385,
    171069, 78037, 12132, 81191, 2396, 207214, 308651, 128020, 120914, 143123, 247104, 38168,
    240327, 144334, 101545, 176494, 120843, 82417, 56835, 51232, 11711, 154295, 87421, 104832,
    247427, 48691, 29054, 56585, 39318, 85956, 128160, 243359, 215389, 284519, 25436, 319150,
    122923, 200238, 155925, 130521, 258779, 13346, 195456, 58452, 106227, 101782, 166322, 320568,
    42598, 138938, 195480, 106823, 220372, 121883, 145592, 43745, 67496, 53523, 30116, 101851,
    105896, 244261, 320407, 52641, 259316, 29448, 44752, 247845, 162107, 103132, 195696, 240607,
    17265, 217073, 217103, 293318, 299719, 193289, 299765, 71504, 276836, 149865, 300374, 248079,
    311237, 259793, 323748, 46169, 292003, 7647, 187319, 314113, 60249, 95987, 72568, 19189,
    96602, 323878, 224146, 19308, 231899, 310255, 335859, 306898, 34722, 9018, 324017, 300063,
    229371, 246245, 20513, 250150, 62555, 151837, 117644, 356157, 246820, 333668, 246842, 256176,
    142993]
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [37830, 27575, 29847, 75396, 119871, 50909, 80281, 91511, 27552, 109572, 27473, 75605, 63320,
    22655, 380, 48163, 29958, 75703, 76529, 134114, 99536, 38333, 164683, 338663, 10498, 98467,
    120256, 64602, 170334, 55055, 9618, 311118, 243209, 3813, 173841, 105818, 115573, 25990,
    37881, 51651, 80754, 23050, 41137, 117900, 11482, 258603, 109928, 84132, 252696, 121319,
    147117, 263249, 197740, 42307, 153480, 191892, 85723, 285046, 43067, 147759, 113071, 167818,
    310921, 7589, 199147, 205000, 174719, 300168, 324234]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [257010, 27575, 75396, 50909, 80281, 104147, 91511, 27552, 27473, 75605, 109572, 29871, 380,
    131651, 75703, 48163, 99536, 98465, 76529, 80754, 120256, 10498, 192184, 9618, 23050, 63960,
    1166, 154276, 134186, 42307, 243209, 163594, 144540, 3813, 105818, 43014, 10174, 311118,
    11482, 258603, 207191, 327390, 121319, 43123, 121379, 138031, 161583, 11763, 263249, 101206,
    14220, 2902, 67857, 93411, 85723, 285046, 113071, 317641, 193253, 310921, 140312, 254866,
    353522, 237529, 260230, 300168, 21959]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [37830, 257010, 27575, 9121, 29847, 50909, 80281, 104147, 29871, 27473, 63320, 127135, 38333,
    48163, 380, 338663, 76529, 309313, 10498, 192184, 219456, 1166, 1291, 170334, 154276, 144540,
    173841, 68865, 43014, 31223, 155259, 11482, 327390, 84132, 121379, 11763, 203332, 263249,
    122017, 114445, 2902, 67857, 89882, 285046, 4284, 43067, 257501, 317641, 140312, 45321, 17655,
    7589, 205000, 353522, 97328, 218702, 47550, 183803]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [257010, 22456, 146, 222130, 91511, 104147, 29871, 27552, 380, 127135, 63320, 23221, 131651,
    242917, 98465, 9618, 31223, 1291, 338663, 144540, 192184, 219456, 120256, 215196, 10498,
    207191, 154276, 147264, 163594, 3813, 37444, 164752, 63960, 219921, 37627, 258513, 226097,
    146805, 11482, 327390, 102860, 121379, 121404, 138031, 200201, 101206, 243209, 53423, 122017,
    114445, 152157, 2902, 67857, 173841, 43014, 122841, 32126, 3203, 143452, 317641, 193253,
    140312, 233613, 17655, 332108, 277072, 245322, 160348, 254866, 353522, 97280, 180147, 47550,
    21959]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [80207, 257010, 37830, 9121, 75458, 54877, 50726, 22456, 31047, 40828, 127135, 48231, 22434,
    242823, 82087, 219456, 164316, 38371, 104113, 435, 30034, 9506, 104147, 38333, 214893, 127146,
    9500, 144237, 118895, 22923, 80244, 63320, 63363, 23221, 219482, 129928, 9441, 31172, 302001,
    109598, 50260, 246965, 48196, 160466, 219518, 85335, 146692, 80533, 41203, 40475, 28349,
    82200, 56237, 235494, 183013, 120387, 109657, 50869, 160907, 183158, 164688, 136673, 338663,
    31385, 54051, 127704, 197431, 256864, 302539, 258534, 114350, 215155, 236069, 753, 82186,
    49913, 232504, 252667, 120582, 31335, 63815, 37594, 76838, 91740, 309309, 265253, 76529,
    155259, 152018, 1184, 1291, 10385, 170334, 1011, 104930, 51161, 80797, 23254, 10456, 114227,
    57855, 29065, 120247, 48444, 76040, 1452, 160500, 87095, 51345, 243229, 307459, 92591, 207378,
    271133, 144245, 92151, 145873, 51232, 121416, 48691, 98691, 121477, 57895, 29076, 29088,
    183897, 184163, 240390, 13470, 266949, 192184, 49700, 114605, 68342, 293284, 294748, 33813,
    290431, 105837, 305266, 43067, 159660, 55749, 188683, 88681, 265775, 98786, 92073, 89953,
    137993, 188871, 155690, 25140, 41443, 195286, 12244, 87394, 11711, 236299, 224417, 297387,
    48673, 57051, 236232, 252348, 201465, 320539, 203332, 101610, 39318, 11945, 309697, 57966,
    12547, 176819, 275853, 248949, 122915, 274500, 121638, 195456, 163645, 173874, 13630, 24694,
    249418, 66980, 156590, 32484, 39629, 265439, 192018, 203449, 177426, 190321, 173608, 247637,
    270162, 42913, 172748, 92480, 272891, 115590, 132166, 43014, 216117, 68466, 99102, 91011,
    101100, 197802, 144470, 185448, 165231, 56240, 80880, 263297, 299527, 231188, 14204, 84132,
    170628, 196221, 289147, 2533, 28963, 188780, 154295, 133721, 153173, 165412, 104009, 156573,
    105996, 144712, 76741, 14335, 276219, 77033, 24580, 112638, 156182, 101782, 112767, 147653,
    148135, 191981, 78451, 106376, 30481, 170799, 219856, 238225, 219884, 219889, 127895, 138273,
    110275, 68200, 52123, 42842, 93995, 29262, 173223, 14884, 34401, 66334, 106663, 257402,
    148205, 12875, 102773, 213767, 84005, 220372, 24965, 195541, 332854, 102566, 67496, 202747,
    54193, 25008, 3203, 105896, 215959, 333391, 299564, 216224, 115678, 139061, 258968, 356579,
    241743, 342745, 221883, 87820, 87830, 312087, 113171, 70151, 359738, 273218, 70223, 139749,
    164135, 257970, 192979, 44439, 300442, 335585, 167552, 116994, 329089, 278630, 117027, 329447,
    70841, 94980, 123368, 95019, 291573, 299727, 348018, 214706, 71501, 355965, 340194, 45321,
    329227, 212536, 289507, 17655, 333085, 299827, 59979, 26387, 259501, 195837, 295715, 176063,
    268606, 248079, 124404, 245241, 258093, 150315, 217809, 194010, 214265, 19189, 96602, 299952,
    288272, 299990, 33081, 19308, 19332, 362411, 296005, 258321, 347041, 316856, 313265, 162379,
    187606, 174911, 333429, 245868, 296022, 97036, 351272, 274184, 205211, 182678, 20148, 49263,
    229266, 97328, 290131, 221194, 221219, 262206, 324017, 107821, 107857, 62236, 293701, 237595,
    224299, 318115, 194735, 296293, 47601, 335139, 255596, 352462, 264972, 361105, 274421, 109113,
    300101, 246672, 196158, 308549, 210729, 205568, 255853, 301936, 293809, 29740, 240115, 175246,
    35248, 246780, 200072, 142867, 183803, 293084, 133506, 299382, 246820, 333668, 142993]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [37172, 43, 35277, 22290, 29813, 82018, 27585, 29847, 90900, 27473, 98415, 38295, 249193, 27575,
    37583, 48163, 119871, 91407, 127221, 50909, 31477, 297361, 164428, 223607, 120383, 55027,
    63504, 230677, 793, 159516, 29891, 87362, 55881, 23522, 248752, 161244, 303293, 24433, 103867,
    36199, 224081, 152214, 12941, 114993, 81036, 55959, 23672, 1413, 1628, 109976, 54579, 82229,
    165175, 137977, 197281, 98653, 265345, 258603, 138030, 128102, 258880, 123004, 51526, 68612,
    320568, 258867, 177035, 13716, 4173, 68865, 122827, 174028, 102548, 276458, 4284, 251178,
    261523, 58664, 165133, 272965, 53592, 29448, 94809, 174365, 227959, 125357, 8552, 294441,
    8582, 73194, 313736, 47550]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [43, 54774, 35277, 29847, 82018, 52744, 27585, 48267, 27628, 22350, 27575, 119887, 232082,
    119871, 50709, 22809, 50909, 98415, 48163, 27473, 91407, 380, 33643, 29874, 30944, 246959,
    113820, 55027, 9840, 83202, 215196, 31477, 250417, 55219, 82313, 23672, 1413, 164248, 222130,
    31223, 76370, 55881, 300118, 86701, 202434, 295099, 166863, 102264, 25973, 31203, 55959,
    129464, 23403, 10084, 146577, 185331, 128390, 224081, 68865, 102548, 14096, 4284, 251178,
    58664, 114993, 28707, 28399, 23352, 35829, 235670, 188688, 219576, 82379, 64388, 165173,
    155807, 11482, 2296, 81191, 28899, 247104, 38168, 121379, 161630, 105027, 102942, 284519,
    296626, 66651, 319150, 2902, 51526, 320568, 15544, 106823, 284633, 121883, 14095, 276458,
    29410, 12941, 243749, 174365, 227959, 186760, 264025, 336548, 71504, 220681, 205000, 353522,
    150695, 34722, 218702, 180372, 47550]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [37172, 22290, 34154, 90900, 49498, 127018, 249193, 49485, 99559, 83075, 37583, 82, 48267,
    29891, 9523, 38306, 88732, 242879, 164225, 48163, 297186, 250417, 22809, 307410, 83202,
    143054, 297361, 134071, 91725, 57643, 49572, 1166, 120383, 37980, 119871, 225844, 76598,
    230677, 237888, 203614, 279052, 206424, 303293, 137570, 99945, 80761, 1149, 10169, 51145,
    23053, 64021, 34911, 129958, 225056, 137977, 1807, 134973, 258731, 290798, 2712, 336786,
    121512, 50399, 220117, 220281, 253115, 177160, 270361, 118947, 12931, 165133, 160492, 55709,
    127563, 215173, 1413, 23861, 129464, 23899, 54579, 160945, 207056, 200215, 2296, 263428,
    138030, 262306, 128102, 137520, 56623, 12463, 293955, 106030, 176527, 3800, 159524, 258867,
    89810, 166424, 13716, 41911, 211929, 148317, 171594, 28685, 305934, 115488, 225189, 90339,
    206412, 166640, 122827, 162561, 66411, 49955, 276458, 4284, 48971, 3196, 272965, 297792,
    280165, 216825, 244484, 291459, 94809, 174365, 227959, 8582, 73194, 125633, 141574, 301365,
    284059, 324001, 292613, 169524, 85180, 225973, 102145, 345454, 229847, 113640, 117653, 169923]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [37172, 35277, 82018, 34154, 52744, 27473, 83075, 52958, 98415, 50709, 214831, 164248, 40869,
    99559, 119873, 48267, 29871, 222159, 120074, 143054, 250417, 31477, 88732, 297186, 83202, 380,
    241979, 1166, 1058, 297361, 49572, 215099, 120383, 222130, 55027, 31223, 159327, 76598, 23831,
    64021, 109976, 237888, 203614, 191295, 260748, 37980, 300118, 129958, 185331, 10169, 23053,
    23460, 235670, 37627, 11482, 1807, 121379, 263428, 262306, 258731, 103867, 2712, 220117,
    293955, 57439, 295099, 170892, 177160, 216106, 162561, 14096, 164225, 80761, 136211, 28399,
    215173, 1213, 104487, 129464, 76370, 89711, 10084, 109894, 65047, 89657, 161630, 138030,
    232622, 137823, 143298, 104736, 53423, 102942, 66651, 112457, 128390, 216030, 51526, 159524,
    166863, 102264, 257916, 145552, 156303, 171452, 91133, 14806, 258867, 220281, 41911, 211929,
    148317, 101350, 248722, 28685, 93355, 270361, 15119, 49955, 276458, 251178, 114993, 165133,
    291222, 26103, 280165, 216825, 244485, 73256, 141554, 269360, 61702, 292613, 61974, 300175,
    136491, 151262, 180372, 250150, 52384, 292863, 21796, 176199, 225973, 334286, 219277, 329010,
    272762]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43, 54774, 34154, 35277, 257010, 52744, 232082, 22350, 75571, 50709, 127135, 222130, 54867,
    33845, 119873, 55027, 48267, 380, 29871, 164248, 85352, 98415, 33643, 98459, 30944, 88426,
    246959, 219456, 235952, 22456, 63320, 9931, 23221, 170267, 80244, 104147, 219518, 131651,
    98465, 48196, 83202, 246965, 31172, 145696, 215196, 120184, 31223, 27695, 229963, 86825,
    338663, 31477, 40475, 56237, 240177, 250417, 34755, 23831, 109657, 160461, 242972, 91659,
    56200, 136673, 120734, 1177, 144692, 202434, 10385, 127394, 252667, 89330, 27878, 82130,
    51651, 28360, 89533, 129464, 160500, 76370, 37627, 127704, 1291, 243030, 76770, 1011, 104940,
    23353, 101117, 215155, 76613, 10456, 215099, 63815, 219576, 207378, 243290, 12144, 146577,
    288952, 147264, 267594, 295099, 102264, 39742, 159660, 120247, 159327, 83310, 77937, 260731,
    63960, 76346, 188681, 188688, 23403, 82379, 88681, 65047, 155807, 11171, 226259, 34374,
    165298, 207214, 92715, 143123, 200201, 121477, 76983, 29088, 25436, 122923, 121638, 163594,
    138600, 192184, 225039, 58953, 93949, 166863, 68613, 42598, 200373, 253069, 156270, 68446,
    43014, 105837, 216117, 128637, 276458, 90417, 68466, 14096, 251178, 340027, 243748, 114993,
    99102, 105896, 48444, 64152, 24286, 28399, 1213, 1166, 1452, 38763, 55675, 109976, 82229,
    10084, 92522, 165173, 11482, 104818, 82385, 171069, 12132, 81191, 256244, 241542, 14204,
    327390, 308651, 159202, 224849, 247104, 38168, 82409, 65859, 293831, 121379, 11694, 51232,
    121416, 11711, 196811, 258731, 188962, 28537, 236299, 121086, 215513, 48691, 128133, 56585,
    105027, 320539, 39318, 185331, 11945, 104866, 104736, 53423, 102942, 122017, 275853, 267440,
    319150, 114445, 14335, 58775, 200238, 156148, 159451, 66741, 171325, 2902, 58452, 67857,
    41797, 173841, 215565, 112767, 138938, 15055, 183681, 236350, 106823, 84005, 89882, 220374,
    121883, 54193, 24206, 101851, 3203, 148366, 291082, 275865, 360120, 115690, 326590, 115838,
    49040, 244241, 90610, 178584, 247845, 190625, 345031, 257501, 17265, 193289, 71501, 71504,
    355965, 140312, 221949, 318300, 45321, 212536, 220681, 276836, 17655, 59895, 348129, 333085,
    309130, 228315, 276896, 176063, 277072, 248079, 46122, 124404, 7647, 217768, 150315, 299469,
    214265, 20163, 49263, 61702, 182702, 169243, 61798, 281118, 350350, 292613, 324017, 300063,
    136491, 260349, 20513, 250150, 272277, 151406, 183803, 269900, 269915, 117644, 49406, 339714,
    333668, 98258, 142993]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [54784, 80207, 82018, 9121, 75458, 27575, 27628, 34746, 242821, 38371, 27473, 9471, 38333, 435,
    50260, 54368, 129928, 113820, 50869, 22737, 302001, 82313, 86701, 76529, 30034, 30012, 120074,
    39136, 23672, 1413, 55881, 152183, 25973, 22624, 22826, 320516, 103905, 23820, 57051, 278694,
    102548, 290431, 285046, 58664, 55219, 242879, 28127, 155259, 114350, 55989, 35829, 41203,
    76838, 238007, 307459, 2296, 78037, 1847, 2405, 57685, 144245, 87421, 247427, 29054, 236232,
    172892, 203332, 284519, 181665, 101260, 248949, 258779, 232739, 195456, 216030, 51526, 36494,
    132166, 195541, 102566, 103008, 320407, 103132, 264025, 217073, 336548, 299827, 295715,
    187216, 298556, 62555, 47550, 299382, 246820]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [52905, 54784, 82018, 80207, 9172, 80336, 38371, 27628, 9471, 412, 146, 83075, 34746, 54368,
    120074, 9618, 215042, 86701, 30034, 30012, 22737, 113820, 82313, 55219, 24292, 49558, 152183,
    22624, 9332, 103444, 39136, 1413, 219625, 55881, 76838, 258513, 278694, 110213, 37444, 261435,
    22826, 1108, 164752, 64284, 320516, 103905, 91011, 104975, 23820, 10256, 243062, 100824,
    75896, 64021, 55989, 164710, 64177, 236622, 238007, 12121, 78037, 220007, 171139, 2405, 57685,
    261410, 144241, 87421, 247427, 172892, 101206, 243156, 48712, 284519, 258779, 232739, 166322,
    3835, 13564, 51526, 106310, 24965, 39759, 58664, 25973, 115016, 244261, 320407, 103132,
    317641, 217073, 193253, 299765, 233613, 270681, 220718, 8876, 97280, 180147, 62555, 119695,
    281673, 151837, 246842]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [52905, 80207, 9121, 75458, 9172, 80336, 38371, 52958, 83075, 30034, 50260, 302001, 129932,
    113820, 103410, 50869, 271085, 215042, 52560, 22624, 88732, 76551, 155259, 103444, 64284,
    136211, 10169, 23460, 76838, 10997, 191295, 49558, 57051, 57439, 114605, 293284, 15119,
    261435, 33813, 164752, 80761, 101100, 114350, 10256, 64021, 1058, 152018, 236622, 104409,
    238007, 307459, 92591, 1847, 220007, 12235, 77341, 144245, 3531, 87421, 297387, 236232, 13100,
    147778, 84172, 12547, 144712, 101260, 248949, 266949, 216030, 3835, 51526, 159524, 290431,
    24965, 332854, 88585, 291046, 115678, 308957, 222901, 309083, 270681, 299827, 292581, 180147,
    21182, 40229, 299382]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [52905, 9121, 9172, 27538, 80336, 9471, 52958, 219432, 146, 83075, 83294, 29874, 113762, 129932,
    22624, 242772, 88732, 271085, 215042, 112246, 10997, 191295, 49558, 115253, 76551, 103444,
    136211, 39150, 10169, 104409, 76146, 258513, 57051, 144964, 112721, 37444, 15119, 261435,
    201014, 164752, 64284, 320516, 103905, 215173, 10256, 243062, 100824, 64021, 55989, 1058,
    23460, 64195, 236622, 196253, 155218, 220007, 215969, 23644, 2405, 144245, 87421, 247427,
    236232, 39295, 172892, 101206, 13100, 147778, 48712, 284519, 84172, 12547, 115055, 101260,
    258779, 67821, 278694, 216016, 3835, 13564, 159524, 114605, 106310, 90409, 332854, 58664,
    88585, 291046, 115678, 69125, 291141, 320407, 69918, 193253, 222901, 233613, 309083, 270681,
    317670, 220718, 97280, 292581, 180147, 277686, 151131, 62555, 169524, 133506]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [90900, 75438, 102194, 37830, 164225, 102340, 22456, 169966, 83075, 54877, 27782, 63158, 40828,
    100670, 144828, 119995, 235487, 9206, 143027, 50768, 164316, 99559, 75625, 30034, 22772, 286,
    63273, 48163, 172803, 146643, 49485, 50815, 31017, 9300, 48227, 100694, 83099, 80533, 170267,
    54987, 130020, 127284, 127315, 430, 22796, 38371, 296, 76207, 9441, 219474, 9506, 235954,
    52726, 9523, 9500, 258509, 75715, 109571, 119961, 37583, 137200, 134135, 55141, 131067, 86644,
    86823, 183158, 54529, 57643, 1553, 154147, 40894, 131650, 9840, 9700, 28061, 146692, 23478,
    23899, 301661, 23254, 37256, 127563, 1058, 30167, 84077, 89711, 226032, 82131, 63400, 40453,
    23861, 240182, 196359, 261441, 120267, 63355, 76598, 10121, 80797, 266028, 76574, 10289,
    146844, 248695, 170334, 23053, 34295, 236622, 131372, 240247, 10752, 250937, 31665, 100259,
    37343, 10385, 56208, 1429, 309309, 240228, 64706, 120614, 83590, 191328, 196378, 225844,
    64530, 41203, 251585, 50284, 215155, 100964, 10869, 219637, 91740, 54579, 184585, 56120,
    63763, 54035, 64035, 145528, 63824, 210615, 207039, 170568, 82613, 219779, 35748, 41695,
    201457, 11301, 11331, 201645, 65585, 64804, 23752, 159027, 243254, 98786, 37354, 232577,
    225056, 247256, 112340, 93574, 211297, 104640, 12093, 147444, 132231, 42161, 32233, 51771,
    28238, 262162, 133721, 133988, 258731, 290798, 76969, 102920, 155893, 11747, 226192, 98695,
    81297, 315195, 102642, 12463, 293955, 240870, 137400, 137570, 249233, 31835, 155783, 1754,
    161244, 171071, 41560, 15165, 285097, 159188, 12244, 258422, 77350, 3462, 37919, 11725, 40442,
    65972, 223418, 152905, 48550, 127833, 38024, 14220, 153487, 242343, 84205, 43332, 143215,
    240300, 128390, 184244, 39047, 29148, 156542, 166640, 24915, 112983, 50034, 43067, 25035,
    93505, 42019, 2296, 42095, 80866, 56254, 89747, 80657, 222341, 207376, 78053, 30236, 23768,
    93624, 130429, 56740, 232965, 121286, 120957, 248771, 234985, 136979, 2088, 286862, 28537,
    145812, 163234, 31559, 240284, 51482, 81280, 92269, 173815, 183897, 66619, 90148, 111185,
    215744, 93695, 297701, 248949, 222406, 77527, 24580, 290903, 279812, 267483, 242364, 200777,
    43367, 2776, 122211, 14511, 232861, 14563, 243607, 185739, 105392, 3800, 148030, 260881,
    58849, 324459, 52012, 88750, 121697, 295168, 265401, 138893, 243812, 177004, 207495, 131443,
    293856, 118336, 215916, 196856, 175619, 25796, 105654, 14884, 290172, 248784, 177160, 132573,
    112974, 13979, 90391, 175866, 281498, 130564, 203462, 132166, 284633, 143424, 220355, 195541,
    39124, 129710, 113017, 59134, 243748, 165133, 82294, 35881, 2322, 284163, 130406, 76918,
    145873, 138414, 207412, 57232, 222398, 114445, 240845, 122127, 67653, 39406, 14367, 138080,
    267563, 13344, 39449, 189124, 161688, 51507, 138534, 315202, 88518, 185763, 166311, 267615,
    52018, 59046, 226935, 225791, 290656, 253250, 12709, 309738, 132116, 153817, 39570, 225046,
    222594, 238145, 127895, 66215, 138273, 211929, 257650, 147687, 52115, 247603, 51615, 92428,
    316359, 270332, 101390, 14973, 190170, 114912, 225189, 35026, 290913, 85506, 3091, 110322,
    226964, 33813, 276445, 162561, 290431, 237331, 163657, 91161, 88585, 272965, 101852, 120899,
    87038, 137374, 136256, 66110, 58153, 84181, 181759, 128344, 105364, 14615, 88533, 145973,
    93172, 225132, 131543, 89810, 148317, 4173, 263089, 231828, 175603, 122782, 24903, 290492,
    145592, 12968, 14184, 319294, 295196, 99814, 156818, 319198, 207605]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [203978, 119629, 227173, 159855, 241729, 115859, 286940, 266426, 235197, 249601, 115904, 216322,
    190407, 267788, 216342, 251243, 300678, 304041, 295241, 115987, 148589, 333792, 5083, 263588,
    308901, 192654, 198432, 209795, 139516, 240515, 171755, 167039, 237410, 201760, 44076, 295292,
    148652, 285610, 116239, 110519, 343114, 69998, 295030, 320291, 256973, 174141, 221920, 263731,
    164113, 356644, 291269, 139674, 294073, 263813, 204283, 216702, 87856, 192973, 178265, 107509,
    16642, 118998, 94592, 216825, 26158, 295391, 116773, 294122, 167514, 330498, 44503, 291406,
    110697, 167522, 287703, 238735, 79059, 70552, 163781, 36671, 295445, 149416, 361204, 333411,
    70640, 237792, 336900, 174365, 317568, 259358, 44732, 256551, 295482, 59241, 333926, 258435,
    241109, 257501, 222883, 178699, 135399, 59297, 336536, 284230, 256567, 34623, 298209, 300302,
    244793, 17406, 313976, 345101, 204484, 345617, 305355, 210392, 305364, 361313, 363201, 270599,
    284265, 132764, 349476, 334051, 206961, 208507, 59851, 217257, 217278, 233725, 30611, 295610,
    195837, 291920, 245100, 295715, 176063, 346036, 295740, 60061, 60099, 291992, 230285, 18314,
    212796, 347850, 152812, 153505, 292054, 124434, 228686, 60207, 29558, 18460, 283599, 292138,
    334096, 283625, 187400, 150378, 158168, 294309, 200517, 334513, 140939, 150401, 228782, 96176,
    327448, 295856, 189662, 18737, 245464, 271950, 230930, 141099, 363899, 217885, 356786, 242181,
    150535, 347492, 234098, 72872, 72913, 245617, 202956, 319676, 295903, 141164, 61042, 308148,
    79652, 280724, 295932, 354096, 160314, 280792, 137066, 221014, 49171, 172217, 125207, 8328,
    19255, 235896, 37491, 267141, 295988, 294421, 320224, 8457, 292273, 168840, 150781, 306872,
    174784, 301237, 8670, 19557, 214751, 189678, 190965, 175525, 150932, 276024, 230404, 364155,
    125691, 218287, 354168, 190988, 47045, 179967, 145304, 331713, 286349, 190998, 289024, 19945,
    19998, 73515, 284059, 195914, 317334, 296041, 303355, 304584, 187802, 301402, 97259, 61735,
    90884, 292567, 350321, 73633, 294959, 141804, 79920, 169346, 296096, 218630, 338974, 351298,
    334166, 296143, 187957, 349741, 99434, 62236, 293701, 307032, 201118, 296182, 323524, 339570,
    246333, 260444, 349208, 327492, 234594, 108287, 108300, 292799, 103352, 342077, 246341, 20887,
    296236, 277726, 296269, 225557, 325213, 37086, 184516, 206147, 142332, 296293, 242627, 267302,
    169557, 219065, 85180, 151624, 184845, 357793, 21690, 332650, 29670, 322754, 201507, 181059,
    316082, 277828, 255805, 225973, 281403, 102145, 296358, 333528, 29719, 109200, 229847, 202127,
    113640, 296393, 169788, 313202, 229879, 200087, 133516, 328255, 269915, 205938, 295066,
    169923, 103756]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [37172, 16, 90916, 80193, 22330, 27510, 9121, 27473, 37565, 82, 127018, 63118, 214790, 37299,
    22428, 54853, 224833, 127135, 75808, 50726, 127146, 103763, 22664, 27699, 222120, 143019,
    30982, 98396, 40915, 50224, 50708, 91441, 103407, 75466, 48241, 38288, 113784, 55055, 242823,
    38348, 129392, 119949, 272455, 63649, 224958, 279739, 270200, 143054, 120387, 109556, 75746,
    137233, 197262, 203297, 88399, 297369, 246965, 56237, 89379, 120084, 64357, 258534, 146778,
    99638, 134827, 151935, 134071, 10169, 114171, 86844, 223607, 104953, 81036, 23845, 55881,
    315095, 104293, 175409, 127346, 12509, 55077, 267253, 55593, 1405, 130288, 91011, 248908,
    109636, 56168, 89570, 109728, 80804, 50336, 65247, 56887, 127506, 136659, 120245, 99945,
    224960, 34860, 55791, 129564, 50952, 23708, 55900, 196720, 265253, 93563, 65652, 77266,
    185888, 261725, 303293, 39217, 28988, 83680, 153268, 133732, 297379, 121512, 57895, 101589,
    50399, 137823, 241200, 13104, 39434, 4538, 166322, 166841, 253206, 42738, 171500, 12743,
    241007, 171594, 177426, 68342, 106816, 251101, 90409, 67450, 81625, 14166, 1546, 55806, 37594,
    261263, 265775, 219758, 35742, 161593, 147200, 137977, 104998, 65170, 226181, 258603, 33919,
    25216, 220052, 51239, 138030, 188953, 65446, 185568, 65580, 241246, 38696, 41767, 104747,
    37705, 77579, 136737, 357035, 67721, 14649, 3874, 206462, 210210, 78501, 223740, 154383,
    249418, 78555, 48844, 66273, 156369, 81484, 252475, 122636, 39101, 283142, 132157, 190321,
    176685, 222064, 118947, 58568, 81586, 15545, 57546, 66411, 112997, 181877, 4284, 105853,
    57608, 118152, 4327, 25063, 105903, 267017, 207779, 339838, 351598, 358354, 325967, 341913,
    192852, 308696, 319394, 257471, 118658, 208240, 26195, 247838, 191299, 241440, 179695, 168717,
    350280, 325841, 73194, 288291, 284962, 286325, 183743, 47146, 133184, 284105, 8894, 351556,
    294777, 297500, 142145, 324427, 297510, 270894, 240739, 205486, 214227, 194735, 218989,
    176172, 47671, 40666, 21590, 109070, 142652, 111493, 338557, 111822, 219267, 117653]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [27585, 27488, 50679, 9076, 54795, 249193, 91437, 49498, 214906, 225987, 27670, 49542, 102514,
    9227, 111939, 28034, 31500, 22490, 164349, 99606, 199, 31111, 161565, 54018, 305895, 22692,
    267318, 100832, 109617, 9565, 30139, 104431, 219592, 249266, 76529, 197712, 271160, 326532,
    137894, 54899, 9950, 184816, 55709, 103443, 164695, 55811, 164746, 23120, 184656, 24342,
    247397, 114322, 65532, 4480, 3659, 14592, 67781, 105508, 159600, 3015, 24130, 145040, 300144,
    24892, 25015, 58674, 139773, 5863, 295945, 264401, 357106, 199524, 239964, 109478]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [202226, 54795, 9076, 49498, 249193, 214893, 214906, 127103, 27670, 49542, 9227, 23221, 28034,
    31500, 199, 104113, 22490, 267318, 99606, 9245, 29891, 219592, 54018, 971, 119074, 9950, 9565,
    23819, 1184, 10893, 197431, 10782, 235732, 146475, 326532, 137894, 31095, 55709, 30139,
    104431, 55811, 23120, 305895, 89953, 121365, 57855, 31752, 114322, 131508, 4480, 3659, 67781,
    258820, 211856, 3015, 230007, 145040, 32484, 24892, 219914, 139773, 227899, 186742, 264401]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [49464, 27502, 230808, 50679, 9076, 54795, 22273, 232485, 27905, 27670, 49542, 225987, 111939,
    214906, 99606, 76144, 10376, 55537, 164402, 164349, 28034, 223590, 249266, 305895, 30139,
    10031, 104431, 112100, 35593, 89953, 197712, 271160, 326532, 290946, 75761, 184816, 103443,
    164695, 112235, 56136, 55637, 55828, 131073, 181397, 184656, 102628, 159412, 65532, 131979,
    4480, 243588, 37738, 165745, 121744, 323003, 159600, 3015, 24130, 115415, 206412, 15127,
    362049, 94852, 295945, 46741, 283952, 357106, 199524, 239964]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [50207, 49464, 230808, 214893, 22273, 257010, 27905, 27670, 91461, 232485, 214906, 127089,
    242687, 99606, 76144, 31003, 164349, 50260, 223590, 971, 10376, 112100, 249266, 89953, 197712,
    326532, 290946, 93295, 75761, 64013, 215173, 55637, 112068, 31335, 152018, 10893, 181397,
    235732, 302228, 23194, 93493, 290404, 121365, 190197, 195297, 65532, 192293, 243588, 211856,
    68072, 121744, 323003, 115415, 225172, 176692, 39718, 308926, 149025, 237448, 94852, 186744,
    295945, 46741, 205144, 199524, 130979, 314935]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [37172, 90916, 34154, 37565, 127018, 82, 9121, 63118, 37299, 257010, 214843, 127135, 242796,
    127146, 38306, 104113, 214893, 98396, 129928, 242687, 75458, 22923, 242823, 75746, 219518,
    23221, 63586, 85434, 146684, 76144, 134827, 143054, 111505, 89379, 82186, 197262, 188594,
    55253, 88399, 31172, 56237, 99964, 54018, 50260, 297361, 246965, 315095, 120387, 302539,
    258534, 252667, 50952, 37598, 247002, 134071, 23819, 10169, 31335, 152018, 197270, 99945,
    75874, 63942, 248908, 65604, 48444, 1011, 136673, 1679, 104930, 81036, 55806, 89570, 235732,
    155660, 130288, 91011, 261263, 265253, 89953, 226273, 65247, 297387, 336786, 121512, 127506,
    104009, 114350, 215140, 76808, 64023, 1184, 51345, 185448, 80828, 225727, 161593, 92591,
    154222, 65178, 207056, 185888, 137520, 188953, 121049, 153173, 48663, 121503, 50399, 136939,
    137823, 127854, 102463, 127678, 32484, 171594, 93295, 106663, 248742, 154160, 137977, 104998,
    104613, 65654, 77266, 165275, 33919, 121365, 165406, 185309, 101589, 270294, 241246, 122011,
    41767, 156573, 78259, 200366, 58090, 290805, 77031, 132391, 196826, 93099, 159243, 4530, 4583,
    266949, 170776, 37424, 49700, 68072, 148135, 78451, 4731, 53485, 106496, 41911, 137894,
    230007, 123065, 177426, 221619, 176692, 67355, 78712, 257402, 165874, 68342, 118947, 221636,
    15058, 90409, 105853, 147200, 51737, 3301, 65849, 262295, 171231, 188780, 138030, 236299,
    11832, 57178, 284519, 242309, 135110, 284198, 306162, 263271, 92975, 122915, 66067, 101654,
    177287, 12632, 31973, 198244, 163609, 192334, 135222, 77579, 119132, 236907, 118255, 67781,
    215991, 138193, 234958, 249501, 221832, 226464, 50464, 258820, 253206, 210853, 13630, 219856,
    24694, 249418, 66230, 68200, 81484, 146046, 152256, 230132, 190321, 176685, 42913, 225172,
    177663, 263503, 102773, 4220, 248803, 213767, 57546, 66411, 49955, 3174, 67496, 4284, 191808,
    25008, 93429, 113039, 57608, 156751, 115678, 156809, 347976, 261960, 347677, 177708, 244016,
    309599, 241761, 5067, 238551, 296986, 308926, 103068, 280013, 329957, 184329, 87798, 87820,
    201787, 348226, 307746, 174118, 70191, 304151, 154630, 139699, 297982, 273218, 257471, 300838,
    334804, 247749, 167552, 178584, 227899, 94780, 26229, 257990, 101999, 313296, 191299, 202875,
    258161, 158181, 251021, 293673, 304983, 179327, 124790, 204809, 254686, 163917, 296707,
    293404, 46806, 301219, 130749, 73194, 313151, 329617, 252138, 205144, 162509, 169177, 182678,
    315915, 245975, 97325, 290131, 351556, 221219, 97355, 269450, 265666, 286472, 229380, 327969,
    151235, 250085, 142051, 338978, 269623, 191181, 310346, 205968, 191190, 194630, 324427,
    294643, 240739, 129084, 223484, 21088, 301859, 242592, 262648, 88196, 49319, 197531, 310443,
    40666, 305232, 109070, 109113, 255771, 248533, 210729, 142652, 111822, 219277, 221304, 142772,
    360845, 200072, 130979, 184572]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [16, 52, 246890, 80193, 214790, 22428, 224833, 63363, 143019, 22664, 50726, 75808, 38348, 50224,
    103763, 178, 202226, 119949, 29891, 9266, 55055, 63611, 23951, 219453, 63649, 224958, 33629,
    113784, 9686, 272455, 10782, 170250, 30982, 31047, 9950, 170160, 55881, 64238, 146778, 12509,
    53924, 23023, 85335, 80804, 52789, 196720, 119074, 109558, 120245, 50992, 224960, 1405,
    104951, 232669, 258603, 303293, 241200, 171500, 219889, 12743, 14166, 127346, 55709, 34860,
    30139, 55791, 23845, 54051, 23120, 112045, 265775, 261725, 220052, 51239, 146475, 153268,
    57855, 65446, 166163, 57895, 114322, 104747, 42467, 232708, 67721, 3874, 206462, 42738, 48844,
    252475, 58568, 251101, 67450, 38209, 14074, 202646, 25063, 236119, 221883, 311814, 116175,
    157074, 216677, 253972, 86499, 333071, 247838, 186742, 288291, 332442, 20148, 270875, 270894,
    214227, 218989, 176172, 21590, 248551, 111493, 338557, 113617, 117653]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 22261, 52, 80207, 224833, 63363, 118895, 50726, 126, 119871, 178, 82213, 31047, 202226,
    52958, 63649, 219453, 297186, 23951, 104239, 33629, 88732, 85335, 104147, 48267, 170160,
    54956, 215173, 190036, 64238, 134897, 267252, 55709, 127989, 80804, 237888, 252611, 164688,
    136211, 1452, 160500, 23278, 243229, 98808, 303293, 261899, 262306, 13470, 91102, 159524,
    42738, 115369, 219889, 220281, 110275, 120247, 224960, 101100, 30139, 23845, 113793, 222235,
    1166, 54051, 129464, 23120, 170388, 307459, 265775, 165231, 36134, 80643, 24343, 261725,
    134973, 128113, 57855, 225110, 65446, 166163, 48673, 57895, 42330, 223436, 191963, 3874,
    243918, 53491, 4084, 66980, 128558, 170474, 48844, 252475, 122636, 265439, 305934, 220372,
    202636, 48971, 105896, 215959, 236119, 113171, 49798, 157074, 227480, 272643, 157170, 86499,
    276717, 333071, 186742, 230368, 286325, 311506, 184109, 20148, 229266, 218989, 292972, 126761]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 50207, 80193, 22273, 214790, 22428, 54853, 37844, 40915, 91461, 63198, 31003, 30982, 38288,
    38348, 224833, 103763, 222124, 55055, 50726, 48241, 297190, 55232, 109558, 272455, 117832,
    119949, 52958, 103407, 137233, 1405, 224958, 104138, 270200, 1452, 80517, 75761, 113784, 9686,
    127346, 136211, 56168, 10893, 237888, 55402, 104293, 55593, 215173, 55881, 112114, 156070,
    12509, 42738, 50996, 224960, 104953, 55791, 23367, 23845, 223590, 38752, 181397, 302228,
    215305, 241200, 232708, 133757, 211856, 290946, 48844, 14166, 120245, 103443, 112235, 34860,
    55637, 183524, 1248, 129464, 146778, 104315, 175413, 35738, 102831, 303293, 190197, 152052,
    261899, 128113, 83680, 56887, 153268, 166163, 220144, 250329, 189138, 238105, 357035, 43478,
    110115, 226612, 2902, 3874, 206462, 171464, 220281, 156369, 252475, 177097, 215588, 67433,
    251101, 39718, 81625, 136659, 25063, 207779, 351598, 341714, 341913, 84478, 307691, 116242,
    192852, 253878, 216677, 178380, 238677, 253972, 272643, 237448, 86499, 157231, 94852, 273466,
    186744, 217019, 350280, 288291, 286325, 183743, 270875, 200680, 199524, 270894, 214227, 74656,
    21590, 338557]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [50207, 246890, 22273, 214790, 230861, 63363, 34203, 82213, 37844, 222130, 40915, 118895, 54956,
    52958, 91461, 31003, 224833, 63198, 55055, 31116, 31047, 33629, 117832, 297190, 1027, 235928,
    48267, 307410, 170159, 85335, 30982, 80244, 104147, 103407, 241977, 55232, 136211, 100797,
    104293, 181397, 113784, 31221, 127346, 1452, 345741, 237888, 246951, 120245, 1405, 103443,
    64152, 215173, 160500, 146778, 302228, 104315, 109828, 102980, 89533, 23367, 54051, 76828,
    112100, 223573, 332923, 265775, 215305, 220144, 243374, 102942, 191878, 15275, 121638, 159524,
    290946, 219889, 110275, 305934, 39718, 14166, 63692, 50996, 64013, 164688, 49572, 38752,
    236814, 101143, 165231, 80643, 41513, 24343, 261899, 153268, 65446, 93642, 84172, 136247,
    92896, 105140, 66661, 58039, 25621, 232630, 192150, 197021, 115198, 42467, 110115, 58360,
    32387, 2902, 191963, 177535, 206462, 14727, 159590, 220281, 132582, 67401, 15119, 251101,
    39703, 325511, 201014, 174000, 25063, 105896, 294016, 139061, 263506, 350932, 207714, 84478,
    49798, 161001, 291222, 253878, 216677, 355725, 272643, 237448, 332044, 216937, 276717, 171957,
    94852, 273466, 18511, 60360, 310107, 319548, 363253, 286325, 352625, 203049, 210966, 199524,
    131313, 214227, 27109, 270067, 239979, 74656, 21590, 292972, 319843, 229810, 248551, 126761,
    304926, 129283, 109478]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [221772, 80193, 90916, 22273, 22330, 230808, 27510, 22290, 37565, 49464, 27473, 214790, 9121,
    37299, 257010, 22428, 119949, 27905, 230861, 222124, 30982, 98396, 75466, 31003, 40915, 23097,
    27670, 91441, 9379, 38288, 50708, 54853, 22519, 222130, 129392, 48241, 127089, 109520, 55055,
    35496, 31580, 113784, 91461, 242687, 203547, 22635, 31059, 38348, 120144, 188594, 55253,
    164349, 55061, 76309, 214906, 22666, 34284, 633, 164402, 272455, 35828, 11062, 276306, 64388,
    243119, 137233, 88399, 1405, 55791, 10169, 50956, 99964, 309389, 11102, 34911, 184595, 109558,
    131646, 64013, 10376, 249266, 89250, 120245, 252667, 55934, 129564, 55881, 64353, 230655,
    209128, 104293, 197270, 55593, 99945, 1546, 103443, 112235, 34860, 23367, 55637, 91045, 51161,
    223590, 109636, 112068, 37598, 241055, 181397, 35593, 170649, 65874, 137501, 153268, 77031,
    75761, 63701, 127346, 35604, 248904, 56168, 55828, 1248, 56093, 82235, 1312, 112100, 82518,
    104600, 137665, 112136, 1825, 65279, 251528, 3380, 250303, 203633, 282993, 56853, 128095,
    190197, 28520, 65532, 127506, 241200, 231466, 105140, 226980, 252878, 134000, 43478, 85650,
    221832, 241347, 68072, 78501, 290946, 232188, 243716, 252475, 93295, 75746, 1000, 56136,
    56237, 215173, 64023, 91925, 88681, 93493, 33901, 35742, 89953, 41513, 197712, 242229, 299527,
    81190, 166054, 134170, 100310, 203856, 25216, 66575, 28988, 50362, 164969, 83680, 42179,
    159412, 230032, 65446, 197858, 101589, 131979, 184926, 215354, 137823, 143155, 84172, 284181,
    284198, 163556, 132349, 92896, 200366, 14262, 159425, 57222, 58039, 92975, 241290, 293874,
    184930, 251779, 14491, 43428, 238105, 357035, 243588, 240412, 14625, 13542, 67918, 67948,
    67979, 206462, 159524, 220194, 210210, 4681, 166905, 200392, 24091, 249418, 118119, 171500,
    48844, 14864, 215588, 283142, 132157, 225172, 176692, 156809, 297792, 207714, 351598, 308926,
    315239, 174151, 253878, 94996, 95019, 242419, 193264, 275197, 320008, 357768, 290233, 217338,
    258161, 343326, 96061, 251011, 330685, 304983, 319548, 319580, 295945, 284796, 241440, 179695,
    298829, 46741, 229031, 144077, 288291, 269233, 303565, 301354, 286325, 357106, 183743, 199524,
    194735, 239964, 205915, 47671, 21590, 142652, 119052]
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16, 37172, 50679, 127146, 111939, 54795, 82, 27502, 75816, 225987, 63118, 103763, 127018,
    229978, 99638, 134819, 75843, 63368, 10031, 195267, 27523, 104139, 55077, 151935, 134071,
    104431, 315095, 55537, 271160, 290404, 223740, 224960, 38709, 23845, 170288, 175463, 86844,
    155660, 185888, 261725, 77579, 25639, 326532, 266737, 115415, 339838, 308696, 297500, 142145]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [37172, 34154, 127018, 82, 63253, 127146, 214893, 143054, 134071, 134819, 103763, 85335, 33669,
    315095, 237888, 104315, 65170, 121053, 223740, 177426, 1011, 136211, 1452, 152018, 54012,
    155660, 185888, 290404, 261899, 144959, 105040, 101207, 284519, 122915, 101654, 232708, 2902,
    39101, 115415, 244016, 308696, 293675, 289849, 310107, 255429]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [82040, 50679, 82, 27502, 111939, 63253, 22579, 75816, 188610, 33544, 134071, 54835, 75843,
    103763, 30971, 231174, 225987, 10031, 104431, 257546, 55303, 27523, 104139, 229978, 63368,
    134835, 170288, 175463, 237109, 1490, 54012, 120286, 55537, 271160, 290404, 189012, 258757,
    75674, 224960, 38709, 136211, 87363, 27741, 30128, 1243, 76418, 241175, 86844, 23456, 1629,
    237888, 41525, 238181, 185888, 170627, 56818, 261725, 144959, 195297, 38696, 92976, 14584,
    2902, 266737, 165805, 115415, 140032, 292127, 289849]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [88383, 34154, 82040, 63253, 22579, 134071, 143054, 54835, 257546, 9780, 27523, 104139, 31116,
    120568, 10031, 175463, 237109, 54012, 104315, 89593, 65178, 56866, 121053, 121958, 177426,
    75674, 30971, 38709, 136211, 87363, 30128, 170288, 1452, 76418, 241175, 31335, 23456, 152018,
    1490, 1629, 237888, 238181, 65255, 56818, 48530, 93642, 101207, 102976, 258757, 78377, 2902,
    132459, 271693, 292127, 72762, 363462, 113602]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [221772, 37172, 34154, 22273, 37565, 9121, 214790, 37299, 22519, 257010, 30982, 22635, 40915,
    34203, 230861, 37844, 222130, 31003, 63198, 34284, 75761, 222124, 63253, 91461, 235928,
    113784, 242687, 9780, 307410, 75466, 55253, 31270, 134819, 172716, 134071, 63586, 88399,
    143054, 38288, 31116, 85335, 63692, 246951, 31221, 64353, 237888, 104138, 48267, 120604,
    112114, 129432, 111092, 136211, 50956, 1629, 111505, 226143, 181397, 252558, 89533, 222025,
    91045, 35828, 38752, 144736, 89379, 23450, 302228, 50996, 64152, 302539, 64673, 146778, 64013,
    1679, 23819, 10169, 35604, 76808, 1274, 37598, 309389, 51043, 197270, 104315, 120245, 1405,
    252667, 104940, 51161, 345741, 23319, 238160, 35915, 87183, 28520, 137520, 51862, 247432,
    99945, 103443, 170976, 81028, 23367, 1452, 23456, 152018, 56093, 223573, 219720, 236814,
    65178, 165275, 215305, 137501, 171231, 190197, 121053, 109828, 137823, 220144, 92896, 102462,
    215588, 93295, 278857, 112235, 130288, 215173, 215140, 55637, 183524, 223590, 31335, 1312,
    88681, 112100, 101143, 92591, 89953, 154160, 102831, 111111, 33919, 165291, 316194, 231447,
    11694, 152052, 261899, 153268, 185531, 131521, 166163, 103867, 38642, 121503, 50399, 307438,
    284519, 78259, 15275, 134000, 293874, 192273, 192293, 4387, 93700, 197021, 58232, 251692,
    250845, 191904, 133757, 110115, 93161, 13476, 206462, 210704, 68072, 173541, 159590, 78501,
    200392, 219856, 24091, 290946, 232188, 226645, 32484, 123065, 14864, 171594, 177426, 32539,
    230132, 78712, 305934, 114350, 64021, 1490, 76828, 51365, 154222, 41513, 203856, 188780,
    28988, 195297, 128113, 93642, 236682, 206353, 215354, 128160, 270294, 127506, 348189, 122011,
    57178, 84172, 191878, 105140, 112419, 66661, 58039, 122915, 66067, 25620, 132391, 12632,
    192150, 78293, 186211, 196234, 68508, 159485, 51497, 4496, 135222, 357035, 185721, 243588,
    128378, 159243, 148281, 14649, 161756, 78375, 58394, 238124, 87548, 2902, 50464, 43522, 67955,
    215840, 14727, 220223, 192010, 66230, 66253, 106496, 136305, 220281, 230007, 68200, 243716,
    166568, 225172, 291062, 159757, 296473, 297792, 334358, 202767, 115977, 351598, 312039,
    296522, 341714, 315239, 312066, 84478, 279998, 329959, 110499, 307691, 238607, 348224, 49798,
    307746, 350509, 174151, 204234, 70191, 253878, 139699, 216677, 273218, 216772, 278493, 101948,
    227635, 167462, 227753, 238677, 331026, 209569, 258161, 292127, 296570, 271880, 304983,
    310107, 319548, 319580, 72762, 248253, 326371, 354484, 36823, 201896, 252095, 332734, 229031,
    301219, 130749, 73194, 363462, 183743, 62020, 218640, 223981, 296145, 286472, 210966, 330125,
    74184, 188116, 269623, 199498, 200680, 199524, 246398, 240739, 240752, 110881, 21088, 108557,
    214227, 49319, 133375, 40666, 225590, 225601, 21590, 319843, 300101, 248551, 142652, 338557,
    360845, 240101]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [22290, 80193, 90916, 22428, 27670, 54853, 22666, 98396, 48241, 260, 38348, 35496, 214893,
    164349, 214906, 38306, 109520, 111635, 127089, 52958, 31580, 137233, 633, 99964, 11062, 75746,
    315095, 109558, 9686, 55593, 55791, 55749, 55881, 50418, 223740, 1011, 127346, 104953, 56237,
    1248, 129464, 243119, 104293, 242229, 65874, 163556, 241347, 48844, 34860, 248908, 56168,
    112068, 160500, 35593, 51345, 93493, 35738, 197712, 155660, 207056, 112136, 65255, 83680,
    120712, 101589, 65532, 101207, 104009, 57222, 119132, 238105, 43478, 4583, 25639, 3874,
    220194, 267634, 37470, 166905, 249418, 252475, 161831, 177097, 190321, 263489, 101899, 87781,
    192852, 178380, 216836, 355709, 339531, 350280, 144077, 269233, 232305, 286325, 294643,
    262648, 109243]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [246890, 90916, 104113, 260, 80244, 214893, 206053, 38306, 247, 54956, 52958, 104147, 63579,
    100766, 31047, 56237, 225909, 120387, 243119, 64660, 234863, 22674, 241977, 83202, 55741,
    80417, 206068, 55749, 127989, 160500, 137250, 50418, 1011, 127346, 104953, 63783, 1248,
    129464, 63815, 48506, 258551, 119145, 201649, 102980, 121638, 110275, 177097, 41949, 48444,
    134583, 1027, 248904, 1509, 80643, 185888, 120712, 297387, 252836, 121512, 101589, 170764,
    104009, 136247, 192250, 185952, 290992, 2743, 235062, 115198, 13448, 257889, 25639, 159524,
    37470, 114686, 161831, 67227, 190321, 201584, 272491, 257402, 263489, 347976, 101899, 294030,
    69117, 291222, 216836, 355709, 305803, 158177, 292246, 351243, 363186, 339531, 19522, 47026,
    352625, 203049, 20342, 239777, 142051, 191181, 191190, 294643, 27109, 262648, 239979, 47659,
    277755, 292988, 210729]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [22290, 27510, 22330, 90916, 230808, 27905, 82040, 49464, 22428, 83146, 48241, 54853, 98396,
    27670, 23097, 164349, 50708, 22579, 35496, 247, 203547, 38348, 137233, 155093, 22674, 129392,
    219450, 31580, 55061, 38306, 241977, 27964, 249266, 9180, 31059, 63701, 1027, 137250, 11064,
    243119, 75569, 158966, 55593, 87363, 175463, 241175, 237109, 48530, 121512, 121958, 66157,
    214906, 75754, 9655, 1000, 127346, 55934, 56237, 34860, 30128, 120568, 63783, 127989, 248904,
    109636, 76418, 1248, 160500, 1509, 55881, 99964, 11098, 35593, 89593, 93493, 35738, 197712,
    238181, 242229, 66575, 83680, 293842, 65532, 24513, 131979, 101207, 242295, 284181, 163556,
    57222, 102980, 119132, 238105, 43478, 67979, 267634, 241347, 166905, 252475, 307568, 298829,
    292246, 144077, 269233, 47026]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [22261, 27450, 82040, 48179, 54853, 260, 48241, 22579, 164349, 75569, 23097, 247, 214893,
    111635, 63579, 31580, 54956, 206053, 22674, 219450, 104147, 203547, 27964, 241977, 83202,
    225909, 40848, 87363, 80417, 11064, 206068, 52958, 160926, 127989, 99965, 137250, 65606,
    134583, 104953, 30128, 120568, 63783, 1466, 129464, 160500, 48506, 222502, 119145, 42778,
    1000, 104437, 1027, 131766, 64238, 109657, 51345, 93493, 35738, 238181, 65849, 120712, 293842,
    65532, 24513, 101207, 340158, 243857, 192250, 185952, 290992, 102980, 224365, 159524, 220194,
    267634, 114686, 66157, 67070, 177097, 175678, 67227, 201584, 101899, 238649, 337956, 216836,
    355709, 239470, 232305, 47026, 314318, 300237, 203049, 20342, 262648, 210729]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [37172, 246890, 34154, 22427, 83075, 54867, 98415, 164225, 54956, 146643, 52958, 49485, 260,
    22861, 100666, 222130, 104113, 40886, 34203, 31047, 52726, 33845, 9536, 214893, 9506, 80244,
    129932, 235928, 158919, 85434, 104147, 430, 119961, 48267, 88732, 246951, 23221, 9963, 219518,
    102378, 297186, 215011, 85335, 120017, 9700, 469, 63475, 307410, 143054, 50260, 102389,
    117807, 63692, 146694, 109603, 83202, 302539, 64660, 31116, 250417, 225909, 131675, 129447,
    80761, 23283, 237888, 191295, 76146, 100797, 206068, 10289, 64152, 89533, 136211, 64491,
    129464, 236069, 144692, 753, 161046, 266028, 55900, 1184, 23120, 89711, 234863, 252454, 37329,
    248693, 63783, 203585, 34475, 345741, 86926, 202249, 112001, 10385, 103477, 40475, 252667,
    113793, 160500, 104409, 263209, 76770, 215173, 49572, 23053, 76808, 100964, 1452, 30169,
    104940, 1027, 64634, 120247, 10169, 215140, 23353, 55749, 64021, 1058, 63815, 51673, 37598,
    252836, 195329, 38024, 104712, 29088, 50996, 30348, 332923, 114218, 247256, 65178, 24343,
    165275, 164913, 215487, 266319, 200312, 128113, 121049, 290798, 28537, 65972, 225110, 165412,
    152905, 272860, 236299, 56476, 155893, 11747, 137783, 220096, 83838, 81280, 240336, 303841,
    133693, 53403, 65585, 91761, 120582, 82229, 144470, 137627, 155807, 236814, 11171, 219957,
    154222, 51737, 80643, 112361, 238201, 185888, 243431, 198155, 11694, 222526, 2680, 120853,
    258731, 2712, 249096, 41711, 200201, 236232, 185309, 77423, 220117, 11945, 129646, 13100,
    147351, 147778, 215389, 56628, 56651, 51345, 185448, 92591, 165231, 159158, 76585, 25216,
    31884, 80474, 262295, 171231, 50362, 262306, 262162, 154295, 24420, 56388, 120712, 153594,
    93642, 31734, 24021, 78198, 57021, 57051, 136596, 128160, 136247, 184163, 119145, 78259,
    290992, 240845, 290805, 290870, 112457, 114506, 66980, 114742, 220281, 41911, 237987, 263089,
    110275, 132140, 278004, 173285, 24766, 171594, 177426, 38143, 190321, 66334, 192063, 225172,
    51641, 106663, 285224, 165087, 105766, 98767, 105819, 248750, 165930, 40554, 39718, 93429,
    59134, 24234, 219914, 159660, 88585, 68908, 14184, 92522, 98810, 206424, 117917, 84172,
    156573, 12547, 136264, 105996, 58039, 101262, 114435, 106030, 93026, 93055, 112607, 198197,
    164066, 132391, 2743, 290901, 186198, 66809, 68508, 185698, 84205, 200777, 106082, 215799,
    130542, 181591, 80734, 135222, 128327, 122252, 3685, 105413, 105425, 110149, 58360, 156204,
    181761, 257889, 161756, 57384, 216181, 226612, 138193, 118302, 128390, 266949, 166311, 202675,
    249364, 343976, 225039, 159524, 265401, 42570, 166863, 283103, 59046, 43860, 225791, 147649,
    54177, 68092, 237968, 173874, 171452, 253267, 219856, 38897, 4084, 4099, 78518, 118124,
    232917, 219884, 67070, 138273, 111333, 110263, 148313, 279846, 114772, 32484, 39629, 177097,
    253092, 67227, 13840, 89037, 123182, 51617, 215922, 41949, 243825, 285214, 176692, 172740,
    105722, 270361, 305934, 165874, 90339, 15055, 213767, 90409, 190178, 105837, 195543, 216117,
    93409, 207345, 4326, 103008, 105896, 98786, 102942, 115129, 58775, 307540, 121638, 112634,
    230079, 43298, 15327, 43324, 267481, 93713, 159485, 39449, 189124, 51965, 43399, 52607,
    176611, 138176, 159243, 138560, 78375, 154176, 25639, 106201, 2902, 24606, 58452, 67918,
    173855, 215565, 166381, 230099, 156303, 114686, 4731, 207495, 30481, 106391, 220246, 4128,
    123065, 201584, 221629, 171650, 78712, 102773, 183681, 67401, 84005, 43014, 237341, 243852,
    67496]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -1, -2) (1, 1, 0)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [191808, 25008, 164083, 340027, 243748, 3196, 3203, 203902, 100419, 197026, 291046, 291082,
    238357, 115678, 183910, 294030, 278897, 291141, 319198, 223789, 263506, 203964, 94371, 69218,
    249591, 301703, 49040, 272292, 237410, 69731, 227313, 279998, 278051, 116145, 148652, 87830,
    348226, 358144, 313757, 270384, 69953, 113171, 49798, 44239, 70074, 291210, 291222, 221920,
    148935, 315332, 16386, 174172, 291269, 294075, 361092, 139699, 291295, 167341, 257970, 192955,
    291306, 116623, 220469, 222850, 348296, 227480, 87885, 16627, 195676, 175937, 16782, 320770,
    328815, 280165, 227745, 251962, 355709, 309000, 355725, 291392, 247749, 268009, 363716,
    186563, 167585, 44527, 216927, 341136, 291440, 157137, 272643, 178561, 211585, 5734, 36671,
    330233, 214169, 315434, 276717, 26175, 213881, 160074, 275994, 94780, 291459, 237806, 259329,
    280256, 317582, 171957, 300392, 273466, 190606, 17138, 157307, 278504, 292127, 124563, 150378,
    18473, 35127, 189596, 292144, 136353, 18514, 251021, 292165, 292204, 356922, 271910, 292223,
    205776, 230930, 235582, 349633, 286132, 60649, 141099, 338341, 254726, 150535, 217893, 286158,
    325431, 347492, 60805, 36823, 252048, 256756, 201896, 323849, 39912, 204901, 237481, 72972,
    61042, 280736, 19002, 324597, 73097, 218110, 292260, 292287, 130730, 364173, 301254, 245745,
    283936, 329617, 292341, 292352, 347041, 224685, 260142, 172334, 179840, 144663, 73287, 300036,
    90827, 292384, 158670, 162379, 125633, 187606, 292428, 172358, 269299, 169096, 269323, 33149,
    284807, 267290, 286349, 191000, 49220, 239584, 275810, 73515, 293474, 125857, 292515, 280997,
    218400, 169165, 284059, 284071, 169177, 292537, 292547, 221157, 184109, 125925, 221177,
    301402, 20148, 20163, 61702, 182702, 336754, 30791, 61735, 245975, 163972, 292569, 292581,
    169249, 310320, 221219, 292604, 350350, 292613, 163984, 175009, 180141, 301411, 292655,
    158844, 237244, 126088, 62020, 189759, 62080, 73835, 304683, 324046, 327831, 117172, 335976,
    151262, 255320, 335390, 180372, 311373, 269623, 191177, 242565, 188236, 218876, 260444, 20767,
    108204, 206563, 360103, 108300, 292799, 205487, 202060, 213432, 281237, 131313, 27109, 270067,
    255467, 47476, 126308, 206147, 314879, 169524, 262527, 242627, 239979, 108669, 151406, 310989,
    269750, 239987, 151512, 126474, 126512, 232067, 292863, 335139, 199707, 29651, 142466, 223361,
    225605, 292924, 136036, 136048, 266700, 288924, 292949, 292972, 286651, 322754, 276249,
    181059, 276106, 292988, 281379, 293020, 321924, 281605, 286692, 210729, 102145, 208985,
    173043, 293809, 142731, 169668, 188440, 276136, 246753, 219277, 299333, 221286, 221304,
    275675, 345470, 109216, 169788, 205587, 293052, 142858, 126763, 304926, 281467, 133483,
    293084, 293098, 133506, 136086, 314935, 126947, 293120, 328267, 22231]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -1, -2) (1, 1,
  0) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -1, -2) (1, 1, 0)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [52, 90900, 257010, 75458, 22456, 75571, 164316, 37844, 48227, 50743, 99559, 219456, 104096,
    33629, 100644, 30034, 34755, 82213, 172803, 127135, 76193, 242687, 37583, 9500, 54987, 50819,
    127272, 9441, 134071, 100758, 63320, 219482, 63363, 127325, 27936, 137217, 91616, 55253,
    170160, 98459, 274763, 267252, 31172, 219490, 48473, 104138, 297361, 146844, 82252, 82186,
    56237, 23460, 91725, 64238, 89379, 104239, 134583, 136673, 80797, 256864, 146712, 76598,
    127989, 111505, 247030, 1011, 143117, 23264, 109657, 31510, 100269, 164688, 57643, 1213,
    23254, 152018, 37627, 88681, 195262, 104315, 56120, 1679, 55606, 248904, 1166, 54579, 91814,
    214095, 129958, 170334, 137520, 155591, 240284, 225846, 120594, 91011, 114350, 120614, 34297,
    188683, 1291, 91740, 1807, 175661, 191838, 145873, 153173, 297387, 39301, 269947, 293955,
    92269, 154147, 56208, 135060, 222235, 51161, 31335, 23899, 127704, 265775, 226247, 266057,
    121416, 11711, 40442, 145812, 51796, 92809, 103867, 102920, 48691, 195358, 137823, 77429,
    122011, 173815, 92873, 14269, 148135, 226493, 177160, 166640, 31294, 127548, 120734, 1553,
    23819, 104424, 215155, 145528, 98782, 161593, 159401, 37354, 225056, 36134, 51401, 155690,
    65247, 196786, 219789, 188780, 12364, 138030, 261899, 128102, 133721, 11786, 131181, 35952,
    201457, 11914, 39318, 56623, 135110, 144981, 67632, 105140, 15275, 102980, 138449, 25606,
    240390, 128266, 105257, 231762, 118202, 235062, 13448, 156284, 226935, 191981, 13630, 53485,
    24694, 53491, 131457, 128558, 156590, 219889, 66215, 170474, 211929, 78574, 67119, 295000,
    175619, 265439, 105654, 14884, 230132, 34401, 290172, 253130, 42913, 67355, 152280, 114866,
    118407, 24903, 156542, 118947, 15058, 15119, 203462, 162561, 39124, 203832, 283163, 48444,
    51709, 55806, 64804, 159027, 89953, 112340, 3301, 134973, 136979, 65560, 121171, 104009,
    247485, 122017, 191878, 102463, 122915, 289253, 25621, 122175, 24580, 58153, 66783, 36291,
    236318, 43332, 42467, 154316, 93076, 181759, 192319, 13421, 92381, 250847, 51507, 4530,
    215991, 195456, 3800, 260881, 91102, 184244, 249501, 258814, 216030, 191963, 225132, 210704,
    159567, 253427, 215916, 127895, 29244, 191738, 137894, 153291, 68200, 175603, 92430, 14957,
    146046, 93295, 67303, 148205, 35026, 4220, 92480, 112974, 84388, 145737, 281490, 143424,
    220355, 290431, 247652, 39113, 303342, 54193, 165133, 99102, 352989, 349883, 296473, 139061,
    111723, 353924, 241743, 241744, 297871, 69676, 167039, 54489, 210948, 87820, 212107, 201785,
    362510, 69998, 161001, 174118, 273218, 139749, 212246, 220486, 227635, 44439, 248817, 216825,
    244484, 294122, 167552, 294149, 186671, 295441, 44732, 101991, 258161, 304445, 305803, 294309,
    294351, 258290, 293404, 189662, 271950, 96258, 96367, 81879, 325411, 294364, 72913, 245606,
    245617, 202956, 319676, 294387, 86221, 292246, 339531, 8597, 19522, 73194, 19557, 294508,
    340065, 73266, 272047, 125691, 47045, 179941, 275736, 275601, 205211, 224918, 79859, 191504,
    229266, 97259, 290131, 324403, 97379, 294602, 281120, 152719, 187912, 218630, 338974, 62236,
    293701, 142055, 311778, 234463, 97618, 362774, 99471, 62434, 349208, 251569, 294643, 103352,
    328114, 133266, 355218, 308484, 142380, 133375, 219065, 85180, 47659, 277755, 293274, 21557,
    119495, 213595, 269788, 109113, 300101, 349800, 225619, 74999, 225973, 21828, 111822, 29740,
    202127, 240115, 183803, 130979, 40229, 118865, 102177, 175398]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [22261, 22313, 80207, 52744, 9121, 63118, 82, 50726, 127018, 37830, 50768, 75625, 219453,
    100694, 286, 38371, 127146, 242823, 38306, 9288, 63273, 9523, 146684, 178, 246965, 118895,
    302001, 197270, 48163, 161565, 203614, 120387, 235954, 34836, 9419, 23022, 301661, 101100,
    196747, 22923, 215066, 98597, 10456, 134897, 240207, 226259, 93574, 200215, 9206, 105082,
    50952, 23861, 54051, 64035, 226032, 82131, 258534, 265253, 307459, 232577, 137977, 176455,
    261717, 11725, 247397, 260761, 163238, 121512, 14220, 222398, 115369, 52123, 203449, 48997,
    224960, 10121, 27740, 40453, 50284, 1274, 153575, 170388, 251585, 147200, 92618, 207056, 2296,
    147444, 32225, 76969, 121477, 121965, 56585, 101589, 309697, 132309, 201648, 101654, 241332,
    192151, 13470, 221834, 49700, 52018, 78451, 238225, 196856, 48844, 68182, 14973, 28685,
    114912, 290492, 68342, 24915, 15557, 294748, 66411, 4284, 197040, 78866, 164113, 157074,
    330498, 157170, 94809, 333071, 174365, 116994, 329089, 191299, 298838, 205144, 97036, 315915,
    335076, 176186, 229847]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [22261, 22313, 80207, 52744, 9121, 63118, 50726, 22565, 50709, 50768, 164248, 9172, 214831,
    219453, 119873, 29871, 9288, 38371, 146684, 27695, 169970, 154019, 219419, 63732, 178, 242823,
    38343, 55027, 214913, 241977, 170038, 215042, 170191, 301661, 302001, 117985, 279042, 54899,
    215066, 120383, 76664, 235954, 34836, 98597, 10456, 120387, 226259, 31223, 206985, 23377,
    161565, 203614, 196747, 10655, 87140, 9419, 22923, 118895, 271085, 159327, 160926, 105082,
    23831, 76613, 76370, 188688, 250789, 82130, 134897, 260748, 240207, 164788, 104818, 92151,
    260761, 223418, 121965, 78451, 52123, 123204, 14096, 48997, 2143, 10125, 28399, 101100, 37903,
    54051, 1274, 235670, 170388, 114151, 111085, 11482, 282541, 147200, 92618, 77266, 89657,
    261717, 121379, 161630, 163238, 11818, 232622, 121477, 101589, 262321, 340158, 181447, 275853,
    201648, 251068, 66663, 192184, 49700, 102264, 243895, 170785, 123042, 115369, 258867, 53211,
    68182, 105619, 147725, 203449, 170892, 191769, 173608, 272491, 28685, 68342, 293284, 165092,
    251103, 25926, 294748, 201014, 220374, 24965, 276458, 251172, 67543, 197040, 94330, 212090,
    164113, 26103, 270408, 300442, 216854, 85775, 157170, 117061, 73256, 205144, 97036, 47229,
    29635, 292630, 61974, 136491, 176186, 52384, 357793, 272762, 182955, 299382]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [22261, 80207, 27450, 37565, 214790, 126, 127018, 63158, 37830, 50768, 169966, 286, 63273,
    31003, 100694, 75629, 247, 34243, 296, 86644, 104167, 38371, 242823, 38306, 9780, 146684,
    23951, 9523, 301661, 246965, 235954, 34836, 75725, 117832, 48163, 63198, 170191, 222025,
    50952, 120387, 127284, 34803, 241977, 31221, 80417, 111131, 197270, 41695, 22923, 113784,
    127563, 23478, 76828, 117985, 146778, 93574, 132233, 196856, 9206, 118895, 271085, 160926,
    28061, 23367, 35604, 23377, 1242, 91915, 64035, 226032, 240182, 82131, 50926, 41513, 210615,
    147444, 122877, 220144, 171404, 52115, 123204, 10125, 40453, 249233, 1429, 1274, 223573,
    64706, 265253, 251585, 48506, 65123, 232577, 147200, 33919, 170568, 215305, 165291, 163447,
    42161, 203856, 32233, 3462, 133988, 122862, 185568, 101589, 104736, 201649, 66661, 39406,
    293874, 263292, 223436, 49700, 112741, 52018, 206462, 14727, 153360, 225158, 192010, 216197,
    222594, 89810, 221870, 51615, 272491, 101390, 43708, 85506, 290492, 191803, 4761, 24915,
    251101, 39703, 130564, 325511, 201014, 78866, 216677, 330498, 167522, 237448, 332044, 259358,
    26229, 256551, 191299, 158177, 338050, 8457, 130749, 8670, 252138, 205144, 256786, 174921,
    317334, 169281, 47499, 229847]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [22261, 22313, 214790, 52744, 27450, 50709, 50768, 164248, 75625, 286, 206053, 22555, 31003,
    9332, 247, 100694, 27695, 242772, 63273, 34243, 104167, 337, 48163, 38343, 29871, 9780, 63732,
    231055, 301661, 170191, 275241, 172716, 41270, 120383, 9206, 235954, 241977, 31221, 215066,
    171007, 224949, 22674, 63198, 159327, 10456, 279042, 183504, 50918, 226259, 9523, 271085,
    98597, 131766, 111131, 219935, 10997, 182994, 196747, 223573, 93574, 132231, 258551, 88426,
    160926, 24286, 55741, 23831, 35604, 23377, 1274, 188688, 117985, 219657, 111085, 164788,
    232577, 120702, 163238, 223418, 11818, 122877, 102642, 220144, 58953, 171404, 159590, 48997,
    34836, 2143, 104953, 10125, 28399, 28061, 40453, 76613, 1242, 109636, 1466, 235670, 64035,
    226032, 114151, 10084, 134897, 119077, 34359, 65133, 104818, 92618, 146901, 203856, 161630,
    134634, 316994, 122862, 232622, 172892, 121965, 262321, 340158, 104736, 53423, 201649, 66663,
    115253, 198285, 192184, 114577, 52018, 41797, 102264, 243895, 54160, 223455, 220227, 153360,
    4707, 225158, 123042, 121793, 222594, 68182, 28685, 42936, 110313, 43710, 85506, 68426, 4761,
    251101, 39703, 294748, 261435, 201014, 251172, 275865, 311701, 328730, 306344, 271403, 16438,
    85775, 157170, 332044, 227873, 5875, 256551, 228030, 8670, 256786, 206602, 174921, 229253,
    180175, 234353, 218697, 99434, 325235, 272762, 219295, 182955, 221365]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [54774, 22261, 22313, 52, 257010, 75458, 100777, 75571, 164248, 50709, 48231, 214831, 22565,
    52744, 37844, 22456, 9172, 219456, 82213, 29871, 119873, 27695, 104096, 219417, 34755, 27936,
    146, 127135, 9500, 63363, 154019, 33643, 170191, 88426, 206985, 215042, 54899, 235952, 38343,
    219500, 127325, 274763, 31223, 63579, 271085, 64647, 113762, 215066, 91814, 49558, 50966,
    183504, 251590, 242772, 111505, 64238, 203614, 231055, 164688, 248904, 170499, 10997, 224949,
    63320, 55741, 127989, 109657, 34836, 98597, 215155, 10456, 111131, 23460, 64195, 56031, 37627,
    23264, 117985, 82130, 159327, 1011, 51651, 80559, 127548, 120734, 23831, 55606, 222235, 55806,
    183524, 23377, 76613, 232158, 235670, 188688, 219578, 76273, 109894, 215226, 104818, 269947,
    11395, 191773, 294748, 261435, 48997, 112496, 103444, 64284, 136673, 77937, 24286, 51709,
    10125, 37903, 101117, 1213, 63960, 1166, 1242, 34297, 1177, 76370, 188683, 1291, 219657,
    10084, 215609, 98626, 164788, 265775, 98782, 34359, 36134, 226247, 226259, 98653, 87140,
    175661, 92151, 197933, 196786, 121379, 145873, 161630, 121416, 12366, 181429, 163494, 155591,
    92809, 38834, 129628, 12430, 104866, 104736, 263348, 144964, 181447, 260895, 115253, 192184,
    58953, 101350, 173911, 106576, 24861, 230132, 85982, 123204, 152092, 42913, 114850, 68297,
    216106, 190170, 85506, 15058, 236350, 15119, 201014, 247652, 90417, 14096, 24206, 101851,
    1108, 48444, 134916, 160926, 104953, 104424, 104487, 1466, 31343, 127704, 88681, 165155,
    196253, 48506, 119077, 11482, 65133, 225056, 176414, 134973, 261742, 155879, 219789, 48537,
    11711, 3442, 164980, 203665, 134634, 163238, 183220, 51796, 50373, 48691, 232622, 121477,
    39301, 121965, 35952, 39318, 56623, 262321, 77429, 340158, 104009, 12530, 144981, 201649,
    14269, 251068, 66663, 319150, 138449, 155939, 295099, 91102, 37412, 138600, 198285, 216030,
    171354, 191963, 3835, 114581, 41797, 58508, 14684, 159567, 102264, 243895, 68216, 93274,
    36462, 248722, 14957, 93295, 200953, 341879, 170892, 247637, 272491, 67303, 28685, 165067,
    115444, 225189, 136335, 92480, 68394, 84388, 106823, 112981, 165092, 145737, 251103, 15557,
    39703, 276445, 220359, 220374, 332854, 54193, 203832, 93451, 25033, 118491, 275865, 311701,
    111723, 328730, 241744, 314540, 271403, 16168, 312087, 201785, 90610, 69998, 16622, 220486,
    270408, 192998, 333870, 247770, 157202, 341156, 295441, 293740, 70671, 44732, 101991, 228030,
    73368, 335880, 338366, 269280, 288395, 340080, 336603, 281713, 337339, 284969, 133157, 281557,
    97036, 158708, 245951, 269360, 256786, 206602, 281049, 191504, 47229, 284119, 37792, 134565,
    130836, 310680, 324403, 29635, 152719, 292630, 180147, 274978, 136491, 133266, 357682, 308484,
    111822, 272762, 344760, 219295, 109449, 195221, 118865, 102191, 175398]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [35277, 63118, 91413, 80336, 50768, 75489, 232082, 40869, 242687, 33629, 172803, 9931, 63752,
    178, 170038, 380, 170160, 31172, 89379, 55027, 82252, 104239, 31477, 246976, 85562, 31654,
    100269, 170334, 98459, 9419, 57643, 76598, 56237, 114350, 120614, 54051, 38763, 1274, 109976,
    243030, 240207, 10655, 191838, 137520, 67355, 91659, 56120, 135060, 10256, 48458, 63930,
    152018, 114151, 65047, 161593, 147200, 261899, 3531, 103867, 121086, 38830, 85956, 275853,
    67821, 184244, 210704, 81484, 32472, 146046, 101390, 177160, 13939, 50017, 114866, 68446,
    25926, 290431, 276458, 197040, 360120, 94330, 227635, 216854, 85775, 5819, 30736, 205144,
    150969, 275601, 191056, 142380, 110959, 292998, 196158, 240115, 183803, 40229, 133598, 142993]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [43, 63118, 35277, 91413, 232082, 80336, 9931, 30944, 178, 719, 172803, 48196, 55027, 31172,
    131075, 380, 133975, 31477, 9332, 252612, 50918, 104239, 265805, 243030, 31654, 9419, 82379,
    38830, 38850, 50736, 91659, 103905, 56237, 260731, 135060, 10256, 243062, 48458, 27878, 54051,
    10478, 55675, 109976, 114151, 190083, 161593, 191838, 80674, 3531, 161638, 87421, 121086,
    147476, 65564, 85956, 48712, 275853, 105134, 67821, 210704, 284621, 68426, 68446, 3181,
    276458, 216137, 224487, 360120, 73620, 169243, 169308, 277686, 218697, 117359, 142380, 110959,
    117644, 339714, 142993]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [35277, 80336, 75489, 27450, 22555, 33629, 172803, 9523, 242687, 100644, 169966, 104167, 206053,
    30034, 99559, 89379, 247, 134071, 279042, 170334, 252612, 131075, 50918, 63198, 75625, 9332,
    54987, 31172, 226166, 111854, 104315, 104239, 265805, 57643, 76598, 1679, 154147, 10478,
    64035, 232597, 65685, 191838, 29045, 122877, 105633, 134583, 56120, 56237, 135060, 51163,
    131766, 120614, 175465, 109636, 1274, 152016, 64166, 41270, 161593, 224324, 80674, 3531,
    137520, 50399, 118054, 65564, 258551, 220144, 14227, 67821, 54160, 32472, 29303, 34401,
    253130, 67355, 13939, 24903, 81586, 166640, 68426, 4761, 3181, 39124, 185408, 324683, 300856,
    227635, 332044, 5819, 326190, 30754, 289186, 176141, 117102, 218697, 142380, 50583, 189889,
    130979, 40229, 221392]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [35277, 80336, 232082, 75489, 27450, 22555, 40869, 9523, 30944, 172802, 48318, 242687, 169966,
    104167, 63752, 206053, 719, 170038, 53943, 55027, 63198, 50736, 380, 252612, 131075, 9332,
    226166, 10478, 85562, 31654, 50918, 48196, 200155, 321713, 260731, 175465, 243030, 23436, 255,
    57643, 1274, 109976, 190083, 29045, 122877, 38850, 220144, 101241, 34417, 111854, 265805,
    91659, 154147, 23819, 27878, 35604, 131766, 109636, 38763, 152016, 64166, 28767, 41270, 42136,
    80674, 57836, 165441, 121519, 147476, 65564, 14227, 92890, 275853, 176845, 106042, 67821,
    68580, 58935, 54160, 110212, 81484, 77647, 51608, 105633, 221493, 211832, 29303, 24835, 14973,
    42971, 12838, 68426, 68446, 101835, 3181, 276458, 185408, 128641, 300856, 227635, 5819,
    265650, 30736, 326190, 141509, 245897, 337355, 289186, 321172, 169308, 218697, 292998, 49848,
    221749, 142993]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [22261, 22273, 257010, 27450, 214790, 75489, 22456, 63158, 31003, 48227, 37844, 164316, 50743,
    99559, 286, 48179, 30034, 9332, 169966, 144828, 247, 27695, 63198, 22555, 34755, 75625, 63273,
    206053, 242687, 76207, 34243, 242772, 63400, 9523, 37583, 54987, 75725, 48163, 104167, 38371,
    136610, 9780, 134071, 55253, 34803, 241977, 63897, 252558, 88399, 219482, 86644, 172716,
    55232, 22674, 63579, 31221, 281728, 9206, 219450, 271085, 63355, 120594, 41270, 222025, 80797,
    64238, 235954, 104437, 56200, 131766, 252612, 127563, 89322, 76598, 35828, 23460, 111505,
    211758, 225020, 146778, 27601, 1679, 127989, 111131, 31343, 89308, 89379, 76514, 104315,
    80437, 170334, 258509, 134583, 57643, 154147, 28061, 50952, 80417, 76828, 226032, 305259,
    182994, 223573, 50918, 190215, 265805, 104953, 171007, 23819, 54035, 40453, 35604, 91045,
    1242, 34295, 1274, 250937, 10819, 29045, 38834, 137823, 1011, 1553, 56208, 55741, 55606,
    51161, 183524, 1466, 240182, 154003, 219720, 238160, 48506, 232577, 41513, 93574, 215305,
    131930, 42179, 286862, 40442, 165445, 173780, 250802, 77429, 220144, 269947, 65606, 148134,
    226493, 196856, 166640, 99945, 160926, 2143, 56120, 120734, 127404, 63763, 104487, 23861,
    23377, 120614, 152016, 64035, 117985, 164648, 101143, 34359, 112340, 164891, 104613, 109919,
    170568, 132231, 92129, 203856, 261742, 215466, 56853, 11633, 188780, 11711, 129574, 133988,
    57088, 122877, 315195, 65564, 258551, 102642, 340158, 200329, 144507, 12540, 14227, 105140,
    15275, 102980, 225132, 210704, 171404, 301668, 131543, 159590, 66215, 170474, 220300, 303636,
    39063, 93295, 4761, 226964, 15119, 203462, 203832, 14166, 64013, 127548, 225846, 10125,
    114350, 109636, 127704, 145528, 88681, 31835, 65123, 89953, 225056, 224324, 65255, 87183,
    120702, 32233, 219789, 3462, 138030, 261899, 130449, 80674, 134634, 240284, 201457, 50399,
    215354, 127833, 127506, 210033, 166241, 122011, 247485, 243857, 152780, 191878, 67632, 207412,
    201649, 102462, 112419, 66661, 227006, 185952, 122915, 66067, 12581, 25606, 276208, 192150,
    66906, 223436, 3802, 224365, 216030, 41791, 52018, 175775, 232758, 132471, 14727, 54160,
    165688, 226935, 278042, 132116, 225158, 216197, 144762, 145583, 290946, 215916, 222594, 89811,
    66230, 106496, 297654, 32539, 166568, 14973, 42913, 42936, 243732, 123216, 225189, 35026,
    43708, 85506, 136335, 106757, 112974, 190062, 68426, 303863, 293290, 106823, 251101, 281498,
    39703, 162561, 3166, 135356, 302621, 39124, 54685, 251172, 129720, 324683, 192495, 227173,
    238501, 171755, 167039, 282574, 295306, 110499, 110519, 320291, 257422, 273218, 107473,
    216768, 300838, 16741, 227635, 167462, 216825, 244484, 167522, 237448, 306481, 332044, 227873,
    197317, 295445, 357016, 186704, 259358, 94852, 212340, 256551, 258161, 327437, 271846, 338266,
    271880, 33003, 305803, 338050, 304983, 319580, 96137, 301219, 130749, 339531, 8670, 19522,
    229071, 73194, 130784, 294454, 316634, 19557, 168991, 241134, 125691, 183743, 97058, 351262,
    274164, 169141, 174921, 281053, 317334, 8839, 229253, 155052, 153879, 97259, 218538, 213208,
    73637, 169281, 141804, 324401, 29634, 338974, 317968, 218697, 99434, 354658, 47499, 37093,
    126345, 239951, 47581, 133375, 219065, 40123, 47659, 151624, 40666, 143958, 277828, 225619,
    74999, 225973, 353671, 29740, 219295, 317374, 182955, 130979, 129291, 221365, 118865]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [221772, 90900, 40915, 22519, 75458, 219456, 33629, 30012, 296, 27936, 37565, 100694, 129432,
    82213, 38326, 9441, 63320, 38343, 63363, 9500, 230861, 75761, 113784, 301661, 172803, 56237,
    1429, 23254, 48383, 265775, 137520, 63253, 127284, 22796, 1405, 23367, 38752, 1291, 31665,
    41165, 100269, 33919, 35748, 137517, 56623, 144981, 219889, 52115, 170976, 98591, 215155,
    23478, 247030, 191328, 91814, 51365, 159401, 37354, 36134, 210615, 211297, 42161, 145873,
    49682, 121503, 104009, 90148, 57240, 134000, 184244, 191963, 112741, 121697, 220223, 12709,
    4707, 192010, 53477, 24694, 156590, 136305, 175619, 105654, 230132, 275867, 69117, 216492,
    238607, 216836, 158168, 8457, 221040, 292246, 292319, 189678, 47045, 334166, 62236, 172502,
    277755, 21590, 357793, 109113, 300101, 248551]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [90900, 52744, 35277, 22519, 75458, 50709, 37555, 104096, 33629, 75571, 219456, 100644, 113762,
    22579, 127135, 100694, 80334, 82213, 38343, 27964, 40848, 38326, 337, 63363, 63320, 9500,
    275241, 10997, 49558, 27936, 63732, 215066, 164688, 136673, 98597, 23254, 10562, 256864,
    131075, 34836, 242699, 146714, 154033, 134935, 23264, 231055, 265775, 316994, 111854, 219490,
    1166, 175465, 243016, 37627, 134897, 91814, 100269, 203314, 104818, 42136, 183584, 39318,
    56623, 144981, 253293, 219891, 172803, 23831, 1429, 215155, 1175, 1291, 219657, 247030,
    109657, 119077, 226259, 64907, 287255, 145873, 161630, 188797, 137520, 39301, 121965, 14269,
    260881, 184244, 191963, 114581, 220227, 4707, 123038, 53477, 156590, 106469, 175619, 230132,
    28685, 81586, 15058, 68884, 84388, 145737, 261435, 185408, 275865, 306344, 5875, 119033,
    101991, 294309, 298846, 292246, 284110, 160445, 361348, 274978, 62236, 337393, 218986, 172502,
    277755, 142457, 300101, 111822, 221392]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [221772, 90900, 82040, 40915, 22519, 35277, 222124, 30012, 296, 37565, 100694, 22635, 129432,
    40848, 38326, 22579, 38343, 27964, 275241, 230861, 75761, 9500, 215066, 63253, 31580, 37260,
    301661, 215087, 64652, 22772, 172803, 113784, 1429, 23254, 1175, 48383, 23450, 35915, 127284,
    146714, 154033, 87363, 175465, 38752, 31665, 231055, 41165, 100269, 33919, 35748, 190197,
    2061, 137520, 121503, 106469, 52115, 184585, 56136, 170976, 130288, 98591, 55637, 215155,
    134935, 23478, 137250, 112114, 247030, 191328, 109657, 51365, 119077, 210615, 211297, 238181,
    222502, 145873, 28520, 144948, 293842, 51482, 38642, 81297, 147800, 90148, 134000, 112741,
    121697, 215840, 58994, 267634, 220223, 223441, 4707, 192010, 136305, 275867, 201760, 238607,
    337956, 278493, 216836, 172944, 158168, 296570, 320224, 8457, 351243, 47045, 223981, 296145,
    205300, 218986, 262648, 172504, 142457, 21590, 357793, 300101, 248551, 338557, 240101]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat := [9057]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80c0 : List Nat :=
  [22261, 27450, 214790, 52744, 75489, 35277, 50709, 146, 22456, 102340, 48231, 31003, 37844,
    22674, 82213, 219456, 34755, 219450, 63198, 9332, 22555, 144828, 104096, 119841, 27695, 30034,
    214831, 63273, 247, 75625, 9245, 113762, 219417, 127135, 206053, 76207, 242687, 337, 27936,
    34243, 242772, 38326, 9523, 235954, 63400, 104167, 54987, 80334, 63363, 169966, 48163, 63320,
    63732, 9500, 27964, 252558, 9780, 158935, 241977, 55232, 38343, 170191, 281728, 114093, 27601,
    219500, 63579, 31221, 215066, 41270, 131075, 80437, 49558, 29949, 251590, 154033, 271085,
    86811, 252612, 170334, 50918, 103444, 10997, 279042, 91814, 183504, 231055, 225020, 265262,
    242699, 111131, 64238, 225710, 87112, 111854, 89322, 55741, 63960, 98597, 127989, 23460,
    219935, 23264, 247030, 191328, 109657, 223573, 104315, 88426, 131766, 175465, 1072, 1274,
    134897, 111592, 134583, 28360, 265805, 64284, 56200, 120734, 120594, 221783, 251650, 89425,
    131930, 165445, 258551, 269947, 51651, 57643, 76598, 1679, 154147, 55606, 1166, 10478, 1175,
    243016, 134935, 31343, 10865, 37627, 64035, 219657, 164648, 89308, 265775, 215226, 64907,
    42136, 175661, 92129, 190113, 145873, 267433, 163494, 145812, 162651, 29045, 122877, 220144,
    144981, 325511, 261435, 134916, 1553, 127404, 24286, 51709, 23819, 23831, 114350, 1213,
    249233, 91045, 104487, 183524, 23377, 1242, 34297, 1466, 152016, 64195, 127704, 1291, 117985,
    160950, 238281, 34359, 104818, 226259, 104613, 109919, 252418, 219789, 188780, 191839, 12364,
    129574, 188797, 57836, 183584, 134634, 163234, 183220, 223418, 163543, 31559, 57088, 191681,
    121519, 39301, 215354, 56623, 65564, 102642, 340158, 210033, 112174, 101241, 92269, 92841,
    200329, 144964, 14227, 176845, 66661, 147880, 115253, 58953, 58960, 243895, 123038, 121769,
    222594, 219891, 114734, 106496, 211929, 105633, 39063, 93274, 24835, 336173, 110313, 85506,
    166640, 15119, 39703, 203462, 3166, 34417, 185408, 4292, 112496, 48444, 104953, 10125, 48458,
    1051, 40453, 35604, 104424, 51163, 35828, 109636, 127457, 64749, 48506, 119077, 81113, 65133,
    183029, 225056, 112340, 99977, 93574, 164891, 224324, 121379, 161628, 121416, 11711, 3462,
    48644, 144948, 80674, 203665, 183606, 263314, 49682, 172892, 121965, 118054, 39318, 166241,
    104736, 183640, 104009, 53409, 92877, 247485, 284178, 25436, 12530, 181447, 92890, 67632,
    112419, 15275, 227006, 102980, 25606, 276208, 105257, 192150, 155939, 67821, 260895, 198285,
    191963, 192184, 3835, 114581, 175775, 58935, 58508, 132471, 102268, 14727, 54160, 112812,
    166880, 284445, 41871, 171404, 226935, 220227, 4707, 129674, 278042, 159590, 253293, 173580,
    225158, 53477, 216197, 121793, 89811, 278732, 66230, 166440, 106469, 4148, 53211, 170474,
    232929, 137894, 12720, 68182, 34000, 101348, 68216, 36462, 248722, 29292, 29303, 93295, 30277,
    14973, 28685, 12838, 115488, 43710, 136335, 92480, 58563, 81586, 68426, 68884, 4761, 84388,
    145737, 251101, 15553, 127928, 201014, 39124, 203832, 30574, 163657, 30116, 121912, 14149,
    324683, 275865, 306344, 269966, 16168, 312087, 90610, 302253, 312130, 300856, 227635, 113220,
    332044, 227873, 295445, 5875, 119033, 94852, 81750, 212340, 101991, 228030, 186744, 268790,
    271865, 338266, 304445, 245394, 252026, 338050, 164155, 268940, 179822, 19522, 294454, 195889,
    277375, 265650, 335880, 272047, 354168, 337355, 293754, 8839, 284110, 284119, 321196, 33175,
    169281, 361348, 8947, 169300, 176141, 206908, 8987]
private theorem eq80c0 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -3, -4) (1, 1, 0)
  c80c0 = m80c0 := by decide +kernel
private noncomputable def c80c450 : List Nat :=
  [274978, 317968, 117102, 218697, 130867, 239951, 135935, 327877, 272579, 319123, 363292, 234728,
    293526, 117515, 223529, 74997, 255860, 219295, 317374, 27348, 49848, 229894, 221365, 230597,
    118865, 221392]
private theorem eq80c450 : m80c0 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -3, -4) (1, 1,
  0) c80c450 = m80 := by decide +kernel
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-3, -3, -4) (1, 1, 0)
  (c80c0 ++ c80c450) = m80 := (fastChain eq80c0 eq80c450)
private noncomputable def c81 : List Nat :=
  [75458, 33629, 257010, 50768, 286, 100644, 99559, 29871, 109531, 48318, 75571, 258509, 172716,
    224949, 256864, 127325, 89379, 111085, 48179, 219482, 34803, 134071, 88399, 164688, 136673,
    232158, 120381, 155591, 38834, 34836, 75725, 80559, 28061, 171007, 170499, 188688, 182994,
    164788, 203314, 232577, 91968, 241220, 93995, 230132, 78666, 294748, 104239, 159327, 1011,
    215155, 76613, 248904, 64166, 89953, 287255, 215305, 146901, 240284, 77429, 127840, 122011,
    191878, 14269, 251068, 41791, 52018, 110205, 210704, 148058, 303636, 275297, 106576, 42913,
    106757, 68394, 210898, 101851, 282574, 110519, 5819, 294309, 8670, 73194, 316634, 125691,
    248402, 229253, 160445, 324403, 119482, 308484, 111822, 344760, 202127, 335478, 130979, 40229]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [54774, 251513, 80336, 75458, 22565, 119873, 257010, 155147, 50736, 33643, 29871, 48318, 164248,
    75571, 127325, 321713, 41104, 260731, 170499, 50966, 243030, 224949, 172802, 34836, 24258,
    164688, 136673, 222235, 215155, 232158, 64166, 91724, 214370, 23436, 164788, 263348, 294748,
    24206, 48196, 159327, 76551, 76613, 248904, 188688, 196253, 297312, 130449, 181429, 127840,
    122017, 14269, 251068, 319150, 106042, 171354, 148058, 77647, 221493, 211832, 230132, 78666,
    68394, 101835, 43028, 14096, 291178, 44401, 293400, 306749, 141463, 96942, 245897, 324403,
    61900, 119482, 74599, 308484, 111822, 29740, 344760, 335478, 269840, 221749, 175398]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat := [9057]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat := [9057]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (4, 1, 2) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,7,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,5,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,7,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,5,-8) (1,1,0) R09.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,3,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,3,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,1,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,3,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,1,-8) (1,1,0) R09.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,1,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,7,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,5,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,7,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,5,-8) (1,1,0) R09.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,3,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,3,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,1,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,3,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,1,-8) (1,1,0) R09.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,1,-4) (1,1,0) R09.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-1,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-3,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-1,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-3,-8) (1,1,0) R09.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-1,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-5,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (4,1,2) (7,-7,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-5,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (4,1,2) (5,-7,-8) (1,1,0) R09.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-3,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-1,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-3,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-1,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-3,-8) (1,1,0) R09.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-1,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-5,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (4,1,2) (3,-7,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-5,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-7,-8) (1,1,0) R09.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-3,-4) (1,1,0) R09.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (4,1,2) (1,-1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,7,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,5,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,7,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,5,-8) (1,1,0) R09.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,3,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,3,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,1,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,3,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,1,-8) (1,1,0) R09.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,1,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,7,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,5,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,7,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,5,-8) (1,1,0) R09.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,3,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,3,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,1,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,3,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,1,-8) (1,1,0) R09.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,1,-4) (1,1,0) R09.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-1,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-3,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-1,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-3,-8) (1,1,0) R09.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-1,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-5,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-7,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-5,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-7,-8) (1,1,0) R09.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-3,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,-1,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,-3,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,-1,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,-3,-8) (1,1,0) R09.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-1,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,-5,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (4,1,2) (-5,-7,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,-5,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (4,1,2) (-7,-7,-8) (1,1,0) R09.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (4,1,2) (-3,-3,-4) (1,1,0) R09.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (4,1,2) (-1,-1,-2) (1,1,0) R09.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (4,1,2) (0,0,-1) (1,1,0) R09.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (4,1,2) (0,0,-1) (1,1,0) R09.union 0 :=
  done0

end Sun273568.Quad.Geo6.R09.NegZ
