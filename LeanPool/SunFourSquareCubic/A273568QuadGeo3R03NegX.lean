/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R03Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R03.NegX
/-- Packed bitset 0 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask0 : Nat := sunMask% [
  "g110/9f11ff1f15ff3f13ff1fffff5f55ff9ff9ff3f11ff1f31ff5ff5fffff1g10/9fffff33ff1f11ff1f1",
  "1ffff31ffff15ff1f9195dff397bff7ffffffd5bfffd5dfffdddfffffbfff959fff959ff3d5fff3ffffffd",
  "d9fff9f9ff3f59ff3dddffff7bff3ffdfffdd9fffff9fb99f1f3d9f3ff39f1fffdfff759f9fbfff3f3f9f1",
  "f319f1fb1dffff5ffffff9f9fbdffffffff1f319f1f319fff359f5f359f1ff1919f1f911f1ff93f1b91dff",
  "fd75f5d999f99f33f3f991f39911fbff1fffdffffff999f9dfffffff3ff19ffffff919f3999ff9fb91fd9f",
  "fffff917f1dffffffb11ffff55f5f999fd9f13f53dd5f75911fb1d1fff1ffffff999f9fb99fbbf11f13999",
  "f9991bf31g13/3ff3ff33f3fb33f3fb33ffff77f7fbbbfbff37f3ff33f3fb33fbff7g11/bbfbff33f3ffff",
  "fffbb3f3fb3bffffb7fbffb3fffffffffb1bf17f1bf1391ffffdddfdf999f9bf1bf939f9ff3919ff3g13/9",
  "9f9f919ff7f19f13999f9b939f3b91df179f9f93b7bf33b73ff7b73f33f7fffff77f77bfbfbbf77f77b73f",
  "33b73fb3f7fff3ffffffbfbfbfb73f37f73f33fffffff7bfb3b77f37ff7ff79fff1f91ff5f93ff1f93ffff",
  "dfff5f99ff9ff1ff1fffffff9fffbfd9g10/9dffdf91ff3ff1ff1f99ff1f95fffff9ff1f99ff9fb99f99b1",
  "9f17b1bf93fffffff5df55b99f99f5ffdfb1ff31b19fb1g12/bb9ffdfffffff19f15b99f11f5dff5b1df15",
  "fddfd7df9f179f9f179fff179f9fffdfff579f9f9bffbf1b9f9f73ff9ff3dg11/9fbf9fff9f33ffdf13bf9",
  "f1f9f9f339fdf579f9f93999f3f999fbfdd7f7fdd5fffdf5f7fd99fbfff3f7f9f1f3fdd5fffd9g10/999fb",
  "f991f3ffd5f7f9f1f3f999fbfd95f3f991fbff3bf33ffbf37f33ff3f33g16/33f33f33f33ff3ff3fbfffbg",
  "19/bbfbbfb3fb3f3bf3bf37f3ffb3fb3b7ff3f9d3f15b53f139d1fffd5ff559d9f99f53f11ffffff955ff1",
  "f5fff3ffffffdd9f9f95ff37f51f11ff5f57959f31957f159f1ff1f99f99f13f55f33f13f11ffffdffddfd",
  "ffddf13f13f11ff3f15fb1f1fff1ffffffff9f9df11f3ff99f99fb1f11f19f3ff17f1fff1f99939f1193ff",
  "15b3bf33b3bfffdfff559b9ffff3bf19b3bf339fbff1d7fff5ffffff9b9f9d939f33f39f11fb9f11ffffff",
  "d3ff359b9fd1g108/b3bf3ff11ff5913f1f9f1fffd75ff5999f9ff13f37917f3fffffffdffffdffffffb9d",
  "f9dfffffff55f55991f15919f35915f15991f95999f9fd31f1f913f1f911fffd55f57999f9bf13f13911f3",
  "7fffffff1fff3ffffff9d9fbf91ff33f11f13d91f179fff33915f17991f93f19f31df9fbdd1bf37d39fffd",
  "5df75dddffdf1bf33f19fb1d19fb9dffff5ffffffd99fbff3bf33f1df39ffffffd1df31d3df35d99ff1919",
  "f11g12/9f9fffd5ff5599df99f1bf119f9f31959fb5d9fff9ffffffd99f9df19f33ffdf119f9f11b39f319",
  "9df9d999f91f3bf33f33f3ff33f33fbbffff77ff7fbbfbffffffff33f33fbbfbbf3fff3fffffffbbfbff33",
  "f33f33f3ffbff33f3bf33f77ff7fbffb3fddfddfffffff57f57f55ffff5ffd5ffdffffdffdff57f75fd5ff",
  "5f5fff5fffffffddfddf5ff77f55ff5fd5f75f5df75f55fd5fd5fd5bfbf33bfffbfbf3f33ff3fffffff77b",
  "fbfbbff3f33bf3f33ff7ff7fffff3ffffffffbfbfbf3f33ff3f33ff3f33ffbf33ffffffbf3ff3f19f15911",
  "f15f13f13919fffd55f55999f99f13f11999fb9911fb1d1fff1ffffffbfffbf913f3ff11f119b1f1191ffb",
  "9915ff5991f9191df11915f55ffffffd15ffffd5f5599df9ff17f1fd15fb1955ff1d1fff1ffffff99dg10/",
  "1ff5199ff1f91df31917ff59dff91d5df5ff55f5fdf7f5fd55fffd55f5fdddfdff57f7fd55f7fffffffd5g",
  "10/dddfdfd57f7ffd5f5ffd5fffd5df7fd55f5fdddfdfbfbffdb93ffd99bffbbf3fffdf7ffdbbbffbfb3ff",
  "99b3ff9ffffffd9fff9ffffff99bffdbb3ffbfd7ffddf7ffd99bff99d7ffd9d3ffbfffffff77f77g13/77f",
  "77ffbfbbf3bf33b33f33bb3fb3f3g10/bfbfbfbbbfbbf33fb3fffffff3bff3bbffbfbb3fb3"]

/-- Packed bitset 1 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask1 : Nat := sunMask% [
  "g110/9f11ff1f15ff3f13ff1fffff5f55ff9ff9ff3f11ff1f31ff5ff5fffff1g10/9fffff33ff1f11ff1f1",
  "1ffff31ffff15ff1f91959ff397bff7ffffff95bfffd5dff7dddfffffbfff959fff959ff3d5fff3ffffff9",
  "d9fff9f9ff3f59ff3dddff7f7bff3ffdfff9d9fffff9fb99f1f359f3ff39f1fffdfff759f9fbfff3f3f9f1",
  "f319f1fb1dffff5ffffff9f9fbdffffffff1f319f1f319fff359f5f359f1ff1919f1f911f1ff13f1b911ff",
  "fd75f5d999f99f33f3f911f39911fbff1fffdffffff999f9dfffffff3ff19ffffff919f3999ff9fb91fd9f",
  "fffff913f15ffffffb11ffff55f5f999f99f13f53d55f75911fb1d1fff1ffffff999f9fb99fbbf11f13999",
  "f9991bf31g12/b3ff3ff33f3fb33f3fb33ffff77f7fbbbfbff33f3ff33f3fb33fbff3g11/bbfbff33f3fff",
  "ffffbb3f3fb3bffff37f3fbb3fffffffffb1bf17f1bf1391ffffdddfdf999f9bf1bf139f9ff3919ff3g13/",
  "99f9f919ff7f19f13999f13939f3391df179f9f93b7bf33b73ff7b73f33f7fffff77f77bfbfbbf77f77b73",
  "f33b73fb3f7fff3ffffffbfbfbfb73f37f73f33fffffff7bf33b77f37ff7ff79fff1f91ff1f93ff1f93fff",
  "fdfff5f99ff9ff1ff1fffffff9fffbfd1g10/99ffdf91ff3ff1ff1f99ff1f91fffff1ff1f99ff9fb99f99b",
  "19f17b1bf13fffffff5df55b99f99f5ff5fb1bf31b19fb1g12/bb9ffdfffffff19f15b99f11f5dff5b1df1",
  "5fddfd79f9f179f9f179fff179f9fffdfff579f9f9bffbf139f9f73ff9ff3dg11/9fbf9fff9f33ff9f13bf",
  "9f1f9f9f339fdf579f9f93999f3f999fbfdd7f7fdd5fffdf5f7f999fbfff3f7f9f1f3fdd5fffd9g10/999f",
  "bf991f3ffd5f7f9f1f3f999f3f995f3f991fbff3bf33ff3f37f33ff3f33g16/33f33f33f33ff3ff3fbfffb",
  "g19/bbfbbfb3f33f3bf33f37f37fb3fb3b7ff3f953f15b53f13951fffd5ff559d9f99f53f11ffffff951ff",
  "1f5fff3ffffff9d9f9f95ff37f51f11ff5f57959f31957f159f1ff1f99f99f13f15f33f13f11ffffdffddf",
  "dffddf13f13f11f73f11fb1f1fff1ffffffff9f9df11f3ff99f99fb1f11f19f3ff17f1fff1f91939f1193f",
  "f15b3bf33b3bfffdfff559b9ffff3bf11b3bf339fbff1d7fff5ffffff9b9f9d939f33f39f11fb9f11fffff",
  "f93ff359b9fd1g108/b3bf3ff11ff5913f179f1fffd75ff5999f9ff13f37913f3fffffffdffff5ffffffb9",
  "9f9dfffffff55f55991f15919f35915f15991f95999f9f931f1f913f1f911fffd55f57999f9bf13f13911f",
  "37fffffff1fff3ffffff999fbf91ff33f11f13991f179fff33915f17991f93f19f31df9fbdd1bf37d39fff",
  "d5df75dddffdf1bf33f19f31d19fb1dffff5ffffffd99fbff3bf33f19f31ffffffd19f31d3df35d99ff191",
  "9f11g12/9f9fffd5ff55999f99f1bf119f9f31919fb5d9fff9ffffff999f9df19f33ff9f119f9f11b39f31",
  "99df9d999f91f3bf33f33f37f33f33fbbffff77ff7fbbfbffffffff33f33fbbfbbf3fff3fffffffbbfbff3",
  "3f33f33f3ffbff33f3bf33f77f77fbffb3fddfddfffffff57f57f55ffff5ff55ffdffffdffdff57f75f55f",
  "f5f5fff5fffffffddfddf5ff77f55ff5fd5f75f5df75f55f55fd5fd5bfbf33bfffbfbf3f33bf3fffffff77",
  "bfbfbbff3f33bf3f33ff7ff7fffff3ffffffffbfbfbf3f33ff3f33ff3f33bfbf33ffffffbf3ff3f19f1591",
  "1f15f13f13911fffd55f55999f99f13f11999fb9911fb1d1fff1ffffffbfffbf913f3ff11f119b1f1191ff",
  "31915ff5991f9191df11915f15ffffff915ffff55f5599df9ff17f1f915f31915ff1d1fff1ffffff99dg10",
  "/1ff51997f1f91df31917ff599ff91d5df5ff55f5fdf7f5fd55fffd55f5fdddfdff57f7fd55f7fffffffd5",
  "g10/dddfdfd57f7ff55f5ffd5f7fd5df7fd55f5fdddfdfbfbffdb93ffd993ffbbf3fffdf7ffdbbbffbfb3f",
  "f99b3ff9ffffffd9fff9ffffff99bffdbb3ffbfd7ffddf7ffd99bff9997ffd993ffbfffffff77f77g13/77",
  "f77ffbfbbf33f33b33f33b33fb3f3g10/bfbfbfbbbfbbf33f33ffffffb3bff3bbffbfbb3fb3"]

/-- Packed bitset 2 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask2 : Nat := sunMask% [
  "fffffff0f0f822222ac6f74cfaaf8e9fa98802f01889aa8a222a2a4020f800600c74e44cffffff88afcf80",
  "241831311d00b028g18/666e6e00ab2affffffbbabaa102838ffffffa22a2aeaaaaa002f2c446cfe446c6f",
  "8ca8bf102e2820286a00af28g13/6f62aa6322a04b398fef008dfbf9f043008053a0a36322a5531f904300",
  "cccfcccffffff8cbfcf0470092432090fb02cg14/39196f2a2a4fab09ff2808dfbf99ffffff4f6fce6f6a2",
  "a6f2968dfa88c5f6f4c4f6e4fffad8f4f6cfc6f280c4fed7cg121/320f8ffffff03a329ff644cbbabaag12",
  "/2f622a43303803200c7777fff76c4f8bac8f2320092b200803a028g121/622ab6622afefa3faffb3bbfee",
  "fee7666ee773fbbffffff6623ba6622fff666ee77ffffeeaaaf6fa2ab6622aa77b3bbg121/4f44ff3f2fff",
  "0f31ffaf12ffff99ff8f88ff1fa0ff2f23ff8f02ff8f88ffffccff4fccff8f88ff0f05ff1f11ff0ff2g19/",
  "aaaaaa46ef4cfa20f8ffffff446f4cffffff2a262a62232a80240c46644c456c5fffffff44644c20200800",
  "a4a8g13/0f00c33f33ffffffffaf8acfbfbee00f80c23fa2e22f22e59f13d00f00dccfccc44fc4facf88ff",
  "fffff64f45f40f12cg13/8f00afff22a08f318fef54c9ef988f8f20889fa0a2af22a5af02808f00cccfdfc",
  "6eff6fc8ff8f1fff196af22ag19/2622e22632efffffffa622ebaefae7b733fffffff22f62e76f22e32622",
  "f6666eeff6eeffaeaaf22623e26623eaeeaaeg13/22a2aaaaaaa00ab0afa29089aaf88fffffff12a0f22aa",
  "2a402a2af0280c446c6cffffff88a88f113919g26/6c0823fa6e0feb08ffe8889af98801680889ea8a6fea",
  "2a4468284c6c4c446ccc446f4f8cef8f006f0870680c10f868g13/666ee66ffee66e7eefe66fefeffee666",
  "6eff76efe6666ee7666ee6666ee6666ee666eefffffff6666ee666ffeg19/0242a22266a10a728faaca99a",
  "ada80026381f6efbfbeeaa4f2628c8acac4e64fc4c6f6f99bfbf04246g26/0a128afaaae80a708fbb8889e",
  "a9af082048012a0a2f222a64f4ec08200c66666e44fc4fcca88f80200864744c01a128g13/46c4c666e6e4",
  "4ff4cfefc4cdeedcc66ff6e456e4effffff446c6c546c5c4c6c4c466c4fceeccfccecccffffff44fc6cg13",
  "/420f97777fff5b7f9ff20f99ea9f9f632ffff2afbf766ff46f2f90660fd4c64fd546fff8defffffffff35",
  "20f915b9f9g13/7755f666e6eccefcfff654edeedce44644e456e6effffff44646ef4f64e66666e447c4fc",
  "ceccf44644e64644e4fe46g14/ceccffeeeeffdf75dfe644ffeedcdfffffffd7e5fff666ffcecedfc644ff",
  "f6c4dff6c4ffdfddffc665dfc644dfce4fdg13/26f7effffff32e32ffa622effffffaaeafe23fafe2262fe",
  "62622eaaeaae7f777f667e6faaeaaf62e22e6a632e26e2g16/300963362f41f39bff3209dbf9f959311941",
  "3a1ff33f2b41f02941300f45764d5f7ccfc9bf8f51315961b00d41b829g121/0240c622f2e00a70cfa240c",
  "9bbd9d04250c333fbf22f62e40242c1f240c44f64cffffff88accf20242cf0f42c20a46cg13/0a409a2262",
  "b2fa72bfa24099aaf891f3519232e2ba2262b50243913351d44744d64efcff8ec8f0066096024fdg19/8a8",
  "a922222b00a329fa20299aa9a9002029456f6fffffff5f646d002f2d4664fdffffffcdefef002229afa8f9",
  "00e02g15/a0ccbfeafe1faf4cfff05c9fbfddffffff1f2a5e3f326e5f60fc1f38ccdf644c5f6c4f9fa8df1",
  "f204c3f204c5fe56cffffff"]

/-- Packed bitset 3 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask3 : Nat := sunMask% [
  "fffffff0f0f822222a44e74cfaaf889fa98800f01889aa8a22222a4020f800200c44644cffffff88af8f00",
  "201831311900a028g18/666e6e00ab28ffffffbaabaa002838ffffff222a2aeaaaaa002f2c446cfc446c6f",
  "88a8bf00282820282800af28g13/6f22a26322a04b318fef0089fbf9f043008053a0a26322a5531f904300",
  "cccfcccffffff8cbf8f0430092430090fb028g14/39196f2a2a4fab09ff2808dfbf99ffffff4f6f4e6f2a2",
  "a4f2928cfa88c4f6f4c4f6c4fffa98f4f6cfc6f28084fed7cg121/320f8ffffff03a309ff644cbbabaag12",
  "/2f222a43203803200c7777fff76c4f8ba88f03200923200803a028g121/622ab6622af6fa3faff33bbfee",
  "fee6666ee773fbbffffff6623ba6622fff666ee777fffeeaaaf6f22ab6622aa77b3bbg121/4f44ff2f2fff",
  "0f31ffaf10ffff99ff8f88ff1fa0ff2f23ff0f02ff8f88ffffccff4fc4ff8f88ff0f01ff1f11ff0ff2g19/",
  "aaaaaa44e74cfa20f8ffffff446f4cffffff22222a62232a00200c44644c446c5fffffff44644c20200800",
  "a028g13/0f00c33f33ffffffffaf88cfafbae00f00c23fa2e22f22e51f13d00f00dccfccc44fc4f88f88ff",
  "fffff64f45f00f12cg13/8f008fff22a08f318fef54c9af988f8f00809fa0a2af22a48f02808f00cccfdfc",
  "6eff6f88ff8f1fff192af22ag19/2622e22632efffffffa622ebaebae33733fffffff22f22e62f22e22622",
  "f66666eff6e6ffaeaaf22623e22623eaaeaaeg13/22a2aaaaaaa00ab08fa29089aaf88fffffff12a0f222a",
  "2a402828f0280c446c4cffffff88a88f113919g26/680822fa2a0feb08ffe8889af98800680889ea8a2f6a",
  "2a406828446c4c446c4c446f4f88ef8f006f0820680800f828g13/666ee66ffee66e7eefe66fefeefee666",
  "6eff76efe6666ee6666ee6666ee6666ee666eefffffff6666ee666ffeg19/0242822262a00a728faaca99a",
  "ada80024380f2efbfaaeaa4f242888acac4464fc446f6f99bfbf00242g26/02108afaaaa00a308faa8889a",
  "a98f002008012a0a2f222a44f46c00200c66666e44fc4f88a88f00200864644c00a128g13/46c4c666e6e4",
  "4ff4cfefc4cdeedcc66ff6e456e4effffff446c6c446c5c446c4c446c4fcceccfccecccffffff44ec6cg13",
  "/420f97777fff4a3f9ff20f99ea9f9f622ffff2afbf666ff44f0f90420fd4464fd446fff8cafffffffff24",
  "20f915b1f9g13/5755f66666eccefcfff654edeedce44644e456e4effffff44646ef4f44e66666e446c4fc",
  "ceccf44644e64644e4fe46g14/ceccffeeeeffdf75dfe644dfeedcdfffffffd6e5ffe666ffcecedfc644df",
  "f644dff6c4ffdfddffc645dfc644dfce4fdg13/26f3effffff22e32ffa622effffffaaeafe23fafe2262fe",
  "62622eaaeaae77777f666e6faaeaaf22622e22632e22e2g16/300963322b41f319fb3009dbb9f951311941",
  "3a1ff33f2b41f02941300d45744d4f7c4fc9bf8f41311961300941b029g121/0240c222f2e00a70cfa240c",
  "9bbd9d00250c333f3f22f62e40242c0f240c44f44cffffff88ac8f00240cf0f40c00a42cg13/0240922262",
  "b2fa72bfa24099aaf891f3519232e2b22262b40243911351d44644d446f4ff8ac8f0024092024f9g19/8a8",
  "a922222b00a329fa20299aa9a9002029456f6fffffff4f646d002f2d4464fdffffffccefef002029afa8f9",
  "00a02g15/204cbfaafe1faf4cfff05c9fbfddffffff1f2a5e3f226e5f20fc1f204c5f644c5f6c4f9fa8df1",
  "f204c3f204c5fe56cffffff"]

/-- Packed bitset 4 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask4 : Nat := sunMask% [
  "g11/afffffeg21/5fafffffafffffafff7fbfffdfefff5g17/7fafffdfffff7fag19/7ff6ff1g19/dbdfff",
  "ffff3fb2ffbffaff5ff6df5fdfff5ff6ffdfdfffffffdf1f9fff3ff7g17/2af7fffaf5g26/cafffb2ef5f7",
  "f9f7f10cfdfdcdfffffffdffcffff1f9fffffffffbeeg15/b19ffff2g29/cefffbfafffb68fffd8cffff4c",
  "ffff4ffffdaffffdfcfff91dfffffeg123/bf8fffffff3f3g33/3ff3cf3f50cf7f7fff7fd4ffffd8ffffff",
  "dfffffffff36ag123/bffffffaffff3g17/7eg14/7f3bff7f7fff7f7eg11/affffffff7fbaffffbg341/b6",
  "ff3ff3g22/daffffffff3f7bffdf7fff1f12ffdfdeff5fd6fffffaffffffff5fd7fffff7g17/8bfffffff9",
  "g19/789fbffcfffff2ffffffdf9fd9dfdfdfdffffefffff8ffffff9fbff2bg21/bbfffff7g23/bg11/3eff",
  "fbfffffb3ffffffeg15/bfffffffefffbfeg16/eeffffeef5g32/eff5ffeefffddff5fdecg10/eg38/3fff",
  "eg23/afbfffbfffffef7fffffffffef7fffef7g15/bf7fffef3g31/7g18/effffffff7ffeff7f7efffffff",
  "f7f7fff7ffeg10/7fff7g26/3fffff7ff5g29/bffbfffffbffbffbffff7fffdff7ffdfffffff5g31/dffff",
  "eff5g20/edffffefffff7ffffffffdff6df7ff7fffff6ffdffeffffffdf5ff6dffff6g17/4cf7ff6ff5g20",
  "/eeffffceg10/6cfdfd5dfdff4df7fd5ffffdfffffdfcg10/eg16/bf9f7fffffff7g23/bfbf7f7fff7f3f9",
  "fffdfffdg11/dg17/7g20/5ff7ff6eg23/effffeefffffffdffeff5f74ef7f76ef5fd5ffdfdcffffffef7f",
  "f6efff76g17/cfffffeffdg26/dffff7fffdffedfff76ffffd4dfffdcffdfddffff7ffffff4dg31/3f7g19",
  "/efffffffff3fef3f32effffeeffff7g16/7fefbfb2ef7f7g17/bf9f7fffff1f3g17/5f9fffffff7fffbf5",
  "f3f9f1f1fff7f7fffffdfffdfffffff1fdf1f9fff3fffbg153/d9ffbfffffbffbff9ffbdfffd9efdffdcff",
  "fffffdfddffffdfcf9fdbcfbfffeg232/ddg33/bdffff36g10/9cdfff75fffff6ffff9fffff1fdfff9cdg1",
  "2/"]

/-- Packed bitset 5 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask5 : Nat := sunMask% [
  "g39/5g29/5g54/7ff3g19/dfffffffff7fffffbfffff7fffff5fdffffff7ffdfdfffffffdf3fffffbff7g1",
  "8/bfffffbg29/bg11/9fffffffffdfdg17/9fffffffffbg24/3g29/dg23/7fffff5ffffdbffffdfffffb3g",
  "132/dfffffffbfbg39/bg13/ddffffdbffffffdg147/7g17/7g21/7g386/7g44/bfffffdfffffdff7g17/7",
  "g23/9bfffffffbg19/7f9fbg15/dfffffffdfdfdg17/dffff3bg22/bfffff7g35/7g10/bg23/bg89/dg51/",
  "bg53/7fffff7g23/7g79/7g48/bffffffff7g41/bfffffff7ffffff7g10/dg39/7g32/7g14/7ff7fffff7f",
  "fdfffffffffdf7ff7g132/bfffffffff7g25/bf7f7fffffff9g19/dg38/5fffff7g44/7f7fff7f77ff7ff7",
  "g14/7ff7fffff7g17/dg35/dffff7fffdfffffff7ffffff7ffffdfffdfdg12/7g32/3f7g29/7fffbffbg35",
  "/3g24/9fffffff3g19/5fffffffff7fffffdfff9f3f3g11/dfffdfffffff9fdf7fbfff3fffbg153/dfffbg",
  "11/9ffbg20/dfdfffffdfffffffffbg237/dg33/bfffff77g10/bffffff7g16/9fdg18/"]

/-- Packed bitset 6 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask6 : Nat := sunMask% [
  "g17/eg23/bfffffafffffeg35/ag34/eff9g20/bg14/bffafffffedfdfffffdfffffdg11/9fffffbg134/a",
  "g29/cg17/cg11/6fffffag11/1g132/cfffffff3g35/bff3ff3ff4ffffffff7ff7fffffaffffffdg10/6g1",
  "70/7g26/eg398/7g11/1fffffdfffff5g17/5g35/dg20/8ffbg23/dffffffffefffffeffffffffbff3g66/",
  "eg10/7ffffffeg29/eg16/eeffffeff5g35/7ffeefffffff5fffdg49/bfffeg23/bfbfffbfffffef7fffff",
  "ffffef7fffef7g74/effffffff7g17/7ffffffffeg92/bg14/7g42/dffffeff5g20/eg20/dffedf7ffffff",
  "ffefffffeffffffdf5ffedffffeg126/bg37/7fffffffff9g19/dg38/5fffffeeg28/eeg16/4effff6efff",
  "f7fffffeg11/eg23/cfffffeg29/dffffffffdffefffff6fffff5fffffeg17/4dg71/effffeeffff7g18/e",
  "ffff6g24/dfffffff1g29/7fffff7fffbfffffff7g11/dfffffffffdf7fffffbfffbg154/9ffbg11/9ffbf",
  "ffffdg14/dg17/bg237/dg34/dfffffeg11/cdffff7g18/dffffcdg12/"]

/-- Packed bitset 7 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask7 : Nat := sunMask% [
  "g36/bffdf9bfbbg32/bfbfdffffddfbfbf3g29/7fd7ff7g14/5fdfffffffff7g23/7fd7g12/dffff7ff7ff",
  "7g18/bfffbfffff7g17/bfbfffffffffbfbg35/bg26/bfffffbf3fdg57/5fffbdbfffffffffbb3g132/dff",
  "ffffd7f77g25/bff3bg20/7fd5f9bfdfffffdddfffffff7ff7g136/7g21/7g47/7g137/bg23/bfdbffffbg",
  "27/dfffffdf9bffffdfffffbbg131/7fffff7g24/dg34/5g17/7fffff7g17/7bfffffffff77g14/bfbb9g3",
  "6/ddffffbffffdfbfb3bg63/7g64/bf7bffbbbbdg25/bbffffbfbg27/bbbffff99bg31/bg37/bg21/7ffff",
  "bfffffbg12/7fbg45/7fffff7g47/7g30/bffff7ff7g49/dfff7fffbffffffdg35/bfff7f77g13/b9f9f9b",
  "3fffbbff3g21/5fd7ffdfdffbff9bff7ff7ffff3bbg122/bffbfffffff7f7g27/7f7g20/dfffff9dg17/7g",
  "20/5fffff7g26/7g28/d5fd5g11/dff7ff7ffff77g17/dg40/7g23/dfffdfddfffffdfffff7g129/bff9fb",
  "bg23/b9fff7fffff3bffbg21/dfff9bffffff9f9fffffff3fffbg150/bdbfbfbbbg35/bdfffffdbffbffff",
  "fbg18/bf59fbbf3g19/bffdb9bbbfffbbf7bbg19/dffdffdfddfbfff99g134/bffdg10/7g21/bbg30/7g10",
  "/9fdfffffffff7ffffffff"]

/-- Packed bitset 8 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask8 : Nat := sunMask% [
  "g39/dfbffbg35/bffffffdg36/7ff7ff7g16/dfffffffff7g26/7g12/dg10/7g18/bfffbfffff7g29/bfbg",
  "35/bg32/bf7g59/dffffdg10/bbg133/dg64/dg12/dg147/7g21/7g47/7g137/bg25/dfffffbg33/df9bff",
  "ffdfffffbbg131/7fffff7g24/dg34/5g17/7g24/bg29/9g37/dfffffffffdfffb3bg63/7g64/bf7ffffbb",
  "g27/bbffffbfbg27/bbbg38/bg59/7g23/7fbg130/bfffffff7g53/7fffbffffffdg39/7f77g16/dfdf7ff",
  "fffff7g21/7ff7g10/dfff7ff7g132/bfffffff7f7g27/7f7g27/dg38/5fffff7g26/7g29/7ff7g14/7ff7",
  "fffff7g17/dg40/7g23/dfffdfdg12/7g132/dg27/dfff7fffff3g25/dfffdfffffff9fdfffffff3fffbg1",
  "51/dbffffbbg35/bdfffffdfffffffffbg234/bffdg32/bbg30/7g10/9fdg18/"]

/-- Packed bitset 9 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask9 : Nat := sunMask% [
  "g44/bbg78/7fffff7g14/5fdfffffffff7g26/7g147/bfffffbf7g59/dffffdg10/bbg198/dffbffffffff",
  "dg170/7g185/bg25/dfffffbg27/dfffffdfdbffffdffffffbg131/7fffff7g59/5g17/7g23/7bg10/7g14",
  "/bg40/ddg11/bfb3bg63/7g64/bfffffffffdg25/bbffffffbg28/bbffff99g32/bg37/bg21/7g10/bg12/",
  "7fbg130/bfffffff7g49/dfff7g10/dg59/dfff7fffffff7g21/dfd7g10/dffffff7g140/7g29/7f7g20/d",
  "g45/dg77/dg29/dg40/7g23/dfffffdffffffdfffff7g134/bg29/7fffff3g25/dg11/9fbfffffff3fffbg",
  "150/bdffffbbg44/bffffffffbg20/7ffbbf3g19/bfffffbbbffffbffbg20/dffdffdffdfbfffbg135/bg1",
  "3/7g21/bbg30/7g10/9g20/"]

/-- Packed bitset 10 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask10 : Nat := sunMask% [
  "g39/dffffbbg41/dg36/7ff7ff7g14/7g11/7g26/7g17/7g24/bg27/bg49/bg26/bfffffbf7fdg57/dffff",
  "dg10/bbg198/dffffdfffffdg171/7g185/bg59/dfffffdffbg11/bg131/7fffff7g59/5g17/7g23/7bg25",
  "/bg41/dg14/3bg63/7g64/bf7fffbfffdg25/bbffffbfbg28/bbg38/bg59/7g23/7fbg135/7ff7g53/7g10",
  "/dg59/dfff7fffffff7g21/5fd7g10/dffffff7g140/7g29/7f7g66/dg107/dg40/7g23/dfffffdg12/7g1",
  "32/bg31/7fffff3fffbg21/dfff9fffffff9fbfffffff7g154/bdfffffbbg36/dfffffdfffbfffffbg20/7",
  "ffbbf3g19/bfffffbbbg28/dffdffdffdfbg139/bg13/7g21/bbg30/7g10/9g20/"]

/-- Packed bitset 11 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask11 : Nat := sunMask% [
  "g41/bg52/bg31/dg213/3g59/dffffdbg10/bbg132/dg39/bbg20/7ff5g20/7ff7g136/7g21/7g47/7g137",
  "/bg26/bffffbg27/dfffffdfdbffffdffffffbg239/7bg10/7g17/b9g36/dg12/bfb3g64/7g66/7bffffbb",
  "dg26/bffffffbg28/bbffff9fbg31/bg37/bg21/7ffffbfffffbg12/7fbg138/7g49/dfff7g10/dg39/7f7",
  "g19/dfffffffff7g27/dfdfffffdfff7ff7ffff7g127/bfffffff7f7g27/7f7g20/dg24/7g20/dg61/ddfd",
  "dg82/7g23/dfffffdg12/7g132/dg37/3g25/dg11/9fbfffffff3fffbg150/bdffbfbbg37/dg15/bg23/bf",
  "f3g19/bfffffbbfffffbffbg20/dfffffdffffbg176/bg41/9g11/7ffffffff"]

/-- Packed bitset 12 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask12 : Nat := sunMask% [
  "g18/dg11/9fbfffbff9ffbfbbffbfbbffdfbfffbffbg16/bfffffbdffffffffdff9g38/bbbfbfbbbbfffff",
  "ffffbbbfffbbfbfbbbg17/bbbfbfbfffbbbffffbg21/bfffbfbfffffdg15/9f9fffbfbfffbfbfffff9g29/",
  "9fffffbfff9fdg14/bffbffbffbdg43/bbg17/dfffffdffffbbg130/bffdg42/dffffdbg20/dffbfb9fdg1",
  "41/bbg29/bbfffffffffbbbg21/bbffffbfbfffbbbfffbfbg124/dffbg23/bffffffffbffffffffbffbffb",
  "g11/dfffffdff9ffffffffbffbg131/9dfbfbbg16/bfffffffdfffffffbffbffbfbg15/dfffffffbg15/bg",
  "20/9bg10/ddffffffdffdfdfbfff9bbffbfffffffdffffdg19/dff9fbffffbffffbbg27/bbg13/bbfffffb",
  "fbg17/bbfbbg20/bfbffbffbffbg22/bfbfffbbffdfffdfffffff9fbf9fffffffffbbbfffbfbfdfbbbg21/",
  "bbbg38/bfbfffffffdffffffbbf9f9fff9f9bbfbfbg11/9g13/dfffffdffffbg12/df9g134/dg14/dg20/d",
  "g18/dfffffdfffffffdg43/dg13/dg35/dg15/dg11/dg16/ddg10/dg31/dffffdg27/dfdg41/dfffffffff",
  "dg20/dffffdg19/dg16/dffdfdg60/dg24/dfdg14/dg21/dg22/dg21/dg19/dfffdfddffffffdfffffffdf",
  "ffdg124/99g10/dffffffffbf9fbfffffdg11/bfdfbb9fbg13/dfffdfffffff9fdfffbbff9fdf9g124/dg1",
  "9/9bbdffbdbdfffbbfbffffffff9bfbfffbg16/dbdffffbdfffbffbff9g234/bg14/dg20/bbg17/bg23/9f",
  "dfffffffffdfdffffff"]

/-- Packed bitset 13 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask13 : Nat := sunMask% [
  "g39/dffffbbffffbbg28/bffffffdg11/dg127/bfffffbg21/dg11/bfbg35/bfffffbg20/bfffffbg66/df",
  "ffffdfffffbg203/dfffffdg144/bg30/bg33/bbg10/bfbfffbfbg187/dfffffdg14/bg239/bbg67/dg14/",
  "bbg134/bfffffffdg21/bbffffbfbg27/bbbg38/bg85/bg189/dfffffdfffffffdg138/dg11/dg64/dg116",
  "/dg92/dg14/dg86/dfffffdg144/9bg10/dg30/bg21/dfffdfffffff9fffffbbg158/dffffffbg34/dbdff",
  "fffdfffbfffff9g234/bg35/bbg41/9g11/dffffffff"]

/-- Packed bitset 14 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask14 : Nat := sunMask% [
  "g14/7fbbffffdg16/4f8fffefaffffffff7ff9ff75ddfff5fdffffffffeffffff4f8ff7d9dfff6g22/eeef",
  "f9ffeg16/dbfffffffffefeffbffffffefedfdeefffdedfffdecfffffeffffecfffbg132/6a2fffeg23/ef",
  "eg15/efcfffffffff6f4fffedbffffdffff680g132/cfffffff3f3g29/6eefbff3ff7f74ff7f7fff7ff5ff",
  "ffebffff6fdfffffffff36g130/eeffff7g17/6feg13/7fffff7f7g17/eg11/eg132/7ff3fafff1f3g15/d",
  "fcaffbfaeff7f6ffffffaffdfdeffffdfff7ffeffdf8bffdf4fff5f93ff3ff6g126/cg35/efffffefbffff",
  "fdfffdfdfffcfdg17/dfffffffffeg16/dffffafff9fb1g16/60g17/6ffffffffdfdffffff6g14/bfa2g21",
  "/6f7eg39/6feffffffff7f7ffff6g17/6fefffe7ffffffeg14/6ffeffefeff7efcg27/eeeff7g11/77dfdf",
  "fffffffeefff7fdfdg26/6ffff3fffeffebg19/bfbeafbffeefef77fffff6ffef76ffef7ffffffeg12/aff",
  "f7fafag14/6g12/7eg14/76eefffeefff7f6fffffffff76feff767ffff6feffffffff7f6g28/6fffffefef",
  "fbff2g14/7667fffeffffffeg10/efefff64ffff6f7g10/4g31/8ffeaaef5ef4g15/6e6ffbeaeaff6eeeff",
  "ffecfdfdccf76e6ef7ff6ffde9bffdfdfcf57c4dfbfbfbg125/bfffffff5f7g27/7f6fff7fff9f7g11/dff",
  "fffdg11/5f8fff7g18/7f5ff7ee6efdffcg14/7666effeeeefffffffd7ffff5f74ef7666ef5fd5ffffffff",
  "dfffff77d4g21/efdfffefeg28/effff66fffdffeffd754fff6c6fffedcffffffffdf6ffff6f4dg20/ef7f",
  "fffffff7e76g36/effefeeff7f7ff77f7ffffffff7f6feffef6g21/7ffdf77ffff5g17/d75fffffbfff77f",
  "fff3fffbf575g11/dfffdfffff7f1fdfffffff3fffbg130/bfffefdg14/ded9ffbfffffffefffdffffffef",
  "dffdfeg10/ecfffffcfffffffffbg234/effdg32/eafffff6g11/dcdfff57dg15/0fdfff8cffff77ffffff",
  "f"]

/-- Packed bitset 15 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask15 : Nat := sunMask% [
  "g39/7fefffffag39/7fafffffffff7g24/eff9g20/bg14/bg11/dfffffdfffffdg17/bg134/eg29/eg17/c",
  "g11/4fffffbg10/b1g132/cfffffff3f3g29/7eefbff3ff7ff4ff7fffff7ff5fffffbffffffdfffffffff3",
  "6g131/effff7g17/7g15/7fffff7f7g423/bg71/dffdg16/78g26/dffffffffeg14/bfb3g64/7g35/7feg1",
  "1/eg17/efffffff7ffdg29/eff7g11/7fffdg49/bfffeg23/bfbfffbfffffef7g11/7fffef7g23/7g31/7g",
  "15/7ffeffffffff7g17/7ffffffffeffffffff7f7g39/bg56/7g42/afffffff7g20/effbffeefffffeffff",
  "eeffffeef7ffeeg10/bffffffef7ffeffbfffbg125/bfffffffff7g27/7f7fffffffbf7g17/dg11/dfbfff",
  "7g134/eg38/dfffffff76fffff7fffffcffffffffdf7ffffffcg23/7g48/effffeeffff7ff7ff7ffffffff",
  "7f7feffff6g24/dfffffff5g19/7fffffffff7fffff7fffbfff7g15/dfffff7f3fdfffffff3fffbg136/dg",
  "14/dff9ffbg11/dffffffffdffdg29/bg271/bg18/cfffff7g22/bcffff77fffffff"]

/-- Packed bitset 16 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask16 : Nat := sunMask% [
  "g175/dfffffffdfffdfdg150/7g59/5ffffdbg144/dfffffff3f3g29/7g15/7fffff7ff5fffffbffffffdf",
  "ffffffff77g136/7g204/7ff3g26/bffbfbfff7f7g21/7fffffdf9bffffdfffffffff3ff7g186/dg46/dff",
  "ffffffbfb1g17/bg26/dg91/7g127/dg15/dfdg31/3g53/7fffff7g23/7fbg29/7g15/7g29/7g59/bg56/7",
  "g10/dg31/bfffffff7g23/bfbfbg19/7ff7g10/bbg16/bfbg125/bfffffff7f7g27/7f7g45/7g169/7g18/",
  "7ffffddg41/7ffffffff7f77g47/7ff7ff7g42/dg33/bfff7g25/dfffdfffffff9fdfffffff3fffbg130/b",
  "g20/dffbffbg37/dfffffdfffffffffbg271/bg24/7g28/7ffffffff"]

/-- Packed bitset 17 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask17 : Nat := sunMask% [
  "g39/dfbg17/bfffffffff5g17/dg11/7g27/bg19/dbg14/bg11/dg11/dfdg15/bg134/3g59/5ffffdbg10/",
  "b3g132/dfffffff3f3g33/bffbffffffff7f7fff7ff5fffffbffffffdfffffffff77g136/7g481/dg46/df",
  "fffffffbfb9g17/bg26/dfdg21/bfb3g64/7g42/7g35/dg46/dfdg49/3g53/7fffff7g23/7g31/7g47/7g5",
  "7/bff3g46/5ffffff7g10/dg39/7ff7g44/7ff7fffff7ffdfdfffffdfff7ff7g132/bfffffff7f7g27/7f7",
  "fffffff9g19/dg17/7g20/5ff7ff7g50/7f77ff5fd5g14/7ff7g64/7fffdg14/7ffffdg18/7g23/7g59/7f",
  "f7ff7g17/7g24/df7g25/dfffffffff7fffffffffbg15/dfffdfffffff9fdfffffff3fffbg151/dffbffbg",
  "11/dg25/dfffffdfffffffffbg271/bfffff7g18/7g16/9fdfffffffff77fffffff"]

/-- Packed bitset 18 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask18 : Nat := sunMask% [
  "g41/eg45/7feg58/bg26/dg11/dg17/bg134/eg59/6fffffbg144/cfffffffff3g29/7eeg13/7fffff7ff7",
  "fffffbffffffdfffffffff76g136/7g457/eg23/cg58/5g17/8g118/7g35/7feg11/eg17/eg10/dg48/dg4",
  "9/bfffeg23/bfbfffbfffffeg17/ef7g23/7fffbg27/7g18/eg26/7ffffffffeffffffff7f7g36/effbffe",
  "g53/7g42/affffbff7g23/bfbeafffffeg13/7ffeefffffffffbbg14/bfbfbg125/bfffffff5f7g27/7f7g",
  "45/7g188/7fffffeffffffffdf7g30/7g59/7ff7ff7ffffffff7f7feg29/dfffffffdg29/7g29/dfffffff",
  "3fdfffffff3fffbg130/bg23/9ffbg53/bg271/bg24/7dg27/7ffffffff"]

/-- Packed bitset 19 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask19 : Nat := sunMask% [
  "fffff4fffffff27f26ff5f66f15fc0ffdf88ffff08fadf88f45fd6f05f04f15f11f45f45f9ffd9f0dfa8f0",
  "7ff0f85f00f85f41f65f46fffff1ff5ffff27f23f3fff3f05f41ffdfcbff7f3bfbffaff65fd7f05f01f45f",
  "45f55ff7f0ff01f4ff6dff7ffff05ff1f85f51f05f03fffffafbfffafaffaafbdfaaf8dff8ffdfcfffffff",
  "fedfccfcdfcff9df88f8df88fcdfccf8ff88f8ffa8f8fff8ffffffffdfc8f8df88fffff0ffff00g10/a3ff",
  "5f40ffdf9fffffffffdf88ff5fc6ff5f44ff5f04g10/00ffdf28ff7ff0ff7f00ff5ff0ff5f00fffff1g16/",
  "b3f95fd1ffdf99ff7fddfbff99fd5fdffb5f91f9df95fffffff9ff91fbffb9fd7ff1f95f91fb7ff3f95f91",
  "fffffcffff0dfffffff3ff26g10/ccffff0cffff8cffffc6f1ff04f1ff04f5ff55f1ff04f1ff2cf1fff4f9",
  "ff15ffff4ff1fff5fffff1f15ff3f27f23ff5f33f05ff1ffffa9ff7f09fadf89f4dfdff05f01f05f21fc5f",
  "45f0ff01fffffff17ff1f07f01f95f41f25f01fffffff7df4fffffefffdf6g11/cfffffffffdfdff4dfcff",
  "5df5fffdf4ff4ff4ffcff4ff4df6ff4fffff6dffffddfcff5df5ffffff9f9dfacfaffaaffdfbaf8dfc8ffd",
  "ff8ffffccfadf8ffffffff8df88f8df88fcdfccf8ffa8f9ffb9f8fff8f8ff88f9dfd9f8df8ag113/9f5df0",
  "0faffabf3df26ffdf55ffdf88ffffd9faff88f4dfc6f0df02f0df00f4fff4f1ff11f8df3ff2fff0fffffff",
  "cdf44f0df00fffff8f1fff0f27ff2f35ff2f15ff9ffdff8ff7ffcfffffff55ff7f05ff0ff5ff0fddffcf0f",
  "ff0f2dff8f27ffaf07ff8ff5ff0f05ff1fffffff9dffff27faff75ffff05f4fffdf8fffff0ffadf8ff4ffd",
  "ff2df0ff15f9ff45ffff0ff0fffdf2ff07ffff05f1ffc5f4ff05f0ffffff0f15f90g13/05fd0ffdfddff7f",
  "18fadf98fc5fd6f45f5ff05f10f6ff76f0ff10ffdf39f07ff0f0fff8f8ffd8f0df10fffffff77fe6f67fff",
  "f75ff7f4ffc4ffffddff7fccfffffff45fcff6ffe6f45fcff45fccf4ffc4f5dfedf47ff4f45fc4fc5ff6f6",
  "5fc4fffff3f37f22f37f36f37f22f27feaffffafffff2afaffabf67fe6f67f2ffe7f66f77f66f2ffa2f2ff",
  "2aff7ff2fe7f66fa7f62f27f2afffff0f75f6cffff22f35f22ff7f48ffdf88ff7f2afaffbef67ff6f25f00",
  "f25ff0f65f44f2ff0fffdf28f27ff0f37f19fa5f42f2ff08fffff0f1ff30ffff22g10/60ffffecffff2cfa",
  "ffaff4ffe6ffff24f8ffa8fffffff0ff30f4ff2bf8fffff0ff20f9fff0f9fff9fffff0f15f80ff7fa6f35f",
  "aff05fc0ffdf88ff7f8ffadf88ff5fd6ff5fccf05f80f45fc6f0ff80f2dfa8fcfffcf45f84f8dfc8f55f80",
  "fffff0f15f00f27f6ff37f22ffffffffdfacffff08ffdfccf4ffc6fffffff05f01f45f45f1ff91f0dff8f0",
  "ffffff5f00f85f40f8df88fffffff7ff23f2ff23f3ff27f3ff63ffffa9ffff2bfffffff4ffe7f0ff29f0ff",
  "b1fffffff2ff33f8ff69fffff1f1ff39f8ff65f1ff21fffffff55f51f77f62ffdfeaf57f51ffdfc8ff7f58",
  "ffdfe8f55fc6fddfc9f55f46f77f66f5ff51f5df68f5fff0f55f40fffffff55f4ffffff2fdff88f2ff2af7",
  "5fe6f05ff0ffdf88ff7f0ffadf8afffffff8df88f45f46f55f54f8ff88f2ff2ff0fffaf05f00fe5ff4f05f",
  "f0fffffef77f6ff67f66f77f77f67ff6ffffeeff7f7g14/effeef67fe6f77f77f6ff66fffffff67ff6f67f",
  "66fe7feefeffeefffff8f15f08fffffff3ff2af0df48ffdf99ff7f1ffadf88f45fcef0ff88f15f08f67f6e",
  "f0ff48f0df28f0fffcf05f0fff5f68f25f08fffff8f15f00f27f22ff5f22f05f40ffdfb9ff7f18fedfccff",
  "5fc7f07f00f05f0ff45f44fffffff5df79fffffff27f22fc5f40f8df88g13/2fff2ff5fb2f0ffd0ffff98f",
  "f7f9cfadf98f45fdef85f90ff5f90f45fd4f8ff98f0dff8f2g11/87fd2f8df98fffff5f1dff4f27fffffdf",
  "feff5ffffffffcff7ffcfadffcf45ff6fadffcf17ff5f45ff5fafffff0dffef0fffcf85ff4f85ff4f15ff5",
  "fffff8fdff88faffaafffffff8ffc8ffff88ffffc8feffccfffffffdffccfaff88feffccffffaaf8ffacf8",
  "fff8f8ff88fcfff8f8ff88fffff0f1df11fffffff7df22f0df40g10/08fadf88fcdfcefffffff0df00f5df",
  "6cfffffff0df28fffffff0dff0fddf55f1df11"]

/-- Packed bitset 20 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask20 : Nat := sunMask% [
  "fffff0fffffff27f22ff5f66f15f40ffdf88ffff08fadf88f45fd6f05f00f15f11f45f45f9ff99f0df28f0",
  "7ff0f05f00f85f41f45f46fffff1ff5ffff27f23f3fff3f05f41ffdf8bff7f3bfbffaff45fd7f05f01f45f",
  "45f55ff7f0ff01f4ff6dff7ff7f05ff1f85f51f05f03fffffafbfffafaffaafbdfaaf8dff8ffdf8fffffff",
  "fedfccfcdfcff9df88f8df88fcdfccf8ff88f8ffa8f8fff8ffffffffdfc8f8df88fffff0ffff00g10/23ff",
  "5f40ffdf9fffffffffdf88ff5fc6ff5f44ff5f00g10/00ffdf28ff7ff0ff5f00ff5ff0ff5f00fffff1g16/",
  "b3f95fd1ffdf99ff7fddfbff99fd5fd7f95f91f95f91fffffff9ff91f9ffb9f97ff1f95f91fb7ff3f95f91",
  "fffff4ffff05fffffff3ff26g10/8cffff0cfbff8cffffc6f1ff04f1ff04f5ff55f1ff04f1ff2cf1fff4f1",
  "ff15ffff4ff1fff5fffff1f15ff3f27f23ff5f33f05ff1ffff89ff7f09fadf89f45fdff05f01f05f21f45f",
  "45f0ff01fffffff17ff1f05f01f95f41f05f01fffffff5df4fffff6ff7df6fffffffffdfcfffffffffdfdf",
  "f4dfcff5df5fffdf4ff4df4ff4ff4ff4df6ff4fffff4dffffddfcff5df5ffffff9f9df88faffaafbdfbaf8",
  "dfc8ffdff8ffffccfadf8ffffffff8df88f8df88fcdfccf8ffa8f9dfb9f8fff8f8ff88f9dfd9f8df8ag113",
  "/1f1df00faffabf3df22ffdf51ffdf88ffff19fadf88f4dfc6f0df02f0df00f4dff4f1ff11f0df3ff0fff0",
  "fffffffcdf44f0df00fffff8f1fff0f27ff2f35ff2f15ff1ffdff8ff7ff8fffffff55ff7f05ff0ff5ff0fd",
  "dffcf0fff0f0dff8f27ff2f05ff0ff5ff0f05ff1fffffff9dffff27f2ff75ffff05f4fffdf8fff7f0ffadf",
  "8ff4ffdff05f0ff15f1ff45ffff0ff0fffdf2ff07ffff05f1ffc5f4ff05f0ffffff0f15f10g13/05f50ffd",
  "fddff7f18fadf98f45fd6f05f1ff05f10f6ff76f0ff10ffdf39f07ff0f0fff0f8dfd8f05f10fffffff77fe",
  "6f67ffff75ff7f4ffc4ffdfddff7fccfffffff45fcff67fe6f45fcff45fc4f4ffc4f5dfedf47ff4f45fc4f",
  "c5ff6f45fc4fffff3f37f22f37f32f37f22f27f62ffffafffff2afaffabf67fe6f27f2ff67f66f77f66f2f",
  "f22f2ff2aff7ff2f67f66fa7f62f27f22fffff0f75f44ffff22f35f22ff5f40ffdf88ff7f2afaffbaf65ff",
  "6f25f00f25ff0f65f44f2ff0fffdf28f27ff0f35f11fa5f42f2ff00fffff0f1ff30ffff22g10/60ffffecf",
  "fff28faffaff4ffe6ffff20f8ffa8fffffff0ff30f0ff2bf8fffff0ff20f9fff0f9ffb9fffff0f15f80ff7",
  "fa2f35faff05fc0ffdf88ff7f8ffadf88ff5fd6ff5fc4f05f80f45fc6f0ff80f0dfa8fcfffcf05f80f8dfc",
  "8f15f80fffff0f15f00f27f2ff35f22ffffffffdfa8ffff08ffdfccf4ffc6fffffff05f01f45f45f1ff11f",
  "0dff8f07fffff5f00f85f40f8df88fffffff3ff23f2ff23f3ff23f3ff63ffffa9ffff2bfffffff4ffe7f0f",
  "f21f0ff31fffffff2ff33f0ff29fffff1f1ff31f8ff61f1ff21fffffff55f51f77f62ffdfeaf55f51ffdfc",
  "8ff7f58ffdfe8f55fc6fddfc9f55f42f77f66f5ff51f5df68f57ff0f55f40fffffff55f4ffffff2f9df88f",
  "27f22f75f66f05ff0ffdf88ff7f0ffadf8afffffff8df88f45f46f55f54f8ff88f2ff2ff07ff2f05f00fc5",
  "ff4f05ff0fffffef77f6ff67f66f77f77f67ff6ffffeeff7f7g14/effeef67f66f77f77f6ff66fffffff67",
  "ff6f67f66fe7f66feffeefffff8f15f08fffffff3ff2af05f48ffdf99ff7f1ffadf88f45fcef0ff08f15f0",
  "8f67f6ef0ff08f0df28f07ff8f05f0fff5f68f05f08fffff8f15f00f27f22ff5f22f05f40ffdfb9ff7f18f",
  "edfccff5fc7f05f00f05f0ff45f44fffffff1df39fffffff27f22f85f40f8df88g13/2ffb2ff5fb2f0ffd0",
  "ffff98ff7f98fadf98f45fd6f05f90ff5f90f45fd4f8ff98f0dfb8f07g10/85fd2f8df98fffff5f15ff4f2",
  "7fffffdffeff5fffffdffcff7ffcfadffcf45ff6f8dffcf15ff5f45ff5fafffff0dffef0fff4f05ff4f85f",
  "f4f15ff5fffff8f9ff88faffaafffffff8ffc8ffff88ffff88feffccfffffffdffccf8ff88fcffccffffaa",
  "f8ffa8f8fff8f8ff88f8fff8f8ff88fffff0f1df11fffffff3df22f0df40g10/08fadf88fcdfcefffffff0",
  "df00f5df64fffffff0df28fffffff0dff0fddf55f1df11"]

/-- Packed bitset 21 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask21 : Nat := sunMask% [
  "g22/7g18/efffffff7fff7fefff6f7ff77f7ff77fffffffefffff7fffag10/7g20/effaffbg29/efffff8f",
  "ffffcffcdfdfffffeffeffcg17/afffffcffcg119/44g10/ag23/ccfffff6ffff64ffff8eg10/6fffffaff",
  "ffffeg11/eg46/ddfffffffdfffffbffbbf9ffbdg16/bffdfffdfffffffbfffbfdff9g12/dg34/efffffe6",
  "fbff35f3ff04f7ff77f7ffffffffaffffffdg10/6ff7g122/cg11/6g23/dff4fffff5ff7fffffdffcffeff",
  "eff6ffcg20/efffffdg11/effeffafffffbg17/cg14/cffeffdff9ffcfffffeffefffffbffcg17/dff9g22",
  "8/1fbfffbg23/cfffffff7fff7f2fff1fffff4fffffcfffffffeg23/6g44/8g17/eg17/6fffffeg23/0g12",
  "/6g41/7g10/7fffff77g17/eg11/eg16/eefffffff7g29/cffeff6ffe6fffffff5fffdfffffffdffeff4ff",
  "feg13/6ffcg12/6fbfffef3g21/bfbfffbfffffff6fffffefff6fffff6f7fffffefffffffffafffffffaff",
  "fag28/eg17/effffffff6fff7f6ffe7fefffffefff7feffeffffffff6g11/effeffeg20/eg23/effffffff",
  "6g11/affag11/7ffffffffeg17/bg14/eaffffbff7ffeg20/bffeafffff6ffffeef3ffa6g16/affffffeff",
  "fffffbffeaffffbg120/3fefffff7g29/5fffff7fffbf5fffdfffffffefffffdfffffffff9g13/dg125/eg",
  "41/cfffdfcff67ffff7fffffeffffffffcg11/efffffcg14/7ffeffeeg43/effeef7ff77f7ff7ffffffff6",
  "fffefffffffefffffeffeg12/9fffffff3g27/9f5fffff3fffbf1fffff7fffff7fffffdfffff3fffdg11/b",
  "g127/eg26/dffbffdffdfffff8ffbfffff9ffcg17/ag11/afffffcff9g12/cfag27/dfbfffcf6fff7fefff",
  "cf1fffff4fff5fefffffcfffff9fffcg13/1g14/e8faffaag22/ecg16/ecfaffacfffffdffffeffdffaffe",
  "fffag11/bf8ffag11/ddg28/9fffffeg17/05ffff7dg28/7fffffff"]

/-- Packed bitset 22 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask22 : Nat := sunMask% [
  "g121/effag38/efffffefffffdffffffffeffcg17/bg129/cg34/cdfffff6ffff75fffffeg16/effffffeg",
  "58/ddg13/bffbbfbg23/dfffdfffffffbfffbg17/dg40/eefbfff5fffffff7fff7g17/dg136/dg35/dff4f",
  "ffff5ff7ffffffffcfffffefffffcg26/dg336/dfbfffbg23/dfffffff7fff7f2fffffffffefffffefffff",
  "ffeg68/bg41/eg23/5g54/7g35/eg139/bg27/bfbfffbg23/7f7g15/bfffffffbfffbg82/eg47/eg32/6g1",
  "1/affbg20/eg32/efffffbg26/bffeg14/bffbg32/bffffffffbg158/7g23/eg15/9g13/dg125/eg41/dff",
  "fffeffffffff7fffffeffffffffcg35/effeeg49/7ff77g13/6g20/eg48/bg11/bg41/bg127/eg26/dffbf",
  "fdffffffff8ffbfffffbffcg17/ag11/bg23/bg29/bg11/efffffbfffffcfffffefffffcfffff9g17/dg17",
  "/bfffbg41/cfafffeg13/dg38/ddg52/bfffff7dg28/7fffffff"]

/-- Packed bitset 23 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask23 : Nat := sunMask% [
  "g22/7g18/eg22/77ffff77g17/eg34/ag44/dfffffdg11/dg17/bg182/eg11/6fffffbg144/dg40/eeg10/",
  "effffff7g10/bffffffdg10/eg239/ag23/cg20/dfffffdg14/bg294/7g17/cg76/ag35/6g84/7g17/7g17",
  "/eg11/eg125/efbfffeg23/bfbfffbg17/6fffff6g25/bfffbg28/eg17/eg12/7g17/7ffffeg23/eg23/eg",
  "23/eg23/eg11/7g42/affffbfffffeg20/bffeafffff6g10/e6g16/bffffffefffffffbfffbg175/dg27/d",
  "g187/dff67ffff7fffffeffffffffdg32/7fffffeeg52/77g47/dg37/dg11/dg17/dfffffffffdg11/bg15",
  "4/dffbg23/dg29/bg21/cfbg27/dg19/dfffffdfff5fffffffdfffffdfffcg190/6fffff7dg36/"]

/-- Packed bitset 24 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask24 : Nat := sunMask% [
  "g124/affbg35/9fffffdfffdfdg11/dg17/bg164/cg29/6fffffag144/dg40/eefbffbff7ff5cf7g14/aff",
  "ffffdg10/7g185/eg374/bg35/7fffffbg92/9g35/efffffeg114/eg139/bfffeg23/bfbfffbg17/efffff",
  "ef7g23/bg86/eg47/eg59/7g42/affffbg26/bffeefffffeg11/eg16/affffffefffffffbfffbg125/bg37",
  "/5fffffffffbg29/9g181/dfffffdff7fffff7fffffeffffffffdg38/eeg47/effff7g14/7fffeg29/dfff",
  "ffff3g29/5fffffbfffbg19/dfffff3fffdg11/bg154/dffbffdffdfffffdffffffffdffdg17/bg11/bg23",
  "/bg27/dfbg15/dg25/bfffdg136/ddg28/dg23/5dffff7dg28/7fffffff"]

/-- Packed bitset 25 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask25 : Nat := sunMask% [
  "g41/eg11/7fffffeffff77fffff7g17/eg34/ag47/eg11/effdg183/cfffff6g11/eg16/effffffeg11/eg",
  "46/ddg16/bbg25/dfffdg11/bffffbg53/eeg10/bffffff7g17/dg10/eg239/afffffbg17/eg14/dffeg47",
  "/bg258/cg11/7fffffbg11/cg76/bg17/eg17/6fffffeg23/3g54/7g17/7g17/eg167/bfffffbg17/7ffff",
  "f7g17/bg11/bg28/eg17/eg35/eg23/eg23/eg23/eg23/ag53/efffffbfffffeg23/eg17/ag422/dffffff",
  "ff67g10/effffffffdg38/eeg88/eg48/bg11/bg41/bg172/bfffffbg41/bg42/dfffffdg23/7fffffffdf",
  "ffffdfffdg34/bg23/eeg16/eeffffbeg10/efffffeffffffag82/2ffffffdg28/7fffffff"]

/-- Packed bitset 26 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask26 : Nat := sunMask% [
  "g121/affabfbg20/bbfffffffeffdff8ffb9fcffddfdfffffcffeffcffeffffffff8fff9fafffbg11/efff",
  "ffafafffafbg23/efffefcfffff9fff9f8fffcfcfffcfcfffefcfffff8fff8g11/af8fff8g10/19g34/ebf",
  "fffdeffff7cfffffeg10/6effff6ffffff8ffff0cfffffeffff2ag40/ddfffffbffffdffbffb9f9ffddg19",
  "/dfff9ffff99fbfffbf9ffd9g11/dfffffff3g26/eeffffcef1ff3cf9ff9cg13/5ff6ff5fffdf9ff1dffff",
  "6g125/5g38/4fffff5ff7fffffdff4ff6ffcff6ffcffeffffffff6ffffffffeg233/2afaffabf3g29/6ffe",
  "efaff3affffbef7fffef7ff7fffff7ff2fffafffffffeffeeffff6eg13/bfffff7g29/5fffff4g11/dffff",
  "f4fffffefffff2fffff4g11/cg44/8ffafffffcffdffafffff9ff9ffcfffffcffefffff6ffcfffff8ff1ff",
  "ffffff9ff5g107/7g11/eefffffff7g29/cffcff6fffeffffdff4ffcef4ffeef5g11/5ffddfefffefeffcc",
  "g10/6efbffbefbg20/abfbffebffffeefeff7ffefffeffff7ef7ffeefeffeffffffafeffeefaff6ffaff2a",
  "g11/dfffffffbg20/affafffff6fffff6ff7dfffffff6ff4df6ff6fffff6ffafff9f3fffffaff6bfaff49g",
  "119/8ffffaeg22/9ffaffeaffffdefffffff8ff9cf6ffcefffffff6ffeffcfffcf4ff8cfbffeaffffc8fff",
  "ffeffff4cfeffeff7g20/cdffffeefeffeefffffffdffddfeff6ff5fffff4fffff4ffffffff4cfeff6efcf",
  "fcg12/bfeg35/4fffffffffdg13/6fffffdfffffffffbf5fff9fefffffdfff9g10/5fffffeg23/dfffffee",
  "ffffcg11/deffff6effff7fffffeffffffeffffeeg10/5ffffffeffff8ffaffaag22/affag11/8fff8fcff",
  "dff5ff5cfcffeef6ff6ff0ffffffff08fefffff8fff8g16/eef7g39/efffffeffff7g14/7fffef7ff6efff",
  "ffeffffeeg11/eg35/afffffefffffafffffefffffefffffeg23/afffffag11/9g28/b9ffffeefffffff4f",
  "f38faff9ffffffdfffffff5ff7g11/2ffeff6bfbff99g40/9ffafffffcffdff8ffbfffff9ffcffdfffffff",
  "fcfffffag11/ag23/eg29/eg11/eg11/6fffffefffff6fffff6fffffefffffeg15/efffff8fafffag41/cf",
  "afffcfefffcfffffefdg15/8fefffef9fffbg10/5dg28/cdfafffffeffcffffffffaff9df7ff7g24/dffff",
  "7ffbfffd"]

/-- Packed bitset 27 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask27 : Nat := sunMask% [
  "g233/bg179/bffffbg12/bg127/3g35/3g26/7ffffffffbffbg131/5g38/7g287/bfffbg31/7g35/bfffbg",
  "31/bfffff7g29/7fffff7g29/bg62/bg41/7g11/bg140/7g35/7g23/7g155/bg20/bffbg41/bfffbffffff",
  "fbfffffbfffbg148/bg53/bffbg20/5ffffffff7g20/dg38/7g20/7g56/7g45/bg11/bg40/dg35/7g44/bg",
  "29/bg11/bfffbg10/7g11/7ffbffffffffbbfffffffbfffbg70/7g84/bg11/bg89/bg13/7g23/7g257/bff",
  "fbg77/bg11/bg10/7g59/7g37/"]

/-- Packed bitset 28 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask28 : Nat := sunMask% [
  "g124/affbg32/dff9ffbffdffddfdg11/dg11/9fffffbg164/eg11/7g17/6fffffeg11/1g132/dfffffff3",
  "g32/cefbff3cfbff9cg16/effffffdfbff1dffff7g125/dg44/5g11/dffeffffffffdg365/bg35/5fffffd",
  "g11/dfffff7g17/5g56/8ffbffffffffdffbfffff9ff9ffdffffffffefffffeffdfffffbff3g131/eeffff",
  "fff7g29/dffcff7fffefffffffdg11/dg41/bfffefbg21/bfbfffbg17/efffffef7g15/bfffffefbg50/ef",
  "fffffff7fffff7g20/eg185/eg35/effffffff7ffeg132/bg37/5fffffffffdg13/7fffffdfffffffffbf5",
  "fff9g130/efffffeg38/dfffdfdffdfffff5fffffeffffffffdffffffff4dg28/eeg41/efffffeffff7g14",
  "/7fffeg77/bg41/bg154/bffbg11/bffbfffffbg20/bg11/bg129/8fbfffag41/cfbfffcfffffdfffffffd",
  "g15/8g22/ddg28/cg23/ddffff7g24/dffff7fffffff"]

/-- Packed bitset 29 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask29 : Nat := sunMask% [
  "g148/bg78/bfffffbg37/dfffbfffffffdg11/dfffffdg32/3bg35/bg46/3g140/3g35/1fffff9g17/dfff",
  "ffdfffff9ff1g191/7ffdfffffdg11/7g243/bfbfffbg31/7g35/bfffbg31/bg35/5fffffdg11/dfffff7g",
  "11/bfffff5g56/9ffbfffffdfffffbfffff9fffffdfffffdg20/3g140/7g29/dfffff7g11/dffdffdfffff",
  "dg185/7fffff7g17/7g203/dffffffffdg14/dfffff5ffdg32/7g50/7ff5fffffdfffffdg14/7g18/bg37/",
  "5g23/7fffffdg11/5fffbg52/dg35/7g101/7g23/7g83/7g96/bg59/bg29/bg13/5fffbfbg17/dg68/bffb",
  "g11/bg29/bg11/bg129/bfbfffbg43/bg17/dg15/bg22/dg59/7g37/"]

/-- Packed bitset 30 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask30 : Nat := sunMask% [
  "g121/effeffbg35/effbbg13/effeg14/afffbfbg21/efffffag53/cg17/cg28/5dg34/effffffefffffdg",
  "22/effffffeffffaeg10/2g41/ddg13/bffbbg34/bbg23/dfffffff3g32/eefbfffcg29/dfbffbg131/5g3",
  "8/6g20/7ffefffffeg365/bg35/7fffff6g23/efffff3g62/bg53/bg11/5g119/eefffffff7g29/effeff6",
  "fffeg13/7g404/eg47/affbg131/eg35/7g23/eg15/bfffffbg133/eg41/efffdg10/7ffeffeffffffffef",
  "fffffffeeg28/eeg52/7g14/7g20/eg275/bg104/eg17/efffffeg11/eg29/bfffbg41/cg35/eg82/7g29/",
  "7fffffff"]

/-- Packed bitset 31 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask31 : Nat := sunMask% [
  "g23/6ffffeeg10/7g12/7fefff6ff7f77ff7f77g10/effffffeg10/7ffe7f6g14/effeffffffbfcdfcbg22",
  "/dffeffabfeffeg12/bffffeg41/efffdffaffdffag22/cfffdfdfffffefffdfecfffffag11/bg28/4g35/",
  "8dfffff6ff7f45fffffeg16/efff7ffeg14/7f2g33/dfffffffddg10/dfffffbbg17/bfffffffdfffdg11/",
  "bg16/dg12/6g22/8fffffcefdffd5ffffb7fffff5fffff6fffffffdfffcg44/7ff3g11/bfffffbg11/bff7",
  "ffbff7ff7fffffbffffffff7g14/bff7g11/df5fffffffffdg23/dfdffcfffffddf5ffffffffeff7ffefff",
  "ffcg26/dg26/effeg17/effffffffeffeffefffbfeg17/efffbg11/bffffbg237/dff2ff5ffbffdfffffff",
  "fdg11/7fe5ff4fffff2fffffefffffffefffffe7g29/dg11/dfffffdfdg11/3g11/dfffdfdfffffbfff5ff",
  "fffff3fffdfffff7g17/5f5fffffffff7fdg15/7fd7g16/dcffffd7ff7f5fff7f77ffff77g17/cg134/7f7",
  "fffffbg12/bg10/bbffffbbffffffff7f7ffffff7ff7f77g14/7ffbg11/bffff3fffffffffdfffffffaeff",
  "dfffffffeaffdg20/effdfccffffffffdffcffffag12/8g11/bffff8g17/bag10/ebg10/7dfffffffeffe7",
  "fffff4feffaag10/b3feffeffeg15/bg32/7g19/eg15/7fag39/7fbfffffffff7f7ffeg18/dg11/dfeffeg",
  "14/7ffe5fffffffbffedffffcg14/7ffcdfag11/7fffffabg10/e3g10/3ffffffffeffefffff7ffffff7ff",
  "fffffeff33fcffeffffff9g10/7ffdffbg125/bg21/7f3fffdfbffffffffddfbbffff6fff7f7fffffaafff",
  "ffffdg35/effeeg20/7f7g27/7f7g14/e7g16/effeg39/7g23/7fffff7g160/eg32/bffffffffeffbfffff",
  "bffefffffeffbffffffffeg17/effbfffffffffdg29/7fffffdffffdfffffedfffff7g10/efffffcdffffd",
  "g17/d5g20/bfffffffdfffag11/bg17/cfefffag11/afcfffffefffag28/dg14/cdf4g12/dg19/eff2bfff",
  "f6fffffffffdg27/"]

/-- Packed bitset 32 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask32 : Nat := sunMask% [
  "g53/7fefffeffffffff7ff7g17/eg31/eg38/dffeg207/dfffff6g35/eg14/7f2g41/ddg16/bbg25/dfffd",
  "g11/bg16/dg35/efffffeeg35/dg65/bg11/bffffffff7ff7g32/7g13/dfffffffffdg23/dfdffcg23/eff",
  "fffcg26/dg56/effeffffffffeg17/eg258/dg20/dg11/7feg15/efffffffeg36/dg11/dg19/bg11/dg15/",
  "5fffffff7g27/df5fffffffff7g38/efffff7g17/7g17/eg134/7g32/bfffffbg20/7ff7g17/bg11/bg14/",
  "dfffffffaeg35/effffeeffffffffdffcffffeg12/cg11/bffff9g86/eg68/eg59/bg158/eg23/efffffcf",
  "ffffffff9g13/dg180/7fffffffeffffffffdg35/effeeg67/eg20/eg230/eg41/effbffffffffefffffeg",
  "11/eg20/bfffffffffdg35/dg10/eg17/efffffcdffffdg17/d5g82/dfffffefffag88/eg37/"]

/-- Packed bitset 33 in the quad geo3r03neg x certificate. -/
noncomputable def certificateQuadGeo3R03NegXMask33 : Nat := sunMask% [
  "g121/efffffffffbg28/dffefffbg71/ag65/bg28/5g35/ddfffff6ffff75g29/eg16/3g41/ddg10/dffff",
  "fbbg29/dg11/bg29/6g28/defffff5g29/dg136/5g35/dffeffffffff7g14/efffffeg26/dg348/eg17/dg",
  "11/7feg15/efffffffeg68/bg11/dg53/5g48/efffff7g16/77g17/eg287/efffffcg11/cg17/cg11/bfff",
  "f9g50/eg29/efffffeg128/bg126/bg31/eg23/efffffefffffffff9g196/7g50/efffeg52/7g14/eg401/",
  "eg17/efffffeg45/bg41/cg118/7g37/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R03NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R03NegXMask1
private noncomputable def m2 : Nat := (sunMask% ["g3240/"])
private noncomputable def m3 : Nat := (sunMask% ["g3240/"])
private noncomputable def m4 : Nat := (sunMask% ["g3240/"])
private noncomputable def m5 : Nat := (sunMask% ["g3240/"])
private noncomputable def m6 : Nat := certificateQuadGeo3R03NegXMask2
private noncomputable def m6c0 : Nat := certificateQuadGeo3R03NegXMask3
private noncomputable def m7 : Nat := certificateQuadGeo3R03NegXMask4
private noncomputable def m8 : Nat := (sunMask% ["g3240/"])
private noncomputable def m9 : Nat := certificateQuadGeo3R03NegXMask5
private noncomputable def m10 : Nat := (sunMask% ["g3240/"])
private noncomputable def m11 : Nat := certificateQuadGeo3R03NegXMask6
private noncomputable def m12 : Nat := certificateQuadGeo3R03NegXMask7
private noncomputable def m13 : Nat := certificateQuadGeo3R03NegXMask8
private noncomputable def m14 : Nat := certificateQuadGeo3R03NegXMask9
private noncomputable def m15 : Nat := certificateQuadGeo3R03NegXMask10
private noncomputable def m16 : Nat := certificateQuadGeo3R03NegXMask11
private noncomputable def m17 : Nat := certificateQuadGeo3R03NegXMask12
private noncomputable def m18 : Nat := (sunMask% ["g3240/"])
private noncomputable def m19 : Nat := certificateQuadGeo3R03NegXMask13
private noncomputable def m20 : Nat := (sunMask% ["g3240/"])
private noncomputable def m21 : Nat := (sunMask% ["g3240/"])
private noncomputable def m22 : Nat := certificateQuadGeo3R03NegXMask14
private noncomputable def m23 : Nat := certificateQuadGeo3R03NegXMask15
private noncomputable def m24 : Nat := certificateQuadGeo3R03NegXMask16
private noncomputable def m25 : Nat := certificateQuadGeo3R03NegXMask17
private noncomputable def m26 : Nat := certificateQuadGeo3R03NegXMask18
private noncomputable def m27 : Nat := (sunMask% ["g3240/"])
private noncomputable def m28 : Nat := certificateQuadGeo3R03NegXMask19
private noncomputable def m28c0 : Nat := certificateQuadGeo3R03NegXMask20
private noncomputable def m29 : Nat := (sunMask% ["g3240/"])
private noncomputable def m30 : Nat := certificateQuadGeo3R03NegXMask21
private noncomputable def m31 : Nat := certificateQuadGeo3R03NegXMask22
private noncomputable def m32 : Nat := certificateQuadGeo3R03NegXMask23
private noncomputable def m33 : Nat := certificateQuadGeo3R03NegXMask24
private noncomputable def m34 : Nat := certificateQuadGeo3R03NegXMask25
private noncomputable def m35 : Nat := certificateQuadGeo3R03NegXMask26
private noncomputable def m36 : Nat := certificateQuadGeo3R03NegXMask27
private noncomputable def m37 : Nat := certificateQuadGeo3R03NegXMask28
private noncomputable def m38 : Nat := certificateQuadGeo3R03NegXMask29
private noncomputable def m39 : Nat := certificateQuadGeo3R03NegXMask30
private noncomputable def m40 : Nat := certificateQuadGeo3R03NegXMask31
private noncomputable def m41 : Nat := (sunMask% ["g3240/"])
private noncomputable def m42 : Nat := certificateQuadGeo3R03NegXMask32
private noncomputable def m43 : Nat := certificateQuadGeo3R03NegXMask33
private noncomputable def m44 : Nat := (sunMask% ["g3240/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [36314, 69887, 240043, 25271, 94362, 198450, 133, 38713, 45685, 31682, 59093, 247, 118946, 8333,
    198485, 183650, 20556, 74611, 70134, 324, 102545, 25407, 203194, 25558, 25610, 223963, 95174,
    36370, 8558, 141204, 28507, 8537, 20539, 20949, 79847, 20447, 79585, 36408, 28520, 240468,
    130479, 52047, 248628, 293024, 95699, 197441, 28716, 719, 731, 240923, 109927, 549, 171833,
    157515, 85278, 83005, 33322, 60295, 228219, 118271, 77384, 180616, 32408, 217476, 308134,
    207992, 204578, 131030, 33623, 739, 121694, 204143, 1663, 9873, 93078, 29137, 154779, 60020,
    29427, 21372, 1543, 21253, 212518, 240177, 102743, 142853, 70510, 20940, 118672, 288959,
    243900, 39672, 9247, 102355, 70803, 91481, 52441, 110208, 205985, 205879, 228247, 59931,
    103119, 47284, 27738, 1511, 35628, 70940, 198686, 28588, 52770, 70752, 53135, 96054, 203262,
    47425, 52851, 95266, 120279, 8943, 1640, 146023, 95739, 54398, 130551, 54401, 136099, 246079,
    184498, 208050, 259534, 23058, 207405, 281575, 130563, 244454, 189916, 29279, 30165, 241350,
    77264, 26208, 131584, 10693, 208270, 245428, 10738, 21134, 50045, 157899, 223911, 241902,
    110875, 212125, 3425, 252722, 110717, 165853, 135337, 123924, 40204, 37288, 26651, 96115,
    146215, 10757, 154391, 54657, 35993, 23298, 108614, 158222, 93112, 62067, 208283, 112176,
    158005, 2505, 131860, 61693, 146396, 83232, 213708, 147197, 296877, 172622, 271907, 147269,
    235596, 154758, 241993, 37732, 87099, 75275, 207389, 110634, 85854, 174881, 110793, 131572,
    151579, 41252, 152167, 239384, 55812, 26725, 216412, 120717, 26764, 71491, 13073, 97004,
    163853, 166748, 172457, 104986, 172068, 229569, 96417, 158522, 214326, 54860, 29334, 112229,
    93470, 131645, 224621, 217538, 229592, 244012, 3689, 78053, 163891, 107651, 55052, 30371,
    30400, 248313, 228993, 158653, 237746, 49016, 137277, 131941, 123237, 152333, 135470, 72858,
    163967, 280441, 146416, 12462, 308146, 152459, 204347, 62677, 143095, 120602, 12589, 41465,
    266460, 207462, 253460, 112483, 155342, 109495, 138826, 105376, 246172, 169482, 40376, 158459,
    138456, 207023, 75007, 211972, 72360, 37141, 158846, 55681, 249727, 259162, 4730, 129186,
    206514, 189219, 241361, 179271, 157943, 105006, 124910, 163448, 212145, 117009, 184975, 11451,
    136817, 188459, 72072, 29822, 32055, 12120, 158363, 53868, 96619, 80771, 218717, 168425,
    111740, 136345, 204954, 123257, 30562, 120590, 47694, 93763, 49051, 219703, 193754, 108043,
    104927, 174746, 224965, 155374, 175585, 11570, 277930, 292839, 12860, 4570, 232586, 5097,
    86793, 280506, 188387, 11622, 278170, 36830, 122063, 292002, 190793, 200816, 273905, 79507,
    170257, 164524, 181791, 56238, 214035, 197258, 229743, 190831, 88304, 112860, 246678, 250377,
    88372, 286231, 119342, 269663, 298942, 271574, 290431, 189425, 6741, 195008, 201108, 192231,
    295653, 201194, 177118, 254777, 264382, 181549, 43551, 148659, 233582, 66893, 142977, 140366,
    278469, 257404, 308161, 277398, 119389, 218371, 173010, 201295, 195177, 308187, 264492,
    263283, 160578, 220583, 160631, 148971, 126229, 245535, 286436, 246900, 308205, 153347,
    233679, 130153, 140522, 31157, 88892, 43881, 189466, 287883, 308209, 279274, 160916, 213412,
    293478, 133849, 56918, 308229, 272916, 308254, 126546, 113831, 283309, 215390, 238656, 262384,
    180341, 251073, 300339, 235458, 238706, 95038, 189503, 308270, 270104, 304043, 89197, 126726,
    134092, 231644, 308282, 270126, 304776, 161340, 57306, 95061, 161406, 57318, 16822, 16853]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [308292, 308309, 230580, 184988, 304062, 177577, 50594, 140940, 149368, 7755, 220919, 308324,
    302487, 239746, 308344, 74060, 221011, 144051, 247294, 244263, 303668, 227009, 49276, 161744,
    265186, 17537, 227070, 280055, 308359, 286943, 284081, 122928, 134692, 308377, 7950, 74111,
    261235, 168624, 251360, 144970, 204032, 190298, 227252, 305127, 308386, 127305, 253339,
    255754, 308406, 305767, 308427, 118856, 308446, 162064, 303396, 307351, 230091, 18225, 99151,
    270638, 181368, 171425, 128822, 101309, 162269, 171471, 272064, 258547, 300377, 238981,
    297654, 101317, 68954, 58476, 106812, 247546, 244286, 127535, 18696, 19048, 279405, 308461,
    252440, 107117, 308474, 288504, 308492, 90881, 193966, 214025, 32193, 234712, 101564, 19664,
    150470, 308507, 19741]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat := [8085]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 30 m2 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [8085]
private theorem eq3 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, 1, 1) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat := [8085]
private theorem eq4 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, 3, 1) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat := [8085]
private theorem eq5 : m1 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, 1, 3) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6c0 : List Nat :=
  [25255, 207118, 69914, 20120, 25353, 78, 69940, 32254, 8217, 129778, 25373, 51569, 25771, 45681,
    362, 28371, 31743, 8371, 8387, 20520, 35120, 51165, 75865, 118946, 76709, 404, 20509, 25602,
    51852, 70018, 203224, 59131, 8558, 36370, 739, 196923, 217562, 240090, 213056, 154011, 231914,
    173460, 100277, 49798, 217076, 79645, 9512, 96248, 35901, 123885, 20609, 39238, 231934,
    135298, 52047, 109893, 74684, 29419, 33288, 32780, 70888, 8800, 198650, 121694, 59575, 59590,
    234911, 1331, 21377, 116800, 253521, 70940, 52937, 151083, 45971, 240177, 211211, 9565, 9748,
    120367, 84878, 183671, 145356, 80228, 203503, 32809, 95981, 1223, 110041, 228217, 216267,
    1423, 9247, 70660, 244787, 185675, 85461, 93005, 75925, 213077, 36672, 257658, 70850, 129101,
    38943, 9470, 168280, 25882, 163242, 135313, 123834, 287152, 29151, 217971, 70803, 198686,
    243863, 82980, 110193, 9572, 189034, 110125, 59842, 110270, 181827, 163259, 119837, 33342,
    76808, 212305, 9308, 110224, 52206, 45953, 240197, 72431, 219313, 261619, 131166, 122501,
    61418, 75387, 207405, 2437, 232041, 156955, 198625, 185745, 4771, 77418, 284618, 166626,
    308518, 3171, 83446, 10836, 41174, 198931, 91266, 217246, 27760, 85776, 3425, 75358, 261642,
    214197, 180276, 172295, 29641, 212585, 23195, 208270, 261597, 23294, 207362, 124179, 82473,
    3221, 96354, 60954, 277432, 21878, 213652, 1801, 157764, 135937, 123941, 130500, 53406, 3385,
    110424, 47757, 136089, 30065, 71416, 2365, 151269, 151504, 219372, 163385, 2449, 30189,
    147511, 166548, 61567, 79394, 60645, 10779, 23261, 212132, 230925, 86063, 117154, 248710,
    248726, 158377, 80937, 235084, 169453, 80795, 146552, 204195, 23670, 86791, 37795, 34403,
    77793, 124170, 155131, 40461, 60562, 107603, 60576, 135396, 279492, 77075, 241783, 50946,
    138254, 35703, 241377, 199204, 96376, 166698, 100395, 45909, 288695, 230900, 240252, 129930,
    212159, 184569, 96461, 54977, 29799, 188474, 169396, 94691, 191484, 53918, 111039, 119916,
    208554, 206430, 103358, 204315, 83705, 302792, 212177, 23491, 236088, 199311, 259618, 206661,
    50298, 144549, 102133, 130518, 263706, 63928, 249425, 97558, 175818, 151743, 11536, 86083,
    172117, 104940, 208238, 108654, 55556, 232332, 2998, 12950, 172169, 245428, 152212, 53115,
    112103, 11933, 12006, 158536, 23445, 103210, 72061, 129364, 54920, 138646, 109546, 117139,
    158077, 100898, 124674, 241732, 3902, 146326, 136800, 105173, 30465, 111568, 199277, 175508,
    124929, 107886, 175542, 12334, 166799, 13354, 179142, 50096, 22013, 4264, 41446, 272355,
    249798, 289066, 232496, 72963, 105308, 168526, 108019, 37652, 12589, 128468, 203641, 169430,
    82322, 173530, 87057, 197671, 168882, 112639, 111953, 12684, 87073, 188383, 73036, 87117,
    199774, 72360, 63645, 190629, 152690, 147413, 278031, 23401, 112145, 86403, 112220, 182049,
    32078, 34288, 225000, 242164, 102443, 282756, 223077, 50225, 129792, 239449, 2888, 281639,
    155296, 242233, 41024, 211931, 3068, 132142, 292894, 175857, 300543, 30718, 300242, 269390,
    64231, 34470, 73142, 87493, 254144, 73182, 242319, 218315, 41878, 132268, 125160, 41902,
    73208, 223931, 184154, 231370, 142948, 132282, 274307, 30794, 230333, 235973, 176016, 179361,
    223733, 5243, 87766, 308543, 42009, 278260, 298013, 240617, 169783, 73307, 142602, 125257,
    218808, 242428, 42069, 147723, 282578, 246439, 164234, 300596, 182436, 249229, 5386, 245173,
    280592, 205279, 232797, 264017, 98302, 219982, 308559, 308567]
private theorem eq6c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c0 = m6c0 := by decide +kernel
private noncomputable def c6c450 : List Nat :=
  [179469, 176272, 193870, 98427, 42233, 256905, 106092, 148054, 308588, 225647, 106167, 205301,
    232951, 273807, 176364, 186514, 191803, 42436, 65533, 308596, 15003, 200557, 164395, 103680,
    207520, 73348, 308615, 79491, 159867, 246583, 65809, 142423, 65854, 273964, 308628, 272591,
    257221, 191880, 73438, 308649, 5861, 133007, 308670, 5878, 133040, 308677, 235301, 65942,
    31045, 91958, 191926, 190112, 207244, 66016, 160179, 181791, 308689, 160237, 56238, 88345,
    308716, 197271, 265671, 160340, 284903, 308731, 308736, 197764, 308752, 181272, 42989, 140074,
    236533, 278425, 295298, 308782, 43199, 130079, 265456, 43274, 245835, 200959, 27072, 272705,
    308791, 258055, 56667, 215159, 236376, 308805, 308816, 286175, 261104, 276201, 220583, 304266,
    92071, 67163, 292169, 113468, 201430, 78611, 113505, 142018, 160785, 277337, 43898, 261400,
    283801, 73709, 209819, 308845, 133904, 89044, 113769, 308240, 308857, 277613, 228625, 308865,
    166031, 16695, 7175, 299696, 220735, 308893, 119406, 270124, 114057, 308909, 184245, 114137,
    301828, 210002, 308923, 184721, 27097, 255175, 308932, 89577, 153375, 114366, 28205, 257524,
    281160, 201741, 140894, 264585, 126889, 114534, 44276, 304800, 258389, 308950, 50594, 44361,
    308961, 201788, 7728, 149431, 7765, 288014, 273142, 220995, 223881, 89911, 89956, 308977,
    247332, 210208, 305732, 89984, 309002, 262633, 177751, 275503, 266176, 282225, 57819, 90192,
    57834, 179904, 217439, 57897, 174577, 309011, 149893, 276226, 202233, 301468, 171177, 167810,
    31483, 264906, 287449, 247515, 298622, 243570, 103962, 165232, 68954, 215954, 289749, 173388,
    309028, 264960, 295540, 109734, 284130, 69157, 18936, 90830, 162607, 162668, 121603, 202827,
    285771, 267860, 252413, 265088, 251625, 286482, 268134, 118043, 178552, 45348, 286216, 304918,
    25058, 271194, 25079, 309054, 171604, 309065, 309078, 193966, 19600, 309092, 90961, 302969,
    58677, 121620, 228050, 309114, 298539, 171758, 36112, 217444, 234860, 217928, 58894, 25217]
private theorem eq6c450 : m6c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1)
  c6c450 = m6 := by decide +kernel
private theorem eq6 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-2, -1, -1) (0, 1, 1) (c6c0
  ++ c6c450) = m6 := (fastChain eq6c0 eq6c450)
private noncomputable def c7 : List Nat :=
  [204280, 51539, 20128, 25293, 27252, 8114, 58945, 20216, 49820, 8149, 28494, 324, 58984, 74611,
    31875, 184053, 231895, 219207, 91120, 143016, 154332, 35652, 94171, 35219, 49934, 115786,
    20456, 304, 74599, 8787, 8606, 206990, 94154, 32706, 25994, 51899, 211189, 571, 52387, 231436,
    60137, 190549, 52411, 70474, 166604, 168363, 796, 59669, 9121, 59715, 32907, 82608, 205901,
    21443, 92309, 85132, 48344, 150883, 50892, 192772, 236931, 80222, 39350, 93063, 46197, 39801,
    82856, 45798, 101687, 1120, 1525, 46183, 8976, 39554, 91481, 40026, 77963, 199455, 54420,
    54438, 131324, 151577, 12134, 237728, 197635, 9316, 109961, 21105, 21253, 1593, 28588, 248773,
    29156, 21839, 229483, 53250, 135870, 271246, 257617, 91565, 131572, 204761, 11251, 224342,
    45897, 120717, 213572, 208283, 124669, 36968, 41298, 2540, 53829, 199637, 131860, 12234,
    12248, 131880, 204699, 63854, 97334, 83207, 248749, 281602, 104870, 263476, 246150, 33011,
    157015, 80039, 245495, 91339, 128315, 109971, 96265, 61890, 100472, 163476, 21706, 218658,
    167295, 230366, 10335, 152047, 138269, 203581, 213130, 189898, 266642, 23120, 278065, 41252,
    29062, 185103, 229556, 239384, 53675, 26740, 94660, 222428, 107768, 179271, 234957, 138913,
    136997, 231490, 296888, 142715, 62135, 54850, 105048, 117107, 266089, 29371, 63177, 63194,
    96501, 193479, 40629, 147061, 101732, 63320, 51370, 12313, 63888, 62447, 81042, 260528, 40972,
    297715, 151746, 292563, 22057, 64081, 64096, 231544, 309129, 75610, 158927, 139194, 158952,
    218581, 49676, 238005, 73270, 246425, 132347, 231074, 307481, 246783, 27065, 285506, 300782,
    43702, 135618, 309138, 173194, 126661, 252024, 235486, 292247, 182874, 7391, 258306, 89517,
    309167, 201654, 184762, 135709, 282150, 281074, 7530, 138083, 89654, 138096, 187597, 309168,
    309198, 294218, 309204, 17556, 247496, 31497, 189115, 68985, 171579, 35394, 150056, 134955,
    99514, 309223, 245397, 19545, 309241, 90941, 309252]
private theorem eq7 : m6 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, -1, -1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat := [8085]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -1, -1) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [36315, 80364, 35558, 154532, 70036, 48294, 32312, 70259, 26311, 277748, 211156, 51673, 49910,
    150839, 80410, 118596, 28496, 234895, 207, 29100, 171794, 207703, 192691, 9934, 219282,
    214121, 100259, 221715, 37045, 60020, 47320, 157558, 102409, 39539, 110254, 9599, 60964,
    157792, 111426, 40283, 111632, 298629, 95255, 52359, 93356, 22958, 1359, 118164, 100608,
    131013, 9447, 158199, 22326, 33798, 110716, 47770, 94646, 180932, 38827, 123976, 128427,
    136785, 137949, 112175, 191343, 54890, 131649, 103240, 104760, 55945, 12151, 30421, 77566,
    2704, 48150, 87262, 93733, 80950, 221790, 244039, 62721, 97476, 260787, 248394, 72992, 97592,
    15427, 309268, 209533, 260455, 211595, 205621, 275361, 127028, 164934, 153649, 309287, 249132]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -3, -3) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat := [8085]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -1, -3) (0, 1, 1) c10
  = m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [69887, 69962, 35558, 33270, 80410, 70211, 48294, 25580, 214121, 95174, 36545, 198599, 94381,
    20556, 171794, 26311, 108780, 20765, 109927, 8871, 240468, 47320, 49526, 22958, 110254, 62281,
    37045, 62756, 59065, 100400, 93356, 102409, 70916, 39846, 9017, 9447, 181983, 151950, 254033,
    54589, 63092, 116986, 137949, 111436, 221626, 138941, 39672, 52468, 70683, 109984, 71217,
    240805, 145631, 144319, 259537, 204471, 146007, 77469, 158199, 151447, 54359, 286389, 110716,
    40204, 94646, 124635, 197099, 141515, 214412, 128427, 136785, 266661, 277298, 53846, 63777,
    103240, 29822, 143815, 30421, 62721, 97518, 259688, 172622, 125170, 214713, 87670, 225311,
    242377, 164202, 168235, 309306, 244835, 15427, 272792, 285561, 43718, 174440, 290031, 127028,
    164934, 153649, 299536, 174689, 188901]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -3, -1) (0, 1, 1) c11
  = m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [36315, 25276, 8107, 240042, 27252, 27233, 8114, 79159, 32302, 8149, 49820, 58984, 154532, 203,
    184053, 219207, 58961, 36331, 184932, 35558, 26311, 59065, 31875, 231895, 154332, 28496,
    206323, 25565, 35219, 8606, 49934, 211156, 8348, 49910, 222325, 240474, 154506, 277748,
    121670, 150839, 74611, 84805, 198806, 27369, 8615, 184426, 207703, 392, 157530, 39281, 39350,
    59477, 35569, 190548, 8244, 283508, 52387, 228197, 25815, 33475, 50838, 80410, 29100, 217671,
    50892, 218203, 9117, 9599, 23058, 74599, 198702, 157558, 116782, 145420, 1359, 39801, 168788,
    9447, 74869, 9919, 214121, 31699, 52359, 203335, 52888, 52915, 71217, 39539, 91339, 91481,
    100608, 52536, 192772, 52440, 154632, 75120, 31954, 29120, 77963, 180259, 222384, 138269,
    48761, 77240, 70539, 211189, 1011, 45816, 145404, 26348, 1455, 21400, 240804, 118164, 82856,
    116357, 9017, 110254, 60454, 135870, 29546, 50966, 120048, 252722, 110716, 246226, 91565,
    118732, 111426, 142293, 131649, 37045, 199255, 22784, 11498, 104870, 147666, 77351, 51058,
    145678, 208109, 47339, 128315, 27742, 131013, 36612, 52174, 21835, 257727, 239422, 144481,
    2372, 185103, 123976, 104960, 222428, 71995, 163594, 296888, 172057, 34120, 191343, 277948,
    13193, 144517, 271074, 12095, 87230, 30360, 251920, 236605, 122620, 83691, 13265, 240432,
    63277, 131884, 143163, 40283, 248166, 12303, 261654, 26845, 81042, 13367, 158633, 33908,
    259672, 12657, 147387, 46480, 23697, 199415, 309268, 307481, 309321, 88812, 258239, 136427,
    260455, 235486, 89517, 126804, 287371, 134341, 190211, 264606, 177592, 127028, 227009, 89982,
    309335, 259450, 58377, 92212, 18624, 234434, 150056, 134955, 99932, 91004]
private theorem eq12 : m6 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, -3, -3) (0, 1, 1) c12
  = m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [58945, 204280, 304, 70259, 28494, 165482, 51673, 59162, 35652, 571, 100259, 137781, 219237,
    9934, 221715, 150883, 136063, 9322, 45925, 59715, 10335, 53675, 222979, 50747, 47320, 9121,
    1640, 32907, 21443, 86176, 122087, 203581, 266642, 217515, 271530, 54890, 2540, 158037,
    101732, 237552, 221790, 97476, 298629, 199715, 309138, 309345, 255316, 290491, 309371, 171571,
    249132, 188901]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -5, -5) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [304, 81895, 51746, 69962, 70259, 221, 51673, 236044, 20540, 524, 28558, 165482, 10041, 221719,
    59162, 115920, 184918, 79203, 137781, 219237, 129811, 571, 100259, 45925, 59715, 9934, 122087,
    224550, 151701, 217492, 102640, 207941, 145199, 109864, 47320, 39752, 36651, 30029, 217515,
    271530, 163365, 54890, 2540, 158037, 278133, 30445, 276528, 78082, 101732, 22624, 147155,
    12503, 223093, 221790, 156706, 298629, 199715, 203663, 208347, 112014, 13754, 286231, 267228,
    283081, 220919, 290491, 90557, 68840, 309371, 249132, 19538]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -7, -7) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [304, 81895, 28494, 51746, 70259, 25407, 221, 28558, 8943, 51673, 185595, 107464, 129811,
    221719, 59162, 184918, 59715, 80808, 219237, 118960, 10041, 95487, 20540, 115920, 59452,
    207941, 100259, 9322, 45925, 205901, 9934, 71291, 122087, 224550, 22624, 109786, 145199, 3117,
    71031, 21055, 121733, 75946, 168806, 203581, 266642, 271530, 53675, 54890, 158037, 278133,
    105192, 143845, 12503, 221790, 97476, 298629, 199715, 203663, 37134, 118377, 267228, 126670,
    168624, 90557, 309371, 249132]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -5, -7) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35105, 304, 70211, 28494, 51705, 51746, 69962, 20540, 33270, 175168, 524, 21372, 10041, 236044,
    79203, 3117, 120046, 137781, 9934, 115920, 150883, 136063, 20456, 102640, 171794, 47320,
    93356, 20847, 1640, 36651, 21441, 30029, 168806, 146843, 266642, 217515, 271530, 40222,
    173971, 216340, 163365, 30391, 117170, 276528, 78082, 101732, 151701, 156706, 40972, 292563,
    199715, 222979, 112014, 278669, 283081, 309371, 18856, 196093]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -7, -5) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [36315, 0, 58945, 8149, 80364, 32302, 79159, 49822, 139, 154532, 304, 173475, 109786, 36331,
    58961, 203, 25407, 28494, 95487, 184053, 51673, 219207, 185595, 118596, 94154, 392, 27369,
    32312, 231895, 35219, 277748, 82194, 28496, 107464, 82776, 121670, 118960, 35652, 25447,
    207703, 59452, 59162, 39281, 205901, 214121, 48344, 9447, 236931, 94171, 150883, 33475,
    151312, 283508, 52387, 76026, 31936, 80808, 219237, 8244, 74599, 31697, 224156, 9322, 157558,
    76143, 229243, 77827, 74869, 157792, 23058, 29100, 59715, 52720, 91481, 154632, 53153, 158199,
    122087, 54438, 189217, 46050, 282839, 77240, 223067, 206078, 1011, 52359, 203335, 45925,
    70683, 22958, 46183, 46197, 26348, 207712, 59731, 240804, 39801, 9117, 52536, 75946, 27615,
    77963, 221719, 135870, 257727, 53007, 243990, 246226, 203581, 206637, 266642, 169284, 219539,
    120717, 128427, 36968, 172515, 87230, 142293, 295000, 12248, 40283, 22624, 103005, 213158,
    147664, 146509, 147289, 116228, 198806, 128315, 141228, 27742, 100608, 192772, 244417, 36612,
    252757, 21835, 193680, 136785, 62135, 112174, 163448, 172470, 29774, 41298, 12095, 63194,
    12151, 122620, 278133, 37045, 124393, 96501, 2704, 240432, 63277, 131884, 214448, 29876,
    105192, 2741, 2758, 80950, 143829, 80989, 182302, 63320, 12303, 81017, 158625, 32543, 81082,
    221790, 22784, 97476, 297715, 104870, 97592, 12732, 174006, 147387, 276786, 146608, 232337,
    103056, 13717, 199415, 133173, 233349, 273597, 309268, 307481, 309380, 309397, 235816, 186934,
    204395, 148856, 155712, 88812, 258239, 7065, 113622, 160882, 309138, 89133, 201589, 277100,
    16942, 89517, 211595, 281078, 190203, 89654, 187652, 201764, 255316, 127028, 164934, 294218,
    309204, 309335, 149780, 235530, 168624]
private theorem eq17 : m6 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, -1, -3) (0, 1, 1) c17
  = m17 := by decide +kernel
private noncomputable def c18 : List Nat := [8085]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -1, -5) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [8107, 8114, 81895, 184932, 25276, 59065, 49934, 39350, 207941, 25565, 8821, 120284, 39539,
    184426, 129811, 52440, 9599, 276697, 10041, 144386, 80410, 145412, 168788, 21055, 246090,
    138269, 301207, 61988, 199255, 203185, 49910, 70539, 145199, 1359, 82856, 121733, 60454,
    29546, 26561, 110716, 213666, 144517, 277299, 158037, 119206, 117173, 193479, 261654, 123237,
    296870, 163749, 37134, 118377, 260455, 185482, 190211]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -3, -7) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat := [8085]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -1, -7) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat := [8085]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -3, -5) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [204280, 27252, 25293, 35105, 8114, 69962, 58945, 49820, 8149, 35558, 234881, 207, 28494, 48294,
    74570, 231895, 31885, 154332, 58984, 74611, 33270, 219207, 184426, 115786, 70211, 35219,
    49910, 143016, 95174, 49934, 26311, 39461, 20556, 80410, 59065, 214121, 74599, 50747, 25447,
    36331, 70539, 8598, 198573, 594, 181801, 231192, 171794, 52387, 240474, 70683, 231436, 8244,
    70474, 168363, 60137, 571, 136063, 8615, 211189, 25670, 198702, 796, 181885, 168788, 168806,
    181585, 219282, 108780, 150883, 93356, 144459, 22959, 109984, 110254, 192691, 48344, 39350,
    59477, 47320, 52468, 102409, 71045, 236931, 118621, 100400, 157558, 116782, 49526, 26348,
    218203, 145420, 1640, 240805, 168770, 137781, 9447, 21441, 93063, 181983, 151447, 122616,
    224054, 95255, 39672, 70916, 39846, 71217, 21253, 91339, 47346, 20847, 27742, 9017, 163476,
    76172, 144092, 274202, 302947, 10335, 135870, 54589, 123976, 103240, 212640, 34317, 131884,
    145678, 109961, 101687, 21105, 8976, 1593, 82856, 72413, 60528, 144319, 142520, 246214,
    259537, 204471, 86176, 254033, 158199, 291325, 271246, 51356, 54438, 186010, 146869, 47770,
    91565, 247998, 63092, 246371, 128427, 116986, 213572, 137949, 111436, 112175, 36968, 63777,
    104760, 236605, 119226, 37045, 40637, 205098, 13367, 111649, 206166, 79293, 204915, 206588,
    186080, 79466, 281602, 62721, 259672, 271907, 62819, 157015, 50138, 35286, 49599, 102861,
    61890, 83135, 167295, 77963, 144481, 138269, 110716, 213134, 266642, 217515, 23128, 94646,
    128263, 169007, 224342, 41252, 232120, 29062, 104684, 55812, 86337, 222428, 214412, 163853,
    136785, 136997, 296888, 191343, 245127, 117107, 277298, 2540, 29371, 186041, 199637, 251920,
    143815, 138941, 124393, 193479, 2704, 203586, 219694, 260420, 41754, 236799, 40707, 120740,
    111632, 26845, 63888, 81042, 37593, 131701, 294580, 75551, 97381, 158661, 147182, 23606, 5040,
    266687, 152495, 237552, 260529, 46426, 175400, 11498, 40972, 297715, 97518, 12657, 292563,
    96705, 155342, 222979, 245495, 22057, 283119, 81251, 139194, 241027, 158952, 223846, 219814,
    82131, 214713, 87670, 242377, 237990, 41995, 191594, 109111, 159348, 147767, 78396, 191689,
    298024, 289934, 147998, 309414, 84200, 291544, 125358, 15427, 279615, 309268, 267206, 269824,
    235396, 195182, 135916, 43718, 135618, 309138, 235486, 184328, 309424, 89517, 211595, 215622,
    127028, 121127, 227009, 255656, 153649, 127464, 223656, 150056, 99508, 196093, 288125, 127807,
    178534, 185500, 282455, 259234, 309440, 234687, 174689, 285165, 99932, 188901, 309252]
private theorem eq22 : m6 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, -3, -1) (0, 1, 1) c22
  = m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [51539, 20128, 38698, 25426, 20216, 144393, 236044, 32706, 35546, 94381, 94171, 85132, 36737,
    25580, 92309, 1511, 198806, 40204, 197099, 20456, 35652, 198577, 9316, 21372, 1525, 198818,
    199455, 120717, 63177, 62756, 80039, 51899, 135855, 190549, 75053, 110003, 91481, 248773,
    138515, 190710, 147438, 218728, 86812, 230366, 157899, 146007, 80856, 146843, 1885, 146193,
    237535, 96115, 91289, 278065, 82008, 53675, 41298, 112297, 30391, 86555, 117170, 62281, 51370,
    172622, 147666, 125170, 225311, 175985, 238005, 309306, 174440, 170841, 280042, 252024, 89454,
    95094, 138096, 294218, 31497, 68985, 210704, 234434, 298841]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -5, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 30 m23 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [36315, 25299, 25276, 27233, 8105, 25430, 35546, 51705, 211156, 144393, 184053, 236044, 277748,
    20456, 141228, 184932, 228197, 190548, 1511, 207703, 25565, 157530, 21372, 145404, 39539,
    9117, 217669, 79203, 47339, 198806, 168347, 29120, 146007, 257727, 146843, 29546, 222384,
    1885, 82008, 71995, 34120, 30391, 199663, 117170, 143163, 4954, 22784, 104870, 260787, 147666,
    309321, 258239, 280042, 89454, 95094, 259450, 234434, 91004]
private theorem eq24 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -7, -3) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [36315, 25276, 51539, 20216, 154532, 304, 211156, 70036, 184053, 277748, 154506, 85132, 190548,
    32907, 35652, 25565, 9934, 197099, 20456, 207703, 157530, 50892, 9322, 39539, 146007, 52359,
    47339, 46197, 145404, 59715, 198806, 1359, 128315, 91481, 9117, 100608, 192772, 151984,
    257727, 146843, 29546, 222384, 77240, 185103, 53675, 120717, 118732, 34120, 131649, 117170,
    143163, 101732, 87262, 55251, 261654, 104870, 260787, 147666, 209533, 309321, 309464, 294218,
    68985, 19545, 91004]
private theorem eq25 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -5, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [51539, 20128, 25276, 25299, 20216, 25430, 8105, 38698, 35511, 136948, 35546, 144393, 236044,
    25580, 20456, 20576, 100211, 85132, 108566, 1511, 21372, 33214, 197099, 91120, 47339, 145404,
    116784, 120625, 94381, 198818, 40204, 77730, 208347, 51899, 508, 25565, 217669, 79203, 1167,
    110003, 27576, 145631, 36493, 222636, 28915, 131353, 138515, 40411, 190710, 230366, 257727,
    222384, 1885, 82008, 268544, 118732, 12172, 30391, 72807, 62281, 197635, 63497, 260787,
    266460, 225311, 238005, 102470, 273905, 309464, 280042, 252016, 89454, 138096, 259450, 68989,
    91004]
private theorem eq26 : m22 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -7, -1) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat := [8085]
private theorem eq27 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-2, 1, -1) (0, 1, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [69887, 204280, 69900, 35105, 20216, 51569, 115786, 45681, 28494, 35533, 91120, 8271, 129778,
    48294, 45700, 95174, 51899, 51165, 49934, 189152, 33449, 59055, 51911, 33270, 25602, 49469,
    28433, 28402, 20556, 143016, 50747, 70456, 70539, 26311, 256045, 253912, 59669, 277759,
    217088, 212076, 171794, 84814, 8871, 8906, 719, 48344, 240074, 198419, 109910, 240468, 20692,
    93005, 9696, 168363, 60137, 796, 231976, 9447, 80258, 46183, 165490, 240487, 70177, 47320,
    103081, 9017, 59868, 75925, 228245, 110193, 70615, 94381, 93063, 198729, 288959, 231797,
    93356, 145602, 82856, 83005, 128985, 118621, 118672, 91197, 100400, 52411, 203262, 184093,
    110003, 82240, 183671, 27742, 168347, 168778, 29111, 1511, 198775, 49526, 21377, 38891, 52468,
    52720, 85452, 240177, 9090, 25644, 109984, 82944, 71217, 21261, 39554, 9121, 101687, 70940,
    59605, 1611, 22266, 206022, 229483, 21878, 2096, 77469, 3385, 110424, 248101, 157659, 30154,
    54589, 166698, 151579, 10779, 240252, 111340, 62067, 272392, 129930, 55859, 100670, 136997,
    229360, 102937, 119196, 3585, 131635, 2540, 229281, 62281, 122460, 103298, 147197, 219508,
    12604, 263154, 40972, 169449, 11508, 271907, 80795, 122203, 71586, 61778, 8976, 21433, 91203,
    32472, 35286, 266634, 175223, 1925, 100748, 100472, 60498, 173505, 261619, 144319, 204471,
    223911, 242018, 274219, 152047, 271246, 10434, 71418, 166221, 75358, 75379, 142903, 165522,
    301212, 61114, 232041, 77530, 281618, 152118, 30189, 169007, 247998, 27836, 166548, 212585,
    241623, 121493, 23294, 141515, 94660, 172407, 138913, 213572, 224563, 297702, 111436, 11409,
    112175, 158514, 158536, 100837, 86432, 54850, 180946, 296900, 103210, 117107, 41298, 277298,
    53825, 138648, 78055, 109546, 143815, 92601, 53868, 3843, 186059, 86555, 169421, 248749,
    63928, 175400, 12634, 40976, 259688, 83850, 175818, 104927, 87087, 245495, 12703, 105432,
    11564, 22202, 93551, 75174, 61890, 284618, 166626, 218658, 83127, 40411, 10836, 144092, 22981,
    191184, 157736, 198913, 100491, 81996, 29465, 190710, 218728, 171880, 217246, 239392, 21849,
    157899, 248251, 54359, 266286, 286389, 50946, 85854, 95533, 291325, 261642, 189219, 135337,
    207417, 3482, 244454, 47770, 22445, 179074, 188330, 55812, 71491, 296888, 194461, 277948,
    266661, 245127, 53778, 41294, 199246, 29822, 13872, 12210, 172573, 12392, 206166, 4266, 23596,
    285957, 191503, 12462, 281639, 240453, 152479, 266687, 111778, 237552, 281602, 197671, 157015,
    158828, 188517, 22057, 83421, 39966, 246214, 185074, 60562, 221650, 39991, 189052, 75219,
    259537, 11751, 40084, 61342, 27801, 40204, 91565, 237535, 48853, 35993, 80654, 199839, 132058,
    80667, 278130, 123663, 242177, 61693, 13953, 120574, 206588, 13496, 232496, 147182, 144549,
    108993, 104833, 152495, 168526, 27631, 172117, 151308, 22840, 139103, 85022, 283361, 103580,
    237283, 298487, 109019, 231544, 75610, 237309, 139194, 164097, 158952, 242319, 290777, 216486,
    109607, 219814, 193770, 125170, 169692, 82118, 82131, 225311, 208795, 238005, 168235, 269475,
    309306, 141827, 42009, 137417, 159172, 246425, 64561, 296090, 263876, 237208, 309473, 87857,
    232982, 286110, 191807, 132759, 290995, 27967, 273830, 24006, 309500, 132769, 309519, 209129,
    301283, 220152, 87927, 159867, 283673, 305370, 309529, 15363, 112739, 164505, 135512, 250302,
    229666, 200852, 213171, 181791, 160237, 229708, 272666, 170307, 197262, 217741, 242745,
    226119, 269640, 194867, 309536, 42863, 181272, 160462, 226224]
private theorem eq28c0 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [170460, 309560, 284914, 290431, 130915, 295640, 280954, 194004, 276522, 309571, 274933, 298200,
    295025, 309587, 264382, 148659, 187101, 241088, 293015, 66893, 142977, 302422, 38035, 254935,
    285547, 264450, 309604, 172995, 308185, 263498, 197825, 285561, 177274, 160578, 261104,
    309631, 276916, 292161, 84437, 213747, 38065, 135618, 161043, 309138, 288363, 89089, 283023,
    309633, 243001, 174440, 226693, 183901, 134052, 195417, 164821, 236854, 57038, 185375, 308865,
    166031, 252016, 174493, 16665, 247186, 270126, 16727, 121053, 284500, 57187, 182874, 247203,
    309655, 308292, 229074, 309679, 226889, 57401, 262570, 303668, 44485, 309683, 187809, 68263,
    270365, 309002, 262635, 288044, 227168, 36067, 129249, 141013, 260303, 202055, 106614, 127297,
    202344, 303380, 165071, 308406, 289650, 18025, 161987, 162019, 98988, 223342, 31438, 79544,
    162064, 309710, 304422, 213274, 18194, 38430, 298258, 309725, 181368, 74223, 162208, 128822,
    305034, 248473, 259291, 202498, 95114, 309740, 295496, 247546, 180750, 243640, 295693, 180901,
    292473, 173400, 309747, 68989, 309760, 19048, 69315, 309776, 275864, 123539, 167920, 45259,
    309795, 25004, 135082, 69401, 115538, 118043, 202975, 174648, 286216, 19466, 301532, 251677,
    309241, 309815, 309065, 309838, 263073, 251785]
private theorem eq28c450 : m28c0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1,
  1) c28c450 = m28 := by decide +kernel
private theorem eq28 : m0 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-2, -1, 1) (0, 1, 1)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat := [8085]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, -1, 3) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [51539, 25299, 27252, 49820, 35558, 69940, 25353, 8114, 69962, 25426, 192669, 70018, 207118,
    35120, 58984, 31885, 74611, 219207, 8217, 231895, 108566, 136948, 25580, 25771, 211189, 406,
    214121, 20520, 236044, 74599, 70211, 70148, 144393, 31743, 20509, 224054, 118946, 59065,
    150883, 231934, 39350, 163148, 154011, 123608, 70474, 35511, 555, 181885, 192691, 95981,
    135298, 59485, 60295, 216267, 75865, 85482, 110270, 70850, 75885, 70888, 70683, 123885,
    231436, 82980, 110254, 28915, 9466, 21224, 151137, 39695, 35901, 222636, 36737, 168735,
    236931, 154332, 110287, 151052, 29419, 109961, 70660, 1297, 1640, 9572, 71763, 181983, 165722,
    103240, 212640, 248710, 62683, 150815, 76083, 198654, 21372, 1274, 22959, 145420, 145456,
    234911, 116784, 27576, 151083, 61163, 61859, 138378, 124179, 4771, 102861, 265277, 40418,
    198818, 91266, 302947, 129705, 254033, 80856, 22326, 261080, 146869, 154942, 96147, 29641,
    189338, 96378, 197099, 60668, 268544, 11967, 80893, 118736, 199566, 266089, 79973, 104760,
    34317, 11498, 151743, 77730, 198625, 9247, 1167, 84878, 47346, 145453, 240805, 1679, 1593,
    154810, 145631, 206706, 207362, 214257, 163476, 10290, 76172, 87199, 131257, 138515, 41174,
    274202, 240139, 213652, 297681, 240218, 26575, 239422, 138269, 146107, 110716, 181692, 129845,
    213134, 2449, 251898, 80633, 271509, 34058, 41252, 45899, 29062, 173971, 104684, 268082,
    232369, 143620, 112145, 112220, 13209, 184561, 29371, 216357, 54977, 251920, 12120, 12134,
    172539, 117170, 138941, 2686, 246276, 143095, 32546, 147661, 169430, 173530, 266460, 97558,
    292563, 300543, 158940, 132215, 254125, 194471, 237324, 274307, 175985, 179361, 87777, 169755,
    257811, 102470, 242428, 174082, 258842, 42436, 65533, 266900, 256133, 198153, 200557, 273905,
    24216, 15427, 308689, 309845, 66219, 267030, 250450, 209462, 135916, 246867, 280042, 235486,
    197532, 309860, 184328, 210002, 244259, 201971, 243263, 264768, 49222, 295962, 303273, 255656,
    24792, 90369, 262724, 134879, 287449, 68896, 259234, 309442, 304918, 74331, 309883, 174689,
    180184, 309252]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, -3, 1) (0, 1, 1) c30
  = m30 := by decide +kernel
private noncomputable def c31 : List Nat :=
  [115845, 78, 80363, 198450, 39192, 35586, 20539, 141204, 8537, 70126, 70101, 31772, 306320, 324,
    75904, 241882, 27335, 229183, 118151, 59305, 36496, 59093, 59655, 52791, 110356, 92398,
    247956, 228232, 818, 100288, 9919, 166748, 37045, 1124, 47292, 21134, 31712, 156822, 218960,
    242156, 232155, 71196, 60104, 59996, 154779, 79203, 116310, 93046, 49557, 8943, 203347, 59590,
    28580, 143760, 155106, 189884, 242097, 230366, 1786, 157763, 85743, 229495, 10457, 206514,
    40186, 123424, 199490, 208497, 244002, 298638, 172622, 197611, 175750, 80039, 208345, 208706,
    205159, 309899, 309919, 267047, 88556, 309920, 266164, 16799, 309942, 149712, 217859, 180568,
    251745]
private theorem eq31 : m30 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -5, 3) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [25293, 8105, 74542, 25263, 8149, 74570, 115845, 32254, 80410, 115937, 36331, 198577, 818,
    76709, 198573, 229183, 231192, 25670, 100288, 31712, 1313, 20847, 36651, 36493, 120625, 38943,
    72413, 128427, 29719, 116986, 232155, 37045, 217669, 79203, 9955, 52888, 218203, 59590,
    131353, 197047, 85743, 186010, 110793, 217515, 91289, 199490, 304478, 23401, 116573, 97107,
    112297, 12172, 146552, 208345, 87355, 87670, 5243, 88546, 67529, 309464, 95036, 210397,
    217859, 259450, 229065, 243570]
private theorem eq32 : m30 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -7, 1) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [25293, 25263, 20120, 8149, 115845, 78, 32254, 198450, 74570, 32706, 80410, 70038, 31772, 35586,
    76709, 324, 59305, 85461, 9784, 27335, 231192, 9919, 20609, 1124, 51356, 128427, 37045, 62756,
    137285, 146552, 79203, 93046, 144459, 46197, 52937, 59590, 28580, 110224, 38943, 77418,
    230366, 173847, 217515, 91289, 23195, 120717, 234957, 136785, 137949, 23401, 36968, 182049,
    41356, 203641, 80039, 87670, 5243, 256749, 15577, 170841, 31497, 243578, 282445, 25058,
    171604, 263056, 251745]
private theorem eq33 : m30 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -5, 1) (0, 1, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 30 m33 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [25293, 74542, 49434, 51632, 80363, 166045, 115845, 70126, 70038, 76709, 70423, 36496, 52061,
    70101, 192628, 818, 59093, 223816, 85461, 37047, 75904, 71196, 47284, 31712, 39846, 36651,
    60393, 38943, 100288, 60813, 218962, 41356, 12172, 232155, 212491, 92398, 217669, 79203,
    116318, 9955, 46197, 70916, 203347, 36493, 156822, 28580, 143760, 72413, 1996, 144070, 197078,
    197047, 53230, 38956, 157763, 85743, 63044, 229495, 123897, 206514, 91289, 86314, 199490,
    23362, 304478, 189234, 111482, 208497, 158092, 83695, 228993, 139363, 88556, 137609, 309920,
    67529, 287924, 309942, 216770, 171297, 99013, 217859, 229065, 180568]
private theorem eq34 : m30 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -7, 3) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [51539, 20120, 27252, 198450, 69940, 8114, 78, 94362, 8217, 35120, 58984, 324, 219207, 31875,
    8537, 32706, 25658, 211189, 39192, 74611, 141204, 109822, 404, 214121, 28507, 25580, 8387,
    20539, 36545, 70211, 31772, 109927, 228161, 59305, 231934, 39350, 150883, 248628, 171833,
    70474, 157515, 20609, 20687, 36496, 190549, 183650, 20765, 135298, 271056, 92398, 9784,
    168133, 70850, 29137, 247956, 91489, 231436, 253252, 59093, 118946, 52791, 9316, 21372, 93046,
    59575, 243863, 9572, 59065, 154332, 1124, 39801, 2658, 248710, 260528, 154779, 198650, 109961,
    1525, 35901, 1593, 145947, 46249, 10352, 213652, 130551, 174881, 112220, 30327, 62178, 55923,
    208288, 131860, 86608, 249425, 72217, 49051, 172622, 9247, 46197, 8943, 213633, 1297, 234911,
    100418, 91481, 28588, 80828, 143760, 96354, 154085, 224430, 251898, 241350, 87204, 124635,
    63742, 120717, 11907, 86380, 222428, 23416, 266089, 41356, 63177, 12120, 2686, 83820, 147209,
    137285, 263476, 224957, 151743, 37732, 35628, 21134, 1640, 240805, 145631, 25869, 156452,
    50174, 236111, 163476, 21706, 3171, 131384, 91266, 1762, 40026, 197085, 155185, 229495, 47757,
    136089, 138269, 206514, 206780, 131324, 173847, 207405, 2418, 154942, 100512, 41252, 240232,
    29062, 123424, 107768, 11982, 234957, 62105, 112145, 86403, 96412, 157968, 289040, 11451,
    119879, 184569, 53846, 41330, 246284, 146435, 97520, 266452, 97558, 249836, 80039, 252544,
    158864, 300543, 23767, 205159, 159026, 64390, 64473, 167414, 5243, 308543, 142394, 309967,
    186514, 42436, 65533, 266900, 309980, 148274, 304997, 233134, 292002, 164524, 309845, 298082,
    309994, 269730, 153204, 297123, 256186, 277795, 309920, 308254, 238706, 290031, 89202, 126726,
    266164, 134092, 16799, 310002, 238825, 201971, 255422, 259252, 167810, 299536, 270662, 31497,
    282445, 19521, 25058, 25079, 247809, 190460, 309252]
private theorem eq35 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, -1, 1) (0, 1, 1) c35
  = m35 := by decide +kernel
private noncomputable def c36 : List Nat :=
  [36314, 94133, 81897, 25271, 20186, 32254, 82233, 70134, 118151, 75904, 549, 168687, 240927,
    293024, 36467, 95699, 49539, 51930, 223963, 192689, 47970, 228219, 8430, 70175, 108568, 28520,
    211137, 93426, 31682, 70126, 20509, 21200, 47425, 95266, 204143, 192630, 247, 76083, 192758,
    45798, 60020, 39672, 45922, 52851, 198686, 145453, 52441, 110208, 9466, 212125, 46044, 197099,
    112203, 244012, 208523, 277354, 154116, 271574, 67534, 215393, 287914, 231644, 309860, 255581,
    18439, 90881, 99832]
private theorem eq36 : m35 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -1, 3) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [25293, 25255, 35558, 49820, 69962, 25353, 32254, 25426, 80410, 231895, 144393, 31743, 25771,
    304, 35586, 192630, 20520, 25994, 224054, 36467, 136948, 95981, 75865, 110270, 236931, 48544,
    96252, 216267, 38943, 70018, 37045, 20509, 70888, 70660, 1167, 52937, 59590, 181983, 60954,
    207118, 58945, 39672, 100720, 198625, 151137, 70683, 145453, 151083, 213077, 9466, 248773,
    124179, 71763, 198818, 96115, 197099, 93616, 118736, 23401, 100817, 36968, 244012, 29371,
    117139, 12134, 173530, 156801, 64081, 237324, 274307, 87670, 257811, 15427, 66219, 308760,
    250500, 24792, 309028, 74331, 309078, 174689]
private theorem eq37 : m35 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -3, 1) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [36314, 81897, 25255, 32319, 32254, 20186, 25771, 70134, 31743, 223963, 304, 549, 247, 20520,
    36467, 293024, 192630, 236931, 228217, 49539, 95699, 96252, 216267, 20509, 49506, 120367,
    205879, 47425, 52851, 52937, 95266, 204143, 110208, 60954, 231478, 12234, 75865, 45798, 60020,
    39672, 121694, 47292, 168280, 1331, 151083, 144464, 85776, 240431, 30065, 212125, 29042,
    197099, 30243, 23401, 244012, 97476, 12589, 138784, 151746, 271574, 250723, 262260, 184750,
    18439, 309028, 18716, 309078]
private theorem eq38 : m35 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -1, 1) (0, 1, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 30 m38 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [94133, 25271, 20186, 49820, 35558, 25353, 192669, 35586, 25426, 70126, 29102, 82233, 35905,
    31743, 108568, 25771, 70175, 20520, 75904, 135855, 549, 240927, 70018, 75865, 36467, 118151,
    224054, 33467, 31682, 20509, 192689, 95699, 85482, 207118, 27335, 224136, 20472, 144393,
    154011, 49506, 110356, 48544, 29427, 1274, 47292, 49557, 52851, 59590, 145453, 156822, 198657,
    136589, 168735, 100288, 124179, 26440, 181981, 218960, 138603, 244002, 192630, 71196, 60104,
    100720, 45922, 116310, 151137, 1167, 39695, 1455, 27576, 151083, 9466, 206706, 91532, 143053,
    269239, 138473, 165722, 189884, 242097, 198818, 80856, 297681, 157763, 212125, 241921, 34058,
    197099, 60668, 199490, 112203, 167210, 163737, 132180, 208706, 237324, 274307, 14293, 102470,
    174082, 200557, 24216, 15427, 88556, 126536, 309942, 309860, 302667, 149712, 255581, 24792,
    101348, 259234, 309442, 174689]
private theorem eq39 : m35 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -3, 3) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [25299, 74542, 49434, 25353, 49820, 25426, 115845, 80363, 192669, 207118, 58984, 51632, 136948,
    35120, 148, 118934, 35586, 324, 31885, 25580, 214121, 70101, 236044, 82794, 144393, 8333,
    75904, 70211, 141204, 27335, 25534, 192628, 198481, 70126, 224054, 102572, 29102, 20472,
    59093, 211197, 59065, 20539, 8244, 212491, 150815, 36496, 154011, 20661, 118151, 25771, 49798,
    223816, 163148, 219207, 123608, 151224, 9388, 71117, 224217, 203347, 818, 241882, 212504,
    136589, 100288, 192689, 92398, 47292, 33979, 85482, 110287, 1124, 31712, 1167, 1455, 144435,
    39634, 33998, 154332, 59996, 110356, 1274, 9955, 39695, 47346, 21695, 52496, 1640, 85568,
    222636, 110254, 154617, 168735, 157763, 60104, 192758, 35628, 49557, 145420, 240805, 28580,
    231436, 36737, 165722, 302947, 297681, 96378, 138603, 103240, 232155, 71196, 109961, 198625,
    116318, 21372, 151141, 1525, 46197, 1297, 45950, 116784, 27576, 207310, 145453, 52655, 9153,
    35668, 61163, 46279, 214257, 76172, 21710, 60813, 155106, 131257, 40418, 218960, 91266,
    129705, 1786, 80856, 249403, 206514, 181692, 180436, 171918, 53113, 222420, 26764, 11982,
    23389, 23416, 199566, 129431, 291656, 112203, 13193, 13209, 79973, 41666, 208523, 41356,
    54991, 169081, 208288, 152364, 163737, 76083, 154779, 45799, 198654, 22158, 116076, 21398,
    118245, 1679, 36651, 39799, 198657, 104216, 253521, 168151, 206706, 124179, 94205, 138473,
    10290, 175240, 3171, 137227, 138515, 189884, 3195, 60913, 246032, 242097, 198818, 192751,
    224426, 118577, 85743, 118321, 221678, 241783, 240424, 85838, 229495, 146107, 71393, 123897,
    206780, 131324, 2372, 173847, 213134, 276714, 61495, 146153, 80633, 154942, 310023, 11251,
    45899, 245430, 197099, 60668, 154391, 104684, 268544, 172371, 199490, 172396, 96994, 107768,
    143620, 118736, 112145, 96412, 158240, 111482, 12060, 167210, 240151, 208497, 244002, 167304,
    63774, 29371, 216357, 93478, 228987, 117139, 123192, 138941, 2686, 228993, 237672, 141630,
    21970, 72199, 232469, 280441, 117320, 138779, 229446, 211393, 107718, 143103, 124806, 147209,
    11498, 298638, 97558, 175750, 30718, 300242, 132215, 208706, 129644, 205159, 73142, 137404,
    179361, 167414, 308542, 102470, 310036, 159255, 132352, 290826, 269504, 174082, 283607,
    274048, 303591, 309899, 24216, 15427, 309919, 267047, 122247, 88556, 6230, 113287, 310062,
    308827, 277795, 309920, 308835, 292230, 310069, 167616, 287924, 188699, 197532, 309942,
    300361, 258297, 309860, 7374, 304785, 216770, 90369, 189654, 217859, 58316, 180568, 106857,
    282360, 58515, 165265, 79036, 310092, 38639, 294868, 196150]
private theorem eq40 : m28 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-4, -3, 3) (0, 1, 1) c40
  = m40 := by decide +kernel
private noncomputable def c41 : List Nat := [8085]
private theorem eq41 : m40 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -5, 7) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [25271, 27252, 165440, 35558, 70018, 70038, 69962, 406, 35511, 74611, 231895, 184426, 31743,
    74599, 52061, 118946, 8219, 49445, 8114, 306320, 39350, 37047, 70148, 92806, 50922, 53586,
    104760, 12172, 9943, 217669, 157558, 27395, 39846, 145456, 27586, 36493, 181885, 110270,
    236931, 47646, 269239, 240218, 95219, 71321, 129845, 2449, 108845, 268082, 131603, 189234,
    33828, 13282, 117359, 105366, 300543, 137371, 158940, 194471, 42436, 267030, 209462, 140268,
    238459, 277398, 210002, 19009, 221365]
private theorem eq42 : m40 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -7, 5) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43 : List Nat :=
  [51539, 228145, 25271, 27252, 94133, 8217, 20186, 198450, 35558, 74599, 406, 231934, 78, 70018,
    70175, 118946, 31743, 20949, 35511, 39350, 247956, 166748, 211137, 31682, 92806, 25685, 28507,
    306320, 52791, 48456, 1593, 269239, 71321, 129845, 2418, 96147, 41252, 230472, 242156, 104760,
    248710, 105366, 300543, 42436, 209462]
private theorem eq43 : m40 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -5, 5) (0, 1, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 30 m43 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat := [8085]
private theorem eq44 : m40 ||| fastAccum 7395 maskTab 15 pool (1, 2, 4) (-8, -7, 7) (0, 1, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 30 m44 maskTab R03.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,3,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,1,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,3,1) (0,1,1) R03.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,1,3) (0,1,1) R03.union m1 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done1 : Certified 17 29 dirs17 dirs29 (1,2,4) (-2,1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done5
private theorem done8 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-1,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-3,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-1,-3) (0,1,1) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-3,-1) (0,1,1) R03.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,-1,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-5,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-7,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-5,-7) (0,1,1) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-7,-5) (0,1,1) R03.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,-3,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-1,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-3,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-1,-7) (0,1,1) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-3,-5) (0,1,1) R03.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,-1,-3) (0,1,1) R03.union m6 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done23 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-5,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-7,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-5,-3) (0,1,1) R03.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-7,-1) (0,1,1) R03.union m22 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done22 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,-3,-1) (0,1,1) R03.union m6 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done24
    done25 done26
private theorem done6 : Certified 17 29 dirs17 dirs29 (1,2,4) (-2,-1,-1) (0,1,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq6 done7 done12
    done17 done22
private theorem done27 : Certified 17 29 dirs17 dirs29 (1,2,4) (-2,1,-1) (0,1,1) R03.union m0 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done29 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,-1,3) (0,1,1) R03.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done31 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-5,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-7,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-5,1) (0,1,1) R03.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-7,3) (0,1,1) R03.union m30 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done30 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,-3,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq30 done31 done32
    done33 done34
private theorem done36 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-1,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-3,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done38 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-1,1) (0,1,1) R03.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-3,3) (0,1,1) R03.union m35 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done35 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,-1,1) (0,1,1) R03.union m28 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq35 done36 done37
    done38 done39
private theorem done41 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-5,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-7,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done43 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-5,5) (0,1,1) R03.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 29 dirs17 dirs29 (1,2,4) (-8,-7,7) (0,1,1) R03.union m40 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq44
    sp44
private theorem done40 : Certified 17 29 dirs17 dirs29 (1,2,4) (-4,-3,3) (0,1,1) R03.union m28 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq40 done41 done42
    done43 done44
private theorem done28 : Certified 17 29 dirs17 dirs29 (1,2,4) (-2,-1,1) (0,1,1) R03.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done35 done40
private theorem done0 : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done6 done27
    done28

theorem complete : Certified 17 29 dirs17 dirs29 (1,2,4) (-1,0,0) (0,1,1) R03.union 0 :=
  done0

end Sun273568.Quad.Geo3.R03.NegX
