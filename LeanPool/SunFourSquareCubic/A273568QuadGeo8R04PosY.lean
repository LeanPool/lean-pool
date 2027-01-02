/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R04Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R04.PosY
/-- Packed bitset 0 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask0 : Nat := sunMask% [
  "f803f0ffffff890ff80806f6fffffffff2f20806f4888aff88f2f0081ff20f12f08f8ef8ffffff1902f00f",
  "02f00af2f0fffffffc42f00802f00c0ff01917ffffffff180ef0ff0ff2f666f6ffffffa662fa2aa6f2ffff",
  "fff6f2f22222f62222f2ffffff2222f26222f2fffffff226f23232f26f66f62af2ff2f22f2fa22f66666f6",
  "f622f22a26f2ffffff232afb2f2ff2ff80f2ffffffbfe2fa0f84f2fffffffff2f24ff5f6ff82f2ffffff0f",
  "80f24ff4f68f8cfa0f85f21f82f20f80f21f99f32f80f2ff80f20f80f2ffffff1f97ffffffff8fc8f25fc4",
  "fef23af2ffffffaf3afb6f3ef2fffffff6faf2g12/227af222faf3223af6fffefa667ef6fa3af26f3afa2a",
  "faf222faf2fa3af222faf3373bf72a3ef2ffffffa23ff23f3af6f00ff0ffffff9013f85c46f6fffffffefa",
  "fa3222f75002fa10c2f41112f25466f59f8ef812fff01002f01f12f0babafaf112f0f913f31502f41f0af0",
  "1117f5ffffff100af01f02f3g12/9115f9999dg13/3ddd5f5b137f191f5ff999dfb9115f19f9dfb9b15f19",
  "11df19f35f9dd55f5b115f1fb37f39115f5f55df19317f5fffffff3ffffbf9dfbf88af8ffffff888aff888",
  "efafffffffefafaaaeafe889affaaeafaf88efaffffff8ffefb8fcef8988ef88f8ef88fdaffaaaafaf98af",
  "998fafc8c9af9898ef8ffffff88aff88f8afaf915ffffffff9f15f99b1g14/79915f59917f19955f1bbbff",
  "f9915f19f9ff99b35f3f93df19f15f1ff15f1fb15f5f91df19915f3ffffff999df9ffffffbb3ff39f55f3f",
  "599ffffffffb191ff1995fffffffff7fbffffffffd993ff1fd3ff1191ff1195ff9fbfff1795ff119fff1f9",
  "1ff1f91fffffffff991ff3f91ff15f1g14/11f9ff1fb1fff888f8fffffff000faa8acfag12/1111f50002f",
  "00040f08000f20402f08ffcf80604f0f000f00f00f02810f02000f0f800f44f44f44400f0g12/af2afa8f8",
  "afbf008ffffffff8000fa2a26f3fffffff6f2fa0080f46002f00445f40000f20000f08f8cf88204f098a9f",
  "88f88fa3b33f3311ff1f919f1a222f62500ff8004f0ffffff0008fffffffff22af2ffffffa62afa4804f6g",
  "12/0200f4400ff02860f08888fa0004f08f8ff8f204f09000f00f00f02a12f120f4f0fc46f40000f01600f",
  "20504f0ffffff1008f40f44f2f1f5f1ffffff99fdf988fff2fffffffff6f211f5f500f6f004f4f000f4f20",
  "0fff1affcfaffffff10f4f02ff6f288fef820f4f4f8f4f044f4f4a4f5ff00f4f0ffffff00fdf08ffcfag12",
  "/aaaffaaaaffafffffffefffaffffffeeeffeaaefffaaaffaaaaffbaffffaaaaffabaaffaafaffaeafffaa",
  "aaffafaaffaaaaffaafaffaaaaffaffffffaaaffaaffffafff4fcffffffa622fa0c04fafffffff6f2fe262",
  "ffe2f2ffa0442f8ffffff5511ff8f8cf8f64cfc1531fb8f88f80e18f82401f8fc00f80540ff040ffc0404f",
  "8ffffff0409f8ff3afbf20ff0ffffff9800f84cd4f6fffffff6f2f2f111f54002f00040f00040ff0000f0f",
  "f8cfc0205f01000f0ffffff0811f07111f5f800ff0000f0f515f10004f0g12/2f22f2f290f2ffffff9210f",
  "80a14f2g12/13f1f573fff38ad8fcffffff0210f0df9dfb8afcf8f21fff0f90f00a10f2fffffffa32f2821",
  "0f04f14f00214f0ffffff023af00f10f3g145/800f0ffffffc000f8c88cfafffffff6f3f27f73f7ffffff4",
  "4f4f4cccffef00ff0fffffff204f25142f14f02f45c10f86222f2f800ff4280f84600f04004f0ffffffc98",
  "8f84f80f2f000f1ffffff8800f98a04f3fffffff6f2f30000f58022f1ffffff4464f71044f1afaefbfffff",
  "f3048f1ffffff2830f12001f1f900f10110f5f401f15f15f5ffffff0008f10f00f3g12/8020f80ff6f2fff",
  "ffff6f2f299b9fd0823f0f260f288a8faa223f2cfacf82a66f2322fff2f30f0c8f1f02020f8f824f40122f",
  "00421f40034f1ffffffa22ff20f20f2ff13f1ffffffcf22f84f06f2fffffffff2f24f02f4cf0bf04f52f0f",
  "f42fa6f02f0df9ff94ff6f05f0g15/6f12f2ff13f54f12f0ef22f04f06f0ffffff4f0af14f0af2f644ffff",
  "ffffd444fc4c44f6g12/7777f74466f544f4fff454f64444f4ffffff4644f65664f44f44f44c54f46444f4",
  "fc4cf4444ff44444f65644f4ffffff464cf64f4cfeg13/222fafabefafffffff6f2f2f222f6ff22f2f262f",
  "2f622f2f222ffffbffbf2affaff36f3fffffffb33f3f22ff6fa26f2f22ff2f62ffff226f2fffffff22af3f",
  "f22f2f445f4ffffffa800f8a804f6fffffff6f2f2f000f4f003f2a040f0a004f2a000f0af8cf8a604f0b00",
  "1f0af12f0b9f1f1a223fff800f0a100f0a420f0a204f0ffffffa22ff3af00f2f018f1ffffff9f11f98816f",
  "3fffffffefafbff11f5f812f3c454ffcc98fb8210f18fdcf99314f19111f1ffffffc812f5fffffff810f1a",
  "272f38412f1889cf9ffffff8a98f9cf16f3f898ffffffffa818ff081cfffffffffeffff091aff4a1aff28f",
  "8ff1b1ffff838ff9f9cff0bfcff1818ffffffff8898fffafafff919ffaa3fff2e3aff0f1effffffff1818f",
  "f0f18fff202f1ffffffa20ff82a26f2fffffff6f2fa2602f4aa8af82262f32342ff66f6ffaf8ef82206f03",
  "20aff2f02f02f12f42202f0fa02f82f92f8fffffff306f0ffffff664ef4aff6fff640f0ffffffea20f84a8",
  "ff2fffffff7f3fbca8ffd5a02f0eaf8f85391ff4200f4cf8dfc4214f07222f25f18f15ff1f16202f0fe22f",
  "2ca98ff6644f44204f0ffffff4208f04f00f2ff11f1ffffffaf00ffcf54f6fffffffff2f2ffffff1f02f05",
  "f55fffff1f34f04f28f8cff0f44f01f00f80f90f04f18f02f00f0ff00ffaffefaffffff1f04f1ffffff0f2",
  "cf0ff2aff"]

/-- Packed bitset 1 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask1 : Nat := sunMask% [
  "f802f0ffffff880ff80806f2fffffffef2f20802f4888aff08f2f0080ff20f02f08f8ef8ffffff1802f00f",
  "02f008f2f0fffffff802f00802f00c0ff01917ffffffff080af0ff0ff2f666f6ffffffa222fa2a26f2ffff",
  "fff6f2f22222f62222f2ffffff2222f22222f2fffffff226f23222f26f66f62af2ff2f22f2fa22f26666f6",
  "f622f22226f2ffffff222af22f2ff2ff80f2ffffffafa2fa0f84f2fffffffff2f24ff4f6ff82f2ffffff0f",
  "80f24ff4f68f8cfa0f84f21f80f20f80f21f91f32f80f2ff80f20f80f2ffffff1f95ffffffff0f88f24fc4",
  "f6f23af2ffffffaf3afa2a3ef2fffffff6faf2g12/227af222faf2223af2afbefa667ef6323af22f3af22a",
  "faf222faf2fa3af222faf2373bf3223ef2ffffff223ff22f3af2f00ff0ffffff9002f85c46f6fffffffefa",
  "fa3222f61002f01042f01002f25446f49f8ef812fff01002f01f02f0babafa3002f0f913f11002f01f02f0",
  "1117f1ffffff100af01f02f2g12/9115f9999dfbfffffff7f7f3d555f59117f191f5ff999dfb9115f19f9d",
  "f99315f19115f19f15f1dd55f5b115f1fb37f39115f19515f19115f1ffffffb3ffff9f9dfbf88af8ffffff",
  "888aff888efafffffffefafaaaaafe888affaaeafaf88afaffffff8ffef88a8ef8988af88f8af88f9affaa",
  "aafaf88af888faf88c8af8888ef8ffffff888ff88f8afaf915ffffffff9915f9991g12/7f39915f59917f1",
  "9955f1bbbffb9915f19f9df99b15f19915f19f15f19915f1b915f1f915f19915f1ffffff999df9ffffffbb",
  "3ff39f15f3f191ffffffff9191ff1995fffffffff7f3ffffffff1193ff1fd1ff1191ff1191ff9f9dff1395",
  "ff119fff1f91ff1f91fffffffff991ff1f91ff15f1g14/11f9ff1f91fff888f8fffffff000f8888cfag12/",
  "1111f50002f00040f00000f20000f08ffcf80204f0f000f00f00f00810f02000f0f800f04f44f40400f0g1",
  "2/2f2af28f88faf000ffffffff8000f82a26f2fffffff6f2f20000f40002f00040f00000f20000f08f8cf8",
  "0204f09888f88f88f83b33f3311ff1f911f12222f20400ff0004f0ffffff0008fffffffff222f2ffffffa2",
  "22fa0804f2g12/0000f4000ff00040f08888fa0000f08f8ff8f204f01000f00f00f00810f020f0f0fc44f4",
  "0000f00400f00004f0ffffff0008f00f00f2f1f5f1ffffff91f5f908fff2fffffff6f6f211f5f500f6f000",
  "f4f000f4f200fff08ffcf8ffffff10f4f02ff6f288fcf820f4f0f8f4f044f4f404f4ff00f4f0ffffff00fc",
  "f08ffcfag12/aaaffaaaaffafffffffefffaffffffeeeffeaaefffaaaffaaaaffaaffffaaaaffabaaffaaf",
  "affaaabffaaaaffafaaffaaaaffaaeaffaaaaffaffffffaaaffaafaffafff4fcffffffa622fa0c04faffff",
  "fff6f2fa262ffe262ffa0440f8ffffff1511ff8f8cf8f644fc1511f98f88f80c10f82400f8fc00f80400ff",
  "040ff80404f8ffffff0408f8ff22faf00ff0ffffff8000f84c44f6fffffff6f2f2f111f50002f00040f000",
  "00ff0000f0ff8cf80204f01000f0ffffff0810f03111f1f800ff0000f0f511f10004f0g12/2f22f2f210f0",
  "ffffff8210f80a14f2g12/13f1f533fff38ad8f8ffffff0210f09f9df98afcf8f21fff0f10f00a10f0ffff",
  "fffa32f20210f00f10f00214f0ffffff0218f00f10f2g145/000f0ffffffc000f8c88cfafffffff6f2f273",
  "33f7ffffff44f4f4cccffef00ff0fffffff204f05000f04f00f04810f06222f2f800ff4000f04400f04004",
  "f0ffffffc888f84f00f2f000f1ffffff8000f90804f3fffffff6f2f30000f50002f1ffffff4444f70000f1",
  "afaefbffffff1000f1ffffff0810f12000f1f800f10000f1f400f11f15f1ffffff0008f10f00f3g12/8020",
  "f80ff4f2fffffff6f2f299b9fd0022f0f060f088a8fa2222f28facf82226f2322fff0f20f008f0f02020f0",
  "f820f00020f00420f00024f0ffffff222ff20f20f2ff13f1ffffffcf02f84f06f2fffffffff2f24f02f44f",
  "02f04f42f0ff02f24f02f0df9ff94ff6f05f0g15/6f02f0ff13f14f02f04f02f04f06f0ffffff4f0af04f0",
  "2f2f444ffffffffc444fc4c44f6g12/7777f74446f444f4fff444f64444f4ffffff4644f45444f44f44f44",
  "c54f46444f4fc44f4444ff44444f44444f4ffffff444cf44f44f6g13/222fafaaefafffffff6f2f2f222f6",
  "ff22f2f262f2f222f2f222ffffbffbf22ff2ff22f2fffffffb33f3f22ff2fa22f2f22ff2f62ffff226f2ff",
  "fffff22af2ff22f2f444f4ffffffa000f8a804f2fffffff6f2f2a000f4a002f0a040f0a000f2a000f0af8c",
  "f8a204f0b000f0af00f0b9f1f1a222fff800f0a000f0a400f0a004f0ffffffa22ff2af00f2f010f1ffffff",
  "9f11f98814f3fffffffefafbff10f5f012f1c454ff8898fb8010f18f9cf98214f19111f1ffffff8810f1ff",
  "fffff810f1a232f38410f1889cf9ffffff8898f98f10f3f818ffffffff8818ff081cfffffffffeffff0818",
  "ff081aff08f8ff191ffff818ff8f9cff0afcff1818ffffffff8898fffafafff919ff2a3fff2e3aff0f1cff",
  "ffffff0818ff0f18fff202f0ffffffa20ff82a06f2fffffff6f2f22202f4aa8af82262f22202ff66f6ffaf",
  "8ef82206f03202ff2f02f02f12f02202f0fa02f02f02f0fffffff206f0ffffff664ef42ff2fff200f0ffff",
  "ffc200f84a0ff2fffffff7f3f3ca8ffc4202f0caf8f85311ff4200f0cf8cf84204f07222f24f00f05bf1f1",
  "6200f0fa22f2ca88ff4644f44204f0ffffff4208f04f00f2ff11f1ffffff8f00ff4f44f6fffffffff2f2ff",
  "ffff0f02f05f55fffff1f30f00f08f8cff0f04f01f00f00f00f00f10f02f00f0ff00ffaffafaffffff0f04",
  "f0ffffff0f08f0ff22ff"]

/-- Packed bitset 2 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask2 : Nat := sunMask% [
  "f803f0ffffff890ff80806f6fffffffff2f20806f4888aff08f2f0081ff20f12f08f8ef8ffffff1902f00f",
  "02f00af2f0fffffffc42f00802f00c0ff01917ffffffff180ef0ff0ff2f666f6ffffffa662fa2a26f2ffff",
  "fff6f2f22222f62222f2ffffff2222f26222f2fffffff226f23232f26f66f62af2ff2f22f2fa22f66666f6",
  "f622f22226f2ffffff232afb2f2ff2ff80f2ffffffbfe2fa0f84f2fffffffff2f24ff5f6ff82f2ffffff0f",
  "80f24ff4f68f8cfa0f85f21f82f20f80f21f99f32f80f2ff80f20f80f2ffffff1f97ffffffff0fc8f25fc4",
  "fef23af2ffffffaf3afb6f3ef2fffffff6faf2g12/227af222faf3223af6fffefa667ef6f23af26f3afa2a",
  "faf222faf2fa3af222faf3373bf7223ef2ffffff223ff23f3af6f00ff0ffffff9013f85c46f6fffffffefa",
  "fa3222f75002fa10c2f41112f25466f59f8ef812fff01002f01f12f0babafaf112f0f913f31502f41f0af0",
  "1117f5ffffff100af01f02f3g12/9115f9999dg13/3d555f5b137f191f5ff999dfb9115f19f9dfb9315f19",
  "11df19f35f9dd55f5b115f1fb37f39115f5f55df19317f5fffffff3ffffbf9dfbf88af8ffffff888aff888",
  "efafffffffefafaaaeafe889affaaeafaf88efaffffff8ffefb8fcef8988ef88f8ef88fdaffaaaafaf98af",
  "998fafc8c9af9898ef8ffffff88aff88f8afaf915ffffffff9f15f99b1g14/79915f59917f19955f1bbbff",
  "f9915f19f9ff99b35f3f93df19f15f1ff15f1fb15f5f91df19915f3ffffff999df9ffffffbb3ff39f55f3f",
  "599ffffffffb191ff1995fffffffff7fbffffffff5193ff1fd3ff1191ff1195ff9fbfff1795ff119fff1f9",
  "1ff1f91fffffffff991ff3f91ff15f1g14/11f9ff1fb1fff888f8fffffff000faa8acfag12/1111f50002f",
  "00040f00000f20402f08ffcf80604f0f000f00f00f02810f02000f0f800f44f44f44400f0g12/2f2afa8f8",
  "afbf008ffffffff8000fa2a26f3fffffff6f2fa0080f46002f00445f40000f20000f08f8cf80204f098a9f",
  "88f88fa3b33f3311ff1f919f12222f62500ff0004f0ffffff0008fffffffff22af2ffffffa62afa4804f6g",
  "12/0200f4400ff02060f08888fa0004f08f8ff8f204f01000f00f00f02a12f120f4f0fc46f40000f01600f",
  "20504f0ffffff1008f40f44f2f1f5f1ffffff91fdf908fff2fffffffff6f211f5f500f6f004f4f000f4f20",
  "0fff1affcfaffffff10f4f02ff6f288fef820f4f4f8f4f044f4f424f5ff00f4f0ffffff00fdf08ffcfag12",
  "/aaaffaaaaffafffffffefffaffffffeeeffeaaefffaaaffaaaaffbaffffaaaaffabaaffaafaffaeafffaa",
  "aaffafaaffaaaaffaafaffaaaaffaffffffaaaffaaffffafff4fcffffffa622fa0c04fafffffff6f2fe262",
  "ffe2f2ffa0442f8ffffff5511ff8f8cf8f64cfc1531fb8f88f80e18f82401f8fc00f80540ff040ffc0404f",
  "8ffffff0409f8ff3afbf20ff0ffffff9000f84c54f6fffffff6f2f2f111f54002f00040f00040ff0000f0f",
  "f8cfc0205f01000f0ffffff0811f07111f5f800ff0000f0f515f10004f0g12/2f22f2f210f2ffffff9210f",
  "80a14f2g12/13f1f573fff38ad8fcffffff0210f0df9dfb8afcf8f21fff0f90f00a10f2fffffffa32f2021",
  "0f04f14f00214f0ffffff023af00f10f3g145/000f0ffffffc000f8c88cfafffffff6f3f27f73f7ffffff4",
  "4f4f4cccffef00ff0fffffff204f25142f14f02f45c10f86222f2f800ff4280f84600f04004f0ffffffc98",
  "8f84f80f2f000f1ffffff8000f90a04f3fffffff6f2f30000f50022f1ffffff4464f71044f1afaefbfffff",
  "f3048f1ffffff2830f12001f1f900f10110f5f401f15f15f5ffffff0008f10f00f3g12/8020f80ff6f2fff",
  "ffff6f2f299b9fd0023f0f260f288a8fa2223f2cfacf82266f2322fff2f30f048f1f02020f8f824f40122f",
  "00421f40034f1ffffff222ff20f20f2ff13f1ffffffcf22f84f06f2fffffffff2f24f02f44f0bf04f52f0f",
  "f42fa6f02f0df9ff94ff6f05f0g15/6f12f2ff13f54f12f06f22f04f06f0ffffff4f0af14f0af2f644ffff",
  "ffffd444fc4c44f6g12/7777f74466f544f4fff454f64444f4ffffff4644f65664f44f44f44c54f46444f4",
  "fc4cf4444ff44444f65644f4ffffff464cf64f4cfeg13/222fafabefafffffff6f2f2f222f6ff22f2f262f",
  "2f622f2f222ffffbffbf2affaff36f3fffffffb33f3f22ff6fa26f2f22ff2f62ffff226f2fffffff22af3f",
  "f22f2f445f4ffffffa000f8a804f6fffffff6f2f2f000f4f003f2a040f0a004f2a000f0af8cf8a604f0b00",
  "1f0af12f0b9f1f1a223fff800f0a100f0a420f0a204f0ffffffa22ff3af00f2f018f1ffffff9f11f98816f",
  "3fffffffefafbff11f5f012f3c454ffcc98fb8210f18fdcf99314f19111f1ffffffc812f5fffffff810f1a",
  "272f38412f1889cf9ffffff8a98f9cf16f3f898ffffffffa818ff081cfffffffffeffff091aff4a1aff28f",
  "8ff1b1ffff838ff9f9cff0bfcff1818ffffffff8898fffafafff919ff2a3fff2e3aff0f1effffffff1818f",
  "f0f18fff202f1ffffffa20ff82a26f2fffffff6f2fa2602f4aa8af82262f32342ff66f6ffaf8ef82206f03",
  "20aff2f02f02f12f42202f0fa02f82f92f8fffffff306f0ffffff664ef42ff6fff640f0ffffffe220f84a0",
  "ff2fffffff7f3fbca8ffd5202f0eaf8f85391ff4200f4cf8dfc4214f07222f25f18f15ff1f16202f0fe22f",
  "2ca98ff6644f44204f0ffffff4208f04f00f2ff11f1ffffffaf00ff4f54f6fffffffff2f2ffffff1f02f05",
  "f55fffff1f34f04f28f8cff0f44f01f00f80f90f04f18f02f00f0ff00ffaffefaffffff1f04f1ffffff0f2",
  "cf0ff2aff"]

/-- Packed bitset 3 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask3 : Nat := sunMask% [
  "ff8ffbg32/cffdg18/9f9fffdffffcffffffdffff5g11/6g18/dffffdg170/8efag14/edfbfffffffffefe",
  "fffff6ff9bfeg26/9ffbffeff6g11/7fff8g23/7g10/d9ffffcffffffafag17/eg35/7bfbafffffefa6fff",
  "f6ffbffefffefefffff7afffffffbffbg30/7fbbffff8ffag14/effeg18/df8ffa7fefffffdfffdfeffdbf",
  "affa1ffffa7fbff7g11/efffffcfffffbffffffdfdffdg17/9ffcff3g21/dg14/dfddf7bfb7f3g12/dfddf",
  "fdfdfffffffffdffff5fff5ffffffffbffdf9ffbffbg11/dg20/9dfbg186/dffffdg15/df9g11/bfffffff",
  "ffdg11/dfdfffff9g33/5fbff9g39/df9bff3g11/9f9fffffbfffffffff5fffffffddg52/b1ffffdbfag30",
  "/1fd9f5afe7ff2feff2fffff7cffffeffffff4fcff2ffdfffffc7ffeffff6g11/dg27/bfbdfdbffff9bg16",
  "/e7g11/efe6feafeff83f8fff7feffffffefaefbcfccfccffffedfaffdffcefeg11/9fffff9g15/6g10/dg",
  "11/aafag14/edfeg29/ecfdfffafbffaff8ff9ffaffadffffdffdeffefffffeffcf8fffffdg15/cg10/99f",
  "dffddg25/bg11/6g11/02ffff2g12/bffffbffffff5ffff4fffff6effffebffffdfffffbg29/bdffffag20",
  "/effbg30/efffffafafffbffffbeffffbffefffffffffefffffafffffffbg29/bffbeffffbg146/9g35/dd",
  "ff7fbbfffffbff7g17/1fffff5fdg18/9ffffbg11/dffffffdg16/bbffff9afbg42/affbffffffff8f9fff",
  "dfddffcffffbffffffffd4ffeffff7g11/bffffffffdg174/efeg15/dfeg11/6fffbf7ffffffeffeffcg22",
  "/6fffff5fffffefffffeeffafag21/dg11/9f9effbf2ffag17/edg11/effffffff8g17/bffcffbfbg11/cg",
  "15/ag26/dg10/ddg50/cff3fffff2ffcfffffafbbffcfbcffbfffffffbffffff4g26/dffffffff5g184/e5",
  "g20/cff7g14/cfcfffffffffcfcg11/d5ffefffffeg19/dffffff7g10/ddff4fcdg148/eg45/afeeffffff",
  "ffeffeffafaeffbfbfffffeg15/affbg46/9bg17/7g16/d9fffffbfffffeffffffff8f98fffffeff9f9fff",
  "dfdfffffffffeg13/bg18/cg10/99fffff7g38/afffffefffffag89/efffffffbeg29/6fffffafeafbffaa",
  "ff2f36g11/affefa3ffff3ffbffffff6f6fffff6affbffffbffbg15/6g14/eff7ffffeeg29/7ffefffff7f",
  "eff6effefeffffffffeefeeffffeffffff7feff6fffef7fffff7effffeg21/6g14/6ff7f6g144/"]

/-- Packed bitset 4 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask4 : Nat := sunMask% [
  "fffffbg32/effdg41/dg11/7g215/bg20/dg29/bffbffeg14/7g38/dfffffdffffffbg55/7bfbbfffffffe",
  "6ffff6fffffeg11/7ffffffffbffbg33/bfffffffbg17/eg23/effffffffdfffdfffffbfbffe7ffffa7g28",
  "/bffffffdfdg23/dff3g38/ddfffff7f7g12/dfdfffdfdfffffffffdffffdg12/bffffbffbffbg11/dg20/",
  "ddfbg186/dffffdg29/bg21/dfffffffbg33/5fbg48/bg11/df9fffffbg72/1fffffbfbg30/3fd9fdefeff",
  "fafeffafffff7g14/cff2ffffffffeg48/bffdfdbg46/cg17/afffffffffcfffffdfbfffffeg47/dg14/bg",
  "47/edg19/bffadffffdg12/effdfafffffdg26/bffffffdg37/6g12/affffag24/5ffffcfffffeg47/bdff",
  "ffbg23/bg36/afafffbfffffeffffbffefffffffffefffffefffffffbg29/bffbfffffbg186/7ffffffffb",
  "g26/7g20/bffffbg36/bg50/eg11/cfdfffffdfffdg17/eg232/6fffbffffffffefffffdg22/6g11/effff",
  "ffeffbfag33/bfbfffbf3g42/cg37/eg54/dg59/bg14/dfbdg10/bg33/dg218/7g16/cg11/cg59/dfffffd",
  "dg194/afefffffffffefffffafag11/eg15/affbg47/bg35/bg20/eg11/dfffffdg11/eg44/dfffff7g38/",
  "afffffefffffag136/eg29/eg17/eg342/"]

/-- Packed bitset 5 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask5 : Nat := sunMask% [
  "fffffbg89/6g195/eg19/bfffffffffefefffffeg53/7fffag23/7g23/afag63/efe6ffffeg29/bg41/ag3",
  "6/dffffeg18/bffffebffffag17/eg11/bg35/bg39/dfffff7g50/bg44/dg223/bg21/dfffffff9g33/7fb",
  "g42/dfffffbg92/3fffffbfag30/3ff9fdefffff2ffff2g23/2g12/effff6g39/bfbdffbfffffbg41/7fcf",
  "ffffeg15/dfdcg14/efeg11/bfffff9g15/6g23/bfbg47/eg17/dfffffafffffffffeffffffffeffcfefff",
  "ffdg15/dg11/9fdfffdg25/bg11/6g11/5g18/bg22/6fffffeg41/bg29/bg42/bfffffeffffbg12/efffff",
  "ag40/beffffbg195/bg20/3g26/bg41/bfffffeg44/eg23/cg14/cffeg200/efeg29/6fffbffffffffeffe",
  "g25/6g11/efffffeeffafag21/dg11/9f9effff2g33/effffffffeg53/eg26/dg11/dg53/7fffff2g14/ef",
  "fcffbg14/5g26/dffffffff5g209/7g77/7g11/dfffffdg194/affeg14/affeffbg23/affbg47/bg35/bg1",
  "1/eg20/9g17/eg32/dg11/dfffff7g38/bfffffeg95/eg46/eg29/eg17/6fffffeg336/"]

/-- Packed bitset 6 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask6 : Nat := sunMask% [
  "fffffbg77/dg11/7g23/dg201/eg11/bg31/bg17/7fff8g35/dg11/afbg63/eff6g34/bg41/bg36/dffffb",
  "7g17/bfffff7ffffbg29/bg29/9fffff3g39/dffbff7g20/dg11/dg20/dg41/dg193/dg29/bg21/dffffff",
  "f9g33/5fbg45/bff3g92/3fffffbfbg30/3ffbffafffff3ffff3fffff7g17/3g57/bfffffbfffffbg43/dg",
  "18/dffdffcfffffdffffdfffeg13/bfffff9g107/dffffffdffffdfffeffffffffeffcfffffffdg27/dfff",
  "ffdg37/7g12/3ffff3g24/dffffdg12/bg40/bdffffbg66/bfffffeffffbg18/eg40/bfffffbg186/7ffbf",
  "ffffbg47/bg41/bfffffafbg45/bg14/dffdffcffffbfffffffffefffffff7g195/eg35/bg14/dg22/7g18",
  "/effeg35/9fbfffff3g33/effffffffcg53/eg38/dg50/cffffffff3g14/cffcg17/7g26/dg215/cff7g26",
  "/cg14/7ffffffffeg41/dg197/bg17/affeg26/affbg47/bg35/9fffffbg26/dfffffdg56/9fffff7g38/a",
  "fffffefffffbg128/6fffffbg29/efffffff7fffffffff6f7fffff7fffbg47/eg29/7ffefffff7ffff7g39",
  "/ef7fffff7eg44/7g146/"]

/-- Packed bitset 7 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask7 : Nat := sunMask% [
  "g41/dg29/dg11/dg11/7g23/dg171/eg17/dg23/bg49/7g39/9g11/ag55/7bffafffffeffeg22/7ag41/7f",
  "fbg62/dffffdffffff5g70/7g21/dg17/dffbff7g14/dffdffdg20/7g11/dg41/dg188/dffffdg51/dg41/",
  "5g143/7fffffbg32/bff9fdafffffbg11/dg74/bffdffbg23/7g11/eff6ffag23/effcffcffcg14/eg110/",
  "cfffffeg22/dfffeffffffffeffcfffffffdg33/dg37/7g12/bg34/dg12/bg101/efffffafffffbfffffeg",
  "17/efffffeg233/7ffbfffffbg47/9g41/bfffffag44/bffbffffffff8ffffffffdffdg14/effeg200/eg3",
  "1/7fffbf7g12/cg22/7g18/effag35/bfffffff7g21/dg11/effffffff8g17/bfffffbg29/ag38/dg59/bf",
  "fdg11/dffcg44/dg218/7g41/7g260/effeffeffeg26/effbg47/bg35/bg20/affaffffffffdg17/eg44/d",
  "fffff7g38/afffffeg143/afffffbfffff6g11/afffff7g359/"]

/-- Packed bitset 8 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask8 : Nat := sunMask% [
  "fffffbg47/bg35/5fffff2g23/cg171/cfbg17/bfffffffff6f6fff7fefff2f7fffffffff1g11/cg25/3ff",
  "f8fbg21/7g11/dfffffffefffefag27/eg25/bfffffffffefe6ffefeffffff7ffefebffffbg11/bg29/bff",
  "fffefffffag30/3fffffdffffa7ffff6g12/bffffe3ffff8ffffffdffffdbffffafffff5fffff3g17/5g11",
  "/9fffff3g36/dff5ffbff7ffbff7g14/dffdff9g11/dffdffffffffbg41/bffdg149/dg41/7f9fffff3g12",
  "/dffffddffff3fffffffff7f7fffffffffdf5fffff1g17/dg15/5f7g48/bff3fffff7ffffffffbg47/7ff7",
  "g20/bff3fffffffag17/bg12/3ffbffafffff2ffff2fffff3g17/2g11/7effff6g11/7ffffff6ffff6g15/",
  "bfbbffbfbfffeg29/7ff3ff7fffff6f63ffffe3ff7f3g12/affeffffffffeffefeffffff3ffff3fffff3ff",
  "fffffff6fffff6g68/2ffff2bffbg13/cfff7f2ffffff4ffeffafffffeffcfdfffff5fffffffff6f6fffdg",
  "11/dfd8ffdf2fffdg29/6f6fffffffffeg20/bffefeg12/6ff6f6affffag11/7ffffffeff7fffffcf9g11/",
  "bg29/bg18/eg11/bg11/afffffeffffbffffffefffffeffffbaffffbg12/eg10/bg11/baffffbg36/3g14/",
  "3g14/bffffdg29/9fffff9g15/dfdfffffffff9f9fffbfffffffbg39/bf3fffbff7g17/3ffff3g12/bffff",
  "b7ffbf7g17/7fffff3g12/bffbf3fffcfag30/dff9ffffffffeffbfeg12/dfffffcffefaffffffcffcffef",
  "fff2g18/cffffefffcf2g165/efeg29/e7ffbffffffff6ffef6dg20/ef2ffffff4ffefcfffffefffbf3g21",
  "/df1fffffffff9f9effff2g189/7fffff2g14/cffcff2ff6ffffffff6ff5ffffffff7g20/7fffff5g14/cf",
  "f5g25/bfffffffff7ff7ffbfffffff3fffffffff3g14/7ff7f3g21/bf3fffff7g11/7g17/bfffff3fffdg3",
  "2/7ff7ff4ff7g11/5f7g12/cg11/cff5f5effff7effdf5fffff5g15/7g11/dffdffdg149/dfeg27/7fffff",
  "2feffffffaff6f2bff5f3ffffffaffcfcbffff3ffffffeffffcbffffbaffbfffffff5ffffffeffffcfff7f",
  "ag21/eg35/9fffff2fffff6g17/eff9g17/eg32/dg11/9fffff7fffffcg32/affaff4ffaff6ffeff9g14/c",
  "g20/bg32/eg14/8ffbg41/3fefffffffffbfffff3g13/efffff7fffffffff7f6fffffefffbg25/7g15/7ff",
  "fffeg29/7ffcffffd5ffef4effefeg12/cffffc6ff6f4ffffff5ffef5fffff77ffff5g15/6fffff6f4g12/",
  "eff7feg144/"]

/-- Packed bitset 9 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask9 : Nat := sunMask% [
  "fffffbg83/7fffff2g195/eg19/bfffffffffefffffffefff7f7g47/3fffag47/efag63/efe6g14/efebff",
  "ffbg11/bg41/ag30/bfffffdffffefffffeg12/bffffebffffag12/bffffag11/bg17/dg11/dfffffbg36/",
  "dffdfffff7g26/9g23/bg41/bffdg223/3fffffffff7f7fffffffffdfffffff9g17/dg15/7f7g48/bff3g8",
  "6/bff3fffffffbg30/bffbffefffff2ffff2g23/2g12/effff6g39/bfbbffbg47/7fefffffeg18/ag14/ef",
  "effffffbffffbfffffbg15/6g73/6g17/efffffbfffffffffeffffffffeffeg43/7g33/7g32/bg20/7f6bf",
  "fffag27/df9g11/bg29/bg42/bfffffeffffbg12/effffbag28/bg11/baffffbg149/bg66/3ffff3g21/bg",
  "25/3g12/bffbf3fffeg44/eg23/cg14/cffeffff7g29/7g165/efeg33/bffffffffeffeg25/6g11/efffff",
  "efffbfbg21/df1fffffffff9f9effff2g189/7fffff2g14/effcffag14/5g35/5g53/7g13/7g29/3g21/bg",
  "37/bfffffbg36/7fffff6g29/eg17/efffffeffdg23/7g11/dg185/7fffffbffffffffaff6g14/affeffbg",
  "17/bfffffaffbg83/dg11/eg17/eff9g17/eg32/dg11/9fffff7fffffeg32/bffeffeffffffffeg17/cg20",
  "/bg47/8ffbg41/bg11/bg35/7f7fffffffffbg25/7g306/"]

/-- Packed bitset 10 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask10 : Nat := sunMask% [
  "g89/5fffff7g231/7fffff7f7g47/7g47/efffffag53/bg12/6g17/bffffbg11/bg41/bg30/bg10/efffff",
  "eg12/bfffffbffffag12/bffffbg11/bg17/dg17/bg39/7g11/7g289/7g17/dfffff3fffffffff7g19/1g1",
  "7/dg66/bff3g14/bg71/bffbfffffffbg17/bg12/bfffffefffffaffffafffffbg17/ag99/7g11/7feffff",
  "ff3g17/ag23/bffffbg95/eg21/7g20/eg10/7g11/eg23/eg66/bg20/7f7g17/7g17/9g60/eg29/eg23/eg",
  "41/eg154/bg66/3ffff3g12/bffffbfffbg25/3g12/bffbg50/eg23/cg22/7g29/7g167/eg30/7g40/6g11",
  "/dg35/9g12/effffag189/7fffff3g20/2ff7g11/7g103/7fffffffffbg17/7f3g21/bfffffff7g35/bg36",
  "/7ff7g32/eg16/dfffff7eg224/7fffff7ffffffffaff7f2bffff3ffffffbfffffbffff3g12/bffffbeffb",
  "fffffff7g11/efffffag69/7g20/9g107/bfffff6fffff6g41/bg47/8g44/7g17/bg29/7f7fffffffffbg2",
  "5/7g51/7ffdfffff5g32/7f4g11/5fffff7g29/cg162/"]

/-- Packed bitset 11 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask11 : Nat := sunMask% [
  "g321/6fffff7fffffeg49/7fffeg47/efbg27/eg38/7g11/7g22/bg41/bg30/3g10/b7ffff7g12/bfffff3",
  "ffffbg23/5fffff3g17/5g17/bg36/dff7ffbfffffbg47/bg41/bg202/3g17/dfffff3g23/5fffff1g17/d",
  "g66/bffbg14/bg47/7g23/bffbfffffffbg17/bg12/bfffffafffffbffffbfffffbg17/bg60/bffbfbfffe",
  "g29/7g11/effffffff7g41/3ffffbfffffbfffffffff7g79/7g17/dfff7f7ffffff7g11/effefdg15/7f7g",
  "18/8g71/bg17/7ff7f7g17/7fffffffff7fffffff9g41/bg42/ag10/bg18/ag28/bg12/affffbg36/3g29/",
  "bg34/9fffffbg17/dg15/bfffffffbg39/bfbg24/3ffff3g18/7ffbf7g23/3g12/bffbfffffefbg30/dg14",
  "/bg25/bg17/7g18/dg10/3g165/eg73/3g47/9g12/effffbg195/bg14/effeff3ff7ffffffff7ff7ffffff",
  "ff7g41/eg38/7ff7g10/bg51/bf3fffff7g11/7g23/bg36/7ff7g19/7g12/dg14/7f7fffff7effff5fffff",
  "5g30/dg182/7g14/bffff3fffff3ffffffbffefdbffff3g18/effbfffffff5g17/bg21/eg65/eff9g107/a",
  "fffffcfffff7g89/8g44/7g37/7fffffffff7g11/bg25/7g21/eg29/7ffeffffffffeg29/7f7ffffff7fff",
  "f7fffff77ffff7g15/7g170/"]

/-- Packed bitset 12 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask12 : Nat := sunMask% [
  "g89/7fffff7g23/dg173/bg27/eg11/3f7g47/7fff8g35/dg11/efbg53/bg12/6g14/eg19/bg41/bg36/df",
  "fffb7g17/bfffff3ffffbg23/5fffffbg17/5g11/9fffff3g36/dfffffbg23/dg71/bffdg193/9g24/dfff",
  "f3fffffffff7f7fffffffffdf5fffff9g17/dg15/5f7g48/bff3g86/bff3fffffffbg30/3fffffafffff2f",
  "fff3fffff3g17/3g17/7g39/bfbbffbfbg45/7g26/eg14/effffffff3ffffbfffffbg89/7g17/dfffff7ff",
  "fffffffeffffffffeffcfdfffffdg27/dfdfffdf7g35/7g30/bg22/7g35/9g11/bg29/bg42/afffffeffff",
  "bg18/ag28/bg11/baffffbg149/bg45/bg20/3ffff3g18/7ffbf7g23/3g12/bffbf3fffefbg42/effbg14/",
  "dfffffcffffbfffffffffefffffff7g29/7g165/eg44/effeg25/7g23/7g23/1fffffffff9f9effff3g189",
  "/7fffff2g14/cffcffbg14/7g89/7g13/3g24/7ffff3g21/bf3g41/bg36/7ffffffff7g26/cg14/7ffffff",
  "ffeg41/dg182/7g14/aff6g14/affcffbg23/affbg47/eg41/bfffffeg17/eff9g62/9fffff7fffffeg32/",
  "afffffcffbffeffeg17/cg68/8ffbg79/7fffffffff7f7fffffffffbg25/7g21/eg29/7ffefffff7ffff7e",
  "ffeg35/ef7fffff77ffff7g36/eff7g146/"]

/-- Packed bitset 13 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask13 : Nat := sunMask% [
  "fdfffbg29/b8dg10/89fff1g12/9ffff9g17/7bbfff3g18/9ffff5fbg11/bg13/eg15/bf6fbfffffff7f2f",
  "bf3ffff23f3fbffffff6bfffbg13/7fffbfffffffffeffbbfeff3ff3fbg19/bg15/beg10/bg15/eg11/afb",
  "fffffffff3f3g29/bg15/bf3fff0f3g33/9f3fff4fffffafbg15/efbfffffffffafbg18/6g17/eg11/7ffe",
  "ff3ffbfbaffafbg12/3g22/b7ffefff9fffbg15/6f7fffffffffafb33ffffd9fbfb11fbff55fff7ffffffb",
  "ffefb33fffbfffffffff6f7bbfafbfff3f3g19/3fff7fffffff9fffb7ff2g21/bg16/dfffffb3ffff9bfdf",
  "fdbg10/9g32/5g15/7g17/3fffffffdg21/bg13/afbabffff89fbffabfbg20/cffffdg12/bffaffaffag14",
  "/9ffffdg13/9fff9fffefff9g17/bg15/7bbfffffff7f9d9fdfffbg10/9ffff99bfff3fffffffff7f7fff7",
  "f3fff5f5g19/bfff9fffffffbfff3fff5fffffbg17/7g11/bg11/3ff3ffbff7g11/bg17/7ff7g26/3g23/7",
  "ff3fffbfafbg13/bfffbg12/33ffffa3fbff2ffff3fffffbg12/37fff3fffffffffeff3bfaf37ffeg15/7f",
  "ff7g15/bfbfffafff9fag27/7f3fb01fffff1fff967fffd45fffbffffff9ffdfbc7fffdfffffffffeff3bf",
  "3fb3ffff9g12/37f7fff3g11/1f9g29/7f7g13/3ffff45fff52df9f5ebg10/8ffffdf3fff5ffffff7ff6ff",
  "3bf2ffeffcfdg12/97f7f7f7fff5fffffff1f9f54ff4fffbg17/bfff7fffffffff6f3g12/37fff345fff7f",
  "fffffbffffbg12/7ff6f7bbfefb2ff4f5g12/b7f7fffffff9fffffff1fdf1cffcg21/bfffbg25/bffffebg",
  "10/affffbfbfffbg13/bfffbag28/bfffffffbfffbeffffffffeg17/6g14/2fffffeffffb1dfff9g12/8ff",
  "cfbg15/effbffafbaff1f9g12/5ffffdfffffdfffffffdf9f9fffafffbfffbg15/7f7g13/3ffff63f3f3f7",
  "fbf7g18/23fff3g12/3bf3f37ffff7g13/7f7fffffff3g12/6ff3fffffffbg30/1g11/8ffffdg12/dffffb",
  "8ffff9ffffff7ffff77g23/5ffffdfffff3g11/3g153/afbg13/bfeg11/7g14/c5fdf5cg18/7fff3ffffff",
  "fff6f7ffffffeff6f7g12/dffffdf3fff1fffffffbf9f9cff4g169/3g12/99ffff19f3f1f3f9f3g12/cffc",
  "ff3bfff3ffffff7ff6f7fbf3f33ff0g14/17fff5fffff3g12/cffcg23/6f7fffffffff2ff6ffffffffbf36",
  "ffbf3g17/b6ffff7g21/2f3g17/7fffff7g11/37ffbfffffeg17/eg14/77fffff5f7ffcdfffff5g16/47g1",
  "3/6fffff6ff6g17/5ff7g20/5g150/dg19/eg11/2fffffffff7f3ffa7fffff5g10/bffcffa7g16/bff3ffa",
  "ff3g14/bg30/bfag15/bf6g11/afffffffffbfbffc7fdffcg11/8ffcffb3g40/97fffffbg13/dffcffffff",
  "9fag32/89ffffcbfbffeg17/dffcff8g17/bbfag20/bg18/9ffffcffag23/7f7fffffff7fbfb2fffffabfb",
  "fbffffff63g15/b33fff7ffffff7ff7f73ff3f7fff3f3g19/3fff3fffffff7fff7fffffffffeg19/7fffff",
  "ff7f7ffefffff7ffff7eg24/7fff7ffffff7ffef77ffff76ffff7g12/77f7f7f7g11/7fff76ff6g146/"]

/-- Packed bitset 14 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask14 : Nat := sunMask% [
  "g36/cg29/dg22/7fffff7g18/dffffdg45/7g11/effffffff3ffffbffffff6g41/7ff3fbg35/bg11/bg39/",
  "3f3g29/bg17/7fff0g35/dfffff5fffffefbg48/6g17/eg76/bg36/dffffb5g17/bfffff7ffffbg23/7g23",
  "/7g11/bg42/dfffffbg23/dg32/5g41/dg35/effafffff9ffffffffbg20/cg41/dffffdg17/9g51/7f9dg2",
  "3/dffffbfffffffff7g11/5fdg23/9g15/5g23/7g23/3ff3ffbg14/bg47/7g23/7ff3fffffefbg30/3ffff",
  "faffbff7ffff7fffffbg12/7ffff3fffffffffefffffff7g23/7g15/bfbfffbfffffeg32/5g10/d7g17/df",
  "fdffcffffdfffffffffeffffffff3ffff9g15/7g47/7g26/3fffffeg11/cffffdfffff7fffffffffefffff",
  "fffeffcfdg15/7f7fffffdfffffffff9ffeff5g37/7g12/bffffbg12/bg29/3ffff5g23/9g11/9cg71/ag1",
  "0/bg18/eg28/bg11/beg58/bg47/dg23/dfffffffff9fffffbfffffffbg36/7ffbf3fffbg25/bg18/7ffff",
  "7g23/3g12/7ffbfffffffbg30/dg11/dg17/dfffffeffffbg47/7g165/eg44/dffdf7cg22/7g11/7ffffff",
  "effef7g23/9fffffffff9f9cg191/5ffffffffbg14/cffcff7g14/7ffffffff7g41/dffdg49/3fffbfbg18",
  "/7ffff7g21/bg38/7ffffffffeg32/7ffffffff7g26/cg14/6ffffffffeg17/5ff7g20/5g197/bg17/bffc",
  "g26/affbg47/eg17/7g23/bfffffdg62/dg20/dg44/afffffcffbg20/dffcffcg65/dffbg38/2fffffaffb",
  "fbffffff6g17/7ffff7fffffffff7f7fffff7g29/3g21/eg32/efffff7ffff7g39/ef7fffff77ffff7g15/",
  "7g20/6ff7g146/"]

/-- Packed bitset 15 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask15 : Nat := sunMask% [
  "g36/8g29/dg23/bg23/9g50/7fbfffffffff6ffffffff3ff3fbffffff7ffffbg30/bfffff3ffffbg47/bg2",
  "7/eg11/3f7g47/3fff8g41/dfffffefbg27/eg20/7g35/bffffbg53/bg30/3fffffdffffbffffff5g17/3f",
  "fffbg12/bffffbg29/7g54/dfffffbffffffffdg14/9g32/dg41/dg35/effafffff8ffbfffffbg20/dg23/",
  "ag17/9ffffdg71/9fffdg14/dffffddffff3g21/df5g23/dg39/7g23/bfffffbg14/bg47/3g26/bfffffef",
  "bg17/bg12/bfffffaffbfffffff3fffffbg12/3ffff3g17/77ffeg19/7g21/bfffffeg29/7ff3g17/7g41/",
  "3ffffbg15/7g47/7g31/5g12/cg10/7g12/bg26/7f7fffffdg12/cg71/bg23/bffffb3ffdf5g12/bff7fff",
  "ffff9g41/bg42/bg10/bg17/bbg28/bg39/7g14/3g16/dg12/bffdg31/dg23/dg15/bfffffffbg39/3f3ff",
  "fbg20/3ffff3g12/bffffb7ffff7g15/7fffffff3g12/effbfffffffbg30/dg29/dg10/bg47/7g165/efbg",
  "48/dg22/3g47/9g12/cffdg188/9ff7fffffdg14/cffcff3g23/3g41/eg26/7g11/6g13/3g51/bfbg17/7g",
  "27/eg41/7g26/dg23/eg41/dg182/7g32/bffeffbg17/bfffffeffbg14/bg32/eg17/7g23/bfffffdg14/a",
  "ffeffbg41/9g32/eg32/afffffcffbg20/dffcff9g17/bg47/cffbg38/6g17/7g17/7ffff7g12/bffff7ff",
  "fbf7g23/7g21/eg29/7ffefffff7ffff7g29/7g17/77ffff7g15/7g170/"]

/-- Packed bitset 16 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask16 : Nat := sunMask% [
  "fdg34/9g12/9g16/bg24/bg29/bg41/bg17/3fffff3fffbffffffeffffbg13/7g22/bffbfbg47/bg41/3g2",
  "9/bg15/bf3fff5f7g39/dfffffefbg48/6g35/bffbfbg18/3g62/affbbffffd9fffbfbffffddg16/bbfffb",
  "g12/bbfafffffbg41/ag44/b3g11/bg10/9g32/5g41/dg21/bg13/bffafffff89fffffbg22/dffffdg18/a",
  "ffag14/9ffffdg21/efff9g34/bbfffffffffdf9fffffbg10/9ffffd9bfff7g21/5f5g19/bfffdg39/7g11",
  "/bg20/7g11/bg47/3g26/bfffffefbg13/bg16/b7ffffa3fffffffff7fffffbg13/7fff3g12/bbfaf37ffe",
  "g41/afff9feg29/bg13/9f7ffff4g11/9fffffd7fffdg18/7ffff9g12/3ff7fffbg43/7g15/7g16/eg11/c",
  "ffffff7fff5g15/6g20/dff7fff7fff5g19/bg51/bf5fff7ffffffbg23/bbfffb3ffff7g12/bg10/9g84/b",
  "g10/bg17/bg29/bg54/afffffeffffffdfff9g42/affff9g23/dg15/afffbfffbg31/3ffff67fff7f7g22/",
  "bffffbg12/bbf3fb7ffff7g15/7fffffff3g15/bg38/7g16/dg12/dg10/9g47/7g165/efbg13/bg34/cg22",
  "/3g18/eff6f7g12/dffffdfbfff9g15/cg182/9fffff1bfff7f3fff7g12/dfffff3bfff7g13/bf7ff3ff5g",
  "19/5fffff7g15/dg38/eg62/bg47/eg33/7fffffdg11/5g37/6ff6g17/7ff7g171/dg31/afffffffff7g11",
  "/5g10/bg23/bff3ffaff3g14/bg30/bfeg17/7g11/afffffffffbfffff7ffffcg11/8ffffff3g40/9g66/b",
  "fffffbg121/7g11/bff2fffffabfffbffffff6bg16/7ffff7g12/bff7f7g25/bfff3g21/eg27/7ffffefff",
  "ff7ffff7g47/77ffff7g15/7g170/"]

/-- Packed bitset 17 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask17 : Nat := sunMask% [
  "fffffbg29/bbg34/bg17/7g57/eg38/effffbg51/bfbg35/bg11/bg29/bfffffffff7f7g47/7fff4f7g33/",
  "9f3fffffffffafbg29/bg18/6g41/eg17/3g34/bg27/bfbfffffffffbfbffffffdg32/efffffefffffbg80",
  "/dfffffbg23/9g32/5g77/bffafffff8g29/dg41/9ffffdg17/9g99/7fffff5g65/7g11/bg11/3ffffffff",
  "7g11/bg20/7g26/3g32/afbg30/bfffffaffbg13/bg12/7ffff7fffffffffefffffef77ffeg37/bfffffff",
  "ffag29/bfb5g10/9g18/dffdffdffffdfffffffffeffffffff7ffff9g15/7g47/7g32/eg11/cg10/5fffff",
  "ffff6fffff6g23/7fffffffdg11/7g41/3g23/7g11/bg24/3ffff5g12/bg10/9g84/affffbg24/eg28/bg1",
  "1/bg93/eg13/9g17/dfffffdfffffffff9g13/bg15/7g20/6ff3f3g24/7g20/7f77ffff7g15/7fffffff3g",
  "23/bg30/9g29/dffffbg53/7g165/afbg48/cg22/7g11/7ffffffeffef7g12/dg10/bfffffffff9fbg192/",
  "5ffff7g18/dffdff7g14/6f7fff7f77ff1g14/1ffff5fffff3g65/3g23/b7ffff7g21/6g19/7g17/7fffff",
  "ffffeg41/7g41/6fffff6g20/7ff7g203/bg32/bffcg26/affbg47/eg17/7g11/bg11/bffffffffcg11/bg",
  "47/9g20/dg44/afffffeffbg20/dffcffdg20/eg83/bfb2fffffaffbfbffffff6g16/b7ffff7g15/7f7g29",
  "/3g21/eg32/efffff7ffff7g39/ef7fffff76ffff7g35/7g150/"]

/-- Packed bitset 18 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask18 : Nat := sunMask% [
  "fffffbg29/34f1ff5g18/8fffffcffff9ffffffff3ffdff7ff7effff7g11/bffffff5f5ff5g12/bf9ff9ff",
  "fffffff6g34/3aff2f3ffbffffff6fffffefbffbffffffffbffbg18/6f32fbff7g11/7g15/3f3ffbg11/3g",
  "12/7ff7g13/b5fffffff83f3g12/cg11/df8ffbffa6ffffffffdffdf7fffffffff5g29/9g11/af3g27/bf3",
  "g12/3f7bf36ffff3bfbaffffffffefffffff3eg13/72fffffff3ffbffffff7f7ff7g14/3g14/3g27/afbff",
  "ffffff23fb7ff7ff7f5fffdfeefd9f8ef97ffff3fffffffff6fffffeffff13f3ff7ffbg24/3f3ff1g42/df",
  "ddffbff7g14/dfddffdfdg17/77ffdfddfffff5ffff3g42/eg29/affafeaff8ffffffffbfbffdg15/dfcff",
  "fff8fffffffffcffeg10/bff9ffffffdfdffdg12/bfbff9g42/bffffdbff7f9fffdg25/bfffdfdffffffff",
  "f5fdfff5fdfffffbg54/bff7g11/bg10/b3ffbff3g10/bfffbfffffffbg12/7g16/b3g11/7g29/afbg30/3",
  "f7bf72f63ff7f77f7ef7ff3bffffbfffeff6feff3ff67ffff6effff77f73f62f3fff7g10/77f7g12/bf7bg",
  "11/ag29/afb4f88fd6f8ff97ff5ffffffffcf9cf9cfccffcffffdffadfdfffefffff7ff7fdff9fff9f9fff",
  "ffffff7g14/7g59/bffdffcf9fffcfcdfd8f8ffdff8ffdff8cfdffeeffeffeffeffcfffffffdg24/bf9dg2",
  "6/bg16/3g12/3ffff36ffff3g11/bg11/dffffffcffffd2ffff5fffffbg24/7ffffbg24/bg35/efffffafe",
  "fffbffffbffeffbffefffffffffefffffefeffffffffbg24/bffffbg59/bfffffffffbg13/dfffdfffffef",
  "ffffcfdfffffdfffbfbg11/dg15/9g13/3g12/7g16/bff5df55f3bf3fff9f3ff5g11/9dffff9ff9ff5dfdf",
  "fffffdf5df57ff9f5ff39g10/5ff5g27/2f3g30/9ff9ffffffffbff9ffffffff8f9efbdfddffcffffbffff",
  "fffff6ffcf5eg11/7fbffffffff57f7g171/ef7g29/7ff7bf7fffffffffdf7cfdfffffcffbffffffffdff7",
  "ff5fffff6ff7ffffffef6ef7fffbffffffffdf7ff7g14/d9fbg24/bf77g11/aff1f99ff8ff3g14/9fcfffa",
  "fag11/4cg10/7fff2f0fffff33g26/3f3dg26/3g23/4ffff3fff3f3cffffbefffffcffcff7ffffbfffffff",
  "ff6f7fff5f56ff0f9fff7ffffffff5ffff5g17/7fffffffff3f7g27/bf7ffffffeffff3fffbf3ff7ffbefe",
  "affffbffb6ffff3ff2g15/6f32f3ff33g11/7g14/7f7ff7fffffffffeg14/7ff7g14/7f7fffcff7g10/5g1",
  "5/cfcfffff66fffff6ffcf56ffff4fffff7fffffffff5f57g14/7f7g186/bg22/bfffeffeffefacg10/edg",
  "14/efabfffffdg28/bg12/bg14/bf77g11/affff19f5fffbf7ff5dffcf9fff8f98fdffffffffbfffff55fd",
  "ffffffcf5ff5ffffffff33fdffffffdff7f5g12/bf99fdg42/8fffffeg23/dfffffcg17/cg56/7g14/bff7",
  "g11/bfb2f5bf5afdbf9ffffff6f5fffffffffafdff97ffff1ff5g11/57f5ffffffff73f9g24/7f7g12/2f3",
  "g12/7g14/bfbefafff7fa3f3fffbfb7fffffffaaffffbg11/affffffef7fff7f76fe6f7ffb3g26/7ffbf3g",
  "150/"]

/-- Packed bitset 19 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask19 : Nat := sunMask% [
  "fffffbg29/34f1ff5g18/8fffffcffff9ffffffff3ffdff7ff7effff7g11/bffffff5f5ff5g12/bf9ff9ff",
  "fffffff6g34/3aff2f3ffbffffff6fffffefbffbffffffffbffbg18/6f32fbff7g11/7g15/3f3ffbg11/3g",
  "12/7ff7g13/b5fffffff83f3g12/cg11/df8ffbffa6ffffffffdffdf7fffffffff5g29/9g11/af3g27/bf3",
  "g12/3f7bf36ffff3bfbaffffffffefffffff3eg13/72fffffff3ffbffffff7f7ff7g14/3g14/3g27/afbff",
  "ffff7f23fb7ff7ff7f5fffdfeefd9f8ef97ffff3fffffffff6fffffeffff13f3ff7ffbg24/3f3ff1g42/df",
  "ddffbff7g14/dfddffdfdg17/77ffdfddfffff5ffff3g42/eg29/affafeaff8ffffffffbfbffdg15/dfcff",
  "fff8fffffffffcffeg10/bff9ffffffdfdffdg12/bfbff9g42/bffffdbff7f9fffdg25/bfffdfdfff7ffff",
  "f5fdfff5fdfffffbg54/bff7g11/bg10/b3ffbff3g10/bfffbfffffffbg12/7g16/b3g11/7g29/afbg30/3",
  "f7bf72f63ff7f77f7ef7ff3bffffbfffeff6feff3ff67ffff6effff77f73f62f3ff77g10/77f7g12/bf7bg",
  "11/ag29/afb4f88fd6f8ff97ff5ffffffffcf9cf9cfccffcffffdffadfdfffefffff7ff7fdff9fff9f9fff",
  "ffffff7g14/7g59/bffdffcf9fffcfcdfd8f8ffdff8ffdff8cfdffeeffeffeffeffcfffffffdg24/bf9dg2",
  "6/bg16/3g12/3ffff36ffff3g11/bg11/dffffffcffffd2ffff5fffffbg24/7ffffbg24/bg35/efffffafe",
  "fffbffffbffeffbffefffffffffefffffefeffffffffbg24/bffffbg59/bfffffffffbg13/dfffdfffffef",
  "ffffcfdfffffdfffbfbg11/dg15/9g13/3g12/7g16/bff5df55f3bf3fff9f3ff5g11/9dffff9ff9ff5dfdf",
  "fffffdf5df57ff9f5ff39g10/5ff5g27/2f3g30/9ff9ffffffffbff9ffffffff8f9efbdfddffcffffbff7f",
  "fffff6ffcf5eg10/77fbffffffff57f7g171/ef7g29/7ff7bf7fffffffffdf7cfdfffffcffbffffffffdff",
  "7ff5fffff6ff7ff7fffef6ef7fffbffffffffdf7ff7g14/d9fbg24/bf77g11/aff1f19ff8ff3g14/9fcfff",
  "afag11/4cg10/7fff2f0fffff33g26/3f3dg26/3g23/4ffff3fff3f3cffffbefffffcffcff7ffffbffffff",
  "fff6f7fff5f56ff0f9fff7ffffffff5ffff5g17/7fffffffff3f7g27/bf7ffffffeffff3ff73f3ff7ffbef",
  "eaffffbffb6ffff3ff2g15/6f32f3ff33g10/77g14/7f7ff7fffffffffeg14/7ff7g14/7f7fff4ff7g10/5",
  "g15/cfcfffff66ffff76ffcf56ffff4fffff7fffffffff5f57g14/7f7g186/bg22/bfffeffeffefacg10/e",
  "dg14/efabfffffdg28/bg12/bg14/bf77g11/affff19f5fff3f7ff55ffcf9fff8f98fdffffffffbfffff55",
  "fdffffffcf5ff5ffffffff33fdffffffdff7f5g12/bf99fdg42/8fffffeg23/dfffffcg17/cg56/7g14/3f",
  "f7g11/bfb2f5bf5afdbf9ffffff6f5fffffffffafdff97ffff1ff5g11/57f5ffffffff73f9g24/7f7g12/2",
  "f3g12/7g14/bfbefafff7fa3f3fffbfb7fffffffaaffffbg11/affffffef7fff7f76fe6f7ffb3g26/7ffbf",
  "3g150/"]

/-- Packed bitset 20 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask20 : Nat := sunMask% [
  "g35/7fffffdg24/dffffdg11/dg11/7g18/dffff5g17/dg60/6g41/7g52/7g39/bg49/7g39/9g11/bg31/7",
  "g18/6ffff7fffag31/7bg22/7g29/7g27/eg20/7ffffffffeffdffefd7g28/7g35/dg45/dffbff7g17/dff",
  "dg20/7g11/5g77/efffffaffbg29/dg17/eg16/dffffffdffffdg17/dg48/bffffdg51/5fdg87/7g275/ef",
  "f6ffaffeg20/effcffcffcg14/effffffff7g101/cg11/8g10/dfffffdfffeffefffffeffcfffffffdg71/",
  "7g47/dg12/3ffff5g96/eg11/bg23/efffffeg196/7g35/5fffbg31/dfffffdg12/7ff9f5g17/7g27/bg65",
  "/dg20/eg202/7g29/7fffbf7g12/cg22/7g11/7ffffffeffef7g17/7g15/bg41/effffffffaffbg20/ag29",
  "/ag38/dg62/dg11/dffcg17/eg26/dg209/7g35/cg14/7ffeg26/7g233/effeffeg26/effbg47/bg35/bff",
  "fffbffffffffcffffffffag26/eg23/dff7g17/9g44/afffffeg47/eg56/7g35/bffag11/6g11/afffff7g",
  "359/"]

/-- Packed bitset 21 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask21 : Nat := sunMask% [
  "fffffbg35/dg24/cffff9g11/dffffffeffff7g18/dffff5g66/2ffffbffffff6g22/bg18/7ffffbg47/bg",
  "39/3f3g29/bg17/7g39/9g11/afbg48/6g17/eg23/ag10/bg41/bg41/b7g17/bffffb7ffffbg23/3fffffb",
  "g29/9g48/bg23/dg32/5g77/effffffff9ffffffffbg20/dg17/eg16/9ffffffdffffdg17/9g53/9fffdg2",
  "5/bg21/5fdfffffbg57/7g23/3ffbg98/afbg30/bfffffaffbg26/effffbfffffffffeg47/bg11/bg29/ef",
  "f6g10/9g18/cffcffcffffdfffffdfffeffffffff7ffff9fffff9g90/eg11/cffffdg11/dfffeffefffffe",
  "ffcfffffffdg27/dg43/7g12/3ffff3g17/bg11/dffffffefffff3ffff5fffffbg29/bg60/eg11/bffffbf",
  "ffffbg12/efffffeg40/bg155/bg35/55ffbf3fff9f3g15/dfffffff9fffffdg11/77ff9f5g45/bfbg42/b",
  "ff9g14/dffdffeffffbg12/eg16/bg183/eg37/7fffffffffdffcg22/7g11/7ffffffeffef7g33/9fbg39/",
  "effffffffeg53/eg38/dg50/cffffffff3g14/cffcg17/7g26/dg176/eg32/7fffffeff7g26/eg14/6ffeg",
  "26/7g236/effcg26/effbg47/bg41/bfffffdg38/eg23/dg20/9g44/afffffeg23/dg113/2ffffdaffbf9f",
  "fffff6g11/affff97ffff7g17/7g11/9g39/eg32/efffff7ffff7g39/ef7fffff76ffff7g186/"]

/-- Packed bitset 22 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask22 : Nat := sunMask% [
  "g35/7fffff7g47/7g29/7g27/7g92/effeg49/7g39/7f7g33/6g13/7g39/9g11/bg31/7g18/6ffff7g21/e",
  "g14/ag17/7ffff7g90/dffeg17/eg92/dfffffbg23/dg32/5g77/bffafffff9g29/dg17/eg23/dffffdg17",
  "/dg48/bff7g53/5g65/7g23/7g41/7g233/bff5ffffdfffffdg18/cffcffdffffdfffdfdfffeffffffff7f",
  "fffdg96/eg11/cffffdfffffdfffefdfffeffefffffeffeg79/7g18/7ffff7g36/3ffff5g96/eg11/bg23/",
  "efffffeg124/dfffdfffffeg13/dg17/dg15/9g13/7g35/5dffbg23/dfffffffdg17/77ff9f5g78/9g29/d",
  "g226/7g29/7fffff7g12/cg22/7g11/7ffffffeffef7g12/dg20/9g41/bffbfffffbffbg20/ag14/cg53/d",
  "g55/7ffffffcg11/dffdff7g14/6f7fffff76ff0g14/5g22/7fffffffff3f7g27/bf7g11/7g24/7ffff7g1",
  "8/6ff6g17/7g19/7g42/7g44/6fffff6ffeg23/7ff7g203/bg35/cg11/dg14/effbg65/7g11/bg11/bffff",
  "ffffcg35/eg23/dg20/dg44/ag29/dg23/eg56/7g29/bff2fffffbffbffffffff6g11/afffff7ffff7g69/",
  "7f7g30/effffffff7f7g39/ef7fffff76ffff7g35/7g150/"]

/-- Packed bitset 23 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask23 : Nat := sunMask% [
  "g198/6g41/eg91/c7g35/6ffffffffdg14/5g29/9g43/7g18/6ffff7g36/3g17/7ffff7g57/eg29/effdff",
  "eg23/eg88/dg23/ddffdfdg18/7ffdfddfffff5ffffbg72/affafeg33/dg17/cg13/bffdffffffdg19/bff",
  "dg42/bg56/5fffff5g89/7g41/7g17/7g215/eff6fcfffffcg17/9cffcfccg17/efffff7ff7fdffffffdg9",
  "2/cfdfffffcffdcfcg11/defdfffeffeffeffeffefffffffdg26/dg27/bg16/7g18/7ffff7g30/dffffd3g",
  "101/eg11/bg29/eg196/7g12/7g19/5ff5fffbg23/dfffffffdg12/df5df57ff9f5ffbdg10/5ff5g27/bg3",
  "2/bg31/ddg22/5g23/5g176/7g29/7fffff7g12/cg22/7g11/7ffffffeffef7g12/dg20/bg41/ag11/bg16",
  "/cfffffag11/deg16/8g35/bdg26/3g28/7ffffffdg11/dffdff7g14/ef7fff5f77ff0fffff7ffffffff5g",
  "209/7f7g17/5g30/effeff6ffff6fffff7g11/5g17/7g186/bg29/effffacg26/efabfffffdg28/bg42/ef",
  "fff5ffffffbffffffffcg25/57ffffffffef5g11/73ffffffffdg17/bfddg44/ag53/eg56/7g14/bg14/bf",
  "f2f7ffffffbffffffff6f7fffffffffafffff7fffffff7g11/77g10/73g28/7g12/3f7g27/bffefafffffe",
  "3f7g14/aaffffbg27/6ff6f7g33/bg152/"]

/-- Packed bitset 24 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask24 : Nat := sunMask% [
  "8cfddfffffffcffddfcffedf2af2ffffffff00fcdf88f8df51fddf32f2fff5f7df11f1df02ffdfffffff19",
  "f1dff9f1dffffffffdfddfffffff9ff8df20ffdf40f5dg25/dcfdcc40f4c822f2f20ff2ef22f2efffffff5",
  "1f9d110f0c0f1f3d322f2ea02f4c0ffffff5df5df91f1d30ff4d1faf8c0ccfccc1ff0c420g19/aeaaffccb",
  "ffffffddffdf40f4caf3fbf300f0ff00f1cf88facbffffff18f0c2f5f3db00f0caf2f0f2ffffff19f1d311",
  "f1d3fff0c3f8faf6aafaea1ff0c6ffffff63f7efffffff8ff8ca8cfccaffffffddfdddc4f4cc26f2f204f8",
  "ef84f0cfccf8cfd5f9d154ffc4f5f7f7ffffff26f0c0ffffff5df1d115f1d34ff4c5fdf9d1ccf8c91ff0c4",
  "24ffef45f5c0ffffffdffccc99fddffffffffdfddf42f4cfffffff0ff0ef02f4ef88f8cf53fddf10f0cfff",
  "f7df22f2ef02f0cfffffff19f1ff11f1ff0ff4dff8f8cfccfccfffffff30ffcf44f5cfffffff8ff8ff88fc",
  "eaffffffccfcec40f4e862f2f6ffffff44f4efaafafb51f9f198ffe8ffffff00f0f802f8e0ffffff99f9f9",
  "99f9f91ff1f1f8f8f088f8e8fff0e523ffffeaffeaffffff8ff8eag12/ccfcddd9fddf2af2f22ff2ef0ff0",
  "cf88f8c87bfbf31af0cff9fbd30cf0c84ef4c4ffffff3ff3ffffffff0ff1c5f8f8cf99f9f91ff0c4g18/8f",
  "f8c8fcfddffffffffcfcccf0f4c8fffffff0f0eff2f2eff8f8c8f1f9d1f2f2f2f3f7f3fcfac8f2f0c0ffff",
  "fff9ffd9f1f1f1fff4c5f8f8c0f8fad8fffffcf0ffeffff5c0g10/c8eaffebffffffeeffee62f7ef32f3f2",
  "32f3ef22f3efffffff73fbf33ff3e2f7f3f32af3ea6ff7eg13/b3fbf36ff3effafbf2aaffea3ff3e722ffe",
  "f62ffe2ffffffbffbeaaefeebffffffeeffeeeaffeaeefefefaffefaafbffaafaeafbfffbfefaebfffbfbf",
  "bfaeaaefaeafffffffbfbfbbbfbfbaffaebfafaeafefeeeffffffaaffeg13/affaeaccfcefffffffccffec",
  "64f4ffeefeff55f5ffd5fffffcfcec75fffd54f4edfff7ff55f5fd46f4fcffffff5df5ff55f7fd4ff4edfc",
  "fcecdefcec5ff4ec66ffef4cg16/88fcceffffffccfccc40f4dc22f2f622f2ef00f0cf88f8cc51ffd512f0",
  "eff9f3d700f0cf2ff2e6ffffff19f1df1ff1d50ff0c5f9facfccfccc9ff0c4f1ffdf44ffc4ffffff8fffcd",
  "a8fccbfffffffdfddd64f4cd22fff322ffeff0f4eff9fddfffffffb4f4c1f1f7d323feeb2ff5c1ffffff39",
  "f7d131f5d12ff6e3f8fed1a8fcc93ff4f531ffdf6cf5cfffffffaffcc9g12/edfccd62fcc922f2ff20f0ef",
  "f0f4cfa8f8c971f9d173f5d1f3f3ff24f0e922f0c1ffffffb9f9d9b1f1d12ff0c1f8f9f1ecfccd7ff5c520",
  "ffcf75f5e5ffffffaff8e9ecfcdeffffffccfcdc40f6dfffffff00f0ff00f0df88f8d8f1f9d154fcd4f3f3",
  "f302f0fa02f1d2ffffff1ff3d111fff10ffff1f9f8f088f8df5ff4d420ffdff2f7faffffff8ffaf9fefffa",
  "ffffffeeffef66ffeaf6f3f2eefbef26f3efaefbfa7ffbfffffffff7fbf3feffee26f3f3g12/37f3fbffff",
  "fffefbe2befbea7ff7ef2fffef66f7e2ffffffaffbeaccfccaffffffccfdccf5f4c866f2ff64f0ef45f1cf",
  "fffbfb75f9d1fffffff5f3db44f0ca66f8c0ffffff5df5df5dffd14ff0c1fef8cfccf8c85ff4ccfeffef44",
  "f5c0g156/aafefaffffffeefeee62f6ea22f2f266f6ef22faeffffaeaffffffbffaeaf3f3f3f2faea2ff2f",
  "2ffffff3bf3f377f7f7fffffffafae2fafafa3ff2e622ffef62ffe2ffffffaffeeag156/dffffdffffff33",
  "f7f713ffff37f3ff9bfdfd53f9f593f1fdf3f3f713f1ff33f7f7ffffff3bf1f513fff51ff5fdfbf9f59bf9",
  "fdfff9f53bffff53f5f5g24/ccfcfd44f4dd62fff3f8f8ff60f2dfc8f8d951f9d150f0d1f1f3f340f0dbc2",
  "f0d1ffffff59f1f1d9f9d9fff1d1f8ffd1f8f8d95fffd570ffff4ff5f5g10/d98efccaffffffccfcccc8fc",
  "cfffffff44f5ef00f4cffffcc8ffffff10f4c4fff7d300f4c802f6c2ffffff59f7d111f5d12fffcdf9fdd1",
  "8fffc89ffcfc20ffcf40f5c1ffffff8ffcccg15/cccf0fcccf2f2f6f0f8fff8f0eff8f8ccf1ffd5f4f2c4f",
  "7f7d7f0f8ecg13/df1dff1f1d7fff0c5f8f8c4ffffcffffffff4ffcff4f5e4fffffffff8cca8fcceffffff",
  "effcecf8fcc822f2f22ff0eff6f2eff8f8d971f9f1f0ffd0f9fbdb38f0e822f2c0ffffff3df1f131f1d96f",
  "f0c1f9f8c0f9f9f9bffaee20ffcf60f5e0ffffffaff8c88afcceffffffcefceccff4fde2f2ff82f0ef86f8",
  "cf9af8ced3f9d5d6f0f4f3ffdf82f0cc82f0c4ffffff9bf1d5d7f5d58ff0c5fafaef8affce9ff8cce6ffcf",
  "c6f5c4ffffffcffcdc88ffcaffffffccffccf8ffc822fff600ffef00ffff88ffc873g11/1ffd708ffc8g12",
  "/1dffd1ffffff0fffd1f8ffc088ffc81fffc420ffcf40ffc0ffffff8fffc8affeeaffffffefffee62f6eb2",
  "2f3f2eafbef2ef2efaafeeaffffff72f2e2f3f3f3f2f2ea76fee6ffffff3bf3f333f3f3fff3f3fafaefaaf",
  "aea3ff2eef2ffef62ffe2g12/eefeefffffffeffefefffffff2f2f2e2f2ef6ff2efeafaea7bfbff72f2e2f",
  "3f3f362f2eff2f2e2ffffff7bf3f373fff36ff2e3fafae2eaffeafff3ef7fffef62f7e2fffffffffaea9df",
  "fdbffffffccfedcc4f6dc26f2f60ff2ff04f2df9ffaf855fbd1fffffff5f3d304f2d846f6f6ffffff1df7d",
  "315f3d10ff6d1fefaf28cfad81ff2dff4ffdf44ffd8ffffff9ffbf9"]

/-- Packed bitset 25 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask25 : Nat := sunMask% [
  "88fcdfffffffcffcdfcffcdf22f2ffffffff00f0df88f8df51f9df32f2fff1f3df11f1df02ffdfffffff19",
  "f1dff1f1dffffffffdfddfffffff9ff8df20ffdf40f5dg25/ccfccc40f4c822f2f20ff0ef22f2efffffff5",
  "1f9d110f0c0f1f3d322f2ea02f0c0ffffff5df5df11f1d10ff0c1f8f8c0ccfccc1ff0c420g19/aea8ffcca",
  "ffffffddfddf40f4caf3f3f300f0ef00f0cf88f8caffffff10f0c2f1f3d300f0caf2f0f2ffffff19f1d311",
  "f1d3fff0c3f8f8f2aafaea1ff0c6ffffff62f7efffffff8ff8ca8cfccaffffffddfddd44f4cc26f2f204f0",
  "ef04f0cf8cf8cf55f9d154ffc4f5f7f7ffffff06f0c0ffffff1df1d115f1d14ff4c5fdf9d18cf8c81ff0c4",
  "24ffcf44f5c0ffffffcffccc99fddfffffffddfddf40f4cfffffff0ff0ef00f0cf88f8cf51f9df10f0cfff",
  "f3df22f2ef02f0cfffffff19f1ff11f1df0ff0cff8f8cfccfccfffffff20ffcf40f5cfffffff8ff8ff88fc",
  "eaffffffccfcec40f4e822f2f2ffffff44f4efaafafa51f9f198ffe8ffffff00f0e802f0e0ffffff99f9f9",
  "99f9f91ff1f1f8f8f088f8e8fff0e422ffffeaffeaffffff8ff8e8g12/ccfcccd9fddf2af2f22ff2ef0ff0",
  "cf88f8c87bfbf318f0cff9f3d308f0c84ef4c4ffffff3bf3ffffffff0ff0c1f8f8cf99f9f91ff0c4g18/8f",
  "f8c8f8fccffffffffcfcccf0f4c8fffffff0f0eff2f2eff8f8c8f1f9d1f2f2f2f3f3f3f8f8c8f2f0c0ffff",
  "fff9ffd9f1f1d1fff0c1f8f8c0f8f8c8fffff4f0ffcffff5c0g10/c8aaffeaffffffeeffee62f7ef22f3f2",
  "22f3ef22f3efffffff73fbf33ff3e2f3f3f322f3ea6ff7eg13/33f3f32ff3effafbe2aafbea3ff3e622ffe",
  "f62f7e2ffffffaffbeaaafeeaffffffeefeeeeafeeaeefefefaffefaafaefaafaeafbfbfbbafaeafbfbfbf",
  "afaeaaafaeaffffffbbfbfbbbfbfbaffaebfafaeaeefeeeffffffaaffeg13/affaeaccfceeffffffccfcec",
  "44f4efeefeff55f5ff55fffffcfcec55fdfd54f4ecfff7ff55f5fd46f4fcffffff5df5fd55f5fd4ff4edfc",
  "fcecccfcec5ff4ec66ffef44ffeg13/88fcceffffffccfccc40f4cc22f2f622f2ef00f0cf88f8cc51ffd51",
  "0f0cff1f3d700f0cf2ff2e6ffffff19f1df1ff1d50ff0c5f8f8cfccfccc1ff0c4f1ffdf44ffc4ffffff8ff",
  "fcca8fccbfffffffdfddd64f4cd22fff322ffeff0f4cfb9fddfffffff30f4c1f1f7d322f6eb2ff4c1fffff",
  "f39f5d131f5d12ff6e3f8fcc1a8fcc93ff4f531ffdf64f5cfffffffaffcc9g12/ecfccd60f4c922f2ff20f",
  "0eff0f0cfa8f8c971f9d131f1d1f3f3ff20f0c922f0c1ffffffb9f9d931f1d12ff0c1f8f8f1ecfccd7ff4c",
  "520ffcf64f5c5ffffffaff8c9ccfcdeffffffccfcdc40f4dfffffff00f0ff00f0df88f8d851f9d154f4d4f",
  "1f3f300f0d802f0d0ffffff1ff1d111fff10fffd1f8f8f088f8df5ff4d420ffdff2f7f2ffffff8ff8d8fef",
  "feaffffffeeffef66f7eaf6f3f2aefbef26f3efaefbea77fbfffffffff7f3f3eeffee26f3e2g12/37f3f3f",
  "ffffffefbe2aefbea7ff7ef2fffef66f7e2ffffffaffbeaccfccaffffffccfcccf4f4c866f2ff44f0ef44f",
  "0cffffbfb55f9d1fffffff5f3d344f0c846f0c0ffffff5df5df55ffd14ff0c1fcf8cfccf8c85ff4c4f6ffe",
  "f44f5c0g156/aafeeaffffffeefeee62f6ea22f2f266f6ef22f2effffaeaffffffbffaeaf3f3f3f2f2ea2f",
  "f2e2ffffff3bf3f377f7f7fffffffafae2fafaea3ff2e622ffef62f7e2ffffffaffaeag156/dffdfdfffff",
  "f33f3f713ffff33f3ff9bf9fd53f9f513f1f5f3f3f713f1ff33f3f7ffffff1bf1f513fff51ff1f5fbf9f59",
  "bf9fdfff1f533ffff53f5f5g24/ccfcdd44f4dd62fff3f8f8ff40f0dfc8f8d951f9d150f0d1f1f3f340f0d",
  "942f0d1ffffff59f1f1d9f9d9fff1d1f8ffd1f8f8d95fffd560ffdf4ff5f5ffffffcfffd988fccaffffffc",
  "cfcccc8fccfffffff44f4ef00f4cffffcc8ffffff10f4c0fff7d300f4c802f4c0ffffff19f5d111f5d10ff",
  "fc1f9fdd18fffc89ffcfc20ffcf40f5c0ffffff8ffcc8g13/cfcccf0f4ccf2f2f6f0f0eff0f0cff8f8ccf1",
  "ffd5f0f0c4f5f7d7f0f0ccg13/9f1dff1f1d5fff0c5f8f8c4ffffcffffffff4ffcff4f5c4fffffffff8cca",
  "8fccaffffffeffccce8fcc822f2f22ff0eff2f2eff8f8c871f9f1f0ffc0f9fbdb20f0c822f0c0ffffff39f",
  "1d131f1d12ff0c1f8f8c0b9f9f9bffaee20ffcf60f5c0ffffffaff8c88afcceffffffcefccccff4fca2f2f",
  "f82f0ef82f0cf8af8ccd3f9d592f0f4f3ffdf82f0cc82f0c4ffffff9bf1d5d7f5d58ff0c5fafaef8affcc9",
  "ff8cce6ffcfc2f5c4ffffffcffccc88ffcaffffffccffccf0ffc822fff200ffef00ffff88ffc873g11/1ff",
  "d300ffc8g12/19ffd1ffffff0fffc1f8ffc088ffc81fffc420ffcf40ffc0ffffff8fffc8affeeaffffffee",
  "feee62f6ea22f2f2aafaef22f2efaafaeaffffff32f2e2f3f3f3f2f2ea66f6e6ffffff3bf3f333f3f3fff3",
  "f3fafaefaafaea3ff2e6f2ffef62f7e2g12/eefeefffffffeefeeefffffff2f2f262f2ef6ff2efeafaea73",
  "fbf372f2e2f3f3f362f2eff2f2e2ffffff7bf3f373fff36ff2e3fafae2eaffea7ff2ef6fffef62f7e2ffff",
  "ffeffaea9dffdbffffffccfedc44f6dc26f2f20ff2ff04f2df8ffad855fbd1fffffff5f3d304f2d846f6f4",
  "ffffff1df3d115f3d10ff2d1fefaf28cfad81ff2dff4ffdf44ffd0ffffff9ffbf9"]

/-- Packed bitset 26 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask26 : Nat := sunMask% [
  "ffffdg11/dg23/dg29/dg17/dg203/cg35/cfffffdg11/d7g10/cg24/7ffffcg41/cecffeceg27/eeffffe",
  "cg17/dg13/6ffeefffffff5fffddbg14/bdffffbff5fffdf3g20/eceg160/effff7g17/6effffbfffffbg1",
  "7/afffffag29/bfffffbffffffeg40/edg16/eef8ffeg14/bffbdfffffffaffacccffeccg18/afffcdfffb",
  "effffbfbdg23/affeeag16/edfffffbg15/6eg12/1fffbg11/aecfff2e1g22/e5fffbe0fffffbg51/7g29/",
  "bffbffbffffffffaffbg29/bg14/7g23/bffbfffffeebg10/effffffbg12/bfffffaffeeg10/bfbg15/aea",
  "g27/beag30/affafaeffeeg11/eeg15/7g11/eeeffffff7g17/6ffefeg18/6fffefffffeeffffff7ff7ffe",
  "g23/bg11/cfffccfff7g11/7ff2ff6fffffedc5ffffdg12/affbcffff2e6ffffff5ff7dfffffffeffeedff",
  "ffcg10/eceg18/afffcfbfffdbg33/6ffffffdg19/affeg14/7ff7d5g16/d7ffffff7ff6g41/eeffffffbf",
  "ffffffffeffffffffeffaebfffbg14/affaefefffebg12/bffffbaffaebfffbg12/efbg17/affaebeffede",
  "g10/dcfff7g14/2g14/bf9ffffdg10/afe2ffbdaffffff7ff7ffffffffeffff9fffff8fffbffffffffeg20",
  "/afbfffffbg30/2ff7effffbfa7ffbg18/ee7ff7f7g12/3ffffbfffffffffbeg10/7ff3g17/affbefcffef",
  "ag30/cg14/bfbg15/bff6ffbf2ffffff5fffff7ffff3fffffffffbfffffbfbg174/effefag27/6g38/7ffe",
  "f2ffffff7ff7f77g16/afffffbffffff6g17/effefag156/dffffdg18/3ff7fffffffdfffbf5g15/bff3ff",
  "7f7ffffff7ff7f7fffff73ffffffffbfdfffbfffffff7g45/7g14/7ff7fffffbfbffffff7ffbg11/bg29/b",
  "fffffff3fffbfb7ffff77g22/beffeceffffffeffeccg21/7dffffecfffffff7ffff7g12/4ff6cfffffff5",
  "ff7d5fffff76fffddg12/dfffff7g20/ecg150/effffffeffefcg15/6fffff6g13/1fffff3ffffffbffefc",
  "affbf3g12/bffffbeffbfffffbf2fffffbfffffeag17/affbfa8ffeg41/effdg20/aff9g23/bffbfffffbg",
  "14/eg20/effcg35/afffffcfffff7g17/eg17/7g29/7fffff3g17/ag26/7g17/7g17/bg19/7fffffffff7f",
  "7fffff7fffbg17/7g26/effeg13/eg15/6ffefffeffffeeg19/effeeffff6f6ffffff7ffff77ffff77fffe",
  "7g18/7g23/9ffffbffffffeffffcg18/2fffff9ffff95g17/afffff6g11/dfffff7ffff72g10/2fffffb5g",
  "23/bfffff"]

/-- Packed bitset 27 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask27 : Nat := sunMask% [
  "g383/7g47/efffffeg66/6g11/7fffffbg29/3g22/eg485/3g17/dfffff3g29/1g102/bg47/7g23/bg10/b",
  "g17/bg12/bfffffeg16/bg17/ag66/eg46/effffff7g17/6g47/eg107/5g11/eg22/eg18/afffffbg65/bg",
  "22/5g17/7g78/eg29/eg23/eg41/eg41/3g70/bg41/bg30/7g35/7ffff7g12/bg29/3g17/bfffffcffffeg",
  "66/effff6ffffffdg10/7g192/effffeg71/2g42/6g17/effffag216/3g11/7g95/7g70/3ffffff7ffff77",
  "g22/beg53/7ffff7g29/dfffff7eg23/7g172/eg47/3fffff3ffffffbffffdbg17/bfffffeg10/7g11/eag",
  "23/ag71/9g47/eg23/dg35/bg11/7g89/ag82/7g11/7g54/eg76/6ffffff7ffff7fffff7g24/7g167/"]

/-- Packed bitset 28 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask28 : Nat := sunMask% [
  "g88/dg257/d7g35/7ffffdg115/7g11/5ffffdbg315/eg222/5g17/dg34/e5g90/bg11/bg47/7g23/bg28/",
  "bg35/bg17/ag29/ag82/eeffffff7g17/7g33/eeffffff7g76/cg70/eeg22/efbg65/bg22/5g17/7g112/e",
  "g41/eg23/eg54/bg18/7ffffeffffff7g22/ag84/7g23/7ffff7g12/3g15/eg31/bfffefdg71/7ffff6fff",
  "fff5fffff7ffff7g264/7ffff2g12/7g16/ag227/dfffff7g18/7ffff7ffffff7ffff7fffff7g11/dg11/7",
  "g78/7g52/3fffffb7ffff7g70/eg12/7g16/cg12/5fffff7g46/cg198/1fffff3ffffffbfffffbg34/2g11",
  "/ebg71/dg23/bg71/dg47/7g35/7g53/bg82/7g11/7g100/eg30/6ffffff7ffff7fffff7g48/dg41/dffff",
  "d5g23/7g11/dfffff7ffff7bg10/3g36/"]

/-- Packed bitset 29 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask29 : Nat := sunMask% [
  "g292/dg41/dg11/d7g35/7g46/dfdfffceg52/dg13/7g17/bg15/dfffffff5fffdg23/deg322/eg71/eg90",
  "/5g52/e4g90/bg11/bg47/7g23/bfffffffffebg17/bg18/bfffeg12/bg17/bg28/eeg35/eg47/eg59/eg8",
  "3/cg29/7g41/eg24/bg45/dg19/bg39/d7ffffff7g52/bg23/bg18/bg23/bffffbbg105/dg13/7g34/eg41",
  "/bg42/7g23/7ffff7g12/3g15/eg31/bfffefdffffag84/7g22/bg179/ag66/7ffff3g12/7g16/eg35/ag1",
  "91/dfffff7g18/7ffff7g17/77g10/dg11/7g78/7g59/7g33/deg53/7g16/dg65/dg150/eg47/1fffffbff",
  "ffffbfffffbg34/2fffffbfffffeg18/bffffa9g47/dg23/bg119/7g89/bg82/7g112/eg30/7g17/77g47/",
  "dg47/5g23/7g17/7ffff73g10/2g30/bfffff"]

/-- Packed bitset 30 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask30 : Nat := sunMask% [
  "g383/7g47/efffefeg27/eg38/7g17/bg29/bg22/eg183/7fffffbfffffbg289/5g17/dfffff7g23/7ffff",
  "f5g87/bffbg11/bg47/7g23/bffbfffffefbg17/bg12/bfffffaffeg13/bg17/bg60/affbfffffeg29/7g1",
  "1/efeffffff7g41/7g10/effffff7ff7g74/5ffffdg23/7g39/efeg18/ag10/bg60/bg40/7ffffff7ff7g4",
  "9/bg42/bg10/bg12/bffffbbffffbg18/bg17/bffffffffefeg30/2g14/bf9g15/efeg24/effffbfffff8g",
  "12/eg20/bfffffffbg30/bff7fffffbfag23/e7ff7f7g12/3ffffbg21/7ff3g17/affbfffffefag30/dg14",
  "/bfbg23/bg12/7g200/efag27/eg43/3g12/7g29/7g17/effffag195/bg20/3ff7g20/7g83/7ff7fffffbf",
  "bg51/bfffffff3g11/7g23/bfffeg35/7fffffeffffffff7ffff7g12/5ff7g20/eg23/7g172/eg33/6g13/",
  "1fffff3ffffffbffefcbffff3g12/bffffbeffbfffffff6g11/eag26/eg41/effdg20/eff9g47/eg59/aff",
  "fffcfffff7g89/ag44/7g37/7g21/bg47/eg29/7ffeffffffffeg20/effffffff7f7g12/7ffff77ffff7g1",
  "8/7g167/"]

/-- Packed bitset 31 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask31 : Nat := sunMask% [
  "g46/dfffffdg53/dg23/dg179/eeg34/d7g35/7g22/deg22/cf9g22/eg10/efffffffdfffcfdfffffffffd",
  "dg16/cg13/bg15/dfffffefdfffdeffffff5fffdg11/ddg166/eg89/eg65/eg30/7g30/dfffffffffeffff",
  "fffdg52/eg28/d5fffff7g46/c4fffffeg16/dg43/7g23/3g11/3g41/bfffef7g11/7g11/bg28/ag22/ebg",
  "11/bfffffbg10/eag18/bfffffffffeeg34/eg48/effffff7g22/eg18/7g10/effffff7g52/eg23/cg17/7",
  "g47/efffffeg23/dbg64/73fffffbg23/3g10/7ffffff7g51/eg11/eg11/e9ffffd1ffffd1ffffffbfffff",
  "ffffcg13/bffff3bg10/9ffffefffffd7g22/eg47/defffffbffffdg13/bffffag12/7fffff3g10/abg29/",
  "bffffbg90/3g15/e2ffffea7g23/bfffefdg65/7g10/dg12/7ffff7g17/eg12/5g191/7g28/bg17/eg12/7",
  "ffff7g11/ag35/bg191/dfffff5g11/77g28/75g10/dg11/7ffffff5g63/ddffffff7fffdg36/bg10/d1ff",
  "fffb5fffd7g23/9g22/eg23/eag10/d5fffff7g10/dbg52/dg11/cg23/eeg22/effffff7g11/7g29/7g10/",
  "e6g83/bfffff1fffff1ffffffbfffffbg34/2fffffbfffffeg18/bffff9g42/dfffdfdfffdg19/bfffdg19",
  "/bg17/dfffdg23/df9g29/7g17/7g47/9g11/bfffffdg11/5g11/bg59/7g22/eg12/3ffff7g12/bffffe7f",
  "fffeffffff7g63/eb7g16/77fffffffffeag17/37g15/eg31/9g22/effffff7g17/5fffdg19/dffffeg12/",
  "7ffff71g16/effffdg11/dfffffffbffffd"]

/-- Packed bitset 32 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask32 : Nat := sunMask% [
  "g346/dg59/deg24/dg57/dg17/dg13/bg15/dg35/dg395/eg90/5fffff7g46/e4g90/3g11/bg47/7g52/bg",
  "22/eg12/bfffffbg11/bg28/eeg83/effffff7g52/effffff7g76/cg71/eg24/bg65/bg124/dfffff5ffff",
  "dg17/dg18/7g11/dg10/d7g22/eg54/bg18/bffffbg29/ag126/3g15/eg31/bfffefdg89/7ffff7g282/7g",
  "16/ag227/dfffff5g11/77g28/7g11/dg11/7g78/7g52/3fffffb7ffff7g70/eeg11/7fffff7g10/dg65/c",
  "g198/1fffff3ffffffbfffffbg34/2fffffbfffffeg18/bg77/bg23/bg47/9g47/7g65/dg23/bg59/7g59/",
  "7g75/eg18/77g10/bg17/3g48/dg47/5g41/7ffff79g47/"]

/-- Packed bitset 33 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask33 : Nat := sunMask% [
  "g432/bg57/ddg16/dg29/dfffffeg13/7fffdg269/eg137/eg89/d5g52/c4g22/dg43/7g81/eg13/7g40/b",
  "g35/bfffffbg11/bg28/eeg83/eg59/effffff7g76/cg17/7g47/eg30/bg65/3g40/7g83/dffffd5ffffdd",
  "g16/dg18/7g11/dffffefffffdg23/eg73/bg161/7g15/e2ffffef7g23/bfffefdg89/7ffff7g17/eg12/5",
  "g191/7g28/bg30/7ffff7g11/eg227/dfffff7g11/77g28/7g11/dg18/5g75/dg47/dfffffff7fffdg72/b",
  "g11/dfffff7g10/dbg52/dg11/cg54/7g11/7g29/7g11/6g89/1g18/bg34/2fffffbg24/bg47/dg101/9g2",
  "9/7g17/7g77/7g130/eg12/7g63/eg18/7g11/bg17/3g48/dg29/7g17/7fffdg19/dg23/9g33/dg13/"]

/-- Packed bitset 34 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask34 : Nat := sunMask% [
  "g311/eg71/7g48/bg22/eg22/dg11/ddg46/dfffffefffffdg419/eg89/d5g52/c4g66/7g77/bfffff7g23",
  "/bg28/ag35/bg17/bg28/eeg34/eg48/eg59/eg83/cg96/bg65/7fffffbg23/3g94/9ffffd1ffffd9g30/b",
  "ffff3bg10/dg108/bg23/3g11/bg29/bg95/3g15/e2ffffea7g23/bfffffdg65/7g10/dg12/7g22/eg204/",
  "7g28/bg30/7ffff7g11/eg227/dfffff7g42/5g10/dg82/dg11/dg55/7fffdg47/eg24/bg10/ddg82/dg24",
  "/eg29/7g41/7g11/7g83/bfffff1g18/bg34/2fffffbg24/bg47/dg75/dg23/df9g29/7g17/7g59/bg125/",
  "3ffff7g94/ebg29/bg17/3g48/dg22/eg24/7fffdg19/dg23/1g41/bfffff"]

/-- Packed bitset 35 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask35 : Nat := sunMask% [
  "g46/dg59/dg239/d7g35/7g48/dg22/eg34/ddg16/dg29/dfffffffdfffdg24/dg322/eg71/eg90/5fffff",
  "7g46/c4g66/7g35/bg47/7g23/bg28/ag22/eg12/bg17/bg29/eg83/eg59/eg59/eg23/cg95/dbg65/3g29",
  "/3g94/9fffff1ffffdfffffffbfffffffffdg13/bffff3bg10/dg11/7g70/dg11/dg13/bg23/bg41/bg95/",
  "3g15/e2ffffff7g23/bfffefdg65/7g23/7g227/7g59/7g16/eg35/bg191/dfffff5g12/7g29/5g10/dg11",
  "/7g78/7g59/7g51/eg24/ag11/5g16/dg65/cg198/1g12/bfffffbg34/2fffffbfffffeg18/bffff9g42/d",
  "fffffdg23/bfffdg19/bg45/dfdg29/7g17/7g65/dg23/bg59/7g35/3ffff7g18/7ffffeg70/ebg29/bg17",
  "/3g48/dg22/effffff7g17/5g47/1g41/bfffff"]

/-- Packed bitset 36 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask36 : Nat := sunMask% [
  "9dg22/bbg17/9ffdfdfffdffbg10/91ffdg20/9ffdg11/dfffffffbg41/ddffdff5fffcffffff7g17/55ff",
  "dg13/7fffffdffffdg13/dffdg18/e7fffdeg29/bffffffdg16/bg12/9ffffbg11/bg17/bg12/5g17/bfff",
  "fbg30/dfffceg11/dfffffcfffffeg12/dfffcg11/ccg17/dg18/5ffffdffffdfffffef9fffdeg23/c99ff",
  "dg11/dfffffdfffffff1g11/99ffdffbg22/9bg22/5g48/bfffbg13/7fff9f7g23/3fff9fbfffdfffffff3",
  "fffffffff9g13/bfff9fffffdfffffbg55/9fffffffffeffffeffffffffbffeefbfffffbffeg11/effffff",
  "dg23/dffffeffbfffffffffeg22/ecfdffdg26/dg17/dffddfffffefffffffdffcffffffdg23/dffffccg4",
  "0/eg11/eg13/7fffeg13/7ffffbfffffaffffffbfffeg19/bfffff7g11/bfffff3g23/bffffbffffebg10/",
  "effbfffbg10/efffffffbbfffbg10/ebfffffffbfffffffffbg12/bbfffbbffffbg36/bfffebg17/eg29/e",
  "g59/eg41/eg11/cf9fffffffffefbg15/cfffffffbg11/bg75/dbbg22/33fffffbg34/33ffffbg17/bbfff",
  "f3g60/dffdff7ffdffffffffdg10/bdfff9f5ffd9ffffd9ffffffb5ffffbffffbg12/bdfff9bffff9fffff",
  "dg35/bg16/dffbffdg20/bffdffbffdfffffdffffffff3ffffdg23/1g11/bbg28/bg10/ag13/7fffff7fff",
  "bg17/eg22/eg19/3g15/eaffffea7g23/bg21/dcffffdc7fffff7g17/7g17/5fffdffffffdg12/5fffdfdf",
  "fffdg11/eg174/bbfffag10/eef7fffa3ffffa7g16/ag10/eag12/bg17/7g15/eefbffff3ffffeg22/eag1",
  "56/dffffdffffff77g16/dffffd7g10/dffffff57g22/dfffff5ffffdg55/dfffff5ffdf77fffffdg14/df",
  "75ffdffdffdfffffffddg22/ddffdg19/5fffdg25/9fffdaffffffddffddffffcfffffffdg15/d8fffffff",
  "bffccffffffddffcf9bg16/19ffdf3fffffffffddffffff9g27/ccg16/ddfffffcfffffeg17/dffffddfff",
  "fdcg34/dffffffdg40/dcg17/cf9fff8fffffebg12/bfffbf9fff9g12/bfffffbbg17/9fff9fffff9fffff",
  "afffffbbg23/bffff89bffceffffffdfffecg12/9fffefffffff9bfffed3ffddfffffefffffff3ffdfbfff",
  "fdg12/dfffddbfffffffffefffffff9fffdeg22/dcd9fffbg10/ddf9fff977ffff19ffeg13/77g16/3fffe",
  "g25/9ffff9fffffdbbffefbfffdg19/bffff9bfffeeg10/eef7ffef33fffeffffefffffffbbffeafffffff",
  "bffeafffffff3ffeg19/3bfffbfffffbg12/3ffffeg49/bfffafbg14/ebfbg17/7ffeffbg21/bfffffbg64",
  "/dc7ffffeg18/7fffd9g16/dfdg17/dfffdd1ffff9g36/bffffd"]

/-- Packed bitset 37 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask37 : Nat := sunMask% [
  "fdg41/9ffdfffffdg17/dg20/bg14/dg56/7g10/7g41/dg41/7g173/dg22/eg18/dfffcg11/ddg46/dffff",
  "fef9fffdeg23/dg145/bg17/7g35/bg35/bg71/bg14/eg20/bg50/effbg32/effdg50/ddg16/cffffffdg2",
  "8/ccg66/7g83/3g48/bfffbg18/bbfffbg11/bg17/bg12/bbfffbg46/eg48/eg59/eg83/cg95/dbg65/7ff",
  "fffbg23/3g94/9ffffd9ffffd9g30/bffffbbg10/dg82/dg11/dg13/dg23/9g66/7g50/eg19/3g15/eafff",
  "fea7g95/5g10/dg12/7g22/eg175/bg28/7g28/bg30/7g16/efbg220/dffffdg18/5g29/5g66/7g26/df7f",
  "ffdffdffdfffffffdg47/5fffdg47/eg24/afffffffbfffdg13/bg17/bg14/ddg34/cg164/bfffag19/bff",
  "fbfffff9g18/bbg33/afffffbbg28/d9g41/9fffffdfffdg17/dfbg41/9fffdg23/dff9g17/bg10/7g17/7",
  "g60/bffffbg63/efffffffbbg11/bg14/eg19/3g23/3ffffeg70/ebg22/effbg21/bg71/eg24/7g47/1g47",
  "/"]

/-- Packed bitset 38 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask38 : Nat := sunMask% [
  "g43/dg47/9g71/7g10/7g41/dg41/7g71/dg47/5g76/eg72/7g17/bg28/dg145/bg89/bg71/bg89/bg35/d",
  "g75/dg29/cg66/7g22/bg54/bfffffbg23/bffffbg23/bg53/bg12/bffffbbg94/eg59/eg83/cg95/dbg71",
  "/bg17/bfffff3g66/7g23/dfff9fffffbg36/bdfff9bg10/dg35/bg72/dg23/1g11/bg29/bg24/7g87/aff",
  "fffa7g23/bg293/bbg28/7g59/7g16/efbg220/dffffdg42/dfffff5g66/7g28/7g42/dg99/bg25/bg17/9",
  "g15/dg199/bg52/bg18/dg22/bg23/bg149/dbg17/bg10/7g17/7g47/9g11/bbffffbg119/3g100/bg47/b",
  "g71/eg24/7g23/dg17/dfffff1g41/bfffff"]

/-- Packed bitset 39 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask39 : Nat := sunMask% [
  "9g42/bffffdg42/9g22/bg101/dg41/7g34/bg36/dffffbg42/5g22/bg53/cg18/dg53/5ffffdg12/bg28/",
  "c9bg28/dg11/bbg28/9bg22/5g48/bfffbg47/bg37/bfff9fffffdfffffbg55/9g89/bg111/dg23/dfffff",
  "dg66/7g59/bfffff7g11/bfffffbg34/bg13/bfffbg53/bg12/bbfffbbffffbg89/eg59/eg41/eg13/dg11",
  "/bg15/cg95/dbbg29/bg40/bg17/bfffff3g94/9fffffbg36/bfffffbffff9fffffdg108/dg23/1g52/ag1",
  "01/afffffa7g317/bg29/7g16/eg42/7g18/bffff3g28/eg186/dffffd7g41/dfffff5ffffdg61/dg71/dg",
  "52/9ffffag24/dg16/bg24/bbg16/39ffff3g10/dffffffbg28/cg23/cg23/dg53/dg41/cg19/dg10/bg12",
  "/bg28/bg18/9g22/bg30/bfffeg37/bfffeg95/cfbfffbg13/9fff9g77/9fffffdfbg33/dfffffeg84/7g8",
  "4/bg15/bg47/bg71/eg24/7g23/dg17/dfffff1g47/"]

/-- Packed bitset 40 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask40 : Nat := sunMask% [
  "9g23/bg18/9ffffdffffffbg10/dbg23/9g22/bg41/ddg34/5g23/dg40/e7ffffeg29/bffffffdg16/bg12",
  "/9ffffbg29/bg12/5g17/bffffbg53/efffffeg12/dg16/cg17/dg18/5ffffdg12/9ffffeg23/cg43/9g29",
  "/bg71/bg23/7g23/3fffffbg11/bg23/bg71/bg23/bfffffbfffffbg53/bg35/dg29/dg17/dg27/dg23/df",
  "ffffcg66/7g28/ag48/bfffffbg34/bg13/bfffbg18/bbfffbg11/bg17/bg12/bbfffbg65/eg29/eg59/eg",
  "41/eg11/dg13/bg15/cfffffffbg11/bg75/dbbg23/3fffffbg35/bg22/bbffff3g94/9g11/9g17/bg12/b",
  "ffff9bffff9fffffdg108/dg23/9g11/bg40/ag41/eg59/afffffa7g317/bg16/efffffe3ffffeg17/eg11",
  "/eg12/bg17/7g18/bg203/7g16/dffffdg18/dg23/dfffff5g60/dg35/dfffffdg10/dg24/dg52/9g29/dg",
  "16/8fffffffbfffcg12/9bg16/b9ffff7g10/dffffff9g28/cg29/eg17/dg53/dg41/cg30/bg12/bfffff9",
  "g22/bg18/dg22/bg78/7g95/9fffbg13/bfffbf7fffff9g17/7g51/9fffffdfbg33/dbg23/33fffeg12/bb",
  "fffbfffffffbfffbg30/3bfffbfffffbg71/afbg15/bfbg45/bg71/e7ffffeg18/7g41/dffffd1ffffdg41",
  "/d"]

/-- Packed bitset 41 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask41 : Nat := sunMask% [
  "fdffdg11/dfefffffbbg16/89ffdfd9ffffbbg10/9fffdg20/bg14/dfffffff9fffdfb9g37/dfeebfeeae3",
  "faf2fffaefffffefffffff51f9f55ff8f0g16/dg14/3fff35ffdd1fff9c0effeee7fffd461g19/afeffffd",
  "bg19/3fbf3fff1fffdffdff9fbdbg21/5dbf3fff3g13/3f3f3fff1d3fffbfffbfbfbg27/ddffffccag12/e",
  "ffefeaffbfa5ff8ef8fffffcffbcffffff75fffc4g12/7ffff5g12/bffbfb4ffcc5fff9d1effaeb1ffbd5a",
  "g20/cccg16/df7ff6ffffffff5ff2ef3fffef99fbff53g22/33ffdg13/33f3fffff7fffffacffffeefffff",
  "fff1g19/ag23/7fff7f7g14/bbffffd3fdfffbg10/9ff5g21/bffffdff5fffffffffbg31/dg14/effefffb",
  "ffffabfafafffaef8fffff89fbecfbfbfffbfaefffffff9ffff9dffffdg18/8ffbedfffaeffbfbff9ffbfc",
  "g21/eeefdfdg11/ccg14/dfceg12/dfdfdfdfff6g11/eccffffd5g21/5d5fffcc4fffefefffffdfdg27/bg",
  "15/7ffffffff7ff3ffbg11/7ffbf33ff3f3ffffffbffffbg33/bfffffffb3ffff77g20/bfffffeebg10/ef",
  "ebffebeffeffffffefbfffffabfbeffffffbffffebg17/bg12/bbfbfbeffeeffffafffffeeffffffffbg19",
  "/aeffffcffffffffcdfffeffffffefffff55f5ffddfffffffffe75fffd55f4fdffffff5ff5fdd7fffdg18/",
  "5ffffdfffcfcfffefe7ff6ff77g23/9fceeffffffeffdcd7ff7ffabffff7ff6ef1dffffefffccffffff7bf",
  "2efffffff0ff4cf3ffff7g12/3ff3g11/acfffffff9ff2d7f9g21/df9fdfbfffffffdfddfefffefe7fff7f",
  "fffeffdffeg14/5f4c7ffffff2fffebg18/b3f7fb2ff6f3fffed3ebfeeb3ff6f735g37/dddfffffbffffff",
  "fff9ffffffdffffbd9fff9fffffddfffffffbffdf9ffffd9g12/bffffbbff9d9fffdfdg12/bg20/9fdg12/",
  "cdffdc6ff6ffffffff5df4ff0fffdfffffdffdf9f5fdfcd4ffffff0ffcfe1ffff7g18/8ffff5fff8f6effa",
  "ffffffff6dg19/afdfffffag12/6fffeffffbfbffffef2fffefaffbfa7ffbg18/ee77fff7g12/37f3fbfff",
  "ffffffbe3fffbea7ff7ff2g20/beeffffdaffffffcfffccfffffaeg11/6fffcg12/9g12/4fffeaffffd9g1",
  "2/7fffffcfffc9g10/eag177/efafffffffffeeefbfeeabff6f27ff7ff3g20/eeeg12/3ffff3g12/77f7g1",
  "1/be6fbfffabffafe73g19/efeg156/dffffdffffffb3g10/3fffff9bfffdf3fdf7g12/1ff5ff33fff7g13",
  "/3fff71ff5fffffffffbfffffffff53g38/eff6ff6fff3g10/6fffffebfbff73fbff73f3g41/bfffffffff",
  "bfaffffffff77g25/efeffffffddfefcfffeg25/cffffff55fef4g12/57g17/7f7ff7g10/5ffffffdffefc",
  "7dg21/cg145/dffceffffffeffcecfffeeaa7f6fafff8efffffeffffbfbfdfdf9f5ffddffffffbff6fab7f",
  "ffbg12/b7f3fbeff1c9fffaeafffffbbffafea7g19/9fdfffccfffffffdffdffeff6ffeff2ffdff0efffff",
  "dffffbffd7fdffdffeffffffff8ff4dff7g17/7f7g11/aefffffff9ffadfe7g20/dff9ffdffffffffdffcf",
  "fbffefa3ffff77ffff2dffffa9ffef77g16/2fffeg35/dfebffef3fffff63g20/cfffffeag10/ee6ff7efa",
  "3fff2fffbef2fffefabffeaffffff73f3eg10/7ea77fff7g12/3ff3f7fff3f3fffbeffbfffbfffffff3g25",
  "/eeg22/efef7f6ef6fffefffffee7g17/6ff6eff7fff7g12/77fff77fffe7fffee6ffffeffff7ff7g35/cf",
  "fefceffefeaff3f65ff2ff4g11/5ffbf1g15/ef87ffff7g12/7ffbf30ff6f1fffaf2effafafffag23/bff"]

/-- Packed bitset 42 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask42 : Nat := sunMask% [
  "ffffdg11/dg25/8fffdg19/9fffdg43/bfffffbg40/eg15/effffffeg12/57ffff7g16/dg19/7fffd5g16/",
  "df6g27/dg28/7ffffffdfffffdg30/7g17/7ffffdg41/dffffefag27/eeg19/7g35/bffffbg15/bfb3ffff",
  "fag20/eeg17/dg17/efffffffdg29/3fffdg13/3g212/eg17/eefag35/dffffdg18/afffedfffffffffbff",
  "9g26/eeg54/dg17/dfffff7g23/5g63/7g44/bg47/3g26/bfffffefbg17/bg12/bfffffaffbfffffffbfff",
  "ffbg17/bg21/eg41/afffffeffffffffeffffeg15/7g13/effffff7g41/7g17/7ff7g72/ccg18/8fffcfff",
  "fff7g12/3g26/edg30/bg10/dg49/bg23/bffffb2ffef7g12/3ff7ffbg46/bg42/bg10/bg12/bffffbbg23",
  "/bg35/efffdcfff7g14/2fffffffffdffffffdg12/affefeg24/affffdfffffffffbffffffff6g20/affff",
  "fffag39/bfag22/eeg18/3ffffbg15/bfbfff7ff2g20/beg41/dg25/dg10/bg12/7g22/bg177/efbg71/3g",
  "35/bg27/eg158/dffffdg18/3fffff9ffffdfffff7g12/dfffff3ffff7g17/73g22/7g39/efffff7g14/6f",
  "fffffffbg53/bg11/bffffffff7g26/efeffffffdffefcg29/cffffff7ffff7g12/5g23/7g17/dfffff7g1",
  "71/deffffffeffeecfffffbfffffffffeefffffeg12/9ffffdfffffffbffefebffffbg12/bffffbeffbeg1",
  "2/bbffffeag26/eg62/affeg50/eg27/dg31/afffffefffeg19/efffeg43/3fffff7g21/cfffffeg11/eef",
  "ff7g14/6fffeg13/7g16/e7ffff7g12/3ffff7fffbg47/eg29/7ffefffefffffeg19/efffeffffff7g12/7",
  "ffff77fffe7g18/7g167/"]

/-- Packed bitset 43 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask43 : Nat := sunMask% [
  "g16/dg29/dg23/dg96/eg10/eg13/7fffff7ffff5g36/5fffd5ffffeeffffee7fffd6g28/dg65/dffffff7",
  "g17/7ffffdg41/dfffffceg17/eg34/ddg12/7ffffdg12/bg15/dfffffef1fffdg23/deg322/eg42/dg23/",
  "dffffeg35/eeg53/dg16/cffffff5g22/d5ffffccfffffeg84/7g11/bg47/3g33/ebg10/effffffbg18/bf",
  "ffeg12/bg17/bg12/bffffbffffeg11/eg48/eg29/eg59/efffffeg47/dg29/cg29/7g132/3g29/3ffffff",
  "fffdg53/dg30/9g10/dfffffffbfffffffffdbg12/bffffbbfffd9fffffdg52/dg29/dg11/dg13/7g23/bg",
  "52/ag16/eg25/7g21/eg19/3g15/ebffffea7g27/eg24/bg29/9g12/5fffffffffddg12/7fffffdfffc9g1",
  "0/eag179/ag10/eeg54/7g17/7g16/eg35/eg156/dffffdg24/9ffffdfffff7g12/5fffff3ffff7g18/1g2",
  "2/7g78/7g94/effffffdffffcg29/effffff7ffff5g12/5g23/7g10/dffffffdg189/ecffffeag10/eg12/",
  "bfffff9fffffdffffffbfffffbffffbg12/bffffbffffefffffeafffffbbffffeg28/dg43/dg21/dg43/9f",
  "ffdg29/dg11/dg31/7g17/7fffeg41/efbg33/eeg10/eeg16/eg19/7g15/ef7ffff7g12/3ffff7g94/eg19",
  "/7fffeffffff7g17/77fffe7g10/eg43/dffffcfffffeg24/5g23/7ffff7g12/7ffff71ffff1fffffaffff",
  "fag30/"]

/-- Packed bitset 44 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask44 : Nat := sunMask% [
  "g24/bg18/9g11/bg10/9g24/bg22/bg44/dfffffefefffeg29/dfcg36/dffdg13/e7ffffcg171/efag17/e",
  "bffbfag29/eg30/bffffb7g14/aff3ffbg23/eg20/7g11/5ff7ffffffff99fffffbg22/bbg25/7g41/bg23",
  "/7fff7g23/3fffffbg43/5fffffffffbg53/bfffffffffeg13/9fffcfbfffffbfbg19/dg21/bfdfffffffb",
  "fbfffffffdg25/dfdg27/dfdg15/dfffdfff7g19/dg23/dg11/eg60/7ff7g19/bfff3fbffffffbg47/3g32",
  "/efbg13/bfffbfffeg14/bbg15/bg17/bg12/bbfffbg15/eg29/efffffeg13/eg15/7g13/efffffffff6g5",
  "3/efefff6g27/dfefeg11/d7g28/cfffffffbfeffffffffdg47/dffeg27/dfdfffffffffdfdfffffffff7g",
  "29/dg10/bg23/bfffff3ffeg110/bg10/bg12/bffffbbffff9g55/dffff7ff6g27/dfffffdfcffffffff9f",
  "ffffdg23/9g14/ag37/ag12/7g28/eg42/3g20/bfa7ff7g23/bg19/efffffeg29/9g12/dg10/dg12/7ffff",
  "fdffff9g11/ag177/efbfffffffffefffffefbbffffbg27/eg14/bg17/7g18/bg31/eg170/b3g16/dbfffd",
  "fbg16/9fffffbbg17/bffff1ff5g19/dg39/efffffefffbg23/bfffffbfbg41/bg11/eg35/eg17/eg25/cg",
  "11/cg12/dg23/7g17/dffefcg183/efffffefafffefeg17/bfffff9g12/bfffffbffffbg17/bfffbg13/bb",
  "g26/bg14/dffdfffff7fffff3ffdff5g15/7g64/9ffbg27/9g11/dfffffbg23/bfffff7g59/bg51/e7ffff",
  "fb3fffag12/bbfffafffffffbfbg32/3ffffffff3fbg71/efff7g125/efcfffefefff7fefff6g19/9g36/7",
  "fffff1ff6f9fffffffffefafffag23/bff"]

/-- Packed bitset 45 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask45 : Nat := sunMask% [
  "fdg40/8dfffff9g16/9g24/bg22/9g44/dfffbfeg11/affffffeffffffffbffffdff8fdg16/dg22/ddffff",
  "fffefffef7fffdg22/bg42/dfffffdbg29/bg21/5dg12/bg27/ddffffefbg15/eg20/efffefffffff7fffe",
  "g31/bffbfbg12/effbeb3g27/eg17/dffff6g11/affffffefd9fffff3g22/33ffdg13/3bfbfffff7g12/eg",
  "28/ag44/bbg11/bg10/9g32/5fffffffffbg31/dg14/effefffbg13/bffefffff89ffeffbfffffffeeg13/",
  "dffffdg18/afffedfffffffbfbff9ffffdg21/eeffdfdg11/ddg14/dfdg15/dg20/dfffffdg22/5fdg63/7",
  "g11/bg20/7g11/bg47/3g32/efbg13/bfffbg18/abfffffffffbfffffbg17/bg12/bbfbfbfffeg41/affff",
  "fcffffffffcdg17/5fdg19/d57f4fdffffffdfffffd7fffdg18/7ffffdg12/7ff7g62/dfffffffffcdffff",
  "fffbfeefffffffcfffcg19/7ffbg20/dfffdg26/dfdfffffffffdfddg38/5f4cfffffffbg23/bfffff3ff6",
  "g12/ef3g52/bg42/bg10/bg17/bbg60/dfffffff6fffffffffdfcg12/dffdg16/ag29/ag11/effbg37/bg3",
  "4/efeg27/eg19/3ffbg17/beb7ff7g23/beg41/dg12/dg12/dg10/9g12/7g22/bg177/efbfffffffffeeff",
  "bfeg35/eeg13/7ffffbg12/7g18/bfffbg27/eg158/dg29/9bfffdf3g16/dfffff3g18/bffff3ff5ffffff",
  "fffbfffffffffdg39/efffffeg14/efffffeg14/bg41/bg47/eg17/eg25/dffffff75fffdg36/7g192/dff",
  "eg16/eg11/ag21/5ffdfffffffbg23/bffbffeff3cg13/bg26/bfffffdcg16/7g11/9ffffffdffffffff7g",
  "16/cfffdff7g40/9fffdg23/dff9ffdffffffffdfffffbg23/bffeg62/bffeg29/dfffffeg11/eg16/bffe",
  "fffffabffebffffff7bfbeg13/7g17/3ffffffff3fbg45/eg27/7feffefffefffffeg43/7fffff7fffeg60",
  "/dg15/bg38/7g17/7ffbfbfff7f9g11/bg27/bff"]

/-- Packed bitset 46 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask46 : Nat := sunMask% [
  "91f0ff15f0fff1f1ffffffff0ff0g14/93ffff09f0ff01f0fff1ffffa9g10/8ffcfffffffff9f8ff0ff1ff",
  "8fffff49f0ff11f0g21/1f5ffffffff15f1f9c1f0fcfffffff5f4fc11f1f9ffffffc5fffc03f0ff8ff8f8f",
  "1fffafbfff811fff98bfcf8fffffffbfafa4ff4facfffff0ff1f803f0f8g19/bfcf85ffdf91ff5f9dff5fd",
  "1ff5f91ff5f91ff5f9ffffff9ffff9fff5f9g17/9bffff99ffdg11/df91ff5fd9ffff91ffdf91ff5f9g24/",
  "15f2f815f0f8c5f4fccdfcfc0ff0f8g12/c5fff8a7f2fb07f1f8f5fffefffffff5fff8affafaffffff0df9",
  "fa4ff4fc8ffff80df2f825f0f8g19/5f4f8ffffff8df8fff1f8ff09f8fff1f8ff53f8ffffffff81ffff01f",
  "fff89f9fff5g10/11ffff89f8ffffffff2bfaff4ff8ff8fffffcdfeff0ff8g21/1fcff33f7fb17f5f9d3f5",
  "fd1ff5f957fdfd13f7f9ffffff93fff933f7fbfbfdfdf3fffbbbfff99bfffffbfffbffffff1bfdf95ff5fd",
  "bffff91bf5f913f5f9g19/7f5f999fff8affafae3faff99f0f8c5f4fc9ff1f9ffffff81fff883f2ff81f0f",
  "9f9fffaf9fff891fff8a9faf8ffffff99f9f98ff1f88fffff99f1f9a1f1f8g19/5f4fc11f1f805f1f8f3f3",
  "ffffffff09f1f811f1f9g12/05f1f903f1f8f1ffffa9fff8f9fff889f9f8g12/0ff1f8cffffc09f3f801ff",
  "f8g19/1fff813f0f817f1f9f3f3ff0bf0ffffffff13f0f9ffffffa3fffa8bfaff0bf0f8fffffaabfff8fff",
  "fffabfffaffffff8bf9ff0ff0f8affff82bf0ff8bf8f8g19/3f4f815f0f855f1f9f1f1fc89f0f801f8f831",
  "f4f9ffffff81fff889f0f905f1faf1fffaf9fff9f1fff9g12/89f8f85ff5fd8ffff809f4f8cdf8f8g19/1f",
  "6f89ff0f985fff8c1fffcf9f0fa8ff1f891f0f9ffffff8ffffa81f0f983f0f9f1fffaa9fff891fffc89f8f",
  "cg12/cff0fc8ffff889f0f881f0g21/1f4f8f5f2f8fdfaf8f1f2fcf9f6f8fffffff1f2f9fffffff1fffcff",
  "fffff1f2f8fbfffff9fff8fffff8f9faf8fffffff9faf8fffffcfffff9f9f6f9f9fag21/5f6f931f0fffff",
  "fffe9f8fff9f0fff1f8fff1g16/2ff2ff65f4fff1ffffa9ffffbfffffabfaffffffff29fcff3ff1ffaffff",
  "f29f0ff31f9g21/1f5g11/1f9ffffff1ff1fbffffff1ff1f9g11/91ff1ff1ff1f9ffffffbffff91ffffb9f",
  "f9f9ffffff1ff9f91ff1f9fffffd1ff1f91ff1fbg21/5f9ffffff25f0ffc1f0ff0df0ff01f0ff51f0fffff",
  "fff89ffff01f1ff05f0fff3ffffabffff51ffff89f9g14/0ff4ff8fffff89f0ff55f4g21/1ffff11f0ff05",
  "f8f8d5f1ff09f0f813f1ff11f0fdffffffc5fffc09faff01f1f8f1fffaa9g10/89faf8ffffff3bfafaffff",
  "ff8ffff809f0f855f5fdg19/1f6f8ffffff05f0f8c3f1fc09f0fc01f0f811f1f9ffffff81fff803f0f989f",
  "8f8f1fffaa9fff811fff889f9f8ffffff19f9f90ff0f89ffff829f0f845f4fcg19/1f6f9f5f5f9f5f4fcf5",
  "f5fdfdf5fcf5f4f8f5fff9g11/8f5f4f9f5fff8f5fffbfdfffaf5fff9fffcf8fffffffdfcf8fff4fafffff",
  "ffdf5f9fdf5f9g19/5f4f83bf2fa37f2faf7f6fe3bfafag18/bffffa33f2fb3ff2faf3fffabbffff33fffb",
  "bbfafaffffff7ffefe3ff2fabffffafbf3fa3bf2fag19/3f6ff15f0f805f0f8c3f8fc09fffcffffff11f8f",
  "9ffffff91fff945f4fd01f0f8f5fffeadfff831fff889f8f8ffffffabfafbfff8f88ffff8cdfdfc11f1f9g",
  "19/1f4ff11f4f80df4f8effeff4df4fc81f4ff91f6f9ffffffc1fff801f4f903f4f8f1fffaa9fff8f1fff8",
  "89fcf8ffffff49fdff0ff4fcffffff1ff5f9f9f5f8g19/5f4f8bbfeff8dfcffcdfcff8df8ff9bf8ffbbfaf",
  "fffffff8bffff89f8ff89f9ffffffffadg10/89f8ffffffff89f8fffff9ffffffff89f8ffa9f8g23/dff33",
  "f2fff7f6faffffff6bfafa2bf2fa37f2fbffffffa3fffaffffff23fffaf3fffaeffffe33fffbebfafaffff",
  "ff2bfefa2ff2febffffbffffff2bf2fag19/7f6fefffffcfff0fcfff0fcfff0fcfff0fcfff4fdg11/dfff0",
  "fdfff0fcg11/cfffffffff8g11/cfdfffffcg39/4fcf1f2ff25f2f8e5feffadfaf82ffaf831f2f9ffffffe",
  "3fffa21f2f9a9faf8f9fffaaffffa31fff8a9faf8ffffff39faf82ff2f8affff8bff3fbaffafag19/1f7f9",
  "11f1f815f1f9c1f1fc09f1f801f1ff11f9f9fffffff1fff801f9ff45f5fef3fffbf9fff8f1fff8abfbffff",
  "ffff09f9f8fff1f8affff809f1f801f9f8g19/5fffcf9f0f8fff0f8f9f8fcf9f1f8f1f0f8f1fffdfffffff",
  "3fffaf5f4fff1f1fffffffff9fffcf3fffefdfcfcg15/1f9fffff8f9f0fff1f0f8g19/1fff891f0fc15f1f",
  "9f3f2fe0df8fd01fff891f0f9ffffff81fff80ff0ff01f0f9f1fffafdfff855fffcfbfafaffffff09fcf85",
  "ff1f98ffff8g31/5f4fff5f8f8f5f4fceffffcffffff0ff0f851f0f9ffffffaffffa01f4fdfffffff1fffa",
  "fdfffcffffff89faf8ffffff09f9fa6ff4fc9ffff8ffffff01f0f8g19/1f5f9ffffff1df0f8f1f0fc09f4f",
  "c25f0f8f1f0f9g12/0ff0f9f9f8f8f5fffefbfff851fff88bf8f8ffffff4dfcfc0ff2f98ffff809fcf821f",
  "9f8g19/1f4f8"]

/-- Packed bitset 47 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask47 : Nat := sunMask% [
  "11f0ff05f0fff1f1ffffffff0ff0g14/91ffff01f0ff01f0fff1ffffa9g10/8ff8fffffffff9f8ff0ff1ff",
  "8fffff09f0ff01f0g21/1f5ffffffff15f1f9c1f0fcfffffff5f4fc11f1f9ffffffc5fffc01f0ff8ff8f8f",
  "1fffaf9fff811fff989f8f8fffffffbfafa0ff0f8cfffff0ff1f801f0f8g19/9fcf81ff5f91ff5f9dff5fd",
  "1ff5f91ff5f91ff5f9ffffff9ffff9fff5f9g17/91ffff99ffdg11/df91ff5f99ffff91ff5f91ff5f9g24/",
  "15f0f805f0f8c5f0fccdfcfc0ff0f8g12/85fff827f2fb05f1f8f5fffefffffff5fff8affafaffffff0df9",
  "f84ff4fc8ffff80df0f805f0f8g19/5f4f8ffffff8df8fff1f8ff09f8fff1f8ff11f8ffffffff81ffff01f",
  "fff89f9fff1g10/11ffff89f8ffffffff2bfaff0ff8ff8fffff4dfcff0ff8g21/1fcff33f7fb17f5f9d3f5",
  "fd1ff5f957f5fd13f5f9ffffff93fff933f7fbfbfdf9f3fffbbbfff99bfffffbfffbffffff1bfdf95ff5fd",
  "9ffff91bf5f913f5f9g19/3f5f991fff8affafae3f2ff89f0f8c5f4fc9ff1f9ffffff81fff881f0ff81f0f",
  "9f9fffaf9fff891fff889f8f8ffffff99f9f98ff1f88fffff99f1f981f1f8g19/5f4fc11f1f805f1f8f3f3",
  "ffffffff01f1f811f1f9g12/01f1f901f1f8f1ffffa9fff8f1fff889f9f8g12/0ff1f8cffffc09f1f801ff",
  "f8g19/1fff813f0f817f1f9f3f1ff0bf0ffffffff13f0f9ffffffa3fffa8bf8ff03f0f8fffffaabfff8fff",
  "fffabfffaffffff8bf9ff0ff0f88ffff80bf0ff8bf8f8g19/3f4f811f0f815f1f9f1f0fc09f0f801f0f811",
  "f0f9ffffff81fff801f0f901f1f8f1fffaf9fff9f1fff9g12/09f8f85ff5fd8ffff809f0f889f8f8g19/1f",
  "4f89ff0f985fff8c1fffcf9f0f88ff1f891f0f9ffffff8ffff881f0f981f0f9f1fffaa9fff891fff889f8f",
  "8g12/8ff0f88ffff889f0f881f0g21/1f4f8f1f2f8fdfaf8f1f2fcf9f2f8fffffff1f2f9fffffff1fff8ff",
  "fffff1f2f8f3fffff9fff8fffff8f9faf8fffffff9faf8fffffcfffff9f9f2f9f9fag21/1f6f931f0fffff",
  "fffe9f8fff9f0fff1f0fff1g16/2ff0ff65f4fff1ffffa9ffffbfffffabfaffffffff29f8ff3ff1ffaffff",
  "f29f0ff31f1g21/1f5g11/1f9ffffff1ff1f9ffffff1ff1f9g11/91ff1ff1ff1f9ffffffbffff91ffff99f",
  "f9f9ffffff1ff9f91ff1f9dffffd1ff1f91ff1f9g21/5f9ffffff05f0ffc1f0ff09f0ff01f0ff11f0fffff",
  "fff81ffff01f1ff01f0fff3ffffa9ffff11ffff89f9g14/0ff0ff8fffff09f0ff45f4g21/1ffff11f0ff05",
  "f0f8d1f1ff09f0f811f1ff11f0f9ffffffc5fffc01f0ff01f1f8f1fffaa9g10/89f8f8ffffff2bfafaffff",
  "ff8ffff809f0f855f5fdg19/1f4f8ffffff05f0f8c1f0fc09f0f801f0f811f1f9ffffff81fff801f0f989f",
  "8f8f1fffaa9fff811fff889f9f8ffffff19f9f90ff0f88ffff809f0f845f4fcg19/1f4f9f5f5f9f5f4f8f5",
  "f4fdfdf4fcf5f4f8f5fff9g11/8f5f4f9f5fff8f5fffbfdfff8f5fff9fdfcf8fffffffdfcf8fff4f8fffff",
  "ffdf5f9f5f5f9g19/5f4f833f2fa37f2faf7f6fe3bf2fag18/bffffa33f2fb3ff2faf3fffabbfffb33fffb",
  "bbfafaffffff7ffefe3ff2fabffffafbf3fa33f2fag19/3f6ff11f0f805f0f8c1f0fc09fff8ffffff11f0f",
  "9ffffff91fff945f4fd01f0f8f5fffea9fff811fff889f8f8ffffff2bfafbfff0f88ffff8cdfdfc11f1f9g",
  "19/1f4ff11f4f805f4f8ebfeff4df4fc01f4ff11f4f9ffffff81fff801f4f901f4f8f1fffaa9fff8f1fff8",
  "89fcf8ffffff09fdff0ff4f8ffffff1ff5f9f1f5f8g19/1f4f8bbfaff8df8ffcdfcff89f8ff89f8ffbbfaf",
  "fffffff89ffff89f8ff89f9ffffffffa9g10/89f8ffffffff89f8fffff9ffffffff89f8ff89f8g23/dff33",
  "f2fff7f2faffffff2bf2fa23f2fa33f2fbffffffa3fffaffffff23fffaf3fffaeffffe33fffbabfafaffff",
  "ff2bfafa2ff2fabffffbffffff23f2fag19/7f6fefffffcfff0fcfff0fcfff0fcfff0fcfff4fdg11/dfff0",
  "fdfff0fcg11/cfffffffff8fdfffffffff8fdfffffcg39/4fcf1f2ff25f2f8e5f6ffa9faf82ff2f831f2f9",
  "ffffffa3fffa21f2f9a9faf8f9fffaabfffa31fff8a9faf8ffffff29faf82ff2f8affff83ff3fbaffafag1",
  "9/1f7f911f1f815f1f9c1f1fc09f1f801f1ff11f1f9fffffff1fff801f1ff45f5fcf1fffbf9fff8f1fff8a",
  "bfbffffffff09f9f8fff1f88ffff809f1f801f1f8g19/5fffcf1f0f8fff0f8f9f8fcf9f0f8f1f0f8f1fff9",
  "fffffff3fffaf5f4fff1f1fffffffff9fff8f3fffafdfcfcg15/1f9fffff8f9f0fff1f0f8g19/1fff811f0",
  "f815f1f9f3f2fe09f0f901fff811f0f9ffffff81fff80ff0ff01f0f9f1fffaf9fff855fffcfbfafaffffff",
  "09f8f81ff1f98ffff8g31/5f4fff1f0f8f5f4fccffffcffffff0ff0f811f0f9ffffffaffffa01f0f9fffff",
  "ff1fffafdfffcffffff89f8f8ffffff09f9f84ff4fc8ffff8ffffff01f0f8g19/1f5f9ffffff05f0f8f1f0",
  "fc09f0f801f0f8f1f0f9g12/0ff0f9f9f8f8f5fffef9fff811fff889f8f8ffffff4dfcfc0ff0f98ffff809",
  "f0f801f1f8g19/1f4f8"]

/-- Packed bitset 48 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask48 : Nat := sunMask% [
  "fdf1ffdffdg14/8ff0g14/9bfffff9fffff9f0ffffffffbbg23/9f8g14/c9f9ff9g44/bg11/cfdfffbg13/",
  "dfffffffff8fdg17/dg21/cg11/9fdfffbfdg21/cffffffff5ff5ffdff7ffffffff1ffdfbg12/dffffbfff",
  "ffbg18/bffffbg15/dfbfff5g14/3ffffbg27/6f9ffffffcff6fdeffeff0ff0f9g12/cffff9fffffbfff5f",
  "dg30/1ffdfb4ff4fdffffff8ffbf92ff2f9g30/effffff3fbffaffafff5fefffffaffffffff91fffff3fff",
  "ff9fbg14/93g16/bbfaffcg11/cdffff9ffag21/dfeg14/d3f7fdbff7fb57fdfdg12/93fff9fffffffbfdf",
  "dffffffbbfffbg21/df95ff5fdffffff1bfdfd5ff7f9g21/dfffffff9efffffebfaffbbfafbcdfdfdbffbf",
  "fffffff89fffdfbfffffdfcg14/dffffdg12/99f9f98ff9fdffffff99f9fdaffbf9g19/dfdfff5f5ff6ff7",
  "fff7f7ffffffff4df7fd75fdg15/5fffff7f7ffffffffeg10/dg18/4ff5fdffffff5dfffd4g24/5fffffff",
  "3fbfff7fffff3ff3ffbffffffff7ffbffffffffbffffbfffffffff3fbffffffbffffbg36/3fffffbffbfbg",
  "21/7fff5f0f9fffdfff3f3ffabfafb45fcfd31g10/a3fff9fffff9fdfffbg13/7fff9g12/99f8f95ff5fdf",
  "ffffff9fdfffffaf9g19/5f6fffff4fdcfffffc5fffdfffeffeff5fff5fdffffffffcffffff5fffdf7f4fd",
  "g12/dffffdg18/cffffdffffffddfdfdeff6g21/7f7fffdfefdfffffff3f2fdfff7fffffffffbfafffffff",
  "ff7fffdfffffff3f6fffffffffbfffffffffdg13/bfag15/9fffdfffeg21/7f6fffbf2fffffffffbfbfffb",
  "fafff7fffff3g25/6ffffffffbbg22/bbfeff3ff3ffffffff7bfbff3ffbg21/7f7g20/3g28/9g11/9fffff",
  "fbffffbfffffbg18/3ffff9ffffff3ffff93ffffbg33/5fff9faff2ff2ffffffff79f8ffffffffa9fffffb",
  "fffffdfcffffffffabffff7bg34/a9f9ff7ff6g21/dfffffff2ff6ffffffff7ff2ffbff3ff3fffffbfffff",
  "fffeg23/ag41/bffbfb7ff7g23/6ffffffff4fffffcffffdfbffff09fff939g17/bfffdg12/efffff9bfff",
  "9g12/59ffff8ffff9ffffffe9fff9g25/dfffffffdfffffdg17/dg65/cfffffcg47/2fb7ffffff7f6ff7bf",
  "afbg33/afbg12/3g17/7ffeff3ff2fbfffffffbfbfbbffag21/7f6g147/3f7ff5ff5g14/93g16/dbfffdf3",
  "fffffbfdfdffffffbbfffffffffdg12/5bfdff1ff5ffffffff1ffdfffffffdg19/7f5fffbfeffeffffffdf",
  "effeffeffdffcfffbg10/cbfffff9fffff9f9ffffffffeg23/d9fafffff9ffffffffcdfdffeg30/7f6ffff",
  "f7g11/eff7ff6fff7fefffffffff7g11/7g34/7fffff7g17/7ff6g35/7fffff2fdfffafffff0fdfffcg13/",
  "dfffffdfff0fdg41/dg39/4fff5ffffeffffff5ffffaffafb2ffaf93ffaffffffffe7fffbfffff9fdfafdf",
  "fffffbffffbg19/dfafb2ff2f9fffffffffbffaffafbg19/5f7fff1f5ffffffffe9f3ff2bf3ff01f1ff7ff",
  "9fffffffff1fffff1fffffdfdfffffffffbfffff3g16/5bfbg20/8g30/9f0fbfffffff9fafffbf3fbf9f9f",
  "ff1g11/7fffbf7g59/9f9fffff2fbg27/2ff7ff7ffffffff6ffeff23fffbbbfbffffffffabfffbfffffff3",
  "fafbg11/b77g16/3ffefbfff3fbg51/7g14/effeff77feg56/7fffff6ff6g14/eg24/7f7ffffffff5ff5ff",
  "fff3fdbfffff3ff1f9fff9g19/9g18/7ffffdg12/5ffdfd1ff3f9ffffff1ffdf9fffbf9g21/5ff"]

/-- Packed bitset 49 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask49 : Nat := sunMask% [
  "g24/8g24/9fffff9g10/bg24/9g16/c9ffff9g56/efdg47/dg21/eg13/dfffbg50/dffdfbg17/bg47/bfff",
  "5g47/efbffffffeffeffeffeffeffbfbg17/bfffffbg36/7ffffb6ffeffffffffeffbfb7g62/bfffffffff",
  "dfffffbfffff9fbg32/bbfbffcg11/cdg31/eg14/dfffffbg24/bg11/bg10/bg26/dffdff5ffffffffdbff",
  "ffdg26/dg14/effeffbbg13/bfffffffff9fffdfbfffffffeg14/dffffdg18/8ffffdffffffd9fffdbffbf",
  "dg25/dfdg23/7fff5fdg15/5fffff7g43/5fffffffffdg64/7ffbg25/bffffffbg41/7fffffbffbg29/afb",
  "g12/abfffbe7g17/bg15/bg13/7g16/bbfbfb7g44/efffffcffffffffcdg10/effffffdfdg15/7fffdfff6",
  "g14/dffffdg18/dffffdg15/7g41/efffff7g25/dfffffff7feg19/dg31/dfffdg31/bfeg17/efff7g31/6",
  "ffffffffbg23/bbffff3ff7ffffffff7bffff3g47/3g47/bg29/7ffffdg11/d7g191/affffffffbg128/cf",
  "fffdffffffbffff97g22/dg23/dg18/8ffff9g11/9g177/ag11/efffbfeg35/bg14/7g17/7g18/bffffbff",
  "bg23/eg170/b3g17/bfffff3fffffbfffdffffffbg23/dbffff1ff5ffffffff5g10/dg27/eg14/effeffff",
  "feg29/bg41/bg47/eg51/7g40/7g17/7ff7g171/dg16/affeffaffbfffffbg21/dg10/bg24/dfbffeg14/b",
  "ffbffbg27/dfdfffffffffdffffbff7ffc1f1fffff9fffffffffbfffff5fffffdg17/7g16/dg23/9g30/9g",
  "11/dfffffbfffff9fffff5g17/7g59/bg37/bg14/6fffffa3fffbg13/bfffbfffffff3fbg14/77g16/3g80",
  "/eff77g58/7fffff6g64/dffffffbff1fdfff9g38/7ffffdg12/5ffdfdfff7f9ffffff7ffffbg27/dff"]

/-- Packed bitset 50 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask50 : Nat := sunMask% [
  "g24/9ff0g14/bbg11/9f0ffffffffbbg23/9g22/9g56/cg71/cg19/dg36/dg14/dfbg17/bg29/bg21/5g14",
  "/3g32/efbg15/eff1ff9f9g12/dffff9fffffbfffffdg30/1ffffb5ffdfdfffffffffbfb3ffbfdg45/eg11",
  "/effffffff99fffffbfffff9fbg14/bbg22/dg44/eg23/7fff7fdg27/bfdfffffffffbg31/5fffffffffbf",
  "ffffff7g23/dg21/bffffddfdg15/bfffffbfffffffdg14/dg23/dff9fffffffffbfbfffffbg23/dfffdfd",
  "g27/5fdg15/5fffffff7g43/dg72/7g26/3fbffffffbg41/3ffffffffbg29/efbg13/bfffbfffefffbg10/",
  "bbfffbg11/bg17/bg12/bbfffbg51/cg13/dg13/7g17/5fffff7f4fdg41/dg15/7g29/eg11/efdg15/eg13",
  "/dfffffffbg11/bg77/bfeg17/efff7fffffbg25/7ffffffffbbg22/bbffff3ff7ffffffff7g53/7g47/bg",
  "10/bg18/3ffff9ffffff7fffff7g42/dfeff7ff6ffffffff7dfcg21/dfcg50/bffbff7ff7g134/bffbfbg4",
  "2/dffffdffffffbfffff7g41/bg17/5fffff9ffff9g11/bg177/eg11/efffffeg35/bg14/bg36/bffffbff",
  "bg23/eg171/7g16/dffffdf7fffffffdfdg30/5fffff5ff5ffffffff7g10/dg37/dfefffffeffdffffffbg",
  "10/dbfffff9fffff9f9g32/ddfffffff9g47/eg17/eg33/7g40/7g62/eg11/0fdg27/0fdg41/dg39/cg23/",
  "effbffefffffeg57/dfffffffag11/bffbffbg27/bg16/7ff7ff53f1fffffdfffffffffbfffff3g17/bg22",
  "/5g23/9g30/9fffbg13/bfffbfdfffff1g15/bf7g59/bg52/7fffff77g29/7g34/7ffffffff7g75/7g67/7",
  "g61/dffffff7ff7fdg60/5ffffd1ff7fdffffffbffffffffbfdg24/"]

/-- Packed bitset 51 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask51 : Nat := sunMask% [
  "9fffff95g16/9g17/bbg11/1g11/9g23/9g22/9g35/55ffffd5g15/eg42/dg40/eg30/7ffffb9fffffdfff",
  "ff5fffff5ffffbg12/dffffbg29/bg18/1g11/bffffb9ffffbg35/dfffffddffffcdg17/dffffdg11/cg17",
  "/dg12/dfffffdffffdg11/efffffdg37/7g16/d3g10/99fffffbfffff9g16/9bg22/dg17/9g29/73fffb57",
  "fffdd7fffdffffff57fffd53g10/dffffdf3fffbfbfffdfffffffbffffdg18/bfff95ffffdg17/9g42/b9g",
  "10/bg11/bffffff3fffff1g11/bffffbbg16/b9ffffbg11/bbg35/7g29/5g17/5g17/dfffffffffdg23/dg",
  "48/3ffffbffffff3g11/7g28/ag30/bfffff7g11/bfffffbffffbg29/9ddfff9ffffff99fff9fdfffff9g1",
  "0/bbfff9fffffffdfffbg13/bfffbg12/99fffbfffffdg17/9g29/df5fffffffffcfdg11/7g15/ef5g17/d",
  "fffffffffdg23/dg47/dfdfffffffffdf9g11/bg15/cfffffff9g11/bfffffffff9g66/3bg23/bfffff3g2",
  "3/7g11/bg22/bbffff3g65/3g28/9g11/9g12/bffffbg12/3ffffb3ffff9g12/7g36/dfffff7ffff9dg10/",
  "73g11/9g11/5g16/dbg22/5g11/bbffff5g35/bffffbg18/bg82/ag318/3bffffb7fffff7fffe3ffffeg23",
  "/eg11/eg36/3g12/bffff3g30/7fffff7fffff7g17/7g17/7fffff7g88/57fffd5ffffdg13/7g16/dffffd",
  "f7fffff7fffdg30/5fffff5ffffdg17/dg30/bdfffffdffff9dffffdg17/dffffffdfffffdg11/dg22/ddg",
  "22/bg29/37fffff7fffbffffff7bffff3bfffag13/bfffbfffffff3fffag12/bbg16/3bffff3g17/bffffb",
  "g35/dg11/cfffffcg17/dg11/eg35/dfffffdg48/bdfffff5fffffdffffbfffffbg12/bfffff9g22/bg18/",
  "9g16/bfffffbg30/bfff9fffffff5fffff9fff9f1g17/bfff8f1g17/9g23/bfff9g23/9g25/bfff9fffffd",
  "fffffdf9fff9fffffdf1g11/bfffbf7fffff9g45/9fffffffbfffffffff9g24/dffffd75fffdffffff5dff",
  "fd55fffeddg10/ddfffcfffffff5fffdfffffffdffffdffffdg12/5dfffdfffffdg71/af3g15/bfbg45/bg",
  "59/dffffff9ffffc7ffffcg29/cg17/dg12/dffffd1ffffdffffffbffffefffffdg24/"]

/-- Packed bitset 52 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask52 : Nat := sunMask% [
  "g24/9g17/bbg11/3g35/9g22/9g41/dg59/dg40/eg35/bg23/bg17/bg29/bg30/bffffbbg46/dfffffcdg1",
  "7/dffffdg11/cg17/dg12/dfffffdffffdg17/dg54/dg11/99fffffbg22/9bg22/dg17/dg30/bfffbg19/7",
  "fffdg25/bfffdfffffffbg27/9fffffdg17/dg43/9g29/bfffff9g53/bg65/5g17/dg17/dfffffffffdg23",
  "/dg72/7g28/ag30/bfffff7g11/bfffffbg34/bg13/bfffbg18/bbfffbg11/bg17/bg12/bbfffbg65/cg29",
  "/eg29/dg23/dg59/dfdg11/bg15/cfffffffbg11/bfffffffffdg67/bg23/bfffffbg23/7g11/bg22/bbff",
  "ff3g94/9g11/9g17/bg18/bffff9g61/dg23/9g11/dg16/dg35/bbffffdg142/ag427/bffffbg198/7g16/",
  "dffffdf7fffffffffdg30/dfffff5g22/dg37/dfffffdffffdg17/dffffffdfffffdg11/dg22/ddg76/7g3",
  "0/7fffeg30/7fffff7g76/cg17/dg11/eg41/dg61/dffffbfffffbg60/dg22/bg30/bg23/3g17/bfffff3g",
  "17/bg77/bfffbg11/df9fff9fffffff1g17/7g51/9fffffffbg58/77fffeg17/efffffff7g34/7g82/af3g",
  "15/bfbg45/bg71/c7ffffcg60/dffffd1ffffdg17/dg24/"]

/-- Packed bitset 53 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask53 : Nat := sunMask% [
  "9g23/9g18/bg112/dg59/dg40/eg35/bg23/bg17/bg29/bg18/7g16/bg47/dfffffcdg17/dffffdg29/dg1",
  "2/dfffffdffffdg72/dg11/bbfffffbg22/9bg22/dg48/bfffbg23/dg19/bfffbg41/9fffffdg61/9g29/b",
  "g59/bg83/dg27/dg23/dg72/7g59/bfffff7g11/bg40/bg13/bfffbg49/bfffbg12/bffffbg65/cfdg27/e",
  "f5g27/dg23/dg59/df9g11/bg15/cg96/bbg23/bfffffbg58/bfffff3g94/dg29/bg12/bfffffbffff9g85",
  "/bg28/dg23/5g160/ag318/bbg15/efffffeg23/eg61/bg203/7g16/dffffdg42/dfffff7g60/dfffffdg2",
  "9/dg40/dg53/bg28/bg17/bg24/bbg16/3fffff3g70/cfffffdg17/dg53/dg55/dfffffdffffbfffffbg18",
  "/9g22/bg76/bg41/8f7g113/dfffdfffffffdg17/7g51/dg66/77g21/eg42/7g82/bfbg15/bfbg45/bg71/",
  "e7g65/dfffff1g47/"]

/-- Packed bitset 54 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask54 : Nat := sunMask% [
  "babfebg24/6fff67333ff3g12/62bf6b323f2333bfb3767ff73f3f3b22bf27fffffffbbfeb623f2b223fa3",
  "fbbfbfb33f3362ff2faabfabe67f675ff041ffffffac8889fbfbfb120001f22f23f00fc1404f01g12/6f22",
  "23ffffff546f4500840beaaaafffffffc9888bf1111920090511133f4f444511f11f000001ccdccd5f4f45",
  "ffffffcf88897f73f35f1f014f0f01cf8f894f4545g12/4f0403ffffff7f6fc54f00197f737f4fc1815f91",
  "115f0009ffffffff17154f00097ff33f4f20f1ffffff1038f1ffffffce8889bffbfb280801000f01000f81",
  "115b11ffffff4ffac1040803g12/082a0df22a2f115b93ffffff000f09020901311ff503080588f88f9008",
  "0f667f67baaafffffffffd9bdfffffff988aaf988a8f988fafd8cb8fffffffd88acfdccecf988a8ffcffdf",
  "ffffffbaaaafbaeaaf998bff988a8f9c8bafffffffdb8a8f9cfa8f98af8ffcdecf54df4fffffff9c98ffbb",
  "fbff91995f10984f90dfcf10f94fffffff5092ff10f04f10dfcfffffff18f05f33b26f54dccf51904f109f",
  "4f14994f11d35f9f9acf9ff8cf10904f74dc4fd898c9ffffff9e88c9fbfffb8c88c98a88c9a8cfc988c9c9",
  "ffffffccdeed8f88cbfdf9dddcefcdaf88c9afbfef88c9c9cfffc98888c9999ffd999bdd8f88f98ff9cff8",
  "8fc9ccdccd98404fffffff8f888f3373ff00000f444c4f010f8f00410fffffff428f4f00f20f44c4cf5c6f",
  "4f0100ff22262f00408f55d55f0f100f00190fffffff03802f00f0ff222a2f66767f5fd5d5g12/3f7bf35f",
  "11911f19911f1f911f5191ffffff7f1fd11f11f31fd1d15f7fd51f71997f33b71fd991ffffff3f33bb7f3b",
  "b39f9b9ddf55dd1ff19f3f3fbb5f55d5f22263ffffffafabab337ff3222267aaaaaba62fa32a632fffffff",
  "eaafeb3f3333f2a2af766f67f3333b222a272262a327a27322a62b2f2b23f33337ff222362f22fa2222376",
  "76f7100051ffffff8c8899bbfbfb222333888899ffffff024f11ffffff4f825f889c9b008c93546ff58801",
  "1922323711519143801144655d000d1131131f37227700f01f000019445555g12/eefeef7777f7465645ff",
  "ffff445fc5445f45ffffff445ec544564f44d6f5fc7f55ccdecd6e76f76676e74fd64544564d44df455557",
  "5547566555f75f445f77c456d51100cfffffff9d9a89bbfbfbf55f55f90c21159f91114101ffffff750241",
  "11000f118181ffffff13002f33222799c8891180f151f1191109ff111b1f1320411ff00f5100a3d55445fa",
  "1f49ffffffaeffab3bfffb081f090f1f1f081ffb0f5f29ffffff481f4f081f0f08ff89fc7f4d085f292a3f",
  "2fffffff4ddf4d091f090f1f19591f1d2b1f4908ff0f081f09ec5ffdg18/bbfbfba8fc8fa88899a88fc9af",
  "c98fffffffe88af9aabaaba88889fcffcda88889aaaaafaaeaaba99f89a988fba8899ffddffdbb8c8da8fc",
  "8fb888cfecdccd100241ffffff9c89993373f7101a09400a01f00f81084101ffffffc002f100400300818f",
  "5f6ff5ffffff22222f0040a1119131888c8f8889891113152f2223a6f23f000001e676e71009f3ffffff8c",
  "89997777f7080111444d55010f91g12/40035180073f4481f15cff55fffffff333f740419f01911184811b",
  "00095133f3370f011122ff1f326733445555f0004ffffffffcc98ff773fff1911ff80f0ff2bfaffff10fff",
  "fffff006eff00f2ff8828ff6ef4ff0400ff2222ff050fff1c04ff0000ff0190ff1131fffcccff0f00ff000",
  "0ff4544f5f0041ffffffcc8889fbfbff5f55d55f19114f0f83404101ffffff6082c1520203f2a2af5f6f45",
  "5111996262a74060a14dc6674f464d400901591b154f4001c4f00fd39111445445g12/ac8889ffffffaf9f",
  "89a888f9a88fd9a8d989fffffff88ac9ecccefa88889fcefcda88889aaafafaaefaba98889a88889ecfdcd",
  "b99b9dabfa99a8f88fa8a889ffffff9500c1ffffffac8a89337bf3200011888889000fc9f84103ffffffc8",
  "8ec9c4444711f1d35c6f45200f092232f701f1c1458005000009000b03115b1523048310f00f0200215454",
  "4d1800c1fffffffc89a93b73f318f081080f810f0ff10a4181fffffff842c10f028358a0815cffc50900f9",
  "2b22a708428119959f0800898889891913d70b008108f08f0802814c74cd32627g19/22623f2f6a3f337fb",
  "f22633ffffffff3667fffffff2bf2bffeffff22627ff262ff22f6bf27e23f2662ff227b3f33f33f33623f2",
  "2ff3f22623feeg148/10804fffffff8c889fb3f3ff00894f00080f151f9f22632fffffff51135f889ecf10",
  "c0cfffffff00000f22322ff1519f01a0ff00000f000bff191b1f0300ff00f00f00040f5555ff3080ffffff",
  "ffaf8a8f3373ff0f002f8a888f000f8f00f90fffffffc88acf00041f00808g13/22f22f404f8f11911f222",
  "2ff666f6f111f1f03000f88f88f02140f44746g13/8e8889b37ff3aa0081820801820f81e26323ffffffc2",
  "934fffffff8280f9d66f45820009e22227824281ffffff9711398b898fb37315c380118ef88f820001f67f",
  "673f226g13/3f73f72f2f23ff2aa32f2ff3affbabffffff6f2a6b2f22232fa2f37f7f772f2a2bafaaef2f6",
  "2a36fa2232f222bffffff3fff772f22232ff23f6f3227fffffff64e45ffffffeeeeef7f77f746564ff64e4",
  "d476fc5464765ffffff46f6f56646474fc6c5ffffff464e4d66666756f6c747d6656766cf464f455757554",
  "f464546f64f464645f656451ff371ffffffbdb9b93373f31111315f5d7d11ffb1337333g12/1111b355d5f",
  "5ddfffd5f1f3d33333f1151b1f19131d1113f11fd39ffffff13113151ff3ff11331555d75"]

/-- Packed bitset 55 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask55 : Nat := sunMask% [
  "babfebg24/667f67333fb3g12/623f63223f2333bfb3767ff7333f3b223f27ffffffabbfab223f2b223f23",
  "bbbfbf333f3322ff2faabfab667f671ff041ffffff8c8889bbfbfb000001f22a23f00f81004f01g12/2f22",
  "23ffffff546f45000009aaaaafffffff898889f1111900090111131f47444511f11f000001ccdccd5f4f45",
  "ffffffcf88897f73f34f0f014f0f014f0f814f4545g12/4f0003ffffff5f6f454f00097f33374f40815f91",
  "114f0009ffffff5f13154f00017ff33f4f00f1ffffff1008f1ffffff8c8889bbfbfb000801000f01000f81",
  "115911ffffff4ffa41000803g12/000809f22a27115991ffffff000f09000901111bf503080188f88f0008",
  "0f667e67baaaefffffff9d9b9fffffff988a8f988a8f988f8f98cb8fffffffd88acfdccecf988a8fdcefcf",
  "ffffffbaaaafbaeaaf998aff988a8f988b8fffffff9b8a8f98fa8f988a8fdcdecf54df4fffffff9c98cfbb",
  "fbff11915f10984f109fcf10d14fffffff5092ff10904f109fcfffffff10904f32b26f54d4cf11904f109f",
  "4f10994f11935f9b98cf9ff8cf10904f54d44f9888c9ffffff8c88c9bbfbfb8888c98888c9888fc988c9c9",
  "ffffffcccecd8f88cb9999d9dcefcd8f88c9aaaaef88c8c989ffc98888c99999d9999bdd8b88f98ff8cff8",
  "8fc9ccdccd10004fffffff8c888f3373ff00000f444c4f000f8f00410fffffff400f4f00f00f44c4cf546f",
  "4f0000ff22222f00408f55d55f0f000f00090fffffff03000f00f0ff22222f66766f5f55d5g12/3f73f31f",
  "11911f19911f1f911f5191ffffff5f13d11f11931f91915f7fd51f11993f33b71f5191ffffff3f33bb3f3b",
  "b39f9b9d5f55d51ff19f3f33b35f55d5322263ffffffaeaaab3373f3222223aaaaab222fa322632fffffff",
  "eaaaeb333333f2a2af766f6733333b2222272262a323a22322222b2f2b23333337f3222322f22f22222366",
  "76f7100051ffffff8c8899bbfbfb222233888899ffffff004f11ffffff4f025f88889b008091546ff50000",
  "1922223711519101801144445d00091111131f23223300f01f000011445455g12/eefeef7777f7445645ff",
  "ffff445fc5445745ffffff44564544564744d6c5547f45ccdecd6676f76676e745d64544564d445f455557",
  "5547564555f75f44564544564511004fffffff9d8889bbfbfb555555f10801111f91114101ffffff510241",
  "11000f118081ffffff11000f33222799c8891180f111f1191109ff11131f1300011ff00f110001555445f8",
  "1f49ffffffaebfab3b7ffb081f090f1f09081ff90f5f09ffffff481f4f081f0b089f895c7f4d081f092a3f",
  "2fffffff4ddf4d081f090f1f09191f1d0b1f0908ff0f081f094c5ffdg18/bbfbfba8f88fa88889a88f89af",
  "c98fffffffe88ac9aaaaaba88889fcefcda88889aaaaafaaeaaba98f89a888f9a8898ffddfddab8889a8f8",
  "8fa8888fecdccd100041ffffff8c88893373f3000001000801f00f81004101ffffff4002f100000300808f",
  "5f6ff5ffffff22222700408111911188888f88898911131523222322f22f000001667667100151ffffff8c",
  "89997777f7000111444d55000f91g12/40035100011f008191546f55ffffff3333f700419f018111000119",
  "00091133333703011100ff1f222333445555f0004ffffffffc888ff373fff1111ff00f0ff22faffff10fff",
  "fffff0024ff00f0ff0808ff46f4ff0000ff2222ff040fff1800ff0000ff0090ff1131fffcccff0f00ff000",
  "0ff4544f5f0041ffffffcc8889fbfbfb5555555f19114f0f81404101ffffff40024140000362a2af5f6f45",
  "51111962222740408145c4454f444d40090151131543000140f00f511111445445g12/ac8889ffffffaf8f",
  "89a888f9a88f89a8c989ffffffe88ac9eccccfa88889fcefcda88889aaaaafaaeaaba98889a88889eccdcd",
  "b99b9dabf889a8f88fa88889ffffff100041ffffff8c88893373f3000001888889000f81f04101ffffffc8",
  "8ac9444447119191546f45000f092222f700f08101800100000900090111131503000100f00f0000014454",
  "451800c1fffffffc88893b73f308f081080f810f0ff1084181fffffff802c10f00830880815c6fc50800f9",
  "2a22a708408119919f0800898889891913950b008108f08f0800814c54c532627g19/22623f2f6a3f337fb",
  "f22633fffffff62627fffffff22e2bffeefff22623ff262ff2262bf23e23f2262ff226b3f33733f23623f2",
  "2ff3f22623feefeg146/10004fffffff8c888f3373ff00000f00080f111f9f22632fffffff51135f88888f",
  "00808fffffff00000f22222ff1519f0180ff00000f0009ff11131f0300ff00f00f00000f5555ff1000ffff",
  "ffff8c888f3373ff0f000f88888f000f8f00f10fffffffc88acf00000f00808g13/22f22f004f8f11911f2",
  "222ff666f6f11131f03000f88f88f00000f44544g13/8e8889b373f3820001820801820f81a26323ffffff",
  "c2024fffffff8280f1d66f45820009a22227824081ffffff9311198a898f9313158300018af88f820001e6",
  "76673f226g13/3f73f32f2f23ff2a232f2fa3afebabffffff6f22632f22232fa2f37f7f772f222bafaaaf2",
  "f62a32fa2232f222bffffff3f33372f22232ff22f2f2223ffffff564645ffffffeeeeef7777f746464ff64",
  "e45464fc5464745ffffff46f6f546464746c6c5ffffff46464d66666746f6c547c64546464d464f4557575",
  "547464546f64f464645f656451ff171ffffff9d99b93373f3111131555d7511ffb1337333g12/11113355d",
  "5f5ddfffd1f1f393333371151b1f1913111113f11f931ffffff13113111ff3ff11131555575"]

/-- Packed bitset 56 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask56 : Nat := sunMask% [
  "babfebg24/6fff67333ff3g12/623f63323f2333bfb3767ff73f3f3b223f27fffffffbbfeb223f2b223f23",
  "fbbfbf333f3322ff2faabfab667f671ff041ffffffac8889fbfbfb120001f22f23f00fc1004f01g12/2f22",
  "23ffffff546f4500040baaaaafffffff89888bf1111920090511133f4f444511f11f000001ccdccd5f4f45",
  "ffffffcf88897f73f35f1f014f0f014f0f814f4545g12/4f0403ffffff7f6f454f00197f73774f41815f91",
  "115f0009ffffffff17154f00017ff33f4f20f1ffffff1038f1ffffff8e8889bffbfb200801000f01000f81",
  "115b11ffffff4ffa41040803g12/002a0df22a2f115b93ffffff000f09020901311ff503080588f88f1008",
  "0f667f67baaafffffffffd9bdfffffff988aaf988a8f988faf98cb8fffffffd88acfdccecf988a8ffcffdf",
  "ffffffbaaaafbaeaaf998bff988a8f9c8bafffffff9b8a8f9cfa8f98af8ffcdecf54df4fffffff9c98ffbb",
  "fbff11915f10984f10dfcf10f14fffffff5092ff10f04f10dfcfffffff10f05f33b26f54d4cf11904f109f",
  "4f14994f11d35f9f9acf9ff8cf10904f74d44f9898c9ffffff9e88c9fbfffb8c88c98a88c9a8cfc988c9c9",
  "ffffffccdeed8f88cbfdf9dddcefcdaf88c9afbfef88c9c98fffc98888c9999ffd999bdd8f88f98ff9cff8",
  "8fc9ccdccd10404fffffff8f888f3373ff00000f444c4f010f8f00410fffffff420f4f00f20f44c4cf546f",
  "4f0100ff22262f00408f55d55f0f100f00190fffffff03002f00f0ff22222f66767f5f55d5g12/3f73f31f",
  "11911f19911f1f911f5191ffffff7f1fd11f11f31fd1d15f7fd51f71993f33b71f5191ffffff3f33bb3f3b",
  "b39f9b9d5f55d51ff19f3f3fb35f55d5f22263ffffffafabab337ff3222267aaaaab262fa322632fffffff",
  "eaafeb3f3333f2a2af766f67f3333b2222272262a327a27322262b2f2b23f33337ff222322f22f22222376",
  "76f7100051ffffff8c8899bbfbfb222333888899ffffff024f11ffffff4f025f889c9b008493546ff50001",
  "1922323711519103801144655d000d1131131f37227700f01f000011445555g12/eefeef7777f7465645ff",
  "ffff445fc5445f45ffffff44564544564f44d6f5f47f55ccdecd6676f76676e74fd64544564d445f455557",
  "5547566555f75f44577744565511004fffffff9d9a89bbfbfbf55f55f10c21151f91114101ffffff750241",
  "11000f118181ffffff13002f33222799c8891180f111f1191109ff11131f1320411ff00f510023555445fa",
  "1f49ffffffaeffab3bfffb081f090f1f1f081ffb0f5f29ffffff481f4f081f0f08ff89fc7f4d085f292a3f",
  "2fffffff4ddf4d091f090f1f19191f1d2b1f4908ff0f081f096c5ffdg18/bbfbfba8fc8fa88899a88fc9af",
  "c98fffffffe88af9aabaaba88889fcffcda88889aaaaafaaeaaba99f89a988fba8899ffddffdbb8c8da8fc",
  "8fb888cfecdccd100241ffffff9c89993373f7101201000a01f00f81004101ffffff4002f100400300818f",
  "5f6ff5ffffff22222f0040a1119131888c8f8889891113152f222326f23f0000016676671001f3ffffff8c",
  "89997777f7000111444d55010f91g12/40035100073f0481f154ff55fffffff333f700419f01911104011b",
  "00095133f3370f011122ff1f326733445555f0004ffffffffcc98ff773fff1111ff00f0ff23faffff10fff",
  "fffff0066ff00f2ff0828ff66f4ff0400ff2222ff050fff1c04ff0000ff0190ff1131fffcccff0f00ff000",
  "0ff4544f5f0041ffffffcc8889fbfbff5f55555f19114f0f83404101ffffff600241520203f2a2af5f6f45",
  "5111196262274060a145c6674f464d4009015113154f400144f00f531111445445g12/ac8889ffffffaf9f",
  "89a888f9a88fd9a8d989fffffff88ac9ecccefa88889fcefcda88889aaafafaaefaba98889a88889ecfdcd",
  "b99b9dabfa99a8f88fa8a889ffffff150041ffffffac8a893373f3200011888889000fc1f04103ffffffc8",
  "8ec944444711f1d3546f45200f092232f701f1c1058005000009000b0311531523040310f00f0200215454",
  "451800c1fffffffc89a93b73f318f081080f810f0ff10a4181fffffff842c10f028318a0815cffc50900f9",
  "2b22a708428119959f0800898889891913d70b008108f08f0802814c74c532627g19/22623f2f6a3f337fb",
  "f22633ffffffff3667fffffff23f2bffeffff22627ff262ff22f6bf27e23f2662ff227b3f33733f33623f2",
  "2ff3f22623feeg148/10004fffffff8c889f3373ff00014f00080f151f9f22632fffffff51135f889ecf10",
  "c0cfffffff00000f22322ff1519f01a0ff00000f000bff11131f0300ff00f00f00040f5555ff3000ffffff",
  "ffaf8a8f3373ff0f002f8a888f000f8f00f10fffffffc88acf00041f00808g13/22f22f004f8f11911f222",
  "2ff666f6f111f1f03000f88f88f02140f44746g13/8e8889b37ff3a20001820801820f81a26323ffffffc2",
  "134fffffff8280f1d66f45820009a22227824281ffffff9711398b898fb373158300118ef88f820001f67f",
  "673f226g13/3f73f72f2f23ff2a232f2ff3affbabffffff6f22632f22232fa2f37f7f772f222bafaaef2f6",
  "2a32fa2232f222bffffff3fff772f22232ff23f6f3227fffffff64645ffffffeeeeef7f77f746564ff64e4",
  "5476fc5464765ffffff46f6f56646474fc6c5ffffff46464d66666756f6c747d66567664f464f455757554",
  "f464546f64f464645f656451ff371ffffffbdb9b93373f31111315f5d7511ffb1337333g12/11113355d5f",
  "5ddfffd1f1f3d3333371151b1f1913111113f11fd31ffffff13113151ff3ff11331555575"]

/-- Packed bitset 57 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask57 : Nat := sunMask% [
  "g147/7fffffffffeg11/efefff7g11/eg18/befffffffffeg22/efbefffffffff6bfff37f7fffffffff7f7",
  "ff3fbfffffffff5g17/7ff7ffdg19/55g34/72ffff77ff4fd5g10/35g23/3ff5ff9fffffffff63bfffffff",
  "feg17/37fff7ffffffff7bffffffff6ffff7fe3ag15/e3affffffff77g11/73ffffffff7373ff7ffffffff",
  "fbffff3bg21/dg29/eg10/ddfffffcfeffdffefffeg17/efefffffffffdfffffcg23/dg34/dfffffbg14/d",
  "ffffffffdf9ffffff5ff9fdg12/7fffff7ffdfddg10/bfffff9fffffdg18/dffffffffdcbbffffffffdeg1",
  "6/bffbfffffffffcfbfffffffffcfffdffbfffffffffdffffdffafffffffffcefffdfffffffdbbfdfdfffd",
  "9fbffdfffffffffbfffdbffdffffffbdg23/dffff77g13/7g15/dg28/7ff5fffffdg32/3g11/dfdg17/7ff",
  "ffffdfdg14/55fdffffffff5ffdffd7ffdffdfddf7fffff7ffdff77ffdfddfdffffffff77ffff7fffffdff",
  "dg168/140g15/bg11/bffbfffffffffe4ffdg13/c9cffcfccfffffffffc23fdfffaff7777ffffdffff57df",
  "df62fff37f7g15/d3bg51/eg10/ccdffdfcdfffcfdffdfefffffcdefdfffeffeefeffefdefffdfffdfcdff",
  "dg18/dfdg165/eeg10/ccfffdbg23/ecfffffcffff8ffffdfefffffcfffdg12/eg10/dfffffdfdfffdg57/",
  "bg27/efafffffffffefffdfdfbfdfffafffefefffffffdfffbfffcfffffdfffdg13/df9ffffffff1f3ff7f",
  "fffffdffffd3f73ffdcfefdg13/cd9g15/dffffaf9dff7ffffdg14/ddfdbff9fdfdbdfffdfffffd57f7fff",
  "ffffff7g14/941bf7ffffffccfffdff7ffffdfdfff7fff7g18/d51ff5ff1fffcfddfffefffdffffffff7bf",
  "7f45fffeffdfdffbffff41ffdfffff7fffffff7ffffbf7ff7g153/7f7g18/dffdfffffff7g18/edfffffef",
  "2g13/7f5f3fffffff7f7fff7effefffff7fff4ffffddg13/7ffdff9g41/bfffffffffcf9fffffffffdffff",
  "fccg16/ccefffffffffeffffff8ffffdb9fffcfffffd9g12/bfffdfdffffffff9ff3f7ffffffeg11/effcf",
  "dbffbg13/7ffffffcffffdfff7ffdffdff7ffff7fffffffff2f7fff5f5eff8fdfff7ffffffff1ffff5g12/",
  "9ff9f5ffffff1cfff7fffffffcg10/dcffff3ffff7g11/7fffffffdfff7ffffffdg12/dg16/bffffffdfff",
  "ffdffffbdg16/5dfff7ffffffbfeg52/77fffffffffbffffffefffff666ffffffffe7f6ffffeffff77ffff",
  "effff3ff7fffffffff7ffff3f7g153/dcabffffffffccg19/bfffffffffeebffffffffddfffffcfeffdfec",
  "fffffffffcebfffffffffdfdffefaefffffdfffeefffdfbg12/bffddbg10/5d7g14/bf73ffdfffffbffbg1",
  "1/bffffffffdddffffd5fffffdg18/3ffd55g11/73fff77fff9d5g12/bff9f5g21/eeg11/efffdb7g11/ef",
  "ff7g18/dffcfdfffffff7feffffffffcefefdfffffff7fdfdffffffbg29/bf67g14/bff3ffefeffffffbf7",
  "fffffffffbffffffffeg11/afefff7f7ff7ff6bfffffbff6f77g10/73g23/3ff7f7ff7fffffffeeff7ffff",
  "ffeeffff7ffffffefefff7g12/e7f7ffffff7ffffffee6g15/6efffffeff777f7f7effeg32/7ffff7fffff",
  "f5ff3g16/77fffdfffd7g13/73f7g13/d1fffdfdfffdffffdff1ffdfffbg10/9dffff39fffdfffdg19/dfb",
  "f5ffffff"]

/-- Packed bitset 58 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask58 : Nat := sunMask% [
  "g144/7ff7fffffffffeg11/efefff7g11/eg18/befffffffffeg22/efbefff7f7fff6bfff37f7fffffffff",
  "7f7ff3fbfffffffff5g17/7f77ffdg19/55g34/72ffff77ff4fd5g10/35g23/3ff5ff9fffffffff63bffff",
  "ffffeg17/37fff7ffffffff7bffffffff6ffff7fe3ag15/e3affffffff77g11/73ffffffff7373ff7fffff",
  "ffffbffff3bg21/dg29/eg10/ddfffffcfeffdffefffeg17/efefffffffffdfffffcg23/dg34/dfffffbg1",
  "4/dffffffffdf9ffffff5ff9fdg12/7fffff7ffdfddg10/bfffff9fffffdg18/dffffffffdcbbffffffffd",
  "eg16/bffbfffffffffcfbfffffffffcfffdffbfffffffffdffffdffafffffffffcefffdfffffffdbbfdfdf",
  "ffd9fbffdfffffffffbfffdbffdffffffbdg23/dffff77g13/7g15/dg28/7ff5fffffdfffff7g26/3g11/d",
  "fdg17/7ffffffdfdg14/55fdffffffff5ffdff57ffdffdfddf7fffff7ffdff77ffdfddfdffffffff77ffff",
  "7fffffdffdg168/140g15/bg11/bffbfffffffffe4ffdg13/c9cffcfccfffffffffc23fdfffaff7777ffff",
  "dffff575fdf62fff37f7g15/d3bg51/eg10/ccdffdfcdfffcfdffdfefffffcdefdfffeffeefeffefdefffd",
  "fffdfcdffdg18/dfdg165/eeg10/ccfffdbg23/ecfffffcffff8ffffdfefffffcfffdg12/eg10/dfffffdf",
  "dfffdg57/bg27/efafffffffffefffdfdfbfdfffafffefefffffffdfffbfffcfffffdfffdg13/df9ffffff",
  "ff1f3ff7ffffffdffffd3f73ffdcfefdg13/cd9g15/dffffaf9dff7f7ffdg14/ddfdbff9fdfdbdfffdffff",
  "fd57f7fffffffff7g14/941bf7ffffffccfffdff7ffffdfdfff7fff7g18/d51ff5ff1fffcfddfffefffdff",
  "ffffff7bf7f45fffeffdfdf7bffff41ffdf7fff7fffffff7ffffbf7ff7g153/7f7g18/dffdfffffff7g18/",
  "edfffffef2g13/7f5f3fffffff7f7fff7effefffff7fff4ffffddg13/7ffdff9g41/bfffffffffcf9fffff",
  "ffffdfffffccg16/ccefffffffffeffffff8ffffdb9fffcfffffd9g12/bfffdfdffffffff9ff3f7ffffffe",
  "g11/effcfdbffbg13/7ffffffcffffdfff7ffdffdff7ffff7fffffffff2f7fff5f5eff8fdfff7ffffffff1",
  "ffff5g12/1ff9f5ffffff1cfff7fffffffcg10/dcffff3ffff7g11/7fffffffdfff7ffffffdg12/dg16/bf",
  "fffffdfffffdffff3dg16/5dfff7ffffffbfeg42/7fffffffff77fffffffffbffffffefffff666ffffffff",
  "67f6ffffeffff77ffff6ffff3ff7fffffffff7ffff3f7g153/dcabffffffffccg19/bfffffffffeebfffff",
  "fffddfffffcfeffdfecfffffffffcebfffffffffdfdffefaefffffdfffeefffdfbg12/bffddbg10/5d7g14",
  "/bf73ffdfffffbffbg11/bffffffffdddffffd5fffffdg18/3ffd55g10/773fff77fff955g12/bff9f5g21",
  "/eeg11/efffdb7g11/efff7g18/dffcfdfffffff7feffffffffcefefdfffffff7fdfdffffffbg29/3f67g1",
  "4/3ff3ffefeffffffbf7fffffffffbffffffffeg11/afefff7f7ff7ff6bfffffbff6f77g10/73g23/3ff7f",
  "7ff7fffffff6eff7ffffffeeffff7ffffffefefff7g12/e7f7ffffff7ffffffee6g15/6efffffeff777f7f",
  "7effeg32/7ffff7ffffff5ff3g14/7f77fffdfffd7g13/73f7g13/d1fffdfdfffdffffdff1ffdfffbg10/9",
  "dffff39fffdfffdg19/dfbf5ffffff"]

/-- Packed bitset 59 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask59 : Nat := sunMask% [
  "g147/7g27/7g30/bg33/efbefffffffff7g24/bg53/55g34/72ffff77ffffdg11/35g26/dff9fffffffff7",
  "g28/b7fff7g18/6ffff7g30/7g22/7g43/dg40/ddfffffdfeffdffeg23/efffffffffdg103/dffdfdg18/7",
  "ffdfddg10/bfffffdg34/dg10/dg17/bffbfffffffffdfbfffffffffdffffffbfffffffffdg17/cg12/dbf",
  "fdfdfffdg20/bffdfffffffdg29/7g13/7g47/7fffffdg106/dfffffffffdf7fffff7fffff77ffdfddg10/",
  "77ffff7g178/73g59/9cffcfccg10/bbffffffff7f77ffffdffff77dg28/3bg62/cddffffddfffcfdffdg1",
  "8/effeffeffefffffffdfdfffdg18/dfdg183/bg23/eg11/bg29/eg80/bg29/bg13/dfdfbg11/efffffffd",
  "g33/9g13/7g12/3f7g24/bg15/dffffaf9dfffffffdg14/ddfdbff9fdfdbdg39/73bffffffffddffffff7g",
  "33/d55fffffbfffffddg21/d5g16/55g23/7g156/7f7g29/7g18/edg21/7f5f3fffffff7ffffffeffeffff",
  "fffffdg22/dffbg41/bfffffffffdf9fffffffffdfffffdcg16/ddg17/ag10/dg37/bg26/bffbg13/7g24/",
  "7ffff7fffffffff7f7fffffffffag37/7g152/eg52/77g22/776ffffffffeff6ffffeffff77g27/3f7g165",
  "/ddg19/bg20/ddfffffdfeffdfecfffffffffdfbfffffffffdffffefaffffffdg28/bg10/dg16/bf7fffff",
  "ffffbg14/bffffffffdddfffffdg24/7ffdd5g11/73fff77g21/bfdg39/b7g15/7g18/dg23/eg12/7g42/6",
  "7g14/bg14/bf7g18/eg11/afffff7ffff7ff7bg10/77g10/73g26/7f7g11/eff7g12/7g12/7g12/e7f7fff",
  "fff7fffffffeeg15/7g16/effeg32/7ffff7g150/"]

/-- Packed bitset 60 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask60 : Nat := sunMask% [
  "g147/7g27/7g64/effefffffffff7fffff7f7g14/bg55/57g35/affff77ff5fdg39/dff9fffffffff7g10/",
  "eg22/7g18/6ffff7g30/7g23/37fff7g37/dg40/ddg10/dffeg23/eg15/dg100/dfdg21/dfddg22/dg39/d",
  "g20/bfffffffffdfbfffffffffdg16/dfffffffbfffffffffcg18/dfffd9fbffdg13/dbffdfffffffdg29/",
  "7g13/7g47/5fffffdg32/bg56/7g41/7g201/51g30/bg13/dg18/dfddfffffffffdbbfdfffag10/dg10/72",
  "fff77f7g15/dfbg76/dffdg15/efffffeffffdefffffffffddffdg20/dg165/eg41/eg11/ag29/eg80/bg4",
  "3/dfdfbfffffafffffefffffffdg13/dfffdg13/df9g13/7ffffffdfffffff77g21/dfbg22/9dfffffffdg",
  "14/ddfdbff9fdfffffffdfffffd57g27/51fffffffffddffffff7g45/dfdg22/d5g16/51g23/7g156/7f7g",
  "29/7g19/dg21/7fdfbfffffff7ffffffeffefffffffff7ffffddg16/dff9g41/bfffffffffdfbfffffffff",
  "dg23/ddeg16/cg10/dg23/dfdg11/bf7g41/7ffffffcg11/dffdff7ffff7fffffffff2f7fff5f5eff8g14/",
  "1ffff5g12/dffff7g11/7g41/7g89/7ffffffffeg52/77g24/effffffffeff6g20/7ff7g182/cdg19/bg10",
  "/ebffffffffddg10/dfecfffffffffdfbfffffffffdfdffefeg11/efffffbg17/bg10/5f7g16/77g11/bg1",
  "1/bffffffffdddg11/dg18/3ffdd5g16/77fff9d5g15/9fdg21/eg18/7g15/7g18/dffcg20/cffeg20/bg3",
  "1/67g17/7g11/bf7fffffffffbffffffffeg11/bfffff7f7ff7fffbfffffbffff7g39/7f7g11/eg28/7g12",
  "/e7f7ffffff7g31/eff77ffff7effeg32/7ffff7fffffffff3g17/7g22/73f7g29/dff9g17/ddg13/dg23/",
  "5ffffff"]

/-- Packed bitset 61 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask61 : Nat := sunMask% [
  "g206/bg36/eg10/bg23/bg53/77g35/effff7g42/7fffffbfffffffff7g10/eg41/effff7g53/7g237/7ff",
  "bg80/bg26/bffbg28/bg27/eg23/bfbg17/bg141/bg31/7g23/77g17/7g10/7g35/7g178/77g30/bg28/bg",
  "17/ag28/77g24/bg101/efffffeg200/eg41/eg11/eg223/3g15/bf73g44/afbg27/bffbg29/7g15/73fff",
  "ffffffefffffff7g10/7fff7g26/bfffeg22/7ff7fffeg12/73g16/7ffffbf7ff7g153/7f7g29/7g27/3g1",
  "3/7g11/7ffffffeffefffffffff7g25/bg41/bg46/eeg16/eg17/bg30/3f7ffffffeg34/7ffffffeffffff",
  "ff7g13/7fffffffffbf7ffffffeg35/bffff7g152/eg53/7g23/eeffffffffeffeg33/7ffffff7g155/abf",
  "fffffffeg20/bg10/eg23/eg11/eg15/efeg35/bg10/7f7g14/bf73ffffffffbffbg53/bffff7g16/77fff",
  "bg17/bf7g56/7g33/eg11/eg52/77g29/bf7g18/eg11/bg20/bffeg38/7ffff7ff7ffffffffeg28/7g12/e",
  "7f7g15/7g16/eg14/7effeg37/7g27/7g22/77f7g14/3g17/bg56/7ffffff"]

/-- Packed bitset 62 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask62 : Nat := sunMask% [
  "g147/7fffffffffeg13/efff7g11/eg19/eg35/efffffffff6g78/55g35/6fffff7ffffdg39/5ffdffffff",
  "fff6g10/eg41/6ffff7feg17/eg10/77g21/7g43/dg29/eg11/dfffffcfeffdg24/eg17/cg90/dffffff5f",
  "fdfdg21/dfddg51/dg10/dg30/dg11/dg34/dg18/dfffdg23/dfffffffdg23/dffff7g14/7g44/7fffffff",
  "fdg32/7g40/dg14/5dfdffffffffdfffffd7fffffffdff7ffffffffdg26/7g178/47g40/e4g16/dddffffc",
  "g10/cf7fffffffff77fffffdg10/77g87/ccdffffcdfffcffffdg18/eefeffefdefffffffffdg22/dg167/",
  "eg11/eg29/eg11/eg138/efeg13/dfdfffdfffffffefeg15/dg25/dg13/7g12/7f7g22/eg17/dffffefdff",
  "ffffffdg14/dffdfffffdfffffffdg35/77fffffffffecffffff7ffffdg29/57g34/47fffeg12/47g180/7",
  "f7g18/dg10/7g19/dfffffef6g13/7f5f7fffffff7fffff7effefffffffffcg22/dg54/cfdfffffffffdff",
  "fffcdg16/cg11/effffffeg10/dg81/7g15/7ffffffff7ffff7fffffffff7f7g47/7g19/cg10/dcffff7g1",
  "6/7fffffffdg10/dg42/dg22/5ffff7ffffffffeg53/7g22/6f6ffffffffe7feg38/7g167/ccg29/eeffff",
  "fffffddfffffcfeffdfeg10/cg11/dffffefeg33/dg12/5f7g16/7g33/ddfffffd5fffffdg18/7ffd55g16",
  "/77g45/eg34/7g18/dg23/eg55/eg21/efeffffffff7g96/7g12/eeff7g12/7ffffffefefff7g12/e7f7ff",
  "ffff7ffffffee6g15/6g16/effeg37/7g26/7ffffdfffd7g13/77g15/d5g20/dg29/dg23/5ffffff"]

/-- Packed bitset 63 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask63 : Nat := sunMask% [
  "fbbg27/7fffff7f7g15/6bbf7f3f3fffbfbfbf7fffffbfbfbf2g12/bg10/6bbfbffbbfbffb3fffffffffbb",
  "bfbfff7f7ffff25fffffffff8af9fffbfbfff219ff3ffbffffdfff4fd9g14/33g10/7f5dff8e9bfffag10/",
  "ce9bffffffff3bfdff133g11/7fff5f19ffffdfffff5g10/bbbffffff5fff1bffffffdfdfdfff5fddg12/5",
  "f35g13/dff9d9f7f777fffd9f97fd119g14/3f3f5f1ff9fff73f5ff9f9fffffff33afbffffffefbabbfffb",
  "fb6ffa3b7f3ffbfffffff37fbbffffff6ffffb777g15/ebbeffff7a3f7bfbfbg12/6ffb3b733ffff37abff",
  "bffbff33f3ff77f7g14/d9bg14/df9bffffeffff9ef9fffffffd9bfdfdddg13/dfffffffbffaffbbfaffbb",
  "cbffffffffddcg10/b8a9fffffbf99bf9ffddedg13/df9dg20/d7dfdff3ffdffffffff3bffff3f5ffbfdfd",
  "fffffff9bfddfbfffffdfddfff3f5dfffffffd79fff93dfdfdfdfdffffdfff3fddff7dffffbfafbffffffd",
  "f8adffbfffbffffff9f9bf9efcfdfffcfddfffffffdfffdg12/dfffddaf8fd9afffff9bdbf9efffddfffff",
  "fd9fffd9b9bfdff8efdfffffff99fd9ffdedff9c9dfffffffff889fffffff41faff555dff5f5fdfff5fdff",
  "fffffcbbfff11f7ffefcfdf5f7fdf998cff2f76bfffffff77d57g19/4380bff1f5ff333b3ff77f7g22/bfb",
  "fffbbb7fbbfbg10/bbffffff7fbffb3fb7ffbffffbffffffbfffbb7ff3bg19/7fbbbbffbbfffff7fffff7b",
  "f3fffbbfff7fff3627bffffffffebbbbbfffb63ff7ffffffff77ffffb6fbfffffffeffffb3f73fffffffff",
  "77f7ffbffbbaffa3f3b7afb77f77fffffff6f6ffff3f33fff66ffffffffb37f3bf776fff14c5bg12/bffbf",
  "ffbfb3b9d99f9g10/99ffffff4fbf5f9f9dffbf9fdbd77ffd898dddaffabfffffff73df19ffffff636f3b3",
  "3333f7722fff5f5fff1f91ff5f7g17/efffff7g18/dff77fddfffffff7ffffff77g10/7f5dfdfeddff76ff",
  "fffefffff65ffffffff5ff5dfffffff776fdf5f7fff77f7ff776g148/3ffbffffffefffbb3bfffb5dff191",
  "f1fffcf5g15/493f5f191fffafff99ff7f5fb9dfbdafffbfffffff6fff5fffffff6fbff95f1ffd6f3ffbf9",
  "ffbf999f99fd5g21/bffbfbffffffbd99fbffffdfffcf9g13/bbbbg13/db99f99afeabfbbfafbfbdf99fff",
  "fffe9899fffdffdffccddf9fdbfb999dffddedfff0f5fffffffdd8dbf3b73ff5bfa19dd9ffdff4fdffd4fd",
  "dg12/1951ffbf8fdf7f7ffdg12/1959f93bdffdffffffcdefdd5b175f6f22bbfff73f19f919fff6fff11ff",
  "fffffffcf9f997f7fff79ff59555ffd575fdg13/d9bfd9d11fffef9ff9dfffddg12/795fff23ff19ffffff",
  "f11ff9ffffff4f7fddf3ff3f337f7bff5f5g147/227bg13/bfbff5ff5ddffffffcfcg15/7fbfdb7333ffff",
  "ffff5f7f5fd9ddf96f66ff7d7ffd6fc67fffffffc32919db9b9dcfc899fff73fd39939f556g14/edc89bg1",
  "3/d99f9efcfdff9ff99fffffff9fffdffddffafafbbffffffa98cf9efefffbbfffbfbcf99ffffffeffdddb",
  "b9f9dfffb9dfdfdffb9fd99ffffffff20dbffffffefaa99ff7ffbefff19ffffff5f7fdfff7f9bffffffcfb",
  "fd9df7dffffffdb7f7f7fafafbb2f72ffdff9ff7fe0g14/1f7bfd6f349bfff53f1f3f3bff765ffbf2fffff",
  "ffffd99ffffffff59f0df5d1fff4f5ffffb5fdffffffff97fdf7f93ffffbfdfffffffc99cff6f76ff5f5af",
  "ffbd5ffffffffcddddffb13df4fd4dffffffffb3ffffd77dfffeeg20/6ff67fff7ffff77ffff7g11/77g21",
  "/efeeffff6efffffeff77ff7g13/7ff7ff7f67fff7ff7g158/5815fffffffcddcffbffbff4ff9ff5ff9fff",
  "ffffff76fbfffffff553f5f9d9fffbfcfffffffff8dcf9f6f7f7ffdf9ff27eg10/d5bff1f5b1f4f00fffdf",
  "dbf9d9f9ff557fff1b4ffffffffef9a9fbb73ffcff03fdf99ffcfdfdff1g10/cdg12/df9g13/bff33fdd5g",
  "15/e77f7f971f3fc3109ff9fdbf9f1d1fff7f7g16/8f9fffffffbfff9f7f9f9f7fffff3fffbg23/df7ffff",
  "fffcfdfffffffbfaf9g13/bfbfff3f3fff3f2fbfffdfffbf9f9fffffffff3g14/7ff7ff6ffffbfffbfb6ff",
  "fffffffbbffffff6ffffbffffffbffffb7fffffafffbbaffbff3ffffbg24/6ff3fbfff7bf7g13/eeg14/7f",
  "fffff7f67ff7ffff67efffffefffffffff6fffff77f7g16/efff7fff7f7fffff67f67g13/7ff77ffffffff",
  "7f77f7ffffffff67g15/b9b9fff7fffff1395f5dfd5fffffff7fbbg12/5f11ffffdffffffffddf9fbfbfff",
  "bf1f5fffffd139ffffff5ffd39ffffff7f33bbffffffff1f39ff5fff"]

/-- Packed bitset 64 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask64 : Nat := sunMask% [
  "fbbg27/7fffff7f7g15/6bbf7f3f3fffbfbfbf7fffffbfbfbf2g12/bg10/6b3fbffbbfbffb3fbfffffffbb",
  "bfbfff7f7ffff25bffffffff8af9fffbfbfff219ff3ffbffffdfff4f99g14/33g10/7f5dff8e9bfffabfff",
  "ffffffca9bffffffff1bfdff133g11/7fff1b19ffdfdfffff5fffffffffbbbbffffff5fff1bffffffdfdfd",
  "fff5fddg12/5f15g13/ddf9d9f7f737fffd9f97fd119g14/3f3f5f1ff9fff73f5ff9f9fffffff33afbffff",
  "ffefbabbfffbfb6ffa3b7f3ffbfffffff37fbbffffff6ffffb777g15/ebbeffff7a3f7bfbfbg12/6ffb3b7",
  "33ffff33abffbffbff33b3ff77f7g14/d9bdg13/9f9bffffeffff9cf9fffffffd9bfdfdddg13/dfffffffb",
  "ffabfbbfaffbbcbffffffffddcg10/b8a9fffffbf99bf9ffddedg13/df9dffbbg16/d7dfdff3ffdfffffff",
  "f3bffff3f5ffbfdfdfffffff9bfddfbfffffdfddfff3d5dfffffffd79dff93d7dfdfdfdffffdfff3fddff7",
  "dffffbbafbffffffdf8adffbfffbffffff9f9bf9efcfdfffcfd9fffffffdfffdg12/dfffddaf8fd9afffff",
  "99dbf9efffd9ffffffd9fffd9b9bfdff8af9fffffff99fd9fddedff9c9dfffffffff889fffffff41f0ff55",
  "5dff575fdfff5f9fffffffcbbfff11f3ffefcfdf5f7f5f998cff2f763fffffff77d57g19/4380bff1f5ff3",
  "33b3ff77f7g22/bfbfffbbb3fbbfbg10/bbffffff7fbffb3fb3ffbffffbffffffbfffbb7ff3bg19/7fbbbb",
  "bfbbbffff7fffff7bf3fffbbfff7fff3627bffffffffebbbbbfffb63ff7ffffffff77ffffb6fbfffffffeb",
  "fffb3f73fffffffff77f7ffbffbb2f7a3f3b7afb77f77fffffff6f6f7ff3733fff66ffffffffb37f3bf776",
  "fff1005bg12/bbfbfff3f33b9d99f9g10/99ffffff4fbf5f9f9dffbf9f9b577ffd898d99affabfffffff73",
  "df19ffffff632f3b33333f7722fff1f5fff1f91ff5f7g17/efffff7g18/dff57fddfffffff77ffff777g10",
  "/7f5dfdfeddff76ffff7efffff65ffffffff5ff5dfffffff776fdf5f7fff77f7ff576g148/3f7bffffffef",
  "ffbb3bfffb59ff191f1fff4f5g15/493f5f191fffafff99ff7f5f99dfb9afffbfffffff6fff5fffffff4f1",
  "ff95b1ffd6f3ffbf9ff3f999f99fd5g21/bbfbfbffffffbd99fbffdfdfffcf9g13/bbbbg13/db99d99afea",
  "bfbbfafbfbdf99ffffffe9899fffdffdffccddf9fdbfb999dffddedfff0f5fffffffdd899f3b73ff59fa19",
  "dd9bf9ff4fdffd4fddg12/1951ffbf8f9f5f7ffdg12/1959f93bdff9ffffffcdcddd1b131f6f22bbfff73f",
  "19f919fff6fff11fffffffffcd9f997f7fff59ff19555ffd575fdg13/d9bfd9911fffef9ff9dfffddfffff",
  "fff7fff595fff23ff19fffffff11ff9ffffff4f5fddf3ff3f337f3bff5f5g147/227bg13/bfbff5ff5ddff",
  "ffffcfcg15/7fbfdb7333ffffffff5f7f5fd99df96f66ff5d7ffd6fc67fffffff410919db9b9dcfc899fff",
  "73fd39939f556g14/ed889bg13/d99f9efcfdff9df99fffffff9fff9fdddffafafbbffffffa98cf9afefff",
  "bbfffbfbcf99ffffffedfdddbb9f9dfffb99fdfdffb9f999ffffffff20dbffffffefaa99ff7ffb6fff19ff",
  "ffff5f7fdfff7f9bffffffcfbfd9df75ffbfffdb7f7f7fafafbb2f72ff1ff9ff7fe0g14/1f7bfd6f349bff",
  "f53f1f3f3bff765ffbf2fffffffffd99ffffffff59f0df5d1fff4f5ffffb5fdffffffff97fdf5f13ffffbf",
  "dfffffffc99cff6f72ff5f5afffbd5ffffffffcddddf5b13df4f54dffffffffb3ffffd77dfffeeg20/67f6",
  "7fff7fff777ffff7g11/77g21/efeeffff66ff7ffeff77ff7g13/77f77f7767fff7ff7g158/5815fffffff",
  "cddcdfbffbff4ff9ff1ff9fffffffff76fbfffffff553f5f9d9fffbfcfffffffff8d8f9f6f7f7ffdf9ff27",
  "eg10/51bff1f1b1f4700fffdfdbf9d9f9ff557fff190ffffffffef9a9fbb73ffcff03f9f99ffcf5fdff1g1",
  "0/cdg12/9f9g13/bff33fdd5g15/e77f7f931f3fc3109ff9fdbf9f1d1fff7f7g16/8f9fffffffbfff9f7f9",
  "f9f7fffff3fffbg23/df7fffffffcfdfffffffbfaf9g13/bfbfff3f3fff3f0fbfffdfffbf9f9fffffffff3",
  "g14/7ff7ff6ffffbfffbfb6fffffffffbbffffff6ffffbffffffbffffb7fffffafffbbaffbff3ffffbg24/",
  "6ff3fbfff7bf7g13/eeg14/7ffffff7f67ff7ffff67efffffefffffffff6fffff77f7g16/efff7ff77f7ff",
  "fff67f67g13/77f77ffffffff7f77f77fffff7f67g15/b9b97f77fffff1395f5dfd5fffffff7fbbg12/1f1",
  "1ffffdfffdffffddf9fbfbfffbf1f5fffffd139ffffff5ffd39ffffff7f33bbffffffff1b39ff5fff"]

/-- Packed bitset 65 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask65 : Nat := sunMask% [
  "g147/3g40/effbg32/eg18/efbg15/7g19/bg50/5g35/dfffff77ffffdfffffddg32/7ff9fbffffffff7bg",
  "31/bg18/6ffffbg21/effff7eff7g17/6ffffb7g19/7g42/bfffffffffbg10/d9g31/efffffefffbdbffff",
  "fffffddg22/9g76/bfdg21/dfddfffffdffffffffdfdfffffdg28/bfbfbg27/bfbg36/dffffdffefffffff",
  "ffdg17/d9fffd9bfffdfffffdfffffff9fff9fffffff9g53/bg23/dg19/dg21/bg10/3bg43/bfbg11/bfff",
  "fff7g11/bffffbg15/7g20/7ffffbg175/15g30/bfbg11/9g20/dfffd77ffdddeffdfffefffffffffbdfff",
  "ffffffe36fff3377fff7g11/1fbg29/7g55/dfdfefdfff6fffffeg15/5fffdfffffff7fffdfffffff7g159",
  "/bg48/ebg10/affffbg24/eg11/effffb7g10/bg51/bg45/dfffffffefffffefffffff9fffffffdfffffff",
  "ffdg13/df9g10/6g17/77g21/d6g23/cfff7f7ffdg19/bdffdffffffcdfffdfb57fffffffbg19/15g17/7g",
  "47/dffffffffdg13/d5g16/15ff9g18/337ffbg152/67fbg68/7fffdddfffff6fffff7fffefeeffffffffc",
  "3fffbdbfffffffffbffffffd3dbfbg155/bg48/cffffbg12/7g14/6fffffdfffffcg14/1ffffdfffffbfff",
  "fffbffffbfffffffff3g83/6g20/cffffffff7g28/eg40/7g11/77g23/eefffffefffffeg20/7ff7g171/d",
  "eg30/bg20/ddg10/bfeg10/deg10/dfdffafeg15/bg17/bg12/1g18/77g11/bfffffffff9g10/ddg12/dg2",
  "1/dd5g16/77fff9f5ffffbg10/9fdg40/7g11/3g49/eg15/bg23/bfdg11/7g17/7g11/bfbg11/bffffffeg",
  "11/bffffb7g52/bffffff7g13/eg28/7g12/eg35/efffffffff7fffffeffeg32/7g32/7g22/7ffbg20/dff",
  "ffffffddfdg17/d9ffffffffdffff9g11/bg11/dffffff"]

/-- Packed bitset 66 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask66 : Nat := sunMask% [
  "g54/ebg10/bg41/ebg11/bg69/dg29/dg21/eg13/dfffbg121/bfff5g20/7ffffbg21/efbffffffeffeg31",
  "/bffffff6g35/7ffbfbg12/6ffbfb7g62/bg20/d9g34/bbfafffffbffffffffddg29/dfeg14/dg30/3g11/",
  "bg10/bg23/dffdfffff5ffffffffdfffffdg44/efffbg13/bg13/dg24/dffffdg18/effffdffffffd9fffd",
  "bffbfdg21/efff9fdg27/5fdg21/bg43/5g21/bg55/bg13/bffffff7ffffbffffffbffffbg36/7ffbfffff",
  "bg27/bfafbg12/bbfffbg19/bg10/effffbg13/7g16/3bfafb7g20/bg23/efff9fcg27/df9g13/bffffff4",
  "g11/bffffbdffffdg18/7ffff9ffffff7bffff3ff3g47/7g21/7fffdg29/dg15/eg15/dfffdfffffff7fff",
  "dg180/3ffffbg30/eg11/bffff9g24/6g11/effff97fffff7ffffbg180/3bf7g74/7g17/7ff7ff6ffffbg1",
  "5/eg14/cffffd7g47/efffffdffffdg35/9ffffff6g170/afbg13/bg79/6fffffffffbfffbfffbfffffffb",
  "g15/eg151/bg17/bg30/dffff9g33/dff7ff5g19/d7ffffbg21/ag104/effffffffbg29/eg51/7g37/eff7",
  "g17/7ff7ff7g168/dg10/ddffffbg14/bfffffffff7g10/ddg10/bg24/dfbffag14/bffbffbffeg18/dfff",
  "ffdfcg14/bbf7g11/9fffffffff1g10/cdg34/dg23/9fffffeg38/eg15/7g11/7g73/bg44/7ff7g11/bg13",
  "/bffffff6g16/b7g17/3g34/bg21/eg27/7g58/7fffff7ff6g17/7g43/dg15/dg43/dg12/5ffffffff3f9f",
  "fffff5ffdf9ffffff7ffffbg18/"]

/-- Packed bitset 67 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask67 : Nat := sunMask% [
  "g159/bg11/efffffffbg63/efbfffffffffbfffff3g55/bg65/bg51/bffffffffeffeffffffffeffafbg24",
  "/effffbg33/bfbg12/effbfbg45/bg17/bg21/bg34/bbfafffffbg87/3g11/3g10/bg47/b3g29/bfffbfff",
  "ffffffafffffffbffffffbffbfbg54/bbfbfbeg12/bffffbffbg50/ebfffff7g22/ebg10/eg104/bfbfffb",
  "g13/bg11/bffffffbffffbg39/bfffffbg171/3fffbg12/bg11/bffbfbg30/bffffbg29/bffffffebfffbb",
  "3g43/efffff7g21/7g11/7g37/eg212/bg11/bg23/eg11/bg29/eg209/bbfbfffbg40/bg29/bg11/eg47/e",
  "g16/bg36/eg29/affffbg189/bg95/efffffffffbfbfffffbg315/bfbg21/bfbg15/bg11/bg52/effffffb",
  "fbg50/effeg15/7g11/7g37/eg23/7g171/7g16/bffffffffbfffffbfffffffff7g49/bffbg14/bffbg30/",
  "7f7g11/bffbbf3fffffbfffffbfffffffff3g70/b7g43/ag13/bg17/bg69/3g29/3g20/effffffffbfbg11",
  "/bffffffeffffbg11/bg18/bffffbg75/eg68/effeg17/7g41/bg11/bfbg69/bfbg11/bg30/"]

/-- Packed bitset 68 in the quad geo8r04pos y certificate. -/
noncomputable def certificateQuadGeo8R04PosYMask68 : Nat := sunMask% [
  "g179/bg26/b7g16/bffbfffeg11/efbffffffffbfffffb7g70/7g41/7g29/3g12/7g15/73bffffffffefbg",
  "28/37fffffffffeffffbf77g17/bg27/effffbf3fffffffeg10/3g23/bg18/bfffffffffbeg10/bbg27/bf",
  "fafffffeffffeg24/efffffffffbbg23/bg41/bffffff7ffbg78/bfbfbffffffffbg18/bfbffffffffeg51",
  "/eg12/bffffbbbfffffeefffffffffbbffbfffffffbg29/7g23/bffffb7g22/bg47/b7g43/bg13/bffffff",
  "ffbffbbfb7ffbffffbffffffbffffbfffbg22/bffbffbg12/7g159/36ffbg27/bfbg26/bg17/affffffbg2",
  "1/37ffbf33fffffeefffff7fff3fbg29/7g21/7g19/7g17/efffffefffffefffffeg23/efff7f7fff7g208",
  "/eg41/eg193/bg11/bfffbbfbg38/bbffffbfbg27/bg11/eg36/33fffffffffefbfffff7g10/7g23/bbffb",
  "ffbfffeg29/eg12/33ffbg13/3ffffb37ffbg152/2ffbg50/bffff333g10/7ffffffffbef6fffff7fffefe",
  "efffffffff3fffbfbbfffffeffffff7fff3bbfbg39/bfffffffffbg36/aeg16/eg16/bbg16/bg13/7fbfff",
  "fffeg41/effffbg11/bg11/bag29/bg84/bfffffffbg44/effffffbg83/7g25/eg11/eg23/7fffffffff7g",
  "162/abg29/bg10/eg15/bfbfffbfeg11/efffeg11/efeg15/bffffffffeg10/bg10/7b7g10/bfffbb73g11",
  "/bfffffffff3g40/bffbffff7g16/77fffbf7g15/bf3g42/bg47/eg11/eg23/7g17/bg11/7g29/bfbg11/b",
  "ffffffeffffbffffffbffffbg11/beffbg41/7g16/eg41/efffffffffeffffffff7g16/eg15/effeg58/bf",
  "fffff7g22/7ffbg14/3g17/bg32/bg23/bffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R04PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R04PosYMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R04PosYMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R04PosYMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R04PosYMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R04PosYMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R04PosYMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R04PosYMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R04PosYMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R04PosYMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R04PosYMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R04PosYMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R04PosYMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R04PosYMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R04PosYMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R04PosYMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R04PosYMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R04PosYMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R04PosYMask18
private noncomputable def m17c0 : Nat := certificateQuadGeo8R04PosYMask19
private noncomputable def m18 : Nat := certificateQuadGeo8R04PosYMask20
private noncomputable def m19 : Nat := certificateQuadGeo8R04PosYMask21
private noncomputable def m20 : Nat := certificateQuadGeo8R04PosYMask22
private noncomputable def m21 : Nat := certificateQuadGeo8R04PosYMask23
private noncomputable def m22 : Nat := certificateQuadGeo8R04PosYMask24
private noncomputable def m22c0 : Nat := certificateQuadGeo8R04PosYMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R04PosYMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R04PosYMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R04PosYMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R04PosYMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R04PosYMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R04PosYMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R04PosYMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R04PosYMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R04PosYMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R04PosYMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R04PosYMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R04PosYMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R04PosYMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R04PosYMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R04PosYMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R04PosYMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R04PosYMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R04PosYMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R04PosYMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R04PosYMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R04PosYMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R04PosYMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R04PosYMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R04PosYMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R04PosYMask50
private noncomputable def m47 : Nat := (sunMask% ["g4320/"])
private noncomputable def m48 : Nat := (sunMask% ["g4320/"])
private noncomputable def m49 : Nat := certificateQuadGeo8R04PosYMask51
private noncomputable def m50 : Nat := certificateQuadGeo8R04PosYMask52
private noncomputable def m51 : Nat := certificateQuadGeo8R04PosYMask53
private noncomputable def m52 : Nat := (sunMask% ["g4320/"])
private noncomputable def m53 : Nat := (sunMask% ["g4320/"])
private noncomputable def m54 : Nat := (sunMask% ["g4320/"])
private noncomputable def m55 : Nat := (sunMask% ["g4320/"])
private noncomputable def m56 : Nat := certificateQuadGeo8R04PosYMask54
private noncomputable def m56c0 : Nat := certificateQuadGeo8R04PosYMask55
private noncomputable def m56c450 : Nat := certificateQuadGeo8R04PosYMask56
private noncomputable def m57 : Nat := certificateQuadGeo8R04PosYMask57
private noncomputable def m57c0 : Nat := certificateQuadGeo8R04PosYMask58
private noncomputable def m58 : Nat := certificateQuadGeo8R04PosYMask59
private noncomputable def m59 : Nat := certificateQuadGeo8R04PosYMask60
private noncomputable def m60 : Nat := certificateQuadGeo8R04PosYMask61
private noncomputable def m61 : Nat := certificateQuadGeo8R04PosYMask62
private noncomputable def m62 : Nat := certificateQuadGeo8R04PosYMask63
private noncomputable def m62c0 : Nat := certificateQuadGeo8R04PosYMask64
private noncomputable def m63 : Nat := certificateQuadGeo8R04PosYMask65
private noncomputable def m64 : Nat := certificateQuadGeo8R04PosYMask66
private noncomputable def m65 : Nat := certificateQuadGeo8R04PosYMask67
private noncomputable def m66 : Nat := certificateQuadGeo8R04PosYMask68
private noncomputable def m67 : Nat := (sunMask% ["g4320/"])
private noncomputable def m68 : Nat := (sunMask% ["g4320/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [26586, 62, 34351, 108714, 127252, 301585, 279242, 139831, 63959, 34421, 10401, 266355, 199446,
    10139, 42532, 68982, 161797, 205598, 243482, 69848, 64536, 282294, 266459, 64036, 123080,
    161228, 26870, 49320, 38953, 94351, 128571, 107849, 303808, 115452, 272392, 10724, 66947,
    70071, 104255, 49336, 205457, 193388, 308868, 248593, 79777, 402509, 39007, 243125, 281566,
    53578, 269881, 287359, 10848, 125149, 124934, 217622, 259368, 267651, 299062, 70939, 129934,
    27944, 11493, 11705, 67004, 111521, 104553, 11557, 104135, 166963, 368296, 139327, 80077,
    272029, 319341, 70530, 80389, 125690, 166012, 303901, 255604, 28513, 310445, 114902, 37935,
    403186, 104395, 45263, 269967, 11591, 205658, 160868, 158006, 124577, 205645, 150667, 147198,
    103338, 11632, 70884, 28238, 226556, 128747, 10971, 45273, 109437, 175794, 111353, 266581,
    294036, 112538, 39547, 205829, 112218, 28217, 163821, 169225, 28402, 248812, 205689, 12083,
    112282, 70996, 150941, 70915, 46126, 193502, 300282, 128733, 49609, 11250, 158298, 123231,
    206236, 61809, 208759, 12265, 103412, 169822, 357769, 200837, 63729, 123295, 208879, 304371,
    147444, 2487, 81745, 252819, 259735, 110022, 14757, 1978, 187062, 168888, 28864, 81963,
    198222, 193582, 321291, 116301, 14875, 340644, 329638, 162049, 148994, 48976, 130485, 123345,
    50159, 201703, 101878, 244015, 322580, 103734, 54952, 12609, 36093, 68413, 13486, 40594,
    149125, 177390, 415799, 205906, 293225, 220795, 302511, 218198, 116685, 311075, 40635, 142128,
    38214, 222772, 71572, 39705, 12789, 151416, 250051, 300396, 29562, 128773, 81869, 37945,
    104850, 327253, 158488, 348650, 54141, 71700, 177278, 268270, 240750, 186672, 50490, 233686,
    367343, 340949, 30907, 273303, 2937, 2993, 112466, 54174, 83018, 250156, 71953, 299465,
    272651, 140151, 136569, 302532, 255322, 130032, 206604, 271408, 304103, 268601, 375276,
    286969, 273349, 46890, 124697, 147654, 160970, 261946, 304746, 200400, 108040, 370712, 113367,
    180750, 3367, 159475, 335409, 36732, 103819, 237225, 228430, 241074, 69250, 29198, 47178,
    244185, 201501, 270835, 150123, 84348, 311454, 3805, 193963, 28764, 12345, 222759, 130445,
    147366, 140229, 211666, 292296, 344235, 228089, 12812, 127750, 389756, 13786, 71729, 3996,
    62216, 55665, 236571, 107353, 337861, 30928, 351872, 221168, 312888, 226588, 147313, 272857,
    81524, 301615, 136592, 259249, 180639, 304695, 130546, 317825, 40170, 130615, 181313, 128890,
    261923, 340989, 72303, 212233, 179480, 44887, 178267, 50668, 153181, 329989, 84533, 163188,
    83265, 181665, 180917, 341126, 65188, 74514, 267871, 281050, 61944, 43211, 14469, 381020,
    132008, 132020, 170894, 64193, 65583, 127123, 84892, 130991, 149235, 84902, 55179, 36572,
    273199, 151874, 38433, 177971, 152619, 193799, 301983, 98116, 334342, 164365, 56423, 151968,
    313017, 69061, 132322, 348697, 18081, 322625, 361632, 96032, 131225, 334595, 17339, 212659,
    312753, 144365, 132571, 85299, 177474, 392921, 117262, 31833, 209392, 110338, 4981, 209721,
    388278, 338197, 82798, 201481, 228069, 261896, 200722, 85505, 85521, 223488, 227886, 5161,
    50391, 325322, 149046, 54095, 97408, 80791, 104815, 54310, 50499, 71945, 267030, 72250, 15012,
    43151, 181658, 268630, 29958, 143891, 164530, 41047, 105553, 317802, 67496, 117790, 291664,
    41072, 31390, 16985, 72602, 335619, 66590, 151831, 385073, 5581, 201356, 38421, 168660,
    273492, 131086, 233932, 55946, 309032, 344254, 282588, 83717, 152707, 304567, 229760, 313033,
    327222, 197726, 325807, 152881, 178212]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [144350, 166434, 294714, 299996, 65721, 273253, 325305, 261486, 3598, 84174, 140563, 159562,
    38070, 131558, 16305, 254921, 208919, 116793, 83109, 4592, 176183, 65651, 97081, 250549,
    181606, 218497, 423060, 85895, 423083, 212793, 295094, 190586, 273755, 418651, 387582, 212846,
    287480, 357373, 423095, 273835, 341177, 356860, 295257, 421297, 262505, 352057, 348874,
    419218, 268737, 383047, 149477, 305165, 369606, 137832, 270995, 145167, 267915, 213310,
    258577, 5987, 305333, 421045, 256255, 390531, 423112, 206886, 413763, 283004, 418074, 188644,
    274246, 413781, 213383, 309432, 323067, 423135, 241484, 423146, 375489, 420633, 413456, 86855,
    413099, 182296, 221686, 177597, 312325, 317967, 202073, 269006, 86912, 202124, 270649, 263022,
    171781, 344489, 423152, 383670, 360327, 47271, 423178, 344526, 413158, 295836, 393786, 171861,
    47285, 19746, 423198, 19770, 393460, 373957, 19844, 114148, 124022, 408517, 145769, 263121,
    360313, 118624, 369176, 141266, 416754, 87264, 106199, 213740, 224016, 422147, 389206, 228472,
    383756, 393882, 349062, 20227, 87500, 423214, 171905, 182660, 194636, 148834, 354441, 274680,
    296092, 62639, 182768, 224242, 114261, 118922, 106232, 383307, 51267, 412740, 383135, 20656,
    381937, 219109, 423216, 41636, 346855, 224392, 377351, 114275, 420270, 420658, 291745, 371663,
    330043, 362839, 292989, 178017, 376458, 263676, 423247, 191659, 172507, 75271, 344996, 325363,
    187237, 315350, 378323, 127180, 178465, 127191, 67807, 231242, 391503, 263847, 119567, 119578,
    88441, 172528, 172554, 387353, 358443, 114360, 21351, 326465, 251915, 263874, 32933, 245480,
    251961, 58409, 88715, 7699, 316426, 336173, 423255, 32964, 390031, 423274, 383392, 416911,
    245537, 192112, 33003, 231493, 275366, 154532, 252172, 106360, 172813, 366001, 115307, 411427,
    338852, 323893, 356055, 341830, 264019, 381487, 369882, 257110, 380686, 22065, 192228, 383961,
    398942, 165131, 423281, 33143, 33183, 214805, 22269, 310994, 396173, 250017, 283683, 347164,
    349318, 259642, 22358, 108630, 415853, 328265, 75854, 302798, 99275, 306791, 75947, 231783,
    285599, 159965, 385668, 235173, 173348, 106439, 89627, 419259, 419449, 120334, 173426, 409086,
    331205, 328433, 245784, 397123, 197068, 348460, 403453, 416594, 369934, 106505, 231915,
    423297, 378384, 22767, 318465, 360760, 313996, 324158, 404482, 332860, 215245, 89879, 237968,
    76260, 370921, 328512, 411091, 187942, 168026, 287301, 184067, 173935, 120899, 276168, 353122,
    370010, 336517, 289350, 59729, 241719, 76812, 423320, 414454, 197329, 414002, 423338, 423346,
    423366, 321054, 8999, 59777, 353278, 420575, 345480, 272068, 99659, 198099, 403529, 307298,
    384714, 367254, 316658, 234453, 366396, 357653, 386909, 358784, 276419, 386334, 174258,
    423389, 379290, 207645, 114632, 174300, 165388, 423401, 345590, 297474, 328972, 232269,
    166659, 232316, 409231, 423408, 340288, 156317, 384137, 179821, 412846, 382343, 291153,
    204179, 324443, 397253, 329040, 216136, 361910, 350990, 24238, 225579, 265040, 249258, 307722,
    259529, 414572, 423428, 91506, 216222, 339610, 347750, 384195, 63557, 174662, 373276, 60680,
    297776, 403000, 121699, 384212, 24535, 276843, 289696, 134111, 297822, 77568, 420779, 281959,
    420313, 77625, 390669, 240206, 24786, 375113, 284259, 91912, 378258, 242883, 423453, 378043,
    252396, 358965, 269749, 345803, 25330, 377005, 134860, 292100, 254257, 270557, 308211, 175102,
    293433, 391099, 246802, 401774, 139745, 252474, 385964, 78470, 315530, 232982, 278938, 78524,
    135178, 185362, 126853, 92854, 25678, 409826, 64325, 373884, 175248, 135376, 386410, 366919]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [351447, 385352, 301554, 222370, 37382, 308592, 415602, 326994, 410662, 405641, 227674, 226189,
    382610, 148930, 337367, 334454, 334188, 383356, 298678, 233358, 64370, 205109, 205139, 423469,
    138670, 298750, 266114, 168293, 185550, 363755, 146964, 161790, 383023, 234961, 423473,
    419287, 163038, 266177, 423494, 175644, 129660, 302987, 185706, 378121, 353801]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1)
  c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 2, 1) (1, 0, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [39, 37518, 69619, 160676, 93922, 157769, 34410, 34509, 93965, 78784, 34531, 208488, 79174,
    109179, 26984, 100664, 123095, 100714, 111506, 48508, 69795, 124436, 69687, 94310, 68213,
    42548, 26955, 220097, 63097, 266336, 94190, 310418, 285985, 252727, 299006, 178917, 139845,
    79079, 195238, 100749, 34568, 38853, 94038, 315972, 293777, 44566, 272239, 377, 27052, 43601,
    78932, 106967, 314902, 161377, 34696, 111565, 248820, 94509, 27904, 311417, 369526, 45865,
    320568, 136277, 150384, 266400, 34807, 195988, 128598, 369109, 125596, 260835, 281642, 42741,
    158065, 260681, 236142, 111303, 114954, 39365, 285670, 136307, 70577, 70798, 150882, 268474,
    112561, 385129, 37637, 80484, 70800, 107957, 180332, 1782, 94629, 236323, 101222, 101234,
    95005, 53796, 140054, 112182, 63216, 163080, 46052, 375413, 150380, 70521, 140098, 70611,
    112334, 236088, 147242, 12179, 150774, 108808, 115766, 43944, 43758, 168474, 66982, 272429,
    150636, 109444, 28021, 320629, 101325, 39967, 123388, 208961, 261040, 95138, 11031, 112548,
    79617, 162039, 158268, 95012, 142805, 199762, 205855, 220391, 299958, 285724, 294052, 68428,
    223537, 2629, 250230, 35529, 127431, 166271, 50069, 127798, 236549, 209504, 284715, 72306,
    273027, 305039, 72531, 31400, 364410, 291694, 315574, 30637, 194348, 12315, 104534, 293908,
    233645, 1765, 129948, 11058, 1638, 95638, 293882, 158132, 103318, 266544, 104097, 28578,
    170653, 200039, 63341, 96211, 196491, 46743, 211627, 140218, 217651, 142938, 180445, 71117,
    151244, 81835, 310213, 29577, 327187, 12894, 206446, 294192, 107333, 404019, 82001, 175876,
    279312, 2945, 82998, 206586, 158673, 179463, 137084, 31160, 96730, 136796, 152293, 290881,
    270022, 389549, 144015, 43219, 239886, 291603, 132077, 201313, 62347, 255854, 206687, 259760,
    152697, 63452, 273223, 212592, 288228, 197505, 206733, 294969, 233820, 136915, 132770, 84205,
    97190, 383034, 131529, 126413, 16280, 364113, 30621, 54060, 28078, 11140, 101539, 79641,
    96128, 11435, 12164, 53903, 236365, 69218, 101252, 200795, 112918, 170679, 109494, 200884,
    286934, 312062, 377553, 312949, 96284, 158475, 163909, 13801, 268297, 185842, 167052, 101184,
    54870, 101796, 226791, 67407, 408598, 378809, 180027, 101387, 267023, 280940, 200287, 185905,
    209548, 209555, 175895, 400634, 168550, 217684, 160851, 81542, 381185, 13346, 31041, 253536,
    80888, 29873, 161838, 400917, 222204, 280808, 143799, 110101, 143862, 131739, 117591, 292492,
    97721, 229897, 294333, 273066, 229906, 130765, 137341, 377891, 4465, 181485, 339897, 261656,
    166378, 186031, 317468, 280528, 105130, 270580, 259759, 137482, 252898, 190444, 83758, 331720,
    56042, 3461, 262174, 97121, 211051, 72670, 74013, 45588, 260633, 262265, 85462, 82772, 348133,
    131481, 220878, 290295, 197754, 196734, 418686, 196757, 132989, 331785, 133003, 32116, 69100,
    230404, 355503, 262797, 267275, 376206, 56984, 19375, 269008, 108538, 368439, 315288, 322073,
    381344, 6555, 389825, 6650, 230732, 249691, 240850, 213970, 414140, 397463, 358147, 269076,
    230912, 364480, 407128, 318121, 355830, 224497, 7291, 285797, 401283, 7336, 251764, 75493,
    365935, 423512, 108604, 419324, 283559, 363052, 252083, 419234, 159908, 128119, 285572,
    297011, 360783, 417286, 410331, 380736, 238023, 215323, 280605, 155784, 246124, 320519,
    413710, 417589, 419684, 276302, 264619, 107687, 366351, 350603, 187348, 162736, 174559,
    399288, 45049, 419344, 232499, 395463, 409279, 24732, 356485, 401725, 146381, 146639, 60957,
    92671, 354630, 266212, 147060, 421263, 392040]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26603, 9990, 68224, 10053, 27325, 208505, 208122, 63067, 768, 123054, 239, 94143, 26923, 66925,
    94286, 157871, 27498, 115568, 402495, 150327, 34616, 179933, 249496, 61780, 79951, 11204,
    63108, 10226, 61576, 267937, 186591, 95454, 79653, 44646, 196422, 266620, 166946, 1155,
    193467, 111341, 150539, 303859, 302310, 96474, 132729, 103054, 686, 115860, 321884, 158404,
    39050, 150525, 179060, 11767, 11406, 13817, 127783, 36469, 105422, 387363, 79329, 158370,
    158209, 139345, 38961, 70954, 136404, 35971, 124917, 151021, 12035, 208176, 37969, 28417,
    125673, 64729, 294126, 38006, 2584, 71625, 97492, 300581, 96395, 178944, 40022, 187681,
    169253, 2169, 13266, 371271, 170750, 286682, 239666, 136783, 31197, 228369, 367389, 126016,
    288119, 357855, 223062, 220569, 31915, 3647, 85550, 41549, 47374, 416482, 88302, 75453, 7394,
    410850, 183393, 364663, 418103, 88901, 183837, 89774, 173665, 215814, 77243, 419367]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [69615, 63075, 34361, 9990, 10053, 157871, 208122, 239, 768, 111317, 26923, 402495, 61740,
    179933, 303824, 79653, 63108, 43847, 66925, 27270, 205444, 27431, 95454, 64777, 303859,
    189656, 132729, 10226, 103054, 686, 189306, 158209, 115860, 70954, 136404, 95411, 317576,
    169579, 42808, 11406, 250171, 211641, 286682, 36469, 228369, 153042, 27642, 79329, 38961,
    293030, 151021, 272350, 150697, 2320, 180418, 211086, 158461, 248892, 96395, 206491, 360288,
    13314, 239666, 136783, 95606, 239858, 149959, 17006, 357855, 223062, 86082, 32089, 230397,
    295534, 63838, 283215, 309748, 7394, 410850, 183837, 89774, 417558, 192693, 403658, 185073,
    419302]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [69615, 102993, 63075, 63067, 310125, 208122, 111317, 79267, 208505, 260669, 193317, 402495,
    150327, 94143, 179933, 249496, 45746, 63108, 66925, 61721, 79653, 10162, 10226, 69753, 34614,
    95454, 79329, 193467, 27963, 303859, 42808, 189306, 115860, 150525, 189279, 217634, 11406,
    189656, 169682, 367389, 126016, 132729, 686, 321884, 136404, 35971, 124917, 12053, 11767, 829,
    70405, 81031, 180428, 2556, 321984, 248892, 40022, 371271, 201725, 167373, 170750, 365498,
    36469, 228369, 205958, 17007, 369561, 31915, 85550, 347857, 295534, 323040, 63838, 47374,
    330833, 309748, 183837, 89774, 365327, 417558, 192693, 174572, 390244, 246557, 134486]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [69615, 102993, 26658, 9986, 63067, 157871, 27003, 310125, 768, 270378, 123054, 208505, 111317,
    249496, 27325, 150327, 94143, 205431, 34616, 179933, 111341, 10162, 35086, 189279, 150652,
    302310, 103054, 686, 189306, 11152, 193467, 27963, 150525, 125673, 97492, 123612, 96474,
    149159, 270411, 367389, 126016, 132729, 38789, 321884, 35971, 95660, 40556, 208176, 28417,
    11767, 180428, 208862, 2584, 300581, 13817, 96395, 40022, 67180, 371271, 201725, 286682,
    239666, 31197, 43254, 113489, 357855, 223062, 220569, 31915, 3647, 85550, 295534, 41549,
    47374, 88302, 410850, 249832, 335026, 417558, 174572, 399988, 246557, 383269, 419367]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [69615, 39, 69619, 63075, 160676, 34361, 93922, 48449, 34509, 93965, 34531, 79174, 26984, 79079,
    100664, 78784, 109179, 285985, 94310, 63108, 69687, 43847, 27052, 319, 111506, 63097, 100749,
    193317, 314902, 293777, 208122, 104179, 34614, 111317, 377, 150253, 94038, 66925, 195238,
    10162, 111565, 402495, 95452, 39245, 106977, 311417, 236142, 136307, 160780, 27486, 293803,
    368870, 79329, 217505, 136277, 161377, 281642, 53703, 42808, 260669, 150384, 369109, 375413,
    147242, 260835, 377869, 61740, 140054, 109444, 303859, 150380, 38961, 115766, 268474, 112561,
    406952, 163080, 236088, 11406, 64777, 158370, 70798, 115860, 112334, 220391, 189306, 70800,
    129950, 1833, 158268, 129782, 104534, 293030, 124917, 66982, 199762, 189500, 829, 70405,
    188166, 217983, 389405, 153042, 208961, 95005, 11140, 100997, 2278, 233645, 10930, 70521,
    150890, 79641, 79617, 1638, 162039, 80604, 211627, 189656, 1920, 158461, 168550, 95584,
    304317, 110101, 95606, 123388, 72531, 72620, 316191, 132729, 136915, 315574, 131529, 104431,
    12179, 293908, 1382, 101553, 97341, 43758, 151021, 95020, 158132, 103318, 80206, 117367,
    63341, 200884, 211641, 71117, 312062, 13612, 377553, 35529, 321984, 201004, 211688, 248892,
    206491, 270905, 105343, 158595, 81454, 40745, 400634, 13314, 365498, 341097, 143799, 36469,
    97721, 229897, 378849, 115054, 144015, 4431, 190401, 105602, 229568, 97121, 233820, 228317,
    51197, 29218, 284925, 348133, 383034, 126413, 16280, 270851, 364113, 30621, 12315, 28078,
    12130, 260945, 11435, 280396, 269915, 150610, 39637, 205855, 12053, 53916, 170653, 101252,
    2320, 35476, 375434, 46743, 188422, 178072, 151244, 29577, 250230, 38232, 81951, 280449,
    341060, 82001, 163585, 35572, 308968, 101184, 52984, 101353, 279312, 166271, 267023, 280940,
    200267, 185905, 82998, 129472, 95903, 38033, 360288, 163369, 82438, 31041, 304077, 67484,
    311139, 222204, 304718, 179463, 130701, 228360, 14444, 239858, 270022, 244045, 273066, 130765,
    327209, 290083, 16865, 186011, 374435, 153294, 286243, 137341, 149959, 15394, 180994, 244089,
    143401, 53129, 17007, 291603, 338268, 4524, 72670, 55526, 65765, 262265, 97190, 153069,
    347857, 244389, 410801, 85938, 126477, 404049, 32089, 196757, 212966, 132989, 137848, 32116,
    230397, 69100, 423521, 295534, 410817, 267275, 63838, 87464, 224200, 249691, 240850, 133948,
    202700, 397463, 358147, 269082, 364198, 159679, 374784, 309748, 88280, 285797, 88401, 401283,
    7394, 365935, 367730, 346379, 125069, 183837, 393514, 235613, 297011, 89774, 360783, 311381,
    321006, 365327, 238023, 417558, 192693, 379252, 241800, 246124, 155866, 417589, 174559,
    404563, 419344, 316086, 403658, 390244, 168842, 174736, 411668, 377783, 291295, 219626, 24732,
    318901, 401725, 77771, 368083, 91965, 51929, 139733, 134486, 60768, 134935, 142600, 168229,
    359028, 92671, 285378, 92709, 322148, 302898, 26328, 239394, 122894, 266158, 240378, 419302,
    392040]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [9990, 94190, 123095, 157769, 100714, 27270, 68213, 266336, 10053, 26955, 69361, 220097, 128598,
    125596, 26923, 205444, 45867, 27097, 38853, 114954, 94629, 260271, 303824, 70577, 266496,
    169579, 285670, 272403, 220878, 78932, 179933, 27431, 70954, 95638, 95411, 72794, 1782, 79653,
    101234, 28021, 285724, 185842, 201047, 152293, 166840, 305039, 223062, 273638, 27646, 303805,
    95466, 196009, 158209, 136404, 95138, 180332, 96128, 168474, 272350, 293882, 150636, 46052,
    299958, 69218, 96231, 170679, 217651, 189711, 286934, 142938, 211086, 163909, 261342, 404019,
    284715, 109547, 81542, 158673, 400917, 220519, 280808, 31160, 96730, 112763, 228369, 205958,
    236871, 4465, 181485, 267082, 290295, 397805, 149496, 56984, 148304, 283215, 318121, 406496,
    417286, 232016, 238481, 276812, 185073, 128400, 413830, 60957, 204624, 78453, 391166, 100585]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [26601, 52531, 94190, 166770, 112224, 157769, 235255, 266336, 26955, 61564, 10053, 78906,
    270369, 45848, 557, 10521, 180166, 157784, 205444, 69968, 26923, 27097, 79245, 179933, 94629,
    78932, 27127, 303824, 27522, 69361, 79653, 272403, 217634, 79853, 46052, 2068, 196604, 220878,
    27646, 27431, 79685, 70577, 128709, 42645, 35201, 44082, 193878, 95411, 371565, 211051,
    248610, 273638, 137690, 315971, 10337, 157960, 303805, 35960, 70872, 95258, 96128, 129903,
    61721, 272350, 1782, 211526, 69218, 96231, 101666, 81114, 261342, 101387, 65322, 81542,
    294111, 158687, 97664, 131636, 220519, 84468, 242354, 143824, 159254, 267082, 243950, 50376,
    218581, 149496, 318121, 155063, 417286, 406771, 372380, 103995, 423544, 185073, 128400,
    392118, 204624, 285404, 391166]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [102993, 52531, 166770, 180166, 208488, 64505, 100819, 310127, 208505, 235255, 69968, 310418,
    270369, 252727, 68213, 45848, 79267, 315971, 115596, 157784, 161262, 310722, 303824, 196108,
    42645, 79653, 217634, 46052, 28021, 27097, 27431, 95411, 142805, 163563, 14337, 73839, 243950,
    237023, 273638, 137690, 10337, 157960, 79685, 123239, 180332, 129903, 61721, 27522, 293882,
    193467, 81031, 217651, 310451, 185902, 311513, 13118, 151349, 284715, 65322, 97664, 280808,
    188482, 187793, 267082, 266789, 369559, 248610, 332177, 318121, 355803, 398988, 155063,
    372380, 103995, 423544, 249297, 391397, 78632]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [102993, 94190, 26910, 69968, 157769, 208488, 310418, 266336, 123095, 252727, 220097, 68213,
    208505, 128598, 272239, 79267, 38853, 125596, 114954, 310722, 70577, 108808, 43944, 272350,
    189279, 217634, 211051, 220878, 137690, 27431, 107957, 95138, 180332, 95638, 79653, 272429,
    46052, 101234, 299958, 28021, 169682, 158673, 273638, 272088, 123239, 129903, 61721, 168474,
    293882, 72794, 1782, 150636, 81031, 142938, 108924, 404019, 311513, 101387, 65322, 4058,
    109547, 160851, 81542, 13346, 280808, 31160, 96730, 152293, 290881, 4465, 181485, 369559,
    45588, 56984, 213970, 318121, 339072, 417286, 309950, 174572, 276812, 103995, 60957, 285396,
    78453]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [69615, 102993, 34316, 63075, 69619, 34361, 160676, 157741, 48449, 93922, 34531, 26984, 100664,
    78784, 310418, 26910, 111506, 109179, 220099, 69968, 208505, 314902, 142036, 169404, 27127,
    68213, 193317, 123095, 195238, 260669, 377, 66925, 42636, 252727, 100749, 111317, 111565,
    139927, 248826, 310722, 115596, 10162, 79267, 39089, 106977, 205480, 63097, 38853, 34949,
    114954, 34777, 11226, 248858, 193467, 125596, 11243, 42808, 66330, 217634, 109357, 150384,
    61721, 53703, 150528, 290855, 46052, 161381, 43758, 208744, 101234, 28021, 158132, 187052,
    147242, 28677, 124917, 268474, 70611, 11406, 150380, 54060, 189306, 150890, 129903, 12053,
    208722, 189279, 94745, 150577, 236365, 186376, 5168, 260835, 1367, 70800, 107957, 180332,
    95020, 27963, 50059, 311513, 67180, 128872, 40745, 31041, 142295, 14998, 166840, 357817,
    30023, 105633, 293539, 294386, 16280, 137690, 63254, 123496, 272088, 12130, 1382, 70521,
    123237, 79641, 95258, 70558, 142805, 79981, 205855, 28578, 53916, 136455, 312628, 217651,
    189656, 321984, 365073, 161543, 331659, 169682, 101353, 200223, 48291, 65303, 62241, 400363,
    38291, 301811, 158595, 96568, 136760, 140161, 236629, 209180, 158673, 161838, 95584, 180859,
    368839, 96742, 123388, 54622, 170396, 137341, 377891, 130913, 190401, 126016, 170952, 369559,
    15826, 56112, 15863, 310293, 331705, 208234, 56222, 65765, 248610, 248073, 200696, 364113,
    30621, 347857, 28481, 293882, 63341, 292462, 81031, 1901, 109494, 116142, 270067, 36167,
    130153, 177019, 151244, 38232, 35529, 28850, 211688, 248892, 163585, 35572, 206491, 308985,
    52984, 339642, 2882, 151349, 261192, 166333, 65322, 71888, 4058, 282115, 294071, 12465,
    175895, 163369, 149159, 217684, 14268, 12588, 160948, 167373, 223333, 280808, 341097, 110101,
    96730, 282572, 228360, 17866, 290881, 290925, 170793, 229906, 130765, 16865, 56388, 144047,
    84802, 152517, 250383, 266789, 17007, 291603, 130998, 181063, 164372, 105137, 362015, 282135,
    149325, 190538, 288266, 250720, 153553, 284925, 97186, 51241, 313288, 380362, 87464, 309639,
    249691, 207141, 365864, 213970, 332177, 253757, 146229, 355731, 325920, 374784, 355803,
    330833, 88280, 21179, 404412, 51476, 33125, 399811, 347921, 296843, 22396, 183837, 423560,
    418143, 423571, 120447, 420939, 366167, 186533, 306963, 276002, 391885, 417558, 240876,
    366201, 368794, 322406, 246124, 419686, 312567, 303743, 47726, 307517, 299785, 349724, 60372,
    193159, 121486, 91369, 411617, 399981, 174572, 276750, 100008, 423595, 408196, 103995, 174736,
    249297, 381280, 401725, 91965, 139733, 134486, 411729, 412657, 219944, 390163, 232864, 92667,
    409748, 285396, 314614, 239221, 93175, 303550, 61204, 210581, 419152, 423612, 239394, 387105,
    391421, 122894, 266158, 68192, 392040]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39, 208488, 27052, 79079, 285985, 69862, 310125, 293777, 69687, 69753, 272239, 311417, 402495,
    249496, 43849, 94190, 136307, 136277, 368870, 79477, 28043, 115860, 112561, 158065, 104179,
    11152, 39843, 115766, 43944, 168474, 375413, 72531, 94038, 319, 95138, 95638, 236088, 4431,
    136915, 37637, 377869, 70798, 79617, 66982, 272429, 220391, 829, 188166, 116363, 371271,
    31018, 350458, 300629, 220512, 31160, 72620, 367389, 3273, 97121, 316191, 131529, 136210,
    12179, 28078, 2278, 35971, 163825, 108808, 196082, 1638, 162039, 158268, 80604, 72794, 199762,
    11435, 74287, 266604, 64398, 200039, 180428, 189674, 1909, 303917, 1920, 200884, 29577,
    250230, 304212, 81951, 108924, 404019, 211854, 40022, 279312, 166271, 267023, 82998, 54888,
    105343, 13216, 95903, 38033, 400634, 168550, 222204, 304317, 217818, 143799, 136796, 277973,
    36469, 97721, 378849, 290083, 4465, 180994, 338268, 4524, 113294, 14529, 43254, 261656,
    233820, 65745, 228317, 45588, 51197, 29218, 55526, 383034, 141087, 295534, 87452, 87473,
    224200, 47374, 396915, 414206, 7291, 403357, 398988, 400511, 339072, 360783, 417286, 404507,
    365327, 309950, 241709, 192693, 174559, 307706, 210476, 225619, 395463, 350645, 60698, 291295,
    246557, 392113, 301436, 134935, 359299, 302898]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39, 63585, 166770, 100652, 79079, 27052, 235255, 285985, 311417, 39245, 43847, 161262, 100819,
    150253, 103152, 402495, 136277, 293777, 368870, 236142, 319, 115860, 112561, 269900, 151021,
    311068, 129671, 64777, 158370, 3705, 2278, 42645, 115762, 1833, 27522, 157935, 163080, 316191,
    27097, 377869, 10931, 97341, 196108, 61740, 158268, 72794, 66982, 220391, 303859, 829, 200039,
    310451, 250230, 270905, 136776, 31160, 72531, 4431, 180695, 72620, 243950, 97121, 51197,
    29218, 55526, 153069, 79685, 100909, 100997, 101557, 44050, 293030, 62105, 79617, 11435,
    64398, 80206, 236088, 188166, 13488, 303917, 1920, 200884, 29577, 67101, 81951, 279336,
    308968, 303145, 279312, 13118, 185905, 105343, 95899, 168550, 381185, 304317, 277973, 31190,
    97721, 378849, 290083, 130872, 4524, 261656, 65745, 228317, 200750, 224200, 396915, 398988,
    365327, 238023, 396497, 372380, 404563, 210476, 225619, 42062, 423544, 134186, 291295, 366678,
    342946, 302898, 371372, 136136, 139282, 100585]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [166770, 63585, 100652, 169413, 64465, 205443, 139060, 69835, 115391, 27097, 69753, 103035,
    43849, 161262, 199384, 272239, 402495, 100819, 37651, 136277, 235255, 368870, 112561, 79662,
    277822, 28043, 115860, 10931, 248835, 136210, 11152, 269900, 101557, 27522, 94766, 11610,
    124491, 129671, 285630, 93991, 125578, 3705, 95334, 44050, 28350, 52865, 151002, 266604,
    28436, 139876, 371273, 123870, 316191, 199719, 2278, 97341, 108808, 196092, 11316, 272408,
    157935, 829, 279846, 344276, 303145, 95811, 13216, 168550, 350458, 130872, 4431, 143411,
    14529, 321297, 132587, 4998, 132727, 79685, 1540, 240981, 62105, 162035, 95638, 1678, 49981,
    49996, 260899, 64398, 166237, 49119, 13488, 303917, 211736, 304184, 13931, 279336, 40022,
    116363, 82251, 261107, 29873, 304317, 40179, 136776, 229670, 46900, 277973, 31190, 284839,
    378849, 143909, 241239, 290083, 109584, 68703, 227977, 47125, 334359, 331540, 200650, 228317,
    144549, 400650, 200750, 224200, 176206, 227188, 365146, 398988, 275814, 391809, 355073,
    373215, 24004, 421431, 333169, 385814, 307616, 208418, 24307, 121727, 162815, 291295, 342946,
    354623, 351517, 185630, 139282, 100585]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [39, 34334, 9962, 208488, 48471, 69933, 69753, 69862, 43849, 205443, 272239, 100819, 42615,
    94190, 136277, 28043, 311011, 112561, 11152, 269900, 39843, 43944, 37651, 37637, 150805, 3705,
    52865, 62105, 150897, 150525, 164449, 46437, 4427, 12179, 95138, 72794, 66982, 266604, 11316,
    272408, 236088, 139876, 180428, 2436, 250230, 344276, 279312, 71391, 2991, 159142, 300629,
    220512, 239886, 3273, 29218, 139198, 136210, 100997, 101553, 10931, 28350, 1121, 35971,
    163825, 108808, 1638, 158268, 199762, 272429, 74287, 260899, 220391, 293968, 188168, 189674,
    211736, 310213, 346247, 261340, 13817, 81951, 108924, 279336, 40022, 64189, 315005, 105343,
    13216, 95899, 38033, 125729, 163563, 168550, 82485, 72234, 303234, 40179, 136776, 137084,
    143797, 31190, 241239, 190148, 4465, 4524, 367389, 113294, 143411, 14529, 43254, 261656, 4998,
    131435, 31915, 322965, 335885, 57754, 47374, 396915, 227188, 7291, 398990, 406497, 215295,
    241709, 210309, 184386, 358881, 174559, 24307, 286507, 307706, 225619, 121727, 162815, 246557,
    249331, 232673, 366678, 185630, 139282, 100583]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17c0 : List Nat :=
  [39, 102993, 69619, 63067, 160676, 9962, 93922, 124438, 78784, 208488, 109179, 68224, 69687,
    43849, 310418, 208505, 63097, 260669, 27003, 220097, 310125, 68213, 44568, 193317, 37637,
    100847, 252727, 43601, 69753, 94190, 139845, 34696, 106985, 111317, 272239, 69862, 315972,
    106967, 68243, 111565, 10162, 123095, 27904, 310722, 38853, 320568, 94038, 249496, 64620,
    45865, 128598, 136277, 266400, 27517, 11152, 39365, 150327, 35086, 114954, 79436, 28043,
    94605, 79477, 150384, 125596, 281642, 150372, 180332, 11867, 385131, 158065, 109357, 161433,
    12179, 53796, 43758, 72794, 272429, 53703, 249966, 217634, 236088, 375413, 101234, 39843,
    29278, 43944, 70558, 61721, 193467, 189279, 169531, 63216, 53775, 136210, 189306, 112561,
    70611, 42741, 45922, 12099, 150652, 46052, 64721, 108808, 28677, 36014, 140098, 142805, 66982,
    112334, 150525, 112032, 348594, 70800, 151070, 52865, 158132, 205855, 169565, 220391, 28021,
    250230, 150805, 101539, 28350, 163825, 196082, 107957, 95138, 1638, 95638, 168474, 158268,
    95012, 74287, 1799, 1315, 28578, 169237, 11767, 208862, 68428, 151426, 115007, 108924, 239790,
    177349, 96474, 116363, 63242, 159142, 43219, 139486, 369561, 300660, 140892, 206687, 291694,
    288228, 170514, 197505, 84205, 123496, 12315, 28078, 35971, 123237, 162035, 293882, 199557,
    188168, 199807, 63341, 54109, 81031, 180428, 310213, 299355, 185902, 2584, 52933, 114987,
    123612, 13817, 167065, 101184, 239570, 169682, 211854, 40022, 175876, 279312, 166271, 127798,
    189163, 71862, 209504, 65303, 62241, 267023, 280940, 400363, 2991, 82998, 82313, 175895,
    371271, 149159, 217684, 250316, 211909, 72234, 300629, 303242, 222204, 137084, 96742, 273027,
    123388, 229906, 130765, 66827, 377891, 239886, 357817, 377572, 270411, 49003, 110183, 367389,
    126016, 3273, 105633, 43254, 4773, 317468, 63452, 387363, 235686, 82720, 56042, 159516,
    179613, 139198, 262264, 31915, 200705, 85550, 16280, 104431, 11058, 95258, 80604, 79981,
    150636, 49981, 39650, 260899, 27963, 46743, 45424, 170679, 109494, 286934, 261133, 96284,
    13639, 35491, 71615, 158475, 255626, 346247, 161543, 304212, 3929, 261340, 226791, 67407,
    311513, 200223, 2882, 67180, 315005, 82411, 96568, 227813, 168550, 160851, 142295, 158673,
    180648, 158347, 31095, 35691, 170750, 217818, 111877, 368839, 143799, 96730, 136796, 143215,
    194133, 325788, 131743, 228360, 166840, 290885, 294555, 144047, 151721, 272943, 36554, 30023,
    190401, 4465, 250383, 112823, 5467, 15438, 181485, 16960, 266789, 4524, 113294, 130998,
    321297, 170952, 83695, 261704, 50223, 270580, 41171, 259759, 56001, 321411, 331720, 309183,
    115162, 116570, 45588, 29218, 153553, 260633, 85462, 248075, 136915, 131481, 30586, 141087,
    380362, 413454, 262797, 6167, 374261, 56984, 19375, 19377, 218881, 368439, 416363, 207141,
    213970, 219090, 41553, 414140, 397585, 20513, 47374, 269076, 371158, 32638, 396915, 318121,
    403257, 330833, 227188, 224449, 7291, 32712, 269152, 41697, 187556, 323808, 21197, 360634,
    254177, 365935, 37094, 275260, 365982, 58324, 214488, 395254, 394691, 165093, 51421, 335026,
    183837, 41845, 417286, 404507, 366167, 306963, 215295, 215340, 280605, 241709, 368794, 384016,
    358716, 335453, 155784, 246114, 419684, 349502, 179990, 111021, 366351, 350603, 297320,
    187348, 106597, 174206, 90862, 264655, 330590, 366424, 174559, 399288, 174572, 307706, 225619,
    77243, 265092, 100012, 395463, 60698, 363400, 148883, 246557, 249331, 134425, 383269, 390163,
    204461, 60898, 248532, 359020]
private theorem eq17c0 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 4, 3) (1, 0, 1)
  c17c0 = m17c0 := by decide +kernel
private noncomputable def c17c450 : List Nat :=
  [146639, 60957, 389349, 409748, 161183, 308365, 377124, 33984, 359166, 374120, 165716, 34056,
    421263, 142003, 308804]
private theorem eq17c450 : m17c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 4, 3) (1, 0, 1)
  c17c450 = m17 := by decide +kernel
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 4, 3) (1, 0, 1) (c17c0
  ++ c17c450) = m17 := (fastChain eq17c0 eq17c450)
private noncomputable def c18 : List Nat :=
  [69615, 26658, 34334, 26684, 9986, 108721, 34410, 111506, 79174, 69795, 100664, 79079, 34531,
    100749, 27052, 157769, 285985, 27325, 10295, 686, 250109, 160781, 161381, 346676, 70981,
    111341, 299958, 72531, 26826, 34745, 38789, 1782, 302310, 70404, 70471, 153569, 30637, 205431,
    260681, 377, 129948, 115766, 199762, 851, 104147, 236365, 320629, 147402, 206586, 74013,
    16330, 78932, 136307, 150774, 142189, 11435, 28417, 140054, 125673, 101222, 304140, 312628,
    35476, 1909, 81835, 327187, 97492, 101325, 39967, 400634, 13346, 80888, 31197, 72347, 187793,
    55526, 220569, 137681, 41549, 274819, 230912, 88302, 410848, 249832, 398990, 320519, 291295,
    401725, 92167, 160304, 419367, 204631, 387105, 175663]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [69615, 63075, 34410, 111506, 79174, 27052, 270378, 26910, 100664, 69795, 285985, 79079, 34531,
    314902, 100749, 293777, 157769, 195238, 686, 10226, 268474, 260681, 10295, 115766, 42808,
    299958, 72531, 272408, 50059, 100714, 37651, 377, 136307, 129948, 79617, 124917, 199762, 851,
    70405, 236365, 35529, 137341, 17007, 132077, 30621, 16330, 233645, 150774, 150890, 79641,
    1782, 11435, 103318, 187052, 150697, 200039, 268504, 312628, 294052, 1909, 142938, 151244,
    81835, 29577, 321984, 39967, 82001, 128872, 400634, 163369, 13346, 80888, 201725, 167373,
    161838, 143769, 152293, 17866, 74536, 72620, 261656, 74013, 55526, 132770, 97186, 131529,
    347857, 194348, 295534, 249691, 240850, 274819, 230912, 274891, 398990, 297011, 120447,
    174736, 249297, 401725, 146381, 134486, 160304, 232864, 92671, 285396, 387105, 147060]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [69615, 26658, 63075, 34334, 26684, 157741, 111506, 26910, 100664, 79079, 34531, 205443, 27337,
    311011, 100749, 250109, 42636, 148672, 42615, 161381, 195238, 38789, 260680, 69933, 34745,
    205431, 377, 11316, 293968, 272408, 139876, 290018, 140017, 150528, 150697, 104147, 236365,
    2436, 147402, 280473, 137341, 143654, 153045, 37651, 1121, 1521, 129948, 79641, 150897,
    199762, 189506, 321984, 81951, 71391, 235311, 128872, 125729, 163369, 167373, 161838, 220512,
    180859, 178965, 162138, 143819, 74536, 14529, 261656, 15558, 256018, 304661, 153569, 332177,
    57754, 274819, 398990, 366201, 210309, 249297, 146381, 92167, 160304, 232864, 204631, 285404,
    387105, 175663]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [26668, 26684, 34334, 34410, 260652, 79090, 108721, 26910, 205443, 34568, 157769, 161381,
    260680, 79063, 100741, 480, 205431, 357733, 27212, 64677, 250109, 37651, 27325, 37819, 161274,
    166946, 38789, 69933, 150272, 311033, 148672, 104340, 686, 160781, 205398, 10295, 163359,
    70404, 26826, 44579, 79162, 260950, 261040, 140017, 107968, 111341, 322455, 293968, 34989,
    101222, 272408, 302310, 14504, 48471, 10357, 10420, 136307, 1282, 104443, 150835, 129903,
    70981, 851, 79754, 147402, 14362, 267100, 304531, 256018, 100714, 38089, 1413, 28096, 79641,
    40556, 28719, 28417, 125673, 304140, 35476, 2436, 97492, 236541, 350444, 71391, 64189, 235311,
    13257, 125729, 371565, 13346, 201725, 280473, 53033, 162138, 143819, 406665, 31197, 212317,
    74536, 115100, 50188, 200505, 294851, 294980, 124901, 74013, 200673, 220569, 30667, 335885,
    171744, 332177, 245160, 395266, 423623, 219332, 372978, 366201, 280609, 366283, 372215,
    333271, 271355, 160304, 232864, 419367, 204631, 93814]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [69615, 114814, 53379, 166770, 34361, 108714, 48449, 127252, 112224, 180166, 94425, 310127,
    108348, 269588, 235255, 103014, 64505, 52572, 314902, 48509, 27127, 27097, 69968, 199384,
    142036, 34421, 252727, 161381, 198422, 66925, 193317, 10162, 124491, 108720, 139831, 161242,
    315971, 128571, 10337, 44579, 161262, 270369, 69781, 243125, 139864, 136374, 266418, 10724,
    368870, 316925, 115596, 217519, 79245, 103152, 248858, 271366, 272324, 293808, 94980, 236142,
    53490, 125139, 267937, 104518, 150380, 42781, 299040, 175785, 289985, 331608, 123239, 11489,
    45263, 52818, 49119, 11776, 205679, 129876, 79836, 45297, 236318, 94745, 166237, 11867,
    247965, 248835, 217634, 268050, 269967, 112161, 208527, 35199, 97308, 208722, 64005, 403186,
    166012, 303901, 286833, 64919, 829, 111353, 44050, 129950, 95258, 12164, 169545, 369109,
    221081, 115874, 103318, 101620, 187052, 64398, 5308, 46052, 260835, 45246, 95334, 129903,
    162039, 169225, 266544, 12265, 37834, 242853, 49901, 189306, 42645, 27944, 61740, 71084,
    39556, 53916, 1367, 125698, 158415, 12083, 272088, 70886, 95005, 11999, 95376, 53903, 12221,
    124577, 61721, 27522, 254492, 80990, 337183, 189656, 116685, 130153, 62176, 327242, 123308,
    167277, 282628, 158490, 13786, 128747, 196573, 201558, 288145, 1920, 270067, 267711, 142128,
    139407, 130445, 81114, 409997, 158312, 54242, 282730, 29577, 38232, 35529, 327253, 71268,
    365073, 13801, 69461, 61899, 116301, 14875, 52984, 233686, 303145, 46182, 200223, 200249,
    236582, 326880, 96540, 175895, 50159, 255322, 365498, 74360, 83120, 153294, 346752, 4431,
    281005, 126014, 53129, 30329, 364973, 288266, 330354, 331540, 113480, 144501, 44341, 1852,
    331695, 2320, 211611, 180788, 1901, 189674, 310451, 286202, 294424, 327147, 35336, 389756,
    201004, 331659, 261162, 159029, 248892, 196452, 2804, 12440, 308985, 81350, 180027, 107357,
    400367, 71945, 81454, 67438, 279890, 163361, 142261, 39789, 67484, 294111, 142291, 221190,
    160948, 167373, 262326, 72261, 273330, 181327, 143776, 14337, 143797, 14444, 311608, 73345,
    212296, 244045, 290083, 130872, 109584, 334475, 61944, 294824, 377891, 137384, 282200, 4458,
    142382, 200450, 117826, 243950, 170940, 299577, 63761, 97002, 271591, 227977, 40445, 346293,
    55413, 237185, 244137, 206094, 142432, 334367, 337399, 200650, 210792, 158851, 209392, 316191,
    261486, 65765, 144549, 200696, 124789, 137690, 16305, 31947, 63254, 313147, 16368, 201540,
    124545, 243706, 222810, 123612, 168900, 268297, 211688, 151313, 13931, 54393, 261179, 248213,
    164057, 164074, 65014, 151349, 151223, 65322, 200267, 115994, 223291, 38033, 301835, 73150,
    250333, 73193, 304317, 50631, 236752, 15033, 16488, 327271, 110101, 226868, 222883, 117567,
    143824, 31190, 131743, 126101, 378849, 389405, 278128, 181364, 291654, 282640, 170793, 341126,
    317768, 16655, 152393, 116906, 96002, 340998, 152411, 286697, 372255, 198727, 152483, 255767,
    369144, 115113, 43211, 152517, 14499, 5503, 72620, 415021, 181033, 270956, 15863, 117176,
    166422, 31743, 190538, 139137, 65702, 147860, 341055, 236966, 61991, 65745, 248057, 113507,
    109065, 104725, 325808, 294386, 248610, 200705, 287250, 131558, 56243, 30621, 278243, 5212,
    226723, 30680, 228134, 13488, 312949, 128641, 221138, 71811, 169193, 112440, 13906, 48279,
    40010, 14005, 30928, 185905, 163561, 96742, 136804, 178287, 228272, 273066, 180928, 65384,
    176120, 127319, 43179, 262055, 288303, 97867, 136830, 137258, 273393, 185969, 83465, 124746,
    217886, 392836, 83499, 4265, 72519]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [301925, 313073, 337872, 17007, 291603, 181063, 36574, 268423, 243174, 304611, 322666, 147543,
    261469, 152964, 284927, 228069, 97186, 208961, 5648, 50411, 423056, 230072, 415893, 418669,
    212858, 287480, 423636, 282793, 295270, 18393, 194413, 32089, 389469, 417822, 190839, 334648,
    149496, 354203, 137848, 144786, 113781, 98601, 380334, 190955, 337994, 237265, 392273, 239966,
    376145, 400600, 118480, 56693, 335796, 171676, 300847, 398663, 221592, 400424, 251044, 282949,
    379481, 404119, 315149, 380336, 105922, 325855, 5970, 381723, 201805, 201811, 397916, 206935,
    323067, 6155, 244700, 244716, 402008, 331856, 402021, 242972, 188684, 344468, 375497, 288730,
    118578, 393823, 393830, 331427, 237744, 267759, 350274, 423655, 350508, 57492, 63856, 288876,
    271052, 423676, 383756, 32427, 374299, 274641, 392910, 126580, 213922, 365864, 332177, 182768,
    207245, 394627, 423692, 395877, 230850, 352534, 408586, 291066, 367590, 290453, 41636, 214228,
    224392, 374784, 371633, 420270, 355803, 292989, 75020, 313557, 341666, 318130, 153889, 98976,
    418375, 396955, 423700, 423722, 154005, 341734, 302199, 301005, 364538, 255360, 329974,
    389736, 371683, 344936, 58075, 183088, 183111, 106285, 114320, 355916, 397479, 178465, 332436,
    388514, 420439, 88401, 401268, 306327, 37056, 172554, 7468, 373659, 183305, 372911, 325385,
    88592, 67880, 33088, 166589, 306574, 423742, 58869, 110809, 22124, 196963, 51476, 365146,
    99198, 326091, 275625, 59009, 22269, 423752, 418207, 328263, 398988, 249986, 203339, 347262,
    423560, 89545, 8178, 328352, 356271, 357052, 219364, 22737, 423760, 360760, 423571, 22805,
    89928, 120523, 247455, 238055, 375344, 307005, 417558, 423789, 67986, 366216, 401538, 396497,
    155680, 373076, 76875, 289457, 246096, 360953, 76884, 246137, 353291, 320521, 155866, 232047,
    318623, 420575, 369100, 384976, 91091, 174354, 404988, 62749, 423795, 423408, 418045, 361875,
    362041, 156317, 370269, 193114, 377437, 384137, 179821, 423808, 299785, 291153, 319841,
    197192, 421431, 324473, 208418, 387494, 91369, 115349, 179053, 372380, 220306, 156544, 423428,
    340787, 63557, 310406, 246446, 156605, 184941, 355250, 423826, 387419, 279484, 24612, 257730,
    174736, 331535, 134174, 77629, 377783, 291295, 221863, 134397, 77719, 174816, 258027, 390163,
    146610, 142600, 375206, 255309, 345831, 422458, 135012, 423846, 146665, 185303, 92709, 360176,
    366711, 243430, 377811, 316876, 326620, 342946, 308304, 418547, 330733, 122483, 373371,
    142637, 226121, 146919, 210564, 350180, 380960, 204967, 370613, 419152, 419177, 122737,
    298661, 226370, 423612, 324932, 260549, 259068, 391166, 401959, 185630, 61510, 252710, 247934,
    317294, 371884, 185710, 387123]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 2, -1) (1, 0, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 52531, 62, 34351, 34511, 43579, 63075, 78784, 43847, 10030, 64036, 109179, 63108, 301745,
    111506, 260669, 279242, 553, 111317, 157784, 34614, 106977, 79079, 260271, 282294, 42760,
    100812, 100749, 161797, 69848, 66376, 195238, 127347, 377, 150253, 42532, 64536, 94351,
    107090, 42842, 61576, 45848, 39245, 27052, 208122, 254649, 402495, 10521, 104179, 205480,
    107107, 163894, 109340, 80206, 269881, 157960, 10750, 112538, 11538, 34531, 248593, 303824,
    80604, 70323, 255604, 42808, 111565, 222485, 129934, 38961, 303859, 287359, 27431, 64777,
    377869, 70798, 115860, 49609, 95411, 28402, 222588, 11757, 160868, 147198, 3705, 2278, 80069,
    303883, 266581, 35201, 196108, 150890, 115762, 1833, 158268, 67004, 70996, 39881, 376029,
    70405, 211641, 79685, 100909, 104745, 260945, 128709, 1382, 101553, 35960, 294036, 70521,
    44082, 268474, 150610, 220391, 2378, 200004, 13486, 355285, 28764, 208879, 147444, 164011,
    104906, 124697, 229883, 128888, 268630, 105610, 117276, 244185, 51253, 5161, 168955, 112504,
    299062, 150814, 104534, 293908, 97341, 163821, 293030, 79641, 124917, 161329, 95020, 61809,
    11435, 208759, 269915, 39637, 311096, 40585, 209424, 81768, 97408, 80736, 314962, 140229,
    301873, 193683, 268270, 206491, 237081, 270905, 367343, 206527, 40745, 49807, 136569, 244015,
    103732, 97664, 220519, 278070, 151626, 186715, 242354, 212233, 115054, 123388, 292957, 117766,
    31359, 149235, 241074, 47140, 62529, 262265, 132729, 136915, 367110, 270845, 227886, 153042,
    153069, 74155, 164805, 97274, 138886, 112276, 233645, 28217, 10930, 70530, 79617, 11260,
    280396, 123231, 158940, 299133, 205855, 12053, 169822, 140114, 254921, 81745, 81795, 71572,
    243983, 68576, 158461, 81951, 81963, 151297, 71729, 35572, 62216, 101796, 101353, 199887,
    30907, 273303, 166333, 2993, 129472, 288273, 82411, 248943, 243795, 81524, 101878, 304695,
    127812, 97683, 179463, 180859, 130701, 178267, 228360, 196604, 97798, 181665, 169994, 304416,
    96811, 40266, 282678, 338151, 279634, 300130, 102152, 44302, 102187, 193754, 374435, 187793,
    43189, 273448, 159354, 309081, 137341, 381020, 180695, 190401, 338268, 130991, 55179, 151831,
    243954, 341137, 177289, 83645, 73878, 97121, 110338, 51197, 335688, 126413, 273638, 337379,
    153590, 102356, 325322, 178419, 113649, 305140, 18372, 98536, 273979, 268853, 56743, 341379,
    423856, 392653, 410683, 5987, 18966, 305377, 315197, 288601, 320845, 404189, 87464, 98862,
    171905, 365809, 325345, 274656, 224200, 274680, 333921, 224242, 392757, 374324, 309689, 20470,
    43386, 269082, 323487, 362824, 364198, 159679, 315335, 352661, 224647, 423872, 183811, 129569,
    348230, 235173, 188184, 391024, 297011, 89774, 311381, 257302, 309908, 371445, 240876, 241106,
    162681, 276186, 215573, 192871, 246124, 165338, 417589, 404563, 419344, 99967, 91506, 174662,
    349844, 423902, 385317, 48747, 411668, 390669, 91912, 392118, 293433, 168229, 315657, 252474,
    359028, 78470, 168301, 239394, 391421, 371372, 419302, 26507, 139282, 157577]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [93888, 26586, 93922, 93965, 160677, 78906, 61564, 319, 285985, 303686, 94310, 69619, 27486,
    27646, 26955, 26923, 136285, 147242, 10049, 95247, 94038, 303805, 70606, 112561, 66982,
    281642, 188166, 210730, 364397, 50499, 371565, 168621, 132698, 105176, 117347, 10156, 100997,
    1573, 28513, 193502, 1782, 129782, 272403, 200837, 211627, 96231, 163909, 280940, 82998,
    360288, 272857, 46894, 14379, 95606, 164530, 130765, 29218, 212131, 82798, 47178, 315574,
    85521, 383034, 16280, 74266, 85895, 263506, 215087, 393514, 120290, 306883, 231915, 380732,
    321006, 24732, 128400, 409302, 48082, 78632]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [93888, 285613, 160677, 45165, 93965, 94093, 78906, 125496, 61564, 169403, 124456, 768, 303686,
    26738, 128464, 586, 112019, 10049, 94764, 26955, 10156, 26923, 53451, 123062, 288037, 129145,
    129689, 1573, 127423, 210730, 96231, 384888, 50499, 168621, 137217, 40509, 70765, 147242,
    100993, 28513, 151002, 70606, 129808, 116058, 71585, 2070, 247990, 270761, 360288, 362099,
    14379, 95606, 393644, 83148, 16682, 65467, 4284, 105176, 181623, 55516, 96085, 123469, 117347,
    362839, 167771, 162556, 22397, 215107, 24732, 128400, 48082]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [93888, 285613, 100652, 160677, 45165, 100819, 63066, 129689, 45206, 303686, 69997, 93989,
    260718, 35174, 768, 26738, 64146, 299084, 112019, 311068, 330148, 129671, 285630, 39038,
    94670, 129145, 103254, 288037, 260899, 180227, 101217, 1870, 2070, 384888, 270761, 130485,
    368839, 168621, 83148, 40509, 158394, 28527, 2298, 151002, 36027, 247970, 211544, 247990,
    50499, 255633, 360288, 362099, 194126, 14379, 83311, 16682, 112491, 73718, 96085, 123469,
    56550, 362839, 162556, 58083, 22397, 76113, 385742, 231915, 302061, 287942, 301296, 420877]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [26586, 93922, 93965, 100652, 100819, 160676, 10401, 69619, 107849, 79174, 272396, 285985,
    115452, 311417, 160780, 35174, 147242, 281642, 129671, 199446, 310418, 179929, 112561, 66982,
    10139, 28513, 269900, 112334, 289970, 160709, 217651, 50499, 130485, 46894, 368839, 105176,
    55526, 315574, 266355, 70939, 100997, 158370, 46126, 199762, 205689, 200796, 200837, 311075,
    2487, 222759, 200884, 101184, 2937, 105343, 139040, 360288, 228101, 291592, 194126, 180917,
    15394, 267082, 82798, 47178, 348133, 85521, 16280, 258577, 418074, 237809, 114275, 393514,
    76113, 120290, 231915, 174559, 221013, 157471, 185550, 419287, 337149]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [93888, 39, 285613, 100652, 34511, 160677, 45165, 34351, 63066, 293757, 43579, 303686, 69997,
    301745, 260671, 111506, 49509, 45206, 129689, 125496, 63108, 26738, 94093, 768, 111317, 377,
    553, 37561, 282294, 34614, 94351, 103254, 150253, 100741, 45353, 112085, 107090, 27052, 68982,
    42842, 127347, 139976, 157960, 107107, 695, 94764, 34531, 157784, 303824, 26923, 226511,
    80206, 247970, 94911, 129145, 1833, 189474, 303859, 255604, 42808, 147198, 37994, 301585,
    53451, 327114, 222485, 27431, 163894, 222014, 180227, 222588, 330148, 260945, 128709, 288037,
    28186, 299084, 95411, 160868, 100909, 272040, 377869, 3705, 2278, 282176, 39391, 35201, 79641,
    2298, 67004, 39637, 94670, 71632, 168621, 282573, 268630, 79685, 269623, 268223, 293908,
    115860, 54070, 11031, 115762, 151002, 161329, 299133, 127423, 254886, 29399, 322495, 2070,
    247990, 237081, 384888, 82966, 270905, 104906, 255633, 130615, 362099, 194126, 242354, 325784,
    83148, 4284, 16147, 40509, 229093, 123469, 367110, 270845, 64777, 104745, 70684, 112276,
    68370, 11693, 35960, 97341, 70525, 293030, 61781, 80232, 43921, 48907, 124917, 151021, 70592,
    280396, 269915, 123231, 104097, 188406, 40585, 2378, 200004, 29411, 96231, 209047, 130380,
    36149, 229422, 243983, 200943, 28854, 101353, 151335, 367343, 315721, 343377, 101820, 54174,
    142946, 206527, 158617, 14190, 40124, 82411, 299230, 71427, 129328, 248921, 248943, 50589,
    61935, 261269, 243309, 142150, 110091, 127812, 97664, 375277, 179086, 14379, 105408, 178267,
    165868, 151706, 104982, 3051, 386707, 169994, 241342, 96811, 112491, 279634, 96897, 362150,
    138807, 102187, 193754, 84743, 98038, 337605, 85842, 282604, 18139, 313048, 96085, 132727,
    136913, 335688, 273638, 51241, 153042, 163648, 138886, 396700, 357453, 270233, 198809, 171439,
    56550, 230239, 43386, 323487, 245183, 391721, 162556, 58018, 22397, 242578, 76113, 231915,
    198018, 89879, 173537, 367151, 371445, 403458, 287942, 361221, 77605, 146317, 160588, 420877,
    234961, 226412, 419302, 42503, 377291]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [62, 10030, 43847, 100819, 169403, 78906, 78784, 106977, 26955, 66376, 10049, 26768, 287359,
    303883, 10750, 168407, 66364, 1573, 28402, 124697, 10156, 260718, 78892, 1382, 360288, 137217,
    260271, 64528, 70765, 53978, 104534, 233645, 38961, 70798, 28217, 101553, 112538, 79951,
    193878, 268110, 268474, 80604, 220391, 70323, 109340, 30907, 270761, 181290, 97683, 186715,
    228360, 304416, 300130, 65467, 102152, 241074, 110338, 212131, 260633, 227886, 183811, 404563,
    385317, 390669, 26391]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [43847, 100819, 27270, 169403, 78906, 107002, 26955, 93989, 79110, 66376, 303804, 38876, 48519,
    10750, 220125, 66364, 10156, 199413, 1382, 300570, 101009, 1195, 28402, 11841, 228033, 308910,
    136745, 360288, 97683, 260718, 64528, 78892, 53978, 1573, 64878, 53827, 38961, 70798, 101553,
    268110, 158268, 220391, 81661, 304213, 2696, 236541, 272485, 270761, 49777, 181290, 49814,
    196604, 304416, 170816, 300130, 65467, 241074, 69433, 117289, 212131, 260633, 383037, 291100,
    410249, 33372, 216124, 99860, 404563, 232467, 276780, 77185]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (7, 8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [62, 100819, 27270, 169403, 63075, 107002, 93989, 129671, 79110, 38876, 303804, 94968, 10764,
    48519, 199413, 11841, 220125, 42615, 10156, 64146, 1263, 1382, 101009, 268110, 1195, 228033,
    308910, 136745, 128542, 70010, 112514, 64878, 53827, 12240, 1502, 49981, 227851, 81661, 61829,
    228160, 304213, 236541, 46829, 272485, 270761, 223304, 95913, 229670, 368839, 186715, 261994,
    170816, 169279, 69433, 311693, 383037, 5184, 144608, 268807, 337427, 213056, 291100, 57886,
    33372, 99860, 423909]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [62, 10030, 100819, 78784, 93989, 63075, 79110, 106977, 303883, 129671, 285630, 10750, 199413,
    64146, 101009, 28402, 228360, 70010, 104534, 1382, 136745, 383037, 10139, 128542, 112514,
    70798, 101553, 112538, 268474, 158268, 36027, 49981, 220391, 70323, 13486, 236541, 46829,
    272485, 30907, 270761, 304695, 97683, 229670, 368839, 186715, 123388, 304416, 170816, 137217,
    16694, 300130, 169279, 327417, 18696, 57886, 371668, 183811, 423902, 385313, 390669, 239394,
    26391]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (5, 8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [93888, 34316, 285613, 26620, 62, 45165, 100652, 63066, 63075, 301745, 69997, 49509, 45177,
    26880, 100819, 45206, 34531, 150253, 26738, 112085, 242104, 79110, 93989, 247942, 38955,
    70010, 45353, 553, 281566, 129145, 35174, 38876, 236377, 42842, 10139, 247665, 103254, 157960,
    94968, 34949, 66330, 34777, 26870, 128542, 70592, 94544, 26923, 222485, 199213, 11841, 310693,
    226511, 95062, 27985, 129671, 38823, 53451, 289970, 199350, 150577, 222588, 285630, 64146,
    49981, 94670, 147198, 94911, 1263, 279574, 101009, 299084, 95411, 124615, 364365, 199413,
    100909, 3705, 53827, 53789, 282176, 101557, 62109, 79639, 150897, 151002, 269907, 36027,
    103383, 44770, 1219, 161360, 139336, 79685, 2278, 64878, 115923, 11977, 70530, 300282, 198150,
    49996, 288014, 236365, 117396, 159021, 243755, 226533, 40509, 30477, 123469, 367110, 36840,
    5184, 337919, 112514, 11693, 12240, 39391, 97341, 71038, 37909, 188404, 322495, 261096,
    243983, 196516, 200943, 304213, 220769, 3929, 28850, 12909, 55619, 240750, 237079, 113062,
    104906, 151180, 95811, 198534, 196074, 38295, 167355, 50589, 97646, 217701, 97664, 362099,
    159198, 111886, 237110, 194126, 168621, 104982, 261998, 212324, 170816, 169279, 73583, 337605,
    65480, 132468, 208557, 30369, 136913, 181218, 16290, 163648, 72739, 64779, 104745, 80346,
    12236, 1502, 95502, 269900, 35960, 196108, 193467, 280396, 158940, 104097, 28578, 260899,
    40585, 223106, 81661, 149042, 294128, 114932, 130380, 206282, 127715, 314962, 13567, 229414,
    151253, 28805, 299390, 68620, 270881, 185774, 236541, 46829, 13962, 272485, 367343, 67180,
    166333, 117431, 338237, 268532, 292437, 188443, 109720, 4058, 315005, 14190, 71427, 286866,
    248943, 261107, 103440, 236439, 209599, 81571, 286971, 16450, 233882, 50641, 229670, 368839,
    14378, 16500, 186715, 177079, 127095, 357180, 151706, 124735, 118012, 386707, 105442, 46457,
    16694, 16731, 40247, 244332, 72480, 294598, 73597, 212056, 361658, 282266, 294657, 310293,
    123438, 84054, 212437, 226960, 233816, 313049, 223478, 132727, 16364, 74155, 84266, 138886,
    273791, 327417, 144608, 396700, 270233, 198811, 355437, 337427, 213056, 295343, 197841, 18696,
    5788, 237423, 230239, 312075, 287047, 423929, 392653, 396789, 51286, 323487, 245179, 32678,
    291764, 291100, 57886, 358278, 403295, 58018, 402127, 58083, 346465, 322326, 336298, 208358,
    394731, 374029, 203236, 173197, 259314, 120069, 264264, 22397, 33372, 340232, 228691, 421163,
    186844, 339050, 242578, 99301, 406158, 231915, 339132, 237960, 240045, 371445, 247470, 354725,
    166659, 184749, 24023, 330636, 24126, 165471, 307616, 184849, 264939, 77106, 287940, 340764,
    361579, 24436, 340397, 359491, 423888, 385313, 386625, 62976, 308670, 359282, 319241, 404821,
    253525, 420877, 233450, 234961, 337134, 26391, 226412, 398287]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [160677, 34351, 111506, 123082, 260671, 43579, 303686, 61592, 63108, 94093, 768, 125496, 111317,
    27052, 68982, 169413, 139976, 301585, 157784, 34614, 186643, 100749, 10764, 10377, 107090,
    282294, 10750, 377869, 163894, 39637, 303859, 45273, 94351, 79001, 277822, 377, 1382, 115860,
    35201, 49609, 67004, 1694, 222014, 11538, 70323, 100942, 160868, 2466, 384888, 255633, 268630,
    62034, 127347, 28527, 28186, 54070, 124917, 44082, 43758, 2296, 123231, 39623, 101217, 115661,
    200004, 81699, 36149, 81795, 50059, 101353, 71888, 142150, 304695, 127812, 242354, 83148,
    169994, 96811, 300130, 362150, 152881, 229093, 62529, 123487, 270835, 178402, 391721, 162556,
    183811, 361221, 239394, 419302]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [26587, 38766, 34351, 37526, 160677, 303686, 61592, 43579, 260671, 94093, 123095, 108273, 768,
    63134, 111317, 100741, 64546, 27052, 301585, 157784, 107002, 139976, 282294, 34614, 79486,
    220125, 27787, 10377, 695, 39637, 68982, 377869, 67004, 300250, 303859, 45273, 360399, 2070,
    255633, 69433, 68781, 62034, 303804, 108808, 28369, 272350, 1195, 1694, 39623, 227851, 11714,
    100942, 2466, 308910, 209470, 169174, 384888, 101353, 201184, 376114, 129328, 127812, 242354,
    152881, 131250, 64408, 50313, 270835, 328246, 363153, 399018, 409229, 297617, 99860, 361221,
    419302]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [26587, 38766, 34351, 37526, 160677, 61592, 123095, 108273, 63134, 103035, 239544, 53578,
    107002, 169413, 79486, 27787, 186643, 10377, 125545, 300250, 277822, 303804, 1195, 79743,
    45273, 125563, 227851, 158944, 11714, 199566, 255633, 31172, 294539, 294359, 68781, 62034,
    199453, 48592, 108808, 28369, 293030, 272350, 1315, 2466, 308910, 209470, 169174, 177351,
    201184, 376122, 12516, 136599, 130670, 242354, 126120, 317676, 131250, 140980, 208234, 69433,
    178402, 331088, 374773, 154819, 338893, 394764, 363153, 407292, 155063, 409229, 307613,
    297617, 423945, 315426, 353774, 415242]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [26587, 123095, 63134, 279242, 108273, 260669, 103035, 100749, 111317, 44634, 277822, 27787,
    69835, 169413, 79743, 10764, 53578, 45273, 79486, 34828, 186643, 100942, 70939, 377869, 39869,
    28436, 158944, 11714, 151117, 50059, 180917, 212422, 68781, 356717, 48592, 28350, 108808,
    112530, 49609, 150890, 124917, 70558, 48619, 39623, 1315, 151044, 158423, 170118, 2466, 29608,
    164011, 177351, 45491, 101353, 199887, 71888, 376122, 12516, 160933, 372232, 180859, 277973,
    143889, 126120, 151667, 45330, 143257, 229906, 199951, 211033, 51153, 208234, 50313, 62529,
    248073, 270835, 178402, 331737, 423960, 18485, 388331, 154819, 283683, 394764, 363153, 183811,
    102853, 409229, 307613, 239394, 391421, 415242, 226424]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [34316, 62, 100652, 63075, 78784, 100819, 260669, 301745, 26910, 111506, 123082, 220099, 10401,
    169413, 106977, 26880, 10139, 285630, 69848, 42636, 129671, 282294, 35174, 195238, 266355,
    111317, 100812, 42532, 111565, 377, 109309, 100749, 64536, 93989, 27709, 272396, 53578,
    277822, 114954, 34777, 243562, 66330, 714, 103254, 150384, 308868, 186643, 269900, 198150,
    303883, 79932, 10750, 39038, 26870, 402511, 291315, 226511, 290855, 34949, 28527, 205658,
    222302, 2278, 49609, 124917, 70558, 289970, 279846, 79641, 151002, 94670, 53703, 368296,
    101217, 311068, 45273, 147198, 11632, 112538, 70530, 62105, 206236, 299084, 151034, 208759,
    95166, 70323, 166963, 100942, 316017, 208744, 175794, 64777, 70939, 3705, 103383, 260899,
    48240, 37935, 189279, 150577, 80069, 100909, 266581, 95502, 1382, 300282, 67004, 12053, 49981,
    179233, 288014, 236365, 130307, 81699, 164011, 123461, 79685, 12130, 46126, 101557, 10931,
    150890, 193467, 158132, 28436, 157935, 248812, 107279, 268480, 36167, 127715, 97408, 151253,
    159021, 28850, 55619, 50059, 101353, 30907, 166333, 40065, 128872, 101910, 160933, 277973,
    178267, 381010, 4674, 47125, 40509, 3598, 181218, 5161, 53789, 28217, 97341, 196108, 71038,
    150931, 13486, 312628, 220795, 139081, 40649, 314962, 96284, 330272, 67101, 321984, 168888,
    270881, 71729, 46829, 104906, 367343, 48291, 54421, 38291, 4058, 286866, 248943, 130485,
    50589, 302532, 244015, 206604, 209599, 237110, 368839, 228360, 83109, 143889, 241239, 45330,
    31229, 83311, 46930, 169279, 44302, 181425, 292334, 73718, 54622, 187793, 84802, 137341,
    143401, 143411, 4634, 341137, 73878, 152881, 282266, 317618, 273606, 208557, 97161, 363957,
    400650, 237023, 201481, 335688, 223488, 200750, 270835, 227886, 123496, 68812, 166072, 70521,
    95020, 1678, 103412, 149046, 200837, 109494, 254921, 147444, 81745, 112960, 142922, 206282,
    81795, 128757, 13612, 71572, 151416, 117396, 71700, 12930, 211544, 240750, 163585, 35580,
    169671, 13962, 228182, 67180, 273303, 29706, 164104, 109722, 71888, 112466, 270761, 96568,
    14229, 261107, 65355, 291592, 142148, 236439, 331076, 161838, 304695, 286969, 130615, 116842,
    233870, 50641, 180859, 194126, 341097, 186715, 17866, 123388, 151662, 107432, 169992, 279624,
    16694, 280134, 46207, 96878, 112489, 299543, 166853, 292957, 166038, 73611, 337605, 43189,
    49830, 150108, 127123, 130998, 261643, 55179, 369559, 56112, 310293, 123870, 331705, 84054,
    250724, 65721, 325305, 208234, 187551, 105223, 164792, 248073, 132727, 178402, 72739, 262302,
    316729, 74155, 84266, 325322, 128985, 327417, 32017, 230090, 190821, 18485, 218653, 362511,
    118403, 197841, 133244, 392586, 335842, 98701, 313288, 182176, 398714, 423981, 423984, 5987,
    18966, 380362, 331854, 424002, 221666, 424023, 376230, 404189, 19231, 237809, 224200, 224242,
    146249, 198960, 383864, 416025, 383135, 283357, 362839, 419415, 263676, 291764, 176881,
    423872, 346319, 119283, 183054, 364588, 167822, 345056, 58949, 208358, 192257, 374029, 203236,
    386812, 120069, 183811, 183837, 176442, 391809, 186516, 348450, 385742, 231915, 313996, 89913,
    242600, 178588, 326122, 241106, 387325, 322406, 246124, 416670, 184342, 318631, 312567,
    307616, 195157, 156490, 249258, 259529, 340773, 359461, 390669, 419275, 24871, 424034, 25330,
    301436, 270557, 25525, 424048, 315530, 303550, 93487, 157471, 185550, 239394, 391421, 234961,
    337134, 419287, 26391, 139282, 78718]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39, 157741, 34351, 52531, 93922, 43847, 10030, 310418, 79079, 279242, 205598, 63585, 63108,
    161797, 150253, 157784, 64036, 169404, 27052, 94351, 39245, 199446, 139060, 66376, 163894,
    34531, 123063, 293777, 248593, 402495, 205480, 242104, 157960, 129934, 115860, 151021, 287359,
    109340, 80206, 255604, 42808, 28021, 107841, 553, 27431, 104534, 377869, 28677, 28402, 281642,
    272426, 158298, 39881, 49996, 376029, 220391, 303859, 28764, 80736, 211641, 50399, 310722,
    112504, 115762, 158268, 205689, 269915, 160868, 160709, 40585, 311075, 222759, 243983, 250051,
    151297, 193582, 270905, 371273, 193705, 51197, 47178, 244185, 153069, 147242, 80346, 70915,
    150814, 180332, 11705, 44082, 293882, 95411, 70996, 48619, 280396, 158940, 39637, 205855,
    34972, 2378, 200004, 217651, 2487, 209444, 250230, 81963, 54141, 62216, 103732, 301615,
    180639, 375276, 40179, 179463, 128888, 280808, 340989, 196604, 229906, 164598, 212071, 374435,
    180695, 31390, 110338, 4981, 85521, 51241, 51253, 153590, 165896, 164805, 252993, 393763,
    423929, 401000, 392653, 98685, 258577, 418074, 98862, 207141, 114275, 191718, 75239, 318479,
    76260, 165338, 99967, 91506, 174662, 384212, 42062, 411668, 78470, 169390, 168293, 141992,
    371372, 26507, 157577]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [93888, 39, 285613, 45165, 34351, 69997, 63066, 43579, 64036, 79110, 45353, 26738, 63108,
    150253, 124418, 70010, 128542, 34614, 94351, 157784, 157960, 115860, 242108, 64146, 553,
    269881, 34531, 27431, 151021, 376029, 80206, 222588, 42808, 163894, 28402, 39637, 49996,
    222014, 70336, 303859, 151297, 268630, 377869, 112514, 260945, 70592, 124615, 80736, 196516,
    95811, 371273, 362099, 128890, 177079, 127095, 136913, 367110, 80346, 1474, 233645, 35201,
    115762, 1833, 95411, 280396, 123231, 36027, 311096, 160868, 40585, 200004, 3790, 28764,
    130380, 36137, 36149, 13567, 180445, 243983, 237079, 206527, 243309, 101878, 127812, 97664,
    179463, 229670, 14378, 83148, 104982, 124735, 159249, 327209, 304416, 96811, 236665, 72442,
    4284, 73583, 212056, 96085, 153590, 270233, 320251, 56550, 237423, 287047, 423929, 392653,
    98685, 323487, 245179, 391721, 413188, 293707, 58018, 58083, 59272, 302063, 371445, 24436,
    99967, 91506, 232523, 411668, 141458, 420877, 419302]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (3, 8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [26587, 285613, 157741, 26620, 63066, 45165, 115389, 69997, 49509, 79079, 150253, 157784,
    139060, 63585, 205598, 242104, 45177, 169404, 281566, 70010, 64465, 115463, 279242, 107841,
    34972, 69835, 79110, 103035, 269907, 66799, 61576, 236377, 39869, 136346, 101113, 38823,
    128542, 553, 112514, 293927, 255595, 160709, 64146, 247665, 377869, 279574, 136297, 115661,
    188443, 200445, 38955, 199413, 1263, 101009, 293882, 48619, 158298, 36027, 161360, 49996,
    293970, 70394, 409798, 151117, 151297, 197485, 95811, 338237, 243755, 128890, 107420, 229906,
    5433, 374435, 288317, 151804, 226533, 136913, 16290, 5184, 139336, 104745, 80346, 150814,
    35960, 95411, 104097, 260860, 124615, 161814, 200004, 130103, 268499, 81784, 13567, 243983,
    261340, 255709, 68436, 237079, 101816, 198534, 292437, 82275, 315005, 125731, 97646, 143124,
    111383, 362099, 159198, 40797, 14378, 177079, 127095, 151667, 357180, 104982, 180917, 15466,
    113353, 54676, 226960, 51153, 50313, 158884, 84277, 273791, 270233, 288586, 220902, 365704,
    6160, 249079, 119042, 245179, 322326, 377364, 203128, 302063, 371445, 186237, 396202, 59729,
    384043, 249223, 257601, 24190, 165471, 361579, 24436, 395456, 326294, 252523, 373751, 395500,
    238989, 308666]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [157741, 34351, 102993, 63066, 26620, 115391, 205598, 161797, 34531, 139060, 63585, 64036,
    69771, 123095, 43598, 69727, 281566, 199438, 64465, 233562, 28043, 103035, 236389, 53428,
    248593, 402495, 68213, 279242, 123063, 38953, 205480, 49320, 199446, 79110, 48518, 129934,
    27963, 128542, 94351, 49430, 125578, 115860, 11705, 39869, 66795, 255595, 80207, 312114,
    199626, 101105, 69835, 107849, 11316, 272408, 115661, 160709, 112348, 151297, 193582, 169404,
    310722, 1263, 196092, 101082, 28677, 115949, 95638, 49996, 70655, 160868, 11610, 109437,
    81031, 28764, 311075, 80736, 65303, 95811, 168550, 5433, 209233, 14529, 253998, 144439,
    322843, 47178, 112282, 53825, 28350, 180332, 79617, 43758, 293882, 95411, 226556, 142805,
    79662, 205689, 158298, 409798, 36127, 217651, 272719, 40635, 304184, 261340, 81963, 54141,
    197485, 50490, 113062, 188143, 101841, 125729, 201703, 81524, 367319, 180639, 193705, 280808,
    14378, 166840, 127095, 84533, 290925, 137181, 229906, 243860, 143966, 153257, 278181, 55043,
    212079, 68703, 180695, 15466, 171078, 244185, 84178, 51253, 50399, 158884, 84277, 165896,
    320251, 423929, 401000, 287506, 207141, 412740, 119042, 114273, 422871, 191718, 75239, 402129,
    88581, 424071, 41815, 377364, 203128, 8258, 339132, 76260, 396202, 59729, 355073, 384043,
    307565, 414572, 399307, 91506, 384212, 216793, 252523, 395500]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (1, 8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [26587, 69607, 34316, 26620, 166770, 62, 63066, 100652, 45157, 79175, 220099, 115391, 129704,
    64465, 169413, 108720, 160729, 26880, 142036, 325, 198422, 103035, 128563, 61671, 26738,
    93989, 79110, 128542, 44579, 161254, 279242, 129671, 10139, 285630, 247942, 277822, 38955,
    69835, 242113, 233562, 64567, 370654, 109200, 281566, 53578, 124418, 10891, 408047, 49334,
    303831, 148672, 27709, 385410, 104518, 285644, 95169, 247965, 199696, 150577, 45263, 49119,
    101034, 208527, 70939, 79639, 266646, 66795, 293927, 48240, 255595, 293970, 53827, 1263,
    103383, 266544, 1315, 1219, 49996, 64398, 157935, 185734, 205658, 199626, 10931, 49981, 70476,
    37998, 125698, 97341, 1453, 36027, 70241, 103318, 28578, 260899, 282176, 101557, 108808,
    101082, 162035, 299084, 95411, 198627, 199780, 115713, 28436, 95332, 70525, 151002, 48619,
    71038, 12265, 70558, 39869, 49901, 68370, 95502, 70530, 123237, 266478, 193467, 260860, 1349,
    196108, 62105, 163097, 108390, 209470, 13669, 54269, 13731, 159021, 3938, 151117, 81297,
    55619, 43054, 40010, 54393, 294313, 237079, 52986, 228182, 67410, 188443, 116387, 14469,
    66590, 243950, 4634, 255940, 243954, 311456, 311641, 344139, 73926, 316191, 62514, 143654,
    144549, 200722, 354972, 97224, 1502, 2362, 169822, 80990, 222033, 337183, 211611, 268499,
    290803, 13531, 206282, 314962, 46784, 38195, 322539, 110007, 103579, 29562, 71618, 13716,
    158502, 2681, 74290, 13890, 50479, 261179, 2804, 177351, 50059, 12442, 199869, 303145, 116349,
    151180, 48291, 67180, 95811, 71399, 109722, 222054, 185905, 81454, 128656, 376122, 130027,
    116409, 255322, 367319, 12516, 130546, 185935, 40179, 286971, 16450, 159198, 152242, 74362,
    233882, 229670, 16500, 14389, 236785, 278128, 151662, 282640, 159249, 164559, 300648, 5435,
    346752, 43247, 15466, 200419, 151776, 137428, 96032, 40441, 346293, 261830, 164746, 31764,
    123870, 147860, 211033, 226960, 101488, 51153, 322666, 187551, 65767, 144542, 223478, 400650,
    118167, 132727, 131435, 84178, 206182, 227886, 5184, 356717, 189951, 282706, 74141, 112867,
    124812, 112898, 115923, 115874, 243680, 107265, 80954, 220402, 123549, 196565, 127015, 200044,
    294128, 142898, 80755, 201582, 321425, 286202, 326659, 299366, 250654, 67101, 261340, 28850,
    163850, 268295, 185774, 211544, 46829, 337982, 13962, 315721, 201117, 268331, 158571, 242172,
    319441, 282115, 206527, 151518, 82438, 266759, 303190, 160948, 211909, 140287, 244303, 304084,
    280380, 206623, 50619, 372232, 73309, 140676, 294539, 143221, 105422, 137130, 29958, 378849,
    143889, 126120, 17866, 127095, 151667, 107420, 180917, 54622, 109584, 170894, 319408, 54676,
    312175, 109041, 380281, 261815, 190538, 47125, 123438, 65702, 179114, 117228, 109962, 325808,
    143675, 123461, 200696, 136913, 206167, 123487, 200750, 178402, 72739, 158884, 325322, 50411,
    97274, 136455, 244200, 13488, 29399, 45424, 292462, 355285, 112598, 61854, 30798, 101278,
    304184, 81784, 255626, 320635, 185831, 239570, 206491, 65014, 340949, 164088, 107950, 96568,
    152188, 39789, 250407, 131743, 126101, 137181, 228272, 118012, 31229, 181665, 362007, 361658,
    222701, 158872, 74561, 200709, 36840, 316729, 103877, 74164, 166072, 218497, 230072, 144608,
    400391, 126444, 212884, 348801, 341177, 319581, 362348, 331737, 282795, 348858, 198809,
    389469, 356864, 334648, 211190, 415338, 267915, 182176, 133304, 398714, 288586, 381721,
    251109, 293094, 256255, 56895, 424089, 106035, 188637, 86582, 424002, 182212, 283034, 19063,
    244682, 19084, 145338, 424023]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [262874, 323076, 251226, 402008, 402021, 358106, 424102, 133912, 32459, 202656, 234235, 198974,
    253135, 87698, 354696, 397933, 416025, 302045, 119042, 389247, 291066, 161047, 245179, 20737,
    32678, 87918, 419415, 300991, 280959, 415172, 110696, 75271, 355916, 41683, 260078, 32725,
    384587, 340124, 195952, 338635, 424123, 114360, 88512, 410779, 253346, 231351, 318344, 214583,
    404420, 183629, 320441, 58845, 119868, 423742, 210203, 383961, 173076, 41815, 203098, 382802,
    228674, 203111, 203130, 336298, 22202, 345388, 208395, 386787, 154875, 293017, 167906, 283683,
    395759, 155011, 356756, 259642, 186163, 419571, 259919, 183794, 403389, 371709, 361516,
    372978, 188881, 231812, 173348, 259329, 423760, 406175, 249922, 339132, 370901, 389663,
    410323, 392819, 328497, 240045, 120523, 99375, 402858, 186533, 324294, 332889, 220718, 186237,
    240094, 354725, 59729, 359843, 264542, 284070, 396497, 355073, 353233, 364885, 342205, 318589,
    346208, 155839, 342281, 412611, 347599, 65998, 121110, 361002, 198089, 60165, 264835, 342355,
    23922, 340849, 289639, 418316, 400275, 207737, 312662, 299787, 418056, 318822, 232359, 424141,
    307615, 204167, 329026, 419549, 264917, 397253, 410532, 264939, 208418, 24238, 424151, 265032,
    24307, 340764, 307706, 259529, 160131, 307729, 24436, 60671, 395456, 246446, 114750, 392435,
    315426, 114756, 400820, 386625, 424034, 411733, 216793, 157001, 386146, 353551, 60959, 378287,
    157097, 424172, 92754, 399482, 204651, 373751, 395500, 61023, 92787, 298268, 78500, 301476,
    141649, 122433, 334557, 61204, 351493, 122514, 327051, 142655, 380960, 370603, 357469, 100374,
    388915, 380982, 122709, 210629, 377237, 422504, 93595, 205117, 389700, 93681, 100488, 372158,
    175566, 106918, 205276, 227755, 252712, 391174, 333710, 226424, 384538, 205369, 157725]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [102993, 34361, 48449, 157741, 139060, 63585, 63075, 260669, 45177, 208153, 199384, 27097,
    10401, 169404, 43781, 42636, 161381, 161246, 35174, 66927, 42532, 252727, 107849, 26711,
    100754, 26870, 10162, 100749, 150049, 112085, 195238, 293641, 28043, 124491, 199438, 37611,
    66330, 150384, 266355, 69000, 168390, 34777, 49430, 277836, 64536, 34828, 236389, 125139,
    376003, 101620, 188216, 403186, 79267, 150573, 205679, 53789, 95020, 248835, 303901, 27944,
    166237, 217634, 312114, 290855, 199669, 95258, 95166, 368296, 80207, 11952, 208744, 28206,
    80570, 1378, 46126, 49909, 1413, 196092, 151044, 279846, 248812, 3705, 286833, 11489, 12166,
    54036, 3733, 150931, 70317, 52818, 236365, 236582, 152964, 272088, 95005, 28527, 107965,
    129903, 27522, 95638, 158138, 208820, 11316, 200223, 175876, 65303, 68703, 281050, 4431,
    381010, 143401, 73878, 84054, 17607, 144501, 218480, 201540, 103499, 28350, 129950, 300282,
    150882, 28677, 67004, 53903, 205861, 70655, 112348, 170716, 52933, 321984, 327253, 13854,
    116277, 293609, 161864, 197485, 101353, 151349, 261369, 40065, 29755, 38291, 4058, 82335,
    101841, 128872, 168550, 123353, 101910, 143130, 331076, 161838, 128687, 167400, 54984, 97706,
    368839, 242361, 153294, 377891, 137360, 143411, 181033, 261635, 273199, 103798, 253998,
    227977, 310293, 288266, 330358, 236966, 61993, 36801, 40509, 153553, 3602, 248073, 16364,
    84266, 98412, 97243, 269900, 112538, 180332, 68391, 1871, 81661, 189963, 189656, 1901, 97400,
    270067, 236469, 12745, 36167, 127715, 142128, 139407, 108896, 96284, 365073, 159029, 68620,
    255709, 81350, 361566, 200249, 166333, 65322, 71888, 82275, 96506, 14201, 270089, 286866,
    130485, 50159, 236629, 101878, 261107, 67484, 142295, 12565, 259249, 167373, 209599, 250316,
    271408, 72203, 111383, 180853, 177079, 83120, 166840, 151706, 104982, 72405, 341126, 74536,
    30002, 40337, 337872, 152570, 343880, 152881, 294657, 208234, 304366, 294386, 84277, 313288,
    230344, 105922, 234043, 380362, 6155, 368930, 241464, 274292, 355548, 242972, 206950, 375497,
    224190, 126580, 213922, 332177, 224242, 127977, 153714, 408586, 362839, 230970, 291764, 67793,
    154304, 154376, 326545, 347070, 400475, 272216, 377364, 384680, 365146, 208358, 424179, 58989,
    374029, 203236, 89404, 183811, 420734, 89587, 8258, 385260, 357632, 173445, 215106, 348460,
    403453, 423571, 89913, 76260, 178588, 238055, 401538, 23470, 384043, 405570, 184386, 9049,
    257601, 423422, 174429, 184849, 121442, 91369, 211364, 357078, 339578, 307722, 276750, 386613,
    179911, 184941, 340397, 333287, 370410, 390163, 252523, 289803, 185303, 316876, 342946,
    246835, 384351, 146674, 424206, 122417, 240696, 424222, 267815, 204930, 208446, 148930,
    205062, 141891, 93652, 399568, 337134, 398287, 324997, 391386]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [157774, 108714, 78784, 79098, 193317, 235255, 314902, 52572, 269588, 68213, 205598, 111565,
    111317, 106977, 123095, 315971, 34949, 10337, 243562, 48471, 112224, 10724, 64505, 248858,
    10750, 44050, 37651, 49320, 320145, 42645, 127260, 42615, 123082, 714, 208244, 66936, 69933,
    258483, 402509, 303852, 79743, 269967, 80077, 1978, 205443, 69997, 282294, 150380, 189306,
    11152, 150897, 49951, 1799, 53703, 166963, 45402, 111353, 11632, 39705, 343704, 322843,
    158006, 161510, 115949, 293882, 123231, 5308, 39556, 27963, 208722, 199557, 147198, 299452,
    40022, 308985, 315005, 228360, 137341, 126014, 209233, 228069, 262303, 254492, 150877, 169225,
    158415, 64919, 70611, 40556, 12053, 128747, 187052, 11406, 200837, 314951, 270870, 61860,
    130153, 97408, 310451, 12789, 389756, 43981, 193582, 71733, 248213, 61899, 116301, 14875,
    331635, 273303, 116363, 112453, 117431, 30928, 29873, 206604, 180639, 193705, 178267, 284839,
    123388, 170793, 130872, 65188, 180697, 137384, 127105, 130998, 321297, 268395, 181063, 113367,
    132587, 200650, 341055, 50313, 30474, 104725, 164792, 226723, 313145, 6218, 376230, 262906,
    138176, 227188, 263676, 127180, 231196, 263838, 51476, 33125, 203142, 154840, 398988, 183837,
    313926, 89580, 313996, 247455, 334056, 387325, 231937, 423789, 385814, 227548, 372380, 355250,
    25330, 308232, 92777, 126910, 135855, 106865, 391421, 234961]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [285613, 301745, 108714, 79079, 269588, 235255, 52572, 314902, 193317, 239544, 553, 123095,
    111317, 315971, 129145, 27787, 34949, 10724, 115463, 293808, 68213, 49511, 64505, 10337,
    222016, 248858, 270369, 368870, 42645, 94745, 45273, 330148, 66936, 139831, 127252, 64146,
    79486, 150897, 11714, 79743, 80069, 199413, 150380, 714, 112514, 189306, 44050, 101009, 5308,
    71084, 39556, 136297, 53703, 136346, 331608, 147198, 30680, 242104, 180183, 69997, 80346,
    45246, 279574, 293882, 158415, 10952, 53916, 208722, 269967, 160709, 12909, 44158, 164011,
    61899, 338237, 67438, 228360, 73345, 288317, 170940, 226533, 254492, 169225, 64919, 39623,
    12053, 104097, 161360, 70394, 288014, 314951, 286902, 62176, 310451, 206423, 43973, 248213,
    196452, 116301, 308985, 29687, 113062, 151167, 180027, 294470, 198534, 164104, 167293, 200267,
    315005, 272651, 97646, 101930, 221190, 357180, 130872, 118075, 53129, 181063, 113353, 36597,
    250710, 212437, 200650, 341055, 117899, 137594, 50313, 152989, 44341, 181218, 150123, 313145,
    220902, 230476, 244700, 376230, 197310, 345064, 51476, 58949, 394731, 398988, 183837, 120212,
    313926, 89580, 302063, 371445, 387325, 423789, 184342, 249223, 60224, 411271, 184749, 24190,
    174530, 372380, 355250, 135855, 391421, 314888]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [9949]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [9949]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [93888, 285613, 34361, 9962, 63134, 63075, 157741, 63585, 127252, 45177, 69997, 199384, 301745,
    27097, 123095, 27787, 49511, 139851, 161246, 35174, 129145, 108273, 66927, 64686, 239544,
    242104, 26870, 64505, 252727, 78923, 66936, 66330, 10337, 125139, 125545, 68213, 63974, 10162,
    270369, 217505, 268037, 112224, 269588, 403186, 103014, 34777, 10764, 79743, 100819, 199413,
    64146, 205679, 49551, 166237, 40560, 11714, 94544, 112085, 279285, 320052, 10226, 79486,
    101620, 289970, 52818, 11649, 147198, 28206, 53903, 227851, 54036, 199213, 288014, 236365,
    199453, 53789, 12236, 112317, 158415, 64919, 39556, 49957, 286163, 205874, 236582, 14444,
    261998, 84054, 288266, 239908, 337911, 123512, 124491, 112514, 12240, 28527, 11977, 27944,
    279574, 28369, 150882, 101009, 43945, 27522, 158138, 48957, 208244, 44770, 151044, 158423,
    37909, 260886, 161360, 187052, 158944, 52933, 362092, 68620, 49759, 13854, 248213, 61899,
    196452, 169716, 29687, 198534, 4058, 315005, 103744, 130670, 50668, 178273, 212296, 317106,
    143931, 294657, 152912, 310293, 226533, 140980, 117899, 50313, 40509, 261486, 294386, 218480,
    181218, 138886, 150814, 12151, 269900, 129950, 70497, 112530, 300282, 150897, 104765, 124615,
    71051, 62133, 308910, 228160, 196507, 61860, 127715, 62176, 13567, 113002, 50435, 221488,
    29608, 327253, 365073, 3929, 44158, 317638, 68436, 351848, 211845, 113062, 294470, 101816,
    166333, 338237, 261369, 200267, 169928, 14118, 82275, 67438, 304050, 335572, 261107, 97646,
    67484, 217703, 331076, 128687, 72203, 209231, 111383, 362099, 194126, 14378, 186715, 104982,
    291654, 31251, 273066, 72405, 341126, 282270, 250710, 212422, 212437, 331548, 61993, 153553,
    313049, 3602, 68781, 44341, 137690, 56243, 5212, 5648, 84266, 84277, 98412, 149407, 228134,
    396700, 270233, 392157, 18485, 309734, 296351, 300967, 356980, 403279, 272216, 228669, 203142,
    208358, 424179, 58989, 111494, 275625, 394731, 219304, 374029, 203236, 120069, 347944, 183811,
    420734, 120212, 313926, 89610, 366076, 339050, 364789, 385260, 89663, 371445, 409092, 238055,
    60224, 166659, 184749, 409229, 165471, 184849, 324473, 114690, 339578, 397287, 386613, 314413,
    340397, 359486, 424235, 417332, 370613, 93494, 343135, 227726, 205083, 141891, 314786, 233450,
    308757, 337134, 398287, 415242, 157613, 128458, 266297]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [108714, 161381, 34531, 42532, 314902, 193317, 100749, 553, 52572, 70010, 10401, 139336, 248858,
    94745, 282349, 150380, 34972, 48449, 1413, 95638, 269907, 290855, 180183, 64878, 44050,
    286833, 95258, 198150, 70592, 12164, 37834, 94911, 16548, 205762, 330354, 17607, 144501,
    293641, 42645, 196092, 28677, 280396, 217634, 303901, 208744, 71572, 321984, 71268, 13801,
    270881, 4011, 308985, 200223, 71888, 35363, 123353, 40797, 180853, 290910, 357180, 200650,
    341055, 208234, 304366, 248073, 30680, 408586, 214228, 196332, 377364, 257601, 24023, 423422,
    24126, 319241, 135855, 234961]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [108714, 37526, 48117, 34531, 161381, 208654, 38766, 314902, 107018, 553, 247665, 52572, 193317,
    70010, 293465, 150380, 300250, 100943, 94745, 282349, 1195, 125563, 64878, 42645, 196114,
    269907, 158940, 199566, 94911, 126976, 196254, 48449, 300359, 28186, 280396, 12164, 128747,
    95062, 37834, 13801, 270881, 308984, 103440, 31172, 143257, 84022, 206094, 209684, 330354,
    252939, 30369, 327339, 248075, 51241, 16290, 350919, 30680, 374773, 408586, 196332, 338893,
    155063, 309921, 246293, 24023, 115349, 423945, 308670, 319241, 226170, 226267, 234961]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [9949]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [9949]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [9949]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 24 30 m54 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [9949]
private theorem eq55 : m43 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [34334, 108714, 102993, 78784, 208505, 260669, 66901, 48471, 52572, 68213, 43849, 260680,
    136210, 64536, 205443, 161381, 325, 193317, 311011, 195238, 37651, 26910, 300212, 199438,
    266355, 38953, 61671, 293757, 220099, 107849, 34921, 66330, 100741, 123095, 100758, 69933,
    111317, 111565, 53428, 38853, 44579, 104194, 300188, 277853, 205491, 163359, 27904, 148672,
    385410, 310722, 236389, 114954, 310139, 217539, 104340, 39013, 147168, 129153, 147213, 286885,
    150386, 320145, 11018, 11226, 150049, 28043, 1765, 140017, 266478, 1378, 115866, 28350,
    123239, 206236, 95020, 266604, 28013, 129762, 248858, 189457, 290018, 150897, 39038, 94670,
    70323, 150697, 80207, 289950, 205645, 160868, 199557, 104518, 128598, 199345, 243581, 39050,
    287985, 169565, 210760, 11316, 103393, 37935, 79754, 101234, 79662, 163063, 193484, 142081,
    259242, 150327, 80570, 180332, 70550, 406956, 293968, 368296, 80181, 290007, 158006, 44803,
    851, 80077, 112282, 1413, 286833, 158298, 169239, 260899, 27963, 1349, 46126, 29278, 36014,
    95527, 1263, 142189, 70611, 1121, 108808, 112538, 70821, 196082, 101638, 80485, 189306,
    151044, 272088, 107965, 40556, 28578, 39869, 37909, 211666, 180479, 177019, 304676, 68620,
    43981, 29660, 294313, 350444, 361566, 96474, 201117, 44190, 166999, 40065, 282115, 140161,
    209576, 123353, 236629, 147606, 149046, 116070, 415799, 63341, 54109, 255688, 2436, 81699,
    208862, 109494, 40649, 205718, 211648, 211077, 280980, 259735, 206316, 312951, 293488, 14757,
    250217, 327145, 378296, 163097, 243589, 52933, 272612, 54857, 261340, 28850, 28889, 193582,
    169667, 261179, 2081, 236541, 169682, 40022, 29671, 72972, 329638, 208917, 95854, 351864,
    82335, 63242, 38033, 109735, 13257, 125729, 147313, 159142, 108962, 140181, 39789, 302532,
    322580, 54580, 29873, 330799, 206604, 209599, 250316, 82485, 35691, 95550, 107265, 81616,
    46713, 337183, 209424, 13488, 357769, 407897, 236419, 205906, 344219, 228167, 189711, 236469,
    139407, 123563, 29562, 255626, 55602, 169623, 29635, 65303, 188143, 315005, 81433, 54921,
    326880, 72023, 209559, 376122, 67186, 256055, 168550, 301615, 211909, 236643, 348065, 226625,
    127318, 384841, 279382, 280135, 223388, 272943, 357817, 132020, 181485, 295036, 17032, 369561,
    142427, 31566, 152717, 229803, 5608, 344178, 132587, 294676, 179112, 299996, 290056, 208234,
    16100, 153045, 50399, 123496, 1799, 148981, 45423, 112914, 1901, 208879, 211738, 12745, 3833,
    54242, 112687, 50490, 71391, 380999, 248006, 136703, 180639, 303234, 170768, 220512, 368841,
    14389, 236789, 284839, 130765, 73368, 248282, 102128, 262055, 46207, 45525, 189812, 55794,
    143369, 143966, 179512, 125282, 162221, 129212, 382691, 16756, 159335, 212071, 317802, 72519,
    187172, 229504, 36554, 4427, 180697, 30065, 127113, 126016, 3273, 143411, 137428, 14529,
    43254, 4628, 31448, 85737, 17107, 38421, 206057, 177971, 233932, 55958, 179569, 288228,
    273513, 83762, 40395, 66857, 187139, 65687, 212400, 17325, 334605, 152861, 228297, 416294,
    227977, 143621, 380283, 424253, 64248, 294714, 98300, 226697, 212436, 250720, 14662, 237200,
    149339, 261469, 270817, 294980, 97161, 63666, 322843, 3602, 159541, 17657, 200709, 85521,
    286996, 159583, 72739, 68812, 84266, 170623, 103414, 189322, 46743, 40635, 261241, 300629,
    375276, 286969, 193705, 16450, 181327, 273349, 124697, 143819, 36457, 194133, 143863, 44244,
    228360, 241239, 123388, 278120, 72361, 229906, 107432, 304416, 55741, 84614, 139447, 44263,
    44273, 185969, 96897, 294338]
private theorem eq56c0 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [3097, 300342, 55836, 180986, 153257, 130819, 16863, 300652, 56388, 144047, 180669, 74536,
    139486, 218033, 250383, 143401, 209233, 321297, 270956, 194219, 181063, 206040, 217892,
    222076, 267100, 206687, 159475, 344240, 132179, 282588, 334342, 15627, 31655, 299974, 15863,
    326869, 15915, 346075, 171027, 109045, 153495, 123819, 337399, 250549, 208557, 237225, 325305,
    153553, 30474, 129371, 5062, 338197, 248073, 244177, 124789, 206167, 85505, 356717, 50411,
    112898, 138882, 111877, 181353, 243829, 131743, 143221, 43179, 164267, 84892, 167538, 98098,
    304585, 179613, 144235, 3530, 299577, 181524, 304921, 312648, 55462, 273253, 304965, 233816,
    4998, 3667, 152114, 139604, 309314, 284978, 147982, 141167, 393707, 410958, 322039, 86325,
    344309, 262658, 352179, 258541, 300813, 56669, 408686, 18732, 423856, 337651, 392721, 18829,
    313288, 230344, 262757, 368618, 221630, 311738, 380362, 256255, 335885, 293113, 206886, 19045,
    331854, 86582, 6218, 424023, 262906, 251226, 399669, 402021, 249659, 407692, 374727, 331893,
    331910, 369707, 171744, 295705, 209882, 424258, 202124, 270649, 19377, 218881, 237678, 182365,
    368439, 38599, 416363, 133544, 413146, 344557, 414753, 182431, 355603, 19644, 360236, 424282,
    137984, 316758, 110562, 125343, 237744, 331022, 305685, 202273, 424302, 202294, 141280,
    358056, 360349, 405860, 350508, 149624, 57528, 87452, 87475, 309639, 221719, 383762, 41514,
    230759, 171905, 424310, 237809, 149637, 391709, 332177, 138176, 146212, 220631, 172012,
    198960, 358176, 388377, 6857, 106232, 172116, 20512, 47374, 355731, 74688, 127977, 162409,
    283357, 32614, 119050, 389247, 291066, 286303, 355786, 330833, 227188, 357310, 405878, 405899,
    191653, 368672, 253166, 311324, 417123, 323552, 418375, 411324, 389268, 57908, 358285, 182998,
    57962, 229176, 172353, 274989, 288976, 424332, 75172, 409891, 387334, 191795, 390600, 424339,
    58022, 58075, 424361, 191839, 161651, 106287, 20965, 398857, 323750, 187237, 358380, 127180,
    44966, 41697, 411406, 172514, 154304, 180062, 58229, 321322, 21197, 75480, 67825, 360634,
    259830, 364592, 275235, 352829, 424071, 364615, 75652, 58319, 296663, 220224, 385565, 275256,
    58330, 214488, 286345, 355975, 251995, 330487, 210101, 269208, 291843, 259847, 58556, 386091,
    406017, 348446, 115307, 334738, 404412, 271852, 388553, 326057, 325115, 224938, 386778,
    203098, 336298, 336306, 165144, 214770, 397060, 111492, 290500, 402181, 120005, 408376,
    396173, 33234, 389631, 414842, 259314, 349326, 155011, 125041, 186967, 225022, 371709, 183837,
    372978, 338956, 59217, 75908, 415503, 197027, 403412, 313926, 231828, 235173, 8258, 399003,
    382122, 215087, 237880, 405355, 128144, 320975, 348460, 318454, 406171, 424369, 424392,
    406199, 306963, 339212, 332889, 215323, 326122, 336348, 8556, 257347, 328610, 401510, 186266,
    424403, 287584, 424429, 421185, 307046, 412786, 348299, 424445, 424457, 411899, 215477,
    392677, 326174, 337807, 388644, 348308, 90494, 269242, 337948, 8752, 366201, 399860, 307125,
    284037, 336503, 120967, 334056, 59713, 59729, 49025, 231937, 280609, 358716, 210309, 364887,
    339240, 318581, 51719, 8961, 188981, 335453, 155784, 372338, 155823, 373102, 23556, 370124,
    192888, 411599, 366288, 386214, 9113, 310026, 403531, 276411, 365038, 397203, 9239, 367177,
    174206, 412816, 90862, 409197, 393251, 423389, 114632, 418282, 246186, 163325, 387909, 23860,
    326183, 232177, 91095, 247785, 232244, 297474, 368062, 91118, 91123, 399205, 225346, 345645,
    278683, 362041, 211346, 423808, 197196, 361141, 333169, 156373, 225519, 397766, 165492,
    366424, 347725]
private theorem eq56c450 : m56c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0,
  1) c56c450 = m56c450 := by decide +kernel
private noncomputable def c56c900 : List Nat :=
  [424477, 276701, 195157, 394326, 399981, 372365, 364034, 232455, 314318, 265032, 174559, 24307,
    370308, 174572, 307706, 307722, 276750, 91487, 197450, 336793, 388704, 388734, 216222, 384205,
    174662, 384212, 121713, 184941, 361214, 174691, 195976, 77516, 91712, 252201, 77536, 249274,
    424482, 297867, 324541, 284253, 45085, 317435, 257794, 400031, 342583, 383269, 134469, 242893,
    281987, 342719, 269401, 374087, 277064, 47904, 243087, 424496, 125099, 424517, 25119, 238777,
    406930, 375709, 241865, 298084, 345765, 292769, 226054, 350068, 252396, 370410, 366584,
    287878, 412657, 390163, 160297, 216793, 146610, 424541, 359020, 399455, 391099, 424549,
    252523, 308232, 409748, 285404, 92754, 277274, 373751, 260001, 246835, 122433, 122450, 66162,
    406346, 363626, 403924, 366816, 308365, 377124, 424574, 265787, 424588, 402469, 239104,
    233139, 315552, 93007, 359202, 407489, 363664, 185532, 290763, 298426, 277458, 157371, 265920,
    279541, 377181, 356649, 122514, 357416, 221033, 240938, 146881, 326994, 410670, 388154,
    135713, 142641, 148924, 226149, 148930, 377230, 239309, 258299, 135841, 239349, 403986,
    111238, 52497, 246986, 61360, 386034, 359299, 387086, 284482, 138670, 298750, 391139, 408252,
    234942, 386051, 356677, 93740, 383425, 163024, 355159, 233499, 100583, 308786, 359682, 240410,
    93842, 138718, 217453]
private theorem eq56c900 : m56c450 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0,
  1) c56c900 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 2, 1) (1, 0, 1)
  ((c56c0 ++ c56c450) ++ c56c900) = m56 := (fastChain (fastChain eq56c0 eq56c450) eq56c900)
private noncomputable def c57c0 : List Nat :=
  [26586, 66304, 63067, 45165, 26668, 9962, 85, 26684, 127260, 301585, 10084, 63097, 340026,
    340521, 34421, 42615, 108721, 79090, 27003, 266330, 279242, 26944, 283, 94190, 43601, 254,
    27168, 448, 260652, 44568, 34568, 243482, 68243, 205598, 37637, 310418, 34696, 243503, 106967,
    10458, 10420, 37565, 208488, 123080, 63959, 480, 252727, 100847, 100774, 205431, 169437,
    267993, 161228, 199446, 79162, 248593, 370654, 70071, 38789, 142032, 139845, 250109, 205478,
    272392, 49390, 319310, 150525, 37819, 346699, 125149, 10909, 267651, 129903, 64677, 69862,
    52750, 333727, 142165, 249962, 34989, 53775, 69753, 125596, 205658, 109291, 28096, 208244,
    114919, 45922, 268050, 11591, 189506, 12099, 166946, 80048, 188168, 150372, 266400, 114902,
    112032, 910, 150652, 351557, 64721, 38929, 28217, 43944, 67004, 28567, 53703, 11311, 80240,
    109357, 139327, 70404, 28021, 11632, 10139, 69848, 104431, 151070, 129948, 71088, 199780,
    11557, 166963, 46052, 199669, 111353, 187062, 38089, 150805, 266581, 53825, 35086, 70957,
    124577, 196108, 11058, 95258, 101620, 39556, 39880, 40661, 310213, 267053, 158347, 4503,
    205457, 39365, 42735, 70939, 11152, 28513, 260874, 35971, 1521, 52865, 11705, 272171, 49981,
    200837, 208214, 189977, 81031, 196496, 1978, 151426, 177335, 271562, 222836, 147402, 43219,
    4465, 158755, 49003, 367389, 46509, 152588, 83717, 236992, 110342, 262264, 311033, 150735,
    52852, 260950, 39843, 193502, 80604, 208759, 74287, 79797, 150941, 35445, 177390, 293225,
    97383, 240481, 123295, 101656, 270870, 62167, 299355, 344235, 185902, 389756, 108001, 101184,
    209162, 279312, 235311, 269669, 267030, 49807, 136569, 217684, 242293, 261288, 50159, 81524,
    142295, 104970, 381020, 339840, 190401, 112823, 270411, 105668, 113367, 15558, 236911, 295045,
    168660, 300660, 153351, 56001, 56042, 61979, 126330, 17358, 144350, 110312, 317726, 126352,
    325250, 181608, 261484, 139198, 256018, 136913, 223488, 108109, 117347, 12315, 69451, 294037,
    28238, 163825, 300282, 95148, 28677, 293882, 79981, 39646, 271381, 28436, 211571, 35476,
    14735, 104650, 96284, 326657, 2584, 250051, 211766, 81869, 158475, 277926, 104850, 14821,
    13817, 151117, 71733, 280449, 321291, 108924, 108845, 54352, 54870, 239570, 35353, 2882,
    175876, 127798, 400363, 30928, 4058, 71953, 151482, 351042, 272651, 130485, 222665, 158673,
    31095, 268601, 217818, 53033, 97683, 229877, 280808, 340966, 178965, 162138, 143215, 406665,
    117567, 212233, 181658, 84532, 311615, 73345, 83265, 181679, 220549, 212317, 41047, 31278,
    377891, 30023, 282201, 142382, 377572, 170890, 31390, 14504, 74559, 197668, 4623, 181051,
    84902, 41136, 170952, 105692, 105067, 166378, 4740, 46557, 55911, 38433, 40378, 55946, 197505,
    159518, 309183, 144300, 55347, 362015, 244124, 102270, 325197, 14638, 166434, 123827, 123438,
    206089, 220858, 331705, 261445, 117262, 261875, 143639, 116570, 45588, 68781, 200673, 131435,
    84243, 226733, 193860, 249600, 128985, 423114, 188644, 262797, 65873, 332016, 227065, 310961,
    209926, 357553, 299624, 422147, 32375, 296092, 383307, 274818, 371158, 245183, 420270, 224449,
    7291, 424595, 75493, 154352, 154376, 365982, 88696, 32964, 383393, 363109, 21987, 58755,
    348193, 283683, 249852, 159908, 335026, 231769, 338981, 89580, 280605, 400266, 384016, 287637,
    423782, 393222, 155912, 234421, 419686, 77061, 366319, 368984, 187343, 297320, 187348, 69172,
    421815, 91506, 271355, 363400, 276843, 281959, 424622, 232673, 342597, 258027, 25330, 134846]
private theorem eq57c0 : m56 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1)
  c57c0 = m57c0 := by decide +kernel
private noncomputable def c57c450 : List Nat :=
  [292100, 254257, 60898, 204631, 319076, 356601, 402349, 351813, 418575, 217138, 93249, 333532,
    394141, 122772, 423469, 185550, 391421, 185710, 308804, 205369, 384551]
private theorem eq57c450 : m57c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0,
  1) c57c450 = m57 := by decide +kernel
private theorem eq57 : m56 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 4, 3) (1, 0, 1)
  (c57c0 ++ c57c450) = m57 := (fastChain eq57c0 eq57c450)
private noncomputable def c58 : List Nat :=
  [34316, 48114, 93922, 34351, 34410, 10401, 60, 94390, 27212, 10357, 161797, 27035, 124438,
    150272, 357733, 281566, 109179, 64648, 94351, 315972, 34629, 79188, 208682, 160781, 1282,
    195351, 161367, 35162, 27325, 10724, 64797, 104443, 1638, 70317, 103338, 206446, 101472,
    144528, 287357, 129934, 53986, 150835, 158268, 150927, 111341, 63216, 167065, 82313, 48976,
    180648, 50188, 370712, 321411, 229790, 412515, 124901, 260633, 220569, 100714, 168407, 28078,
    49856, 53854, 150944, 95498, 53880, 129985, 49609, 11250, 12164, 28719, 61626, 125673, 80988,
    170679, 63729, 38214, 35327, 235531, 12845, 250230, 354748, 272451, 166271, 312888, 82411,
    371271, 72234, 261923, 112774, 407636, 151721, 5467, 150108, 110183, 200505, 45559, 3367,
    259759, 252898, 278045, 144321, 205787, 132770, 5987, 387693, 346855, 396915, 167840, 263795,
    172600, 187440, 383961, 33195, 99230, 320519, 366283, 372215, 111021, 390661, 126816, 424636,
    373884, 363682, 25990, 266114]
private theorem eq58 : m57 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 8, 7) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [34316, 157741, 63075, 34351, 10401, 10162, 160721, 60, 64036, 106985, 161797, 27212, 11493,
    34531, 26738, 357733, 281566, 272029, 150272, 104147, 42636, 308868, 301760, 195351, 161367,
    220391, 42532, 287359, 10724, 101539, 10931, 1638, 189656, 101472, 26870, 28481, 12240,
    150830, 70317, 303901, 103338, 139876, 36127, 38214, 321984, 167065, 82313, 50188, 186941,
    412515, 260633, 228069, 45836, 49856, 129934, 53880, 158138, 11250, 63216, 3805, 28764,
    314951, 127715, 158335, 167039, 272451, 14875, 166271, 312888, 163369, 371271, 161838, 72203,
    72234, 50631, 180853, 261923, 180875, 50702, 228286, 105553, 152517, 339704, 290198, 5588,
    278045, 16020, 147567, 4981, 153602, 5987, 387693, 118922, 186764, 346855, 396915, 51421,
    253422, 114429, 381487, 360749, 183811, 409162, 390661, 91912, 424636, 373884, 301526, 266114]
private theorem eq59 : m57 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 8, 5) (1, 0, 1) c59
  = m59 := by decide +kernel
private theorem sp59 : fastSparse 24 30 m59 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [48110, 34316, 315673, 157741, 160721, 266337, 94425, 27212, 34351, 10401, 235447, 157774,
    266418, 233562, 281566, 64622, 93991, 272276, 115391, 150272, 103035, 26738, 64146, 301760,
    42532, 293641, 26711, 79184, 36027, 42750, 303901, 116409, 100714, 42636, 150845, 129985,
    39403, 158138, 1219, 11803, 38291, 186941, 101472, 94105, 1553, 12240, 53986, 10931, 43682,
    195351, 199744, 12166, 28719, 142761, 45402, 80990, 255663, 36127, 189656, 314951, 127715,
    294452, 13192, 400637, 81512, 72203, 153190, 164559, 105553, 85681, 343704, 261651, 5588,
    67059, 144528, 409973, 387693, 296040, 353122, 155680, 411966, 174164, 351589, 186292, 390661,
    366678, 61074, 373884, 420861, 301526, 382922, 389713]
private theorem eq60 : m57 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 8, 5) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [111272, 48114, 157741, 94198, 10401, 94390, 161797, 115391, 10357, 60, 52611, 64648, 287963,
    233562, 27237, 94105, 210911, 277817, 160781, 80452, 42936, 79188, 195351, 111341, 377324,
    27212, 64146, 287359, 208682, 104443, 39403, 36027, 161367, 53911, 70317, 104572, 35311,
    144528, 315972, 42636, 150272, 26711, 209411, 150830, 150927, 142761, 222562, 125673, 108892,
    255581, 80988, 255649, 36127, 81712, 127715, 226763, 206446, 260633, 157867, 49856, 12240,
    53986, 150845, 112561, 11250, 49951, 158923, 28719, 1219, 61626, 260211, 250140, 130307,
    28764, 314951, 35327, 235531, 12845, 400637, 163361, 371271, 50133, 81512, 72234, 167413,
    261923, 123716, 50702, 112774, 343704, 322784, 50188, 200505, 325053, 5588, 288124, 412515,
    97005, 271570, 293530, 205787, 217914, 267175, 233968, 295008, 409973, 269027, 387693, 415368,
    296040, 44401, 341629, 396915, 167840, 336124, 423623, 89071, 33195, 99230, 75926, 41845,
    139745, 126816, 424626, 420861, 363682, 25990, 382922, 389713]
private theorem eq61 : m57 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 8, 7) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62c0 : List Nat :=
  [157741, 298901, 34316, 85, 26620, 127260, 43598, 340026, 268, 79098, 160721, 205598, 10162,
    115391, 63101, 42615, 94425, 252727, 69771, 279565, 123080, 42532, 243503, 64465, 10401,
    310418, 169413, 106967, 26870, 26738, 63959, 107093, 103035, 293641, 93991, 444, 42636,
    235274, 26711, 266418, 10909, 193404, 37565, 272318, 249571, 236290, 279242, 285630, 175771,
    301760, 10750, 70071, 94953, 64622, 233562, 150577, 290855, 248593, 281566, 52852, 52902,
    39365, 79267, 186894, 39880, 259360, 303831, 402509, 370654, 28527, 53775, 272029, 199669,
    27127, 205457, 310159, 11243, 125578, 69451, 10931, 199744, 266620, 205658, 385131, 169404,
    175739, 125149, 97341, 124577, 67004, 176842, 100819, 150372, 52865, 48619, 208244, 140046,
    303852, 303901, 111353, 11632, 161262, 11152, 129903, 166963, 136423, 248812, 10139, 53578,
    240981, 158138, 208820, 101620, 45402, 129828, 3705, 62105, 11705, 142805, 12166, 199780,
    39556, 49981, 104553, 114902, 11557, 1978, 12221, 1540, 53825, 282176, 39547, 293882, 266646,
    49951, 74287, 28436, 53703, 71733, 299452, 28481, 268223, 11058, 205689, 1219, 29510, 81130,
    13890, 294071, 206527, 49807, 136569, 116409, 158347, 343704, 381010, 105668, 261635, 108765,
    193502, 196108, 300282, 123231, 150931, 268499, 97368, 293225, 127715, 284800, 348630, 389756,
    37945, 321984, 280449, 158335, 163585, 279336, 35572, 355301, 197485, 116301, 2804, 50059,
    52986, 101353, 54404, 95811, 30928, 268331, 46373, 247750, 13216, 128872, 279898, 81524,
    161838, 31095, 315077, 279624, 302172, 17944, 143337, 4298, 236867, 43219, 130913, 268395,
    113367, 142412, 186941, 101472, 167587, 271631, 190538, 331705, 236992, 304366, 164792, 70939,
    150890, 28677, 95258, 79981, 12609, 200837, 351581, 81031, 189656, 304371, 272719, 81745,
    112960, 71178, 96284, 81869, 405395, 209061, 71700, 187098, 321291, 325740, 116324, 199869,
    65014, 228182, 38291, 4058, 130485, 217684, 223639, 223659, 142295, 164477, 271408, 72203,
    268601, 270138, 229670, 140676, 228286, 181665, 169992, 170000, 65397, 404047, 243860, 116925,
    176151, 153246, 212724, 169279, 244049, 292334, 54622, 109584, 105553, 377891, 253924, 30023,
    190401, 180735, 144092, 5581, 236911, 38433, 168660, 152619, 56042, 53171, 61979, 103798,
    55304, 164372, 126330, 147830, 31743, 123870, 140980, 288266, 226961, 325250, 181608, 294377,
    55511, 143654, 17607, 144542, 136913, 201507, 223488, 84243, 226733, 206833, 108109, 262303,
    74164, 199719, 70521, 136455, 189977, 36127, 97383, 314951, 101656, 116142, 311075, 270870,
    42997, 72805, 71572, 12789, 320635, 39970, 166829, 159097, 308985, 2882, 54504, 151482, 96568,
    163361, 160948, 50631, 40179, 180853, 280808, 44230, 180875, 218266, 212233, 31190, 291650,
    153190, 164559, 180928, 83311, 170018, 278156, 211966, 362052, 273664, 159279, 226654, 170068,
    65135, 112489, 299541, 372255, 300130, 50891, 16781, 65188, 41047, 16865, 190148, 85681,
    206002, 30002, 152517, 339704, 290198, 377572, 112823, 84902, 170952, 166378, 4725, 4740,
    385073, 5588, 40378, 280155, 55946, 41171, 105756, 56001, 4894, 144292, 132388, 361632,
    105137, 132571, 123827, 123424, 103819, 330358, 16020, 117228, 261875, 147567, 363957, 65767,
    132727, 200750, 201531, 16339, 284787, 325322, 400149, 423150, 344468, 86855, 191108, 237620,
    6416, 139667, 234159, 360221, 392996, 139697, 249691, 111463, 115263, 296061, 133971, 186764,
    119023, 377351, 245179, 410995, 198306, 227242, 166097, 6952, 416438, 315335, 422871, 167778,
    176272, 256751]
private theorem eq62c0 : m56 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1)
  c62c0 = m62c0 := by decide +kernel
private noncomputable def c62c450 : List Nat :=
  [183107, 383875, 367662, 325363, 231171, 231196, 402172, 154376, 7598, 165072, 332565, 21542,
    88737, 385571, 387511, 270526, 275366, 58651, 424648, 253422, 400475, 245591, 231587, 381487,
    348193, 390943, 208358, 386787, 293017, 283683, 424668, 275759, 173226, 395586, 114436,
    183811, 335026, 99275, 89580, 120320, 424683, 22767, 423571, 424695, 370901, 398347, 178588,
    186533, 424709, 162664, 120676, 358594, 173765, 215455, 347993, 379630, 380792, 424735,
    165277, 165290, 53238, 353122, 280605, 322274, 368794, 370023, 289350, 396497, 220972, 276239,
    321054, 289457, 155912, 405570, 184386, 184405, 409162, 276337, 411966, 187343, 174164,
    187348, 366396, 276429, 90972, 174300, 351589, 186292, 184631, 369256, 246271, 299785, 156354,
    329026, 99838, 307616, 156527, 174540, 259529, 69310, 91506, 339610, 121648, 179911, 314386,
    340397, 315426, 363400, 363516, 388090, 221884, 286591, 370378, 240261, 25330, 293433, 252460,
    413369, 92777, 373817, 185362, 92894, 379718, 157177, 92920, 424744, 373884, 135373, 409425,
    235967, 61149, 301526, 387034, 135557, 93175, 303550, 93225, 61204, 402360, 380960, 350806,
    122711, 242789, 185550, 61471, 391421, 234961, 136033, 419287, 139282, 424761, 226424, 185710]
private theorem eq62c450 : m62c0 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0,
  1) c62c450 = m62 := by decide +kernel
private theorem eq62 : m56 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 4, 1) (1, 0, 1)
  (c62c0 ++ c62c450) = m62 := (fastChain eq62c0 eq62c450)
private noncomputable def c63 : List Nat :=
  [26586, 48128, 63075, 34351, 160676, 45165, 9962, 48449, 26684, 69968, 301585, 62, 42548, 94190,
    208488, 26984, 26944, 205398, 260652, 161797, 448, 34696, 37637, 267993, 64036, 34531, 68243,
    10458, 34777, 250109, 109179, 243482, 100847, 49320, 205478, 10724, 267651, 282294, 193388,
    69753, 37819, 49909, 161228, 150525, 403184, 249962, 125596, 277870, 129934, 11493, 34989,
    351557, 199446, 10420, 142165, 27586, 38089, 12315, 28217, 43944, 196417, 112032, 45273,
    175794, 28021, 169437, 69862, 287359, 150805, 39843, 79641, 112561, 28402, 910, 157935, 11591,
    38214, 344276, 279312, 229883, 340966, 4465, 46509, 29065, 322625, 55347, 143639, 110342,
    261484, 266581, 269900, 163821, 163825, 53880, 129948, 11250, 80240, 104135, 139327, 28764,
    222772, 110022, 326657, 300396, 151426, 13817, 167039, 175876, 30907, 164449, 2991, 54174,
    312888, 299465, 272651, 163563, 261288, 124966, 201703, 163426, 15012, 261923, 143215, 96742,
    178267, 378836, 84533, 304746, 212317, 132008, 55124, 260317, 295045, 162326, 181174, 3598,
    260633, 262264, 256018, 158874, 82798, 131435, 228069, 218873, 19375, 413158, 387689, 325920,
    346855, 374784, 420270, 224449, 20976, 7291, 263838, 395254, 32964, 51421, 363109, 51476,
    154944, 360749, 129401, 192416, 398990, 197068, 411091, 419686, 77061, 373215, 225579, 78524,
    424636, 359166, 351813, 382610, 423469, 106865, 383023]
private theorem eq63 : m62 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 8, 3) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [69615, 26587, 166770, 34351, 34361, 63075, 100652, 69968, 62, 48449, 45157, 157774, 64036,
    269588, 235255, 66925, 199384, 142036, 314902, 27097, 106977, 198422, 34949, 10724, 124491,
    282294, 34777, 42781, 44050, 277836, 109200, 129934, 49909, 403186, 199446, 69835, 277822,
    187052, 157935, 147198, 28021, 49320, 95334, 11493, 48240, 255595, 312114, 103330, 236365,
    316191, 61708, 269900, 28217, 79641, 64398, 52818, 199626, 11406, 97408, 112348, 66590,
    322625, 209392, 152964, 1367, 53789, 161510, 101082, 299084, 12053, 260860, 12265, 11591,
    139327, 279846, 243680, 170684, 170706, 286202, 327253, 13817, 55619, 161864, 13931, 14875,
    175876, 30907, 151349, 164449, 112453, 185905, 299465, 226588, 130027, 124966, 201703, 255322,
    331076, 159198, 96742, 178267, 83120, 282640, 170793, 137181, 304746, 130872, 163235, 73878,
    31669, 361658, 149325, 378141, 228317, 3598, 144501, 262264, 118167, 131435, 200696, 228069,
    107570, 242972, 274641, 325345, 126580, 213922, 224200, 325920, 416025, 420270, 419415,
    291764, 32725, 263838, 272216, 51476, 203236, 395759, 197068, 339132, 313996, 387325, 419686,
    9049, 373215, 174429, 227548, 91369, 211364, 225579, 249258, 351517, 168293, 106865]
private theorem eq64 : m62 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-1, 8, 1) (1, 0, 1) c64
  = m64 := by decide +kernel
private theorem sp64 : fastSparse 24 30 m64 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [48110, 69607, 26587, 315673, 63066, 166770, 100652, 34361, 63075, 26684, 9962, 62, 10005,
    48449, 157774, 26944, 45165, 10084, 94105, 34949, 250109, 260652, 34777, 10891, 169437,
    142036, 34764, 109200, 293740, 49909, 95332, 272171, 79729, 11591, 199626, 69835, 66936,
    277822, 39646, 1315, 64398, 11113, 293927, 48240, 116387, 185905, 360513, 4671, 73878, 66349,
    61708, 269900, 142167, 79639, 11493, 299084, 36027, 260860, 112586, 170684, 54393, 331635,
    151167, 175876, 112453, 169734, 71397, 158571, 130027, 159198, 16535, 190065, 151667, 282640,
    212317, 374440, 66590, 41135, 261651, 41136, 73926, 190485, 273536, 378141, 139544, 200696,
    304646, 242972, 306861, 339132, 402862, 247470, 307236, 424776, 65998, 312592, 227548, 340764,
    403157]
private theorem eq65 : m62 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 8, 1) (1, 0, 1) c65
  = m65 := by decide +kernel
private theorem sp65 : fastSparse 24 30 m65 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [48110, 26586, 315673, 26684, 34351, 157774, 69672, 9962, 128464, 208488, 45165, 260652, 254,
    161228, 68243, 26944, 34696, 10458, 448, 66936, 10420, 64146, 26984, 250109, 37637, 64677,
    10891, 205478, 94105, 272276, 193388, 11006, 11803, 199446, 69753, 267993, 142036, 139845,
    26732, 114919, 351557, 277822, 27586, 169437, 34754, 267651, 129985, 11117, 45922, 189506,
    69835, 66349, 150735, 142761, 217589, 157935, 29065, 79162, 311437, 12315, 35244, 28096,
    71088, 39646, 53911, 11591, 199626, 54393, 222836, 175876, 279312, 66843, 158755, 46509,
    260317, 83717, 218134, 110312, 64036, 11123, 150805, 12240, 142165, 161510, 294037, 28238,
    1521, 43944, 36027, 39650, 260860, 35445, 272680, 112395, 112586, 255663, 40616, 38155,
    170684, 112348, 108924, 272766, 209500, 162049, 164449, 71397, 269669, 351042, 66505, 201703,
    310737, 229877, 340966, 16535, 311615, 190065, 212317, 360513, 229724, 209619, 117794, 4465,
    250684, 55124, 4503, 74559, 49003, 261651, 41136, 105067, 241151, 271652, 206089, 220858,
    143639, 261484, 325808, 143675, 158874, 5659, 423521, 274340, 334240, 237605, 364072, 242234,
    234421, 419686, 77061, 336633, 69172, 421815, 165388, 384725, 339465, 227548, 259685, 9521,
    99876, 372379, 340764, 24329, 335215, 316528, 403157, 61074, 420861, 351813, 400253]
private theorem eq66 : m62 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 8, 3) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [9949]
private theorem eq67 : m56 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 4, 1) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [9949]
private theorem eq68 : m56 ||| fastAccum 10005 maskTab 15 pool (2, 1, 4) (-3, 4, 3) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (2,1,4) (7,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (2,1,4) (5,8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (2,1,4) (3,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (2,1,4) (1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,4,-3) (1,0,1) R04.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq54
    sp54
private theorem done55 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,4,-1) (1,0,1) R04.union m43 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done43 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done59 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq59
    sp59
private theorem done60 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,8,5) (1,0,1) R04.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,8,7) (1,0,1) R04.union m57 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done57 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,4,3) (1,0,1) R04.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done64 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq64
    sp64
private theorem done65 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,8,1) (1,0,1) R04.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq65
    sp65
private theorem done66 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,8,3) (1,0,1) R04.union m62 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done62 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,4,1) (1,0,1) R04.union m56 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,4,1) (1,0,1) R04.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (2,1,4) (-3,4,3) (1,0,1) R04.union m56 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done56 : Certified 23 29 dirs23 dirs29 (2,1,4) (-1,2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 23 29 dirs23 dirs29 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 23 29 dirs23 dirs29 (2,1,4) (0,1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo8.R04.PosY
