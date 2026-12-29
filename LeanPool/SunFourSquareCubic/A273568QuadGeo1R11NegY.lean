/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool1
public import LeanPool.SunFourSquareCubic.A273568QuadGeo1R11Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo1R11Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo1.R11.NegY
/-- Packed bitset 0 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask0 : Nat := sunMask% [
  "fffffffeafbaabaaeaafaaeaaaabbfbbbbbbaaaabaefeeeeffffffaaaffaffffffaaaaaabbbbbbg12/afaa",
  "eaffffffeeeeee66efff26ae7fffffff3fb7ff22e6ffffffffa2a6ff66e66fffffff2ff6ff3aa66f6ee66f",
  "ffffff22f66fffffffafeeef2aa66f62a66ff666fef62272ffffffff62a2f2a2b2fbaaabf22222f76666ff",
  "fffff222f2fb6622fa2222f222f6f2222fffffffff226afaf222f2f32feefffe26f23267f6672ff3a222f2",
  "b623ff2222f2f2f7f777ffffff26f2f3bafeea3bf7f3ffffff22f2ffffffff2ffa62ffffffa2f7626e6eff",
  "2e2a32g12/3aa2f3af22226e66f66f6666fffffffa22f23a26a6aaaaaaffffffaaaaafffffff2f22623f33",
  "332aa222f666fff62633f322e3ff2fa3f6e6f7f32223f222f3f7666ffffffffabafbfabefbfa2ff3f33333",
  "f32f2fffffffff2263fffffff3322376f6fe2f62322322623fb3b3faa2b2232262fffffff66666ffffff22",
  "26f23a26226ff222a2ff2222222fffffff2f2262ffffffaaaaaae666ffaeaafaa726f2af2ff2a6a2f2e722",
  "f2f62ff2e6eef6fffffff632f2be27f2bf33f7a622f2ef22ffffffffaf2ff2a622f2b733f3g10/bbfbbfff",
  "ffbfbbfffffffbbffbfbffbbg14/bffbfffffffbbfbffbbfbbffbg11/bffbfbbfbbffbfff6666ff262fb72",
  "326673f37b733b7b72326272226f7666677ffffff22a6ff3a26273af7f722a7276226g14/ebaeaf22262fe",
  "766feafaafa2722622fa2a22fb2f2f72222272222efef66ffffff2722f2bf26f2ffffffafaaaa27222ffff",
  "fff2f2262272a22g114/66f6feffffff6322666f2fa662a2b663632f6222267777f7g12/7a2626ffffff73",
  "f37ff2222fffffffefaaee6a32276227366676ff27a23a2f226a6f22af22a2b23b22222222b2666666ffff",
  "ff2222f23a26222a2222ffffff2222g14/6232222a2222ffffffbffbbbbbfbfbfffbbbbbffbbbbfbbbbbfb",
  "fbg13/bfbfbbbffbbbbfbbbfffffffbfbbg10/bfbbbfbbbg121/eafbaffeefeffaafaffaabafffefeffeaa",
  "afeeeeeg13/eafaafeabaafeeeeefefaafffffffffaaeafffffffeeeeef7f7ffffffffb3ff77ffffffb3f3",
  "bff7f777b3f3b7f7ff77ffffffb3f3f7fbf737bbf3f7f7ff77bbfbbg10/777b3f337f3f73f76f7feb7f333",
  "33f3623fffafffffff33f7g20/32f3f23af7233efff232f322bafbffffffff7ff36232f32a72f33677f7ff",
  "f6f77f2bf36f2ff3afa2fbbfa3f32f22fb2g14/2fbff3ff72f2ff32f2ff32ff2f72fffffff3ff37fffffff",
  "33f33f"]

/-- Packed bitset 1 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask1 : Nat := sunMask% [
  "ffffffffafbebfbbfbffffeafebfbfffbfbbaeaafaefeeeeffffffaeafffffffffaeeaefbfbbbg31/66eff",
  "fefaeg14/26e6ffffffffa2e6ff66e67g10/6ffffa6ff6ee66fffffff23f67g13/6eefeg15/eeg10/eefff",
  "eaabbfbafbbfaaabg14/afeffffeefffffffffeeefffaag16/eg16/effeff77f777effbfa76f2f663ffa26",
  "2f2f2g19/bfeff7bfffbffffff62f6g12/77g12/6e6effefef77g18/ef6ff6ffffff6f676efffffffe66f7",
  "7f66ffeeeeeg21/77777ff7g116/77f7ffbff337333373bffbbbffb3f373fff3fffffff77777ffffff3337",
  "f73bf73f7fff77f7ff7ff3773g25/ef7g11/77f7ffeffee6e6f7ff6ff6f66ff6e6eg10/676f7ff67ffff77",
  "f7e6e6ffeffeg10/7ff7e6e7f6g16/bffbfffffffffbfffffffbfffbfbfffbg14/bg16/bbfbbffbg27/ef7",
  "6ffffffffb33f77bfffbfffffffef2fb7f226f7f66777g18/baf7f7a3a72fe6f6g14/efefeffffffff7e6f",
  "fffaag10/efaf7ff6f7g14/ef67g12/bf26g16/beafffffffff77777fefe7g336/bffbg11/bbbbfffbbfbf",
  "ffbbbfbfbg15/bffffffffbffbfbfffffffbffbg141/afbeffffffffeafag14/efaafffeeeg14/afbfffbf",
  "fbfeeeeeffffbg26/7g10/b3ff7ffffffff7f3fff7fff7f3f3b7f7ff77ffffffb3f3fffbf7fffffffff7ff",
  "7ffbffbg10/7f7f7f7f7ffffff7ff7ffbff37f3ff373bfffbfffffff7g23/3ff3f73ff73f3ffff33ff33bb",
  "g11/7fff7f7ffffefffffff7f7fff7ff7f3ff37fbffbbfaefbbfffffff37ff3g14/6ffff3ff73f2ff36f2f",
  "f32ff7f7ffffffff7fff7g13/"]

/-- Packed bitset 2 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask2 : Nat := sunMask% [
  "g26/bfbfffffffbfbffbefeefeffffffffbg15/bfbg78/77g10/7ffffb7g70/eefffbafbbfffbbg21/eeff",
  "fffffffeefffffbg16/eg118/7g29/effffeffffff6fff6eg11/77g33/7f7g119/7fffffffff3f33337bff",
  "ffffffbbfbfbfffbg18/37ffff3ff73f7ffffff7g49/7f7g23/7eeg11/7f7f7g11/7e6ffffeg16/7g25/bg",
  "17/bfffbfbfffbg14/bg17/bfbfffbg29/77g10/3f77g14/2fb7fffffffe6f77g18/befff7a3af2feg17/e",
  "fffeg10/6g42/67g12/bff6g29/7777ffff7g358/bffbfffbg30/bffffbg154/beg28/bbfffeeeg14/afbf",
  "ffbffbffefeg32/7g10/b7ff7g10/bfff7fffffff3b7f7ff77fffffffff7g18/7g16/7f7f7f7f7g16/7f7f",
  "f777g12/7g23/3ffff7bfffbfffffff3fff3fbg15/7g16/7fff7ff7f3fff7g10/bbfffffff3fff3g14/7ff",
  "fffff77f3fffff2fff2g13/7fff7g13/"]

/-- Packed bitset 3 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask3 : Nat := sunMask% [
  "g26/afbfffffffeaaebaefeeeeffffffffbg16/bbfbg16/eg14/6feg23/efffffffffeaefff6ee67ffffff",
  "f3ff7ffffa77g13/2ff66g13/3ebg10/eeefefffbg16/eefefbaaabfffaaefffeeg15/eefefffffffeefff",
  "ffbbbg14/efaaag114/6f6g29/effe6e6ff66f6f66ffffffff7ff77f6ff6g16/efffffff6f7f7f7g119/7f",
  "fffffff73bg14/bbbbfbg11/7777fffffff37f7ff7f777ffffffffbff3ffff73fffffff7f7g15/ef7fffff",
  "fffeg14/effeefeffefe7ff6g14/77f7fe67f6ffffffee6ffffff7ffffffffef6ff7g22/bbfbg17/bfffbf",
  "bfffbg14/bg16/bbfbfffbg19/bbfffffff666ffffffb7fb3f77g12/6f2627fa2fff666f77ffffff37b7g1",
  "4/2aaf6f6ff6g17/eefffffffeffefffffbg17/efff7fff7ffffffefff67ffffff77f7ffbff7f7g12/effa",
  "bfffffff6ff67777fe67g222/67f7fffffffe3fff7g12/e7bf3366af3b667f766g12/3ef7b7g12/2ff3g14",
  "/77fb37g34/bffbfbfbg24/bffffbg16/bg143/bag26/eaaafffeeeg13/eafbag10/effffabg10/eg17/7f",
  "fffffffbfff7g10/bbffff77ffff3b7ffff77ffffffbff3ffffffbg11/7g16/7f7fff337ffffff76f7feff",
  "ffbf33f37g13/7bg28/7ef777ffffff3fff3fbffbg11/7ff76ff6effffff7ff7fff7ff7f3ffb7g10/bbfe7",
  "f76f7ffb3g14/7ffffffff7fffffff2fff2ffff72g25/"]

/-- Packed bitset 4 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask4 : Nat := sunMask% [
  "g36/eaeebag34/bg68/bg16/bg23/bg32/eg35/aag24/efffffffefffffffbg15/efefeg340/bbg42/bg85",
  "/effefefffeg20/eg55/bbg25/bg38/bg63/efeg37/efefefeg21/eg88/bg17/eeg362/bfbfbg24/bffffb",
  "g298/bg13/bffbffffffbg44/efffeffffbfbg18/bg40/bfffbfbffbg41/bg23/bbg35/bg31/"]

/-- Packed bitset 5 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask5 : Nat := sunMask% [
  "g26/afbffffffffbbfffefeeeeffffffffbg16/bbg78/77g15/bg18/7g27/efeg23/efefbfffbg29/effff",
  "fffeg23/efefeg114/6f6g29/effeg20/7ff77f6ff6g26/7f7g121/7fffffffff3bg14/bbbbg13/7777fff",
  "ffff37ffff7f7f7g11/7ffff7g10/7g26/eg26/7g17/77f7g12/eeeffffff7g13/7g23/bfbg23/bfffbg14",
  "/bg17/bfbfffbg28/77fffffffb7ff3f77g14/2f27fb3ffff66ff7ffffffb7f7g14/abaf6feff7g18/efff",
  "ffffeffeg38/efff67ffffff77f7ffbffff7g15/ag11/777f7fef7g358/bffbfffbg300/bfff7g10/bbfff",
  "ff7fffffb7ffff77ffffffbff7g18/7g16/7f7fff7f7g16/bf33f37g13/7bg28/7fff77ffffff3fff3fbff",
  "bg11/7g17/7fff7ff7f3ffb7g10/bbfe7ff6f7fff3g14/7ffffffff7fffffff3fff3ffff7g26/"]

/-- Packed bitset 6 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask6 : Nat := sunMask% [
  "g26/afbffffffffbbfbg15/bg160/efeg61/eg33/bfbg114/eg34/eg29/eg28/7g131/3bg14/bbbbg24/b7",
  "ffffff7g18/73fffffffff7g17/7g23/eg11/7g17/7g61/bbfbg23/bfffbg58/bbfffffff77g29/676fff7",
  "g16/7f7g20/eff7g81/7f7g23/bg12/7ff7g226/eff7g25/efff37efff7bg23/bg13/eff3g17/bbg35/bff",
  "bfbfbg291/7g24/bffff77g19/bff7g35/7fffff33g12/effffbfbbg17/bg46/bffbg11/7g21/7ff7ffffb",
  "g11/bbfffff7fffff3g14/7ffffffff7g16/73g25/"]

/-- Packed bitset 7 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask7 : Nat := sunMask% [
  "55f911ffffff555951ff5b59ffffff777bb3fdf999d55d55575951ddf999555951f559ff55591155593957",
  "5f35555951ddfd99777bb7f0f820fffffff0e890ffea4cf0fa00f0ef00f4f8f8f5ec4cf2e841fffffffff9",
  "11f1f953f1f911f5fa20fbffbdf8ffdbf8fc88f5ecc4404ff0ffffff40ff10c44f5c6fff32604f5060ff12",
  "c55f54404fd149fff0414ff0d1df5f715f31557f3fcfdfbd404f51c8cf98e26fb2517b51ffffff406a10c8",
  "6b4840fa10c8ef8afffffff56e44446a4148fa40f16f00517f5151fb15546a204f6e24ffffffcaee88426e",
  "c05fff11g13/0ff5851ff1140ff00f2ffa2c5ff4cc8ffc9f8ff4053ff0051ffd951ff1174ff2062ff26fff",
  "f51c8ff8841ff9f737b3bffffff51591dd1fb5951ff11dfddfd75f995df5d555f5951d9f999f15913g12/5",
  "55931ffffff51f955d9ddb951d991f04818fffffff95919c0cff8c8f9c8e04928f8f888c74d4cc8c8cbc8f",
  "888c14858515959ffffff4648f8404c2cf84859c8cc884848a8g12/4feb18c6cf4f40fb01ffffff60fb00d",
  "5cfc640db41f8fb8841cb0051df5571db1544ef21f9df35f2cf51f8cf8f42cbf0d9f9ffffffffe8e8bffff",
  "fffc8ffcfd8e98fe8fa8fcdeccfcae8cfcff88fcde88fffffffd9fb9fcfe8efc8ecafeafaffc8ff8fc8e88",
  "fcac888ffffffcfc8b8dacad8caf988faebaaeaf888dfcecccac8c9caf888ffc888fbd9d9dfddddcec8a8c",
  "accacfffffffaeeaaffffff53dd15ffffffd9d99df3fb7f51f91557db55ffffffd5dd75ddd9dd59f935d9d",
  "d9d73fb77fffffffddf3551dd3551df55ffffff51ddf5504810ffffff5048f0d84a4870f80250490170f80",
  "0f76e66d9c8cbffffff73fafa515955737b3f544820504c24ffffffd8cc8c50ff80g108/4f5845ffffff5f",
  "4851e26a6b42fa41caf9f1eaf8c9c76c556248414af86343f8f1737b775b7959465863464c7fcae8d9ffff",
  "ff4359c1515d11ffffff515d11d55f7fffffff515d1175fd11d55d55515d5ffdfdf1ffffff515d71595f11",
  "5d5df9777f37717d51ffffff737ff3484cf0ffffff5c6810c84a48cff8884859146cf804cdccf4c8c8c948",
  "f82f494804595b71dbf9314e582048fc24484879ffffff484880404af2fffffff048f0c0ca58f0f810445f",
  "5f60f812c54c5440485148f810ffffffd9d9d9555f7d444870404c34626b73c8cc98404fb0dddff9g12/dd",
  "dff9ffffffd9dff9f9ffb9dddfffdfdfffddfffddfdfb9fffffffdfffdffffbfdddfbdfbfffbd9dfb9d9ff",
  "b94f4a82ffffffcfca9feffaeb4ffa804f5f82ffffffcf4fc45f5ff56ffae24f4fc15f5bd1ffffff4fcaf0",
  "cfceae4f4ed5cfce884f4a8044fc44ffffff4fff54c4fe5844f80057ff1164f80cc5fc4664f8494cf8f2f5",
  "f88055f95155fbf144f860ffffff66fa7fccfc88ffffff"]

/-- Packed bitset 8 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask8 : Nat := sunMask% [
  "55f911ffffff555911ff5b59ffffff777b33fdf999d55d55575951ddf999555911f559ff55591155593157",
  "5f35555951ddfd99777bb7f0f820fffffff0e810ffea48f0fa00f0ef00f0f8f0f5ec44f2e841fffffffff9",
  "11f1f953f1f911f5fa20fbffbdf8ffdbf8fc88f5ecc4404ff0ffffff40ff10c44f5c6fff32604f1060ff12",
  "c55f54404f5149fff0414ff0515f5f715f31557f3fcfdfbd404f51c8cf98626fb2517b11ffffff406a10c0",
  "6b4840fa10c8eb8afffffff56e44406a4148fa00f16f00517b5151fb11546a204f6e24ffffffcaee88426a",
  "805fff11g13/0ff5851ff1140ff00f2ff22c5ff44c8ffc9f8ff0053ff0051ff5151ff1174ff2062ff26fff",
  "f51c8ff8841ff9f737b33ffffff515911d1fb5951ff11dfddfd71f911df5d555f5951d9f999f15913g12/5",
  "55931ffffff51f951d9ddb9515991f04818fffffff15919c04ff8c8f988604928f8f888c74d4cc8c8cbc8f",
  "888414818515959ffffff4648f8404c2cf04859c8cc884048a8g12/4feb10c6cf4f40fb01ffffff60fb00d",
  "5cf4640db41f8fb0041cb0051df5171db1144eb21f1df35f2cf51f8cf8f42cbf0d9f9ffffffffe8e8bffff",
  "fffc8ff8fd8e98fe8fa8fcdeccfcae8cfcff88fc9e88fffffffd9fb9fcfe8afc8ecafeafaffc8ff8fc8e88",
  "fcac888ffffffcfc8b8dacad8caf988faebaaeaf888dfcecccac8c9caf888ffc888fbd9d9dfddddcec8a8c",
  "accacfffffffaeeaaffffff53d915ffffffd9d99df3fb7f51f91553db15ffffffd5dd75d9d9dd59f935d9d",
  "99d73fb77fffffff5df3551dd3551df55ffffff51d9f5504810ffffff5048f0d04a4870f80250490170f80",
  "0f76e66d9c8cbffffff73faf2515951737b3f544820504c24ffffffd8cc8c50ff80g108/4f5841ffffff5f",
  "4851e26a6b42fa4142f9f1eaf8c9c76c556248414af86343f8f1737b73537951465863424c7fcae8d9ffff",
  "ff4359c1515d11ffffff515d11d15f7fffffff515d1171fd11d55d55515d5ff9fdf1ffffff515d71515f11",
  "555df1737f37717d51ffffff737fb34848f0ffffff586810c84a48cff88848591068f800cd4cf4c8c8c948",
  "f82f494800595b715bf9314e582048fc24484871ffffff484880404af2fffffff048f0c04a58f0f810445f",
  "5f60f812c54c5440485148f810ffffffd9d9d9555f75444830404c34626b73c8cc98404fb0d9dfb9g12/d9",
  "dff9ffffffd9dff9f9ffb9dddfffdfdfffddfffddfdfb9fffffffdfffdffffbfd9dfbdfbfffbd9dfb9d9ff",
  "b94f4a82ffffffcfca9feffaeb4ffa804f5b82ffffffcf4fc45f5ff56ffaa24f4f815f5bd1ffffff4f4af0",
  "cfceae4f4ed5cfce884f4a8044fc44ffffff4fff54c4fa5844f80057ff1164f800c5fc4664f8414cf8f2f5",
  "f80055f95155fbf144f820ffffff66fa7fccfc88ffffff"]

/-- Packed bitset 9 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask9 : Nat := sunMask% [
  "fff9g16/dff9g10/bbfffffffddfddfffbfbfdff9dfdddfffdf9fffffffffddffdffdg10/dfdb9fffffffc",
  "ff2g20/2ff80f5fff1fcfcf8fdefdcfffef5g13/3ff73fffffff5ff31g10/dg31/e46ffd6fff33ffffffe8",
  "ff9ffdffd56ffff369fff56feffff9ffdfffffff757fffffffff7fffd5e8fff9g24/eaeffa62ff32eaefaa",
  "g12/6ffaf3fffffff36faf737f7bffffff766f23efeeffffffffefffaaffffff7fff1g14/8fff8ffffffdf",
  "fffdffffffedffcccffff9f8ff4d5bffffddffddg12/6effffffff55c8ffafffffff7f7b3g14/1fbf973ff",
  "91ffdffdfdf9fdff5fd57ffbf1f9f99dg18/755ff9ffffff7ffdd5f9ddf9fffffffdff5g13/e4fffcecffc",
  "ce44f6cfcfffce74fcceffcffedfcfde5fc5f755d5dfffffff64ffcffffffffdffdg31/7fffff1ff91ffff",
  "fff9fb9bddffdfdffbf1f9fb9dfffffff1ff55ffffffd5ff3ffdffffffff77g12/dg23/d9ffdfd9ff9ff9f",
  "fbfddffdfdfffffffffbfddg22/dg11/d9ffbfffffffcfc9g14/dafbf8caff88faefbaffffffdfcfeceff9",
  "f9g13/bf9d9ffffffcecfaacefdfffffffffaffaaffffff5ffd9g14/3fbff51ffd7g12/d5ffffdff9fdfff",
  "fffd9dd9f7ffbf7fffffffddfbdffffffffdfd5g12/5c4c5g13/dcceff76ff66767f67fcfccef76fe6dffc",
  "g15/77f77g13/d4cffffffffdccfecg223/d5f1g13/df5fffffffff555f51fdfdd9d57fd55ffdg14/d55d7",
  "5ffffff5d5ff97f7fff7f7f7g13/5cfeg14/cafaffcfff9fd8ff1feffedfcdg10/c8fa3f4dfedg14/eff3f",
  "4cffff5fff7g13/ee6ag14/cccafcfffffffd5f5feef99acd4fd4cff8f1ccf89dffffffddddd9ffffffee6",
  "f7fec4fffffffffeeefbag24/ddfffdfffffff9fffdf9ffbdddffffdfffffddffffdg21/bfddg11/bffbff",
  "fffffefcf8g25/6f5fffffffffef4fcf7ffff56ffae76f4fcf7f5bf1ffffff6fdff4efceff7f7ff7efffb8",
  "fffffffcfccg14/5fffdccff8dfffffffefc9cc5ffe66ffafd5cfff7f5fc8f5fffddffffff4ffff5ffffff",
  "7fffffcdfdecffffff"]

/-- Packed bitset 10 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask10 : Nat := sunMask% [
  "fffbg19/bg10/bbg33/bg39/eff6g20/3g11/efeffffeg34/7ff7g54/bfffffffbffbg26/bg29/bg28/eff",
  "ffa72ffb2eaffbag25/3ffff7bfffbffffff76ff73g16/eeffffff7fff7g37/eg12/eff6f7g23/efffffff",
  "ff77efffefffffff7f7b3g16/bfbg31/bfbbg19/777ffbffffff7ffff7fbg14/7g13/effffeeefffefefff",
  "effffffff6ffeffffffefffffe7g17/67ffeg49/7fff7g41/7fffffff7g15/7g43/bffbffbg20/bg38/bff",
  "bg39/efbaffffffffeffeg19/bfffbffffffeeffbaeg12/affaeffffff7fffbg16/bfffffff7g52/bg12/7",
  "g12/7f7g17/eeff7ffff6fffffffffefeffeffeg20/7g18/eg10/effeg226/bg30/bfffffbg41/bg24/7ef",
  "eg17/affefffbffaffbffffeffeg12/bfbbf6g18/eff3fffffff7fff7g31/efeffeg12/efffbaeffffeg10",
  "/bg12/bg24/efeffeg37/bfffffbg44/bg14/bffbg51/6fffffffff7ffbe77f6fff7f7ff3g11/efffeff7f",
  "fff7ffffbefffffffeffeg19/eeffbg11/bfe7fff6ffffff7ffff7f7ffff7g16/7ffffff7g17/"]

/-- Packed bitset 11 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask11 : Nat := sunMask% [
  "g23/9g10/bbg10/ddg10/9dg23/dg28/7g20/3ffd1g11/9ffffddg23/3fffffff7ff31g10/dg36/dfffffb",
  "g16/ddfffffffbfffdg10/dg23/ddfbg33/bf3fff3fbfffbg25/3ffff7bfffbffffff77ffb3g16/bffffff",
  "f7fff5g18/9ffffffdffffdg10/ddfffffffbff5f7bffffdfffddg22/dddfffbfffffff7fff7g18/9g11/d",
  "fffffdffffd5g10/9dg18/77g10/7fffd5g16/7g18/dffffddfffffdfffffdg19/7ffdg18/dg11/dg37/7f",
  "ff5g41/5g61/bfffffbfffffbg59/bg10/dg17/dffff9fbfffbfbffbbffffffdffffdg19/bfff9ffffffdf",
  "ffbbdg12/bffbg11/dg23/dg13/dg17/dfff9g17/bdg11/dg12/5fff5g13/dffffff7g14/dg55/dffffdg2",
  "40/dg11/57fff3fffff9d7ffd5g18/dffff5ffffff5ffffbffffff7g17/7g30/bffbg20/bff3f7g21/3g43",
  "/dffffdg10/dfffff9fdfffddffffffdfff9dffffffdfffd9g67/bfffdfbffbddg11/dfffffdg21/bfdg27",
  "/dg49/7fffff7fffdf7ffff5g11/dffffff7ffff7fffffdg10/dg35/ddd7fff7ffffff7ffff7f7ff9f5fff",
  "ddffffff5ffff5ffffff7fffffdg11/"]

/-- Packed bitset 12 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask12 : Nat := sunMask% [
  "g20/dff9g10/bbffffffffdfddfffbfbffffddfffffffff9g16/dg12/dfdfffffffeff6g20/7ffb3ffffff",
  "fffdf9ffffdcfffff7g13/7fff7fffffff7ff31g52/73g16/ddg11/7g35/dg35/bf7ffb3feeffag17/7g10",
  "/bff77ffbfffffff77fbfffeg13/eeg10/5g14/eg15/dg10/dffffffbfeffcg11/ddg13/effffffff75fff",
  "fefffffffff7f7g16/bf9ffff99ffdffdfffdfdffdfddfffff5g25/75g12/df5ffddfdg10/5g14/7g24/5f",
  "dffffdg27/75g46/7fffff7ff91fffffffffbbbffffdffffbf1fffffdfffffff7ff55g23/7g40/dfffffdg",
  "76/dg17/bf9ffffbaffefbaffffffffdffffffdg17/9d9g10/bbfffdg41/bffffffdg22/dfdffffffffdd9",
  "ffffbg10/dfbdg11/dg15/d5g15/dffff6ff7g10/ddg10/dg15/77ff7g14/cdfffffffffeffecg224/7g17",
  "/7g14/9fffdf9fffffdfffdg17/dfdg11/bg25/efeg15/efefffffffffeffbg20/eff7ffffeg18/3ffefff",
  "fffff7g15/7g17/dffdffffffffdfdfffff9fffcfd4fffff1ffffddffffffffdfddg14/eg14/eg41/dffff",
  "fdg40/bg57/dg11/4fdffffff5ffffefffdfcfff5ff5ffffffffdff5ffcefffffff7fffffcfffffffffddg",
  "34/dddfffffefffafdfefffffffe8fffffddg28/eeffffff"]

/-- Packed bitset 13 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask13 : Nat := sunMask% [
  "g23/bg85/eff6g36/bfffffeg23/3g10/77g61/bg29/bg29/ag33/ag37/bffbffb7ffbfffffff77f7g17/e",
  "ag10/7g41/effffffffeffeg35/77ffffefffffffff7b3g14/bfbfbg55/77g14/7g190/77fffffff7ff7g1",
  "2/7g49/bg62/bg10/bg15/afbfag20/effeg34/bg14/affbag10/bg14/bfbg39/bffbg17/bg27/6eg83/ef",
  "ffffffffeeg334/efeg15/bfeg33/efffffffeg18/3g11/7g15/eg20/eg16/bbfffffeg50/effag43/bg44",
  "/bg14/bffbg51/6feg12/7ffffffff7ff3g15/efffffff7fffffefffffffefeeg41/e6fffffffefff7fffe",
  "g19/7g24/"]

/-- Packed bitset 14 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask14 : Nat := sunMask% [
  "fffddg15/dfd9g10/bbfff999ffdfddfffbfbffff99fffddffff9g12/b9ffdffdfffffffffdfdfffffffef",
  "feg36/8f7ffdcf3ff73g13/bffdbfbff9bf7ff31fffffdffffdbfbffbdffffeg13/7fff1ff75f5dffff33g",
  "16/5dffffff7bfffb777fffffdffffbdfbbffffffffdffd7f7fd1fbdg27/efefeaf7ffb3eeeffag12/6ffa",
  "e7fefaf2f76fag13/766fafefeeffffffffeffeaeeeeeefffffdg17/d8ffffff5fff55g10/5cg10/4affff",
  "ffdfffd9dfff9f7fff3f6fffffffffd9cfffafdfffbg23/59ffff9bffddfdfff99dffff557fff55fff999f",
  "ffd9g13/775fb1ffffff7ffdd5fffffffffdfffeefdfffffffff7ffff7ffffffffdff64d7efeffdeef4f5f",
  "eefccg10/cdg13/674ffeffffffffeefffeefeeeeeceg17/1bffff7ff7ff51fffffffffbbbd7ffdg11/bb7",
  "7ffffdfffddfffb9g12/dffff59ffffffdffbffdg24/bfffffbg16/dfffffdfffffdg23/dg11/dbffffdbf",
  "fffdfddg12/bbdfffd9fbffbbfbffbbfffddfdfdffffffdg11/dbffbffd9dfddffffdfbbdbfdfdfffffffb",
  "ffbg19/dfffdffffffffbffddg12/dfffffdffdddfffffffffd9ffbfbg10/dfbdffffffdfffddffffffdff",
  "dffdffddfffffff5f7ff7df5f5ff6ff5fdecdddfefddcffffffdffcdg31/7e6effffffffdefffcg234/5f7",
  "f1bdf7fffffffff577d33fffdf9d77f55fffd5g13/dffdfddfffdb7f7ffb7fffff7f7ddffffffffbg16/7f",
  "6f3ag11/bfb7f3feffffeefeffeeafaeffafa2f7ffeaffffffffbfbbf6e7f2f6affffefeefbg14/dg11/6f",
  "f6ffcf5affff13ffdf5fffff9eff4f56ffff53ffff9bffffffffdfdbffdfffffcfffff4g13/beg37/bdffd",
  "fffffddfdfffffffffdfffffdg21/bfdffffdg12/dbffbfcfcfcfffffffcg17/cf5ff6ffffffcf4fd4dfff",
  "f5fffeefff6fcfdfdffdffffffefdff4cfceffcf6ff5cfcefccfffeffffddg18/eg13/efddcdffffefefac",
  "dfefafefffe8fdfffdddffbfffefffdg12/defcecffffff"]

/-- Packed bitset 15 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask15 : Nat := sunMask% [
  "g23/9g10/bbfffffbffffddg10/9dffffdg17/b9g17/dg47/9f7ffddf7ff7g18/bfbff9bf7fff1g10/dffb",
  "ffbdg34/7bg16/ddffffff7fffff7g12/bffbg17/ddfbg33/bfffff7fffffbg17/7g10/bg13/77ffbg17/b",
  "g11/dg18/9ffffff5fffd5g22/5fffffffdfffdddfff9g17/dddfffbg29/d9g11/dfffffdffffd57fff5ff",
  "fff9dg18/77fff1g10/d5g40/dg17/dfffffdg11/dg59/1bfffffff7ffd1g10/bbg16/bf77ffffdfffddff",
  "ff9g17/7g38/bfffffbg65/bg10/dg15/bbdfffd9fbfffbfbffbbffffdfdg21/bffbfff9dfffffffffbbdg",
  "12/bffbg19/dfffdg11/ddg18/dfffddg10/9g18/dg11/dg12/dfffdfffffffdfffffdfffdff7ff5fdfffd",
  "dg12/dfffdg283/7fff1bg12/77fff3fffff9f7ffd5ffff5g18/dfffffb7ffffbg36/7fffbbg11/bfbffbg",
  "20/bff3f7g12/bffff7fff3g42/7ffffdg11/dfffff9fffffd7ffff57ffff9g11/dbg28/bg38/bfffdffff",
  "fddg11/dg27/bfdg27/dg48/5g10/dffffffdg11/5g11/7g53/ddg10/dg10/bfdffffddg10/dg12/dg11/"]

/-- Packed bitset 16 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask16 : Nat := sunMask% [
  "g23/9g10/bbffff9bffffddg10/bg23/b9g17/dg47/9ffffdff7ff7g18/bffff9bf7fff1g17/dg18/7fff1",
  "g11/7bg16/ddffffff7fffff77g11/bffbbg19/bg33/bfffff7fffffbg17/7g28/bg17/bg11/dg17/dffff",
  "fff7fff55g34/ddffffdf7fff3g17/bg29/d9g11/dffff9fffffddffffddffffbg23/b9g52/dfffff7g11/",
  "dfffffdg71/dffffffff7fff1g10/bbf7g14/bf77ffffdfffddg36/dg24/bfffffbg16/dg47/dbg10/dg15",
  "/bbdffffdfbfffbfbffbbg35/9dfffffffffbbg13/bffbg19/dfffdffffffffbffddg18/dfffddg29/dfff",
  "fffdg29/7ffff7fffffff7ff7g432/bfbff3g20/bff3g14/bffbfffff3g164/bfffdfffffdg40/bg29/dg3",
  "0/7g11/5fffff5g17/dg11/5g65/dg30/dg10/dg12/dffffdffffff"]

/-- Packed bitset 17 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask17 : Nat := sunMask% [
  "g23/9g10/bbg10/ddg10/bbg22/bdg17/dg52/defffff7g22/9bf7fff5g17/dg18/7fff5g12/3g16/ddfff",
  "fff7ffffb77g14/bbg53/bfffffffefffag16/e7fffff6g19/7g20/eeffffeg31/7fff5dg22/eeg10/d9ff",
  "ffff7fff3feg15/efffffbg24/9ffffdbfffffdffff9dffffdd7fffddffffbbg18/77ffb5g58/7effffdee",
  "fff5fefffcg26/7g20/eeefffeg17/5ffffffff7ffd1g13/7g14/bb77ffffffffddg22/7g138/bg11/bfff",
  "fbbg46/bg41/dg11/ddg22/ddg29/dg49/7ff5ffffffdfffffdg10/dg396/bg11/bffff3g12/efffffffef",
  "f3g23/3ffeg165/dfffffdg40/bg23/bg31/eg11/effff5fffff5ffffeg24/5efffffeg57/ddg10/dg30/d",
  "g17/dffffff"]

/-- Packed bitset 18 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask18 : Nat := sunMask% [
  "g20/dff9g10/bbffffffffdfddfffbfbffff9dfffddffffdg16/dg12/dfdg47/8ffffdcfffff7g16/dffff",
  "ffff7ff31g53/3g16/ddffffff7fffff77ffffffdg17/dffffffffdffdg32/bf7fffbfeeffag17/7ffffff",
  "f77fbg14/77fbfffeg13/eeg40/ddg10/dcg10/ceg10/ddg10/3feg10/dffffeg30/9ffffdbffdffdfff9f",
  "dffffdd7ffffdfffbbffffdg14/777ff1ffffff7ffdf5g31/7g24/5fdffffdg11/ddg14/77g43/5bffffff",
  "f7ffd1g12/dfffdg11/bg11/ddg23/dg137/bdffff9fffffbffffbbffffffdfdffffffdg19/9g10/bbdffd",
  "g32/dfffdg11/ddg18/dffdfdfffffffffd9ffffbg12/bdffffffdffffdg24/dfffffff5ffff7ff5fdfcfd",
  "dffffdfffffffdffdg34/efffffffffdffffcg346/7ag11/bffffbffffffeffeffefffbfffefa3ffffeg18",
  "/3ffefffffffeg157/dfffffddg17/dg21/bfdg35/eg17/efdfffffffffef4fd4fffff5fffeefff7fcfffd",
  "ffdg11/5efceffeffff7effffcg43/efddcdffffefffafffefffefffe8fdfffddg11/dg12/dffdecffffff"]

/-- Packed bitset 19 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask19 : Nat := sunMask% [
  "g17/bff5ff9ffffffff7ffbg15/bfbfff999ffdddg21/df3g10/dfdfffbg19/afffeg17/df9ffffccfffff",
  "7g10/9ffffff7fffddfffff31ffffbffffffbfffdfdfffceg17/72g11/7ffeffag10/d4ff4ffffffff2g10",
  "/7fffff75ffffffffdfbffffff9ffcg32/bffffffffeffag14/6ff7ffffeeg11/3ffffffff7fffffeg11/e",
  "feeffefeg36/dg10/dcfffffbffffceffff9ffffffbffff7dffff3fffffbffffff9ffffecffff9g17/7g11",
  "/d7ffdffdfffdfdffffddff7ff5ffffffffddg16/7ff1fffffffff975ffddfdfffd9g40/ddg10/dg11/ddf",
  "ffff7g34/dg18/7bg10/d5g16/dffffff5ffffb9ffffbfffff77ffdff5ffffffffdfbffffff1fffffffffb",
  "g30/efffeg13/efffe8fffff9effffceg28/ag11/8ag18/affdbf9ffffffffeffag15/dg22/ddfdffffb9f",
  "fcfbg12/eg27/bffffffddg20/ddfdfff9fdffffbffffbg12/bdg11/dfffffffffdg19/afffff9ffff4fff",
  "fff9ffff99g11/bg17/7g16/bg11/ecffff8g341/7afffefbffffffff7fffffffbfffeffefffbfbfffa3ff",
  "ffeg12/7fffff3bffff3ffffafbffffffffeabg132/bffffffffdff9fffffdffffffffdg11/dg14/dffffb",
  "g53/d5ffdg11/6ff4ff5ff5fffeefffdfeffffff7g11/5ffcffffffff5fffeedg29/bg15/dddffffeefffb",
  "fffffffaffff8ffffffbg11/dfffffffffefffffeeeffffff"]

/-- Packed bitset 20 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask20 : Nat := sunMask% [
  "g20/dff9g11/bg15/bffffffddg26/dg12/dfdg27/eg19/9ffffccg34/31g11/bfffffffffceg30/7g16/d",
  "dg38/dffffffff9ffdg32/bffffffffeffag14/6g20/bffffffff7fffffeg13/eeffefeg36/dg10/dg11/c",
  "eg11/bg23/9ffffefffffbg33/dffdfffdfdffffddff7g12/dg29/9f5ffddfdfffdg41/ddg10/dg53/dg31",
  "/5g16/dg12/dg35/1fffffffffbg53/9fffffdfffffdg29/bg11/9g23/bf9ffffffffeffag15/dg30/bbg4",
  "5/bfffffffdg20/ddg17/bg12/bdg11/dg40/7ffffffdffffddg59/cg370/bg17/7ffffeg18/3g10/ag10/",
  "efbg141/dffdfffffdg20/dg19/bg54/dffdg11/6ffdff5fffffffefffdg20/5ffcffffffff5fffffdg29/",
  "bg15/dddffffeefffbfffffffeg11/bg21/effffffeeffffff"]

/-- Packed bitset 21 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask21 : Nat := sunMask% [
  "g20/dff9g11/bg15/bffffffbbg26/dg14/dg52/eeg28/dffffff5g22/eg17/73g11/7g16/ddg11/bg26/d",
  "ffffffff9ffdg32/bffffffffeffag23/eg26/eg11/effeffefeg59/eeg11/bg10/3g12/9g10/bg29/dfff",
  "dffdg10/ddg45/bf5ffdg49/dg83/7g11/d7g16/dg11/bbg35/dfffffffffbg127/bg17/bg38/dfffffffb",
  "g53/dg21/dg18/bg13/dg11/dg29/bg10/dffffff9ffff9g60/cg347/bg26/effefffbfffffe3g23/3g10/",
  "afbffffffffefbg132/bffffffffdff9g46/bg53/dfffdg11/eff5ffdffffffeeg24/5ffcffffffff5fffe",
  "fdg46/dg10/bg31/dg24/"]

/-- Packed bitset 22 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask22 : Nat := sunMask% [
  "g35/bg15/bg34/df7g12/dfffbg48/eeg57/eeg30/7g56/dffffffff9ffdg32/bg11/ag23/eg41/effffeg",
  "59/eeg11/bg23/9fffffcffffbg30/7ffdffdg10/ddg14/dg30/bf5ffdfffffffbg41/dg96/7g16/dg48/7",
  "fffffffffbg34/eg18/eg76/dff9ffffffffeffag46/bg75/dg18/bg12/bdg11/dg35/9ffffeffffff9fff",
  "f9g60/cffffag383/7g23/3fffff7ffffbfbg10/bg132/bffffffffdff9g26/dg19/bg72/5g14/dg20/5ff",
  "dffffffff5fffffdg46/dg10/bg56/"]

/-- Packed bitset 23 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask23 : Nat := sunMask% [
  "g23/bg27/bfffffffdg26/dg12/dfdg52/ecg16/9ffffff7g10/3g12/bg10/eg30/7fffffbg11/6ff4ffff",
  "ffffeg10/7g15/dffffffff9ffcg32/bg11/ag22/eg12/3g29/effffeg47/dg11/ceffff9ffffffbg23/9f",
  "ffffcffffbg30/7ffdffdfffdffffffddff7g12/dg29/9f5ffddfdffffdg138/7g16/dg12/dg10/77g23/7",
  "g40/eg22/8fffffdfffffdeg28/bg12/ag21/dbf9ffffffffeffag15/dg30/bfffdg14/eg27/bg28/ddfff",
  "ffdfdfffffffffbg12/bdg11/dg35/9g11/9ffff9g60/cffff8g348/bg58/7bffff7ffffbg145/bfffffff",
  "fdff9g14/dg11/dg19/bg54/7ffdg11/7fffff7g11/dg20/7ffdffffffff7g35/bg15/ddfffffeefffbfff",
  "ffffeffff8g34/efeffffff"]

/-- Packed bitset 24 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask24 : Nat := sunMask% [
  "g20/5bf9g27/bfbffffddffffffffdbg16/5f7g10/db9ff7fffffff22g15/efdfffff7g11/9fffcccfffcf",
  "5fffffffffd99fffff3g10/31g10/dbg10/dg29/77g11/bff7fd5ff4ffffffff7ffdffdffdg17/dfffffff",
  "d9ffcfbdffffffff7ffbg14/7ff9ffff7cg20/6ffdffff4fffff98ff7f59ffffffff7f39ff7f6fffffffff",
  "efaaffffdfffff11g17/bffff77g16/dffffffbffffccffff9bfffffbg16/6fffff51ffff88ffffbfff7b3",
  "bg22/75fffffffffdf5fffdddff7df5fffffffffdg16/dg12/9d5ffddfdffdfdg138/5g11/9ffffcffffbf",
  "1ffffccg10/55g10/b1g11/3g15/9g24/eg21/e8fffffdcffffceg22/ceffffbffffff9fffff9ffff9fdg1",
  "4/dbf9fffffeg16/dfffe9f9g14/dfddg10/bfffddg12/bafffffffffdddg15/bfffffffdg15/dfdffd9fd",
  "fffdfdffdd9dfffbg12/bdg10/ddg14/6f54g14/dfffffff66g10/55ffffffffdg17/7f77g14/5feffffff",
  "fffcfccffffdg219/7ff1g14/7g18/df1fffffdff7dfffffdf7g11/dg11/bff7ffffffff3ffffffff7ffff",
  "f6cf0g14/7efbfffffcg10/d5fffdf5ffdcf9fffdffffd8fcg16/71fffd7ffff97fffffffff7fffff7af3g",
  "15/affffff77g10/33ffeff6ff7bf3ffff77fffffffffbg10/7ff3ff7f7ffffb73ffeffaff7fbffffffbg1",
  "4/dff9g17/dffffffffdg11/dfb9g16/bg23/bg30/7g14/6fccff5ff5ffffe6ffdfcfff5fdfffffffffdff",
  "5ffdeeffffff7ffffdcfffffffffc44g17/bfffff4fffffffffdddfffcc6fffaf9fffff6fffc88ffff5dg1",
  "1/7fffffffffb7fffffaaffffff"]

/-- Packed bitset 25 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask25 : Nat := sunMask% [
  "g20/dbf9g34/ddg26/dg12/db9g10/27g15/efdg17/9fffcdcfffff5fffffffffd9ffffff3g10/bdg10/db",
  "g53/bffffd5ff4g17/dg17/dfffffffddffffbdg29/bg34/7fffffbffffffbg16/7g11/eag10/15g17/bg2",
  "2/dffffffbffffcdg11/bg16/6fffff51ffffafffffffff7b3g34/dfdfffdddff7ff5fffffffffdg16/dg1",
  "2/9d5fffdfdg155/bffffdffffbf1ffffddg10/55g10/bg12/3g15/dg59/dg23/dg12/bg10/9fdg15/bfdg",
  "22/dfffebfbg16/ddg10/bg17/bafffffffffdfdg15/bg23/dffffdbfdfffdfdffdd9g17/bdg10/ddg14/6",
  "fddg14/dg19/dg57/effdg242/7g18/dfdfffffdff7ffffffdg13/dg14/7ffffffffbg32/7g67/7ffffb7g",
  "15/7af7g34/bbfffff6ff7bf3ffff7g27/7f7ffffb73ffeffag26/dffdg17/dffffffffdg11/dg19/bg69/",
  "6fffff7ff5ffffffffdfdfff5g11/dffdg11/7g15/e44g33/dfdfffcc6fffbf9fffffffffcdfffff5dg21/",
  "b7g13/"]

/-- Packed bitset 26 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask26 : Nat := sunMask% [
  "g20/dff9g27/bfbffffddfffffffffbg16/dg12/dfdg27/efffffff7g11/9ffffdcfffef7g10/9ffffff7g",
  "10/31g10/dbg41/7g16/d5ff4ffffffff7ffffffffdg17/dfffffffd9ffcg32/bfffffeg20/6fffffffeg1",
  "2/bffffffff7fffffffeg11/eeg29/bg22/dffffffbffffceg28/efffff51ffffefffffbg30/5fffffffff",
  "dfdffffddff7ff5fffffffffdg16/dg12/9d5ffddfdg143/5g16/dffffff5ffffddg10/55g23/3g63/9fff",
  "ffddffffdg29/bg12/9g22/bf9fffffeg20/edg30/bg18/eg27/bg28/d9fdg10/bffffbg12/bdg10/ddg40",
  "/7g11/dg30/7g29/cg242/7g18/df9fffffdff7dg19/dg11/bff7ffffffffbg33/eg41/eg18/7fffff7fff",
  "fb7g41/77g10/bbffeff6ff7ff3g95/dffffffffdg11/dg19/bg23/bg45/6fdcff5ff5ffffefffdfcfffdg",
  "11/dff5ffdfeffffff7fffffdg45/dddffffeefffafffffffefffe8fffffddg28/eeffffff"]

/-- Packed bitset 27 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask27 : Nat := sunMask% [
  "g20/7ffbg35/dg26/df7g10/df9ff7g26/dg22/ecg16/9ffffff7g10/bg11/dbg10/dg48/7ff4g35/dg11/",
  "cg32/bg34/eg12/bg16/eg11/eag52/dg11/ceffff9ffffffbg16/effffff1ffffe8ffffbg40/dffffffdd",
  "ff7g12/dg29/9d5ffddfdffdg157/dg11/ddg10/55g23/3g62/ebfffffdcffffdeg28/bg12/9g21/dbf9g2",
  "2/dg35/bg18/ag27/bg28/dffffffdfdfffffffffbg12/bdg10/ddg52/dg60/cffffdg237/7g18/dffffff",
  "fdff7g20/dg11/bg11/3g35/bg23/7g35/bffff7ffffb7fffffffff7g134/bg26/dg11/dfbg17/bg69/7fd",
  "g15/dfdfffdfdg24/7g35/bg15/dffffffcefffbfffffffeffff8fffffddg28/eaffffff"]

/-- Packed bitset 28 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask28 : Nat := sunMask% [
  "g20/7g65/df7g11/bfff7fffffff73g17/dg17/bfffcccg15/dd9fffffbg22/dbg10/dg42/bg23/dg34/bd",
  "g11/bg17/9g34/cfffff98ffff5bg10/bfffff7g11/eaffffdfffff11g52/cdfffffbfffffbg16/6ffffff",
  "1ffffa8ffffbffffb3bg33/dg10/7g12/dg29/bf7fffdfdffdg157/cffffbffffffcdg10/5g11/bg12/3g1",
  "5/bg46/ebg11/ceg28/bffffff9fffff9ffffffdg14/dffdg22/dfffeg17/dfdg11/bg17/bbg11/dg44/db",
  "fffffdfdffffbg17/bg11/ddg16/ddg34/dg60/dg242/7g18/df3fffffdff7ffffffdg28/7ffffffff3g59",
  "/7g40/7ffffb7fffffffff7ffffffaf7g34/33ffeff6g10/7g27/7f7ffffb73ffeffaff7fbffffffbg17/b",
  "g26/dg11/dfb9g16/bg23/bg45/7fdg15/dfdfff5fdg41/ddg33/dfffffecefffbg11/cccffffdg22/bg14",
  "/"]

/-- Packed bitset 29 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask29 : Nat := sunMask% [
  "37f3f3ffffff7777772a2af2aeaaaaffffff3333f3272666ffffff262f62g12/222f6f6f76766f223f77ff",
  "77222b22fffffffe2f62feffeffbbffffafef7ffbffbfa27f2ff3f7bffeeeefffffffe276aff26f2fa6763",
  "ffff6ffa7676feaeeffbf77bfa27f6ffffff26223226ff233f3f732e22faaeaaaa6a23633333333b3737ff",
  "ffff2f33222fa232aaabeb226f2f2232366f622f33ff332af322ffffff26222a2fffaa33333b2f72faaeaa",
  "aa62232a33333bg12/37333fabaaba2223fba22fef26323e73373ff3f33b22236affffff6f6f77e6ff66ff",
  "ffffff7ff7feefeeeeefeeffffff6fff66fffffff66f66666ff6666f67777f7fffffff666f6f77ff77776f",
  "66ffffff2f222226ff22ffffff2af2f2aeaaaaf223227777f7abaeafffffffaff32a2322f2ffffff333f3f",
  "2232fe62263f33fbb3222363ffffff373f3337ff33333333aa22f2afaaaae26f22fffffff76666ffffff26",
  "2f62232332666f67f2ff2f223236eaaaaf33f333f33333g12/e6ff22b33773fe6ff6ffbbbbffffffb33333",
  "abafaffffffff667e6ffffffa22f63a2af2fa2b33effbbbfb3ff33g12/6fa6a2f6ffe2f3f7b32aa6f2eeef",
  "ee62f7a273b7f333a6f6ffffff2fb7a2b2a6b2ffffff26afaf22b6b662a6af33fff362f7a3ffffff373b37",
  "26ff227f33332a62f6aeaaaa76232233b33f2f2626ffffff262ff2ffffff22f36322af2f22f23f62f62f33",
  "f33322232affffff2fb22326ff63777777fa32f3aebbabg12/a33627ffffff667767223633ffffffefffaf",
  "fababfea322ff3f33322fb63ffffff6f66e767ffe7ffffff6e67ffeeeeff6677e7777ff7efeeefffffffe6",
  "67f7ffffff6667e766efef6676f7f666ef77fff76667e7g115/6f62ff6ff32f3ffb3fffffffefffef2f322",
  "f3f3b3f3f626fffffffef322f2f233f2f363f2fffff2f236fafaaffff3b3f2f322ffffffffbfbbg12/bfbb",
  "fbbffbbffbbbfbbbbfffbbbfbfffffffbfbbbbffffffbbbbfbbbbfbffbbbbffbbbbfbbffbbg12/66666666",
  "ff66bfbbbb2b2af6afaaaa722322f333b3232726ffffff2723232226f2222363aaffaf2232376af32f33f3",
  "3f222322ffffff26222626ff227777f72af2f2fffffff333f3b37333233626ffffff266322232232322363",
  "666f6f2a36b662622f33f333222ff2fffffff733623fffe2333f3fbfabfabfebaa732322333337776f67ff",
  "ffff3fa722332bf333fff37f2f2f3333bf77232ff3f3b333f326g12/37ff3b3333333a2af3bfbbbb727322",
  "ffffff3f262fffffff362ff2322332322763322f3f323a76f2a22f73f373g12/66f76636ff2237fb33bbf3",
  "ffaffbaa62ff2233f3336bf726ffffff26fb22f6f77622f76b22ff2f2ff33662f32f33ff33g12/"]

/-- Packed bitset 30 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask30 : Nat := sunMask% [
  "37f3f3ffffff7777772a2af2aeaaaaffffff3333f3272666ffffff262f62g12/222f6f6f76766f223f77ff",
  "77222b22fffffffe2f62feffeffbbffffafef7ffbffbfa27f2ff3f7bffeeeefffffffe276aff26f2fa6763",
  "ffff6ffa7676feaeeffbf77bfa27f6ffffff26223226ff233f3f732e22faaeaaaa622363333333333737ff",
  "ffff2f33222f2232aaabeb226f2f2232366f622f33ff3322f322ffffff26222a2fffaa33333b2f72faaeaa",
  "aa62232a33333bg12/37333fabaaba2223fb222fef26323e73373ff3f33b22236affffff6f6f7766ff66ff",
  "ffff7f7ff7feefeeeeefeeffffff6fff66fffffff66f66666ff6666f67777f7fffffff666f6f77ff77776f",
  "66ffffff2f222226ff22ffffff2af2f2aeaaaaf223227777f7abaeafffffff2ff32a2322f2ffffff333f3f",
  "2232fe62263f33fbb3222363ffffff373f3337ff333333332a22f2afaaaa626f22fffffff76666ffffff26",
  "2f62232332666f67f2ff2f223236eaaaaf33f333f33333g12/e6ff22b33773fe6ff6ffbbbbffffffb33333",
  "abafaffffffff667e6ffffffa22f63a22f2fa2b33effbbbfb3ff33g12/6fa6a2f6ffe2f3f7b32aa6f2eeef",
  "ee62f7a273b7f333a6f6ffffff2fb7a232a6b2ffffff26afaf22b6b662a6af33fff362f7a3ffffff373b37",
  "26ff227f33332a62f6aeaaaa76232233333f2f2626ffffff262ff2ffffff22f363222f2f22f23f62f62f33",
  "f33322232affffff2f322326ff63777777fa32f3aebbabg12/233627ffffff667767223633ffffffefffaf",
  "fababf62322ff3f33322fb63ffffff6f66e767ffe7ffffff6e67ffeeeeff6677e7777ff7efeeefffffff66",
  "67f7ffffff6667e766efef6676f7f666ef77fff76667e7g115/6f62ff6ff32f3ffb3fffffffefffef2f322",
  "f3f3b3f3f626fffffff6f322f2f233f2f363f2fffff2f236fafaaff7f3b3f2f322ffffffffbfbbg12/bfbb",
  "fbbffbbffbbbfbbbbfffbbbfbfffffffbfbbbbffffffbbbbfbbbbfbffbbbbffbbbbfbbffbbg12/66666666",
  "ff66bfbbbb2b2af6afaaaa722322f333b3232726ffffff2723232226f2222363aaffaf22323762f32f33f3",
  "3f222322ffffff26222626ff227777f72af2f2fffffff333f3337333233626ffffff266322232232322363",
  "666f6f2236b662622f33f333222ff2fffffff7336237ffe2333f3fbfabfabfebaa732322333337776f67ff",
  "ffff372722332bf333fff37f2f2f3333bf77232ff3f3b333f326g12/37ff3b3333333a2af3bfbbbb727322",
  "ffffff3f262fffffff362ff2322332322763322f3f323a7672a22f73f373g12/66f76636ff2237fb333bf3",
  "ffaffbaa62ff2233f33363f726ffffff26fb22f6f77622f76b22ff2f2ff33662f32f33ff33g12/"]

/-- Packed bitset 31 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask31 : Nat := sunMask% [
  "g25/eaebafffffffbbfffffeeeeg25/bbg26/bg115/eeafefffffbg13/eeefeg32/eefefaaffbfeeffffff",
  "effffffeg10/bfbfffffffeefafffffbfffbbfbfffffffebafag33/afbfbaffbffffffffbbg16/bbfbffff",
  "ffff6g53/7f77fe6ff6g22/6fffff7fffff7g119/bbf7ff33fb3733ffffffffbbbbg14/7777fffffff77f7",
  "7f733b3ff7ff7fbff3ffff33g12/7g50/77ffffeg10/777f7ffffffff6ff7feeffffff7g13/7g14/afaaf7",
  "fff3fbfff7fffffffeeffefffffffbfff3g17/7f6eff6ffffffffbfbfffbfbfffffeffffffff7ffbbfffff",
  "ff73fbfffff37ff3f37g19/bbfffff6f77fffffff77g10/efff7faaf2g11/7fffff77f77f3g10/6effffff",
  "ff7f777g28/67fffffff7f77ff7f6f7g15/abffff67fffff77f7fbf7fffffffff7fffffff7g15/eg10/7g2",
  "9/7g11/76fffff6fffffff7g123/6afffffbbffffbbg11/efffffffff7b3fff666g15/3b7fffffbfffffff",
  "ff2ffffffeg10/b33g34/bg38/bfffbfffffffffbbg243/33g10/3f3g11/bfffffffff3f37ff7f77ffffff",
  "fff7f7ff3bf7fffff7ff7f3fff37fffff7fffff7f7fff337g16/bff3333fffffffffbbbg32/62f37ffffff",
  "fe2f3fff3bffffff6ffff7f7g15/7eff7ff7ff7fb3g10/bbg10/73fffff6ffffffff7ff7ff6f77g11/3fff",
  "f33ffff76g19/"]

/-- Packed bitset 32 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask32 : Nat := sunMask% [
  "g28/bbg257/bg27/bfbg116/7g53/7fffff6g31/7g131/3g15/bbbbg25/7ffffffbfbbg15/73g63/7g17/7",
  "7g10/7g12/7g33/7fffffbg66/bfbg14/7ffbbg16/3g152/7f7g23/abg14/7g48/7g29/7g12/eg137/7fff",
  "fffbg28/7g24/bg16/2g17/bbg78/bg255/7g24/bg28/7g35/7fffff33g17/bffbg50/7g28/7g21/7ff7ff",
  "ffbg11/bg11/77g14/7ffffffff7g16/73g25/"]

/-- Packed bitset 33 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask33 : Nat := sunMask% [
  "g26/afbbfffffffbbfffffffeeg25/bbg142/eeeg22/eeg34/effffaaffffeeg24/bfbg116/7g53/7fffff",
  "6g31/7g131/3bfbbfbbffffffffbbbbg14/777ffffffff7fffff73fbbfffffffbfffffff73g80/7f7g15/e",
  "fffffff7g37/bfbg23/bfffbg32/bfbfffbfbg17/bbfffffff77fffffff3fffbfbg20/bbfffff6f7ffffff",
  "ff7g11/efffffaafag34/6g42/6ffffffff7f7g23/abg11/7ff7fbg35/eg53/eg137/7ffffffbfffffbg12",
  "/eg10/bffff76eg16/bg16/3g17/bg36/bg42/bfffffffffbbg244/7g12/bg11/bg11/bfffff7g10/7g18/",
  "bg16/7fffff33g17/bffbbfbg44/72f3fffffffff2fbfffbg12/7g21/7ff7ffffbbg10/bbg11/3g14/7fff",
  "ff7ff7g11/bffff3g26/"]

/-- Packed bitset 34 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask34 : Nat := sunMask% [
  "g47/eg53/bg181/bfffbg27/bfffffffffeefag12/bg45/afbfbeffbg27/bfbffffffff7g53/7f7ffeg26/",
  "6fffff7fffff7g262/7g15/7f7f7g11/7feg21/7g14/efaffffffffbg23/bg23/eg14/bfffffbfffffefff",
  "fffff7ffbg11/bg11/bg50/eg20/7fffff7fffff3g10/6eg41/e7fffffff7f77ffffeg17/bbffff67fffff",
  "77f7fbf7fffffffff7g83/6g131/7eg36/7fff7e6g52/77g77/bfffffffffbbg244/7g37/7fffff7ffffff",
  "fff7f7fffbg29/7f7fff377g19/bffbg57/6fbg35/eg11/bg22/7ffffffeffffffff7ff7ffeg19/bfffff7",
  "6g19/"]

/-- Packed bitset 35 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask35 : Nat := sunMask% [
  "g28/bbg71/bg181/bfffbg27/bg10/eg14/bg11/bg33/afbfbfffbg27/bfbffffffff7g53/7f7fff6g25/7",
  "fffff7fffff7g262/7g15/7f7g63/bg47/eg20/bfffffeffffffff7ffbbg94/7fffff7fffff3g10/6g51/7",
  "f77g22/bbffffeg11/bg11/7g83/6g131/6g35/7g23/3bg16/bg17/bg75/bfffbfffffffffbg245/7g53/7",
  "fffffbg29/7fffffb7g20/bg13/bbg32/6g61/bg11/bg11/7g15/7ff7ff6f7g24/6g19/"]

/-- Packed bitset 36 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask36 : Nat := sunMask% [
  "fffbg20/aeefbag12/efeefeffffffeeffeg13/bbg35/eff6ffffffffbg31/eg17/efffeff6fffffeffbff",
  "7ffffeefffff7g13/eeeeffeg17/aeeafbffffffbbfbbg13/afffbfefeeffaaefffeeefffaaffbg13/aafb",
  "bbffffff666f2fefffff777f3bffffffeeeabaffffff73fb3bg12/77fb3febeafb7b6ffbffffff667ffe7g",
  "11/effbeaffffff7f7f7fefff77g13/eeg15/efffe6g10/777e6ff7eeefeg13/6fff6fffff77g12/7f7b3f",
  "bfff33g24/77fff7g15/b3g13/337fbf337fffffffff7ffff7bbfbfbffffff77ff3fbfff33f37b33ffffff",
  "afeafag13/76ee6ffffff26fff7a36b736e6f67f2ffaff2ff36effeefffff77g18/effffeffff77g19/7ff",
  "7fefffeffffffff6ffe7ffffffefff67e6ffefe6ff7eg10/77g16/bffffffffbffbg20/bg16/bfffbg13/b",
  "fffbfbfffbg14/bffbfffffff777b3fafff3b7f7f3bg19/3fbbfff6g21/2aff6b66efef62ff3f6ffe7ffff",
  "ffffbfbbbffffff7ffe2fffff77g31/7fee7ffffff77ff6fbffeg18/bffffe6fffff77ffffefffffff7f6e",
  "fffffff7g14/eeg13/7ffeg23/6fff7feg12/eg129/6ff6ffffffeg13/efffefffffff7fff7f7ffe6g13/6",
  "ff77feff6ff6fffff6ff76g13/efffeg10/bg31/bbg28/bffffbbbffbffbffbg134/eeafeafffbag24/bff",
  "bbbeffffefffffffeffbfefeabbfffffffeefffaeffbeeg11/aeeffag10/efbffff73bff3g10/bbeffffff",
  "3bfb77ffffe7ffffff7fff6f3bfbf7ffffff7ffffffbffbf7fff6ffffff7bbfbaeg12/bfffbb337fb3ffff",
  "ffbffbbbg24/37fff7336bf33b6fe3336fbfbbfffefffeef7ffff7g16/6fffff7f37ff3fffffffaffbbfff",
  "ffff37ff3fefffefffffff36ff2ff6ffff2fff6f2fffaf2fffff6fff6f7fff7g13/"]

/-- Packed bitset 37 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask37 : Nat := sunMask% [
  "g25/eefbg15/eefeg25/bg35/eg11/bg31/eg17/efffeg14/7g26/eeeg21/eeefffffffffbffbg21/eefff",
  "aeffffeeg200/7fefff7feg26/7g131/33f37f33fffffffffbfbg14/7ff7fffffff7fff7f37bf3fffff7f7",
  "ffffffff3g12/7g23/efffff7g37/7fff7g11/7f6g21/7g25/bg23/bg38/bfffffbg27/7g11/7f3g20/bff",
  "ffff6g22/afffff6efeg34/eg42/e7fffffff7fffffffeg18/bg11/77g23/7g29/7g319/bg33/bg10/bg25",
  "7/3g10/bg13/7fffff7g15/bf7g29/7g22/bff37fbg38/7fff7f36bf7fffffff77fbg18/7g22/7fffff3g1",
  "0/bbg11/3g14/7fffff6g14/ag17/7g13/"]

/-- Packed bitset 38 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask38 : Nat := sunMask% [
  "g72/bg36/eff6ffffffffbg31/eg17/eg15/bff7g62/bfbbg21/eefffbfffffeeffffag17/eg71/bffff7b",
  "fffbffffff66g28/7fff7g37/efffeg12/77eg32/7g125/7ffffffff77f77g36/6ffff7e7ff7f7ffff7fff",
  "ffff6ff7g42/7g19/7g33/7fffffff7g15/7g16/bffffffffbg23/bg38/bg35/bg11/bbg26/eg21/bbfffb",
  "efefffeaffbg25/7fffbg42/7g34/bg12/7g12/7f7g41/eg23/7fffffeg253/bg31/bbg41/bffbg173/bbf",
  "ffffefffffffeg18/effffeffbg62/bfbf7fffff7g15/bg15/bffbg12/7g24/bfffbbg36/3ffff73f6bff3",
  "f7ff3g18/7ffff7g16/efffffff3fffbg19/37ffbg13/3ffffff6ffff3fffff2fffbg13/7g17/"]

/-- Packed bitset 39 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask39 : Nat := sunMask% [
  "g109/eff6g40/eg17/effffff7g74/bffbg26/bg32/bffffffff77f7g53/7ffbfffffb7ffbg28/eag10/7g",
  "41/eg11/7ffeg26/6fffff77g14/7b3g32/7fff7g55/bfffbg151/7ffffffffeffffffffeffeg11/77g22/",
  "77g16/bg32/bg62/bg51/eg37/bg14/bffbbg10/bg77/bg27/6eg40/eg42/eg132/6g42/7g142/bg134/ee",
  "ag36/bbfffffefffffffeg26/bg14/eeffag43/bff77g16/7g23/bfffff7ffffffffbffbg75/7ff3g23/7g",
  "16/6g32/7ffffffffeffffffffeff6ffeffffffff7g17/6fffff7g13/"]

/-- Packed bitset 40 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask40 : Nat := sunMask% [
  "g47/eg61/effeg40/eg17/efffeg20/eg56/bg29/bg31/bfffffffff6efag32/bff3bg16/7ffbfafbfbeff",
  "bg27/bfbffffffff7g55/77fefffffeeg19/6fffff7g275/eg12/7g11/7g22/77g16/bg32/bg62/bffffff",
  "ff77fbg39/6g22/eg14/bfffff7g11/bg11/bg77/bg28/eg37/7ffeg42/eg132/eg36/7fffff7g97/bg44/",
  "bg281/77fffff7g15/bg24/7g10/bbg68/bfffffb6ff7g23/7g16/eg41/eg11/7ffeg26/6fffff7g13/"]

/-- Packed bitset 41 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask41 : Nat := sunMask% [
  "g19/a6ff2g23/6g38/7f7ffffffffa7f22fffffffeff63g17/7g17/bfffefeg15/efbfeff6g24/bg13/66f",
  "7eg13/e6g16/bfffbff7fbfffffffff7fffffffbffaefebg28/3efffffff66b2g15/7ffag32/7ffffffbba",
  "f76ffbg10/bfff7f7ffffffffa6b6affffffff7f77g50/7f7ffefffef66feg14/6ff6fffff77f7ff66ffff",
  "ffff7b33g13/bfffbg13/7fff7g49/7fffffbfbfbg133/efff6g13/3fffbffffag20/2ff7bfffffffbffbf",
  "fffffff3fff3g14/eeag32/3g23/efeg15/bfffff6feeff3fffff6ffbffffffff77g16/e6ffeg20/6fbeg1",
  "9/6ff7g11/bff6ff7fffff7bf77f3bg10/bg14/bg26/bg32/bffbffffffffbg18/6ff7g35/7ffeg22/6g17",
  "/67g132/e6g36/7fffef7g10/7ffffeg31/7g35/bg22/bg32/bffbffffffffbfffbg31/b6ff6g13/bfff3f",
  "ffff7g17/eg13/bfffffeff7ffffb7g14/66af6g13/eg17/7ff33fffff6ffffffff7f7g23/bff67f7ff7ff",
  "77f66ff2g10/73g17/bg13/bff77g16/7ffffbfbg13/bffbfffff7g11/b7g50/6fag18/bff6febg23/7g13",
  "/6ff66g31/7fff7ffffe6g10/7ffefffef6ff6g11/bff7ff6ff7ff7g13/"]

/-- Packed bitset 42 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask42 : Nat := sunMask% [
  "g47/eg52/bbg115/77g34/bffffff7g22/bfffbg28/7ffffffff77fbg58/bbbf77ffbg16/7fffffffff7f7",
  "bffffffff7g55/7ffefffefeeg19/6fffff7ff7ff7g260/7ffffffffeg20/7g23/7fff7g14/efag32/3g23",
  "/eg26/eff7fffff7ffbg54/eg34/bfffff7fffff7bffff3bg88/bffffffffbg18/6g38/7ffeg22/6g152/e",
  "g36/7fffff7g10/7g131/bg281/77g16/7ffffbg37/7g74/6g43/eeg35/7ffffe6g10/7ffefffeg22/6ff7",
  "ff7g13/"]

/-- Packed bitset 43 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask43 : Nat := sunMask% [
  "g20/effag73/effaafffffffeff6g18/7g17/bfffefeg15/efffeffeg24/bg13/77g34/bffffff7g22/bg3",
  "2/bffffffff7ff7g18/ag40/bff7fffbg16/7g11/eag10/7g56/efffffeffeg17/6fffff77g14/7b3g32/7",
  "fff7g211/3fffbffffeg20/2ff7g11/bffffffffbfff3g16/bg32/bg62/bfffffffff7g41/6ffeg19/6ff7",
  "g11/bfffff7fffff7bffffbbg10/bg77/bffffffffbg18/6g38/7g25/6g387/6g17/7fffff7g40/7ffffb7",
  "g14/66afeg31/7ff33fffff6g10/7g23/bfffff7fffff77feeffag46/77g16/7g23/bg17/bg51/6feg21/7",
  "febg37/6ff6eg31/7ffffffffe6g10/7ffefffff6ff6g17/6fffff7g13/"]

/-- Packed bitset 44 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask44 : Nat := sunMask% [
  "g23/7g76/aeg178/bg35/bg71/beg16/bfffff7g11/eeg10/77g82/6fffff77ffffeefffffffffb3g257/e",
  "g23/7g11/bg12/7g75/eg36/bg51/eg25/7g11/bfffff7fffff7fffffbg89/bg480/7g17/7fffff7g40/7f",
  "fffb7g16/bf7g34/37fffff7g10/7g29/7fffff77g164/efeg23/eg41/66g40/e6g10/7ffffffeffff6g11",
  "/bfffff6fffff7g13/"]

/-- Packed bitset 45 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask45 : Nat := sunMask% [
  "g100/3g116/7g35/bg29/bg32/7g71/bff7g20/7g11/7g68/efffff6eg19/6fffff7fffff7g10/bg33/7g5",
  "3/7fffffffbg139/7g13/7ffffffffag20/3ff7g11/bffffffff3fff7g14/eg58/eg35/7ffbg53/beg22/7",
  "g11/bfffff7fffff7fffff3g53/bg35/bffffffffbg57/7g25/6g302/bg44/bg408/eg40/6fffeg31/7fff",
  "7ffffe6g10/7ffefffeffff7g11/bfffff6ff7ff7g13/"]

/-- Packed bitset 46 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask46 : Nat := sunMask% [
  "g58/7g28/7fff7ff7fffff3bg115/77g34/bg29/bfffbg27/b7ffffffff77g34/bf73bg14/77fffffbbbf3",
  "7ffbg16/7fffffffff737bffffffff7g52/77f7ffefffff66g19/6fffff7ff77f7g260/bf7g15/7f7f7fff",
  "ffff3fff7g19/3fff7g14/eg34/bg23/effbg17/bfffffeff7fffff7ffbg66/7g11/7g10/bfffff7fffff3",
  "3ffff3bfffffffff6g51/7777ffffeg17/bbffffefffbfbbffffbf7g47/7g25/6g151/6g35/7f7g16/77ff",
  "fabffffffbfffffffffbffffffeg10/b73g43/bg29/bfffbg19/bffbbg231/7fbg35/7g15/777fffbfbg27",
  "/3f3fff7f7g67/efffef66ff7g37/6f7feg33/7f7g16/77fefffeg15/bbffff76fffffbbg12/"]

/-- Packed bitset 47 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask47 : Nat := sunMask% [
  "g91/7ff7g122/77g64/bfffbg27/b7g74/bfffbg38/7g53/7f7ffffffffe7g19/7fffff7fffff7g262/7g1",
  "5/7f7g33/7g104/eff7fffff7ffbg95/7fffff7fffff3g10/6g51/7f77g22/bbffffeg11/bg75/eg151/6g",
  "35/7g18/7g22/bg17/b7g74/bfffbg255/7fbg51/77g34/7g161/7g18/7g29/6g19/"]

/-- Packed bitset 48 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask48 : Nat := sunMask% [
  "g91/7ff7ffffffbg115/77g64/bfffbg27/b7ffffffff7g61/bfbf7fffbg16/7g11/7bffffffff7g53/7f7",
  "ffefffffe6g19/6fffff7fffff7g278/7fff7fffffff7fff7g19/7fff7g14/eg58/eg26/eff7fffff7ffbg",
  "89/bfffff7fffff7fffff3bg61/7ff7g23/bg66/7g25/6g151/eg37/7g16/77g377/bg35/7g16/77fffbfb",
  "g29/7fffff7g119/eg35/7g16/77fefffeg22/6g19/"]

/-- Packed bitset 49 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask49 : Nat := sunMask% [
  "g100/3g116/77g34/bg29/bg32/7g44/bff3g22/bbff77g19/7fffffffff7f7g62/77f7ffefffff66g19/6",
  "fffff7fffff7g278/7g11/7g23/3fff7g14/eg58/eg29/7fffff7ffbg89/bfffff7fffff3fffff3g63/7f7",
  "g23/bffffffffbffbg54/7g25/6g151/eg54/7ffffeg135/bg295/bg29/bg123/7fffeg35/7g16/7ffefff",
  "eg16/bfffff6fffffbg13/"]

/-- Packed bitset 50 in the quad geo1r11neg y certificate. -/
noncomputable def certificateQuadGeo1R11NegYMask50 : Nat := sunMask% [
  "g58/7g35/7g122/77g64/bg32/7g74/77g19/7fffffffff7f7g63/7f7ffffffffe7g19/6fffff7fff7f7g2",
  "78/7g11/7g23/7fff7g100/eff7fffff7ffbg95/7fffff3fffff3g65/7g23/bffffffffbfbbg80/6g151/e",
  "g54/7g22/bg93/bg23/bg407/eg81/7g16/7g23/bfffff6fffffbg13/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo1



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo1R11NegYMask0
private noncomputable def m2 : Nat := (sunMask% ["g2160/"])
private noncomputable def m3 : Nat := (sunMask% ["g2160/"])
private noncomputable def m4 : Nat := certificateQuadGeo1R11NegYMask1
private noncomputable def m5 : Nat := (sunMask% ["g2160/"])
private noncomputable def m6 : Nat := (sunMask% ["g2160/"])
private noncomputable def m7 : Nat := (sunMask% ["g2160/"])
private noncomputable def m8 : Nat := certificateQuadGeo1R11NegYMask2
private noncomputable def m9 : Nat := certificateQuadGeo1R11NegYMask3
private noncomputable def m10 : Nat := certificateQuadGeo1R11NegYMask4
private noncomputable def m11 : Nat := (sunMask% ["g2160/"])
private noncomputable def m12 : Nat := certificateQuadGeo1R11NegYMask5
private noncomputable def m13 : Nat := certificateQuadGeo1R11NegYMask6
private noncomputable def m14 : Nat := (sunMask% ["g2160/"])
private noncomputable def m15 : Nat := certificateQuadGeo1R11NegYMask7
private noncomputable def m15c0 : Nat := certificateQuadGeo1R11NegYMask8
private noncomputable def m16 : Nat := certificateQuadGeo1R11NegYMask9
private noncomputable def m17 : Nat := certificateQuadGeo1R11NegYMask10
private noncomputable def m18 : Nat := certificateQuadGeo1R11NegYMask11
private noncomputable def m19 : Nat := certificateQuadGeo1R11NegYMask12
private noncomputable def m20 : Nat := certificateQuadGeo1R11NegYMask13
private noncomputable def m21 : Nat := certificateQuadGeo1R11NegYMask14
private noncomputable def m22 : Nat := certificateQuadGeo1R11NegYMask15
private noncomputable def m23 : Nat := certificateQuadGeo1R11NegYMask16
private noncomputable def m24 : Nat := certificateQuadGeo1R11NegYMask17
private noncomputable def m25 : Nat := certificateQuadGeo1R11NegYMask18
private noncomputable def m26 : Nat := certificateQuadGeo1R11NegYMask19
private noncomputable def m27 : Nat := certificateQuadGeo1R11NegYMask20
private noncomputable def m28 : Nat := certificateQuadGeo1R11NegYMask21
private noncomputable def m29 : Nat := certificateQuadGeo1R11NegYMask22
private noncomputable def m30 : Nat := certificateQuadGeo1R11NegYMask23
private noncomputable def m31 : Nat := certificateQuadGeo1R11NegYMask24
private noncomputable def m32 : Nat := certificateQuadGeo1R11NegYMask25
private noncomputable def m33 : Nat := certificateQuadGeo1R11NegYMask26
private noncomputable def m34 : Nat := certificateQuadGeo1R11NegYMask27
private noncomputable def m35 : Nat := certificateQuadGeo1R11NegYMask28
private noncomputable def m36 : Nat := certificateQuadGeo1R11NegYMask29
private noncomputable def m36c0 : Nat := certificateQuadGeo1R11NegYMask30
private noncomputable def m37 : Nat := certificateQuadGeo1R11NegYMask31
private noncomputable def m38 : Nat := certificateQuadGeo1R11NegYMask32
private noncomputable def m39 : Nat := certificateQuadGeo1R11NegYMask33
private noncomputable def m40 : Nat := certificateQuadGeo1R11NegYMask34
private noncomputable def m41 : Nat := certificateQuadGeo1R11NegYMask35
private noncomputable def m42 : Nat := certificateQuadGeo1R11NegYMask36
private noncomputable def m43 : Nat := certificateQuadGeo1R11NegYMask37
private noncomputable def m44 : Nat := certificateQuadGeo1R11NegYMask38
private noncomputable def m45 : Nat := certificateQuadGeo1R11NegYMask39
private noncomputable def m46 : Nat := certificateQuadGeo1R11NegYMask40
private noncomputable def m47 : Nat := certificateQuadGeo1R11NegYMask41
private noncomputable def m48 : Nat := certificateQuadGeo1R11NegYMask42
private noncomputable def m49 : Nat := certificateQuadGeo1R11NegYMask43
private noncomputable def m50 : Nat := certificateQuadGeo1R11NegYMask44
private noncomputable def m51 : Nat := certificateQuadGeo1R11NegYMask45
private noncomputable def m52 : Nat := certificateQuadGeo1R11NegYMask46
private noncomputable def m53 : Nat := certificateQuadGeo1R11NegYMask47
private noncomputable def m54 : Nat := certificateQuadGeo1R11NegYMask48
private noncomputable def m55 : Nat := certificateQuadGeo1R11NegYMask49
private noncomputable def m56 : Nat := certificateQuadGeo1R11NegYMask50

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1 : List Nat :=
  [23503, 49164, 30719, 49172, 50291, 103363, 153165, 30777, 17326, 19422, 33770, 29706, 61023,
    38801, 65878, 46267, 13792, 31065, 46384, 144161, 5783, 136420, 50304, 59601, 46096, 90049,
    19561, 76514, 23743, 6046, 62036, 952, 51191, 34461, 25201, 62906, 60687, 6023, 101253, 25780,
    111434, 119514, 31820, 71821, 23644, 65994, 141707, 32616, 68768, 62409, 34570, 34536, 1302,
    111458, 149949, 68666, 47163, 29871, 61150, 148461, 61129, 23609, 52528, 334, 46538, 18936,
    61215, 5953, 154957, 19769, 113761, 59841, 55884, 53293, 55945, 24252, 46677, 144409, 55802,
    103764, 34339, 171063, 101239, 23788, 39259, 23628, 81826, 193257, 67793, 80276, 68640, 31969,
    101378, 5840, 1093, 56040, 70824, 67701, 68793, 59708, 26119, 86194, 128398, 104683, 34912,
    31881, 72839, 46447, 97563, 22116, 60556, 61260, 63113, 39907, 26530, 47730, 92801, 56981,
    14711, 145011, 7784, 67654, 68821, 155028, 104573, 68739, 59736, 21736, 207585, 40574, 195811,
    198131, 35808, 78312, 159397, 26420, 52632, 188899, 20594, 63210, 121819, 67241, 174830,
    166725, 92411, 67440, 62437, 7902, 35295, 120078, 8436, 82222, 71629, 66216, 67987, 66330,
    53472, 135710, 68917, 35449, 66357, 68934, 23037, 68959, 120897, 131451, 63550, 57353, 66464,
    92882, 8629, 118903, 125097, 99101, 69263, 109314, 64137, 67321, 31893, 69071, 141961, 134559,
    67474, 137451, 27342, 40366, 63331, 62134, 59990, 111814, 66317, 69173, 60016, 145442, 91374,
    66394, 113907, 53488, 64034, 186724, 36216, 9254, 150802, 68997, 125879, 30853, 73777, 47905,
    144498, 69267, 69027, 69052, 109147, 54426, 68108, 19164, 67353, 15949, 41583, 73624, 136193,
    90823, 78482, 69116, 22940, 8398, 63446, 178129, 69146, 24487, 69189, 140097, 82285, 165415,
    60620, 63522, 99086, 69292, 69327, 166152, 14908, 102440, 69347, 174894, 153240, 155682,
    69369, 115316, 104727, 73918, 171521, 190706, 219796, 69484, 196754, 64409, 69525, 69558,
    57541, 125105, 135399, 69685, 137774, 87972, 191377, 177412, 27714, 151115, 128240, 69804,
    88072, 69825, 198885, 211953, 102628, 3563, 69891, 69942, 219466, 69964, 211976, 66732,
    210978, 181240, 42935, 70063, 155088, 199175, 64859, 166008, 66739, 126434, 203938, 57900,
    194545, 53075, 70171, 128976, 165258, 212075, 86366, 11624, 142869, 113034, 37448, 153680,
    146961, 122467, 179831, 177793, 162039, 167409, 175901, 133205, 174032, 221525, 143044, 5072,
    37820, 100259, 184207, 23202, 173738, 136348, 123795, 166061, 211426, 152277, 179874, 157991,
    44800, 86430, 192055, 197714, 172936, 23235, 172999, 182527, 204665, 107906, 136364, 129218,
    195781, 145359, 117528, 104342, 192839, 130210, 192852, 205942, 182677, 75896, 70185, 170315,
    70198, 70250, 12580, 68316, 122524, 68359, 140241, 143330, 211841, 196362, 12785, 162407,
    67162, 65452, 78705, 70355, 100850, 38448, 70389, 70406, 70457, 70469, 197101, 70499, 70528,
    70554, 161065, 171652, 120743, 126798, 117860, 198737, 157265, 70572, 70620, 220928, 200327,
    153032, 61744, 171841, 70662, 62515, 70672, 221573, 101179, 221783]
private theorem eq1 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -2, 1) (1, 0, 1) c1 = m1
  := by decide +kernel
private noncomputable def c2 : List Nat := [5496]
private theorem eq2 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private theorem sp2 : fastSparse 18 20 m2 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c3 : List Nat := [5496]
private theorem eq3 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -4, 1) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 20 m3 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [25142, 17091, 31500, 33666, 25473, 17943, 25496, 153181, 30720, 97293, 5611, 13873, 130721,
    33792, 235, 31596, 5935, 26085, 34500, 61903, 33288, 31682, 29892, 29928, 34777, 1252, 62927,
    50934, 19825, 6246, 62963, 171924, 95284, 29886, 207105, 49327, 21658, 162255, 32624, 66016,
    46305, 33974, 31646, 6683, 614, 111489, 31776, 105208, 110184, 115502, 25794, 39431, 24299,
    124162, 72594, 135319, 67872, 30803, 17738, 6092, 62793, 39550, 90037, 40607, 81252, 33535,
    30881, 65955, 195223, 47193, 49526, 63267, 7265, 98068, 183753, 79371, 63648, 52583, 178411,
    164823, 59650, 131175, 148673, 103791, 124225, 86007, 70892, 70972, 73709, 73397, 57175,
    36559, 24503, 111268, 150846, 105921, 53594, 73901, 68602, 66562, 52939, 42231, 155730, 77511,
    53639, 17706, 120851, 40057, 181357, 56312, 111804, 18167, 9085, 9538, 26715, 207837, 73313,
    63951, 112054, 114220, 121876, 19123, 63952, 35493, 56894, 105698, 135735, 102276, 183839,
    71422, 136508, 8640, 176805, 41916, 82429, 41997, 41519, 158049, 30386, 15459, 68134, 35625,
    32229, 102526, 155747, 111894, 24057, 32271, 71084, 168993, 135366, 177375, 210320, 145148,
    158984, 57635, 159777, 142194, 159887, 132180, 220598, 106288, 186120, 54286, 186623, 71248,
    71279, 185066, 10197, 171615, 3871, 205614, 183390, 129001, 163914, 208836, 187910, 222049,
    62623, 187007, 100236, 172809, 28935, 189259, 184841, 5324, 164249, 18537, 75578, 144319,
    200463, 170321, 38143, 210294, 113394, 123986, 139789, 217031, 217943, 65423, 65590, 67170,
    173439, 117936, 170546]
private theorem eq4 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -4, 1) (1, 0, 1) c4 = m4
  := by decide +kernel
private noncomputable def c5 : List Nat := [5498]
private theorem eq5 : m4 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -8, 3) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 20 m5 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat := [5498]
private theorem eq6 : m4 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -8, 1) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 20 m6 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat := [5498]
private theorem eq7 : m4 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -8, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private theorem sp7 : fastSparse 18 20 m7 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c8 : List Nat :=
  [17155, 49634, 60424, 18783, 25510, 50339, 68521, 31319, 25413, 52482, 19550, 23744, 32483, 245,
    18751, 13751, 84968, 21543, 281, 859, 143617, 97437, 17374, 359, 19438, 34435, 1087, 67587,
    35023, 59633, 6975, 7412, 46190, 34604, 62012, 73140, 14928, 1071, 62976, 130829, 49681,
    122791, 31744, 26264, 32005, 26595, 190541, 148658, 66147, 41236, 110677, 41931, 104699,
    14249, 14500, 71391, 54589, 33224, 46417, 79165, 165140, 62995, 97653, 34175, 63221, 63059,
    122275, 120062, 71605, 145035, 26784, 32144, 32165, 19141, 119696, 71774, 8130, 64192, 56938,
    153613, 63769, 61812, 40906, 48070, 71436, 57648, 64694, 211186, 64944, 4903, 125353, 162050,
    133538, 175948, 208922, 136542, 114542, 196337, 147575, 157298, 104595]
private theorem eq8 : m4 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 20 m8 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [17091, 52472, 31500, 33666, 17155, 60424, 25473, 17943, 25496, 153181, 25413, 19550, 13873,
    5611, 50339, 62777, 31319, 19438, 17374, 84968, 46190, 279, 359, 52482, 31269, 34500, 5935,
    34680, 859, 67434, 52846, 71560, 34777, 171924, 6683, 49327, 71507, 21658, 111423, 55904,
    25794, 136999, 71530, 33974, 79165, 122791, 62995, 143617, 34604, 59632, 97437, 120851,
    148658, 31911, 33290, 17738, 467, 31344, 144429, 115554, 40623, 7412, 76820, 70787, 177217,
    49659, 150033, 35023, 67771, 130829, 71541, 90037, 31744, 71578, 7161, 63277, 40512, 20005,
    135319, 59747, 63059, 63352, 61488, 63602, 63648, 70926, 38917, 66016, 71391, 34175, 26051,
    164823, 40057, 76913, 98068, 26595, 50587, 103791, 103948, 57044, 63221, 66147, 15699, 27103,
    19123, 32144, 32165, 19141, 20874, 111268, 71774, 41931, 8130, 56938, 73901, 66562, 52939,
    42231, 155730, 71436, 40959, 66102, 81252, 70892, 122275, 111804, 150397, 8405, 120062,
    113979, 71605, 168552, 60742, 27379, 57078, 73308, 207837, 63951, 140114, 35485, 93080, 35516,
    135735, 30226, 63631, 148764, 71420, 136508, 54941, 90660, 24503, 119696, 26816, 82333,
    197933, 145640, 196822, 82429, 53594, 64256, 158049, 66556, 153613, 61812, 63785, 26946,
    42014, 40906, 3268, 35625, 30412, 103890, 63807, 48070, 64367, 196943, 156013, 32278, 57635,
    197204, 193497, 71468, 27760, 116289, 211886, 186120, 210600, 64761, 71279, 211186, 67104,
    48243, 212338, 212363, 163914, 165945, 37525, 208842, 182386, 32563, 172741, 184236, 184841,
    5324, 44855, 208189, 170321, 38139, 114542, 140011, 201774, 108103, 139789, 66837, 200488,
    164457, 65486, 65488, 45751, 214243, 201899]
private theorem eq9 : m1 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -4, 3) (1, 0, 1) c9 = m9
  := by decide +kernel
private noncomputable def c10 : List Nat :=
  [13, 19378, 25142, 17151, 18717, 23513, 155, 49634, 97293, 55663, 54357, 32483, 61046, 105192,
    13701, 25531, 14928, 166359, 13660, 80680, 38985, 155383, 95659, 141198, 196625, 26046, 95668,
    29965, 19522, 5680, 61320, 59679, 71709, 22726, 47213, 22966, 20733, 61906, 36499, 119950,
    57401, 90971, 145943, 56956, 145096, 134566, 215884, 86978, 23887]
private theorem eq10 : m9 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -8, 7) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 20 m10 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat := [5498]
private theorem eq11 : m9 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (3, -8, 5) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 20 m11 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [25142, 17151, 18783, 49634, 32483, 97293, 25855, 235, 13701, 18751, 30720, 5680, 14928, 14249,
    49681, 61903, 245, 62927, 62976, 569, 614, 105192, 33535, 29928, 38985, 14500, 24299, 168978,
    31962, 47213, 63157, 26264, 40599, 17706, 13660, 71701, 59650, 150349, 131688, 145035, 73709,
    26715, 73313, 56894, 26784, 119950, 176805, 90971, 104699, 15459, 68134, 32229, 168993, 64694,
    171615, 3871, 64944, 4903, 125353, 31420, 139693, 133538, 208922, 141019, 67151, 214978,
    65590, 89905]
private theorem eq12 : m9 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -8, 5) (1, 0, 1) c12 =
  m12 := by decide +kernel
private theorem sp12 : fastSparse 18 20 m12 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c13 : List Nat :=
  [19378, 161527, 21521, 18783, 13595, 140020, 17151, 23804, 55663, 17274, 68519, 54357, 30720,
    5680, 61063, 13701, 14249, 569, 245, 62976, 105192, 31962, 150131, 19522, 61158, 14928, 33535,
    38985, 38996, 131073, 95668, 30140, 29965, 26264, 15199, 13660, 61046, 29928, 71709, 50387,
    148476, 26046, 7359, 131688, 20733, 145035, 32108, 95752, 105671, 73709, 119887, 26784,
    119950, 35526, 30266, 57399, 90971, 126154, 90706, 118133, 177374, 64694, 64944, 31420, 86978,
    220292, 126710, 66857, 29396, 214978, 129487]
private theorem eq13 : m9 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -8, 7) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 20 m13 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat := [5498]
private theorem eq14 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (1, -2, -1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 20 m14 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c15c0 : List Nat :=
  [13562, 31500, 23511, 31242, 134135, 55437, 79, 60437, 30781, 17326, 96609, 31567, 29744, 13683,
    78904, 61023, 103363, 31596, 67578, 71899, 350, 134998, 84968, 33248, 18751, 46384, 68521,
    33903, 25890, 30102, 111507, 62976, 14500, 87278, 113734, 31646, 22006, 31651, 101530, 54801,
    1132, 165792, 101269, 25759, 25780, 51141, 162868, 101413, 1216, 81632, 46578, 97653, 65977,
    19045, 97682, 19816, 33288, 61320, 18831, 31717, 60687, 52811, 181613, 72030, 614, 111558,
    111503, 46536, 31931, 33535, 97399, 19745, 6454, 137064, 90562, 6642, 22482, 135954, 120851,
    143619, 165641, 144847, 62995, 134314, 91209, 90037, 65994, 87163, 67679, 60492, 20077,
    115502, 25823, 166416, 18938, 5935, 120837, 129885, 19902, 164689, 6063, 6013, 31909, 71530,
    71507, 14225, 149005, 105208, 46450, 34552, 105286, 1706, 102022, 165215, 22830, 18964, 78834,
    141750, 102069, 102111, 105252, 101993, 126936, 191322, 170731, 80292, 96304, 145307, 1427,
    147998, 98004, 67866, 120895, 7085, 18140, 193190, 98223, 7154, 135665, 7010, 30135, 66098,
    32007, 145981, 126924, 97924, 56611, 102083, 113862, 124214, 195809, 50484, 78312, 78324,
    25320, 7479, 30011, 51652, 127325, 153894, 32954, 122875, 90108, 161857, 158406, 129869,
    66394, 36048, 90679, 30072, 101648, 30386, 203503, 102063, 158709, 40574, 190541, 137179,
    114821, 178170, 67440, 26463, 17837, 121819, 32773, 171975, 113956, 103418, 73185, 96655,
    68895, 163004, 15262, 77325, 114171, 143752, 147970, 139403, 145047, 111834, 41771, 110826,
    9190, 40736, 145933, 60620, 155615, 49881, 60518, 109289, 41794, 32661, 36181, 102295, 30063,
    148987, 155895, 3235, 32538, 64256, 166154, 102425, 139944, 105778, 110508, 19164, 87084,
    63785, 9604, 98950, 68134, 48078, 187458, 41583, 67474, 61584, 60533, 77522, 80316, 101573,
    183745, 171694, 99007, 81289, 148029, 9015, 111977, 41107, 120091, 168861, 66313, 32109,
    137481, 2010, 122163, 103991, 154275, 66424, 101808, 35526, 36172, 163024, 150628, 110677,
    99108, 64118, 87678, 92931, 121376, 14856, 69327, 97801, 111584, 8843, 98442, 104697, 68125,
    87048, 32229, 170846, 61554, 22178, 109047, 73918, 137436, 82365, 27344, 109080, 59797,
    154703, 120911, 130004, 3138, 155886, 26830, 2158, 47919, 150831, 145957, 51895, 56923,
    114266, 53639, 23681, 216570, 219796, 145372, 177375, 170598, 159094, 218314, 223052, 199117,
    82854, 210487, 137809, 120178, 149715, 199134, 216883, 210500, 71655, 218032, 42626, 177508,
    146288, 211953, 169236, 27828, 209121, 210561, 30470, 10124, 165983, 210600, 30483, 211974,
    163411, 210988, 102659, 166792, 210632, 10197, 88285, 102710, 191806, 136279, 205153, 193591,
    3871, 99681, 156198, 64944, 208567, 121031, 109561, 199296, 143874, 36634, 23158, 139444,
    57956, 55252, 171323, 190792, 57974, 165536, 106805, 180498, 209252, 90263, 155133, 148114,
    36744, 201065, 119335, 151506, 127129, 149758, 219047, 206742, 112643, 36859, 4009, 126523,
    182132, 138338, 126535, 169590, 146738, 203815, 167012, 210669, 191036, 4122, 28281, 36968,
    219887, 10756, 142550, 179623, 185189, 144588, 191563, 74249, 174525, 128841, 190578, 203202,
    33626, 126613, 88715, 160222, 160248, 124834, 210690, 210728, 127623, 210738, 178894, 168088,
    212265, 178907, 201587, 215485, 201233, 168096, 50097, 141346, 112809, 130041, 188429, 187203,
    168121, 205296, 146959, 129737, 198329, 179747, 4749, 199987, 156489, 119105, 162145, 100114,
    160421, 48593, 105016, 91180, 183014]
private theorem eq15c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -2, -1) (1, 0, 1)
  c15c0 = m15c0 := by decide +kernel
private noncomputable def c15c450 : List Nat :=
  [196559, 210429, 160511, 190184, 11615, 11628, 221820, 210447, 11666, 114466, 114484, 160533,
    118494, 206619, 185505, 153680, 152132, 212557, 146963, 190838, 220139, 223226, 194205,
    168706, 44514, 217580, 201670, 155194, 187912, 107572, 222163, 212732, 5004, 221525, 32355,
    5076, 75319, 100259, 215708, 133308, 33490, 188487, 103039, 147343, 100478, 175291, 103062,
    109914, 16644, 221056, 129172, 201682, 208922, 173089, 176931, 50737, 22279, 148290, 198403,
    156910, 68278, 184302, 152476, 144060, 65061, 140599, 84377, 113404, 120580, 190391, 65120,
    139774, 195011, 201777, 155292, 183198, 127663, 192396, 144692, 65305, 182829, 170440, 68414,
    189637, 66940, 220549, 191679, 204766, 171653, 103155, 84756, 175363, 157282, 164588, 181330,
    134037, 70572, 113637, 113658, 210905, 214697, 17019, 103251, 199655, 208494, 29660]
private theorem eq15c450 : m15c0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -2, -1) (1, 0,
  1) c15c450 = m15 := by decide +kernel
private theorem eq15 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -2, -1) (1, 0, 1)
  (c15c0 ++ c15c450) = m15 := (fastChain eq15c0 eq15c450)
private noncomputable def c16 : List Nat :=
  [38708, 17091, 25142, 21521, 17706, 33792, 19422, 60688, 101331, 49233, 38801, 23727, 13792,
    55640, 60857, 19569, 5646, 13751, 368, 130738, 17336, 154593, 13740, 46283, 183768, 54366,
    5611, 30720, 18872, 1260, 334, 62038, 59677, 67909, 34404, 31776, 29892, 49327, 46305, 23775,
    130884, 51156, 14249, 22433, 26085, 80555, 103637, 235, 207105, 34343, 25632, 33974, 104630,
    59623, 103300, 34500, 29928, 76689, 34155, 19561, 33584, 39663, 56108, 25510, 97633, 6073,
    30803, 62927, 134946, 39550, 110184, 55956, 193257, 67801, 19085, 62963, 94664, 171063, 60572,
    108860, 61237, 35727, 126990, 150052, 134340, 134790, 153250, 54077, 30881, 105193, 113765,
    32616, 61785, 128329, 131175, 1423, 15068, 158372, 859, 34709, 46465, 101253, 63173, 81485,
    56199, 143686, 111735, 131357, 63059, 56312, 85917, 94785, 111788, 182979, 120078, 68959,
    62028, 27174, 135735, 150846, 64169, 59839, 66585, 168993, 199049, 67823, 40057, 14639,
    103928, 98607, 25291, 78337, 14711, 32019, 53252, 47335, 136129, 72594, 31760, 30958, 171147,
    63221, 15188, 81305, 8470, 8488, 9538, 36000, 176844, 68932, 63951, 112273, 144747, 53405,
    64044, 119952, 8656, 30853, 2115, 98752, 170998, 99139, 69042, 149590, 54424, 14886, 134497,
    153232, 97831, 15459, 20043, 52939, 54452, 175442, 59650, 1747, 144107, 198131, 67654, 26674,
    23674, 98688, 111804, 61906, 79371, 53472, 73709, 165438, 36559, 129965, 119696, 175610,
    69263, 40760, 162178, 105536, 97237, 68602, 57239, 67894, 194292, 33319, 155870, 105793,
    190678, 215488, 137687, 145148, 57635, 181877, 159777, 99203, 193088, 3594, 165489, 219016,
    166801, 19200, 178696, 182039, 189042, 106698, 221130, 10587, 207228, 157748, 83187, 119364,
    154752, 36908, 193221, 107002, 157781, 127252, 211073, 208058, 199793, 139513, 220893, 219192,
    190137, 184856, 208748, 117121, 208762, 172619, 133015, 151862, 11353, 100074, 44148, 172666,
    110413, 208792, 164998, 163914, 210047, 162379, 186970, 205100, 11841, 208836, 162039, 100236,
    156740, 103094, 100515, 217664, 68259, 75953, 181167, 210294, 190379, 208632, 115206, 111148,
    156992, 209401, 12733, 203632, 218614, 65759, 45886, 59414, 31473, 104614]
private theorem eq16 : m15 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -4, -1) (1, 0, 1) c16
  = m16 := by decide +kernel
private noncomputable def c17 : List Nat :=
  [23503, 30719, 29706, 31065, 29727, 17943, 153181, 46096, 61868, 19481, 5783, 38837, 23644,
    13826, 66016, 62686, 25496, 33770, 130763, 70726, 108928, 121750, 50374, 121238, 90049, 55802,
    25201, 49681, 21658, 148461, 62847, 54589, 24252, 31820, 31969, 144409, 121222, 62906, 155028,
    131073, 114801, 34117, 101378, 18061, 63013, 68713, 63267, 1684, 26264, 52632, 18152, 63043,
    56755, 73901, 141963, 29820, 59841, 6149, 19769, 114028, 47193, 115599, 18083, 122253, 26595,
    159397, 150570, 141609, 47858, 35449, 207837, 53488, 53594, 98397, 157564, 174910, 68147,
    30419, 86286, 98535, 202857, 64681, 186120, 10138, 83044, 214503, 205614, 196945, 122096,
    28752, 179831, 221312, 144349, 147026, 164085, 23233, 220355]
private theorem eq17 : m16 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -8, -1) (1, 0, 1) c17
  = m17 := by decide +kernel
private theorem sp17 : fastSparse 18 20 m17 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c18 : List Nat :=
  [24149, 61768, 33662, 45986, 30719, 33737, 17943, 90049, 97359, 70726, 33917, 62686, 60476,
    153165, 153181, 161575, 104653, 24254, 34117, 124162, 130721, 61215, 121222, 50376, 97679,
    34846, 102222, 13854, 33770, 130840, 59841, 998, 76867, 95264, 19769, 19655, 101378, 97518,
    2432, 90945, 80780, 32079, 52632, 131661, 68689, 6149, 39489, 81685, 50400, 98576, 47773,
    1455, 98633, 96332, 72455, 46975, 122256, 183131, 150570, 53156, 141984, 112013, 47858, 56815,
    69188, 98831, 101904, 157564, 98535, 114396, 112595, 55274, 208733, 97153, 176719, 93670,
    201556, 58369, 189550, 179831, 211409, 23233, 59052, 113501, 70588, 108810]
private theorem eq18 : m16 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -8, -3) (1, 0, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 18 20 m18 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [134830, 61768, 32479, 25472, 29727, 18779, 13826, 55678, 97, 153165, 198862, 31626, 300, 62686,
    25460, 97359, 50376, 76867, 80632, 130763, 97679, 15528, 162162, 49714, 101308, 33737, 29820,
    49681, 6890, 108928, 101462, 121222, 55783, 998, 1187, 124987, 6783, 39489, 18083, 171937,
    129949, 35851, 3253, 13854, 130813, 39751, 103764, 61215, 18024, 114801, 62843, 597, 97706,
    35053, 153791, 34846, 7329, 101757, 147911, 85032, 63042, 137141, 131661, 114159, 61473,
    109027, 141609, 112013, 140344, 42181, 61868, 68689, 60558, 6238, 135746, 47757, 1684, 26264,
    131296, 155510, 186410, 97995, 98633, 76801, 40171, 96332, 2432, 1509, 1854, 72455, 56670,
    96817, 90945, 72772, 26665, 183129, 53156, 27110, 135689, 27468, 207836, 20781, 69247, 63652,
    98831, 157564, 101968, 184471, 3354, 159812, 109477, 217800, 3734, 206364, 156173, 114396,
    55274, 124823, 216407, 36890, 221867, 139502, 138434, 218352, 196119, 189550, 152163, 211409,
    147026, 16517, 70193, 195636, 198447, 189659]
private theorem eq19 : m16 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -8, -3) (1, 0, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 18 20 m19 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [23503, 134830, 18710, 5532, 30719, 63, 97, 18783, 29706, 55678, 17943, 153181, 25496, 33770,
    13826, 76867, 121750, 130763, 166021, 25460, 130721, 6783, 24254, 97359, 121238, 19481, 49681,
    21658, 124987, 92829, 55802, 59841, 62847, 597, 31969, 47757, 122253, 40519, 131156, 63043,
    166595, 29820, 300, 55783, 76507, 25201, 1087, 15528, 60558, 6471, 130984, 34317, 31744,
    26264, 26595, 72455, 96817, 52632, 26665, 150570, 141609, 47858, 27110, 60016, 51757, 207836,
    53489, 2847, 98831, 27308, 186120, 198266, 21276, 218352, 198336, 122096, 28752, 144349,
    75219, 16517, 28995, 198447, 220355, 29545]
private theorem eq20 : m16 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -8, -1) (1, 0, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 18 20 m20 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [61768, 25142, 97318, 33737, 71875, 19422, 38801, 49233, 25188, 55640, 61868, 5646, 101331,
    22295, 153165, 33702, 33792, 130763, 80632, 76521, 13826, 19569, 17451, 84977, 23727, 97359,
    126869, 17336, 13751, 13916, 364, 17706, 33917, 13854, 13792, 130514, 13740, 334, 34404,
    18872, 61215, 55993, 51156, 49373, 24376, 59621, 183768, 34745, 54366, 105232, 25632, 62686,
    95260, 198862, 104628, 25510, 1203, 401, 110304, 34155, 101238, 90905, 31257, 34697, 998,
    1260, 149431, 55956, 68689, 23586, 76867, 30803, 60875, 81662, 6149, 101308, 33264, 77180,
    26085, 46488, 46305, 54077, 5955, 17597, 101253, 97518, 50967, 130840, 34709, 97633, 130813,
    34527, 97679, 62958, 108928, 25620, 114801, 111440, 149165, 46359, 39489, 19085, 102222,
    134340, 207105, 34343, 18024, 129917, 33577, 115513, 113765, 6539, 47757, 56980, 111696,
    35064, 2431, 35796, 113903, 54648, 6077, 50376, 46465, 62927, 1055, 95264, 39248, 97443,
    55845, 101673, 114053, 171937, 1684, 81685, 98607, 96332, 2432, 101757, 90945, 80780, 85032,
    137141, 36355, 114159, 76506, 39683, 76848, 34570, 150052, 153250, 59633, 104653, 199053,
    135746, 61785, 66013, 39988, 98576, 186410, 97995, 34846, 1747, 78337, 86194, 32019, 147911,
    72455, 56670, 136129, 98104, 72594, 32079, 31760, 20594, 171147, 85917, 94785, 35911, 53156,
    63930, 69188, 20781, 98720, 126059, 53405, 105973, 64044, 119696, 69247, 42181, 80806, 150846,
    95344, 97237, 103351, 101945, 115841, 68165, 96931, 23539, 134946, 50473, 40366, 97706,
    179465, 98633, 104759, 193407, 177280, 131156, 26339, 103791, 1509, 166721, 102144, 98688,
    183129, 70956, 53464, 111804, 81305, 109027, 70968, 141984, 112013, 8470, 73683, 9111, 61910,
    79371, 2561, 53474, 73709, 146002, 68959, 9213, 35501, 149918, 119952, 8656, 164884, 175610,
    64111, 98752, 162178, 105536, 170998, 99139, 3253, 50499, 149590, 19016, 49929, 101904, 98345,
    98364, 87825, 157564, 134484, 134497, 98419, 98897, 97831, 101968, 77472, 22076, 41590, 77496,
    86286, 168993, 190678, 215625, 198042, 163219, 145148, 213815, 158984, 9847, 159812, 99203,
    165489, 64771, 158594, 99507, 156173, 114396, 221130, 112595, 55274, 124823, 216407, 114426,
    208733, 95039, 43469, 119364, 36890, 28172, 221867, 169562, 193221, 107002, 93670, 176750,
    127144, 186874, 211073, 139502, 208058, 199793, 213938, 132847, 206657, 220893, 107093,
    185402, 100052, 100074, 104265, 208792, 114458, 115392, 189550, 211366, 186970, 196197, 50189,
    211409, 162039, 152206, 205864, 208863, 173021, 212573, 103094, 59052, 190379, 65078, 195636,
    38297, 113501, 208632, 115206, 70317, 113529, 12767, 108249, 178075, 89841, 101051, 31473,
    168324, 108764, 104614]
private theorem eq21 : m15 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -4, -3) (1, 0, 1) c21
  = m21 := by decide +kernel
private noncomputable def c22 : List Nat :=
  [24149, 33662, 45986, 17091, 130884, 130721, 33974, 154593, 23775, 6349, 60476, 5611, 31468,
    49327, 124162, 46654, 121222, 61150, 161575, 31776, 30835, 103300, 78154, 22433, 25854, 70726,
    15528, 101378, 6205, 14639, 47773, 1455, 46975, 35233, 112212, 57313, 68932, 73313, 14939,
    29892, 60556, 56199, 143686, 87393, 53252, 47335, 120932, 63221, 122256, 182979, 120078,
    56815, 67076, 97011, 115796, 176844, 153289, 59839, 64318, 15459, 23112, 207228, 211060,
    97153, 115368, 201556, 37072, 212075, 113034, 162379, 212596, 58531, 194785, 208836, 23233,
    12569, 209401, 25051, 100965, 70588]
private theorem eq22 : m21 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -8, -5) (1, 0, 1) c22
  = m22 := by decide +kernel
private theorem sp22 : fastSparse 18 20 m22 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c23 : List Nat :=
  [24149, 33648, 45996, 19374, 17140, 76483, 38819, 21938, 17091, 38761, 55699, 130884, 110157,
    162162, 33974, 130721, 31468, 81170, 161575, 46654, 6367, 25854, 23573, 46419, 72324, 111546,
    103300, 187358, 70726, 15528, 6663, 130984, 98572, 1455, 175469, 46975, 81960, 140344, 57313,
    23021, 14939, 67782, 155394, 60556, 30835, 6205, 53252, 120932, 26410, 32926, 47388, 41725,
    27102, 97011, 165386, 176844, 154568, 112271, 97817, 47619, 64318, 23112, 174220, 57991,
    211060, 115368, 100025, 169908, 113034, 212596, 139610, 12569, 178038, 59200, 100965]
private theorem eq23 : m21 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -8, -7) (1, 0, 1) c23
  = m23 := by decide +kernel
private theorem sp23 : fastSparse 18 20 m23 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c24 : List Nat :=
  [33648, 45986, 32685, 17140, 19374, 32479, 21938, 38819, 97311, 136484, 368, 81170, 55676,
    141655, 154593, 162162, 110157, 91585, 171862, 25854, 33584, 166020, 31626, 161575, 119508,
    14939, 62424, 7979, 140344, 130721, 60688, 810, 78154, 963, 39021, 56002, 25248, 30835, 94678,
    94664, 98572, 63042, 35233, 57313, 23021, 17385, 47176, 15528, 6890, 207642, 72324, 773,
    118159, 101562, 1455, 26357, 175469, 31858, 26665, 26674, 15162, 41725, 91750, 97011, 165386,
    115796, 192099, 64318, 69495, 210919, 116499, 106668, 223247, 174220, 28156, 196119, 122416,
    187130, 201628, 113034, 212596, 194785, 139610, 182746, 76016, 59200, 209401, 139804, 100965,
    70588, 52440]
private theorem eq24 : m21 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -8, -7) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 20 m24 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [17140, 19374, 25472, 32479, 136484, 17091, 21521, 368, 29727, 60857, 81170, 55678, 130884,
    141655, 154593, 55783, 33584, 162162, 33974, 5611, 72118, 91585, 60476, 29820, 136958, 15528,
    61150, 31626, 161575, 23775, 235, 60688, 39751, 963, 6890, 119508, 6367, 97962, 19561, 34500,
    14249, 59677, 110184, 124987, 94664, 101462, 14771, 35233, 67961, 140344, 145442, 68934,
    135735, 2115, 67909, 67782, 6783, 72324, 101562, 56199, 1727, 76801, 40171, 53252, 26357,
    31858, 26665, 63221, 63042, 26674, 41725, 120078, 27110, 8486, 3103, 176844, 157532, 40769,
    103890, 2979, 3354, 42609, 166801, 210919, 116499, 207228, 132729, 11353, 196119, 164052,
    70193, 182746, 76016, 209401, 139804, 184392, 52440]
private theorem eq25 : m21 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -8, -5) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 20 m25 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [32, 134830, 136484, 17140, 25142, 19374, 33792, 33737, 25472, 33691, 126869, 198, 121, 55676,
    38781, 60857, 368, 49233, 313, 154593, 5631, 153714, 18779, 141669, 13854, 5646, 101331,
    80632, 13916, 25460, 97359, 13751, 183768, 29820, 31626, 23727, 136958, 25632, 218, 13740,
    1260, 162162, 62686, 119508, 198862, 235, 34500, 60875, 6890, 139262, 23775, 55783, 77180,
    6388, 101253, 56002, 122782, 39489, 810, 33264, 39751, 1191, 59677, 33584, 76506, 18872, 998,
    6073, 30803, 963, 49373, 124987, 22295, 880, 46305, 15528, 72118, 94664, 193261, 6539, 130813,
    76867, 61215, 17986, 1203, 6783, 149165, 597, 105193, 72324, 773, 101673, 77209, 98607,
    113903, 61473, 135735, 924, 130840, 97647, 62424, 1085, 68689, 1114, 207105, 188878, 35053,
    39988, 186410, 2431, 86763, 165164, 2432, 101757, 14732, 147911, 72455, 56670, 96817, 90945,
    32079, 26665, 14788, 63042, 72823, 183129, 114159, 130599, 53156, 41725, 109027, 140344, 8486,
    23021, 145442, 165386, 2115, 99134, 859, 61298, 34404, 34570, 67790, 47176, 153250, 1055,
    7194, 135746, 114053, 61785, 2374, 131175, 76787, 1727, 155510, 98623, 34846, 96332, 1747,
    162495, 90510, 97718, 1509, 1854, 26357, 98104, 80780, 72594, 14771, 31858, 22778, 32917,
    85048, 68821, 98688, 35233, 72678, 147845, 70968, 120078, 112013, 115932, 27110, 2539, 135689,
    73709, 3103, 66337, 68934, 91374, 2649, 2668, 35493, 53405, 42149, 149918, 158193, 36555,
    161217, 18233, 157532, 40769, 97237, 155904, 27552, 3354, 159766, 116197, 151135, 88092,
    42609, 3594, 163364, 42792, 109477, 151220, 55274, 124823, 216407, 95037, 199977, 28156,
    43518, 221867, 176712, 211073, 139502, 208058, 199793, 132847, 88770, 141297, 187245, 196119,
    122416, 187130, 203599, 175884, 24878, 185546, 205864, 33117, 16517, 70193, 193885, 76016,
    115206, 121126, 111134, 198447, 209401, 12733, 139804, 178075, 206453, 170475, 76249]
private theorem eq26 : m15 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -4, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private noncomputable def c27 : List Nat :=
  [38708, 21521, 22308, 21938, 97, 19422, 19569, 25188, 61868, 55640, 25663, 111440, 131661,
    29727, 67909, 24376, 110184, 62843, 113765, 39937, 59892, 34810, 85917, 141609, 181730, 68968,
    98752, 106021, 38801, 33917, 25510, 54648, 6046, 23539, 54366, 94678, 131296, 153791, 86194,
    137094, 105480, 137141, 63846, 35911, 67961, 8470, 9111, 146002, 64044, 175610, 71004, 170998,
    184471, 145148, 159812, 221130, 190563, 211366, 11963, 65078, 52289, 195636, 208632]
private theorem eq27 : m26 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -8, -5) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 20 m27 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [25161, 22308, 21938, 18681, 19422, 19569, 25188, 97311, 61868, 141522, 110157, 33702, 97318,
    105232, 19447, 31257, 149431, 166020, 124700, 54648, 25854, 39021, 14182, 55956, 110336,
    25510, 1180, 5955, 111440, 85917, 8470, 57313, 68968, 5795, 33917, 17451, 67909, 96931, 23539,
    23586, 54366, 24376, 62958, 59633, 25705, 94678, 174068, 166519, 86194, 31373, 136129, 175469,
    105480, 24307, 137141, 15162, 146002, 98752, 163219, 159812, 191001, 179554, 221130, 174220,
    112690, 74956, 211366, 212596, 59054, 65078, 195636]
private theorem eq28 : m26 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -8, -7) (1, 0, 1) c28
  = m28 := by decide +kernel
private theorem sp28 : fastSparse 18 20 m28 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c29 : List Nat :=
  [25161, 38708, 21521, 22308, 21938, 97, 18681, 103300, 25188, 133, 97311, 46119, 141522, 61868,
    110157, 33917, 5776, 25663, 166020, 19447, 31257, 25854, 14182, 111440, 110336, 1180, 55956,
    1466, 1766, 7929, 181730, 57313, 98752, 5795, 25506, 67909, 96931, 23586, 54366, 24376, 25705,
    14639, 131296, 59892, 166519, 31373, 136129, 105480, 24307, 105857, 146002, 68968, 98716,
    41838, 8724, 184471, 216612, 179554, 221130, 174220, 112690, 4570, 85321, 74956, 11963, 65078,
    195636]
private theorem eq29 : m26 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -8, -7) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 20 m29 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [38708, 21521, 22308, 50904, 97, 103300, 46119, 133, 141522, 5776, 63, 25663, 85096, 19447,
    1180, 38801, 751, 59892, 7929, 30720, 67909, 14182, 135253, 1466, 1766, 40712, 141609, 181730,
    23040, 89, 29727, 5795, 25506, 822, 14249, 25705, 162893, 150174, 1673, 54635, 26140, 14639,
    131296, 166519, 1488, 63846, 47841, 67961, 111998, 57099, 64044, 71004, 191444, 216612, 88471,
    112690, 190563, 4570, 74956, 211366, 11963, 52289, 220355]
private theorem eq30 : m26 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -8, -5) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 20 m30 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [32, 134830, 63, 38708, 5532, 25142, 21521, 126869, 121, 55419, 55678, 60857, 97, 368, 154593,
    313, 25460, 18779, 126837, 13751, 29820, 103300, 97359, 300, 25510, 25663, 55640, 50904,
    34500, 49681, 13740, 30803, 6890, 139262, 569, 67909, 60558, 23775, 55783, 33264, 6073, 14249,
    134946, 6783, 105193, 39751, 103764, 30742, 6238, 597, 34317, 18872, 31776, 76867, 880, 59677,
    33584, 62847, 124987, 127922, 62963, 193257, 30720, 130840, 1260, 94664, 101308, 751, 859,
    130813, 1187, 62927, 153250, 17986, 15528, 110184, 39937, 54635, 35053, 19085, 98607, 1830,
    137094, 47841, 61473, 66380, 2649, 76507, 924, 97647, 7194, 40440, 2374, 18083, 26264, 86190,
    56199, 143686, 14639, 26180, 54737, 40519, 131156, 1488, 92829, 198131, 147911, 56670, 129949,
    26665, 14788, 35851, 63042, 63846, 40712, 131661, 122925, 67961, 109027, 141609, 9100, 207836,
    68932, 2668, 27174, 212991, 30853, 164884, 2115, 157532, 6046, 61298, 46465, 177244, 63157,
    131175, 131296, 111735, 155510, 129550, 34846, 7329, 96332, 78337, 97718, 144107, 32019, 1854,
    26357, 72455, 94781, 18988, 72772, 30958, 29989, 63221, 32496, 121538, 23674, 111804, 8470,
    47858, 27110, 79363, 8488, 3103, 145442, 27468, 144747, 53489, 135735, 64044, 129965, 67298,
    63652, 71004, 198046, 174431, 106159, 145148, 27560, 3354, 159766, 99203, 3501, 3594, 163364,
    183894, 109479, 3734, 114396, 50023, 186785, 124823, 55293, 149729, 209930, 188343, 116682,
    88471, 36814, 78534, 36890, 154752, 208058, 144568, 93729, 16340, 190563, 43706, 132847,
    88770, 187245, 21276, 218352, 21324, 162379, 208812, 211366, 175884, 5104, 11963, 16517,
    70193, 181167, 52289, 208632, 115206, 191844, 206864, 152542, 198447, 220355, 65288, 208648,
    209401, 203632, 221328, 189659]
private theorem eq31 : m15 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -4, -1) (1, 0, 1) c31
  = m31 := by decide +kernel
private noncomputable def c32 : List Nat :=
  [18710, 33737, 17091, 33792, 17423, 130738, 19422, 101331, 5776, 39321, 23727, 14327, 166021,
    162893, 55802, 39550, 25632, 26003, 38801, 18862, 95271, 80498, 110337, 85917, 5646, 14928,
    1087, 153585, 136573, 21658, 25722, 6471, 94647, 150174, 62889, 192183, 103928, 47763, 169019,
    158372, 2179, 96833, 25201, 113765, 63013, 92632, 26595, 111788, 182989, 81305, 161171, 60016,
    73709, 51757, 82530, 69249, 2847, 64137, 40769, 170998, 169201, 106169, 57635, 186120, 216407,
    207228, 157748, 185131, 109617, 4348, 4570, 139552, 120386, 198336, 182320, 122096, 28752,
    28854, 217664, 181210]
private theorem eq32 : m31 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -8, -1) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 20 m32 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [136484, 33737, 33792, 101331, 19422, 23727, 153714, 31626, 80632, 183768, 130738, 62686, 13826,
    39489, 22295, 998, 25632, 5646, 38801, 218, 34709, 62424, 94647, 77209, 134340, 963, 46305,
    773, 94745, 34810, 186410, 2432, 101757, 14732, 72737, 85032, 171147, 85917, 53156, 41725,
    112013, 158372, 39683, 54648, 149165, 101253, 113765, 87393, 165164, 53252, 90945, 31760,
    105480, 98688, 183129, 94785, 114159, 161171, 135689, 73709, 42149, 36555, 175610, 98752,
    142027, 162178, 40769, 97237, 170998, 155904, 137687, 106169, 57635, 42609, 55274, 216407,
    207228, 83187, 139485, 219477, 199977, 185131, 193221, 107002, 139502, 199793, 196119, 33117,
    217664, 217693, 12733, 139804, 206453, 76249]
private theorem eq33 : m31 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -8, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private theorem sp33 : fastSparse 18 20 m33 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c34 : List Nat :=
  [136484, 17140, 18710, 22308, 141522, 33792, 33737, 17423, 46119, 101331, 153714, 31626, 183768,
    5776, 14327, 80632, 822, 25722, 25632, 5646, 218, 70926, 998, 62424, 25705, 162893, 85096,
    39489, 89, 261, 1087, 188878, 94647, 773, 1466, 2432, 1766, 7929, 2522, 23727, 18862, 134340,
    67790, 1302, 101253, 150174, 191924, 192183, 162495, 1509, 101757, 14732, 169019, 53275,
    31858, 15114, 183129, 114159, 135689, 57099, 82530, 36555, 124797, 40769, 97237, 42792, 55274,
    219477, 112690, 139502, 160131, 4570, 196119, 33117, 206453, 76249]
private theorem eq34 : m31 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -8, -3) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 20 m34 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [18710, 22308, 65878, 33737, 46119, 153714, 13701, 5776, 133, 118973, 80632, 31262, 14327,
    13866, 34046, 17423, 19607, 50834, 55802, 162893, 77209, 70926, 14950, 95271, 39550, 25722,
    39152, 108902, 31983, 62889, 171937, 8240, 218, 261, 14928, 1087, 67790, 136573, 6471, 94647,
    150174, 103928, 1466, 2432, 26595, 2522, 158372, 54648, 31342, 18862, 96833, 25201, 25855,
    963, 1302, 80498, 85096, 6198, 26240, 191924, 63013, 192183, 1766, 169019, 53275, 32917,
    15114, 87451, 22954, 161171, 9116, 57099, 82530, 8579, 2741, 169201, 69672, 3470, 219477,
    156314, 109617, 136459, 4570, 168693, 182320, 207923, 122096, 28854, 194135, 171497, 76249]
private theorem eq35 : m31 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -8, -1) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 20 m35 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c36c0 : List Nat :=
  [23503, 17091, 30719, 31500, 30720, 18779, 13873, 50339, 55640, 25496, 29706, 17326, 154593,
    46190, 368, 52482, 245, 281, 31676, 18751, 46392, 62777, 29820, 84968, 14928, 859, 25201,
    46450, 31931, 1087, 34500, 14249, 103764, 30803, 29928, 62976, 34600, 49681, 14500, 131073,
    6444, 62847, 165633, 166021, 122791, 6247, 111434, 54589, 120816, 30764, 55802, 21658, 80555,
    17483, 31969, 62793, 110184, 129885, 62889, 31744, 62825, 62559, 193257, 113817, 18936, 5935,
    62906, 62959, 31646, 25794, 136919, 110337, 34317, 39532, 49327, 130829, 23644, 32618, 46465,
    6471, 6683, 17643, 31776, 1281, 31820, 31950, 31909, 33535, 17736, 63157, 26264, 63173, 15569,
    96817, 166725, 102144, 1552, 135319, 30958, 63043, 15156, 62927, 60687, 56556, 105252, 63013,
    92632, 59650, 40057, 2374, 18083, 90928, 14711, 148673, 26595, 103948, 121640, 137179, 150516,
    119585, 63210, 18152, 63221, 63059, 35233, 104573, 40046, 122253, 168884, 195811, 56491,
    119640, 159397, 178170, 18988, 17841, 31881, 26674, 145624, 72676, 67771, 62995, 131175,
    63331, 97220, 32080, 17837, 109245, 63446, 47858, 22983, 51757, 159010, 3164, 69249, 30063,
    98754, 109314, 63676, 9312, 64137, 63692, 14822, 121376, 32207, 32538, 114765, 64169, 59839,
    63807, 24057, 106036, 63846, 109080, 40712, 182989, 120062, 161171, 18167, 27103, 8488, 69179,
    60016, 73709, 3103, 145442, 27468, 73313, 140097, 62028, 140114, 112273, 36494, 63952, 120897,
    30196, 71847, 3148, 41236, 26770, 26784, 64044, 35526, 63631, 148764, 9262, 20874, 71757,
    119696, 30853, 2139, 26816, 63648, 64118, 63708, 82429, 14856, 64176, 64192, 27253, 101888,
    64256, 166152, 64272, 98397, 136616, 64300, 166595, 104699, 63732, 98920, 27308, 63769, 57239,
    32551, 63785, 77486, 64323, 15459, 36232, 20043, 32231, 48070, 67474, 73624, 30419, 30438,
    8219, 24079, 70972, 71605, 8470, 112023, 158372, 68932, 23040, 119894, 41809, 41829, 36500,
    64058, 87576, 19141, 36181, 118903, 129965, 30318, 64149, 18280, 102440, 101644, 115316,
    41583, 60172, 105793, 32271, 169142, 188957, 202298, 111284, 64367, 198119, 9742, 200971,
    196754, 170598, 95902, 196943, 188973, 64464, 64495, 166753, 123096, 211169, 64628, 223120,
    99203, 64668, 64681, 218847, 64694, 116263, 198900, 88184, 186120, 30483, 219016, 209167,
    32288, 10138, 217847, 221752, 64837, 43057, 194477, 55195, 43118, 194523, 198266, 99661,
    116504, 48356, 33027, 208015, 189042, 64944, 194545, 64981, 120364, 197465, 187130, 121084,
    198336, 152043, 168693, 182320, 160533, 209353, 207923, 208812, 142913, 205100, 122096,
    170662, 211384, 146987, 4903, 222981, 221312, 211403, 11841, 75195, 208842, 201670, 4988,
    11886, 167432, 143000, 125353, 222163, 207600, 121930, 32339, 215199, 176648, 190248, 28854,
    75319, 31420, 220240, 23202, 221682, 205055, 218890, 138780, 157959, 123795, 134684, 133449,
    211426, 184258, 28949, 12142, 188548, 118571, 5314, 100437, 103039, 12202, 211474, 133538,
    114505, 211490, 208922, 152378, 50737, 100574, 211505, 22279, 215376, 145359, 217921, 138858,
    143214, 140938, 100766, 143242, 129291, 152458, 78692, 208979, 214568, 75953, 181167, 206685,
    65100, 65120, 121974, 123986, 139789, 65216, 208632, 114607, 206864, 65279, 199790, 127663,
    208648, 143330, 138989, 65322, 21475, 65343, 65359, 12785, 65375, 65385, 193982, 65423,
    147575, 65452, 31020, 196379, 29366, 16831, 65488, 214978, 65545, 65557, 65580]
private theorem eq36c0 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -2, 1) (1, 0, 1)
  c36c0 = m36c0 := by decide +kernel
private noncomputable def c36c450 : List Nat :=
  [197101, 65590, 218614, 65637, 211581, 67170, 198737, 13122, 216180, 16901, 59358, 157298,
    45737, 29545, 65759, 65770, 21514, 65817, 65833, 76382, 208286, 211620, 67537, 171841, 188075,
    29660, 199039, 29683, 186391, 181006]
private theorem eq36c450 : m36c0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -2, 1) (1, 0,
  1) c36c450 = m36 := by decide +kernel
private theorem eq36 : m0 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -2, 1) (1, 0, 1)
  (c36c0 ++ c36c450) = m36 := (fastChain eq36c0 eq36c450)
private noncomputable def c37 : List Nat :=
  [134830, 5532, 17151, 49172, 33666, 60424, 140020, 17943, 5611, 25413, 38801, 59536, 97, 23804,
    153181, 31319, 19522, 121238, 61063, 25473, 103363, 121750, 59601, 50834, 21543, 334, 31269,
    65878, 524, 30777, 38837, 62036, 34435, 97399, 13792, 90049, 19550, 148461, 31962, 23744,
    53293, 60496, 31348, 5840, 66016, 569, 111423, 34570, 1071, 79165, 119539, 113761, 120851,
    19481, 25855, 24252, 97437, 144429, 46677, 67793, 114120, 70787, 22561, 78145, 97563, 52846,
    71560, 95271, 90037, 70940, 59708, 66102, 198131, 103791, 7412, 119182, 72839, 47163, 33290,
    51191, 61150, 60556, 71821, 23628, 47213, 54635, 7359, 119658, 81252, 94781, 177217, 63352,
    67243, 66147, 47067, 71629, 66218, 35449, 66357, 66422, 186724, 99086, 71774, 104818, 69042,
    153613, 49659, 149949, 31987, 96781, 63113, 98068, 92829, 92411, 148004, 66176, 9511, 122275,
    150570, 150397, 87634, 22966, 131688, 9085, 145035, 35959, 60742, 27379, 2531, 66317, 57078,
    67987, 66330, 41138, 143767, 8557, 85137, 51426, 119950, 30266, 82333, 42203, 32965, 51852,
    69292, 8130, 3250, 54426, 56938, 115739, 66556, 61812, 219796, 123049, 120175, 135399, 189855,
    27689, 192437, 172075, 10001, 125424, 198763, 149184, 151265, 117201, 37448, 123656, 222049,
    58615, 179853, 32563, 184207, 109821, 165013, 5186, 139676, 216869, 187068, 44855, 89585,
    170321, 70250, 52731, 141019, 140011, 68316, 66837, 126710, 200488, 66857, 164457, 129492,
    210905]
private theorem eq37 : m36 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -4, 3) (1, 0, 1) c37
  = m37 := by decide +kernel
private noncomputable def c38 : List Nat :=
  [13595, 21521, 17155, 19378, 49164, 17274, 61863, 18804, 153165, 92209, 13660, 5680, 144161,
    19561, 119514, 50275, 46267, 31520, 19830, 34680, 136999, 54092, 54111, 78, 17374, 134254,
    34339, 54209, 46417, 13701, 59841, 46538, 154529, 14108, 20005, 76913, 50587, 67029, 34912,
    26436, 62437, 15699, 32108, 119887, 66464, 57399, 106014, 135198, 69308, 67353, 152185,
    154086, 143044, 121119, 182401, 172741, 108103, 152658, 45751]
private theorem eq38 : m37 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -8, 7) (1, 0, 1) c38
  = m38 := by decide +kernel
private theorem sp38 : fastSparse 18 20 m38 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c39 : List Nat :=
  [13595, 17155, 49164, 17274, 153165, 19561, 19422, 5680, 25510, 68612, 136999, 46267, 61023,
    23743, 34339, 62963, 67434, 34912, 17374, 56040, 53242, 35213, 79371, 59841, 46538, 154529,
    46415, 165140, 7161, 32005, 76913, 86007, 52632, 62437, 68895, 27414, 162134, 66464, 183839,
    57399, 67321, 41931, 137530, 67353, 217225, 155088, 67104, 149763, 121119, 172741, 18537,
    220292, 108103, 140241, 100850, 31433, 29396, 65625, 70499, 149255]
private theorem eq39 : m37 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -8, 5) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 20 m39 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [63, 18710, 23511, 25460, 17274, 13562, 61863, 46153, 17423, 134998, 31520, 25510, 23775, 19561,
    68612, 19786, 55678, 124987, 49454, 54111, 31342, 18862, 67434, 53242, 80226, 2561, 82530,
    71899, 134254, 25898, 97585, 105208, 33584, 46415, 87207, 32005, 32055, 79371, 147970, 119887,
    121355, 162134, 110677, 57399, 27221, 2847, 47099, 8831, 218314, 57648, 21276, 190838, 121119,
    96498, 18537, 31433, 29396]
private theorem eq40 : m37 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -8, 5) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 20 m40 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [63, 13595, 21521, 23513, 19378, 61863, 17274, 13562, 17423, 23743, 18804, 50275, 119508, 25510,
    55678, 17374, 31520, 71963, 54209, 136999, 131120, 54111, 78, 33844, 301, 144161, 18854,
    19786, 23654, 25320, 105671, 71899, 134254, 31342, 97585, 108875, 39834, 32005, 32055, 67029,
    26436, 24461, 79371, 119910, 121355, 9237, 57399, 27221, 106014, 2847, 218308, 193497, 67104,
    21276, 21358, 149763, 152185, 143044, 121119, 96498, 183196, 125252, 173432]
private theorem eq41 : m37 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -8, 7) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 20 m41 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [49172, 5532, 60424, 134135, 23511, 5611, 33770, 60437, 17943, 19422, 31567, 103300, 38801,
    46153, 103363, 61023, 153181, 59601, 13751, 67578, 145729, 121238, 46096, 121750, 38837,
    19561, 154957, 29886, 13792, 76507, 59841, 66016, 39550, 33974, 39321, 68612, 24252, 195223,
    134314, 32624, 22433, 148461, 23775, 34570, 96833, 23991, 53293, 65977, 19481, 25510, 1260,
    46415, 67616, 134998, 105208, 5840, 137064, 614, 53242, 23628, 49454, 26240, 25320, 122875,
    23744, 62038, 33584, 181613, 62963, 67434, 120851, 171063, 59708, 103791, 145011, 52632,
    67654, 51191, 31717, 67679, 165140, 113765, 90037, 101378, 67701, 50484, 98068, 198131, 81252,
    86007, 35213, 52939, 67909, 25890, 46538, 87163, 33288, 61150, 149949, 67801, 175442, 96781,
    63113, 67724, 32005, 20011, 190541, 92411, 124225, 66131, 63354, 67243, 79371, 67987, 36000,
    183839, 99086, 149590, 31893, 153613, 35625, 68147, 155730, 27344, 168993, 78145, 47163,
    30102, 54801, 97653, 67823, 40574, 150570, 68895, 111804, 150397, 9085, 47067, 1872, 121320,
    35449, 41771, 66394, 49881, 60518, 144747, 135735, 131773, 32144, 110677, 57399, 27221,
    176805, 175610, 71774, 69042, 69327, 54426, 155850, 19164, 30386, 98950, 68134, 71084, 49621,
    64409, 110693, 210320, 146150, 218314, 215641, 42446, 68201, 135399, 57635, 57648, 3501,
    10001, 149184, 151265, 10336, 83112, 193591, 182039, 3871, 163914, 190838, 220139, 179831,
    144349, 187912, 147026, 172809, 156740, 120532, 188487, 37891, 18537, 23235, 215367, 195781,
    104350, 191601, 205944, 134703, 136542, 181327, 66755, 141019, 68316, 183198, 68377, 133853,
    70528, 59414, 199655, 214188]
private theorem eq42 : m36 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -4, 1) (1, 0, 1) c42
  = m42 := by decide +kernel
private noncomputable def c43 : List Nat :=
  [134830, 17155, 25142, 17151, 33666, 49164, 25473, 23743, 97293, 31319, 46267, 21543, 90049,
    68521, 34435, 119539, 23804, 144429, 25413, 65878, 31269, 25855, 50934, 569, 97437, 153165,
    30781, 22561, 97563, 34343, 154529, 46677, 40599, 7412, 72839, 66147, 111814, 66216, 29871,
    56040, 46305, 70824, 164823, 7359, 67444, 122275, 27379, 57078, 66357, 112054, 8557, 186724,
    57369, 67321, 110508, 68602, 61812, 165013, 44855, 140011, 126710, 140241, 65625]
private theorem eq43 : m42 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -8, 3) (1, 0, 1) c43
  = m43 := by decide +kernel
private theorem sp43 : fastSparse 18 20 m43 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c44 : List Nat :=
  [18710, 13562, 49164, 33666, 25142, 79, 97293, 78904, 46267, 49233, 50304, 5646, 31596, 30881,
    33792, 67587, 1132, 96609, 29744, 76514, 1203, 65878, 90049, 6063, 149005, 155028, 25823,
    60572, 30781, 111507, 121767, 141707, 68521, 5783, 68666, 80276, 62409, 97563, 59677, 134946,
    99007, 141963, 61320, 29892, 56040, 34117, 1684, 32019, 72594, 141609, 101808, 150846, 26085,
    60558, 144409, 111489, 15543, 115599, 144107, 67440, 22778, 56291, 122275, 56815, 9538, 8557,
    73397, 67321, 47093, 97801, 14908, 110508, 104727, 187458, 102526, 77522, 211186, 178696,
    146963, 140599, 140241, 214953, 23412, 198521]
private theorem eq44 : m42 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-1, -8, 1) (1, 0, 1) c44
  = m44 := by decide +kernel
private theorem sp44 : fastSparse 18 20 m44 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c45 : List Nat :=
  [134830, 63, 18710, 21521, 38708, 13562, 79, 17423, 55678, 25460, 96609, 97, 97359, 78904,
    101269, 30781, 61063, 1132, 29744, 111507, 144847, 124987, 569, 25823, 134946, 162893, 105286,
    33792, 50834, 31596, 18862, 59677, 6454, 101993, 92829, 141609, 82530, 101808, 102324, 17706,
    33903, 33248, 68521, 61298, 130813, 1187, 95271, 60558, 32019, 67440, 148004, 153894, 56291,
    66298, 66380, 27174, 66422, 2847, 97801, 73853, 199117, 21276, 146963, 212732, 28995, 79821]
private theorem eq45 : m42 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -8, 1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 20 m45 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [134830, 63, 18710, 21521, 38708, 17151, 33666, 31319, 13562, 21543, 25460, 96609, 61863, 97359,
    25413, 61063, 17423, 60496, 23804, 97, 55678, 50834, 111423, 25823, 97437, 30781, 25855,
    124987, 569, 31962, 31269, 18862, 59677, 144429, 46677, 174756, 82530, 2847, 3250, 134254,
    61298, 52846, 95271, 60558, 6454, 32019, 92829, 67444, 122275, 57078, 143767, 66380, 73755,
    66422, 162134, 199117, 21276, 146963]
private theorem eq46 : m42 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -8, 3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 20 m46 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [134830, 5532, 134135, 23511, 63, 13562, 21521, 18710, 38708, 25413, 17423, 55678, 103300,
    25460, 97, 46153, 31262, 97359, 31567, 134998, 22561, 31596, 96609, 1216, 162893, 30781,
    13751, 76507, 25780, 96833, 6073, 23775, 71899, 61063, 136573, 569, 25823, 108902, 33248,
    111507, 30742, 50834, 25510, 78145, 124987, 79165, 80226, 67616, 30102, 70926, 1132, 120851,
    171059, 130984, 19816, 61298, 33584, 153250, 60558, 94647, 603, 90037, 49454, 6198, 72733,
    313, 67909, 33264, 18862, 87163, 25855, 59677, 6013, 137064, 751, 131120, 26240, 101993,
    39937, 96807, 32019, 36418, 14225, 25898, 130813, 105208, 1302, 95271, 25976, 65977, 19045,
    54635, 47757, 80316, 72692, 1830, 72455, 32055, 120895, 32773, 121538, 81289, 122702, 47067,
    66380, 49881, 27174, 82333, 2847, 137530, 102324, 23744, 1180, 54801, 1260, 1187, 31717,
    14950, 6454, 94664, 26003, 175442, 32005, 1488, 92829, 32032, 198131, 56647, 67444, 148004,
    23674, 15681, 66298, 27110, 82530, 2649, 66394, 103991, 144747, 130004, 66422, 162134, 176805,
    51447, 31126, 9359, 90203, 90679, 30072, 73853, 121416, 101648, 219796, 96407, 21038, 169201,
    27552, 127238, 218314, 126256, 170861, 199117, 57635, 57648, 189855, 218032, 3501, 27814,
    207457, 151265, 27897, 21276, 221820, 21324, 146963, 190838, 179808, 133163, 144349, 11891,
    179853, 188487, 28995, 170164, 79821, 141019, 170921, 155292, 220355, 210403, 125235, 147651,
    189657, 191679, 183283, 174355, 213162]
private theorem eq47 : m36 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -4, 1) (1, 0, 1) c47
  = m47 := by decide +kernel
private noncomputable def c48 : List Nat :=
  [17151, 60424, 140020, 33666, 23804, 49172, 153181, 121238, 21543, 60496, 103363, 5650, 61863,
    31319, 31520, 25520, 53293, 121750, 67578, 334, 5840, 67434, 34940, 111423, 144429, 113761,
    19786, 31962, 79314, 67654, 54426, 153613, 31269, 31342, 47163, 97585, 125762, 94781, 2539,
    174854, 79371, 99086, 149184, 163914, 163977, 164213, 170321, 189337, 122580]
private theorem eq48 : m47 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -8, 3) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 20 m48 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [60437, 121238, 25142, 61863, 19422, 33792, 31065, 5776, 53293, 103363, 101269, 38801, 122147,
    68521, 55783, 39321, 131156, 121750, 67578, 46283, 67701, 105286, 79314, 120091, 170998,
    149590, 61023, 300, 33903, 31342, 76867, 880, 17986, 15528, 6404, 113765, 111503, 103791,
    56670, 67654, 26665, 68895, 41107, 56755, 2539, 79371, 60518, 134497, 68602, 11628, 11666,
    163914, 28752, 212732, 164213, 190391, 198447, 133853]
private theorem eq49 : m47 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -8, 1) (1, 0, 1) c49
  = m49 := by decide +kernel
private theorem sp49 : fastSparse 18 20 m49 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c50 : List Nat :=
  [32, 13568, 18681, 25142, 140020, 89, 60437, 103363, 13673, 13683, 61863, 19607, 55783, 6404,
    212991, 880, 19786, 150174, 191924, 191322, 300, 33903, 153714, 5776, 31342, 144847, 183059,
    7194, 94781, 26665, 32943, 109027, 22954, 120091, 174854, 68553, 2010, 60518, 212547, 201777]
private theorem eq50 : m47 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -8, 1) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 20 m50 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [17151, 13568, 18681, 23743, 49172, 23804, 89, 140020, 121238, 25142, 61863, 13683, 31319, 5650,
    55716, 25520, 334, 55783, 5840, 144152, 111423, 53293, 31962, 125762, 153714, 19786, 54426,
    91709, 33903, 31520, 31342, 880, 17986, 191924, 39906, 56670, 174813, 139358, 26665, 7893,
    22954, 174854, 67987, 98831, 219659, 164213, 12268, 113593]
private theorem eq51 : m47 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -8, 3) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 20 m51 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [134830, 5532, 17151, 49172, 63, 33666, 23513, 19378, 60424, 21521, 13562, 18710, 38708, 140020,
    17423, 25413, 23804, 25460, 103300, 55678, 23743, 97, 121238, 21543, 121750, 134998, 50834,
    61063, 25520, 61863, 31269, 5650, 23744, 334, 53293, 31342, 30102, 33584, 31319, 313, 70926,
    569, 97437, 71899, 55716, 90049, 47163, 111423, 6726, 18862, 60558, 124987, 79165, 120849,
    19786, 31962, 26436, 31520, 25510, 78145, 52846, 54801, 90528, 90037, 6198, 125762, 26632,
    30781, 134254, 25898, 97585, 59677, 119539, 144429, 103791, 72455, 81924, 32055, 23654, 27040,
    99086, 54426, 95271, 94647, 6499, 23628, 131120, 31987, 32005, 7359, 1488, 7706, 92829, 26214,
    94781, 120895, 46983, 148004, 121538, 150570, 150397, 47067, 145035, 2531, 174854, 32108,
    71629, 105671, 82530, 119887, 8579, 121355, 66422, 125079, 119950, 2847, 3250, 90679, 27267,
    120175, 189855, 149184, 21276, 192781, 117201, 163914, 149763, 11891, 121119, 32563, 182401,
    32355, 96498, 164213, 141019, 170921, 210403, 200488, 77730, 173432, 183287, 174355, 157327,
    220758]
private theorem eq52 : m36 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-3, -4, 3) (1, 0, 1) c52
  = m52 := by decide +kernel
private noncomputable def c53 : List Nat :=
  [13595, 17107, 5611, 59536, 18804, 34435, 24252, 136999, 67793, 34877, 35959, 153613, 50275,
    153181, 19550, 71963, 13936, 14139, 6405, 39834, 46677, 86601, 97005, 32773, 79371, 119910,
    106014, 82333, 218308, 143044, 125252]
private theorem eq53 : m52 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -8, 7) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 20 m53 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [134135, 5611, 18804, 46153, 34435, 174756, 96609, 49454, 67793, 13751, 19816, 14225, 32019,
    35959, 153613, 153181, 33844, 19550, 53242, 198131, 32773, 79371, 41138, 82333, 219796,
    218314, 172075, 146963, 163977, 170164]
private theorem eq54 : m52 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-5, -8, 5) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 18 20 m54 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat :=
  [134135, 13568, 13683, 46153, 162893, 96609, 31596, 108902, 13751, 144161, 19816, 14225, 33264,
    7893, 301, 33248, 14139, 108875, 6553, 49454, 191924, 34877, 32019, 198131, 119658, 174813,
    57099, 103991, 82333, 2892, 98827, 101921, 91709, 219796, 218314, 18550, 170164, 70513]
private theorem eq55 : m52 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -8, 5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 20 m55 maskTab R11.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [134135, 17107, 13568, 22424, 18804, 162893, 19816, 108902, 67793, 96609, 153181, 29741, 14225,
    6405, 105636, 7893, 35959, 50275, 33844, 301, 19550, 71963, 14139, 14361, 6553, 49454, 125782,
    34877, 97005, 87634, 115809, 2892, 101921, 218308, 58654, 170164, 70513]
private theorem eq56 : m52 ||| fastAccum 4845 maskTab 14 pool (5, 3, 3) (-7, -8, 7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 20 m56 maskTab R11.flagTab = true := by decide +kernel

private theorem done2 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-4,3) (1,0,1) R11.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq2
    sp2
private theorem done3 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-4,1) (1,0,1) R11.union m1 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq3
    sp3
private theorem done5 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-8,3) (1,0,1) R11.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-8,1) (1,0,1) R11.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq6
    sp6
private theorem done7 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-8,1) (1,0,1) R11.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq7
    sp7
private theorem done8 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-8,3) (1,0,1) R11.union m4 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq8
    sp8
private theorem done4 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-4,1) (1,0,1) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq4 done5 done6 done7
    done8
private theorem done10 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-8,7) (1,0,1) R11.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 19 dirs17 dirs19 (5,3,3) (3,-8,5) (1,0,1) R11.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq11
    sp11
private theorem done12 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-8,5) (1,0,1) R11.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq12
    sp12
private theorem done13 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-8,7) (1,0,1) R11.union m9 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq13
    sp13
private theorem done9 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-4,3) (1,0,1) R11.union m1 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq9 done10 done11
    done12 done13
private theorem done1 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done3 done4
    done9
private theorem done14 : Certified 17 19 dirs17 dirs19 (5,3,3) (1,-2,-1) (1,0,1) R11.union m0 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq14
    sp14
private theorem done17 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-8,-1) (1,0,1) R11.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq17
    sp17
private theorem done18 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-8,-3) (1,0,1) R11.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-8,-3) (1,0,1) R11.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-8,-1) (1,0,1) R11.union m16 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq20
    sp20
private theorem done16 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-4,-1) (1,0,1) R11.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq16 done17 done18
    done19 done20
private theorem done22 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-8,-5) (1,0,1) R11.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq22
    sp22
private theorem done23 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-8,-7) (1,0,1) R11.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq23
    sp23
private theorem done24 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-8,-7) (1,0,1) R11.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-8,-5) (1,0,1) R11.union m21 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq25
    sp25
private theorem done21 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-4,-3) (1,0,1) R11.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq21 done22 done23
    done24 done25
private theorem done27 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-8,-5) (1,0,1) R11.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq27
    sp27
private theorem done28 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-8,-7) (1,0,1) R11.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq28
    sp28
private theorem done29 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-8,-7) (1,0,1) R11.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-8,-5) (1,0,1) R11.union m26 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq30
    sp30
private theorem done26 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-4,-3) (1,0,1) R11.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq26 done27 done28
    done29 done30
private theorem done32 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-8,-1) (1,0,1) R11.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq32
    sp32
private theorem done33 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-8,-3) (1,0,1) R11.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq33
    sp33
private theorem done34 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-8,-3) (1,0,1) R11.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-8,-1) (1,0,1) R11.union m31 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq35
    sp35
private theorem done31 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-4,-1) (1,0,1) R11.union m15 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq31 done32 done33
    done34 done35
private theorem done15 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-2,-1) (1,0,1) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq15 done16 done21
    done26 done31
private theorem done38 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-8,7) (1,0,1) R11.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq38
    sp38
private theorem done39 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-8,5) (1,0,1) R11.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-8,5) (1,0,1) R11.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-8,7) (1,0,1) R11.union m37 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq41
    sp41
private theorem done37 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-4,3) (1,0,1) R11.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq37 done38 done39
    done40 done41
private theorem done43 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-8,3) (1,0,1) R11.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq43
    sp43
private theorem done44 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-8,1) (1,0,1) R11.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq44
    sp44
private theorem done45 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-8,1) (1,0,1) R11.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-8,3) (1,0,1) R11.union m42 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq46
    sp46
private theorem done42 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-4,1) (1,0,1) R11.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq42 done43 done44
    done45 done46
private theorem done48 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-8,3) (1,0,1) R11.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq48
    sp48
private theorem done49 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-8,1) (1,0,1) R11.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq49
    sp49
private theorem done50 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-8,1) (1,0,1) R11.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-8,3) (1,0,1) R11.union m47 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq51
    sp51
private theorem done47 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-4,1) (1,0,1) R11.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq47 done48 done49
    done50 done51
private theorem done53 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-8,7) (1,0,1) R11.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq53
    sp53
private theorem done54 : Certified 17 19 dirs17 dirs19 (5,3,3) (-5,-8,5) (1,0,1) R11.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq54
    sp54
private theorem done55 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-8,5) (1,0,1) R11.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 19 dirs17 dirs19 (5,3,3) (-7,-8,7) (1,0,1) R11.union m52 :=
  fastTerminal (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok R11.flagTab_ok eq56
    sp56
private theorem done52 : Certified 17 19 dirs17 dirs19 (5,3,3) (-3,-4,3) (1,0,1) R11.union m36 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq52 done53 done54
    done55 done56
private theorem done36 : Certified 17 19 dirs17 dirs19 (5,3,3) (-1,-2,1) (1,0,1) R11.union m0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq36 done37 done42
    done47 done52
private theorem done0 : Certified 17 19 dirs17 dirs19 (5,3,3) (0,-1,0) (1,0,1) R11.union 0 :=
  fastBranch (H := 4845) (P := 18) (Q := 20) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done14
    done15 done36

theorem complete : Certified 17 19 dirs17 dirs19 (5,3,3) (0,-1,0) (1,0,1) R11.union 0 :=
  done0

end Sun273568.Quad.Geo1.R11.NegY
