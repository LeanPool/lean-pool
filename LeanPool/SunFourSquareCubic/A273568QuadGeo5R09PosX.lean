/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R09Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R09.PosX
/-- Packed bitset 0 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask0 : Nat := sunMask% [
  "fff8af21ffe1b2f0a1a8fff96cf4eg13/6ff4e5aff8a9bbfbffa8fafd28f0a1f1f0e5f2f6b7f8f8a920f4f",
  "1ffffff31f1f565f4ed2afff7fb998fabdf8daabbaf8a9fac8b98afffffff9bd88ccfdeed9ffcacfbfd9f8",
  "bdafccfddcc8f98ccfffffffa98acfafc8daabaaedffdddcb988daabbfef0f0af11ff9196f08100ffa888f",
  "a8fffffff88f88f5ff4ef1fff9399f9ff00f2f410f48000f0d4f2f6afffffff20f48045f6cf55f5df01f08",
  "c2af2f6f0008f094f80920f81888fa828108fffffff88f8feff55f52ff2baf3339f0082f420f0808040c4f",
  "6a6a2f118a0211ff0g12/01ffaa6e66f6fccdcf094f80ffffff410fa848458fffffffcccdcecff5e42ff3a",
  "275f5df3233f60021802011c4fff7a2f01fa0ffffff02f3841f1b9501898f2a2ff6ff44dff1cf82f20f83f",
  "00fabf8008ffffffff8888eff44e6fff2f2f575dff88afff00082f445c6f2a6a2f810b3f88c8af00282f99",
  "99ff1a08bfa22fff13fdff1ffd0f330d1ffffffff30dffffffff9b8dcff74f4fff8d8f131dff132f4f730d",
  "5f33fd4f3bef2fffffff174d2f133f1f33ff7f1b0d8fb32f6g126/236fa2a222ab6e6fee3b33bfffffffff",
  "aaaf6fe6e66fffa23333bf2622f63222b2fffffff6f6e6f2f2f62226a62222aa3f33bf2ba2aa2f2af6f9c9",
  "8f89cfa88ac8a9fccfa9ccdcdfffffff88e88fcfccfc8ff888ddfddfb9dffd8af888fffffffaefaafcd9b8",
  "feeeafffffff99d99debeabaaaebfeffffffcfcf80e2b3abc2ffa8c880ffffffffc8888cdfcceccff080d1",
  "bf9fffffffe18080c4c6c4ffe6e6f09ca0ffa6a2c082c8f19195e3a2aaeefff6f1199f814f84821585ffff",
  "fff800ag13/cf44ecfff484f1319f0042f40f0085f0f0c4f2a6f6f11ff521f4c40002843333b701808f2a3",
  "2f6f44dcf0f4f8caeaaaf151fb98c009fffffff8ccfcc4f64e42ff2a215319fffffff0400804410c4f6a6a",
  "bf530a0a404808402801511952582882e62fff0129f015f9f82f2bfa89fbf083a9fffffff889a9fff56ff8",
  "ff29f7577df0216ff00129f0212dff2b6bff113bf2016dffffffff557ff01929f3a32g123/133dfffffffe",
  "666efcf4fecg12/888bccdf57fd0ff2c011f3ff0043ff2fa2e20123c4f3aee2ffffffa89ec80006c011f3d",
  "50182c82a22f6ffffff23eff2828981008faf88908fffffffa8888c4fcfe40ff08311b1ff2082f4ffffff8",
  "082d4faa6a2f090af22fc80f6fee655dfd521808ffffffff555df454fc4c6e4c5c44fec6e76ffffffffcec",
  "ccccfccec6ff7ee557ddf4466f4f575d55444d4f7e6e6f6f6e46444c4c446ccfd5fd745e4cc6f6ff6ffc88",
  "f1f5f91cff0810f4fbf0f408fffffff8fc88d4ff4e48ff0a41f799f0f4ff4ff41800f60c4ffe6a2ffffffb",
  "f44f40f4280ffffff0fc088af62f6f85fff255ff8aa99fda89ff82c31ffffffffa899fcffffffaff1f0313",
  "1ff2813f460f1f0a019f4ffb7f2f411f42215f0f013f0bf11f5219ff82a33f6f22aef236fa2ffffff223fe",
  "a2a6aafffffffaaaaae6f6ee62ffaa233fbbf222af6a22aa2222ae6ffffffff3af266efeg19/2a6bf6f1f1",
  "9f33fff392f083ffffff18g10/dffddd5ff4e41fff801ff19fd6f7f410f0ff10f0c6f3f7f3fff0a03ff791",
  "10f28011ff9511f08fbbfbfff021af014fa08201a1010fa80809bfffffff8889fc4f55e40ff9af1171bf02",
  "43f5000fa0fffffff2a7a2f011a2fffffff8fba81111b505f9a82f23f6fccccfffffffcf4cc7444fec6e66",
  "efffffffcefcfdcfccec4ff4c4557fdf5557f76666e64464c5f6e6e6fc54e46544c44c56c45555d5g12/"]

/-- Packed bitset 1 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask1 : Nat := sunMask% [
  "fff8af21ffa1a2f0a1a8fff96cf4eg13/6ff4e5aff8a9bbfbffa8fafd20f0a1f0f0e5f2f6b3f8f8a920f4f",
  "1ffffff31f1f565f4ed2afff7fa998f8bdf8daabbaf8a9fac8a988fffffff8a988ccfdced8ff88cfbf99f8",
  "a9afcceddcc8f98ccfffffffa98acfafc8daabaaedfdddd8b988daabbfef0f08f11ff9182f08100ffa888f",
  "88fffffff88f88f4ff4ef1fff9199f9ff00f2f400f08000f0d4f2f6afffffff20f48044f6cf55f5df01f08",
  "82af2f6f0008f014f80820f81888fa808008fffffff88f8fcff55f52ff2b2f1319f0002f400f0800000c4f",
  "2a6a2f010a0201ff0g12/01ff886e66f6fccdcf014f80ffffff000fa808018fffffffcccdcc4ff5e42ff3a",
  "255f5df2233f60001800011c4fff7a2f01fa0ffffff00f3801f119501818f2a2ff6ff44dff14f82f20f83f",
  "00fabf8008ffffffff8888eff44e6fff0f2f575dff88afff00082f445c6f2a6a2f010b3f88c8af00282f99",
  "99ff1808bfa22fff13fdff17fd0f330d1ffffffff30dffffffff9b8dcff74f4fff8d8f131dff132f4f130d",
  "1f13fd4f3b6f2fffffff134d0f133f1f33ff7f1b0d8fb32f6g126/236fa2a222a3666fee3b33bfffffffff",
  "aaaf6f66e62fffa23333bf2222f62222b2fffffff6f6e6f2f2f22226a22222a23f33b723a2aa2f22f6f8c9",
  "8f89cf888ac889f8cfa9ccccdfffffff88c88fcfccfc8ff888ddfddf99dffd88f888fffffffaefaaf8d9b8",
  "faeeafffffff99d99dabeabaaaebfeffffffcfcf80e2a3a3c0ffa8c880ffffffffc8888ccfcceccff080d1",
  "bf9fffffffc08080c4c4c4ffe6e6f090a0ffa6a2c08280d19195e3a2aaeafff6f1119f014f84820185ffff",
  "fff8008g13/4f44e4fff084f1319f0002f40f0085f0f0c4f2a6f6f11ff520f4840002843333b701808f2a3",
  "2f6f445cf0f4f80aeaaaf151fb90c009fffffff8c8f8c4f44e42ff2a215319fffffff0400800410c4f6a6a",
  "3f410a02404800402801511950580882e22fff0129f015f9f82f29f889fbf08129fffffff889a9fff56ff0",
  "ff29f5577df0012ff00129f0012dff2b6bff113bf20169ffffffff557df01929f2a32g123/113dfffffffe",
  "666ef4f4fecg12/888bcc5f57f50ff2c011f3df0003ff2f22e20003c4f2a6e2ffffffa89ec80002c011f3d",
  "50182c82a22f6ffffff23eff2828181008faf08808fffffff88888c4fcfe40ff08111b1ff0082f4ffffff0",
  "080d4f2a6a2f090af20f480f6f6e655dfd501808ffffffff555df454fc4c644c5444fec6e76ffffffffccc",
  "ccccfccec6ff7e65575df4446f4f555d54444d4f6e6e6f4f4e46444c44446c4555fd545c4cc6f6ff6ffc88",
  "f1f5f918ff0810f4fbf0f408fffffff8fc88d4ff4e40ff0801f719f0f4ff4ff41800f40c4ffe6a2ffffff2",
  "f44f00f4280ffffff0fc0882f62f6f01fff215ff0aa99f9a89ff82811ffffffffa899fcffffff2ff1f0313",
  "1ff2013f420f1f02011f4ffb7f2f011f02015f0f013f03f11f5219ff82a33f6f22aaf236fa2ffffff222fa",
  "a2a2aafffffffaaaaae6f6ee62ffaa2333bbf222af6222aa2222ae6ffffffff3ab2666feg19/2a2bf6f1f1",
  "9f33fff392f081ffffff18g10/dffddd5ff4e41fff801ff19f54f7f410f0ff10f0c4f3f7b3fff0a03ff591",
  "10f28011ff9511f08fbbfbfff001af014fa08201a1000fa80801bfffffff8889fc4f55e40ff1af1131bf00",
  "03f5000fa0fffffff2a7a2f011a0fffffff8fba81111b501f1a82f23f6fccccfffffffcf44c5444fec6e66",
  "efffffffccfcfdcfccec4ff4c4557fdf5557f56666e64444c5f6e6e6f454e46444c44456c45555d5g12/"]

/-- Packed bitset 2 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask2 : Nat := sunMask% [
  "fffbffbffffbbffbg38/bffbffbffbg11/bg11/bfbbg14/bg20/bfffddg11/ddg11/bg29/dfffddffbfddf",
  "fffffffbffdfffffdffffffdfffdg16/bffbffffbbffbg23/bg14/bffbffbfffffbffffbfffbg14/bg20/b",
  "g10/bbfffffffbffbg24/bg16/bbfffffbg11/bg10/bbfbg34/dfffffdg13/dfffdg29/dfbffbff9fffdff",
  "fbbdg25/dfbbdfbfbg12/dffffffdg17/dg10/bg17/ddffffbfffffddfffffdg10/bfffffddg10/9dffffb",
  "g18/dg47/dg35/dg268/9dfffffff9ff9ffffffffdfffdg28/ddfbfffff9ffddg12/bfffbg14/dfffdffff",
  "bg77/ddg34/ddfffbg15/9fffffffbg45/9ffbfddffffdffffffffbfffffbg17/bbffffbbg36/dg27/b9dg",
  "11/d9ffffdfffbffbffbbf9g14/bbg16/bfffdfffdfbg15/dg29/dfffffffbfffffffffdfffbfffffbffff",
  "fffdg181/bg17/9ffbffdfffffbffffbfffffdfffffbffffffbffffdffffffdffbg20/bffffbdg11/dfffd",
  "g25/9fbg17/bfdg13/bfffdfffffffdfffdfffbg24/dg53/dfffffddg16/ddg11/dg16/9ffdfffd9dffffd",
  "ffffffdfffdg10/bg14/dffddg10/df9fff9fdg33/bg22/b9fdg21/bg16/bbfffffbfffffffdffb9fdffff",
  "fbg20/b9g68/bg19/bg11/bg45/dg41/dfffffdffffddg28/dffffffdg20/dg13/dffffffdg29/dffdffff",
  "fffdg174/"]

/-- Packed bitset 3 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask3 : Nat := sunMask% [
  "g75/bg54/dg115/bg32/bg14/bfffffbfffffbg44/bg138/dg13/dg33/dffffbg10/bbdg25/dffbdfbfbg1",
  "9/dg28/bg17/dg11/dffffffdg17/dg10/9dffffbg380/dg11/dfffdg29/dfffffffdg35/dfffdg82/dg35",
  "/ddfffbg15/bg56/bffdg19/bg18/bffffbg37/dg27/bddg46/bg16/bg63/bg19/bg213/dfffffbg35/dff",
  "bg20/bfffffdg11/dfffdg25/9g19/bfdg17/dfffffffdfffdg28/dg53/dffffffdg29/dg16/9g24/dg10/",
  "bg17/ddg10/dfffff9g35/bg23/dg23/bg23/bg11/9g29/9g88/bg11/bg45/dg41/dg11/dg56/dg20/dg29",
  "/dg185/"]

/-- Packed bitset 4 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask4 : Nat := sunMask% [
  "fffbg53/bg17/bg29/bg20/bfffdg13/dg49/bg27/dg23/bg32/bg14/bffbffbfffffbffffffffbg35/bg1",
  "32/dfffffdg13/dg33/dfbffbffdfffffffbbdg25/dffbdfbfbg12/dffffffdg17/dg10/bg17/dg11/dfff",
  "fffdg16/dg17/bg372/dfffffffdg11/dfffdg29/dfbfffff9g35/dfffdg82/dg35/ddfffbg15/bg53/bff",
  "bg16/bg24/bffffbg37/dg97/dfffdg17/dg29/dg17/dfffbg195/bg17/dffbffdfffffbg35/dffbg20/bg",
  "17/dfffdg25/9fbg17/bfdg17/dfffffffdfffdfffbg85/dg29/dg16/9ffdfffdfdg11/dfffdg10/bg14/d",
  "ffddg10/dfffff9g35/bg23/dg23/bg17/bfffffbg10/b9g29/9g88/bg57/dg41/dg11/dg35/dg41/dg29/",
  "dg185/"]

/-- Packed bitset 5 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask5 : Nat := sunMask% [
  "g75/bg29/bg24/dg65/dg49/bg32/bg14/bfffffbfffffbg23/bg20/bg132/dfffffdg13/dfffdg29/dfbf",
  "fbg38/dffbdfbfbg12/dffffffdg28/bg17/dfffffbfffffdffffffdg16/ddg10/9dffffbg371/9dffffff",
  "fdffdffffffffdfffdg28/ddfbfffff9ffdg32/dfffdffffbg77/dg35/ddfffbg72/bffdg38/bg42/dg27/",
  "bddg27/bg18/bg80/bg19/bg189/bg17/dfffffdfffffbg23/bg11/dffbg20/bg17/dfffdg25/9fbg17/bf",
  "dg13/bfffdfffffffdfffdg28/dg53/dffffffdg16/dg12/dg16/9ffffffdg17/dg10/bg17/dg11/dfffff",
  "bg35/bg23/dg23/bg23/bg10/bbg29/9g88/bg11/bg45/dg41/dg11/dg107/dg185/"]

/-- Packed bitset 6 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask6 : Nat := sunMask% [
  "ffffffbffffbbffbg38/bfffffbg14/bg29/bg20/bfffddg12/dg41/dfffddffbg20/dffffffdg20/bffbf",
  "ffffbffbg23/bg14/bfffffbfffffbffffbg39/bg132/dg19/dg33/dfbffbg10/bbdg25/dfffffbfbg19/d",
  "g17/dg10/bg30/dfffffdg29/dffffbg18/dg353/dfffffffdg11/dfffdg29/dfffffffdfffdg31/dfffdg",
  "119/dfffbg15/9fffffffbg48/bfddffffdffffffffbg23/bbffffbbg36/dg29/dg11/d9ffffdg49/dfffd",
  "fbg15/dg29/dg17/dfffbg213/bfffffdfffffbg28/dffffffdffbg20/bfffffdg11/dfffdg25/9g21/dg1",
  "7/dfffffffdfffdg89/dg29/dg16/bffdfffd9dffffdffffffdfffdg10/bg14/dfffdg12/9fffbfdg33/bg",
  "23/bfdg45/bfffffffdfffbfdg27/bg88/bg57/dg41/dfffffdffffddg28/dffffffdg41/dg215/"]

/-- Packed bitset 7 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask7 : Nat := sunMask% [
  "fffaafbg11/bffffffffeeg25/bffbffbffffffffbfffffeeffffebffffaag13/bffbfffffeffbffffffff",
  "f8fbfffffffbbffdfffef9fbaeg29/9f9ffaffffffefdffecfffffffffbaafffffffffbaffdfffdfffba8f",
  "ffbbfffffaafbffffbbffafbbfffaabffaag28/bffbffafebffeaafffefefffeafffffffbffeag16/aaeff",
  "fafffffecffffffedfffffdfefecfffecg29/dfdffffdfffefeffeeeefffffffffeeefffffeg16/eeffeef",
  "fffffdf9g17/dfff9g29/dfbfbbffdfffdfffffdfffffffffbfbfffffffdfffdf9fbb9fffbb9fbfbffffff",
  "edfffefffffaffbffafebffaag30/dfffaafffffeceffefdeffbfeaffbffbffeedag14/eecfffeeg17/efd",
  "g38/bfffffbafcfffffdfffffefffefeg10/daffbbffffbfffffbad8ffbag130/effbbfbbfbffefeeg30/b",
  "fbbbfbffbfebffabag15/ag10/bbbfbfbbbfffaaaebfaffffffbdf9ffffa9ffaffffffebdffedg25/dfffd",
  "fbfffff9fffdbg10/effffffafffeefffffffdfffdffffafafffbffffffffdfeff9ffbbfbffffa9dfbbg41",
  "/a89dfefcdffeeefffbfabffeeabdffacfffbb9fffeeabg10/dfffeffffffffdffffffffefeg29/dfffeef",
  "cfffecffffefcffeefefffffffffefcffefefffffffffeecg18/cffeefffffffdffeedg40/eeefffefcffe",
  "eeffffeefffefffffeecg10/edcffeffffffaffdfffffdffeffbfbfffdffeg34/bfffdffbffdffeffffbef",
  "fffbfffbfbeg16/beffbg139/eeffffeffeg30/dffbffdfebffbffbfbfffffcffeefaffffffbffff8dfeff",
  "fdffbffffeafcbfeaffffffffbfeffadfeffb9fafaf9fffcg25/9fbfffffaffeffffffdfffdeffafaaffff",
  "afbfff8affffffdfffdfffaf8g13/dfeffcdfeffdfffffffffeg26/dfffdfdfeefcffffdddfeedfffefeef",
  "ffeefffeeccdfffcfffffdfffefecffeffffffaffffffffdffff9dfefbf9fff8g25/9ffb9fbfeffffffb89",
  "dfeeedffeeabffffffbfeefddfea8fffffffffea89bfeaffffffffbffffabfbbffbfbffabfbbg26/bfbbff",
  "bffbfefffffafffffefffffeffbffebfbffaffbfffbfbbffffbffbffbg11/eg17/eag29/bbg15/eeg40/eb",
  "fffffbffbfffff9ffeg38/dfffdfffffff9ffaffdffeg11/abfbfffdfdffa8f9fff9ffffa8fbffbfffffff",
  "fdffffefffffddfffecdg29/dfffffdffffddfffecg16/eg13/dfffffffffecg18/dg47/dg11/dfffddg17",
  "/ddfffdfdg17/"]

/-- Packed bitset 8 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask8 : Nat := sunMask% [
  "g57/bg47/bg20/bfffffffbbffffffffdg33/dg39/bfffdfffdffffbdg13/bfffffbg44/bffbfffffbffff",
  "bg39/bg152/dg33/dfbfbbffdfffffffffdg19/dfffdfdffbdfffbfdg65/dg17/dg17/dg17/dg371/dffff",
  "fff9g11/dfffdg29/dfbfffff9g35/dfffdg19/dffffffffbffffffffdg51/dg23/dfffffdg78/dg11/dg7",
  "0/dg71/dg25/dg17/dg37/bg17/bg213/dffbffdfffffbffffbfffffdfffffbffffffbfffffdfffffdg10/",
  "dg12/bg17/dfffdg25/9fbg19/dg13/bfffdfffffffdfffdfffbfdg18/dfffffdg40/dffffffdfffffdfff",
  "fdg23/dfffffdffffffdfffffffffbffffffffdffffdffffffdfffdg25/9ffbdg12/9fffffdfffffbfffff",
  "fbfffffdfffdg10/bd9g17/bffbbg40/bbfffffbg34/bffffffbg71/bg65/bffbfffffdg41/dg11/9g23/b",
  "fffffdfffffdffffffffbg14/dg10/dffffffdg35/dffffdg114/dg35/dfffdfdg17/"]

/-- Packed bitset 9 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask9 : Nat := sunMask% [
  "ffffffbg11/bffffffffeg32/bg14/eg35/effbg11/bfffffffbbffdfffefdffeeg29/dfbffag12/cg21/b",
  "effdfffdfffbaefffbbffffffefbg20/eeg31/bffeffbfffeffffefffffeefffffffbg26/eg128/9g17/dg",
  "33/dfbfbbffdfffdfffffdg19/dfffdfdffbdfffffffffbffffffeffffefffffeffbffafefffeg31/dg10/",
  "efeffffdeffbffbg10/dg15/efffffeeg65/efeg15/efeg27/efcg137/bffbbfbffefeg37/bffbfebffafa",
  "g33/bffffaaeebfafffffffdfffffff9g11/dfffdg31/bfffff9fffdg31/dfffdg21/efffffbbfbffffeg4",
  "6/bebffffefffefeg17/effffbffffefebg10/dg12/dffffffffefeg33/effcffffcffffffcffeffeg14/e",
  "feg30/dffeeg12/dg40/eeffffffefffeeg15/eecg10/efeffeffffffag11/effffbg41/bffffffbfffffe",
  "ffffbeg10/bg17/beg185/bffdfffffbffffbfffffdfffffbffffffbfffffdfffffdffffffffbfdbffbfff",
  "fffffbg11/9fffffdfffdg25/9g21/dffffffbg10/dfffffffdfffdg24/dfffffdg40/dffffefcfffffdg1",
  "0/eeg22/dfffffecfffffffffaffffffffdffff9dfefffffffeg25/bffbdg11/cffffffdffeeefffffffbf",
  "ffffdfeecg15/eaffffffffbffffbbfbfffbfbg33/bfbg33/bfbfffffbg17/bg30/eg47/eg47/bffffffff",
  "bg41/dfffdfffffffdg35/dfffdffffbffbffbg115/eg82/ddg42/"]

/-- Packed bitset 10 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask10 : Nat := sunMask% [
  "fffag23/eg29/bg17/eg29/bfffffeg14/bfffffffbbffffffefffbaeg29/dffffag12/cfffffffffbg11/",
  "bfffdfffdfffbacg13/bg16/ebffag32/bfffffbffefffffefffffeffffffffbg20/bg156/dg29/dfffbbg",
  "36/dffffbdfffbfdg10/eg54/dffffafffffeeeffffdeg16/dg42/dg38/bffffffbg46/bbf9g134/eg11/e",
  "feeg41/efffefeg51/bdfffffff9ffaffffffffdffedg29/dfbfffff9g35/dfffdffffafeg12/dfeff9fff",
  "bffffffefffbbg42/e9ffefcfffefefffbfefffffffdfffcffffbdfffefebg14/eg19/eg33/eefcfffeeff",
  "ffefcffeefeg14/efeg33/eeg53/eeffffffeffeeefffffefffffffffefcg10/edcg68/bg17/bfffffbfff",
  "ffbg201/dffbffdfffffbffffbfffffdfffffbg12/dfffffdffbfffffffdg12/bg15/ef9fffcg25/9g10/e",
  "g10/deffffeeffffffbfffdfffffffdfffdfffffcg18/dfffffdg40/dg16/edfffffeeg16/cfffffdfffff",
  "ecg18/dffffdffffff9fffdg25/bffbg12/edfffffdffeeefffffffbfffffdfefcg25/bffffbbfbbffffff",
  "ffbffbg26/bfbbg13/bg26/bffffffbffffbffbg33/ag47/eg47/bffbfffffdg41/dfffdfffffffdg27/df",
  "ffffffdfffdffffbg30/eeg46/eg17/eg23/eeg18/dg47/dg15/ddg18/dfffdfdg17/"]

/-- Packed bitset 11 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask11 : Nat := sunMask% [
  "ffffffbg11/bffffffffeg26/bfffffbg50/effbfffffffff9fbfffffffbfffdfffffdffeg44/dg25/bfff",
  "dfffdffffebfffbffffffaffbffffbbffefbfffffffffeeg28/bffbffbffbffeaafffffffffeafffffffbf",
  "feg18/aefffbg146/dg33/dfbfbbffdfffdfffffdg25/dffb9g35/effffeg30/dg10/efeffffdg16/efeg1",
  "6/effffeg83/eg29/eg136/effbbffffbffffeg31/bfbfbfbg43/bbfffffeeebfafffffffdfffffff9ffff",
  "fffffefdfffdg31/bfffff9fffdbg30/dfffdffffffag12/dfeg13/bfdg44/e8fdfffcg15/eeag11/dffff",
  "fag33/efeg36/dfffecffffffdffeefefffffffffefcffffeg33/eeg10/eedg40/eeffffffdfffeeffffff",
  "fffefffffffeg15/effffffaffdfffffdffeffbfbfffdg37/bfffffffffdfffffffbfffffffffbffeg17/e",
  "ffbg182/bffdfffffbffffbfffffdfffffbffffffbffff9ffffffdg10/dg12/bffffbdfffff9fffffdfffd",
  "g25/9g27/bbg10/dfffffffdfffdfffffbg130/affffffffdffff9dfefffdfffcg25/9ffb9fbfffffffffe",
  "ddffffdffeeefffffffbffffdffffbg16/ag13/ag71/eg11/ag32/eg49/bg57/ebg14/9g41/dg11/dffeff",
  "dg27/afdfffbffffeffbg11/dffffefffffdffffffdg35/dffffdfffffeg30/dg10/cg66/dg11/dfffdg18",
  "/dffffffdg17/"]

/-- Packed bitset 12 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask12 : Nat := sunMask% [
  "fffbfffffffffbfbg37/bfffbfffffbfffffffffbfbfffbfffffbfffbg13/bfbg20/bfffffbbbfffffffff",
  "dfbg10/bg17/bffdg15/bfdffffffffbbg11/bfffdfffdfffbg15/bffffbbg11/bg11/bffbg13/bbffbffb",
  "fffffbffffbfffbg14/bg17/bffbg132/dfdffffdg11/ddfffdg18/dbffffffffddfbfbbffdffffdg11/bf",
  "bfffbffffffdfffdddffbdfbfbg12/dg23/bdffffffffbfbg17/ddffffbfffffdffffffdffbfffffbfffff",
  "ffddfffffdffbf9dffffbg25/dg29/dg17/dfffffdg289/9f9dffdffff9ff9fffdffffdfffdg28/ddfbfff",
  "ff9ffdg32/d9f9dffffbg23/bg22/bbfffffffdg19/dfdfffdffddffffffffbff9ffffffdfbfd9fdfddfff",
  "bffbg12/9dffff9bbdg11/bg19/dg12/9ffbfddffdfdf9fbfdfbbg22/bfbg61/dfffffffffddg12/dg17/d",
  "g10/dfffffdg17/df9fffffbg11/9fbfdg29/dfffbfff9g13/bfffffbfffffbg183/bbfffffffffdbffffb",
  "dbfbffdfffffbffffbf9fbfdfbfffbffffffbfffffdffff9d9fbffbg17/bffffffbfffffdffff9fbfdffff",
  "fffbbbfffffffffbffffb9bbfffbfbg11/bfdffffffffbffffbfffdfffffffddffdfbfbg10/dffdffdfffd",
  "fffffdfdg27/dg10/dffffffdfdfffdffffddg22/ddfdffdg16/9ffdffff9dffffdffffff9fffdfffffffb",
  "ffbfffffffdbfffff9ff9g11/df9fffbfdg12/bffdffdffff9ffffffbffbfbfffffff9ffffbdfffbbbb9ff",
  "ffffffbfbbffffffffbbbbffffffffbfffffbbbbffbfbbfffffffbfdbbffffbffbg14/bffbfff9ffffbffb",
  "g30/bg28/bg12/bffffbfbbg11/bffbg31/df9ffbffffbdffdg31/dbffffb9ff9fffffffd9dfdfffdfbfff",
  "ffffbffffffbfffffdffff9dfffffbffbg14/ddfffffffdfdg29/dffffffdfffffdffffdfffffdg29/dfdg",
  "17/dfddfffffffdffdg31/dg12/dg12/dffddg11/dfffddfdfffddddg16/"]

/-- Packed bitset 13 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask13 : Nat := sunMask% [
  "g196/dfffffffffbg11/bg27/bg32/bg20/bfffffbg23/bg153/dg23/dg28/ddfffbbg36/dffffbg17/dg2",
  "4/dg28/dfffffbfffffdffffffdg16/ddfffffdfffffdg376/9dfffffffdffdffffffffdfffdg28/ddfbff",
  "fff9ffdg32/dfffdg82/dg28/bfdffffddg76/bffdg38/bg71/ddg41/dg47/dg29/dfffbfff9g19/bg189/",
  "bg17/dfffffdfffffbg23/bfffffdfffffdffbg20/bg17/dfffdg25/dfbfffffbg13/dg13/bfffdfffffff",
  "dfffdg161/dg28/dg11/dg65/dg23/bg16/bfffffbbg34/bffffff9g100/bg39/bfffffdg41/dg11/9g35/",
  "dg71/dg185/"]

/-- Packed bitset 14 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask14 : Nat := sunMask% [
  "g79/bg23/bg22/bfffffbbbg11/bg31/dg17/dffffffffbbg11/bfffffffdg19/bffffbg12/bg35/bfffff",
  "bffffbg172/dg23/dg28/ddfffbbg36/dffffbg17/dg24/dg28/ddffffbfffffdffffffdffbfffffbfffff",
  "fffdg42/dg29/dg313/bf9dfffffff9ff9ffffffffdfffdg28/ddfbfffff9ffdg32/dbfbdg28/bg51/dfdf",
  "fffffdg26/dffdg28/dg31/dg17/dfffdfffffffdg89/dg23/dg28/dg47/dg29/dfffbg17/bfffffbfffff",
  "bg194/dffffffdbfbffdfffffbffffbfffffdfbfffbg12/dffffffbfbg27/bg10/9fffdg25/9bg20/dffff",
  "ffffbffffbfffdfffffffddffdg157/bg29/bffbg32/bg30/9ffffbdfffbbbb9ffffffffbffbg26/bbbbff",
  "bffbfffffffbffffffffbffbg14/bffffffbg135/dfdffbffffbdffdg31/dffffffdffdfffffffd9dfdg20",
  "/bfffffdfffffdg23/ddfffffffffdg36/dfffffdffffdfffffdg31/dg20/dg42/dg12/dg15/ddg18/dfff",
  "dfddg16/"]

/-- Packed bitset 15 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask15 : Nat := sunMask% [
  "g126/bg19/bg49/dg21/bg27/bffffbg48/bfffffbg177/dffffffdg16/dg28/ddfffbbfffffffdg11/bfb",
  "fffbg10/ddfffbg17/dg24/dg28/dfffffbfffffdffffffdffbfffffbg14/dffbffdg374/bf9dg19/dfffd",
  "g28/ddfbfffffbffdg32/dbf9dg80/dg18/bffdffffffffbffbfdffdg78/ddffdfdg106/dg12/dg17/dg10",
  "/dfffffdg19/bg17/bfffdg29/dfffbfff9g19/bg207/dbffffdfffffbffffbfffffdfbfffbg12/dffff9f",
  "bg40/9fbfdg25/dbbfffffbg13/dffffffffbg16/dfffdg144/bg12/bg32/bg13/bg29/bg19/9fffffdfff",
  "bfffdg10/bbg27/bbbffffbbfffffffbg11/bg14/bffbfffdg85/bg14/bffbg31/dffffbffffbdg41/dg10",
  "/dfdg28/dffff9dg24/dfffffffffdg42/dffffdg37/dg20/dg71/ddg18/dfffddddg16/"]

/-- Packed bitset 16 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask16 : Nat := sunMask% [
  "fffbg53/bg17/bg29/bg20/bg17/dg49/bfdg21/bfffdfffdg19/bffffbg27/bg17/bffbfffffbffffbfff",
  "bg14/bg20/bg132/dg19/dfffdg28/ddfbfbbffdg29/dfffdfdffbdfbfbg12/dg24/dg10/bg17/ddffffbf",
  "ffffdffffffdg16/ddfffffdg10/bg371/9dfffffffdffdffffffffdfffdg28/ddfbfffff9ffdg32/dfffd",
  "ffffbg47/bg29/dffffffdg23/dffffddfffbg15/bg53/bffbfdfffffdfffbfdg27/bg85/dg28/dg25/dg1",
  "7/dfffdg29/dfffbfff9g209/bg17/dffbffdfffffbffffbfffffdg12/bfffffdfffffdffbffbg17/bg17/",
  "dfffdg25/9fbfffffbg11/bfdg13/bfffdfffffffdfffdfbfbg67/dg17/dg23/dfffffdg16/9ffdffff9df",
  "fffdffffffdfffdfffffffbffbg14/9ffdg11/df9fffbfdg12/bffdg14/bffbg23/dg23/bg16/bbfffffbg",
  "10/bbg22/bffffff9g88/bg57/dg41/dg10/ddg29/dfffffdg23/dg10/dg36/dg10/dg174/"]

/-- Packed bitset 17 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask17 : Nat := sunMask% [
  "ffffffbffffbbffbfbbffffffffeeg25/bffbffbfffffbfffbffffbeffffebg10/efbfffffffffbfffffeg",
  "14/bfff9fffbbff9fbfbfdffeffffffffbffbg26/dfffffdffbg17/effffffffdfffdffffabg10/affbfff",
  "ffbffbfbg21/bg14/bffbffbffbffbffebafffbfffffebg28/abffffffeg124/dg13/dfbfffdg33/dfbffb",
  "ff9fff9fbffbdfffffbg19/dfffffbfbf9g17/dg17/cg10/bg18/dg10/eceffffdg16/efeg15/edffffeg1",
  "2/dg47/dg187/bfeffbbffefbffefeg16/bg14/bfbbbfbg32/eafffffffffbbbfffffffffeefeffffdffff",
  "fff9fffffffefefdfffdfffffffbg17/dfffdfbfffff9fffcaffffffffefebg18/dfffdfffefffffefffff",
  "ffffdfef8ffffbffffffafdfeeg11/bg16/bfbfffffffffee8fdfffcfffeeeg21/bb9fffaaag17/bdbfbg1",
  "1/eg33/bffbfdffee9dffffddffaeg11/edcffffffffbbbfffaa9ffffffeg14/eeg10/eedg29/9ffffffff",
  "fee88ffffcdffeebbffffffffef88g10/bfffeebfffeeffffff9fdfffdf9fffffbfbfbfdfffdfffffffbg2",
  "1/dg11/bf9fffdfffbg27/bfffdg142/eg38/9ffbffdfffffbffefbfffffdfffefafffffffffef8ffffffd",
  "ffffdg11/effffffbffffbdffffb9fffbfdfffdg25/9g21/dfffffbbg10/dfffffffdfffdfffff9g19/dfe",
  "ffdg36/dfffdfdffffdffffdddfffdfffefefffffffffeeeeg10/dfffefcg10/aafffffffdffff9dfefbfd",
  "fefcg10/bg14/dfff9fffffffffefa9dffbfdffeeafffffffffeefdg14/ea8ffffeg13/8fffbfdg39/bfff",
  "ffbg11/bfdfffffag21/bfdg11/effffffbfefafffffffbfbfffffffeg25/bffbbfbffbffffffaffffbg40",
  "/effeg12/dg41/dfffffdfffffdffeffdfffeg25/dg20/bafffffffdffffdffffafdg14/bg20/dffbfdfff",
  "faeg30/dfffbdffffaffffffeffffdg55/dg34/dffffffdg17/"]

/-- Packed bitset 18 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask18 : Nat := sunMask% [
  "ffffffbffffbbffbffbg35/bffbffbg14/bffffffbg22/bg20/bfff9fffbbffbfbfbfdg11/bffbg35/bg26",
  "/dfffdg16/bffbfffffbffbg23/bg14/bffbffbfffffbfffbbfffbffffffbg28/bg132/dg13/dfffffdg33",
  "/dfbffbg11/bdg25/dfffffbg21/dg17/dg10/bg18/dg17/dg53/dg47/dg305/dfffffff9g11/dfffdg29/",
  "dfbfffffbg35/dfffdg23/9g11/bg83/dg73/bffbfdg39/bbffffbg36/dg29/9g11/bbffffddffffbg23/b",
  "g19/dfffdfbfffffbfbfbfdfffdg29/dg11/bfffffdfffbg213/bffbffdfffffbffffbfffffdg17/dfffff",
  "fdffffdg18/bffffbffffff9fffbfdfffdg25/9g21/dg17/dfffffffdfffdg136/bffffffffdffff9dfffb",
  "fdfffdg10/bg14/dfff9g11/bbfffbfdffffbg28/bg23/bfdg39/bfffffbg11/bfdg27/bg20/bg53/bg71/",
  "dg41/dfffffdg41/dg257/"]

/-- Packed bitset 19 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask19 : Nat := sunMask% [
  "ffffffbg11/bffffffffeeg25/bfffffbfffffffffbfffffeffffebg28/eg14/bfffbfffbfffdfbfbfdffe",
  "ffffffffbffbg32/dg29/dfffdfffffbg10/eg65/efefffffffffeg178/bfffdg33/dfbffbffffffbfffff",
  "dfffffbg19/dg56/bg18/dg10/efeffffdg18/eg15/efffffeg366/dfffffff9fffffffefefdfffdffffff",
  "fbg23/bfffffffffeag30/dfffdfffffffffeg11/efeg11/bg16/bg29/effffffcg29/dfffffbg67/bffbf",
  "dfffeg11/eg13/cfffffffffbbffffebg21/eeg10/eedg41/eefffffdfffeg10/efcdg20/eeffffffffdff",
  "fffdfffffbfbfffdg47/dfffffffbg27/bg146/eg41/bffdffffffffefbfffffdfffefag11/8ffffffdg23",
  "/bffffbffffff9fffffdfffdg25/9g27/bbg10/dfffffffdfffdg136/affffffffdffff9dfefffdfffdg10",
  "/bg14/dfff9g11/abdffffdffeeeg28/eaffffeg19/dg59/dfffffeg42/bfefafffffffbfbfffffffeg31/",
  "bffbg52/eg15/dg41/dg14/effdfffeg25/dg34/dffffbg16/bg20/dffbfdffffbeg30/dfffbfffffbg67/",
  "dg34/dffffffdg17/"]

/-- Packed bitset 20 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask20 : Nat := sunMask% [
  "ffffffbfffffbffbffbg35/bffbffbg14/bffffffbg22/bg20/bfff9fffbbffbfbfbfdg11/bffbg35/bg26",
  "/dfffdffffbg11/bffbfffffbffbg23/bg17/bffbfffffbfffbbfffbffffffbg28/bg152/dg33/dfbffbff",
  "dfffdffffbdg25/dfffffbg21/dg17/dg10/bg18/dg11/dfffffdg53/dg353/dfffffff9g11/dfffdg29/d",
  "fbfffff9fffdg31/dfffdg23/9ffffbffffffbg16/bg30/dfffffdg29/dg27/bg45/bffbfdg14/bg23/bbb",
  "ffffbg36/dg41/ddfffffdg46/bfdfffdfffffffbfbfbfdfffdg29/dg11/bfffffdfffbg213/dffbffdfff",
  "ffbffffbfffffdfffffbg11/dffffffdg23/bffffbdffffbbfffbfdfffdg25/9g21/dg17/dfffffffdfffd",
  "g71/dg17/dg29/dg16/bffffffffdffff9ffffbfdfffdg10/bg14/dfff9g11/b9fffbfdffffbg28/bg23/b",
  "fdg39/bfffffbg11/bfdfffffbg21/bg20/bg63/bg61/dg41/dg11/dg35/dg34/dffffffdg40/dg174/"]

/-- Packed bitset 21 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask21 : Nat := sunMask% [
  "ffffffbfffffbfffffbg41/bfffffffffbg10/eg44/bfffbfffbfffffbfbfdffeffffffffbffbg62/dfffd",
  "fffffbg10/eg65/efefffffffffeg37/eg144/dg33/dfbffbg12/dfffffbg19/dg45/cg10/bg18/dg10/ef",
  "effffdg18/eg16/dffffeg60/dg305/dfffffff9fffffffffefdfffdg31/bfffffffffeag30/dfffdg23/e",
  "g28/bg29/effffffdg27/bf9fffffbg17/bdg51/bfdfffeg11/eg12/ddfffffffffbbfffff9ffffffeg27/",
  "edg41/eefffffdfffeg13/cg21/effffffffdfffffdfffffbfbfffdg55/bg27/bg146/eg41/bffdfffffff",
  "fefbfffffdfffeg13/cffffffdffffdg11/effffffbffffbffffff9fffffdfffdg25/dg27/bg11/dffffff",
  "fdfffdfffffdg130/aefffffffdfffffdfefffdfffeg10/bg14/dfffbg11/abfffffdffeeeg29/bffffeg7",
  "9/dg48/bg21/eg31/bffbg52/effeg12/dg41/dfffffdg41/dg29/dfffffffffag16/bg20/dffbffffffee",
  "g30/dfffffffffbffffffeg120/"]

/-- Packed bitset 22 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask22 : Nat := sunMask% [
  "2efff3faeff33ffff73a27f3ee77f7g18/2a67f3faafff2f27f33e27fb2f27f3fef7f3fa67fb6ef7f72af7",
  "ff2b27f3feeffffa27g122/8ffd8508e4f5ffffff0b24258c24f5g18/082f9598254fffffffbcadcf2f262",
  "ff8a405ffac8d6f66670af44fcfecfdf9fdbdfaaeaf4cfc5168e0f34af949ca2061cca441g18/482051483",
  "06f5931f1fc20496f6263f8a041f93151ffffff4af14f592051f8a9ebfa226308f80f18f04f0afaf3g31/c",
  "66575d7f5f1820031f244b1f3113f8e003ffffff4cfff70ff14f0b2013faababfa22f318f80f18e00b1af8",
  "099a202fbe2f2g19/18201918244f3830093c60f91f2189f8a029f820095c644dfef46f99bf9ff8ede9fb2",
  "22f08ff0788ef8dffffff0e2ff58e2f8dg18/082f15ffffff086f05ff3fdd0f2f0fffaf27f93f1f4f6f6f2",
  "aff4f092f15fcefedfb3f374cfccd0fe8294af9096faa2bfc2a09g18/0828f90a3f4f28290d3db959fffff",
  "ff8e80ffa2a2b4c6f4d1af84f2f2a3bf8f9afffffff08f88149f0911bf9530a30218c3081g18/4d7455fff",
  "fff0a30011cb0f9g18/4ff4f50af04f0f3011f8f9a9fa3227f9ff511dff713bff715f3f719d3f51g19/93f",
  "51193f5fffffff9dffd9g13/b3f735d7f55ffffff593fd1f9bff9ff7ff7aafaafefeeffaafaffaaaaafaeb",
  "bbg25/baaaefaaaabfbeaaefffeaaffaaaaffaeaafffffffaafaefabaabffaabaffafbaf6dfb410de1010f",
  "fb018ff9a98f6101g18/0f61f10d614f8d61011d634f0f6501fffffffde9894f65452ff36f5d655ffdeda9",
  "ff632319fd1188ec890afe011b75318fef89g18/aa663328644f8f64f11e644f0f6411f8fc8dfa666f4d64",
  "45ffffff3b6633faffaffa6633fafa23f9e00ffefc01feaaabfd6f05g19/8af11fc654ff8204fff2169ff3",
  "801f8a011ff200ffc6445fffffff9a011f8a9abfa226319f911f9f1312afaf33b3171fdbf99g18/0820152",
  "a226f1824219f204ffffffff8f411f8a8414c6c554af0fff93115faa9a9fa2263g120/08fa094ee4470afa",
  "011b3f71dc6f4dg18/2aa2332a22ff0820835c644dff2003f8a00ffc20414c644ffff44f0b3f11f8e9affa",
  "b323ccfcfd08e1010af8012aaf2f8e2001g18/0920194e654f082001fc2079fff889f8a021f9371ffdeccd",
  "2af26f892011f8a9a9fa222318fe11g18/be2623g18/9abe9918265fffffff1d664bff2611f8a6f1f8f60f",
  "5c66f51afe4f192f11ffffffff263348ff030cff0bfaff038aafab8c2f03g18/0a2f1fcc6f4f086f031d2f",
  "cb4f6ff7fcaf83f82f0b4c6f47faff4f193f13fffffffeaf232aff232ff223fafa2b2a6223af22e7g18/6e",
  "66772b236f2aa22f3e226b2f6223faa263ffffff6e7667aafaeffffffffeefeffa226398ff898aefa9aaff",
  "fb8aafa98cef89g18/88afb9aaefef88af899caff99fafc9f9bfd9f9aff9ccefedffffffa9af99f8fff9fb",
  "bfbffafff33ae3233afb2b7ba3a3bea333g18/bba3733af3ff3baf237ee76f3fab23fee76ffea32b7ee767",
  "3af36f3ba333faababfaa3a35bf95319f1519bf9991b75319d7511g18/39711119715f5971117d75dd3f7b",
  "33fdf511ffffff5d7ff59bfddffffffffbfbfbff7777"]

/-- Packed bitset 23 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask23 : Nat := sunMask% [
  "2afff3fae7f33ffff33a27f3ee77f7g18/2a27f3faafff2f27f33e27fb2f27f3faf7f3fa27f36ef7f72af7",
  "ff2b27f3feeffffa27f3g120/0ffd0508e4f5ffffff0b24258c24f5g18/082f1518254fffffff9cadcf2f2",
  "62ff8a405ffac8d6f66670af44fcfecfdf9bdbdfaaeaf48f85148e0f14af9414a2061cc2041g18/4820514",
  "8304f5931f1fc20496f2263f8a041f93151ffffff4af14f592051f8a9ebfa226308f80f18f00f0af8f3g31",
  "/c64575d7f5f1820031f204b1f3113f8a003ffffff4cfff70ff14f092013faababfa22f318f80f18e0091a",
  "f8091a202fbe2f2bg18/18201918204f1830091c20f91f2109f8a009f820095c644dfef44f99bf9ff8a9a9",
  "fb222f08ff0588ef8dffffff0a2ff58c2f05g18/082f15ffffff082f05ff3f5d0f2f0fffaf27f93f1f4f6f",
  "4f0aff4f092f15fcefedfb3f374cfc4d0fe8090af9092f2a2bfc2809g18/0828f9083f4f0829091d3959ff",
  "fffff8a80ffa2a2b4c6f4d1af84f2f2a3bf8f9afffffff08f80109f0111bf9110a30218c3001g18/4d7455",
  "ffffff0830011c30f9g18/4ff4f50af04f0f3011f8f9a9fa3223f9ff5119ff511bff511f3f719d3f51g19/",
  "93f51193f5fffffff9dffd9g13/b3f735d7f55ffffff193f51f9bff9ff7ff7aafaafefeeffaafaffaaaaaf",
  "aebbbg25/baaaefaaaabfbeaaefffaaaffaaaaffaaaafffffffaafaefabaabffaabaffafbaf0df9010de10",
  "10ff9018ff9a98d6101g18/0f61f10d614f0d61011d614f0f6101fffffffde9894d65452ff36f5d655ffde",
  "9a9ff632319fd1188ec890afc011b75318fef89g18/2a663308644f0f64f11c644f0f6411f8fc89fa662f4",
  "d6445ffffff3b6633faffabfa6633fafa23f9e00ffaf801faaaabfd2f01g19/82f11fc654ff8200fff2149",
  "ff3001f8a011ff200ffc6445fffffff92011f8a9abfa222319f911f9f1112afaf31b3131fdbf99g18/0820",
  "112a226f1820011f204ffffffff8f011f820014c64550af0fff93111f8a9a9fa2223g120/08f8014ce4450",
  "af8011b3f31dc6f45g18/2a22332a22ff0820035c644dff2003f8a00ff820014c644ffff44f093f11f8a9a",
  "ffa3323ccfcfd08e1010af8010a2f2f8c2001g18/0920114c654f082001fc2059fff889f8a001f9311ffde",
  "ccd2af26f092011f8a9a9fa222318fe11g18/be2623g18/98be9918265fffffff1d264bff2611f8a6f1f8f",
  "60f5c66f51af64f192f11ffffffff263308ff0308ff03faff038aafab8c2f03g18/082f1f4c6f4f082f031",
  "d2f4b4f6ff7f8af03f82f034c6f47faff4f193f13fffffffa2f232aff232ff223fafa232a2223af2223g18",
  "/6e66772b236f2a222f3e226b2f2223faa223ffffff6e7667aafaeffffffffeefeffa222398ff8988ef89a",
  "afffb8aafa98caf89g18/88af99aaafef88af899caff99faf89f9bf99f9aff9ccefcdffffff89af99f8fff",
  "9fbbfbbfafff33ae3233afb233ba323bea333g18/3ba3333af3ff3baf237ee76f3fa323fee76ffaa3237ee",
  "7673af36f3ba333faababfaa32319f91119f1119bf9991b71319d7111g18/19711119715f1971115d755d3",
  "f7333f9f111ffffff5d7ff59bf9dffffffffbfbbbff7777"]

/-- Packed bitset 24 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask24 : Nat := sunMask% [
  "ffffffffefffffffffbfffffff77g28/afffafefff3ff7ffeffffffff7ffffefffffffff6ff7ff3f37ffff",
  "effffff7g126/a73ffef7ffffffaffeafaffeg30/efffffffbfffeg10/7b7fffeafffffff7ff6g12/bffff",
  "ebffffeddefeeg14/cfeeedg27/eefdffffdfffefdeffeeg19/efffffffffdfffffeg10/bbf9ffbff9ffbg",
  "38/dfffdfbfbb9fdfffdfdfffdffffbg20/9ffb9fffbbbfffbbfffffeffbfeafffffaffbfaaffff6g27/5f",
  "7eff3f3bff7ffeffdfffffffbfffff3g23/efffffaeffffffc7dg17/dfffcg31/7fffe7ffffdf7g10/7g12",
  "/7fffff5fffffffffeffffff7fffecdaffafbcffb89effaaffffa89g30/bffb8dbffbdbfffffffffbg14/d",
  "ffeffbffbbffffbbg13/5ffbf33ffbdfffffff8fba8bg30/8fb2879ffafbg27/6ff1fb39ffffbabffb2b7f",
  "fffd77ffff73fffffdfbffb9fffdbg36/9fffdbg14/3ff3g12/dfffdg19/efeeffaffaffafeaafbfbbg26/",
  "bfaaffbfeabffffeeffffeefffffffffefafffffffeffaffbfbbbfffebaffffbbfffffc56ffff56fffc5ef",
  "ffedff6fcg31/ef6fe77fffcf7fffcdg18/6g19/eff7ffffd5ffeff9ffffa3ffffb9ffef89g26/67eg10/7",
  "effff7f5ffff9dff67eg23/afffe7bffffaa7ffeefffffee7ffaaabffffcg27/67cfff22effff3fbfffef7",
  "ffb39fff3fbg15/bfdfffafafffaff3g251/7dfffcf9ffff9dfffcdg24/bff3fffffbafdff7cdfff7c7fff",
  "39ffff3e3fffffffff7ff9fff9fffffefffffb3fffefd1febf9cfffcdffffff9f379g25/5f6fcf2f2285ff",
  "f2f9ffffffffbfb9ff37bg13/9fff9fffaba9g30/bf2eabg24/bfaedfffffff7ff6cffff7f5fff7f5fff6a",
  "fffffffdffeffff3f9fffffffffe6b3ffffff0ffffbfffff38fbffb8feffbg24/ef6fffcf6ff7ffffffcg1",
  "0/3ffaffbg12/1f3g11/aff3ffffff7ffbf7ffffffeffbbbff3ag26/6f3bff6fbabf7ffbfb6ffef7fffbf3",
  "g12/effag16/baf3g12/bfffffefffefafff8g25/efffefffffcg17/dg19/bfff9g11/bffffff73feff77f",
  "ffefffababbfabbbg30/7feff77ff7efffffe7ffffffffababg12/3fb3bfffababg15/bf1bffbd9bffff9b",
  "f77fbg24/3f73ff7f73d57ff7ff7ffff7fff7d1g27/bfbffffff"]

/-- Packed bitset 25 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask25 : Nat := sunMask% [
  "ffffffffefffffffffbfffffff77g28/afffafefffffffffeffffffff7g20/3f37ffffeg135/7ffff7g12/",
  "effeg59/effffffff7ff7g17/efffffedfeg17/efeeeg28/eefdffffffffeffeffeeg35/eg10/bbf9fffff",
  "9g47/bfbbffdfffdfffffdg25/bffb9fffffffffbffffffeffffeg11/afffff7g29/7eg11/eg10/bg29/ef",
  "ffffeeffffffffdg53/7g35/7fffff7g28/bdffffdffffbffffb9g31/bffbfdbffbg11/bg14/dg14/bbg18",
  "/3g12/afbeag31/afb6f7bffefbg27/7ffbfb7bfffffafffbfffffffdfffffffbg11/9fffdg37/9fffdg31",
  "/dfffdg19/efefffafffffafefafbfbbg26/bfabg12/efffffeg11/afffffffeffbffbfbbbfffefaffffbf",
  "fffffcfffffff6ffff5ffffffffefcg31/ef6ff77fffcffffffdg18/6g19/efffffffdfffeffdg11/dffef",
  "cg27/77eg10/7effff7f5ffffffff77eg23/efffeffffffaffffeffffffeffffbffbg32/67ffff23fffff3",
  "fbfffeffffb3ffff3g23/afffffeg254/7ffffff9ffff9dfffcg25/bg21/c7ffffbfffffe3g12/dfff9fff",
  "ffeg10/eff9ffff9cffffdffffffbfbfbg25/dfffdfbfbbfdfffbfbg10/bfffbfbg13/9fff9fffafa9g30/",
  "bfeeag25/bg14/eeg28/eg16/eeffffffff2ffffbfffffbafbffbag29/ef7fffff7ff7ffffffeg10/7g18/",
  "3f3g21/7ffff7ffffffefffffff7ag26/6ffbg14/6ffef7g54/bg45/eg43/bfff9g21/eg11/efbbbfabbg3",
  "3/eg24/bbbg12/bfbbbffffbbbg18/bffff9ffffffbg29/3ff3ff7ff3ff7ff7ff7ffff7fff7f3g27/bffff",
  "ffff"]

/-- Packed bitset 26 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask26 : Nat := sunMask% [
  "g364/ddeffeg14/cffeeg29/efdg14/eeg19/efffffffffdfffffeg11/bg76/bg24/bg10/bg127/7dg17/d",
  "g35/7g22/7g12/7fffff5g16/7ffffddfffbfbffff8dfffaffffff8g41/dbfffffffffbg17/effffffbfff",
  "fbbg18/bg16/9g35/8ffffffbg27/6ffffff9fffffabffffb7ffffd77ffff73fffffdfffff9fffdg37/9ff",
  "fdbg30/dfffdg19/efffffafffffeffffffffbg29/bffbfffbfffffefffffeg11/efffffffeg14/bbfffff",
  "bfffffd5g10/c5effffdffffcg31/efffef7fffffffffcdg18/6g22/7fffff5fffffbg11/9g51/7fdfffff",
  "dfff7g29/7fffffff7fffefffffff7fffafbg47/bfffefffff3g37/7g251/7ffffef9ffffbdfffcg25/bff",
  "bffffffafdfffedffffcffff39ffff7eg10/7ff9fff9fffffefffffbbfffffddfffffcfffcdffffffdfff9",
  "g25/dfffcg12/bg10/bfffffbg13/dfff9fffffa9g30/bffeag25/bffeg12/effffffdfffffdfffebg10/e",
  "ffffffbg10/ebbg11/bfffff3affffbag29/eg28/7g18/3g16/3g11/7ffffffeg53/effef7g21/eg19/7g1",
  "2/bfffffefffffffff8g29/efffffcg17/dg19/bfff9g19/bg14/bfbbffbbg58/bbg13/bfffbffffbbbg15",
  "/bf3g42/7ff3ff7fffdf7g10/7fff7f1g27/bffffffff"]

/-- Packed bitset 27 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask27 : Nat := sunMask% [
  "g364/dfeg17/cffeeg28/eefdffffffffeffeffeeg29/dg16/bg11/bg60/dffffbg24/dg139/dg53/7g11/",
  "7g10/7g12/7fffff5g28/bfffbfffffefffffaeg42/bfffffffffbg17/eg31/b7g11/ag35/affedfbffefb",
  "g27/6ff3fffdg17/dfffffffbfffffdfffff9fffdg37/9g35/dfffdg19/efffffefffffeg51/efffffeg11",
  "/eg35/dg12/7g10/dg37/7g10/dg18/7g27/dg12/7fffffdg33/7eg11/effff7fdffffddg39/bg11/effff",
  "fefbg33/7cffffbfffffffbfffefffff3dg288/7ffffff9ffffbdfffcg25/bffbfffffbffdfffedffffcff",
  "ffbdffffff7g12/9fffdg19/bffffbdffffdffffff9ff7dg25/5fffdfbffbdffff7fbg11/9g18/9fffdfff",
  "fff9g30/bffeeg25/bg11/7ff6effff7f7fff7f7g15/eg17/6ffffffff3ffffbfffff3bffffbbg58/3g18/",
  "3g23/7ffff7ffffffeffffbg30/7ffbfffffaff7ffffb6ffef7fffbfbg15/eg32/bg45/efffffdg17/dg19",
  "/bfffdg36/bbffbg42/eg17/ebg12/bg10/bg17/bg12/bff7g26/3ff3ff7ffbff7ff7fffffff7fff7d1g36",
  "/"]

/-- Packed bitset 28 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask28 : Nat := sunMask% [
  "g486/dfffff9g41/dfffdfffffffdfffdfdfffdg25/bffb9g19/bffbfffffeg41/eg59/efffffff7dg53/7",
  "g22/7g12/7fffff5g16/7ffffddbffbfbdffff9fffbbfffff99g30/bffb9dbffffbfffffffffbg20/bffbb",
  "ffffbbg13/dffbffbg11/8ffa8g31/8ff28f9g32/6ff9ff39ffffbaffffff7ffffdfffffffbg10/b9fffdb",
  "g36/9fffdbg30/dfffdg19/efffffaffefffffaafbffbg29/affbffabfffffefffffeg11/afffffffeg14/",
  "bag11/c5g11/5efffefffffcg31/efffef7fffcg25/6g22/7fffff5g17/dfffffdg45/7fdfffffffff7g37",
  "/7g11/7fffafbg33/7g13/bfffefffff3g37/7g251/7ffffff9ffffbdfffddg24/bff3fffffbbg10/7ffff",
  "f3bffff7g11/7ffdfff9g12/bfffffdg11/dg10/bg29/cg12/bg10/bfffffbg17/bfffffa9g33/eeg25/bf",
  "ffdg11/cg10/7fffff6bfffffffdfffffffff9g10/6ffffffffaffffbfffff3affffbaffffbg24/eg17/eg",
  "10/7g35/7g27/eg44/effef7g21/eg19/7g12/bfffffefffefffff8g25/efffefffffcg37/bfff9g18/77f",
  "fff7fffffffffbbbbffbbbg30/7g16/7fffffffffbbg13/3ff3bffffbbbg23/9bffffbbffffbg24/3ffbff",
  "7ff3df7g10/7fff7f7g27/bfbffffff"]

/-- Packed bitset 29 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask29 : Nat := sunMask% [
  "g366/effafbfffbd9fffbffcffeg29/affdg10/bfffag20/cffbg32/5ffeg50/5fffff5ffdg41/eg127/7d",
  "g17/dg23/dg11/7g58/7ffffdffffffbfff99ffffafbffff9g22/dffffffdg12/bfffffffffbbffffag11/",
  "8g11/9bg11/d5fff9fbfff9g11/e9g22/5d5g17/9g27/4g11/bb9ffffb7fffff33ffff33ffff3ffffffbg4",
  "1/bffffbg48/bffffffffeffaffaffeffeffaffbbg28/affeg14/efffffbbffffeffffffffag14/bbfffff",
  "bfffffd1fffffffffbf3affff9fff99g19/bff9f96ffbffafffbf3ffffffffddg19/2ffbg11/db9fffbb37",
  "ffffdaffdfb6g10/9ag23/bffffb6g11/bffffffff5fffffffdg33/7fbfffff7fffefffffff7g35/7g21/e",
  "fffff7fffff7g31/73fffb3fff3f3ffffffbffbfbffffbg19/bff3ffaffaff3fffbg16/7bbg33/ef7g245/",
  "d4ff7ff6ffef7efffffcff7dg19/dff7dd4ff7dg24/dg29/dfffeg242/bffff7bffbfffffabffffbg32/bf",
  "f7ffffffbfffffffaff2fffff3g14/bffeg17/2f7ffffbdffffffeg35/dffff9ffffffcfffdg17/d9g29/d",
  "g12/3ffff73ffbffffffffbff3bg31/7g11/7ffffffff7fffff3ffffffff7ff3g11/bbbfff3ffffffff7ff",
  "1f3g11/bffffbg24/17ff5df7fffbf7fffdffffbfffff7fdg27/bfbfff7ff"]

/-- Packed bitset 30 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask30 : Nat := sunMask% [
  "g366/effbg47/affdg14/eg20/effbg265/7dg17/dg35/7g58/7ffffdg16/bffffff9g29/dg22/bfffffag",
  "11/ag11/bbg34/e9g22/7f7g45/6g12/bffffff7fffff77ffff77ffff7g114/bffbffeffffffffbg29/bff",
  "eg50/bbg11/d5g11/7fffffdffffdg37/7fffffffffdg19/7g16/dfffff7fffffdg17/dg51/7fffffffdg3",
  "3/7fffffff7g47/7g21/efffff7fffff7g31/7g365/dg11/7g10/dg29/dg54/dg261/bfffffbg42/bfffff",
  "ffeffefffffbg17/eg17/effffffbg59/dg17/dg43/bfffffbffbffffffffbffbbg58/bg23/bbg16/bf7g4",
  "1/77ff7ff7fffff7fffdg10/7fdg27/bfffff7ff"]

/-- Packed bitset 31 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask31 : Nat := sunMask% [
  "g366/effag47/bffdg35/cffbg265/7g42/dg11/7g58/7g21/bg59/bfffffag11/bg11/bg35/eg98/3ffff",
  "7g54/bg53/bg17/eg62/bg14/bg14/bg13/5g17/dg29/d7g11/7g46/dfffff7g125/7fffeg43/7g21/eg43",
  "/77ffff7fff3f7ffffffbffbg29/7ffbffbff3g58/7g245/dg47/dg29/dg276/bffffffffbg11/bg35/7g2",
  "3/bg17/eg80/eg22/dg42/bg20/bg59/bg23/bg19/7g41/5g29/dg36/"]

/-- Packed bitset 32 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask32 : Nat := sunMask% [
  "g366/eg10/dg42/dg134/dg169/7dg53/7g58/7g21/bg59/bfffffag11/9g11/9g13/7g47/7g65/7ffffff",
  "7ffff7g120/bffbffeg77/bg14/bg13/5fffffffffbf7bffffdfffbg20/bffbg14/3ffffffffdg23/bg11/",
  "dfdfffff7g125/7g47/7g21/efffff7g37/7g365/d4fffff7ffff7fffffffff7g23/7g31/dg29/dg246/bf",
  "fff7g15/bg59/bg164/bfffffbffbg11/bg59/bg23/bg14/7ffff7g41/7fff5ff7fffff7g14/7fdg27/bff",
  "ffffff"]

/-- Packed bitset 33 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask33 : Nat := sunMask% [
  "g369/bg11/bffcffeg29/bffdg14/eg20/eg35/dg53/dfffffdg172/7g18/dg23/dg11/7g58/7ffffdg11/",
  "dffffbffffff9g29/dg22/bbffffag11/eg11/bbg16/bg17/ebg22/7g47/7g11/bbfffffbffffff77ffff7",
  "7ffff7ffffffbg41/bg71/effeffag50/efffffbg29/bg12/d5g11/7fffffdffffdg24/dg12/7fffffffff",
  "dg36/dfffff7g125/7g11/7g35/7g21/efffff7fffff7g31/7g365/dg11/7g10/dg23/ddffffdg54/dg303",
  "/7g17/eg23/eg24/bg55/efffdg17/dg43/7ffff77g11/bff3bg31/7g11/7ffffffff7fffff3g23/bbffff",
  "3g13/7g41/5ffffdg11/dg49/"]

/-- Packed bitset 34 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask34 : Nat := sunMask% [
  "g245/5fffff7fffffffffefffff6g25/7g21/6fffff7fffffeg19/dfffdfdffffffdfffddeffffffffdfdf",
  "fffffcfffeg28/cefdffdffffffffeffeeg19/efffffdfffddfffdefffffefffffbg10/bfbg57/9dffffbf",
  "bg22/9bfffbbbfffffbg125/7dg17/dg35/7g11/5g23/7fffff5ffff7g11/7ffffdfffffabfff99ffffafb",
  "fffa8g22/afbffffcg12/bfffffffff9fffffaabfffffffff8ffffffbffff9afffffff3fffd3ffffbb7ffd",
  "dfeffefbag26/6g14/3ffffbg24/6ff4ff3fff9bffffabffffa7ffffff7ffff7bfffffdfffff9fffdg25/7",
  "g11/9ffffbg17/3g12/dfffd9fffff9fffff7bfffbfefffffaffbffeffffffffbg29/bffaffbbfffffefff",
  "fbeg11/efffffffbfffffbfffbffffbbfffffafffffd1bfffbbbffbf3bffbf9fffb9g19/bffbf7ffffffbf",
  "f99f3ffffffffdddg11/bffffff3fffffffffdffffdb9ffffb3ffffb1ffffebffffa5fffff9g27/7b3fff5",
  "eg11/effff5fdfffdbdfff7g24/afffffb3ffffb3ffffeffffdfdfffafbg28/b3fffffffff8cfffffe9fff",
  "8fdfff191fffaag17/91g10/e7g250/e7fffee59ffffbdfffcg25/affbffeffaafdfffedffffc7fffb9fff",
  "fee7fffffffffeff9fff95fff9afffffa3dffffd4fffefcffecdffffffdff7dg22/7ff4fffcf4fffcg10/e",
  "cdfffffdg18/dfffd5ffffedffffff1fffbg19/bffeag19/bffebb3ffeffffffff1fffeffff7f7fff7f7ff",
  "f7bfffffffbffeff9fffbbg10/b7g120/bfffb3bfffb3ffffffaffbfbg30/bffbfffffabfbfffffaffaf7f",
  "ffbf3g15/eg19/b9fffb9ffffabbffffbffffff9fff9g19/bfffbfffffefffffcfffffff9ffffdffffd9ff",
  "fffbg12/bfff9g19/bfffbfbffbfbfffbfbbffbbg25/bffbffbfffffffffeg16/babfffffffffbffbfffbb",
  "fffbbbffffafffffff3ffff3g12/bff7g23/3f33ff1ff7ff9df7ffffdbffff7fff7d5g27/bffffffff"]

/-- Packed bitset 35 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask35 : Nat := sunMask% [
  "g365/deffffffffdg41/effdffdffffffffeffeg26/dffffdg27/bg65/bg163/7dg53/7g11/7g29/5ffff7",
  "g11/7g11/bfffbfffffefffffag43/bfffffffffbg17/eg25/7fffffb7g53/3ffffbg27/4ff3ffffbg11/7",
  "g18/dg47/dg35/dg23/efffffefffffeg106/5g11/7fffffdg42/7g10/dg18/7g22/7fffff7g11/7fffffd",
  "g33/7g17/7fdfffdfdg41/7g15/efbg39/8fffffffbfffffffff1f3g23/3g11/7g251/7fffff5bffffbg30",
  "/bffbffeffafffffffdfffffffffbfffffff7g12/bg16/3fffffdffffffdffffdfffffffff7g26/7fffff5",
  "g22/dg18/dffff7fffffdg33/eg26/bg11/7ffffffff7f7fff7f7g15/eg19/7g125/7fffff3ffffffeffff",
  "bg33/bfffffaffffffffeffef7fffbfbg15/eg25/dfffffbg65/dfffff9fffffbg45/bfffffffbfffbg26/",
  "bffbffbg28/bg12/bffffbfffffbg12/bffffbg15/7g26/3ff1ff7ff9ff7ffffdfffff7fff7f5g36/"]

/-- Packed bitset 36 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask36 : Nat := sunMask% [
  "g366/eg10/dg39/effdg134/dg169/7dg53/7g58/7g21/bfffffbg23/eg29/bg17/9g25/7g45/eg47/eg19",
  "/7ffffff7ffff7g107/7ffffffeg11/eg41/eg64/5fffffffffbf7fffffdfffbg20/bg26/dg37/dfffff7f",
  "ffff7g11/7g101/7fffff7g15/ag59/3f7g35/7g251/7g48/eg10/dg17/7g29/7fffffdg21/7g23/7ffeff",
  "fff4g22/dg29/dg246/bffff7g12/affbg44/bg16/7g41/dg129/bfffffbfffffbg26/bffbffbg38/bg26/",
  "3ffff7g15/7g23/3f7bff5ff7fffff7fffffbffffffff7f5g36/"]

/-- Packed bitset 37 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask37 : Nat := sunMask% [
  "g245/5fffff7g101/dffffffdffffdeg50/effdg41/dffffdg257/7dg53/7g11/5g29/5ffff7g11/7g21/b",
  "fffffeg53/bg17/eg266/efffffefffffeg106/5g17/dg72/7g22/7fffff7g51/7g17/7g43/7fffff7g15/",
  "ag41/ag17/7f7g23/7g11/7g255/eg38/efffffeffeg35/eg167/eg53/7f7g15/eg19/7g125/7fffff7fff",
  "fffeg44/affffffffeffeg49/dg129/bfffffbg32/bffbffbg41/bg23/7ffff7g15/7g26/bff1ffffffff7",
  "ffffdfffffffff7f5g36/"]

/-- Packed bitset 38 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask38 : Nat := sunMask% [
  "g366/eg50/effdg14/eg20/eg268/7dg53/7g11/7g23/7g22/7ffffdffffffbfffffffffaffffff9g29/dg",
  "12/bfffffffffbg17/ag31/bffffdg54/bg27/6g13/bffffb7g71/bg54/efffffaffbffeffffffffbg29/b",
  "ffafffbg53/bfffffd5g11/7fffffdffffdg37/7fffffffffdg19/7g16/dfffff7fffff7fffffbfffff7ff",
  "fff9g51/7fffffffdfff7g31/3ffffb7g15/afbg47/bfffefffff3b3ffffbg30/7g251/7g16/dg42/dffff",
  "dfffffdffffff7g29/7fffffd4fffffeg14/7dg25/5fffdg54/dg251/7g12/effbg42/bfffffffeffeffff",
  "fbf7g15/eg84/dg17/dg43/bfffffbffbfbfffbfbfffbbg58/bbbg23/bg12/7ffff3g42/7ff7ff7fffff7g",
  "14/7f5g36/"]

/-- Packed bitset 39 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask39 : Nat := sunMask% [
  "g364/ddeffbffffffffeffaefcffeeg19/effefddffbefdffffdffffcdfffeeg19/effbcffffaffffffeg1",
  "3/dfffff8ffbg44/bfffffdfffffdffffffffabfffffffeffffffffbefaffabfffffeg132/7dg41/dg11/7",
  "g22/7ffffffdg11/5g16/7ffffdd8ffbffcffb4deffa2fffff0g19/cffeffcfff4fafff2fbfff7g10/a3ff",
  "ffa6fdfff5dfffa6faffa3ffffbag16/bfffffbf7fffffffff28g22/657g10/8g28/6fffff64ffff21ffff",
  "baffffabfffff557ffff73fff75dffffd9fff57g36/9fffddg16/7fffff55ffffff5fffdg25/affaffeffe",
  "efaffbg30/efafffbfffffeffffeeffffafffffeefffffffefffeg10/bafffffbfffff55g10/45cfffedcf",
  "ffcg19/dff7f5ffffffefff6f7fffefcfffcdg16/c56ff7g13/dfff7f7fffff5dfffff7ffeff5ffffddg26",
  "/ef77g11/5ffffffff7fdfffefdfff6ffdffffdfffffffff6g11/6f7fffff7fff7fffffff7fffefffffff7",
  "g23/7fff7g17/ef7fff6g11/6g25/7g246/5ff7f77fff7f1fff7fdfff5g23/7ffff3ffdfff9f5fff5dfff7",
  "fffff39ffff75f5fff5ffff7df5fff1g10/33ffffffdfffff7ffff67ffff2fffff1g23/5dffff4g11/7g11",
  "/3fffff5fffffcdg10/3fffffadffff37g48/dffedf9fffdg11/effffedffffefffffedfdffeffdffecfff",
  "ff9g10/ebfffffffefffffffff4fefffafffff17g18/efff7fefff6fffff5f7fffcf6fffffffffd7ffff4f",
  "6fff57ffff6fffff1g11/37ffffffefffffffff7ffffe7g25/effffffff77fffff7fffffffeff677g12/ef",
  "f6f7fffeg17/7f7ffff9fffffffafffffbfffafffff8g19/efffffafffefefffcg17/dg19/efffdg18/77f",
  "f7f73ffffffffbbfbffbbg22/7f7ffffff7g11/7ffff7fff7fffff3fffff7f7ffffff3ff3bffffbbg16/bf",
  "7fffbddffff7g30/5ffff5fffff5dffffdffffff7ffff75g27/bfffffff7"]

/-- Packed bitset 40 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask40 : Nat := sunMask% [
  "g486/dfffffdg53/dg15/bg17/efbffbg139/7g113/7ffffddaffbffcfffcdeffeafffff9g19/dfffffdff",
  "fcfbfffbfbg14/abfffffffdfffddfffeefbffbffffffbg16/bfffffff7fffffffffbdg22/7dg11/8g34/6",
  "cffff3dfffffafffffbfffffd77ffff77fffffdfffff9fffdg37/9fffdg23/dfffffffdfffdg28/efffffe",
  "effffbg30/efffffbfffffeffffeeffffeffffffefffffffefffeg11/afffffbfffffd5g10/c5efffeffff",
  "fdg24/5ffffffefffefffffeg23/cd6g22/7fffff5fffffffffeg37/7g21/7fdfffefffffefffffffdg21/",
  "6fffffff7g11/7fffeg53/ef7fff6g11/6g25/7g246/5ffff77fffff1fffffdfffdg28/3ffffffbf5fffdd",
  "fff7fffff3bffff7ff5fffdffff7ff5fffdg10/3bffffffdg46/ddffffcg23/bg11/cdg16/adffffbg49/d",
  "fffdf9fffdg11/efffffdffffefffffeffdg15/dg10/ebfffffffeg11/eg47/7fffffeg17/6g28/7g21/eg",
  "35/7g17/6f7g21/eg17/7f7g12/efffffffffefffff9g29/efffffcg41/dg18/77ffff7g10/bfbffbbg22/",
  "7f7ffffff7g16/7fffffffff3fffff7ffffffff3ff3ffffffbg23/ddg35/5g10/ddg11/7g42/"]

/-- Packed bitset 41 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask41 : Nat := sunMask% [
  "g369/bffffffffeffeffcffeeg24/dfffbffdffffdffffcffffeeg19/eg15/eg13/dfffffdg53/dg178/7g",
  "113/7ffffddg10/5dfffeafffff1g29/5g11/7g10/a3ffffa6fffff5dfffeg12/ag16/bg17/ebg22/777g1",
  "0/eg34/6g12/afffffbffffff77ffff77ffff7ffffffbfff7g37/bg21/7fffff7g40/effeffeffeffbg47/",
  "efffffag42/55g10/55ffffefffffdg19/dffffdffffffefff6f7fffefcfffcdg16/c56g16/dfffff7ffff",
  "fddfffff7fffffdfffffdg29/7g11/dffffffff7fdg12/dffffdg21/7fffffff7g11/7g57/ef7fff6g11/6",
  "g25/7g365/dg10/77ffffefffff5g23/5dffff5g29/7fffffcg17/edg142/5fffffafffff1g23/7fffff7f",
  "ffff5fffffcg11/dfffff6g47/7g40/77fffff7g10/677g12/eff6f7fffeg17/7f7ffff9fffffffeffffff",
  "fffag37/efffcg17/dg43/7ff7f7g12/bffbbg22/7f7ffffff7g11/7ffff7fff7fffff3fffff7f7g16/bg1",
  "8/7ffffddg35/5ffff5fffff7g17/7g37/"]

/-- Packed bitset 42 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask42 : Nat := sunMask% [
  "g366/eg17/cffeeg29/efdfffffffffcffffeeg19/eg15/eg19/dg53/dfffffdg172/7dg41/dg11/7g22/7",
  "g35/7ffffdg10/bdffffabfffff8g29/cg22/bg17/ag11/bbg16/bfffffbg11/e9g22/7d7g45/6g11/baff",
  "fffbffffff77ffff73ffff7ffffffbg41/bg65/affaffeffeffaffbg30/eg11/effffeeg10/eefffffffeg",
  "14/bafffffbfffffd5g10/d5effffdffffdg31/efffef7fffffffffcdg18/6g22/7fffff5g17/dg29/7g21",
  "/7fdfffffdfff7g29/7f7fffff7g11/7g35/7g21/ef7fff7g37/7g365/dg22/9g23/ddffffcg53/adg209/",
  "7g35/7g57/7g14/eff6f7g21/eg24/bfffffffefffffffffbfffff8g29/efffffcg17/dg43/7ffff73g11/",
  "bffbbg31/7g11/7ffff7fffffffff3g23/bbg16/bf7fffbddg35/5g16/dffffff7fffff5g27/bffffffff"]

/-- Packed bitset 43 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask43 : Nat := sunMask% [
  "g378/eg35/dfffefdffffdffffefffffeg19/efffcg11/eg13/dfffffdg53/dg15/bg17/eg144/7g113/7f",
  "fffddg10/5dfffe2fffff1g29/4fffff3g16/a3ffffa6fffff5dfffe6ffffaffffffbg16/bfffffff7ffff",
  "fffff7dg22/75g11/cg34/64ffffaffffffaffffabfffffd57ffff77ffff5dfffff9fff7g37/9fffddg16/",
  "7fffff5dg10/dg28/efffffefffffbg32/eg14/efffffag14/eg27/55g10/d5ffffefdfffdg19/dff7f5ff",
  "ffffefff6fffffefcfffcdg16/cd6ff7g13/dfff7f7fffff5dfffff7ffeff5g34/77g11/7ffffffff7fdff",
  "feg13/dfffffffffeg11/7fffffff7fff7fffffff7fffeg55/7fff6g11/6g25/7g246/7ff7f77fff7f1fff",
  "7fdg32/3ffdfff9f5fff5dfffffffff39g11/5ffff7ffdfffdg10/33g257/7fefffafffff1g23/7fffff6f",
  "ffff5f7fffcg17/4fffff5fffff6fffffdg11/77ffffffeg51/7fffff7g11/77g21/eg17/7f7ffffdfffff",
  "ffeg15/dg31/efffdg17/dg19/efffdg19/7ff7f7g10/bfbffbbg22/7f7ffffff7g11/7ffff7fffffffff3",
  "fffff7ffffffffbffbffffffbg23/ddffff7g30/5ffff7fffffddg16/7g37/"]

/-- Packed bitset 44 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask44 : Nat := sunMask% [
  "64a04861efffffffff6fa06860a24f7fe65f7ca0f87fb159ffffff63a8486fa25c60a06865e64c74b048e8",
  "efe9fffffff3bf4871a1faefa0fc60a048f2226233fff3102045dfeeec10224fffffff5221405f2840ffff",
  "ff1320401f205f5464ec556644ffffff98afe9ffffff536468f52140ffffff50a1487f3151316ff1ffffff",
  "ffaff8a8225f6f6f5f3020503f2250ffffffabafd8afa8dca8a8ff65665f312250282f71ffffff6f24f821",
  "245fbf315362a272dceccceffffffdfddfffffffcceecfefefcfdcefcccffeccffffffffececdffddfcfee",
  "fecdeecedcecccddfffdffffffffeffcffffffcfecccccecccf37b71f37ff1f33bf5ff7d75f33b5fff7dff",
  "f37953fff951fffffff7fd55ff3b55f3f979f77f55ff3951fb3f71fffffff33d59f339d1ff3959f3b95144",
  "6c5f2b6fff0028542f6a62003f4f4f6c4f1028402f2c40ffffff5f7d550f28d4647cfccdeecc323a6a193f",
  "73ffffff436c49092f4f8fa8f9c0aa405931f999ffff1931fd5ff5fdffffff5f75ff1931ff1f31f9ffffff",
  "fb39f93ff3ff7dfdff7f77ff5f39f9g12/7b35f91939f9ff31f959f3f9g11/322fa662ffa6f22fa6f6ffe6",
  "f32fa622ffa62ffffff67fee72ffa763ffb7bf7fe6632faf2g12/67fe6e67ff66affb6262fb624ff54341e",
  "ff351b7576fe662ffffff4feecfffffffcfecceffffff8bacca0fff5600a4fa45f64ff4afc208af63fffff",
  "f43a44a01a46aafa66640af46c8a8dc99effdacf8df8fa8fccceedfdffddffaaafe8fa8dcffffffcba8dc8",
  "fb8dc88b8fcefeefeffffff88ag15/c9a8dc8fb8dcc8a9fccaa9c889eff988b9ccefabeff9bbdfcfedcfb8",
  "adc9ffe9f8g18/88f9e8cdefce9fadcc8aafedffffffcfadc889a9c8bfbffbccabf8446444476ffd4c6446",
  "ff6464f5f6cfff654f5464444f6444g12/4f645444646c456644546644ccefefffffff47644cg12/44ef44",
  "5c6444fdeffd7e6644ff6c64ffffff5f647f5c64f45f6f44ffffff5f76c45f74f45ef46c5d66f45c6c445c",
  "6f65ffffff7f644cdd6f4fff64c45cef4ff22a62016ff9666ef60f286055ff5f4ff44f57ef440f2058ffff",
  "ff432040ff215480206845f66c102052182f61ffffff432458012840ff227f50af40f9bffdc9fff9402ff4",
  "4f2ff0492fff4f6fff723ff24f6ff4ffffff677ff45f3ff5446ffcf56ff4502ff0682ff1ffffff432ff851",
  "2ff1cf2ff140aff0c8aae909fff10062458f227508224f4f664f98aac98fbac9ffffff0332410f26553f22",
  "6947666599bbd9082f61ffffff432f490322418f224140a241c8f8e8f7fff7f1f9751ff86210fa4ffffc4f",
  "50f8448ff84fffffff03f84f6ffa7e00ff6845fe4410f84008fff1ffffff67fefe01ff408ff84f59ff5151",
  "b55d117ff9d9bdddffffff13375f5f755f1175511fb159ffffff1331511f315533337bf57755113f511b3f",
  "75fffffff3377b1971539f3171ffffff402f49016ff101f454cface822266fcff46f1424c10f24c0ffffff",
  "133d51ffffff00246c456664102444f93f73ffffff432c48g14/a4505131fb117ff39139571f397399bbff",
  "5ffd5f113153ff3153ffffff1331739f3157f133fbddffdf1933d35d7f77ffffff53355b153953ff315351",
  "b153427052477ff34230564f7372f2b25f5f74dfd3335bff7fd2ffffff433052cff8de42307a6776565230",
  "524f3f73ffffff43345a53ff52cfb1524fbf52ddf9f98dfff99cf8cceffaebffffffcffccfdcfccc8fffc8",
  "fffffffff8c8effcdcfcfce8cdfefc9cf8d98cfff9ffffffcffcc8cdf8c89ff8c8cdf8c8ffffff676ff3f2",
  "326e3f6262a222ff6f676f36f26a2f2262ffffff232a6a6f6f7766666effffff3222622effe3ffffff6326",
  "6a33a362af2a6262a262ffef4475eff5fdecccffffec77e66f7ff44f77f4c47fe465ffffff77e4f47fe45f",
  "75e46c75e64475e445fdef6fffffff77e44c75e4f4fff44ff5e454"]

/-- Packed bitset 45 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask45 : Nat := sunMask% [
  "60a04861efffffffff6fa06860a24f6fe45f70a0f87fb159ffffff63a0486fa05c60a06865e64c70b048e8",
  "afe9fffffff3bf4861a1f8efa0f860a048f22262336ff3102045dfecec10224fffffff1021401f2040ffff",
  "ff1320401f205f54646c556644ffffff98afe9ffffff532448f12140ffffff50a1407f3151216ff1ffffff",
  "ffaff820225f6f6f5f3020502f2050ffffffabafd8afa8dca8a8ff65665f302050282f71ffffff6f24f821",
  "205fbf315162a272cceccceffffffdfdddffffffcceecfcfefcfdcefcccfecccffffffffecccdffdddcfec",
  "fccdeeccdcecccddfffdffffffffeffcffffffcfecccccecccf33951f37ff1f339f5ff7d75f33b5fff7dff",
  "f33951fff951fffffff7fd55ff3955f3f979f77f55ff3951fb3f71fffffff33d59f33951ff3951f3b95144",
  "6c5f236fff0028542f2a62002f4f4f6c4f1028400f2840ffffff5f7d550f2854447cfccdeecc323a62193f",
  "71ffffff432c49012f4f8fa8f940a8405931f999ffff1931fd5ff5fdffffff5f75ff1931ff1f31f9ffffff",
  "fb31f93ff3ff5df5ff7f77ff1f31f9g12/5b35f91931f9ff31f959b1f9g11/322fa662ffa6f22fa6f6ffe6",
  "f32fa622ffa62ffffff67fe672ffa763ffb7bf7fe6632faf2g12/67fe6e67ff66affb6262fb624ff54301e",
  "ff311b5572fa662ffffff4fe44fffffffcfecceffffff8bacca0fff5600a4fa45f64ff0af4208af63fffff",
  "f43a44a01a442afa66240af42c8a8dc89effd88f8df8fa8fccceedfdffddfbaaafe8fa8dcffffff8ba8dc8",
  "fa8dc88b8fcefeefeffffff88affdg12/89a8dc8fb8dcc8a9fcc8a9c889eff988a9ccafabeff9bbdfcfedc",
  "f98a9c9ffa9f8g18/88f9e8cdefcc9fa9c888afe9ffffffcbadc889a9c8bfbbfbc8a9f8446444456ff5446",
  "444ff6464f4f64fff654f5464444f6444g12/4f645444646c456644546444ccefedffffff47644cg12/44e",
  "f445c6444ddeffd5c6444ff6464ffffff5f645f5c64f45f6f44ffffff5f64445f64f45cf46c5d66f45c644",
  "45c6f65ffffff5f644c5d6f4fff64445cef4ff22262016ff16666f60f206055ff5f4ff44f546f440f2050f",
  "fffff032040ff215400206845f644102050082f61ffffff432458012040ff227f40af40d9bff9c9eff9402",
  "ff44f2ff0402fff4f6fff722ff24f6ff4ffffff476ff45f3ff5446ffcf56ff4502ff0482ff1ffffff432ff",
  "8412ff1cf2ff140aff0c8aac901fff10022450f227100224f4f664f98aac98faac9ffffff0322410f22550",
  "f226945664599bbd9082f61ffffff432f490122418f224140a241c8f8c8f7fff7f1f9550ff86000fa4ffff",
  "c4f10f8400ff84fffffff03f84f2ffa7600ff6845fe4410f84008fff1ffffff67fefe01ff408ff84f51ff5",
  "1513151117ff199b9ddffffff11335f5f755f1131511f3151ffffff1331511f315533337bf57755113f511",
  "93f71fffffff3377b1131519f3151ffffff402f41016ff100f4548face822266f4ff44f1024410f2440fff",
  "fff133551ffffff002468456644102440f93f71ffffff432448g14/a4505131f3117ff31131571f317399b",
  "bdf5ff55f113153ff3153ffffff1331531f3157f1317bddffdf1131535d7f77ffffff53355b113153ff315",
  "351b153423052437ff34230564f3172f2325f4f745f533153ff3f52ffffff433052cfb8de42307a4776565",
  "230524f3f73ffffff43345a43ff52cf31524fbf52ddf9f98dfff98cf8ccaffaebffffffcffccfdcfccc8ff",
  "fc8fffffffff8c8cffcdcfcf8e8cdfefc9cf8d98cfff9ffffffcffcc88df8c88ff8c8ccf8c8ffffff236ff",
  "3f222662f226222227f6f676f32f2622f2262ffffff2322622f2f7766666effffff3222622aff63ffffff6",
  "3266a232362af226262a2627fef4475eff5fdecccffffec77e66f7fe44f75f4447fe445ffffff77e4f47fe",
  "45f75e46c75e64475e445fdef6fffffff77e44c75e4f4fff44f75e454"]

/-- Packed bitset 46 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask46 : Nat := sunMask% [
  "effeffefefffffffffeffffcffeeff7ff7g10/bff9ffffff67feffeffefcffffffffe6ff76f7feg19/3f7g",
  "18/efbfffff9abffdfffffcffbfeg15/bffdffffffdfbfcfffffdffefffdg13/bbfedfffffffbfffeffffd",
  "g16/1df35fff3g11/eaff2dg18/affffffefffffaff8debefcff6ff6df37f2f2fefff3g13/5f7dg134/bg1",
  "2/bbf7fffffdffffdg18/5fffffffffddfffbbfffffdfdffffd5ffbff3fbfff3fffffffffdddfbfbg14/ce",
  "fddfafefff122fff7f7fff0f3fcf6fefcfffffffff3ff7ffffff5f7ddfafb9de7ffdffefefce32bbfefbbf",
  "ffffffff537ddf9bffdg26/bf3g17/7g13/dfffffffbfbg41/7g147/7fff3ffffff6feffeffffffeffeeff",
  "fffffffeffeffffffefeeefffffff3efefb7ffffff6eff2g12/77fffbb7g17/bf9df9g16/edfffdg28/cdf",
  "9fffff9bf9ffeffefeg24/dbfbdg133/dg31/75dfffffffff7ffdg12/dffdfdffffff5f77fff7f7f7g12/7",
  "777g33/eeeffff6ffdffffffff64g22/76cffffcfdfef5edfffff7g11/5ffffffff64dfff7fdg17/efffef",
  "fdffeffffffffcffffdfffffcfffffffffbg11/efcfffbfdcffffedffffffffafffffbfedg31/9ffffedff",
  "fb632ff7ff6ffecfffff6f7g11/6ff6ffffff677fffdfbg11/6fff72aff2fbbfffffffff432ffeg18/cffe",
  "ef2ffff17ff7ffefffff4fffcf6fffcg12/9ffffff5ff3dfcffedf3ff3fb4ff7e5bffffbfffff3ffffff4f",
  "ffc9fff3dg20/7fff7f3fff77fffff9fffcfffffcg19/43ffcfeffffeg10/cf76fffefafffbffffff67fff",
  "ed5ffdg133/efffff3f7ff33ffff7ffffff3ff6g16/2ff7ffffff7g11/afffefff66e73fa6g14/6f2ffbg1",
  "8/d9ffff15fff39bb9ff7f7fffbffbg16/3ff3fffffff333ffbfb9dffbfbfbffffff3fb3f3g13/335dbdf7",
  "fdg13/eeffff6f7ff3g14/baff7f7eg10/7ff6g19/afafb6f7ef7ffffffffbff3fffffff33efaf3g16/ddf",
  "dffaffffbdefcfdg29/cfffffffffccffffddcfffce9cg10/bfffff9ffffffdffdf9dfffdg19/676ff7f67",
  "7ff7f6ffeff6g17/6ff6ffffffffeeffefffff76ffeg14/effefffffff6776eef7f7g18/df75fff5ffecfd",
  "ffffff7fe6g19/5g24/7fe6ddffeeg14/7ff4dcf5g16/"]

/-- Packed bitset 47 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask47 : Nat := sunMask% [
  "g78/7g47/bg19/bg27/dfbfdfffffdg32/bffffffffdg19/3ffff3g48/bffbffbg11/3ffff3g184/dg18/7",
  "g14/bbg19/3fbfff3g15/bg17/dg24/dfffffdg12/7g10/dg17/dff3g17/3fffffbffdg260/7fff7ffffff",
  "7g47/7g12/7fff7g13/7g25/9g20/dfffdg29/df9fffffbg35/dffbdg166/ddg28/dg19/7g13/7g55/dg22",
  "/7fdffffdg25/7ffffffff7fffff7fdg41/dfffffdg23/dfffbg23/bg207/5fffdfdfffdf3g11/bg17/dff",
  "fffffffdg20/7g10/7fffff9fffdfffffdg19/53g20/dffffffffbfffbfffffff7ffffdfffdg139/7f7ff3",
  "g12/7g73/3ffbg19/bffff37fff3dffdffffffffbg30/33bffffb9fffffffbffffff3ffff3g13/33ffbg89",
  "/bg14/bffbg31/dfdffbffffbdffdg42/dffffddg37/dfffdg19/777ff7ffffff7fffffff7g17/7ff7g18/",
  "7g36/7g92/dg26/5g16/"]

/-- Packed bitset 48 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask48 : Nat := sunMask% [
  "ffffffffeg17/eg47/eg57/bbbffdfffffcffbfeg25/dfbfcfffffdffefffdg13/bbfeffffffffbfffefff",
  "fdg19/35fff3g12/bfffdg37/beffff7ff7df3ff3f2fefffbg13/dffdg134/bg12/bbg12/dg33/bbffffff",
  "fdffffffffbffffffffbg30/cffdffafefffdfbfffff7fff2f3g27/5f7fffafb9ff7fffffefefffffbg297",
  "/6feffeg30/efeeefffffff3efffbffffffffeffbg12/77fffbbg20/9dg18/edfffdg28/edf9fffffbg35/",
  "dfffdg196/dffffffff7f7g65/7g35/7feffffffffeffeg27/6g25/eg18/dffffdg29/cfffffdfffffeg17",
  "/eg32/9ffffedfffbebbg39/efffffdfbg16/aeffafbbfffffffffcbag21/cfffeg13/efffff4fffcg25/d",
  "fffdfcfffff3fffffffffefbg17/4fffffffffdg20/7fffffbg10/9fffcg25/e3ffefeg15/cff6fffffag1",
  "0/e7ffffdfffdg139/7f7ff3g12/7g29/7g11/bfffefff77f73fb7g16/affbg18/dfffff1ffff39fb9ff7f",
  "7fffbg31/33ffffb9fffffffbffffff3fb3f3g14/35fbg18/eeffff7f7ff3g55/afffb6f7ef7g11/7g13/7",
  "g16/dffdffefffffdffcfdg39/eeffffddfffffefcg10/bfffffbg16/dg19/efeffffeffffffeffeffeg30",
  "/effeffffffeffeg14/effefffffffeffefeg22/df7ffff5fffcfdg54/7fe6ddffeeg38/"]

/-- Packed bitset 49 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask49 : Nat := sunMask% [
  "g44/bffbg84/bbg12/bg17/bg19/dg32/bffffffffdg19/35fff3g12/bg22/bg12/bff9dfbfffffffffdf3",
  "ffff3fffff7g13/5ffdg148/bg12/dg33/bbg25/bg13/bg22/bfffffdfffff7fffff1f3fff7g23/5f7ffff",
  "fffff7g29/df7dff9g275/7g47/7g16/7g19/7g19/bffbg17/dfffdg29/df9g41/dfffdg165/7dg29/dg10",
  "/7g77/7g23/7fdffffdg34/7dffff7g43/dfffffdg23/dfffffdg56/bfffffdfffbfbg10/dg35/dfbg16/b",
  "fffbfbbg61/df7g23/dfffdfdfffff3g11/bg17/dfffffffffdg20/7fffffbffff7fffff9fffdfffffdg19",
  "/53g20/df77fffffbg11/7ffffdfffdg144/3g12/7g19/bfffffffff7g19/7ff7g23/bg24/3ffff39ff9ff",
  "7fffffbg22/bffffffff3bffffb9fffffffbffffff3ffff3g14/3dg26/7f7ff3g55/bfffbff7ff7fffffff",
  "fbff3fffffff3fffbf3g22/bffffbdffdg47/ddffffffbg34/dg139/7ffff7fffdg60/dg22/dg20/"]

/-- Packed bitset 50 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask50 : Nat := sunMask% [
  "g54/77g23/7g23/3g22/bfffffbbbg11/bg31/dg26/bbg10/bffffffffdg19/37fff3g12/bg35/bffbffbg",
  "16/3g179/dffffdg18/dfffffffffdffffbbfffffffdg11/bg17/dfffbg17/ddffffffffbbg11/3fdg15/7",
  "ff7ffffffff7ddfffbbfffffdffffffdff3bffffbbg80/dg199/7fff7ffffff7g47/7g12/7fff7g12/77g2",
  "3/bf9dg19/dfffdg28/ddf9fffff9ffdg32/dbfbdg177/7ffdg17/dg17/7g12/777g77/7g20/7g20/7g49/",
  "dg29/dfffbg17/bfffffbg200/dffffff5ffbffdfffff3ffbfbfffff5fffffbg12/5ffff9fffbdg20/7fff",
  "7fbffff7fffff9fffdg25/53g20/dff7fffffbfffbfffffff7ffffd5ffdg157/3g49/7ff7ffbg15/7f3ffb",
  "g19/9ffff15fffb9bb9ffffffffbg30/33bffbfbbfffffbfbffffffffbff3g13/33ffbdf7g21/7f7ff3g32",
  "/7ff7g23/bff7ff7ffffffffbff3g33/dffbffffbdffdg31/dg10/dffffffdfffdg19/bg12/dfffdg19/77",
  "7ff7ffffff7fffffff7g17/7ff7g18/77g35/7g20/dg10/dffffffff7g22/dg28/ddg18/7ffffdg18/"]

/-- Packed bitset 51 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask51 : Nat := sunMask% [
  "g135/cdddfeefcfeg28/dfecdfdfeddfdefffdg13/eg13/efffdffddffffffffefdcff35d5f1fff7g13/e2",
  "g28/bafdffffffffeffffff66dffffffffabg16/dffdffffffff6eff7ddfdddeffffffffddfffffffceefe",
  "g28/cefdffdffffffffefeeeefdfdddg26/efffddffddfbfbf9fffffffbfbfdffffffffbfdg52/bf9fbbg2",
  "0/9ffbff9ffffdd557dff3b7fffdbfdffbfffff373g33/1f39ff77g11/3bffffb3g23/bfffd5ffff5dfdff",
  "ddffffdffdfdg39/dff7fffff7fffff7g29/5ffffdfffffffdfffdg11/bfbfbfffffeffffffeg29/eg12/b",
  "fffffffffbg17/eg20/7ff5d3d1fff3fbffdfefeefag36/3fffdf36fffag11/bfbefebffffff47e4ffb3ff",
  "fbfffffe55ffd7f9bfdfddg10/cfbffecfffdg25/ebbfffcfffff8g35/d9ffdfffbffecdfffeg120/757fd",
  "5g17/df7ffdg31/7f7ddg11/ddg18/7f7g15/75ffd5fffff7g10/eg40/7effffffffeffeffff7g39/effff",
  "fbbbfbf96ffffeffffffbff9g32/6dcfff29dfffffebfffffffdf5d7fa2feffffffffbf7fffd3ff1ffffff",
  "fcefcdf9bffdf9fffbeafffecfaff8g30/efffffdfbfffcefffcfffffff9bff9faaffbffffffdbbfffd9bf",
  "ffffaff9dceffcg127/7fffffbf9ff9fffffd6ffcg25/a3fbffeffaffd6ffefffffcff1fbdffeg11/7feff",
  "93ffdg133/773fff776ff3bg11/762g27/373fffffffff37ffeeff77f7f7f7f7g14/aeg19/6g120/dff9fb",
  "7f7ff3ffffffeffffag39/8ff56fffe6f7ef6f3f9fbg12/577cff57fff7ffbffafffffffff9f9fffffbfff",
  "8fcfffeg35/eeg11/eefffffcfdffd9fffffbg13/dffdffffffffdffccffffffefeffbfafbfeffeffaaebg",
  "28/bfbffefeffffeffeeg13/effebffffffebafffbbbffbffaffaeeefeeffffff75fff7g42/7ff5fffffff",
  "f77fffd7ffff7f5f5d5g18/7ffff7fffffff5ffd5"]

/-- Packed bitset 52 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask52 : Nat := sunMask% [
  "g135/dffdffffeg30/dffddfdffddffeg35/dffdg16/5dff5fff7g14/6g28/beg10/effffff67dffffffff",
  "ag17/dffdg134/bfbg11/bg10/bfdg91/dffdffbfffffdfffffbfffff3f3g33/1f39ff7g13/bfffffbg50/",
  "dg113/bfbfbfffffeffffffeg42/bfffffffffbg17/eg38/efeefeg36/7fffff76fffeg24/77g23/9ffdfd",
  "dg10/cffffecfffdg25/ebffffcfffff8g35/d9ffdg134/5ffdg23/dg33/7dg13/dg100/effffffffeffeg",
  "50/bfffffdfffffefffffffff9g34/cfffffdfffffebfffffffdffdffaffeg14/dg17/9fffffdfffbebfff",
  "eefaffag30/efffffdfbg16/9bffbfabg16/9g143/7fffffbffff9fffffdfffcg25/e3ffffefffffd6ffef",
  "ffffcff1ffdffeg11/7ffff93ffdg139/7f6ff3g12/7g29/7g15/eeff77f7fff7g16/ag147/7f7ff3g55/e",
  "fffe6f7ef6g25/7g19/9fffffffbfff8fcfffeg35/eeg12/efffffcfdffdffffffbg16/dg19/efeffffafb",
  "fefffffaafbg28/bfbffefeffffeffeeg13/effebffffffebafffbbg22/75fff7g45/dg14/7ffff7fdfddg",
  "37/"]

/-- Packed bitset 53 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask53 : Nat := sunMask% [
  "g135/cffdffeg32/dffcfffffdfffeg17/eg13/efffdg19/5fff9g17/e3g29/ag10/effffff67g39/eefff",
  "ddfdffeffffffffdfffffffffeg31/cffdffdg59/bfffffffffbfbg65/bg28/bg130/dffffddg52/7g11/7",
  "g29/5g32/bfffffeg59/bg17/eg160/bg35/bg46/9ffffffbffffdg125/5g23/7g36/7dg113/7fffffffff",
  "efffffff7g45/bfbfff9effffeffffffbg41/2g16/df5fffeeg16/dg11/ceffffbfffffbffffeaffffffbg",
  "33/efffffffbg22/aeg16/bffffffefffffeg130/7fffffbfbffbffffff6g28/efffffeffafff6g11/1fbf",
  "ffeg11/7feffb3g137/7ffff77g18/6g27/7f7g17/77fff7f7g16/eeg140/dfffff7g11/eg44/8ffffffff",
  "6f7efffbfdg14/dffdg99/dg23/dg11/dg10/efeffffafbfffffffffebg30/bffefeffffeg17/eg10/ebaf",
  "ffbbffffffbg15/75g49/dffffffff77ffff7ffffff5f7g20/7g17/"]

/-- Packed bitset 54 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask54 : Nat := sunMask% [
  "g135/dffdfeg33/dfedffdfedfffeg35/dg19/5fff5g18/3g28/bag10/effffff67g165/bfbfffffffffbf",
  "bg10/bg54/bg164/dfffffdg53/7fffff7g62/bfffffeg59/bg17/eg147/dg12/bg34/bbg46/9g137/5g58",
  "/7f7dg123/eg53/bfffffdfffffeg65/dfffffeg11/bfffffdg17/9fffffdffffebffffefag33/efffffdf",
  "bfffdeg11/9fffffaeg16/9g143/7fffffbffff9g35/e7ffffefffffd6g11/1fffffeg11/7ffff9g138/7f",
  "fff77g16/7g29/77g18/77fff7f7g16/eeg140/dff9ff7f7g54/8ffffffff6f7efffbfdg14/57fdg99/dg4",
  "6/efeffffafbffffffffbfbg28/bfbffefeffffeg17/eg10/ebafffbbg73/dg14/7g47/"]

/-- Packed bitset 55 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask55 : Nat := sunMask% [
  "g135/cffdffeg32/dffcdfdffddffeg31/efffdffdg11/dffff5fff5fff7g14/2g29/ag10/effffffe6g10",
  "/bg28/eeffffdfddfeffffffffdffffffffdfefeg28/eefdg49/eg10/bfbfffffffffbfbg10/bfdg52/bfb",
  "g26/bffbg132/ddg52/7g41/5g12/dg15/bfffbfffffeffffffeg42/bfffffffffbg17/eg23/7fffffff3f",
  "fffffeffefbg42/3ffffbg11/bg12/7ff7ffbg24/dg10/dfffffdfffdg37/9g35/d9ffdffffffffdg125/5",
  "ffdg18/dffffdg33/7ddg11/ddg18/7f7g19/dg58/7effffffffeffeffff7g39/efffffbfffffdeffffeff",
  "ffffbffbg32/6fcfff2fffffffebfffffffdffdfff6feg14/dg11/cefcg248/7g10/9fffffdfffcg25/aff",
  "fffefffffd6ffefffffcff1ffdffeg11/7ffff93ffdg134/7g24/ag27/3fbg13/effff7f7f7f7f7g14/aeg",
  "146/7ffff3ffffffeffffbg39/aff76ffff6ffef7f3fbfbg15/eg31/bg46/eg18/dfdffdffffffbg13/dff",
  "dffffffffdffdfffffffefeffbfafbffffeffbbfbg30/bffefeffffeffeg14/effebg12/bbbfffffbffbg1",
  "3/dg46/7ff5ffffffff77fffd7ffff7fdffddg34/df"]

/-- Packed bitset 56 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask56 : Nat := sunMask% [
  "g122/2f6f77ffffbbffffffefff7f2f6fffffffff6f4fffbfffffffffdbafcf5f3f5f76ffeg14/bafeffff",
  "ffff37ffff5ff5g15/717f35eg15/bf6f7fffffffbfeddf3fe7g10/efdfffffffbeffff7f677f3ff37f7eg",
  "17/57f5g134/bfbfffffffffbfbg10/bfdg10/dfffffdg16/bbg16/bg22/bg16/cf6dffaf6fffcfffff7f7",
  "bff2f3fff4f6fffdf7fff3ffdffffffff5f7fff2ff9ff6fffffefefffffbg41/7fffdfffffdfffff7ff7g1",
  "0/77ff5f77fffff7g20/7fffff7f7g57/bbfbff3ffa7fefffef6ffe6fffffff3g12/7g10/3fff7fffffff7",
  "ffeg14/effefff7ff7g17/7g13/6feeffffffff6feeg10/eeffffffffefeeefffffff6effff6fff6fffeg2",
  "2/7g19/9ffdg11/affaffdfffdg10/ag14/effeff8g11/effeg26/dfffdg135/7dg28/7d7f7fffff7ffdg1",
  "4/7f7d7fffffff7f7fffffff7g39/ef6g15/ef7fffffffffefffffeg19/effffffffeff6g11/7g15/effff",
  "fff7g17/6g17/7g11/5fffffcg17/4fffff5fffff6g11/7fffffeg32/9bfffedffffebg10/dfffffdfffff",
  "ff3fff7fefffffffff677fffdfbfffc6g11/0afffeaag33/efffeg10/bffefffffffff4f6ff64ffffaefff",
  "feg11/35fffffff7fff7ffff66fffffdf6fffefffffff6fffffffff5g13/dbfffff7fffffbffff3fff7f1f",
  "ff4fffff4f5fffcg13/43ff4f6fff7f12ff6fffff4f10ff4f6eg10/67ffff9fff5g135/2f6f7f6g15/7fff",
  "7ffff6ffff26ef7fa6ffffffff7fff7fffffff7fffffff666f7fb7g16/ag21/df71ff1fffff9fffff3f3dg",
  "14/7f75fffff5g10/33ffff39g14/1fb3g14/5f35g20/cef9ff6f7fffcefcg17/effff3b7g31/6f7efffff",
  "fff6fbfffffffff533cffd7g19/dg11/cfffffeg17/ddg16/efffffddfffffeg10/dg17/dffffffdg19/ef",
  "effffefbffbffaffffefffffffffbffaefffeefffffffffbbaffeffffffeffeg14/effefffffffebaefffb",
  "g20/6f7feffffffcg20/7ff4df7ff4g10/eeg14/7ff75fffeccg37/"]

/-- Packed bitset 57 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask57 : Nat := sunMask% [
  "g184/dg38/dffdg19/35g16/bf7g45/7f777f3ff37g20/57f5g148/bg12/dg51/bg22/bg16/df7dffbffff",
  "fdfffff7fffff3f3fff7g23/5f7fffffffff7g13/bg41/7g30/7g40/7g57/bbfbg108/7g13/7g11/7g35/7",
  "fffff7fff7g26/7g19/9ffdg17/dfffdg31/bg41/dfffdg135/7g29/7d7g28/dffffffff7f7fffffff7g10",
  "7/7g11/7g23/7g17/7g17/7g11/5g23/5fffffdfffff7g11/7g38/9bffffdfffffbg10/dg29/777fffdfbf",
  "fff7g11/1bffffbbg61/df7fff5g23/5g23/dg13/7fffffffff5g20/7fffffbffffffff7f9fffdfffff5g1",
  "9/d3ff5g17/5fd5ff5g14/7ffffdfff5g135/7g21/7ffffffff7g10/bfffffffff7fff7g15/777fffbg39/",
  "dfffff1fffff9fffff7g37/33ffffb9g14/1fb3g16/35g26/7f7g63/7f7g11/bg10/33ffff7g19/dg11/dg",
  "65/dg17/dffffffdg139/7ffffffffdg56/7ff75ffffddg37/"]

/-- Packed bitset 58 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask58 : Nat := sunMask% [
  "g140/eg17/eg28/eg54/73fff7g18/7g11/eg17/eg10/effffff67fffffffffeg169/bg10/bg246/7ff7ff",
  "7g26/7fffff7g62/bfffffaffffffefffffeg64/eg38/efeeffffffff6ffeg32/7effffeg30/7g55/eg17/",
  "eg184/7g59/7g115/effffffffeffeg107/eg11/eg17/eg32/bbfffefffffebg40/efffffffbfffeeg11/b",
  "fffffaag51/efffffffffef6fffeg31/7g21/efffffff7g30/7fffffbffffbfffffbfffeg25/e7ffefefff",
  "fff6ffeffffffff7fffffeg10/e7ffffbg145/eg15/7ffffffff6ffffe7g14/7g19/77g22/eg144/bff7f7",
  "g24/effff7g33/6f7eg20/777eg35/efffffeg35/eg12/eg55/efeffffefbfffffag33/bfaffeffffffeff",
  "eg14/effefffffffebaeg56/7ff7g32/7ff7g44/"]

/-- Packed bitset 59 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask59 : Nat := sunMask% [
  "g126/77g12/efff7f6g11/6g27/7g30/7fffff7g18/73g22/7g11/eg17/eg17/67g28/7g150/bg87/bg138",
  "/7g29/77ffff77g26/7fffff7f7g60/bg12/effffeeg20/7g43/efff7g34/efefffffffff6feeg32/6efff",
  "f6g30/7g19/bg14/eg20/ag14/effeffbg181/7g175/effffffffeffeg107/eg29/eg32/bbfffeg31/bg15",
  "/efffffffbfffeeg11/bffffeabg51/efffffffffefefffeg49/6fffefffffff7g24/bfffff7fffffbg10/",
  "bfffeg25/e7ffefeffffff6ffeffffffff7ffffeeg10/e7ffffbg145/eg15/7ffffffff6ffff66g14/7g19",
  "/66g22/eg147/7f7fffeefeg17/effff3g45/6g12/77efff7g31/eg41/eg12/eg184/eg40/eeg14/7ff7g4",
  "4/"]

/-- Packed bitset 60 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask60 : Nat := sunMask% [
  "g148/eg25/dfffcfffffdffeg20/eg14/dffdg16/1ff35g16/bf6g29/efffffffffbeffff7f67fffff3fff",
  "eg17/dffdg134/bfbg11/bg12/dg51/bg39/dffdffafefffcg11/2f3fff6f6g33/6fffffefefffffbg172/",
  "bfbg12/effffeeg64/eg38/efefffffffff6ffeg32/7effff7g30/7g19/9ffdg17/dfffdg25/effeffag41",
  "/dfffdg166/dg26/7f7dffffffff7f7g103/effffffffeffeg107/cfffffdfffffeg17/eg32/9ffffedfff",
  "febg40/efffffdfbfffceg11/9bffffabg51/efffffffffcf6fffeg23/dfffffff7fffffffffefffffdfff",
  "ffefffffff6fffffffffdg20/7fffffbg10/9fffcg25/e3ffefefffff92ffefffffcff1ffdffeg10/e7fff",
  "f9fffdg139/7f6g15/7ffffffff6g20/7g19/77ffffbg17/ag21/dfffff1g49/33ffff7dg16/b3g16/3dg2",
  "6/7f7g24/eg38/6f7eg21/77efff7g19/dg11/cg41/eg12/eg10/dg24/dg19/efeffffefbg39/bfaffefff",
  "fffeffeg14/effefffffffebbefffbg22/7ffffffffcg40/eeg14/7ff7dffffddg37/"]

/-- Packed bitset 61 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask61 : Nat := sunMask% [
  "6ff2ffefeg15/76e6g27/3aaffefaafff3f1fff7e6ff76b3fffag11/3ffff73b1ffffecff62a2ffffffffb",
  "ffffb9ab8ffdfffeebebaeg25/9bb8cf9ff8dffefdg15/bbfebfffffffbfefafff9dfffffffdabbff7ff5d",
  "f35fff7g11/eaef6dg26/bffffbffddfb8fdff65f6dfbff6f6fag10/7ff4fffdfddffffddff2f6ffdcfcdf",
  "effffffffdffffffffcceeeg28/eefdfffdffffefecdeeceg20/effcfffffffffcceddfffffbfbffffffff",
  "fbbbfdffffffffbbdg28/dffffbbddfffdfdffffddfffbfbg15/dfdfffbdfffb9d9fbbfffcffcffafefffc",
  "23fffaf6fffae3g27/df7dff9f28ffe4fcffedeffff23efffb3g23/a9ffc1aafffffffffdfffffff7fdg45",
  "/7fffdg31/7fdg13/df7g13/babfaffbfffeffffaeg31/bffafebffbfbfffeeebbfag17/efefffffffffbg",
  "15/7fff377ffff6fefeeg36/2ffff636f6fafffffff6efe2feg10/77f7fb3ff7ffffeeee6feffff8f8dffd",
  "ffffaef8fffffffeccfedg25/cffcdf9fffdf8afcfeeffefefffffffbg16/d9f9dffffafeccg10/cdeffd8",
  "ab9fcefafeffdbbdg37/abfbeacdefceffefeefabfefffffffcffdf8b9b9dffffffbccfbff65ffcf676fff",
  "6f7df6ff7feef7ffcg31/7f7df565ffef756ffcff6fe6g12/676ffeg13/5eg11/effdfefefeff7ffdg32/7",
  "6effffffffef6eeff67f6fe6eeffe7fefffffffff64fcfffffffffeccfceffff2faeff56ffdf6feffffbfe",
  "9f5ffdg26/765cfff25ddfff1e9fff6fdfa22fffa3feg14/539ffffaefff0ag123/cffaff0ffff14f72ff8",
  "f2fff4f26g26/4f32ffcfeefd3ff3fb4ff7f5bfbffbff7ff3ffffff4f2ff95ff3ffffaafd4fa2fffffffff",
  "7fff7fbffff9fffebd6ffcg25/a3ffefeffffeffffffd5ffccb2ffe2fafff3ffffffe7fffe91ffdfffffcf",
  "ffffffddffff377ffbdffffdffffff1737dg25/573bdf9fbbddf3f3fbfff7d5333ff3fb3g15/b9ffdfffbb",
  "f9ffffff7g11/7ff7f7ffafea3faeeg25/3fbfffffffff7ff6ee7f77f77f66e6g14/aefag14/a6ff59ffff",
  "157ff39bf9ff9fbffb9ffbg26/b333ffdf75f7f1f3fbffffff7f33f3g13/335fb1539ffffbffbf1b3fffff",
  "fff777ff3ffffff6f7ffaf6bag26/63faffffffff72fafa677ef6f3fbfbg18/77ffffffbbfa6fbfffdff9f",
  "faffffb9ef8feg39/dcffffddcfcfcffcdfffffefefbfffffbg12/ddf9dffff8ffcdfaffffffff676ff3f6",
  "76fe3f6feaaeaag26/636affefefff66f6eeg13/effebg12/33b3ffffaaeag13/deffdfffcfcffffff7fe6",
  "g26/77e4ff7ff5ff77f6fe75e6d4ffeeg21/5f5fffffffff7e6ff"]

/-- Packed bitset 62 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask62 : Nat := sunMask% [
  "fffbffeg17/7ff7g27/3fbffeffbfff3f3fff7f7fff6f7fffag16/73f3g20/bfffffbfbbffffffeeffbaeg",
  "25/dfffdffffag22/bfeg10/effffffdg19/35fff7g11/eaff6dg26/bffffbfffffbaffff67f6dffff6f6g",
  "15/effffffdg134/bg12/bbg11/bdg33/bbg12/dg28/bg17/effffeffff23fffff7fffff3g29/7fffffaaf",
  "ffefeffffeffff2befffb3g23/eg24/7fdg81/7g147/7fff3ffffff6fefeeg36/affffe36f6fag24/77f7f",
  "f3ff7ffffeeeefffffff9fbdffdffffaefafffffffecffedg29/dfbfffff9bg34/d9fbdffffefeg138/7f7",
  "ff7g47/dg11/dfffff7g12/7f7g34/effffff7g35/77fffffffffef7effff7f7ffffffff7g11/67g12/edg",
  "14/6g47/7fffffag17/afffffbg17/7g147/7ff7g38/5ff3ffdfffff3ff3fbfff7f5fffffbg12/5fffff7f",
  "f3fffffffdg13/7fff7fbffffffffefdfffcg25/b3ffffeffffefffffff7ffcff2ffeafag11/7ffffd7ffd",
  "fffffeg139/7ff7f7ffffff3ffeg26/bg15/ef7f77f7ffe6eg15/ag22/9ffff35fffbbbfbffffffffbffbg",
  "26/b333fffffffff3f3fbfffffffff7f7g13/337ff3f7bg20/777ff3g15/ag27/bfbfffffffffafaff677e",
  "f7g35/efffffffffbffbfffff9eg44/dffffffffeg34/dfffdg19/676ff7f677ff7f6feeefeg28/77fffef",
  "efff76ffeg14/effeg14/7f7ffffffeeg21/efdffffff7fe6g26/77f7g14/77e6d5ffeeg38/"]

/-- Packed bitset 63 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask63 : Nat := sunMask% [
  "g131/bdffaffdfffeebfbfeg25/9fbacfdffadg21/bfebfffffffffeffffffdfffffffffbbfffff7dff5ff",
  "f7g11/efff6g27/bg11/efffffff6dffff7f7g31/2f7fffdffdfeg17/cfeeeg28/eefdg11/effeeeg20/eg",
  "14/efffffffbfbg11/bg11/bdg52/bg28/bffffbbfffffffffbfeffff2ffffbfefffbf7g27/df7fffbf3bf",
  "ff6g11/3bffffb3g23/affff1ag10/dg107/dg15/bfbfbffffffeffffaeg42/bfffffffbfbg17/eg27/7ff",
  "f377g46/3fffff36f6fag24/77f7ff3g10/efffffff9ffdffdffffbg11/dfffdg37/9g35/d9ffdffffffff",
  "dg10/efefffefffffefefeg43/efffefffffeg38/effffffffdg12/7g10/dg33/7fff7g10/dg18/7f7g29/",
  "eg14/dg32/77effffffffeffeffff7g10/7g11/6g16/ceffffbfffffdeffffeffffffbfebg32/6fcfff2ff",
  "fffffebfffffffbbfffff3feg14/dg11/8ag250/7g10/9fffffdfffcg25/a3ffffeg15/cff3fffffeg11/7",
  "ffff93ffdg145/7ffff7ffffffbfaeg26/bfbfffffffff7ff6eefff7f7fff7f7g14/aeg17/6fffdffff15f",
  "ffbfbfbff9fbffb9ffbg27/777ffdf7ffff7g12/b3f3g13/33fff1f3g10/7b3ffffffff7ffff3ffffffeff",
  "ffag42/76fffa6ffef6fbfbfbg26/bffag18/beg44/efffffdfffffffdg30/dffdffffffffdg10/efeffff",
  "efffeffefeaafbbg27/bfbffefeffffeffeeg13/effebg12/bbbfffffbffbg13/dg19/7g26/7ff7ff7g11/",
  "7ffff7g37/7f7ff"]

/-- Packed bitset 64 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask64 : Nat := sunMask% [
  "g126/bffffbdbb9ffdfffeeffbfeg25/dfb9cffff9dffefdg15/bbfebfffffffbffffffffdg16/5df35fff",
  "7g12/bfffdg26/bg10/bafdff7ff6dffff7f7fag17/dffdg134/bfbg10/bbg10/bfdg28/dffffbbfffffdg",
  "43/dffffffcffdffafefffdbbfffafefffaf7g27/df7dff9fb9ffeffdffefeffff3bffffbbg23/eg26/dg2",
  "29/7fff3ffffffefefeeg36/3fffff36fefag11/bg12/77ffffbfffffffeffefffffff9ffdffdg15/ecfff",
  "dg25/efffff9fffff8bg34/d9ffdffffffeg188/7dffffffff7f7ffdg99/7effffffffef7eg53/eg17/eff",
  "fffdg29/cfffffdfffffeg17/eg151/cg11/effbff8fffff4g29/5ff3ffcffeff3ff7fbfff7f5fffffbfff",
  "ff3ffffff4g16/dg13/7g10/9fffffdfffcg25/e3ffefeg15/cff3fffffeg10/e7ffff91ffdg157/3g29/7",
  "g15/eeff77f7fff7g16/ag21/d9ffff15fffbfbffff9fbffbbg30/333ffff7dfffbfffbffffffffb3f3g13",
  "/b35g26/7f7ff3g55/afefa6f7ef7g25/7fffffffffeffffffdff9ffaffffb9efcg42/effffddffffcffcg",
  "10/bfffffbg16/dg19/efeffffeffffffefeaeg30/bfbffefeffffeffeg14/effebg12/bbffffffeffeg13",
  "/dfffdg42/7fe4g14/7fe6f7g42/"]

/-- Packed bitset 65 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask65 : Nat := sunMask% [
  "ffffffffeg16/ee7g27/bafffefaffffbf7fffff7fffff7fffag11/bffff7bb7ffffeffffaa7ffffffffbf",
  "ffffffbbffdfffefbfbeeg25/dffecf9ffag22/bfeg10/effffffdfffffffffbbfffff7ff3ffff7g11/eae",
  "f6g27/bg10/baffff7ff6fffff7f7g12/7ff6g15/af6fffcfedfeg17/eceeeg28/eefdffffffffefeeffee",
  "eg34/eefffffffbfbg23/bdg33/bbg12/dg28/bdffffffffbbffffffeffffeffffa7fffffeffffe7g29/7f",
  "ffffbbfffcfefffffffffbbffffb3g23/efffffeefffffffffdg243/37fffffefefeeg36/2ffff63ef6fag",
  "13/eg10/7ff7ff3ff7ffffefeeffeffff9ffdffdffffbg11/ddffdg25/dfffdfbfffff9bg34/d9ffdg19/e",
  "fefffefbbffefffefffbbg39/bfbebffffeffffffffaffefffffffeffffffbbbfffffffbfeffffffffdfff",
  "ffff6f7ff7g10/eg33/7ff56fffeffffffcfffff7g12/6f6g32/dfefffffffffdg32/77effffffffef7eff",
  "ff7f6ffffffff7fefffffffff67g12/eefeeffffafafffd6ffffefeffffbffffdg30/67ffff27fffff3fff",
  "ffefffbb7fffb3g16/dffffffaffffaag254/7ffffff9fffefdeffcg25/bbfffffffffeg10/cefbfff3fef",
  "ff3g12/9bffdfffffeffffffffdffffbf7ffbdffffdffffffbf37g26/5f7fdf9fbbfdfbf3fbfffffffbfff",
  "3fb3g15/b9ffdfffbff9g26/afffbffeeg25/bfbg12/eeeg26/eeg16/eefffdffff3dfffbfbffffbfbffbb",
  "g31/7fffff7ff7f9g15/7g13/b3fff3d3g10/bbfffffffff7f7ff7ffffffeffffefefag26/6bfaffffffff",
  "faffff6ffef7g32/bffag18/beg44/cffffffffdffffdg30/dffdg19/efeffffeffffffefeeeeeg27/efff",
  "ffefefffeeffeeg13/effeg23/eeg23/dfffffffff7g26/7ff7ff7ff7ffffffff7ffff7g25/df7g14/"]

/-- Packed bitset 66 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask66 : Nat := sunMask% [
  "afaf2f3fb73f3f266fafaebfef262fafaeafbg11/bfffbfafaeaf2f272fffffff6ff66f6fa62fafeeeffff",
  "fff6ff62f3f773f3ff62f2f262g121/6ff6666ff6f76ff667ffffffeffefeeffeef7ff7f7ffffff7ff7776",
  "ff67f7ff6667ff666fff6f6effeefeffeee6ff66e6ff6766ffe6ffff7e66ff6e6g126/1f82221f46427f2f",
  "229f4ff2ff9bg14/3f5f131f620f3f22221f06125ffe573fa2225f464f1ff21a5fff021f020g13/3f02041",
  "f822f9f06409f0e20df42109f8a8f1f1bf9ffffffff53519f260fffffff1f02f05ff64c7fa2221ffe02ff0",
  "2f85ff220ffffff7ff6647f666f3f1f158f8634ffffff2f2e36fffe1c8f8e9f1f37f5ffffff9fff9dfffff",
  "f2f06141f0714ffffff2fa6360f07140f061d4ff6142f263f1ff6342f26762fff081fff280fff486fff2a8",
  "fff08afffaf1ffff9ffffff5fff190fff8f3fff192ffff8cfff4f2fff2a2fff2a0fff085fff080fff0f1ff",
  "f383ffffbbff3f18fc220af1e408f1e288f02008fca8g13/9f575f9f3f1f8f02008f8a88cff64fffff66cf",
  "4644ffffffcff6449f022f9ff620af22222f02532fa2620f06470f0ae38fc2428ffacf1f53f3ffffffff53",
  "53ffffff0f02420f02526ffe46ffffff1f13530f864a5ff35f0f0fdf1ffef22f2366ffbfffcf8eefcf8ecf",
  "efeaafdf9bdfcf8a8fff9bffffffffdfdb9fdfaa8fcfca8fffaa8fcffecfefaaafcf8f8fcfaa8fcffa8fef",
  "8a9fdffeafefaaaf6f4644fff2202ff640afdaaaafcb88ffffff3f53f1ffffff7f5f113f72ff2f4209ff42",
  "00ffffff2feaa22f42002f62086ff2222f420fbff6292f6222ef47444fce6c4f464f4f5e65cfe644cfcecf",
  "5f57f5ffffff7f77776f666f4f46446f66664ff6f46ff6664f464c4f4f4c4ff6444f464f7ff6666f666f3f",
  "f2f04fc6ff4ff6f6af2af28f22f08f8aff1f13f1ffffff1f53ff0f22ff0f03ff0f02f04ff6f42fa2ff1f1f",
  "f10f02ff4ff7f44fcfff1ff6f03f22f2g120/2f02f5ffffff6ffff61ffbf38f02f08f8aff3f13f1g12/2f6",
  "2ff0f07f00f0ff14ff6f42fa6f24ff6f48f8af86ff6f48f0fffdffef86f66f6fff3191ff3f11ff75f1ffbf",
  "1dff7559ffb9f5ff7g14/1ff31f9ffb991ff311fff7f5fffbbb1ff3115ff75d7ff3355ff31f5ff77f3ff33",
  "3g120/bfca895fc2af1f46c11f4ff3df56c59fca8f9fdbf9ffffff9f53991ff39f3f42811f43815ff6cf7f",
  "e6e71f42811f62c95ff281ff4f8fdff6a13f62b36f5f4c2fff202f1f402f1f20af1f0fffffff3f1ff1ffff",
  "ff3f5f1f2f3f0f6f5f446f5f4fefffcc6fff662f1f002f1f086fff00ff1f0fffffff6f7f66ffffff0fc224",
  "ffcec84f5e649f42809fdb9fff53f1ffffff5f57550f660f0f4b0fffffff6ff644ffffff4f42000f466f4f",
  "f2020fff0f5fff202f62f23f131fffb32f8f164f0f1affff0f0faffaef1f17ffffffff1f53ff8f220f0f42",
  "4fcfcecf4ff64f3fb33f0f020fffffff4ff20f0ff20f1ff6ff2f222f2ff2104fc6f44f46540f4ab88f8a98",
  "8ffa9f1f33f9ffffffff5311ffffff0f02108f8b984ff654ffffff0f2210ff0218ffffff1f139f1ff630g2",
  "0/dfdd5f5f75ff7f77dfdfdf7ff7f5ffffff5f57f55f7fff5f57577f77775ff7f57ff7775f57555f575d5f",
  "f755dfdf5f7ff7777ff777"]

/-- Packed bitset 67 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask67 : Nat := sunMask% [
  "2f2f2f3fb73f3f266fafaebfaf262fafaeafbfbfffffffffbfffbfafaeaf2f272fffffff6ff66f2fa62faf",
  "aeefffffff6ff62f3f373f3ff62f2f262g121/6ff6666ff6f76ff667ffffffeffefeeffeef7ff7f7ffffff",
  "7ff7776ff67f7ff6667ff666fff6f6effeefeffeee6ff66e6ff6766ff66ffff7666ff666g126/1f82221f0",
  "6423f2f229f0ff2ff9bg14/3f5f131f220f3f22221f06125ff6573fa2225f464f1ff21a5fff021f020g13/",
  "3f02041f822f1f06401f0a209f02109f8a8f1f13f1ffffffff53511f260fffffff1f02f05ff6443fa2221f",
  "f602ff02f85ff220ffffff7ff6647f666f3f1f150f8634ffffff2f2e36fff6148f8e9f1f37f5ffffff9fff",
  "9dffffff2f06141f0714ffffff2fa6360f07140f061d4ff6142f263f1ff6342f26762fff081fff280fff48",
  "2fff2a8fff08afffaf1ffff9ffffff1fff190fff0f3fff192ffff84fff4f2fff2a2fff2a0fff085fff080f",
  "ff0f1fff383ffffbbff3f18f8220af16408f1e208f02008f8a8g13/9f575f9f3f1f8f02008f8a88cff64ff",
  "fff66cf4644ffffffcff6449f022f9ff620af22222f02532fa2620f06470f0a638f02428ffacf1f13f3fff",
  "fffff5353ffffff0f02420f02526ff646ffffff1f13530f064a5ff35f0f0f5f1ff6f22f2366ffbfffcf8ae",
  "fcf8ecfefaaafdf9bdfcf8a8fff9bffffffffdfdb9fdfaa8fcf8a8fffaa8fcffecfefaaafcf8f8fcfaa8fc",
  "ffa8fef8a9fdffeafefaaaf6f4644fff2202ff640afdaaaafcb88ffffff3f53f1ffffff3f5f113f72ff2f4",
  "201ff4200ffffff2fe2222f42002f62086ff2222f420f3ff6212f62226f47444fc6644f464f4f5e65cf664",
  "4cfcecf5f57f5ffffff7f77776f666f4f46446f66664ff6f46ff6664f46444f4f4c4ff6444f464f7ff6666",
  "f666f3ff2f04fc6ff4ff6f62f2af28f22f08f8aff1f13f1ffffff1f53ff0f22ff0f03ff0f02f04ff6f42fa",
  "2ff1f1ff10f02ff4ff7f44f4fff1ff6f03f22f2g120/2f02f5ffffff6ffff61ffbf38f02f08f8aff3f13f1",
  "g12/2f22ff0f07f00f0ff14ff6f42fa6f24ff6f48f8af86ff6f40f0fff9ffef86f66f6fff3111ff3f11ff7",
  "5f1ffbf1dff7559ffb9f5ff7g14/1ff31f9ffb991ff311fff7f5fffbbb1ff3115ff75d7ff3351ff31f5ff7",
  "7f3ff333g120/bfca891fc2af1f46c11f4ff3df56c59fca8f9fdbf9ffffff1f53911f739f3f42811f43815",
  "ff6cf7fe6e71f42811f62c95ff281ff4f8f1ff6a13f62b36f5f442fff202f1f402f1f20af1f0fffffff3f1",
  "ff1ffffff3f5f1f2f3f0f6f5f446f5f4fefffcc6fff662f1f002f1f086fff00ff1f0fffffff6f7f66fffff",
  "f0fc224ffcec84f5e649f42009fdb9fff53f1ffffff5f57550f660f0f430fffffff6ff644ffffff0f42000",
  "f466f4ff2020fff0f1fff202f62f23f131fffb32f0f164f0f1affff0f0faffaef1f17ffffffff1f53ff0f2",
  "20f0f024fcfcecf4ff64f3fb33f0f020fffffff4ff20f0ff20f1ff6ff2f222f2ff2104fc6f44f46540f0a3",
  "08f8a988ffa9f1f33f1ffffffff5311ffffff0f02108f8b984ff654ffffff0f2210ff0218ffffff1f131f1",
  "ff630g20/dfdd5f5f75ff7777dfdfdf7ff7f5ffffff5f57f55f77ff5f57577f77775ff7f57ff7775f57555",
  "f575d5ff7555f575f7ff7777ff777"]

/-- Packed bitset 68 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask68 : Nat := sunMask% [
  "ffffffbfffffbfffffbfffffeffeefffffffbg17/bfffffbg15/eg25/bfffffbfffbfag128/eeeg18/efff",
  "feg39/eeefffffffffeeg19/effeg154/afefdfcg27/bffb9fbffbffffffbfffffdfffffag11/9fffffffd",
  "feg25/affffeffffffaffffffefffffffffbfdg16/dg10/efeffffcdffffbg12/cg17/dfffeg10/dg53/dg",
  "177/bffbfbbfffbbbg41/bfbfbfbffbg38/bfbbbfbffffbffbbffbfefdfbfafea8fffffff8fefcfffcefff",
  "fffbg23/bfdffbeffffag20/bffbffffff9fbfdfbffffbafafffffffffdf8fefff9effffffffdg13/9bg14",
  "/dfbfdfffdffffffeffcfffcg25/efba9fdfffbfefbffffffedcffffbdg17/cg27/bffbffbfdfffefeffff",
  "fffffeg12/9cffffffbffabfffffbffffffeffeffcffcffcffeeg10/eefcffffffffdffdg29/efffffdfff",
  "eg10/cffcg20/eeffbffff8dfdfffcfffffafbfffcg11/bffffdg14/bg14/bcffffdffbg27/bffffbbffff",
  "ag120/bg11/efffff9g19/bbfdg12/bffbff9fdffffffffbfffffdfffeg10/dffcffffff8fffffdffff9ef",
  "fffeffffbbbffffbffffff9fffffdfffdg25/9ffbg24/bg11/dfffffffdffb9g133/bfeac9dfffaf9fffff",
  "9fcfffdfdfcdffffffbfdbfdg12/dffb9fbfdffbffffabdfffcfffeeeg12/9g12/dfffb9bffafbfffffcff",
  "fff8efffffefffffeg16/dg24/efffffeffffdg17/cg18/effffeffffff9fefafffffffdfdfffffcfcdfff",
  "ffffffbfdg12/9fff9fffdbffffffffefffddg38/ebfabg11/9g23/bfdg15/dfffffdfdffffffeefcfffef",
  "ffffbg19/9fffbf9fffffbg11/dffffccfffffefffbg16/bg20/dffbfdefffbeg22/beg12/dfffbdg20/dg",
  "26/dg30/dg22/dg24/"]

/-- Packed bitset 69 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask69 : Nat := sunMask% [
  "ffffffbfffffbfffffbg41/bg53/bg128/eg65/eeefffffffffeeg177/bfffdfdg31/dfbffbffffffbffff",
  "fdfffffbg19/dg32/effffffeg16/bfdg16/dg10/efeffffddg17/eg17/dfffeg362/bfffdfffffff9ffff",
  "fffcfefdfffdfffffffbg23/bffffbfffffag23/bffffffdfffdfffffffbfeg11/8feg28/bg29/effffffd",
  "g27/babfffffbg70/bfffffefefffffffffeg12/ddfffffffffabfffffbffffffeffeffdffefffffeeg25/",
  "dg35/dfffeg10/cffdg20/eeffbfffffdfdfffdfffffbfbfffdg11/bg35/dg35/bfffffbg143/9g22/dg15",
  "/bg13/bfffffdfffeg10/dffcg23/efffffbbffffbffffff9fffffdfffdg25/dg39/dfffffffdfffdg135/",
  "eae9ffffffdfffffdfcfffdfdg14/dg12/dffbbffffffbffffabdffffffffeeg29/bdg11/dg35/dg35/dg4",
  "1/eg18/dfdfffffffdg34/bg12/ddg38/ebfag12/dg41/dg14/eg32/dg29/dfffffffffbg16/bg23/bffff",
  "fffeg22/beg16/bg21/dg26/dg53/dg24/"]

/-- Packed bitset 70 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask70 : Nat := sunMask% [
  "ffffffbg11/bg41/bg184/eg63/eeefffffffffeeg22/eg156/eg34/b9fbffbg12/dfffffag11/9g40/eff",
  "ffffag18/dg16/dg10/efeffffddffffbg12/cg17/dfffeg10/dg237/bg51/bfbffbg38/bfbbg10/bbffff",
  "ffdfffeffecfffffff8fefdfffdg37/effffag20/bffbffffff9fbfdfffffffffag11/affffffeffffffff",
  "dg33/dg10/effdfffdg25/efbadfffffbg11/dcg63/efefffffffffeg12/dcg23/effeffdffcffdffeeg22",
  "/dffdg39/eg10/cffdg20/eeffffffffdfffffcfffffag53/dg179/efffff9g22/dg15/bffbg10/bfffffd",
  "fffeg20/cg10/9fffffeffffffbffffbffffff9fffffdfffdg25/dffbg24/bg11/dfffffffdffbdg157/dg",
  "29/dffbbfbfffffffffefdffffffffeg30/bg12/cfffff8efffffeg47/eg10/dg17/cg23/effffffffeg10",
  "7/effeg69/eg32/bg23/dffffcffffffefffbg43/effffeg22/beg16/bg127/"]

/-- Packed bitset 71 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask71 : Nat := sunMask% [
  "ffffffbg11/bffffffffeeg25/bfffffbg15/eg37/bg128/eg65/eeefffffffffeeg177/efefdfeg31/dfb",
  "ffbffffffbfffffdfffffag19/dg32/effffffag18/dg16/dg10/efeffffddg17/cg17/dfffeg248/bffff",
  "bbg41/bfbfbfbffbg40/bbbffffffbffbbffffffdfffffff9fffffffcfefdfffdg31/bfdffffffffag23/b",
  "ffffffdfffdffffffbbfefffffffffdf8fffffbfffffffffdg13/dg15/dfbfdg10/effdfffcg27/bb9ffff",
  "fbg18/dg53/dfffeg11/eg12/dcg23/effffffffefffffeeg10/eeg10/dffdg35/dfffeg10/cffdg20/eef",
  "fffffffdfdfffdfffffbfbfffdg47/dfffffffbg33/bg143/9g22/dg15/bff9fdffffffffbfffffdfffeg1",
  "0/dffcffffffdg10/9fffffeffffffbffffbffffff9fffffdfffdg25/9ffbg24/bg11/dfffffffdfffdg13",
  "6/afdffffffdfffffdfcfffdfffcfffffffffdffdg12/dffb9fffdfffffffefdfffcffffeg13/dg16/b9ff",
  "fafffffffdfffff8g29/dg35/dg17/cg23/effffffffeg19/eg29/bffffbg52/ebfeg12/bg41/dg14/effd",
  "fffeg25/dfffbfffffffbg11/dffffcdfffffffffbg37/dffbfdffffbeg22/beg16/bdg20/dg26/dg53/dg",
  "24/"]

/-- Packed bitset 72 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask72 : Nat := sunMask% [
  "ffffffbg11/bg41/bg184/eg63/eeg10/eeg177/bfeg34/b9fbffbg12/dfffffag11/9g35/affffeffffff",
  "ag16/bfdg16/dg10/efeffffddg17/eg17/dfffeg366/dfffffffdfffffffcfefdfffdg31/bffffbfffffa",
  "g23/bffffff9fffdfffffffffeg11/affffffeffffffffdg33/dg10/effdfffdg27/babfffffbg11/ddg51",
  "/bfffffbfffffefefffffffffeg12/9dffffffbffabfffffbffffffeffeffdffefffffeeg22/dffdg35/df",
  "ffeg10/cffdg20/eeffffffffdfdfffdfffffbg22/dg29/bdffffdg30/bg149/9g19/bbfdg15/bffbg10/b",
  "fffffdfffeg20/bg10/dfffffeffffffbffffbffffff9fffffdfffdg65/dfffffffdffbdg135/effddfffa",
  "fdfffff9fffffdfdg11/dffdg12/dffbbfbfffffffffebdffffffffeg13/dg16/bdg11/cfffff8g29/dg35",
  "/dg17/cg23/eg18/dfdfffffffdg29/9ffffbg12/ddg38/ebfag69/eg12/bg19/bfffbg19/dffffcg10/bg",
  "16/bg23/bfffffffeg22/beg16/bg127/"]

/-- Packed bitset 73 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask73 : Nat := sunMask% [
  "ffffffbfbfffffffffbfeebfffbfbfafbeag21/aeefafffag10/eefffefafafeeffffffffeffeffbg141/e",
  "f7ff7f77ff667g21/7ffffffff7ff7fffff77f7ff66f7ff66g10/eefffffeffff6g11/eg146/dfffffffff",
  "efffffffff9bg20/9fffeffffeg16/bfag10/effffffefffdeg16/ef67bfabffff7777bf2e2fffff37ffee",
  "ffff7g15/bfa66g10/aff7ff66f7fa23ffffeefff77g22/eefffffff7ffcg11/eeg11/eg29/eg16/eeffff",
  "cg17/eeg11/ef7ffff4d3fffffcfff4defff3fffff1feg10/dffffff5fff7f5fffcf3fff3deg11/6fff2fa",
  "fffefffff5d7fff6f0fff5fffffbg13/bff3f7ff7ff7ffffffff13df8fcaag13/dfd75f9f3f5f8ff28feff",
  "aeg28/64fbf227fffffffffaabfffff576fe7f74f7ff70f8fef9ff3578ffaffff57f7ffffffff57f7g12/e",
  "ffaff6g11/df9bdfffc64fffffff8f9fdfffffffffabg10/effffffeefffeefffffbffffbbbg21/afefeff",
  "afffffeefeffeefffaaffefbfefffffffefffefffaaffffffbfffafbfffcf45fffffffff645fffeefffdfd",
  "fffffffff57f5ffffff7f5ff5ff76ff6ffe6ffff6eg21/66cd6ff6g13/dff6777ff4ff5dfcffd6ff6ff6fd",
  "eg16/d7f5ffffffff7ff77f6fff7ff6ff6fffff4ff7fffffeffeffeffff4ffdffffffcf46g10/66fffffff",
  "75fe7ffdff7f7afaeffbf3fff9ffafffffff7ffffff5f7fff9faaff2ff3ff7ff3ff4ffff76ff2ff9fbffff",
  "ff6ff4fffff4feg11/6ff7g244/9f1ff3f77ff77f1fffffdfffd7fffbg23/3ffdfff9d7ff37ffff7fffffb",
  "bg11/5f7ff77f5fff5g10/33g145/dff7dfdffeeg13/dfffdf9ffbdf3fff8f7ff7effffecffff6ff9ffbdf",
  "fff7ff5ff7dfffffdg10/abfffff4faffff77fff67afffafbfff1g12/7ffffff7fff5fffff6fffff5f6fff",
  "6fefffff6fffefffffcfffff5fefff6fffff5g11/77ffffffefefffffeeffff7e7fff7ff7g20/77f7ff7f7",
  "fffff7fffffffefff77ffffffeffeffff6fffeff67g15/67f7ffffffffbfffefffffbf9fffff9f9fag19/d",
  "fffbfafdfefffdg11/dfffbfbfaf9fdg13/afffdg11/bfffffff7ff7f5ffffffefcebfbf9b9ffffabfff77",
  "g10/7777ffffff6fff5deffbff6ffe55ffffffefaadfff46ddffffff7f57dfffffbg127/"]

/-- Packed bitset 74 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask74 : Nat := sunMask% [
  "ffffffbg11/bfeeffffffbfaffeag25/afffag10/eeg25/bg152/6g23/7g11/7ffffff7ffff6effff6eg10",
  "/eeg10/6g11/eg146/dfffffffffefffffffff9bg20/9g27/ag21/dg17/efffffafffff77ffff3fbfffffb",
  "fffffffff7g18/7g11/afffffeefffa6bfffffffff77g22/eeg126/5dffffffcfffffefffbfffff1g12/df",
  "fffffdfff7fdfffdfbffffdeg15/2g11/5dffffff8fff5fffffbg33/13ffafcaag13/dfd77f9fff7f8ff2a",
  "feffaeg31/bf227fffffffffaaffffff5fffefffefffffff8fefdff75feffeg16/d7g14/effeffeg19/e66",
  "fffffff9f9fdfffffffffag11/effffffeg11/bffffffbg34/eefefffeg27/aaffffffbfffbfffffefddff",
  "fffffffefffffeffffdg11/dffdffffffff5ffdfff7ffeffefffff6g22/66ddg20/77ffff7ffdffcffdfff",
  "6ffffdeg16/dffdffffffff7g24/7fffffeg10/4ffdffffffff57g10/77ffffffffdfffffdfffffag11/bf",
  "feg14/dg11/aff7fffff7ffcffffffff6g11/6ffffffffcfeg261/9g11/bfffffdfffdffffbg23/3ffdfff",
  "9dfffffffff7ffffffbg11/5fffffffdfff5g157/dg23/dfffffdffbffbfffafffffeg10/eg42/5g13/eff",
  "fafffff1g23/5fffff7fffffffefffefefffffffffeg11/5g11/5g21/eg11/7e7fff7g31/7g13/efff7g39",
  "/67g20/bfdfffffdfffag19/dfffffffdfefffdg11/dg25/afffdg24/dffffffefffbg10/bbffff7g11/77",
  "fffffffeffffdeffbg23/7g18/bg127/"]

/-- Packed bitset 75 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask75 : Nat := sunMask% [
  "g18/bffeg38/afffeg22/effffffffeffeffbg399/eg35/eg23/bg17/eg144/7g113/7ffffddffffffcfff",
  "5fefff3fffff1g19/dfff7f5fffcf3fff3g13/6fff3fffffefffff5d7fff6f2fff7fffffbg34/3dg19/dff",
  "75fffffff8fff8g34/64ffffa7g10/abfffff577ff7f77fffff9fffff9ffb5g43/7g14/bfffff75fffffff",
  "9fffdg28/efffffefffffbg32/eg14/efffffag14/eg27/ddfffffffff6fffffeffffffdg10/7g13/dffff",
  "ffefff7g29/dd6ff7g13/dfff777fffff5dfffff7ff6ff7g34/77fffff7g20/efffffefffffffdffffffff",
  "f6g11/7fffffff7fff7fffff7ffeg47/7fffff6ffff76ff6g11/6g25/7g246/3ff3f77ff77fffffffdfffd",
  "g28/3ffdfff9f7fff7ffff7fffffbbg11/5fffffffdfff5g10/33g252/7ffff7fefffafffff1g23/7fffff",
  "6fffff5f7fff6fffffff6fffffffffcfffff5fefff6fffff5g11/77g21/eg36/7fffff7g11/77g21/eg17/",
  "7f7g12/eg15/dg29/dfefffdg37/efffdg19/7ff7f7g10/bg16/7g11/777ffffff7fff7fffffff7fff77ff",
  "fffffffbg24/bg127/"]

/-- Packed bitset 76 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask76 : Nat := sunMask% [
  "g18/bffeg38/afffeg10/eeg19/effeffbg389/dg69/bg17/eg23/eg13/bfffbfffffbg25/bg21/effffab",
  "g34/efffffff7g113/7ffffcd3fffffcffffdefffbfffff1g19/5fff7fdfffdf3fff3dg16/3g11/5d7fff6",
  "f2fff7fffffbg24/7fffffffff3dg19/dff75fffffff8fff8g34/64fbff27g10/affffff577ffff77g11/9",
  "ffb57g21/7f7g18/7g20/77fffffffdfffdg28/efffffefffffbg42/efffffeg19/efffeg11/bg11/45fff",
  "ffffffef5fffeefffffdg19/7ffff5ffffffefff6fffffeg22/7cd6g20/7f7fffff5fffffdfffeg37/7g21",
  "/7fffffeg13/dfffffffff7g11/6fffffff75fffffdffff7affeg26/5fffffdg11/7fffff4ffff7fff2g11",
  "/6ffffffff4g16/7g246/9ffff7ffffff9fffffdfffdg28/3ffffffbg10/7fffffbbg11/5fffffff5fff5g",
  "10/3g170/dfffdf9ffbdf3fff8fffffefffffdffff6g11/7ff5ff7dfffffdg10/affffff4fag10/7afffaf",
  "bfff1g19/7fff7fffff7fffff5f7fff6feg21/5fffff6fffff5g12/7g21/e7ffffff7g28/7fffff7g11/77",
  "g18/effeg17/7f7g12/eg15/9g29/dfefffdg11/dg25/efffdg19/7ffff7g10/bg28/777ffffff7fff7g28",
  "/7g18/bg127/"]

/-- Packed bitset 77 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask77 : Nat := sunMask% [
  "ffffffffbfffffffffbfeebfffffffafbeag25/afffag11/efffeg15/effeffbg399/eg10/bg20/bg25/bf",
  "bg17/eg21/efffffbfffffffffbfffafffffbfffefffff7g18/7g11/afffff6efffa6bfffffffff77g22/e",
  "eg126/ddffffffcfff7fefffbfffff5g19/dfff7fdfffdfbfffffeg11/efff3g11/5dffff6fafff7fffffb",
  "g33/13ffafcaag13/dff77f9fff7f8fffafeffaeg28/66fbff27fffffffffaaffffff5fffffffcfffffff8",
  "fefdff75faffeg16/dg15/effeffeg19/c64fffffff9fffdfffffffffag18/eg11/bffffffbg25/effffff",
  "ffeefefffeg19/efffeffffaffffffbfffafffffdfddfffffffffefffffeffffdg11/dg11/dffdffffffef",
  "fffffff6g22/66ddeff6g13/dff77ffff4ffddfdffdfff6ffffdg17/dg11/7g30/eg10/4ffdffffffdff6g",
  "10/77ffffffffdfffffdfffffafefffff7fffbffeg14/dg20/7ffcfffffeff6g34/6g247/9f9g17/dfffdf",
  "fffbg23/3ffdfff9dfffffffff7ffffffbg11/5fffffffdfff5g181/dfffffdffbffffffaffff7effffeef",
  "fff6g11/7ffdff7g24/5g11/7fefffafffff1g23/7fffff7fffffffefffeg23/5fefff6fffff5g33/7efff",
  "f7g69/eff6g16/67g14/eg89/eg28/dffffffffcebg10/afffff7g11/77g12/dfffbfffffe7dg14/eeg18/",
  "bg127/"]

/-- Packed bitset 78 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask78 : Nat := sunMask% [
  "ffffefbfbfffffffffbfffffff66eg27/afffafafffffffff6ff6efffa7eg13/6ff6ef3f77fffff6ffaf3g",
  "127/ee7ffff7g12/effefeffffff7ff7f7g15/7ff7ff6ff7ff6eefff6f7fffeefffffff6ff6ffffffffeff",
  "efffff7eefffefeg126/9fafff9fefffffefefdfeg27/9ffb9fbfabffdfffdfffffdfffffafffffffbffbf",
  "fdfff8fbfeb9g16/6c4ffafffff66f1ff2fafff62b2ffffffff7ffdg14/67dg10/af8ffffccffb6a2fffff",
  "fff76f8g15/7e4ff66fffffff7dfbfffffffff7g17/dffffdg18/7f36f65ff7ddfffffffff6f6ffffff5f7",
  "7dd5ff7ff7f3ffffff6f4ff37f7ffffdd9ffff9dffff97fffbfffff9fffffff5ffffdg18/3ffffd3ffffff",
  "fffdfffffbfffffff1fff995fffdf3fff9fffffb9g12/9ffff3bf3ffbdf7fff8f22a2g24/9f3fbf8f22ff9",
  "ffaeag24/dff6ef9f22bffff6a2ef22f6fff2d76feff60f7effff2fef8ff2c2ffffff7f7g21/bffffb8ffe",
  "daeffeceg14/a6ea5fffdf9fbfdffffeffafa3ffffffffcfafffcfaeffefefbfdfbbg26/dfab9fffefffff",
  "facfcfffcg15/bb9fcffa8fefaa9fffffafeffbfffff6c4fffff56ff7f5ffffffefefceg11/dg15/7ff6f6",
  "6fdfff6cfffffffffeee6ffffff6f66cc6fffeg10/7ffff76f6fff7d5ffeffcff66ffff7fffffe6d4fffff",
  "ffff7f5g14/67g11/6effff7f4fff6eeffffffff6fccfff6cg10/6f6ff66fffff2ff5fefff4ffeffafbfff",
  "cg11/5g17/6f67ffff33ff7ff3ff4ffeffffa6ffffffff0ff2ffffffff4feffffff6g251/bffbffff35fff",
  "ff9fffffdfffddffffff5ff7g14/1ff3fffffbfbfffffffff7f5ffffbbffffff5ff7dd7ff3bf5fff9ffff7",
  "g131/afdffffffdfeef9dfefffdffecdffffffdffffdg12/9ffb9fbfefffffffcfdfffdfffeeffffffff9f",
  "fbfddffb9fffffdfffffffbfeafbfffffe2ffffaaffffbafffffag11/7ffff7g12/efffff6ffff66fffffe",
  "ffffefffff7ffffff2ffffag23/6ffffffefeffeffffff6f7fefff62e3ffffffff77f7g12/6fe7bf7ffbff",
  "ffffff6ff6f6g34/a2efe2f2g12/bf7g23/7g15/cf6fdfff6fffcfffff4fffcg19/efffaf0fff9fffffffb",
  "ffffffff3f44ffff44ff7f54fffbfcffbb8ffffff5ff7g20/4ffff4cffff8g21/7baffffff5ff3bfffffb0",
  "g23/d7f7fffff7ff7ffffff7ff7f5g12/5f7fff5f77f77ff7ff5ff7f5fff7f7ffffff5f7ffd5ff7dg19/"]

/-- Packed bitset 79 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask79 : Nat := sunMask% [
  "ffffffbg11/bffffffffeeg31/bfeg13/efffeg18/eefbffffffffeffbg129/eg58/efffffeeefffffffff",
  "eeg10/eg18/eeg132/bfag15/dfeg31/dfbffbg12/dfffffag17/ag27/bffffffefdffbfaffffeg30/dg10",
  "/efeffffcdffbfbg12/cg16/edfffeg10/bg54/eg17/eg22/bffffffeffffbg134/bbffffbg36/bfbfbfbf",
  "eag38/bfbbfffffefaffaaffffffdfffeffe9fffffffefefdfffdg31/bg10/ag23/bffffff9fffdfffffff",
  "bfefffffffffdfafffffbfffffffbfdg29/dfffdg10/eefdfffcg27/bbdfffffag11/dffffffdg14/eg35/",
  "eefdfffeg10/eeg11/efcg32/effcffeeg10/eeg49/dfffeg10/effcfffeg16/effffffaffdfffffdffeff",
  "bfbfffdg47/dfffffffbfffffffffbffeg17/eg254/bffffbdfffff9fffffdfffdg25/9ffbg19/dffffbg1",
  "1/dffffbffdfffdg136/affffffffdffff9dfefffdfffcg25/dffb9fbfefffffffefdfffdfffeeffffffff",
  "bffffdfffbbg16/ag13/ag53/eg29/ag32/eg17/efeg29/bffffbg52/ebg14/bg41/dg17/dfffeg23/af9g",
  "11/bg11/dffffcdffffdffffbg37/dffffdfffffeg30/dfffffffffbcg66/dg11/dg22/dg24/"]

/-- Packed bitset 80 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask80 : Nat := sunMask% [
  "g18/bffffffff6g32/ag14/eg20/6ff6ff3ff7g138/ef7ffff7g12/eg32/7g12/eg10/eefffffff6ff6fff",
  "fffffeffeg11/eg134/9g41/bfffdfbffbffdfffdfffffdfffffag17/cfffffdg17/cdfffffffffefdffff",
  "bfffffbg29/dg10/efdffffcdfffeag12/dg17/dfffefffffff7g118/ddbffffbdffffdffffbfffff9g31/",
  "bffffdg24/dfffddffffffbfffffffffb9g17/7bg11/8ffaeg31/8ff2ffdffag29/6ef9ff2ffffffbffffa",
  "fffffbd77ffff73g11/9ff7d3g36/dfffdbffffdg16/7ffffffffdfffdg19/efffffeffeffffffbffffbg2",
  "9/bg11/eefffffeg19/efffefeffaffffffbg11/c5g11/5ffffffefffcg31/efffffffffcg23/cd6g28/5f",
  "ffffdfffeg13/dg39/6fffff7fdfffeg13/dg27/affdfffffcffeffafffffeg32/7fffff3fffff3ffcffef",
  "ffff6ffffffffcff6ffffffffcg263/bffff37fffff9fffffdfffddg24/3ff3g17/7ffffffbfffffff5ff7",
  "dffff3ff5fffdg136/ag23/eeg25/9ffbdfbfffffffffcfffffdffffeffffffffdfffffdfffdfffffdg10/",
  "affffffffaffffbffffffafffffag41/7fffffeg17/6g56/6f7g42/effff7g39/7g14/bg45/dg17/cg25/a",
  "fffdg18/77ffff7g10/bffffbbbg30/7g32/7ffffffff7ff7ffffffbbg126/"]

/-- Packed bitset 81 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask81 : Nat := sunMask% [
  "ffffffbg11/bfffffff66g28/efffafefffffffff6ff6g20/effeff3f77fffffeffff7g127/ef7ffff7g12",
  "/effeg32/7ff6ffffffeffff6f7g12/7ff7g23/eg128/bfffffdg11/dg33/dfbfbbffdfffdfffffdfffffb",
  "g19/bffb9g16/effffefffff6efbff2fffff6g29/6g12/efefffffeffbffbg32/6effffffffdg53/7ffff6",
  "g17/7g12/7fffff7g10/eg137/3bfbfffffffffafaaag31/afb2ffbffafag27/7ffbfb3bffffeaeffaffff",
  "ffbdfffffffbg11/9ffbdg37/9fffdbg30/dfffdg19/efefffefbeffffffbfffbbg28/eg12/eefffffeg16",
  "/bbfeffaafffbbbfffffag11/cfffffff6ffff5ffffffffefeg31/ef6fffffffcg19/7fffff6g19/7g11/e",
  "ffdff66ffff7fffffefdg27/6g12/6effff7f4g14/7fdffff6eg10/effff6ffffff2g11/effffbg35/77ff",
  "ff33fffff3fffffeffffb7g11/3g17/eg254/bffff3dfffff9fffffdfffdg25/bg22/7ffffbbg10/dfffff",
  "ffdfff9g136/affffffffdffff9dfeffffffeeg25/bffbdg11/cg19/bffbfffffbbg15/eaffffffff2ffff",
  "bfffffbafffffag29/eg10/76fffffeffffefffff7ffffff3g47/6f7fffff7ag26/6g17/6ffef7g34/baff",
  "fag14/bg45/dg43/bfff9g19/7ffff77ff7ff7fffbffffbbg31/7ffff7fffffeg30/7ff3bfffffbag23/df",
  "fffffff7g27/7f7fff7f77ff7ff7ff7ffff5fff7f7ffffff7f7fff7ff7g20/"]

/-- Packed bitset 82 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask82 : Nat := sunMask% [
  "ffffffbg11/bfffffff77g28/efffag11/7ff6eg25/3f77g10/7g127/ee7ffff7g45/7ff7ff6ff7ff6eeff",
  "fffffffeeg10/6ffffffffeffeg156/eg31/bfffdfbffbg12/dfffffag41/ccffbfffff7effff3faffffff",
  "7ffffffff7ffdg14/77dg10/afeffffcdffb7bfffffffff77fcg17/dff76g83/eg164/bffff7g14/77f7g2",
  "4/bf3fffaff2g38/bf22g10/aaffffffdf7feff6cf7fffffafefdff7d7ffffff7f7g27/effefag20/e6eef",
  "fffff9fbfdfffffffffa7g10/effffffeffffeg35/ag12/eefefffeg25/efaaffffffbg10/edcg51/7ffef",
  "fefffff6g10/eeg11/6dcg20/77f6fffffdffeffdff66g13/dg11/5g14/67g17/7fffffeg10/6ffdg20/66",
  "fffffaff5fffffcffeffafbg15/dg17/effffffff3ff7ff3ff4ffffffff7g11/6g272/bffff3ffffff9fff",
  "ffdfffddffffff7g17/3ff3g17/7f7ffffbg10/7dfffffffdfffdg136/ag20/dfffdg25/dffbdfbfffffff",
  "ffefffffdffffeg35/afffffffe7ffffaffffffeg22/7g24/6fffffeg22/eg23/6ffffffffeffeffffffff",
  "7fefff7ff7fffffffff7f7g30/effff7g38/e7f6g54/efffdg13/7fffdg25/afffdg19/7ffff4ffffffeff",
  "fbg13/7ff7g20/6ffff4effffag21/7feg16/bbg126/"]

/-- Packed bitset 83 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask83 : Nat := sunMask% [
  "ffffffbfff3fff7f7fbfeeffff777fafeeag25/afffag10/77fffeg27/bfffbfff7g128/efffffffff77g1",
  "3/effeg17/7ffffff7ffff6effff6efffffffeffeeg10/6feg15/7g140/dfdfffffffefffffffff9bg16/d",
  "fffdffbbfbffbbaffbffaffffffffbfag11/bag10/eg21/afbfff76ffff2eafffffdfffefafff3bfdg10/d",
  "dfff7dfffffffffaafeffffffffa6bfffffffff77fcg15/7fdff66ffffdfffffdg115/5cbfff3ecfff5fef",
  "ffbfdfff5fbfffbffffffdffffffdfff7fffffffbfffffeffffedfff7fafffag11/1dffffff8fff4fdfff3",
  "g25/bf9eafdf577fafcaag13/df7fffdfffbfaff2afffffffdff7ffffffeg19/bff26fbfffffffaaffffdf",
  "5fffef7ecfdeffff8fefdff75ffffecffff7g10/d7g14/eff6fag20/a6eaffffff9fffdfdfffffffag11/a",
  "ffffffedfffffffdfffdffffe8g13/dfffffffff9fefffffffaeffdfffdg25/effadfdfffbfffaeffffdfd",
  "dg14/deffffdg11/57fdffffffff5f5dfff7ffeffeffff66feffffffefeeg10/66dcffffffeffedffffffd",
  "ff76feff4ffddfcffddf46ffffdeg10/deffff5ffdffffffff7ffffff7fffff6ffffffffdff7fffff6g10/",
  "4ffdffffffdff7g10/77ffffffffdfdfffcffeffaf6ffffff7ffbfcefffff7fdffffffdff7ffffffffaff7",
  "ffff67fadffffdaff6g11/6ffffffffcfffffbff7fbg128/dffdffffffefffff9g11/afcfffffbbfdg15/b",
  "ffafffffffaffbfffffdafaeg20/afffffdffff9ffeffeffff3f9ffff9ffffffbfffffdfffdfbffbg41/7f",
  "dffffbg10/75fffffffdff35ffff7fffffbfbg130/bfdff7ffffffffdff7g20/dfffffdffbbfbff6effff7",
  "efdffffffff6g11/7g14/dfffbg11/5dffff39efff7fefff2fffff5g23/5g13/efffefffffddffffeg11/1",
  "dg10/4g19/dfcffcffffffdf5eefdf5fdfffdfdffff7fdg16/dg17/ddg24/dfffcfffffffff67feg10/7ff",
  "fffffff7fffff7ffffffeg16/77fffff77feff6ffffeefffff77ffff77g19/effffffff7fffffeffffffff",
  "dffffcffffffcfcebg10/abfff33fdffffffff777fffffffeff6feefabfadff77dg14/bebag15/73bg126/"]

/-- Packed bitset 84 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask84 : Nat := sunMask% [
  "ffffffbfffbfffffffbffeffffffffaffeag25/bg184/eg27/eg35/eeg10/eeg179/efffffffff9bg23/bb",
  "fbffbg16/bfeg11/bg11/eg23/bffffefffffeag11/affffbfdg16/dg10/afeg23/eg17/dfffeg366/dfff",
  "ffffcfffffff8fefdfffdfffffeg31/effffag20/bffbffffff9fffdfffffffffag11/bffffffedfffffff",
  "dffffffffe8g23/dfffffffffaeffdfffdg28/affffffbg11/ddg63/efefffffffffeg12/dcfffffffffed",
  "g12/effeffdffffffffeeg17/effffdffdg39/eg10/cffdg30/dfdfffcfffffag11/bfdffffffffdg29/bd",
  "ffffdbg29/bffffbg138/efffff9g11/afdfffffbbfdg15/bffbfffffffbffbfffffdbffeg20/ag10/9fff",
  "ffeffffff9ffffbffffffbfffffdfffdfbffbg60/dfffffffdffbdg143/bfdg11/dg29/dffbbfbffffffff",
  "fefdffffffffeg30/bg11/ddfffff9efffffefffeg43/efffeffffffdffffeg11/ddg10/cg31/dfdfffffd",
  "fdfffdfdg23/dg17/ddg38/effeg68/eeg56/dffffdfffffffffeg11/afffffbg29/bfeg23/eg144/"]

/-- Packed bitset 85 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask85 : Nat := sunMask% [
  "ffffffbfffffff7f7fffeeffff777faffeag25/afffag10/77g35/bfff7g138/77g34/7ffffff7fffffeff",
  "ff6eg10/eeg10/6g168/eg10/bg23/bbfffffffffbg11/bfag23/eg21/bg13/efffffffffefffff7g18/7g",
  "10/aag10/a6bfffffffff77g22/66ffffdg121/5dffffffcfff7fefffffdfff5g12/dg10/7fffffffbffff",
  "fefffffdfff7fefffag11/5dffffff8fff4fffffbg33/dfffafcaag19/dfffbfafffag17/eg19/bffag10/",
  "aaffffff5fffffffcfffffffcfefdff75ffffefffff7g10/dg15/eff6g22/e6efffffff9fffdfffffffffa",
  "g18/eg18/ag23/bfefffffffeeg35/affffffbfffafffffdfddg14/deffffdg11/dffdffffffff5ffdfff7",
  "ffefffffff66ffffffffefeeg10/66ddg17/dff77ffff4ffdfffffffff6fffffeg16/dffdffffffff7g30/",
  "6g10/4ffdffffffdff7g10/77ffffffffdfffffdfffffeg11/bffeg26/afffffff77ffdfffffeff6g282/3",
  "f9ffffdg12/dfffdffffbg41/7ffffffbg11/5fffffffdff35g10/bg146/dff7g26/dffbbfbfffeffff7ef",
  "dffffffff6g11/7g18/bg11/5dfffffdffff7fefff6fffff7g23/5g13/efffefffffdfffffeg11/5g11/4g",
  "19/dfdffdffffffff5effff5g89/67g22/7fffff7g23/7fffffff7fffffffffefffffff7g25/eg28/dffff",
  "ffffceg11/affff77g11/7g16/abfffff7fdg162/"]

/-- Packed bitset 86 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask86 : Nat := sunMask% [
  "ffffffbg11/bfeeffff7f7faffeag25/afffag10/77g39/7g138/7g47/6effff6eg10/eeg169/dffffffff",
  "fefffffffff9bg20/dffbbg23/eg45/bfffff77ffff3eag11/afff7ffdg15/7dg10/ag10/b7bfffffffff7",
  "ffdg17/dff76g10/dg115/5dffffffcfffffefffbfdfff5fbg10/dg18/bfffffefffffdfff7fffffag11/5",
  "dffffff8fff5fffffbg33/dfffafcaag19/dfffbfaffaag37/bffag10/aaffffff5fffefffcfffffff8fef",
  "dfff5ffffefffff7g26/effeg32/9fffdfffffffffag11/effffffeg17/eag34/eg35/affffffbfffbffff",
  "fffddg35/dg15/7g11/6g11/eg12/ddg21/6ffff6ffdffcffdff66fffffeg11/effffdffdg21/6g17/6g10",
  "/4ffdfffffffff7g10/77ffffffffdfffffcffeffag11/bffefffff7g23/7fffff7ffdffffffff7g31/bg2",
  "50/3f9ffffbffffffbfffffdfffdfbffbg41/7ffffffbg11/5fffffffdff35g157/dg29/dffbbfbfffefff",
  "ffefdffffffffeg30/bg11/5dfffff9ffffffefffafffff5g37/efffefffffdfffffeg11/5g11/5g33/5ff",
  "fff5fdfffdffffff7fdg16/dg57/67g60/7feg15/7fffff7g19/eg28/dffffffeffebg10/abffff7g20/ef",
  "ffffeffbg42/bg127/"]

/-- Packed bitset 87 in the quad geo5r09pos x certificate. -/
noncomputable def certificateQuadGeo5R09PosXMask87 : Nat := sunMask% [
  "ffffffbfff3fffff7ffffeffffff7faffeag25/ag194/77g34/7ffffff7ffff6fffff6eg10/eeg179/efff",
  "ffffff9bg16/dffffffbbg21/bfeg23/eg23/bg10/eeg16/bg17/7g11/ag11/6bg34/6g126/5dffff3feff",
  "f7fefffffdfff5fbg10/dg10/7fffffffbfffffefffffdfff7fefffag11/5dffffff8fff4fffffbg27/dff",
  "fffffffbfdbbg19/dfffbfbffbffffffffdg29/bffbg10/bbffffff5fffffffcfffffffcfefdfff5fffffe",
  "g15/dg15/eg35/9fffdfffffffffag11/bffffffedfffffffdfffdffffe8g23/dfefffffffaeffdfffdg28",
  "/affffffbfffafffffffddg33/7fdg10/7dfff7g11/6ffffffffeffeg12/ddffffffeffedg10/6ffff4ffd",
  "ffffffffe6fffffeg10/deffff5ffdffffffff7g12/6g17/6g10/6ffdfffffffff7g10/77ffffffffdg11/",
  "ef7fffffffffbg10/dg18/afffffff7fffdffffdeg34/bg128/dffdffffffefffffdg11/afdg24/bffafff",
  "ffffbffffffffdeffeg20/bg10/9g10/7f9ffffbg12/dfffdffffbg60/5fffffffdff35g10/bfbg130/bg4",
  "3/dffbbfbfffffffffefdffffffffeg30/bg11/5dffff39efff7fefff6fffff7g23/5g13/efffefffffdff",
  "fffeg11/dg11/4g33/5fffff5fdfffdfdg23/dg17/ddg28/cfffffffff67g52/77fffff77fffffffffeeff",
  "ffff7fffff7g34/eg13/dfffffffffeg11/afffff3g11/7g17/bfffffffdg162/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R09PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R09PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R09PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R09PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R09PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R09PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R09PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R09PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R09PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R09PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R09PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R09PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R09PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R09PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R09PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R09PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R09PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R09PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R09PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R09PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R09PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R09PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R09PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R09PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R09PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R09PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R09PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R09PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R09PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R09PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R09PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R09PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R09PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R09PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R09PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R09PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R09PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R09PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R09PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R09PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R09PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R09PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R09PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R09PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R09PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R09PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R09PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R09PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R09PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R09PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R09PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R09PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R09PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R09PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R09PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R09PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R09PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R09PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R09PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R09PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R09PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R09PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R09PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R09PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R09PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R09PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R09PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R09PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R09PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R09PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R09PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R09PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R09PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R09PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R09PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R09PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R09PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R09PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R09PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R09PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R09PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R09PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo5R09PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo5R09PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo5R09PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo5R09PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo5R09PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo5R09PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [47232, 68829, 24027, 35863, 42394, 134873, 46784, 63916, 203639, 85505, 45766, 159835, 165,
    64206, 18786, 18628, 78731, 18649, 78770, 24087, 100467, 7499, 68889, 212312, 204530, 317,
    46488, 33864, 27245, 43709, 31391, 126834, 74036, 43126, 71504, 403, 204517, 71813, 92657,
    27695, 24550, 24229, 71724, 74857, 142374, 31400, 181092, 88780, 199263, 106300, 33992, 24992,
    204400, 1255, 1054, 151624, 78845, 154553, 200268, 27491, 139784, 21188, 27540, 33647, 537,
    27465, 200253, 24255, 47726, 94624, 100923, 206390, 109886, 71590, 64350, 171438, 163706,
    54259, 110845, 33656, 156600, 8868, 47584, 134365, 113544, 100644, 70876, 1406, 19084, 76256,
    200234, 169108, 206460, 54866, 19202, 68939, 140414, 54006, 113495, 199539, 54862, 244705,
    69106, 34014, 26412, 8985, 206403, 205775, 28081, 8539, 41588, 69217, 36372, 206489, 26385,
    26579, 32875, 26326, 1267, 36131, 88862, 79078, 144245, 47819, 176519, 98708, 26709, 19300,
    54658, 150410, 121935, 70837, 43849, 69611, 180459, 274465, 127192, 47988, 55882, 55170,
    85857, 36626, 122219, 114045, 1599, 98881, 156361, 161446, 260802, 242306, 86037, 55517,
    36649, 57698, 206566, 171518, 127914, 145053, 48554, 119940, 127505, 25182, 161537, 151087,
    189416, 57727, 9587, 1841, 189950, 211601, 46613, 31850, 182441, 151823, 131843, 152174,
    65086, 45923, 206534, 113977, 65174, 9418, 134525, 145032, 55491, 28362, 127470, 11875, 3118,
    172528, 120583, 261038, 134805, 250951, 44065, 42869, 48633, 74728, 101240, 113751, 113771,
    101258, 9200, 184084, 164247, 35533, 9326, 204713, 92591, 55772, 206649, 74477, 206879, 88599,
    145164, 102250, 41697, 77628, 49671, 176938, 28740, 99104, 229847, 90126, 194454, 122697,
    10506, 203783, 21089, 80694, 132707, 50893, 95398, 87512, 56555, 212543, 109637, 49897, 9113,
    128770, 36992, 109693, 155463, 37042, 183354, 10300, 32898, 55821, 176593, 169983, 162012,
    151973, 57790, 76356, 102715, 12049, 56334, 96285, 95050, 200769, 128149, 200806, 102145,
    169828, 87203, 188315, 102237, 216578, 222477, 180593, 28697, 206815, 174990, 120529, 37264,
    215162, 149512, 75223, 215169, 57036, 4158, 37301, 172900, 160688, 3618, 206826, 30489,
    151100, 58248, 200877, 142896, 219067, 57261, 57318, 133304, 206927, 77393, 11550, 70053,
    12605, 109808, 207030, 66982, 22089, 235621, 85051, 214491, 110198, 3859, 171541, 220461,
    31816, 1541, 36489, 19891, 206681, 65703, 189202, 79503, 80629, 101646, 109964, 57773, 109986,
    92837, 56278, 152251, 122501, 198881, 3957, 92970, 154655, 50256, 100142, 89316, 261070,
    114603, 28676, 169707, 235112, 21634, 136475, 231044, 2664, 110872, 110078, 72632, 110093,
    58185, 3686, 106956, 206901, 145757, 37477, 145450, 216746, 180641, 142223, 197479, 149724,
    207040, 95338, 95353, 96649, 46983, 87759, 93857, 201021, 136294, 274628, 145302, 120895,
    195720, 57857, 57884, 66611, 65918, 251104, 206883, 207082, 21731, 3464, 102392, 109559,
    37377, 156839, 70081, 58484, 90462, 290418, 58905, 207097, 207116, 240913, 225678, 207161,
    115001, 273153, 251184, 201167, 207177, 99307, 191006, 90602, 233933, 277239, 207228, 251212,
    207237, 195025, 207253, 162189, 80882, 207276, 195959, 80927, 134069, 195991, 13446, 115333,
    290434, 227177, 38317, 250264, 13575, 41933, 191194, 175094, 251248, 90833, 212860, 267828,
    207343, 262427, 94214, 250363, 176092, 212921, 286004, 38440, 4745, 91011, 260286, 260299,
    268941, 229976, 207440, 244397, 251311, 207468]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [97572, 73878, 201486, 59510, 133411, 214959, 207514, 270001, 207532, 222594, 228940, 207562,
    97656, 207580, 166239, 251355, 141066, 170669, 290021, 207600, 269876, 230024, 207644, 218568,
    226960, 134398, 195105, 207708, 278141, 87860, 201832, 84942, 137679, 213026, 76947, 33129,
    207747, 5222, 289416, 34827, 261438, 256580, 166994, 207803, 155946, 178267, 201926, 207839,
    88430, 115777, 121151, 207898, 74592, 111733, 60542, 153059, 249261, 5375, 5376, 202029,
    118741, 103364, 205526, 195131, 171698, 204954, 121219, 204973, 251429, 207989, 282145,
    248991, 5681, 149969, 245880, 258689, 146964, 5733, 199126, 34868, 208070, 290452, 61022,
    208170, 268631, 208192, 251456, 281785, 85346, 208268, 283473, 130650, 196593, 251477, 126209,
    137962, 130689, 197874, 256211, 249453, 208300, 208319, 251491, 174044, 61352, 237587, 213291,
    153422, 233419, 246168, 23096, 32233, 78650, 208405, 208428, 254741, 153503, 51911, 67902,
    116572, 208468, 281595, 208483, 210382, 208506, 70328, 134163, 208540, 162694, 270077, 288119,
    208572, 283854, 208585, 208665, 82431, 52403, 186315, 286224, 6534, 104418, 208720, 208761,
    131033, 217609, 208815, 275794, 226354, 205040, 288079, 202642, 147872, 208844, 208863,
    237822, 250768, 289703, 113102, 208885, 280557, 255239, 251677, 232373, 236469, 208896,
    245272, 208940, 208965, 43364, 138703, 275869, 16800, 138738, 31304, 121493, 209068, 148156,
    193512, 117339, 279202, 276334, 148186, 217880, 291346, 117466, 153877, 91437, 76042, 168813,
    125188, 62678, 176058, 277794, 17068, 274957, 251888, 45271, 174612, 245933, 246417, 139111,
    222850, 63110, 243022, 17466, 209338, 209372, 172460, 63165, 45369, 83350, 203293, 83369,
    246445, 235427, 161252, 278164, 205174, 209446, 17658, 125601, 214126, 209510, 117996, 209558,
    209568, 68605, 143876, 154299, 209605, 179975, 118120, 183743, 285969, 228535, 180034, 209683,
    63623, 171387, 209696, 149049, 285700, 209743, 276107, 112772, 159684, 267192, 18202, 68718,
    193979, 118216, 35323, 139561, 209770, 277659, 159787, 68746, 35356]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [33844, 3, 35, 78320, 63839, 26133, 23947, 70634, 18401, 63812, 7284, 35924, 105834, 24070,
    7396, 236, 176199, 7314, 30261, 182413, 176246, 53869, 85573, 63982, 166090, 64095, 139770,
    18834, 7774, 108066, 30282, 64015, 78953, 128523, 47772, 92403, 281359, 71621, 205656, 54079,
    200328, 27216, 190406, 47467, 194819, 132851, 206440, 8800, 24512, 54105, 134503, 64813,
    139863, 160572, 24035, 121551, 696, 55021, 71786, 128535, 74687, 106210, 26348, 8176, 176404,
    44108, 19744, 83790, 190681, 131791, 24208, 8198, 92612, 73599, 24406, 69655, 64624, 28307,
    221995, 76584, 144988, 36886, 65545, 10120, 195681, 246621, 112018, 10159, 56666, 9123, 56892,
    210015, 211443, 184400, 86146, 21176, 11833, 8430, 24628, 43999, 113712, 47971, 33576, 964,
    106603, 66329, 142177, 128786, 113805, 101179, 20460, 71042, 187554, 9520, 135776, 235267,
    120507, 3198, 206713, 136792, 161583, 1932, 173402, 65770, 209891, 25309, 132664, 210665,
    37168, 87491, 194832, 159981, 209907, 127784, 96440, 156966, 118455, 163934, 10334, 135997,
    232965, 44267, 102317, 46116, 128546, 2767, 72652, 212494, 132690, 34353, 33346, 57510,
    102554, 193443, 11738, 86141, 78529, 12814, 107084, 278153, 110232, 25777, 284711, 38926,
    236072, 153023, 156004, 14758, 236991, 120177, 51722, 87920, 88647, 232806, 15618, 164007,
    158783, 126408, 224840, 252160, 214708, 62126, 202888, 202908, 274548, 70467, 7246]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 73532, 210835, 27264, 339, 45453, 30295, 193608, 111931, 8083, 205985, 63870, 100446,
    43642, 64178, 231440, 35991, 100503, 189481, 106178, 210988, 233245, 72289, 106197, 924,
    70965, 100909, 1418, 194227, 19908, 172098, 20428, 172672, 200010, 28129, 166130, 11170,
    238210, 210680, 92783, 277144, 35671, 102369, 111473, 152985, 275109, 5564, 279163, 23224,
    238469, 186448, 257945, 211701]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 27165, 73532, 68777, 210835, 160601, 33182, 8083, 665, 43642, 7660, 111931, 206424, 231440,
    71852, 55201, 180285, 1373, 924, 1418, 19908, 172098, 166130, 11170, 238210, 210680, 92783,
    35671, 111473, 225377, 140896, 136753, 215247, 152985, 224610, 238469, 167559, 40437]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 73532, 68776, 160601, 45453, 30295, 193608, 100447, 111931, 205985, 231440, 63870, 43642,
    48074, 210544, 133209, 89019, 71852, 106178, 233245, 180285, 135241, 1418, 189481, 194227,
    172098, 20428, 172672, 200010, 28129, 166130, 223441, 11170, 238210, 35671, 111473, 225377,
    90402, 136753, 203990, 87372, 279163, 238469]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [35378, 27165, 68777, 193608, 76481, 183821, 8083, 210835, 120567, 180342, 135185, 210988,
    194773, 235257, 233245, 203653, 180285, 1373, 924, 71137, 70965, 106157, 79021, 19908, 169586,
    129113, 28129, 152218, 205239, 114336, 11170, 102772, 58614, 238210, 210680, 72475, 35671,
    196324, 172255, 216408, 215247, 152985, 143393, 249834, 227919, 167559, 211701]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 43, 193362, 35378, 63839, 26129, 52, 63812, 33182, 7396, 30828, 18860, 29697, 18953, 29635,
    64055, 88322, 24070, 53811, 85641, 204505, 64161, 68857, 45446, 139770, 83726, 160573, 180285,
    200060, 18834, 106028, 209835, 63968, 54709, 204387, 47304, 30282, 35477, 18699, 48172,
    183857, 48851, 109151, 78369, 8617, 19535, 24628, 88370, 194827, 206424, 139863, 77089, 92612,
    190258, 43999, 8236, 121551, 171956, 7660, 109859, 1357, 54499, 113197, 211838, 134541, 41412,
    189005, 55661, 166130, 36695, 113840, 209872, 195607, 206287, 156966, 21202, 151735, 77032,
    64406, 100976, 76584, 20325, 9886, 9063, 206549, 190681, 142483, 101301, 169609, 79373,
    101179, 204665, 176797, 34298, 56087, 218367, 101036, 9656, 21531, 69450, 238548, 209891,
    132664, 122515, 114078, 205439, 49505, 212239, 184520, 220308, 219308, 207008, 112285, 145707,
    35671, 72572, 136573, 133267, 86146, 69618, 106518, 46912, 46836, 964, 151866, 114171, 85239,
    27880, 200665, 77340, 55201, 172683, 140560, 187554, 177012, 194260, 77522, 150484, 57805,
    169794, 204566, 33059, 44429, 65854, 89933, 50202, 209907, 31895, 12991, 71219, 58614, 3385,
    72497, 37237, 42575, 4049, 95179, 258498, 25336, 122151, 77584, 20764, 212637, 21704, 49616,
    10334, 94420, 3585, 3612, 58735, 2767, 106934, 3725, 74155, 136673, 110895, 72274, 41569,
    132046, 77779, 111473, 67136, 107084, 22278, 210070, 252218, 22373, 13205, 241038, 146018,
    268848, 216957, 13366, 269949, 229872, 160939, 257063, 157346, 44903, 250326, 146233, 205469,
    204785, 97474, 290487, 205508, 103175, 237364, 210182, 167036, 210202, 82032, 263094, 227734,
    51991, 205010, 30135, 230276, 210409, 274904, 293747, 61855, 6459, 82521, 6481, 287489,
    192027, 180929, 164347, 275774, 252720, 165999, 16376, 263163, 6823, 290280, 117167, 292888,
    210457, 167501, 216436, 167559, 40390, 167593, 40437, 126822, 274548, 70467, 273054]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [33844, 78320, 236, 7284, 35926, 105834, 27165, 176233, 30261, 68777, 176246, 64095, 160601,
    166090, 73745, 24035, 64813, 18485, 18884, 78953, 205656, 231440, 210835, 108066, 176404,
    19744, 111931, 203655, 43642, 71131, 1373, 24208, 83950, 54107, 64490, 77246, 11833, 47467,
    1124, 133209, 106210, 1971, 8206, 27426, 924, 71137, 44108, 28307, 83790, 1418, 71786, 19908,
    172098, 20460, 156395, 135776, 120507, 9123, 111291, 210680, 118455, 163934, 3412, 49717,
    50863, 46116, 89747, 78529, 136753, 225625, 25777, 205717, 152985, 156004, 51722, 87920,
    216262, 175273, 147552, 73278, 292066, 107343, 214708]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [78320, 27165, 68777, 98, 35926, 77052, 150235, 149151, 24170, 176233, 203655, 183801, 18674,
    42376, 7567, 24059, 24035, 71652, 100532, 79054, 46507, 120567, 78969, 54107, 92488, 175444,
    41318, 24956, 210833, 924, 111931, 36453, 151655, 252517, 85594, 7674, 94336, 21222, 31358,
    194697, 135166, 64490, 31523, 85960, 71131, 133209, 65405, 88901, 48139, 48003, 8206, 181068,
    106366, 131800, 100994, 8382, 66230, 79570, 55452, 70934, 24763, 20497, 31657, 43642, 70898,
    84971, 44108, 71764, 131586, 65142, 77201, 113999, 77246, 172098, 211232, 86054, 1781, 156395,
    212556, 142516, 79266, 2323, 48671, 135849, 142587, 211086, 87456, 69486, 49429, 87716, 44414,
    56398, 210680, 118455, 37220, 3412, 212645, 74537, 50863, 72669, 58748, 58758, 58460, 226747,
    136753, 25643, 32004, 216873, 58914, 38325, 136937, 191172, 285327, 201382, 175385, 204887,
    203990, 220932, 6084, 208395, 143393, 147552, 250100, 162859, 291403, 156235]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [78320, 7284, 68777, 98, 236, 105834, 77052, 149151, 108066, 176233, 18485, 120567, 100447,
    64036, 47467, 68878, 78969, 46507, 71652, 160601, 7567, 64656, 24035, 18674, 31358, 205656,
    166090, 85594, 133209, 111931, 92488, 64490, 231440, 85944, 7674, 26731, 134819, 21222, 78953,
    36453, 135166, 79570, 43642, 106210, 8206, 1418, 100994, 54107, 28069, 71786, 8382, 85960,
    66230, 9353, 2323, 87716, 44414, 74537, 145413, 50526, 57647, 1124, 48074, 44108, 43943,
    28307, 83790, 100233, 55112, 65142, 46576, 172098, 2215, 211232, 198970, 21337, 87612, 142826,
    30612, 112018, 120851, 24763, 9123, 111291, 65768, 84814, 87456, 69486, 189954, 56398, 118455,
    163934, 211443, 86402, 212494, 136114, 95289, 78529, 142967, 136753, 216873, 58914, 222999,
    195060, 38325, 136937, 285313, 227398, 205717, 203990, 87372, 130360, 208395, 162591, 168316,
    147552, 292066, 107343, 162859, 16549, 214708, 233583, 289764]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [105822, 27165, 68777, 35926, 134336, 77052, 150235, 78340, 30261, 203655, 108066, 18481,
    193387, 42444, 183801, 64095, 18884, 210835, 76481, 252662, 166090, 73745, 75078, 71648, 8441,
    210848, 19320, 120567, 19744, 54107, 41318, 24956, 877, 176404, 106366, 54208, 194697, 176552,
    64813, 71786, 252517, 135776, 142516, 69578, 181068, 106343, 28307, 187528, 180379, 10617,
    135333, 151061, 66230, 165498, 212556, 79266, 20497, 211072, 87716, 129195, 31657, 232693,
    71131, 65405, 48139, 88560, 924, 71137, 44108, 131800, 83790, 64947, 131586, 84731, 55101,
    79570, 86000, 77246, 113805, 49865, 24763, 9123, 48671, 184335, 233729, 197559, 33208, 210680,
    96393, 88484, 118455, 3412, 193710, 12394, 72576, 90092, 50863, 58147, 136606, 72669, 72679,
    113144, 58748, 29933, 211641, 25643, 58914, 166714, 72871, 245828, 38325, 75520, 122994,
    136937, 218499, 207476, 246654, 25777, 205716, 215247, 152985, 38918, 87920, 216262, 143393,
    211686, 6469, 281444, 162859, 214708, 211161, 68359]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [33844, 3, 78320, 63839, 68776, 70634, 18401, 7396, 7284, 24070, 236, 33182, 35918, 30261,
    105834, 53869, 78749, 118282, 176246, 100447, 176260, 176235, 85120, 200066, 85573, 85536,
    140016, 85778, 139770, 166090, 30282, 43621, 108066, 160601, 29635, 287, 7774, 24183, 78953,
    176471, 210544, 140011, 29697, 205656, 106028, 139863, 231440, 18485, 194827, 112840, 71786,
    47467, 63968, 48074, 83790, 54107, 109151, 64813, 64490, 206440, 204505, 43642, 64104, 24035,
    44108, 36227, 665, 54883, 211859, 92612, 111931, 121551, 696, 209797, 180285, 133209, 106210,
    26348, 135241, 24208, 8206, 73599, 36358, 33576, 964, 76584, 200667, 172098, 206713, 74064,
    1124, 24628, 71579, 77032, 64404, 47971, 64624, 46836, 190681, 66360, 113797, 135776, 166130,
    9123, 161583, 111291, 254449, 10982, 184400, 232709, 86146, 50526, 136753, 57647, 8430, 24617,
    25058, 134819, 113712, 28307, 1418, 20407, 106603, 87557, 128794, 101179, 87612, 20460, 66370,
    72026, 112018, 235267, 1932, 89262, 77522, 65768, 11044, 132664, 206287, 120031, 65854, 86229,
    92954, 210665, 37168, 184520, 156966, 118455, 163934, 212009, 190840, 135997, 101724, 102317,
    72572, 11314, 49717, 136525, 170022, 2767, 212494, 95289, 34353, 58308, 12527, 223521, 31772,
    72753, 56469, 71306, 57492, 22144, 111473, 225377, 78529, 209977, 66148, 114126, 140896,
    90402, 107084, 237302, 275598, 205717, 103175, 203990, 87372, 14758, 5556, 236357, 202230,
    87920, 224610, 227734, 70350, 165314, 29209, 147552, 292066, 6481, 107343, 214708, 138605,
    82689, 155252, 155265, 40288, 265574, 160295, 202888, 40437, 275400, 289764, 213764]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16, 35, 78308, 35926, 73532, 7314, 88322, 68878, 24512, 26133, 105817, 193608, 78426, 205985,
    63870, 190406, 64015, 30295, 189481, 252514, 74695, 142155, 210015, 90019, 145413, 233245,
    74686, 69618, 119920, 89019, 71852, 132851, 128535, 8800, 36886, 142177, 71042, 246621,
    101049, 238210, 72652, 80683, 13085, 193443, 11738, 86141, 72813, 172248, 236908, 153023,
    88647, 7246]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [18466, 52, 105817, 205343, 88322, 26129, 18860, 18953, 18674, 18834, 68878, 109458, 252514,
    7660, 74897, 206422, 47304, 120567, 76997, 19535, 1187, 180380, 183857, 135709, 55201, 71971,
    78753, 69618, 48851, 27526, 128053, 955, 21222, 113197, 8236, 89019, 71852, 198970, 36695,
    113840, 209891, 169794, 87456, 86402, 74537, 46972, 145413, 136573, 72652, 66028, 75273,
    77732, 86141, 67136, 189565, 227398, 126740, 172248, 210182, 5433, 272871, 202072, 29136,
    156050, 162591, 168316, 290280, 16549, 144757, 233583, 233146]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [78308, 52, 73532, 105817, 205343, 88322, 26129, 68799, 188950, 18860, 41270, 24512, 68878,
    78426, 74897, 252514, 64130, 64015, 189481, 135709, 53965, 88750, 34113, 142155, 76801,
    125759, 183857, 142177, 71971, 90019, 77771, 78753, 1187, 27526, 45693, 128053, 54582, 89019,
    198970, 140596, 201027, 87456, 69486, 129160, 129180, 238210, 86402, 74537, 46972, 145413,
    160008, 66028, 75273, 77732, 86141, 233245, 240796, 189565, 243448, 130131, 25777, 172248,
    236908, 153023, 5433, 118816, 120177, 29121, 29136, 156050, 39554, 88647, 162591]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 7314, 182413, 35926, 73532, 18953, 27165, 26129, 63812, 63870, 47772, 24512, 64015, 206424,
    92403, 190406, 18834, 7660, 134503, 132851, 55201, 210015, 64095, 69618, 1139, 221995, 71852,
    9520, 246621, 120507, 136792, 209891, 56892, 35671, 46116, 136573, 102554, 89747, 193443,
    11738, 86141, 67136, 11833, 25777, 153023, 5433, 158783, 126408, 290280, 202908, 7246]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 43, 193362, 35378, 63839, 26133, 23947, 68777, 27165, 63812, 35877, 35924, 43566, 70634,
    29701, 203655, 134336, 92403, 64055, 24070, 182413, 150235, 53811, 30261, 108066, 63968,
    47467, 35477, 64095, 41318, 64036, 166090, 160573, 210848, 53881, 210835, 42444, 73745,
    180285, 76481, 176327, 120809, 68857, 19744, 54079, 8083, 75078, 53869, 18834, 120567, 142135,
    64656, 204387, 209835, 135185, 8800, 139770, 8441, 69655, 64930, 28307, 54107, 36296, 139837,
    64813, 190406, 18884, 8430, 8236, 121543, 71786, 79021, 131791, 1971, 44108, 31455, 78369,
    194819, 206424, 200060, 109859, 83950, 176404, 71137, 88370, 100976, 83790, 203723, 66230,
    235257, 160040, 211072, 69188, 7660, 46912, 1373, 71579, 106343, 106366, 100909, 139863,
    211213, 55101, 9886, 144988, 19908, 65545, 48452, 142516, 9123, 206713, 177012, 173402,
    209891, 108319, 210665, 84847, 37168, 71244, 72475, 50373, 156376, 50863, 57082, 113144,
    29933, 41569, 86146, 11833, 84971, 27426, 924, 77032, 43999, 47971, 221995, 964, 65142,
    220365, 46576, 86000, 9406, 21277, 77246, 48502, 113805, 101179, 87612, 187554, 55661, 136792,
    56164, 155622, 49333, 162017, 120516, 79859, 12018, 238548, 204566, 122515, 65854, 37699,
    209907, 210680, 182528, 232693, 190295, 37237, 3403, 42575, 163934, 3412, 25336, 21704,
    112285, 35671, 175893, 102317, 12394, 72572, 11314, 112303, 12428, 46116, 72679, 69942, 58748,
    33346, 102554, 152353, 80581, 193443, 26528, 211641, 20233, 251144, 207151, 191025, 13205,
    241038, 152431, 235678, 268848, 90692, 166671, 13366, 44891, 13469, 229872, 72871, 146233,
    44980, 173244, 205469, 28984, 25777, 284711, 191479, 205716, 51126, 118664, 172255, 210182,
    216408, 215247, 152985, 38918, 210202, 266321, 60592, 156004, 87920, 119603, 211674, 164029,
    73278, 222754, 281239, 245223, 158783, 6605, 281444, 126408, 165999, 284024, 214708, 245332,
    29367, 167559, 211701, 202908, 274548, 70467]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [33844, 105844, 23906, 105822, 8249, 7396, 176246, 18401, 183821, 7314, 24207, 128535, 70965,
    128523, 194773, 193391, 74687, 26348, 8176, 180342, 92612, 1357, 24588, 54042, 206440, 190681,
    135776, 56666, 56892, 302, 24208, 30800, 73599, 36886, 142177, 48967, 20460, 71042, 10120,
    161583, 189263, 132664, 95091, 159981, 102772, 96440, 49596, 232965, 11738, 78529, 107084,
    21176, 22662, 51722, 143393, 15521, 164007, 82288, 230276, 230357]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [105822, 182301, 236, 105844, 210524, 33182, 45446, 88322, 193391, 83726, 100503, 24207, 183801,
    24956, 64556, 252662, 42423, 194697, 30282, 204505, 64161, 74687, 877, 88560, 70965, 19320,
    135776, 56892, 65405, 8176, 30800, 92612, 181068, 24588, 46836, 252517, 9063, 212239, 102772,
    156966, 73734, 200204, 142156, 113197, 88086, 64947, 151061, 36886, 55201, 48967, 172683,
    83983, 56087, 79266, 161583, 9656, 132664, 205439, 33208, 31657, 96393, 88484, 96440, 49596,
    135997, 72669, 111473, 107084, 210070, 223756, 195060, 269949, 166714, 245828, 75520, 74575,
    143393, 234473, 162785, 213590, 40437, 284415]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [33844, 236, 33182, 7396, 176246, 18401, 8249, 7314, 78953, 30282, 193387, 64161, 24035, 70965,
    47772, 135776, 74687, 26348, 24208, 8176, 24628, 92612, 1357, 190681, 166130, 56892, 159981,
    73599, 128523, 206440, 36886, 55201, 20460, 71042, 156395, 10120, 161583, 9656, 69450, 169794,
    12921, 132664, 212239, 194832, 12991, 58614, 96440, 156966, 232965, 101869, 77779, 11738,
    111473, 78529, 67136, 107084, 21176, 51722, 224610, 164007, 230276, 225469, 230357, 6481,
    40437]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [23906, 105822, 182301, 63878, 105844, 33182, 45446, 88322, 24207, 189636, 100416, 100503,
    211333, 176246, 7314, 131354, 24956, 65405, 64556, 252662, 42423, 78417, 18699, 877, 46842,
    19320, 199534, 56892, 204505, 105859, 64161, 74687, 8176, 30800, 70965, 181068, 1342, 31492,
    194773, 252517, 9063, 20549, 95091, 102772, 168002, 193391, 43596, 24512, 302, 88560, 180342,
    73599, 181117, 24588, 24406, 142156, 64947, 128523, 54042, 1990, 151061, 278206, 36886, 55201,
    83983, 133981, 79266, 9656, 33208, 212239, 159981, 31657, 96393, 88484, 135997, 233245,
    127938, 74575, 22662, 143393, 15521, 234473, 211779, 211820, 107311, 213590, 250634, 284415]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [63812, 52, 47232, 47279, 74659, 70610, 63839, 68756, 35396, 46784, 63989, 68889, 43709, 64055,
    42376, 149151, 171, 24170, 53869, 53906, 84616, 24956, 18767, 181423, 18522, 180285, 189708,
    18953, 71504, 41270, 85641, 18674, 85594, 24523, 210833, 200234, 140000, 127026, 8206, 125834,
    43942, 54499, 8364, 574, 43751, 118425, 8236, 183600, 200153, 110841, 200117, 113514, 180510,
    92430, 26287, 206398, 8957, 43919, 21222, 183803, 139971, 200089, 64910, 54944, 94336, 100299,
    222380, 69594, 135229, 109859, 537, 135140, 200243, 36372, 169502, 79021, 252517, 64895, 7918,
    175444, 64095, 69611, 79089, 106028, 71764, 79054, 131447, 1079, 19535, 88880, 200204, 8995,
    189345, 193985, 131802, 43164, 19092, 19602, 8382, 204397, 19625, 135185, 200319, 200326,
    200346, 64797, 8515, 200362, 64850, 27541, 19848, 126689, 71648, 106300, 54022, 71131, 88560,
    54627, 7674, 21188, 21406, 77510, 161565, 200463, 41414, 163856, 66287, 200373, 200410,
    242306, 140487, 144989, 20396, 177407, 142789, 11875, 172683, 200697, 56641, 9181, 27971,
    101511, 227132, 135860, 10248, 88392, 69800, 37087, 133941, 19861, 165940, 184174, 206551,
    76228, 94756, 101941, 9975, 189407, 189005, 200495, 200501, 71039, 70934, 200682, 71043,
    200537, 101021, 250953, 230850, 119738, 49060, 109172, 189950, 135849, 214442, 164243, 26783,
    135889, 200592, 9799, 144333, 10300, 32898, 101623, 12165, 89954, 122263, 28657, 182528,
    136475, 132868, 72576, 99097, 28878, 214491, 95352, 29929, 133869, 87512, 131586, 85960, 2045,
    65086, 2068, 125845, 77246, 156687, 200665, 140536, 77256, 48432, 136380, 86054, 135473,
    163875, 127505, 176805, 140175, 119126, 1841, 113771, 140641, 151927, 48739, 266379, 37042,
    140686, 200614, 122096, 56830, 77522, 50615, 21555, 92708, 11044, 57845, 109713, 114358,
    200773, 254648, 12956, 86246, 80014, 161620, 31657, 154673, 110966, 50343, 96402, 72482,
    95147, 90019, 12312, 49650, 75223, 100321, 74537, 89492, 90153, 44716, 25469, 96958, 44774,
    21074, 22199, 41448, 87759, 102592, 177361, 65375, 246129, 142433, 58549, 50583, 66187, 19783,
    88458, 55917, 200524, 114045, 151973, 69850, 106789, 107850, 122132, 160057, 150484, 10970,
    188827, 249782, 92869, 88548, 169794, 251020, 79512, 125878, 28030, 127262, 232539, 87716,
    89942, 200806, 114383, 96343, 50256, 200646, 200828, 3385, 44558, 96819, 135965, 20819,
    108658, 157058, 122176, 250143, 110864, 20864, 118472, 109772, 13064, 201056, 25394, 159993,
    114450, 89693, 145448, 201084, 145459, 25453, 71279, 200976, 90234, 140359, 114523, 114549,
    66069, 86558, 25601, 3824, 42937, 22223, 20197, 226747, 222127, 101932, 57769, 120516, 84814,
    2484, 167996, 12402, 118603, 58132, 57082, 3682, 99162, 29917, 76411, 210688, 129441, 152344,
    114540, 70130, 199627, 22089, 87764, 175052, 149775, 30659, 243107, 182644, 278828, 13381,
    256454, 220065, 80927, 201254, 31275, 151184, 242881, 255855, 177649, 251224, 290212, 201366,
    191194, 136948, 201382, 235832, 285752, 241195, 212873, 234098, 177729, 172971, 173648,
    201424, 175385, 259096, 140995, 177848, 266782, 223876, 170519, 100365, 99781, 181888, 201456,
    268893, 212973, 173696, 201577, 201589, 276606, 123311, 152609, 201631, 220786, 290749, 14115,
    201689, 222614, 201705, 290253, 203906, 230026, 271824, 137547, 95544, 201766, 4979, 5007,
    5008, 201818, 33414, 201836, 5103, 115578, 201845, 46273, 5222, 262945, 253017, 226200,
    289416, 155897, 204887, 173815, 123670]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [234173, 119518, 60355, 201965, 158007, 14735, 60424, 201971, 216409, 237380, 286555, 220932,
    201990, 115849, 115871, 279441, 5376, 172561, 115921, 202031, 158092, 171698, 191523, 202131,
    283805, 202186, 51564, 5620, 51577, 243579, 39196, 202217, 29123, 178658, 285869, 202230,
    261496, 175261, 230219, 210351, 147067, 236380, 130712, 67812, 219764, 217486, 230227, 147163,
    84400, 253109, 213333, 51809, 6057, 214637, 153431, 174087, 202293, 202314, 241544, 281800,
    153533, 247458, 158634, 215390, 202330, 202341, 222750, 61555, 104055, 15758, 202421, 202451,
    116704, 251560, 39678, 116759, 202486, 147618, 175755, 15948, 245200, 202506, 208585, 187915,
    286635, 288276, 202566, 274904, 32301, 253189, 254308, 178984, 147721, 249595, 107318, 141346,
    238363, 143497, 208688, 264320, 238140, 6607, 52433, 161184, 144654, 116971, 134312, 52514,
    124715, 253251, 141436, 117066, 16415, 16456, 39996, 292798, 253276, 255698, 104610, 202646,
    32427, 202671, 290280, 254045, 213645, 202693, 202732, 202746, 247677, 272269, 251682, 202793,
    138608, 272557, 217782, 138735, 16820, 258610, 31304, 141529, 138758, 117271, 216432, 180994,
    153780, 247335, 202937, 138961, 202949, 273054, 249768, 16971, 225043, 271720, 202981, 240500,
    221682, 76042, 198703, 174472, 150140, 203056, 203072, 17068, 179376, 84478, 62810, 62862,
    29481, 154122, 255313, 17252, 253520, 283915, 253541, 17306, 83183, 213947, 93566, 253606,
    155323, 253617, 255356, 267164, 245477, 40576, 171301, 98171, 150217, 290296, 245567, 203312,
    253692, 228383, 163345, 125513, 203354, 203375, 203407, 198156, 277774, 63623, 183155, 203526,
    42320, 53684, 92324, 203562, 63701, 23839, 203589, 174858]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35, 26129, 35863, 68785, 35378, 68819, 88322, 212316, 83679, 204505, 18549, 30282, 18860,
    29635, 42392, 30828, 7457, 403, 41318, 47474, 63982, 7451, 100493, 200060, 30267, 24070,
    120567, 18805, 53811, 18823, 64161, 317, 204540, 188584, 109151, 121832, 47304, 41404, 259759,
    120544, 47652, 24059, 8617, 270964, 206422, 69188, 163706, 71827, 19481, 19488, 43573, 987,
    19300, 194827, 151655, 26579, 44108, 181058, 88370, 135166, 19328, 134502, 54898, 183857,
    88073, 18834, 88901, 107786, 84991, 31400, 109126, 19084, 54529, 54641, 205744, 48003, 71137,
    1406, 76260, 8765, 65142, 161959, 56164, 10835, 48663, 69618, 19678, 7660, 106516, 88086,
    64707, 36489, 44079, 101348, 204713, 44234, 220308, 219308, 131733, 144541, 184577, 95419,
    43849, 1056, 19695, 135241, 20269, 113197, 100976, 135333, 151866, 184033, 113999, 142483,
    122219, 216544, 26615, 211232, 206564, 206586, 127914, 101466, 200011, 79262, 79266, 20497,
    109525, 101036, 9117, 74728, 210644, 9656, 142587, 197520, 109693, 48757, 35553, 89205,
    194926, 48802, 109956, 49364, 95028, 34530, 204566, 12898, 108632, 216655, 129204, 49505,
    149628, 31895, 50358, 156966, 258994, 21634, 204624, 77598, 20764, 21704, 194070, 160008,
    136138, 171543, 45713, 136313, 25643, 48851, 151735, 127192, 79570, 122013, 114171, 142387,
    9063, 101301, 128786, 55201, 231032, 20460, 119940, 171456, 156395, 79399, 212556, 56048,
    24763, 120507, 166130, 2323, 36695, 113840, 177012, 128771, 9200, 106427, 49206, 84001,
    149556, 206777, 183369, 79503, 9854, 155622, 177422, 109986, 33059, 212239, 71219, 50286,
    188315, 86402, 243176, 172900, 4184, 58147, 3662, 57114, 266274, 21115, 111473, 67136, 57571,
    95398, 170246, 164718, 191214, 143014, 205469, 76646, 253843, 99465, 228680, 250467, 268266,
    73008, 246054, 22602, 214527, 123523, 78037, 91371, 130069, 97896, 178251, 217228, 103228,
    167036, 253871, 255899, 51774, 251039, 6075, 51854, 208395, 211663, 193037, 52175, 186248,
    205018, 292846, 104341, 82521, 164347, 6564, 131055, 174292, 16376, 290305, 198679, 16549,
    293403, 253317, 138478, 40390, 159130, 240113, 261729, 32558, 17096, 172460, 17518, 70537,
    23822, 41101]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [27245, 29697, 45446, 83726, 24087, 84625, 78731, 18649, 78770, 182301, 27261, 70659, 139770,
    192580, 63912, 33182, 43126, 64206, 108264, 43642, 36453, 206403, 205343, 18796, 204517,
    24628, 77032, 71590, 19320, 194697, 64656, 24229, 206460, 65405, 100923, 36131, 26709, 30800,
    24622, 181092, 924, 64406, 69217, 64490, 134484, 156600, 144906, 144122, 180531, 56023, 18699,
    88862, 100669, 64518, 55383, 87529, 79653, 171518, 112018, 20549, 220283, 132664, 184520,
    37220, 207008, 37301, 93051, 80210, 20233, 1267, 71813, 84971, 43999, 106366, 65424, 69106,
    211838, 55882, 19876, 57672, 145032, 2215, 169609, 180479, 109906, 176797, 161537, 56087,
    9809, 206649, 165284, 79859, 195720, 168582, 156435, 131628, 72497, 235112, 216586, 42575,
    176938, 69905, 74155, 80694, 31816, 136753, 34801, 160939, 44903, 218526, 137313, 283453,
    207803, 287556, 207868, 248471, 153422, 208407, 254741, 51991, 208518, 191863, 6481, 126391,
    229635, 205593, 213690, 156235, 68345, 82982, 83220, 45347, 209446]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47222, 107635, 132552, 258, 180233, 45446, 27189, 7605, 42810, 47353, 78731, 85534, 68878,
    27261, 53973, 70657, 105944, 41204, 180, 24496, 47427, 43643, 26732, 36453, 36402, 194697,
    54672, 108264, 8291, 53992, 89018, 34063, 64404, 47555, 19320, 199525, 64561, 155487, 100463,
    33293, 168525, 42818, 205264, 223434, 55699, 79859, 195720, 159980, 207022, 136844, 12814,
    47912, 26709, 24272, 84971, 85819, 176148, 203773, 87188, 33242, 19876, 36583, 195577, 74182,
    2215, 109906, 197604, 145086, 56087, 1895, 112219, 136462, 20120, 165284, 50142, 86311, 37220,
    102236, 58009, 49604, 194049, 49688, 156886, 121586, 37551, 142967, 129630, 93364, 191245,
    13735, 254106, 220853, 261393, 60243, 115774, 78077, 283593, 191863, 259455, 125154, 205732,
    165871, 83309, 291784, 18262]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47222, 78320, 107635, 132552, 27189, 18608, 83726, 29697, 78731, 41282, 27261, 85534, 18649,
    24087, 68878, 109454, 53973, 41204, 100447, 134221, 160601, 36453, 108264, 46507, 180, 30307,
    205343, 105944, 111250, 54777, 27861, 53851, 18796, 47427, 77032, 36402, 47555, 166081,
    134420, 47646, 33182, 43642, 64404, 64490, 85819, 203773, 134819, 69104, 100669, 184125,
    20120, 173181, 86273, 37220, 207022, 156887, 24548, 34063, 48090, 43999, 96137, 72348, 72360,
    36583, 55383, 2215, 169609, 194242, 10086, 206053, 112018, 197606, 112219, 94804, 56251,
    165284, 154620, 98967, 189954, 184520, 45563, 72497, 235112, 72545, 49688, 58806, 136767,
    44903, 254106, 115774, 207868, 51991, 191863, 156235, 68345, 205109, 165871, 95724, 291784,
    18262, 53714]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [47222, 107635, 68777, 258, 45446, 27189, 7611, 47353, 24036, 192580, 29697, 53992, 63912,
    43643, 29831, 150233, 24496, 181480, 19320, 206403, 204517, 194697, 8291, 33182, 18786,
    100463, 8176, 26732, 69217, 89018, 210999, 64119, 33293, 24229, 48204, 48356, 150378, 144122,
    119752, 207022, 205216, 65405, 924, 47555, 204619, 254454, 58009, 4239, 12814, 21167, 21171,
    69578, 26709, 84971, 19729, 64947, 84731, 19876, 36583, 55383, 195577, 34442, 2215, 28362,
    171518, 205264, 180479, 109906, 197604, 229782, 56087, 79790, 1895, 20046, 136462, 222446,
    20120, 79859, 195720, 33208, 156435, 37220, 72497, 102236, 49616, 136844, 132707, 156886,
    37551, 57593, 67170, 31816, 211641, 129630, 157403, 254106, 207803, 280402, 115774, 207868,
    262971, 248471, 126391, 213690, 259455, 125154, 205734, 165871, 42745, 40600, 216526, 291784,
    35845]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 47222, 35863, 203626, 31133, 132552, 35440, 68785, 107635, 47250, 27189, 159836, 180233,
    258, 78725, 85530, 42810, 64004, 53981, 139715, 142102, 180223, 7457, 83679, 31335, 19053,
    100449, 29635, 64021, 27200, 30267, 7605, 24496, 73544, 180, 89018, 30561, 183267, 18549,
    105944, 43643, 36402, 54672, 669, 88059, 206422, 36384, 41204, 64534, 47555, 7986, 151655,
    203686, 168525, 8291, 64042, 71827, 19481, 106036, 48329, 106129, 180428, 203773, 41404,
    83747, 100644, 203797, 100493, 19695, 135241, 20269, 26732, 71137, 77033, 87188, 88086, 54427,
    47784, 134502, 154541, 18834, 1056, 8349, 7712, 33889, 36903, 101213, 207022, 50811, 58068,
    21124, 1090, 183289, 48003, 31400, 85922, 34063, 85819, 181058, 48090, 24649, 25058, 223109,
    46836, 161959, 184033, 176712, 174889, 206564, 206586, 194242, 45953, 229782, 111329, 101348,
    49081, 56703, 55699, 128771, 199053, 106717, 222432, 20120, 149468, 88599, 163846, 12898,
    195623, 219308, 4051, 58009, 194049, 136844, 243176, 136270, 156886, 171543, 95398, 31969,
    67170, 45713, 25643, 47912, 70906, 54815, 30800, 64778, 176148, 127192, 64350, 78977, 36489,
    36583, 80291, 195577, 113999, 142483, 2215, 34459, 21286, 127226, 26615, 211232, 48504,
    127914, 79262, 212556, 145086, 109633, 109525, 9117, 108547, 33688, 156933, 112219, 20030,
    273428, 136462, 183369, 49294, 89233, 155622, 11965, 89880, 56849, 50142, 120635, 214464,
    120641, 252840, 31897, 209923, 28603, 86311, 114419, 102236, 95191, 140264, 11653, 77771,
    121586, 37551, 35744, 2980, 10593, 120700, 289460, 143022, 254106, 246054, 220853, 261393,
    60241, 78077, 115834, 255899, 76922, 233385, 272925, 147304, 204048, 191863, 186248, 247495,
    147587, 121322, 204084, 270081, 224788, 234578, 237734, 45180, 162858, 82659, 144659, 240156,
    153752, 143763, 202912, 52832, 286077, 29424, 148263, 32554, 253642, 221810, 291784, 18262]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [18361, 68819, 35378, 18860, 24036, 27261, 63982, 35918, 87332, 68878, 53992, 36453, 183857,
    43558, 41282, 210987, 26579, 88322, 200060, 36441, 8895, 45488, 19300, 108264, 150378, 54641,
    205744, 44079, 111473, 142967, 53811, 212316, 106516, 44108, 19725, 109151, 47652, 96137,
    254228, 56193, 79859, 216655, 71219, 188315, 136313, 51774, 210419, 244239, 163016, 222817]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [18325, 210818, 18361, 90, 35378, 18860, 27261, 24036, 41251, 43600, 74704, 134872, 19369,
    64207, 53992, 113472, 68878, 36453, 41282, 71538, 87392, 108093, 25032, 54898, 108264, 79120,
    135292, 106516, 181103, 92613, 36441, 19725, 74970, 176346, 96137, 254228, 36521, 206053,
    211056, 56193, 83997, 109229, 281668, 107096, 4609, 140947, 75675, 25981, 139039, 222817]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [18325, 18361, 68819, 90, 35918, 27261, 24087, 43600, 41251, 87332, 68878, 64207, 30828, 19369,
    134872, 41282, 200060, 87317, 36453, 210987, 232911, 8895, 108264, 26579, 79120, 11947,
    102564, 68987, 106516, 25032, 94853, 181103, 44108, 92613, 36441, 88370, 76260, 74970, 7774,
    176346, 96137, 89028, 254228, 206053, 44079, 211056, 281668, 49688, 107096, 222562, 4609,
    140947, 51774, 256730, 158754, 220116, 163016, 172460]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [18361, 68819, 90, 35378, 18860, 47353, 24036, 73527, 64207, 74704, 87332, 53992, 146, 200060,
    188538, 113472, 134872, 7451, 150378, 87392, 189636, 106516, 45488, 54898, 205744, 56193,
    102564, 212316, 69578, 69201, 26709, 94853, 181103, 44108, 92613, 48388, 254228, 199400,
    165413, 79790, 142587, 49222, 281668, 57626, 227177, 4609, 244902, 38716, 51774, 222821]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 47222, 35863, 132552, 68819, 68785, 32775, 27189, 159836, 24087, 258, 35918, 78731, 63982,
    41204, 47427, 41251, 53973, 68878, 7457, 18584, 85534, 83679, 18549, 30828, 100493, 105944,
    27261, 41282, 30267, 47304, 29733, 100463, 64042, 7451, 85922, 47555, 160601, 113544, 100644,
    8118, 64556, 8617, 206422, 36402, 69104, 54777, 53811, 19084, 47646, 36453, 669, 151655, 8291,
    44108, 7712, 71827, 64818, 88073, 1124, 34063, 203773, 7774, 203797, 54641, 203664, 108264,
    27857, 42392, 88901, 85819, 176148, 24649, 19725, 1406, 88086, 74970, 203708, 134502, 199525,
    205744, 19481, 48663, 69618, 211893, 20269, 24548, 106129, 64404, 47784, 26579, 65142, 216544,
    204566, 173181, 86273, 96417, 49604, 69188, 70898, 19695, 25058, 180428, 134819, 72348, 2254,
    194242, 206053, 197604, 145086, 44079, 24763, 9117, 55699, 142587, 197524, 156933, 112219,
    48802, 184125, 20120, 162008, 96665, 102716, 163846, 50142, 12898, 108632, 216655, 129204,
    49505, 149628, 86089, 50358, 86402, 49688, 156887, 171543, 142967, 136767, 45713, 25635,
    189565, 10593, 47912, 27704, 31400, 48090, 88370, 127192, 46836, 145586, 33242, 96137, 72360,
    79570, 36583, 210602, 195577, 132979, 184033, 113999, 86037, 2215, 211232, 206564, 55286,
    1781, 156395, 212556, 229782, 79266, 166134, 36695, 9656, 177012, 56193, 106427, 11947, 89233,
    165284, 254589, 88174, 56849, 192710, 66611, 31895, 71219, 50286, 258498, 58009, 58634, 95191,
    206815, 89453, 161827, 84136, 77771, 201001, 111473, 37551, 71117, 70958, 95398, 2980, 177629,
    262109, 287317, 267839, 143022, 254106, 5121, 25797, 254115, 60243, 115774, 255899, 51348,
    76922, 233385, 236097, 158122, 243539, 169285, 214613, 51774, 208395, 250580, 219711, 218739,
    257716, 147320, 250061, 15691, 168316, 213466, 204048, 191863, 186248, 68033, 121322, 204090,
    213571, 224788, 158754, 240156, 153752, 40390, 253930, 127484, 250086, 156235, 221648, 217884,
    205732, 165871, 163016, 254501, 209368, 172460, 17518, 68667, 291784, 18262]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [18325, 26129, 18860, 43600, 107635, 18608, 212316, 111250, 100447, 88322, 30307, 18796, 18834,
    120544, 54529, 210544, 134420, 64490, 183857, 53851, 33182, 232911, 1267, 41404, 169208,
    205656, 194827, 210987, 56251, 79835, 144541, 131761, 205343, 68987, 133209, 106518, 107786,
    48003, 106118, 181092, 109151, 55383, 9917, 142483, 26615, 20460, 127914, 128746, 56048,
    20497, 87220, 44234, 109956, 154620, 84057, 33059, 58806, 107084, 260984, 146506, 34827,
    118816, 204965, 233078, 256730, 51991, 68345, 205115]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [18325, 18361, 31133, 47250, 107635, 180235, 43600, 111250, 134956, 18608, 42810, 31335, 100447,
    19053, 232911, 87332, 33510, 19369, 64021, 180223, 150244, 87317, 131761, 64207, 106118,
    25032, 54831, 8895, 8349, 30561, 169208, 210987, 79120, 36903, 211056, 102564, 43955, 48003,
    94853, 41404, 89019, 54427, 83747, 89028, 142483, 205264, 56703, 87220, 222432, 119165, 89880,
    125906, 57629, 107084, 107096, 222562, 260984, 140947, 254566, 90930, 146506, 256730, 235147,
    45180, 131038, 144659, 286077, 68345, 148242, 148263, 148371, 98549]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [18325, 18361, 105817, 23913, 26129, 18608, 43600, 18860, 111250, 31335, 100447, 206314, 134956,
    31165, 88322, 33510, 361, 24366, 19053, 232911, 183857, 205343, 53851, 18796, 100417, 45693,
    30561, 169208, 64021, 180223, 25032, 210544, 100532, 135020, 87317, 133209, 106118, 1228,
    54831, 181092, 8895, 246001, 89028, 55383, 26611, 127750, 211056, 87220, 71073, 92837, 119165,
    30958, 33266, 107084, 222562, 90930, 235147, 230644, 68345]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [203626, 31133, 26129, 35378, 47250, 18860, 43600, 33510, 107635, 180223, 19053, 212316, 180235,
    200060, 88322, 42810, 31335, 18796, 109454, 29635, 203686, 64021, 111250, 7605, 107786, 26732,
    183857, 8895, 19300, 270964, 36903, 48003, 71137, 77033, 41404, 8349, 120544, 8765, 169208,
    168525, 210987, 34530, 77598, 136844, 106516, 43955, 76260, 109151, 54672, 176712, 142483,
    127226, 26615, 127914, 128746, 79262, 101348, 211056, 136462, 222432, 79859, 89880, 33059,
    252840, 220308, 114419, 194049, 205469, 220853, 123523, 78077, 52175, 45180, 40500]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43, 47222, 18361, 35378, 132552, 68819, 107635, 27189, 45446, 7457, 212316, 29635, 7605, 43643,
    7451, 53992, 42810, 150233, 24036, 18860, 70657, 47353, 113472, 180233, 258, 88322, 108093,
    30282, 41204, 200060, 8617, 118323, 194697, 164367, 206403, 277918, 64042, 29831, 54672,
    139715, 33182, 41404, 150378, 47555, 99745, 54898, 8291, 47724, 47882, 31335, 30267, 45488,
    259755, 64307, 33889, 30372, 54641, 73745, 24496, 100449, 181480, 19678, 33293, 26732, 181058,
    89018, 109151, 134502, 987, 26709, 20269, 71137, 25058, 203773, 194031, 48307, 19084, 203797,
    205744, 112219, 106516, 48003, 88086, 19300, 163719, 26615, 205264, 55699, 37656, 112880,
    9809, 3332, 150518, 3859, 21171, 69578, 1056, 88901, 77452, 48139, 135241, 183293, 84971,
    144141, 19876, 222197, 171488, 34442, 65193, 34459, 21286, 227093, 109615, 206586, 36903,
    127914, 200011, 223434, 111991, 101348, 9117, 48663, 79790, 254454, 136462, 149556, 135932,
    222446, 20120, 79859, 79991, 33208, 195623, 86311, 156966, 219308, 204624, 58009, 77598,
    194049, 215163, 10342, 136844, 131733, 134596, 96649, 21124, 156908, 12814, 102652, 25643,
    47912, 70906, 30800, 72087, 76260, 64947, 135333, 183628, 131651, 36583, 55383, 65142, 192671,
    195577, 136350, 176712, 2215, 211232, 128786, 3075, 69357, 1781, 212556, 197604, 56087, 24763,
    20497, 109525, 2323, 161975, 142587, 48679, 20046, 194926, 65701, 20096, 73799, 96255, 49364,
    21599, 205792, 125921, 95028, 66520, 34530, 195720, 204325, 229806, 96743, 193675, 188315,
    114419, 102236, 46634, 25336, 93022, 165308, 4239, 11649, 149735, 156886, 37551, 57593, 67170,
    35744, 268456, 129630, 128220, 227177, 191172, 191245, 259775, 254106, 220853, 170695, 137642,
    157842, 254397, 280402, 115774, 262971, 214586, 78077, 115834, 5299, 255899, 248471, 51774,
    51854, 245183, 182055, 234578, 6534, 45180, 112675, 213690, 241837, 40390, 259455, 117488,
    279229, 125154, 165871, 167661, 222821, 263499, 204377, 203107, 53110, 91617, 203125, 171196,
    97988, 148492, 234971, 221820, 168206, 23779, 23822, 35845]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [35863, 68777, 403, 73527, 63982, 27200, 42392, 117, 27473, 74037, 189636, 8176, 252662, 7968,
    194827, 47304, 84625, 46912, 107786, 246103, 121832, 47652, 206424, 19481, 63912, 146, 203653,
    48172, 88370, 69217, 134421, 78981, 8539, 84731, 44338, 74182, 216544, 210644, 50313, 220308,
    207022, 34641, 43849, 65405, 69618, 151735, 19729, 79570, 84675, 184033, 122219, 69331,
    101466, 44079, 119752, 36695, 197520, 214463, 48757, 219471, 183369, 109964, 109986, 88174,
    204566, 20764, 21115, 26528, 111473, 21167, 170246, 146175, 38716, 22602, 214563, 155044,
    153422, 258300, 148243]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [35440, 31133, 47250, 53981, 64021, 100493, 73527, 188538, 64004, 27200, 134872, 83679, 159836,
    189636, 252662, 180223, 74037, 524, 71827, 78725, 34063, 77033, 134421, 206468, 154541, 19481,
    146, 203653, 73544, 48172, 8349, 64350, 183267, 8539, 195496, 127226, 199053, 174956, 114771,
    207022, 57626, 74704, 78824, 65405, 27695, 83950, 176148, 223109, 19729, 46836, 80291, 184033,
    199400, 108239, 168540, 156933, 273428, 183369, 49294, 89233, 152251, 194439, 12898, 152327,
    119870, 140264, 20764, 58068, 35723, 171543, 95398, 93364, 128235, 143022, 244902, 38716,
    214563, 230945, 30684, 283280, 82659, 148243, 148263, 32554, 230688, 285506]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [35863, 31133, 68785, 35440, 47250, 403, 53981, 64021, 27200, 63982, 100493, 180223, 64004,
    220230, 18549, 30828, 206422, 78725, 107786, 85922, 524, 71827, 183267, 19481, 53811, 85530,
    69188, 34063, 106129, 223109, 8349, 47652, 47784, 195496, 161959, 49081, 56193, 207022, 47304,
    151735, 176148, 180428, 88370, 87188, 46836, 80291, 184033, 127226, 44079, 183369, 48802,
    89233, 109986, 12898, 216655, 159980, 71219, 58068, 111473, 121586, 171543, 170246, 93364,
    143022, 246054, 22602, 60241, 274306, 76922, 266651, 82659, 148263, 32558]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [105822, 47250, 53973, 18427, 117, 73527, 188538, 339, 112809, 27200, 27473, 182413, 189636,
    78824, 252662, 7968, 74037, 78725, 203653, 24989, 524, 93805, 48172, 69217, 8341, 246103,
    134421, 78981, 8539, 131477, 169609, 209848, 207082, 140264, 168618, 112376, 57626, 146,
    43849, 65405, 151735, 83950, 176150, 8118, 134824, 19729, 46842, 65053, 211230, 44338, 199400,
    133174, 86043, 108239, 122219, 101301, 69331, 71989, 119939, 180479, 168540, 88536, 101992,
    109964, 88174, 152327, 119868, 20764, 31669, 175025, 58068, 26528, 21167, 155487, 143022,
    38716, 214563, 132276, 213056, 248340, 51732, 254741, 258300, 82659, 148243, 171205, 282923,
    276939, 84544, 285506]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [68785, 26129, 63839, 78320, 88322, 26178, 46507, 30307, 64042, 53811, 53906, 84616, 18796,
    7457, 149151, 53851, 78731, 100447, 24087, 43621, 78749, 126834, 78753, 45766, 33182, 18860,
    30828, 188550, 29635, 78794, 27422, 120567, 18805, 68878, 331, 43642, 204540, 1267, 47988,
    100793, 21222, 113197, 139971, 140016, 210544, 7774, 100233, 31358, 70824, 154524, 69095,
    142374, 64350, 160601, 541, 163706, 100826, 200153, 206250, 134221, 183614, 27406, 71668,
    100532, 36185, 109151, 36160, 71556, 205656, 188584, 135166, 151655, 71652, 71807, 190258,
    200234, 47792, 47819, 144906, 19674, 8206, 46836, 8617, 28069, 36453, 46521, 99759, 19119,
    106028, 27861, 200346, 19488, 106036, 43873, 44108, 64656, 135178, 54641, 64707, 69188, 88560,
    19409, 121921, 64518, 133209, 92612, 183857, 212323, 108213, 134819, 88370, 65424, 64490,
    211859, 231440, 74955, 24548, 8925, 209797, 108262, 8567, 8868, 21188, 181092, 150740, 19625,
    107786, 204400, 77032, 43999, 19725, 54733, 206551, 27880, 56705, 48757, 155463, 69810, 48802,
    246536, 89191, 184160, 55383, 254211, 44052, 77201, 9917, 212543, 45839, 1688, 48945, 20460,
    71043, 66370, 119738, 230997, 101036, 9587, 74728, 161583, 84001, 200606, 20071, 277758,
    198255, 9762, 206777, 190753, 20667, 98792, 140672, 33242, 85960, 72348, 151866, 19861, 28335,
    41412, 9063, 76228, 3053, 83835, 55170, 156687, 86037, 1708, 2215, 216544, 56023, 112018,
    161971, 189950, 113840, 113751, 21426, 209872, 9656, 9200, 26783, 141941, 216572, 114060,
    180585, 174938, 37673, 151975, 107850, 92837, 86205, 145323, 37220, 219298, 168605, 121007,
    89693, 109808, 80567, 86146, 189565, 199005, 69695, 135471, 142771, 142483, 211232, 55957,
    70934, 20434, 87612, 231032, 171456, 204665, 198307, 181309, 184381, 161767, 101240, 140633,
    21454, 101623, 109964, 165284, 177422, 101652, 84814, 69486, 96270, 95013, 84057, 127262,
    44429, 65854, 57857, 212239, 71219, 96356, 37736, 72497, 37237, 207008, 136475, 190840, 90019,
    89426, 21704, 77600, 181619, 20819, 50438, 86402, 38015, 136018, 72210, 129394, 126031, 46972,
    145413, 69905, 129057, 219067, 129277, 216746, 21074, 58758, 77732, 108377, 11680, 24908,
    77771, 184577, 121586, 3885, 28900, 11747, 12778, 94509, 140920, 57571, 95398, 57629, 107084,
    136767, 34801, 206566, 190887, 119940, 114045, 56048, 9117, 142551, 27971, 109693, 200612,
    201027, 212441, 76606, 11084, 204574, 206287, 122523, 120031, 37126, 44414, 89933, 57890,
    50202, 189954, 216641, 49505, 161620, 31657, 89954, 28646, 177048, 96417, 28657, 76561,
    258994, 95179, 58634, 200838, 114789, 74537, 142668, 26836, 142848, 57124, 20942, 30498,
    133265, 136114, 58248, 219837, 149548, 95289, 69943, 216720, 246590, 80166, 11548, 71279,
    12605, 206832, 195778, 44776, 75273, 57492, 181122, 22134, 58806, 80210, 41448, 194318,
    171541, 142967, 12823, 125891, 102659, 87456, 2484, 31895, 220308, 112256, 72576, 66787,
    216717, 90162, 109559, 206901, 30523, 160008, 246352, 57216, 74155, 133718, 136249, 136270,
    46164, 45713, 129338, 28936, 90462, 67196, 223582, 216842, 216856, 115001, 84903, 58941,
    207177, 129585, 97132, 191016, 184763, 216938, 38092, 87764, 219329, 261144, 216957, 242737,
    243117, 44869, 241106, 4543, 80927, 242135, 216997, 284487, 290434, 38307, 59259, 250264,
    13504, 4580, 228997, 227197, 4594, 44903, 90881, 254880, 217027, 143014, 192918, 204809, 4769,
    97474, 223889, 215820, 33383]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [217049, 217059, 235960, 177873, 218526, 123206, 205489, 290674, 162413, 137313, 75580, 214959,
    170568, 243340, 265650, 173752, 137428, 59836, 162490, 278296, 134396, 22531, 28997, 201744,
    59900, 154974, 254979, 14291, 213026, 155809, 38794, 201841, 152783, 88506, 91371, 133919,
    97896, 281092, 196318, 34827, 189465, 287661, 278153, 281547, 67662, 115648, 227398, 103102,
    60243, 287556, 201924, 115774, 205717, 217247, 237364, 108409, 51193, 167036, 155098, 217263,
    38952, 115871, 266926, 217311, 232547, 244966, 51348, 5412, 158096, 130360, 217333, 278392,
    5469, 51430, 189580, 169285, 266930, 217386, 236137, 25866, 118816, 60701, 253076, 193005,
    170937, 217404, 276509, 103470, 51564, 233076, 51577, 116036, 29136, 130648, 265248, 130669,
    202230, 208300, 61238, 61255, 236380, 110416, 15418, 61312, 238082, 84400, 132399, 116500,
    191729, 88631, 51813, 147202, 110455, 107994, 224664, 167237, 271666, 281802, 51894, 255168,
    215390, 51991, 202367, 269805, 162591, 211668, 124446, 168316, 147455, 147517, 174189, 217549,
    6481, 32351, 32364, 104385, 250100, 217625, 229514, 39938, 131055, 227996, 254024, 217674,
    255228, 228014, 284814, 39996, 147872, 275336, 210435, 124779, 202710, 104682, 205595, 247677,
    217715, 104751, 217740, 23251, 280110, 232375, 40169, 272279, 217760, 251682, 224925, 217782,
    251740, 62273, 148114, 40288, 186624, 104983, 117271, 33446, 216436, 138892, 255283, 40390,
    193927, 253930, 42158, 117347, 246022, 117367, 127484, 126822, 7186, 250086, 121417, 156235,
    68345, 273054, 217866, 153824, 217884, 171129, 205732, 93480, 153910, 127903, 234747, 97950,
    117564, 150140, 32558, 150150, 35131, 17096, 284421, 174522, 245454, 167667, 62816, 62862,
    209256, 255315, 276235, 236612, 192312, 62893, 221777, 30217, 172445, 264209, 190118, 285160,
    192343, 276798, 45269, 187020, 17358, 99623, 255356, 171833, 17466, 246249, 110783, 209368,
    174645, 228296, 159403, 266056, 139176, 255386, 23464, 159427, 46452, 218042, 23499, 105390,
    290715, 119055, 286734, 218133, 17726, 255402, 218172, 209558, 280728, 76090, 171365, 258080,
    240701, 94576, 99686, 228514, 209668, 240622, 63612, 168206, 263329, 23822, 288926, 175348,
    149071, 183323, 174841, 68746, 273402, 46994]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [7284, 52, 35863, 78308, 105817, 42365, 24027, 68776, 63916, 41282, 71518, 42392, 85778, 118282,
    85536, 18649, 68889, 134934, 78770, 18628, 317, 205343, 30282, 18674, 24009, 64206, 7396, 165,
    85120, 47467, 180285, 125760, 204505, 105834, 41270, 85573, 142348, 74036, 139770, 33864,
    85594, 29697, 63968, 24059, 8062, 18699, 26709, 24617, 1406, 24183, 47726, 24229, 190420,
    151735, 220230, 7787, 200253, 176471, 64970, 70974, 19202, 193400, 226633, 211893, 88780,
    76997, 111931, 246001, 71921, 214285, 64908, 76584, 78426, 141844, 106300, 33992, 54354,
    54831, 71579, 8960, 31172, 142155, 76801, 19084, 78953, 151496, 110845, 113604, 34014, 696,
    252514, 26579, 79122, 100865, 1187, 19545, 64772, 113699, 89019, 64306, 24318, 144277, 78369,
    194827, 206016, 219008, 180380, 69327, 8798, 211838, 24628, 48213, 27827, 1357, 71590, 71786,
    70837, 45789, 88936, 200667, 169563, 36131, 106118, 45693, 85922, 106541, 214319, 28307,
    87188, 121551, 74897, 85742, 100669, 96175, 135422, 83961, 134541, 98881, 96186, 46576,
    128990, 261038, 34298, 120851, 166130, 182489, 206649, 74477, 10852, 282264, 4158, 3725,
    44671, 29933, 24272, 8016, 64404, 43943, 1054, 54883, 65082, 20325, 66262, 36601, 24732,
    211417, 85239, 128965, 113977, 79669, 55491, 28362, 128794, 198970, 120583, 140596, 25182,
    142826, 218367, 48633, 49124, 31850, 1932, 231419, 101580, 92641, 151957, 9854, 106435,
    274628, 113249, 154620, 50078, 152279, 86212, 211443, 120529, 3464, 89482, 176938, 99104,
    132690, 190309, 58237, 57318, 86469, 66928, 198509, 99205, 71306, 70157, 214491, 22199,
    110198, 50526, 78529, 129316, 66171, 128053, 88862, 127192, 8985, 44032, 159898, 121950,
    190529, 172596, 20407, 192679, 172098, 57698, 206681, 101179, 200682, 79729, 250953, 9123,
    113771, 111291, 66419, 164247, 49206, 36727, 165450, 102674, 9809, 80629, 244091, 89262,
    10956, 102030, 65768, 49370, 12049, 95054, 120895, 195720, 98967, 80365, 86229, 114078, 50208,
    184520, 215146, 100128, 156966, 11256, 212009, 231044, 108645, 34646, 122272, 161742, 161814,
    184414, 136525, 212494, 25394, 99847, 119412, 29913, 58308, 12527, 10506, 83888, 70053, 66028,
    67027, 25601, 21089, 110910, 111473, 240796, 90402, 31820, 66187, 240913, 252218, 251184,
    90640, 293724, 70197, 195068, 136937, 41933, 175094, 246314, 90833, 162382, 254423, 266765,
    91011, 272414, 123228, 22446, 129834, 283453, 250475, 13944, 244590, 81023, 38673, 270313,
    59978, 278141, 87862, 255001, 78037, 155853, 237302, 130131, 207878, 172248, 86757, 153059,
    39198, 173903, 233269, 156050, 39543, 224610, 169324, 153430, 227707, 6196, 119640, 215878,
    219177, 208506, 194320, 186194, 204998, 15799, 168094, 238463, 104426, 198678, 143637, 155248,
    167501, 68332, 289764, 203002, 293358, 91437, 264037, 261729, 62678, 198947, 216024, 45369,
    235427, 249120, 209568, 159635, 40847, 228535, 255654, 105671, 53686, 209770, 93766]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [33844, 76175, 180194, 68829, 43126, 73532, 88034, 108066, 24070, 203639, 24934, 258, 176246,
    53949, 78891, 236, 18485, 68966, 78719, 212312, 64130, 69217, 109490, 125759, 8800, 118291,
    70711, 64104, 64738, 100923, 919, 1255, 109003, 199263, 229661, 30261, 53965, 7674, 54006,
    34113, 24208, 886, 48074, 180459, 33943, 33647, 189481, 140011, 8937, 182441, 79550, 69611,
    25012, 27526, 48047, 54582, 64624, 1418, 183899, 206857, 71971, 48554, 72026, 9162, 184084,
    188963, 92591, 266673, 88599, 131628, 170022, 194454, 145450, 133304, 96594, 31772, 223566,
    233245, 13140, 57647, 244945, 242168, 39554, 165871, 160527, 98561, 193199]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63812, 47232, 24934, 258, 27261, 47376, 85534, 118291, 53949, 134906, 18735, 47474, 134948,
    214250, 53965, 64217, 70898, 100923, 125834, 100493, 7630, 30267, 206306, 7674, 48851, 1418,
    71756, 109490, 71827, 169502, 88073, 83997, 47304, 7451, 47427, 64163, 70711, 64738, 27541,
    140104, 54627, 132571, 206422, 79570, 41569, 75057, 18823, 64130, 7660, 19695, 48072, 48047,
    100811, 47031, 19136, 19481, 156629, 200501, 101472, 33688, 106427, 71259, 79550, 140033,
    90320, 403, 69618, 25012, 26287, 206398, 203765, 54499, 106361, 100994, 54623, 65026, 31628,
    66285, 242306, 94875, 184033, 48432, 24763, 142587, 135860, 135889, 152230, 163894, 57845,
    131628, 145450, 133304, 170068, 96594, 135559, 41559, 71089, 133026, 223566, 238743, 72955,
    157753, 25797, 157905, 283602, 39554, 76928, 138145, 15550, 193037, 6564, 226368, 167404,
    16927, 71450, 148186, 118970, 213760, 73419, 284834, 271187, 165871, 263580, 231434, 23839]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [33844, 76175, 180194, 47390, 111626, 105881, 258, 24934, 176246, 53949, 134906, 47474, 18735,
    78891, 236, 214250, 125759, 197433, 100493, 18522, 218279, 8800, 30267, 919, 109490, 7451,
    47427, 118291, 64217, 70711, 64738, 7674, 48329, 106342, 199263, 229661, 206306, 34113,
    140104, 189481, 83997, 149661, 246625, 71259, 79550, 90320, 65348, 89792, 75057, 403, 53965,
    64130, 70791, 25012, 27526, 48072, 48047, 203765, 1418, 131523, 206422, 65026, 144989, 48432,
    72026, 189429, 184084, 188963, 44193, 237258, 163894, 131628, 122256, 195737, 89614, 37424,
    170068, 96594, 140033, 135559, 133026, 223566, 113328, 232977, 283602, 244945, 242168, 217347,
    264234, 15550, 16927, 118970, 73419, 284834, 165871, 255719, 231434]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [33844, 180194, 68829, 43126, 47232, 203639, 24934, 24070, 43709, 176246, 236, 100493, 27245,
    18485, 31391, 100923, 69217, 8236, 33647, 27465, 112840, 30267, 7451, 212312, 229661, 118291,
    64161, 106518, 7674, 48851, 1255, 199263, 140011, 47304, 69611, 69618, 7660, 24992, 54006,
    48074, 180459, 71724, 101301, 188292, 88599, 71259, 57647, 403, 27526, 31400, 113712, 1418,
    206422, 206440, 55201, 21337, 48554, 184084, 135860, 92591, 212595, 50256, 131628, 101724,
    58185, 194454, 37377, 72679, 145450, 133304, 96594, 135559, 71089, 95353, 132707, 93857,
    88430, 115777, 74592, 86834, 275774, 144757, 148186, 284834, 17068, 98561]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [52, 63812, 47279, 35863, 27189, 32775, 105817, 42365, 47232, 18549, 41204, 24934, 43566, 29679,
    71504, 41282, 134948, 27261, 42392, 258, 18953, 18628, 111250, 205343, 47376, 68889, 18674,
    64055, 141816, 7451, 30267, 206306, 43709, 85641, 43573, 85534, 83679, 118291, 47304, 204505,
    41270, 18584, 210833, 7576, 109454, 100493, 47427, 232911, 41251, 53973, 70974, 7787, 18823,
    34426, 200253, 94336, 1406, 220230, 139987, 127026, 149225, 18522, 47474, 47555, 140000,
    206422, 88073, 63989, 63982, 7660, 135229, 206390, 19545, 134420, 27714, 54627, 144932,
    120440, 24059, 48851, 211893, 125834, 75079, 71827, 194827, 68987, 106118, 43943, 106361,
    19084, 7712, 47646, 113604, 31607, 45789, 131836, 114130, 244091, 70898, 19535, 36131, 151735,
    107697, 110845, 54623, 36372, 211378, 8382, 79570, 132979, 127750, 112219, 41588, 19695,
    26287, 8957, 54831, 28049, 45693, 85819, 203773, 36402, 76801, 89019, 88086, 26579, 31628,
    200501, 1841, 106427, 162008, 11389, 1124, 7674, 43955, 27704, 27541, 48072, 34063, 48090,
    48047, 127192, 87188, 85141, 19481, 218303, 72360, 66287, 85239, 113999, 199283, 133175,
    55491, 189407, 189005, 183404, 48432, 2254, 198970, 200682, 194242, 21359, 250953, 206053,
    142587, 135860, 135889, 69850, 11965, 96665, 33042, 50623, 200646, 21682, 114448, 44698,
    140033, 37922, 29933, 156887, 240796, 64404, 54499, 79054, 247988, 200373, 184033, 140487,
    193640, 172683, 118535, 212556, 197606, 79266, 24763, 24772, 49060, 166130, 36695, 9181,
    87220, 48739, 50029, 243153, 150484, 212593, 188827, 163846, 57845, 108632, 112107, 2506,
    98967, 92756, 129204, 114383, 96343, 50256, 173181, 66734, 72518, 258498, 188365, 122272,
    49604, 58132, 4184, 58147, 3662, 157007, 2851, 44671, 71259, 86469, 133304, 156861, 10500,
    90234, 57407, 41559, 155392, 25601, 71089, 95352, 22199, 243247, 226549, 250212, 195068,
    90837, 227227, 287317, 262802, 218499, 218951, 157487, 45581, 100347, 119479, 99984, 283453,
    219424, 91117, 81023, 290749, 157753, 59873, 254106, 270313, 59982, 143181, 278141, 25797,
    157905, 212291, 14735, 172248, 86757, 255893, 158122, 243539, 39198, 29123, 219764, 67843,
    39543, 233523, 156078, 76928, 61446, 211663, 15550, 255946, 119640, 39656, 246192, 6564,
    162918, 16415, 253276, 155234, 218761, 148138, 159086, 71450, 247335, 202937, 118970, 213760,
    202964, 110717, 205109, 271187, 165871, 265642, 40576, 45310, 246445, 205642, 159600, 245764,
    253765]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [7284, 68776, 78308, 236, 64217, 18649, 30282, 118282, 74036, 165, 64206, 180285, 18735, 139770,
    47467, 33864, 64778, 100923, 26709, 246001, 46826, 48329, 54354, 1357, 176471, 19202, 112840,
    696, 77075, 211838, 169563, 3725, 29697, 18699, 64908, 54944, 24628, 111923, 78426, 190420,
    193400, 19136, 79122, 83997, 231419, 114226, 20120, 9854, 119165, 163894, 190309, 106300,
    71590, 151496, 47031, 181649, 87585, 79729, 187554, 20497, 79791, 1932, 92641, 65768, 49370,
    184520, 200806, 215146, 100128, 108645, 34646, 176938, 90219, 58310, 145448, 67027, 28869,
    132046, 244590, 38673, 155016, 233271, 241544, 219179, 148186, 42320]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 18325, 132552, 23913, 31165, 142102, 180285, 24523, 24366, 35957, 43600, 30807, 73607,
    19202, 189708, 18767, 69611, 25036, 176148, 111923, 92430, 139791, 246001, 169208, 151927,
    986, 48329, 106300, 20269, 74970, 29964, 200410, 119983, 83997, 92643, 114226, 101751, 250143,
    25469, 44744, 88705, 43842, 140409, 54944, 118425, 131802, 180510, 47031, 43808, 145586,
    113970, 71875, 1781, 101213, 211586, 46938, 71073, 144480, 66881, 140759, 203865, 129441,
    200976, 74233, 132046, 50521, 10593, 222562, 163973, 166865, 236097, 202186, 155148, 235147,
    228781, 125001, 254517, 42790, 42320]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 18325, 132552, 23913, 7284, 68776, 64217, 31165, 118282, 78308, 24366, 24523, 139770,
    47467, 180285, 30807, 46826, 18767, 69611, 48329, 69222, 73607, 176471, 246001, 54354, 74970,
    111931, 190420, 19136, 189379, 187554, 119983, 83997, 169563, 92643, 114226, 3725, 114714,
    79550, 25469, 88705, 128053, 1357, 180510, 87306, 47031, 43808, 145032, 242073, 211586, 71073,
    190309, 90219, 58310, 129441, 170068, 28869, 222562, 163973, 244590, 38673, 233269, 224610,
    241544, 235147, 209381]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [68819, 132552, 70610, 18649, 83726, 41332, 30282, 64206, 118282, 171, 180285, 24523, 139770,
    47467, 42376, 35957, 212316, 8236, 189708, 29733, 106518, 20269, 25036, 19202, 29697, 18767,
    18699, 374, 987, 74970, 176360, 139791, 64797, 112840, 151927, 169563, 56251, 140409, 69611,
    64910, 54944, 85922, 131802, 87306, 176471, 92430, 211838, 71875, 92643, 119165, 144480,
    44716, 25469, 106300, 88880, 200089, 43808, 87512, 145586, 181649, 200524, 86054, 187554,
    20497, 48663, 49370, 109717, 200806, 106906, 250143, 233661, 129441, 28264, 132046, 244590,
    253871, 236097, 204965, 155148, 193037, 144697, 148186, 107561, 40743, 164598, 42790, 42320]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16, 7284, 27189, 78308, 105817, 42365, 68776, 24934, 41282, 27261, 36002, 258, 118282, 18674,
    125760, 42392, 100493, 24009, 64217, 205343, 85573, 64206, 47467, 134948, 7451, 30267, 139770,
    85120, 47474, 232911, 118291, 134906, 204505, 142348, 18735, 236, 33864, 47427, 18699, 47304,
    41270, 29697, 70711, 175498, 403, 26709, 70974, 18522, 46542, 64690, 63968, 190420, 77075,
    220230, 71827, 214285, 54627, 206422, 218279, 696, 19481, 48329, 176303, 7787, 85712, 246001,
    132571, 8800, 19545, 30807, 45693, 113699, 1357, 200253, 472, 110845, 144932, 131523, 19136,
    100865, 70898, 70791, 48851, 211893, 34063, 125834, 198869, 100811, 109490, 8110, 151496,
    8798, 64908, 24628, 214319, 76801, 78953, 111931, 78426, 180380, 26579, 54354, 79147, 31172,
    48047, 47031, 238622, 56640, 169563, 55744, 151946, 64738, 7660, 19695, 8957, 54831, 85922,
    8960, 106541, 8016, 76782, 43943, 1054, 89019, 7814, 24318, 109003, 176471, 47646, 79122,
    72360, 156629, 135422, 45906, 96186, 181649, 132979, 122023, 108543, 242444, 101049, 83997,
    87220, 114226, 244091, 3464, 3521, 3725, 44671, 79550, 71306, 29933, 65348, 1077, 25012,
    27704, 26287, 106118, 203765, 65082, 89166, 206534, 134554, 46576, 128965, 113999, 79669,
    145032, 9471, 2254, 198970, 187554, 164856, 9646, 106427, 188754, 92689, 20614, 112232, 85907,
    20120, 98967, 34607, 95104, 173173, 34646, 166390, 176938, 231496, 190309, 89614, 71259,
    96594, 140033, 90320, 198509, 204287, 41569, 223566, 90384, 11789, 140896, 113328, 136736,
    90402, 89792, 75057, 66181, 36131, 43955, 24272, 48072, 128053, 48213, 54499, 106361, 28307,
    85141, 88936, 20325, 135654, 66285, 211417, 94875, 200667, 55491, 125799, 200495, 28362,
    48432, 128794, 87570, 118535, 200682, 194242, 261038, 21359, 197606, 166130, 48633, 184076,
    193428, 142587, 66419, 36735, 9799, 94836, 50665, 184335, 37688, 12165, 92756, 129204, 131628,
    98998, 102816, 152081, 11256, 108645, 122272, 161742, 161814, 184414, 99104, 57070, 112336,
    11419, 132690, 195737, 172927, 37424, 90219, 29913, 58308, 170068, 135559, 41559, 25601,
    71089, 22144, 151835, 99886, 22199, 240796, 184600, 101899, 70197, 93320, 170342, 216986,
    195068, 181239, 90833, 254423, 157487, 72959, 177903, 166862, 251325, 219898, 201627, 244590,
    81023, 38673, 157753, 91212, 254106, 270313, 143181, 284332, 172248, 283602, 86757, 153032,
    112460, 218693, 204988, 132344, 252099, 78156, 15204, 233269, 290788, 39543, 224610, 153430,
    119621, 107256, 233295, 138145, 15550, 255946, 119640, 238463, 6564, 104517, 138320, 138363,
    197972, 228738, 251677, 219248, 148138, 156134, 16927, 40427, 82960, 289764, 214726, 118970,
    73419, 234853, 266593, 163106, 240532, 53200, 216024, 218832, 113307, 205642, 279735, 159635,
    159669, 180084, 263580, 183155, 53686, 231434, 68732, 108447, 187459]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [33840, 52, 18628, 141816, 43573, 105834, 85778, 85536, 134934, 111626, 165, 88073, 53965,
    74036, 24229, 1418, 92449, 68889, 919, 4158, 78770, 85823, 106342, 19084, 144277, 42422,
    229661, 183404, 120861, 184084, 188963, 29859, 44244, 214491, 76584, 206440, 10735, 25182,
    49124, 92641, 9854, 176593, 100128, 156966, 246625, 2897, 46668, 67027, 70157, 50526, 39198,
    32238, 220144, 17225, 163138, 249120]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [32756, 35863, 132552, 32775, 63812, 18628, 41204, 141816, 53973, 18549, 68807, 88073, 53965,
    18584, 47376, 53881, 68889, 31165, 64055, 83692, 7576, 24059, 94336, 75079, 83679, 24366,
    1406, 43573, 43709, 34426, 85823, 125759, 79570, 206053, 49060, 184084, 135860, 112219, 44244,
    49702, 54388, 27541, 106342, 100883, 109881, 112151, 69222, 19084, 74970, 242801, 43808,
    132587, 142170, 184033, 56554, 101472, 120861, 119983, 188963, 42893, 114448, 133304, 67027,
    2950, 201420, 220092, 100347, 129834, 119479, 163973, 99984, 278141, 107569, 92033, 231400,
    32722]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [32756, 35863, 132544, 32775, 111626, 63812, 41204, 141816, 53973, 18549, 53965, 18584, 88073,
    78770, 47376, 53881, 24366, 83692, 7576, 64104, 19367, 94336, 75079, 47543, 105834, 83679,
    43709, 34426, 27541, 85823, 69222, 71590, 125759, 220165, 242809, 206440, 206053, 49060,
    184084, 112219, 44244, 171522, 90245, 106342, 100994, 111223, 43808, 132587, 98881, 142170,
    184033, 56554, 101472, 120861, 49124, 188963, 29859, 189126, 220179, 67027, 70157, 122606,
    243069, 163973, 124960, 236796, 92033, 32722]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [52, 35863, 63812, 41204, 18628, 78770, 141816, 43709, 18549, 53973, 180285, 68889, 83679, 165,
    53965, 105834, 47376, 919, 88073, 74036, 94336, 19202, 7576, 107697, 1406, 100636, 79570,
    4158, 43573, 24059, 27541, 85819, 19084, 144277, 83961, 183404, 200501, 206053, 2323, 135860,
    214491, 133869, 7674, 71590, 31628, 142170, 172596, 184033, 101472, 49124, 1932, 188963,
    92641, 9854, 100128, 114448, 93130, 133304, 67027, 70157, 50526, 31820, 293724, 272414,
    129834, 119479, 219424, 278141, 39198, 32238, 76928, 272352]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [52, 63812, 35863, 68819, 47232, 63912, 83726, 42392, 71504, 18649, 68889, 78770, 18628, 30282,
    180285, 18674, 205343, 204505, 63989, 64206, 85641, 30267, 165, 7451, 317, 142348, 47304,
    204517, 100493, 43573, 33864, 29697, 18823, 139770, 64161, 63968, 74036, 151735, 18699, 85594,
    160573, 24229, 1406, 200243, 127026, 106518, 106300, 176471, 112901, 47474, 987, 100923,
    71590, 47726, 88073, 70898, 48851, 19545, 100976, 76256, 111898, 71921, 175444, 54627, 206422,
    45789, 19481, 7674, 31400, 76584, 71756, 696, 85742, 79054, 69327, 24059, 7660, 88901, 206398,
    8236, 19084, 54623, 19202, 79089, 665, 8382, 94336, 100994, 194827, 26579, 171956, 403,
    131447, 19535, 36131, 24628, 19300, 206016, 112840, 8985, 100669, 114130, 211838, 79570,
    181354, 169563, 94804, 92689, 90234, 68939, 69618, 54944, 109126, 88862, 85141, 219494, 9886,
    195474, 98881, 9353, 242306, 122219, 261038, 10086, 34298, 166130, 2323, 1841, 56164, 135860,
    46045, 149556, 206649, 74477, 56251, 122096, 162012, 88599, 176938, 4158, 235621, 31816,
    24272, 64406, 87188, 1599, 85239, 113999, 200667, 55491, 172098, 101301, 128794, 200501,
    172683, 198970, 135473, 127505, 250953, 79266, 44079, 48633, 113771, 10835, 135849, 106427,
    204713, 10300, 106435, 69850, 57805, 188827, 113249, 169794, 34530, 120895, 87716, 184520,
    222477, 21634, 3464, 110864, 160688, 136573, 3662, 106934, 172159, 135559, 157017, 22023,
    21089, 136673, 2941, 110895, 214491, 110198, 87759, 20197, 67136, 226747, 246129, 66187,
    135241, 127192, 54499, 88086, 128895, 20325, 184033, 160675, 145032, 57698, 55201, 206681,
    87585, 187554, 36695, 9177, 46613, 177012, 142587, 101511, 49206, 135889, 32898, 80629, 9854,
    243153, 76356, 77522, 50615, 49364, 12898, 132664, 200757, 98967, 92970, 149628, 200806,
    56398, 45563, 215146, 96343, 131628, 100128, 156966, 3385, 235112, 122272, 41697, 106906,
    118603, 172900, 194070, 58147, 57070, 2851, 119412, 57261, 145450, 133304, 10500, 70053,
    96594, 37517, 169924, 207040, 71089, 110910, 11674, 99886, 132046, 77779, 111473, 207116,
    250212, 270979, 58972, 170246, 255855, 38325, 136937, 41933, 191172, 191194, 136948, 201382,
    251248, 90837, 273691, 212873, 283453, 212978, 250467, 157678, 201577, 244590, 141066, 5008,
    73008, 242538, 246054, 59982, 278141, 87862, 214527, 97852, 78037, 284332, 46273, 289416,
    256608, 115777, 60347, 255899, 103364, 173292, 205526, 191523, 204973, 39198, 173903, 126209,
    15362, 130712, 243656, 270244, 237587, 213289, 39543, 193037, 227734, 82521, 265879, 238463,
    6564, 275774, 208720, 174286, 16376, 219205, 250757, 253276, 208844, 237822, 250772, 289703,
    138478, 147981, 167404, 155234, 104883, 167501, 31320, 16927, 131321, 167593, 52745, 7134,
    40437, 68332, 148186, 7212, 118970, 240500, 284834, 205109, 91437, 125155, 261729, 172460,
    17518, 125376, 175297, 70537, 163319, 209446, 107561, 40743, 139228, 139341, 18019, 83527,
    228535, 164598, 63623, 209725, 53684, 253765]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [7284, 105817, 42365, 35378, 68776, 24027, 134873, 41282, 18466, 77052, 85120, 105834, 134934,
    43126, 18953, 118282, 47467, 7396, 24009, 212316, 46488, 83732, 45446, 109859, 43709, 200060,
    31391, 18834, 30352, 33647, 110845, 206403, 27245, 54354, 109458, 7787, 71827, 169502, 26709,
    1357, 183801, 113604, 36372, 92488, 134541, 27540, 1255, 43943, 69217, 78969, 78953, 199263,
    135422, 69611, 33992, 24992, 54006, 28307, 89019, 1418, 88780, 111931, 78369, 69106, 70837,
    128990, 25182, 56087, 257114, 231419, 92641, 65264, 10852, 206879, 154620, 209891, 132690,
    3725, 71259, 57318, 50526, 1124, 1054, 65086, 46576, 21337, 120583, 48554, 151087, 31850,
    66419, 46938, 25231, 274628, 65768, 12049, 50208, 11256, 180593, 120529, 136525, 37301,
    194454, 190309, 37377, 29913, 58308, 129441, 67027, 22144, 95353, 41569, 80694, 240796, 78529,
    240913, 252218, 216873, 195068, 73850, 175094, 176092, 228940, 91107, 270313, 172248, 153059,
    29123, 233271, 156050, 32233, 208761, 252720, 280557, 255239, 208940, 74626, 289764, 293358,
    17068, 163183, 40847, 98561]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [47279, 27189, 105817, 35378, 18549, 42376, 18608, 27261, 41282, 24170, 18953, 64055, 118282,
    111250, 41270, 189708, 47467, 85534, 18584, 109454, 47427, 41318, 212316, 206306, 83732,
    30352, 83679, 18834, 24523, 70974, 110841, 19092, 149225, 41204, 18522, 43943, 7787, 43709,
    200060, 18767, 41404, 140000, 92430, 113604, 36372, 71827, 119126, 109859, 8957, 54354, 34063,
    85819, 203765, 47555, 166081, 54709, 214285, 210833, 71131, 1124, 69611, 211893, 69201, 54006,
    28049, 47646, 200089, 19848, 145586, 72360, 132979, 189407, 189005, 2254, 144480, 71259,
    57318, 44716, 133869, 25635, 68987, 43955, 64910, 135229, 106118, 48072, 125834, 36402,
    131802, 89019, 7918, 96137, 247988, 142387, 200373, 71875, 77246, 48432, 200524, 86054,
    197606, 48663, 120614, 112219, 44234, 211086, 167996, 193650, 114383, 50256, 173181, 122263,
    72518, 10329, 114448, 129441, 57407, 155392, 56469, 67027, 25601, 95352, 22199, 29933, 11721,
    240796, 95419, 195068, 72871, 191214, 72926, 218499, 119479, 81023, 201818, 240336, 270313,
    157905, 172248, 253871, 255932, 29123, 147163, 32233, 153431, 186248, 104341, 162897, 174292,
    293403, 255239, 272269, 159086, 40427, 247335, 138961, 202949, 70467, 73413, 165871, 17068,
    272352, 40576, 95724, 229312, 42320, 18262]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [7284, 105817, 42365, 27189, 68776, 18549, 24027, 47427, 18466, 24934, 41282, 118291, 47467,
    24009, 64217, 27261, 85120, 18953, 210833, 85534, 41270, 118282, 111250, 7576, 109454, 206306,
    64738, 31391, 70974, 7787, 83679, 43709, 54354, 43943, 134948, 211893, 26709, 36402, 78426,
    110845, 246001, 113604, 71827, 46826, 75057, 45693, 125834, 1357, 76801, 89019, 166081,
    190420, 36372, 214285, 83997, 28532, 41569, 27541, 48072, 54831, 48047, 88780, 47646, 31607,
    135081, 132571, 79122, 72360, 96186, 189407, 48432, 2254, 209990, 231419, 101580, 92641,
    166390, 3725, 71259, 198509, 50526, 133869, 19695, 43955, 64908, 203765, 106361, 7814, 111931,
    151496, 65026, 31628, 247988, 200373, 172596, 28362, 120583, 194242, 79729, 48663, 79791,
    66419, 9326, 65768, 163894, 69457, 11256, 108645, 34646, 114448, 190309, 29917, 58308, 140033,
    57407, 66028, 155392, 67027, 25601, 22199, 29933, 240796, 240913, 252218, 216873, 195068,
    175094, 137091, 100365, 119479, 81023, 157753, 270313, 155853, 212291, 172248, 86757, 153059,
    233271, 147163, 156050, 169324, 227707, 252720, 293403, 202795, 289764, 247335, 70467, 271187,
    165871, 17068, 141561, 53308, 83421, 40847, 42320]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [47279, 68756, 35378, 18549, 24027, 42376, 70659, 18953, 43126, 7396, 46784, 64055, 24170,
    27261, 24956, 24070, 212316, 41318, 24523, 30352, 189708, 45446, 31391, 18834, 169502, 252517,
    83679, 27245, 43709, 200060, 109458, 110841, 206403, 100299, 210833, 18767, 48003, 88780,
    183801, 36372, 71827, 68857, 26709, 200089, 8755, 8539, 176797, 119126, 189016, 181727, 83732,
    71131, 65405, 54006, 109859, 54354, 1054, 69217, 199263, 54709, 69106, 142387, 189407, 189005,
    171518, 55661, 161537, 56087, 109172, 209891, 96285, 112285, 3725, 142896, 58748, 56469,
    20233, 43849, 69611, 71813, 125834, 131802, 36489, 77246, 86054, 48554, 151087, 48663, 120614,
    9326, 274628, 211086, 95050, 50256, 96393, 102237, 110061, 42575, 37301, 25394, 114450,
    229838, 29917, 152344, 29929, 80694, 22223, 193443, 201003, 133869, 25643, 50583, 252218,
    58914, 284638, 176092, 4745, 205508, 228940, 81023, 14282, 155897, 153059, 29123, 147163,
    32233, 254741, 82243, 205010, 162897, 226354, 174292, 289721, 16456, 229635, 280557, 293403,
    291403, 202795, 208940, 70467, 17068, 40576, 98171, 203312, 42320, 53714]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 63812, 35378, 105822, 68829, 68777, 74659, 27200, 35877, 88322, 78719, 45766, 33182,
    182301, 84616, 64055, 150233, 46784, 63912, 30282, 71518, 193387, 181423, 160573, 45446,
    24070, 53869, 200060, 18805, 24956, 43652, 41318, 188550, 53881, 64161, 120567, 64095, 317,
    48172, 30800, 924, 131800, 100976, 64947, 200089, 32944, 252517, 8539, 163719, 194697, 206403,
    206424, 204397, 31523, 92624, 183801, 537, 64556, 171438, 109151, 7968, 110841, 92430, 54862,
    54627, 156600, 8515, 144122, 69578, 7662, 48139, 200366, 987, 26709, 33647, 83747, 78369,
    206460, 19092, 78981, 194827, 71764, 65405, 106516, 151735, 88560, 71137, 181068, 30372,
    19320, 24670, 200204, 252662, 64797, 134484, 21202, 24622, 8118, 8176, 84971, 164814, 100793,
    48292, 71131, 112151, 88086, 106541, 106366, 69217, 128895, 79675, 176797, 79432, 164835,
    42869, 79790, 20046, 65701, 140672, 101992, 135368, 142458, 36489, 65086, 44361, 216758, 9063,
    1616, 20368, 212543, 151879, 94880, 122219, 101301, 11885, 206566, 180479, 165498, 142516,
    156655, 56087, 79266, 24763, 120507, 2323, 21406, 204619, 9177, 20549, 177012, 120614, 212709,
    135903, 109683, 212396, 220283, 212410, 89205, 194926, 37042, 183354, 69378, 149556, 9809,
    37083, 101646, 251020, 92708, 69492, 122523, 12146, 156435, 31657, 3332, 210678, 11372,
    109772, 93051, 212357, 10478, 57261, 57264, 89667, 149734, 25643, 78447, 32970, 44338, 55383,
    3016, 145034, 9983, 28362, 176740, 200524, 166341, 200011, 55661, 161537, 212556, 136792,
    56164, 151784, 151823, 48757, 212419, 79503, 80631, 56278, 96255, 49364, 212441, 211086,
    79512, 12092, 88174, 34530, 195720, 114335, 57841, 204325, 87716, 212239, 209923, 156785,
    232650, 168605, 44556, 3412, 210007, 118577, 212645, 49671, 212671, 26836, 129050, 3703,
    114660, 134448, 96936, 246590, 4239, 131733, 77754, 26528, 46201, 177361, 24925, 120132,
    12814, 57593, 142433, 20233, 125845, 77246, 200665, 55201, 87608, 136376, 83983, 120583, 1781,
    48998, 189187, 108490, 31850, 9656, 109964, 57773, 151973, 50598, 212595, 114257, 203820,
    200749, 2506, 200757, 279800, 33208, 201045, 71219, 195621, 177048, 96393, 88484, 28676,
    182528, 110061, 204624, 25336, 77598, 20764, 77600, 193710, 161680, 75359, 229740, 214365,
    212687, 50863, 206901, 212501, 29917, 58748, 29929, 80581, 201003, 140937, 3951, 261038,
    102715, 80435, 41490, 99104, 140312, 72669, 102392, 169856, 102554, 86573, 11680, 149750,
    211641, 201098, 233804, 80779, 207151, 93267, 201213, 191006, 67292, 184740, 205452, 212773,
    212796, 87764, 170246, 212810, 231064, 87254, 146036, 256444, 129654, 157200, 115243, 269949,
    201273, 276433, 229872, 38317, 75520, 90817, 157335, 255775, 175094, 291067, 157403, 212860,
    44903, 13637, 146233, 13705, 212921, 212944, 74575, 289499, 59510, 252577, 212982, 207476,
    240318, 77969, 13920, 134398, 287640, 5008, 210156, 87860, 284066, 81257, 5089, 287586, 5222,
    14415, 71352, 256554, 67662, 207803, 32177, 256608, 207868, 146701, 108408, 155044, 60424,
    213045, 39036, 246833, 15098, 213216, 283816, 243611, 236272, 160798, 268631, 227530, 144623,
    213289, 256705, 241512, 116502, 191720, 213333, 119603, 214637, 31030, 143393, 213359, 213391,
    175734, 213397, 211663, 208460, 124411, 61607, 205018, 174205, 213491, 124534, 269390, 211142,
    45106, 39723, 178953, 208632, 213564, 68033, 213590, 270081, 193068, 43341, 164347, 238463,
    52433, 250100, 162859, 144654, 52469, 196823, 144683]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [128437, 52598, 281496, 39996, 40047, 290305, 6883, 253910, 208874, 239419, 229480, 124825,
    293403, 255239, 205593, 253317, 179175, 182955, 230554, 62437, 16850, 213690, 131293, 16927,
    126651, 232497, 253949, 159130, 216500, 138965, 276334, 213764, 62546, 284834, 287083, 83000,
    209191, 97946, 125208, 174472, 213807, 83053, 274957, 17096, 179376, 179420, 148410, 289291,
    62810, 17206, 62893, 253541, 213951, 17316, 213976, 163181, 187035, 214025, 17443, 109348,
    148611, 125311, 40600, 63190, 45347, 223176, 125376, 73444, 258040, 203312, 259559, 107561,
    197298, 289368, 258071, 188183, 105566, 164598, 149008, 288638, 203542, 262322, 68718, 139684,
    23825, 214214, 92384, 214229, 282254, 253778]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [3, 27165, 47232, 23947, 24027, 26133, 134336, 35924, 105844, 210524, 134873, 30261, 63878,
    112809, 203655, 29701, 108066, 64036, 64206, 100416, 403, 27245, 24087, 100503, 78770, 35477,
    63968, 204517, 204505, 47467, 76481, 46490, 43126, 43709, 7611, 24207, 42444, 189636, 210835,
    87187, 46842, 210848, 200268, 638, 42423, 36296, 180398, 18884, 1255, 100909, 76839, 47532,
    166090, 244705, 18834, 69611, 877, 181117, 183787, 46770, 121543, 274465, 180379, 54399, 8430,
    71724, 31455, 139837, 144099, 64815, 73745, 140414, 1267, 24550, 27426, 88862, 31492, 199263,
    203723, 120809, 235257, 41588, 132957, 46912, 27540, 109886, 77032, 1406, 215737, 200119,
    100554, 206489, 87512, 55101, 46613, 69942, 31816, 74037, 1971, 24229, 8441, 31400, 1054,
    24588, 142156, 71786, 55052, 55063, 9051, 151061, 66230, 114171, 220365, 86000, 85238, 9406,
    83836, 152184, 36649, 206857, 172683, 48502, 211031, 36695, 12049, 11032, 108319, 102772,
    50256, 206883, 37237, 102237, 96539, 136606, 58185, 114476, 136138, 109825, 95338, 41569,
    156886, 11814, 26550, 43999, 36372, 21277, 85857, 36626, 69331, 48945, 113805, 127914, 119940,
    47099, 187554, 9113, 74728, 155622, 109986, 92889, 99808, 155641, 102134, 65854, 200773,
    197559, 154655, 65918, 134246, 188315, 114603, 220308, 190295, 216586, 34661, 135997, 37268,
    21762, 215162, 12394, 11314, 50833, 112289, 3612, 160688, 277108, 142678, 44647, 69920, 57197,
    107001, 219067, 113144, 38047, 33346, 94187, 110198, 77770, 145525, 86146, 35724, 3859, 37961,
    207194, 191025, 195025, 166671, 227177, 254911, 44980, 164422, 25736, 214959, 261000, 14291,
    46287, 246654, 191479, 172255, 210182, 5412, 258198, 137858, 185764, 5881, 153422, 32233,
    78650, 208407, 215375, 215386, 31044, 215018, 211779, 162785, 107311, 281239, 52403, 116919,
    186430, 160834, 245332, 159094, 193927]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [193362, 23906, 117, 35892, 31391, 182413, 190406, 19744, 8800, 131354, 74687, 64624, 78417,
    53811, 78725, 83790, 176327, 54107, 113615, 199534, 28081, 36126, 70965, 69655, 8236, 193625,
    188268, 209835, 56892, 43596, 27695, 111659, 89018, 225546, 10776, 127505, 189950, 160040,
    71643, 131791, 83950, 44108, 113495, 964, 71613, 194773, 26412, 278206, 136778, 36886, 194853,
    48452, 145053, 25182, 135510, 9123, 119976, 200806, 232693, 86363, 102317, 31696, 72679,
    13134, 233245, 44891, 250361, 288001, 281954, 208468, 211820, 208792, 214708, 121493]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [117, 68807, 35892, 171, 181480, 131354, 29635, 189698, 85641, 31391, 18860, 73527, 47353,
    212316, 176209, 100449, 78417, 7315, 27473, 113615, 199534, 54898, 43596, 215462, 574, 19228,
    210999, 142587, 78725, 36112, 88880, 118425, 43942, 19729, 172832, 151458, 19678, 43919, 8236,
    89018, 120544, 93805, 128991, 86163, 79380, 149391, 101348, 140625, 73799, 205786, 44429,
    12165, 110872, 31696, 90363, 35744, 257508, 60973, 5889, 248471, 147230, 208585, 237721,
    104732, 167501]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [193362, 68807, 165, 29635, 85641, 31391, 18860, 78731, 212316, 19744, 54107, 42394, 83790,
    113615, 28081, 8800, 180285, 120544, 189950, 204530, 27695, 225546, 78845, 163706, 26412,
    183857, 10768, 25182, 20497, 156966, 71643, 83950, 181092, 113197, 8236, 76584, 19300, 71613,
    86054, 145053, 1841, 140625, 169794, 44429, 12165, 86258, 200806, 232693, 72679, 111473,
    13366, 13446, 250363, 197840, 289589, 208468, 208585, 237721, 40437]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [193362, 23906, 117, 35892, 69068, 19744, 131354, 73527, 189698, 205929, 212316, 64624, 78417,
    7315, 78725, 100449, 176327, 193625, 113615, 199534, 28081, 36112, 215462, 120544, 574, 19228,
    188268, 43596, 135200, 111659, 118425, 89018, 172832, 151458, 10776, 79446, 87649, 173158,
    120072, 71643, 19729, 71613, 93805, 278206, 134524, 128991, 86163, 136778, 194853, 149391,
    119976, 109053, 86258, 86362, 31696, 72679, 77722, 152157, 90363, 233245, 225382, 156908,
    35744, 122826, 59163, 31275, 281954, 249397, 248471, 147230, 208470, 208792, 104732]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [47279, 70610, 18361, 7315, 41310, 7451, 53906, 74037, 27216, 117, 105844, 63989, 171, 18860,
    7611, 205216, 112809, 43643, 214250, 24170, 189708, 176209, 76481, 29635, 205929, 204505,
    212316, 100449, 24523, 47353, 108093, 63878, 18953, 35396, 73527, 181480, 85641, 146, 203653,
    150378, 68807, 19729, 88880, 19678, 41404, 27473, 43751, 93805, 42423, 8617, 134502, 54898,
    31629, 30261, 64910, 259755, 246103, 33889, 200153, 106028, 54680, 19346, 8291, 135241,
    206390, 118323, 151458, 132571, 100749, 189636, 43919, 200117, 574, 29831, 204549, 193985,
    21184, 48851, 24989, 135229, 8957, 199810, 87187, 46842, 100636, 106079, 134421, 100554,
    54529, 54641, 211899, 54944, 8236, 200143, 220061, 107816, 48679, 37656, 167964, 132957,
    84991, 111659, 134824, 118425, 43942, 113197, 89018, 41631, 215737, 200463, 206551, 149370,
    101941, 182452, 133981, 235257, 101348, 119750, 2394, 142587, 79470, 266379, 219471, 129231,
    119870, 156966, 219298, 37268, 57310, 156908, 69611, 7674, 109859, 84731, 151061, 55857,
    72349, 114171, 19876, 195579, 168428, 113999, 133174, 34442, 227093, 26615, 205264, 3137,
    101467, 79399, 101378, 140625, 197520, 135860, 48739, 46024, 87645, 44234, 20104, 10300,
    222446, 9854, 88146, 205786, 79991, 129195, 96743, 80014, 50254, 50256, 154673, 11185, 86311,
    102236, 136475, 207082, 34641, 168618, 31669, 135997, 20819, 175025, 194049, 215163, 108658,
    72576, 74537, 200857, 121039, 136606, 31696, 149548, 2897, 72692, 66863, 144541, 4282, 94509,
    67167, 246129, 21171, 24496, 71648, 72087, 19300, 144141, 183628, 165940, 131651, 86163,
    206857, 128786, 149391, 86054, 71989, 127914, 109906, 20497, 109525, 9117, 119126, 161975,
    55699, 135849, 227132, 9200, 206265, 32898, 101623, 200612, 174938, 69850, 122132, 133766,
    125921, 99808, 76606, 198885, 11034, 66520, 242090, 102134, 44429, 152046, 229806, 200773,
    131956, 12165, 11228, 164388, 233338, 133022, 216586, 4078, 58009, 188365, 46634, 20781,
    34661, 80114, 132868, 72210, 129394, 220135, 102383, 114466, 69924, 136138, 99162, 22162,
    134596, 34761, 136286, 50498, 22199, 77770, 156886, 3859, 67136, 226747, 67170, 21167, 35744,
    268456, 283045, 128220, 256158, 13424, 166714, 67359, 227177, 272017, 216387, 191172, 234098,
    277288, 46696, 253843, 238753, 223842, 229952, 22402, 4881, 248193, 214955, 4935, 22573,
    201785, 46731, 222072, 214528, 157840, 201866, 46273, 227358, 214563, 225612, 97872, 201879,
    155897, 119518, 214586, 158057, 207933, 196504, 60973, 173057, 248471, 153422, 153506, 258300,
    138259, 131079, 138478, 232453, 105050, 192081, 256857, 40390, 247335, 259455, 125154, 76709,
    213862, 53110, 62862, 171196, 97988, 148492, 200045, 17306, 171301, 236673, 228313, 221820,
    203279, 125369, 172577, 225788, 229228, 73480, 205212, 192506, 159531, 245718, 194204, 168204,
    23768, 244017, 23822, 53684, 63701, 118247, 204235, 180162, 35845]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [214869, 27165, 18377, 23947, 43596, 29697, 35477, 64036, 24087, 204517, 63968, 506, 149163,
    199534, 88527, 24550, 172832, 43925, 70659, 877, 181117, 144886, 144277, 36296, 206469,
    227040, 180398, 43709, 43126, 24229, 76839, 36372, 206489, 54658, 748, 73745, 226633, 8682,
    46587, 31816, 100416, 36112, 41588, 46912, 31400, 24654, 27827, 31492, 1406, 46770, 199263,
    88824, 214880, 65053, 55063, 79570, 36649, 84737, 44461, 87203, 21762, 54399, 26550, 24588,
    140099, 132807, 48388, 9051, 190557, 86000, 36611, 94756, 152184, 48945, 19951, 36695, 1841,
    113840, 9827, 10852, 246450, 109986, 250144, 134246, 114603, 49616, 86405, 57036, 161742,
    156809, 3612, 58185, 25394, 109797, 219407, 35724, 4745, 164422, 283453, 5412, 78650, 281800,
    208585, 237721, 227964, 159094, 228238, 210499, 164695, 53388, 218042, 161104]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [47222, 132552, 47250, 47232, 107635, 68889, 258, 180233, 149151, 42376, 119886, 188538, 31335,
    100416, 182413, 139715, 36296, 180510, 64042, 94336, 140099, 64307, 203797, 36372, 99745,
    187528, 78725, 181117, 46553, 48307, 43164, 73745, 69536, 78824, 54399, 1965, 33293, 106300,
    48204, 77116, 25058, 19084, 524, 114149, 20396, 151927, 246450, 93022, 21124, 34810, 19535,
    171449, 172832, 47555, 65053, 242306, 192671, 144989, 140536, 176712, 109615, 3075, 69357,
    194243, 119939, 135473, 189950, 24592, 173416, 135932, 21599, 86246, 161620, 95158, 211444,
    10342, 90339, 95352, 112378, 22223, 133869, 2971, 50583, 151208, 212873, 90865, 214805,
    254106, 38716, 123670, 281800, 203107, 276939, 84544, 155323, 17367, 234971, 98193, 53388,
    289437, 143944, 42320, 18303]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [47222, 47232, 27165, 107635, 64119, 258, 63982, 52, 180233, 29697, 42376, 149151, 204517,
    24087, 43709, 506, 24550, 64042, 94336, 64307, 144886, 180510, 7918, 187528, 106300, 48204,
    181117, 194031, 216544, 31816, 54399, 33293, 877, 24229, 36372, 206489, 43164, 79570, 46587,
    20396, 1841, 151927, 258498, 54499, 24588, 55063, 242306, 192671, 184033, 36649, 3075, 69357,
    135473, 111991, 36695, 189950, 113840, 210644, 65676, 113870, 9827, 20120, 109986, 21599,
    204566, 161620, 95158, 49616, 10342, 214483, 95352, 22223, 132707, 133869, 225410, 50583,
    150797, 191194, 38716, 22602, 5412, 281800, 208585, 237721, 216436, 273054, 17068, 203107,
    155323, 234971, 289437, 42320, 18252, 203600]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [214869, 27165, 18377, 107635, 43596, 27295, 180233, 182413, 69536, 69068, 24087, 64036, 204517,
    199534, 88527, 181117, 506, 36296, 149163, 99759, 206469, 68839, 877, 64307, 144886, 144277,
    54658, 43925, 227040, 169078, 119886, 24225, 524, 172832, 73745, 64850, 8682, 235543, 31816,
    100416, 36112, 41588, 1965, 106300, 46912, 1373, 48204, 24654, 27827, 194031, 46553, 31492,
    1406, 24588, 42501, 199263, 206489, 214880, 65053, 20396, 152184, 113771, 84737, 223474,
    54399, 96028, 26550, 140099, 48388, 88824, 85006, 9051, 190557, 242306, 134524, 109615, 3075,
    69357, 48945, 194243, 74728, 113840, 24592, 173416, 9827, 10852, 246450, 44461, 250144,
    134246, 95158, 211444, 49616, 215052, 161742, 156813, 238235, 99768, 161867, 109797, 112378,
    21124, 2971, 34810, 225410, 50583, 222051, 32115, 38716, 22626, 204924, 78650, 6312, 246223,
    243813, 159094, 193927, 210499, 203107, 84544, 155323, 234971, 53364, 98193, 53388, 218042,
    161104]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [27165, 35863, 47279, 63839, 26129, 47232, 18860, 70659, 18953, 203655, 63968, 27245, 24087,
    68807, 7451, 85641, 192580, 403, 24523, 204505, 29697, 212316, 31391, 43709, 43126, 171,
    29635, 180285, 78770, 35477, 204517, 76481, 18834, 36275, 24229, 24550, 144886, 205775, 19678,
    46912, 187528, 100923, 31400, 113197, 200117, 506, 200153, 206489, 54866, 19328, 106028,
    54641, 180398, 69025, 877, 206398, 88780, 120544, 36372, 183857, 41588, 71648, 69618, 48851,
    109126, 77032, 88862, 21222, 574, 54658, 120809, 106300, 211899, 43999, 199263, 206469,
    200463, 98881, 156762, 84737, 69420, 96649, 111473, 86146, 31816, 69611, 109859, 1406, 19300,
    151061, 113999, 109906, 20497, 1841, 113840, 46613, 142587, 204713, 73799, 92889, 206287,
    156966, 136606, 43849, 131447, 69594, 1054, 8236, 87512, 131586, 135333, 9051, 84731, 79570,
    114171, 184189, 242267, 206549, 94756, 267248, 216544, 172683, 119940, 187554, 101348, 36695,
    74728, 140625, 9200, 214442, 49160, 197520, 48782, 266379, 113870, 206649, 222446, 88146,
    155622, 169794, 109053, 49429, 77546, 12956, 200806, 50256, 220308, 219308, 216586, 136475,
    231044, 258498, 216202, 37268, 21762, 72576, 3612, 110864, 58185, 160008, 57216, 214483,
    35724, 67136, 226747, 50909, 246129, 216165, 1541, 242306, 86000, 56555, 152184, 36649, 21286,
    211232, 48945, 48502, 86054, 56048, 218367, 119126, 48663, 227132, 135860, 87645, 10300,
    32898, 66477, 174938, 109986, 21531, 188831, 88548, 99808, 204566, 242090, 44429, 57884,
    129195, 12165, 188315, 95147, 49616, 20819, 72210, 121039, 157007, 94463, 109559, 114466,
    136138, 136673, 2941, 110895, 58484, 194318, 132707, 3859, 129532, 32004, 207161, 207194,
    191025, 241034, 166671, 195991, 166714, 251224, 245828, 38325, 290235, 136937, 191172, 191194,
    94214, 175385, 4745, 253843, 223842, 97474, 137256, 283453, 250467, 4935, 207668, 278141,
    78037, 46287, 97872, 204887, 217228, 210182, 265346, 5412, 216246, 248471, 5987, 153422,
    216262, 32233, 78650, 215390, 208468, 208518, 104055, 214655, 208585, 274904, 237721, 217583,
    128414, 243740, 275774, 219186, 16426, 288079, 6831, 199427, 138478, 104778, 291403, 211178,
    167559, 241837, 40390, 279202, 126822, 148186, 202949, 91392, 91437, 70504, 277794, 17068,
    45269, 272586, 98171, 164695, 53388, 83369, 218042, 74819, 43459, 216358, 125513, 209446,
    73480, 216371, 53684, 18252, 180162, 203600, 256984]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 193362, 24027, 35926, 105844, 78340, 52, 78731, 18649, 210835, 42394, 134873, 83726, 7611,
    64206, 189636, 8441, 27473, 36296, 210848, 134365, 31455, 19192, 18884, 140414, 8430, 42444,
    28081, 738, 73745, 92657, 71724, 24255, 166090, 64815, 71786, 55101, 260802, 111147, 189950,
    27540, 27426, 54499, 244705, 203723, 10617, 211838, 66230, 85239, 235257, 102134, 233729,
    118455, 58009, 204530, 74037, 1267, 27695, 181092, 181117, 142156, 46842, 19084, 215737,
    163706, 42423, 220365, 134525, 69331, 113805, 145053, 49865, 133981, 122132, 108319, 89933,
    205439, 197559, 72497, 37237, 102237, 135997, 12394, 72572, 11314, 90092, 112289, 90126,
    128173, 142896, 113144, 95338, 90462, 115001, 195025, 13446, 227177, 72871, 216387, 122994,
    250363, 212973, 214959, 246654, 88430, 172255, 153059, 208407, 208540, 208720, 211161, 159094,
    273054]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [47222, 70610, 52, 7315, 35396, 42376, 63989, 149151, 24170, 64119, 63878, 74037, 47353, 189708,
    7611, 18767, 27473, 19481, 31485, 43573, 181480, 175444, 43164, 189636, 85594, 8364, 54304,
    210999, 246103, 43751, 222380, 54898, 8291, 21184, 84991, 125834, 19729, 205663, 42423, 29831,
    134502, 53906, 43643, 7674, 193985, 88880, 94336, 43919, 89018, 180510, 8617, 34442, 70934,
    101467, 235257, 101036, 35553, 200592, 144333, 183369, 72497, 58009, 168618, 74537, 150518,
    133869, 21171, 135229, 8957, 118425, 43942, 41404, 54499, 19084, 163706, 7918, 19876, 46587,
    184033, 20396, 26615, 200501, 149391, 205264, 3137, 49865, 135473, 133981, 214410, 119738,
    109525, 254454, 128757, 48679, 37656, 48739, 20104, 122132, 79991, 216655, 161620, 102236,
    34661, 175025, 108658, 122176, 11314, 90092, 95352, 144541, 134596, 22199, 22223, 67170,
    21167, 50583, 227177, 216387, 201382, 201818, 46731, 155897, 208407, 281800, 116704, 258300,
    138259, 193905, 216436, 273054, 125154, 165871, 216526, 23822, 42320, 35845]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [24027, 52, 42376, 18674, 18549, 78731, 98, 18649, 63989, 78340, 149151, 83726, 176233, 42392,
    24170, 18786, 47474, 189708, 139770, 18767, 24059, 53811, 64206, 19481, 19488, 64707, 43164,
    53906, 43751, 738, 88073, 85594, 18699, 31358, 134365, 175444, 135166, 69106, 34014, 54898,
    26579, 200234, 8617, 151655, 207008, 43643, 204540, 7674, 92657, 27695, 24628, 8206, 88880,
    94336, 64406, 76584, 244705, 134502, 189345, 85960, 211838, 19876, 85239, 70934, 101036,
    111147, 189950, 142427, 200592, 132664, 49505, 72497, 122176, 74537, 12402, 102592, 133869,
    1267, 19695, 27540, 181092, 127192, 163706, 139967, 184033, 26615, 200501, 49865, 135473,
    114045, 119738, 109525, 181727, 35533, 48739, 44176, 183373, 49312, 69486, 12898, 79991,
    205439, 161620, 102237, 34661, 86402, 90126, 142896, 184477, 22199, 22223, 95398, 21167,
    90462, 252218, 115001, 201382, 217082, 214959, 155897, 167036, 153059, 208395, 208407, 281800,
    51991, 216436, 273054, 82982, 150140, 40576, 216524, 23822, 42320]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [23947, 24027, 117, 7315, 35926, 63878, 112809, 27216, 105844, 63989, 35396, 73527, 189636,
    24170, 189708, 100416, 18884, 19346, 64206, 47353, 7611, 74037, 8441, 27473, 222370, 181480,
    27540, 76839, 169470, 33656, 19192, 31629, 204530, 176209, 26550, 87187, 210848, 43751, 36296,
    244705, 748, 8291, 30261, 54399, 84991, 46842, 151458, 54898, 204549, 37656, 219471, 151937,
    95338, 132957, 27426, 88880, 19729, 43919, 89018, 113615, 210999, 227040, 73745, 66230,
    235257, 144333, 205786, 168618, 135997, 90126, 43643, 1267, 109886, 181117, 118425, 43942,
    41404, 24588, 71724, 215737, 42423, 193423, 93805, 71786, 128991, 86163, 26615, 200503, 74422,
    149391, 109525, 55699, 135849, 28392, 48739, 20104, 10852, 122132, 102134, 134246, 102237,
    34661, 31669, 37802, 175025, 215162, 108658, 100308, 57036, 12394, 74537, 200857, 50833,
    90092, 31696, 25394, 10457, 22199, 77770, 67170, 21167, 21171, 11814, 195025, 227177, 272017,
    216387, 122994, 4881, 214959, 201818, 46731, 67552, 173301, 227358, 155897, 172255, 208407,
    208428, 159094, 236673, 161104, 83404, 226471, 192506, 159531, 143944, 42320, 144041, 139612]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [27165, 214869, 23947, 18377, 117, 7315, 27216, 35924, 131354, 105844, 18860, 27295, 182413,
    24087, 7611, 30261, 63878, 35892, 112809, 203653, 100449, 64036, 108093, 100416, 43596,
    176209, 7451, 204517, 69068, 76481, 47353, 189708, 205929, 212316, 43643, 73527, 189636,
    181480, 524, 24371, 43126, 78725, 140099, 144886, 144277, 8441, 100909, 54131, 149163, 19729,
    246103, 27473, 78417, 199534, 43925, 88527, 215462, 88880, 87187, 506, 76839, 42423, 54551,
    155455, 169078, 31629, 8430, 877, 36296, 99759, 54658, 214880, 8682, 18884, 46912, 87351,
    24654, 31492, 200268, 206489, 206469, 54680, 19228, 748, 204549, 24225, 171449, 27827, 142156,
    46842, 172832, 30417, 227040, 120809, 27426, 1406, 24588, 120544, 574, 24254, 88824, 113615,
    93805, 151458, 74037, 36112, 132957, 54399, 109126, 89018, 215737, 199263, 134421, 100554,
    210999, 101348, 142587, 24592, 112244, 44461, 66665, 136606, 31816, 27540, 26550, 181117,
    1255, 134824, 118425, 43942, 41631, 193423, 71786, 73745, 65053, 151061, 144141, 184189,
    190557, 128947, 86000, 206551, 9406, 21277, 134524, 86163, 9921, 83836, 142770, 152184, 36649,
    192789, 182452, 101467, 235257, 79446, 140625, 37656, 122049, 21478, 28392, 206615, 87645,
    167964, 106254, 113870, 106271, 10852, 246450, 87649, 12049, 173158, 102134, 167996, 129195,
    50254, 11185, 164388, 119870, 219298, 216586, 34661, 21762, 89482, 161742, 121039, 3612, 3682,
    99768, 101833, 114476, 109797, 66863, 160109, 11814, 73734, 1267, 84991, 19300, 55063, 9051,
    85238, 36611, 9418, 128991, 136778, 133174, 79380, 48945, 149391, 19951, 71989, 132799, 74728,
    227122, 87620, 48679, 19988, 46024, 219471, 151937, 20104, 9827, 88146, 155622, 73799, 69850,
    122132, 205786, 49429, 125921, 242090, 102772, 250144, 65918, 166114, 248048, 11228, 87203,
    134246, 114603, 165167, 190295, 180593, 86362, 168618, 31669, 35671, 175025, 215163, 86405,
    57036, 12394, 74537, 156813, 31696, 2897, 160008, 136130, 10457, 113144, 33346, 90363, 120121,
    50498, 77770, 225382, 12825, 35744, 122826, 268456, 59163, 283045, 128212, 13424, 67359,
    227177, 216387, 136948, 277288, 4745, 253843, 274239, 223842, 149859, 214959, 4935, 285000,
    201744, 257508, 32115, 14291, 204309, 262376, 22626, 214528, 142282, 281086, 201866, 67597,
    46287, 185398, 207933, 153054, 5412, 196504, 247701, 137858, 248471, 265093, 153422, 78650,
    147230, 227717, 31044, 45120, 116919, 247078, 257778, 165051, 291981, 208792, 227964, 6831,
    215930, 138438, 121492, 82820, 154047, 236601, 53110, 254174, 62862, 209258, 234833, 257343,
    148473, 205610, 139061, 214780, 164695, 236673, 209372, 228313, 221820, 293771, 203279,
    218042, 74819, 230783, 192506]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 23906, 24027, 134336, 26133, 108066, 69544, 24207, 35477, 100503, 18834, 7643, 63968, 27406,
    46770, 176327, 139837, 47467, 210835, 46490, 71643, 69611, 64624, 106079, 244705, 203723,
    36384, 55101, 27245, 41588, 135200, 24550, 47971, 43165, 121543, 188268, 220365, 10776, 95338,
    1971, 111659, 109886, 71724, 144099, 132563, 87512, 55052, 66230, 114171, 79653, 194853,
    172683, 113805, 47099, 109987, 99808, 86258, 80014, 188315, 37237, 129390, 30498, 22162,
    86146, 281954, 81656, 244973, 236329, 249397, 208407, 215375, 230275, 107311, 186430]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [47279, 70610, 180233, 18361, 105835, 24170, 29635, 63989, 205224, 83704, 24523, 35396, 85641,
    68839, 69544, 144932, 68807, 7643, 84644, 19678, 41404, 42501, 106079, 10776, 69611, 1965,
    1373, 111659, 199810, 43919, 200143, 132571, 54529, 100749, 195579, 119750, 101378, 84737,
    154673, 233338, 223474, 235543, 72692, 206390, 96028, 72087, 214291, 48388, 8617, 114171,
    188747, 3075, 21337, 127914, 109525, 107816, 135849, 188623, 32898, 99808, 102236, 46634,
    211444, 194049, 132868, 72210, 215054, 129394, 72576, 238235, 200857, 72250, 149548, 57310,
    22162, 21124, 94509, 57575, 67167, 67170, 2971, 34810, 284314, 256158, 272017, 59343, 223894,
    248193, 283453, 227358, 227376, 229018, 155897, 244973, 204924, 53364, 73480]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [47279, 26133, 70610, 100503, 204505, 29635, 35396, 24170, 24523, 24207, 63989, 83704, 85641,
    41404, 70659, 29697, 200119, 19192, 68807, 63968, 24550, 64624, 27406, 74757, 119750, 35477,
    19678, 106079, 46770, 183826, 41588, 69611, 100636, 200143, 244705, 121543, 54529, 100749,
    19346, 55101, 220365, 188747, 20819, 95338, 86146, 109859, 206390, 77032, 88862, 43919,
    113197, 132807, 71613, 144099, 132571, 203723, 226633, 66230, 79653, 149370, 172683, 135849,
    266379, 84737, 10300, 109987, 99808, 44429, 100142, 233338, 133022, 102236, 211444, 37268,
    194049, 129394, 200857, 58185, 57197, 22162, 35724, 57575, 67167, 67170, 122994, 150820,
    164422, 248193, 227358, 227376, 229018, 236329, 230275, 107311, 73480]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [70610, 108066, 210524, 24207, 105835, 100503, 47467, 35396, 83704, 85641, 63989, 205224,
    210835, 35477, 27245, 46490, 68839, 70659, 84644, 74757, 257092, 69544, 7643, 63968, 139837,
    96028, 220031, 64624, 106079, 200143, 244705, 119750, 1965, 111659, 42501, 132563, 121543,
    100749, 188268, 55101, 220365, 10776, 20819, 12858, 135200, 88862, 43919, 70919, 651, 183826,
    203723, 55052, 79653, 3075, 21337, 111136, 107816, 48698, 182875, 34487, 109987, 99808,
    190782, 37188, 133022, 102236, 21682, 194049, 129390, 129394, 30498, 57310, 144156, 22162,
    233245, 94509, 57575, 67167, 67170, 2971, 34810, 256158, 201401, 150820, 155734, 227376,
    229018, 246727, 81656, 244973, 204924, 150307, 249397, 275262, 283661, 230275, 186430, 164531,
    290951]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (4, 1, 2) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,7,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,5,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,7,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,5,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,3,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,3,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,1,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,3,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,1,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,1,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,7,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,5,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,7,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,5,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,3,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,3,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,1,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,3,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,1,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,1,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (4,1,2) (2,1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-1,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-3,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-1,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-3,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,-1,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-5,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-7,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-5,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-7,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,-3,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-1,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-3,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-1,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-3,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,-1,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-5,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-7,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-5,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-7,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,-3,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (4,1,2) (2,-1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,7,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,5,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,7,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,5,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,3,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,3,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,1,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,3,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,1,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,1,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,7,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,5,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,7,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,5,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,3,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,3,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,1,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,3,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,1,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,1,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (4,1,2) (2,1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-1,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-3,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-1,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-3,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,-1,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-5,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-7,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-5,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-7,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,-3,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-1,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-3,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-1,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-3,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,-1,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-5,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-7,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-5,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (4,1,2) (8,-7,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (4,1,2) (4,-3,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (4,1,2) (2,-1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo5.R09.PosX
