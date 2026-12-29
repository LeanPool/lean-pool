/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R06Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R06Pos Y -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R06.PosY
/-- Packed bitset 0 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask0 : Nat := sunMask% [
  "f88888f00008f00ff0faaefaf1480cf08e0ff00420f00900ff0011fffffffa88faf4f042f04200g13/af2a",
  "2f4f020f92f00g12/100f04ffffffa00f00f88ff8ffffff2f2f22080f00555f55444fddffffff888faaf62",
  "fe25f4f08g12/2a6f2a258f22000f00g18/b31199a000808cddf8fffffff00c80a22ea2d00980g12/cccce",
  "effa08fd55fd5g12/aa62b2a490a0804080g12/14fff0f4f4f4f8f4f088fcf8f1f4f7fffffff0f4f010f5f",
  "40cf6ffffffff8ffcfaf4f4f2dcfffcg13/af6f2f4f4f015fdf5g12/11151311191ff31913999ffbf5555f",
  "3ffd133337f3111133111113ffffff9fd9bff531131153g14/3f733335ff3311f113g13/e2222f62222f6f",
  "222ffbffbf7e666f62e62f66666f6a322ff7777fffffffffbbbff2622f6622ag13/e62e2fffffff632f6g1",
  "2/1004f0f1111g14/1410f151d110f0420322322226f33ffffff9999bbf4a10ag25/c88a8222f22g13/022",
  "f00022802a22a2afaef8f162848f3f80f0f6801023f0f4f291ffffff88aaaaf422f2106283g12/6a6faf24",
  "aaa011339g13/1a08710102f12f2861faaefff36327f00c31004421fccdfdccfcfdffffff8888aff53f331",
  "042a1g12/6f666fffffff0f0125g12/1000ff0011ff2000ff888efff140ff000cff8204ff5009ff0000fff",
  "fffff9999fff420fff04ag14/2afaff2584ff0010g14/1104f2f082f66400f2888dfaff40f6002cf20004f",
  "f1ff5f20400f3ffffff8888faf531f31043f2g12/2a66f22490f22800g14/9f0c0a0f0f082f0c0fff9df9f",
  "f4e1c0f0c080f0f089ffdc80f5c59ffffff8f8eaaff2cff3f5f19g14/6eae2f8c2a0ffc18g12/3ff2f62f2",
  "2ffafaafaafaefaff62feaffffe2f26f23f27faffaffbffffffafaafaff22f2bfeafag14/eafa3ffff32ff",
  "af2g12/100000000404200000888cf8ffffff44cf4fffffff300101040111fffffff9bdbbf62f223f62a2g",
  "12/2a6222248068g18/1f91111f99913f9111dfdffffff3f7ffffff1f9f111f9f19ff9119ffffff9f99bbf",
  "fffff1fd331g12/3ff333bf99b91f9111g13/c5444fe7445fd5f55fcdcfcfd5644fc5c54ffffffff5564fc",
  "5c55fffffffddcfefeff7ffc5664g14/7e66fdd57dfcd4f4g12/30400020222020f400f98cf8ff454f202c",
  "0f2004f031191120f011ffffffa8c8aaf420f2304300g12/3b73f3acc8a8f02001g12/91000181f00f2327",
  "33898cf9f1f005010c012144ff111119g19/56447514f01g19/588290f0001g14/00000f10002f8f008ffc",
  "f9ff40050f8c004f444c9f8fa81ff011ffffff8f89faff2002g20/62232f8120ff0008g13/4f1a00400203",
  "510228c9cf8f55175f51d31f62f2affffff040071ffffffac88aaffffff544664g18/65c46414102g13/54",
  "456d0000a3228221888cf9f5446d400ca1004421bf99a90800f1ffffffaaaaaff4f467564767g12/2a6323",
  "348221445465g133/46c44fcec44fffffffeccfcfd4c44f44cf4f55df5f44d46f5fd55fffffffccceef46c",
  "46f44e45g13/eee66fccc74g18/1f00142ff0002f00008f8df8ff40040f0c010f0f001f0f020f101ffffff",
  "f8ff8aaffa88a1fc220g12/6f62a32f80282f2223g12/"]

/-- Packed bitset 1 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask1 : Nat := sunMask% [
  "f88888f00000f00ff0faaefaf14004f00c0ff00400f00100ff0011fffffff888faf4f002f04200g13/af22",
  "2f4f020f10f00g12/100f00ffffff200f00f88ff8ffffff2f2f22000f00555f55444f55ffffff888faaf62",
  "f221f4f00g12/2a6f22258f22000f00g18/911191a00080889df8fffffff00c80a226a2900180g12/cccce",
  "eff208fd55fd5g12/aa62b2a490a0800080g12/10fff0f4f4f4f0f4f088fcf8f1f4f7fffffff0f4f010f5f",
  "000f4ffffffff8ffcfaf4f4f2dcfffcg13/af6f2f4f4f011f5f1g12/11111311111ff11113999ffbf5555f",
  "1ffd133337f3111133111113ffffff9999bff531131153g14/3b733335ff3311f113g13/62222f62222f6f",
  "222ffbffbf76666f62e22f66666f62322ff7777fffffffffbbbff2222f66222g13/e6222fffffff632f2g1",
  "2/1000f0f1111g14/1410f111d110f0420322322222f33ffffff9999bbf42102g25/c88a8222f22g13/022",
  "f00022802222a28faef8f162840f3f80f0f6801023f0f0f291ffffff88aaaaf422f2106283g12/2a6faf24",
  "a2a011339g13/1000310100f12f0021faaefbf36327f00c31000421dccdfdccfcfdffffff8888abf53f331",
  "04221g12/6f6667ffffff0f0121g12/1000ff0011ff2000ff888cfff140ff000cff0004ff1001ff0000fff",
  "fffff9999fff420fff042g14/2af2ff2580ff0010g14/1100f2f000f22000f2888dfaff40f6000cf20004f",
  "f1ff1f20000f3ffffff8888faf531f31043f2g12/2a62f22490f20000g14/1f0c0a0f0f082f0c0fff9df9f",
  "f4c1c0f0c080f0f089ffd880f1c19ffffff8f8caaff2cff1f5f19g14/6e2a2f8c2a0ffc18g12/3ff2f22f2",
  "2ffafaafaafaefaff62f6affffa2f26f23f23f2ffaffbffffffafaafaff22f2bfeafag14/eafa3ffff32ff",
  "2f2g12/1z11/200000888cf8ffffff444f4fffffff100101000111fffffff999bbf62f223f6222g12/2a62",
  "22248020g18/1f91111f91113f9111dfdffffff3f7ffffff1f9f111f9f11ff9111ffffff9f99bbffffff1f",
  "d331g12/3ff333bf99b91f9111g13/c5444fc5445fd5f55fcdcfcfd5444fc5c54ffffffff5564fc5455fff",
  "ffffddcfefe7f7ffc5664g14/7666fdd575fc54f4g12/30000020000020f000f98cf8ff454f200c0f2004f",
  "031111120f011ffffffa888aaf420f2304300g12/3b73f3ac88a8f00001g12/11000101f00f232333898cf",
  "9f1f005010c010104ff111111g19/56447114f01g19/580210f0001g14/00000f10002f0f008ffcf9ff400",
  "50f0c004f44449f8fa81ff011ffffff8f89faff2002g20/62232f8120ff0000g13/4f1200400203510228c",
  "9cf8f55135f51d31f62f22ffffff040031ffffff8c88aaffffff544664g18/65c46414102g13/544565000",
  "023200021888cf9f54465000c210004219f99a90000f1ffffffaaaaaff4f467544767g12/2a63233480214",
  "45465g133/44c44f44c44fffffffcccfcf54c44f44cf4f55df5f44d46f5fd55fffffffccceef46c46f44e4",
  "5g13/e6e66f4cc74g18/1f00100ff0002f00008f8df8ff40040f0c010f0f001f0f020f101fffffff8ff8aa",
  "ffa88a1f4220g12/2f62232f80202f2223g12/"]

/-- Packed bitset 2 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask2 : Nat := sunMask% [
  "ffcf8bg14/affffffbafffffffffef2affffffffbcg10/ebfafff66g22/3b3fff2f3ffef9g13/3fef2g15/",
  "ag15/3fff2f7fff7fefeg23/efeg13/3fffffffafafefefeg133/3ffff9g21/7g13/afffdffeffefffffff",
  "fbffffag11/dg15/7fbfff6ff3g21/d3ffffffffdfdg24/bfff5f7fff9g10/dbg10/d3g17/3fffffff3fff",
  "fdg15/ef36g10/eg10/7f7ffffffffeffeffff66g15/bffffaf7ffff22ag26/bg15/3g26/b2fffffff3fff",
  "2f3ffb2g13/9fdbfffffbcg28/aafafffeg15/effcffffffffa2bbfffeg23/3feg14/bbfbg11/bg16/bfff",
  "afffffffdg13/9fcff9ffffffffec6dffag15/3fef3bfffdfdeffcffffffff9f8bffffbf7fffcbf9g16/7f",
  "ffffff2f9fa5g12/5g13/efff8fag15/bfefff5fffffafefffffffff9f9fffffefffffcg15/7fffff2fag2",
  "1/dffffbffffffffdfffffdg21/dffdg29/bg23/bffffdg15/9fcg11/ddg20/bfeffaffffffafdffffffff",
  "f9f8ffbffaeffffdff9g18/2faffag138/7fff3fffffffffeeag30/7efag11/bfffffaf6fffe2a6g12/7ff",
  "33f7fa26g33/d5ddfffffffff7f7g10/7fffff5dffddg41/7f7g53/eg17/eg29/eg44/cfddfffffffffc9f",
  "ffccffffeg11/effaffffbdeff8g11/bfag54/9fdfddffffffffb73bfffffffff337ffffff3fffff1ff55d",
  "g21/75fffdf11g20/bbbfffdfd5g14/dff9g12/bg17/7fffffbffffdbff9g11/bfbffb7g23/3f3ffffffff",
  "9ff9g16/e4ffffffffdcefcffcfffff777ffffffffef6effffffefdcg10/effeffffffffc6e6g18/7fefef",
  "7fdfeg17/7dfffffffff239fffdfffff7g23/dg17/67ffff777g15/333fffaf3fffff7g137/7g14/eeffff",
  "fff7g15/df6fffdg13/effeffffffff5g17/7fffff7g18/7feg11/88a9cfcdffffe336g10/2afffff7ef9f",
  "ffffffffdffffeg28/b3eff22a6fafa3g12/"]

/-- Packed bitset 3 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask3 : Nat := sunMask% [
  "ffdfdg35/7g10/dg17/77g24/7g10/dg33/bg19/7f7g47/7g176/7g106/dfdg28/dfffffbg10/dbg10/dbg",
  "30/dg169/3fff7f3ffb7g13/bffbg38/bg62/3g16/bbg42/dg15/dffdfffffffffdg35/dffffffff9f9bg1",
  "0/dbfdg24/bf9ffdg30/dg17/bfffff5fffffbg11/9f9g11/dg15/7g71/dg79/dg11/ddg20/bg11/bfdfff",
  "ffffff9f9g227/bg11/bfffffff7ffffbg14/7g43/d5dg10/7f7g16/ddffddg43/7g146/dfdg11/dg34/9g",
  "70/dfddffffffffbg12/3f7ffffff7fffff5ff7ddg26/dfdg27/dfd5g14/dffdg30/7g10/dfffdg43/7fff",
  "fffffdffdg30/dg386/df7fffdg25/5g17/7g38/dbffdfdg29/bfffffffffdg43/bg15/"]

/-- Packed bitset 4 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask4 : Nat := sunMask% [
  "g20/bg20/bffffffffbg12/bfbg35/bg38/bg15/3fff7f7fff7g51/bg168/7g74/7g22/3g35/bfff7fffff",
  "bg23/bg25/3g23/7g21/7f7g16/77g20/bfffffff7g27/bg42/bffffffff3fff7f3ffb7g13/bffbfffffbg",
  "29/bffbg31/b3fbg27/7g16/bbg13/bg144/7ffff7g54/7g19/bg27/7fffff7fbg26/bg93/bg56/bffffbf",
  "fffffbg11/bfbffbffbffffffffbg18/3fbffbg188/bg11/bfffffbf7ffffbg14/7fffff7fbf7g34/7g11/",
  "7f7g65/7g195/bg13/bg69/7fbfffffffff3f7ffffff7fffff7ff7g23/7fffffff3g21/bfffffff7g48/7g",
  "32/7g25/7g120/7fffff7g32/37g10/7g41/77fffff77g16/73fffbf3g143/7g41/7g29/7g23/7g33/bfbg",
  "23/bffffffffbg48/bfbffbffbg12/"]

/-- Packed bitset 5 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask5 : Nat := sunMask% [
  "g20/bg19/7fffffffffbg12/bfffff77g22/bg46/bg19/7f7fff7g43/7fffffffbg201/bg32/7fffff7ff7",
  "g68/bg23/bg17/bg53/7f7g16/77g15/bg12/7g27/bg51/3fff7f3fff7g13/bg41/bg31/b3g29/3g16/bbg",
  "76/bg15/7g23/bfbfffffff7ffffbg18/7fffffff3ffff7g231/bg56/bg11/bg11/bfbg33/3fbg191/bg11",
  "/bfffffff7ffffbg17/3ffffb37g46/7f7g63/7f7g195/bg11/bg71/77g10/bffffffff7fffff7ff77g22/",
  "77fffff77g21/bfffffff7g48/7g56/bf7g51/7g49/7g18/7fffff7g286/7g17/7g29/7g17/7fffff7g32/",
  "bbg34/bg48/bffffbg15/"]

/-- Packed bitset 6 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask6 : Nat := sunMask% [
  "ffdf9g35/3g10/dg11/bfffff77g23/bg11/9g33/bg19/7f7g47/7fffffffbg146/dg39/dg53/7g65/dfff",
  "ff9g10/dg11/dbg30/dg133/bg35/3fff7f3fff7g13/bfdg39/bg62/3g16/bbg30/bg11/dg13/9fdffdg14",
  "/bg24/dfdfffdffffffffbfbg11/dbfdg24/bfffbdg12/dg17/dfbg21/5g31/dg15/7fffffffbg21/dg41/",
  "dffdg74/9fdg33/bg11/bfdfffffffff9f9g11/dg21/7fbg157/bg33/bg11/bfffffff7ffff3bg17/3fffb",
  "f7g46/7f7g16/ddg47/7g146/dfdg11/bg29/bffff9g68/9fdffdfffffffff7bg10/bb7ffffff3fffff1ff",
  "7ddg26/dfdg22/bbfffdfd5g14/dffdg30/7g10/dfffdg43/7g11/dg17/dg12/dffdg52/d7g20/7fffffff",
  "dg300/df7fffdg25/dg17/7fffff7g33/bffdffffffffbbg11/bg19/dg33/bfffffbfffffbg13/"]

/-- Packed bitset 7 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask7 : Nat := sunMask% [
  "ffbbfbfffffefffffeffbffffffbg10/bffaffffffffbbg11/bfafffffag21/bfafffffafffffeg14/eff6",
  "g14/afffffffffafffea3fff6f7fff77g26/efeg15/effaafafeeafafebg137/bg21/7g13/bbffffffff7f",
  "fffffffbffffbg27/7fbfff7ff7g26/bg28/bffbffb7f3fff3g23/bg17/3fffffff3fff7g16/a3f6g10/66",
  "ffffffffe7f6ffff76ffeffeffaf66fff7g11/bffffaf66ffff7g15/efeeffffffffb7g16/b6fbg21/7ffb",
  "fffff3faf6b3fa76bg12/bfbfffffa76bg26/aeebafafebg14/aafaaffaeaffaaeafffffffffbffaffffaf",
  "fffeebfaffag14/aaeaffffffffeafbg14/efefafbg23/efffefeeff6feef7ffeeffffe7f7fffef77fff7f",
  "ffefffeffeg18/77ffeeg14/7fef6fffffff6fefe7g15/7ffbfffff7fffffbg11/bfffffffbfff7fffffff",
  "f3ffffffffbfbbfffff7fffffbg14/3ffbff3fbfff3ff3g16/affaffaffeefaafaefeffffffffeeffefaff",
  "eg11/bbg23/bg19/eeffaffefeeg16/befaaffffa2faeg10/effeaffeffbfaffabffffaag11/afaefaffae",
  "fffffffbg14/effe2faffag21/6f6afafffafaafaafaeg14/3fbffb7ff7feg12/afaafafffffffffbfbg14",
  "/effeffffff3ffbf3g20/afeeafaeeag30/afag11/bffbffafeeffeaeag12/bfebeabfaaeg22/7g11/7f7f",
  "ffffffff7f7g10/7f7fff7g43/7ff7f7g40/7g12/eg40/7ffffffeg22/7g21/eff3efaafb6ffe7fffaeg11",
  "/e7f7fafff7fbf77effeffffffffeffafbfffff3fffb77g12/7ffbfffffbfbfffbf3g15/bffffffff7ff77",
  "3g18/7fffff7ff37bg21/777ffff73g21/bfb7ff7f7g14/bffbfffbg17/bffffffff7fffffffbffbfffbg1",
  "6/bffbg21/bf3ffffffffbbfbg17/6ffeefeffffeeeffefffff7f7g18/eff6ffffffffefeeeeffffffffee",
  "66g18/6fefe67ff6eg16/7fffffafbfff273fffefffff7fffffef7ffff7ffffbfbfff6g11/afffff677fff",
  "f77g15/373fffaf3g141/ef6ffeefeffffffffeefffffff7fffefeffffffffeff6g14/eefeffeef6fffff7",
  "g14/effeffeff7g20/e2f6bffbffafaaeaafaffffff7f6affee3ffafeaffbff3afb3ffffffffeffeeefffb",
  "fbg27/2eag18/"]

/-- Packed bitset 8 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask8 : Nat := sunMask% [
  "g20/bg20/affffffffbg12/bfafffffeg21/bfffffffbg20/effeg14/ag15/3fff6f7fff7g27/efeg19/af",
  "afeeefefeg226/7ffffffff7g26/bg31/bfff7f7fffbg23/bg17/3fffffff3g20/e3f6g10/eg21/effefff",
  "ff6g15/bffffaff6ffff7g27/bg51/3fff6f3fff6g13/bfffffffffeg28/effbfffeg15/effefffffeffee",
  "g25/efffffeg74/efffefefffffefffffeg27/eg22/7ffeg15/7g11/6feff7g15/7g34/bfff7ffffffffbg",
  "11/bfffff7g20/7ffbff7fbg26/affaffefffffbffeffffffffeg20/bg48/bffefeg21/ag29/bfaffabfff",
  "feag11/bffffbffaefffffffbg18/afaffag146/bfffffbg33/bfbg17/bffffffbg17/bffbfbbg35/7g11/",
  "7f7g63/7f7g146/effffffbfbfffeffffeeg16/afffffffffeffeg11/bfbfffffbfffbg47/bg11/7fbg18/",
  "7fffff7ff7g23/7fffffff3g21/bfbfffff7g17/bfffbg26/7g14/bg16/bffbg21/bf7g11/bg17/7fffeff",
  "ffffffeffefffffff7g18/effeg24/77g18/6fefe77fffeg16/7fffffafbfff27ffffefffff7g17/bg23/6",
  "77ffff77g15/373fffaf3g143/6ffeefeffffffffeefffffff7g17/6g17/effeff6fffff7g20/eff7g20/e",
  "7f6ffffffffeeefefeffffff7f6g10/eefffff7eg16/eg33/6eeg18/"]

/-- Packed bitset 9 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask9 : Nat := sunMask% [
  "g11/effffffffbg17/bffaffffffffbg14/efffffag29/bfffffeg14/eff6g14/bg15/3fff6f7fff7g45/e",
  "fffafbfeeafafeg235/7g58/bfffff3g53/3g34/6g21/eg29/ag23/efefffffffffbg18/eg32/3fff6f3ff",
  "f6g13/bfffffffff6g28/effbfffeg15/eefeeffffefffeeg23/eefffffeg44/efeg151/bfffff7g25/bg2",
  "1/bg29/7fffff3fbfff3g19/affaffaffeefffffefeffffffffeg20/bg45/effeffefeeg16/bffeefffff7",
  "g23/bfbfffbffffeag11/ag31/effebfbg26/6afefffefeeffafeeg14/3ffffb7ffffeg12/effefeg11/bg",
  "14/effeffffff3ffff3g161/7g10/7g54/7g40/7g105/effbfffffbffffffffeeg16/afffffffffeffefff",
  "fffffeffefffffffbg29/bg143/bg65/bg35/bg17/7fffeg11/efffffff7g33/eeg11/77g18/7fffe77ffe",
  "eg22/efbfffe7ffffeg25/bg15/effffff77ffff77g16/73fffefbg260/eefeffffffffefefefeffffffff",
  "eg10/eeffffffeg11/effeeeg33/eeeg18/"]

/-- Packed bitset 10 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask10 : Nat := sunMask% [
  "g20/bg17/bffbffffffffbbg11/bfbfffffbg21/bfbfffffbg52/ef3fff6f7fff7g48/bafffefafffeg235",
  "/7g55/bffbfffffffffbg23/bg17/bfffffffbg34/6g17/7fffefffffef6g16/bffffaf6g21/efefffffff",
  "ffbg17/beg32/3fff6f7fef6g15/bfffffafeg27/aeffafafeg16/afbaffffbfffaebfffffffffbg35/aeb",
  "fffffffffafbg16/efag29/efeeff6feef7ffeeg11/effffff7fffefffeffeg18/77ffeeg14/7fef6fffff",
  "ff6ffff7g134/affbffafffeffefbefeg29/bg24/bg20/effaffefeeg16/bfffbfffff6feg21/bfaffffff",
  "fffag11/afafffffag23/efff3fbg26/7ffafffafaafbafaeg14/3ffffb7g17/afaafbfffffffffbfbg14/",
  "efffffffff3ffbf3g20/afefafaeebg30/afag11/bffbffafffffeag14/bfebebbffbg49/7g10/7f7fff7g",
  "43/7ffff7g146/efffffaffb6ffeffffaeg11/e7fffafff7fff77effeffffffffeffafbfffff3fffbg29/b",
  "f3g137/bg21/bg23/bg16/bffbg21/bg10/bbfbg17/7fffeg11/efffffff7g33/eeg10/e77g18/7fffef7f",
  "feeg22/efbfffe73fffeg11/effffff7g22/affffff77ffff77g15/b73fffafbg260/ebffbfffffafafeba",
  "fag12/eefffafebffffffafbbffffffffeffeeg34/aebg18/"]

/-- Packed bitset 11 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask11 : Nat := sunMask% [
  "fffbfbg14/bg20/bffffffffbg12/bfbg27/bfffffffbg20/eg17/ag15/3fff6f7fff7g27/eg21/afafefe",
  "fefeg138/bg21/7g13/bbg17/bffffbg27/7fbfff7ff7g58/bfffffffffbg23/bg17/3fffffffbg20/ebg1",
  "2/eg21/efffffff67g15/bffffafffffff7g27/bg51/3fff6f3fff6g13/bfffffffffeg29/efafffeg16/b",
  "fbffffffffaafbg44/bbfbfffffffffafbg54/6feef7ffeeg14/7fff7fffffffeffeg18/77ffeg19/7ffff",
  "fff6fefe7g137/bffffffefafffefeg17/eg11/bg24/bg20/effag32/3fbg21/bfefffffffffag11/bfaff",
  "fffag27/2fag153/afeeeg31/afag11/bfffffafffffeag17/bffbfaaeg46/7f7g10/7g52/7f7g146/efff",
  "ffffff6ffe7fffeeg16/efff7fff77effeg11/bfbfffff3fffbg47/bffffffff7ff773g18/7fffff7ff77g",
  "22/777ffff73g21/bfbfffff7g17/bg30/7g14/bg19/bg21/bf3g11/bg30/effefffff7f7g18/effeg10/e",
  "g11/eef7g18/7fefef7fffeg28/273fffefffff7g12/7ffffbg23/67fffff77g15/373fffafbg158/eefff",
  "ffff7g17/7g20/effffffff7g20/eg23/eg11/aaebafaffffff7f7g10/ebfffff7afbg48/2ebg18/"]

/-- Packed bitset 12 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask12 : Nat := sunMask% [
  "feabfbfffffff7eff3ffaefbfffffffffe7ff6ff77f7ef77ffbe77fffffffaeafbf6fe77f2ea73g13/afbf",
  "3f6ff7bffaf73g12/beag16/aaffbg10/ef6eff6f77ff7g14/afffbffffff7fef7bg12/3aff6ba7af6bafa",
  "f6g133/bffffbfffffffefef3abfefbfbfff7fffffffeffff77ffff6ffeffffffffbffefbfffffffeg17/b",
  "fef3fefeffb7g50/7f77fff777ff7737fb77ffffffbffffff7ff7773fbg14/3ffb7737fffbb7ff7g15/abf",
  "bfffffff6fb63ffbffbffeff7ffffeffeffeff7ff67g15/bfbffafebf6ebfbg13/eefe7fffffff7bg15/be",
  "bg22/befffffffff6fffff77effff2eg10/bbffffeag28/eafffa6ag17/bbfbffffffafaaebfffffffffeg",
  "12/eg20/aeaebfebbfbffeafbg13/aefefaebaebg18/bfbbfbffffff2fabf3faag15/66ff67ffefffeeg10",
  "/aaabeff7bf77baebg14/7fef6fffffffafaf67g134/affbffffff66aaf3eeaffbfffff7fffefff6ffff7f",
  "fff77fbaf7ffffffeaaafff7bbf377fbf3g13/aeefb66baffffbg15/bfbfffffffff2fag11/efffffff7f6",
  "fff7fffffff2fff7fffffffafafffffbfff3fff7g15/efff2faf7fafff7g13/bffbffffffffafaafbafaef",
  "bffeg14/7ffffffffafffffffffefeeffffffffbffbfbg14/eeffbffffbaffff3g24/aeeeebg30/bfbbfff",
  "ffffffbbffbfeaffbbfeag14/baeaebbffbg49/7g10/777fff7g25/7fff7g13/7fff77g45/eg11/eg12/6f",
  "fffe77fffffffffefffeff7ffffeg18/67ffff7ffefeg16/efffffffff2ffe73ffaefbfffffffffe7f6fff",
  "f77fff772ffa77ffffffeffafbfffff3bffbfbg26/bf73g137/bffffff6fff73effefbfffafffffe6f7fff",
  "ffffffef7ffbf7ffffffeffffffffafbg21/b7f6fff6bfffefbg17/bffffff37fff3afbefbfffff7g18/26",
  "aef7ffffffaeaeebffffff76ee77g18/67ee6ff7ff7g28/a63fbfefbfffefffffeeff7ff67ffffeffffaf7",
  "fffffffbfaeff7ff67ffff77g13/bfb6ff7fafbfffe67g151/eeefffffff7fffefffffff7f7fff7g13/eee",
  "fffeeffffefef7g15/ef7fefeg22/abffffffffafaaebafaffbffeef7fffe6f6fff677fff772fbf7ffffff",
  "faffefbffffff3fef77g20/ba6bg18/"]

/-- Packed bitset 13 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask13 : Nat := sunMask% [
  "ffebg13/3ffaefbg16/7fffffffffbg11/ebfbfffe7g22/bfbffffffffeg17/eg17/affbg10/ef7fff6g33",
  "/eg15/7ffffbefafebefefeg133/bg47/7g11/bffffbg29/bfffeg67/7fffbg23/bg17/bfffffffbg20/eb",
  "g12/eg29/67g15/bffffaffffffffbg26/bg15/bg25/efffffffff7fffff7g19/bfffffag29/afffafag18",
  "/bg10/aafbg44/ebfbfffffffffafbg42/bffbffffffff7ffff7ffbg15/7fff7g19/bfbfffffbf7ffffbg1",
  "8/7fffffffbffff7g144/6faaffefeg12/effffffff7fffff7fbg24/bg20/6ffag20/bg11/3fbg11/effff",
  "fffff7g23/bfafffffbg27/2fafffbg149/afeeeg31/bfbg11/bfffffafffffeag17/bffbffbg49/7g10/7",
  "g54/7g146/efffffffff6ffe7fffeefbfffffffffe7f7fffff7fff777ffbg11/bfbfffffffffbg31/3g144",
  "/7g10/bfffbg20/7ffbg41/bff7ffffbfffffbg30/effeg26/7g13/efefffffffffeef7g18/7fefeg34/a7",
  "3g15/effffff7g10/bg11/bffffff7fffff77g15/b7ffffafbg158/eefffffff7fffeg13/7g20/efffffff",
  "f7g17/7g26/eg11/aaebefefffffeff7fffe6fffff6f7fff773fbfffffffffbffffbg10/7g21/ba6bg18/"]

/-- Packed bitset 14 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask14 : Nat := sunMask% [
  "ffabfbg14/ag13/7fffffffffef77g14/ebfbffff77g21/bf3fffffbffeff7g12/bg33/ef6fff6fffff7g4",
  "9/afffefafffeg133/bffffbg12/bg29/7g11/bffffbg29/bg58/7g35/77fffbg17/b7ffffffbg20/ebg12",
  "/eg17/eg11/67g15/bffffafeg21/efefffffffffbg15/bfbg23/efffffffff6fffffffefffffeg11/bfff",
  "ffag29/afffafag18/bfbfffffffffaeg23/eg22/aebfffffffffafbg16/efag37/efffffeg19/efffeg29",
  "/eg17/efefffffffffeg137/bffbffffffeffafbffbffffffff7g18/7ffeg44/6fbag20/bg11/efeg21/eg",
  "11/eg11/afafffffbg23/efff3fbfffag17/bg11/afaafbafaeg38/efeeg11/bfbg14/efffffffffaffff3",
  "g24/afeeebg44/bffbffafffffeag14/bfebebbffbg49/7g10/7fffff7g43/7ffff7g94/7g29/7g21/efff",
  "ffffffbfffffffaeg11/e7f6fffffffff776ffeffffffffeffafbfffff3fffbg31/3g137/bg21/bfffffff",
  "f7g11/7g22/bg21/b7fffff7bfffffbg17/bg12/affefffffff7g18/6g11/affeeg10/eg20/6fffeg34/ef",
  "bfffeg11/effffff7g10/eg11/ag30/7ffffafbg260/ebffffffffafaaebafafffffeffffffeefffffefff",
  "ffffeg11/effeg10/eg24/aebg18/"]

/-- Packed bitset 15 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask15 : Nat := sunMask% [
  "ffaffbffffffffefffffeeg12/7ffeff7ff7ff77ffff77fffffffaeffbfefe77fbg17/bfff7f7ff7bffaf7",
  "3g12/bebg16/abg13/ef7fff6ff7ff7g43/3bffefbfbfffafbf6g133/bffffbg11/bebfffbfbfff7ffffff",
  "feg10/7g11/bffffbfffffffeg21/7g72/77ff7g17/77fbfbg14/7ffff7ffffffbfff7g15/effbg31/efff",
  "ff7fff7g15/bfbfffffffeeffbg42/bebg22/bg10/6ffffff7effff7g11/bbffffeag29/bfffafag27/aff",
  "feg23/eg20/affebfefffbfffffbg13/bffefbffffbg20/bffbffffffffafffffbg23/eg23/bffffaeg17/",
  "efefffffffffag137/bfffffffffeffaffffbg12/efffeg10/7g11/eaabffffbbg22/eefff7bbg20/bg11/",
  "afag19/7feg23/bfbfffffbg23/efff3fbf7fafff7g145/bg48/bbfffffbffffffbg20/bffbg60/7g49/7f",
  "fff7g57/eg18/77g13/eff7g24/7ffff7ffffeg16/efffffffffbffffbffaeg11/e7f6g11/7fff77ffffff",
  "effbfbfffff3fffbfbg28/73g137/bg11/bfffefbfffaffffff7g11/ef7ffff7ffffffeffffffffafbg21/",
  "bffffff7g24/bg12/effeg26/7ffff7ffffffafffeg10/eg60/ebfbfffbg10/efffff6g12/7fffffffbfff",
  "fffffeg20/bffeff7fffbg270/afbefbefbffffffefffffeefefffeg19/affffbg32/bffbg18/"]

/-- Packed bitset 16 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask16 : Nat := sunMask% [
  "g17/7g22/77ffff77ffbff7g16/7fffff77g26/bf77g32/bg15/7fff7g49/7fffffffbfffffff7g133/bg1",
  "6/7g11/7g18/7g11/bg34/7ffffffbg68/bg23/bg14/bffbffffffffbg32/bg13/7g17/7g15/bg56/bg35/",
  "7g25/bg35/bfffbfbg78/bg11/bg20/bffbg272/7ffbg32/7g14/bfffffbg26/7ffbg20/bg11/3fbg19/7f",
  "7fff7g19/bfbg13/7g19/3fbf7fbfff7g145/bg35/bfbbg10/bg12/bg20/bffbg49/7g10/77g53/7g156/7",
  "fff77ffbg13/7f7ffff7ffffff7ffbf7fffffffffbg42/77g144/7fff77fffffffffbffffff7g13/7ffff7",
  "g15/bg23/bff7fff7g31/bg35/3ffff7ffffffbg16/7g18/7g39/77g22/77g11/7g23/7g28/7g162/7g11/",
  "7fffff7g29/7g17/7g36/bfbg14/7ffff7f7fff77ffff773g11/bg15/77g20/bf7g19/"]

/-- Packed bitset 17 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask17 : Nat := sunMask% [
  "ffdfdg12/7ffbg17/5f77ff5ff7ff3df7fffffffffbfffffd7g22/bg10/3fdg17/ddffffffff3fffffbffd",
  "g12/7fff5dffffddff7g25/ddg12/7f7fff7fbfffff7fddg132/bg28/7g11/77g17/bg34/7ffffffbg17/9",
  "g13/bbg29/dffdff9ffffffff9fdg11/dbg14/bffbffbfffff9fffdg17/bg10/bg13/7g16/77g15/bbffff",
  "fffff7b3g15/7g11/3g15/bg25/5f7fffffff5fdf7f7f7f7g13/9f9g35/9fffbf3g41/7fd7g14/7ff5ffff",
  "f7fffffffffbbg11/9g15/7fbffffbfdffffdg13/9fdffdffffff7f7f77ffbg15/7fdd75ffddfddffdffff",
  "ffffbfbfbfffffffffdbbdg14/7f7fffffff9ffff7g132/9g11/7f7bffffdfffffdg11/7fff5ffdff9f5ff",
  "fffffff9fd9fffffbfffffbg20/3fd9ffbf5g15/9fdfbfffffff3f3f3fffdffdg12/5f7f7dffffffdf5fff",
  "ffffff9f9g11/5f3dg16/bf3f9f7f9ffffdg146/7bbg27/7fffff3bg10/bfffffff3fff7bbg15/7b3fffbb",
  "7g48/7ffffffffdfd5ffdffdg47/7ffddfdg38/ddg29/dg22/7g24/dfdffdg17/dfddffffff7fff37ffddf",
  "dg12/7f7df57f5f55fff9f7fffffffff9bg42/5g12/9fdf9dffffff3fff37g10/9dffffff7f5fff5f5f5dg",
  "22/5fff5f15g20/dbbdffdfd5g14/dffdffffff7fbff7fffdfdff59f5ffffff5f5ffdffdffdfffdf7fffff",
  "fffddfffff9g22/7bf77f99fdfffffdg17/dffffffff7ff7ffddffffddfdg18/dffdf7ffffffffddg10/5f",
  "f7g18/7fffffdf5g281/7df5ffffffff5df5ffddd7fffdf7fffffffffdffffffdffffff5g16/77ffdf7dg1",
  "8/dg14/bfffffdffffff57ffffff5fff577fff779g11/9ffdbg10/b77g12/7fffb7ffff3fbffff7g12/"]

/-- Packed bitset 18 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask18 : Nat := sunMask% [
  "ffdfdg15/bg19/7fffffffffbdf7fffffffffbffffff7g35/dg27/bfffffbg19/7g49/7fffffffbg170/7g",
  "65/7g24/bg44/dffdff9ffffffffbfdg11/dbg14/bfffffbfffffffffdg133/bg25/dfffffffff7fff7f7f",
  "ff7g13/bf9g35/bfffbfbg62/dg15/bg12/9g17/bg11/dg268/bg29/dg29/bg44/9fdfbg11/3g19/7fff7f",
  "ffffffdfdfffffffff9f9g11/df3g17/bf3fbf7fbffffdg148/bg33/bg11/bfffffff7ffffbbg17/3fffbf",
  "7g48/7g17/dg47/7g146/dfddg10/3g19/7g10/dfff9g68/9fdffdg10/3g11/9dffffff7fffff5fff5dg26",
  "/df1dg21/bbfffdfd5g14/dffdg30/7g10/dfffdg43/7g11/dg17/dg15/dffffdffdg23/7ffffffffdg11/",
  "dg21/7fffffffdg282/dfdg15/df7fffdf7g23/dg17/7g39/bg12/dg19/dg11/dg33/bfffffbg19/"]

/-- Packed bitset 19 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask19 : Nat := sunMask% [
  "ffdfdg12/7ffbg19/7fffffffffbdf7fffffffffbffffff7g22/bg12/dg33/bg19/7g49/7fffffffbg141/",
  "bg59/bg104/dfffff9g22/dbg17/bg12/dg17/bg24/7g16/77g15/bg11/b3g27/bg15/bg25/df7fffffff7",
  "fff7f7fff7g15/bg35/bfffbfbg78/bg30/bg25/9fdffdffffff7fff7fffbg15/7fff7ffffdfdfffdfffff",
  "fffbfbg11/dbfdg16/7fffffffbg137/dg14/bffffdfffffdg15/dffdffffdg24/bg23/bffffdg15/9fdff",
  "fffffff3g10/dg12/7g13/dfffffffffbfbg11/dffdg18/3fbfffbg187/bg11/bfffffff7ffffbbg16/bbf",
  "ffbb7g48/7g17/dg47/7g146/dffdffffff7fff77ffddfdg12/7fffff7fff75fffbf7fffffffffbg43/5g1",
  "2/9fdffdffffff3fff77g18/7fffff5fff5dg26/df15g21/bbfffdfd5g14/dffdg11/7fffdfdg23/dfffdf",
  "7g39/bf77fbbfffffffdg17/dg15/dffffddfdg23/7g20/dff7g18/7fffffffdg282/df5g15/df7fffdf7g",
  "23/5g17/7g24/dg14/bg12/57g10/7f7ffff7g52/3ffffff7g12/"]

/-- Packed bitset 20 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask20 : Nat := sunMask% [
  "ffdfdg12/7g20/5f77ff5ff7ff3df7g15/d7g33/3fdg17/ddg14/bg19/5dffffffff7g25/ddg12/7f7fff7",
  "fbfffff7fdg162/7g12/7g17/bg34/7ffffffbg17/9g13/bbg29/dffdff9g22/dbg14/bffbffffffff9fff",
  "dg28/bg13/7g17/7g15/bg10/7g17/7g27/bg35/5fdf7f7f7f7g15/bg35/bfffbf3g43/d7g14/7ff5g15/b",
  "bg11/9g17/bffffbffffffdg253/9g11/7ffbg26/5ffdff9g71/9fdfbfffffff3fbf7fffdg15/5f7f7ffff",
  "fffdf5fffffffffbfbg11/5f3g19/3fbf7f9g181/7fffff3bg10/bfffffff3fff7bbg15/7fbffffb7g48/7",
  "g65/7g146/dffdg10/77ffddg14/7f7ff5ffdffdfffbf7fffffffffbbg42/5g134/dffdffffff7fbff7fff",
  "dfdfff9f5ffffffff7fffffdffdfffdf7g15/9g23/bg13/dg17/dg23/dg18/dg25/dg27/dfdg282/df5fff",
  "fffff5ff5fffdf7fffdf7g23/dg17/7g24/dg20/dffffff57ffffff5fff577fff779g11/bfffbg11/7g23/",
  "3fbffff7g12/"]

/-- Packed bitset 21 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask21 : Nat := sunMask% [
  "ffdfdg12/7ffbg17/7f7fffffffff3df7fffffffffbffffff7g33/3fdg17/dg15/bg19/7fffffffff7g25/",
  "dg13/7fffff7fbfffff7fdg162/7g30/bg34/7ffffffbg17/9g44/dffdff9ffffffff9g13/dg15/bffbfff",
  "fffffdfffdg17/bg10/bg13/7g33/bg28/7g27/bg35/7fff7g21/9g35/9fffbf3g43/d7g17/dfffff7ffff",
  "fffffbg28/7fbffffffdffffdg268/bg29/dg17/dg56/9fdfbfffffff3fff3fffdg15/7f7f7fffffffdf5f",
  "ffffffff9f9g11/5f3g19/3f9f7f9g152/bbg33/3bg10/bfffffff7fff7fbg15/7fbffffb7g48/7g65/7g9",
  "8/7g47/dfddg10/37g18/7f7ffffffffdfffbg11/9g43/5g12/9fdfbdffffff3fff37g18/7f7fffdfffddg",
  "26/5f1dg20/dbbdffdfd5g14/dffdffffff7fbff7fffffdfffbf5ffffff7f7ffffffffdfffff7ffffffffd",
  "g29/7bf7ffdffdfffffdg399/df5ffffffff7ff7fffddffffdf7fffffffffdffffffdffffffdg17/7g52/d",
  "g19/dg11/dg33/bfffffbg19/"]

/-- Packed bitset 22 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask22 : Nat := sunMask% [
  "32ea7a32ae6a66ee6e2faafabbfbfbe6ff6b26aa7a22aa6a66eeeeaabaeaa2aafb22ba6bbaaaeaffffff23",
  "ff6a2aaa7a22af6b26aa6affffffbbbbff23fe73fffe63ffffff22faf3abfafba6fa632efa6f26fa63eefe",
  "ff2afa67a2fa6322fa63fefeef66fef722fa6bfafa63a2fa67aefaebfffffff3fb7f66ee7f66ee6666ee6e",
  "66eef6efeff6f6fe6666fe6e66ee66fffee66efe76eeee666fee66fefeee66fe67e6ee6feeeef777ff7fff",
  "ee66ffffff77ff7723ef7af2af6a26af6a22fffa2beffaf6ff6ff6af7aa2af6ae6ffee2aff7ab3ff7b2faf",
  "6abaafea2aff6f6faf6a2aaf6a6eef6f26af6affffffb3bf7bffffff23ae72ffffffafaafaffffffa7ba62",
  "27aafa23aa6267efe62bba62e7ef6f23ea62bbaafb23fe6723aa7a2fab72a3af6267ff7fffffff33fb7bff",
  "ffffaeafea26af6326abf3ffffffa6bb6226abea26ab6266efe66fbbefafabea2eaf6affffff66ff63ffff",
  "ffeeefee26ab6226afe2ffffff37fb7722ee7f26ae6f26be6f32aeff2bfeffb7bf7f26fe6f23ae6f66eeef",
  "3bbf7fe3ae6f22af6fffffff22feef2abe6fffffffbaaeef26ae6fffffff33bf7faafafaaafeeaaffaeaff",
  "ffffabfafaaefafaeefaeaaafeeafefeeebbfbfbeafaeaaafafabefaeabbfffbaefaeabaffeaaafaeafefe",
  "eefffffffbfbfb73fb7b62ee626faa6273bbff6feaf2e6ba626eaa6a62ae62eeeeee6effe6efba6673bb73",
  "faaaea62fe6376fefe6aaa62ffffff66aa76fffffff3bb7366ee767fff7767ee66ffffffefeff6efff66e6",
  "eefe66ee66feeeee6efe76e7eff666eef6feeeee66fee7f6effe6efee666eee666ee66ffffff77ff776fea",
  "73f2ae6a66aa6266aaff6bfef2e6ba6a66be6affffff66eeef6afa62ffffff62ae72fbfbfb6bfe63efbaea",
  "6eae6262aa626eaa6ffffffffbbbfbafeffe32af6e66ef6e22affe3bffffa6bf6e26af6e33ff7f66efee3f",
  "bf7fa6affe22af6fbbbfff6fff6faaafeefaaf6e33bf7f26ff6fffffff33bfff2aef726fef6eaeaaea22aa",
  "f2g12/2faa6a22ae6267eee6aebfeaa3aa6222aff2bbbbfb33ff73ffffff6eee6622aa6a26fa62ffffff33",
  "bb73eeeefeaaaeeaaeaeeaaaaafaffeafag18/eeeeeefafaeaabaafaafaafabaaaefebffebaaaaebaaaaea",
  "bbbbfbaeaaeeffffffbbbffbbaeafbffffff3eaf6f3aabf33bebf3bffa6bffff7f3aaa63feeee73aba63ba",
  "aa63baaaefbaaaeb3bff673aaa6b3aebf3ffffff3eaa6g13/37fb7326af6fa6ab6236abf22feff6a6bbf22",
  "6ab6affffff6fefe6aebbeae6abf226ab6fbefbea26ff6327ab6a2eab6226ab6326af62ffffffb7bff32fe",
  "af22faef22faa622faaf2ffffffbffa622faa6a2faa676feee72fbb62affa6a2faa62bfafea2ffe6f2faa6",
  "affffff2faae2ffbb73g13/2ea72f6fe66f7bb73faaafag13/7bb7bffaa6ff7eef6fabe6af3ff6ff6ee66f",
  "aaaeaf2fe63f2aa6affaaf2f2aa62f6aa62fffffff3ff7322fe73f2ae6f26aa6a22aaf22beaffbfbbfba6a",
  "a6aaaaafa77fff72aba62afab62aeaafabfbaeaf2fe6322ba6a2aaa6fffaf6226aa62ffffff33bb73fffa7",
  "33fff633fff733ffaf33ffaf3g12/3ffae37ffff73ffb73bffa633ffa63fffaeb3ffe633ffa6b3ffa637ff",
  "a673ffa6fffffff3ffb73f2ea7ff2ae6fffae6ff2aafffbeefff6feeff6ee7ff2aaeff6ffeffffa6ff2aae",
  "ff2aa6ffafaeffafeeff2aa6ffafa6ff2aa7g14/3bb7f2afeff6afe6f2efe6f2afeff2ffeffeefeef3fff7",
  "f2afe6f7efeff6efe6fffffff2efe6fbafeef2efe6f6afe6f2afe6f6afe6faefeefffffff3bff7g121/afe",
  "afaafaeeaafaaeaafaaffafeafeaffaeaafaaeabfbbfbefeeefafbaeeaffaeaffffffbfaaeaaffefbfffff",
  "fefeeeefffaeag12/bfbbfb"]

/-- Packed bitset 23 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask23 : Nat := sunMask% [
  "32ea7a32ae6a66ee6e2faafabbfbfba6ff6b26aa7a22aa6a66eeeeaabaeaa2aafb22ba6bbaaaeaffffff23",
  "ff6a2aaa7a22af6b26aa6affffffbbbbff23fa73fffe63ffffff22faf3abfafba6fa6326fa6b22fa63eefe",
  "ff2afa63a2fa6322fa63fefeef66fef722fa6bfafa6322fa63aefaebfffffff3fb7f66ee7f66ee6666ee66",
  "66eef66feff6f6fe6666fe6e66ee66fffee66efe76e6ee666fee66fefeee66fe6766ee6f6eeef777ff777f",
  "ee66ffffff77ff7723ef7af2af6a26af6a22fffa2beffaf6ff6ff6af7a22af6a66ffee2aff7ab3ff7b2faf",
  "6abaafea22ff6f2faf6a2aaf6a66ef6f26af6affffff33bf7bffffff23ae72ffffffabaafaffffffa7ba62",
  "27aafa23aa6267efe62bba62e7ef6f23aa62bbaafb23fe6323aa7a2bab7223af6267ff7fffffff33fb73ff",
  "ffffaeafea26ab6326abf3ffffffa6bb6226ab6a26ab6266efe62fbb6fafabea26af62ffffff26ff63ffff",
  "ffeeefee26ab6226ab62ffffff37bb7322ee7f22ae6f26be6f32aeff2bfeffb7bf7f26fe6f23ae6f66eeef",
  "3bbf7fa3ae6f22af6fffffff22fe6f22be6fffffffbaaeef26ae6fffffff33bf7faafafaaafeeaaffaeaff",
  "ffffabfafaaefafaaefaeaaafaeafefeeebbfbfbaafaeaaafafabafaeabbfffbaafaeabaffeaaafaeafefe",
  "eefffffffbfbfb73fb7362ae626faa6273bbff6feaf2e6ba6266aa6a62aa62eeeeee6eff66efba6273bb73",
  "faaaea62fe6376fefe6aaa62ffffff66aa72fffffff3bb7366ee7677ff7767ee66ffffff6feff6efff6666",
  "eefe66ee66feeeee6efe76e7eff666eef6feeeee66fe67f6effe6efe6666ee6666ee66ffffff77ff776fea",
  "73f2ae6266aa6262aaff6bfaf2e6ba6266ba6affffff66eeef6afa62ffffff62aa72fbfbfb63fe63efbaea",
  "6aaa6262aa6266aa6ffffffffbbbfbafeffe32af6e66ef6e22affe3bffffa6bf6e26af6e33ff7f66efee3b",
  "bf7fa2affe22af6fbbbfff6fff6faaafeefaaf6e33bf7f26ff6fffffff33bf7f22ef726fef66aeaaea22aa",
  "f2g12/2faa6a22aa6267eee6aabfeaa3aa6222aff2bbbbfb33ff73ffffff6eee6622aa6226fa62ffffff33",
  "bb73eeeefeaaaeeaaeaaeaaaaafaffeafag18/eeeeeefafaeaabaafaafaafabaaaefabffebaaaaebaaaaea",
  "bbbbfbaeaaeaffffffbbbbfbbaeafbffffff3eaf6f3aabf33bebf3bffa63ffff7f3aaa637eeee73aba63ba",
  "aa63baaaefbaaaeb3bff633aaa6b3aabf3ffffff3eaa6g13/37fb7326af6f26ab6236abf22feff2a6bbf22",
  "6ab6affffff6fefe6aebbeaa6abf226ab6fbefbea26ff6327ab6a2eab6226ab6326ab62ffffff37bff32fe",
  "af22faef22faa622faaf2ffffffbffa622faa6a2faa636feee72fbb62affa622faa62bfafea2ffe6f2faa6",
  "affffff2faa62ffbb73g13/2ea72f6fe66f7bb73faaafag13/7bb7bffaa6ff7eef6faba62f3ff6ff6ee66f",
  "aaaeaf2fe63f2aa6affaaf2f2aa62f6aa62fffffff3bb7322fa73f2ae6f26aa6222aaf22beaffbfbbfb26a",
  "a6aaaaafa77fff72aba62afab62aaaafabfbaeaf2fe6322ba6a2aaa6fffaf6226aa62ffffff33bb73fffa7",
  "33fff633fff733ffaf33ffaf3g12/3ffa637ffff73ffb73bffa633ffa63fffaeb3ffe633ffa6b3ffa633ff",
  "a633ffa6fffffff3ffb73f2ea7ff2ae6fffaa6ff2aafffbeafff6fe6ff6ee7ff2aa6ff6ffefffba6ff2aa6",
  "ff2aa6ffafaeffafeeff2aa6ffafa6ff2aa7g14/3bb7f2afe7f2afe6f2efe6f2afeff2bfeffaefe6f3fff7",
  "f2afe6f7efeff6efe6fffffff2afe6fbafeef2afe6f2afe6f2afe6f2afe6faefeefffffff3bff7g121/afe",
  "afaafaeeaafaaeaafaaffafeafaafbaeaafaaeabfbbfbefeeefafbaeaaffaeaffffffbfaaeaaffefbfffff",
  "fefeeeefffaeag12/bfbbfb"]

/-- Packed bitset 24 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask24 : Nat := sunMask% [
  "g11/effffffafbffabfffffeffffbffbffffffffeg12/affffbbffffbg18/bffffaaffffbg18/affff7g12",
  "/3ffffbffffffafffff3fff6f7fff7g17/ebg10/eg11/6fffff63afffeffffffbg14/eeff7ffff7ffeeff6",
  "ffffeg10/e67fffee7feee6g14/eeeeg20/efefffeff7g42/7g15/7g31/7fff7g17/7g65/7fffbffbg28/7",
  "3g14/bfffffbf77ffff73g28/efffaf6fffbg13/7fffefffffeg23/af6g21/efefffff6fffbg15/affeg10",
  "/bf6fffffffafffffbfff7f3fff6f3fee6g15/bfff3faf6g15/bf6fffffffffaeffffbg15/bffefaafffff",
  "affeebffffffafffffaffffaffffeebffeeag15/efbfffffffffefag10/efffffeg150/77fffff7fff77g1",
  "1/7ffff7g31/7g23/7ffff77ffff7g20/eff3ffaffe6ffef3efeeff6ffff6ffffff7g11/6feeg16/aff2g1",
  "8/7fbff26faef3ffbg15/affffeffaffe6fefffffffffbfffffafffffbfffff3fffffeg11/afaffe3g19/a",
  "fffffaffe3fbg21/effff66fefffafaefb2faefag12/3ffffb7ffefeg12/efbefag11/bg14/eff6g11/3g1",
  "34/eeffffffff7fffefffffff7ffff7fffeffffff7fffffffffeeefffffffffefefffffffffeeg14/7feff",
  "7g34/efffff77fffffefffff6fffff6g16/eg17/7ffffffeg10/6g11/67g18/efeffb2ffff3ffffffffaef",
  "bffffffbffe6f3faf6f3fff776feeefffffffaffefb3faf63ffefefffffffffefefffffffffeef3ffbff3g",
  "137/bg17/bg11/bg11/b7g22/bfffffbg12/7g16/bg17/3fffff33fff733ffefffffff7g15/ee37g11/bff",
  "eff7ffe67fffeebg18/7fff67g27/efffffe7ffffeg11/effffff7ffffeg17/effffff7g23/7ffffeg260/",
  "afeeffaffeeaafafebafafffeffffeaffeebffafeafffffbeffeefffffffeffeeeffffffffefeg22/eeag1",
  "8/"]

/-- Packed bitset 25 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask25 : Nat := sunMask% [
  "g11/effffffafbg17/bg21/ag10/bg18/bfffffaffffbg23/7g24/afffff3fff6f7fff7g48/7afffefffff",
  "fbg293/bg44/bfffffff7fffff73g32/ef6fffbg17/eg29/af6g21/efefffffefffbg18/eg26/bfffff3ff",
  "f6f3fff6g21/ef6g17/7fffffffffaeffffbg18/efefffffffffeeg13/effffeffffeeffffeeg46/eg151/",
  "7fffff7g77/7fffff7g25/effbffaffeeffeffefeffffffffeg65/aefaefbg23/effffff6feg15/afffffb",
  "fffffbfffffeg11/affffeg26/effebfbg26/6ffffffefeeff2feg15/3ffffb7ffffeg12/effefeg11/bg1",
  "4/eff6g11/3g144/7g16/7g10/7g49/7ffff7g40/7g71/7g33/effbfffffbffffffffaeffffffffbffeffb",
  "fbfffbfffffeffeffffffffaffefffffffbg29/bg143/bg41/bg23/bg18/7g16/bg23/7ffffff7ffefffff",
  "ff7g33/eg32/7fff67g27/efffffe7ffffeg11/eg29/effffff7g23/7ffffeg262/eg11/efefefefffffff",
  "feeffeffffffefffffffeffeffffffffeffeeeg33/eeeg18/"]

/-- Packed bitset 26 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask26 : Nat := sunMask% [
  "g18/bfbfffbg13/bg21/bg29/bfffffbg59/bg85/eg12/eg18/e6ffffeefffee6g15/eeeg26/eff7g42/7g",
  "15/7g126/bg52/7fffff7bg32/efeg17/7fffeg29/af6g21/efefffff6g144/efffffffffeeg18/effffee",
  "g46/eg157/7g22/7ffff7g31/7g23/7ffff7g26/eff3ffeffeg12/7ffff6ffffff7g11/7ffeg38/7ffff27",
  "feef3g23/effafffffeg27/7g22/e7g19/afffffaffeffbg26/6ffffffffefff3g17/3ffffb7ffffeg15/e",
  "feg26/eg171/7ffff7g10/7g49/7ffff7g53/efffff7g52/eg12/7g20/effbbg14/effffffffbffeffbfbf",
  "ffbffffffffeffffffffbffefffffffbg14/eg14/bg143/bg41/bg23/bfffffbg12/7g34/bg12/7ffeffff",
  "fff7g16/e37g11/bffeg13/bg18/7fff67g27/efffffefffffeg11/eg11/eg17/effffff7g23/7ffffeg26",
  "2/effffffeg23/eefffffeg10/eeg46/eeg19/"]

/-- Packed bitset 27 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask27 : Nat := sunMask% [
  "g20/bffabg13/bffffffffeg12/bffffbfffffbg18/bg29/bg17/bg17/3fff7f7fff7g41/7fffff7g27/ee",
  "ff7ffff7fffefffffffeg10/efffffee7fefe6g15/eeg27/eff7g58/7g31/7g123/7bg22/7fffff7bg28/e",
  "fffefeg17/7fffefffffeg47/efefffff6fffbg140/abffffffffeefffffffbg15/eeg21/efbg11/bg16/e",
  "g267/eff3ffaffeg12/7ffff6ffffff7g11/7feeg16/bff3g23/27faff3ffbg23/afffffeg27/7g23/7g19",
  "/bfffffefffffbg26/6ffffffffefffbfbffag12/3ffffb7ffffeg15/efag11/bg14/eff6g11/3g134/eeg",
  "20/7ffffffffeffffff7g23/eg25/7feff7g34/eg12/efffffeg22/eg17/7g17/6g12/7g20/efffbg14/eg",
  "11/e6f3fbfff7ffff77ffeefffffffbffefb7faf73g26/effbfffff7g137/bg65/bfffffbg12/7g34/bg12",
  "/bffefffffff7g17/77g11/bffeg13/bg18/7fff67g27/efffffefffffeg11/effffff7g22/effffff7g23",
  "/7ffffeg269/efaffffffffbffffffffefffeefffbfebfffffffffeeg46/eeag18/"]

/-- Packed bitset 28 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask28 : Nat := sunMask% [
  "g20/bg17/bg32/bg23/afffffbg54/3fff6f7fff7g41/7fffffffafffeg157/7g135/7fffbffbg52/7ffff",
  "f73g32/afefffbg13/7fffeg29/af6g21/efefffff6fffbg18/eg30/7f3fff6f7fff6g21/af6g17/7fffff",
  "ffffaeffffbg18/efaaffffffffeebg22/eeg21/eg11/efbg16/eg267/eff3ffaffefffffbg11/6ffffff7",
  "g14/eg38/7ffff26faef7ffbg20/effaffeefeg21/bg11/eg11/afaffeg26/effe3fbg26/6efefffafaefb",
  "2faeg14/3ffffb7ffffeg12/efbefeg11/bg14/effeg11/3g161/7g10/7g49/7ffff7g53/6g40/7ffffffe",
  "g10/7g12/7g20/efff3ffff7ffffffffaeg11/e7f3fbfff7fff77effeffffffffaffefffffff3ffeg26/bf",
  "ffff7g137/bg65/bg18/7g16/bg17/bfffff3ffffff3ffefffffff7g30/bffeg11/eg20/7fff67g27/efff",
  "ffefffffeg11/effffff7g22/effffff7g23/7ffffeg262/efffbffffbafaffbafaffffffffefffeefffaf",
  "eaffffffeg50/eeag18/"]

/-- Packed bitset 29 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask29 : Nat := sunMask% [
  "g14/efffffbbffbg13/afffffeg15/bfffffffbffffffbg22/eg15/bffbg128/7feee6fffeg18/effffeee",
  "7fffe6g11/6fffee6ffeee6fffffe7ffeg48/6effefeffffffebfffffffffefffefffbfff6affffeffffff",
  "fbfff7f7fff6effefeaffffff7ffffeffffff7feg17/bffbffffffffaffbg20/bfffffaffag10/eg11/eff",
  "fef6effeffbg20/af6ag17/bg10/efffefefbg13/bfffffefef7fefff7fffeg13/7fff6fffffff7g17/3fb",
  "f6g154/eeg12/afffffbfffeeeg21/efbfffefafffafafffffffffbg11/bfbg15/bg128/7fff7g18/7ffff",
  "f7g23/7fffff77g11/7g49/ef6afffffffffbff7ffff2fffbg14/7fffeffffff7ffffff7fff73fffbff7ff",
  "ffffffaeeffffff7fef62g26/bg15/7fffffffbfff7fffff7g43/bg11/bg17/bg17/efefbfbffag12/3fff",
  "fb7fefeeg11/efffee2fffffffffbfb3g35/bfbbfbg134/efefffffff7ffff3fffaefffff7g11/eg15/aee",
  "fffffffbg51/6g12/e7ffff6fffff77fff7fffffff7g10/eg10/6fffffeg11/6effffff7ffff7g24/bffff",
  "efffffffffafefffffffffae33fbf7b3ffff77fffefffffffbffefaffaf63ffefef3ffeffffbbffffffff3",
  "fabfag41/eg35/eg29/eg11/7g27/e7ffffefffffeg11/bfbfffeffbffffb7g10/7bffff3fffefbfffafbf",
  "fffff7ffbg26/bffbg23/eg20/bfffe37g11/bffef3fffffffffaeb7fffff7ffeffffffff7ffe67g12/bff",
  "bfbfffffffffeeffffeeffffag11/efffffe7fffffefffffeg10/effffff6fffffeg10/a6g10/ag17/bg25",
  "0/befbffffffffbag11/aebffbfebg10/eg28/eg18/ebg17/b"]

/-- Packed bitset 30 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask30 : Nat := sunMask% [
  "g20/bfffbg13/bg21/bg53/bg133/eefefffeg18/efffffeeffffe6g15/ee6g15/eg166/affbg29/ag10/e",
  "g11/efffef6eg28/6g33/efffbg19/efffffeg25/6g25/bfff6g154/eg24/eeg29/eg174/7g22/7g35/77g",
  "11/7g49/effag12/7ffff6g18/7g29/7g17/7feff3g26/bg15/7g17/7g43/bg11/bg17/bg17/efffbfbg15",
  "/7ffffb7ffffeg17/6g12/3g35/bfbffbg144/7ffff7g10/7g103/7ffff6fffff7g52/efffffff7ffff7g2",
  "4/bg14/eg11/efbffbg21/bffeffffaffbffffffbffeffffbg294/eg24/e77g11/bffeg13/b7g17/7fff67",
  "g12/bffffbfffffffffefffffefffffeg11/eg29/effffff7g28/eg269/eg23/effffffeg40/eg18/eg19/"]

/-- Packed bitset 31 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask31 : Nat := sunMask% [
  "g20/bfffbg13/bg21/bg53/bg133/eefefffeg18/effffefefffff6g15/ee7fffff6fffffffffeg166/aff",
  "bg40/eg11/efffff7eg26/bg20/bg14/eg23/efffffefff7fffeg13/7fff7fffffff7g17/7g158/eg19/bf",
  "ffefeg23/bfffffafffffbg191/7g29/7fffff7g12/7g49/effag17/6g29/7g27/efeg11/7g26/bg15/7ff",
  "fffffbg53/bg11/bg17/bg17/efffffbffag18/7feg19/eag12/3g35/bfbffbg144/7g15/7g27/bfffffff",
  "ffbg64/e7ffff6fffff77fff7g48/effffff7ffff7g24/bg14/eg11/eefffbfffbg17/bffeffffbg17/bff",
  "fffffffbg158/eg23/eg44/7g56/eg26/7g11/bffefbg11/bffffff7ffeffffffff7ffff7g12/bffffbfff",
  "ffffffefffffefffffeg17/e7g11/eg10/effffff7g16/eg11/eg269/eg11/eg11/eg47/eg38/"]

/-- Packed bitset 32 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask32 : Nat := sunMask% [
  "g14/efffffbbffbg13/afffffeg15/bfffffffbg45/bffbg137/eg23/efe7ffff6g15/ee7fffef6ffffff7",
  "ffeg49/effefeg21/eg13/eg18/effeffag20/eg17/bffbffffffffaffbg20/bg19/eg11/efffff7effeg2",
  "3/bg20/bg48/7g29/7g17/7g158/eg13/afffffffffefeg23/bfffefefffafafffffffffbg11/bg268/eff",
  "afffffffffbfffffff2fffbg37/3g15/bfeffffffffeff6g26/bg15/7fffffffbg53/bg29/bg17/efefffb",
  "ffag20/eg19/eafffffffffbffbg35/bfbbfbg144/7ffffbg10/7g27/bfffffffffbg64/e7g11/7fff7fff",
  "ffff7g40/effffff7g29/bg14/eg11/bff3fbf7f7fffff7fffefffffffbffeffffbf7fffefffbffeffffbb",
  "g10/eg44/eg77/7g33/efffffeg17/effffffff7g11/bffffffffefffffaffffffff7ffbg53/eg26/7g11/",
  "bffeg11/afbffffff7g14/ef7g12/bffbfbg40/7g11/eg17/7g297/beg10/bag11/bg47/eg38/"]

/-- Packed bitset 33 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask33 : Nat := sunMask% [
  "g14/efffffbfffbg13/afffffeg15/bg53/bg133/eeeefffeg18/efffffee7fffe6g15/eefffeee6ffffff",
  "fffeg52/efeffffffeg14/eg13/eg17/eeg26/eg29/affbg20/bg19/eg11/efffef6eg26/bg20/bg10/eff",
  "fefeg15/bfffffefffffefff7fffeg25/7g17/7fff6g154/eg24/eeg21/efbfffefafffffbg290/effag17",
  "/2g41/3g17/effffffffeff6g26/bg15/7fffffffbfffffffff7g43/bg11/bg17/bg17/efffffbffag18/7",
  "feffeg15/efag11/b3g35/bfbffbg134/efefffffff7ffffffffeefffff7g11/eg16/eeg59/eg12/e7ffff",
  "eg18/7g21/7g17/6effffff7g29/bffffefffffffffefefffffffffeef3fbf7f7ffff7ffffefffffffbffe",
  "faffaf63ffffff3ffeffffbg11/eg44/eg65/eg11/7g28/7g37/7g16/bfffffbg12/7g56/eg26/7g11/bff",
  "eg13/b7fffff7g11/7fff67g12/bffffbfffffffffeeg10/eg11/effffff7fffffefffffeg10/effffff6g",
  "17/6g10/eg269/efbffffffffbeg11/eefffbfebg10/eg28/eg18/eg18/b"]

/-- Packed bitset 34 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask34 : Nat := sunMask% [
  "fbfbfafbefffffefefffabfabffffbffffffbfafffffeffeffffeeffffffbfeffbffbfeffbeffeg11/efba",
  "ffag18/bffbg122/76g12/eeefffffffffeff6f6fffff7ffee77efe6g13/eeeefffeee7fffffffffef7fff",
  "ffffefeff77g22/37ff7affff6affefeffefffa3ffffff6fffff7efffffff6ef6ffeeffffffbbfffb7fff6",
  "efbfffbbag10/7fbffb7eef7g13/bfbffbffffffffaffag19/7bbg16/efefffffffffefefffee6efbabfff",
  "3fefffbabfeffffffffbg18/bfbg10/efffffeffeg11/effffbfffefffff6f7fffeg11/eg13/7eg16/7eff",
  "6g145/bbfeeffffeg11/efafefaffffffeefffffffefffefffffffafeeafffafafffafabffffbfffbffbaf",
  "feabffbg17/bfbg245/3ffaffag17/2ffbg17/eg17/bff3g11/3ffbffeffaff2ffaff6g14/bg10/3afffff",
  "effffbafff7ffffff6bfffffffff7fffff76eg11/bfffffaffffbg11/aaffffaafff77bg17/bffffefff6f",
  "fffffffefeffaabfag18/77efe7g12/bbffeafffffffbbbfb33fff3fffffffeefe6g53/bg30/bbbffbffbf",
  "fbffbffffbfffbfbffffbbfffbbg17/bfbffbfefeg15/eefff7g15/7f7fff77fefef7g14/eefffefefffff",
  "ff77eefff7eeff7g24/7fff77bfff6fffffeffefffa3ffffffeffff3fff6affffff7fffe6fffffffefffff",
  "fff7fffffff3ffff3fffffeffffff3eg16/bffffbfffefebfaefefffffffffefefffffffffaff7fbf7b7ff",
  "ff7fffeefffffffbffefaffaf63ffafffbffeffffbbg10/afeeg19/efffag13/efffag29/eg25/efffbfef",
  "ffefffffffefffeg18/3ffe73f3fe7ffffefffefefefffffffffbffb7fffafffffe77fff7ffffffbffffaf",
  "ffafafffafeffffff7afbfffafbg23/bfbfffa7bg15/aff7ffef3g18/7g11/bffeeg10/afb7ffef7g15/a6",
  "7g12/bffffbf6ff7g15/afffffeg10/7ef7fffffeff6ffeffffffffaafffffaf6ffefffffafffff3affffe",
  "fffffeag17/bg246/affbfbefaffffffffbaffbffefefffaffbfbfeafffffffffeeg21/bbfffffefbg16/e",
  "eg12/bffbfb"]

/-- Packed bitset 35 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask35 : Nat := sunMask% [
  "g14/efffffabffbg13/afffffeg15/bfefffffbffffbeg39/bffbg136/eeg15/6ffffffffee7fffe6g13/e",
  "eeeffffeg11/ef7g50/efeffffffa3ffffff6ffffffefffffff6effffefffffffbfffff7fff7efbfffbg18",
  "/7eeg17/bffbffffffffag23/bg19/eg11/efffff7efbeffffbg18/bg20/bg10/efffffeg14/effffffffe",
  "fffffff7fffeg43/7eff6g145/bg22/efeffffffffeeg19/afffbfffffafffffabg17/bg22/bg248/affag",
  "17/2ffbg35/bff3g11/3fffffeffffffffaff6g14/bg11/afffffeg16/6g10/7ffffffeg12/bg10/bg12/a",
  "g11/bg17/bg17/efffffaffag18/7feg15/bbfffafffffffbfbff73fff3g176/efff7g15/7g28/eg13/7g4",
  "6/effffffffefffefffffffeg21/efffffffeffffffff7g12/7fffffefffffffeg28/bfeg12/eg11/aff7f",
  "bf7f7ffff7ffffefffffffbffefbffbf73ffefffbffeffffbbg10/efeg38/efffeg65/efffffffefffeg27",
  "/efffffefffffefefffffffffbfff7fffffffffe77g15/afffafbfffafeffffff7ffbg29/bg23/efffffff",
  "3g18/7g11/bffeg11/afb7ffff7g15/a67g12/bffffbg20/afffffeg10/7ef7fffffeff6ffeffffffffaaf",
  "ffffbf7ffefffffbg17/eag17/bg251/befbffffffffbag11/affffbfebg10/eg28/efbg16/eg18/b"]

/-- Packed bitset 36 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask36 : Nat := sunMask% [
  "fffffffbg13/bg14/bg23/bg53/bffbg137/eg25/e7ffff6g15/efffffef7fffffffffef7g47/ag11/abg3",
  "5/bg10/efffffbg41/bg11/bg59/efffffff3g39/bg48/7g29/7g17/7g158/eg13/afffbg31/bfffafefff",
  "afafffffffffbg11/bg271/ag17/2g41/3g11/3fffffeg11/6g161/ag37/bfffafffffffffbffbbfffbg22",
  "5/eg13/7g42/bg16/b7g11/3ffffbffffff7ffffeg24/7ffff3fffffeffffff3g17/bffffbffffffbg14/e",
  "g11/bff7fffff7g17/bffeg14/bffefffffbg55/eg103/bfffffffefffffeg14/bffffbffffff7g11/bfff",
  "fbfffafbfffaffffffff7g56/eg26/7g11/bffeg11/afbg21/af7g12/bg42/7g11/7g11/bg17/bg289/efb",
  "fffffffffag11/bfffffffbg39/efbg35/b"]

/-- Packed bitset 37 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask37 : Nat := sunMask% [
  "fbfbfag15/bfag12/bg16/effffffbffffbg11/eg11/eg24/bffbg122/76g27/6fffffff7fffeg19/efeff",
  "fffef7g11/7g12/7g23/bffffag13/efffag23/efefffeffffffbffffbfffffeffffffbag34/bffffbg71/",
  "efffffff7g39/bg36/bg41/7g17/7g172/eg31/afffafffffefffffag18/bg22/bg245/3g23/3g41/3g11/",
  "3g17/7g143/eg13/bg41/bfffafffffffffbffbbfffbg115/bg16/bg24/eg17/eg27/7fefff7g15/eg13/7",
  "g41/7g13/efffbg17/eg11/6fffffffeg21/3fffffeg29/bfffeffbg14/eg14/7g23/bffeg14/bffefffff",
  "bg33/efffag13/efffag29/eg29/bg17/eg18/bffff3fffffffffefffffefeg12/b7fffefffffef7fff7ff",
  "ffffbffffafffafbfffaffffffff7g38/bfbg15/efffffef3g30/bffeg13/bg21/af7g12/bffffff6g35/7",
  "g11/6g23/efffffag289/eg11/efffffeg13/eg39/efbg17/eg17/b"]

/-- Packed bitset 38 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask38 : Nat := sunMask% [
  "fbfbfag15/bfag12/bg23/bffffbg11/eg11/efbfffag18/bffbg122/7eg27/6fffffff7fffef7g17/efef",
  "ffffeg13/7fffffffffeff77g22/3ffffag17/a7g22/eg12/bbfffbfffffeffffffbag10/7ffffb7eg21/b",
  "g69/efefffbfffffefffffbg31/bg36/bg59/7g172/eg31/afffafffffefffffabffffbfffffffbfffabg2",
  "2/bg269/2g41/3g11/3g11/2fffffeg37/bg29/eg35/afffffbffff77g23/efffeg15/bfag41/effffffff",
  "fbfffbfffbg11/eg85/bg34/bg24/eg17/eg27/7g21/eg13/7ffffff7g34/7g13/efffbg17/eg11/efffff",
  "ffeg21/3fffffefffffffeg21/bfffeffbffeg11/eg14/7g10/7fffeffffffffbffefbg12/bffefffffbg3",
  "7/bg13/efffag29/eg29/bfefffeg11/eg18/bffef3fffffffffefffffefeg12/b7fffffffffef7g10/bff",
  "ffafffafafffaffffffff7bfffffbfbg23/bfbfffbfbg15/afffffef3g30/bffeg13/bg21/ag14/bg42/7g",
  "11/7g11/bg17/bfffff3g277/effbffeg11/efffffeffffffffbffffefffffffffeg29/efbg17/eg12/bff",
  "ffb"]

/-- Packed bitset 39 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask39 : Nat := sunMask% [
  "f6eafaf6ee7fffeffeffaafafbfbfbf7ff7fffbffef7effefffefefffffffaeefbffbe7bfaaffag10/7ffa",
  "ebfaf6ff7bf6af7bfffffffbbbff27g16/22g11/6fb6f3fff6f77ff7g14/affeg20/6ff6ffaffefa6fb6fa",
  "ffbeffffffff3fb7f66efff66ee66ffeeee66fffeeffff6f6fe6f67ff7e77ef66g12/eeeeef7feeeg19/ee",
  "eeff77ff7g19/27effaffffffffafea2ffffa3bfffbf6ffeffffffff7ffeeefffefffffffbbfffb3fafeaf",
  "eeffeg12/6aefea6eefeff6affafffffffbbg10/3af7g22/b6g13/67ffe6ffffffefefef7fee66fbeaffff",
  "ffffabfbff7ffff7a7ff6aefff7fffffff33fb7bffffffbeafebbfafeb37abf3fffffff6bb6fbfbfeb77ef",
  "677fefe7ffffffbffffbg25/eefef76ff6fb7bff3ffffff77ff772eff7fbeaf6fffbfefffffffabffffffb",
  "f7f2fff6f7fef6ffeefefffffffebbfff3faf6g13/2aff6ffffffffeafefaeaf6fffffff3fff7ffffbfbaa",
  "feebaffeeeffffffabfafefefaffefffeaffffeeg13/afeeabffffafffafaffffffaefbeffaffefaefafaf",
  "ffeeefffffffbfbfbfffbfbebeeeaefaafeffbbffefeafbfebaffefffeaffefeeg12/effeeeffbffffaaaf",
  "ffffffffeffffeaeaeaffffffeeaffeg132/6feff3f2affeeffffaf7ffff6bfff2f6bfff67bfffffffff66",
  "eg15/7fbff3fbfffbffffffeffffffeeff266affeefag10/bbffbaffffe32af6eefeffe77ffffbbfffff6f",
  "f6fafbffeffffffeeefeeffffffbfbfff3fbf6ffbbfffffffffaafffffaefee37bf7fa6ff7fffffff37bff",
  "f7eeff6efeffeafaafa2faaf2g12/3fbffb77eff6e7eff6ffffffabaefa7faff2fbfbfbg12/6eeef626aff",
  "aa6fbf2ffffff3fbbf3g12/bfbffbbbbbfbfffbfbg31/bbffbffbffbffbbffffffffbbfbffbbfbfbbffbg1",
  "4/bbbffbffeeg14/7feff77ffffffffeefffff7f7fff77g14/eeefffeeefffeeg14/7feff7ffffffffee6g",
  "14/7ff77f6ef6ffffffffeeffeffeffef6g20/e6fffffffeefffffef7ffffffeg10/6fffefe6f6ef6ff6ef",
  "f6fffffff7fff76feeff3faef7bffbfbfffaf7fffffffffa6f7fbffb7fff776feee7ffffffaffefb3fef73",
  "ffaffbfffffffffb6fffffffffeaebffbb73g15/bfbg11/bfeeafag25/7eef6g14/ee66fffbfbfffffff6f",
  "b6fffeefff6ea6afeeaeafffffff7ff736ffe73fffefffffafafffafa7ffafffffbfffffffbfffffe7ffff",
  "7ffffffeffffefffafafffafaffffff6ffb6f6ffbefffff6ag15/bfbfffb73bfffebffffff3ffaf3fffbf3",
  "g18/7ffff7ffffffbffeeg10/efbffffff3fff7fffffff7ffa6g13/3fff73f6ee7ff2be6ffffeeff2aefff",
  "feefff6feeff7ff7fffffeff6ffeffffffffaaeffffae6ffeg11/affeffaffeff6aeg15/7ff7g243/eaffa",
  "faeeaafaafaafaaffefeefefffaefafbfeaffffffefeeeg21/ag24/aeag12/bfbffb"]

/-- Packed bitset 40 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask40 : Nat := sunMask% [
  "ffeg11/efffffaffafffbg13/effeg17/effbfffffbg21/bfafffffbffeg15/ag17/ag15/6f7fff6fffff7",
  "g41/6fffffefafffeg25/7ffff7ffeeffeffffeg10/ef6ffffeffefe6g14/eeeg27/eg27/bffffbfffffff",
  "fbfffbffffbg36/bffffbffbffbg23/bg32/bg25/7g13/7g21/77fffbg11/bff7ffff7bfff7bg26/afefff",
  "afefffbg13/6g11/6g53/6fffbg15/afffffffaf6fffbfeg17/7f6fff6fffef6g15/bfffffaf6g17/6ffff",
  "fffffafffffag18/bfbaffeebaffeeg10/bg12/eeg21/efafffffffffafafffffffffbefffffefaffafag2",
  "60/efffffaffeeffffbg11/6ffffff7g11/7g19/bff3g20/eff26fafffffag15/affffebfaffeefeg21/ef",
  "fffeffffffeg11/bfbg29/effe3fbg26/eefefffafaafbafaefag36/effefefffffffffbfbg14/effeffff",
  "fffffbf2g26/bffbg44/bffbffbffffffbg11/bffbffbfbbffbg22/eeg16/eg19/7fffff7g15/eeg10/eeg",
  "14/7ffff7g34/6g18/eg40/7ffffffeg10/7g11/6ffffff6g12/efeeff3faff7fffffffffeg11/e6f7ffff",
  "fffff776ffeffffffffaffefbfffff3ffeg12/beg16/bf3g137/bg17/bfffbg20/7g22/bfffbfbffffffff",
  "fbff7ffbffffff7bg23/bg12/bffefffffff7g18/7g11/bffeg11/eg20/7ffe6g21/effffffe6ffffeefff",
  "aeffffeffffffeffffff7fffffeg15/aeffffffeg17/efffffefffaeg262/ebffbffffbafaffbafaffffff",
  "ffefffeefffffeeffffffeg25/eg24/aeag18/"]

/-- Packed bitset 41 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask41 : Nat := sunMask% [
  "fffbfbffffffffefffffaffafffffbffffffffbfffffeffeg14/effbg26/effag24/bg33/7f3fff7f7fff7",
  "g41/7g11/7g33/eefffffffeg10/effffffe7fefe6g14/eeefffeeeg21/eg27/bffffaffffffffefefffff",
  "fa3g21/eeg12/bffffb7fefeeg23/bffefffffbffbg20/bg25/6g13/7g13/efef7fef6effeg15/7fffffbf",
  "ff7g29/efffefeg15/bf6fffbfefffefffffeg49/6fffbg141/bfffefffffefffffffbg15/eeffffeeg17/",
  "bg11/ag16/efbg268/3ffaffeg12/7ffff2ffbfff7g11/7feg15/7fbff3g20/eff27faffeg26/afffffeg4",
  "7/bg29/efffffbg26/6ffffffffefffffaefag18/7feffeg12/bffefafffffffffbfbg14/eff6fffffffff",
  "bf3g74/bffbffbffffffbg11/bffbffbfbbffbg23/eg16/efff7ffffffffeffffff7g27/eeeg19/7feff7g",
  "34/eg12/eg46/7g17/6g34/effbfag12/eg11/a6f7fbfff7ffff7fffeffffffffbffefb7fef73ffeg12/be",
  "fffffffffebefffbbf3g17/bg17/ag47/eg29/eg21/ef3fffefffffefffffefefffffffffbg13/e7g16/ef",
  "ffefbfffbg11/bff7ffbg31/bg15/efffffff3g18/7g11/bffeg11/efbg21/e6g29/efffffefffafffffeg",
  "13/7fffffeg15/afffffef6g17/efffffefffag264/efffffefaffffffffbefffffffefffaefffbfebffff",
  "fffffeg48/eeg18/"]

/-- Packed bitset 42 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask42 : Nat := sunMask% [
  "fffffag11/efffffffbfffbg35/bfffffffbfffeg13/bfffag24/bg35/7ffffff7g41/7g10/b7fbg21/eg1",
  "3/efeg11/6fffffff7fffef7fff6g13/efefffffeg21/efeff77g22/bffffag18/3bg21/eg12/bbfffbfff",
  "ffag18/7fffff7g71/7ffffeg15/efefbfbg11/bff7g35/bg40/77g16/bg30/7g149/bg18/bfffeg11/eff",
  "fffeg13/afffafffffafffffag13/affffbg292/2g41/3g23/2g49/bg23/eg23/bg11/afffffaffff7g24/",
  "efffefffffffffefeg25/7fff7f7fffefffffffffefefffffffbfbfbg13/efef6g85/bg13/bg20/bffbg44",
  "/7g22/7g21/efffffeg14/7ffff7g77/efffffffeg64/bg29/7g10/7fffeffffffffbffefbfffff3g15/bg",
  "157/bfffefffffffeg29/e7g16/efffafafffafaffffff7ffbff7ffbg31/bg23/3g18/7g11/bffeg11/efb",
  "g21/bg57/7g11/7g11/bg23/bfffffbfffff7g268/bffeg17/efeg11/efffffffffeg68/"]

/-- Packed bitset 43 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask43 : Nat := sunMask% [
  "fefffbg37/7g17/afffbfffffffag17/ag15/bg12/ag35/7fff6ff7ff7g14/effeg20/6ff7ffeffefb7g36",
  "/eeg20/67fffff7efe7g12/eeeeefffeeeg19/eeeeff77g22/bffffbffffffffeg10/bfffbg18/eg11/bff",
  "ffbg37/7g64/67fff7ffffffefefefffee67fbeaffffffffaffbff7ffff7g38/eg28/7fff7g17/bg54/eeg",
  "34/7fffffffeffffeeg17/eg15/eeg46/efffeg23/eg20/affebfffffbfffffbffffffbeffeffaffefbfff",
  "fbg23/bffffffffeg25/efffeg19/efffbffffaeg10/efffffeefefffffffffbg135/eg11/eg12/bfff7ff",
  "ffff6g11/6g19/bff7g19/eeff7f7bg21/eg11/efeg10/bg10/eg11/eeg12/bfffffbffffbg11/afffffae",
  "fff7fbf7ff7g197/bbfffffbffffffbffffffffbbfbffffffffbffbg60/7fffff7g27/eeg14/7ffff7g77/",
  "7g16/7g17/7fffffe7ffff7g19/eg35/7fffffffff776feef7ffffffeffefbffeff3ffeffbfffffffffb7g",
  "15/bff3g137/bg21/ag20/7ffff7ffffffeffffffffafbfffafbffffff6ffb6ffffbffffff7g24/bg23/3g",
  "18/7ffff7ffffffbffeeg10/effffffff3g51/eg20/7ff7fffffeg14/bafffffffeg14/bffeffbffeff7bg",
  "273/effeg11/effffffffefffefffffffeg52/bg18/"]

/-- Packed bitset 44 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask44 : Nat := sunMask% [
  "3af2f23ff0ff7ff4f47ff1f83af0f0ffffff32f1f4ffffff76f4f57ef6f4baf8fbfffffff2fff433f1f132",
  "f1f0b3f6f2ffffff32fff076ffffb3f8f0g120/6ef7ff6ff4ff67fffc66f5f46ef5f4ffffffe6f5f4e7f6f",
  "477f5f5e6f6f4eefcfe6ff4f7fffffff7f5f5e6f7f6effeff77f7ff77f5f5e6fffce7f4f42ef3f22ff3ff2",
  "3f1f462f1f02af3f0ffffffeefdffa3f1f066f5f4ffffffbaf9fa2ff1f0f3f1ff33f1f1ffffff23fff27ff",
  "3fb32f3f126fff8a3f1f0faf2fffff8fff3f8ff66f1f02af0f0ffffff76f5f4ffffff66f4ff66f6f4aafff",
  "a2ff2f2f2f0ff77f5f5aff9ff77f7f7g12/aafff8aff4fc3af2f33ff0ff33f0f57afff9fafafbffffffbaf",
  "9fdb3f8f17ff4f576f6f7bffafbfffffff2f0f133f1f1f2f1f173f3f337fffbffffff32fffbf7f4f52afff",
  "2afffff2ffff473fff12eg10/22fff4a3fff0e6fff466fff4aafffa2ffff2fafff933fff12ffff2f7fff23",
  "7ffff22fff022fffaa3fff0g12/a3ffff6ffff42afff4ffffff22fff4a3fff0g12/aafffa2ffff0f2fff2f",
  "3fff1f2fff023fff237fffb2afff022fffaa3fff2aafafaaffaffabf8fcfff9g14/aafffceffcfcfffdfde",
  "efefcaaf8fabff8f8fbf9f9bbf9f9aafdfcabfafabffbfbbaf8f8aafff8fbf8f8eefefe7ff5ff67f4f466f",
  "7f67ffdf5ffffff66fdf4e7f4ffeefffcf6f6f4eefcfefffffffffdfd77f5f5ffffff67f6f6fffffff6f4f",
  "4g12/2fffff2fffff33fff573fff12afff3ffffff2afff5f3fff166fff5fffff5ffffff3ffff1fafff93bf",
  "ff133fff1f7fff737ffff22fff322fff9a3fff16af6f26ff0ff63f0f4e2f1f07bf1f1ffffffeaf9fce3f0f",
  "066f6f666f6f4fbf9fffff1f0f2f0f173f1f1fafff063f2f27ff7ff62f0f87bfff9e3fff2eefff62ff0ff3",
  "3faf662f1f26afff0g12/a3f0f166f6f46efffcfefcfe2ff4f2f3f1f133f1f122f1f027f2f237fbfba2f0f",
  "022fff8ffffff2afafe2ff8ff23fafc62f9fc2ef8fcg18/67fcfc66fffcbbffff6ffcfcf6f8fffbf9fd66f",
  "dfdffffff3ffbff22f8fc2afffca3f8fc2afbf6g12/eaf9f82af8f8fffffff2f9f4b3f9f166fff4f6feffa",
  "afafa2ffafafaf8fcb3f9f1f2f9f03bfbf337fbfbf2f8f022fffafffffffaf2f3fff2fffff0f4faf5f0faf",
  "2fffffffffaf3f6fffffffefcf4fff6fcfaf8fafff0fffff0f0fbf5f1fff1f0fbf2f2fff3fffaf0f0fbfff",
  "8fbf8f12ff2f23ff0ff2ff4f56ff1f02ff1ffffffff6ff1f4aff4f06ff4f46ff6f4aff8fa2g10/43ff1f12",
  "ff1f0affafabffbfb3ffff16ffff8aff0f0aefffaefffffaffffceefffafefff8g18/eefffceefffcbg10/",
  "cfefff8bffff9aefff8ffffffbffffbaffff8bffff9effffcbff2f22fffff33f0f4f3f1f22bf0f8ffffff2",
  "7f1f4a3fff067f4f46ff6f4abf8fa2ff2f0f3f0f0f3f1f123f3f023f2f677f7ffffffff2bfffffbf8f8aaf",
  "2f2aff8ff63f4f462f1ff2af0f0ffffff22f1fcabfafa67f4f477f7f5aaf8ff2ff6f0f2f0f0b3f1f122fff",
  "463f2f2f7f3fb76f4f4aafff8a3f0ff2afff3g13/afff92afff1ffffff66fff5affff9f6fff566fff5aaff",
  "fb2ffff1f2fff3b3ffff22fff123fff337fffb23fff1a6fff9f3fff1g243/6f22ff4ff2ffcf46ff5f4fff6",
  "f2ffffff2ff5f4eff4f06ff4f47ff7f5affefa2ff4f0fffdf5bff5f13ff5f16ff7f27ff7fb2ff4ff2ffff8",
  "aff4f0"]

/-- Packed bitset 45 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask45 : Nat := sunMask% [
  "3af2f23ff0ff7ff4f47ff1f83af0f0ffffff32f1f4ffffff76f4f57ef6f4baf8fbfffffff2fff433f1f132",
  "f1f033f6f2ffffff32fff076ffffb3f8f0g120/6ef7ff6ff4ff67fffc66f5f46ef5f4ffffff66f5f4e7f6f",
  "477f5f566f6f4eefcfe6ff4f7fffffff7f5f566f7f6effeff77f7ff77f5f5e6fffce7f4f42ef3f22ff3ff2",
  "3f1f462f1f02af3f0ffffffeefdffa3f1f066f5f4ffffffbaf9fa2ff1f0f3f1ff33f1f1ffffff23fff27ff",
  "3fb32f3f126fff8a3f1f0faf2fffff8fff3f8ff66f1f02af0f0ffffff76f5f4ffffff66f4ff66f6f4aafff",
  "a2ff2f2f2f0ff77f5f5aff9ff77f7f7g12/aafff8aff4fc3af2f33ff0ff33f0f57afff9fafafbffffffbaf",
  "9fdb3f8f17ff4f576f6f7bffafbfffffff2f0f133f1f172f1f173f3f337fffbffffff32fffbf7f4f52afff",
  "22fffff2ffff473fff12eg10/22fff4a3fff066fff466fff4aafffa2ffff2fafff933fff12ffff2f7fff23",
  "7ffff22fff022fffaa3fff0g12/23ffff6ffff42afff4ffffff22fff4a3fff0g12/aafffa2ffff0f2fff2f",
  "3fff1f2fff023fff237fffb2afff022fffaa3fff2aafafaaffaffabf8fcfff9g14/aafffceffcfcfffdfde",
  "efefcaaf8fabff8f8fbf9f9bbf9f9aafdfcabfafabffbfbbaf8f8aafff8fbf8f8eefefe7ff5ff67f4f466f",
  "7f67ffdf5ffffff66fdf4e7f4ffeefffcf6f6f4eefcfefffffffffdfd77f5f5ffffff67f6f6fffffff6f4f",
  "4g12/2fffff2fffff33fff573fff12afff3ffffff2afff5f3fff166fff5fffff5ffffff3ffff1fafff93bf",
  "ff133fff1f7fff737ffff22fff322fff9a3fff16af6f26ff0ff63f0f462f1f07bf1f1ffffffeaf9fce3f0f",
  "066f6f666f6f4fbf9fffff1f0f2f0f173f1f1fafff063f2f27ff7ff62f0f87bfff9e3fff26efff62ff0ff3",
  "3faf662f1f26afff0g12/a3f0f166f6f46efffcfefcfe2ff4f2f3f1f133f1f122f1f027f2f237fbfba2f0f",
  "022fff8ffffff2afafe2ff8ff23fafc62f9fc2ef8fcg18/67fcfc66fffcbbffff6ffcfcf6f8fffbf9fd66f",
  "dfdffffff3ffbff22f8fc2afffca3f8fc2afbf6g12/eaf9f82af8f8fffffff2f9f4b3f9f166fff4f6feffa",
  "afafa2ffafafaf8fc33f9f1f2f9f03bfbf337fbfbf2f8f022fffafffffffaf2f3fff2fffff0f4faf5f0faf",
  "2fffffffffaf3f6fffffffefcf4fff6fcfaf8fafff0fffff0f0fbf5f1fff1f0fbf2f2fff3fffaf0f0fbfff",
  "8fbf8f12ff2f23ff0ff2ff4f56ff1f02ff1ffffffff6ff1f4aff4f06ff4f46ff6f4aff8fa2g10/43ff1f12",
  "ff1f0affafabffbfb3ffff16ffff8aff0f0aefffaefffffaffffceefffafefff8g18/eefffceefffcbg10/",
  "cfefff8bffff9aefff8ffffffbffffbaffff8bffff9effffc3ff2f22fffff33f0f4f3f1f22bf0f8ffffff2",
  "7f1f4a3fff067f4f46ff6f4abf8fa2ff2f0f3f0f0f3f1f123f3f023f2f677f7ffffffff2bfffffbf8f82af",
  "2f2aff8ff63f4f462f1ff2af0f0ffffff22f1fcabfafa67f4f477f7f5aaf8ff2ff6f0f2f0f033f1f122fff",
  "463f2f2f7f3fb76f4f4aafff8a3f0ff2afff3g13/afff92afff1ffffff66fff5affff976fff566fff5aaff",
  "fb2ffff1f2fff333ffff22fff123fff337fffb23fff1a6fff9f3fff1g243/6f22ff4ff2ffcf46ff5f4fff6",
  "f2ffffff2ff5f4eff4f06ff4f47ff7f5affefa2ff4f0fffdf53ff5f13ff5f16ff7f27ff7fb2ff4ff2ffff8",
  "aff4f0"]

/-- Packed bitset 46 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask46 : Nat := sunMask% [
  "fefffbfffefffffffdfffffffbfdf9fffffffffdfdfffffffffcfdfefefffafefbfffffffafffdffffffff",
  "fdfff3fefffffffff2fff9f6fffffbfcf9g120/6eg15/dffffff6ffff5ffffffeffdf5f7fffdffffffe6fe",
  "f7eefefffffef7g18/effeff77g16/effcfd2ffff3g18/3bfbf3ffffffeg10/766g10/bbfbfbfffffffbg1",
  "6/67fff7fffbfbbafbf3aeffffa3fbf7feg46/66fdff6ffeffeefffffffef7faf8ffffffffaff9ff77fff7",
  "g12/aaffffaffcfd3ffff33g36/7fff77ffff7ffffffbffbfbfffffffefffbfffffff7g10/77g11/6fffff",
  "7fff76effffeg17/eg11/7g12/effff6effffeg12/eg10/eg17/eeffff6eg22/eg23/effffdfffffdg13/a",
  "fffbfffffbfffffbfffffffeffffabffffbffffbeefffdfaffffabfffffffffbg11/dg23/dfffffdfffffd",
  "fefffffafffbfffffbfbfffdg13/bg11/afffffag130/efffffag17/bbg10/eg11/e6g41/7ffffb7ffffa2",
  "ffffaaffffafffffeeffff7fffffeffffdfffffffbfffdffffffeg11/66ffff77g17/bfffdg13/3ffff7ff",
  "fffe2fffd7bffffe7g141/dffffffbff9g23/dfdffffffbbg13/bg11/dffffffffbffbffffffffbbffffbb",
  "fbffeffff7g18/7ffdfdfffffffffdf5fffff5fffffffffeffeffefffffefffffcg11/dff7ffff7fffffff",
  "ffcffeg16/7fffefffffcfdfffffffbg23/efcf5fffefffafafbfffafffff8f9fffffffffbfffffaf7fffb",
  "fffaf8fffbfffffff8f36ffff73ffeffeffcfdg18/6ffdf5fffff5effefd7ffef7effafbg11/dffffff2ff",
  "9ffeffefffffffbbffff16fffffaffaf3g125/3fffffffffcfdfffffffbf8g11/df5f7fffd77fff56ffef7",
  "abfafffffafbfff8f9ffffffa3fbff23fbff77g10/2bfffffbf8fbaffff3fffefffffdfdffffff2ff8f1g1",
  "8/6ffff57ffff7affafffffefffffff9ffffff2g14/bfbffffffafffffbfffff6ffff3g18/2bfff1ffffff",
  "6ffff5g11/56ffff7abfffbfffffbfbfffbffffff67ffff23fff737fffbaffff1affffff3fff1g245/32ff",
  "effeffcfdfffffffffef3ffffff6ffdf5fffff56ffff57ffff7affefbfffffffffdfdfffffffffdfffffff",
  "f7ffffbag11/bffff1"]

/-- Packed bitset 47 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask47 : Nat := sunMask% [
  "fffffbg55/bfefbfffffffbg29/7fffbg168/effffff7g16/eefefffffeg20/effeff77g22/bffffbg23/3",
  "g18/7g11/bbfffbg24/67fff7ffffffbeffffeeg58/77g10/eg10/7fbfag14/77fff7g67/7fff7g15/bfbg",
  "19/7g34/eeg34/7g23/eg41/eeffffeeg22/eg48/afffbfffffbfffffbfffffffeffffebffffbffffbefff",
  "fffag15/bg67/bg17/bg11/efffffag130/eg24/bg10/eg54/7fffff7g10/eag10/eeg10/eg12/bg10/eg1",
  "1/77g23/bg17/bffff7fffffe6fffffbg191/bg13/bg20/bffbg67/7g15/efffffefffffeg14/7ffff7fff",
  "ffffffeg67/7fffffffffefffffefffffeg19/7fffffffeg16/eg11/effeg20/7g10/7g12/effafbg18/2f",
  "fbffeffeg13/3eg136/bg21/ag20/7ffff7ffffffeffffffffafbfffafbffffffeffbfffffbff7g11/eg11",
  "/affffbg21/bf3g18/7ffff7ffffffaffag20/2g14/bffffffffeg64/7fffffffbfffffffffbg13/7fffff",
  "3fffff7fffbg263/bffffffeffeg11/effffffffeg23/affefbg35/bg18/"]

/-- Packed bitset 48 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask48 : Nat := sunMask% [
  "fffffbfffeg53/efbfffffffbg17/3g25/dg122/7g16/dg11/5g13/7fffdg15/efffffeg23/eff77g22/3f",
  "fff3g18/7ffff3g17/7f6g10/bbfffbg24/77fff7g18/bg53/77fdg17/ef7fbf8ffffffffbff9ff77fff7g",
  "18/bffdfdffffffbg36/7fff77ffff7g11/bg30/77g183/dg19/afffbfffffbfffffbfffffffefffffbfff",
  "fbg28/bg59/bfffffbfbg17/bg245/7g23/eg46/76g23/bg17/7ffff7g160/dfffffffffdg23/dfdffffff",
  "bbg13/bg11/dffffffffbffbg25/7g35/dfffff5g21/efffffcg14/7ffff7g29/7g47/5fffffffeg33/7g2",
  "3/b7ffff7bg29/7ffffdfffff5fffefdfffffffffefbg11/dffffff3ffbfffffeg151/3g21/eg15/7ffff7",
  "7fff7g15/afbfffafbffffffb7fbff33fbg23/bfbbffff3fffffffffdfdffffff3ffdf1g18/7ffffdfffff",
  "fbffeg13/9g21/bg14/bg66/bg11/bg11/7fffff7fffff7g268/bffeg17/eg47/dg44/"]

/-- Packed bitset 49 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask49 : Nat := sunMask% [
  "7ffafafffefffffdfcg18/77fdffffffff77ffff7ffffcbff8fbg11/e37f9f97ffdfcf3fefag18/bff8g12",
  "2/7g16/cffffff7ffdf4fffffff7fff7f7ffff77fdfdfffef4fffcfffffef7fffffff7fff5fffffffffeff",
  "7g22/efefff2g11/dg11/0fffffffffdfffffff4f6fdf4fffffffbfdfbfffff2fffdfff3fdf1fffffff7ff",
  "f6g21/dfdfffeg11/eg32/77feff7ffef5bffffe7ffef6fffaff7ffff5bffbfff7fff7g18/bffefcffffff",
  "bg29/bg10/77ffff77ffff7fffffbg12/37fff3g12/7g172/cg30/bafffafffffefffffafffff9fefffcfb",
  "fffag18/bffffbfbfffbg11/eg29/efffffffefffefffffafffffbfffffbg11/efbg27/eg149/3g11/7fff",
  "ffff6fff7g17/3fefffdfffff3fffffdf7fff7g23/9fag41/7ffff76ffff7g30/affff73ffff7g70/dffff",
  "fdfffffdfffdfffffffbfff9f9fffffffff9fdbffffbbffbg20/bbg25/dg21/7fdfdfffffdbbg13/dfffbf",
  "dfdf7g10/bg23/bafbf6g31/7fff5f7fff7f6fff4fefeg11/afffffcfcb3f9f5f2f9f43bfbfbg29/7g11/e",
  "g35/4fffffcfeg21/1fffff6fffffag23/9bffafbbffefffffefdffffff7g11/7ffff5fffff5fffefd7ffe",
  "f5bffafbg11/dbffbf93ffbf5bffbfbbg143/bffaf3fffffffffefeffffff7g11/b7fbf7fffffe77fef67f",
  "fef6bbfbfa7ffaf2fffafffffffff7fff73ffbf6g21/afabffafbfffffffffdfdffffff3ff8f1ffffff3ff",
  "bffffffff7ffffdfffffdbffaff7ffef3fffff9bff9f9ffffff7ffbf3fffbg17/afffeg22/bg12/7g11/6f",
  "ffffeffffbbg11/effffbbfffff3fffff7ffffbg266/efafffeg17/eg23/efeg29/bg11/bg23/b"]

/-- Packed bitset 50 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask50 : Nat := sunMask% [
  "fffefafffefffffffeg45/cfbg11/efffffbfffffffbfefag21/dg122/7g16/cg11/4fffffff7fffff7fff",
  "f77fdfdfffffffffcfffffef7fffffff7fff5fffffffffeff7g28/2g11/dg11/8g17/4f6fdf4fffffffbfd",
  "fbfffff2fffffffffdfffffffff7fff7g21/dfdg48/7g20/efefffbfffffffdfffbfff7g22/bffffdg47/7",
  "7ffff7g11/bg30/7g172/cg31/afffafffffefffffafffff9fffffffbfffag23/bfbfffbg11/eg29/eg23/",
  "bg19/bg177/7g19/6g21/7fffffdfffff7g11/7g23/dfag41/7ffff76g40/73ffff7g170/dg23/dfdg27/d",
  "fdg12/bg24/efff7g35/dfffff7fffff5g15/efffffefdfffdf5fefdff7g34/7g11/eg35/4fffffffeg21/",
  "1g11/ag23/9fffeffbffeg26/7ffffdfffff5fffefdffffffbffefbg11/dffffff7ffbg155/ef3ffffffff",
  "fefeg19/7fffffffffe77fff7ffffffbbfffefffafafffafffffffff7fffffffbg23/bfbbffbfbg11/dfff",
  "fff7ffcf1g18/7ffffdffffffbffeg13/9bffdf9g15/bg57/7g11/7g10/bbg16/bffffff3fffff7ffffbg2",
  "66/efffffeg17/eg23/efeg29/bg35/b"]

/-- Packed bitset 51 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask51 : Nat := sunMask% [
  "fffafafffeg67/eg11/eg24/bg125/7g16/eg11/6fffffff7fff7f7fffff7g19/ef7g11/7g12/7g28/ag41",
  "/ef6fffeg29/bg51/eg53/efefffbg11/bg79/7g30/7ffff3g12/7g172/eg41/efffffafffffbg35/bfbff",
  "fbg11/eg53/bfffffbg11/eg179/3g11/7g29/3g11/7g231/bg11/bffffffffbffbg69/7g71/efff7g35/7",
  "fffff7fffff7g29/7g41/7g11/eg35/6g29/3fffffeg29/bfffeffbffeg14/7g11/7g14/eg26/bffffffff",
  "bffffffffbg143/bffef3fffffffffefeg18/b7fff7fffffef7fff7g12/7ffaf2fffag41/bfbbffafbg18/",
  "7ffef3ffffff3g40/bg21/bg21/eg35/7g11/6g23/effffbg17/bg266/efffffeg17/eg55/bg35/b"]

/-- Packed bitset 52 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask52 : Nat := sunMask% [
  "949f41ffffff109c41ffffff32fe6bffffff181c71545c45911d53323ef3b2be73d45c45f01c41g24/9f3f",
  "4172be6f10fff1840f01ffffff00ff01ffffff00ff01ffffff3f1f05444fc5111f13333ff3ffffff800f4f",
  "ff4f01g12/233f271f0ffd8f0f4f188f0f01fff9g12/009a01g18/0a18f1g12/666ef7a2aa23800881f018",
  "01g12/232a2f1609a9bf2a63ffffff88fff9b73ff3ffffff22baf3ffffff33fff3ffffff2abaff6f6eff77",
  "7ff7272af3a2fef3fffffff22ff7g12/333ff7ff6bfbaf2fff26aaff22fff3840f31g18/20f881ffffff08",
  "1901f4fc4515991bffffffe6ee67a20941f08801g12/232b27ffffff8f0a41ffffff80fffd840f11ffffff",
  "89988fffffff00f821ffffff88d88954fc45ffffff222afff2fa23888899f22e23g12/2b2a27g13/2aaaf6",
  "3fff3a62fe3ffffff809f81ffffff02ff81ffffff181f91444fe7111f93222ff7f3bfbb888fabf0ff85g12",
  "/232fb7150fa98f2ff1008f8f00fff1g12/809801ffffff54fc57g12/5d5df5555d77666ef7a2ea23800f0",
  "1g18/23aa271408698f0a41f088cf88fff9g120/cf4ff5ffffff4cdef5ffffff4ffef7ffffffcc5ef54d4e",
  "f57f5ff76e7ef7eeefffcc4ef5fc4efdg12/6f6ff7decefdcf4ef5dddfff4cfff58fff2fffffff04f801ff",
  "ffff15ff11ffffff2aff2344fc451fff1322fff3a2fb2391fb11fffd11g15/eef94f82f9ffb5f08ff0f8ff",
  "ff1840f01ffffff009f05ffffff01f851ffffff881c01cffccf555f57322bf3a2aaf7d55dfff11911g13/b",
  "aaef14082b8f0a4120df0f80fff1g132/01d81dffffff00fc0dffffffff1a0d464d4d11191ff2aaffa3aa3",
  "fa22a2ff4080dg12/632eaf14c82fff0f4d139f1f00fffd840f45g18/02f845ffffff0a1855444c45fffff",
  "fa32af7afbaf7800a55g18/233a6794086dcffef508984f88fffd840f91g18/aeffabffffff081801444c6",
  "511191322faffa3aa23818801ff3f33g12/a32a271fc829af0f41ffffff00fff38f8f01ffffff41f801g18",
  "/4cb801cccced15bb13ffffffe2fa238089f1f08841g12/abaa67ffffff8f8f5188888f01fff1840f01fff",
  "fff009a03g24/5d5f55ff1b1f222bffb3bb33920a01ff0a01g12/2f2ea7142a29af0ac141ab0f00fff1840",
  "f01ffffff00b901ffffffa0f801ffffff081801444c651f1913222af3e6eef7800801f0fcf1g13/32a3754",
  "4c6d8ffaff00880f88fffd858fc1ffffff11db31ffffff88faf9fffffff99f1144ce67119b1367fef7a2aa",
  "23fffffff4ce45g12/23aaff148f299f9b5f8a9aff10fff1a50fa1g18/01ff29ffffff4f5f6545cfff111f",
  "3763fff3a3af23818fa3f90f23g12/233f2f150f29cf4f6d018f2ffdfffdg120/e4ff4dffffff209809fff",
  "fff28f801ffffff2818f1646cc531f913fa2af3f2aa33aa8f89f91951g12/2bff273f1829af4a49648a1f3",
  "2ffff8f1f01ffffff2f9cf9ffffff6ffe67ffffff0f1f014f5d451f5f1faffef3afbe33ffffffff1c01g18",
  "/5f1c2f8f5e414f9c0f3ffff1"]

/-- Packed bitset 53 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask53 : Nat := sunMask% [
  "941f41ffffff109c41ffffff32fe63ffffff181c71545c45111d53323ef3b2be73d45c45f01c41g24/9f3f",
  "4132be6f10fff1840f01ffffff00ff01ffffff00ff01ffffff3f1f05444f45111f13333ff3ffffff800f0f",
  "ff0f01g12/233f271f0ffd8f0f4f108f0f01fff1g12/009a01g18/0a18f1g12/666ef7a2aa23800801f018",
  "01g12/232a27160929bf2a63ffffff88fff9b73ff3ffffff22baf3ffffff33fff3ffffff2a3aff6f6eff77",
  "7ff7232af3a2faf3fffffff22ff7g12/333ff7ff2bfbaf2fff22aaff22fff3840f31g18/20f801ffffff08",
  "1901f4fc45111913ffffffe6ee67a20901f00801g12/232b27ffffff8f0a41ffffff00fff5840f11ffffff",
  "89988fffffff00f821ffffff88988954fc45ffffff222afff2fa23888899f22a23g12/232a27g13/2aa2f2",
  "3fff3a62fa3ffffff009f81ffffff02ff81ffffff181f91444fe7111f93222ff7b3bfb3888fabf0ff85g12",
  "/232fb7150fa98f2ff1008f8f00fff1g12/009801ffffff54fc57g12/555df5555d77666ef7a2aa23800f0",
  "1g18/232a271408298f0a41f0880f88fff9g120/cf4ff5ffffff4cdef5ffffff4ffef7ffffff4c5ef54d4e",
  "f57f5ff76e7ef7eeefffcc4ef5fc4ef5g12/6f6ff7decefdcf4ef5dddfff4cfff58fff2fffffff00f801ff",
  "ffff11ff11ffffff2aff2344fc451fff1322fff3a2fb2391fb11fff911g15/eef14f82f9ffb5f00ff0f0ff",
  "ff1840f01ffffff009f05ffffff01f811ffffff081801cffccf555f57322bf3a2aaf7d55dfff11911g13/b",
  "aaaf14082b8f0a41209f0f00fff1g132/01981dffffff00f80dffffffff1a0d464d4d11191ff22affa3aa3",
  "fa22a2ff0080dg12/232a2f14082fff0f4d139f1f00fffd840f45g18/02f845ffffff0a1855444c45fffff",
  "f232af7afbaf7800a55g18/233a6714086dcffef500984f88fffd840f11g18/aaffabffffff081801444c6",
  "511191322faffa3aa23810801ff3b33g12/232a271f0829af0f41ffffff00fff38f8f01ffffff01f801g18",
  "/08b801cccced11bb13ffffffa2fa238089f1f08801g12/23aa27ffffff8f8f5188888f01fff1840f01fff",
  "fff009a03g24/555f55ff1b1f222bffb3bb33920a01ff0a01g12/2f2a27142a29af0a4101ab0f00fff1840",
  "f01ffffff00b901ffffff20f801ffffff081801444c651f1913222af3e6eef7800801f0f8f1g13/32a3754",
  "4c6d8ffaff00880f88fffd858f01ffffff119b31ffffff88faf9fffffff99f1144ce67119b1367fef7a2aa",
  "23fffffff4ce45g12/23aaff148f299f9b5f8a9aff10fff1a50f21g18/01ff21ffffff4f5f65454f7f111f",
  "3723fff3a3af23810f23f10f23g12/233f2f150f29cf4f65018f2ffdfffdg120/e4ff45ffffff209801fff",
  "fff20f801ffffff2818f1646c4531f913f22af3f2aa33aa8f89f11911g12/23ff273f1829af0a41208a1f3",
  "2ffff8f1f01ffffff2f9cf1ffffff6ffe67ffffff0f1f014f5d451f1f1f2ffef3afbe33ffffffff1c01g18",
  "/1f1c2f8f1e410f9c0f3ffff1"]

/-- Packed bitset 54 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask54 : Nat := sunMask% [
  "bd9fdfffffff3bfff7g18/5d5f7fdddddf993d57ffffffbbfffffdfd7ffb7f7g25/9f3fd7fffffffdffffd",
  "d9fddffffff73g11/1fffdg18/5f5fdffbbg10/7ffffff5f5dg12/73ff7f7f1fffdf5fdg49/5ffff5g12/7",
  "ffff7g17/dg18/7ffffdfffff7ffffffdffffdbg28/7ffffff7g11/7g11/bg34/7ffffffbg17/9dbfbdg19",
  "/df99fffffffddfdddfffdddddb99g24/dg12/bfbbbfffffffdfbfddfffffffdffffbfbfbfffffffbffbbf",
  "fffffff7fff7g24/3f7bfffffbbg25/7f7g172/5fdf7g13/dfdfdf5fdf7ff7ffffbfbg27/3bff7f57dfdff",
  "7ffdfffffffdg259/b3ffffffffdff1g11/7ffffddfffff9ffffffffbfbfffdfb1fffff5g20/dfbbg19/9f",
  "df9fffffff7fbf3g19/df7f5fffffff5f5f5f3f3fffbfbg11/5f1g15/bfff3f1f3f9f1fdfffffffdg140/b",
  "3ffffffffdff9fffffffff5f5dffdffdfd1b1fffbbffffbffffffb3fff5f3g15/3fbffffb7g14/dg33/7ff",
  "ffffff7f77g14/7g12/bg23/b77fffbg20/dddffdg37/dddfd7fffff77g11/7ffffff7g21/7ffdfdffdfdd",
  "ffffffddffffffdffdfffffff3ff37g18/7dfd55fddffd75fb17fffffffffbbffdg36/9ff5g12/9ddfbdff",
  "ffff33fb37g25/ddfddff7f3f3f7g17/5f1dg26/dfd5g13/d9ffdffffff7bbff7fffffff1fbf5ffffffff7",
  "ff7dddffd7f1ff773fbf7fffffff5g24/3bf7755g15/dffffdfddfddfffffffbfbfffffffff9fbfdg18/bf",
  "fbffffffffbbbfbffffffffddfdg14/bbfffbd9fbd9f9fdfffffffddg260/7ffffffffdfd75fffffffd5df",
  "5fdfdddfdfdf7ff7ff7g10/dfff5ffdg17/7g24/dg11/bg23/5fffd7ffffff1fffbfffffffbfffbg34/dbf",
  "9fffd7g12/"]

/-- Packed bitset 55 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask55 : Nat := sunMask% [
  "fddfdg12/7g20/7f7ffddfffff3df7g13/dfd7fffff7g27/7fdg14/dffddfffffff7g15/dg20/7fffffbg1",
  "9/ddg12/7fff7f7fbfffff7fdg72/7g17/dg23/dfffff7g41/7g30/bg34/7ffffffbg17/ddg25/bdg16/df",
  "fddbdg38/bfbbffffffffdfffdg25/bffbbg12/7g26/7bfffffbbg27/7g172/5fdf7g13/dfdfdf5fff7ff7",
  "ffffffbg28/bffff5fdg275/bg51/dg52/dfdfdfffffff7fbf3g21/7f7fffffffdf5f7fff3fffbfbg11/5f",
  "5g15/bfff3f9f7f9fffdg148/bbg33/3f3fffbbffffbfffffff3fff7fbg15/3fbffffb7g48/7ffffffff7g",
  "17/7g38/7g68/ddfdg26/7g24/dfdffdffdg14/dffdg10/37g18/7ffffffddffdffff3g10/bbffdg52/ddd",
  "ffdffffff37fb37g26/dfddg26/5f1dg26/dfd5g14/dffdffffff7fbff7fffffff5fbf5ffffffff7ff7fdd",
  "ffdfffff7f7fbf7fffffff7g24/3bf7f5dg408/df5ffffffff7ff7fffdddfffdf7fffff7g10/dfff7ffdg1",
  "7/7g72/9fffbfffffffbfffbg35/bf9fffdg13/"]

/-- Packed bitset 56 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask56 : Nat := sunMask% [
  "fddfdffffffffbfff7g19/d5f7ffddfffff3d77fffffffbfffffdfd7ffb7f7g27/3fdg14/dfffdfffffff3",
  "g15/dg18/7f7ffffbbg19/ddg12/7bffff7fbfffff7fdg54/7g17/7g17/dg23/dfffff7g41/7g18/7g11/b",
  "g34/7ffffffbg17/9dffbg22/99g16/dffddfdg38/bffbbfffffffdfffdg28/bg13/7g33/bg28/7g172/df",
  "ff7g13/dfffdffffffff7ffffbfbg27/bfffff5fffdg273/bg29/dg15/bfbfffdfbg50/9fff9fffffff7fb",
  "f3g19/df7f5fffffff5f5f7f3f3fffbfbg33/3f9f3f9fffdg148/bbg33/bbbfffbbffffbfffffffbfffffb",
  "g17/bffffbg49/7ffffffff7ff7g14/7g36/bf7fffbg64/dffdg51/dfdffdffdg14/dffdg10/37g18/7ffd",
  "f5ffdffd7ffb37fffffffffbbg42/5g134/dffdffffff7fbff7fffffffffbf5ffffffff7ff7ffdffd7ffff",
  "77ffbf7g32/7bffffdg25/ddfffffffbfbfffffffff9fbfdg18/bffbffffffffbbbfbffffffffddfdg20/d",
  "fffdg283/dfdf5fffffffd5df5fdfdddfdfdf7ff7ff7g10/dffffffdg17/7g24/dg35/5fffd7ffffff1fff",
  "bfffffffbfffbg35/bf9fffd7g12/"]

/-- Packed bitset 57 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask57 : Nat := sunMask% [
  "g13/bfff7g35/7fffffffbffffffff7ffbff7g30/7g24/77g34/7f7g16/7ffffff7g15/77ffff7f7fffff7",
  "g164/7ffffff7g11/7g11/bg34/7ffffffbg44/bg22/bg39/bffbg38/bffbg13/7g33/bg26/7f7g176/7g1",
  "9/7fff7g37/3fff7f77g276/b7g23/7g20/bfbfffffbffffff7g22/bg32/7fbf3g21/7f7fffffff7f7f7f7",
  "f3fffbfbg33/7f7f7fbf7g151/bg11/bg21/bfbfffffffffbfffffffbfffffbg81/7ff7g14/7g12/bg23/b",
  "f7g72/7fffff7g19/7g62/7g18/7g11/7ffbf7fffffffffbg188/7bfff7fffffffffbf7g18/7ffff773fbf",
  "7fffffff7g25/bff77g35/bfbfffffffffbfbg20/bffbffffffffbbbfbg26/bffffffbfbg275/7g12/7fff",
  "fffff7ff7g11/7fffff7g14/7g20/7g60/7ffff7ffffff3fffbfffffffbfffbg35/bfbffff7g12/"]

/-- Packed bitset 58 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask58 : Nat := sunMask% [
  "fdffdg12/7g25/dfddffffdf7g13/dg38/dg14/dffddfffffff7g15/dg20/7g16/7ffffffffdg13/77ffff",
  "7fffffff7fdg67/7g94/7ffffff7g58/7g24/ddg23/dffdg16/ddffdfdg25/dg24/dfffdg67/7f7g35/7g1",
  "72/dfff7g13/dfdfdf5fdf7g37/7fff7f5fdfdg274/7ffffffffdff5g11/7fffffdg20/dffdg49/dfdfdff",
  "fffff7fff7g21/7f7fffffffff5f7f7f7g39/7fdfffdf5fdg177/dffdg22/7g21/7fffffff7g48/7g11/7g",
  "53/7g24/dfdffdg37/dddfdffffff77g11/7g31/dfdffdg20/dg11/7g26/dffdg56/dg137/dffdg11/7g11",
  "/5ffffffff7ff7fddffdfffff7f7fff7fffffff5g24/7ffff5dg397/7g10/df5ffffffff7ff7ffffddfffd",
  "f7fffff7g10/dfffdffdg17/7g24/dg35/7ffff7g60/dfffdg13/"]

/-- Packed bitset 59 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask59 : Nat := sunMask% [
  "fcffdbfffffff3ff73g19/cfd77f5fd57fffd53fbfffff2fff3f5fc5ff0ff77g28/53f6ff7ff1fff39c8ff",
  "9ffffff62ff6bfffffff8ffd9ffffff7fff6dffffff11ffdbbbbg17/4f5dg12/3b7fef3f3fff8f3f4f1aff",
  "4g20/abaeg19/6e5df5g13/7fff7e6ebe7ff0acg19/ebeaff773fffffbae7ffffffc9fffdbfbffbfffffff",
  "ffaf3g11/3ffffffefffffff7fff7f7fffbf3bf3affff3ffffffff2ff7g12/7f7ff7ff7bfbbfffffafffff",
  "2ffff7fc8ffbg19/8f8dfffffff4c5f45ffffff15f95bffffffe6efe7f74d4ff0c8g14/777ff7ffffff8ff",
  "f45ffffff81fffd9dfffbffffffbfbbg13/7ffffffddfdfdf5fdf5g13/7fbf3fffffff73ffbg12/7f7g16/",
  "7ffff77fff3feeg22/eg10/5cdffff56fff775fff777ffff7fffffdcg22/7efffffffffef6fff46ffff55g",
  "16/aabg10/cg17/ddffdg13/afffbfd8ffbg18/abefffbfbffbcfcffdf8ffff99g244/dg11/26fafffffff",
  "ffdg10/eefffffffdff3ffffff7ffffa2fbfff5fbfffffdg17/effb7fbff9ffbff08ffff8fffffbfffdfff",
  "ffff2fbf6g11/dfffffffefffcfffffff7f5f5f3f3fffbfbfffff5fffff1f5g15/efef7f7f7faf0f5f6fff",
  "6fag137/bbfefffffffff9ffdfffffffffdfcfffffff9d9ddffbbffffbbfffffaeffffaeg20/bg17/bbfff",
  "fbfefdg22/9fdffffffff5d55fffdf5ffffffff7ff7affbf7ff6a7g19/3ffbf7bffffffffef5afff5fffff",
  "ff9c9fd9g19/efffbg13/d5ffd1919533bfbffbfbb63fd984bff3f73g13/b7ae73ffb7bbf9ff1ffffff59f",
  "ff3ffcffdffffff6ffef3g18/6ffdf5ffcffd3fbbf3ffffffeffbf3ffcffbg18/efeef7ffffffbf9ff1aff",
  "fff3ffff1g124/d9ffffff73ff63fffffffbf8d9ffffffddfdf5f5ff6d5ff9f373fbf3e7fff7f5f85bfffc",
  "f1g15/aff77ff7fffffff49fffff9fffdbfffd9ffffff33fff3fffffffbfbf9g18/139fd377fff7aaabebf",
  "ffffff6ced7g12/63eafff7bffbffffff8affff13fff3fdfff9g19/dfffdffffffff7f65g10/77f3fff3f3",
  "af63fdafebfffff7g13/37feff73ffbff7f6df9ffeffdfffdg132/77ff7ffffffffdfdd5ffffff7d5df5f5",
  "fdd5fdfddfff7ff7f7ff77fffffffd5d55g12/7ffff7ff7fffffffff75ff5f77ffffffbffbffffffafbefb",
  "fffffffffef7ffffff6fdf47ff7f671f5f5fffffffafbf73ffffffff1c73g20/3f7f8ffe4bffff4fbffff3"]

/-- Packed bitset 60 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask60 : Nat := sunMask% [
  "g13/3fff7g22/77f7ff77ffff77fffffffbfffff7ff7ff3ff77g28/77g14/bg10/3g11/bg10/7fff7fffff",
  "ff73g24/7f7g13/7bffff7fbfffff7f7g133/bg16/7g11/7g18/7g11/bg34/7ffffffbg42/bfbg23/bg21/",
  "bfbg26/bg32/bg13/7g33/bfffffffff77g17/7g208/bg29/bg280/7ffbg32/7g11/bbfbfffffbg26/bffb",
  "ffbg17/bg11/3fbf7g31/7f7f7fffffffbfbg11/7f7g19/7fff7fbfff7g145/bg35/bfbg11/bg33/bg63/7",
  "7g53/7g68/7fffff7g41/7g44/7g18/7ffff7ffffff3ffbf7fffffffffbg40/bff7g144/7fff77ffffffff",
  "fbg13/7ffffff7ffff7g15/b7g22/bff7fff7g31/bbg11/bfbg20/bbbfffffffffbbbg35/bg61/77g11/7f",
  "ffffffbg15/7g13/bfffff7ffffffff7g162/7ffffffff7ff7f7fff7g29/7g17/7g36/bfbg14/7ffffff7f",
  "ff77ff7f773f7f7fffffffbg15/77g20/bf7fbfff7g13/"]

/-- Packed bitset 61 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask61 : Nat := sunMask% [
  "fffffbg31/efffff7g17/afffbfffffff2g33/bfeg10/beg34/7g12/7g46/3fffffafffffbeg25/eg20/6e",
  "fff7g18/eefffffffeg20/effeff77g22/bffffbg11/bg11/7g18/7g11/bffffbg29/7ffffffbfffffag38",
  "/effffffff7ffff7ffffff77g10/eg12/3fag14/77fff7ffffffeffff7g17/bg37/7fff7g15/bfbfffffff",
  "7fffbg43/eg34/7ffffff7fffff7g52/efffffeeg22/ag48/afffbfffffbg18/ebffffbffffbfffffffag2",
  "62/affag20/eeg10/7g11/aafbfffffbg23/effb7fbffbfffffaag10/bg11/ag23/eg11/7g11/bg35/7fff",
  "ffag149/bbg47/bg34/bg64/7g48/7ffff7fffffffffeg67/7g15/eg25/7g11/7g24/effefbg18/6ffff7f",
  "fffff7ffff7ffffffeffbfbfffffbg35/3eg136/bg11/bfffffffffag13/7ffffff7ffff7ffffffeffffff",
  "ffbfbg21/bff7g11/eg11/bffffbffffffbffffbfffffffffbg20/7ffff7ffffffaffbg11/ef7g23/bffff",
  "ffag52/7g11/7fffffffbg15/7g13/3fffff7fffbg263/bffffffaffefbfffffffffeffffffffeg23/afff",
  "fbg36/affefbg12/"]

/-- Packed bitset 62 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask62 : Nat := sunMask% [
  "feg59/ag11/2fff7g29/7fffffffbfff7g240/bg28/7g30/bg29/7ffff7ffffffbfffffafffffaffff7feg",
  "23/bfbg32/eeg11/bfag38/ag68/bfffffffff7g35/7g191/eg28/ebg10/effffffaffffbbg304/aafbfff",
  "ffbg23/effb7fbffbffbff2fffffafffffbg59/bg35/7fffffafffff7g227/bg17/bg65/effffffffeg20/",
  "7g14/eg39/eg37/bg29/afffffbg15/bg40/7g23/effbg38/bffff7eg10/7g145/bg17/7g16/eg16/7g18/",
  "77g10/6ffffffbffffbg24/bfbg32/bafbfffffffffefeg32/baffffbbg45/7g35/7g13/7fffff7g298/7f",
  "fff7fffff7g12/ag16/7g24/affeffffffffbffff7"]

/-- Packed bitset 63 in the quad geo5r06pos y certificate. -/
noncomputable def certificateQuadGeo5R06PosYMask63 : Nat := sunMask% [
  "g16/77g35/7fffffffafff7ffff7ffaff77g28/77ffff7ffffff7g257/7g11/7g18/7g11/bffff7g29/7ff",
  "fbffbfffffbfffffbg30/efag46/eg27/bfffefffffffbg20/bg13/7g31/7fbf7g26/7g16/7g191/eg28/b",
  "bg17/affffbg260/ag32/7ffffff7ffffb2fbfff7fbg23/effb7fbffbfffff3fffffbg17/7fbf7g31/7f7f",
  "7f7f7fffbfbg29/efef7f7f7fbf6f7f7fff6fbg137/bffeg32/bfbg11/bffffffeffffeg21/bg17/bg43/7",
  "g17/7g12/a7g19/3ffbffbg11/bg12/eg23/eg18/7fffff7g13/efffffefff7g17/7eeg27/eg12/ef7g18/",
  "7fffffffefff3ffbf7fffffffffbf7g36/bfbff7bfffffbffff7g132/7fff77fffffffffag18/ef7ffff77",
  "ffff7fffff7fffb7g22/aff7fff7fffffff7g23/bbg11/bfbg20/bbbfffffffffbaafeffffffffeg17/bee",
  "ffffbg10/affffbg43/7f77g13/7fffff7efe7ffffeffffff7g13/77feff77fffffffeg162/7ffffffff7f",
  "f7f7fff7ffffffff7ff7ffff77ffffffff7g20/7g13/7ff7ff7g18/beg20/7ffff7ff7fe73f7fffffffffb",
  "ffff7g11/7g20/3fffbfffefffffefbffff7"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R06PosYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R06PosYMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R06PosYMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R06PosYMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R06PosYMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R06PosYMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R06PosYMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R06PosYMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R06PosYMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R06PosYMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R06PosYMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R06PosYMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R06PosYMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R06PosYMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R06PosYMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R06PosYMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R06PosYMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R06PosYMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R06PosYMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R06PosYMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R06PosYMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R06PosYMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R06PosYMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R06PosYMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R06PosYMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R06PosYMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R06PosYMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R06PosYMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R06PosYMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R06PosYMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R06PosYMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R06PosYMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R06PosYMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R06PosYMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R06PosYMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R06PosYMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R06PosYMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R06PosYMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R06PosYMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R06PosYMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R06PosYMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R06PosYMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R06PosYMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R06PosYMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R06PosYMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R06PosYMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R06PosYMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R06PosYMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R06PosYMask48
private noncomputable def m47 : Nat := (sunMask% ["g2880/"])
private noncomputable def m48 : Nat := (sunMask% ["g2880/"])
private noncomputable def m49 : Nat := certificateQuadGeo5R06PosYMask49
private noncomputable def m50 : Nat := certificateQuadGeo5R06PosYMask50
private noncomputable def m51 : Nat := certificateQuadGeo5R06PosYMask51
private noncomputable def m52 : Nat := (sunMask% ["g2880/"])
private noncomputable def m53 : Nat := (sunMask% ["g2880/"])
private noncomputable def m54 : Nat := (sunMask% ["g2880/"])
private noncomputable def m55 : Nat := (sunMask% ["g2880/"])
private noncomputable def m56 : Nat := certificateQuadGeo5R06PosYMask52
private noncomputable def m56c0 : Nat := certificateQuadGeo5R06PosYMask53
private noncomputable def m57 : Nat := certificateQuadGeo5R06PosYMask54
private noncomputable def m58 : Nat := certificateQuadGeo5R06PosYMask55
private noncomputable def m59 : Nat := certificateQuadGeo5R06PosYMask56
private noncomputable def m60 : Nat := certificateQuadGeo5R06PosYMask57
private noncomputable def m61 : Nat := certificateQuadGeo5R06PosYMask58
private noncomputable def m62 : Nat := certificateQuadGeo5R06PosYMask59
private noncomputable def m63 : Nat := certificateQuadGeo5R06PosYMask60
private noncomputable def m64 : Nat := certificateQuadGeo5R06PosYMask61
private noncomputable def m65 : Nat := certificateQuadGeo5R06PosYMask62
private noncomputable def m66 : Nat := certificateQuadGeo5R06PosYMask63
private noncomputable def m67 : Nat := (sunMask% ["g2880/"])
private noncomputable def m68 : Nat := (sunMask% ["g2880/"])

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (0, 1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [7292, 78316, 27161, 35363, 7305, 78, 47294, 134932, 83672, 88752, 43609, 121802, 53821, 7398,
    142118, 134959, 205217, 105949, 85605, 85575, 64182, 94599, 33866, 83736, 188541, 92549,
    36036, 7617, 142314, 43047, 7610, 43124, 68838, 18531, 1966, 70793, 84970, 8727, 48250,
    180449, 70810, 131805, 1416, 259997, 245798, 884, 69251, 94323, 54576, 106554, 181495, 133669,
    134428, 139952, 88790, 69298, 194362, 111946, 24298, 215075, 210550, 212168, 209781, 211189,
    26378, 68962, 7863, 71683, 106220, 101062, 92564, 26733, 176295, 183791, 54384, 220016, 19734,
    113507, 222102, 79057, 225948, 140009, 1304, 127198, 30854, 139825, 48854, 26361, 1385,
    193408, 209812, 189840, 274493, 65028, 161330, 19568, 72108, 64791, 183944, 8500, 19487, 9013,
    144931, 206475, 54977, 8549, 189838, 169201, 192608, 47895, 64774, 183893, 33928, 133139,
    140429, 128113, 9339, 134757, 184209, 199022, 56559, 145028, 55563, 231226, 127092, 21354,
    111679, 77511, 161769, 1922, 212341, 222187, 216564, 36562, 142389, 73780, 199288, 87565,
    79389, 108275, 216780, 190885, 36898, 72010, 176995, 131566, 28137, 9615, 164617, 10165,
    122442, 87226, 188300, 274624, 132621, 132578, 135377, 80276, 150430, 166356, 98895, 144946,
    222018, 222192, 79652, 46590, 128969, 128610, 145272, 169957, 223502, 230857, 24783, 205370,
    149416, 200568, 34221, 112887, 85897, 223328, 44091, 65695, 74475, 199947, 184397, 94376,
    3975, 159971, 169654, 50303, 12264, 134585, 80111, 72551, 184406, 86442, 12437, 47107, 96900,
    21924, 31734, 34367, 37454, 192834, 46666, 145444, 180647, 184355, 30051, 140841, 189913,
    67023, 131731, 34792, 37579, 154851, 12792, 35753, 49759, 9893, 176662, 57708, 113818, 165412,
    101055, 9158, 9176, 49132, 26645, 112036, 190207, 84019, 65750, 69482, 98924, 28485, 50122,
    122488, 149584, 258685, 56874, 25301, 192714, 56338, 206283, 154628, 65857, 30020, 156437,
    37200, 225811, 71242, 80048, 231052, 118590, 135954, 277148, 140301, 10354, 187540, 164209,
    171526, 218399, 212465, 58153, 20895, 102413, 44646, 12484, 99147, 223481, 194947, 120065,
    122375, 57284, 159883, 22029, 249902, 189990, 161910, 140377, 154846, 89731, 66076, 87734,
    136267, 58812, 38060, 150527, 107016, 152381, 122719, 107060, 119772, 212697, 56525, 45721,
    240811, 22270, 75397, 12876, 65551, 48886, 72035, 36986, 266677, 162037, 121717, 169799,
    28021, 262764, 120937, 2560, 56403, 261064, 106874, 125997, 72520, 212642, 136490, 45504,
    175892, 107908, 136057, 215758, 212686, 44635, 229851, 211048, 13056, 36772, 72245, 161870,
    111007, 226543, 119727, 220349, 11658, 28887, 86150, 136730, 237271, 57631, 49740, 2960,
    251018, 49419, 211909, 96289, 215517, 101709, 80670, 95247, 129417, 214354, 58164, 231500,
    20171, 247729, 248086, 25708, 201106, 210057, 13179, 244367, 223695, 283743, 75452, 254072,
    115094, 277227, 262770, 87790, 223760, 223806, 86700, 146063, 90723, 97315, 234032, 194485,
    146123, 13488, 13546, 73840, 150938, 38357, 262791, 241181, 291056, 201404, 220700, 220089,
    44947, 59423, 13662, 257244, 278862, 292499, 205465, 166782, 266755, 252295, 240280, 235917,
    238755, 177842, 115422, 95474, 47148, 254928, 275525, 137273, 235992, 228685, 207503, 177926,
    260994, 168295, 266529, 14049, 281654, 14087, 278124, 177990, 236060, 286977, 95551, 290265,
    32105, 254097, 185250, 227345, 255012, 269212, 287000, 123656, 123707, 126736, 285829, 60320,
    157985, 196368, 150560, 155096, 263866, 196450, 172268, 107210, 279023]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 2, 1) (1, 0, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [107219, 153093, 264986, 185620, 280272, 217392, 182911, 115973, 252109, 202175, 5659, 126183,
    180824, 246527, 39242, 258713, 270356, 262281, 158415, 208215, 25932, 180848, 251464, 288949,
    275172, 15260, 255571, 224550, 74788, 224561, 238533, 290809, 185930, 213293, 188892, 169316,
    226294, 213363, 283646, 255153, 262610, 208438, 253148, 126770, 104004, 226305, 61498, 67924,
    258277, 271873, 153646, 279105, 234462, 104185, 124508, 215417, 248536, 292128, 128369,
    130904, 214682, 221497, 213530, 268481, 238350, 68031, 254317, 224791, 284551, 250654, 282872,
    208734, 104509, 247096, 227992, 6716, 220203, 247152, 281840, 158830, 23202, 268394, 40053,
    124767, 131112, 198000, 147918, 202712, 239406, 250046, 253342, 270468, 68199, 247286, 148084,
    110620, 40262, 153667, 16780, 42087, 283027, 138759, 261705, 209086, 131306, 29369, 209106,
    143785, 232514, 214737, 221650, 182128, 291356, 209165, 226910, 117499, 282672, 287085, 88260,
    257970, 29427, 217890, 127899, 33484, 287251, 71463, 267499, 258013, 117603, 174491, 262474,
    17087, 222820, 287940, 53117, 151353, 150165, 167680, 257333, 276233, 255639, 190112, 160351,
    199507, 156306, 83205, 168858, 222094, 213985, 96058, 53269, 109354, 246284, 91793, 179574,
    268847, 109367, 287090, 17522, 125382, 151002, 27117, 150887, 235033, 159456, 236812, 197245,
    278172, 261890, 287111, 205196, 105474, 108963, 107612, 205207, 74001, 287128, 285658, 23628,
    143863, 63386, 270930, 230830, 163556, 287701, 187305, 40971, 141716, 154381, 95869, 255656,
    155436, 41173, 95942, 53716, 139706, 23841]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 2, 1) (1, 0, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [39, 188526, 47240, 26158, 107636, 85, 100452, 70638, 96, 47436, 180267, 78344, 74843, 203649,
    107690, 181395, 70646, 35943, 47422, 7534, 176254, 64156, 88735, 210834, 18667, 68855, 47367,
    84612, 30305, 18600, 68864, 69175, 29652, 76466, 31334, 27235, 113321, 74023, 18886, 7636,
    53980, 100550, 8005, 106107, 160568, 83948, 18933, 27467, 126674, 121869, 111910, 64078,
    192592, 88812, 34402, 19824, 48281, 134988, 135055, 203794, 8615, 8531, 88770, 84643, 168516,
    53959, 48059, 19666, 1143, 54364, 190262, 1327, 45647, 71672, 54874, 74173, 216070, 257349,
    24541, 219016, 135103, 64445, 189110, 161246, 77167, 183759, 88376, 19717, 45496, 1448,
    189163, 100867, 180350, 181102, 33522, 198868, 211372, 7840, 570, 132932, 200364, 49014,
    20701, 93901, 25045, 176406, 111651, 194024, 800, 132773, 108155, 31631, 55844, 161505, 37630,
    151079, 69762, 181719, 37107, 149607, 152033, 145806, 96456, 80136, 50814, 176930, 3753,
    206975, 26446, 28059, 69282, 30536, 54497, 100724, 219505, 44350, 9388, 195489, 65156, 106622,
    113803, 55270, 87593, 1748, 187556, 56027, 56078, 176827, 128139, 260706, 1940, 35523, 42882,
    171982, 140684, 206643, 140235, 122108, 107855, 237249, 58596, 56810, 220402, 34538, 215132,
    204344, 210657, 80019, 195534, 102814, 220418, 50797, 96826, 181631, 57006, 161688, 136802,
    215175, 121008, 50476, 114104, 94447, 238604, 37359, 2801, 189307, 57205, 120462, 69646,
    168488, 47959, 118426, 100815, 48355, 966, 121942, 220355, 171497, 142179, 169947, 133123,
    55233, 119831, 113836, 235263, 152194, 150756, 34191, 119952, 56668, 101370, 21402, 65621,
    169441, 45990, 227128, 49187, 225363, 10237, 107838, 228881, 84745, 151965, 10880, 129135,
    109208, 188773, 96251, 50075, 3315, 50722, 198750, 258500, 37259, 231529, 120541, 132876,
    101785, 281679, 21809, 28734, 182579, 110121, 184351, 99152, 57272, 3762, 120663, 135591,
    96036, 129304, 220453, 201017, 89761, 223603, 58877, 240659, 233883, 93273, 90579, 218462,
    172931, 194477, 272700, 80832, 282050, 122947, 93354, 290435, 181235, 287181, 288714, 140967,
    13769, 278836, 273701, 248177, 262493, 75566, 288010, 238891, 91241, 287200, 229023, 213085,
    123783, 146896, 208051, 171770, 185743, 61065, 231909, 103604, 5914, 121632, 103916, 263098,
    158608, 70315, 258919, 15732, 284122, 165343, 251562, 174191, 213495, 237677, 213549, 273871,
    130938, 257789, 174262, 162890, 252647, 124717, 281492, 198684, 282084, 127694, 147947,
    215622, 243786, 230606, 52926, 284423, 265644, 160543, 225145, 253542, 198718, 186969, 282692,
    241999, 154390, 180141]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [33852, 18358, 78334, 23949, 42347, 212310, 132547, 100497, 160544, 24367, 83710, 53800, 24950,
    79176, 7429, 180304, 7450, 100426, 204510, 73539, 43664, 8890, 105841, 43894, 190430, 121549,
    210563, 64574, 200332, 47669, 100665, 189168, 101337, 19945, 238550, 24051, 1231, 134237,
    100795, 65434, 64945, 41357, 257095, 666, 181265, 606, 2264, 3110, 231007, 182325, 46611,
    112064, 129025, 49624, 188380, 77659, 247596, 140898, 130129, 202180, 193762, 138265, 127842,
    154006, 253462, 62917, 154174, 253665]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (7, 8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [33852, 32764, 78334, 234, 24367, 160544, 100497, 212310, 30822, 214252, 257095, 210978, 79176,
    36026, 78873, 73539, 43894, 216044, 64574, 100665, 189168, 4068, 46989, 69615, 100795, 1328,
    71790, 26511, 44135, 119753, 182325, 152212, 34496, 73681, 31659, 89434, 49624, 247596,
    130846, 104053, 147445, 164771, 138265, 285900, 124699, 268755, 127842, 277857, 154006,
    253462, 154174, 159368]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (7, 8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [33852, 32764, 18358, 78334, 42347, 53800, 26170, 160544, 212310, 7450, 204510, 18764, 43894,
    33996, 257095, 8814, 216044, 64574, 47669, 100663, 189182, 100241, 31474, 194036, 9779, 1328,
    64537, 1808, 36959, 182325, 87638, 193567, 86308, 49624, 21777, 161826, 131681, 66803, 140898,
    164771, 281452, 16260, 268755, 264432, 272530, 253462, 154174]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (5, 8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [33852, 18358, 42347, 63892, 132547, 53800, 160544, 100497, 24367, 83710, 18764, 183678, 210978,
    79176, 7450, 8890, 113159, 205769, 204510, 33996, 88883, 29845, 200332, 47669, 43664, 18683,
    134239, 1328, 190430, 121549, 216044, 740, 189182, 109405, 69354, 28369, 19945, 36959, 4068,
    66803, 64758, 1231, 64537, 65434, 109137, 203675, 210563, 666, 606, 100663, 176887, 194036,
    238550, 112064, 120968, 86295, 3352, 102842, 49624, 50447, 21777, 4129, 161826, 131681,
    140898, 130129, 173846, 130353, 292155, 143502, 138265, 268755, 154006, 272530, 62917, 154174,
    45389]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (5, 8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [32764, 39, 26158, 78334, 107636, 45670, 7534, 74843, 30319, 42372, 84612, 107761, 47367, 234,
    203663, 18600, 43583, 214252, 120482, 30343, 43894, 212310, 181395, 113321, 68864, 29652,
    88735, 53959, 176254, 7636, 69585, 192592, 8615, 78873, 169494, 176562, 88812, 176554, 47422,
    77449, 83948, 1448, 203794, 214287, 71790, 135103, 8531, 1143, 171442, 71664, 27576, 149185,
    800, 189110, 161246, 27869, 181102, 176406, 134988, 8814, 64574, 19666, 77167, 180346, 25045,
    100931, 36074, 257095, 31507, 31532, 216044, 100241, 69175, 211372, 194399, 71718, 20300,
    172843, 36102, 255816, 193998, 48281, 192635, 134823, 64954, 64526, 257349, 54929, 114755,
    247990, 172602, 206643, 69615, 100867, 215469, 106107, 69646, 30536, 107732, 111318, 199819,
    69084, 55061, 144313, 244557, 192766, 269111, 121942, 37630, 56027, 176827, 1808, 20539,
    169443, 101977, 20569, 10237, 28059, 100956, 69282, 73567, 949, 106535, 135272, 47959, 235523,
    219519, 1579, 211349, 199992, 9378, 49014, 135780, 56043, 184261, 119952, 2372, 260706, 45988,
    49187, 35523, 171982, 34322, 140684, 122108, 107855, 10923, 109208, 188773, 122136, 56810,
    49485, 233721, 177025, 34542, 210657, 102814, 86308, 220418, 50797, 181627, 101785, 176930,
    102858, 127922, 50837, 114104, 94447, 110120, 58736, 211478, 88216, 46989, 226775, 3931,
    114741, 92812, 47947, 118426, 19717, 64941, 48397, 966, 36501, 152194, 150756, 56078, 34191,
    119753, 21402, 114197, 206717, 79445, 132998, 36712, 182325, 49939, 55701, 9216, 225363,
    20001, 42882, 107838, 92647, 106727, 248019, 184105, 37107, 12057, 134562, 77548, 33063,
    77382, 114333, 204344, 3315, 50722, 198750, 80019, 195534, 11244, 152080, 133009, 37770,
    145375, 102268, 258500, 89434, 37259, 57006, 132876, 161688, 215175, 166398, 89550, 177166,
    177441, 136567, 96563, 183050, 2801, 189307, 69921, 247596, 235548, 101861, 3753, 114717,
    30988, 76405, 57272, 177367, 89761, 101897, 35735, 122599, 155485, 13154, 122779, 114911,
    85424, 28948, 272700, 154924, 256153, 282488, 59432, 192916, 13789, 283417, 248177, 205478,
    45003, 236016, 123295, 38513, 46243, 91241, 168695, 132446, 217492, 15653, 258919, 15696,
    281923, 124464, 147445, 15825, 279090, 251562, 174191, 263125, 134189, 164771, 257789, 186353,
    124699, 252647, 116982, 124717, 6765, 230408, 237150, 198684, 282084, 120354, 62153, 264432,
    280566, 285220, 246018, 277857, 268440, 62726, 284423, 271221, 160543, 98045, 186969, 17368,
    282692, 91712, 74823, 292518, 175427, 41158]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [85, 47240, 194, 45772, 7409, 96, 18667, 24051, 70646, 47436, 35943, 27218, 121869, 111910,
    30822, 18886, 94127, 88770, 210978, 7815, 126674, 100550, 8005, 30426, 36026, 92499, 45647,
    132773, 219016, 79176, 31627, 160568, 9865, 144162, 151079, 27235, 64078, 53980, 34402,
    190262, 19423, 8825, 189168, 96140, 195489, 65156, 152212, 132668, 215132, 31659, 56938,
    50476, 180633, 48059, 24541, 26446, 111649, 100795, 194024, 36435, 1328, 19342, 70833, 26511,
    44350, 200388, 35513, 56668, 101374, 1940, 228881, 10880, 37667, 20701, 73681, 57882, 102194,
    49624, 80136, 131681, 96927, 195753, 3762, 135591, 21159, 58877, 93273, 13240, 255770, 287181,
    13737, 278836, 75566, 177946, 208472, 130846, 82592, 174262, 162890, 239423, 147947, 243786,
    160289, 168150, 159368, 171395]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (7, 8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [30243, 180204, 23969, 47240, 23909, 111618, 105823, 45772, 7409, 18667, 18817, 24051, 131353,
    73520, 27218, 274469, 30822, 35941, 18887, 88770, 78805, 30426, 54461, 160551, 176216, 163698,
    135199, 85220, 44350, 144162, 76486, 64078, 24589, 100898, 70833, 129358, 195491, 65156,
    152212, 240754, 149572, 31659, 56938, 46642, 48059, 66206, 8424, 108113, 94665, 79145, 111649,
    92499, 32920, 19423, 19342, 200388, 113964, 220466, 151923, 73681, 200947, 132668, 69860,
    57882, 112284, 10346, 149494, 72616, 50476, 95271, 96927, 180633, 195753, 58877, 58911, 93273,
    220613, 13737, 157483, 75566, 59540, 178170, 204996, 147947, 230606, 156189, 189627, 117542,
    261823, 171395, 68734]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (7, 8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [70609, 180204, 203636, 26170, 111618, 105823, 183199, 18813, 64236, 188547, 255990, 274469,
    30822, 18887, 18817, 78805, 76486, 54461, 160551, 100898, 200174, 100829, 96115, 152212,
    34402, 26446, 54364, 190262, 8825, 85220, 49965, 88541, 240754, 72616, 129257, 180633, 203895,
    108113, 92499, 1328, 45708, 200388, 220057, 195491, 220466, 79671, 1940, 228881, 235577,
    49250, 83857, 200947, 69860, 57882, 112284, 10346, 149494, 42595, 95271, 77677, 172848,
    136292, 284319, 243063, 97289, 220613, 13737, 177788, 13774, 243402, 137759, 194733, 82592,
    220114, 179077, 74305, 255958, 179386, 261823, 253567, 68734]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (5, 8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [70609, 85, 188526, 47240, 26170, 35943, 96, 53800, 24051, 47436, 126674, 121869, 100550,
    111910, 18887, 18764, 135055, 274469, 7815, 45647, 100829, 219016, 27235, 160568, 53980,
    190262, 92499, 200174, 65156, 151079, 176218, 64078, 48059, 34402, 26446, 54364, 64537,
    132773, 140123, 88541, 87638, 235577, 10880, 50476, 211633, 78805, 183759, 194024, 1327, 1328,
    8825, 44350, 195489, 79671, 37968, 56668, 101370, 1940, 20041, 228881, 49250, 28181, 31659,
    102194, 120541, 50814, 136802, 46963, 238604, 3762, 135591, 129304, 243063, 181235, 287181,
    278836, 75566, 238891, 130846, 284122, 174262, 162890, 268755, 147947, 215622, 160289, 250842,
    225145, 86981]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (5, 8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [32764, 188522, 26158, 70609, 78334, 180204, 26170, 105821, 107636, 203636, 53800, 68814, 74843,
    183199, 96004, 107761, 188547, 120482, 43894, 43583, 78798, 18600, 176218, 29652, 7815, 7636,
    215719, 113321, 43644, 69585, 1448, 200174, 230961, 210635, 172843, 100829, 190430, 18887,
    78805, 19002, 77449, 211372, 94683, 151672, 94626, 8531, 34402, 25045, 71718, 36297, 176554,
    94695, 214287, 54364, 171442, 194399, 113664, 8138, 274469, 18766, 26446, 28059, 73567, 36102,
    68995, 139800, 8814, 96115, 192635, 190262, 1328, 54497, 800, 140123, 219520, 69282, 64537,
    64954, 8825, 8304, 19790, 260954, 166142, 1940, 88541, 42882, 80308, 140684, 88216, 112386,
    100867, 100099, 100931, 45708, 46837, 235523, 244557, 1579, 121942, 76297, 9388, 220466,
    79671, 37968, 140598, 56027, 184261, 56078, 56668, 1808, 48641, 142627, 20001, 20041, 92647,
    87638, 10285, 49994, 10923, 56282, 240754, 205981, 204346, 86308, 89434, 166047, 181631,
    50814, 122184, 281679, 94447, 99853, 21992, 229749, 85290, 12678, 226775, 50512, 149754,
    200283, 106535, 135274, 47947, 966, 145021, 190520, 55402, 149264, 135650, 211349, 233682,
    135694, 152194, 65621, 182325, 49939, 228881, 92595, 34322, 159861, 129135, 107855, 190601,
    109208, 188779, 50075, 83871, 79901, 106831, 220402, 134562, 12943, 2551, 94408, 111416,
    102784, 11244, 152080, 133009, 102194, 108653, 119388, 112286, 21777, 282260, 42649, 182579,
    96563, 2801, 189307, 89612, 21956, 57353, 70064, 142939, 70108, 57460, 145221, 94478, 235617,
    194309, 219739, 261164, 243063, 38177, 216999, 169016, 146164, 183210, 255770, 149799, 91017,
    272400, 13789, 223871, 123161, 38470, 100184, 262493, 268888, 236016, 38517, 46243, 222606,
    166224, 226809, 155718, 45034, 244886, 172992, 282840, 194733, 241594, 162599, 224738, 239194,
    241766, 174262, 124717, 6765, 74305, 265440, 198684, 147982, 215620, 275841, 138625, 276860,
    104905, 202861, 292537, 40397, 255958, 249761, 213906, 84549, 280737, 179887, 252027, 172505,
    159667, 193210]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [39, 85, 96, 27205, 210525, 7534, 107690, 176254, 47367, 68864, 121869, 100550, 181395, 192592,
    88812, 120559, 8615, 47422, 106107, 160568, 45647, 71664, 88735, 53959, 53980, 19717, 132773,
    47669, 35598, 92628, 257349, 69762, 181102, 48281, 134988, 219016, 161246, 64078, 69615,
    33996, 69646, 77167, 176279, 92499, 48355, 135103, 113663, 65156, 55701, 206637, 206643,
    10880, 20701, 34542, 50797, 211633, 35943, 215469, 176406, 41357, 55072, 55844, 45910, 219505,
    192766, 27886, 135780, 151079, 150756, 34191, 260706, 10237, 194036, 107838, 171982, 56810,
    166378, 162060, 88191, 33063, 50722, 210657, 198750, 102814, 225403, 220418, 132876, 136802,
    176934, 46963, 177441, 66803, 136567, 238604, 3753, 129304, 89761, 282050, 143021, 278836,
    38541, 238891, 132446, 15653, 258919, 15732, 284122, 165343, 164771, 257789, 281452, 281492,
    268755, 127694, 147947, 264432, 160289, 232506, 99585, 272530, 62726, 86981, 284865, 68720]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [39, 134922, 24932, 108088, 234, 111618, 7534, 160551, 88304, 83705, 64236, 68864, 30343,
    181395, 18813, 8615, 88812, 53959, 76486, 192592, 45649, 169494, 47422, 176254, 42801, 181102,
    71790, 68848, 69646, 88735, 215469, 36074, 134988, 69615, 193998, 77167, 107732, 92499,
    161246, 85220, 247990, 280924, 9911, 56043, 176827, 10211, 49965, 231415, 235577, 210657,
    50797, 180633, 46989, 3931, 100956, 949, 134823, 113663, 192766, 114148, 220057, 195491,
    135780, 150756, 164293, 260706, 109927, 10237, 142417, 35523, 173417, 84750, 212421, 184105,
    56810, 152285, 112003, 34542, 3315, 50722, 102814, 220418, 207087, 11307, 49637, 149494,
    176934, 95271, 177441, 114106, 3753, 41766, 58784, 89761, 284319, 283417, 38541, 132446,
    15653, 258919, 15696, 191867, 202471, 165968, 257789, 220114, 120354, 251086, 264432]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [85, 18501, 134922, 24932, 27205, 108088, 111618, 195, 160551, 83705, 47510, 43649, 42801,
    18813, 43083, 85546, 47483, 121869, 85927, 54246, 127054, 68848, 43725, 192592, 128034,
    100452, 76486, 134904, 19684, 1364, 33225, 188254, 64354, 19203, 35598, 95982, 69615, 1289,
    79222, 85650, 41357, 252821, 219014, 252522, 114148, 280924, 94116, 1266, 189862, 176406,
    107732, 100784, 128519, 165231, 113663, 195480, 131602, 242270, 9911, 128089, 164293, 10211,
    10237, 231415, 173417, 118554, 84750, 180633, 7653, 48301, 19158, 92499, 65434, 227067, 44056,
    214415, 150756, 144966, 119753, 109927, 112003, 162060, 21600, 50157, 114095, 3352, 11307,
    96489, 3520, 176934, 177441, 41766, 43299, 172770, 214492, 58784, 284319, 154909, 152538,
    38541, 99515, 76951, 230867, 172218, 130860, 52151, 61631, 191867, 165339, 165968, 259318,
    138477, 120354, 251086, 217832, 264432, 62667, 272530, 117595, 86981, 118156, 68720]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [33852, 18358, 39, 23918, 7450, 85, 176254, 43664, 85546, 100550, 35598, 47422, 204510, 47510,
    54246, 100452, 47669, 107690, 190399, 160568, 76486, 8890, 252522, 113663, 47483, 165231,
    135103, 189110, 118554, 206643, 64078, 7653, 19684, 33996, 21211, 19838, 26278, 176279, 48355,
    151079, 57749, 119753, 101223, 10237, 107838, 231415, 206637, 10880, 200793, 28627, 11307,
    136802, 177441, 264720, 165968, 16260, 268755, 265134, 127694, 138477, 160289, 242965, 153848,
    99585, 272530, 284865, 68720]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [33852, 39, 188526, 18358, 47240, 180204, 42347, 26170, 107636, 53800, 203636, 63892, 85, 47422,
    74843, 7450, 176254, 68814, 100452, 204510, 176205, 183678, 31334, 47436, 69175, 47367,
    190399, 107690, 53980, 100550, 7752, 64078, 18683, 27474, 88812, 160568, 18764, 190430,
    203802, 27672, 19824, 106107, 1328, 100829, 18886, 189110, 34402, 64926, 182511, 666, 24349,
    74173, 29845, 216070, 47669, 35598, 78805, 33996, 26446, 47947, 190262, 8890, 131526, 100663,
    189182, 100867, 54364, 100724, 205769, 216044, 8814, 135103, 8825, 26278, 180350, 198868,
    118426, 189163, 109405, 233763, 133967, 113803, 69762, 206637, 80308, 140684, 131681, 66803,
    1289, 168488, 30536, 100099, 183759, 192635, 54497, 46837, 966, 203675, 187533, 169590,
    109589, 169947, 28369, 55233, 65560, 101165, 187556, 1808, 182325, 48641, 142627, 42882,
    198453, 107838, 9779, 10880, 161606, 161629, 151510, 69893, 96456, 181631, 21777, 50814,
    136802, 281679, 177441, 102359, 182579, 187620, 47064, 189307, 3753, 88216, 215469, 77167,
    176406, 100815, 211372, 48355, 45708, 64537, 45496, 113664, 65434, 142179, 49014, 151079,
    150756, 56078, 56668, 56700, 65621, 1940, 225363, 189779, 194036, 20041, 228881, 159861,
    129135, 107855, 190601, 20701, 237249, 220402, 21600, 11071, 3315, 114076, 210657, 12995,
    215136, 28627, 145806, 120968, 152125, 3352, 102194, 56422, 102268, 220418, 96826, 80136,
    120541, 215175, 58063, 74217, 108322, 21809, 10416, 238604, 2815, 99867, 58249, 110121, 57213,
    3762, 120663, 129304, 120462, 181333, 149754, 211633, 133860, 50943, 229023, 152871, 120718,
    246658, 213085, 130353, 280458, 282378, 271316, 178505, 185743, 39286, 124077, 73140, 237599,
    25964, 103916, 261577, 237690, 6279, 273871, 143502, 241766, 281452, 16260, 174262, 131040,
    268755, 265440, 147947, 251653, 215620, 232506, 242965, 249761, 99585, 272530, 160543, 225145,
    281640, 53225, 108925, 117889, 93703, 218127, 258177, 287959, 263282, 274604, 125605]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26158, 23918, 70638, 78336, 160544, 74673, 132547, 74023, 24367, 35943, 70646, 27467, 100426,
    43664, 192592, 76464, 7636, 194024, 203649, 27235, 100497, 7840, 113159, 168516, 200332,
    200364, 118554, 48059, 134239, 18933, 69354, 19945, 181719, 64758, 83948, 69632, 181102,
    48281, 1327, 570, 210563, 606, 55270, 235263, 10237, 171982, 205804, 86295, 4129, 99152,
    140898, 130129, 123783, 173846, 265169, 61065, 51852, 158608, 186036, 130938, 127150, 256786,
    138265, 233498, 124717, 281492, 243786, 209189, 154006, 290580]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [26158, 70638, 78336, 35893, 74023, 88735, 68864, 35943, 192592, 27235, 194024, 84643, 8531,
    76466, 7636, 84612, 77449, 83948, 69076, 7840, 30383, 168516, 200364, 134239, 18933, 87407,
    161246, 181719, 195534, 69646, 181102, 48281, 1327, 1448, 570, 210563, 36628, 69354, 260706,
    10237, 171982, 206643, 80019, 93901, 50797, 132876, 176930, 99152, 89761, 140898, 35735,
    181955, 173026, 123783, 173846, 5422, 158180, 61065, 130938, 257789, 124717, 281492, 243786,
    264432, 255958, 253462, 68720]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [105821, 23918, 35893, 78336, 95982, 180245, 43664, 142099, 47483, 76466, 35468, 7636, 118554,
    64758, 77449, 30383, 74869, 100834, 74417, 113321, 7653, 1424, 113159, 165231, 252522, 214415,
    49084, 19684, 69646, 69282, 135780, 119753, 20001, 25276, 240754, 149284, 220510, 155545,
    37327, 183650, 140898, 136766, 115773, 244403, 123779, 158180, 60944, 61065, 208566, 264720,
    165968, 164770, 124717, 74305, 138477, 255958, 258792, 253462, 83176, 17586, 290580, 68720]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [23918, 47338, 70638, 32768, 160544, 74673, 43664, 76464, 35943, 95982, 19609, 181462, 68855,
    142099, 27235, 35468, 106513, 108122, 69084, 74869, 168516, 19945, 7653, 64758, 8954, 134239,
    113159, 210563, 214415, 181719, 19684, 21211, 69632, 1424, 18933, 570, 606, 165231, 235263,
    56057, 49084, 205804, 200744, 149284, 220510, 86295, 110065, 183650, 140898, 136766, 58587,
    123783, 173846, 158182, 15143, 158608, 208566, 264720, 257789, 74305, 243786, 255958, 234771,
    213857, 253462, 290580]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [32764, 78334, 180204, 26158, 78316, 111618, 134857, 108088, 134922, 68896, 182292, 160551,
    107761, 43583, 200051, 33197, 18887, 134904, 96004, 18592, 24043, 88704, 43894, 105949, 78805,
    94599, 204532, 76486, 18813, 64236, 172843, 79057, 7933, 222102, 199255, 255990, 154560,
    73643, 214267, 8138, 225961, 135068, 68995, 26378, 76280, 94626, 242815, 27578, 160884,
    214287, 252821, 274469, 8531, 183876, 65028, 161246, 108223, 211189, 100557, 30426, 225977,
    181507, 79113, 54461, 27509, 180370, 31532, 8500, 89146, 220240, 94744, 70793, 25014, 107732,
    949, 192592, 181102, 71718, 43088, 274485, 48321, 26442, 199817, 64954, 105994, 100931, 1448,
    32858, 100898, 92564, 54492, 70810, 111318, 134823, 118426, 69585, 1081, 54356, 135274, 47947,
    100771, 69615, 108113, 92499, 32922, 194399, 41586, 84970, 96023, 192635, 106535, 69084,
    96115, 78394, 166356, 190520, 168568, 235523, 85220, 244557, 1579, 41416, 181663, 121942,
    206038, 248010, 131602, 242270, 84678, 79671, 184261, 119753, 135420, 66210, 80278, 85986,
    132600, 79629, 184209, 36501, 9423, 235262, 152194, 44135, 56078, 79439, 34191, 205368, 71067,
    212588, 109927, 127587, 20569, 184496, 49187, 92647, 188300, 74475, 9842, 195491, 56027,
    19796, 1902, 37009, 87224, 35523, 26773, 55303, 256051, 9316, 56735, 89177, 160665, 212341,
    49240, 184105, 135943, 37667, 246455, 190207, 240754, 121717, 121566, 87476, 50642, 134560,
    11074, 114333, 28538, 184433, 110149, 96595, 195780, 184558, 210019, 58384, 12678, 11630,
    199351, 58784, 150527, 46989, 34762, 154851, 232981, 49759, 25653, 65100, 220466, 36691,
    206717, 36712, 49965, 28385, 71081, 37054, 144462, 33702, 239829, 199951, 33044, 10923, 21560,
    83857, 49419, 50094, 89895, 162060, 84037, 200947, 233647, 120905, 50722, 129184, 34581,
    92966, 92984, 223510, 152402, 215517, 215138, 193655, 2574, 193570, 106874, 11244, 28677,
    108653, 118586, 89434, 135954, 36758, 49610, 135985, 89451, 194050, 96489, 96527, 95271,
    212465, 12437, 114106, 231481, 41750, 31722, 106936, 44646, 216096, 2801, 129257, 238503,
    129445, 57360, 72725, 20995, 90236, 249902, 72761, 70064, 229248, 173464, 226648, 145221,
    67023, 207046, 198501, 72272, 87734, 88216, 67118, 84866, 66156, 177246, 84713, 35753, 22270,
    155614, 151965, 239849, 106785, 173192, 89868, 92868, 169799, 189272, 258117, 30020, 131969,
    156953, 2581, 133009, 155545, 190297, 21678, 212626, 114622, 57006, 10346, 149494, 136505,
    282268, 11326, 166398, 102858, 109550, 142878, 131720, 72078, 57136, 2860, 188834, 37397,
    21924, 195656, 31750, 28783, 108688, 69921, 192834, 190333, 133720, 187743, 44757, 11612,
    94478, 38038, 109844, 3817, 112381, 177367, 34792, 101897, 260118, 223603, 58877, 210089,
    269333, 80778, 240957, 282985, 252228, 273157, 282993, 184717, 90600, 182639, 184767, 145991,
    284319, 13308, 235321, 146039, 191080, 175059, 261164, 243063, 4376, 204761, 133339, 287294,
    260189, 115232, 13404, 129684, 254828, 278933, 157240, 284564, 261213, 292556, 162251, 273177,
    291056, 201404, 191218, 229370, 287319, 170442, 220715, 235842, 288364, 128260, 266161, 13722,
    201446, 123101, 248162, 22403, 13803, 137184, 212058, 199101, 228670, 217072, 285678, 97547,
    173683, 123295, 259173, 75597, 91093, 201643, 84235, 226140, 292572, 268022, 274738, 217105,
    141081, 276612, 201697, 206116, 38619, 97724, 137529, 222259, 226962, 257515, 59945, 97817,
    155747, 75621, 157815, 168691, 132224, 282514, 269894, 137759, 201888, 123611]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 2, -1) (1, 0, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [232098, 61479, 104004, 213429, 217492, 156083, 61569, 258277, 271858, 113066, 124464, 225581,
    162666, 284760, 252476, 261631, 263115, 263125, 250654, 165044, 6617, 104509, 138314, 124699,
    39946, 237769, 116980, 220114, 124717, 162924, 6765, 292585, 240448, 174315, 228016, 111064,
    289701, 265291, 182952, 264762, 68195, 189054, 186565, 138649, 158919, 217793, 188075, 270882,
    271940, 23366, 62335, 202861, 269717, 133648, 121709, 230576, 272333, 250809, 32476, 16925,
    167595, 40400, 255958, 233171, 210494, 30777, 120413, 73393, 276743, 273063, 225646, 262497,
    93472, 62633, 153988, 198275, 62726, 76732, 274945, 53083, 192284, 204379, 154075, 203116,
    35149, 254169, 242632, 91637, 225494, 148470, 83145, 221789, 159308, 194654, 179514, 190112,
    275427, 143863, 280737, 156340, 63469, 172632, 40845, 94084, 141661, 287701, 244702, 228862,
    239672, 53514, 87135, 267172, 159667, 98530, 154414, 181171, 151421, 139568, 68734, 155436,
    139633, 174833, 180147]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 2, -1) (1, 0, 1)
  c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 2, -1) (1, 0, 1) (c22c0
  ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [39, 30243, 7305, 35363, 23909, 23969, 105823, 64, 7292, 42386, 42372, 7534, 53821, 30343,
    142118, 30822, 74843, 43124, 68895, 18817, 214252, 18531, 29653, 134932, 24153, 88735, 188541,
    7610, 68864, 24511, 181395, 85575, 176216, 24015, 24589, 169494, 176562, 8814, 107676, 71664,
    8615, 35990, 180511, 246005, 149185, 176554, 113321, 193998, 48397, 88770, 94137, 47718,
    192608, 106220, 171442, 176295, 108101, 176254, 69175, 66206, 93820, 25045, 94665, 1048,
    134988, 209781, 120482, 77449, 30536, 127198, 212168, 56559, 215469, 77167, 100956, 54584,
    106548, 36074, 36102, 9339, 1089, 64774, 79145, 220030, 36562, 144946, 220057, 101977, 95359,
    237271, 31006, 1143, 69282, 1385, 100815, 142389, 176662, 45921, 211349, 129358, 56043,
    120511, 176827, 20539, 164617, 200928, 79445, 128774, 152212, 10237, 235577, 34322, 110944,
    65750, 166378, 152285, 107873, 184397, 177025, 50175, 28021, 149600, 174961, 56938, 37770,
    66825, 46642, 180633, 37454, 195753, 2927, 50512, 11755, 72824, 222926, 155485, 92812, 211903,
    73567, 194024, 27605, 222018, 200388, 46590, 128971, 19978, 200568, 132998, 101055, 182325,
    55701, 260706, 151923, 65019, 48735, 173417, 171982, 49988, 190761, 42553, 184123, 246542,
    92839, 162037, 69465, 112003, 12057, 233721, 89264, 114292, 77548, 129166, 56338, 89925,
    57882, 57888, 128157, 198750, 195520, 168653, 102814, 72472, 220418, 166047, 112284, 181627,
    56989, 129400, 72616, 127922, 50837, 20895, 72640, 102413, 231500, 77677, 101861, 120083,
    76405, 11658, 58812, 28887, 107016, 200995, 226775, 89761, 41862, 108502, 273355, 215969,
    283743, 272690, 154924, 223806, 80900, 223812, 278238, 256153, 90760, 80952, 220613, 38357,
    256484, 220089, 257244, 292499, 164731, 177761, 13737, 266755, 252295, 59432, 283417, 217051,
    47148, 254928, 205478, 45003, 236009, 146340, 213006, 38513, 46243, 284078, 238957, 130050,
    5228, 157887, 241594, 15653, 258919, 82221, 147445, 150658, 281197, 104185, 248536, 268394,
    104599, 143603, 236425, 198684, 283190, 209086, 156189, 285220, 192151, 189627, 247915,
    221650, 68398, 287251, 117542, 193527, 284423, 179386, 291415, 17285, 186969, 160350, 98092,
    248812, 41158, 125731, 264173, 274056, 63753]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 4, -1) (1, 0, 1) c23 =
  m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [107636, 45772, 18667, 131353, 7409, 84612, 121802, 88752, 212310, 73520, 203663, 43609, 24103,
    106003, 47367, 85605, 88790, 27218, 69251, 69646, 163698, 189110, 172602, 47422, 180346,
    28313, 139952, 269111, 206643, 35941, 36036, 180449, 131805, 203794, 19423, 800, 144313,
    25172, 149572, 69860, 210657, 94447, 58736, 56525, 92549, 884, 176406, 48281, 111649, 19717,
    132801, 20300, 135199, 44350, 211399, 144162, 135780, 83993, 20588, 141951, 266677, 56810,
    94376, 132668, 152304, 145375, 96511, 46968, 3647, 96900, 96927, 80264, 3931, 201155, 278862,
    75566, 178170, 251048, 15825, 6842, 175781, 168790, 17102]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (7, 8, -1) (1, 0, 1) c24 =
  m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [193373, 31149, 24932, 45772, 18667, 131353, 7409, 121802, 64173, 18632, 31121, 8662, 73520,
    203663, 113467, 69250, 69632, 800, 75073, 27218, 161282, 33928, 180346, 7808, 163698, 216071,
    135648, 35941, 54002, 28059, 45691, 36412, 48370, 28313, 176319, 42424, 73771, 144313, 176887,
    56290, 69860, 94447, 212310, 54952, 111649, 19159, 150736, 20300, 74968, 135199, 44350,
    211399, 280924, 77467, 112207, 128089, 10187, 83993, 69802, 132668, 66625, 152304, 152049,
    66766, 145375, 50819, 96511, 150783, 96927, 142895, 114695, 56517, 28948, 38134, 207318,
    75566, 251048, 165771, 15825, 147564, 104737, 182751, 262474, 17102, 175644]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (7, 8, -3) (1, 0, 1) c25 =
  m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [193373, 31149, 24932, 131353, 73520, 26170, 188547, 8662, 203636, 68848, 83673, 85779, 27218,
    69251, 75073, 183199, 35469, 1289, 161282, 45691, 200283, 71592, 139952, 128034, 168527,
    73771, 48301, 48370, 28313, 42424, 135648, 211399, 25172, 49026, 161369, 149572, 69862, 1266,
    54952, 183294, 54002, 36412, 184011, 140478, 280924, 77467, 112207, 256385, 1940, 122442,
    83993, 69802, 120021, 189958, 50303, 177040, 96407, 66766, 58001, 96511, 150783, 46968,
    122551, 96900, 142895, 114695, 58490, 72812, 12876, 166515, 229342, 201155, 38164, 260982,
    168029, 52151, 147564, 104737, 215450, 182751, 117595, 17102, 230734, 194343]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (5, 8, -3) (1, 0, 1) c26 =
  m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [107636, 24932, 121802, 183199, 212310, 88752, 43609, 26170, 203636, 203663, 24103, 188547,
    7617, 85779, 68848, 69646, 800, 69251, 45691, 163698, 203794, 172602, 36036, 180346, 200174,
    139952, 280924, 35941, 180449, 131805, 113507, 144313, 135648, 77467, 25172, 10211, 69860,
    210657, 94447, 56525, 3931, 54952, 83948, 884, 128059, 176406, 183759, 48281, 20300, 211399,
    230857, 1940, 122442, 112887, 56810, 120021, 3975, 50303, 3352, 145375, 3647, 96900, 244367,
    282488, 177788, 100184, 282840, 243402, 153584, 147564, 6842, 17102, 205909]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (5, 8, -1) (1, 0, 1) c27 =
  m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [39, 193373, 31121, 68791, 23865, 23909, 74662, 31149, 23969, 64, 78696, 142118, 42372, 73520,
    24932, 111874, 41284, 193251, 18817, 85779, 64173, 176216, 83673, 68864, 29653, 189639,
    181395, 134780, 85592, 78827, 53991, 7561, 27218, 93879, 8662, 64310, 105914, 193998, 161282,
    111637, 78373, 168527, 1089, 176319, 42424, 223089, 94728, 169494, 94665, 47698, 209781,
    216071, 759, 214252, 24015, 69250, 79222, 88770, 96084, 111946, 88837, 192608, 176254, 171452,
    168495, 48370, 32812, 144887, 134988, 166095, 135012, 108101, 88735, 28313, 128034, 71002,
    73771, 183199, 54952, 100815, 8102, 79029, 165406, 211399, 211349, 1143, 54002, 45691, 79145,
    48262, 54576, 54497, 24589, 151043, 215483, 184011, 150428, 200388, 77467, 10187, 256385,
    20257, 87350, 100956, 194024, 106353, 36412, 64941, 45912, 144946, 131675, 220057, 233682,
    49026, 160477, 3190, 20539, 200568, 101055, 173390, 144447, 36986, 101977, 176887, 48735,
    161369, 154612, 12057, 69491, 50175, 69862, 57888, 174961, 66625, 168653, 49530, 56942,
    272623, 58001, 80512, 96511, 57096, 43255, 195753, 2927, 72824, 211903, 29948, 48007, 1048,
    69238, 72340, 219492, 77199, 142389, 45921, 280924, 128971, 176788, 72010, 112028, 56093,
    131566, 166142, 200928, 79445, 132998, 151923, 83993, 206737, 173417, 49988, 161468, 184123,
    87671, 166378, 169782, 69465, 101667, 102033, 94354, 220510, 114286, 89264, 177025, 12112,
    89925, 203853, 198750, 195520, 201050, 120939, 152049, 110970, 102784, 145692, 169427, 177040,
    66766, 72472, 76500, 46088, 166047, 80670, 112284, 181627, 171528, 129400, 150783, 127922,
    140313, 46141, 3665, 46642, 122703, 77677, 172917, 142895, 114695, 26883, 240768, 26703,
    10561, 149745, 72812, 237267, 204720, 271426, 215969, 292298, 181772, 201221, 281000, 223812,
    256153, 80952, 220613, 260982, 220626, 38357, 170408, 177761, 13737, 269365, 205495, 289481,
    236009, 45595, 218745, 130816, 258917, 52151, 147564, 247073, 117043, 104737, 156189, 121523,
    159110, 192151, 192176, 215450, 283880, 156240, 168150, 153940, 287251, 279695, 193527,
    213873, 194343, 160350, 180100, 105655, 105675, 258436, 105683, 254734, 108443, 18275]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 4, -3) (1, 0, 1) c28 =
  m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [30243, 30343, 131353, 18667, 29637, 7305, 121802, 45772, 203636, 7409, 7461, 7534, 30822,
    203663, 181478, 188541, 93820, 8615, 112903, 176562, 74843, 24511, 29707, 113321, 120482,
    69632, 94137, 163698, 149187, 800, 33928, 68895, 7610, 220030, 134973, 8814, 119286, 152304,
    96927, 105823, 268, 150241, 68957, 111649, 212170, 144313, 44350, 176662, 211249, 65019,
    69802, 258988, 114292, 77548, 102814, 220418, 66825, 102413, 95359, 273355, 177607, 257244,
    207400, 205478, 165771, 242189, 147445, 268394, 104599, 53005, 262468, 175644, 240051, 41158]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (7, 8, -5) (1, 0, 1) c29 =
  m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [30243, 30343, 206316, 131353, 29637, 100491, 121802, 45772, 30822, 18667, 181478, 7461, 131366,
    246, 74678, 105823, 29707, 180448, 48301, 258971, 54218, 134879, 268, 69632, 85214, 206382,
    43146, 47687, 212170, 176562, 8814, 33928, 190388, 24223, 176802, 150241, 135314, 7681, 68957,
    19159, 134973, 27641, 108142, 154529, 113976, 69802, 266686, 119286, 114292, 77548, 152304,
    166119, 220418, 20834, 132682, 229736, 102413, 3894, 273355, 229342, 157124, 162218, 177607,
    165771, 242189, 268394, 138434, 53005, 94049, 117595, 240051, 41158]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (7, 8, -7) (1, 0, 1) c30 =
  m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [206316, 29637, 43542, 100491, 7305, 131366, 203636, 121919, 26170, 29671, 7461, 121802, 246,
    113467, 181478, 74678, 7697, 200174, 206382, 33975, 48301, 206444, 258971, 43146, 47687,
    188547, 190388, 188541, 108071, 24121, 36117, 1289, 85214, 94137, 113874, 112003, 173473,
    95359, 33996, 183294, 135314, 68957, 180448, 26361, 19717, 71839, 133939, 36570, 161445,
    192664, 113976, 176802, 136429, 212391, 266686, 84750, 225590, 152304, 80088, 95155, 49637,
    20834, 198763, 170029, 214492, 3894, 229342, 157124, 160130, 165769, 242189, 208527, 165968,
    268394, 278503, 117595]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (5, 8, -7) (1, 0, 1) c31 =
  m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [30243, 131353, 7305, 26170, 203636, 7461, 188541, 188547, 7534, 30822, 74678, 47687, 134932,
    48301, 74843, 113321, 7610, 1289, 85214, 94137, 113874, 190388, 180448, 220030, 27605, 8814,
    161445, 192664, 176802, 77548, 95359, 33996, 183294, 27641, 108142, 21255, 83850, 122618,
    84750, 258984, 225590, 112003, 102814, 220418, 102413, 37454, 56484, 3894, 229342, 223806,
    160130, 143061, 241624, 242189, 147445, 268394, 182751, 117595, 98092]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (5, 8, -5) (1, 0, 1) c32 =
  m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [193373, 31135, 7305, 23909, 74662, 31149, 26170, 78, 203636, 195, 73520, 74843, 24932, 111874,
    83673, 214252, 100565, 53900, 47510, 84626, 188547, 246, 176216, 24015, 134932, 88744, 106002,
    18817, 26266, 68864, 113321, 53991, 108071, 7561, 193998, 88735, 188541, 200174, 8662, 88770,
    47698, 226727, 180283, 190388, 47687, 111637, 125790, 42424, 169494, 176254, 215469, 7697,
    85779, 35469, 74678, 106220, 85214, 94683, 226945, 85650, 142376, 128034, 53959, 69250,
    100956, 65434, 94137, 225938, 8102, 43934, 73771, 189838, 118287, 183199, 26448, 171452,
    54497, 64629, 48370, 88837, 229709, 33537, 134780, 45691, 79222, 48301, 28313, 135012, 54246,
    29815, 192608, 189143, 33996, 183294, 106353, 71839, 79031, 215483, 41471, 177021, 1143,
    77449, 54002, 48007, 84988, 1289, 168495, 180448, 194024, 211373, 24589, 108142, 113874,
    154603, 45921, 211397, 128089, 256385, 136429, 1940, 128774, 85189, 189862, 24960, 48262,
    36412, 151043, 180433, 165406, 184011, 45912, 195482, 144946, 192664, 56089, 166142, 3190,
    79445, 173390, 66429, 151923, 83850, 122618, 84750, 174928, 50062, 154612, 169782, 12057,
    107873, 173473, 12112, 50175, 120021, 149600, 69862, 272623, 95155, 181631, 218337, 74159,
    135553, 21040, 220544, 84127, 22109, 95359, 38055, 54997, 26361, 64537, 27641, 135436, 200388,
    66275, 280924, 77467, 260083, 176788, 176802, 57720, 131566, 132998, 1922, 89096, 113224,
    212391, 222187, 80308, 87671, 225590, 162037, 57827, 112003, 108608, 220510, 21600, 192718,
    114095, 49530, 110970, 151505, 102784, 169839, 66766, 72472, 177082, 49637, 101731, 58666,
    129400, 3556, 140313, 76399, 46141, 122703, 96906, 2868, 24876, 77694, 142895, 188392, 28839,
    66955, 136851, 229755, 114514, 247729, 58754, 214492, 28887, 90375, 76622, 56484, 26531,
    10561, 246135, 231608, 238734, 204720, 271426, 166515, 122831, 229342, 157124, 160127, 263659,
    223806, 160130, 13470, 146164, 281036, 184911, 175384, 204835, 168029, 262493, 205495, 172693,
    226125, 99494, 162607, 241624, 258917, 130860, 147564, 190078, 117043, 74309, 61968, 198664,
    202650, 40020, 198684, 283198, 253314, 243795, 43358, 292598, 43388, 138759, 183239, 186675,
    121523, 117345, 229155, 283880, 285265, 186755, 156240, 73428, 76714, 117595, 17102, 194343,
    276817, 76443, 42269, 139452, 180100, 105655, 105675, 287717, 264954, 258436, 279778, 95913,
    282253]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 4, -3) (1, 0, 1) c33 =
  m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [23865, 68791, 23969, 43649, 18531, 41243, 64173, 30409, 78827, 131366, 43146, 142118, 27605,
    209781, 94728, 149185, 168527, 7610, 43047, 54952, 20257, 94665, 220030, 54576, 1048, 96084,
    176319, 85173, 126832, 85592, 211903, 1089, 33556, 69282, 134988, 71002, 8814, 83993, 173417,
    56942, 220140, 142939, 136219, 229727, 219492, 87436, 142389, 65106, 76297, 46590, 128971,
    200568, 101055, 10187, 49988, 188825, 69482, 101667, 57888, 168653, 152049, 76500, 166047,
    96511, 72640, 46642, 128162, 93132, 26883, 56457, 136234, 240768, 72824, 170137, 215969,
    233898, 201221, 223812, 80952, 220613, 220626, 170408, 177761, 289481, 218745, 165769, 147445,
    258741, 169030, 268394, 46906, 258603, 245891, 192151, 287251, 117712, 98092, 163491, 181388,
    125731]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 8, -5) (1, 0, 1) c34 =
  m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [47223, 18331, 23880, 23865, 68791, 27182, 23969, 206316, 64173, 33975, 7461, 78827, 78373,
    41243, 121454, 94728, 168527, 43542, 135312, 96084, 134988, 85173, 759, 74914, 36117, 211903,
    20257, 94665, 54576, 71002, 43810, 69491, 126832, 1089, 54952, 198879, 128730, 1329, 69238,
    133939, 65106, 194975, 161445, 131675, 113976, 101055, 223470, 10187, 113236, 75135, 188825,
    101667, 76500, 80088, 162072, 166047, 20834, 198763, 96511, 189985, 56457, 240768, 28300,
    72824, 215969, 233898, 272667, 201221, 170408, 177761, 13737, 130816, 165769, 208527, 260912,
    16900, 17991]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 8, -7) (1, 0, 1) c35 =
  m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [47223, 18331, 68791, 47241, 27182, 18531, 43649, 206316, 63957, 41243, 33975, 7461, 78827,
    70830, 219014, 30409, 121454, 165217, 168527, 96067, 135312, 96084, 200269, 45649, 54714,
    29671, 36117, 48196, 69280, 1329, 195467, 56329, 215491, 181231, 165557, 126832, 48274,
    198879, 128730, 85670, 229727, 133939, 87436, 113976, 49051, 10187, 75135, 212592, 188825,
    114258, 112075, 162072, 96511, 46968, 145421, 169880, 189985, 69523, 99223, 28300, 72824,
    34803, 170137, 122876, 272667, 175072, 170408, 173672, 177761, 252295, 292609, 165769, 208527,
    258741, 105083, 193964, 149134]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 8, -7) (1, 0, 1) c36 =
  m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [47223, 18331, 47241, 18531, 43649, 63957, 33975, 43725, 30409, 210635, 219014, 121454, 96067,
    200269, 45649, 149185, 165217, 29671, 200283, 169472, 219520, 1364, 1089, 69280, 1329, 100829,
    85173, 229727, 65172, 188606, 200734, 56329, 249847, 181231, 142939, 136219, 33556, 48274,
    198879, 128730, 106091, 181552, 87436, 76297, 211584, 49051, 173417, 49994, 75135, 212592,
    114258, 112075, 69482, 162072, 176945, 170076, 169880, 136234, 69523, 240768, 37529, 86150,
    145234, 72824, 34803, 233898, 170202, 122876, 272667, 220626, 175072, 170408, 173672, 252295,
    292609, 84213, 165769, 208527, 258741, 287778, 179191, 245891, 193964, 150100, 163491, 125731,
    149134]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 8, -5) (1, 0, 1) c37 =
  m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [7305, 35363, 26170, 64, 203636, 195, 142118, 24932, 74843, 83705, 7617, 53900, 134932, 188547,
    113321, 176218, 33866, 18531, 24507, 88744, 23991, 183199, 7610, 188541, 68848, 85779, 200174,
    46824, 226945, 180511, 111637, 8814, 94137, 230961, 176291, 225938, 183966, 43047, 190430,
    18766, 94683, 85650, 151672, 149185, 64465, 176554, 19101, 74957, 176250, 1266, 106220, 69251,
    54497, 27605, 139952, 100829, 206444, 1289, 79222, 48301, 64941, 54246, 27359, 45691, 127198,
    216044, 69668, 64748, 77449, 54002, 25045, 229709, 200283, 69282, 48250, 220016, 1385, 200468,
    195480, 79652, 9911, 65172, 37968, 112187, 176802, 177021, 214435, 1966, 1089, 183294, 84988,
    180449, 190255, 183759, 54997, 145021, 180433, 76297, 233682, 280924, 128971, 128089, 156691,
    165412, 166142, 49939, 101977, 1940, 206258, 197506, 113224, 84750, 214343, 122108, 28021,
    136219, 136234, 95359, 90375, 237271, 11834, 73567, 64537, 106554, 142389, 144946, 135436,
    211399, 211349, 206689, 176788, 173390, 182325, 10211, 128774, 65019, 173417, 80308, 212421,
    190761, 94840, 65750, 166378, 69482, 122488, 149600, 154628, 86332, 80111, 72520, 166047,
    49637, 181631, 136008, 229851, 20895, 142895, 11457, 180633, 140756, 188392, 247729, 142939,
    184355, 58490, 222536, 50512, 112386, 72824, 31006, 45721, 231608, 180528, 222018, 222192,
    66275, 131566, 9158, 165384, 10249, 89096, 222187, 49994, 109208, 162037, 112003, 12057,
    28485, 220510, 120021, 168578, 204346, 114095, 120939, 151505, 102784, 50303, 152080, 3352,
    66742, 86308, 232695, 50386, 76500, 177082, 207087, 72551, 140301, 136490, 86442, 3556,
    218410, 66825, 133279, 189307, 93132, 223481, 120083, 34367, 41766, 210699, 21992, 20165,
    58356, 136851, 229755, 140377, 240768, 11658, 86150, 226775, 222926, 12876, 259856, 67229,
    166502, 166515, 229342, 90559, 59009, 262770, 80877, 72833, 59147, 38164, 223806, 80900,
    172950, 152547, 260202, 216999, 169016, 13546, 146164, 183210, 38357, 184897, 292499, 252295,
    175384, 123161, 168029, 133041, 239868, 262493, 275525, 205495, 163972, 173697, 46243, 180735,
    223965, 14154, 227338, 95551, 5006, 76951, 254993, 230867, 172218, 243402, 99565, 22655,
    272199, 153584, 202390, 224738, 239194, 82221, 226334, 258741, 52151, 61631, 191867, 147564,
    104185, 165193, 272998, 292636, 180943, 243725, 186353, 42993, 227992, 143546, 268394, 74305,
    230442, 151304, 291763, 238486, 198684, 239406, 253314, 224877, 144751, 292598, 217832,
    264432, 209086, 183239, 167563, 29378, 117345, 182751, 117595, 17046, 179386, 171224, 17285,
    98122, 187213, 63705, 125731, 264173, 63753, 205909, 214230]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 4, -1) (1, 0, 1) c38 =
  m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39, 23909, 7292, 105821, 30343, 7534, 68814, 53821, 53800, 83672, 68895, 88752, 43609, 181395,
    107676, 24155, 88735, 24015, 134428, 85546, 18817, 193998, 88770, 133669, 43124, 113507,
    169494, 214252, 34402, 171442, 212168, 209781, 192608, 172602, 56559, 120482, 215469, 64774,
    93820, 211373, 24589, 48370, 134988, 139800, 219520, 85575, 100867, 189862, 77167, 100956,
    26361, 54584, 1416, 36074, 36102, 8304, 133139, 135650, 56043, 260706, 152212, 152285, 72616,
    36772, 211903, 30536, 94323, 29815, 44042, 9339, 176662, 200388, 46590, 230857, 27955, 10237,
    112887, 48735, 231415, 184123, 77548, 11071, 56338, 249847, 57882, 203849, 3975, 168653,
    94408, 102814, 169427, 72472, 112284, 129400, 42595, 177441, 190861, 108347, 13056, 3665,
    94447, 46642, 102413, 96900, 89612, 37454, 26883, 57284, 58812, 107016, 89761, 37579, 12853,
    240811, 41862, 273355, 157124, 252860, 272700, 223812, 80952, 282488, 220089, 257244, 177788,
    266755, 217051, 47148, 254928, 100184, 205478, 45003, 284078, 282840, 61498, 15653, 258919,
    15696, 281197, 202471, 257789, 33484, 287251, 179447]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 8, -1) (1, 0, 1) c39 =
  m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [39, 193373, 7292, 23909, 31149, 73520, 42396, 181395, 83673, 43649, 53991, 88735, 180283,
    47510, 88770, 8662, 43124, 47687, 134428, 18817, 24015, 7697, 113507, 246005, 208, 214252,
    68895, 134780, 171452, 41357, 169494, 128034, 78827, 7561, 193998, 209781, 35990, 35469,
    85214, 135012, 192608, 107676, 85575, 1143, 215469, 77167, 168495, 94665, 48370, 41471, 3190,
    24153, 189862, 194024, 54584, 211373, 28313, 36074, 88837, 139800, 168527, 73771, 113874,
    79575, 154603, 56043, 161369, 152285, 69862, 56938, 272623, 218337, 2927, 84626, 92812,
    211903, 48007, 100956, 94323, 36412, 65434, 134988, 42424, 79029, 215483, 184011, 216761,
    21255, 46590, 112207, 24769, 200568, 79445, 132998, 256385, 27955, 83993, 48735, 122618,
    184123, 246542, 154612, 169782, 57827, 107873, 173473, 77548, 12112, 21600, 50175, 57888,
    174961, 203853, 168653, 66766, 72472, 129400, 150783, 46137, 3665, 46642, 102413, 96906,
    37454, 26883, 214492, 58812, 28887, 107016, 26531, 10561, 170137, 215969, 201155, 272690,
    223812, 278238, 80952, 260982, 170408, 177761, 254928, 177952, 263908, 241624, 258917, 15696,
    147445, 190078, 257789, 232594, 259318, 283198, 104737, 287251, 17102, 194343, 160350, 98092,
    95913]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (3, 8, -3) (1, 0, 1) c40 =
  m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [47223, 18331, 193373, 23900, 7292, 31135, 47241, 23909, 18501, 30409, 105821, 53800, 73520,
    31149, 68814, 63957, 88752, 100452, 43649, 26266, 47687, 85173, 85546, 210635, 8662, 35469,
    47510, 74678, 1364, 135012, 8102, 169494, 226727, 208, 193998, 171452, 108142, 219014, 219520,
    214252, 19684, 215469, 194024, 36412, 43863, 73771, 33537, 8304, 41471, 154603, 144966,
    211584, 189862, 24960, 24613, 168495, 48274, 48370, 7697, 65434, 252522, 189838, 184011,
    77467, 114040, 122618, 154612, 169782, 107873, 173473, 12112, 71208, 249847, 272623, 184406,
    42595, 170076, 114514, 214492, 246135, 170202, 157124, 33798, 281036, 258917, 130860, 121523,
    253703, 76443, 139452, 95913]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 8, -3) (1, 0, 1) c41 =
  m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [188522, 23900, 85, 70609, 47241, 7292, 18501, 105821, 42396, 73520, 53800, 68814, 43609, 88752,
    100452, 43644, 30270, 46486, 94116, 43649, 113507, 180283, 85546, 47483, 210635, 107666, 7653,
    128519, 209783, 8662, 95982, 36036, 47510, 42801, 19684, 127054, 43124, 33996, 1364, 64774,
    28059, 24613, 168495, 1328, 128034, 139825, 219014, 192608, 85575, 34402, 189862, 100099,
    1416, 36297, 169494, 139800, 43863, 113663, 189838, 154603, 36772, 85290, 38060, 107016,
    24155, 48854, 69206, 1193, 94323, 190262, 54584, 65434, 800, 165231, 252522, 212527, 44042,
    9339, 135650, 77309, 135694, 214415, 176999, 144966, 230857, 48641, 231415, 129133, 190601,
    3975, 159971, 136474, 50814, 184406, 190861, 24842, 89612, 247721, 189990, 226034, 214492,
    58812, 93165, 37579, 75405, 219739, 95459, 146063, 80952, 268930, 254928, 222606, 142262,
    130860, 259318, 144762, 138625, 40397, 33484, 280422, 63386, 253703, 139452, 265491, 118156,
    259629]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (1, 8, -1) (1, 0, 1) c42 =
  m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [18331, 47223, 87174, 45754, 47241, 111618, 78, 74662, 18501, 18556, 78700, 108088, 134932,
    63957, 111254, 84626, 83705, 47510, 88744, 43649, 18766, 68896, 182294, 53900, 30409, 176250,
    53991, 18531, 94595, 96012, 78344, 105974, 181491, 175875, 172739, 43725, 94683, 85650,
    200269, 205652, 27489, 100819, 41357, 36280, 45649, 225938, 94626, 169472, 183916, 33612,
    94137, 231212, 36094, 54520, 109492, 47608, 30854, 54714, 64465, 19101, 263762, 165217, 8662,
    100663, 1266, 181633, 219014, 229709, 189838, 183294, 252821, 189143, 7653, 79222, 85214,
    100771, 48274, 64537, 24613, 70810, 190262, 229727, 43953, 1289, 107732, 100931, 220045, 1364,
    84988, 7681, 43974, 65434, 109135, 69280, 1399, 849, 19684, 33996, 32858, 181102, 190255,
    101062, 31578, 128113, 195480, 65100, 69668, 45921, 195491, 211423, 176788, 140598, 128089,
    49051, 219520, 161769, 128774, 89096, 113224, 160665, 84750, 80308, 49994, 75135, 49330,
    162037, 112075, 200720, 121717, 258685, 173473, 56874, 21600, 37236, 136472, 80111, 49610,
    49637, 181631, 45518, 122184, 176945, 64629, 83806, 135342, 212527, 180433, 244557, 206981,
    83952, 180528, 216121, 135436, 248010, 242270, 211582, 127518, 214415, 150756, 211584, 211614,
    173390, 109927, 206258, 176887, 28426, 48775, 141953, 79808, 50014, 80327, 280911, 69839,
    212592, 56836, 76376, 108608, 25288, 71208, 30448, 232542, 4100, 206804, 21777, 238232, 49723,
    26939, 66076, 12678, 28877, 184475, 99223, 97063, 101897, 145234, 2964, 34803, 11834, 231608,
    120697, 235523, 94780, 181552, 45912, 280924, 168568, 101953, 10721, 20422, 21312, 55253,
    69712, 206567, 172674, 209866, 127907, 260083, 131900, 205368, 206717, 199057, 122442, 36746,
    19818, 20021, 222187, 214343, 222514, 83857, 112003, 220510, 84037, 249847, 233647, 28696,
    101749, 194050, 21796, 129368, 95229, 95271, 236922, 58356, 170076, 136851, 190333, 76889,
    247729, 57483, 199347, 109828, 58754, 38038, 238009, 214482, 58490, 93165, 34766, 231575,
    184495, 26531, 44325, 37550, 78535, 12781, 193734, 33360, 267209, 154603, 150430, 119365,
    64993, 211536, 36667, 55542, 48426, 101144, 65560, 101165, 150478, 204693, 1902, 225590,
    21532, 102737, 50122, 159883, 110130, 184575, 86559, 85189, 56484, 57602, 67179, 170103,
    238688, 269333, 248114, 207128, 122831, 282985, 170202, 157124, 97155, 212780, 177689, 150812,
    212872, 44947, 183230, 292617, 175388, 168041, 168055, 157726, 176102, 269420, 32105, 287639,
    5006, 178098, 278140, 222067, 172992, 14305, 132209, 172218, 60068, 214572, 243400, 178188,
    237284, 81371, 103033, 220888, 231627, 287000, 272003, 173810, 60305, 32178, 103161, 170845,
    230093, 266934, 277435, 218647, 123925, 291967, 253079, 115984, 5612, 230119, 180824, 51605,
    153567, 153584, 186054, 208472, 208481, 210377, 162607, 292654, 130860, 52091, 258741, 147490,
    217537, 287778, 16131, 190078, 208713, 238456, 287614, 287875, 263137, 39916, 126447, 287040,
    6716, 131066, 117193, 221544, 29304, 283213, 292598, 212141, 62278, 62350, 271421, 217832,
    269717, 138759, 283390, 285262, 52682, 261705, 40349, 125037, 256854, 167563, 285220, 225740,
    117345, 213759, 270809, 276743, 62568, 29394, 197020, 162982, 71463, 290015, 117595, 279269,
    62706, 76732, 290567, 222834, 141565, 228269, 40591, 246284, 179584, 53383, 289430, 203288,
    83380, 151002, 150887, 263718, 42238, 156584, 98425, 179832, 253703, 280737, 17818, 278730,
    139342, 63469, 241959, 203443, 269752, 265491, 95849, 76122, 165209, 180077, 168201]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [41015, 264504, 154406, 41047, 221939, 154429, 105655, 92328, 144869, 231294, 95913, 107628,
    180169, 214238, 270662, 149134, 282253]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [70609, 180204, 35363, 23900, 85, 26170, 24507, 74843, 105821, 88752, 24932, 203636, 94116,
    73520, 195, 78805, 134904, 30270, 92415, 43583, 64092, 68814, 43047, 42801, 134922, 100452,
    18887, 7617, 176205, 205231, 107761, 105841, 119111, 226945, 118426, 128519, 85546, 222102,
    190430, 214287, 74957, 255990, 151672, 65028, 108223, 26325, 85779, 74088, 210635, 35893,
    274469, 1966, 106220, 189862, 48250, 48301, 47947, 64748, 27359, 107710, 200283, 192635,
    64354, 252522, 274485, 28045, 77449, 69206, 54002, 54364, 28059, 7697, 56027, 119753, 129133,
    177082, 181231, 188392, 44789, 37587, 232981, 49759, 183759, 92499, 71718, 47044, 85986,
    190520, 66275, 220466, 172081, 150264, 112187, 176802, 142523, 144966, 101479, 166142, 48641,
    1940, 214445, 216628, 122618, 33044, 20680, 211077, 134560, 212015, 50814, 149494, 282268,
    86442, 21956, 156867, 267510, 34706, 229749, 212031, 184355, 3806, 10557, 150513, 46161,
    226775, 155478, 48321, 113664, 1998, 151856, 80276, 41416, 76297, 77309, 233682, 36501, 9423,
    79671, 192677, 177021, 66429, 184496, 37009, 109676, 87224, 231415, 92647, 189206, 246455,
    184297, 50020, 96675, 240754, 50075, 112087, 28485, 127769, 122464, 76500, 175020, 11307,
    101701, 11322, 3556, 20165, 72761, 226034, 235617, 95359, 58812, 112386, 31006, 45721, 222926,
    75405, 146164, 220715, 276612, 222259, 292661, 146511, 278993, 146581, 137759, 102973, 220879,
    134301, 152871, 123883, 14901, 158182, 272199, 224738, 82221, 187993, 104819, 224877, 232369,
    189054, 231140, 188073, 40397, 159139, 291279, 159194, 153962, 160321, 26079, 68589, 139452,
    43499, 274619, 259629, 68720, 125731, 264173, 105790]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [32764, 7292, 7305, 18592, 188522, 27205, 53800, 142118, 43609, 33866, 160551, 63987, 70688,
    8138, 192592, 226727, 79113, 8500, 21211, 54947, 27509, 8814, 29671, 65393, 69585, 48854,
    100099, 1329, 100898, 1416, 8531, 140123, 131566, 9158, 190601, 210019, 38060, 1121, 34402,
    84970, 108113, 69251, 45708, 2040, 211399, 223410, 222192, 135694, 21354, 152194, 230857,
    165412, 1808, 182325, 1922, 189779, 69482, 251018, 220402, 3411, 119388, 72584, 184406,
    210699, 247721, 85290, 142939, 87734, 86150, 22228, 154851, 177711, 201404, 213429, 239194,
    258277, 257904, 209086, 153848, 225064, 258013, 53068, 143863]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [193373, 31135, 78316, 7305, 53959, 33197, 205329, 160551, 18592, 111874, 118287, 125790,
    182511, 100724, 31149, 134857, 113321, 47687, 111637, 54654, 74678, 100898, 135012, 192592,
    79113, 35469, 41586, 45691, 128730, 24589, 108142, 226727, 132948, 1143, 24960, 108113, 1329,
    36412, 76788, 8500, 200530, 1808, 169782, 210019, 85290, 1081, 1089, 25014, 168495, 182970,
    43088, 128912, 222192, 11893, 127092, 57720, 165412, 182325, 239849, 69482, 12057, 149600,
    219299, 36758, 184406, 58707, 42595, 77402, 114514, 70064, 69523, 109844, 37529, 84713,
    183210, 201404, 162319, 181955, 30705, 228065, 68209, 121523, 193964, 73428, 151421, 174833]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat := [7277]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat := [7277]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [193373, 180204, 31135, 23900, 78316, 31149, 26170, 35469, 105821, 203636, 24932, 53959, 73520,
    33197, 94116, 118287, 33975, 78813, 35882, 43583, 69045, 134904, 76765, 160551, 195, 205329,
    74678, 205231, 24121, 111874, 134922, 29671, 121454, 105841, 47698, 125790, 42424, 182974,
    118426, 1329, 47687, 30426, 149185, 54654, 79031, 8500, 42801, 128730, 225961, 55012, 8298,
    31474, 85779, 168495, 76280, 43934, 108223, 113473, 112129, 85670, 108142, 226727, 41586,
    189862, 26448, 100898, 74088, 255990, 79113, 24960, 54002, 48301, 43088, 48321, 25014, 54364,
    45691, 949, 76788, 215635, 204612, 239849, 169780, 56329, 181231, 109856, 48262, 198879,
    134823, 36412, 31434, 47044, 41416, 79671, 55928, 11893, 79389, 127092, 57720, 144966, 166142,
    128997, 9180, 184092, 55303, 212399, 206737, 122618, 174928, 162018, 114258, 92868, 12057,
    145624, 49582, 149494, 107908, 187642, 267510, 188392, 96595, 210019, 1143, 66201, 108113,
    92499, 28313, 7697, 78438, 114563, 135644, 80278, 166356, 85986, 121942, 220466, 9423, 192677,
    36530, 133967, 20461, 112187, 176802, 160477, 177021, 66429, 71081, 188606, 256051, 223161,
    246455, 107873, 134560, 11037, 219299, 95155, 25331, 247418, 28743, 58707, 3556, 83900, 66955,
    169880, 229755, 114514, 70064, 149332, 43299, 136685, 69523, 37529, 50869, 99244, 10561,
    84713, 246135, 155478, 259008, 238734, 229342, 181772, 122876, 33798, 184767, 146164, 250302,
    201404, 162319, 254902, 13687, 226125, 254278, 102983, 103005, 248264, 123691, 178289, 30705,
    272144, 249306, 169287, 81741, 272199, 156083, 258917, 208527, 124461, 162666, 164101, 249668,
    189046, 269708, 217778, 188073, 247286, 148136, 117278, 186675, 195153, 121523, 213770,
    285265, 159139, 186755, 257958, 150100, 73428, 76714, 159194, 160321, 163491, 27131, 242016,
    274619, 105675, 264954, 181171, 68720, 125731, 105790]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [7305, 85, 24507, 74843, 214252, 134857, 68814, 33556, 192592, 94744, 106220, 69250, 111637,
    127054, 7617, 210550, 199255, 54051, 225977, 210635, 73771, 142523, 1940, 89868, 107761,
    113321, 88752, 48196, 85932, 24589, 113664, 8102, 100724, 252522, 190520, 240754, 21560,
    149600, 156867, 38055, 77449, 192635, 194024, 47947, 71718, 64954, 135012, 41471, 184011,
    1579, 113734, 119753, 9160, 92647, 49419, 50094, 177082, 36758, 11326, 166398, 86442, 77402,
    109844, 95359, 86572, 120118, 50555, 75405, 281036, 220715, 252295, 254974, 222259, 224738,
    82221, 6765, 40400, 229155, 283880, 172431, 172632, 76443]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [32764, 68791, 53764, 7305, 41243, 134857, 74843, 214252, 27182, 161246, 96067, 206316, 68864,
    69250, 225977, 94744, 26266, 135312, 54492, 54051, 105994, 113321, 27417, 68947, 36435, 73771,
    190520, 1940, 20569, 149600, 90375, 71640, 171452, 19708, 192648, 194024, 24589, 64954,
    199255, 135012, 33537, 184011, 44077, 9160, 50094, 65804, 177082, 135561, 109844, 58478,
    50555, 201137, 214496, 281036, 220715, 254974, 222259, 165769, 221420, 208672, 6765, 16925,
    229155, 283880, 172632, 76443]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat := [7277]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat := [7277]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat := [7277]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private theorem sp54 : fastSparse 20 24 m54 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c55 : List Nat := [7277]
private theorem eq55 : m43 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 4, -1) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c56c0 : List Nat :=
  [27153, 35363, 47241, 23900, 188522, 64, 85, 23918, 70609, 180204, 47294, 35893, 119111, 203636,
    27205, 68896, 204527, 64369, 95982, 43083, 176250, 176205, 193255, 92413, 41258, 100452,
    94595, 43664, 36036, 92549, 47510, 18766, 85575, 34402, 48854, 19684, 33996, 69251, 54997,
    198868, 45708, 64537, 71718, 190430, 242811, 246014, 43725, 7752, 128519, 54264, 220167,
    106091, 1399, 27474, 151672, 131783, 65393, 28045, 26278, 8954, 69084, 47947, 54576, 230961,
    64354, 54356, 113664, 65434, 1416, 222138, 77004, 100829, 200283, 100099, 48250, 88926, 71755,
    74869, 7653, 68962, 225948, 21211, 87350, 48081, 88353, 161322, 77449, 28059, 176406, 100663,
    210633, 263762, 19353, 219014, 165231, 252522, 144931, 218913, 128705, 187533, 74447, 128034,
    176565, 100834, 70854, 98717, 666, 65551, 35643, 1808, 119753, 101223, 56700, 55829, 190470,
    180532, 160022, 135650, 211544, 101098, 169590, 192794, 133967, 65560, 49855, 187556, 214415,
    230857, 119121, 161980, 3215, 65621, 206707, 48641, 189779, 266677, 21232, 19790, 219505,
    227067, 80276, 150430, 9339, 9070, 220466, 49789, 206567, 150756, 56668, 128762, 142627,
    20041, 87646, 118554, 80308, 206776, 159861, 10880, 65833, 37182, 3975, 261064, 169669, 3352,
    131681, 4165, 211471, 238654, 69970, 157008, 34706, 180647, 109828, 3806, 107060, 127950,
    140123, 41464, 55136, 233682, 135694, 72154, 21354, 182325, 206268, 176865, 122227, 214445,
    161406, 228881, 149467, 199947, 92822, 190203, 25276, 161802, 249845, 205981, 34565, 114076,
    114783, 215136, 120968, 92777, 80486, 120533, 136008, 26821, 42649, 112126, 106955, 72245,
    89612, 58249, 57267, 11495, 10480, 70033, 155355, 187649, 75241, 85290, 210032, 172770, 94972,
    199347, 10557, 95332, 38060, 240792, 84874, 57540, 181333, 1579, 206689, 10128, 56192, 199057,
    176887, 190601, 184313, 188779, 169799, 240087, 197548, 87476, 98924, 248036, 127769, 220510,
    79969, 145664, 159971, 120937, 120958, 37200, 12279, 136474, 3411, 204625, 134013, 220418,
    20734, 101701, 215166, 136802, 171526, 175892, 233359, 282268, 281679, 2815, 231500, 131722,
    231549, 21924, 34367, 183650, 140815, 57360, 136859, 57449, 43299, 73824, 180658, 58812,
    150513, 11742, 22228, 47046, 66295, 34200, 156757, 109208, 56282, 160042, 150901, 220402,
    28696, 3465, 50814, 161826, 126048, 58490, 59039, 38124, 219739, 242467, 181823, 282050,
    38177, 164715, 133339, 152515, 152538, 235727, 93333, 97298, 284564, 234032, 128232, 71316,
    146132, 290435, 281008, 99389, 4592, 201369, 160940, 142977, 162251, 197772, 177711, 177722,
    241198, 90872, 196057, 157409, 234127, 173232, 181862, 244820, 284445, 272400, 266775, 228625,
    223871, 199101, 255857, 244838, 259116, 170577, 201580, 72977, 97633, 266546, 152655, 177990,
    274738, 185092, 286811, 256278, 254620, 241226, 162491, 261376, 59857, 274781, 244886, 43427,
    277933, 222651, 257509, 178098, 81249, 166948, 241307, 76951, 146581, 220879, 255014, 287000,
    81410, 210160, 273766, 146684, 115728, 152871, 220899, 196428, 207934, 231738, 196450, 123779,
    172268, 170765, 107219, 86792, 240408, 67706, 130353, 271607, 236119, 282378, 158182, 14918,
    233025, 236162, 248985, 132363, 39242, 171006, 5831, 60944, 39286, 236346, 81792, 221153,
    287217, 185843, 224504, 119560, 137980, 27041, 70289, 292430, 255584, 261538, 67813, 249468,
    247644, 237599, 156051, 281157, 124242, 39625, 275258, 186004, 175265, 174133, 218738, 153567,
    217492, 268346, 224766, 134158, 238426, 67952, 225581, 88441]
private theorem eq56c0 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 2, 1) (1, 0, 1)
  c56c0 = m56c0 := by decide +kernel
private noncomputable def c56c450 : List Nat :=
  [278474, 52250, 265609, 208566, 249562, 211792, 280025, 130904, 61831, 285466, 130949, 272998,
    264720, 42068, 158775, 165968, 164770, 45156, 292672, 287819, 121359, 68071, 252759, 111534,
    74305, 138397, 29269, 265440, 265134, 232366, 147982, 215620, 236477, 221548, 292594, 257879,
    148072, 104905, 260559, 121689, 198899, 283037, 117286, 258947, 179251, 256842, 126996,
    285262, 160289, 40397, 255958, 175835, 117345, 274547, 276743, 217867, 35076, 153848, 271738,
    172387, 262461, 62667, 258013, 174485, 277514, 150139, 91564, 154062, 168820, 186893, 195321,
    91606, 253462, 35181, 171224, 281640, 221789, 62917, 209298, 156292, 156306, 98096, 188117,
    245574, 17586, 284857, 68513, 278172, 274502, 179705, 292689, 225216, 258079, 221865, 26079,
    268032, 42245, 266089, 187261, 179879, 252027, 252035, 159655, 274984, 187297, 141730, 105523,
    221907, 125694, 118156, 18085, 292719, 173313, 143999, 287869, 41165, 155436, 118235, 180169,
    41188]
private theorem eq56c450 : m56c0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 2, 1) (1, 0, 1)
  c56c450 = m56 := by decide +kernel
private theorem eq56 : m0 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 2, 1) (1, 0, 1) (c56c0
  ++ c56c450) = m56 := (fastChain eq56c0 eq56c450)
private noncomputable def c57 : List Nat :=
  [33852, 78316, 18358, 31149, 42347, 63892, 47338, 68814, 26170, 53800, 134932, 7398, 142120,
    142099, 111875, 204510, 43609, 205217, 7444, 180245, 83736, 88752, 107690, 69175, 74673,
    183678, 181462, 315, 64105, 53970, 70683, 35468, 18683, 29728, 64182, 27329, 36176, 113159,
    78805, 88906, 125788, 220030, 140009, 366, 88812, 43047, 19824, 216044, 149228, 64078, 77113,
    106147, 7863, 47669, 47436, 106513, 26446, 108122, 182511, 100724, 19609, 169201, 29845, 8654,
    1966, 101062, 134239, 1424, 8890, 237243, 8397, 274493, 8814, 253806, 35598, 8825, 255811,
    27767, 75099, 43110, 132654, 68838, 54384, 884, 26735, 43975, 192635, 45496, 209783, 72108,
    26395, 189840, 69352, 74417, 56078, 42847, 215469, 180350, 180449, 46837, 33907, 135103,
    101085, 133691, 57710, 55233, 55752, 136660, 77167, 1289, 71577, 183759, 64926, 1328, 189110,
    33966, 193647, 48886, 127464, 56057, 72035, 1940, 34221, 161606, 30020, 96793, 149638, 96456,
    181631, 110065, 190313, 187633, 107016, 22270, 100867, 168488, 189396, 49014, 56027, 151079,
    152194, 28404, 9242, 182478, 149446, 140684, 150432, 50020, 49302, 155525, 92904, 28485,
    89291, 211909, 50714, 106856, 12995, 50244, 145806, 125997, 152125, 102194, 56422, 89397,
    135962, 44265, 58648, 215175, 184404, 10416, 108347, 99867, 187622, 96900, 47064, 12484,
    122375, 3753, 89684, 22029, 11562, 133720, 177203, 70066, 30059, 58458, 215680, 131731, 88216,
    94485, 133860, 136766, 75405, 276558, 102983, 107122, 229023, 249871, 134301, 246658, 281958,
    217258, 213085, 217292, 170771, 173846, 5422, 242897, 264992, 185743, 124077, 124117, 235347,
    246878, 275190, 25964, 285095, 153549, 292142, 6279, 168220, 221497, 270088, 287804, 257789,
    32375, 208730, 16260, 133566, 186390, 6716, 68122, 188021, 251673, 62132, 104895, 219232,
    237908, 40345, 242965, 286066, 249761, 278752, 99585, 153939, 234771, 76733, 151353, 276233,
    29497, 255639, 62987, 108925, 63499, 240168, 262687, 98531, 68720, 95928]
private theorem eq57 : m56 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 4, 3) (1, 0, 1) c57 =
  m57 := by decide +kernel
private noncomputable def c58 : List Nat :=
  [32770, 70636, 45438, 139749, 188541, 7292, 105914, 7617, 203802, 166301, 27672, 966, 111920,
    245798, 64791, 74843, 160544, 43832, 8727, 94323, 150345, 24349, 74173, 47107, 64758, 26378,
    189182, 189838, 33928, 204417, 55568, 107838, 79836, 12437, 231564, 74226, 85546, 160568,
    18732, 18531, 48026, 19734, 210563, 112903, 87564, 110930, 109532, 49084, 151951, 140227,
    84019, 20701, 65750, 205804, 200744, 149284, 152077, 151510, 50303, 69893, 72551, 176922,
    58063, 177441, 102359, 114453, 184355, 119727, 89731, 85189, 154851, 211633, 242422, 155862,
    107210, 192991, 243556, 116153, 258512, 287445, 265215, 158608, 237690, 167680, 240534,
    265478, 286733, 282236, 83522, 290580]
private theorem eq58 : m57 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 8, 7) (1, 0, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [105821, 188541, 7292, 33866, 31334, 7617, 107761, 96012, 139952, 43124, 64748, 8177, 166301,
    100550, 64791, 27672, 18531, 69282, 245798, 108275, 47483, 966, 94626, 209812, 24349, 33928,
    72010, 12437, 47107, 64758, 107710, 54246, 26378, 189838, 127092, 107838, 50303, 177441,
    182579, 184355, 74226, 85546, 160568, 106220, 64774, 25045, 94323, 19734, 92457, 189182,
    20001, 84019, 20701, 240754, 65750, 151510, 50386, 72551, 28718, 58063, 102359, 58153, 189307,
    46666, 41766, 119727, 89731, 154851, 107210, 280458, 178505, 265215, 227666, 196743, 253890,
    230639, 258792, 290580, 95942]
private theorem eq59 : m57 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 8, 5) (1, 0, 1) c59 =
  m59 := by decide +kernel
private theorem sp59 : fastSparse 20 24 m59 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c60 : List Nat :=
  [32766, 105821, 139749, 107761, 176218, 107642, 141823, 31184, 46486, 7617, 139952, 198302,
    43934, 107710, 111920, 94626, 96012, 8177, 74173, 131890, 47483, 54246, 92457, 189838, 64748,
    109135, 160647, 79836, 240754, 190630, 200744, 92955, 152077, 194425, 37741, 114453, 72079,
    11585, 184355, 44739, 214482, 271701, 253890, 143762, 230639, 117595, 35162, 35184, 163301,
    222362]
private theorem eq60 : m57 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 8, 5) (1, 0, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [76152, 105821, 70636, 32770, 96075, 7292, 134925, 166301, 46486, 96012, 27672, 233207, 7617,
    19567, 29771, 245798, 94626, 31184, 43832, 27747, 24069, 29688, 8177, 70804, 94323, 54246,
    24349, 47107, 18816, 160568, 118307, 64758, 189182, 87564, 142189, 172076, 257105, 151951,
    140227, 79836, 20701, 240754, 197621, 205804, 34507, 200744, 79986, 12980, 152077, 69893,
    101732, 176922, 102359, 114453, 2829, 170055, 184355, 44739, 74226, 85189, 152142, 242422,
    130237, 280458, 178440, 283802, 243556, 35184, 199906, 222362, 29568]
private theorem eq61 : m57 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 8, 7) (1, 0, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [105821, 78326, 26170, 63892, 68814, 78344, 43609, 53800, 134879, 85546, 18501, 7398, 30270,
    88752, 107761, 43583, 29671, 42413, 83736, 193384, 96012, 188541, 43047, 64092, 176218, 35468,
    18592, 31184, 27343, 111254, 46486, 78805, 7617, 84988, 18887, 220016, 43649, 139952, 43644,
    25045, 121869, 183791, 79222, 1424, 69298, 229727, 47483, 42847, 19838, 180449, 54123, 140009,
    172835, 172737, 200149, 54246, 92457, 94626, 274493, 64748, 100931, 200174, 88790, 231212,
    174873, 43934, 8814, 8825, 189838, 1966, 1289, 107710, 192635, 128018, 132772, 139825, 182511,
    100724, 169201, 8377, 253806, 54384, 1364, 176554, 8939, 19120, 206423, 8397, 113663, 1121,
    1266, 1328, 94683, 54473, 255493, 10285, 206527, 58153, 100771, 84970, 71577, 69282, 131805,
    46837, 29815, 131376, 180433, 150264, 55233, 172674, 56027, 128089, 131566, 166142, 1940,
    87226, 89096, 55752, 162037, 211909, 66558, 154628, 102784, 190861, 45901, 57172, 46666,
    41766, 20995, 226034, 184355, 44789, 45721, 183759, 54556, 192608, 235523, 212527, 195480,
    222192, 77209, 181570, 10721, 131890, 142523, 56078, 9158, 72035, 109676, 34221, 79483, 37054,
    84750, 50020, 30020, 111416, 102187, 28627, 21678, 49637, 181631, 184427, 31722, 188834,
    189307, 110120, 66873, 187633, 22029, 249894, 161910, 30059, 58754, 214482, 184475, 226775,
    37550, 101897, 231608, 120697, 89195, 78445, 128113, 76297, 66275, 145028, 127518, 144966,
    34191, 216628, 231415, 49994, 140684, 240754, 83871, 151993, 28485, 75173, 71208, 50184,
    204346, 200793, 2560, 125997, 96456, 50386, 12302, 58648, 149494, 45504, 215175, 28718,
    161698, 72584, 184406, 86442, 108347, 133294, 99126, 28784, 247721, 85189, 28877, 88216,
    85042, 3854, 86150, 44325, 222926, 75405, 262774, 223760, 261164, 243063, 240280, 215575,
    250389, 275525, 205495, 45034, 292661, 5006, 243086, 172218, 276558, 229023, 134291, 247977,
    130237, 263679, 150560, 217258, 81589, 290636, 123883, 185604, 149981, 287895, 216001, 124077,
    5914, 245116, 75831, 71361, 288949, 270821, 277023, 116516, 153464, 213380, 264414, 241553,
    272199, 269277, 130860, 186169, 271701, 287040, 6716, 151304, 291763, 247842, 251086, 258364,
    219232, 148084, 288223, 245335, 40349, 70465, 291279, 95592, 99585, 287085, 159194, 125192,
    290011, 117595, 239540, 213873, 255639, 159456, 187116, 249103, 270920, 68538, 287959, 263718,
    275991, 240616, 43499, 180127, 92328, 68720, 105728]
private theorem eq62 : m56 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 4, 1) (1, 0, 1) c62 =
  m62 := by decide +kernel
private noncomputable def c63 : List Nat :=
  [32764, 33852, 18358, 7305, 7292, 78316, 134932, 107636, 142120, 7450, 180245, 31149, 74843,
    29652, 64182, 33866, 47669, 204510, 209783, 245798, 189110, 27767, 68838, 53970, 43124, 8654,
    75099, 18531, 106220, 19734, 8890, 8500, 108465, 12437, 47436, 64078, 100867, 26446, 884,
    64774, 64954, 26378, 8549, 151079, 56057, 20001, 223328, 188300, 161606, 56403, 56422, 12264,
    110065, 182579, 44646, 96900, 122375, 99171, 87734, 107016, 136766, 22270, 32375, 16260,
    82889, 242965, 214737, 33484, 197245, 95942]
private theorem eq63 : m62 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 8, 3) (1, 0, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [32764, 47223, 18331, 7292, 7305, 108088, 134932, 24932, 142118, 134904, 111618, 74843, 63987,
    182292, 160551, 33866, 222102, 108223, 106220, 1448, 212168, 79113, 195, 53900, 43124, 26446,
    884, 85650, 43863, 18531, 27359, 27509, 8500, 49132, 109927, 46989, 68848, 64774, 24613,
    92499, 966, 64954, 19002, 252821, 135342, 133139, 45912, 184155, 41416, 77309, 152194, 24783,
    1922, 31858, 20001, 223328, 251018, 112003, 119388, 176934, 94478, 87734, 107016, 112386,
    114112, 154851, 146164, 99515, 132209, 162607, 117193, 62350, 283390, 237909, 209086, 150086,
    33484]
private theorem eq64 : m62 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-1, 8, 1) (1, 0, 1) c64 =
  m64 := by decide +kernel
private theorem sp64 : fastSparse 20 24 m64 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c65 : List Nat :=
  [32766, 47223, 18331, 18358, 26132, 7305, 107642, 74662, 134932, 24932, 73520, 31149, 111618,
    87333, 35882, 74843, 7444, 180245, 181452, 18531, 18868, 106220, 189110, 47352, 53900, 42856,
    26446, 8654, 195, 181633, 48274, 48032, 36280, 54461, 163773, 108465, 212642, 225994, 21947,
    2938, 348, 24613, 92499, 200446, 135342, 45912, 136323, 9423, 56057, 112075, 190630, 200744,
    107873, 236922, 89711, 20171, 77745, 118488, 292726, 172992, 208994, 159006, 283390, 209086,
    255423]
private theorem eq65 : m62 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 8, 1) (1, 0, 1) c65 =
  m65 := by decide +kernel
private theorem sp65 : fastSparse 20 24 m65 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c66 : List Nat :=
  [32766, 18358, 74662, 193366, 107642, 31149, 142120, 7444, 180245, 78700, 204510, 33866, 64182,
    35882, 255811, 139749, 43110, 181462, 18868, 189110, 47352, 68838, 125788, 27767, 18531, 8890,
    209783, 47436, 43124, 26446, 85808, 8654, 42856, 8177, 108122, 168488, 48274, 48032, 19734,
    64954, 515, 36280, 33907, 56057, 49182, 108465, 225994, 56468, 11816, 140402, 106513, 884,
    180350, 189163, 169501, 133139, 184155, 136323, 3268, 223328, 72412, 188300, 259881, 165504,
    21594, 190630, 200744, 107873, 161606, 56403, 152077, 194425, 37741, 212642, 44646, 96900,
    122375, 21947, 86559, 57491, 107016, 136766, 173651, 115424, 180695, 292726, 99515, 287804,
    32375, 16266, 253890, 186390, 291249, 208994, 82889, 242965, 230639, 286066, 243910, 117625,
    225490, 197245, 164583]
private theorem eq66 : m62 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 8, 3) (1, 0, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat := [7277]
private theorem eq67 : m56 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 4, 1) (1, 0, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R06.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat := [7277]
private theorem eq68 : m56 ||| fastAccum 6555 maskTab 15 pool (3, 0, 1) (-3, 4, 3) (1, 0, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R06.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (3,0,1) (7,8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (3,0,1) (7,8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (3,0,1) (5,8,5) (1,0,1) R06.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (3,0,1) (5,8,7) (1,0,1) R06.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (3,0,1) (7,8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (3,0,1) (7,8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (3,0,1) (5,8,1) (1,0,1) R06.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (3,0,1) (5,8,3) (1,0,1) R06.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,8,1) (1,0,1) R06.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,8,3) (1,0,1) R06.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,4,1) (1,0,1) R06.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,8,5) (1,0,1) R06.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,8,7) (1,0,1) R06.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,4,3) (1,0,1) R06.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (3,0,1) (7,8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (3,0,1) (7,8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (3,0,1) (5,8,-3) (1,0,1) R06.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (3,0,1) (5,8,-1) (1,0,1) R06.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (3,0,1) (7,8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (3,0,1) (7,8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (3,0,1) (5,8,-7) (1,0,1) R06.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (3,0,1) (5,8,-5) (1,0,1) R06.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,8,-7) (1,0,1) R06.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,8,-5) (1,0,1) R06.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,4,-3) (1,0,1) R06.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (3,0,1) (3,8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,8,-3) (1,0,1) R06.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,8,-1) (1,0,1) R06.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,4,-1) (1,0,1) R06.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (3,0,1) (1,2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,8,-3) (1,0,1) R06.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,8,-1) (1,0,1) R06.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,4,-1) (1,0,1) R06.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,8,-7) (1,0,1) R06.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,8,-5) (1,0,1) R06.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,4,-3) (1,0,1) R06.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done54 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,4,-3) (1,0,1) R06.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq54
    sp54
private theorem done55 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,4,-1) (1,0,1) R06.union m43 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq55
    sp55
private theorem done43 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,2,-1) (1,0,1) R06.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done55
private theorem done58 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq58
    sp58
private theorem done59 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq59
    sp59
private theorem done60 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,8,5) (1,0,1) R06.union m57 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,8,7) (1,0,1) R06.union m57 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq61
    sp61
private theorem done57 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,4,3) (1,0,1) R06.union m56 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq57 done58 done59
    done60 done61
private theorem done63 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq63
    sp63
private theorem done64 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq64
    sp64
private theorem done65 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,8,1) (1,0,1) R06.union m62 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq65
    sp65
private theorem done66 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,8,3) (1,0,1) R06.union m62 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq66
    sp66
private theorem done62 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,4,1) (1,0,1) R06.union m56 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq62 done63 done64
    done65 done66
private theorem done67 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,4,1) (1,0,1) R06.union m56 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (3,0,1) (-3,4,3) (1,0,1) R06.union m56 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R06.flagTab_ok eq68
    sp68
private theorem done56 : Certified 19 23 dirs19 dirs23 (3,0,1) (-1,2,1) (1,0,1) R06.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq56 done57 done62
    done67 done68
private theorem done0 : Certified 19 23 dirs19 dirs23 (3,0,1) (0,1,0) (1,0,1) R06.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done56

theorem complete : Certified 19 23 dirs19 dirs23 (3,0,1) (0,1,0) (1,0,1) R06.union 0 :=
  done0

end Sun273568.Quad.Geo5.R06.PosY
