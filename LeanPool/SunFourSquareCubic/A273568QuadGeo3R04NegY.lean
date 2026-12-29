/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R04Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R04Neg Y -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R04.NegY
/-- Packed bitset 0 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask0 : Nat := sunMask% [
  "ffa0f0ff00f3fff06fff00a0ff98a8ffc220fff026ff1062ff19ffff0022ff1139fffdfcff4464ff2068ff",
  "f06fff0224ff6020ff2020bfb1ff3f115f3ff119ffffffff99993f51f97ff11dffffffff19f97f1119bf1f",
  "19bffbbbffddddff1119bff9d9ffffffff391d3f353d2ffff2affaaa2ff262aff6f2fffaaa7ff3333ff3f7",
  "2ff362ffffff2ff262aff22aaffbaafff666fff22a2ffa62fff22f2ff222bfffbbffffffff0f14ffff10ff",
  "1fd0ffcfdcff4f54fffff4ff1f52ff0ff1ff0f10ff0f18ffffbaff6f5cff0f18ffff73ff8f98ff2f10ff6f",
  "74afbff23f0f032fff02af0f82ff8f8a2f4ff62fff162f0f423f1ff33f0f03af0f0aafffaaefcfeeff0f2e",
  "2fff42ff8f8e2f2f023fef222fa6f23f33f32ff2a2af22a6ffeeee2f62f22ff2262f2ae22f2afa3f3373ef",
  "666efffbaa7f6666ff2a2a6ff262ff66667f3333bfaaea7fffff7f5f77ffff57ff5fd7ffffff7f7ff77fff",
  "5f7f5f577f5ff77f5f57ffffdfffffdfffffffff5f5f7fff57ff5f57ff7f57ff7f7f2ff0f02ff40a2ff084",
  "bff193fff8882ff8002ff0046ff14a6ff8f02ff000aff008aff9886ff444fff1193ff151fff6002ff0007f",
  "f464g219/4f7fff8aafff00afff083fffccffff446fff446fff042fff8f2ffffc2fffc4efffbaffff546ff",
  "f46effff43fff202fff012fff0263fa0f0ff02002ff000ef80f0ff88882f60f0aff88c3f11f3ffffffaf40",
  "00af8a98affbaafff444ff00082ff040ff02f06f20003f2020ffffff2f00102ff004bf1191ff8f883f4000",
  "2ff0062f40422f0ff06fa2a2af000ffffdcc6fc644ff000f2ff040ff02002f20013f21222fa0f42f20ff6f",
  "fff6ffffffffb9fd2f60f42ff1ff2f22ffff28f42f21f4ef20fdffffff6f64f4fff8fc2ffff6ff2af42f30",
  "f4bf22ff7fa0f47f84f2fff006ff8280ff88a87ff0f0ffffffff8042ffffff7f8100ff8008fff98c7fc444",
  "ffa22affffffff8a207fa0107fa0206feff46f7ff46ffff4ffcffcffcffc6f6ff66ffff46f4ff6effff4ef",
  "fffeff5ffdeffffc6f4ff4ff5ffcffffffff4ff47f7ff57f6ff4ffffffaf10612ff041ef10cbfff8f92f40",
  "61ffffff2f01432f0ff1ffffffafa04baff9e96f4445ff00492ff041ff66452f20693f30612fa0fc2f8024",
  "2ff024af40a4ff88ff6f44642ff3242f006effffff6f0424af002caff9ae6f4474ffffff2ff0f4ff0624af",
  "a8ac3f23266fe7ffefcdcf6ff54fef45cfffcdff6f6f6feff54f6f454f6f6fff6f676fef455feffdcf6f45",
  "4fffcddf6ff76fff474fefefcf7f656faff0f2aff000aff001g18/aff204aff0c2eff8f0afff01aff00cff",
  "ffffefff44fff888eff04ffff200aff100fff466ffa0f0ff0000fff333ff1d91ffffffffc888fff517ff15",
  "53ff19f9ff0080ff0809fff988ffffffff00fffff040ff2208ffa000fff120ffa4f8ff0414fff410ff049f",
  "ff9cd8ffec98fff41cff0452ff2ef6ff0f10ff1418fffff8ffffffff0438fff452ff8e98ff2f10g116/a0f",
  "92f00512ff263aff2c1ff8ac9ff40456ff0456ff0536f4df52f0041ff0049affdf96f4455ff00492ff041f",
  "f0241ff2045ff20e1g108/6fe4fdaf89f82ff088af0198ffaaaa3f51992ff08e2f00da2f2afa2f00c8af08",
  "8caff9c8ff45ccff0f886ff0caff0ada6f20c83fafa92fb0f02f00f02ff280ff4fcfffcccc2f40842ff084",
  "3f02f22f88ff2f0080bf9199afff887f55f5ff51992ff0c0ff02802f20803f20a06faff02f0f202fff20af",
  "ff80ffbfaa2f4f046ffff42f0fc26f0ff02f0f00ef0f0caffff86f4f44ff4f4c2fff40ff6f002f2f023faf",
  "a0g108/2fa0f26f2040fff262af20c0fff8cc2f40442ff4446ff4462f09f0ffffffaf044cffffff6f4f44f",
  "f004c2ff242ff02402f20c0bf206f"]

/-- Packed bitset 1 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask1 : Nat := sunMask% [
  "ffa0f0ff00f3fff02fff00a0ff98a8ff4220fff026ff1062ff19ffff0022ff1139fffdfcff4464ff2028ff",
  "f06fff0220ff2020ff20203fb1ff3f111f3ff119ffffffff99993f51f93ff11dffffffff19f93f1119bf1f",
  "19bffbbbffddddff1119bff9d9ffffffff31193f31392ffff2affaaa2ff222aff2f2fffaaa3ff3333ff3f7",
  "2ff362ffffff2ff222aff22aaffbaafff666fff22a2ff262fff22f2ff222bffbbbffffffff0f10ffff10ff",
  "1f90ffcfdcff4f54fffff4ff1f52ff0ff1ff0f10ff0f18ffffbaff6f54ff0f18ffff73ff8f98ff2f10ff6f",
  "742fbff23f0f032fff02af0f82ff8f8a2f4ff22fff162f0f423f1ff33f0f03af0f0aafffaaefcfeeff0f2a",
  "2fff42ff8f8a2f2f023f2f222fa2f23f33f32ff222af22a2ffeeee2f62f22ff2262f22622f2af23f3333ef",
  "666efffbaa7f6666ff222a2ff262ff66663f3333bfaaaa7ffff77f5f77ffff57ff5fd7ffffff7f7ff77fff",
  "577f5f577f5ff77f5f57ffffdfffffdfffffffff5f5f7fff57ff5f577f7f577f7f7f2ff0f02ff0022ff000",
  "bff193fff8882ff0002ff0042ff1422ff8f02ff000aff008aff9886ff444fff1193ff151fff2002ff0007f",
  "f464g219/4f7fff8aafff002fff083fffccffff446fff446fff042fff8f2ffff02fff44efffbaffff546ff",
  "f46effff43fff202fff012fff0223fa0f0ff02002ff000af00f0ff88882f60f0aff88c3f11f3ffffff2f00",
  "00af8a98affbaafff444ff00082ff040ff02f02f20003f2020ffffff2f00102ff000bf1191ff8f883f4000",
  "2ff0062f00422f0ff02f2222af000ffffdcc6f4644ff000f2ff040ff02002f20013f21222fa0f42f20ff6f",
  "fff6ffffffffb9fd2f60f42ff1ff2f22ffff28f42f21f4af20fdffffff6f64f4fff0fc2ffff6ff22f42f30",
  "f43f22ff7fa0f07f80f2fff002ff8280ff88a87ff0f0ffffff7f8042ffffff7f8100ff8008fff9887fc444",
  "ffa22affffffff82207fa0107fa0206feff46f5ff46ffff4ffcffcffcffc6f6ff66ffff46f4ff66ffff4ef",
  "fffeff5ffdeffffc6f4ff4ff5ffcffffffff4ff47f7ff57f6ff4ffffff2f10612ff041af10c3fff8f92f40",
  "61ffffff2f01432f0ff1ffffffaf204baff9e96f4445ff00492ff041ff66452f20613f30612fa0f42f0024",
  "2ff024af00a4ff88ff6f44642ff3242f0066ffffff2f0024af002caff9ae6f4474ffffff2ff0f4ff0224af",
  "a8ac3f23266fe7ffefcdcf6ff54fef45cfffcdff6f676f6ff54f6f454f6f6fff6f676fef455feffdcf6f45",
  "4fffcddf6ff76fff474fefefcf7f656faff0f2aff000aff001g18/aff204aff042aff8f0afff01aff008ff",
  "ffffefff44fff888aff04ffff200aff100fff466ffa0f0ff0000fff333ff1191ffffffffc888fff117ff11",
  "53ff19f1ff0000ff0009fff988ffffffff00fffff040ff2200ff2000fff120ffa4f0ff0410fff410ff049f",
  "ff9c98ffec98fff414ff0452ff2ef2ff0f10ff1418fffff8ffffffff0438fff452ff8e98ff2f10g116/a0f",
  "12f00512ff263aff2c1ff8ac9ff40412ff0452ff0536f4df52f0041ff0049aff9f96f4455ff00492ff041f",
  "f0241ff2041ff2061g108/6fe4fdaf89f82ff088af0198ffaaaa3f51992ff08e2f00da2f2afa2f0088af00",
  "88aff988ff45ccff0f882ff0caff029a2f20883f2fa92fb0f02f00f02ff280ff4fcfffcccc2f40802ff084",
  "3f02f22f08ff2f0080bf1199afff887f55f5ff11992ff0c0ff02802f20803f20a02faff02f0f202fff20af",
  "ff80ffbfaa2f4f006ffff42f0f422f0ff02f0f00af0f08affff86f4f44ff4f4c2fff40ff2f002f2f023f2f",
  "20g108/2fa0f22f2040fff262af20c0fff8c82f40402ff0446ff4462f09f0ffffffaf0048ffffff6f4f44f",
  "f00482ff242ff02402f20403f206f"]

/-- Packed bitset 2 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask2 : Nat := sunMask% [
  "g15/bg19/7g27/bbbg33/bbffffbf3g113/3g10/7ffff7fbfffbbbfff7f7bff3g23/33fffffaffff777fff",
  "7ffbffff3fff3ffaff32g120/bffffffefffbfffbffbg11/effffffbfbffag16/bbffffaaefffefffffffa",
  "fffeaffbg13/abg12/efffbfffag15/efff7fbfag15/efffffffffbf7fff7fffff6fffff7fffffff7fffff",
  "ffffeg454/bg18/6g23/6g23/6ffffbffffff3g12/afffffffffbbbffabfag18/bfbbfbg12/affbbaffffa",
  "ag16/eaffbffbefefeffffbbbg16/eeffbffbffbfbfffffffafffbffffffag22/eeffffffffefeffffffbf",
  "fbg13/bffff7g26/7ffffffff7g23/7g11/7g13/eg21/3g11/7fefffffffffbfbg15/bfag15/b2bffffbff",
  "ff777fff76eg22/2eg124/efffb3g11/7f7g28/eg10/7g12/e3fff7f7ffebefffffe3g12/6ff3ffefeg15/",
  "afffffbfebg17/3ffbfffff6ff7f7ffffffeffff7fff7f7afebfffffbg18/6fffeg13/efffff6fffeg19/7",
  "fffffefffff6fffefffffffefffffffffefefffff6ffffbfbg10/eg19/bffbeg22/bag11/efffffeg10/bf",
  "fbffbag10/bfafffffffffbbbg16/eeffffbg29/beg16/eeffbbfbffebbffffbaafffffag11/ag17/eg53/",
  "3fffffbg123/7ffffffff6ff76feff7g11/7effff77g22/76fffffffeffffffff77g10/7ffffef6fffffeg",
  "121/effbaafffffbg12/affbafffeffeg15/bbeg22/eafffffffffbefffffbbfffff7ffffff6fffaag16/e",
  "fffffffbfbffbg16/bbbfffff7g11/efffe7g23/2ffffff6fff6feffffaffffbb7fff66efffffbffffag12",
  "/efff6eaffffag10/6faffff2fffff32fff6fffffaag113/6g10/7eg29/eg16/6eg14/ef6effff6effffff",
  "7fefefffffff"]

/-- Packed bitset 3 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask3 : Nat := sunMask% [
  "g221/7g29/7g384/7g706/eg63/7g26/7g58/eg21/7g245/7f7g39/7g125/7g235/eg29/eg53/eg23/eg29",
  "/eg183/7g29/7g38/eg20/7g169/eg41/eg23/7g66/7g256/7g90/7g11/"]

/-- Packed bitset 4 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask4 : Nat := sunMask% [
  "g508/eg75/eg37/eg665/eg89/eg215/eg285/eg247/efffffeg17/eg349/eg81/eg159/eg147/eg41/eg6",
  "3/efeg239/"]

/-- Packed bitset 5 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask5 : Nat := sunMask% [
  "g508/eg91/eg543/eg647/eg35/eg25/eg65/eg195/eg11/eg23/eg349/eg45/eg35/eg215/eg91/eg41/e",
  "g41/efffeg19/eg15/eg179/eg35/efffffff"]

/-- Packed bitset 6 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask6 : Nat := sunMask% [
  "g35/7g71/7g113/7g29/7g252/eg743/eg158/7g26/7g80/7g245/7f7g39/7g17/7f7g11/7g63/7fffffff",
  "feg20/7f7g555/7g17/7g11/7fffff7g23/7g29/7g235/7g66/7g95/eg160/7g90/7g11/"]

/-- Packed bitset 7 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask7 : Nat := sunMask% [
  "ffffffffeg17/bbbg10/bbffffffeffbfffffabfffffbbbg26/eg12/bfag114/efffffeffbg13/bffffffb",
  "ffbg14/affbffeffbg20/bffffbfffbg13/bg11/effffbbfffffag17/effbffbfffffbffaffeg29/bffaff",
  "bg14/bfffffefffefffbbffffbbg18/bfafffbffffbffafffffffbbg18/efffffffag17/afffffffffefff",
  "bfffffbg17/bfbfafffafbfffbfbfffeg31/eg558/bffffeffefffbfafffbffffbbbbg11/ebfbbfbffffff",
  "afebfebffbbbg23/bffefffeg10/effffffefeffeeffffebfffbbg12/bffbffbfebfabfbffbefaffeg24/b",
  "ffffbffabg16/effeffffffeg37/eg41/eg23/effefffffefffbbafffbfbg15/bfafffffffffbfefffbbbg",
  "17/eg22/bag123/bfbfffffffffbfbg14/bbfbffbffbg11/bg23/bffeg12/bffffebffffeg33/bfebg10/e",
  "fffbffbg41/bg113/bfefffffeg24/bffbffbffbfafffffabfffffbffbbg28/bfbg14/ebg11/bbg23/bg16",
  "/bg34/ebg11/bbfffefffffefffffffbbffffbg21/eg11/effeffffbg18/efffffbffeffbg126/efefffef",
  "ffffeg35/efeg27/efffffffeg135/efffbaefffbg17/beffeffeefaffaefaffeefffbg24/affbffbg10/b",
  "bg36/bffbbebffbfbafafffffaffebffbbbg18/effffefffbfbg17/eefeffeeffffeafffbaffbfbbg11/eb",
  "fbffaefaffaeffffeeg22/eaffffaffeffbefffffffffbag110/abfeffeffffffbfabffbfbfffbffffffff",
  "bg13/bg32/ebffffffffbfbg12/"]

/-- Packed bitset 8 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask8 : Nat := sunMask% [
  "g26/bbbg34/bbbg179/bg33/bg20/bffffbfffbg30/bffffffbg65/bffbffbg24/eg31/bg20/bg26/bg27/",
  "efffbg25/bfag624/bffffbbbbg12/bfbffbg12/bffbbbg23/bg41/bg23/bg41/bffbg150/bfbg17/bg59/",
  "bg123/bfbg26/bffbg41/bg21/bg38/bfeg18/bg41/bg113/bg59/bg31/bg15/bg11/bbg76/bg11/bg19/b",
  "g71/bg138/efffffeg209/efffbbg26/eg44/bg17/bg42/bg17/bfffbbg18/eg10/bg35/bg18/bg41/bg10",
  "/bg11/bg216/"]

/-- Packed bitset 9 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask9 : Nat := sunMask% [
  "g231/bg13/bfffffffffbg44/bg46/bg20/bffbg72/effffbfffffbg18/bfafffbffffbg11/bg44/eg19/b",
  "g17/bfbfeg728/ebfffbg19/bffffeg36/bg25/eg47/eg163/bg126/bfffffffffbfbg14/bffbg17/bg45/",
  "bg38/bfeg15/bffbg41/bg343/bg210/eg71/eg148/ag22/befffffeg58/bbg50/eg12/bfbg23/eg40/bbg",
  "17/eg11/ag35/eg234/"]

/-- Packed bitset 10 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask10 : Nat := sunMask% [
  "g56/eg35/eg183/eg23/bg46/bg20/bffbffffffffag35/bffbg14/bfffffffffeffffbfffffbg20/ag11/",
  "bg35/ag55/bfbfefffeg11/eg31/eg686/bg15/bfffffffbffffffffag35/bg17/eg47/eg163/bg126/bg2",
  "6/bffbg44/eg12/bffffebg38/bfeg60/bg152/bg11/bg40/bg137/bg210/efffffeg35/efeg27/effffff",
  "feg135/effffbeg21/bfffefffffffffefafffeg31/bffbg10/bbg39/bbfbffffbefefffffag27/effffff",
  "ffbg32/bffffbg30/efffffeg23/eg11/eg121/abg11/bfbbffbfbg60/bffffffffbfbg12/"]

/-- Packed bitset 11 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask11 : Nat := sunMask% [
  "g26/bbbg27/bbg47/bfbg123/bg13/bg27/bffeg23/bffffbfffbg124/bfffffffffefffbffffffbg20/bg",
  "11/bg27/efffffffbg31/bg25/bfffffefffffbfffffeg718/bg18/bffffbffffffefag32/bffag150/bg1",
  "7/bg11/bg48/bg124/bfbg71/bffeg12/bffffeg39/bfebg10/eg48/bg152/bffbfbffffffbg38/bfbg122",
  "/eg14/bg38/eg32/bg138/efffffeg35/eg29/efffffffeg135/efffbbeg25/efffefefffefefffeg28/bg",
  "16/bbg42/bffbfbefefffffbg27/effffffffbg26/efffffeffffbffffbbg12/bffffbffffffefffffeg23",
  "/affffbfffffbefffffffffbg112/bg11/bfbfffbfbg60/bg10/bg12/"]

/-- Packed bitset 12 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask12 : Nat := sunMask% [
  "ffeeffffeffffffeffffeefffffeffffeefffffefffffeg10/eg18/eg11/effffeefffffeffffffffbfbff",
  "fbfbbffbffbbfffffffffbbbfbffffffffbbg15/bbbg28/bg10/bbbg13/afffbfag15/bfffffffbfffffeg",
  "17/eg23/efffffffffbfffffbfbg113/bfbfffbfbfbfafffbfafafffffbfbfafeg11/afffffffffbfbfbg2",
  "5/efffffffafffffafbfffefffffffffbfffffffffbfag11/afffffefffbfbfffffefffffbfffffeg41/bg",
  "661/effffffeffffbbffffefffffeafffffafffffaffffefffffaafffffeg11/efffffefffffaffffaafff",
  "fbbffffabffbfaaffafabg16/bfffafeaffbfffffefeeffffefffeg20/effffffffefffffffeaffffffffb",
  "faaffffafffffaffffffeffffaaffffbbbffffag10/bbg10/abbffffeg17/eg11/abfffaaffffaabg118/b",
  "fffffag16/eag10/abffffeg30/eg10/eeffffaaffffbaffffaaffafafbfaffebg19/afffbfafaag17/eg1",
  "1/effffffffeffaffffaebfafaaffffabbg109/bfffffbffbbfbffbg26/bffbffffffffbfffbg28/bfffff",
  "bbfbffbbg117/ag12/ebfffaefffffeffffeeg16/efffffaffffffeg17/eg10/aeffffffbg117/efffefef",
  "ffefffffefffffffefffffffffefffffefffffffefffefeg27/efffffffefffffefffffeg113/efffafeff",
  "fafffbfafafffffffffbfffffafffbfafafffefefffafafffeg23/efffffffbfffefafffbfafbfffbfffef",
  "abfffffbbfffffffffeeffefefffeffabffffaffefefffffaebg25/effaffffaabfefaabfffbfbfffffffb",
  "fffbfafffbfafffffffffbfafffffefffffag17/eg23/eg11/afffffbfffbg109/bffaffffabfffffaffbf",
  "abfffffeffffffffbffefffffeffffeg36/affffbaffbfaaffbfaaff"]

/-- Packed bitset 13 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask13 : Nat := sunMask% [
  "g222/efffffbg23/bfffffeg175/bfffffffffafffbg11/bg15/ag11/bg27/eg15/bg23/bg19/efffffbff",
  "fffefffffbfffffeg715/bg18/bfffffbffffefffffag36/bg11/bg130/effffffbg29/bg40/ebffffffbg",
  "124/bg82/ebfffffbffffefffefffffbg23/afffffafebg38/eg11/efebfffffbg152/bffbffffffffbg32",
  "/bfffffbffbffbbg117/ag47/efffffag161/efffefffffefffffeg17/eg19/eg27/eg13/eg119/efffeff",
  "fffefffbfefeg15/efffbfffefffefefffefefffeg35/efffffffffbg40/bfffffbffffeg33/effbfffffb",
  "ffffeg21/efffffefffffffffbg13/ag17/eg23/eg11/afffffffffbg112/bg11/bffffbbg28/eg36/bfff",
  "fffffbfebffffffff"]

/-- Packed bitset 14 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask14 : Nat := sunMask% [
  "ffefffffeg11/eg35/eg35/eg17/bg13/bg22/bbg15/bbg29/bg26/efffffbg23/bg23/eg41/bg115/bfff",
  "ffffffefffffag25/ag11/bg27/eg19/eg19/bfag17/efffbfbg11/bfffffeg41/bg661/eg11/bg24/bg10",
  "/bg30/bffffag11/abffffeg89/eg11/eg23/eg77/efffffffbg124/bg28/bg47/efffffeffffffbffffeb",
  "ffffeg27/bfffffbfebg41/bffffefffffefffffebg152/bffbffffffffbg32/bfffffbbg123/ag13/bg39",
  "/bg161/efffefefffffffffeg17/eg17/efeg27/efffffffefffffefffffeg113/efffefefffefffbfefeg",
  "15/efffbfffefffffffffefafffeg31/bfffefefffffafbg37/eg19/eg27/eg11/efeg21/bfffffbg17/eg",
  "23/eg23/eg11/eg122/bffffeffffffbg20/bg50/bfffffbg14/"]

/-- Packed bitset 15 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask15 : Nat := sunMask% [
  "fffeg17/eg17/efffffeg29/eg11/eg11/effffffffbg14/bbg13/bffffffffbbg16/bbg61/ag23/bg23/e",
  "g41/bg113/bg11/afffffag11/bg13/eg11/bg27/eg19/eg19/bfag11/bg23/bg721/bg35/bg24/eg10/ag",
  "11/bffffffag29/bg10/eeg46/ebg10/aag22/bg37/bg39/efffffbg192/eg10/efffffeefffffefffffag",
  "32/afffbfffeag17/eg11/effffffffeffeffffefbfefeeffffebg110/bg11/bffbg29/bffffffffbfffbg",
  "34/bbg137/bffffeg41/eg17/eg190/eg27/efffffffefffffefffffeg123/afffbfbg17/afffbfffaffff",
  "fffffafafffeg31/bfffefffffbfbg141/bfffffeg23/eg23/eg11/efffffbg113/bffag11/bffffeg15/b",
  "g50/eg20/"]

/-- Packed bitset 16 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask16 : Nat := sunMask% [
  "g228/eg215/eg17/eg53/eg812/efffffeg23/eg11/efffffeg59/eg11/eg47/eg11/eg251/eg47/eg11/e",
  "fffffefffffeg38/eg47/eg11/eg356/efffffefffffeg29/eg17/eg11/eg350/eg23/eg17/efffffeg35/",
  "eg38/effffffffeffeg17/eg26/eg11/eg23/eg17/eg29/eg23/eg11/eg164/eg47/efffffefffffeff"]

/-- Packed bitset 17 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask17 : Nat := sunMask% [
  "fffffffff7fffff7fffff7g11/7fffff7g23/7g11/7fffff7fffff7g11/7g17/7ff7ff77g19/7ff7g14/7f",
  "7fffffff7g16/77g17/7fff7f7fffffffefffeffff77ffff7g11/7ffffffffeg15/7ffff7eg10/77ffff7f",
  "fefffeffff7ffefff6g121/7f7f6f6fff6fff7fffffffef6f5fffffffffefdg13/6fefff6fffffffefffef",
  "ffffffefffefffdfffffffff7fff6g223/efffefefffeg11/efefffefffffefeg11/efffeg13/efffeg29/",
  "eg227/eg17/eg11/6g17/efffffeg11/eg11/6g139/6ff76fff77ffffdfff7f776f6fffffeg11/6g20/7ff",
  "fff7ffefff7fff57ffffffff7f7f7ffff7fffff7g23/7g20/7g41/7ff7ffffffff7ff7ff7ff7fffff7g12/",
  "ef7ff7g20/7fffefffffefffffff7fd7fffff7g14/7ff7ff7fffef7fffff6f7fff6g17/6fffff6fffffefd",
  "fffffffffeg11/efffff6g19/dfffffffff7g14/7efffffeg15/77eg28/7efffffffffd7fffff7ffffffef",
  "ff77fffff7ffff7fffffffff6ff7ffefffffef77g14/6fffffeg20/7ffefffff6ff7ffffffffeff7ffff7f",
  "ffefffff7f7g114/7fffff77fffff6g41/6ffff76g11/6g10/7g11/76g10/7ffff776ffff77fff7g11/dfe",
  "ffff77fffdg11/7fefffff6g16/7fffff76fff77fffff76fffff6g21/7g35/7g175/eg11/efffffefffffe",
  "g23/eg23/eg133/efffffffffeg19/efffefefdfffffffffefffefefffffeg21/efffdfffefffeg13/7f77",
  "ff6ff7eg11/efff5fef6fffefffdg13/effff7ffefffff7fd7fffff7ffeff7efff57ffefffef7f7fef7fff",
  "ff6fffef6fff6g11/ef6fff6g19/7fff7fefff7fefffff6fff7fffff7feg11/6fffefffffeg109/7fffff7",
  "f7f6ffff76g11/ef7f577f7ff7g23/76fffffffffdf6ffff77ffff76fff7fff7ff7efff7fef"]

/-- Packed bitset 18 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask18 : Nat := sunMask% [
  "g312/eg125/7g23/7g11/eg29/eg902/7fffff7g23/7g83/7g23/7g41/7g23/7g230/eg56/7ffffffff6ff",
  "7g11/7ffffffffeg773/eg59/eg104/7ffffffff7ff7g11/7fffff7g236/7g89/7g11/"]

/-- Packed bitset 19 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask19 : Nat := sunMask% [
  "g232/7ffff7g11/7ffffffffeg15/7ffff7g11/77ffff7g11/7ffffff6g121/7fff7f6fff6fff7ffffffff",
  "f7g27/6g13/efffefffffffefffeg17/6g769/eff7effff7g14/eg17/eg26/7ffeffffffff7g17/7fffff7",
  "g23/7g20/7g62/7fffff7g42/eg22/7g17/7ffffffeg118/7efffffeg16/7g29/7g11/7g12/efff7g21/ef",
  "ffffefffffff7g15/efffffeg20/7ffffffff6ff7ffffffffeff7ffff7fffeg177/eg17/eg23/eg10/7fff",
  "f776ffff7g18/effff77g17/eg28/7g11/77fffffeg439/efffffffffeg19/efffeg13/efffefefffffeg2",
  "1/eg11/eg19/7ff7g18/eg28/7ffefffff7ffffffff7ffefffeffff7g20/6fffff6fff6g13/7fff6g19/7f",
  "ffffeg11/6fffffffff7feg11/efffefffffeg115/7f7f6fffff7g59/6fffff7fffff6fff7fff7fffeffff",
  "fff"]

/-- Packed bitset 20 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask20 : Nat := sunMask% [
  "g222/efffefffff7g71/eg11/6g121/7f7f7f6fff6g13/6f5g25/6feg15/eg25/7fff7g769/efffeffffff",
  "fffdfffffffeg19/eg107/7g59/7g47/7fffeg37/7fffff7fffef7fffff7f7fff7g31/dg73/efffffeg15/",
  "7feg53/eg15/7fffffffff6fffffeg59/6g23/efffffff7g169/6g17/6g23/eg15/7f6fffff7g17/efffff",
  "7fffdg13/eg41/efffffeg439/efffffffffeg23/efffdfffffffffefffefeg27/efffffffeg17/7fffff7",
  "g21/efffffeg47/efffffffefffeg223/7fffff7f7f6fffff7g59/eg11/6fffffff7fffefff7fef"]

/-- Packed bitset 21 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask21 : Nat := sunMask% [
  "g222/efffeg47/7g41/6g121/7fff7fefffeg41/6feg15/eg25/7g227/efffefffffeg23/eg13/eg21/eg2",
  "87/7g47/7g153/dg177/7g125/7g95/7g15/efffffeg97/efffffeg59/6g23/efffff7g129/eg41/6g17/6",
  "g23/6g17/6g29/7fffdg55/7fffffeg257/eg181/efffffffffeg23/efffdg13/efeg35/eg51/eg17/eg47",
  "/eg325/"]

/-- Packed bitset 22 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask22 : Nat := sunMask% [
  "ffeeffefefffefeefefeeefeg15/efefeeefeefeffeeeeffeg13/eeffeg13/eefffffeefffeeffebbbfbff",
  "ffffffbbbfbg19/bfbbbffffffffbbbbffbbbbg18/bffbbbbfbbfffbbfbfffffffbbbfbfbfafffefeffeba",
  "affafbaffag13/baffafeeffeafaffafebffaaaaffefffffffeeffeffffffaaaffefaafffffefffbabffab",
  "baebfeeeffeaeaefbaabebag13/bafbbbaafbbffffffeeaebaaabefafffffffeeefeabefbeaaaefffabfba",
  "eefeffaefebabbafffefeffeaaeffaaeaffag14/affabaafffbfaffaaeaffafbbffbfffffffeeffeabeffa",
  "aaaffefebffafeffffaaaffebbaabfffeffefaaafaaaaabag13/baababeabbfaffabaaeaabeaaaafafffff",
  "ffeeefeaeefbaaaabffffafbaeeeeffbaeabag12/bbfffbaaffbag13/bffbabaffbaafffbaaeffbaaafffa",
  "fffffffefffebbfffaaafffffaffbaeeffffaaffbag216/bffabfeffffeaffffeg22/babffabeaffabaaff",
  "abafffafag12/affafaaffafeffffbaeffeffffffbag216/bfafbfeeeffeabaffababebag14/eefebababa",
  "afaabaaeaeffffbbfbffffffffeffeaaeafabbfbfffaafbaeeeeffaaaafabfaeffeeeffeaeaffaaabefag1",
  "3/baffabaaffaafaefaaeaefaaafffbfffffffeeefeaaeefaaeaefffaeffaefeeffafaefabbbfbfeefffea",
  "aaffeaaafbeg18/baffbebfbfbfaebfbeaaaffeg12/abefbeg12/eeeffffabfbeg109/baabffeeffefaaaf",
  "afafbbag14/aabafababaffaabaffbbbbfaaffag13/aefbafbaffefaafbafffffffafaffbbeabfeeeffeg2",
  "5/beabbbbeabaefeffeeeeabaaaeafaffffffffeeffaafabafaeafefaefbfffeeffaaeabg115/eefffeaab",
  "bfag23/ebabbbfffbbbaaebbbbaffbfefffffffefffeaafbbaeabbfefabfbaeeffffaabbbag109/baebfff",
  "fffefaaefafaaebag13/baefefaefbfffeebafeafbaffbefeg13/beebafabffefaeffaffefffffeffebbaa",
  "bfeeffffeeeeffaaaebbg13/baabbffeeffafaabbeeaabbafeafbfffffffeeeffaafabbeefefffbaffbeee",
  "effabaabbbbaaffeeefffaaaafeaeaafag13/bfafabbfbfbffffffaeaafafaaafaffffffffeeffbbfbfbba",
  "aafefaaffeefeefffaaafabfffffeefffebbfffbaeffbag13/bffbabaffbaafffbaaeffbaaafffafffffff",
  "efffeaafffaaafffefaffbaeeffffaaffbabbafbfeeefffaaaffaaaafbg14/bafbabaafbeafafbfaeafbea",
  "aag10/eefffbbffbbfaaffefbbfbbffffffaaafbaffeeffeeeffeg27/efefeeefeefeefeeeeefeeefefeg1",
  "2/eeeeffeeeffeffffffeeeefffffffffbaebffeeffeaaaefabbffbbg14/aebabaaebaafafbaeefefeeaaf",
  "fafffffffeeffeabeebaaaaefefeeffeefeeg10/eeffeeeffeaaaafaeefefeg13/baababeaabaafaabaaef",
  "abaafaafaffffffffeeffaafabaaaaafefaafbaeeffffaaabbabbaaffeeeffeaaaafaaaaabag13/baefaff",
  "ffffefabbafeffbaeefefefffffffeeefeffffffaaeafefaffbaeeeeffffffff"]

/-- Packed bitset 23 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask23 : Nat := sunMask% [
  "g44/efffffeg53/eg123/bg28/afffffeaffffaffffffag16/effffffbg17/bffffbg23/bg14/bffbffbff",
  "bg38/bg19/bbg12/affffbaffffbg18/bfafffbfbffbefefffffbffbg36/afafffffafbg12/aafffbg15/e",
  "fbabfafffag11/afaffbg17/ebfbfffffffffefffffbfefbbg336/bffffeg23/afffffebffffag11/bg18/",
  "bffbg253/effffbg15/effefffffeffbg26/efffffefffbg16/afffffefffffffffeffffeeffffeg14/eff",
  "fffeffeefeg35/eg15/efeg20/eg29/eg35/eg134/eg19/bg15/abbfffbfffffbg11/ag23/ag18/bffffeb",
  "g34/ebffbfefffffefffffefffbfebg22/eg17/ebg163/eg23/eg11/eg130/bg18/bg14/efffffefffffeg",
  "59/bbg14/ag31/bfffefffffaffbg20/eg17/afbbg14/eg73/eg17/eg129/eg21/bafffffeffffffefffff",
  "eg28/eg12/efffbbg41/effffffefeg33/efeffeffffffeg13/bfbg12/bffffbbg14/eg11/affaffffffff",
  "ag14/effffffffeffeg128/abffffffffaffbfaeffffeg14/afffffffffefbfffffffffeg23/affbfeffff",
  "ffeg11/"]

/-- Packed bitset 24 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask24 : Nat := sunMask% [
  "g50/eg206/bg11/bg77/bg17/bg78/effffbbffffbg18/bfafffbffffbffeffffffffbg44/eg19/bg17/bb",
  "ffeg20/bg41/bg665/effffbg24/eg35/eg26/efffffffffeg35/efeg317/bg66/bg38/bfefffffefffffe",
  "fffbffbg41/bg163/eg206/eg66/bg14/bg41/bg23/eg35/eg244/efffffeg58/bbg41/effffffffeg38/e",
  "g35/bffffbg30/ag35/eg128/bbg11/bfbg90/"]

/-- Packed bitset 25 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask25 : Nat := sunMask% [
  "g362/bffbg78/effffbg26/afffbffffbffefffffbg39/efffffffffbg33/effbffag17/bffbg707/eg65/",
  "eg26/eg35/eg86/eg29/eg35/eg176/bg17/bg47/ebg38/bfeg11/eg212/eg35/eg164/efffffeg65/bbg5",
  "6/bg23/eg17/eg370/eg70/bg12/bg20/eg14/ag23/eg11/eg129/bg11/bfbg90/"]

/-- Packed bitset 26 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask26 : Nat := sunMask% [
  "g228/bg35/ag35/bg17/bg49/bg61/bg13/afffffeg29/bfbfffffefffffbg41/eg47/eg17/eg41/efbg37",
  "3/bg35/bffbg346/eg41/eg41/eg17/eg263/bfffffbg11/ag23/eg23/ebg52/eg47/ebg370/eg65/bbg56",
  "/bffbg20/eg17/bfbbg88/eg17/eg305/eg71/bg11/ag156/bffffffffbffbg92/"]

/-- Packed bitset 27 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask27 : Nat := sunMask% [
  "g50/eg177/bg47/ag23/bg67/bg61/bg13/efffffag25/afffbfbfffefefffffbg47/eg15/ag23/bfefffa",
  "g11/ag35/eg709/bg36/bg22/eg47/eg317/bg17/bg42/bffffebg38/bfeg11/efffbffbg41/bg370/efff",
  "ffeg59/bbg14/ag35/efffffbffbg20/eg257/eg21/bg13/efffffeg95/efeg33/eg11/eg13/bg47/ag11/",
  "bg156/bg11/bg68/bffbg20/"]

/-- Packed bitset 28 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask28 : Nat := sunMask% [
  "g12/effeg23/effffffffeg25/eg29/eg113/efffffffffbfbffffffffeg14/affffffffeafbffeg20/eff",
  "effffffbg17/bfffffffbfbfffffffbfbffbg20/bfffffbffbg12/bfbffbg12/bfffffbg17/bfffbbffeg3",
  "5/bg11/bffbffffffffbg20/bg20/afffffffbfffffffffbffag20/affeffafffffffbbffffffffaffbg16",
  "/bbffag17/efbag12/bffffbfffffeg16/bebffffabffffaffffffeg16/ebffffbbg17/effffag219/ag13",
  "/eg24/bffffebffffafffffffffefbg18/bffafefffffffffeg241/eg34/beg20/effefffffeg26/aeg13/",
  "afffffeg20/effaffbg14/bffffffffeffffffefbffeeg16/aefag12/effffefffffeg23/eg30/effffeg1",
  "2/eg10/eg110/bebfffffffffbffeg20/bebeffbfffffbfbfffffffffag26/eg20/eag34/eag20/bfeag14",
  "/bffafbfffbg14/bfebg330/bfffffffffbg23/aeffffeg17/bg18/ebbffbg17/efffffbag46/bffbfffff",
  "fbffbfbg18/effeffffffffeffeffaffag14/eg73/efffffffffefefffffeffeg23/eg17/eg18/bg16/eff",
  "fffebg172/eg11/efffffffffeg17/effffeffeffffffffeeg11/ebg33/eeg10/bg23/eg11/eg33/afbfff",
  "eg23/bfbfffffbg27/efffbfafbfffffffffefffffafbfffffeaffffffffaffafbeffffeg14/eeffffffff",
  "effffaffffffeffeg35/effffffff"]

/-- Packed bitset 29 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask29 : Nat := sunMask% [
  "g218/eg35/affffffffefffffeg23/eg32/bg14/bg20/bg39/bg82/bffffffffbg41/efffffffbg33/bfff",
  "ffbg17/bffbg16/bbg351/bg13/eg30/bffffag11/bg18/bg256/eg65/eg41/eg29/eg107/eg35/eg134/b",
  "fbg33/bfbfffbg17/bg47/ebg100/eg331/bg77/bbg26/bbg56/bg23/eg17/eg17/eg73/efffffffffefff",
  "ffffeg260/eg11/eg58/bg33/eg47/eg131/ebffffffffeffbfbg20/efffffffffeg59/"]

/-- Packed bitset 30 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask30 : Nat := sunMask% [
  "g74/eg29/eg149/efffffffffeg25/eg35/bfffffffffbg25/bg39/bg23/bfffffffeg59/bg41/bg17/bg2",
  "3/bfffffbg17/bg19/bg23/bg328/bg44/bg35/bg313/eg361/bg35/bg70/bg34/eg21/bffbg14/bg25/eb",
  "g330/bg77/bg85/bg133/efffffffffefefffffeg317/eg13/bg33/eg47/eg33/bfbg29/bg37/bfbg11/eg",
  "13/ebffffffffbffbg22/efffffffffeg59/"]

/-- Packed bitset 31 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask31 : Nat := sunMask% [
  "g15/eg58/eg179/eg35/eg35/bfffffffffbfbg23/bg21/bfbg15/bfffffbg17/bfffffffeg59/bg41/ag4",
  "1/bfffffbg17/bg19/bg37/bg27/bfbg17/eg17/bg248/ag38/bg20/eg20/bg14/eg298/eg114/eg104/eg",
  "17/eg122/ebg35/bg70/ag34/ebg62/bfebg330/bg106/eg56/bffbg130/efffffffffefefffffeg330/eb",
  "g33/eg81/bfbg63/efffbfbfbfffffffffefffffafbfffffeaffffffffbffag22/eg21/effeg44/"]

/-- Packed bitset 32 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask32 : Nat := sunMask% [
  "g218/efffffffffbfbg23/afffffffffafbg33/bg17/bfffffffbfbfffffffbfbg23/bg39/bg23/bfffbg5",
  "1/bg11/bg41/afffffffbg33/bfffffbg17/bg43/bg328/bg38/bfffffbg35/bg349/ag41/efffffbg35/e",
  "g17/ag221/bfbg33/bfbfffbfffffbg11/ag48/bg34/ebg64/ebg330/bg105/bg47/bfffffffffbffbg38/",
  "affbg88/efffffffffefffffffeg305/eg25/bg33/eg11/bg69/bfbg27/bfbfffffbg31/bfbfbg15/afbff",
  "fffebffffffffbffbg22/efffffffffeg11/eg47/"]

/-- Packed bitset 33 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask33 : Nat := sunMask% [
  "ffffffeffffffffefffefeg51/eeg33/bfffbfffffffffbg63/bffbg20/bbbfffbfefffefffffbfbg22/ba",
  "g35/eg23/efffbfbfffbfeebffeffffbffffffefeg15/befffbg17/ag13/efffafffbffag10/effeffaffe",
  "ffffag35/ag23/bg23/ag17/effffbffbffffffffeg23/bbfffffbg17/bg10/effffffffbffabg16/bg16/",
  "bfffffeeg20/bfbeg29/effffbg17/eg227/bfffbg35/bfbffbg17/bg23/bg255/efeg16/efffffbg29/ef",
  "fffefafffbfbg10/eefffffbffffbffffeffffffbffffefeg22/eg28/efffffefffffeeg11/efffffaefff",
  "ffffffefffffefffffeg23/eg16/efeg15/eg17/efeg120/efffeg54/eg45/bffabg32/bebbg38/eg22/bb",
  "eag330/bffffffffefffffeg89/bbefffffffffefffffefeg15/bfffffffeg14/affafffffffffeg11/efe",
  "g14/abfaffbbbbg35/bffbffbg16/ag15/bffbfffaebffffffffefefffffag221/eeg41/eg17/eg17/efff",
  "feg11/eg12/ebffeg30/eg34/eefffffffbffeg13/eg10/eeffffffffbebaffeefeg52/efffeeffbffaaag",
  "14/ababffbbeaffffffffbefaffeeg18/eg21/effeg23/ag20/"]

/-- Packed bitset 34 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask34 : Nat := sunMask% [
  "ffffffeffffffffeg58/eg141/bfefffefffffbfbg59/eg27/bg87/bg27/eg59/bg41/eg47/bg17/bg369/",
  "bg41/bg44/bg280/bg29/effffffafffffbg17/bffffbg41/eg41/eg11/efffffaeg221/eg58/eg45/bffa",
  "g35/bg64/eag436/beg56/affag23/eg14/affag88/efffffffffefefffffeg282/eg17/effffeg11/eg12",
  "/eg106/eeffffffffbfbaffeg59/efffbfffaag14/afbbffbfeaffffffffbffaffeg41/effeg23/ag20/"]

/-- Packed bitset 35 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask35 : Nat := sunMask% [
  "ffffffeffffffffefffeg53/eeg147/eg31/eg35/eg33/bg11/bg24/bg22/bg17/bffffffbg16/bfffffff",
  "eg59/bg41/eg41/bfffffbg17/bg19/bg37/bffffffeg20/bfbeg29/eg292/bg300/eg18/efffffbg29/eg",
  "35/bg16/eg53/efffffefffffeg18/bg22/eg23/eg34/eg17/eg122/eg104/bffag34/ebg62/bfeag330/b",
  "g14/eg91/eg56/affag38/affag88/efffffffffefefffffeg330/ebg68/effffffffbg37/bebbffeeg58/",
  "efffbffabg15/abbbffbbeaffffffffbefaffeeg18/eg21/effeg23/ag20/"]

/-- Packed bitset 36 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask36 : Nat := sunMask% [
  "ffffffeffffffffeg58/eg147/eg67/eg35/eeffffffffbffffffeg22/bg17/ag13/efffag31/eg59/bg23",
  "/ag17/eg47/bg17/bg10/eg46/bg29/bg326/bg297/eg24/bg77/bffffeg53/eg30/bg22/eg40/efeg15/e",
  "g140/eg107/eg35/bg39/eg24/eeg345/eg91/eg56/affag38/affag41/bfffffbg16/ag18/bffffebg16/",
  "ag330/eg69/effffffffbg27/eeg15/eg58/eeffbfffaeg14/ababffffeeffffffffbeffffeeg40/effeg2",
  "3/ag20/"]

/-- Packed bitset 37 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask37 : Nat := sunMask% [
  "ffffffeffffffffeg58/eg143/efffefffffbfbg59/eg27/bfbg15/bg24/bg40/bfffbg27/eg83/ag17/eg",
  "88/eg41/eg23/eg29/eg337/bg255/eg24/bg42/bg27/eg11/eg24/eg28/eg11/eeg17/aefffffffffefff",
  "ffefffffeg23/eg16/efeg15/eg140/eg107/eg35/bg64/eag437/eg15/eg17/bg22/effefffffffffeg28",
  "/abfag41/bg22/eg18/bffffebg16/ag330/efffeg65/eg11/eg24/eeg14/eeg54/efffefffbffeaag14/a",
  "bbbffffeeffffffffbefeffeeg40/effeg23/ag20/"]

/-- Packed bitset 38 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask38 : Nat := sunMask% [
  "fffeffefeffffffefffeeeg17/efffeefffffffffeeeg16/eg18/effffffeffffffffbbbg10/bbg22/bfbb",
  "g15/bbbg19/bffbbfffffffffbfbg13/bfefffefffffbabfffffeg16/bfffffeg11/ebfffefeg10/eg11/b",
  "bfffffafffffefffbfbg11/efffffbffffbbg16/bfffffbbg11/afbg20/bffbfffefffffbfbg11/bfffbff",
  "fffffffafffffafag35/bg29/ag17/effffbg11/affffaag17/bfffffeg10/aeffbfeg17/aefffffafffff",
  "fffbffeffffbaffbg651/afffffeg10/abeg17/efffabag10/aeg21/afafffbfbffffafbffffffffaaafff",
  "faefffeeffffefffffabeg15/bffffffeg10/eeg16/efefffbfffffeefffffefffffeeffffaefffbbffffe",
  "fffffabffffeag22/ag11/effbfffeg16/bffbg15/effffabfbg112/efffefffffeg25/efffeg18/eg16/e",
  "ffffffeg16/efeffbfeaffefeg30/abfbfeaffffffffefeeg17/eg10/eaffffefbfffeeffffeabg115/eef",
  "fffabbbg26/babbffffffffaebfbfeg12/effffaafbbffbbbffffbfbfeeffffbabbbg110/bag10/abffffb",
  "aeg15/bfefffaeg11/bffffffeg15/bfefffbbg11/eg10/bbag14/babeg15/bfbbffffeffffffffeebbbfe",
  "ffefffffffffefefffbfbbffefeg14/bbbabffffeffefeffffffeffeffeg17/eg35/eg10/eeffffefffffe",
  "fffffeeg110/bfffffefffffafffffag21/bfbg11/afffbfeg17/bfffbg11/bg19/efeg30/efffffeg10/e",
  "effeffeg14/effeffffefffffffffefeg11/aefffeeg30/ebg13/eefeffefeg10/effffaffffffebfffffe",
  "fffefeeg10/eeffeeefffaabaffeefeg20/beg10/aefag17/effafffbffaaaffffafffffffffbabbbfbbea",
  "ffeeefffaefaffeeeg16/bfeg20/effeg21/efaffffffbg13/"]

/-- Packed bitset 39 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask39 : Nat := sunMask% [
  "ffffffffeffffffefffffeg17/eg16/eg35/effffffeffffffffbfbg37/bg15/bbg34/bfbg19/efffffbg4",
  "7/eg41/bg13/eg35/bg11/ag35/bfbg11/bfffbfffffffffafffffag37/bg47/eg21/ag35/bfffffeg17/e",
  "g23/bg661/eg30/eg16/bg24/efffffbffffafbfffffffffaaffffaeg40/eg11/eg18/eg16/eg11/aeg64/",
  "eg35/efffffffbg112/eg58/eg42/effffeaffffeg30/abfbfeg11/eeg29/affffefbfffeeffffebbg346/",
  "eg17/eg16/bffffffeg17/eg28/beg17/eg32/effffffffeg11/eg26/bfbeffffffffefeg83/efffffefff",
  "ffeg225/efeg30/eg16/eeg38/efeg11/bfffffeg30/eg17/effffeg35/eeg116/bfeaffefeffffffaffeg",
  "20/eg20/eg26/ag20/"]

/-- Packed bitset 40 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask40 : Nat := sunMask% [
  "g21/eg17/effffeg171/bfffffefffffbg47/eg41/bg49/bg11/bfbg23/bg27/bg15/eg37/bg47/eg61/bg",
  "718/eg34/aeg23/afffffbg16/aaffffaeg17/eg22/eg41/eg17/aeg221/eg35/eg22/eg42/effbfeag35/",
  "abg15/eeg46/eag347/eg17/eg70/beg17/eg38/effeg23/eg14/bffeffffffffeg79/eg11/efffffeg258",
  "/eg17/eg23/effffeg11/eg11/beg35/eg17/eg52/eeffffffffbffaffeffeg32/affag24/bfffaag14/bf",
  "bbffbfeaffefffffbffaffeg20/eg20/effeg23/ag20/"]

/-- Packed bitset 41 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask41 : Nat := sunMask% [
  "ffffffeffffffffefffffeg22/efffffffffefeg51/bbg11/bg43/bg20/bfffbg25/bfffffefffffbag46/",
  "eg12/eg28/bg42/bg20/bg23/bg11/bg31/eg37/bg29/ag17/eg16/effffeeg34/eeffbfeg17/aefffffef",
  "fffffffbfffffffbg672/efeg21/ebg34/efafffffbffffbfbfffffffffeefffffffffeg11/efeg22/eg10",
  "/eg17/eg11/eefffffeg11/aefffffffffefffffefffffeg23/eg11/effffffeg156/efffeg35/eg18/eg1",
  "6/effffffeg18/efffffag35/bg16/eeg34/efbfffffffffeag435/bfeg15/efeg15/bfffffffeg17/efff",
  "ffffffeg11/efeg14/bbfag88/eg17/eg330/efffeg47/efeg15/eg11/effffffeg18/effffffffbafaffe",
  "efeg32/aefag20/efffbffeaaffffbfffffffffbbbbffbbfaffffffffbefeffeeg17/bg22/effeg23/afff",
  "fffbg13/"]

/-- Packed bitset 42 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask42 : Nat := sunMask% [
  "fffeffffeffffffefffeeeg17/effffeg11/eg16/eg34/bbg35/bfbbg16/bg20/bffbbg37/beg29/eg16/e",
  "g41/bg125/bfffffag37/bg47/effffbg11/effffaag34/bg23/aefffffaffffffffbfffffffbg673/bg18",
  "/effffbg36/ag10/afbfffffffffeefffffeg40/eg28/efefffffffffeefffffeg11/aefffffffffefffff",
  "efffffeg23/ag14/bfffeg19/bg20/abg114/efffefffffeg29/eg18/eg16/effffffeg16/efefffffafff",
  "feg30/abfffeaffffffffefeeg17/eg16/efbfffffffffebg122/bffbg27/bfbffffffffbfffbg19/bffbb",
  "ffbg149/bfeg15/bfffffbg19/eg21/bg148/eg67/efffffeg11/eg151/bg13/efffbfeg21/bg140/eeg30",
  "/eg14/effeg15/effffaffffffeffffffeg123/bbfafffeeffffefaffeeeg16/bg22/eg24/efeg20/"]

/-- Packed bitset 43 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask43 : Nat := sunMask% [
  "eb76f2ee6232fa62fffeeefefbff3ffe623feaff72fa6233ffffffea623bff7f77eff232eeeabaefff33fa",
  "6a32eaebbbffffffeb66f2bb3bf3bf7bfffb3fbg15/7f77fffffffb3b3bffffffbb7b3bffffffbffb33fff",
  "fffffbf3ffb3b33g12/bb3bf3ab23f2aee332ba23bfffffffaff33ffa333fafff72fef776ffffffaa233be",
  "eff76eff776aaebfaffa33fffffffaa2332ffffffbf33f3af62f2ae6236ba6afffeeeffaff23faa6f33aaf",
  "b72fb7333ffffffae623bee6776ffffffbbfbfbaff236fa6233ab633afffffffe66f6ab66f2ae76b2fe6ff",
  "fefeefeaff6ffaaf633aaff72g13/b377bee677faffe36fffffffea63ffa2732aa2732ffffffee6ef6eff6",
  "f7fef676ffffffeefeffeff67fee76f7fffffffe7676ffffffee7f7fee7776eff6fefefefeeef6f6fe7676",
  "ee7776ffffffee76ffab62f3ef6677bf22ffffffffbbf23fabf2ffabfbfbff2233ffffffab223bff677faf",
  "ff33abaabbafa233ffffffab23f3ffffffeb22f3af22f2ae663afe66ffffffffaff23fae2a33affbf2fef3",
  "32fffffffe223bee6776affaf3aeaabaffb3b3fe223fae2732ffffffae22f6ef32faee623ffaf6bfeefefe",
  "eff67fea223beafb7afe223ag12/eeeffeeff23aeaaafaeea33ffa223aea2f3affffffee22feff7ff3fff3",
  "33fb33bffffffffbffbffffffffbfb73fbbbbbfffffffb3ffbff7f77fff3f3g13/b33b3fb3333ffffffff3",
  "ffffb22f2fe62bffee6fffeeefefff2bffb22b3fafbf2fa2fb2fffffffaa2bbfe6ff6fff2b2ffaabafffff",
  "ffa22b2ff27fffffffffa22f2g109/b2fffff7b33fb2fbg14/e2a33fafbf2fa2fb2fffffffffb3bfe6f76f",
  "ffe76fffabafeaab2fa6a32fa2f3g15/33f7fe6f76fb33bffefefefbf33ffa2f37fffffffb2236fffffffa",
  "22bfff6776fff236fababeffaff7fa2f36fe2336ffffffff22f6ebabfafefbbafaabbfeefffefffbbfffff",
  "ffeafbfafafbbaffffffeafbbbeeeffeeffbbafaabbfefabbafaafbag13/bbbfbg110/e6f6feef76fef6ff",
  "fefefefff67ffee6ffffff76fee676fffffffee67ffee7f6fff676feeffefeee76feef77fee776fffffffe",
  "e6f6bb33f3ff7777bb33bfffffffbbfbbfffffffbbfb73fb3333ffffffbb333bffffffbffb3bbbbfbbffb3",
  "73fbbfbbbb3333ffffffff77f7ab2fffae7f7fba2fffeeefffabffffaa2f3fafff7ffaff3fffffffaa2fff",
  "ee6f7fafff3faaafffbeaf3fffffffbaafbfffffffba2fffff77f7bf73ffbbbbbffffffffbff3g14/b333f",
  "ffffffbf333bffffffbff333fbbbbbbfbbbbfbf333ff7f77ffffffbbb3f3ff66fffffffffeeeg11/efffe7",
  "f7ffefffffef67ffffffffe667ffef77ffff67fffeefffee6fffe767fff777ffffffffef6ffbffefafffff",
  "fbafebfeefffeabfebfaafebbaafffafbfebffffffffbffbbffffffafffbaaafefafffffffbfffbaaffbaf",
  "fffffeefefebba2feaee2fafee6fffeeefebbfffffae2fbaafffafaa3faffffffaaa7fbeee7feaff2fbaaa",
  "affffb7fffaa2faaba3faffffffaaf3faffffffee6732g12/eff33feafbbbeefb72fe2332g12/eee777eff",
  "332fbbbbbeea332fa733feaa332fffffffaa3f2g108/ab26f2aeefbfbbaebfffffffaff63fea2633ffff72",
  "fe273fffffffaaa63ffe67f6aff632aeeefaaea636fa2632aa2736g12/eff2f2eff2b6fff2bfeffeffeff2",
  "bffffab7effbf2fff2b2fffffffff2bbeff7f7eff2b6fffebaeff2b2ffffb2eff3bfffffffeff2f2af22ff",
  "ae6f3g13/aff23faef23faefbfffeeeffffffffee227fee677faff23faeaabfafe23ffef27fae673ffffff",
  "fff2fffab62f2ae6232ba22bfeeeefeabf2ffffffffafff72g12/aa323bfff776fff2f2aaaabaaeaf32fa2",
  "232aaabbfffffffaaaaf2ab62f2ae62ffba62bfeeeffeeff67fab6633bbfb73fa6232g12/eef776aff232f",
  "fffffaee232fae232aa633g13/"]

/-- Packed bitset 44 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask44 : Nat := sunMask% [
  "eb72f2ee6232fa62bffeeefefbff3ffa623feafb72fa6233ffffffea623bff7f77eff232eaeabaefff33fa",
  "6232eaebbbffffffeb62f2bb3bf3bf7bffbb3fbg15/7f77fffffffb3b33ffffffbb3b3bffffffbffb33fff",
  "fffbfbf3ffb3b33g12/bb3bf3ab23f2ae6332ba23bfffffffaff33ffa333fafff72fef776ffffffaa233be",
  "eff76eff776aaabfaffa33fffffffaa2332ffffffbb33f3ab62f2ae6236ba62bffeeeffabf23faa6f33aaf",
  "b72fb7333ffffffaa623bee6776ffffffbbfbfbaff236fa6233ab6332fffffffe66f6ab26f2ae7632fe6ff",
  "fefeefeabf6ffaaf633aaff72g12/bb373bee677faff636fffffffea63ffa2732aa2732ffffffee66f6eff",
  "6f7fef676ffffffeefeffeff67fee76f7fffffffe7676ffffffee7f7fee7776eff6f6fefefeeef676fe767",
  "6ee7776ffffffee76ffab22f3ef6677bb22bfffffffbbf23fabf2ffabfbfbfb2233ffffffab223bff677fa",
  "fff33abaabbafa233ffffffab23f3ffffffab22f3af22f2ae6232fe66ffffffffaff23fae2233affb72fef",
  "332fffffffe223bee6776aff2f3aeaababfb333fe223fae2332ffffffae22f6ef32faee623ffaf2bfeefef",
  "eeff67fea223beafb7afa223ag12/eeeffeeff23aeaaafaeea33ffa223aea2f3affffffea22fefb3ff3ff7",
  "333fb33bffffffffbfbbffffffffbfb73fbbbbbfffffffb3ffbff7f77fff3f3g13/b3333fb3333fffffffb",
  "3ffffb22f2fe62bffe66fffeeefefff2bffb22b3fafbf2fa2fb2fffffffa22bbfe67f6fff2b2ffaabaffff",
  "fffa22b2ff23fffffffffa22f2g109/b2fffff7b33fb2fbg14/a2a33fafbf2fa2f32fffffffffb3bfe6f76",
  "fffe76fffabafeaa32fa2a32fa2b3g15/33f7fe6f36fb33bffefefefbf33ffa2f37fffffffb2236fffffff",
  "a223fff6776fff236fababeffaff7fa2f36fa2336ffffffff22f6ebabfafefbbafaabbfeefffefffbbffff",
  "fffeafbfafafbbaffffffeafbbbeeeffeeffbbafaabbfefabbafaabbag13/bbbfbg110/e6f6feef76fef6f",
  "ffefefefff67ffee6ffffff76fee676fffffffee67ffee7f6fff676feeffefee676feef77fee776fffffff",
  "ee6f6bb33f3ff7777bb33bfffffffbbfbbfffffffbbfb73fb3333ffffffbb333bffffffbff333bbbbbbffb",
  "373fbbfbbbb3333ffffffff77f7ab2fffae7f3fba2fffeeefffabffffaa2f3fafff7ffaff3fffffffaa2ff",
  "fee6f7fafff3faaafffbeaf3fffffffbaafbfffffffba2fffff77f7bf73ffbbbbbffffffffbff3g14/b333",
  "fffffffbf333bffffffbff333fbbbbbbfbbbbfbf333ff7777ffffffbb33f3ff66fffffffffeeeg11/efffe",
  "7f7ffefffffef67ffffffffe667ffef77ffff67fffeefffee6fffe767fff777ffffffffef6ffbffefaffff",
  "ffbafebfeefffeabfebfaafebbaafffafbfebfffffffbbffbbffffffafffbaaafefafffffffbfffbaaffba",
  "ffffffeefefebba2feaee2fafee6fffeeefebbfffffaa2fbaafffafaa3faffffffaaa3fbeee7feaff2fbaa",
  "aaffbfb3fffaa2faaba3faffffffaaf3faffffffee6332g12/eff33feafbbbeafb72fa2332g12/ee6777ef",
  "f332fbbbbbeea332fa333fea2332fffffffa23f2g108/ab26f2aeefbfbbaebfffffffaff63faa2633ffff7",
  "2fa273fffffffaa263ffe67f6aff632aaaefaaea636fa2632aa2736g12/eff2f2eff2b6fff2bfeffeffeff",
  "2bffff2b7effbf2fff2b2fffffffff2bbeff7f7eff2b6fffabaeff2b2ffffb2eff3bfffffffeff2f2af22f",
  "fae6f3g13/aff23faef23faefb7ffeeeffffffffae223fee677faff23faeaabfafa23ffef27fae233fffff",
  "ffff2fffab22f2ae6232ba22bfeeeefeabf2ffffffffafff72g12/aa323bfff776fff2f2aaaabaaeaf32fa",
  "2232aaabbfffffffaa22f2ab62f2ae623fba62bfeeeffeeff67fab6233bbfb73fa6232g12/eef776aff232",
  "ffffffaee232fa6232aa633g13/"]

/-- Packed bitset 45 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask45 : Nat := sunMask% [
  "fffeffef6f7fffeeffffeeffffff7fff667fefff7fff66g11/77fff7g15/efffffff6e7g16/7ffbbffffbf",
  "7bfffb7fbg15/7g11/7fffffffffbbfbg24/3g25/bbffffaeef3fba6fffffffffafff3fffff3fbfff7ffeg",
  "16/eeg10/eg17/ba2f3fffffffbf3g111/bg13/6fffefffffafffffafff3fafff7g15/bf7fff6g25/bfeff",
  "f7fffffffffeg10/ef7ffffffffeefffffff7ffeef6fffffffffef6ffffffffeeff7ffef7g14/eef6fffef",
  "67feeff7ffffffffef6g16/77g28/77g11/77g22/77fffffffff7g11/77ffffffffeg17/bfffffag41/eg1",
  "7/bg11/bffffffffafffef33ffbf7g15/af37ffbfb7ffe32g15/eg11/efafffefbbffe373ffe7f3fffffff",
  "feb3g335/b3ffbefbg14/efa3ffffffffaag12/bfffeeg12/afffefabfffff3ffeaf3g16/bfffeeg10/efe",
  "fffbf3g16/62fffffffffeg17/afafffffffffe6ffffe6g11/22fffbfffffeffbffaefbfeeffffffffbg14",
  "/ag10/eeffbfeeeg15/efffbg20/bbg114/efffeff7ffefefffeg11/ee6fffffffffee6g15/ee7g15/efef",
  "fffef7fffff7ffffffffee6fffbfbffff777g25/bbfb7ffb33g11/77g14/bffffffff7fffbfffbbbfbffff",
  "fffff77g118/77ffbbfbg12/3g14/b33ffffffffbfb33g14/bfbg11/73g13/bbb3g110/bg18/effffeffef",
  "faeffbfabfffffbg11/bg34/aag17/bfaffaefbfffeeeffffeeffbbffffffe6g10/e7g16/e7ffffffffeaf",
  "afffff7fffeb6fffbafffffffffbaf3g26/eff7ffeafbffeffbffff77g15/eeg10/bfbfffefbfffe77fffa",
  "ag129/efefbfffefbfffffffefff3fef6f3fffff7fff2fffffffffefaf3fff6g15/efff3fff6f3fff3f3g1",
  "21/bffaffbeef3g13/affabfaefa3feffbfffefeffffffffeffag14/eefbffaffa3fffff7fefeg11/affff",
  "ffeg15/eeeffbbf2g26/baf2bg14/afaffbeff3ffe263ffaafffffffffbafbfffffeffae73ffbe72bfeeff",
  "fffff77faff6ffbbfb7ffb73g14/eff7g21/eff3fba7f3g13/"]

/-- Packed bitset 46 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask46 : Nat := sunMask% [
  "fffeffffeffffffeffffeeg22/eeg62/bbg11/bg41/bg64/bag29/eg16/eg41/bg113/bg17/eg11/bg31/e",
  "g41/eg21/eeg23/eg34/eefffffeg17/efeg663/bg29/abg17/eg12/bfffefaffffffbfffafbg16/bffffe",
  "g10/efeg22/eafffffffffeg17/afafffffffffeefffffeg11/aafffbg11/affffeeg23/ag10/eeffbfefe",
  "g15/efffbg20/bbg114/efffffffffeg29/eg18/eg16/efeffffeg16/eeefffffbg35/bfffffbg48/bg164",
  "/bbbffffffffbfbfbg16/bg12/bg146/eg23/bg11/bg191/bfffffffbg22/eg10/bfbfffefbfffeffffffe",
  "g131/eg35/afffffffffefafbfffeg15/efffbfffefbfffbg131/eg21/bg12/efeffffffffeg18/effffag",
  "13/eg11/eg57/bbg19/bffbfffbfffbfbfffbg10/bfbfffffeg11/affeg11/bg29/eg47/"]

/-- Packed bitset 47 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask47 : Nat := sunMask% [
  "fffeffef6fffffeeffffeeg10/77g23/7g47/7g10/7ffffb7g42/bg24/3g32/effffba6g28/eg16/eg31/6",
  "fffffffffbf3g125/6fffeg37/bg47/eg12/7ffffffffeeg23/ef7ffffffffeefffffff7g14/eeg25/7g22",
  "1/efffefffffbg23/bfb7ffefeg35/bbfffff3fffff3g350/beg28/abg36/bffffff3fffbg22/eg11/efeg",
  "22/67fffffffffeg17/ag12/6fffff6g11/aefffffffffefffffaeffffeg23/ag11/effbfefeg15/efffbg",
  "20/bbg114/efffeg11/eg13/7fffffffffef6g16/e7g15/effffffef7fffff7fffffffffe6g41/b7g16/77",
  "g23/7g11/bg10/7g118/77ffbbfbg27/b33ffffffffbfbg16/bg13/7g14/bbb3g129/eg101/eeeffffeeg1",
  "1/7g10/e7g16/e7fffffffffafffffff7fffff7ffffefffffffffbbf3g41/bfffff7g16/eg10/bfffffffb",
  "ffff77g142/eg29/ag11/afbfffeg19/bfffefbfffbfbg124/efffeeg34/efeg11/eg15/eg14/7fffeg11/",
  "bffffffeg15/eeeg32/befag24/bfffeeffffafffffffffbbfbfffffeffffffffbefeffeeg17/bg22/eg27",
  "/bfffffbg13/"]

/-- Packed bitset 48 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask48 : Nat := sunMask% [
  "ffffffff6ffffffeffffeeg10/77g28/7g15/efffffffeg18/7g15/b7fbg27/7fffffffffbbg26/3g37/ba",
  "g10/eg15/7ffeg28/eg19/6f3fffffffbf3g125/6fffeg11/bfff3g23/7fff6g25/bfefff7fffffffffeg1",
  "2/7g35/7g59/7g16/77g28/7g59/77g74/eg17/bg26/7fffff7g17/77ffffb7ffef6g15/eg13/bfffefbbf",
  "fff73fffff3g10/7g339/beg18/bbffffffffaag30/bfffffbffffffbfffbg34/efeg22/63fffffffffeg1",
  "7/efbg10/6fffff6g11/ag16/eefbg11/bg14/ag11/effbffeeg15/efffbg20/bbg126/efffeg13/7g10/e",
  "6g15/ee7g15/efeffffeg17/e6g11/7g27/bfb7ffbbbg36/7g141/77g34/33ffffffffbfbg18/bg11/7g14",
  "/bfb3g129/effffeffeffbfffbg86/eeefffffeffbg19/eg17/efffffffffeafbg26/bbfbg29/7g11/bfff",
  "f77g15/eg17/efbffff77g142/efbg11/3fffff3fffffffffag11/af3fffeg19/3fffefbfffbf3g129/eg1",
  "8/afffffbfffffbfffefeg27/efbg16/eg11/eg30/bg27/bg19/bffffffbfffffffffbg10/bfbg14/bfffb",
  "feg11/bg29/eg27/bfbfffbg13/"]

/-- Packed bitset 49 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask49 : Nat := sunMask% [
  "ffffffff6g23/7g11/7g17/7g15/eg42/b7fbg15/7g11/7g10/bg62/bfbag10/eg11/bfff7ffeg16/eg30/",
  "eff3fffffffbg127/efffffffffefffffbfff7g23/7fff6g25/bfeg13/eg249/bg71/bg14/bbffbg17/bfb",
  "7ffffb7ffffbg29/bg12/bfffff7g10/bg335/bbffbeg18/bfffffffffabg30/afffefaffffffbffebg34/",
  "efefffffbg16/6afffffffffeg17/afag15/e6g11/2g13/bffeefffefffffffffbg14/ag11/effbfffeg15",
  "/efffbg20/bbg130/eg42/eg16/eg24/eg39/bffb7ffbbbg27/bffffffff7g177/3bg10/bg18/bg164/eff",
  "effffffffaffffffbg11/bg65/eefffffffffbg37/efffffffffeeg28/bbg43/bg41/bg10/bg131/efbfff",
  "efbg15/7f7fffffffff2g11/af3fff6g19/3fffffbfff3f7g129/eg15/bffabfbffbfffffbfffefeg27/ef",
  "bffbfffbfffffffffeg11/eg28/bfbg27/bg17/bfbffffff3fffff7ffbbg10/bg19/abfeg11/bfffffbffb",
  "fffffbg14/eg27/bg19/"]

/-- Packed bitset 50 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask50 : Nat := sunMask% [
  "ffffffef6fffffe6ffffeeg10/77g22/e7ffffffffefffffefeg11/eeg14/eff6g10/7ffffb7g28/b3bbff",
  "fffffbg11/bfff3g11/3g19/bbbg15/bbg14/7g11/7fffff7fffffffffafbfffffffefff7febeg15/ef6f3",
  "fffffffbf3g12/7ffbbfbg11/b3g16/33fffffffbffffffff7fffffffffbffffbff33ffff37fffff3g27/6",
  "fffefeeg11/7ffffff7g17/7fffe7g16/e6ffffafbfefff7fffffffffeg10/ef7g33/e77ffffffffefffff",
  "fff7fffffffffeffffeeffffff7g15/ef77ffffffffeff7ffbff6ffffffffbfffbffff7g12/3fffffffaff",
  "ebffff7ffbfffbfefffffag11/ag14/6ffffffffefeffffffeffffffffbffbbg16/bbfffffffffaeffffff",
  "ffag14/bbfffaabfbfbfbfffffffefeefffffffffef7fffff7g12/7ffff7fffbfb7ffef67g14/effffffff",
  "3ffffffffefbbfffff3fffff3g10/6g11/7g18/bffffffffbfb7ffbfbbfffffffffbg30/3ffffff3g22/7f",
  "ffff7g11/3fffffffffbffffffffbg10/7bg28/7g141/b6g28/a2fbg14/eg25/b3fffbg22/eefffff77fff",
  "efeg22/67fffffffffefefffff7fffffffffeg12/6fffff6g11/aefffffffffefffffefffffeg23/eg11/e",
  "fffffeeg15/efeg163/7ffff7g11/67g16/7g17/effffff7fffff7g10/6g26/bffbfffffffffbfb7g33/bf",
  "ffffff7fffffffbfbf3g10/7g10/7ffffbg29/bff3fffffffffbg13/3fffbfffffff3fffffffffbfbfffff",
  "fffb3g11/77ffbbfbg27/bb3ffffffffbfbg16/bbfffbffbfffff3ffff7fffffffffbbb3g16/eeg29/6g10",
  "/e7fffff7ffffff7fffffffffeeffff7f7fff7f7g10/7g20/eeg25/eg26/eeg16/eg11/effeffffffffeef",
  "ffffeeefffeeeffbg12/bffffffe7fffffffffef7ffefe7ffffffffeaaffffff7fffff3ffafefffffffffa",
  "bf3g29/7g11/b7ffff37g14/eefffeffffffbbffffff37fff737fffff7g135/eg12/77ffff7ffffff7fffe",
  "f7fffffffffe77fffe7ffffff7g15/e67fffef7g28/efffffeg23/eg11/eg23/eg23/efffffffffeeg18/3",
  "3ffff7fffffbfffefeg11/67g11/7ffeafffffefbfffff7fffef3fffffffffbg24/effbffbg26/affeg14/",
  "efafffefefbfffeeffefafbfffffffababg14/beefffeeeg39/efffffeg20/abfafefbg13/"]

/-- Packed bitset 51 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask51 : Nat := sunMask% [
  "ffffffef6ffffffeffffeeg10/77g23/7g16/eg30/7g10/7ffffb7g67/3g37/bbg60/eg17/6fbfffffffbf",
  "3g12/7g35/3ffffffffbg18/bffffbff3bfffff7fffff3g27/7g71/ag17/eg48/7ffffffffeffffffff7g1",
  "4/eeg25/7g56/ag17/efffffbg144/eg29/bfb7ffffeg35/bbfffff3fffff3g52/b7ffffbg41/7ffffffbg",
  "242/bg30/bg43/3fffbg22/eeg10/eg24/eg10/eg17/eg12/6fffff6g11/ag10/efffffefffffeg35/efff",
  "fffeg15/efeg180/6g17/7g30/7g52/b7g41/7g11/bg10/7g118/77ffbbfbg28/b3ffffffffbfbg16/bbff",
  "fbffbfffff7ffff7fffffffffbbb3g129/eg94/eefffffefefffefeg15/bg25/7ffffffffeafffffff7fff",
  "ff7g14/bbf3g41/bg22/eg10/bbffffffbffff77g351/eeg36/eg11/eg15/eafffffefbfffff7fffef7fff",
  "ffffffbg24/eg32/bffeg16/efffffefbfffeeffffbfbfffffffbbbbg14/beffffeeeg39/eg26/ebfffffb",
  "g13/"]

/-- Packed bitset 52 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask52 : Nat := sunMask% [
  "ffffffeffffffffefffffeg34/eg15/efeg30/eg15/bg68/bg19/bbbg15/bbg42/bfffffffffefffffffeg",
  "27/bg17/bg32/bbg26/bffffbffbbg111/ag17/eg123/bg33/bfffffffbg11/bfffbfeg180/bfbfffffeg3",
  "5/bg23/eg47/bg10/bg280/bg30/bfbg41/bg38/eg35/eg17/eg30/bg16/efffffeg35/effffffeg15/eg3",
  "99/bfffffffffbg13/bg11/bg21/bg15/bbfbg28/bbffffffffbfbg16/bbfffbffbfffffbg14/bfbbg47/e",
  "g10/eg24/eg45/eg53/eg40/effffffeg23/bg17/effffeg11/eag29/bfbg41/bfffffbg16/efffeffffff",
  "bbffffffbfffffbg281/eg35/eg23/eg59/eg15/ebg54/eg35/eg16/afffffffbfffeeg15/babg14/bffff",
  "feeg40/efffffeg20/abg19/"]

/-- Packed bitset 53 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask53 : Nat := sunMask% [
  "ffffffffeffffffeffffeeg34/efffffffffefffffffeg27/effeg15/bg30/bbbg35/bg19/bbbg15/bbg42",
  "/bfbfffffffefffffeg17/efefffffffffbfbg125/effffffeg64/ag17/eg135/bfffbg17/bfffffffbfff",
  "bg13/efffffeg11/ag170/eg33/efbbfffffbfffffbg58/bg10/bg280/beg29/afbg41/bg63/eg10/eg17/",
  "eg18/eg11/ag16/eg41/effffffeg198/eg35/eg147/bg78/bg10/bbg15/bffbg38/bg47/bffbg182/eeg2",
  "8/effeg15/efeffffffffbg12/bg17/effffeg11/eag16/ag12/bfbg41/bfffffbg20/effffffbbffffffb",
  "g358/eg18/bg11/bfffffeg11/eg15/eag17/eg36/efffffbg29/eg16/efffffffbg11/bffffffffbebg14",
  "/bfffffefeg39/efffffeg21/bfbfffbg13/"]

/-- Packed bitset 54 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask54 : Nat := sunMask% [
  "ffffffff6ffffff6ffffeeg10/77g23/7g16/eg11/eg18/6g15/bg30/7fffffffffbg27/3g37/bbg14/7g1",
  "1/7g25/efffffeg19/6f3fffffffbf3g125/6fffeffeg11/7g28/eg23/afffeg13/eg12/7g35/7g17/7g41",
  "/7g11/7fffff6g17/7g20/effefffff7ffffffffeg17/eg14/6g68/ag23/bg24/ef7fffff7g12/7ffff7ff",
  "fffb7ffff6g15/effffffff3ffffffffefbbfffff3fffff3g350/beg29/ag16/eg26/3fffbg22/eg36/67f",
  "ffffffffeg17/eg18/6g11/ag10/efffffeg41/efffffeeg186/7g11/6g17/7g17/eg66/7g41/7g141/77f",
  "fbffbg28/bfffffffffbfbg17/bg27/bfb3g128/eg53/eg42/efffffefefffffeffbg47/eag16/bg12/bfb",
  "g29/7g11/b7ffff3g15/effffeffffffbbffffff37fff777fffff7g135/eg13/7ffff7g10/eg11/e77fffe",
  "7ffffff7g15/efffffef7g128/eeg18/bg11/bfffffeg11/eg15/eag17/eg11/bg24/efffffbg29/eg16/e",
  "fffffffbfffefffffbg10/bfbg14/beefffefeg39/efffffeg21/bfbfefbg13/"]

/-- Packed bitset 55 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask55 : Nat := sunMask% [
  "ffffffff6efffffeffffeeg10/eeg35/effffefffefffffffeg15/effeg15/bffbg17/7fffffffffbbbfff",
  "ffffbbg26/3fff3f3g13/bbbbg12/bfbbfbbfffffffefff7g11/7fffff7ffffffffbbfbfffffffefffffag",
  "19/6f3fffffffbf3bg124/6g43/7fffeg23/afbfef7g11/eeg88/7fffff7g11/7g11/6efffffaffffffffb",
  "fffbfaffafffbfbffff6f3fffffffabefbfffefffffffffabefffeffaffffffffaf6g11/6eg10/eg19/bff",
  "fag13/bfffffffffefbfefefffefffffafafffffffbfffafbfbfffbfffffffffag19/bg10/e7ffefe3ffff",
  "b7ffffa7g14/eeffffffe7g11/7ffffffffe6f3g50/bfbg15/bbg35/7f7fffffffff3g10/effbg23/bg11/",
  "bffffffffbffbffeg14/bg148/bbffbeg16/efabffbfbffffafbg22/effffffbg11/bffebg22/efffffbfb",
  "bg27/6b3ffffffffeg14/7ffebfbg14/e6g11/2g10/efbbffeebbg20/bfbfffffbbffffffffaffbffeeg40",
  "/bbbg117/efffffffeg11/efffefeg11/eg15/efffffffefffffffffefeg23/eg42/7g41/7g32/e7fffbag",
  "10/afffffeeg22/bfffffeeefffefffffafafffbeg11/eag11/6g11/7fffbffbg28/bg11/bg17/bg27/bfb",
  "g135/afffbg43/aeg28/effefffffffffeeefffefeffffeeffbg19/abg26/aaag15/ag12/bfbg29/bbg10/",
  "b7fff2b3g14/effffeg12/efb3fff7f7ffeff3g135/eg13/7fffff7fffffffffef7fffffffffef7fffefff",
  "ffff7g15/eg30/bfffffbg11/bg11/bg41/bg23/bfffffffffeeg15/effbfffffbfffffbffffeeg20/effe",
  "fffeafffeg11/eeeg36/efffffbg12/7g17/7g10/effffefffffffbfffffffffafbfffffffffeag11/bfff",
  "eefbfffefffeffeffafeeg10/eeg14/eeffffeffeg16/efbfbfefbg13/"]

/-- Packed bitset 56 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask56 : Nat := sunMask% [
  "g15/efffffeg10/eeg40/efffeg26/eg15/bffbg37/bbg26/bfffffbg31/bbfbg24/7g14/bbfbg13/ag19/",
  "6f3fffffffbf3bg124/6g43/7fffeg25/bfeg13/eeg118/6efffffeg28/6fffffffffefefffffeffffffff",
  "fefeg15/efeg11/6eg74/ag17/bg33/bg11/7ffffe7g10/eg15/effffffff7g23/3g105/7f7fffffffff7g",
  "232/beg16/efabfffffffffag31/bg11/bfffbg28/bg30/6g10/eg17/ebg17/7g11/ag16/efbbg28/bffff",
  "fffffeffbffeeg40/bbbg125/eg17/eg11/eg35/eg23/eg42/7g41/7g177/bg11/bg17/bg27/bfbg183/ag",
  "44/efffefefffffeffbg19/abg26/baag15/bg12/bfbg41/b7fff7bg15/eg17/efb7fffff7fffff7g135/e",
  "g13/7fffff7fffffffffeg11/ef7fffefffffff7g153/eg18/bfffffbfffffbfffffeg27/eag17/eg42/bg",
  "46/efffffffbfffffffffag11/eg111/"]

/-- Packed bitset 57 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask57 : Nat := sunMask% [
  "ffffffffeefffffeffffeeg10/eeg40/eg11/eg15/effeg15/bffbg27/bbbg35/bg19/bbbg15/bbg41/bbf",
  "bfffffffefffffag19/efffffffffbfbbg124/eg47/eg23/afbg15/eeg118/effffffaffffffffbfffbfef",
  "fefffffbffffefbfffffffbfefbfffefffffffffafefffeffaffffffffafeg11/eeg10/eg19/bfffeg13/b",
  "fffffffffefbfffffffefffffbfffffffffbfffafbfbfffbg29/bg16/eg11/eg15/eg32/bg50/bfbg15/bb",
  "g280/beg16/efefffbfbffffafbg29/bg11/bg32/bg30/eg10/eg17/ebg17/eg11/ag16/eg41/efffffeeg",
  "168/eg29/eg35/eg23/eg123/bg60/bg17/bg27/bffbg28/bg11/bg17/bg27/bfbg183/aeg28/effeg11/e",
  "fffefeffffffffbg47/aag16/ag12/bfbg29/bg11/bffffbbg15/effffeg12/efbg148/eg29/eg11/effff",
  "feg23/eg137/eg18/bg11/bfffffeg27/eag17/eg42/bg46/efffffffbg11/bfffffffffeag18/bfffeg23",
  "/eg15/efffffeg21/bfbfefbg13/"]

/-- Packed bitset 58 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask58 : Nat := sunMask% [
  "g15/efffffeg11/eg35/effffffffeg26/eg56/bg65/bbg10/eg30/bbg15/ag29/bfbg201/eg14/eg118/7",
  "efffffeffffffffbg19/7fffffffffabg16/abg16/ag14/eg92/bg62/ag395/bfffbg17/efeg10/bg24/eg",
  "21/eg29/bfbg28/7bfffffffffeg17/ebg29/bg16/eg41/eg221/eg17/eg288/bg11/bg17/bg29/bg135/e",
  "g47/ag44/efffefeffffffffbg19/bbg26/babg15/bg14/bg46/bbg15/eg17/efbfffffffffeg409/efffe",
  "g17/eg232/"]

/-- Packed bitset 59 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask59 : Nat := sunMask% [
  "g15/efffffeffffff7fff6e7fffff7fff7g17/7g11/eeffefff7fffffffffeg11/6eg15/bffbg15/7g11/7",
  "fffffffffbbfffbg28/bbg14/7ff7ffffffffefbbbag10/eg11/bfff7bfeg22/efffffafffffffff3fffff",
  "ffba6f3fffffffbf3ffbg116/7ebfff6fffffffffeffeffeffe7ffffff3g18/ef6fffffff37g16/bfaf2f3",
  "7ffffffff6ef7g47/7g35/7g11/7g26/7fffffffffbffbbfffffffbbfbfbff7bf7ffffffbbffbbg12/bbfb",
  "bg13/bb7bf7ffffffff7g11/7ffffe7g13/7fae7f7bbffffbfefff7fffffffebfffff7ff7affff3febffff",
  "ffff3ffff7fbffff7ffffffbf3ff7fffffffffafffeffbg14/afb7bfffb7ffefag15/effffffff3ffbfbg1",
  "2/bbfaff3g10/bg67/7g26/7f77ffffffff7g228/bbbfbeg16/efabffffbfbfaag13/bbg15/abffefafbff",
  "ffbbfebg36/efffffbfffbeg10/b2afffffffffeg17/ebag28/2g12/bfbfeebbfeffffffffbbffffffffbf",
  "ffbfag11/affbffeeffffffffbfefbbg11/bbg13/bbbfbg139/eeg14/7fffffffefffffeeffffffff7ffef",
  "fffffff7fffffffeeff7g11/7g36/bbfb7ffbbbf7g18/bfffffbbbfbfffff77ffffbbg17/7g152/3bg10/b",
  "ffbffffffbffff3ffbbg31/7g120/baffffefffffefffbfffffffbbfffffbg11/bffbfffffffafffbbg17/",
  "bg26/effffeg10/bg18/abg17/efffffffffbaag14/bbg12/bfffbffffffffeffbg18/efffbffffbfbfeeg",
  "15/eeg17/efbbbfffffffabfbg129/efbfffefbg11/3fffff3ffffff3ffag11/afbfffeff7ffff33ffefff",
  "ffff37ffffbbffafbg129/6g15/affaffaefafffffbfffeeeg10/bfffffffffaffffffeabffaffafffffff",
  "fee6g11/6g30/bg13/bg16/bbg15/bffffff33ffff7fffbbg13/3g15/abfeg11/affeffbffbf7fffaf7g12",
  "/effff7affff7g16/bfbfffbg13/"]

/-- Packed bitset 60 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask60 : Nat := sunMask% [
  "g28/7fff7f7fffff7fff7g17/7g15/eg42/bffbg15/7g11/7fffffffffbbg32/bg29/bffag29/eg38/3fff",
  "fffffeff3g145/effeffeffe7g27/7g25/bfeg139/7g106/eg16/ag12/eg11/eg17/eg16/bg26/bfffeg17",
  "/afb7fffff7ffefag15/eg13/bg15/bg349/bbffbg17/efafffffffffabg30/bfffefaffffffbffeg37/ef",
  "ffffbfffbg12/3afffffffffeg17/efbg41/bfffefbffeffffffffbbg14/ag14/bg29/bg188/eg29/eg56/",
  "7ffffbg27/bffbfffff7g177/3bg10/bg18/bg164/efffbg26/bg65/eg10/bg18/ag29/ag115/bg144/bff",
  "fffbg17/7fffffffffbg11/bg25/3fffffbg151/affaffaefafffffffffefeg27/efbffaffaffffffffeeg",
  "43/bg47/bffffff3fffff7g34/affeg11/affeg11/bg14/eg29/bg17/"]

/-- Packed bitset 61 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask61 : Nat := sunMask% [
  "g15/efffffeg10/6eg28/7g11/efffeg42/bffbg37/bbg32/bg29/bfbag10/eg15/7g31/afffffffff3fff",
  "fffffe6f3g135/6g15/effe7g27/6g25/bfefff7g165/7g47/7g105/bg26/bffffffbg14/eff7fffff7fff",
  "fag15/eg13/bg15/eff3g105/7f7g238/bbffbeg16/efabfffffffffag30/bbg11/bffebg36/eg22/6bfff",
  "ffffffeg17/ebbg45/eefbg11/bg26/effbffeeg184/eg29/eg86/7fffbbg27/bbfbfffff7g177/3g11/bg",
  "17/bbg164/eg96/eg10/bg19/bg27/baag94/eg17/efbfffffffffeg132/efbfffefbg11/3fffff3ffffff",
  "fffag11/afbfffeg11/efffffff3fffffbfffafbg129/eg22/efag11/eg10/bg16/eabg16/eg90/bffffff",
  "bfffff7fffbg123/"]

/-- Packed bitset 62 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask62 : Nat := sunMask% [
  "g15/efffffeg11/eg10/7g17/7g15/eg42/bg40/bbfffbg29/bg31/ag77/eg133/effff7fffffffffeg16/",
  "7g20/7g27/effff7g95/7g11/7g36/bg19/7g28/bg16/bg52/bg19/efffffffff7fffff7fefffffffff7ff",
  "ffffbg26/ag25/bfffffffffag29/bg97/7g29/7g237/bfbfbg17/efag10/bg14/bg15/bg13/bfeg37/eg2",
  "2/7bfffffffffeg17/ebbg43/bfeg249/7g13/efffffffff7g11/7fffffffefff7g85/bbg14/bg170/3g11",
  "/bg14/7ffbbg164/eg64/bg31/eg10/bg19/bg28/abg14/bbg98/bfbg173/7ffbg11/bffffffff7fffff7g",
  "11/7fffffbg150/eg20/eg27/eg16/eeg91/bfffffff7g132/"]

/-- Packed bitset 63 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask63 : Nat := sunMask% [
  "g28/7fff7f7g27/7g15/efff7g38/bffbg37/bbg32/bg32/bg68/7ffffffffeff3g129/7fbg13/eg35/ef7",
  "g25/bfefff7g145/bfffbg44/bg16/bg72/eg17/eg16/bg26/ag24/7fffff7ffffag29/bg365/bbffbg17/",
  "efabfffffffffbg13/bg16/afffefaffffffbffeg37/eg23/afffffffffeg17/efag45/eg14/bg26/bffbg",
  "14/eg290/7ffffbg27/bffbfffff7fffffbg171/bg11/bg18/bg152/bag10/efffbg29/bg62/eg10/bg48/",
  "ag115/bg144/bfffffbg11/3fffff3fffffffffbg11/bg25/7fffffbg151/efffffeefeg11/eg27/efffff",
  "ffeffffffffeeg91/bg12/7g127/"]

/-- Packed bitset 64 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask64 : Nat := sunMask% [
  "f0fbff08fb2f04ff0f08fbff40fbff24fb4f23fb2ff8fbffffffff22ffff04fbffffffff10fb8f0ffbff40",
  "ff0f02fb0fa2fb2fa2ffff91ffff91db1f135b1f197bffffffff315b5f31db1ffd5fffffffff11ff3g13/1",
  "1fb9fffffff73ffbfffffff73ff3f777fff71dbffa88aaf204a6f3b3bff20daff209b7fbf9fbffc1ag14/2",
  "4ebffffffff2ffa2f60fa2fe88faf268a2f32aa2f322ag110/0f4bff1f1b1f0fca0fffffff0f9a8f2f0a4f",
  "ff9bg14/1f1f1f2f6bg11/a2f8ffa8fcf2f8f8f8baf2faa2f2f6ag110/004bffffffffc44e5ff82aff00fa",
  "8fffffff118afff91bffffffff311f1g13/41fa0f10fa0f488fff020affabaaaf2a2afff04bff800a0ff04",
  "e0f082aff488a8f200e4f018a0ff8fbffffffff000efff55g10/4fe4f51fb1f400f0f020a1f2baa2f32aaf",
  "f004bff004a0f804aff082affa88aff200b4f159b1ff81affffffff000e3f26efffffffff04faff00fe0fc",
  "98faf020a0f22aaff2f2bff084bff889eff004e0f193bff008a8g14/c4eg14/044bffffffff00fa0ffffff",
  "f401f0f020a0f22aa2f222aff115bff333b3fffffff193bff55dfff711b5f119b1g13/999fdf9ddbffffff",
  "ff31fb1f11fbff511f3f379b1fbfbfbf3f3bff0f4fff0f0f8f0f4f0fffffffff8f8f2f2fffaf8f8fff4g13",
  "/0f0fcfffffffff8fff0f0fff0fcfffcf0f0fff6fef6f2f2fff9fcbff9f9b9f8fca8f9fbbffaf8affafaae",
  "fcfcedfff8fffffffffaf8e8f8fcbffffffff8ffaffaffaafcf8f8f8f8a8fafaaafbfbfff104bff108a0f1",
  "0ca0ff8faff3faaefb00acfffffffff2affffffff101e0f144bffffffff32faff11fb1f700f0f120a2f32f",
  "a3f322aff184fff080a8f804aff0c2aff199b9f645eff519bfff80fffffffff000f8f8ccbffffffff44fec",
  "f22ff8fcf1f8f23faaf22baef222aff304bff3a2a2f10ca0f182aff508a9f300a7f11ca0ff80affffffff1",
  "04e0f367bffffffff33fe6f90fa0f540f0fbfaaaf33aa3f36aeffff4bfff0facff24a8fff2afffffffff40",
  "acfffcffff8fafffffffff1ff9ff66bg11/ecff8fa8ff00f8ff64ecff6aaaff22aff016bff012a0f89ee8g",
  "19/23fa2ffb2ag16/6fffffffff01fa0f01fa0f492f0f0f2f0f23aa6f232ag110/044bg14/492aff0f8aag",
  "14/90affffffff020e2f444fffffffff22fa2f88faaf400f2ffa8aafaaeaaf66eeff4f4fff666e6f44fe4f",
  "fefeff44cecf645e4f45ce4ffc4effffffffcccecf4c4fffffffff44fe4f44fecf644f4f575f5f66fe6f66",
  "6eff8fcbffffffff88ea9f88aaff888a8fa8facf898f8ff88bffffffff888eff8ccbg14/ccfeffc88f8f8a",
  "8a8faaaaafffffff99dfff888f8f88cf9fffffff88ff8fa88fcffffffff8g10/888f8f8fcfffffffff8cff",
  "8f99ff9fc88faffa8f8faaffafaaafff12fbff3a0eff125e0f1f2aff5fcecfb28acff39a0ffefeffffffff",
  "322e2f164bffffffff12fa0fdafa8f722f2f1f8a0f32ebff322aff9fffffdfff1f1fff1f1fffff1fffbf3f",
  "ffff1fff1g17/1f5g11/5fff1f3fffffffff9f9fff1f3fff3f3fffff23efffabafafabefaf7b3fffffffff",
  "232f6f2fbf2ffb2fffffffff232f6f276g10/7ff2f23ff2f632f2f333f3f23ffff2fafffc8efff412a4f51",
  "7b5f4a2fffe2aaef602acf63aa6ff8aafffffffff8fecffc6bg14/51fb7f402f4f6a2a4feaaaef622aff00",
  "4fff002e6f266a2fffffff22baaf203a4f018b0ff80affffffff111f1f444fffffffff00fb8f22fa2f480f",
  "0f822a2faaaaefffffff515bff555f5f515b1f5d3bff519bdf711b5f519b1ff9fbffffffff511f9ff55bff",
  "fffffff1fb1f51fb1f73ff3f53bb9f7fbb3f73fbff6f7fffcf0e8fff4a0f0f2aff1f9b9f2f0a5f1f9bffff",
  "0ag10/8f1f2f6bg11/a2f0ffaff4f4f0f1f0e4f2ffa2f2f2aff"]

/-- Packed bitset 65 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask65 : Nat := sunMask% [
  "f0fbff00fb2f00fb0f08fbff00fbff20fb4f23fb2ff8fbffffffff22ffff04fbffffffff10fb0f0ffbff40",
  "ff0f02fb0f22fb2f22fbff11ffff115b1f135b1f197bffffffff315b5f11db1ffd5fffffffff11ff3g13/1",
  "1fb1fffffff737f3fffffff33ff3f777fff315bffa88aaf204a2f3b3bff209aff201b7fbf9fbff81ag14/2",
  "46bffffffff2ffa2f20fa2fe88faf220a2f32aa2f322ag110/0f4bff1f1b1f0f4a0fffffff0f9a8f2f0a4f",
  "ff9bg14/1f1f1f2f6bg11/a2f8ffa8f4f2f0f8f8baf2faa2f2f2ag110/004bffffffff444e5ff82aff00fa",
  "8fffffff118afff91bffffffff111f1g13/01fa0f10fa0f400fff020affabaaaf222afff04bff000a0ff04",
  "a0f082aff008a8f200a4f018a0ff8fbffffffff000efff55g10/4fe4f11fb1f400f0f020a1f23aa2f322af",
  "f004bff000a0f004aff082aff888aff200b4f119b1ff81affffffff000e3f266bffffffff00faff00fa0fc",
  "98faf020a0f22aaff2f2bff004bff889aff004a0f193bff008a8g14/c4eg14/044bffffffff00fa0ffffff",
  "f401f0f020a0f22aa2f222aff115bff333b3fffffff193bff55dfff311b5f119b1g13/999f9f9ddbffffff",
  "ff11fb1f11fbff511f3f331b1fbfbbbf3f3bff0f4fff0f0f0f0f4f0fffffffff8f8f2f2fff8f8f8fff0g13",
  "/0f0f4fffffffff0fff0f0fff0fcfff8f0f0fff6fef6f2f2fff9fcbff9f9b9f8fca8f9fbbff8f8affafaae",
  "fcfcedfff8fffffffff8f8e8f8fcbffffffff8ffaffaffaafcf8f8f8f8a8fafaaafbfbfff104bff100a0f1",
  "04a0ff8faff3faaaf300a4fffffffff2affffffff101e0f144bffffffff32faff11fb1f700f0f120a2f32f",
  "a3f322aff104fff000a8f004aff082aff119b9f645eff119bfff80fffffffff000f8f8ccbffffffff44fec",
  "f02ff8f4f1f8f23faaf22baaf222aff104bff322a2f104a0f182aff108a9f300a7f118a0ff80affffffff1",
  "00e0f367bffffffff33fa2f10fa0f500f0fbfaaaf33aa3f322affff4bfff0fa8ff24a8fff2afffffffff00",
  "acfff8ffff8fafffffffff1ff9ff66bg11/ecff0fa8ff00f8ff64ecff2aaaff22aff016bff012a0f89ea8g",
  "19/23fa2ffb2ag16/6bffffffff01fa0f01fa0f412f0f0f2f0f23aa2f232ag110/004bg14/092aff0f8aag",
  "14/90affffffff020e2f444fffffffff22fa2f88faaf400f2ffa8aafaaaaaf666eff4f4fff666e6f44fe4f",
  "fefeff44cecf645e4f45ce4ffc4effffffffcccecf444fffffffff44fe4f44fe4f644f4f575f5f66fe6f66",
  "6eff8fcbffffffff88ea9f88aaff888a8fa8facf898f8ff88bffffffff888eff8ccbg14/ccfeffc88f8f8a",
  "8a8faaaaafffffff99dfff888f8f88cf9fffffff88ff8fa88fcffffffff8g10/888f8f8fcfffffffff88ff",
  "8f99ff9fc88faffa8f8faaffafaaafff12fbff120aff125a0f1f2aff5fcecf320a4ff39a0ffefeffffffff",
  "322e2f164bffffffff12fa0f9afa8f722f2f1f0a0f32abff322aff1fffff1fff1f1fff1f1fffff1fffbf3f",
  "ffff1fff1g17/1f1g11/1fff1f3fffffffff9f1fff1f3fff3f3fffff236fffabafafabefaf3b3fffffffff",
  "232f6f2fbf2ffb2fffffffff232f2f276g10/3ff2f23ff2f632f2f333f3f23ffff2f2fffc8efff412a4f51",
  "7b5f4a2fff62aaef602a4f63aa6ff82afffffffff8fecff46bg14/51fb7f402f4f622a4feaaaef622aff00",
  "4fff002a2f226a2fffffff22baaf203a4f018b0ff80affffffff111f1f444fffffffff00fb0f22fa2f400f",
  "0f022a2faaaaafffffff515bff555f5f515b1f593bff519b9f711b5f519b1ff9fbffffffff511f1ff55bff",
  "fffffff1fb1f51fb1f73ff3f533b1f7fbb3f73fbff6f7fff0f0a0fff4a0f0f2aff1f9b9f2f0a5f1f9bffff",
  "0ag10/0f1f0f6bg11/a2f0ffaff4f0f0f1f0a0f2ffa2f2f2aff"]

/-- Packed bitset 66 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask66 : Nat := sunMask% [
  "g12/7fffef7efffff6ffff7effeffffffffeg10/7g17/77g14/eff6ffeff6ffeff6fffffdffffffdfff7f5",
  "f7f7g17/77fffffddfffffffff75g41/7ff7f7f7g13/efefff6ffffffff6feffeeff7ffffffffefeg14/eg",
  "14/eefe6fe7fffffeffffe6ffffe6g123/7f7f6fdf6g11/ef6g23/7fff7f6f7g13/6feg21/eg224/6g16/6",
  "efffffeffff6g12/eg10/6g18/6fffff7g11/6g10/76ffff745fffff7f6fef7fffef7ffffeffff6d7f6f7f",
  "df7g19/6g12/cffffe4ffffffffefffffffeeffff7g114/55fffff7fffffffff7f7ffff5dffffdffff75dg",
  "16/dg17/7fffff5g11/7g10/7f7g123/efffefffffffffdffffffeeffffeg14/effeffefdfffffffffeffe",
  "ffeffeffffffeffffeffeffeffffffff74fffffffeg21/cg13/effffffff75g17/efefff5g11/6ffff77ff",
  "fffffefffddfffffdeffefffffecfefffdffffeg23/efffefefdfffffffffecffffefffffffffefffffefe",
  "efeffeefeff745fffff7eef7fdffffcfffffcdefffede7f75deeg13/7dfeef7f7fffffffff77fe6ff4feff",
  "ffff6ffffeeff7ffff76feg11/eefff7fefff7eg10/7eeg40/eeffdffffffffeff7feeffffefff77efff77",
  "fffffff7g25/7fff7g32/5ff7g25/7f7g111/75g16/7dg25/effffffff77fe6g13/77ff6ffcfeffffff6ff",
  "efeeffeffeffffeff7f7fffff7e6f7fff6ffffefff4deeffcdeef75df7ffddg15/7f5g16/4fefffffffff7",
  "ff7f7efe6f777g220/efffffffeffffffeffffefffffeeffefeefffffeffeg13/eeg14/eg14/efffffefff",
  "fffffeg128/ef7f7g15/7fff6g13/6f7f6f6f7g19/7fffff6fffff7fefffff6g14/e6f7fff7g10/eef6fff",
  "ef7ffeeg16/eeg29/6ffffe6feffeeffffeg218/7g13/dffffffeffffffff7fdeff7fdg57/7ffeff7ffeff"]

/-- Packed bitset 67 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask67 : Nat := sunMask% [
  "g73/7g50/7g83/7g17/efffff7g26/efeg29/eeffffeg11/efffffe6g123/7fffffff6g41/7fff7g13/6g2",
  "48/eg41/eg29/eg17/eg233/5g18/7ffffddg46/7g168/dg82/dfffffffeg35/eg27/eg17/eg125/cg17/c",
  "fffffcg91/eefffffeg58/eeg16/efffffefffffffff7g71/5g200/6g14/7ff6ffffefffffffffefefffff",
  "feg15/7effffff7fffffffffdfeg11/7ffddg17/5g36/e7g224/efffffffeg18/eg11/effeg13/eg174/eg",
  "23/eg76/eeg17/eg11/eg16/eeg34/efffffeeg331/"]

/-- Packed bitset 68 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask68 : Nat := sunMask% [
  "g12/7fffff7g35/7g17/7g47/7fff7g19/7g17/7g45/7f7f7g13/efffff7g26/eg32/efefff7fffffeffff",
  "f6fffff6g123/7f7f6fff6g37/7fff7fef7g13/eg23/eg241/7g24/eg10/6g18/eg17/eg10/7eg448/efff",
  "eg22/eg35/effeffeg26/7g44/effffffff7g18/efeg15/effff7ffffffffeg20/eefeg32/efffefeg17/e",
  "g15/efeefefffefeff7effffff7fff7ffffffeg16/7g35/7g30/eg14/efffffeg71/efffffefffffffff7e",
  "g38/7g67/7g156/eg12/6g17/effffefffffffffeffeffeffeg332/eg101/eg128/ef7f7g15/7fffeg13/6",
  "f7fefef7g25/efffffffeg23/7g14/effffffff7fffeg16/eeg29/efffffffefffeffffeg218/7g20/eg14",
  "/7g59/7ffefffffeff"]

/-- Packed bitset 69 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask69 : Nat := sunMask% [
  "g16/effffffff6g47/7g17/effefffffeg44/7g17/7g44/7g17/efffff6g26/eg32/efffff7g11/6g129/7",
  "fffffff7g41/7fff7g286/eg17/eg29/6g17/eg56/7g407/eg22/eg35/efffffeg27/efffffffeg35/efff",
  "ffffff7g17/efeg15/eg25/efffffffffefeg36/eg14/eg20/eg38/eg11/7g24/7g10/7g44/efffffeg59/",
  "eg17/eg86/7g187/eg12/6g14/7ffeg11/7fffffefffffeg563/efff7g19/6g15/7fffff7g19/7g41/7g71",
  "/7fffff7g337/"]

/-- Packed bitset 70 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask70 : Nat := sunMask% [
  "g16/eg56/7g20/efffffeg44/7fffffddg10/7g44/7g17/efffff6g26/eg32/eg23/7g123/7fffffff7g41",
  "/7fff7g262/eg23/eg17/eg29/6g17/eg17/cg38/7g407/efffffffffdg35/dg46/dfffffffeg35/eg27/e",
  "feg15/eg17/dfffffffefffffffffcg42/dg10/cg20/eg14/dfffffffeeffffffffcfffffeg11/7feg17/e",
  "efff7g12/eeg11/7g29/efffffffff7g55/eg17/eg86/7g161/dg38/6g14/7ffeg11/7fffffefffffeg44/",
  "7ff7g292/effffffeg11/eg11/eg16/eg36/eg137/efff7g19/6g15/7fffff7g55/eg46/eeg35/efffffeg",
  "331/"]

/-- Packed bitset 71 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask71 : Nat := sunMask% [
  "fffbfffffbfff6ff7feafbffe3fbff6ffb7f63fb7ffbfbffffffff63ffff6g11/72fbff7ffbfff2ff3f7af",
  "b7feafb3ff2ffffbbfffffffbff737b3fbbfbffffffff337fff33fb7fff7fffffffff73g29/bffbfffffff",
  "73ff3f7f7fff73ffffffffbf22ff7fffffffafffff73ff7fbffffffeg16/67g14/bff2ff3feaffbf7eff3f",
  "3fffff33g112/3fffffff7f3f2fef3fffffffafbfbf2fff7g19/7fff7f7f6g13/bfffffffefffbfefaffff",
  "faf3g224/7g11/6ffffbbffffebffff23fffff3fffffag11/bfffff7g11/6ffff73fffffaffffeaffff3bf",
  "fff36ffff3bfbffff7b3fb37bffbbbbffbbbbff337b7fb7fb7fff3bffffffffbbbfbf77g10/37fbffbbffb",
  "ffbbfbfffffff3bbbff3fbbg335/bg10/bbffffeffffffag10/bg11/bfffffeg12/afffffaffffafffffaf",
  "fffffaffffbfff32fbffffebfffffffffafaffbfbbffb26ag10/2affffffff777g16/afaff33ffff726fff",
  "7e2bff33fbff3f2aff7affffffefbff2ebffeebbfffbbbbfeg12/bbfffffffff6fffffefeg15/6fffbfefb",
  "fbf6ffbbf6fbfff7eefff36ffffff6fff32efffffaffff3efffb26fff33fffffe6fffffffffbbffff777ff",
  "fffffff33ffffb2ffff762fffffafffb3afffb6ag16/66fffffeg10/66efffffffffeg17/76g16/efefff6",
  "6ffffe6fffffeefff66efff3fbffffff3fbbffbg19/33ff7ffb3bg16/7fffffffff33fbbff7ff7f7bbffff",
  "f3f3ffbbbff7b3bg110/37g24/eg16/b2affffffff3f2f3f7f6fffffffff32fabfbafabf722f3ffaabbfbe",
  "fbbf76eeg110/bffbffffffffaafbbffafaffeffeffeafeffabfffffbfbfffffffffbffffeg17/eefefffb",
  "ffffeafbbfaafabg116/afbffffeffffafffffffbffffeffffafffffffbfffeg11/bafffffeg10/afbfffa",
  "fbfffaafffffabfffaebfffeeg15/7g17/7fffff7g23/7g17/7g17/7fffff7fffff77ffffffefbfabefbff",
  "bbg15/2ffffffb2fffffffff232fff676g10/7fffff3ffbff72fbf7b3fff63ffff3fag11/7fff7g17/7f7f",
  "ff7g41/7fffff7f7fff7f7g15/32ffffffff7f26ff3fffffffa3ffbf2fff7febfffffeg10/33ffbf67g10/",
  "22ffbf67ff7f6aff7feeffffag11/77ffffff7f7f737bbfffbbfff3bbff73fb7f77ff7ffbg10/73bfbg14/",
  "3fbbff3ff3f73ff3ffbbbff7fbb7f73ffff7g14/bffefbbffbfbfff2ffeff3fffffffbag14/6g23/6fffff",
  "7fbfff7fffff3fbaff"]

/-- Packed bitset 72 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask72 : Nat := sunMask% [
  "g19/eg53/eg17/efffffefffffeg124/eg30/eg16/eg23/eg143/eg17/eg53/eg269/eg12/eg29/eg17/eg",
  "11/eg469/eg41/efffffeg57/efeg11/eg27/efeg15/eg13/efffeg16/eeg10/eg23/efffffeg17/eg17/e",
  "ffffffefffffeg29/eg47/eg23/eg37/eg65/efffffeg263/eg27/efffffefefffffffffefffffeg335/eg",
  "41/eg29/efffffeg17/efffffeg166/efffffeg35/eg120/eg10/eg17/eg12/eg16/eg11/eeffffefffffe",
  "ffffffeffffeg152/eg11/eg59/eff"]

/-- Packed bitset 73 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask73 : Nat := sunMask% [
  "g18/eg17/eg71/bbfffffffbfffffbbg13/bfffffbbfbg15/bg29/bg34/ag23/bffffffeg16/eg23/eag16",
  "/bg113/bg11/ag17/bg31/eg21/eg257/bbfffffbffffbbfffffbfffffag11/bg17/eg11/afffffag11/eg",
  "456/bbg11/bg10/bg17/eg12/afffffag10/ag18/bg15/afag22/eeg27/afafffffffffefffffeebg10/aa",
  "fffbffffffffbfffffffeefbfffffbbg14/bg10/efffffefeg15/efffbg176/eg18/eg16/efefffefffffe",
  "eg10/efefffffbg32/bffffffffbg29/bg18/bg121/bg44/bffffffffbfffbg16/bfffffffffbg146/bffa",
  "fefffffefffbfffffbfffffbg11/bg29/bfffffag125/bfbg17/bfffffffffbfffffffbg22/eg10/afbfff",
  "efbfffafffffffbg134/afffbffbbg22/bafffffffffabafffefeg19/bfffffffffbfffffffffbfbg139/b",
  "fbfffffeffffffeg16/eg12/effffefffffeefffffeg139/bffeffbffffffffbfffffbg23/eg23/eg23/"]

/-- Packed bitset 74 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask74 : Nat := sunMask% [
  "g18/eg11/7fff7fffff7g19/6g27/7g31/7b7fbfbffbg14/3bfb7g13/7bg29/bffbg29/bfabg10/eg11/bf",
  "fffffeg16/eg21/3ffffffffeff3g129/7fff2fffbfffffffafffbf2fff7g19/7fff7f7f7g13/bfffffffe",
  "fffbfeg251/bbfffffbffff2bfffffbfffffag29/eg11/bffffeag25/bbfbbg16/3bfb7fbffb7ffffbg26/",
  "bffbffbfffbffbffbg352/bg10/bbg11/ag10/bg30/afffffag45/bfafffffbfffbg12/bag27/afaffffff",
  "fffbfffffefbg27/afbffeffbfffbfbbg31/eg27/bg271/3fff7ffbbbg27/bfbbfffff7ffbg174/bbfffff",
  "fff7fbf7f7f7g12/bffffffff7fff7g139/aag10/efffffeaffffbg18/bg29/bg151/bg17/bg41/bg144/b",
  "ffbffbg27/bfffffffffbbbfff7f7g19/bfffffbg31/7g23/7g53/7g41/afffbfag12/eg10/bfffffeg11/",
  "aeffffeg11/eeg24/7g11/bbfffbfbg15/bg10/7bbfbg14/bfbbfffff3f7bff3ffbfbg29/bffeffbffbfff",
  "ffaffeffbffffffffbg14/eg23/eg23/"]

/-- Packed bitset 75 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask75 : Nat := sunMask% [
  "fffbfffffbg11/bg11/bg11/bg29/bfffffbg11/bg23/bffff7b3ffffbg15/7fbg15/7g53/7ffffffffbff",
  "fff7g26/eg35/7ff3g11/3g129/7fffffff7g41/7fff7g262/7g41/eg17/7g11/6g17/eg19/bfffffbbfff",
  "fbg18/7ffffb7ffffbg15/7g11/7fbffffffbg369/bbg11/ag10/bg30/afffffag27/7fffffffbg16/bbff",
  "ff7bg11/efffffffff77g16/efag15/eg109/bg15/7g29/e7ffff7g24/7g10/7g11/7g36/7g17/7g52/7g2",
  "3/7g14/bg23/7ffffbg27/7fbbg140/7g43/ag12/7g14/7ffbffffffff7ff7fffffbg137/bg14/eg59/eff",
  "bg124/bg17/bg17/bg16/bg160/7g14/bg38/77fffff7g16/7ffbff7g246/7g11/bbffffbbg27/7bg22/7f",
  "f3ff7ff7ffffbg29/bfffffbg11/eg74/"]

/-- Packed bitset 76 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask76 : Nat := sunMask% [
  "g12/efffffefffff7fffff7fff7g25/6g17/efffff7fff7fffff7g25/bbfbbfbbfbg14/33fb7g13/33g17/",
  "7g10/73ffbg29/bfab7fffffffffe6ffffbbffffbffffffeg28/affffff7ff3febffbfbeff3g129/3bbfaf",
  "ffbfffffff2ffabf2ffa7fffbg15/7fff7fef7g12/abfffffffefffbfaffbbg134/77fffffffffbbffbfff",
  "ffff33bfffffbfffffffff333f7g14/3ffbg13/3bg29/67fffbbbffffbffff2a3ffffbbffffag11/e3ffff",
  "f7g10/6g10/ebff7faag25/abfa2faffbbg10/2afb7fbffb7ffafaffffffff2fff7f66g11/6faffafff3fe",
  "bffbf2bg28/7g11/77g34/7g12/7g10/7fff7f7g241/bbbfffffbfffbbg10/bag10/bg30/afffffaffffff",
  "bffffbg22/bg12/afffffbfffbbag10/bafffffffff67g16/afafffffffff3fffffefbg23/bfffafbfffff",
  "ffffbfbfffffffffbbffffabg15/eeg10/eeg16/ebfbg26/76g10/76fffffe7fff77fffffeg10/777fff7e",
  "7g10/7g10/77g35/7g18/7g22/7ffffff7g22/7g34/bbffbg19/3ffb7ffffbg27/3fbbff7ff7ffbffbg147",
  "/bbffffffbg15/bbg10/3f7fff7fffffffffbffbbg11/3g139/aag10/aaffbfaaffffbg17/ag29/ebffffa",
  "affbg21/bfbffag10/afffbffeg11/ag29/eg10/ebffbffaffbg29/bfffbbg10/bffffffbg16/bg31/bfff",
  "ffbg129/bfbffbffbffbbg11/3f7fffbf7fffbfffffffff333fff777g16/7ff3ff3ffbg31/77g11/7ffff7",
  "fffff77g41/7fffff7ff7f7fff7g129/7g11/bbff77fbg10/bg15/773g16/7fbbff7ff7f77ff7ffffbg29/",
  "affefffffbfffffaffeffbffbfffffag14/eg23/efffffbg17/"]

/-- Packed bitset 77 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask77 : Nat := sunMask% [
  "g145/7g47/7g65/eg50/7g129/7g53/7g304/eg29/6g17/eg25/eg24/7fffff7g32/6feg431/efffffeg71",
  "/eg27/efefffffffff7fffffeg149/6ffffff7ffff7fffffeg18/7g10/7g11/7g54/7g29/7g22/7g62/7g3",
  "2/7g204/7g25/7g152/eg65/eg380/7g21/7g22/7g246/7g16/7g59/7ff7g127/"]

/-- Packed bitset 78 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask78 : Nat := sunMask% [
  "g34/7g53/7fffff7g53/7g81/7g28/eg38/7ffffffffeff7g129/7g24/e7g27/7g12/eg261/eg29/eg29/e",
  "g17/eg25/efffefeg15/eff7fffff7ffefeg419/eg41/efffffeg47/eg23/eg27/efeg45/eg350/7g41/7g",
  "362/eg11/efffffeg89/eg17/eg11/eg29/eg332/7g323/7fffff7g34/eg17/eg11/eg62/"]

/-- Packed bitset 79 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask79 : Nat := sunMask% [
  "g12/efffffeg11/7fff7g25/eg17/eg15/7g86/7g77/eg50/7g129/7fffeg11/7g35/ef7g12/effffffffe",
  "fffffeg246/67g15/7f7g10/eg11/effffff7g10/6g10/efff7feeg25/effeg17/6fff7fffff7ffffeffff",
  "ffffefffffeg23/efffff6g29/7g60/7g14/7f7g308/efffffeg47/eg23/efffffffffeg17/efeg45/eg47",
  "/eg298/7fff7g32/7g204/7g165/eeg11/eg58/eg36/eg29/eg29/eg10/effffffeg266/7g85/7g23/7g53",
  "/7g149/77g47/7g14/7g34/effeg11/eg29/eg23/eg23/"]

/-- Packed bitset 80 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask80 : Nat := sunMask% [
  "g145/7g47/7g36/7g28/eg50/7g129/7g24/eg28/7g274/e7g17/7g10/eg18/7g10/6g14/7ffeg50/7ffff",
  "f7g34/eg431/efffffeg99/efeg45/eg59/eg59/6ffffff7g10/eg18/7g10/7g11/7g54/7g29/7g22/7g62",
  "/7g32/7g204/7g25/7g140/eg107/eg29/eg29/eg17/eg365/7g11/7g47/7ff7g152/7g47/7g11/7g130/"]

/-- Packed bitset 81 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask81 : Nat := sunMask% [
  "g16/effffffff6ffffffffeg38/7g11/7fffffeffefffffeg27/7g16/7g17/7g44/7g17/efff7fffff7g13",
  "/7ffffffffeg17/eg14/eg17/6fffff7g123/7fffffff7g39/7f7fff7g271/efff7f6g15/7fffffff6ffeg",
  "12/7fffff7g10/6ffeffffffff7ff7ffeg35/eg14/6fffff7g20/eg13/eg372/eg17/effffeg17/eg17/ef",
  "ffffeg35/effffff6g17/eg10/efffffffff77f6g14/efeg12/7ffeffffffff7g16/efffffffffefeg39/e",
  "g11/efeeg17/eg22/eg15/6ffffff7efff7fe7ffeg12/7effff7g10/7fefffffffff7ff7g29/efffffefff",
  "7g11/7feg27/7g13/effffffff7ffffffffeg53/7g32/7g26/7g135/7g34/77e6fff7g10/7ffeffffffff7",
  "ff7fffffefffffeg28/effffffeg10/eeg20/eg11/efeeffffeg18/eg232/effffffeffffeffffffefffff",
  "efffffeg16/eeg35/eg131/efffffefff7g19/6g15/7fffff7g61/7ffffffff7g11/7g47/7ff7fffff7g14",
  "6/7g29/7g29/7g130/"]

/-- Packed bitset 82 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask82 : Nat := sunMask% [
  "g16/eg56/7g20/efffffeg107/7g17/eg32/eg32/eg17/efffff7g123/7fffffff7g39/7f7fff7g271/eff",
  "f7f6g23/6ffeg12/7fffff7g10/6ffeg14/eg464/eg100/eg45/7g17/efeg15/eg89/eg20/eg22/eg15/eg",
  "11/7feg22/7g12/eg12/7g29/efffffffff7g55/eg17/eg53/7g32/7g197/7ff6g14/7ffeg11/7fffffeff",
  "fffeg28/eg78/eg239/eg11/eg11/eg17/eg35/eg137/efff7g19/6g15/7fffff7g61/7g71/7g182/7g160",
  "/"]

/-- Packed bitset 83 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask83 : Nat := sunMask% [
  "g16/eg17/eg59/eg50/7g17/7g62/eg23/7ffffffffeg32/eg17/6g129/7fffffff7g41/7fff7g304/eg29",
  "/6g17/eg50/6fffff7g34/eg372/eg17/eg82/eg35/efffffffff7g17/efeg15/eg89/eg20/eg38/efffff",
  "f7g29/7g10/7g44/eg21/7feg41/eg17/eg53/7g32/7g200/6g14/7ffeg11/7fffffeg353/eg11/efffffe",
  "fffffeg17/eg35/eg137/efff7g19/6g15/7fffff7g61/7ffffffff7g62/7fffff7g146/7g29/7g160/"]

/-- Packed bitset 84 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask84 : Nat := sunMask% [
  "g34/eg59/eg50/7g17/7g62/efff7fffff7g13/7ffffffffeg32/eg17/6g129/7g49/7fff7g275/7g17/7g",
  "10/eg12/7fffff7g10/6g14/7ffeg50/eg40/eg390/eg82/eg46/7g18/eg105/effeg17/eg38/7ffffff7g",
  "10/eg12/7fffff7g10/7g11/7g32/efffffffff7g11/7feg27/7g13/effffffff7ffffffffeg53/7g32/7g",
  "162/7g35/7f7fff7g25/7g371/eg11/eg17/eg35/eg131/eg29/6g92/7g11/7g47/7ff7fffff7g146/7g29",
  "/7g29/7g130/"]

/-- Packed bitset 85 in the quad geo3r04neg y certificate. -/
noncomputable def certificateQuadGeo3R04NegYMask85 : Nat := sunMask% [
  "g94/eg131/eg23/7ffffffffeg32/eg17/eg129/7fffffff7g39/7f7fff7g275/7f7g26/eg12/7fffff7g1",
  "0/eg17/eg91/eg473/effffff7g39/7feg16/eg12/7g92/efeg18/eg22/eg30/7g15/7fffff7g12/eg12/7",
  "g29/efffffffff7g55/eg17/eg53/7g230/7ff6g29/7fffffeg34/eg53/eeffffeg270/eg11/eg17/eg35/",
  "eg161/6g104/7g50/7g343/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R04NegYMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R04NegYMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R04NegYMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R04NegYMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R04NegYMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R04NegYMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R04NegYMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R04NegYMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R04NegYMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R04NegYMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R04NegYMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R04NegYMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R04NegYMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R04NegYMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R04NegYMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R04NegYMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R04NegYMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R04NegYMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R04NegYMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R04NegYMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R04NegYMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R04NegYMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R04NegYMask22
private noncomputable def m23 : Nat := certificateQuadGeo3R04NegYMask23
private noncomputable def m24 : Nat := certificateQuadGeo3R04NegYMask24
private noncomputable def m25 : Nat := certificateQuadGeo3R04NegYMask25
private noncomputable def m26 : Nat := certificateQuadGeo3R04NegYMask26
private noncomputable def m27 : Nat := certificateQuadGeo3R04NegYMask27
private noncomputable def m28 : Nat := certificateQuadGeo3R04NegYMask28
private noncomputable def m29 : Nat := certificateQuadGeo3R04NegYMask29
private noncomputable def m30 : Nat := certificateQuadGeo3R04NegYMask30
private noncomputable def m31 : Nat := certificateQuadGeo3R04NegYMask31
private noncomputable def m32 : Nat := certificateQuadGeo3R04NegYMask32
private noncomputable def m33 : Nat := certificateQuadGeo3R04NegYMask33
private noncomputable def m34 : Nat := certificateQuadGeo3R04NegYMask34
private noncomputable def m35 : Nat := certificateQuadGeo3R04NegYMask35
private noncomputable def m36 : Nat := certificateQuadGeo3R04NegYMask36
private noncomputable def m37 : Nat := certificateQuadGeo3R04NegYMask37
private noncomputable def m38 : Nat := certificateQuadGeo3R04NegYMask38
private noncomputable def m39 : Nat := certificateQuadGeo3R04NegYMask39
private noncomputable def m40 : Nat := certificateQuadGeo3R04NegYMask40
private noncomputable def m41 : Nat := certificateQuadGeo3R04NegYMask41
private noncomputable def m42 : Nat := certificateQuadGeo3R04NegYMask42
private noncomputable def m43 : Nat := certificateQuadGeo3R04NegYMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo3R04NegYMask44
private noncomputable def m44 : Nat := certificateQuadGeo3R04NegYMask45
private noncomputable def m45 : Nat := certificateQuadGeo3R04NegYMask46
private noncomputable def m46 : Nat := certificateQuadGeo3R04NegYMask47
private noncomputable def m47 : Nat := certificateQuadGeo3R04NegYMask48
private noncomputable def m48 : Nat := certificateQuadGeo3R04NegYMask49
private noncomputable def m49 : Nat := certificateQuadGeo3R04NegYMask50
private noncomputable def m50 : Nat := certificateQuadGeo3R04NegYMask51
private noncomputable def m51 : Nat := certificateQuadGeo3R04NegYMask52
private noncomputable def m52 : Nat := certificateQuadGeo3R04NegYMask53
private noncomputable def m53 : Nat := certificateQuadGeo3R04NegYMask54
private noncomputable def m54 : Nat := certificateQuadGeo3R04NegYMask55
private noncomputable def m55 : Nat := certificateQuadGeo3R04NegYMask56
private noncomputable def m56 : Nat := certificateQuadGeo3R04NegYMask57
private noncomputable def m57 : Nat := (sunMask% ["g3240/"])
private noncomputable def m58 : Nat := certificateQuadGeo3R04NegYMask58
private noncomputable def m59 : Nat := certificateQuadGeo3R04NegYMask59
private noncomputable def m60 : Nat := certificateQuadGeo3R04NegYMask60
private noncomputable def m61 : Nat := certificateQuadGeo3R04NegYMask61
private noncomputable def m62 : Nat := certificateQuadGeo3R04NegYMask62
private noncomputable def m63 : Nat := certificateQuadGeo3R04NegYMask63
private noncomputable def m64 : Nat := certificateQuadGeo3R04NegYMask64
private noncomputable def m64c0 : Nat := certificateQuadGeo3R04NegYMask65
private noncomputable def m65 : Nat := certificateQuadGeo3R04NegYMask66
private noncomputable def m66 : Nat := certificateQuadGeo3R04NegYMask67
private noncomputable def m67 : Nat := certificateQuadGeo3R04NegYMask68
private noncomputable def m68 : Nat := certificateQuadGeo3R04NegYMask69
private noncomputable def m69 : Nat := certificateQuadGeo3R04NegYMask70
private noncomputable def m70 : Nat := certificateQuadGeo3R04NegYMask71
private noncomputable def m71 : Nat := certificateQuadGeo3R04NegYMask72
private noncomputable def m72 : Nat := certificateQuadGeo3R04NegYMask73
private noncomputable def m73 : Nat := certificateQuadGeo3R04NegYMask74
private noncomputable def m74 : Nat := certificateQuadGeo3R04NegYMask75
private noncomputable def m75 : Nat := certificateQuadGeo3R04NegYMask76
private noncomputable def m76 : Nat := certificateQuadGeo3R04NegYMask77
private noncomputable def m77 : Nat := certificateQuadGeo3R04NegYMask78
private noncomputable def m78 : Nat := certificateQuadGeo3R04NegYMask79
private noncomputable def m79 : Nat := certificateQuadGeo3R04NegYMask80
private noncomputable def m80 : Nat := certificateQuadGeo3R04NegYMask81
private noncomputable def m81 : Nat := certificateQuadGeo3R04NegYMask82
private noncomputable def m82 : Nat := certificateQuadGeo3R04NegYMask83
private noncomputable def m83 : Nat := certificateQuadGeo3R04NegYMask84
private noncomputable def m84 : Nat := certificateQuadGeo3R04NegYMask85

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (0, -1, 0) (1, 0, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [41, 49903, 8150, 35861, 35165, 20221, 71, 8216, 38718, 75821, 92987, 35531, 184430, 109801,
    207893, 20637, 20580, 313, 36341, 51715, 20311, 69983, 25404, 115935, 224064, 109832, 266,
    8346, 70328, 45751, 25408, 25449, 70116, 85131, 231899, 355, 52136, 50753, 48041, 104148,
    26040, 82769, 32435, 198428, 36440, 85309, 20608, 129813, 168676, 530, 39344, 36407, 223023,
    121988, 8918, 198611, 294339, 109840, 95875, 46187, 70926, 32351, 93295, 165438, 230398,
    70465, 230407, 168746, 32377, 110155, 222693, 60045, 85417, 79278, 181835, 76138, 110200,
    71038, 9325, 192714, 110374, 35895, 241340, 80492, 27405, 50914, 207306, 21293, 183673, 28620,
    110334, 91193, 205980, 9200, 92528, 59647, 151789, 213078, 102599, 234910, 27712, 21021,
    198756, 31958, 288241, 39767, 10061, 30011, 212500, 59775, 103077, 116050, 47723, 21131,
    120649, 50031, 141340, 60736, 224229, 83145, 168901, 191199, 86146, 4834, 214081, 47471,
    37274, 119006, 60723, 101755, 144309, 221602, 169221, 107611, 84931, 60940, 77960, 236119,
    3343, 191070, 75318, 280426, 211241, 256543, 271454, 71887, 214194, 51476, 154054, 47762,
    152130, 23154, 111283, 188437, 151586, 120295, 104682, 146296, 94561, 272388, 71997, 231488,
    54767, 276732, 316879, 211364, 158262, 41709, 163905, 87247, 96471, 30433, 141574, 48644,
    155038, 55180, 48676, 208568, 4112, 289070, 185966, 117383, 207166, 131347, 203418, 137126,
    190616, 61220, 207175, 246044, 3218, 1791, 212099, 193442, 146070, 10369, 128294, 26508,
    95639, 199167, 92755, 190590, 110678, 120055, 2271, 61443, 1838, 3478, 40528, 23086, 29021,
    217274, 271523, 253985, 53062, 36874, 40545, 54648, 30250, 229343, 104966, 208442, 61611,
    11987, 105015, 183702, 97109, 48913, 131843, 216901, 55044, 95653, 263803, 2669, 248730,
    166224, 55201, 82304, 212181, 236076, 51366, 33874, 55382, 194426, 22669, 224823, 112372,
    116659, 123469, 4294, 102130, 82655, 184627, 75578, 54191, 155385, 83975, 131544, 40422,
    119848, 248674, 173828, 36759, 196383, 179226, 237044, 241255, 207398, 3518, 22387, 121485,
    11273, 123435, 71517, 62123, 144218, 180948, 62165, 169365, 97194, 169390, 91644, 34252, 3836,
    30380, 237651, 32065, 182065, 248718, 158391, 97444, 216920, 49102, 22069, 211981, 63968,
    287536, 51084, 63678, 310450, 95735, 131329, 29572, 194098, 181006, 41657, 3699, 107823,
    77709, 224893, 260738, 139072, 32586, 152740, 199884, 32124, 319615, 285343, 199894, 300245,
    181059, 322390, 164113, 237125, 266787, 322403, 125151, 64387, 73197, 87636, 274272, 302286,
    232644, 307864, 82137, 200117, 143253, 223632, 244616, 144131, 206215, 242420, 231556, 5271,
    14523, 164223, 306719, 214786, 319493, 237182, 291935, 310184, 322418, 289181, 322439, 166894,
    157035, 322460, 64983, 193567, 176232, 238115, 108182, 223163, 268851, 84205, 191733, 254329,
    257612, 291539, 322477, 274557, 78441, 290925, 176384, 148413, 318911, 133092, 302859, 269629,
    203779, 170178, 261973, 186624, 291032, 300667, 310717, 24196, 256729, 322492, 135530, 139785,
    112818, 310491, 135900, 197263, 276806, 136860, 186718, 139885, 229766, 322499, 248975,
    215098, 136375, 66403, 31102, 88381, 139966, 261181, 221957, 294301, 6153, 220288, 6188,
    274727, 92939, 160473, 259794, 267216, 309566, 322514, 125859, 242879, 33404, 248579, 295701,
    24296, 6438, 143549, 217608, 242905, 215161, 113243, 284414, 209538, 6671, 201061, 265734,
    241080, 160517, 295638, 195069, 113349, 274158, 209633, 148713, 198261, 187149, 16051]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [257399, 287434, 170743, 177416, 321371, 247119, 308858, 95769, 143410, 161123, 288651, 319163,
    133956, 133981, 180342, 255079, 266467, 322534, 247133, 231615, 228617, 161232, 235915,
    243071, 195433, 84552, 301717, 285628, 224012, 114029, 259398, 308897, 126737, 233872, 249083,
    309944, 57248, 229974, 161536, 288321, 322547, 16944, 57507, 300926, 134239, 126786, 283927,
    256202, 322575, 275375, 264547, 258992, 201732, 319190, 183044, 117792, 300931, 244722,
    277197, 134416, 322585, 167069, 234081, 164919, 267580, 57808, 142141, 47890, 308376, 57904,
    134711, 295911, 50627, 47919, 289627, 177967, 270494, 295085, 121206, 114931, 114947, 58014,
    301461, 292388, 273216, 256822, 317784, 294776, 303381, 195969, 303407, 217865, 287030,
    253622, 282279, 106722, 290223, 58357, 68776, 319012, 299534, 251444, 202447, 234366, 251469,
    259454, 282321, 243585, 305845, 227410, 58493, 173350, 309752, 247555, 165311, 69036, 44916,
    44931, 213866, 50673, 239096, 210695, 322605, 293829, 101383, 128894, 117980, 197184, 118901,
    322614, 162646, 307636, 35037, 322630, 135029, 309804, 251591, 275668, 167966, 296721, 31605,
    295887, 193223, 248555, 239290, 295151, 69778, 256277, 150754, 183621, 268065]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -2, 1) (1, 0, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [35093, 20099, 8103, 20137, 27238, 27267, 47073, 115777, 51566, 25469, 91141, 33420, 8496,
    20179, 115821, 141167, 20400, 27290, 20553, 32870, 81919, 25513, 81940, 206550, 165, 28446,
    213925, 330, 70090, 184385, 20877, 76731, 198505, 150804, 70064, 240404, 59066, 36387, 166075,
    277974, 69949, 204294, 32684, 108768, 49457, 115862, 130476, 70001, 8749, 35604, 185060,
    109873, 283519, 190698, 9900, 166491, 142223, 168803, 35548, 94172, 432, 74655, 231907, 79618,
    207927, 32886, 205896, 216259, 8859, 70396, 20800, 997, 25887, 102588, 92419, 95128, 423,
    28540, 52792, 32775, 198641, 108887, 70899, 20836, 52729, 163298, 221596, 33188, 93344, 22949,
    45938, 1459, 92487, 91355, 32792, 25969, 122294, 26609, 163326, 155082, 198632, 52806, 1057,
    110306, 52489, 52510, 20848, 143030, 145439, 231282, 185746, 74891, 41623, 74913, 91273,
    231312, 142910, 301206, 278116, 199181, 232032, 248594, 163393, 278142, 110283, 192754,
    104603, 47328, 71216, 52614, 85355, 118249, 168774, 143772, 91523, 77183, 258766, 229300,
    224501, 3149, 181975, 83445, 248267, 181946, 208141, 71850, 85865, 122080, 50980, 53523,
    218546, 157934, 182084, 154709, 224458, 185398, 23356, 22548, 199543, 96424, 211251, 29337,
    141566, 184855, 48874, 3616, 62206, 119065, 232159, 111612, 26841, 219476, 129618, 146590,
    152654, 130894, 22922, 163785, 51830, 79209, 145606, 1278, 47417, 59579, 204617, 8952, 52512,
    224262, 271202, 39960, 26446, 3154, 32484, 284612, 204705, 10318, 224283, 100642, 305205,
    239417, 74950, 2305, 53568, 166655, 241364, 120520, 169004, 40237, 54605, 147541, 30262,
    83565, 216350, 136329, 83577, 63115, 81971, 97077, 111010, 37377, 129427, 277951, 13191,
    120556, 105072, 2561, 3686, 29363, 93472, 107648, 55036, 216444, 263464, 53945, 41747, 23561,
    259630, 169497, 121829, 118374, 146615, 29962, 37816, 12907, 4644, 55664, 165556, 12953,
    214528, 304327, 282566, 5171, 251936, 169723, 41937, 125203, 317030, 214740, 318840, 236647,
    159204, 125239, 315426, 98173, 317372, 65078, 198117, 139547, 65231, 5814, 321440, 249060,
    126598, 238682, 270047, 258251, 277051, 279785, 7368, 212757, 322653, 317684, 27100, 264566,
    44266, 180728, 260957, 58106, 231668, 68617, 106640, 262691, 238963, 284717, 58511, 184277,
    90625, 69126, 305916, 202744, 18953, 135207, 298890, 247929]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -4, 3) (1, 0, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [81880, 20090, 58941, 69902, 197999, 25277, 25243, 32251, 93275, 217149, 123600, 25260, 145161,
    27672, 20881, 673, 20272, 277661, 230873, 39675, 70670, 21006, 52471, 166084, 39600, 190724,
    86302, 269042, 214217, 4066, 115683]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -8, 7) (1, 0, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [81880, 8, 75782, 58941, 32234, 74696, 25243, 28487, 25260, 8253, 79156, 82188, 673, 25539,
    145161, 74790, 914, 219, 94435, 28500, 29412, 47213, 284379]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -8, 5) (1, 0, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [81880, 8, 79156, 25243, 58941, 75782, 69902, 32234, 35174, 82188, 51661, 28487, 28500, 198563,
    673, 74790, 94758, 284379]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -8, 5) (1, 0, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [81880, 20090, 75782, 69902, 58941, 217149, 93275, 203188, 123600, 277661, 673, 20206, 230873,
    72669, 20272, 70670, 52693, 47348, 204115, 190724, 86300, 214217, 223654]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -8, 7) (1, 0, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [8, 35093, 228158, 20137, 145123, 118150, 79156, 27267, 33420, 82188, 115821, 81919, 206550,
    49818, 20553, 25469, 20179, 141167, 25539, 32234, 59066, 81940, 27290, 217498, 8253, 70090,
    219, 32283, 108768, 49457, 8749, 8496, 165, 275738, 52110, 39331, 70295, 35604, 277974,
    283519, 59563, 142223, 184484, 74790, 313930, 32886, 36387, 102588, 914, 25887, 84896, 173697,
    51785, 76731, 91474, 239370, 145439, 224195, 52792, 22949, 20850, 28500, 96240, 59621, 85372,
    21430, 235703, 142523, 10111, 96343, 157791, 136092, 301204, 278116, 2404, 229269, 232032,
    248594, 21526, 109996, 217968, 185746, 269246, 83445, 230365, 205782, 122080, 50980, 146108,
    231312, 48624, 142910, 213121, 207422, 189901, 182084, 189915, 53568, 83565, 116528, 199543,
    124652, 32045, 131705, 259630, 175557, 26912, 174018, 165552, 14058, 62992, 110283, 104603,
    155082, 52806, 203356, 8956, 118249, 224262, 219311, 46013, 301031, 271202, 77183, 258766,
    39960, 280412, 124234, 41623, 206007, 151399, 157721, 248267, 10318, 268530, 239417, 30097,
    80605, 163548, 252262, 11887, 169563, 122560, 191458, 54750, 97044, 100824, 208469, 34156,
    303755, 129427, 13790, 37404, 105040, 13191, 29775, 102935, 41725, 124690, 185906, 278142,
    155018, 41745, 83194, 77625, 4136, 62486, 197115, 97379, 147165, 5024, 295607, 167265, 169497,
    138455, 121829, 12826, 4584, 55664, 155058, 318819, 205156, 205198, 214690, 269465, 139317,
    322664, 308591, 264102, 209068, 139547, 257457, 152921, 283640, 15184, 56960, 289449, 89096,
    270047, 266167, 134087, 258251, 117737, 212757, 44019, 317684, 48199, 89634, 217827, 39065,
    44266, 114568, 27105, 180728, 260957, 303335, 117845, 156083]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -4, 1) (1, 0, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [75782, 8103, 48290, 25243, 20097, 69922, 47153, 330, 272310, 28446, 107524, 51661, 74696,
    70674, 52644, 109873, 70285, 240404, 8859, 151055, 52881, 213640, 1057, 988, 85355, 32792,
    85865, 258779, 207908, 21339, 192754, 1107, 168843, 163322, 29430, 1520, 59714, 168774,
    123797, 143030, 39983, 74913, 208141, 27815, 172060, 108636, 219476, 23561, 155291, 118374,
    29954, 22922, 37816, 119295, 12953, 293204, 65231, 175067, 168610, 161270, 236749, 7280,
    201642]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -8, 3) (1, 0, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [8103, 25300, 35172, 20097, 69922, 212485, 8394, 59165, 153978, 8162, 245078, 75850, 235685,
    32318, 211142, 272310, 98, 213640, 74696, 25800, 245972, 1325, 1459, 52644, 189010, 131073,
    203187, 59714, 157614, 36688, 25594, 109873, 70285, 207908, 20427, 21339, 29430, 145406,
    26346, 32792, 123783, 123797, 92419, 22232, 242100, 63057, 163808, 11213, 136329, 108636,
    33811, 143827, 13353, 199314, 175366, 26928, 158845, 12953, 105472, 300475, 65231, 164486,
    161272, 157365]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -8, 1) (1, 0, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [75782, 74560, 35172, 48290, 20097, 8162, 212485, 330, 245078, 272310, 32739, 211142, 203187,
    59165, 45743, 1325, 52644, 131073, 36688, 245972, 168843, 39860, 213640, 85353, 123797,
    192754, 29430, 74820, 71093, 168774, 10819, 206603, 39983, 182015, 242106, 163795, 120406,
    135953, 174926, 224458, 33811, 13353, 206170, 175366, 112006, 119295, 105472, 317874, 322685,
    65231, 164486, 262427, 161272, 201642, 277139, 201707, 89872]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -8, 1) (1, 0, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [75782, 74560, 35174, 48290, 25243, 20097, 51566, 8162, 330, 70543, 59165, 423, 8859, 45938,
    143030, 25513, 207908, 168843, 85353, 122294, 269327, 109873, 192754, 32792, 168774, 39983,
    208141, 224283, 85865, 166655, 224458, 167340, 206170, 118374, 119295, 12953, 105472, 290690,
    235200, 293204, 65231, 159647, 307950, 188658, 228645, 201707, 89872, 38306]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -8, 3) (1, 0, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [8, 35093, 21, 228158, 35174, 27267, 74560, 8162, 79156, 33420, 212485, 49818, 32234, 48290,
    20553, 36387, 51566, 95831, 45743, 423, 32739, 70543, 20179, 70088, 165780, 46235, 25887,
    102588, 49457, 28905, 279998, 223, 81919, 108737, 82817, 330, 25619, 74790, 75831, 104603,
    74820, 38883, 52729, 8956, 51785, 9172, 110306, 52489, 59621, 204136, 261084, 189316, 175626,
    39860, 85353, 80567, 219311, 124234, 39983, 60849, 92742, 102779, 53440, 48624, 260777,
    206133, 208192, 77625, 138701, 105239, 40835, 147165, 116733, 138455, 119295, 105472, 208103,
    70656, 52512, 168774, 154372, 46013, 271202, 77183, 46283, 39960, 280412, 41619, 189274,
    131154, 204705, 268309, 120406, 301204, 80605, 163379, 10496, 122595, 141566, 63791, 41725,
    102948, 278142, 131917, 111604, 179294, 4057, 56018, 63354, 22680, 51220, 130580, 204346,
    231019, 22922, 174018, 112006, 29978, 61844, 75014, 105896, 167448, 281722, 322701, 321526,
    209002, 84160, 322685, 65231, 256113, 159647, 303723, 98899, 277051, 283406, 322714, 216966,
    67789, 289552, 48199, 319923, 201707, 39065, 44266, 243178, 322731, 89872, 264615, 179796,
    44430, 204002, 322744, 38306, 156083, 260992]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -4, 1) (1, 0, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [20137, 118150, 25469, 206550, 82188, 59066, 166067, 204534, 130476, 115821, 39437, 249774,
    173697, 8496, 277974, 8859, 92419, 141167, 27290, 25513, 76731, 39331, 45938, 122294, 109873,
    28500, 21430, 145439, 181938, 182263, 182084, 248594, 274238, 97379, 23600, 110283, 198641,
    96240, 109996, 35951, 91474, 258766, 206007, 141486, 168912, 248267, 11652, 208141, 10111,
    224283, 266415, 239417, 218546, 53568, 166655, 119908, 105264, 249806, 5025, 12456, 179153,
    167265, 121825, 163785, 4584, 165556, 65078, 139547, 207223, 268352, 238185, 212757, 317684,
    114246, 89634, 38262, 217827, 74057, 270429, 268973]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -8, 3) (1, 0, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [20137, 145123, 118150, 27256, 79188, 82188, 47073, 115821, 59066, 35604, 173697, 914, 131073,
    224195, 27290, 76731, 39331, 110283, 145439, 23099, 245972, 168843, 10111, 230365, 248594,
    40859, 23600, 240455, 70277, 28500, 96240, 1325, 25751, 21430, 35282, 77843, 258766, 206603,
    235703, 166154, 151399, 248267, 182015, 242106, 142910, 213671, 96555, 12385, 105264, 131705,
    97379, 105318, 121825, 12826, 4584, 230974, 106026, 139547, 164486, 275292, 277139, 89634,
    114393, 217827, 311978, 301736, 270562]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -8, 1) (1, 0, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [145123, 118150, 39200, 27256, 82188, 28447, 79188, 51820, 47073, 82754, 204534, 370, 621,
    20522, 443, 131073, 145261, 110275, 77141, 51658, 304248, 115892, 48521, 25751, 145439, 23099,
    70277, 123883, 21404, 35282, 166154, 74913, 236158, 40859, 97389, 240455, 28500, 96240,
    203356, 76003, 52614, 975, 235551, 145937, 143772, 185747, 258766, 218659, 60811, 173490,
    244814, 213671, 105264, 37642, 5024, 121825, 12906, 230974, 214814, 291845, 236474, 106026,
    65079, 205332, 207223, 207246, 195570, 114254, 277139, 89634, 217827, 207774, 311978, 295482,
    270562]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -8, 1) (1, 0, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [81880, 69902, 25513, 76987, 77141, 204115, 20206, 51820, 304248, 621, 48444, 92417, 47073,
    47193, 35951, 21404, 77843, 258766, 166154, 83445, 173490, 82477, 92515, 74913, 181938, 11652,
    124397, 121825, 163785, 249209, 214814, 165568]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -8, 3) (1, 0, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [21, 81880, 38696, 20137, 8131, 69902, 32226, 35174, 20206, 115777, 47073, 47129, 76693, 69941,
    51566, 8496, 81919, 219, 115862, 76731, 70088, 115892, 123588, 25513, 28540, 198563, 82817,
    70001, 423, 217056, 204558, 92419, 168803, 294989, 193968, 100287, 25887, 204115, 102588,
    216259, 166491, 330, 109873, 20800, 79618, 93059, 8452, 231282, 102334, 198641, 52489, 116242,
    51153, 108887, 22949, 151194, 939, 74820, 9172, 110306, 116115, 145606, 35951, 47348, 25969,
    240195, 87185, 189274, 3175, 208141, 146185, 190724, 116931, 86300, 123980, 169605, 124326,
    184853, 120556, 242152, 232159, 94723, 174028, 4644, 9695, 45938, 21259, 76003, 59621, 211201,
    52512, 168774, 204136, 143772, 74913, 181938, 204705, 10111, 156876, 261138, 234918, 221676,
    241366, 166529, 224332, 241944, 120520, 10581, 41638, 85931, 55770, 152173, 54605, 111302,
    144641, 184573, 2512, 48874, 3616, 204845, 63170, 104752, 34283, 55036, 33846, 12220, 278142,
    103309, 167340, 121750, 206135, 119908, 261653, 111604, 208192, 259608, 206381, 138691, 63354,
    40833, 242202, 274238, 142305, 2889, 12456, 179153, 204346, 121829, 62897, 72363, 146590,
    152640, 22922, 163785, 4584, 232559, 87389, 4683, 158842, 130617, 3081, 261381, 61844, 5171,
    194479, 322756, 225295, 75643, 218776, 169723, 322773, 317030, 236646, 293064, 125239, 117578,
    187134, 126126, 140358, 318357, 167798, 287394, 99207, 238994, 258577, 305876, 300189, 311253,
    223654, 322798, 234526, 202744, 18953, 247708, 81787, 45273, 107167, 287409, 314183, 279102,
    297567]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -4, 3) (1, 0, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [20090, 27238, 58941, 35093, 58957, 203188, 20272, 185060, 20401, 51830, 70102, 70064, 52180,
    27267, 277661, 198505, 9901, 217149, 277974, 25469, 27290, 20474, 104603, 151291, 54683,
    231907, 230873, 47699, 997, 145636, 52729, 156832, 74891, 32484, 41619, 175320, 199022, 26841,
    169499, 130894, 81196, 182653, 238185, 91961, 322804]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -8, 7) (1, 0, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [35093, 20179, 32304, 27267, 25469, 198505, 185060, 49818, 51830, 9900, 222345, 206550, 204294,
    156442, 120420, 163210, 277974, 207927, 151291, 27290, 231907, 997, 104603, 52729, 52614,
    156832, 102766, 258766, 168912, 102779, 79384, 54683, 197222, 230873, 52792, 79209, 198632,
    70656, 47328, 118249, 32484, 41623, 268309, 80631, 154732, 151570, 96235, 120029, 105072,
    107656, 102948, 229397, 26841, 219476, 105239, 259630, 23600, 169497, 138455, 4534, 37816,
    119295, 259095, 251936, 310147, 315426, 238185, 241793, 167879, 90625, 217662, 249488, 45027,
    241192]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -8, 5) (1, 0, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [203125, 58957, 27267, 32304, 20401, 45714, 25469, 49818, 174733, 79232, 277661, 51820, 120420,
    222345, 275741, 207927, 52729, 79156, 49457, 25434, 38883, 102779, 197222, 102948, 104603,
    9242, 145636, 70656, 39860, 39687, 118249, 1665, 28876, 80567, 75138, 268309, 3324, 80631,
    118290, 257619, 96235, 120029, 199022, 2501, 83657, 266091, 71183, 231019, 138455, 22864,
    310147, 315426, 34887, 270699, 174803, 247908]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -8, 5) (1, 0, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [203125, 27238, 58957, 69929, 8120, 32304, 25582, 115849, 203188, 8643, 51820, 45714, 277661,
    75893, 174733, 25469, 20401, 222345, 79156, 20474, 49457, 28521, 997, 102779, 27290, 79232,
    230873, 47699, 9242, 145636, 91319, 39687, 45978, 28876, 93537, 75138, 268309, 151437, 281629,
    151291, 197222, 240163, 138455, 169137, 22864, 55693, 98015, 251936, 182653, 270699, 20044]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -8, 7) (1, 0, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c22 : List Nat :=
  [35093, 8, 228158, 79156, 27256, 145123, 8216, 115821, 118150, 8162, 32234, 20189, 35172, 49818,
    71, 27267, 82188, 20582, 79188, 212485, 25800, 76670, 92702, 69983, 203187, 107459, 8551,
    35215, 95831, 77119, 32435, 45743, 36459, 52136, 70088, 32283, 28487, 32318, 211142, 193430,
    163120, 245078, 74790, 35604, 82817, 185654, 108737, 222360, 217575, 95969, 46235, 77141,
    84880, 110283, 245972, 38883, 222693, 131073, 178952, 33592, 51468, 157556, 203356, 25751,
    236061, 36679, 120420, 70330, 70277, 28500, 21293, 145439, 109996, 26346, 9325, 22148, 141225,
    96240, 234910, 27712, 40099, 217251, 52792, 52602, 35895, 52512, 91474, 185747, 1919, 229300,
    280412, 218659, 144309, 182015, 30097, 174926, 213671, 151559, 155231, 80308, 9242, 102607,
    208103, 1932, 41619, 156856, 141486, 74929, 120406, 137836, 48624, 71425, 301204, 70656,
    192824, 143600, 77843, 46013, 143119, 151888, 124048, 204147, 48804, 1151, 30262, 163548,
    269042, 104974, 100665, 103196, 91586, 199543, 33811, 199554, 97050, 124652, 192874, 206133,
    41394, 54006, 41745, 40657, 4028, 35353, 108973, 256063, 12385, 142922, 131705, 81057, 185949,
    279305, 299862, 5024, 152427, 224904, 92768, 211937, 175736, 311613, 166125, 145862, 216920,
    29946, 13591, 121825, 274267, 51084, 101049, 56035, 269327, 169158, 62992, 105472, 32010,
    93618, 95543, 169563, 11354, 172423, 172443, 245132, 129987, 189252, 172516, 199845, 119208,
    63170, 41725, 111530, 166224, 78084, 236076, 194094, 30502, 37572, 179294, 47510, 63354,
    105264, 48992, 135461, 32541, 143662, 197113, 289070, 193511, 4342, 144548, 282779, 105318,
    81144, 248332, 147653, 163728, 40987, 158439, 86088, 185977, 154203, 96822, 294142, 182235,
    207740, 132003, 41508, 279527, 138455, 41109, 13674, 299231, 300528, 285343, 315764, 101059,
    300245, 181059, 205156, 191531, 103591, 269465, 159025, 315259, 310161, 105896, 322823,
    155392, 283477, 182434, 196438, 291845, 280589, 132459, 132492, 322701, 310176, 235181,
    214860, 152831, 322833, 197135, 308557, 106026, 268100, 296110, 256456, 317874, 299309, 42185,
    147925, 42209, 296529, 223163, 148021, 225618, 139494, 84177, 65231, 314344, 225674, 322477,
    322855, 274538, 169846, 310928, 159719, 87867, 65459, 249643, 223194, 98635, 254428, 274567,
    132763, 244899, 274580, 155461, 276431, 257937, 322866, 98713, 148350, 248940, 228468, 80052,
    189788, 174174, 283640, 15098, 109419, 209239, 322888, 173551, 164486, 98899, 184904, 278550,
    170743, 216681, 161081, 89096, 133981, 270047, 184697, 173193, 67629, 312606, 113898, 95016,
    230813, 266167, 212215, 216966, 7236, 296583, 289533, 300926, 89634, 264547, 311930, 217827,
    81612, 313054, 179796, 187655, 293600, 287997, 168321, 44430, 155908, 244517, 143428, 276580,
    320360, 44517, 121146, 114708, 121160, 288041, 277272, 255604, 280174, 261351, 245746, 293675,
    243443, 134660, 308376, 134711, 260957, 161890, 50627, 281515, 289627, 117845, 235524, 270562,
    317784]
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -2, -1) (1, 0, 1) c22 =
  m22 := by decide +kernel
private noncomputable def c23 : List Nat :=
  [41, 20139, 8150, 25300, 120, 33420, 20097, 35861, 69949, 207893, 20553, 59066, 25594, 25539,
    8394, 25471, 20427, 143019, 231873, 82783, 32739, 153978, 277985, 70295, 108590, 49457, 70015,
    219, 27290, 36387, 290291, 32388, 70465, 313930, 129317, 104148, 123783, 157614, 102588,
    228268, 189014, 173697, 51785, 21021, 207133, 110400, 272310, 70407, 29430, 1325, 142223, 914,
    84896, 23099, 76731, 91174, 26040, 91490, 28620, 79278, 131329, 84967, 22949, 21526, 94601,
    71093, 198681, 26364, 120649, 77183, 258766, 235703, 142527, 207422, 116542, 86387, 167219,
    13790, 13191, 32573, 9200, 104603, 59704, 213640, 20850, 203400, 172137, 39960, 91406, 224229,
    124234, 206603, 166148, 61220, 218735, 86144, 242106, 171958, 10318, 135953, 239417, 296859,
    86237, 163808, 51472, 85919, 11213, 75443, 84983, 212603, 94672, 231488, 54750, 108636,
    105001, 208469, 105015, 157979, 155018, 77625, 13353, 12414, 274233, 147165, 295607, 175366,
    231019, 184627, 12826, 174018, 167363, 290333, 318819, 236811, 290361, 208765, 103609, 266787,
    322907, 308591, 181203, 23887, 42367, 176384, 319163, 183858, 161272, 130202, 226856, 161536,
    164884, 234081, 177636]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -4, -1) (1, 0, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [20221, 109801, 206550, 145161, 525, 184430, 81919, 277974, 235685, 98, 8749, 145518, 74696,
    35531, 59165, 75850, 145271, 230689, 32886, 94435, 283519, 1512, 978, 36688, 190590, 135982,
    207908, 21339, 217968, 207306, 151789, 123797, 144072, 213121, 272388, 62123, 172503, 105040,
    13180, 86602, 295219, 26912, 26928, 224703, 300475, 139547, 266512, 243008, 224012, 272951,
    117810]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -8, -1) (1, 0, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [92289, 8191, 20221, 74696, 184430, 145161, 25359, 206550, 525, 20775, 235685, 207306, 32886,
    145518, 75850, 370, 230689, 145271, 283519, 1512, 33241, 978, 277491, 975, 144072, 77332,
    82923, 47328, 84921, 223403, 3200, 2307, 213121, 22575, 62123, 105040, 13180, 208292, 128355,
    86602, 295219, 26912, 224703, 230974, 87408, 139547, 42368, 260974]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -8, -3) (1, 0, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [21, 109801, 525, 145161, 25359, 32292, 20775, 370, 36688, 35531, 75850, 33241, 39687, 32351,
    145271, 94503, 1512, 118226, 21144, 36128, 975, 53440, 82923, 198756, 40395, 108815, 71323,
    213121, 208292, 22680, 278103, 295219, 26912, 77332, 230974, 35779, 42368, 287755, 313627,
    17157, 38338]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -8, -3) (1, 0, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [21, 109801, 206550, 184430, 277974, 145161, 20221, 330, 189804, 35531, 370, 36688, 207306, 975,
    224703, 21207, 50914, 145406, 151789, 213121, 208292, 278103, 119295, 155385, 230974, 139547,
    84205, 125453, 224012, 272951, 57904, 301736]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -8, -1) (1, 0, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [41, 8103, 25300, 32292, 20097, 25359, 25594, 8394, 25471, 20553, 480, 36387, 143019, 51884,
    370, 25489, 20538, 219218, 207908, 525, 20775, 32739, 32762, 70295, 129813, 70015, 153978,
    51785, 272310, 219, 25539, 165782, 313930, 27290, 123783, 157614, 206510, 129317, 26109, 1512,
    50899, 141253, 136590, 189014, 75850, 217567, 228268, 79181, 70406, 76731, 91174, 118226,
    21144, 914, 207135, 36128, 975, 94503, 145531, 70797, 198681, 47348, 28620, 142223, 277491,
    258766, 151125, 33289, 104603, 217667, 29430, 198632, 28723, 70684, 1325, 39687, 100427,
    26364, 48521, 20850, 951, 165823, 40395, 91406, 3152, 108815, 144072, 171958, 10318, 32519,
    296859, 131329, 54750, 50269, 26912, 175366, 77340, 32573, 21339, 27672, 102354, 22949,
    116793, 203400, 151792, 154372, 219311, 83416, 83429, 61211, 102853, 141463, 146725, 151399,
    223403, 135953, 189915, 27814, 11213, 11868, 22519, 212603, 29704, 22575, 111412, 108636,
    105001, 129426, 167229, 157979, 13191, 169345, 186039, 111504, 208292, 147046, 53985, 166098,
    261650, 103434, 13353, 237753, 39013, 199119, 240286, 40298, 26886, 147165, 295607, 22850,
    224970, 37760, 112707, 297729, 167363, 235760, 272458, 290361, 298679, 221823, 261775, 219766,
    103609, 14523, 322917, 322907, 317527, 242495, 23887, 42368, 316591, 157098, 287755, 256377,
    161290, 122849, 215464, 189533, 233932, 130200, 164884, 7694, 313627, 17157, 7790, 234081,
    7851, 144048, 280052, 322928, 322956, 251332, 322975, 258529, 38338]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -4, -3) (1, 0, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [20139, 69949, 8150, 8191, 8288, 8451, 92289, 35861, 207893, 235685, 49457, 59066, 74696, 76931,
    277985, 32388, 283519, 27405, 21526, 70469, 21021, 84896, 26040, 108590, 33241, 53128, 978,
    110400, 145518, 84921, 116542, 92344, 151055, 47328, 59714, 172137, 142527, 3200, 239417,
    138270, 213121, 207422, 84983, 266666, 13172, 141589, 86602, 141439, 224703, 176384, 143410]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -8, -5) (1, 0, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [21, 20139, 69941, 8451, 115880, 443, 454, 8288, 92795, 235685, 32388, 71195, 60109, 92289,
    74696, 92344, 247941, 21526, 21021, 144200, 26040, 142177, 145672, 1389, 9229, 53130, 978,
    84921, 100509, 138270, 207422, 141589, 86602, 111119, 26928, 231019, 141439, 41122, 22909,
    311702, 278748, 275379, 315064, 180536, 268955]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (7, -8, -7) (1, 0, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [21, 47073, 443, 8451, 454, 196965, 39202, 8288, 115880, 92795, 60109, 33241, 92289, 35861,
    51658, 247941, 145672, 116774, 1311, 144200, 141589, 225003, 92344, 9229, 154785, 978, 35282,
    208004, 224272, 100509, 138270, 48644, 22680, 111119, 34336, 100989, 26928, 37115, 51070,
    322989, 35779, 278748]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -8, -7) (1, 0, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [21, 20139, 69941, 443, 49457, 92795, 219274, 32388, 33241, 92289, 35861, 108590, 247941, 21526,
    21021, 26040, 145672, 9229, 116774, 978, 61869, 138270, 207422, 142292, 141589, 225003, 22680,
    168520, 100989, 26928, 231019, 141439, 41122, 51070, 35779, 176384, 50587]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (5, -8, -5) (1, 0, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [21, 8103, 47073, 25300, 32292, 25359, 35861, 277654, 8394, 20522, 143019, 219218, 238, 25489,
    8484, 370, 443, 196965, 175136, 306324, 92795, 150887, 213520, 219274, 70015, 35853, 8281,
    32749, 525, 32762, 51658, 79181, 219, 120315, 25719, 129317, 165782, 151105, 25539, 153970,
    145531, 1311, 193258, 142656, 9229, 33241, 100427, 70168, 75850, 145372, 118226, 1325, 21144,
    45981, 70406, 116793, 47348, 145448, 48521, 28620, 59872, 914, 975, 70612, 120337, 35282,
    124189, 145672, 217667, 47220, 116774, 141253, 93346, 22949, 39687, 26364, 156829, 28579,
    150969, 143771, 151399, 223403, 138395, 171883, 155152, 224272, 131411, 131329, 146324,
    225003, 22704, 26912, 174942, 37115, 30610, 21339, 154785, 27672, 102354, 116367, 61869,
    271206, 61211, 102853, 183691, 194159, 157755, 263183, 53440, 135953, 189915, 208292, 124397,
    22595, 2705, 147046, 48644, 143161, 53985, 214458, 146348, 166098, 236158, 224789, 13353,
    158637, 96555, 4175, 4177, 237753, 129014, 22680, 51169, 12414, 50269, 103470, 100989, 26928,
    77332, 12515, 219489, 242091, 263212, 27943, 245647, 249903, 145888, 100715, 51068, 164028,
    13771, 159392, 321526, 191693, 166917, 269090, 35779, 225584, 78420, 323002, 317527, 242495,
    310695, 42372, 174100, 246530, 303698, 316569, 191869, 287755, 256377, 203775, 268703, 235478,
    283470, 130200, 187528, 89714, 50587, 210120, 7694, 7790, 144048, 262581, 323019, 127164,
    155985, 322928, 38338]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -4, -3) (1, 0, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [41, 25594, 20553, 109801, 25471, 69941, 35531, 104148, 217567, 272310, 21021, 29430, 203400,
    219311, 76731, 91174, 1416, 165823, 11213, 142292, 138701, 39013, 40298, 231019, 65058,
    318156, 322907, 290925, 122849, 164884, 277206, 7851]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -8, -5) (1, 0, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [25594, 20553, 25471, 39202, 115880, 25910, 207908, 217567, 253917, 206510, 185692, 75939, 8288,
    100361, 272310, 76731, 91174, 92344, 29430, 70684, 75134, 34336, 20366, 454, 82923, 26324,
    212525, 203400, 271059, 165823, 219311, 208004, 100509, 11213, 141589, 40298, 111119, 33918,
    146463, 128385, 224970, 112707, 322989, 322907, 132739, 233133, 278748, 142033, 164884,
    277206, 7851, 135729, 322975, 278820]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -8, -7) (1, 0, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [228175, 74551, 184055, 109801, 25471, 39202, 217567, 115880, 25910, 253917, 48562, 207908,
    85158, 21218, 185692, 224219, 77989, 185624, 75939, 4089, 33438, 79664, 454, 26324, 102822,
    212525, 48073, 75134, 237495, 208004, 100509, 141589, 55293, 242194, 112529, 93776, 207203,
    112705, 104307, 318156, 65547, 233133, 314361, 215464, 142033, 277206, 135729, 121206]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -8, -7) (1, 0, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [228175, 25588, 74551, 109801, 74560, 25471, 39200, 217567, 25668, 48562, 51820, 272310, 102646,
    85158, 26324, 70543, 185624, 75939, 208004, 454, 21218, 212525, 271059, 241883, 3154, 171958,
    85839, 29572, 142292, 242194, 128385, 219705, 93776, 207203, 112707, 152742, 65058, 318156,
    65547, 282943, 122849, 35798, 253051, 135729]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -8, -5) (1, 0, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [21, 47073, 74560, 35861, 69941, 20553, 20221, 20522, 20338, 109801, 277654, 70543, 20427,
    36387, 8464, 370, 8484, 104148, 219222, 32739, 49457, 102646, 70015, 35531, 175136, 330, 219,
    109832, 263676, 129317, 21021, 70168, 32351, 1325, 48521, 271059, 31958, 100427, 150969,
    35282, 261084, 23099, 145535, 33241, 94601, 39687, 120649, 172137, 219311, 124189, 171958,
    21207, 47220, 102896, 93346, 46187, 29104, 975, 61869, 258766, 39960, 206603, 198887, 155152,
    53440, 46300, 10496, 189915, 146324, 225003, 102439, 96642, 263212, 128385, 27943, 51068,
    9200, 168843, 21404, 175222, 271202, 3154, 145707, 189316, 29572, 40613, 142292, 41684, 63791,
    208292, 131843, 124397, 29377, 147046, 48644, 53985, 48676, 280485, 33889, 103434, 13353,
    96555, 138701, 22680, 51220, 40859, 12406, 97389, 147165, 213732, 117383, 219489, 23622,
    237014, 231019, 184627, 96852, 174018, 230974, 97745, 13771, 75014, 311635, 84083, 289181,
    321526, 322917, 65058, 35779, 322907, 268851, 274557, 191781, 290925, 310695, 42368, 176384,
    281835, 314502, 282943, 200622, 253293, 104321, 287755, 217387, 122849, 235478, 153438, 7694,
    313627, 7790, 144048, 173247, 312021, 212421, 297357, 68428, 295482, 166426, 44887]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -4, -1) (1, 0, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [41, 8150, 8394, 25359, 25539, 184430, 33420, 82769, 165780, 272310, 102588, 70131, 207893,
    153970, 204629, 70407, 26040, 104603, 28620, 914, 224195, 101755, 224229, 166154, 175366,
    155385, 27672, 207306, 26364, 183673, 213078, 154372, 83147, 39983, 86146, 230365, 280426,
    131329, 61112, 4035, 147581, 4177, 120756, 158425, 61844, 14523, 98191, 167448, 84205, 42367,
    125453, 224012, 234081, 260992]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -8, -1) (1, 0, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [41, 25300, 8394, 25359, 25539, 25471, 238, 525, 443, 82769, 165782, 51658, 272310, 25489,
    143019, 153978, 204629, 79181, 75850, 70406, 92795, 9229, 32292, 207893, 25594, 26040, 104603,
    29430, 212088, 21144, 28620, 203400, 914, 165823, 116774, 28733, 59704, 1311, 26364, 156829,
    141296, 204442, 224229, 144072, 135953, 131329, 27814, 22595, 166098, 4136, 4177, 237753,
    51171, 50269, 274233, 84161, 42367, 234081, 322928]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (3, -8, -3) (1, 0, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [8394, 74551, 32292, 28447, 25359, 39200, 25489, 143019, 238, 82769, 196965, 165780, 70612,
    51658, 25539, 306324, 212088, 75939, 79181, 443, 153970, 85158, 150887, 21144, 185624, 142656,
    92795, 25668, 9229, 85839, 25588, 20818, 25719, 10061, 1311, 145448, 156829, 914, 166154,
    171883, 236158, 70406, 213356, 116774, 28733, 39860, 47348, 26364, 212525, 168774, 28579,
    173713, 39983, 224272, 135953, 27814, 104752, 138944, 166098, 131518, 224789, 4177, 237753,
    152310, 174942, 245647, 102172, 219705, 61844, 304567, 84160, 316569, 125453, 210033, 35798,
    50587, 165656, 323033, 322928, 149905]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -8, -3) (1, 0, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [8150, 35165, 74551, 51566, 28447, 39200, 25489, 108564, 82769, 165780, 443, 45751, 153985,
    304248, 213520, 173699, 51658, 145261, 150887, 183673, 92795, 191068, 207893, 51820, 10061,
    9229, 28733, 166154, 230365, 85839, 236158, 122157, 4359, 240455, 124785, 26040, 213356,
    145372, 116774, 207306, 123883, 1569, 212525, 168774, 28579, 213078, 60811, 83147, 39983,
    173490, 86146, 157755, 61966, 135953, 104752, 41709, 131917, 147581, 41463, 245647, 249841,
    219705, 96838, 199735, 155385, 61844, 14523, 167448, 84160, 259398, 309944, 165656, 323025,
    191144, 260992]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (1, -8, -1) (1, 0, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [35093, 74551, 47073, 228158, 74530, 240046, 35861, 20189, 35172, 74560, 32292, 51584, 198479,
    95480, 20522, 224043, 25489, 92313, 8281, 20580, 25778, 107447, 20311, 109801, 342, 51658,
    35531, 51754, 100217, 28395, 277654, 51820, 94168, 20538, 70116, 79232, 70168, 217498, 370,
    32749, 48041, 104447, 443, 85158, 154498, 20688, 150887, 168704, 70406, 82752, 39463, 196965,
    74657, 163120, 36521, 241817, 59336, 222173, 92795, 82459, 184484, 222695, 33592, 50753,
    70090, 110283, 154785, 145372, 46187, 94599, 59686, 1311, 77141, 219274, 52218, 212311, 21207,
    39687, 25859, 84825, 224219, 181835, 279998, 31958, 237495, 10045, 80238, 93346, 9710, 165780,
    150969, 129089, 166058, 102608, 60331, 91193, 94508, 102354, 49520, 76138, 52489, 142656,
    79937, 10030, 28939, 130992, 70497, 96240, 10061, 59737, 48521, 92487, 45981, 28672, 116774,
    141253, 204136, 975, 9172, 47348, 145448, 76764, 61966, 235732, 3521, 1151, 123883, 85372,
    1569, 124189, 203418, 1956, 60940, 77997, 301204, 80308, 52717, 33241, 21404, 240187, 145954,
    207166, 102853, 144309, 198887, 138395, 190716, 86146, 204705, 157755, 53440, 190590, 40494,
    276717, 219436, 151559, 182106, 300998, 27814, 229549, 29025, 180284, 120527, 237521, 268323,
    231332, 54652, 1286, 52602, 118249, 9163, 271206, 206603, 173490, 194159, 224272, 74929,
    211233, 154698, 61490, 121477, 123164, 285917, 86345, 224458, 216350, 95496, 199492, 179252,
    141523, 122583, 97012, 29775, 30316, 222647, 30450, 78090, 48644, 146324, 214458, 302784,
    32967, 214362, 80992, 107884, 54059, 235082, 276774, 78180, 242181, 218130, 205818, 22018,
    46393, 104839, 40325, 111769, 39911, 184545, 221740, 116497, 288701, 173884, 217294, 180773,
    128285, 75443, 172336, 86361, 180463, 213556, 96988, 230895, 22575, 199543, 33819, 54782,
    158542, 116547, 135432, 117011, 214230, 180956, 217545, 41334, 129360, 303778, 277355, 3760,
    242059, 107823, 100924, 30380, 287117, 63247, 103308, 192874, 142725, 206135, 214466, 97338,
    236158, 117249, 97347, 35353, 217192, 29888, 256063, 4175, 237753, 224825, 72837, 242194,
    32531, 129404, 138735, 242253, 97389, 138442, 5024, 213732, 130580, 92768, 79717, 260506,
    30578, 237014, 104881, 111916, 199723, 219705, 12752, 97695, 108064, 129456, 248573, 146631,
    87401, 175605, 131484, 256631, 111452, 183702, 182129, 158263, 63166, 2548, 3632, 224638,
    163653, 63766, 182063, 199603, 229293, 185906, 107656, 216901, 107826, 13275, 124405, 138944,
    124418, 55293, 143825, 62334, 146353, 131518, 244756, 224789, 96555, 107980, 224904, 4359,
    168424, 168520, 105318, 237706, 77332, 112412, 283549, 158715, 266696, 175736, 311394, 246148,
    124990, 146518, 145881, 76328, 61786, 158726, 151296, 96838, 207740, 48719, 117430, 51068,
    41550, 62924, 83873, 55552, 104256, 30610, 174028, 4644, 83895, 55658, 164028, 299044, 83984,
    285343, 235760, 64159, 73104, 64218, 296056, 30773, 232630, 73174, 230528, 14505, 282603,
    235142, 287205, 84083, 147804, 235167, 85030, 322439, 290893, 321526, 193567, 98345, 225554,
    65151, 78420, 98452, 5683, 65270, 314346, 125350, 14891, 14907, 182484, 281835, 223194, 42400,
    254428, 65547, 155461, 73338, 303698, 65709, 103707, 109238, 253275, 292649, 248940, 143282,
    268615, 95669, 254571, 42636, 172879, 272245, 200777, 144257, 287755, 173543, 203775, 184896,
    293257, 299205, 190175, 255038, 306363, 73765, 278581, 161081, 56977, 182781, 184697, 322534,
    67676, 301717, 323052, 323059, 314976, 67822, 235478]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [283210, 182895, 231257, 251187, 322547, 238824, 114197, 16938, 137743, 57532, 277149, 323081,
    126786, 264540, 210033, 323099, 320209, 323117, 190221, 270242, 281174, 323132, 270324,
    117792, 190228, 134416, 210120, 293604, 308954, 236766, 313075, 323025, 119530, 7869, 285678,
    264722, 264742, 263371, 187784, 263638, 89960, 308019, 198383, 256427, 223481, 323146, 90054,
    210255, 323019, 266182, 140993, 121181, 114812, 245596, 153665, 155985, 280052, 68428, 78800,
    210290, 204018, 134753, 295482, 115007, 270562, 103751, 255790, 179925, 103854, 68776, 18382,
    99203, 247482, 212974, 212848, 267786, 18532, 244281, 309030, 279021, 106880, 202606, 90671,
    45001, 121296, 78911, 38570, 221273, 293825, 150118, 117980, 178307, 106997, 265015, 265038,
    288115, 265061, 19194, 275621, 108473, 307788, 320140, 223366]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -2, -1) (1, 0, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [21, 79156, 51566, 49818, 32234, 8162, 20221, 51715, 28447, 20654, 70001, 20637, 223, 212485,
    25449, 76666, 39200, 79188, 49457, 45743, 95831, 198533, 224064, 8464, 8484, 120420, 70330,
    154573, 25668, 102337, 59508, 59191, 35227, 82817, 48572, 156829, 131073, 32304, 145261,
    20818, 115991, 157556, 39860, 100380, 104500, 193428, 212088, 168061, 79922, 173699, 102766,
    70543, 32351, 116027, 110300, 25751, 21194, 108737, 165438, 70926, 212525, 28579, 46300, 9325,
    47220, 102599, 28733, 82424, 8956, 168774, 29104, 261084, 79332, 70783, 198680, 85353, 194204,
    185747, 167285, 169234, 189316, 40109, 110736, 80605, 21908, 155223, 55833, 122157, 213356,
    102896, 22148, 70656, 142673, 100427, 75075, 156458, 46013, 175222, 3121, 3154, 223603,
    141486, 92515, 74904, 242000, 120406, 260729, 213671, 129157, 173963, 224332, 146918, 152154,
    110982, 181700, 63170, 104752, 263791, 206539, 225003, 280485, 129389, 22680, 40859, 197113,
    41463, 199360, 122212, 87389, 208103, 145535, 131108, 75163, 87185, 39983, 154868, 311388,
    198939, 163795, 11180, 219538, 10536, 48817, 157845, 53603, 29637, 11294, 172325, 100863,
    169365, 12107, 63791, 55044, 102948, 55087, 248718, 55230, 175529, 77625, 168502, 63346,
    279305, 236613, 132084, 124775, 240455, 204338, 163717, 311613, 27943, 193745, 305082, 112648,
    132003, 86764, 13611, 22077, 51084, 81177, 13771, 61844, 55731, 315259, 176092, 105896, 64708,
    196446, 109661, 322917, 132671, 84160, 209068, 322855, 300632, 98635, 169939, 157084, 322866,
    291977, 323167, 182598, 15111, 73418, 125453, 323180, 323187, 233249, 98899, 217387, 263144,
    288321, 179796, 157217, 17063, 7694, 7790, 276219, 149557, 306643, 134569, 90071, 177782,
    297357, 258523, 323200, 234387, 241793, 178202, 99575, 202744, 178328, 150161, 168584, 299608,
    123007, 227737, 239260, 308477]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -4, -1) (1, 0, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [8, 35165, 71, 27256, 82188, 48326, 20338, 118150, 203187, 69983, 219205, 234885, 207893,
    175136, 75831, 211142, 28379, 20497, 36679, 82769, 102646, 191068, 27267, 94479, 145439,
    52136, 48444, 74790, 213078, 83147, 70277, 28500, 1255, 203356, 52614, 1919, 280412, 151481,
    199845, 53999, 54006, 13353, 37642, 40987, 145889, 41508, 155385, 291845, 289181, 152831,
    14690, 65231, 259398, 122849, 67840, 264547, 262526, 245071, 121101, 149651, 255594, 280192,
    289627, 317784, 260992]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -8, -1) (1, 0, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [27256, 82188, 115821, 118150, 20338, 228175, 79181, 85111, 69941, 203187, 69983, 184055,
    175136, 188278, 100238, 33549, 39657, 211142, 189159, 306324, 21144, 205980, 74846, 29082,
    70277, 153970, 193258, 27267, 79664, 28500, 35655, 79829, 185654, 36679, 102646, 74790, 70242,
    203356, 178952, 145439, 70612, 59958, 1919, 10279, 1737, 171883, 155152, 184510, 241934,
    206104, 48676, 152310, 40987, 234910, 76024, 22203, 208004, 229300, 280412, 60762, 41619,
    96343, 34003, 246071, 137836, 34024, 230383, 54683, 199845, 41684, 197637, 53985, 41394,
    54006, 33889, 13353, 232164, 289070, 182216, 179041, 37658, 128385, 213613, 12691, 5091,
    214860, 304567, 84177, 65231, 228468, 256375, 15327, 122849, 89634, 264547, 35798, 153438,
    315565, 322928, 289627, 35006, 320168]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -8, -3) (1, 0, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [82188, 207104, 8288, 118150, 20338, 48326, 85111, 234885, 203187, 219205, 51913, 28379, 28836,
    29082, 35655, 33549, 184055, 189159, 100238, 107524, 74846, 20497, 59235, 606, 121643, 25479,
    20401, 79664, 79829, 306324, 9516, 70612, 188970, 59958, 207141, 48444, 168837, 203248, 1132,
    118226, 116074, 52511, 94479, 216259, 10279, 218664, 1737, 184510, 223668, 53999, 4056, 4089,
    152310, 279461, 4411, 9229, 228230, 74821, 203356, 76024, 82247, 253535, 60762, 96343, 246071,
    75318, 151481, 34024, 241934, 122444, 231002, 21921, 180433, 206104, 199845, 41684, 249885,
    12220, 197637, 54006, 2815, 33889, 40724, 135461, 232495, 182216, 12465, 182331, 179041,
    37658, 40987, 158439, 111923, 108047, 139050, 248400, 12691, 23668, 5091, 54204, 41143,
    112690, 214860, 304567, 65685, 256375, 322652, 264547, 89781, 245071, 315565, 179856, 48255,
    34843, 260920, 282346, 122972, 69171, 320168]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -8, -3) (1, 0, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [203125, 82188, 207104, 20206, 184430, 48326, 28379, 203204, 82769, 20497, 116010, 188999,
    100238, 69941, 234885, 219205, 29082, 75831, 107524, 668, 168808, 237455, 33548, 59235,
    175136, 1083, 145576, 121643, 52572, 93275, 20401, 79829, 168837, 9516, 59958, 191068, 184055,
    306324, 1255, 59621, 94479, 253535, 204115, 216259, 165516, 223668, 207141, 53999, 279461,
    3023, 47129, 1132, 74820, 116074, 240807, 128318, 1665, 28876, 218664, 1737, 244443, 184510,
    151481, 229269, 217272, 231002, 10567, 206104, 199845, 249885, 12220, 278142, 193328, 40724,
    259608, 232495, 117353, 37642, 4380, 182331, 179041, 260533, 136141, 211962, 223439, 248400,
    12691, 169137, 63968, 23668, 5091, 208404, 112690, 155385, 274500, 304567, 65231, 65685,
    218067, 259398, 67840, 322652, 117758, 245071, 149576, 266502, 255594, 188812, 48255, 44813,
    289627, 119581, 282346, 227793]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -8, -1) (1, 0, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [21, 207104, 82188, 115821, 35548, 118150, 184055, 20338, 76670, 79181, 25588, 141159, 203187,
    143019, 76693, 75893, 141181, 115833, 35215, 85111, 33549, 212485, 79188, 189159, 70330,
    29082, 45743, 25408, 100238, 59508, 32304, 153970, 222360, 185654, 189190, 188278, 108737,
    306324, 193428, 70242, 211142, 25479, 454, 20818, 115991, 102345, 116027, 241883, 104500,
    35655, 75850, 157556, 21144, 118207, 59970, 8464, 59191, 35227, 79829, 203356, 48562, 59872,
    110334, 243877, 79664, 185608, 8484, 110300, 47220, 26324, 74821, 25751, 28579, 193258, 60156,
    155082, 212525, 85584, 178952, 74846, 33188, 22148, 54246, 198781, 28733, 70926, 29104, 70612,
    120337, 194204, 59958, 229300, 171883, 75318, 169234, 184510, 40109, 48817, 147046, 183734,
    53985, 289070, 151125, 52395, 213356, 9229, 70670, 1335, 76024, 52511, 75075, 156829, 75163,
    208004, 185747, 77414, 87185, 60809, 1737, 183691, 242000, 61408, 110727, 189720, 34024,
    213671, 80605, 223668, 241934, 120496, 152154, 10622, 180433, 181700, 34193, 219386, 63171,
    163884, 104752, 117207, 2815, 4089, 13353, 22680, 152310, 40859, 239518, 197113, 158418,
    272365, 4411, 146591, 62935, 269327, 21218, 9325, 21113, 30011, 118226, 52747, 82424, 52614,
    116074, 82247, 22203, 280412, 167181, 60762, 138478, 181975, 124208, 284612, 141486, 96343,
    246071, 48114, 26204, 26581, 30086, 151481, 11180, 29572, 10536, 230383, 53603, 180930, 29637,
    172313, 41258, 181926, 11294, 33748, 261593, 54683, 181897, 100863, 206104, 221755, 29367,
    41684, 63791, 2632, 237617, 237651, 117166, 197637, 54006, 78121, 33889, 236092, 47510, 4056,
    62389, 77625, 55395, 12406, 135461, 225039, 158412, 217725, 232164, 279305, 97430, 253383,
    182216, 282779, 129735, 240948, 37658, 40987, 46447, 158439, 311613, 152544, 27943, 22041,
    112529, 37115, 306284, 13615, 4482, 51084, 23668, 5091, 105468, 315259, 5269, 285356, 287334,
    132511, 263941, 322701, 214860, 304567, 309410, 209068, 322855, 169939, 159779, 322866,
    323180, 314361, 256375, 15327, 119942, 7236, 233891, 300926, 155869, 153438, 206880, 315565,
    7694, 7790, 203995, 306643, 134602, 297357, 34843, 171119, 166400, 260920, 322928, 68451,
    294730, 104415, 253634, 282321, 314134, 312712, 127528, 117949, 123385, 221281, 150041,
    281319, 31556, 239132, 99575, 150161, 168584, 123007, 202803, 35006, 287495, 320168, 239260,
    267911]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -4, -3) (1, 0, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [27256, 27267, 79156, 25359, 8162, 32234, 70001, 69983, 33424, 32435, 20366, 145261, 49818,
    39200, 224064, 32351, 39657, 120420, 70277, 219218, 175136, 70543, 39860, 234910, 48073,
    100380, 261084, 1879, 52136, 21339, 145385, 212088, 168774, 145439, 33694, 21194, 102766,
    47665, 102646, 36459, 32762, 102896, 102607, 70783, 102822, 36679, 156458, 173713, 83429,
    3154, 41619, 167285, 39983, 204147, 120406, 47446, 260729, 146918, 206791, 157845, 131457,
    108858, 143161, 41394, 141419, 131705, 240455, 213613, 41463, 63982, 152742, 176092, 105896,
    65058, 65231, 228468, 73418, 125453, 205566, 253005, 323216, 58445, 162307, 241793, 285124,
    259040, 178328]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -8, -5) (1, 0, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [8, 25300, 27267, 27256, 33424, 219218, 8288, 145141, 25359, 223, 20366, 253917, 175136, 185692,
    25539, 109784, 118526, 118538, 32435, 52136, 234910, 48073, 238, 145385, 60127, 240800, 84880,
    21175, 54102, 51913, 70277, 28508, 207908, 36459, 32762, 145271, 245972, 21339, 222672, 39850,
    1325, 52512, 91474, 131102, 41619, 151399, 223403, 204147, 137836, 47446, 131329, 141589,
    143161, 41394, 80970, 199289, 158637, 39013, 13534, 213613, 91716, 279527, 63982, 310161,
    235181, 191693, 318156, 139494, 109419, 205566, 134339, 311175, 261052, 243443, 135729]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -8, -7) (1, 0, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [8, 27267, 59083, 33424, 109784, 145141, 25359, 20366, 8162, 129786, 8288, 145261, 1210, 256037,
    253917, 223, 118526, 175136, 39836, 28379, 51913, 59235, 48444, 48073, 100442, 9822, 131102,
    80461, 32762, 79332, 171947, 54102, 70277, 245972, 21339, 85338, 198716, 145385, 20979,
    240800, 276703, 173713, 10810, 45830, 41619, 3175, 206407, 47446, 104795, 118365, 48966,
    131709, 2819, 4218, 232495, 41440, 179055, 41463, 91716, 152625, 152742, 84212, 188607,
    106225, 323167, 249244, 233249, 134339, 311175, 135737]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -8, -7) (1, 0, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [51566, 32234, 8162, 20221, 70001, 51715, 49818, 33424, 109784, 51913, 20654, 145141, 20366,
    25449, 39200, 8288, 28838, 256037, 145261, 223, 28379, 198533, 70277, 48444, 32351, 70543,
    59235, 60127, 39860, 48073, 216259, 21194, 261084, 21339, 198716, 79332, 102896, 102766,
    110740, 231002, 278004, 104795, 48966, 168837, 9516, 203248, 222672, 70783, 212088, 20979,
    198680, 253535, 156458, 173713, 45830, 167285, 224332, 147517, 191263, 252715, 4218, 232495,
    240455, 182331, 179041, 41463, 111923, 54102, 112690, 65058, 276322, 323167, 142622, 182598,
    73418, 125453, 217387, 187631, 253005, 282346, 122972, 213975, 222910]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -8, -5) (1, 0, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [21, 203125, 207104, 51566, 129786, 109784, 8162, 184055, 223, 8288, 79181, 33424, 115833,
    25408, 203187, 28379, 234885, 212485, 39200, 76693, 51913, 85111, 20401, 28466, 20654, 49485,
    145141, 29082, 59508, 8484, 100238, 32304, 256037, 145261, 20818, 39404, 129305, 249774,
    76666, 454, 102345, 193428, 70242, 59191, 48444, 70359, 216259, 168808, 25479, 8464, 79829,
    306324, 59872, 35227, 157556, 212088, 52871, 131102, 79357, 69984, 79664, 198716, 70670,
    207722, 82424, 120072, 48572, 212525, 156829, 49839, 181723, 188970, 94373, 59958, 110300,
    168837, 70757, 26324, 45961, 52747, 116074, 28579, 48073, 9822, 59235, 245972, 9324, 21241,
    22148, 1132, 28733, 52511, 85584, 29104, 70612, 74846, 216297, 198896, 171883, 63040, 169234,
    189316, 223668, 2819, 213356, 79332, 102728, 48060, 59699, 20979, 1335, 38871, 253535, 194204,
    61155, 75163, 60762, 35682, 218664, 3175, 1737, 181938, 242000, 216880, 48114, 165516, 75350,
    271445, 86237, 48817, 100867, 34193, 104752, 194259, 53999, 2815, 158615, 4089, 22680, 152310,
    279461, 135461, 239518, 72930, 253383, 236613, 12488, 111187, 4411, 182331, 179041, 46447,
    54102, 142565, 54204, 112690, 33188, 9516, 208103, 54246, 198781, 60127, 118226, 74821, 70926,
    198680, 75075, 145619, 175222, 185747, 100744, 191198, 207830, 246071, 184510, 61408, 48624,
    151481, 23086, 129409, 173963, 10536, 23139, 224332, 231002, 21921, 180930, 29631, 180433,
    181926, 77547, 101713, 181700, 278004, 191263, 206104, 111496, 158062, 112285, 252715, 63791,
    63171, 158336, 249885, 12236, 207141, 118365, 48966, 208192, 4056, 77625, 145025, 158412,
    4218, 232495, 37631, 81056, 41444, 272365, 132084, 282779, 37658, 86618, 41463, 311613,
    152544, 34369, 111923, 12691, 33963, 37115, 306284, 13615, 147372, 207203, 136275, 224979,
    146607, 51084, 23668, 175767, 232590, 5091, 269327, 41143, 155385, 152742, 200305, 273543,
    232791, 109161, 304567, 256456, 106096, 14853, 200454, 209109, 323167, 182598, 73418, 125453,
    323180, 286869, 114082, 258295, 161455, 323246, 322652, 315030, 258371, 89781, 316658, 114531,
    187631, 206880, 315565, 253005, 68132, 7790, 179856, 306643, 247362, 297357, 48255, 34847,
    260920, 135737, 251345, 294543, 270672, 68849, 127404, 314134, 282346, 127528, 299600, 123007,
    287495, 99739, 320168]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -4, -3) (1, 0, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [32234, 69929, 51715, 70001, 25449, 184430, 49818, 118150, 35548, 141159, 20338, 219205, 79188,
    38849, 296834, 50777, 261084, 70330, 33549, 9009, 241883, 110334, 94183, 70543, 153970, 32351,
    203248, 171947, 131108, 94479, 178952, 110736, 213671, 80605, 193328, 100427, 28876, 95509,
    87185, 141486, 34024, 11180, 241934, 122444, 152154, 41684, 12220, 112323, 259085, 40859,
    12465, 4380, 129735, 139050, 232800, 209068, 322855, 276322, 142622, 172841, 217387, 263144,
    288335, 114577, 134569, 90071]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -8, -5) (1, 0, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [8, 141181, 143019, 115821, 141159, 35548, 118150, 20366, 253917, 20338, 79188, 118207, 118526,
    110334, 70330, 153970, 52731, 241883, 120337, 33549, 77363, 47220, 178952, 77414, 87185,
    47446, 80605, 75893, 32762, 151125, 85338, 102822, 171947, 240800, 80461, 173713, 280412,
    141486, 86132, 206407, 34024, 23521, 55990, 246256, 12406, 217725, 182312, 129735, 139050,
    91716, 209068, 169939, 249244, 288335, 300926, 189089]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -8, -7) (1, 0, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [8093]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -8, -7) (1, 0, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [20091, 69894, 32226, 69929, 27310, 45722, 1083, 184430, 219205, 20298, 74727, 79188, 50777,
    131108, 131075, 261084, 48326, 38849, 25449, 49492, 203248, 107524, 49818, 192673, 183656,
    45743, 223961, 32351, 94479, 9009, 110736, 169137, 47131, 20802, 47406, 92460, 28876, 72611,
    228387, 193328, 103366, 229621, 280260, 96906, 109661, 282903, 276322, 233011, 203721, 142622,
    172841, 44246, 134569, 218032]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -8, -5) (1, 0, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [203125, 207104, 75782, 51566, 49818, 32226, 212487, 184430, 48326, 8162, 38849, 8288, 79188,
    70034, 70001, 223, 184055, 20637, 35548, 28379, 20401, 234885, 47131, 39200, 33548, 51913,
    70330, 20654, 79829, 219205, 116010, 123600, 29082, 237455, 20497, 8464, 8484, 80391, 229173,
    102345, 144162, 20828, 100238, 32304, 275741, 143460, 45743, 35227, 145261, 85322, 9516,
    157556, 39860, 80473, 296844, 121643, 25479, 193430, 212088, 207722, 1083, 214113, 25650,
    95831, 306324, 256037, 203248, 116074, 100315, 131055, 52572, 216259, 20802, 70543, 48444,
    32351, 110300, 168837, 47406, 48060, 60127, 74821, 25751, 181723, 60274, 191068, 261084,
    165438, 21241, 1132, 102599, 28733, 52747, 156819, 9568, 74846, 79664, 59235, 79332, 102896,
    47417, 102728, 198680, 131108, 8956, 1665, 48572, 168774, 9009, 94183, 59958, 216880, 110736,
    4862, 49555, 70783, 118226, 59699, 143752, 52343, 94479, 28876, 253535, 75163, 60762, 218664,
    1737, 92515, 184510, 26204, 165516, 189316, 151481, 260729, 11180, 223668, 228387, 23139,
    224332, 224368, 137851, 54926, 207141, 259608, 279461, 145025, 4411, 182331, 179041, 41463,
    108047, 136275, 169137, 146591, 112690, 145535, 142681, 228228, 61155, 100744, 181975, 191198,
    190563, 120406, 271236, 229269, 129409, 219538, 231002, 10567, 48817, 21921, 152154, 241391,
    10730, 173857, 181700, 191263, 55833, 272396, 163579, 205083, 86407, 86422, 104743, 105027,
    206104, 277308, 199845, 252715, 3699, 104752, 249885, 12220, 86585, 237736, 144658, 30433,
    229007, 193328, 185797, 259085, 40724, 129389, 12394, 4218, 232495, 111692, 138749, 272365,
    37642, 236613, 12465, 4380, 204338, 260533, 12636, 97516, 311613, 152546, 111923, 12691,
    54102, 86774, 207202, 146607, 23668, 96906, 175767, 232590, 5091, 54139, 3023, 41143, 155385,
    196446, 109661, 109138, 274500, 304567, 109664, 106096, 225635, 14861, 250162, 65685, 200582,
    323167, 319847, 142622, 182598, 172841, 73418, 125453, 140623, 140642, 262381, 137681, 113898,
    255090, 277032, 217387, 286869, 233848, 34716, 80128, 161455, 263144, 322652, 114254, 46633,
    245071, 315561, 253005, 255343, 161641, 276219, 264817, 179856, 189624, 48255, 34843, 218032,
    202306, 81711, 282346, 310412]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -4, -1) (1, 0, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [21, 69902, 25259, 79156, 27310, 51715, 45714, 49457, 25449, 188999, 398, 145576, 217459,
    120420, 198533, 70656, 212525, 29104, 606, 75831, 59621, 204115, 169234, 303761, 93275,
    108737, 123141, 70757, 93396, 70926, 128318, 217272, 26248, 152173, 169365, 12107, 242152,
    63791, 278142, 55087, 117353, 167353, 235586, 11548, 27943, 122212, 13663, 55550, 64910,
    292599, 233011, 287641, 203721, 235985, 323180, 67840, 233872, 197520, 140830, 149576, 306643,
    134569, 312799, 227793]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -8, -1) (1, 0, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [21, 25259, 79156, 27310, 33424, 51715, 69929, 20298, 25449, 454, 59191, 107524, 168808, 120420,
    198533, 606, 39404, 26324, 70670, 212525, 29104, 188970, 169234, 69984, 129305, 131073,
    194204, 53999, 40859, 54204, 76666, 108737, 213356, 9229, 9324, 70757, 70926, 45961, 82424,
    52511, 28579, 70612, 175222, 141486, 242000, 75350, 80605, 63791, 63171, 48966, 152310,
    182216, 111187, 37658, 122212, 51084, 214852, 147996, 209068, 322855, 300632, 323180, 89781,
    7790, 306643, 134569, 260920, 293688, 127404, 99739, 320168]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -8, -3) (1, 0, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [20091, 69894, 25259, 27310, 69929, 33424, 129786, 45722, 183656, 49492, 20298, 25449, 398,
    188999, 26324, 20955, 606, 50777, 212525, 131075, 243883, 198896, 69984, 39404, 70359, 217203,
    120072, 218540, 2380, 54204, 76666, 129305, 9324, 70757, 70670, 70926, 45961, 145619, 28579,
    277491, 70612, 194204, 181509, 169234, 29631, 86860, 101713, 116202, 96935, 112117, 53999,
    48966, 111187, 108648, 13663, 55550, 51084, 214852, 233011, 287641, 203721, 235984, 323180,
    229929, 307109, 89781, 7790, 134569, 84667, 287030]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -8, -3) (1, 0, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [21, 69902, 25259, 79156, 27310, 33424, 69929, 45722, 183656, 49492, 20298, 25449, 398, 48003,
    49457, 188999, 36510, 145576, 241884, 198533, 217201, 120072, 131075, 243883, 120420, 39404,
    204115, 169234, 303761, 54204, 93275, 129305, 123141, 9324, 70757, 85387, 151194, 128318,
    32799, 145619, 268309, 75350, 29597, 152173, 242152, 112285, 199625, 278142, 55087, 48966,
    117353, 167353, 111187, 97597, 122212, 108648, 13663, 55550, 233011, 287641, 235984, 185440,
    323261, 140830, 89781, 7790, 84667, 312799, 127404, 227793]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -8, -1) (1, 0, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [21, 79156, 47073, 38696, 203125, 32226, 20206, 51566, 166039, 58976, 32304, 70001, 322, 35523,
    223, 49457, 51820, 51658, 48326, 224062, 75893, 20580, 95480, 20497, 108564, 25557, 8484,
    70088, 28836, 51754, 115892, 51730, 8535, 20401, 107459, 95831, 116010, 49918, 75831, 39303,
    25619, 204558, 49962, 20828, 33497, 28603, 145261, 189198, 100287, 244406, 104462, 145216,
    120315, 48444, 39463, 47193, 25740, 8882, 193430, 28876, 104218, 74820, 96200, 39860, 94479,
    9172, 47348, 143752, 76136, 52489, 59737, 131108, 8952, 48540, 204115, 174733, 77119, 141253,
    9242, 204136, 92419, 121643, 145576, 21307, 279998, 10061, 85353, 21404, 38883, 25969, 245978,
    102599, 142681, 198680, 211201, 102387, 60086, 214156, 1255, 216259, 93059, 59621, 1665,
    143728, 249774, 235551, 9200, 52602, 240807, 939, 59579, 39687, 144443, 39911, 189274, 151846,
    92742, 102779, 11180, 23078, 101755, 203416, 156856, 198887, 173490, 154868, 145723, 151156,
    169221, 92515, 77885, 204705, 157755, 268309, 129703, 259551, 26500, 268742, 26512, 286397,
    259552, 205032, 191068, 110686, 224725, 53488, 116892, 213671, 40134, 228387, 121722, 224332,
    241944, 10567, 10581, 45870, 96235, 62019, 217294, 123970, 54648, 108858, 146288, 211364,
    217545, 97166, 266091, 12105, 32945, 224638, 240163, 54983, 97234, 55087, 144658, 40833,
    147125, 168402, 289070, 37642, 22028, 204338, 47691, 266696, 97516, 41463, 305082, 295246,
    62897, 22864, 22922, 96906, 56035, 241635, 146673, 55671, 112707, 155385, 55693, 55731,
    317844, 143772, 46013, 124189, 39960, 141493, 86146, 34003, 100502, 10998, 151910, 131296,
    234918, 110507, 213480, 53301, 207090, 86207, 211343, 266721, 261076, 71850, 86237, 154732,
    146185, 257619, 166529, 26637, 217272, 157845, 121485, 85931, 55770, 152173, 46118, 2501,
    184573, 91464, 172516, 48874, 242152, 63791, 232159, 2653, 249885, 87247, 33846, 245139,
    80689, 278142, 103286, 138749, 96642, 117353, 61719, 224850, 224893, 301855, 111716, 108002,
    295612, 112429, 244038, 27943, 124988, 223439, 145889, 96838, 253855, 122212, 218572, 22077,
    169137, 146615, 55598, 12906, 3023, 77795, 208431, 87185, 74913, 143057, 21808, 25892, 72565,
    83496, 151982, 146051, 221672, 2149, 53008, 2305, 71395, 260729, 110736, 21908, 198995, 10558,
    41638, 188437, 110982, 40613, 34269, 94697, 163905, 12220, 121750, 3951, 185797, 236150,
    131917, 41760, 194426, 129389, 199117, 131522, 304480, 193843, 2819, 274238, 165879, 21606,
    82036, 12514, 75564, 146437, 253748, 80006, 62723, 311609, 72262, 111916, 219705, 145881,
    138845, 55535, 104256, 174028, 21825, 36209, 122099, 155009, 53910, 40657, 244756, 147573,
    138691, 105239, 63354, 121760, 32977, 237936, 87661, 219850, 105791, 159150, 236646, 293064,
    307719, 323268, 81271, 102468, 129488, 200242, 176092, 14545, 317041, 196446, 237182, 235173,
    322439, 313970, 109661, 105956, 323284, 257087, 78400, 238128, 84160, 103676, 317527, 5664,
    139556, 194078, 5683, 236688, 65270, 191735, 256113, 191756, 32159, 197716, 159647, 310953,
    232988, 286096, 225753, 179521, 266908, 200518, 176446, 153025, 204235, 5788, 189788, 284354,
    323167, 109419, 73418, 251966, 323308, 225874, 176701, 323325, 141950, 268905, 6095, 286143,
    253605, 6153, 94419, 323338, 43007, 231419, 197960, 267216, 250524, 274850, 241080, 250555,
    15936, 264353, 209654, 187097, 198261, 16011, 300880, 250700, 245268, 175052, 246904, 250874,
    313304, 170617, 144875, 275078, 28087, 195295, 293387, 238545]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [293406, 267309, 276967, 251992, 321412, 135610, 294508, 284676, 299894, 252697, 82374, 277051,
    283406, 322714, 218067, 265921, 79770, 233872, 249083, 195545, 292273, 288321, 117758, 260101,
    323348, 137743, 27100, 114254, 44135, 261335, 244220, 311889, 265954, 17053, 39065, 264596,
    89849, 283989, 309170, 57723, 270324, 316658, 244722, 142095, 294544, 187663, 75729, 24663,
    251245, 126993, 210194, 84637, 255401, 130250, 190267, 149576, 134534, 308029, 266502, 306643,
    263387, 188812, 161832, 140993, 44632, 212421, 46711, 258439, 149822, 46782, 323373, 78800,
    315647, 277456, 84667, 44756, 17794, 236778, 210365, 58017, 90278, 142502, 306441, 256822,
    321671, 260992, 251494, 287404, 18414, 289726, 31473, 103941, 185281, 234387, 293806, 58510,
    310535, 309030, 270733, 322614, 265038, 81787, 239142, 251583, 288115, 178379, 252376, 39091,
    19074, 323381, 210779, 213456, 253146, 108704, 115468, 323400, 284219, 218470, 227793, 308477,
    107167, 256268, 35491, 234662, 192507, 19416, 323422, 185490, 19487, 45404, 251703, 82164,
    19688, 298857, 185330, 104078, 19743, 153872, 94339, 228819, 123408, 121394, 271792, 315375,
    48278, 58713, 162949, 323427, 239902, 279102, 45591, 211888, 163119, 20016, 294333, 206972,
    228860, 167986, 256344, 268065]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -2, 1) (1, 0, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [81880, 69902, 49903, 8131, 58957, 20221, 69941, 8146, 25434, 35174, 35165, 47129, 184060,
    198000, 20258, 219205, 100217, 92305, 184430, 277661, 45714, 355, 69983, 70168, 28379, 198533,
    35857, 25449, 70328, 217459, 8346, 8452, 621, 198563, 185043, 8638, 20654, 45749, 81929,
    47136, 153985, 181843, 241846, 294989, 48011, 102588, 231282, 92528, 25887, 168803, 118613,
    236040, 51922, 224064, 79232, 8471, 59687, 241884, 196343, 76003, 151194, 275741, 82817,
    192754, 52375, 27405, 9695, 91319, 21259, 85387, 183665, 107555, 119006, 120295, 82769, 71214,
    101685, 145606, 70926, 203351, 35895, 103077, 52512, 151789, 218254, 173511, 221602, 207177,
    77102, 54367, 166161, 253973, 26649, 190724, 54605, 197222, 96471, 237797, 40325, 13534,
    92782, 63934, 199666, 156528, 111923, 93251, 83304, 219530, 71183, 306279, 101014, 9516,
    93346, 33241, 31806, 207306, 110306, 168774, 116242, 28620, 61165, 83445, 72534, 246046,
    31988, 83478, 223917, 168163, 198051, 242139, 3394, 237521, 109582, 245427, 2512, 240153,
    54871, 83624, 83657, 12090, 212999, 13818, 63170, 104752, 34283, 2669, 30433, 248730, 48158,
    224660, 12271, 82304, 280481, 189058, 208192, 78151, 259608, 77709, 142305, 97444, 102130,
    12456, 179153, 236983, 30556, 111833, 283549, 48190, 27630, 136141, 111948, 169465, 80038,
    61800, 280260, 141666, 116733, 49102, 4513, 55550, 78263, 63968, 29962, 22103, 87389, 139072,
    158842, 4724, 61844, 11639, 87636, 125180, 218776, 194549, 5269, 306711, 276157, 323452,
    42110, 232730, 241699, 219921, 289183, 208974, 98225, 300613, 249544, 319813, 248641, 237212,
    310935, 304966, 209140, 235985, 98809, 225794, 269629, 320528, 274963, 187134, 126099, 160554,
    16023, 195134, 16051, 299404, 198299, 43819, 178120, 270699, 99287, 245325, 282364, 247583,
    196782, 299608, 162646, 135029, 45273, 230195, 121389, 123041, 316798, 311331, 306660, 190445,
    247817, 197910, 180190, 178749, 150544, 295887, 51394, 213336, 247908, 273863, 249143]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -4, 3) (1, 0, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [204282, 8120, 25259, 71, 115849, 47599, 8496, 8643, 35845, 189183, 91121, 20474, 115862, 85131,
    207893, 28446, 25513, 231899, 184919, 75821, 20298, 47958, 109801, 100238, 76693, 76731,
    234910, 1368, 91193, 69929, 123588, 85283, 108887, 79209, 145636, 75046, 22949, 52510, 1896,
    21293, 45978, 116801, 39505, 60940, 3218, 208141, 224283, 86300, 108616, 120556, 199623,
    204845, 224653, 48678, 48966, 261653, 23645, 249867, 251936, 214814, 220154, 140358, 323457,
    279066, 203039]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -8, 7) (1, 0, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [35093, 74534, 8120, 8162, 71, 25513, 231899, 85131, 49818, 120420, 45743, 108737, 205980,
    82754, 91193, 39767, 47599, 76731, 74661, 294339, 165780, 207893, 28447, 222345, 32351,
    104426, 70656, 219303, 168449, 166154, 60940, 208141, 120556, 102896, 75046, 27712, 224264,
    143611, 224283, 77194, 40545, 86300, 231306, 263803, 124397, 48676, 261653, 23645, 231019,
    94723, 163785, 32586, 175952, 322756, 197135, 301256, 164448, 31605, 153888, 174803]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -8, 5) (1, 0, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [204282, 35093, 8162, 8120, 25259, 39200, 47599, 8643, 49818, 35845, 231899, 85129, 45743,
    154516, 120420, 1083, 203204, 33548, 100238, 184919, 845, 165780, 59209, 188999, 104426,
    207893, 28447, 82754, 1896, 271289, 199623, 69929, 76731, 123141, 79332, 166154, 60940, 39985,
    77194, 86300, 191249, 48676, 146554, 174074, 233046, 65754, 227369, 279066, 188218]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -8, 5) (1, 0, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [204282, 8120, 25259, 47599, 49818, 8643, 35845, 59209, 207893, 28447, 70198, 82754, 154516,
    20298, 47958, 100238, 184919, 207919, 174831, 104426, 845, 185631, 165454, 75821, 45743,
    33548, 188999, 76766, 123588, 25761, 74672, 1083, 91193, 124023, 230438, 199623, 185925,
    156467, 69929, 76731, 203332, 79209, 79332, 52343, 1896, 52871, 1368, 39505, 280378, 189731,
    39985, 224283, 26005, 118290, 10166, 191249, 175469, 204845, 158318, 131826, 72780, 48678,
    48966, 261653, 78175, 251936, 219795, 314554, 174074, 222594, 140358, 227369, 307653, 279066,
    188218, 210885]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -8, 7) (1, 0, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [35093, 228158, 20221, 69941, 8162, 49818, 35165, 35174, 203204, 39200, 79188, 47129, 28379,
    219205, 25449, 423, 92313, 20522, 85129, 198479, 32739, 45743, 20654, 74560, 28447, 8358,
    82769, 231897, 224064, 443, 198533, 115931, 217459, 70328, 668, 28569, 165780, 109801, 175136,
    85158, 184919, 168061, 102588, 165438, 36521, 10035, 153985, 76003, 168774, 77141, 10030,
    31958, 118613, 70168, 104426, 52375, 28905, 288241, 120420, 82754, 74661, 9695, 91193, 91508,
    32351, 82817, 157556, 21293, 205980, 621, 70656, 70783, 35895, 26204, 80605, 94559, 166705,
    108737, 102896, 188303, 72610, 120055, 61467, 189316, 151481, 119006, 152154, 40545, 27859,
    122157, 92768, 23622, 63934, 283549, 96748, 219530, 116733, 4513, 63968, 248573, 87389, 93346,
    145535, 35282, 218254, 271202, 206603, 166154, 60849, 107611, 246046, 60940, 50952, 120406,
    129841, 163379, 10496, 155223, 51476, 10536, 26657, 253985, 120029, 271289, 169365, 104752,
    103308, 248722, 48172, 40325, 117383, 248332, 111833, 246148, 112631, 158726, 146554, 121825,
    276788, 108064, 199772, 79752, 97745, 61844, 208103, 46187, 70926, 28620, 75138, 207166,
    240195, 83109, 39983, 77194, 53440, 154698, 300996, 180284, 83624, 63166, 2590, 55044, 193328,
    214458, 48676, 280481, 102441, 111604, 97347, 55382, 35353, 12362, 50243, 97389, 81094,
    130580, 236613, 236983, 30552, 145862, 272379, 48190, 36042, 93251, 71183, 51068, 13647,
    139072, 32586, 306719, 289183, 236474, 321526, 197135, 65231, 205332, 254428, 233046, 235985,
    98809, 182598, 132919, 250236, 236705, 323180, 114013, 217387, 259398, 209951, 314976, 67818,
    322547, 286178, 277139, 44123, 264547, 270242, 262526, 303223, 319923, 201707, 322731, 183044,
    7694, 273073, 260229, 280137, 267543, 190251, 89960, 173557, 74070, 90054, 157326, 260307,
    253051, 267580, 270421, 134753, 289627, 258523, 119581, 301463, 294741, 270562, 323200,
    241793, 128845, 81765, 299608, 212914, 322630, 99658, 45273, 202908, 316798, 243787, 311331,
    90851, 323472, 190423, 197910, 203052, 150544, 174803, 314183, 115624, 289793, 128069, 196309,
    247908]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -4, 1) (1, 0, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [81880, 8, 69902, 25434, 184060, 198000, 181847, 241884, 69983, 355, 25887, 275741, 183665,
    224264, 9325, 22148, 219303, 82304, 199666, 156528, 207740, 158842, 241699, 244631]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -8, 3) (1, 0, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [8, 74551, 71, 20189, 8146, 212485, 82188, 25489, 198000, 184430, 355, 52136, 342, 102646, 530,
    150887, 150969, 35227, 116027, 222693, 207893, 69983, 237455, 370, 204534, 163120, 61966,
    70277, 28500, 115991, 110275, 79332, 94599, 27712, 48521, 145439, 45751, 110300, 96240,
    116774, 82424, 25751, 145954, 48624, 175626, 40859, 146631, 74790, 94508, 9325, 22148, 59699,
    145937, 144309, 223603, 141486, 77997, 75318, 229549, 260777, 2669, 4057, 78180, 5024, 224904,
    4359, 199666, 27626, 199360, 245040, 76328, 207740, 41508, 176232, 274500, 216966, 34765,
    44266, 121101, 179796, 165656, 263638, 222083, 320360, 149651, 317784]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-1, -8, 1) (1, 0, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [74530, 74551, 25259, 69902, 207104, 20189, 212485, 45714, 184430, 93275, 188999, 59235, 20802,
    33548, 374, 245954, 150887, 35861, 342, 48003, 48572, 241884, 185633, 150969, 52269, 51584,
    35227, 275741, 104447, 100238, 8638, 168837, 96240, 82459, 151194, 48521, 231282, 25489,
    59508, 145372, 52343, 25751, 70572, 70497, 181680, 110796, 237455, 79232, 48396, 123141, 9516,
    213356, 79332, 21241, 59699, 21259, 100427, 1569, 128318, 1083, 80992, 5091, 146631, 116774,
    1132, 1286, 33241, 94599, 92489, 253535, 3121, 223603, 198939, 61966, 223668, 229549, 10526,
    237521, 123164, 173857, 171897, 105074, 63766, 86585, 30433, 96555, 78180, 218130, 4359,
    235586, 136141, 199360, 248400, 208351, 147390, 4506, 62924, 55550, 208404, 4644, 55658,
    158842, 200582, 81405, 193587, 185440, 172879, 283210, 46625, 323132, 247394, 223481, 255594,
    44813, 47013]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -8, 1) (1, 0, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [204282, 49438, 69902, 74547, 25259, 58957, 198000, 45714, 184430, 20802, 35227, 530, 33548,
    185043, 245954, 48396, 48011, 28421, 168803, 45749, 188999, 100238, 9832, 237455, 163134,
    39331, 79332, 1408, 32799, 183665, 48572, 241884, 122294, 79232, 9516, 27405, 203351, 82459,
    1083, 175626, 224368, 82304, 101685, 21113, 206340, 145606, 1132, 33241, 21259, 85387, 151194,
    52343, 128318, 61486, 26609, 229549, 260777, 166655, 171897, 104670, 245427, 175320, 74970,
    34275, 96471, 2669, 224660, 62404, 179317, 218130, 167353, 12456, 199666, 155055, 156528,
    136141, 111923, 111948, 249544, 174074, 304966, 200582, 320598, 46625, 201633, 291829, 44266,
    220954, 135029, 178582, 248532, 304215, 309067, 251713]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -8, 3) (1, 0, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [35093, 74547, 69902, 25259, 228158, 207104, 58957, 8162, 49818, 36343, 35172, 28379, 212487,
    219205, 198479, 184430, 35857, 45722, 79188, 38849, 47129, 74560, 39200, 25489, 8281, 100217,
    35227, 20637, 85110, 32749, 20522, 20654, 45743, 188999, 374, 20802, 92313, 70330, 85129,
    33548, 59235, 39331, 165780, 150887, 104426, 104447, 185043, 342, 85160, 100238, 48003,
    184919, 8638, 95159, 60274, 1083, 245954, 70572, 243883, 237455, 48396, 256037, 151194, 52343,
    77141, 296844, 10030, 31958, 217459, 231897, 123141, 102896, 212088, 82459, 48572, 168774,
    241884, 9832, 50846, 231282, 79232, 443, 82754, 9516, 157556, 203248, 39766, 235732, 234885,
    275741, 79332, 70783, 118226, 128318, 32799, 26204, 129157, 229549, 224368, 10730, 191249,
    49069, 248573, 154785, 101685, 21113, 206340, 93346, 145606, 1132, 145535, 1286, 59699, 85387,
    92489, 85372, 9163, 77123, 253535, 59956, 107611, 198939, 61966, 3439, 131411, 189316, 151481,
    223668, 10496, 237521, 181700, 303761, 62404, 35353, 217192, 78180, 40325, 97587, 48190,
    235586, 136141, 211962, 13663, 101014, 146631, 23721, 116774, 21241, 122321, 83109, 246046,
    60940, 184506, 300996, 180284, 190724, 173857, 171897, 206104, 277308, 12090, 199845, 199623,
    104752, 158304, 237643, 86585, 102441, 259085, 214372, 40724, 259608, 111692, 218130, 167353,
    152427, 168520, 105318, 263221, 164009, 259690, 11548, 111923, 203449, 13570, 154419, 147390,
    121825, 4506, 4513, 108064, 55550, 232590, 5091, 87389, 87401, 83895, 112690, 158842, 32586,
    235142, 236474, 321526, 292599, 200582, 185440, 182598, 132919, 132951, 125453, 172879, 66004,
    186619, 217387, 67822, 57157, 320598, 114163, 46625, 121080, 279854, 270242, 201701, 177513,
    188745, 290472, 323502, 89960, 247394, 223481, 210255, 255594, 115007, 294741, 312799, 227369,
    45273, 310412, 310642, 248532, 296468, 304215, 309067, 197910, 307450, 289793, 267948, 273470,
    150597, 196309, 45569, 247908, 319984, 45647]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -4, 1) (1, 0, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [81882, 204282, 70034, 198000, 25761, 168648, 35165, 20221, 69941, 224064, 25449, 70168, 175136,
    168803, 621, 153985, 93324, 76003, 1896, 91193, 72534, 198533, 82769, 1408, 70656, 203351,
    21259, 29474, 116301, 34275, 175510, 124757, 199666, 298636, 249544]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -8, 3) (1, 0, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [81882, 204282, 74530, 70034, 20189, 25449, 175136, 153985, 76003, 91193, 70497, 60762, 20221,
    69941, 29082, 198533, 168837, 47406, 70656, 52717, 21259, 156819, 74846, 152154, 80992,
    147109, 260533, 158726, 235985, 282346]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -8, 1) (1, 0, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [81882, 70034, 20189, 25761, 49492, 69941, 184055, 398, 79618, 294340, 120072, 273885, 145448,
    80550, 168837, 70656, 207722, 52759, 91193, 74846, 70497, 288963, 158726, 20298, 29082, 96240,
    47406, 21259, 52747, 156819, 39729, 100744, 60762, 206603, 21921, 23530, 175510, 80992,
    124757, 179310, 199666, 12691, 23668, 55658, 282346, 127832, 107407]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -8, 1) (1, 0, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [81882, 204282, 70034, 25761, 49492, 150838, 45710, 20220, 69941, 76782, 168803, 8471, 621,
    175136, 153985, 76003, 1896, 20298, 168837, 47406, 21259, 168067, 52871, 85560, 94183, 39727,
    74846, 96025, 29474, 116301, 144513, 175510, 124757, 199666, 298636, 146503, 64782, 249544,
    176450, 282346]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -8, 3) (1, 0, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [81882, 35093, 204282, 69902, 25259, 58957, 20220, 207104, 69941, 69929, 25434, 39200, 198000,
    70071, 25761, 35845, 219205, 35172, 47129, 49818, 8643, 35165, 92313, 100217, 59209, 198563,
    621, 100238, 185043, 82754, 82217, 168648, 93324, 184430, 245954, 153985, 104426, 47599,
    48003, 184919, 45722, 20654, 780, 845, 1083, 168803, 39727, 35857, 141208, 79232, 33548,
    45743, 224064, 8471, 188999, 52375, 59687, 76003, 241884, 71214, 1132, 70783, 91319, 85391,
    203367, 151194, 1896, 183673, 76766, 52871, 59956, 173511, 221602, 72534, 198939, 116301,
    191249, 41304, 199623, 237643, 237736, 156467, 108887, 123141, 9516, 101685, 79332, 1408,
    145606, 59699, 21259, 92489, 103077, 52343, 9009, 143611, 138380, 21704, 280378, 246046,
    94652, 237521, 253985, 190724, 224368, 173857, 268086, 240153, 54871, 206104, 82031, 63170,
    104752, 158318, 34275, 104768, 185925, 237797, 30433, 124346, 280481, 189058, 48966, 40724,
    124757, 78151, 62404, 117407, 152451, 83262, 199666, 298636, 232286, 136141, 111923, 111948,
    211929, 146554, 219795, 314554, 235142, 78358, 208974, 98225, 249544, 319813, 174074, 304966,
    14989, 106333, 233046, 79497, 222594, 65754, 227369, 178524, 178582, 227899, 247817]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-3, -4, 3) (1, 0, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [8120, 184060, 70328, 75821, 234885, 20258, 207919, 45749, 92528, 82769, 174831, 32799, 165782,
    185631, 311441, 207177, 272305, 47136, 8452, 79209, 59640, 189731, 119006, 26657, 10166,
    103260, 2669, 77709, 156528, 83304, 218776, 219921, 14675, 282364, 135029, 123041, 101571]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -8, 7) (1, 0, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [8162, 184060, 70328, 198533, 74547, 85129, 207919, 25449, 35227, 20258, 45749, 165780, 77141,
    231897, 82769, 234885, 8452, 32799, 181509, 189731, 245427, 86300, 2669, 77709, 246148,
    156528, 146503, 83304, 218776, 135029, 45273, 101571]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-5, -8, 5) (1, 0, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [8162, 20320, 74547, 70328, 85129, 35227, 25489, 207919, 20258, 59235, 211193, 104447, 165780,
    77141, 74846, 231897, 256037, 144182, 76782, 45961, 77123, 181509, 145971, 244006, 103260,
    146503, 222886, 45273, 310642]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -8, 5) (1, 0, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R04.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [74547, 82183, 20320, 184060, 47974, 75821, 234885, 20258, 51708, 45749, 211193, 70352, 74846,
    207919, 82769, 256037, 174831, 144182, 165782, 185631, 311441, 272305, 185615, 116237, 93375,
    59640, 32799, 77123, 181509, 207177, 145971, 53821, 244006, 103260, 2669, 156528, 146503,
    218776, 14675, 212859, 222886, 58536, 135029]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (2, 1, 4) (-7, -8, 7) (1, 0, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R04.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-8,5) (1,0,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-8,7) (1,0,1) R04.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-8,1) (1,0,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-8,3) (1,0,1) R04.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-8,1) (1,0,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-8,3) (1,0,1) R04.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-4,1) (1,0,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-8,5) (1,0,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-8,7) (1,0,1) R04.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-4,3) (1,0,1) R04.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-8,-3) (1,0,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-8,-1) (1,0,1) R04.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (2,1,4) (7,-8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-8,-7) (1,0,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (2,1,4) (5,-8,-5) (1,0,1) R04.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-8,-7) (1,0,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-8,-5) (1,0,1) R04.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-4,-3) (1,0,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (2,1,4) (3,-8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-8,-3) (1,0,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-8,-1) (1,0,1) R04.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-4,-1) (1,0,1) R04.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (2,1,4) (1,-2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-8,-3) (1,0,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-8,-1) (1,0,1) R04.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-8,-7) (1,0,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-8,-5) (1,0,1) R04.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-8,-5) (1,0,1) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-8,-7) (1,0,1) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-8,-7) (1,0,1) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-8,-5) (1,0,1) R04.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-4,-3) (1,0,1) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-8,-1) (1,0,1) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-8,-3) (1,0,1) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-8,-3) (1,0,1) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-8,-1) (1,0,1) R04.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-4,-1) (1,0,1) R04.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-2,-1) (1,0,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-8,7) (1,0,1) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-8,5) (1,0,1) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-8,5) (1,0,1) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-8,7) (1,0,1) R04.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-4,3) (1,0,1) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-8,3) (1,0,1) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-8,1) (1,0,1) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-8,1) (1,0,1) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-8,3) (1,0,1) R04.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-4,1) (1,0,1) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-8,3) (1,0,1) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-8,1) (1,0,1) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-8,1) (1,0,1) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-8,3) (1,0,1) R04.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-4,1) (1,0,1) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-8,7) (1,0,1) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (2,1,4) (-5,-8,5) (1,0,1) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-8,5) (1,0,1) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (2,1,4) (-7,-8,7) (1,0,1) R04.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R04.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (2,1,4) (-3,-4,3) (1,0,1) R04.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (2,1,4) (-1,-2,1) (1,0,1) R04.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (2,1,4) (0,-1,0) (1,0,1) R04.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (2,1,4) (0,-1,0) (1,0,1) R04.union 0 :=
  done0

end Sun273568.Quad.Geo3.R04.NegY
