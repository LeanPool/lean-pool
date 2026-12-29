/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool5
public import LeanPool.SunFourSquareCubic.A273568QuadGeo5R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo5R01Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo5.R01.PosX
/-- Packed bitset 0 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask0 : Nat := sunMask% [
  "4f547c2ef03f2f3636g30/4a11b4081f3408f03c089fb4fcdf74f9f1756f7e768cf23ffffffff89034285f",
  "f50f18f40004f4ffffff1115f7ffffff6001f61131f5ffffff1001f4f213f4800ff4ffffff008af4fcc4fc",
  "f337f72f2af64ff2ff7ff7f7f0f0f42f4ff5ffffff10ff2506002f4d4566ffffff6000f688b8acffffff55",
  "64f4421f2622ff2600f22422aa36fcf4e4f511773ffbf7f7ff3f1f1f77ff8224a05ff54f49a4g12/2ba236",
  "ffffffeaabfefa6226g12/6e7766aa2f26aafaaffbea66fee666fb33772f2a2e2ff23f3f3f3fffffff2a6f",
  "f72f2b263006642632af614226fffffff002f42222ffffffff30026dff9324e88fac20f62ca08b24f4c664",
  "ff1775af2a2626f2bffffffffb9bfd226ff7af8aae080c24ffffff090f26ffffff6810f52831a4ffffff18",
  "08645f55f5ffffff88f0240a8824fffffff9f97f6f6f664cf23f7f7777fab227286ff56fef66g120/010f7",
  "4860f3f818f76ffffffe2fff6112f34ffffff104f7442ff34232f3600ff34009f36f4ef74f13f752f6f364",
  "4ff7f5f1ff7f98f76ffffff8fff3493153f06202ff3002fffffff6200f606a826ffffff1a0066621166120",
  "f2603f0262faa26fec466f39177affa265ff77f1f1537f39137f35ff72f6a2656f46456ff6ffffeeefffff",
  "f76fff6dcfeefffffff5ffc64f7ff6476ff66dcf464fffffffcfceff5f5757ffe6654f6fffffdffffffff7",
  "4fff5fffd752004240604ff03046fffffff6021f462a236ffffff100f64f23934ffffff00f124008834f4c",
  "474f11f752f6b2604f23f1f1137f888acg252/abeffe67ff6ff3af26ffffff63fff6632f26ffffffffefee",
  "7fff26ab2f2667ff66fffffff7ef66ffbfffafaffe27ff3f3f3f37ffbf37236fffffffff464c6506142f01",
  "f026ffffff6020ff042024ffffff5020f64f9525001f24ffffff008825f4d664f111752f2a27ffffff1ff1",
  "37ffffff204ff58f88ac608c6446006fc10066ffffff6004f45931f5ffffff5f00f4461166500f6441f064",
  "f4cc64fccf64f13175ef2a665ff37f5f1977f4c664f37ff75f197584152c86013f818026g12/80a024ffff",
  "ff90f064f3333f880f24ffffffc08824f6f666f77777ffffff84f63f9f9ff7f6fe66a24ff5cf4d74cf4664",
  "cedceg31/d44c65e67766cccffcccf464dfce66f4c4e4f5f5f5ef6e66c4f67fdf5577f4d464f44ff5fffff",
  "f11f4254eff6f01f227ffffff68f0f510f027ffffff18f86742ff2500ff2554f46500f965f4f665f3f17f2",
  "ffe27ffffff1ff537f8ff2522fff79ff86711153f06106f01102g13/00202fffffff11317f4f512fffffff",
  "08f02f00c82ff4c46ff77f7faf2aaff4f23f5f757ffffffff24fff0f0f2g145/e40ff5f223a7fffffff465",
  "65c2112d800fa580f12580f92df6e767ffffffaffb2784f33f9f1f37f0812fa84ff58f09254444ff0f402f",
  "0540b6ffffff6445fc056026ffffff164264ff5924046fa48ef8ac0cd824fcc464ffffff2f6a2644f67fff",
  "7137fcc8ec644ffddfd9bf888dac06006f33262fffffff6000f401ff34ffffffb2326642f164004f2444ff",
  "6444cc65f5df7ff1f177af2f2e0cf33f3f1177f2922c7ffff5ff4824"]

/-- Packed bitset 1 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask1 : Nat := sunMask% [
  "4f54740ef03f2f3236g30/4a1134081f3408f034089f34fcdf74f9f1756f7e760cf23ffffffff89034285f",
  "f50f18f40004f4ffffff1111f7ffffff6001f41131f5ffffff1001f4f211f4000ff4ffffff0088f4f4c4f4",
  "f333f72f2af60ff2ff7ff7f7f0f0f42f4ff5ffffff10ff2506002f454566ffffff6000f488b8acffffff55",
  "44f4421f2422ff2600f02422aa36f4f464f111773ffbf7f7ff3f1f1f37ff8024205ff50f0924g12/2b2236",
  "ffffffeaabfefa2226g12/6e77662a2f26aafaaffbaa26fee666fb33772f2a262ff23f3f3f3fffffff2a6f",
  "f72f2b2630062426122f210226fffffff002f42022ffffffff300265ff1324a88fac20f224208b24f4c664",
  "ff13752f2a2624f23ffffffff99bfd226ff7af8aae080424ffffff090f26ffffff6810f5083124ffffff18",
  "00645f5575ffffff08f024088824fffffff9f17f6f6f660cf23f7f7777fab227284ff56f6f66g120/010f3",
  "4060f3f010f36ffffff62fff6112f34ffffff100f7442ff34232f3600ff34009f34f4cf74f11f752f2f364",
  "4ff7f1f1ff7f18f36ffffff0fff3413153f06002ff3002fffffff6200f6022026ffffff120066421126120",
  "f2603f0262faa26f6c466f311772ffa2657f77f1f1137f39137f35ff72f2a2654f46456ff6ffffeeefffff",
  "f76fff6dcfcefffffff5ff464f7ff6476ff6654f464fffffffcfceff5f5757ffe6654f6ffdffdffffffff7",
  "4fff5fffd750004240600ff01002fffffff6001f4222236ffffff100f64f21134ffffff00f124008834f4c",
  "474f11f752f2b2604f23f1f1137f888acg252/abaffe67ff6ff32f26ffffff63fff6232f26ffffffffefee",
  "7fff26232f2667ff66fffffff7ef66fbbfffafaffe27ff3f3f3f37ffbf37236fffffffff44446506102f01",
  "f026ffffff6000ff002024ffffff1000f44f1125001f24ffffff008825f4d464f111752f2a27ffffff1ff1",
  "37ffffff204ff58f88ac40046446006f410066ffffff6000f45131f5ffffff5f00f4421164500f6441f064",
  "f4cc64f4cf64f111756f2a665ff37f5f1177f4c464737ff75f197580152486013f810026g12/802024ffff",
  "ff90f064f33337800f24ffffff808824f6f666f77777ffffff84f23f9f1ff7f6f666a04ff5cf4d74cf4464",
  "cedceg31/d44465e67766cccffcc4f464dfcc66f4c464f5f5f5ef6e66c4f67fdf5577f4d464f44ff5fffff",
  "f11f42546ff6f01f027ffffff60f0f510f025ffffff10f06542ff2500ff2554f46500f925f4f465f1f17f2",
  "ffa27ffffff1ff137f0ff2522fff71ff82711153f06102f01102g13/00202fffffff11117f4f112fffffff",
  "00f02f00882ff4c46ff77f7f2f2a2ff4f23f5f557ffffffff04fff0f0f2g145/e00ff5f22327fffffff445",
  "65c21125800f2580f12580f925f6e767ffffffaffb2784f33f9f1f37f0812fa04ff58f09250444ff0f402f",
  "054036ffffff6441f4056024ffffff144064ff5124044f248cf8ac04d824f4c464ffffff2f6a2644f67fff",
  "5137fcc8ac244ff59fd9bf888dac06002f33222fffffff6000f401ff34ffffff32326642f124000f2444ff",
  "6444cc65f5df7ff1f1772f2f2604f33f1f1137f090247ffff5ff0824"]

/-- Packed bitset 2 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask2 : Nat := sunMask% [
  "g68/bffffdfffffdfbfffffffffdfbfffffffffdg17/dg24/eg16/dg30/ecg10/eg18/effefcg141/2g12/",
  "eg49/effffbfff3g23/eeffff2fffff75ffff7fffff6dcg10/6eeff77g10/75ffffffdffffeg30/eeg20/e",
  "effffefcg364/7fdfffffeg15/7g19/afffffffff6g13/afffffcfffff9fffffag11/dg20/7fffff7g35/7",
  "g12/6g19/effffffff7ffffffefeg27/5fdff7ffefff7g29/5fffff6fdffffffff7ffffffdfcfff5feffff",
  "dfff7ffffffefefffffdfffdfcg267/7g11/7fffff7g28/6g12/7g12/eg21/efeg21/3g12/7efff3fbffff",
  "fffff7fffff6fbffff7g10/bfaffff7ffffffbfff3feg12/bffffffffefefffbfafffffffff7fffffffcg1",
  "1/efff7fbg27/6fffffffcfffffcfffffbfffffag11/9g147/eg36/4g29/5g12/efffeefffffffdfff4g14",
  "5/effbg17/bg44/eg10/aefffefag22/eg192/dg14/bg11/bfdfffffffffbfdfffbfffff77ffff6feeff37",
  "g11/7ffff37g10/b6fafffffbffffffffeg13/eeg14/eeg11/efag134/"]

/-- Packed bitset 3 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask3 : Nat := sunMask% [
  "g91/dg11/dg17/dg41/dg64/eg143/3g71/7g29/3fffff7dg10/6g17/77g23/eg58/eg491/7g77/7g36/5f",
  "fff7g36/5fffffeg17/dfffff7g10/7g300/7g47/7g58/3g12/7ffff3g17/eg17/bffffff7g10/7g318/5g",
  "29/7g29/5g148/bg17/bg60/eg256/bfffffbfffff77g28/b7g11/6g16/eg42/eg136/"]

/-- Packed bitset 4 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask4 : Nat := sunMask% [
  "g68/bg77/eg47/eeg29/eg214/bg53/eg11/eeg58/eeg28/eg372/eg35/eg23/eg17/eg155/dfffffeg41/",
  "dg17/cfffffeg17/efffffdfffffcg400/efffffbg17/bg17/ag11/bfffffeg23/efffffag17/eg11/eg41",
  "/efffffeg264/dg149/eg76/eeg28/eg192/dg58/eeg35/eg28/eeg29/eg134/"]

/-- Packed bitset 5 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask5 : Nat := sunMask% [
  "g195/cg32/eg143/2g71/7g29/3fffff7g11/eg14/eg59/eg26/eg611/7g53/7ffffffffefffffefffffff",
  "f7g20/eg386/3g17/bg17/eg35/7g23/eg350/dg152/bg17/bg56/eg221/dg26/bg17/bg50/eg14/eg14/e",
  "g29/eg134/"]

/-- Packed bitset 6 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask6 : Nat := sunMask% [
  "g68/bg10/dg23/dg17/dg41/dg30/eg245/bg53/eg40/eg30/eg29/eg604/dg41/5fffffeg23/7g17/eg41",
  "3/7g29/7g12/effff7g12/eg29/eg286/4g29/7g29/5g222/affffeg276/eg22/7g11/eg30/eg28/eg136/"]

/-- Packed bitset 7 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask7 : Nat := sunMask% [
  "fffffffff5ffff7f7g33/1fffff3f7fffffffff9fffffdfffffff7g10/bg22/39g19/7ffffffffeff7g15/",
  "7f7fff3ffffeff7fffffffffag23/bfffff7f7fff6f7ffeg14/dff007fff4f76ffffffff00f7ffbg12/4f5",
  "ff7ffffffffefffe3eg14/1ff7g16/77ff8efeffffffff6bg16/afbfffffffffabffffffbg21/bffffffea",
  "fffeaefffefefffbffffffbag11/bg15/bbbg15/effeffffffff66f6ffbg12/26fffbbffffaffffff66fff",
  "ef66ffffffff3f77fffafefffag22/aaaffffdfdffffffff6f66g27/d75ff55g11/ceefffc66g27/77ffff",
  "7f7ffeg134/dg11/6g11/6g17/eg11/7fffffeg11/cfffff5fffffeg11/7fffff6g20/327fff3f3fffffff",
  "ff32feffbfbg10/27eff33ffff7f7effffffffba7efffffeffbffffffafefffffffff7bg15/7a3g124/dfd",
  "fffcffff4f6fffffffff2ff6ffbfbg11/6fff39g11/df6ff8877ffffffff1f7dfffbbffffafffff937fffc",
  "fcg375/dfdfff46ffffff6ffffffffafffffbfbg10/2f6ff95ffffbf6fffffffff8877ffdffdff9f75g15/",
  "1b7ffffffffcfffffafaffffdfdff45efff4fe7ffffffff45f7g15/5f5ff55g11/7e7ffcde7ffcfefff7ff",
  "dffffeg10/dffffc7f5g26/bf37g14/bfbg10/666ff33ffffafeeffffffffaf66ffffffff7ff7fffffffff",
  "eg22/7f7ffffffdffdcg35/cfdffffffffeffcfffdffffcefeffdffcfffffdfffefefffffffffdffffddfd",
  "g22/6fffffeg17/bg11/6g11/efffff7g11/efffff7fffffag11/3g17/6g10/e7fff7f7g29/7fff5g12/e7",
  "fffcg11/7f7g10/eg16/dfffff6f7g147/3g18/7f7fff1g11/5f7fff9g17/bg13/7ff95ffffdg12/dffff6",
  "66fff4ff6g27/eefffddffff6ff6fffcfffffe66ffcfeg22/577ffccfcffcg12/dffff007fff2f3fffffff",
  "ff00f7ffffbg10/267fff7ffffefe5ffffeg17/77g15/17fffd6g10/e8ef"]

/-- Packed bitset 8 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask8 : Nat := sunMask% [
  "g14/7g35/3g17/bg24/bg52/eg78/effffeg17/66ffff4g11/66g22/7g29/dg24/eg10/6g29/bg53/bg35/",
  "bg17/eg11/76ffffbg12/3fffffbg28/bffffffag28/ag372/2g17/7g17/2g23/ag17/ag155/dfffffcg41",
  "/9g17/8g17/bfffffafffff9fffffcg400/afffffbg17/9g17/8fffffdfffff9g29/cfffffag11/7fffff4",
  "g11/4g41/cfffffcg174/dg89/dfffffdg143/eg83/eg22/eg168/7fffff5g17/dg40/dg12/dffff67ffff",
  "5g30/effffdg23/cg24/dfffffcg22/66g16/66g17/2fffff7g47/bfffff6g10/efff"]

/-- Packed bitset 9 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask9 : Nat := sunMask% [
  "fffffffff7ffff7f7g33/3fffff3f7fffffffffbg13/7g10/bg43/7g11/7g29/7g41/7g26/00ffff4f7fff",
  "ffffff00ffffbg12/4g17/e7g15/1g19/7fff8eg10/6bg16/afbfffffffffabg36/efffefffffffefffbff",
  "ffffbeg27/bbbg15/effeffffffffe6feffbg12/26fffffffffaffffffeefffef66ffffffffbffffffffeg",
  "26/aaaffffdfdffffffffef77g27/d75ff5dg13/efffcfeg28/7fffffffffeg134/dg11/7g11/eg17/eg11",
  "/7fffffeg11/cfffffdg17/7fffffeg20/32ffff3f7fffffffff36feffbg12/2feff33ffff7f7effffffff",
  "ba7efffffeffbg35/7ag127/dg10/7g12/7ffffbg11/7ffffbg17/bf7g10/7dfffbbg11/77fffffdg377/d",
  "ffff7ffffff7g16/bg12/7ffdg17/df7fffdffdffff77g16/b7g16/bffffdffff65efff4fefffffffff45g",
  "17/5f7ff55g11/7e7ffcde7g16/eg10/dffffc7g28/bf37g14/bfbg10/e77ffb3ffffffefffffffffafeg1",
  "2/7fffffffffeg34/dcg35/cfdg11/efffffffffeffffdffeg11/efffffffffdffffddfdg22/efffffeg17",
  "/bg11/7g11/efffff7g17/7fffffag11/bg17/eg11/7g35/7g17/7g17/7g183/7g18/7f7fff5g11/5f7fff",
  "dg31/7ffffffffdg12/dffff6eefff4ff6g27/eefffffffffeffefffcfffffe66ffffeg22/dffffccfcg15",
  "/dffff00ffff2g11/00g17/2f7ffffffffeff7g23/7g15/1ffffd6g10/e8ff"]

/-- Packed bitset 10 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask10 : Nat := sunMask% [
  "g14/7g35/7fffff7g60/bg53/bffffeg53/eg17/64ffff4g11/44g17/6ffff7g29/5g35/6g17/eg11/ebg4",
  "0/ebg47/bg508/76g17/2ffff73g17/ag29/7g149/eg16/6g23/7bg17/ag17/bg460/dfffffdg35/dg12/d",
  "ffff75ffff4g11/47g23/5g16/cdg179/cg35/eg22/ceffffdg12/eg11/dfffffdg143/eg83/eg191/7fff",
  "ff1g17/9g17/bg17/5ffffdg12/dffff67ffff4g30/eg28/cg24/dfffffcg17/dffffecffffeg11/ccg17/",
  "ag10/eg42/9fffffeg10/e8ff"]

/-- Packed bitset 11 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask11 : Nat := sunMask% [
  "g14/7g35/1g17/9fffffdg18/bg22/3g29/eg83/eg17/aaffffcg11/aeffffbg12/eg17/eg16/9g23/8eg1",
  "0/eg17/eg11/ag41/eaffffefffffbffffffbg28/bg17/eg11/76ffffbg12/2g34/bffffffag28/ag371/7",
  "2g16/37ffffbg12/2ffff3g17/bag239/bg17/bfffffbg395/6g16/eg23/d7g16/cfffffdg53/67ffff4g3",
  "5/57g16/cg11/7g167/deg35/eg22/deg34/dg185/dg12/eg29/eg191/7fffff7g11/7g40/dg143/22ffff",
  "6g11/26g17/2fffff7g47/3fffff6g14/"]

/-- Packed bitset 12 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask12 : Nat := sunMask% [
  "6ff6ff2fffff2f7g33/6f77ffff7fffffffff3fbg15/7ffeffeffeg11/6ff2fffffaffag26/efefffbg13/",
  "ebfffffbffffeg17/eeffffffffbffbffeg14/effefefffffffff7fffff6f66ff6f6fffffffff6f66g14/7",
  "f66ff6f7g24/cffffffff7g13/7ffffff6ffef7fffef6g15/2g11/eg23/efffffff3g27/3ffeffafffff3f",
  "7g11/7fff3f3fff7ff6ffffffffefeg11/66g16/7g11/eg11/eg18/eg26/efeeg362/bff7g22/26ffffbff",
  "fffffff3f62ff6f33ffffefffffffffbfaaffffeg12/ag10/37g10/7fff2ffag122/3fffff3faeg16/abg1",
  "4/bf6fffff3bg14/3ffafffffeffffffff7ffbg11/bfffffeg374/6fffffbfbfff2g11/6f6fffbfbffffff",
  "fff7f6fffefbg15/bfag15/3g11/7g11/2f6fffbfafffffffffefffffff6fffffffffef6fffffbg11/eg23",
  "/efffffeg23/bg11/7fff7ffffffff7g41/2fffff3g17/afffffeg50/effdg34/efffeg19/efffffeg24/d",
  "fffffdg134/bfffffbfbaffbg17/bg11/bffbg20/bffbg17/bg28/ag149/bg24/dffff3fffffffffbff9g1",
  "7/bffbffbffbf3ffffff5ffbf7fffbf39ffeff4ffef65ffff6fffffffff7ff7g16/eeffff7g23/ecg11/eg",
  "10/7dfffffcff6g11/afffffefeeffbg11/efeeffbg11/bffaffefffffffeg27/bfffffaffbffbfbbfffff",
  "eg10/efff"]

/-- Packed bitset 13 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask13 : Nat := sunMask% [
  "fff7g101/6g11/eg77/eg44/7g11/6g14/7g20/6g26/cffffffff7g23/eg23/2g35/eg35/7g29/7fffff7f",
  "f7ffffffffeg14/6g59/eg29/eg365/7g23/6g17/6fffff7g17/eg17/eg11/7g17/eg122/7fffff7ffeg59",
  "/efffffeffffffff7g401/bfffff3g35/eg35/7g11/7g11/6g350/dg146/bffeffbg278/dg17/dg26/bfff",
  "fffff5ffffffffbffffffff7ffeg20/7g17/eg29/eg29/eff7g131/"]

/-- Packed bitset 14 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask14 : Nat := sunMask% [
  "g117/bg47/bfffffbg23/eg11/bg17/eg41/6g17/eg29/cg131/eg539/6g17/afffff3g17/ag17/ag11/7g",
  "149/eg17/bg23/bg17/afffffeg11/bg11/bg749/dg89/dg149/ag59/bg17/bg203/dg17/9g35/5g17/cg7",
  "1/cg23/dfffffcg23/eg17/eg17/ag47/bfffffbfffffeg14/"]

/-- Packed bitset 15 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask15 : Nat := sunMask% [
  "g87/efffffeg11/6g119/eg14/7g11/6g35/6g35/7g23/eg23/ag11/eg23/eg41/ag536/6g14/bffefffff",
  "7g14/bffeg17/eg11/7g14/3ffeg122/3fffff3g35/bg26/efffffeffffffff7g395/7fffffbfffffbg11/",
  "7g59/7g23/7g17/eg17/eg89/7g50/eg173/dg146/bg35/bg23/bg224/dg17/dg35/5g14/efffffeffdg17",
  "/7g47/cg11/eg11/dfffffcff6g131/"]

/-- Packed bitset 16 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask16 : Nat := sunMask% [
  "g68/bg48/bg28/eg48/eg29/effffeg17/eeffffeg11/e7g47/cg29/eg10/eg119/bg17/eg11/e6g59/eg2",
  "8/eeg389/6g17/2g23/ag17/ag29/ag131/eg59/efffffeg29/eg382/bg23/bg17/bg17/bg65/eg11/eg41",
  "/efffffeg264/dg149/ag106/eg174/dg17/dg28/bg24/dffffedg35/eg28/ecg23/dfffffcg134/"]

/-- Packed bitset 17 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask17 : Nat := sunMask% [
  "fffffffffdg40/bg12/5fffd9fffffdffffdf5fffffffffdf7fffffffffd95fffddfffff3ffffdg11/ddg1",
  "0/dcdfffdg11/dg23/ddfffffdg30/cg15/dfffffeeefffdcg10/eeefffcg11/dfffffeg13/efffffffffd",
  "fffffdddg23/efffcdfffffeg18/efffffffffebg22/eg19/eg10/bffffffeg28/bg10/77fffffeeffffff",
  "fffe36fffe2g12/6fffff7g22/efffffb7ffffaefff6g24/ag17/4g17/7g17/5g17/cg17/eg276/dfffef6",
  "fffffefffffffffeg19/6g23/eg11/dfffffefffff7fffffffff7g137/dfdfff6f6fff7f6fffffffffdfdf",
  "ff6g11/4fffffefdg15/dfcfff5fffff7g11/4f6fffffffffdfcg382/dcfffdf6fffffffff5ecfff5g18/d",
  "5g15/5cffff7dfffffdfffffeg29/effffffdffff64fff546g15/d7g16/655g11/efffdccffffcfffff75f",
  "ffffefffff7fffffffff4cg142/eg35/4fffffeg13/5fffffffff5effff5f7g11/7fffffffff5f5fffcg13",
  "1/dfffffefeffffdeg34/dg12/efffffffffddg11/eefffefeg15/effffffeg148/4fffff66g10/4f7fff6",
  "77g11/7fff5fdfff7eg16/4g11/ccffffeefffff6g11/66fffff7g15/76g10/efeg17/efffffeffffeg28/",
  "eeeg21/666fff766fffffffff666fff7g11/6f6fff6f7g21/7fffffff7ffffaffffef7fffffffffef6g10/",
  "6fff"]

/-- Packed bitset 18 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask18 : Nat := sunMask% [
  "g50/bg17/bg10/dg23/dg12/3g28/deg16/dg276/bg47/7fffffeg10/effffff7g53/effff7g24/eg628/d",
  "g17/5fffffeg23/7fffff7g11/6g413/7effff7g36/effff7g12/eg41/6fffff6g17/7g17/7g17/efffffe",
  "fffff7g23/eg178/4fffffeg23/7g29/7g222/eg185/7g71/eg11/6g11/6g22/77g10/eg30/eg29/eg23/7",
  "g22/7g11/6fffff6g23/7g12/affffeg28/"]

/-- Packed bitset 19 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask19 : Nat := sunMask% [
  "g50/bg17/9g47/3g29/cg41/dfffffdg53/efffffcg11/eg53/dg29/dfffffeg29/bg53/bg71/ag47/bfff",
  "ffag29/ag1091/dg17/eg23/dg17/cfffffdfffffdfffffeg41/6fffffcg35/5g17/cfffffcfffff7g233/",
  "eg179/dg35/dg23/dg11/eg29/eg227/dg143/6fffffeg71/ag33/"]

/-- Packed bitset 20 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask20 : Nat := sunMask% [
  "g50/bg17/bg12/dg64/cg78/eg214/bg53/eg11/beffffbg47/bfffffaeg28/ag372/eg35/eg23/eg17/eg",
  "155/dg23/dg23/dg17/dg436/eg41/eg17/eg29/eg11/6fffff4g53/cfffffcg29/cg240/dg143/eg76/ef",
  "fffffeg22/eg192/dg34/dg23/6eg35/eg28/eg29/eeg22/7eg16/eeg17/eg40/ag18/eg10/efff"]

/-- Packed bitset 21 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask21 : Nat := sunMask% [
  "g50/bg17/bg47/3g16/dg11/dg41/dg252/bg47/7g16/ebffffeg42/efffffbfffffaffff6g24/ag17/eg3",
  "52/eg17/eg77/7g143/7g17/dfffff7g11/dg29/7g17/7g401/dg11/5fffff5g36/effff7g12/eg41/6fff",
  "fdeg35/7g16/defffffefffff7g22/5eg142/eg35/cfffffeg59/cg246/eg197/eg35/efffff6g154/7g11",
  "/6fffff6g23/7g17/eg28/"]

/-- Packed bitset 22 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask22 : Nat := sunMask% [
  "511d15a98cfc982002ffffff04f80001a001ffffff89f8c80f20098aafcdffffff0025ffffffff091405aa",
  "faaa622277a00130ff0108445467ffffff7e66673ae2273a2a27ffffff2a2a272b62a7ffffffab22672ea2",
  "27aaafffbafeaf2f32ffeeffeffe7f6feefeefffffffaf2337ffffffee66772fb2a7f28400f080f0f90003",
  "fffffff80801f12f00fffffff1f040fffffff8ffc8f8fc8af002fffccfccf810f5fafaaaf22276f20f30f0",
  "890aff6667ff3fa2180580ffffff198083ffffff180884016080ffffff8101e0000080ccefccc8fcca000f",
  "ffcccfcc081085aafaea2222feg12/7555ff0f1088744544919111188082ffffffecccec016100ffffffc5",
  "44448f88afc8afc9f8fcaa4445fffeefee0814f5aaffaaffffff800ff0f881184644672f1084744cfcd5d5",
  "557ee666fffffff45c44456444ffffffd55555c44444ccefccccfececcccffcccfcc4c544fffffff6e6676",
  "c44574ffffff5464ef4f54c416f48046f4c51ff1b3ffffff17fdd19ff193ffffff87f1c026f2f29fffd98e",
  "fcaa17f1ffffffcc2ef085aefaaaf6f6f686f1b4f7f18957f5ff0ff481999d998084f018f602ffffff008c",
  "0001a418ffffff89fcc801f400f9bfd9ccfcce1995ffcccfecf8bc8dbbffbb22e676888f30f1951944e467",
  "ff948052541f409088581002ffffff623a22f13201fffffff11440401000c8bfeaf9fc8a6232ffccdfcc48",
  "1005eaffea623a76c8133ff41ff8455f67ff108g121/128f0010af00188f03ffffff30af0013ff02ffffff",
  "918f48148f8fdaafc8baffae108fffdfefcc389f45baffaabaaffef6cff4f28f08ffffff9f9f8832262a88",
  "ac8a18f402ffffff464f47ff6446g13/00c028aaffe88feca0044ffcfcffe191517affeaaa23676800532f",
  "00f2a666767ffffffff266262f272g12/88acc84564c4ffffff812f400fa04088efcac8fcef0022fffcefc",
  "c083045fafaef667676913171ffffff4c65670ff0c4g120/51ff4005fc0019f882ffffff01fc0041f800ff",
  "ffff81f85021f8f8cdffeccbfc8a01f8ffcdffcc6ffa2ffbfeaaffffff85f932f9f988cdfcef4ff8801f45",
  "1046c5441f2102ffffff0209884323f1ffffff8301400201009fafc88afdce4645ffceffce8a51f5aafbaa",
  "32f376820130ff01f846c5672ff18f3226222fa3223b3333ffffff3b3b3327a2afffffffe76e662a2222aa",
  "efeaaafeaaaaaaffffffff2a3227aafaaa2326fea223f2f2232ae66667ffffff10060881802818100eg12/",
  "813008ffffff9108580000088aafcaaafeaa00f0ffcccfceffffffaafaaa3733ff800138f001884444efff",
  "ffff102c8100a80098af8affffff08280f99b999ffffff816f40102f00aaafea9ffd9b9139ffddffdd88f8",
  "05aafaae222e768fadb8ff2908446e671f3991d4467cc4c474dc4476ffffffc54e74e76676ffffffc5c474",
  "e44c74cdeffcccfcfff445ffeeeffefc5475eefffeee6677eff7f6f44d7cg13/91f5971bf1b781f0afffff",
  "f622f3a612f08fffffff11f5d644f4fe8afccf9ff9b711fffeccfcc681f2dffffaa733fffe40f38f02f186",
  "f6f6f7f1f98100c10208f00988f8affffff9ca8af13b131ffffff890440f00490ffffffc8fcba0034ffccc",
  "fcc0c1005ffffff222376902130ffffff464477ff1080101600aeaaae3a2222ffffff191911273222fffff",
  "f810848f888fc8fafcc8afc9a2232ffccffcc08f00feffeee62227680213ff40128ffffff8f18811ff4008",
  "f80101f0f02ffffff0f080f4f2800ffffff9f0050ffffff8fafc88fff8a0f40ffcfcfcc4ff005affaaaff6",
  "6768f013ffff54c4f44670f98c0"]

/-- Packed bitset 23 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask23 : Nat := sunMask% [
  "1115118988f8180002ffffff00f800012001ffffff89f8c80f000188afc9ffffff0001ffffffff091005aa",
  "faaa222277800130ff0108445467ffffff7e66672aa2273a2227ffffff2a2a272b2227ffffffab22672a22",
  "27aaafffbafeaf2f32ffeeffeffe7f6feefeefffffffaf2337ffffff6e66772f32a7f00400f080f0f90003",
  "fffffff00801f12f00fffffff1f040fffffff8ffc8f8fc8af000fffccfccf810f5fafaaaf22276f00f30f0",
  "0108ff6667ff3fa2100580ffffff190083ffffff000880012080ffffff8101c0000080ccefcc88fc8a000f",
  "ffcccfcc081085aafaaa2222f6g12/5555ff0f1080544544119111180002ffffffcccccc012100ffffffc5",
  "44448f888f88afc9f8fc8a4445fffeefee0810f5aaffaaffffff800ff0f001184444670f10805444f455d5",
  "557e6666fffffff45c44456444ffffffd55555444444ccefccccfcceccccffcccfcc4c544fffffff666676",
  "c44574ffffff5444674f54c416f48046f4c51ff193ffffff17f99117f191ffffff87f1c026f2f29fffd98e",
  "fc8a17f1ffffffcc0ef085aefaaaf6f6f686f1b0f7f18957f5f70ff081999d990084f018f402ffffff008c",
  "0001a410ffffff89fcc801f400f9bfd9ccfcce1195ffcccfccf89c8dbbffbb22a676808f30f1951944c467",
  "ff948050141f409000581002ffffff623a22f13001fffffff11040401000c8bfc8f9fc8a6232ffccdfcc48",
  "1005eaffaa623276c0113ff01ff8455f67ff108g121/108f00108f00188f03ffffff108f0011ff00ffffff",
  "918f40108f0f98afc8baffaa108fffdfcfcc189f05baffaabaaffef4cf74f08f08ffffff9f9f8832262288",
  "8c8a18f402ffffff444f47ff6446g13/0040288affa88fc8a0004ffcfcffe191517affeaa223676800532f",
  "00f0a666767ffffffff266222f272g12/88a8c8456444ffffff812f400f204088afc888fccf0020fffcefc",
  "c083045fafaef667676913171ffffff4465670ff0c0g120/11ff0001f80019f802ffffff01f80001f800ff",
  "ffff81f85001f8f0cdffcc89fc8a01f8ffcdffcc2ffa27fbfaaaffffff81f930f9f988cdfcef0ff8801f05",
  "1046c5441f0102ffffff0209000321f1ffffff8301400201009fafc88afd8a4645ffceffcc0a11f5aafbaa",
  "32f376820130ff01f84645670ff18f3226222fa3223b3333ffffff333b3323222fffffffe76666222222aa",
  "afeaaafeaaaaaaffffffff2a3227aafaaa232276a223f2f2232a666667ffffff10040801800818100ag12/",
  "013008ffffff91005800000888afc8aafeaa00f0ffcccfccffffffaafaaa3333ff800138f0010844446fff",
  "ffff102c0100a80098af8affffff00280f99b999ffffff812f40102f00aaafea9ffd9b1139ffddffdd08f8",
  "05aafaaa222a768fa9b8ff2908446c671f3991d44474c4c474dc4476ffffffc54c74e76676ffffffc54474",
  "c44474cdeffcccfcfff445ffeeeffefc5475eefffee66677eff7f6f4457cg12/711f19719f19781f0affff",
  "ff622f3a612f08fffffff11f59644f4fe8afc8f9ff9b711fffeccfcc681f0dffffaa733f7fe00f38f00f18",
  "6f6f6f7f1f98100410008f00988f8affffff98888f113111ffffff810040f00010ffffff88fc9a0010ffcc",
  "cfcc081005ffffff222376900130ffffff444477ff1080101400aaaaaa3a2222ffffff111911233222ffff",
  "ff810040f888f88fafc888fc9a2232ffccffcc08f00feffeee22227680013ff00108ffffff0f10811ff400",
  "0f80101f0f02ffffff0f080f0f2000ffffff9f0050ffffff8fafc88fff8a0f00ffcfcfcc0ff005affaaaff",
  "66768f013ffff54c4f44670f1080"]

/-- Packed bitset 24 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask24 : Nat := sunMask% [
  "dbfdfffffdffdf7f7g10/97fffbg15/dfffffdbbfffffffffdf35fffffffffb1d7ffbfbfffbf37fff117ff",
  "fffff5f5f7g13/7ff37f7bff37fffffffbfb37fbffbg20/bbffffbffbf7fb3g28/b337g10/77fffffffbff",
  "bfff93fffbff7ffffffffb1b3ffbbfbffffffffbf37ffffffffbffffffffbfffffffffdfffff13g16/1f3f",
  "fb9bffff7f7fff3g15/dfdg11/99ffdg11/dff9ffff99ffdfffffdffdffdfdfffdfdfffff99fffffbfffff",
  "bg20/df99g12/377ffff7g25/7f777ffffffffbfffffffff7777g10/37f7ffffbfffffffff7fffffb37f77",
  "7fff7f33b7fffdfddfd5757fff77g24/dff575d755ffdffffdffffffdffdffffdffdff757fffffff7fff77",
  "dfd575ffffff577fff5f5ff7ffffbf7ff7f55fffb7g11/5dfffbfffffffdff3f57ff7ffdffffddfffbf7ff",
  "3fffffffdfff3b7fffbbffff7f7dffbb7fff3fd5fffff5ff7b7dbffbddf9fff5bff37fffffff39f37dbbfb",
  "dffffffdffffff3fffffbbffddfffff5bffffdffffdfbbfbdfbffbf7bff77df9f35f39f7df7ff77ff9fb7f",
  "fffff7fb3ff7f3f77ffffffff3b77g15/7f77f33ffffbfffffffff7f33g10/3b77ffffff7fff77ff3f7fff",
  "ffffff7f77ff33g127/d5ffff7dfff77fffffff3ff35fbg11/3ff7ff7ffffdbfffdfbffbf5g10/dfbff7df",
  "bfffffbfffffffff5f3ff7dffffffdfffbffbffbfdfbdbf5fff37fffffff75f77g19/b9dffdfbfffdfffff",
  "5355ffdfdfffff1537ffffbff3f777fffffff33g21/7ff377g13/bbdfddffffdfffffff3ff75dfb9fffbff",
  "fffbfdff5333fffffffdfffffffbfbg10/3175ffffff5f7f775ff5g122/dfffff5fff355ffff7fffffff3f",
  "f7fffffbffffffffbff777fffffdffffddbffbff3ffffdfffffffff3fffffbfffffffdfffb7fbfffddffff",
  "f5fffb7ffffffffd577ff7f7ffffffff75dg15/7f577f755g11/dfff755g11/5f7fffffffff777ffd577ff",
  "55fff7ff77g19/b3f37fffffffb3b37ffbfbffffffff7ff777b33fffffffffbffbffbbg10/b3b37fffbbf7",
  "3f7ffff37f7f3f37ff7ff77fffffffbffffff99fffb9g28/bfbffff99fffbbffffbfffffbfbffffdg10/bf",
  "bg10/99fffb99ffffdfffffffffdbfdbd5ff975fbg11/bf9ffdbffbdffffffd3ff755ffffffbffffdffdbf",
  "d3ffffdffffdfbf935fbffbf7fff77dffdbdfff97dd7ff775ff9b7dffffddfdf75g13/75ff7g12/d7ff75f",
  "fffffdffffddffdfff75dg10/5d75g10/77g25/bfffdffff3ffb5f3ffffffff77f3ffffffdfffffff3ff7d",
  "f77ffffbfffdfbffbff75fffffdffdfbdf7dffffbff3ffffff5f7df37f7dff7f7fff5fbffffdffff9ff7g1",
  "4/bfffdbbg10/bf7f7fbg10/dbfdfffb35ffdfdfffff11f7fffffff3f3f7dfb1f7ffffffdf5ff7g18/7f7f",
  "77g10/75g13/7ff7g16/dff7777fffffffdfff7ffffffff77f7ffff757ff7557dffffffff5df7dffdfddfd",
  "1f5df5ff7ffffffff59ffdffffdffffffdffff7g11/ddg20/1f5fffbfffff7f7ff51fffff5ffffffffdfd9",
  "ff"]

/-- Packed bitset 25 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask25 : Nat := sunMask% [
  "g14/7g12/bg20/dfffffdbg12/7g11/5f7ffffbfffff37g13/7f5f7g23/77g10/37ffffbg65/3g11/77fff",
  "ffffbffbfffd3ffffff7fffffffff5f7ffbffbffffffffbf7g18/bfffffffffdfffff5g19/7ffbdg11/7g3",
  "0/bg59/bfffffbg23/bg134/7fff77g27/777d757ffdg11/dfffffffdg15/7fff77fff77fffffff777fffd",
  "f7g12/7ffdg32/3fffff7ffdfffffdg21/bffffbbg11/bffff7ffffffffdfffffdffffddfffffdg12/bfff",
  "fdffffdg13/3fffffbfffddfffffdbffffdffffdfffffdfbffff7ffff7fffff5f3g22/7ff3g16/7b77g15/",
  "7f77f73g16/73g20/7fff77g14/7f77ff7bg127/d5ffff7dfff7ffffffff3fff7fbg11/3ff7ff7ffffdbg1",
  "0/dg15/7dfbg15/5fbg17/bffbfdfffffdg13/dg22/bdfffdg12/bffffdfdfffffdfbfffffbg40/bg15/bf",
  "fffdffffdfffffffbffffdffbfffffffffbffffdg10/dfffffffbfbg11/bfdg138/dfffff5fff7f5ffff7f",
  "ffffff3ff7fffffbffffffffbfff77g11/dbfffffbffffdfffffffff3g17/b7g12/dg13/d777ff7f7fffff",
  "fff75g22/757g16/57g23/777ffffffffd7fff7ff77g20/7f77g25/7ff777b73fffffffffbfffffbg12/7f",
  "f7fffbff77f7fffffffffbf7fff7ff77g14/dg65/dg29/dfffffdg10/bffbfdg18/bfffffbffbffffffffb",
  "ffff5ffffffbffffdfffbfdbffffdfffffffff3ffbffbg11/bffffffff7ff7f5g10/dffff75g34/77g35/5",
  "g10/77g38/5g11/7g16/bffffff7ffffbfffffbg12/dffdfffffdg17/dfbg12/7g11/dg36/7fffbg10/dbf",
  "ffffff7ffffdg16/7f3f7fff3f7ffffffff5ff7g126/dffffdfff3f7df7g11/5bffdffffdg11/7g11/dg23",
  "/7fffbg11/3fffff7ffffffffdffbff"]

/-- Packed bitset 26 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask26 : Nat := sunMask% [
  "g14/7f7g63/7ffffffbfffff3fffffbg10/5f7g23/7g47/bg35/bg64/77g17/bg15/7g19/3ffffbg94/dff",
  "ffffbfffffbg22/dbg138/77g28/77g26/dfffff7g14/7g14/7fffffdff7g45/bf7g16/bg12/dfffff7fff",
  "bbffffff7ffffb7fffbfdg10/b7g16/7g71/bg11/3fffdfffffff7fffdg53/77g58/7f7ffff3g181/dg17/",
  "dfffffdg17/7g34/77g62/7f77ffffbffff7f7ffffffff7g61/77g29/dg21/777ffffffff7f7ffff7g186/",
  "bg17/7fffffbg11/bg69/77g41/7f7ffffffff5g31/77g28/77g39/bfffff7fffff7fffffb7fffff7g81/d",
  "g24/bffffdbffffdg56/7g29/dfffff5g11/7fffffffffbg11/bg49/7g11/dg23/dg50/df7g42/dg14/dff",
  "dffff7dffffbg11/7fffff7dffff7fffdfbg46/7f7g26/dfffffdg12/3f7fff7g10/5g143/7ff7g41/dg23",
  "/5g15/7g16/dfff"]

/-- Packed bitset 27 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask27 : Nat := sunMask% [
  "fffffffffdffff7f7g31/dfffffdg25/5f7ffffbfffff37g13/7f5f7g23/77g81/bbg23/bg40/77g17/bg1",
  "5/7g17/7f3g106/bfffffbg23/bg128/dff575ffff77g27/777df75ffdffffdg14/dffdff7fffffffff7ff",
  "f7fffd575ffffff7f7g20/5fffff7g27/bf7g29/dffffb7fffbbg11/b7g16/bfffffbfdg23/dg28/dg12/d",
  "ffffdffffbfffffff7fff7fffdfbdffdg13/bg10/bg40/73g42/7fff7f7fffffffff7f7ffffbg128/7g52/",
  "dg17/dfffffdg40/bfdffdbg43/dg27/bfffffbg61/dg17/dffdg11/dg182/5fff35fffff7g29/77fffffd",
  "ffffdg12/dfffffffffbg17/b7g12/5fffbg10/577g33/777ff75g11/dg29/77fffffffff55ffffff7g23/",
  "77g28/777ff3g31/7fffbff7ff7fffff7f7fff77fffff7g16/9ffffdg36/9g22/dg23/d9g10/dg13/bfdff",
  "ffdg18/dg15/775g15/bg12/dffff35ffffbf7fff7fffffbdffff7fffff7f5g64/dg23/dg50/7g68/dg14/",
  "5ffdff7fffff7g20/7g18/dg14/7g17/dg10/dg18/3g16/5g143/5g44/dg23/5g14/55fffff5g11/dff"]

/-- Packed bitset 28 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask28 : Nat := sunMask% [
  "fbg12/7g13/7g27/bg30/bfffff3g16/5g73/bg35/bg64/3g18/bg15/33g18/3fffbg11/3g29/9g18/bfff",
  "f9g29/9bfffffbfffffbg162/77g28/77f75g23/dfffff7f7g12/7ffff7ffffffff77fffff7ff7g45/7g35",
  "/3bg10/7ffffffbg16/7fffbg14/77fffffffbffbffffffdg13/3fffffffffdg17/dffffbdffffbffffff7",
  "ffff35f3fffff7fff7fffff7g14/7f77ffffffff3f77g20/37ffffbg38/7g14/7ff7ff33g138/7ffffffff",
  "3ff35g16/7ff7g11/bffbg17/7dfbg15/df3fffdg13/bg47/bbfffffbg88/bbffdfffffdg25/bg15/dg23/",
  "dg163/7g38/bg23/bg11/bg45/dg23/57g29/7f7fffffffff7f7ffffffffdffffffff7g20/7f77fffffffb",
  "3f37g16/77fb37fffffffffbffbg15/3b37fffbbff7f7fffff7fffffffff7fff7g80/dg29/dfffffdg10/b",
  "g23/bfffffffffdg28/bg16/bbdfbffbg12/dfffffdf7fff7fffbg48/77g32/dffdg50/df7g11/3g17/7g2",
  "7/dffdffff7dffffbg11/7dfffffdg38/bg18/7f7fbg11/bg12/dg16/7f3f7fff3f7ffffffff5ff7g140/7",
  "ff7g17/dg23/dg21/7f5g15/7g20/"]

/-- Packed bitset 29 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask29 : Nat := sunMask% [
  "ff7g11/777g28/bffff737g34/bg17/bfdg14/77g10/7f7g15/77g66/bg17/b7g14/77g16/7g12/37g34/b",
  "fffffbbg11/bffffbg64/dbg29/bfdfffbfffffbg22/dbg16/dg68/dg14/dfffffdbfdffffffffdbg18/77",
  "g26/7f77g26/dg35/7fffffdff7fffff7g41/7fffff7g23/dfffbfdfffbfffffff7fffffffffbfdg11/7g1",
  "5/77g34/77g35/bffff7ffffdfbfffdfffffff7fffd7g16/57f7g32/53f7g27/bg22/5fffff5g206/dffff",
  "fdg14/dfffffdf7dffffffffdfbffff7g12/77g15/77g17/77g34/bffff7f7g26/7ff7g26/7g13/77ffff7",
  "7g23/dg32/7f7g208/bffffffbg11/bffffbfdfffffffffbb7g44/737fff537g40/3ffffdg18/3g17/777g",
  "28/77g39/bfffff7g11/b7g63/dbg22/dg23/dfbfffdbffffdg53/7ff7ff7ff7g23/dfffbfdg11/7ffffff",
  "ff7bffff7ffffffbffff77g28/77g11/7f7g35/dg22/7dg28/7g17/7g17/7g21/dg13/bfffffffffdfbfff",
  "ff7fffff7fffdfbg15/dg18/7g10/77f7ff57f7g20/dg41/dfbg46/bg35/bg18/bfffdbg10/dbbffff7g10",
  "/5ff7g26/77g28/dffdfffffdg14/dg17/dfff"]

/-- Packed bitset 30 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask30 : Nat := sunMask% [
  "g16/7g203/bg17/bg101/bg426/7g29/dg17/7g11/dg11/7g16/7g83/bg11/7g324/dfffffdg23/dg28/7g",
  "71/bffffff7g71/7g29/dg34/7g215/bg11/bg17/bg408/7g35/dg11/7g107/dg23/dg28/7g71/bg17/7ff",
  "fff7fffffbg48/7g275/dg36/"]

/-- Packed bitset 31 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask31 : Nat := sunMask% [
  "g107/dg112/bg17/bg204/dg119/dg23/dg209/dfffffdg136/bg336/dfffffdg23/dg460/bg11/bg17/bg",
  "341/bg102/dg119/dg23/dg100/bg11/bg137/bg101/bg17/bg121/"]

/-- Packed bitset 32 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask32 : Nat := sunMask% [
  "g220/bg17/bg89/bg147/dg197/dg41/dg80/dg140/dfbfffdg11/dg17/dg89/dfffffdg206/dfffffdg14",
  "/dfffffdg11/dg91/bg108/dg250/bg11/bg17/bg315/dg23/dfbfffffffffdg86/dfffffdg119/dg110/d",
  "g13/bfffffffffdfbg15/dfbg221/bfffdg11/dfbg75/dffdfffffdg32/dfff"]

/-- Packed bitset 33 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask33 : Nat := sunMask% [
  "g220/bg106/bbg11/bffffbg95/bfdfffbfffffbg109/dg21/bfdfffffffffbg199/dfffbfdfffbg17/bfd",
  "g100/bg11/bg336/dfffffdg23/dg100/bg108/dg243/bffffffbg11/bffffbg11/bg47/bg47/bg23/bg89",
  "/bg17/bg119/bg95/bfdg21/bg11/bg85/dg23/dg100/bg348/dg42/"]

/-- Packed bitset 34 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask34 : Nat := sunMask% [
  "7f7fffbfffffff717g13/dg11/bffbff5f7fffbg23/9ffdbg10/3f7fff9bffff1bf5ff57g22/b77g30/bg1",
  "5/bg34/bbg10/7ff3ff3bfffffbg10/37g28/77g17/bg16/bg16/7f3ffffb3g13/bfffbg10/dg35/9g11/d",
  "g14/9ff9bdffffffbffbg16/ddff9fd9bg121/7g10/dffff77g28/77g24/dfdffffffdffffffff7ffff7g1",
  "2/5f7dffffdfff3fffbffffffdfffbf7g24/bffff73ffff7bfffffffffbg12/dbffbbg12/7ffffb7fffbbf",
  "7fffff3fffbfffffbg10/77g13/dg17/dff5g11/dffffffffdfdffffffdbfffffff7ff7ffffdf3fffd5bf5",
  "ff57fffd5g13/dg38/71f7g20/dffdfffbg16/73ffff5fffdf5fffffd1g127/7g71/dfffffdg14/dg17/df",
  "ff3f773fffffbfffff77g36/bg17/dfffff9fffbfffffffbff7f7ff753g21/7777g40/77dff5f7ffffffff",
  "fdg13/dg12/7ff7ffff7777ffffff5f757g133/bfffbdfffdg14/dg11/bffff77ffdg12/bfffffffdfffff",
  "ffffbg16/db7g12/5ffdbg12/dg33/37fff71f7fffffffffdg29/3f7ffffffff51ffffd5ffffffff7ff777",
  "fffffffff377g28/773ff3f7bg23/bffbffffffff3ff7fffff7f7fff37g13/bfffffbfffbfffdg27/bffff",
  "ffff9g22/dg23/d9bfffffffffdg13/bfbfffbdg18/dg11/bfff77ffffffbffffffffdbg12/d9ffdbdffff",
  "ff3ffff7fffdbffffd3f5fff7f1ffdbg52/dg11/dg17/dfdg21/dg24/bfff5f7g29/7f7g15/bfffffffffd",
  "fffffffbfffffff7fffffff5f3fffff7fff7f7f7fdfbfbffff7bg35/bff7f7fffdg11/dg10/dfffbff9fff",
  "fffffbff3f7fff5g10/75ffffdfff3f773fffffbfff7377g24/bffbfffffbffbfffffffffbg12/dg12/7ff",
  "bffff713fff517fffffffbfd9bfbff7ffbfffffff5ff7g24/bff7g28/dffdfffdfdfffffffff7f7ff55fff",
  "ff5ffffddffffddff"]

/-- Packed bitset 35 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask35 : Nat := sunMask% [
  "ffffffbfffffff777g37/bg27/bg10/3g14/7fff7g23/77g81/bbg23/bg10/77g28/77g17/bg33/7f3ffff",
  "f7g28/dg35/dg11/dg18/bfffffffbffbg20/9fd9bg132/dffff77g28/77g26/dg15/7g17/7f7fffffdfff",
  "bfffbffffffdfffff7g24/bffff73fffffbfffffffffbg35/b7ffffff7fffff3fffbfffffbg25/dg17/dff",
  "5g11/dffffffffdfffffffffbg15/dfbfffdfffffff7fffdg53/71g22/dg23/7g11/5g227/dg17/dfffbg5",
  "3/bg35/bg76/7dff5g11/dg34/7777ffffff7f7f7g133/bfffbdg30/bffff77g15/bg35/b7g12/5g16/dg3",
  "3/77fff75g11/dg29/7g10/5g30/777g28/773ff3ffbg35/3ff7fffff7f7ffff7g27/dg27/bffffffff9g2",
  "2/dg23/d9g10/dg13/bfbfffbg19/dg11/bfff77g15/dg18/bfffffff3ffffffffdbfffff7f7g179/7g41/",
  "7fffffff5g11/7fff7fdfffffffffbg127/7777g72/7fffffff757fffdg11/ddg16/dg27/bg73/ddff"]

/-- Packed bitset 36 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask36 : Nat := sunMask% [
  "g100/bg83/bg35/bg17/bg65/bg41/bg123/dfffffdfbg195/dg41/dg67/bg12/dg40/bg75/dg23/dfffff",
  "dg11/dg107/dfffffdg206/dg20/dg17/dg427/bg35/bg333/dg23/dfbfffffffffdg86/dg226/bg33/dfb",
  "g15/dfbg185/bg35/bfffdg11/dfbg15/dg59/dg41/dfff"]

/-- Packed bitset 37 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask37 : Nat := sunMask% [
  "g42/bffbffffffffbg38/bfffffbbg118/bbg16/bbg65/bg41/bg76/dg26/bffbg16/ddffffd9bg132/dg6",
  "0/dfdg36/dffffdfffbg10/dg30/bfffffbfffffbfffffffffbg12/dg22/bg17/bg31/dg17/dffdg20/dfd",
  "g23/dfffffdg11/dg54/9g22/dg24/bg10/dg206/dg20/dg17/dg57/bg35/bffffffffdg71/dg11/dg47/d",
  "g134/bfffbdg18/dg11/bg21/bg35/bg70/dg11/dg40/dffffffdg56/bffbg68/bfffffbfffbfffdg27/bf",
  "fffffffbg22/dg23/ddbfffffffffdg15/bg23/dg11/bg20/dg13/dg12/bffffffffdg238/dg17/dfffbff",
  "fffbg113/bfffffffffbg31/bffffffffbffbfffffffffbg12/dg21/9bg15/d9bg15/dg27/bg31/dg35/dd",
  "ffffdfff"]

/-- Packed bitset 38 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask38 : Nat := sunMask% [
  "g14/777g28/bg90/7g47/bg35/bg17/bg16/7g29/77g17/bg33/7f3fffffbg28/dg35/9g11/dg29/bg22/d",
  "9g138/77g28/77g26/dg20/7g14/7fffffdg50/7g16/bg12/dg17/7fffff7ffffbg11/bg16/77g46/dg29/",
  "7ffffdf3fffdfffffff7fffd7g52/71g58/5g206/dfffffdg14/dg17/dg19/77g148/77fffdg11/dg13/dg",
  "20/7f77ffffffff7f7g178/dg12/bg35/b7g15/dbg46/37fff71g11/dg29/3g10/5g30/777g28/77g45/7f",
  "ffffff7ffff7g64/9g22/dg23/dg11/dg56/7g15/dg13/dfffffdg11/7g21/dg53/dg31/dg52/7g47/bfff",
  "ffffffdg23/5f7fffff7fff7f7fffdfbg46/7f7g15/dg10/dg18/3f7g20/dg48/bg58/dg11/d9g16/5ff7g",
  "65/dg14/dg17/ddff"]

/-- Packed bitset 39 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask39 : Nat := sunMask% [
  "g13/d7f7ffffffffdfffffdff7g15/bfffffbg23/3ffffffbffff37fffd9ffffffbfffd5f7g57/bfffffbg",
  "41/bfbg15/bg16/d7g10/dfffffd7g12/37g33/33fffffbbfffbbffffbfbfffbbffff7f7fff3g16/dg11/d",
  "fffdfdg13/bffff9g29/9bfdfffbfffffbg39/ddg14/df577f5ffffffff5777ffdffffffffdfdg18/17f5f",
  "fffbg14/d9bfdf7dfffff13f7g16/77g13/77f77ffffffff5f77f55f7ffffffffdg18/7f7g14/ddg10/57f",
  "ffff5ff7g17/7g11/dg15/3f7f7fffffffffdg21/3f5fffbfffff7f7fffffdf7fbfdf7fffffffff7fbg11/",
  "dff77fffffffdffbdfffffdg20/bffdfdg18/bffdffffbff3fff7f9bfbdf1bffdf5ff7fffbff5g14/5ff7g",
  "10/bg21/177fffbg35/3bg16/5f7fff13g123/bg11/dff7ffffffffdffbdg14/bffff7bffffffffdg20/bf",
  "7dfbg15/df3bffdg28/77g14/7777g13/b3f7fffbg23/7777ffffbff337f7g13/77g38/df577f5g10/77g1",
  "3/dg18/37f5fbg11/9fffdfffffffd7f7g161/7g46/bffffffbg11/bffffbg42/bg21/177g27/57fffffbb",
  "ffbf3ffffdfffff1bg11/3g18/77g10/bff7g14/77g37/bfbfff3b7ffffbffffffbfff7ff7g38/dfffdfff",
  "fffffbfffff9fffffbg35/bbfff99fbdf99bfdfddg10/bg33/dffffffff7ff7fb3fffffbg24/bf5fbfbfff",
  "33ff7ffbffdff3bfff77fffff3bfdg44/df77fdfffffffffdg20/dffdffffffff7g10/55ffdg25/dff7g11",
  "/bff5fffdffffffffdf7ff5ff7ffffffdfdg20/7dffffbff7fffffddffdf5fffdffff7fffdffdfbg11/ddg",
  "10/dfffff7f7g10/17f7f3f7fffffffffdg18/9ffdfffffff33ff7f9bffdffffffff5f7fff1ffdg134/7ff",
  "7g17/dffffffff5ff7g11/dg21/7f5g14/dg17/dff5"]

/-- Packed bitset 40 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask40 : Nat := sunMask% [
  "g25/dg227/dg31/bg58/bbg27/dg31/bffff9g29/9bfffffbfffffbg70/7777g32/37f7g20/bbfff7fffff",
  "ffbg18/77g26/7f77f55g10/dg18/7f7g26/57ffffffff7g49/7g31/3g11/7fffffffff7fbfff7g11/bg11",
  "/dff77fffffffdfffdfffffdg20/bg23/bffdfffffff7fffffffffdfffffff5fffffffff7g14/7ff7g10/b",
  "g21/37ffffbg53/7ffffff3g135/dff7ffffffffdffbdg19/7fffffffffdg22/7dg19/3g32/7g32/b3ffff",
  "fbg23/7777fffffff7f7f7g55/dg29/dg47/dg211/bg23/bg64/17g29/7fffffbfffff3g42/77g10/bg17/",
  "77g39/bfff7f7g11/bfff7g54/bfffffbfffffbg44/df99bfdfddg10/bg33/dg13/b3fffffbg24/bfdfbff",
  "fffffff7fffffdfffbg11/bg48/77g32/dffdg49/dff7g11/bffdfffdg10/7ff5fffffffffdfdg20/7dfff",
  "ffff7g11/5fffdg37/dg18/77f7g13/dg29/7fff7fffffdffffffff5g143/7ff7g17/dffffffff7ff7g11/",
  "dg21/7f5g35/7"]

/-- Packed bitset 41 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask41 : Nat := sunMask% [
  "g285/bg41/bg17/bg95/bfdfffbfffffbg85/dg23/dg21/bfdfffffffffbg181/dg21/bfdg21/bfdg100/b",
  "g330/dg23/dg477/bffffffbg16/bg107/bg23/bg89/bg17/bg107/bg11/bfdg93/bfffffbg17/bg11/bg6",
  "1/dg23/dg23/dg71/dg28/bg18/dg95/dg215/dg59/d"]

/-- Packed bitset 42 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask42 : Nat := sunMask% [
  "g14/7f7g39/bg30/bg17/bffff5f7g57/bg49/bg64/37g34/bg18/bfffbbg64/9g30/bfffffbfffffbg40/",
  "dg89/9bg11/bg18/77g26/7f77g34/7g27/7ffffffff7g47/7g11/dg21/3f7fffbfffff7f7fffffffffbfd",
  "g11/7g16/7g39/bg31/bg11/bfffbfffffff7g21/5ff7g32/17ffffbg53/5ffffff3g172/bffffffffdg22",
  "/7dg20/bffdg28/77g32/bfffffbg24/777ffffbffff7f7g70/77g273/bffffffbg11/bffffbg64/17g41/",
  "3g42/77g28/77g39/bfffff7g11/bffffff7g51/bfffff9fffffbg47/9bffffdg53/7ff7ffffffffbg24/b",
  "f5g11/7ffffffff7bffff7ffffffbg49/7g11/dg23/dg23/dg28/7g42/dg22/7fffffbg18/dffff7ffffff",
  "dg14/dg29/77f7g206/7ff7g26/7g14/dg21/7f5g35/d"]

/-- Packed bitset 43 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask43 : Nat := sunMask% [
  "g25/dfffffdg221/dg31/bg41/bffffbbg11/bg27/dg11/dfffdfdg13/bffffdg29/bbfdfffbfffffbg39/",
  "dg15/dfdg18/dffffffffdfdg18/9ffdffffbg15/9bfdg61/ddg150/bg23/bg15/bg11/dg11/dg30/bg23/",
  "bfffffffbg20/dg60/bfffffbg35/bg24/bg123/bg11/dg11/dffbdg29/dg23/dg86/bfffffbg35/bg88/d",
  "g18/bg28/dg211/bffffffbg16/bg64/9g29/dffffffbfffffbg54/bg56/bfbffffbg12/bg70/bg35/bbg1",
  "0/9bfdfddg10/bg47/bbg30/bfffbfbg17/bg11/bg82/dffdg20/dffdg25/dg14/bffdg17/dfffffffffdf",
  "dg21/dffffbg18/dg25/ddg46/dg18/dffdg26/dg188/dg59/d"]

/-- Packed bitset 44 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask44 : Nat := sunMask% [
  "6f4c2f2f502faf662fff6f2f0fe0af8fcfaf5ff53f9ff06f4f6f2f2f406fffffff8fc8afffffffff4f2f0f",
  "f02faf403fff502fcf646f2f412f9ff8afcfcfecffffff1fcf33ffdff80fc6228fcfa81ff371fff26f8fe3",
  "20efc260ffffff9fdbbf4fc674ffffff4ff6642fc22fffd2288fc6222fc321ffca2f0f44215f40610f5423",
  "ff6f614f40239fcfb91ff131fff4650f6f2fffffff2f66238fc8a94ff465ff4f211ff8212f402fff50218f",
  "44332f63f31f482fef6666af6222afe622ffffffaf63a2afefaafff333fffff2ef6f66ef6767af6e6fefea",
  "faffffffff6f26aff222af622fff722faff62faf6323bf7a3g121/7f4ff44f44746fef76ff4f74dfff77ff",
  "dffffff57fdffd754f65746ff4744f4574cfecfc4f4574ff4fff6ff4746f4c7fff54f4df55776f457dff4f",
  "7g121/5f54f0cf40ffcfccfefffff04f40f2dfdff9dff9f9dff4fccf65f06f40f44f44f0dfd9ff4f44f4ff",
  "4ff04ff0f06f6cffff52f0df55f36f41f15fcaff0f442a0f4022ffffffff6f222f40228fcfab1ff1339ff0",
  "e2ff61226fc4668f44aa8feafa4f4466ffcf221fff227f446fff5026cff4662f4133ffffff2ff6220ff020",
  "8ff622ffff652ff222ffffa81ff5319ff1718ff1202ff0600ff5208ff8a86ffc64ffff304ff8202ff02fff",
  "f9249ff5f32ff1213ffa2f6f46640fc2204f466fffcff02f63f3cfcfaa3ff3339ff3620f6b20af4260ffff",
  "ff8ffaa84f66e4ffff300ff331affaafff52208feffaffffff3f4a2f1f44225f48b31f4422ff4f263f486a",
  "ffffff1ff1339ff0f2ff71333f40629fccaa9fdbbb7f4466ff4f231ff022bffaafffffff9f6422ff63f31f",
  "f82fffffff7f73f7ffffffffcf360f4036cfcffc1ff93d9fff740fe1f43f51f50f44bf8fc8bc6f6776ff4f",
  "341ff03f2f623fff7337af6fff2f41351f483f3f5f393fff393fdf3bff5f393fdfbbffffff3fff39bffff9",
  "3fff393f7f7bbf5f39ffffff7f5f7dff5f39bfff3bff5f3fffdfb9bf5f3b7f5ff97f5f7f5fdf751fff311f",
  "df33ffdfbf5fdf339fdfb91fff319fff711fffb13fdf711fdfb19fffb95fdf75ffdf311ffff9g10/b1bfff",
  "bb3fdf311fdf3f4f44644f4464cf66f6ff4fec5f4666cfcfec5ff575fff4644f6564ffffff4f6464efccec",
  "ffffffff4f6c4ff46f6f446fffffffef44666f45655f5f7f2fe622fff333ffe632g12/efefafbffbbbfff6",
  "763fe3222ff2622fef22afefaa6fef66ffff663ff2222fe22ffff222afe622fff3233feb2fafdfeaafc8a8",
  "afcfaaffcfafafc8aaffdfecbff9b9bff8e8afe9a9afc8e8afeefaffc8a8ffdcecffffffaff8a8ffdbbfff",
  "d9a8efccaaafcfabbfeaaf1ff5209ff9a8fff5aaffffaa0ff1228fffa81ff33f9fff611ff1312ff1621ff5",
  "229fffa84ff764ffff200ff12f6ff12ffff5308ff5222ff1211ff96fbfffaa8ffba9g12/9ff9aa8ffff89f",
  "f9b99ffff8ffffffaff9f9afffaa8ff9a8cfffecffffec8ff9e8fff9affffda8afffaag12/4f44f84f40f8",
  "4f4cfaff6fff4f40facfcffc5ff1f9fff2fe4f65fc6f62fa4f4ff8cff9fc6f66fefffff8fff1f86f60ffff",
  "ffffcf44fa6f65f95f59ff8f4ff38f41f3affdf3ff4ff38f41ffafeffbfffffffff3fbffe9fbef45f7ff45",
  "f38fc9fbcf47ffff4ff3fff1f3aff1ffff53f38f45f7ef45f7ffffff4f446f4f44644f4466ff4f6f5f57f7",
  "cfcfec5ff5fdfffeee5f67666f6464cfc464cfccec4f4464ff4ff64ff4646f4c6fff5575cf44666ff56fdf",
  "ccef8fcca98fc8ad8fccafffdfa98fc8ab8fcfebdffdfdbffaebcffdedffc8e98fcca9ffffffcfcfefffff",
  "e9aff8a9afebefffd8a98fccebbfd9b9ffc8ef"]

/-- Packed bitset 45 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask45 : Nat := sunMask% [
  "f442f0f502f2f662fff4f2f0f402f8fcfaf1ff13f9ff06f0f6f2f2f406fffffff8fc8afffffffff4f2f0ff",
  "02f2f403fff502fcf446f2f412f9ff8afcfcfecffffff1fcf33ffdff80fc2228fcfa81ff331fff26f0fe32",
  "02fc260ffffff9fdbbf4fc674ffffff4ff6642fc22fffd2208fc6222fc321ffca2f0f44211f40210f5423f",
  "f4f210f40239fcfb91ff131dff4650f6f2fffffff2f66238fc8a94ff465ff4f211ff0212f402fff50218f4",
  "4332f63f31f482fef6666af6222af6622ffffffaf6322afefaafff333bffff2ef6766ef6767af662fafeaf",
  "affffffff6f22aff222af622fff722faff62faf6323bf7a3g121/5f4ff44f44746f6f76ff4f745fff77dfd",
  "ffffff57fdff5754f65746ff4744f4574cfccfc4f4574ff4f7f4ff4746f447fff54f4df55776f4575ff4f7",
  "g121/5f54f04f40ffcfccfafffff04f40f2dfdff9dff9f9dff4f44f61f06f40f04f44f0dfd9ff4f44f4ff4",
  "ff04ff0f06f44ffff52f0df55f36f41f15f4aff0f44220f4022ffffffff6f220f40228fcfab1ff1339ff06",
  "2ff61226f44660f44228fcafa4f4466ff4f221fff227f446fff5022cff4662f4133ffffff2ff6220ff0200",
  "ff422ffff652ff222ffffa81ff1319ff1710ff1202ff0600ff5208ff8a84ff464ffff300ff0202ff02ffff",
  "1209ff5f32ff1211ffa2f4f46640f42204f466fff4ff02f63f38fcfaa3ff3339ff3620f63202f4260fffff",
  "f8ffaa84f4664ffff300ff331affaafff52208fcffaffffff1f4a2f1f44221f40331f4422ff4f221f4022f",
  "fffff1ff1339ff0f2ff71333f40629fccaa9fdbbb5f4466ff4f231ff022bffaafffffff9f4422ff63f31ff",
  "82fffffff3f73f7ffffffff4f360f40368fcfbc1ff1359fff740f61f43f51750f443f8fc8bc6f6776ff4f3",
  "41ff03f2f623fff7337af6fff2f41351f483f3f5f393fff393f5f3bff5f393f5f3bffffff3fff39bffff93",
  "fff393f7f7b3f5f39ffffff7f5f7dff5f393fff3bff5f3fffdfb9bf5f3b3f5ff97f5f7f5fdf751fdf311fd",
  "f33ffdfbf1fdf339fdfb91fff319fff711fff313fdf711fdf319fffb95fdf75ffdf311ffff1g10/31bfffb",
  "b3fdf311fdf3f4f44644f44644f44f6ff4f645f4466cfcfec5ff575dff4644f6564ffffff4f4464cfccecf",
  "fffffff4f644ff46f6f446fffffffcf44666f45655f5f7f2fe622fff333ffe632g12/afefafbffbbbfff67",
  "63fe3222ff2622fef22afefaa6fef66ffff663ff2222fe22ffff222afe622fff3233feb2fafddaaafc8a8a",
  "fcfaaffcfafafc8aaffdfecbff9b9bff8e8afe9a9afc8e8afeefaffc8a8ffdcecffffffaff8a8ffdbbfffd",
  "9a8afccaaafcfabbfeaaf1ff5209ff9a8fff522ffffaa0ff1228fffa81ff33f9fff611ff1312ff1621ff52",
  "29fffa84ff764ffff200ff12f2ff12ffff1308ff5222ff1211ff92fbfffaa8ff9a9g12/9ff9aa8ffff89ff",
  "9b99ffff8ffffffaff9f9afffaa8ff9a8cfffecffffec8ff9a8fff9affff9a8afffaag12/4f44f84f40f84",
  "f44faff6fff4f40facfcffc5ff1f9fff2fa4f65fc6f62fa4f4ff8cff9f86f66fefffff8fff1f86f40fffff",
  "fffcf44fa6f41f95f59ff8f4ff38f41f38ff5f3ff4ff38f41ffafeffbfffffffff3f3ffe9fbef45f7ff45f",
  "38fc9fbcf47ffff4ff3fff1f3aff1ffff53f38f45f3ef45f7ffffff4f446f4f44644f4466ff4f6f5f5577c",
  "fcfec5ff575fffeee5f67666f44644f4464cfccec4f4464ff4ff64ff4646f446fff5575cf44666ff56fdfc",
  "cef8fcca98fc8a98fccafffdfa98fc8ab8fcfabdffdfdbffaebcffdedffc8e98fcca9ffffffcfcfefffffa",
  "98ff8a9afebafffd8a98fccabbfd9b9ffc8af"]

/-- Packed bitset 46 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask46 : Nat := sunMask% [
  "6ffe7f2fff3fafffbfffffff7ff7ffffffbf7ff73fbffaff6f7fffef7f7fffffffaffeg14/2ffebfeffeg1",
  "1/67f2fff3g11/eg24/3ffffbbfff77bfffbeffff3ffffff7g28/e6fffffeffffbfbfff6f3ffef77ffffff",
  "7fffe5dfeffd6f7g12/7f7g15/efd4f7g12/6e7fffffffffeefffffff5g13/77f7fffff7ef6ff7df6effff",
  "f6f7g21/bfbffffbbffff3bffffffefffffef7ffffffe6fffeag14/effe6faffaefff7f3fffffffff6f23b",
  "ffbbg126/4g23/7g12/dffffd4f75ffffff7ffffdfefffffcg12/6fff7feffcffff77f7fff7776f6f7dg12",
  "6/dff5f3fff5g14/7ff3f3fffffbdffdf9dffffddf77ff7f7ffffff7g20/5ff9fffffdfffffffbfff5ffff",
  "ffff5ffbffaff72g22/7fbffffbbbff73bbffaeaff73ff6fefeffff6feafeafeffeeefffffff3fff3fffff",
  "ffff773g11/3g11/77ffff77g24/dff57ddffffffff7ff7ffffffff775dffdfdfffdffffffff5ffd7ffffd",
  "fffffdg13/d7fff7f7ffe641feff47fffefffffff7f7bffffffbb3fff3f9fffefff7bg14/9ffafcfffeeff",
  "fffff1ffb3g10/b33g12/3fff2g246/dg34/7ffffffdffffffff7f7fffff7dg40/7g13/5fff751fff3fbff",
  "fbfffffff7fffffffffbb9fff3fdfffffdfffffffff7fffffff9ffffdg12/1g15/b3ffffff3fff3fffffff",
  "6ffdf76ff575ffeg12/7f7ffffff5ff57dfffffdg15/767ffedfdg12/7fff6ffffdg11/57fffff755fff7g",
  "127/aff9bfbfffbg12/bfffffffffdbffffbe9effbg11/efeffeaeefffcffffffffaff8affffbfffff9bbf",
  "ffdaaffffffbffbbg121/bfffbbbffbg17/bfbfffffbffffffbg21/afbffbg14/bffbffffffeg11/abg12/",
  "5ff5fbff65fe7f7g11/73fbffffff7ffff9fffafe4ff7ff6f6fffffffffcff9fcffeeg11/9fffffcg14/6f",
  "efff5f79g29/bg17/bfbfffdffff7fffffffff9ff9g17/bfffffbfffffffbfff5f7ff7ff7ffffffcff46fc",
  "fedfdff7fffffffff7f7fffffffff5ff5fffffeefff77g11/465ffffffffeeffffffff4ffc6fffffffff75",
  "77fff4676fff6fffffff8ffdabcfedfdafefag10/bfffffffbdffdfdbffaebcffdffffefefffffedg18/af",
  "ffafaffbeffff9fbfffcebffffffffefef"]

/-- Packed bitset 47 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask47 : Nat := sunMask% [
  "6fff7f2fff3fffffbg25/bfffff7g17/bg17/7fffffeg15/7f2fff3g127/7fffefffffffeg35/4g27/efff",
  "ffff5g23/efffffdg39/bg13/eg15/6g25/afffffffff3g11/2fbfffbg361/dg41/dfffffdg35/5g39/3g2",
  "9/bfffffffbfffeg19/bfffffffffefffffff7fff7g11/3g11/3g11/7fffff7g53/7g19/7fff7g29/7f7ff",
  "f7f1fffffffffefffffff7fffffffffbfffffff9fffeg19/9g17/5fff7g11/3g13/3fff7g361/7fffff3ff",
  "f3fbg11/7fffffffffbg49/7g15/bfffffff3fff3g13/eg57/eg23/6g23/7f5fff7g191/eg35/eg133/bff",
  "fbfbg35/bg21/efbg53/7g47/5g17/dg41/7g77/dg53/cfffefcg39/eg37/7fffeg19/6g131/"]

/-- Packed bitset 48 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask48 : Nat := sunMask% [
  "7fffff3fff3g16/7ffffffbf7fff3fbffaff7f7fffff7fffffffffbffeg14/bffefffffeg11/e7f3fff3g1",
  "1/eg24/3ffffbbffff7ffffbeg52/bfbfffefbffff77g10/eg22/7g22/7g13/eg11/eg21/77g16/7ffffff",
  "6f7g29/bffffbg23/effffag20/bffaefff7fbg11/afbffbbg126/4g36/dffffd7ff7ffffff7g12/cg21/c",
  "fffff7f7ffff7f7ffffdg126/dffdfbfffdg14/7ff3f3fffffbdffffbdfffffdff7ff7f7g27/dffffffffd",
  "fffffffbfffdg11/bfffff72g22/7ffffffbbffff3bffffffff77ff7fffeg10/affffffeg21/773g11/3g1",
  "1/77ffff7g25/dfff7fdg23/dffffdg12/dffdfffffdg20/7fffff7ffef51ffff7g12/7f7ffffffffb7fff",
  "ffbfffffff7g15/9ffafdg12/9ffbg13/7g12/3g365/5ffff71fff3g13/7fffffffffbfdfff3fffffffdff",
  "fffffff7fffffff9g17/9g15/b3ffffff3fff3g12/7fffd75g28/7dg22/effffffdg21/dg11/dffffff75g",
  "135/dg35/bg23/ag29/9fffffdg134/bfffbbbg28/bffffffbg26/bg14/bfffffffffeg25/5ff5fbfffdfe",
  "ff7g11/73fbg15/afe5ff7g17/bfcg15/9fffffcg20/5f79g29/bg17/bfbfffdffff7fffffffff9ffbg23/",
  "bfffffffbg11/7fffffffff46ffffdfdg12/7f7g18/eefff77g35/cg10/7577ffffff7g15/eg11/eg18/bf",
  "ffffdffffebg10/efffffeg36/bffffeg11/ef"]

/-- Packed bitset 49 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask49 : Nat := sunMask% [
  "7fffff3fff3g23/bfffff3fbfffff7g17/bg17/7g21/7f3fff3g36/bfffffbfffffbg65/bg12/7fffeg43/",
  "5g15/eg11/eg37/dg10/7g28/bbffffbg23/eg29/efffffbg11/a3bfffbg361/dffffbg18/7ffff3fffffb",
  "dffff9dfffffdfffff7g29/5g16/bg18/bfff2g29/bbfffffbg12/7g11/bfffffffffefffffff7g15/3g11",
  "/3g11/77ffff7g25/dfffffdg11/7g11/dffffdg12/5g29/7fffff7ffff51ffffdg12/7g10/b7fffffbg23",
  "/9ffffdg12/5g16/3g12/3g365/5ffff71fff3g13/7fffffffffbg13/dg17/9g17/5g16/7ffffff3fff3g1",
  "8/dg24/dfff7dg22/effffffdg40/75g166/bffffff9g22/eg29/bbffffaaffffffbfffbg121/bfffbfbg3",
  "5/bg51/eg11/ag13/5ffffbfffffeg17/bffffff7g10/e5g17/dffffcg114/dg34/bg11/7ffffffdfff6ff",
  "ffffdg24/dfffffffffeg17/eg19/dg16/7ffffff7fffeg127/"]

/-- Packed bitset 50 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask50 : Nat := sunMask% [
  "7fffff2fff3g13/7ff7ffffffbg13/7f7fffff7fffffffffbg17/7ffeffeffeg14/2fff3g52/bfffffbg53",
  "/effffefffffffff7fffeg22/7g20/4f7g25/eg21/77ffffffffef6fffff6g37/bg13/efffffff7fffffff",
  "efffeeg17/eefafffffff7fbg13/bfffbg361/dff5fffff5g17/3g14/dfffffdff7ffff7g27/5g20/dg11/",
  "bfffff73g22/7ffffffbg10/aefff73ffffefffffffffefeaffffefefffffff7fff3fffffffff773g11/3g",
  "127/7fff7f1fffffffffefffffff7f7bffffffbfffffff9fffefff7bg14/9ffag14/5ffb3g11/7g17/6g36",
  "1/5fff7f1fff3g13/7fffffffffbg13/dg17/9g17/1g15/bfffffff3fff3g13/effdffffeg12/7g36/efff",
  "edg18/6g17/7fffff7g133/effdg58/eeg29/dfffffdg134/bfffbfbffbg32/bg21/afbffbg14/bg38/7ff",
  "ff75ffff7g11/73g17/bff5ff7ffff7fffffffffdff9g17/9g26/5f79g29/bg23/dffff7fffffffffdff9g",
  "17/bfffffbg11/5ffff7fffffffffcff4ffefefffff7fffffffff7g20/eefff77g22/efffffffff7ffe6ff",
  "fffffff757fffffff6fff7fffffff9ffdafffffffffefeg25/bffaefffffffffefffffffeg19/bfffafaff",
  "bfffff9fffffeefffffffffefef"]

/-- Packed bitset 51 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask51 : Nat := sunMask% [
  "7f7fff3fff3ffff77fffffff3ffbg14/bffbff7f7fffbg32/7fffff37ffffbbfff7f7f3ff33g23/73fffff",
  "bffff33g21/bfffffffbg39/bg11/337fffbbfff77g11/7ffff7g24/7g47/7ffff77g11/bfffffbffff77f",
  "7g20/7bb3g17/7ff7fffffffffbg26/7f7bff3ffff73ffffffffbf73bfbffbbg121/7f5ff5dffff5ffff77",
  "g28/77df75fffffdfffffdfdffffffdfdg12/5f57fff7fffffffff5d7f7f75fdg128/ddffdg17/7fffffdg",
  "14/7ffdff5ffffddg14/dfdfffffffffdff7g10/dfffffddg10/dfffdfddg18/7ffffb7g21/71ffffdffff",
  "ffdg10/dfffffffffdfffffffff7fff517fffffffffdf7g11/7fffff3ffff7ffffff7fbfff3g13/bff37g1",
  "0/dffbg23/dffdff3ff37ffff93ffffdff3ff53fbfffffff57f5ffffffff57fffffff3ff7ff3g15/7ffff7",
  "fffffdffbg27/7f5ffffffff57g16/dffffffffbfffffbffddfbffdg36/dfbfffdg23/dg38/7ffff7g10/b",
  "ffffbbffffffdg11/7dff1fffffdfffffdg20/dff7ff7ff37fff7337ffffff7f7135ffffffff5fff3ffff9",
  "ffffffff5ffbbffffbg12/bffffbbg11/bffff9ffffffffdg26/bfffffb7f7fffffdfff5fdfff1fff31ffd",
  "ffbg10/33dg11/bfff735fffffffdfffffffbdffffffdfdg14/dg10/b1fffffb3fdf35ffdfffff5f77ffff",
  "75ff77ffff7g14/dfffffffff77g16/dfdg21/5fffff77fffffffff5fffff5575ffffff7ff777ffff7bfff",
  "773g27/7773ff3fffffffbg29/73ff37ffffff3ffff7bffffff3ffbffffffffbfffbfffdg13/bg13/bffff",
  "fbff9ffbfddffbg13/dg23/d9bfffddffffdg12/7bf9fffbffffffbfffffb3fff3fdffffdffffffbfff73g",
  "11/bbffdfbg18/dffdff7ff77fffffbbfffd3b3ff575ffffffbfffbb9fffb9g12/bffbfbdffffdg11/bg11",
  "/bg24/dffffdg16/bbg12/7f5fff7fffffff7fffff7fff7f7g21/7g41/7g19/7fff7fdfff9ffff39ffffbf",
  "ffdf7ff7ff3bffbg17/7fbfff9ffffdffffffdfbffffffdfdg18/7ffffdfffff5dffff55f7ffffff7f557f",
  "fffff5ff5577ff5f7f7f7ff7g27/dfffffdg23/5f57fff7fff5575g14/ddffffddfdffffffffdfffffdfbb",
  "bg17/bffffbffffffffddfbbfffb9ffffffffdg12/dfdg10/bffffdffbfddbdffdfff"]

/-- Packed bitset 52 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask52 : Nat := sunMask% [
  "7f7fff3fff3g13/7ffbg14/bffbff7f7g36/7g20/3ff33g35/b3g69/bg11/777ffffffff77g94/77g11/bf",
  "ffffbffff77f7g21/bbbg20/7g36/7f7bff3ffff73g10/73bfbffbbg123/dff5dffff5g38/77fffffdffff",
  "fdg10/dg15/7fff7fffffffff5d7f7f75fdg129/dffdg17/7g23/dff7g20/dfdfffffffffdff7g10/dffff",
  "fddg10/dg30/bg22/77g42/7fff777g11/7g11/7fffff3g31/bffbg11/dg26/dffdff3ff3fffffbbffffff",
  "f3fff3fbfffffff5ff5ffffffff5g11/7ff3g20/7g47/dg17/dffffffffbfffffbffdg42/dfffffdg23/dg",
  "38/7ffff7g15/bbffffffdg12/dff5g11/dg26/7ff37g13/7f7135g126/7fffff1fff33g16/b3g18/dg23/",
  "dg27/b1ffffff3fff3g12/7ffff75g23/dg27/dg29/77g16/575g140/dg27/bffffffffdffbffdg16/dg23",
  "/d9fffffdg18/bfdg28/dffffffbffffbg36/dg15/bbffff3b3fff77ffffffbfffbbbffffbg35/bg58/bbg",
  "12/7f5g11/7g11/7g21/7g67/dg30/bg19/bfffdg11/dg29/7ffffdg11/7ff7ffffffff557fffffffff5g1",
  "1/7ff7g27/dfffffdg23/5f7ffffffff5575g14/ddffffdg11/dg32/bffffffffdfffffffbg35/bg15/dff",
  "f"]

/-- Packed bitset 53 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask53 : Nat := sunMask% [
  "g42/bffbffffffffbg38/bfffffbbfffffffbffbbg106/bg11/bbffffbbg112/bfffffbg92/bffbg14/bff",
  "bbfbffbbg126/ddffffdg36/dg23/dfdg171/dg23/dg17/dfffffffdg15/dfdg23/dfffffdg11/dfffdg50",
  "/bffffdg17/dg170/dg17/bg32/dg41/dg17/dffffffffbfffffbffffffffdg147/dg197/bfffb9g18/dg1",
  "1/bffffbg16/bfffffffdg27/b9fffffbg23/dg119/bg36/bffbg41/bfffffffbfffffbg18/bfffffffdg2",
  "7/bffffffffbffbg19/dg23/dg27/9g23/dg11/bffffbg53/bfffffbbg22/dg224/dfffbffffbbffffbg35",
  "/bg206/dfffffdffbg18/bg13/dfffffffbfffffffffdg25/bfffffffbfffbfffdfff"]

/-- Packed bitset 54 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask54 : Nat := sunMask% [
  "g24/bffbg14/bffbg47/bg14/bffbbg36/bg81/bbffffbbg112/bfffffbg247/ddffffdg36/dg23/dfdg14",
  "/dg23/dg132/dg41/dg25/dfffffffffdg13/dfffffdg11/dfffdg26/bg28/dg17/dfffffffffdg13/dg31",
  "/bg31/bffbg38/dfffffbffbfffffbbg13/bg10/dg17/bfffffbg26/dg32/dffffffffdg17/dffffffffbf",
  "ffffbg143/dg12/dg35/dg28/dg132/9fffb9ffdg14/bg26/dfffffffbfffffffdfdg26/dfffffbbfffbff",
  "fdg14/dg23/dg77/dg140/dg27/bg11/bg19/dg23/dbg26/dg28/dg48/dg35/bfffbbdffffdg12/bffffbg",
  "54/dffffdg16/bbg128/dfff9ffffb9ffffbg35/bffffffffdg74/dg122/dfffffffbbg23/bffffffffdff",
  "fffffbfffffffffdg14/dg10/bg11/bdffdfff"]

/-- Packed bitset 55 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask55 : Nat := sunMask% [
  "7f7fffbfffbfffff7g31/7f7fffbg38/37g13/3ff33g23/7g82/bg11/33ffffbbfff77g41/7g52/7g12/bf",
  "ffffbffff77f7g41/7ff7fffffffffbg29/bff3g20/bffbbg121/7ffff5dffff5ffff7g29/7fdf75g11/dg",
  "10/dg15/7fff7g13/7f75g130/ddffdg23/dg17/dff5fffffdg14/dfdg23/dfffffdg11/dg53/73g42/7ff",
  "f737g11/7g129/dff5g53/bg38/dg17/dffffffffbfffffbg45/dg68/7ffff7g23/dg11/7dff5fffffdfff",
  "ffdg26/7ff77fff7777ffffff7f757g133/1fffb1g18/dg11/bffff37g23/dg27/b3fffffbg22/75g23/df",
  "ffffffff77g16/dg29/77fffffffffdfffffd57fffffff7ff777g10/7g28/7f73ff3fffffffbg30/3ff3ff",
  "fffff3ffff7bg18/bfffffffdg27/bfffffbff9ffbffdffbg13/dg23/d9g10/dg13/bfdg28/dffffffbfff",
  "73g11/bbffffbg24/7fff7fffffbbffff3b3fff7g13/dffffdg122/7g33/7g41/7g23/7fdfffbffff3bfff",
  "fbg53/bffffffffdg35/5g11/557ffffff7ff7f7g40/dfffffdg26/7fffffff757g15/ddfffffdfdffffff",
  "ffdg27/bffffbfffffffffdfbbfffbbg34/bg15/dfff"]

/-- Packed bitset 56 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask56 : Nat := sunMask% [
  "7fffff3fff2fffffeg17/af7fff3fbfffef7fffffff7fffffffffbg37/7f6f3fff2g11/eg18/bfffff3fff",
  "fabffff7bffffeg23/bg30/bffffabffffb3ffffafffffefffffefffffffff7g29/7g13/eg11/eg21/7fff",
  "ff7g13/effffff7ffffeeg22/aaffffbfffffffff7ff6g10/eg27/7fefff7g13/a3bfffbg126/45ffff4g4",
  "1/6ffff7fffdffffffffcffdg15/7f5f7fff5ff5ffdf7f7fff7dg126/dffffeg18/7ffff7ffffffdg10/ed",
  "f7fff7f7fffff5g11/dfffffffffdg13/dfffff5g11/dfffbfff2bg16/ebg10/abffff3bffffffff7fff7f",
  "ffefff7fffbfffffffffeg15/7f6fff7f3fffff7f7fff3bg10/27ffff2g11/eg11/afdfff3fbg10/53ffff",
  "fffffbf9fffedffffefffffffdfffff3fff2fffffbg13/bg10/5fffff1g11/bff7ff3fffffbg11/bff7ffd",
  "g17/dg26/dff7g14/dffffffff3fffffbg17/bg32/dg44/efffff3g12/7ffff7g12/7f7ff7fffffddg11/d",
  "ffff5ff5fffff5g21/dfffff7f7f7g13/7ffff5ffffff7fffff7ffffdffffffff7g20/dg14/7fffff5g29/",
  "7g23/dfff7ffff71fff3fffdfffffffff7ffff3ffffbfdffffbffffffdffff7ffdf7fffffbf9fffbfffdff",
  "fffffffdg16/7fffffb3fff3g12/7ffff65g10/eg12/ddfff7dg22/effffffdg40/65g140/dfffffffffbf",
  "fffbg10/bdbfffeafffffdbfffeg11/acffdg23/dfbbffffbbffffffbfffbg121/bfffaabffffbg12/bfff",
  "fbg10/bfbg27/aeg22/ag11/abg12/5g13/7fffff7fffff7g21/5g13/7fffdg25/7g21/dfdfffffffff9ff",
  "ffbffffffff7ff3bg10/bg11/bffffffff5fffffffff9g31/dfffff5ffffffff7g10/6fffffedffffefff7",
  "f6fff7ff7ffffedfffffdffffef7f7ff7g10/efffffedffffeg21/5f75g14/dfefffffefffffffffdfefff",
  "ffabg11/bfffffdffffebfffffdffdfefffdfag35/bbffffefffffffffdfef"]

/-- Packed bitset 57 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask57 : Nat := sunMask% [
  "7fffff3fff3fffffeg17/bfffff3fbfffef7g17/bg39/6f3fff2g11/eg18/bfffff7ffffbbffff7bffffeg",
  "66/7g10/eg45/7g13/eg11/eg21/7g19/eg35/bbffffbg23/eg29/efff7g13/a3bfffbg126/4dffff4g41/",
  "6g17/cg26/7ff7ffff7fffff7dg126/dffffeg18/7ffff7ffffffdg10/edf7fff7f7fffff7g57/bfff2g18",
  "/bg10/bbffff3bffffffff7fff7fffffff7fffbfffffffffeg21/7f3g11/3g11/77ffff7g25/dfff7g12/7",
  "7g11/dffffdg12/dg40/5fffff5g11/bff7ffffffffbg14/7ffdg17/dg29/7g47/bg77/efffff3g167/dg1",
  "4/7fffff7g57/7ffff71fff3g13/7fffffffffbg13/dffff7g12/9g34/7ffffff3fff3g18/dg24/dffffdg",
  "22/effffffdg40/edg155/bg10/bfbffffafffffdg16/eg29/bbffffbbffffffbfffbg121/bfffaag23/bg",
  "12/bg28/eg22/eg11/abg12/5g19/7fffff7g21/5g13/7fffdg73/7ffbg32/7fffffffffdg46/7g10/7fff",
  "fffdffffffff7fffff7ff7g11/dffffffff7ff7g44/7ff7g138/"]

/-- Packed bitset 58 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask58 : Nat := sunMask% [
  "ffffffbfffbg31/bg65/bfffbg113/bbffffbg372/ddffffdg62/dg29/dffffffffdg162/dg11/dg25/dff",
  "fffffffdg13/dfffffdg11/dg133/bg25/dfffbfbg41/dfffffbfffffffffbg13/bg10/dg17/bfffffbg68",
  "/dg17/dffffffffbg149/ddg11/dffffdg30/dg28/dg17/dg29/dg74/dfffffffff9fffbfffdg14/bfffff",
  "fdffffbffffffdfffffffdg17/dg33/bfffbg18/dg23/dfffffdg71/dg140/dg25/bfbg11/bg19/dg23/df",
  "bg139/bfffbbg18/bffffbg10/bg65/bbg12/dg113/dfdfffffffff9g17/bg22/bffffffffdg41/dfffffd",
  "g149/dfffffffbbg23/bffffffffdfffffffbg35/bg15/dfff"]

/-- Packed bitset 59 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask59 : Nat := sunMask% [
  "7fffff3fff3fffffeg23/7fbfffef7g17/bg39/7f3fff2g11/eg24/7g10/7fffffeg59/affffff7g10/eg4",
  "5/7g25/eg21/7g19/eg246/4dffffcg41/6ffff7fffdffffffffcffdg31/7fffff7dg150/7g11/dg11/df7",
  "fff7f7fffff7g11/dg23/dg17/dfffbfffeg17/eg17/7fffffffff7fff7fffefff7fffbfffffffffeg17/e",
  "fff7f7fffff7f7fff7g11/37ffff3g25/dfff3fbg10/73fffffffffbf9g17/dg15/bg13/bg10/5g17/bff7",
  "ff3g20/7g20/dg26/dg17/dffffffffbg23/bg32/dg44/efffffbg12/7ffff7g12/7f7ff7ffffffdg11/df",
  "fff5ffffffff5g21/dg23/7ffff5g47/dg14/7fffff5g53/dfff7ffff7ffff3g13/7ffff3ffffffdffffbf",
  "fffffdffff7ffdf7g11/bg30/7ffffff3fff3g18/dg29/dg29/dg40/edg140/dg25/bfbg31/dg23/dfbg13",
  "/bfffbg121/bfffaag18/bffffbg10/bg29/aeg22/eg11/abg12/5g19/7fffff7g35/7g53/dg23/7ff7g32",
  "/5fffffffffdg31/dg14/7g10/7g17/7g30/7g47/7g138/"]

/-- Packed bitset 60 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask60 : Nat := sunMask% [
  "7fffff3fff2fffffeg19/7fff7fbfffef7fffffff7g49/6f3fff2g11/eg18/bfffff3g10/7fffffeg59/ab",
  "fffff7ffffefffffefffffeg39/7g13/eg11/eg21/7g26/7ffffeg29/bfffffffff7g13/eg29/efff7g13/",
  "afbfffbg126/45ffff4g46/7g15/dg31/7f7ffffdg131/eg18/7ffff7ffffffdg10/edf7fff7f7g17/dfff",
  "ffffffdg13/dg17/dfffffffeg17/eg17/7fffffffff7fffffffeg17/eg21/7f7g11/7g11/7fffff7g25/d",
  "fff7g43/dg40/5fffff7g11/bff7ffbg20/7g47/dg17/dg32/bg77/eg143/dffffffff7g20/dg14/7g59/d",
  "fff7fffff1fff3g13/7g11/dg11/dfffffffdf7g15/dg26/7ffffff3fff3g17/edg29/dg22/eg47/edg140",
  "/dg25/bfbg11/bg19/dg23/dfbg139/bfffbbg18/bffffbg10/bfbg51/eg11/abg12/5g13/7fffff7fffff",
  "7g21/5g65/dfdg23/7ff3bg22/bffffffff5g41/dg14/7g10/6fffffedffffefff7f7fff7ff7g16/efff7g",
  "13/eg33/5f75g22/efffffffffdfefffffabg22/ebffffffffdfefffffag35/bbffffefffffffffdfef"]

/-- Packed bitset 61 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask61 : Nat := sunMask% [
  "effeef2ff62faf6f6fffffff6ff2ffafefag13/6f7fffaf6f7fffffffafeeefffffffff6f3f6ffa2feff27",
  "g13/2ff72fffffffefffefffffffbfff77ffffffeff6a7bfffbg13/aff3ffefef77ffffffbffbg14/effe7",
  "7afffeffff33fffffffafe327g10/efffc06fffff6fffffffff40eg16/46g16/eeg11/efff4g17/517fffc",
  "57fff63ffff6affeffeefafe2a7afeff7ffffffefebafafefeg12/7ef7fffef7fe7affeefffeeg10/6fa7a",
  "ffbefaff2efff7fbfaffeafffffffbf7bbg123/dffcffffff6fef76g24/dffd754f75ff6fff74fffdfccfe",
  "cfeffdffdffffff6fff7e6ffc7fffd7f5ff557f6f65fdff4g123/dfddfdcfcdffcffffeffffff6fc5f6dff",
  "ffdffffffdff5fedff5ff7fdff54ffdfcdfddffdfeffcffcff54ffffe6ffdffffdffdffd5g14/effeaf6fe",
  "2a6g12/6f62a6efefag10/2e6ff73ff6fef66fffeefefeafeffefeeffefaf7fff367ffe6fff7337fffffff",
  "fe337g126/efdeec0ffaf64f4f6fffffff6f6ff7ffefbeffffff9ffb6fff7bffff5f7fffffff8ffafedfff",
  "edffff7d1ffb3fafffffff5f75affffeffffff3f4aafffffbfffecbfffffeeffffffffdfeeg15/4fffffdf",
  "fffff66fffceeffffffffcffeff5f37fffc26fffeefffffffff64feg252/dffffd1fff379fff77ffffff7f",
  "ffffdfffbdffffffbffff75fffff7fff755fffff9fffffdfffffffff373g15/b7bfffff3fff3d9fffbfffd",
  "ffdffc565ff6g11/47e7ffefedfffffffff565ff75g11/de5ffcdeg12/dfffd6ffff56fffffffff456fff4",
  "565ffffffeffeeeffffffffef76g12/efefag10/6763ff3ffafffeeafffaeefefeeg10/e7ffffff2ff66ff",
  "ff7f7ffe62efff3273febffffdfffafc8ffafcfffffffffeg17/bff8ffaff9ffafffffaffffffffaffffdf",
  "ffffffffaff8g10/d9ffeffdffefcg13/acdfffecffffeeffffffefffbfffffbdffffff9fff771fffff2ff",
  "fe61fffb79fffeeg10/250fff2f7fff6fffff35afff2e2fff671fffefbfffbf8ffbfdg15/dfe8ffffcffff",
  "ffdffffdffffffaffffdafffaf8ff9fefffffdffffed8fffeefffdeg27/dfffffdfff6f7ffeffffff7f5ff",
  "fefeg14/e6f7fff6f6ffe7g13/effefffffdfffffeg18/efefff7f5fffbfdfffbfd1f7g14/59ffbg14/3ff",
  "fff9g11/df79ff9g17/bffbff3ffffdg11/5ff7ffffffcfdcff6feee6ff4fe6ffffff7ffff7efefeefffff",
  "ffffeefffffff7f6fffcffcffeffeeedfcfecffffff4ffc66ffffffff7575ef446efff57fffffff9fddad8",
  "fc8bd9fcfefffffffefc8af8fffefffffffbffaefffffffffcfed8fffadg16/efaff9afaffbefffd9bdefd",
  "cefffffffffc8ef"]

/-- Packed bitset 62 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask62 : Nat := sunMask% [
  "ffffff3fff3g13/7ff7ffbfffbg13/7f7fffff7f7fffffffbg17/7g23/3fff3g58/3g58/eg17/e07g15/60",
  "g17/6g17/eg34/71g10/6fffff6g17/efffffffffefebffbg17/ef7fffef7ffffffeefffeeg14/efffefaf",
  "faffff7fbg13/bf7bbg135/eg27/dfffff5f75g14/cfffffffdfffffffff6fff7feffefffff7fffff7ff6f",
  "6g129/dg23/eg17/dfffffdfffff7g29/4fffffeg55/76g17/2ffff73ff7ffffffffeffeffag14/7fff7ff",
  "fffffff777g11/7g130/eef1ffeffffffefffffff7f6fffffffbfffffff9fffefff7bg14/9ffag14/3ffb3",
  "fffffffff7f7g16/aag361/dfffff1fff3g13/7fffffffffbg13/dfffff7fff7fffffff9g17/3g15/bffff",
  "fff3fff3g16/56fffeg11/c7g23/5g12/efffcdg18/6g16/7ffffdf7g133/effcffffcg30/effefffffeg1",
  "4/effffdfffffffffeffdg11/dfffffdg268/7g11/7g23/7fffff7g59/7g48/7fffff9g14/9ff9g17/bffb",
  "g19/5fffffffffcffcff6fefefff4fffffffff7g20/eeg16/eg10/dfffffffff6fff6fffffffff757ffffc",
  "ffffff7fffffff9ffdafefeeffffcfffffffffefc8ffbg11/bffaefffffffffefefffffeg19/afffffaffb",
  "fffff9bffffeg10/efef"]

/-- Packed bitset 63 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask63 : Nat := sunMask% [
  "ffffff3fff3fffff7fffffff7ffbg20/7f7fffbg32/bfffff37g13/7fff3g23/77g10/b7g69/3g12/37g16",
  "/7fffff7g28/77g51/7fffffff7g30/7fffffffffbbg18/7ff7fffffffffbg23/bfffffbff3g20/bffbbg1",
  "23/dffdg10/77g28/77df75g11/dg10/dg15/7fff7ffff7f5ffffff7f7g129/dfdffddg17/7ffff7dffffd",
  "g12/dg23/dg17/7g10/dffdg39/7f7bg22/73g42/7fff7f7g11/7g132/dfffff7g17/7g450/dfffff1fff3",
  "7fffff7g24/bffff77g23/dg27/b7ffffff3fff3fdfffbg11/75ff7g11/7ffffffffdfffffffff777ff75g",
  "11/dg29/77fffffffff55ffffdf77g22/77g27/7773ff3ffbg35/3ff7fffffff7fff77g15/dfffbfffffff",
  "dg27/bffbffbff9ffbfffffbg13/dfffffffffbffbg11/9fffffdffffdg13/bfdg28/dffffffbfff77ffff",
  "ffbfffffbfffbg19/bfffff7fff7fffffbdffff7f3fff771g11/dffffdg110/dg11/7g11/7g95/dfffbfff",
  "f7g33/7fffffdg11/dg26/bff3g16/5ff7ffffffffddfffffff7ff5ff7ffffff7ffff7g33/dg34/757fff5",
  "57g13/bffdbdbfffbfffdg27/bg17/bfffbg19/bg14/dbffffdg11/dff"]

/-- Packed bitset 64 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask64 : Nat := sunMask% [
  "ffffff2ffe3fffefffffffff7ffbffbg17/6f7fffef6g27/effbffeffeg14/2fff3g11/eg23/b7ffffbg16",
  "/bg37/7fffffffffbg10/ef77g10/eg22/bg36/eg11/eg21/75g10/effffffbfffffeg23/bbfbg17/ef7ff",
  "feffffffffeeg19/afffffaffaefff7fbg13/bffbbg123/dffcg42/4f75ffffff7ffffdfeffffffffdffff",
  "fffffeffffeeffcfffff7f5fff77f7f6ffdg129/dfffffdg14/7ffff7g17/edff7ff7ffffffffdfeg18/df",
  "ffffeffdg11/5g18/eg22/bg22/73ff7fefeffffeefffffffffefeg12/effffffff777g11/7g129/dffcff",
  "fff6ff4g11/7g23/7g47/7g17/dg12/cg35/eg17/cfeg21/df6fffeg11/4feg252/dfffff1fff37g12/7ff",
  "fffffffbg13/dfffffffff7g41/b7ffffff3fff3g16/d65ffeg49/e7g27/dg10/d5ffffdf75g132/effcff",
  "ffcg27/bffaffaffbffag19/dg24/9fffffdg134/bfffbfbffbg74/bfffffffffeg27/dg11/7g11/7g20/e",
  "6g25/eg14/eg18/efefff7fdg30/bg23/9g38/bffbg16/5ff7ffffffffdcffefffefff4fffffffff7ffff7",
  "g15/eefffffff7f6ffffffcg10/cfffffffffeffdf7ffffffff7575g18/bfdfafffffffffcfeg25/bfffef",
  "ffffffffcfefffffadg18/ag15/bfffdfefffffffffdfef"]

/-- Packed bitset 65 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask65 : Nat := sunMask% [
  "ffffff7ff7ffff7f7fffffff7ffbffbfffbg13/7f7fffbf7f7g23/7ffffbbg43/bffff7ffffffeffff7bg2",
  "3/efeff7g24/eg14/7ffffffffefeg17/c07fffff7fffffffff48g17/4g17/eg16/5g19/7fffcg11/7bg14",
  "/efefffffffffefebafbg17/efffffefffefaffeeg19/affbeg25/bffbbg126/cffffff6fef76g24/dffd7",
  "5df75ffffff74fffdfeffffffffdffdg12/effffffff7g10/efffff7g123/dffffdefffffdg11/effff6df",
  "fffdg11/edg10/54ffffeg11/cfffffdffffffeg53/6f7afeg15/6feff73ff7ffffefffeg13/eg11/eg10/",
  "7g143/ec5ffff6cfff6fffffff6ffff7g12/9fff6g35/7dbfffbfafffffffff77fffffeffffffbfffag361",
  "/dfffff5fff7f9ffff7ffffff7fffffffffbdffffffbffff75fffff7fff755g21/77g16/b7g12/dfffbfff",
  "ffffffc567ff6g11/4feg16/5f7ff75g13/7g22/eg15/c7ffffdg23/ef76g16/bg10/e76bff3ffafffeeg2",
  "3/7ffffffaffefffffff7fffefeffffeg13/efdcffefcg30/cffffffffefffffeg13/dfffffffffeg14/df",
  "ffffdg18/bfdfffefffffefffffffefffffffffbfffffff9fff7f1fffff2fffef1fffbg17/7fafffag11/b",
  "fffffffefffef9fffefffffffcg53/eg23/eg43/dfffff7ffeffffffff7g23/7fffff6ffeg17/efffffdff",
  "fffeg20/efffff7g11/d3f7g14/7g18/7fffffdg11/df7g24/bg19/dg12/cff6feee7ff4ff7ffffff7g20/",
  "eefffffff7f6fffeffcg12/edg21/57fffccg14/9ffdffffeaff9fcg11/c8ffdg11/bffag10/effddg23/b",
  "ffbfffffbfffff9ffffdeg11/8ff"]

/-- Packed bitset 66 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask66 : Nat := sunMask% [
  "fcfedff812ffff5fdffffffff8125ff8f25ffff25ffcbf5fff9edfff325ffe327ff89adfff1f5fff535ffa",
  "72fffe327ffff25ffffffffc1ffff8327ff8ff8ff99fccf9ff8ff99f9df8df9cfdffccg19/cffccfc9f9ff",
  "89f8cf89f8effbf8cfaffaeg10/aeffffffff9ffcfcffccf8fadef88adcfdcfdefbbfbff88abcf8aa9cfff",
  "b9cf8aafcfabfbef8aa9cff8a9efffffffc8f9cff8b9cfafafefd9b9dffff9eff8afefcdefef8aadefffba",
  "efc8accfd8f8efd9f9dfc8a8cfcfbcefffafcfcfaccfc9e9cfceecffc8a8eff8a8cfc8f8cff9b8cffabaef",
  "cfadcfffffffdcefcffdbfdfeaaccfafaaef3737fffefeef33fbff22226f222f6fff2f6f22266f37666fa2",
  "a26f62626faaaaef22f26ff3337f22226f63ff6fff26ffbaafef6a2f6fa2266fefefcffffffff6f67fddfd",
  "dff5f55f46e44ffffffff6e45f55e44f4fe44f44f46fcfeccf54f44ff4f44f6fe66ff5f54ffff66f5def4f",
  "44ef4fc6e44fafaaff202cfff4feff31f9ff2028ff2228ffff6fff2a2cff236aff2f28ff646cffa9fafff1",
  "f8ffffffff666eff6369fffff8ff393fff606fffa22cff8ff8cf01f44f9ff16f15ff5f99f8cf13f04ffffc",
  "cff3fccf11f15f13f44f41f46f9ff8cf01ff4ff3f05f27f26f41f14ffff04f19ff6f61ff4f83f44fafaaef",
  "36266ff2f26f33f37f22226f22226fff2aefa666ff23626f22626fffffffeaaaef22ff6g13/63236fff2a6",
  "f3f3f7f622f6fe2266fffffff5fbddfdff9ff5ff95f5ff95f5f395fff395f5fbd5f5ff95fdf395f5f7d7ff",
  "fffffdffd5fffb9df7f3b7f7f39ffff395f7f3f7fff3f5fdf3d5f9fb9df3fb55f9ff17f1ff15f1ff15f3fb",
  "37fffbfdf1fb55f1ff1df1fb1df5fb17f9ff9df1ff9fffff1df3fb37f5fb15fffb15f1fbf5fffffffdffdd",
  "fafaaff00265f9ff27f19fb5f7577g10/a65fffffff01e2ff022fdf5133ff88aadf10ff5ff5775f67667f4",
  "1235fff225f182f5f446f5fcf6fffffffff582c6f90f4ff11f55f3825df12244fff264f12244ff1755f9aa",
  "ccf50246f9dbddf10f44fffffff72266ff565ffff254f18ff4fdcffcf92644ffff8cf44f44f91f17f13f15",
  "f00f04f46f44ffff36f86f44f81f04f03f04f40f06f88f8cf28f04ff9f24f6af26f41f14ffff05f5cff4f4",
  "0ff4f93f5ffafaccf4565ff95f46f55f55f04a04f66226fffa0ff262f6f0d604fffffffc4206f8cf8cf05f",
  "15ff4304f2662eg10/05f5c2f4fccffcf8fecff8fadcf40244f90f4ef11f55f00244f022c4fff644ffffff",
  "ff1644f822ccf62a66f8cecff1ff44ff0364f22266f41255fffa44fffffff722f6fa2f66fffbfffbff77fb",
  "bf37ff3ff7f22227f7f22ffff227f6fe67f23627f23227f62f27faaeaff62f27ff232ff23227f632b7fff2",
  "fffff2f7f6a2f7fb3377fcfeccfc564cffff4fff5f55fc4644fe6666fffffffc6e44fef666fce6f6fe7676",
  "fececffc4f44ff47f4fffffffc5654fff664fdc7f5fc46f4fc6ff4fbfb9ff2024ffb2faffb9f9ffa02fff3",
  "230fffff0ffaaaeffa360ff2220ff6022ffb9bfff20f0fff430ff2222ff6121ffff20ff3cafff6a6fffb33",
  "5ff8fa8cf06a44ff4ff6f15f17fffffffafaaefffb8ff1fa55f85e04fffffffe4a06f9dbfdf26f26ff4b84",
  "f26a27f45a14ffffffffcaf4f44af4f86a44g121/8fafcf00efcf90ff6f33ff5f403f4f6a2f4fff6f4fc66",
  "f4f2f6f4fffffff402f6f88afcf00ff4ff03f4fffffff412f4fff2f4f98ffcfc02f5fa26f6g121/9fa9df2",
  "0254ff2f36f11f15f30216f02214fff616f02354f0f6f4f46654fffffff88a9cf18f14ff0314f22f36f456",
  "5ffff214f182f4f402f4f82255"]

/-- Packed bitset 67 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask67 : Nat := sunMask% [
  "fcfedff812ffff5f5ffffffff8125ff8f25ffff25ff83f5fff9edfff325ffe327ff89adfff1f5fff135ffa",
  "32fffe327ffff25ffffffffc1ffff8327ff8ff8ff99fccf9ff8ff99f9df89f9cfdffccg19/cffccfc9f9ff",
  "89f8cf89f8eff9f8cfaffaeg10/aeffffffff9ffcfcffccf8fa9ef88adcfdcfdefbbfbff88abcf8aa9cfff",
  "b9cf8aafcfabfbef8aa9cff8a9efffffff88f9cff8b9cfafafefd9b9dffff9eff8afefcdefef8aadefffba",
  "efc8accfd8f8efd9f9dfc8a8cfcbb8efffafcfcfaccfc9e9cfceecffc8a8eff8a8cfc8f8cff9b8cffabaef",
  "cfa9cfffffffdcefcff9bfdfcaaccfafaaef33377ffefeef33f37f22226f222f6fff2f6f22266f33626f22",
  "226f62226faaaaef22f26ff3337f22226f63ff6fff22ffbaafef622f6fa2266fcfefcffffffff6f67fddfd",
  "dff5f55f46e44ffffffff6e45f55e44f4fe44f44f46fcfeccf54f44ff4f44f6fe66ff5f54ffff66f5def4f",
  "44ef4fc6e44fafaaff202cfff4fcff31f9ff2028ff2228ffff6fff222cff236aff2f28ff646cffa9fafff1",
  "f8ffffffff666eff6129fffff8ff393fff602fffa22cff8ff8cf01f44f9ff16f11ff5f99f8cf13f04ffff8",
  "cff3f44f11f15f13f04f41f06f9ff8cf01ff4ff1f05f23f26f41f14ffff04f19ff6f41ff4f83f44fafaaef",
  "32266fb2f26f33f37f22226f22226fff226f2226ff23626f22226fffffffaaaaef22ff6g13/63236fff226",
  "f3f3f7f622f6fa2266fffffff5f3d5fdff9ff5ff95f5ff95f5f395fff395f5f3d5f5ff95f5f395f5f7d7ff",
  "fffff5ff95fffb9df7f3b7f5f39ffff395f7f3f7fff3f5fdf3d5f9fb9df1fb55f9ff17f1ff15f1fb15f3fb",
  "37fffbfdf1fb55f1ff15f1fb15f5fb17f9ff9df1ff1fffff15f3fb37f5fb15fffb15f1fbf5fffffffdffdd",
  "f8faaff00265f9ff27f11f35f5577g10/225fffffff0162ff022f5f51337f88aadf10ff5ff5775f67667f4",
  "1235fff225f182f5f446f5fcf6fffffffff10246f90f4ff11f55f10255f12244fff264f12244ff1755f9aa",
  "ccf50246f99bddf10f44fffffff32266ff565ffff254f18ff4fdcffcf92244ffff8cf44f44f91f17f11f15",
  "f00f04f46f44ffff36f02f44f01f04f03f04f40f06f88f8cf00f04ff1f24f22f26f41f14ffff05f18ff4f4",
  "0ff4f93f5ff8fa8cf4565ff95f06f55f55f04204f26226fff20ff262f6f05604fffffff44206f8cf8cf05f",
  "15ff4304f26226g10/05f1c2f4fccffcf8facff8fadcf00244f90f46f11f55f00244f02244fff644ffffff",
  "ff1644f02244f62266f88acff1ff44ff0364f22266f41255fff244fffffff722f6fa2f66fbfbfff3ff77fb",
  "3f37ff3ff7f22227f3f22ffff227f6f667f23627f23227f62f27faaaaff22f27ff232ff23227f63237fff2",
  "f7fff2f7f622f7fb3377fcfeccfc5644fdff4fff5f55fc4644fe6666fffffffc6644fe7666fc66f6fe7676",
  "fccecffc4f44ff47f4fffffffc5654fff664fdc7f5fc46f4fc6ff4fbfb9ff2024ffb2f2ffb9f9ff202fff3",
  "230fffff0ffaaaeff2160ff2220ff6022ffb9bfff20f0fff030ff2222ff6121ffff20ff382fff622fffb33",
  "5ff8fa8cf04a44ff4ff6f15f17fffffffafaaefffb8ff1fa55f05e04fffffff44a06f9dbfdf26f26ff4b04",
  "f26a27f45a14ffffffffcaf4f44af4f86a44g121/8fafcf002f4f90ff6f11ff5f003f4f022f4fff2f4f466",
  "f4f0f6f4fffffff402f6f88afcf00ff4ff03f4fffffff412f4fff2f4f98ffcf402f5fa22f6g121/9fa9df0",
  "0254fb2f36f11f15f10216f02214fff216f02354f0f6f4f46654fffffff88a9cf10f14ff0314f22f36f456",
  "5ffff214f182f4f402f4f82255"]

/-- Packed bitset 68 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask68 : Nat := sunMask% [
  "ffffffffdfffffdfdg33/bg12/7fff99fffffdfffffffdg10/77g15/dfffff3f7fffffdfffdfdffdg11/dd",
  "ffffdffddg23/cfffffffddffffddg38/effffdcffffdfffdffffdcfdefbbfbffabebff8bfdcfffffffcfe",
  "fcfabfffffffbefffefefffffffcfffcff9fdg22/efefcdffeffafdeg10/dfffdf9effbffdfc9ffdg13/df",
  "ffdfedfffffefefffffffffceeefc8ffcff9fddffag16/ddffdffdfffffbfccfffffff7f7ffffeffef33ff",
  "ffabebffa2ff6fffffffff7ffff77ffff2f36g13/2aff6ff3777ffeefff6fff6g20/2f76g128/57dfffcfe",
  "ff7ff9fff36eff33fdffffffff7f7fff27g10/6f6fffa9fafff9g11/eefff6fefffffffff397ffffag137/",
  "7f7fffffbff33fb7f63f37f6bf7g10/eg10/7f76ffffffffbebff7fff6g16/37fffffff3fff7ffbfffff3f",
  "f7g16/bffffff7g10/bg23/b7fff7f7g53/7ffffddf7fffffbfffff9fff5f1fff5f3ff37fffffffdfffdfb",
  "g15/7f9ffbff1ffffffff5dfffffff5fff5g277/bfffffb3fb7ffff77ffff77g14/7fffff7f37f7fffffbb",
  "fbff3bff7ffbfffffbfffffffbffffffff7fff7ffbg13/ddf7d7fff9fffef5fff5f1fe2ff7ef26fffffff7",
  "fffeffd7g15/9cfaff1dff5ffdf55ffeffeg13/5fff4g16/ddff7fdffdcfcefd7fd5fffffffc7ff4g14/57",
  "ffff6feff6fefefcceeff5fff5ff77f5ffeefefffff5g34/7ffbffbg17/2g14/237ffffbfeffffff7ffffa",
  "ff6fff7ff777ffffffff6f6b7g13/eafffff7f77ffffddffdfdg11/d5ffffffff6f7g14/effffffeff6fef",
  "7ffffcefffeeff6fff7f5fffffffff654fffffffddffdfccffeg10/dff75f5ffbffbffbbf9fff3ffffb3f5",
  "g14/b77ffff7ffff7f7fffffffff39fffffffdg20/3dfffffbfffff3fffffffddffff5fffdffeff7fd7g11",
  "/eg14/5g14/7ffffffffeff6ffdfdg10/e77g17/eff6f5g126/df77ffffdcffff77ff5f4fff5f6eff7ffff",
  "fffcfffdf6f7fffffffffef7f7fceffff4effdg13/4fff5g13/eefffff6ff7g128/7f7fffefbffffffffbf",
  "ebff7ff3efffffff6f7fff2f7ffff6f7eg13/3ffffff777fffeffefef67ffffffffbe6g12/7f"]

/-- Packed bitset 69 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask69 : Nat := sunMask% [
  "g67/bg65/dg11/dfffffdfffdg23/efffffffdg243/eg47/eg17/efffffffafffffafffeg37/7fffeg13/6",
  "g179/7g17/3g17/bg23/7g173/eg33/eg17/6g17/7fffffff3fff7g137/df7g17/5fff5f7g11/dg29/7fff",
  "ffffffdfffffff5fff5g293/7fffff7g23/7g13/7fff7g29/7g17/df7fffff9fffefffffff1fffff7fff7g",
  "11/eg19/9fffff3fff7fffff5g19/5fff7g17/dfffffffdfffeg17/5g31/dfffff7fff7fffff5fffffefff",
  "ff5g149/dg43/efffffffff6g23/5g11/4fffffffdfffdfcg23/bg17/bg17/bg23/3g299/dg11/4fff5f6f",
  "ff7g11/df7g17/dfffff7g17/4fff5g13/efffffffff7g151/7fffefffffffefffff2g23/3g15/efeg11/b",
  "g16/"]

/-- Packed bitset 70 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask70 : Nat := sunMask% [
  "ffffffffdfffffdfdg33/bg12/7fff9dg13/dg11/7g15/dg13/dffffffffdg11/dfffffdffddg32/dffffd",
  "g39/eg10/dg11/deffffbg12/eg11/eg11/efffffeg16/dg24/eg11/eg14/dg11/bg41/cg11/9g35/bg10/",
  "7f7ffffeffeffffffffbfbfff2ff6g14/77g22/afffff3777fffffff7g156/57dfffcfefffffffffbfeff3",
  "3fdg10/7fff37g17/dfafff9g28/397ffffag151/b7ffbf37ffff7g24/eg10/bg23/37g14/bfffffbg128/",
  "df7g11/bfff5f1fff5f3ff7g14/bg15/7f9fffff9ffffffff5dfffffff5fff5g277/bfffffbfff7fffff7f",
  "fff77g31/bffbffbbg28/7ffffffbg13/dff7f7fffdfffff7fffff1ff7ff7ef3g16/7g15/9cfbff9dfffff",
  "ff7g20/5g20/ddff7g13/d5ffffffff7ff4g14/77fffffffff7fffeffcg11/77f5fffffefffff5g37/bffb",
  "g17/2g14/77g14/7ffffafffffffff7f7ffffffff7ffbg15/affffffff7ffffdg18/dffffffff6f7g24/ef",
  "fffffffcg12/7fdg11/cfffffffddffdfdcffeg10/dff75f5ffbfffffbffdfffbffffbbfdg14/b7g10/7f7",
  "fffffffffbffffffffdg21/dfffffbfffffbfffffffddffff5fffdffefffff7g11/eg44/dfdg11/77g20/e",
  "fdg126/dff7ffffdcffff7fff5f5fff5f7g17/7f7g11/7fffdeffffdeg16/5fff5g14/efffffeff7g128/7",
  "g26/eg15/7fffffffeg20/77fffffffeg15/7g14/"]

/-- Packed bitset 71 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask71 : Nat := sunMask% [
  "ffffffffdg41/bg12/7fffb9fffffdg18/7g16/dfffff3g16/dg11/ddffffdfffdg23/cfffffffddffffdg",
  "59/dcffeg13/9bffcfffffffffefeg11/efffefffffffffdfffcff9g24/efefcdfffffeffeg25/ebg41/ee",
  "g10/bg35/bg10/7ffffffeffefffffffefefffa2g12/7ffff77g21/7eff6ff37f7fffefff6fff7g152/57f",
  "fffdg11/37ffff7g12/7fff37g12/7fffb9fffff9g28/397g142/7g16/ebg18/eg13/effffffffbeffffff",
  "f6g17/7g23/7g125/df7g17/1fff5f3fff7g13/bg17/9fffff1fffffffffdfffffff5fff5g389/df7d7fff",
  "9fffefffffff1fffff7fff7g11/effd7g15/9cffff3dff5fffff7g23/6g17/dff7fffffcffeg14/7ff5g14",
  "/57g11/efffecefff7fff5ff77f5fffefefffff5g149/dg43/efffffffffefff7ffffeeffffeffefff7fdg",
  "19/dfffdfcg18/5ffffbg12/3ffffb3g16/b7g12/7fffffffff3g30/dg11/bg17/dg35/dg42/eg22/eg128",
  "/df77g16/4fff5f7g17/7f7g11/7fffdfffff7eg16/4fff5g13/eeg137/7g22/7fffeg13/2f7g28/77ffff",
  "fffefef6g11/6g14/"]

/-- Packed bitset 72 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask72 : Nat := sunMask% [
  "g67/bg14/dg11/7g38/dg11/dfffffdfffdg77/efffffcg136/9ffffffdg47/eg10/ddg19/dfffdg10/ccg",
  "17/efbffffffffbffbfff6g23/eg13/bffffffff7ffffffff7fffeg154/dfffffeff7ffffffffeff3ffdg1",
  "4/3g17/bffag188/bffb7ffffbg30/eg10/bg23/37g149/df7g17/1fff5f3ff7g14/bg17/9fffff3ffffff",
  "ff7ffffffff5fff5g277/bfffffbfffffffff7ffff77g25/7fffffbffbff3g29/7g20/dff7fffffdfffff7",
  "fffff1ffbff7ff3g32/9ffbff3ffffffff5g20/5g20/ddg16/dffffffffdfff4g25/7fffffdfffff7fffff",
  "ffff5fffffefffff5g148/ddg17/dg10/7g24/eg23/dg10/5cfffffffdfffdfffffeg10/dff7ff5ffbffff",
  "fbff9ffffffffbffdg14/bg11/7g11/3ffffffffdg41/dfffffdg11/dg95/dg126/dfffffffdfffffffff5",
  "f5fff5f7g17/7g17/dfffff7g17/5fff5g23/7g151/7fffeg13/3fffffffffeg29/eg13/bg16/"]

/-- Packed bitset 73 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask73 : Nat := sunMask% [
  "fffffffddfffff7fdffffffff9ffdff9ff5ffff75fffbf7fff9fffffbfdffffbg17/bfffbfbffff337g15/",
  "7fffffb3fffbffbffddfdfffffdffffffff9ff9dfdffddg28/dffffffffbffbg41/ddfffffffdfffffdffd",
  "g15/bbbffffbddfffbfffffffffdff9dffbbdfffffffffbfbffffffdfffbfffdbbbdfffffffffbg10/bg14",
  "/dfdg11/dfffdg15/bfffd9ffffdfffffdbbg16/9bfdfffbfffffbg22/bbfffffffff7f77g17/3ff733f7f",
  "ff3f7ff3377ffffffffbfffffbg11/3f3fff3337g20/bbfff7fff7g20/7f77g10/d7f77f77ffffffff7f57",
  "f55g13/dg11/7fffff5g20/5dffff55ff7ffffd7fffffff7f7g15/7fffff7f3fffff7fffff7fff7g43/7ff",
  "fffffff7fbfff7g11/bffbff5fff5fdff57fffffff9fffdff7ffdffffdfffffdffffffffdbfdfffffdffff",
  "ffffbbfffffffddfffffff53f37g13/77ff7ffbfd5ffffbfffffffff7ff7g10/37fff377fff7ffff77g10/",
  "bfbg15/3g17/3337g14/7ff7fff3fffffffffdffdffdffdffffffff5ff9ffff3fffff3dffffffffdfffffd",
  "ff9g23/dffffbfff7f7g11/bg12/dffbffffffff55fdff57fffffff1ff15f3fbg11/bdff3ffffffffbdfff",
  "bg12/bfffff1dfbfbfff5fb35fffffffffbg12/dfffffbfffdffdffff7ffffffff7ff7g12/dfffffffb1ff",
  "fffbfffffbg10/b7fffff5775fffffff71735g13/75ff7g34/dfffffdffffbffffbbdfffffffffbfffffbf",
  "dfffffffffbg52/dfff5fd5ff7g11/5fffff7fffff7ff7g10/dffffffbg10/bbfffff9ff5fffffff53ff5f",
  "ffffffdfffff55ff7ffbg12/75fff7g17/733fffff5fff73fffff7g11/bdfffffffff7f3fff73g23/bg22/",
  "dff7g19/bbbfffffff7ffffffff17ffffbffffffbfffffffffbffffff13f7fffbfffffbf7g17/7g22/77ff",
  "fffffbff3ff7f33g11/77fb37ffffbfbfffbg11/3f3ffffffffbfbfff737bg14/7fff7ffb3f7ffffffffd7",
  "5dffff7g15/777g16/7fffdg18/7f7fff57fffffffffd57fdfffffffddffdfd5g10/bfffff7ffffff7g10/",
  "bffffffbbg15/b3g11/bbfffffffffb7ffffffbfffbfbg17/bg10/bbg12/55g28/dfffff57ffdg13/dg15/",
  "dg11/5f75ffffffffdffdg139/5dffffddg10/5fff5f7f7g10/7ff7f7f7fffffffffdg12/7fffffdffdfff",
  "ffff55ff5g14/5ff7fff7f7g134/7g17/77fffff7ffff7g35/77g10/dg11/dfffff7fffffffff"]

/-- Packed bitset 74 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask74 : Nat := sunMask% [
  "ffffffffdfffffffdg33/bfffffbg24/bg11/77g15/7g25/dffffffffdffdffdffddg82/ddg16/dg16/bg1",
  "1/bg13/dfffbg19/dg21/bg27/dg31/bffffbg10/dbg17/9bfffffbg28/bg12/77g21/33f7fffffffff3g1",
  "0/bfffffbg11/3f7fff3337g20/bbg143/7g21/7f3g11/7fff7g55/bg18/bffffffffdffdffffffffbffff",
  "fffffdg37/bffffffffddfffffff5ff77g22/d5ffffbg23/37ffff7g21/bg35/3f37g14/7ff7g136/5dg13",
  "/1ff55f7g17/bg32/1dfbfffff5fff5g28/bfffdffdg13/7ff7g20/b3fffffbg34/71735g13/75ff7g34/d",
  "fffffdg10/bg10/bfffffbg11/bg58/ddg14/5fffff7g26/bg10/bbfffffdffdfffffff5fff5fffffffdff",
  "fff55g18/75g22/33g10/3fffff7g29/bg23/bg22/dg41/77g28/77f7g11/7g17/7g31/bff3ffffb3g15/7",
  "7ffffbfffffbg24/bfff737bg14/7fff7ffb3f7ffffffffdfddg20/777g16/7g22/7f7fff57g10/57fdfff",
  "ffffddffdfd5g16/7g17/bffffffbg16/b7g22/b7ffffffbfffbfbg17/bg10/bbg12/5dg68/dg11/7f77g1",
  "51/7dffffddg10/5fff5f7f7g15/7f7g22/7g16/55ff5g176/77g46/77g10/dg11/dg15/"]

/-- Packed bitset 75 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask75 : Nat := sunMask% [
  "g16/dffffffffdffdffdffdg113/bg104/dg25/bdffffbg13/dfffbg19/dfffbfffdfffdfffffffffbg27/",
  "dg11/dg19/bffffdg10/dg19/bfffffbg180/dg20/ddg31/dg27/dfffffffdg106/bg15/bg11/dffdfffff",
  "fff9g56/dffffffffdg26/dg29/bg212/bg11/dffdffffffffdff9dg29/dg22/9dfbg32/dg50/bg98/dfff",
  "ffdffffbg234/bfffffdg22/bg17/bg23/bg45/bg18/dg12/bg23/bg57/bffbfffffbg14/bg35/bfbg123/",
  "ddffdfffffffddffdfddg10/bg23/bg23/bg13/bg17/bfffbfbg17/bg11/bg82/dg11/dffdffffffffdffd",
  "g145/ddg46/dg18/dffdfffffffddffdg14/dg221/dg11/dg15/"]

/-- Packed bitset 76 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask76 : Nat := sunMask% [
  "g25/dffdffdff5g23/dg28/bfffff3g51/bffbg104/dffdg15/bfbg10/bfffffffffdffddffbfdg18/dg21",
  "/bg27/dg11/dg19/bfffd9ffffdfffffdbg17/9bfffffbfffffbg54/7fff33f7fffffffff7f7ffffffffbf",
  "ffffbg17/37f7g20/bbfff7g24/7f7g14/77f77g11/7f55g13/dg17/5g26/55fffffffd7g45/7fff7g53/7",
  "fbfff7g14/bffffffffdff57fffffffbfffffffffdg19/dffdfffffdg17/ddfffffff5fff7g13/7fff7fff",
  "fd5ffffbfffffffff7ff7g10/37g26/bg35/3bf7g14/7ff7fffbg123/bg11/dff5ffffffff1ff1dg19/7g3",
  "2/5dfbg32/dfffffbg11/7ffffffff7ff7g20/b3fffffbfffffbg17/7777fffffff737f7g13/77ff7g34/d",
  "fffffdg27/bg210/b3g29/dg16/bg23/bg64/57g28/57f7g11/7g17/7g23/7fffffffbff3ff7ff3g12/7fb",
  "37ffffbg30/bfff737g15/7fff7g22/7g15/777g16/7fffdg47/ddffdfd5g10/bg23/bffffffbbg15/b3g1",
  "1/bg18/bfffbfbg17/bg11/bg49/7g32/dg11/5ff5ffffffffdffdg157/dfffdf7f7g13/7f7f7fffffffff",
  "dg29/55ff5g14/5ff7g140/7g17/77g47/7g10/dg11/dg15/"]

/-- Packed bitset 77 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask77 : Nat := sunMask% [
  "g16/dffffffff9ffdff9ffdg28/bg63/dffdg14/bffbffdffddg37/bffbg41/ddg16/dg23/ddfffbg13/df",
  "ffbg12/bffffffdfffbffffffbdfffffffffbg27/dg31/bg15/dg18/dbfffffbg60/bg316/bg18/bg20/bg",
  "47/bg50/bg23/bg65/bg155/dg14/9ff9dg15/bg13/dfffbg18/bffbfbfffdfffdfffffffffbg12/dfffff",
  "bg44/bg23/bg20/bg53/dfffffdg98/ddg14/dg43/bffffffdffdg19/dfffffddg19/dg23/bfffffdg22/b",
  "g12/bffffbg23/bg22/dg22/bg31/bfffffffffbfffffffbfffffbg57/bffbfffffbg14/bg26/bffffffff",
  "bfbffffffbg170/bg23/bg23/bfffffffbfffffbg17/bg11/bg12/dg81/dffdffffffffdffdg139/ddffff",
  "ddg76/ddffdg14/dg221/dg11/dg15/"]

/-- Packed bitset 78 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask78 : Nat := sunMask% [
  "fdffffff93ffff5g10/d1b7ffdfbg16/9fffffbf7ffffffff99fffffdffffffbg11/37g14/d5g10/8ffaff",
  "fbfeffbffbffffffff8dfbffdfffdg19/cfffcfcffbff89feff8ffeeg10/bg11/beffffffffbffefffffff",
  "8fffefe8afcfdcffefffffff88abdf9bbbcfffffff9fafefffffff8ffbcfffabefffffffc9ffcff9bbdg17",
  "/eff8afefcdffefeabfefffffffefffffd8g10/c8afffffbfffffffffcfafffc9ffffcfffffcffffffcfff",
  "fc8fffff9bfffffbfffefag21/ebffffefeeef7ff7fffeffefffffff6ee6efaabg11/26efffffffaaffff7",
  "f6fffeefeef2af66ff3737fbfaaeff3ff7g19/e22e6fefefcffffffff6f67g13/eefeefffffffffe67f55f",
  "fffcffecfcffeefefeeeffffffff7f7fffffffff5f74ffff7ef5defff46ff6ff6ee4fefefff7f3ffffffeg",
  "10/bfffffbfffffffff6f7eff6f7fff7fffff6f6eg11/eg10/eeffefeffffffbff7f3g18/bdfefffdf9ff7",
  "7fffffffbffaeffffacg10/eef1fffff1ff7df4ff6ef9ffeef0fff4ffff35fffffff4ff76ffff34f1fffef",
  "7fff6fcffe4fffebeff727eff3f36ffffffff3a36fffbbg10/6ffff37ffffbf3effffffffbafeffbff6g14",
  "/3236ffffbfffffffff3ff6ff32f6g121/bffbdf7fffffdff7ffffffff1ff75fbffbffffffff9ff77f3fff",
  "ff3fffff7ff37f9fffff5ffffffff7dfbfffff5ffb5ffff75f9fffdfffffffdg133/beeff2g11/aefdffff",
  "fdg10/eeffbfffffafeeffff66ffffffffaf64fffffffffaeg10/375ffffffffeffeff26eg124/eedf6f67",
  "ff9dff6fffffff0cf6ffeebaefffffff2f2f6ffd7g11/3f7f8cfeff1dff5fff337fbffbeg10/b7f5c2fcfc",
  "fffffcffeffefefcf6466cff4f6efffffff64e6cfeeffcg14/57ffffeffef6fe66feceeff7ff65ff5775ff",
  "feeeff5e75fffefcfffffff7eff6g19/bbf37g15/baffffffff6fe67f237ffffbfaff6ff27faaeeff6ffe7",
  "ff7b3ffffbbff636bg10/2fff6aff7ff33f7fcfefefedefcffff7ffffffffc4e7cfeeffefffffffcfe7ffe",
  "f7fffceffefef77effeefffcdffefff7fdg15/67cfdd7fdfc4ffefceffcfbffbff63a6ffb3feffffffffab",
  "afffbbbbffffffffaffeffb3ffff2bfaff7fb3ffbbbfff2ffeffffbbffbfeag10/a3ffffffff6bfffff3bf",
  "ffdfffdfe6f7cg19/efffefffffffdff77fc5g10/efe77fddffffeef77ff5ff5fffffffc5e74g13/cfffeg",
  "127/cfefcf64g16/46ff4feeffefffffffcf6f6f6f7fffffffffcf6f7fceefef6cff4g13/47ff4fff6f5ff",
  "fffffe4ff7g134/02feff2ff6ffffffff0af6fffffeg11/6ffffffffeffeg20/13f7fffffeff56fffff2ff",
  "ffc6g10/3af7"]

/-- Packed bitset 79 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask79 : Nat := sunMask% [
  "g14/7g35/9g16/99fffffdg18/3g15/dg131/dfffffe8afffdcffefffffffeeefff9bffcfffffffffag13/",
  "efffefefffffffcffffff9ffdg21/efefcdfffffeg17/eg10/eag18/afffeg11/effffffeffffebfffffbf",
  "fffffbg28/bg10/7ffffffeffefffffff6fefefaag12/2g10/eg16/6fff6ff37f7fffbfffffff7g20/ag13",
  "2/7g35/7fffff7g11/7g41/7g142/7ag16/3ff6g15/effff3ffffffffeffffffffbafffffff6g15/bf7g20",
  "/7g128/df7g17/1fff5fbg17/bg11/7fff7f9fffff5fffffffffdfffffff5fff5g389/df7f6fff9fffefff",
  "ffff1efffffeffeg11/effd7g15/9cffff5dff5fff7f7g20/cffcg20/67ffff4g35/57ffffeffff7fffffe",
  "cffff7fff7ff77f7g11/7g37/bg31/efff337g15/afffff6fff7ff7ffffffbfff6f6g15/eefffff7ffffdf",
  "ffffedeg35/efffef7ffffeffefef7ffffeefffefffefff7fdg19/dd7fdfccg16/efffffbg17/bg17/bg11",
  "/7g11/2g35/eg60/5g42/eg147/dfffdf77g16/5fff5g19/7f7g11/7f7fdfffff7g17/5fff5g152/06ffff",
  "6g11/0ef7g26/eg23/17g11/6g11/6g14/"]

/-- Packed bitset 80 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask80 : Nat := sunMask% [
  "g14/7g10/dff7ffffbg16/bfffffbg36/37g14/d5g34/bffbg104/dg11/dfffdfdbfbdfffffffffbffffff",
  "fffdfffdg13/dffffffbffdg20/bg11/bg16/ddg10/dfffffffbg11/bfffd9ffffdfffffdg11/ddfffff9f",
  "fffffbfffffbg22/bg10/7ff7g17/7fffbbg11/37fffffffffbg23/37f7g32/33f7g14/7f77g28/77f55g1",
  "0/dg20/7g26/57fffff7ff7fffffffff7g23/bg11/7g78/bffffffffdff77fffffffbfffffffffdg19/dff",
  "fdfdg11/dffffffffbdfffffff5ff77fffffff1fffff7fff7fffff7ffffbffff7ffff7f77g10/37g15/7ff",
  "ff37ffffbg36/b77g14/7ff7ff33g135/dff7ffffffff1ff75fbg14/7ff7g32/7dfbfffff5fff5fffffffb",
  "fffdg382/7g17/7fffffbg92/7d7g40/57g29/7f7g11/7g17/7g22/77g15/bbg11/77fb37ffffbg23/7f3f",
  "fffbfff7f7g15/7fff7g14/dffdffff7g29/7ffff7fffdg17/dg29/ddffdfd5g10/bffbff7ff7g14/bffff",
  "fbfbbg14/bg32/bffbg23/7fffffffbg12/7dg34/77g32/5g13/75g151/7dg16/5fff5g17/7f7f7fffffff",
  "ffdg12/dg16/7fff5g14/5ff7g140/7ff7g11/7g17/7g33/7g37/7"]

/-- Packed bitset 81 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask81 : Nat := sunMask% [
  "fffffffff7ffff7g11/5b7g21/bfffffbf7g34/bg15/dg35/ag29/eg17/eg47/bffffff8afffdcg11/ceff",
  "f9bg10/9fafffffffffbfffffffebffffffffddfffff9g23/8fffffdfffffebg16/ag10/eabg15/efaffff",
  "fffffefffffeg11/effffffbffffffbg28/bg10/7ffffffeffefffffff6ee7effag12/27ffffffffeaffff",
  "7f6g16/3ff7ffffbeg26/aafffffffdffffffffef67g27/e67fd5g10/cffeeg16/7g12/effff7ffffffffc",
  "efffffefeg10/7g17/bg17/7effff7g11/6eg11/eg11/effffeffffffbffff7g19/dfefffff9fff7ffffff",
  "fbfffefffffdg11/ef1fffff1fffdf4fffefffffffcfffcfffffdfffffffefffefffff7f9fffeg21/2feff",
  "3f7fffffffff3a76g15/6ffff37ffffff7g18/eg15/bg22/7ag126/bdf7fffffdff7ffffffff3fff7fbg11",
  "/9ff7ff3fffff3fffff7ff37g16/7dg16/77fbfffdg379/6ff7ff9fff6fffffff3ff6fffffaefffffffaff",
  "f6g25/dfffdffff77g16/b7fdfffcfcffffffffeffffffff6c7efff6feg33/57ffffeffff7ffeg11/effff",
  "ff7ffffeg44/bbf37g16/affffffff6fe67fb37ffffbfefffff27g14/7ffffffbbffffeg11/7fffeg11/df",
  "ffffedefcg31/efefffefffffceffefefffefffffffcdffeg25/ddffdg13/bffbffeff6fffffeffffffffe",
  "fffffbffbffffffffbfffffbfffff2ffefffff3g23/ag11/bffffffffeg11/dfffffeff7g32/dff7g14/ef",
  "e7ffffffffeffffff7g10/efeg147/dfffdf7dg16/77g18/7f7f7f7fffffffffdf7f7ffffffffdffdg23/7",
  "g146/82ffff2g11/0af7g17/7ffffffffeg26/7g15/3ffffd7g11/aff"]

/-- Packed bitset 82 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask82 : Nat := sunMask% [
  "ffffffffdg41/9g42/37g14/ddg34/ddffffdfffdg37/dg39/eg19/dfffeg13/dfbfcfffffffffafeg10/b",
  "cfffafefffffffcfffffffffdg21/bfefffffffffbfeg13/dcg10/eag18/afffcdg10/cg18/9ffffffbg28",
  "/bg10/7ff7fffeffefffffffefffeffabg11/2g10/affff7f6fffffffffebf7fff3737fffag161/7ffffff",
  "eg16/bg11/7fff6g26/eg10/efffefefffffffff7fbg160/bf36g15/eg12/7eg33/b37g14/bfffff3bg127",
  "/df7g17/1ff75fbg17/bg15/7g16/7dfffffff5fff5g158/eg11/ag29/afeg15/bf6g33/efffff2feg130/",
  "7g18/6ffffbag10/2fffff7g29/7g23/bg22/dg26/eg14/57ffffeffef7fefeg10/efff77f7fffefefffff",
  "7g57/bag14/237ffffbfeffffff7fffffffeffefff7f3ffffbfff7f6bg14/eafffff7ff7fdffffffdffdg2",
  "0/eg16/ef7ffffeffefeg11/cfffffff7fdg19/ddffdfccffeg13/7ff7fffffefffffffffbfffffbg16/b7",
  "fffffbfeff7g11/bg35/ebfffff3ffffffffdffff7dg23/eg14/dg25/7fffdg12/e77g145/dfffff7dg16/",
  "4eff5g15/efff6f7fffffffffef6fffffffffedg16/4fff5g13/eeg137/dg26/eg23/eg20/37fffffffeff",
  "feg10/dg15/"]

/-- Packed bitset 83 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask83 : Nat := sunMask% [
  "ffffdffdffffffffdffffffff9ffdg10/75g22/3fff9g13/bg12/7g22/3fffffffffdffdffdfffffffffdf",
  "dffdffdffccg34/ecg41/cffffdcffffdg11/deffffbg12/effffdcfffbfeffffbffffbfcfffbfeg16/ddg",
  "21/bfeg11/efffffffdffdffdffceffffbdg21/bffffffbffffffffdfffeffffacfffffffffbddfffbg15/",
  "dfffdg10/ddffffbefff77ffffffeffffbfffffbefffff6fff7f6fffffef7f77ffffffeg10/befffffffff",
  "337fffffeg15/bfeg141/7g21/3fffffff7fffff7fff3fffffff7fffffffffbg35/bfbfffff7g132/bg14/",
  "bffb7ffff36ffff7ffffffeg17/eg10/bg23/36g46/bff7ffbff7fffffff7g17/3fffff7g41/bfffff7g13",
  "/df7ff5ffffffffbffdff1fff5f7ff7g10/bfffbff7ffffffdfffbf7f9fffdfbffffffff7ffffbfff5fff5",
  "g22/dfffffbff7f77ffffffffbfffff7ff7g20/bff3ffff3fffff3fffffffffbg17/7ff3g14/7f7f7g16/d",
  "g17/dfffff5g22/bg36/5g23/effffffcfffffffdfffffbfff5fffff4ffff74fffffeg10/3ffffffdf5fff",
  "ff9ffbefbfffffffffdfffffeg13/dfffff5fff4g10/dffff75fffffdg11/1fffff3fffffdg10/7bg17/bg",
  "10/b7g22/bg18/dcg16/d5fffffffdffd4ffffdefffffffff7fffff7fff7fffefdg13/7f5fffffef7ffd5g",
  "15/7f6fffff7g25/3ff2fffff2g17/6ffffbfffffff7ffffag10/33ffffbfff7ffb7g13/7f3f7fffbf7fff",
  "fccg17/dffffeeffff7g16/76ffffffeg21/7g12/5cfffffffdfffdfff7feg13/7ff7fffffeffbg11/bffe",
  "g14/bf7fffff3fff7f7fffffffffbfffffffbfffffbg17/bg11/3ffffffdcffff5ffffffeffffd7g11/eff",
  "ffdg30/dg10/dg11/5dg11/cg10/dcg125/cfffffffdfffef7fff5f5fff4f7g15/ef7g13/7fffdg23/5fff",
  "4g21/7f6g149/efffffefff7g11/7fffffffeg21/7fffffffeg17/efffffffff7ff"]

/-- Packed bitset 84 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask84 : Nat := sunMask% [
  "g39/7dg22/7fffbg26/7g35/dffdg17/dffccg34/eg42/effffdcg130/dffdffcffffffdg28/bg18/eg10/",
  "ddg19/dfffdg10/ddfffffffff77g11/bfffffbffffff7fff7g11/77g28/77g166/7g21/3fffffff7fffff",
  "ffff3fffffff7fffffffffbg191/bffbfffffbg30/eg10/bg23/beg46/bg34/7fffff7g61/df7g17/1fff5",
  "f7ff7g14/bff7g14/9g14/7ffffffff5fff5g154/dg83/5g23/eg20/bfff7fffff7ffff77g16/7ffffffff",
  "7fffffbffbffbg50/dffff7g18/3fffff3fffffdg10/7bg17/bg11/7g41/ddg16/d5fffffffdfff4ffffdg",
  "10/7fffff7fff7fffffdg13/7f5fffffefffff5g49/bff2fffff2g17/6g17/ag10/77g11/b7g23/7ffffdd",
  "g17/dg35/eg21/7g12/5cfffffffdfffdfffffeg13/7ff7fffffeffbg11/bffeg14/bf7fffff7fff7f7g60",
  "/ddffff7ffffffeffffd7g11/effffdg53/7g150/dfffffffdfffefffff5f5fff5f7g15/ef7g17/dg23/5f",
  "ff4g23/6g155/eg15/7fffffffeg21/7fffffffeg17/eg12/"]

/-- Packed bitset 85 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask85 : Nat := sunMask% [
  "fffffffdffffffffdffffffff9g37/bg17/bg35/bfffffffffdffdg12/dfffffffdffddg82/ddg16/dg23/",
  "ddfffbg13/dfffbg19/dg21/bg27/dfffffffffdg21/bg15/dg19/bfdfffbg303/bg71/bfbg138/bg17/bf",
  "ffffbg65/bg47/bfffffbg76/bg24/dffffffffbffdff9fffdg15/bfffbg13/bg23/bfffdfffdg28/bg14/",
  "bg29/bffbg20/bg20/bg59/dg98/dfffffbfffdfffffdg43/bfffffffffdg19/dfffffdg20/dg23/bfffff",
  "dg40/bg23/bg159/bffbfffffbg52/bffffffbg22/bg141/bg29/bg23/bfffffffbfffffbg17/bg11/bg97",
  "/dg22/ddg133/dg11/dfffdg61/dfffdg264/"]

/-- Packed bitset 86 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask86 : Nat := sunMask% [
  "fffffffdffffffffdg22/75g22/3g17/bg12/7g32/dffdffdfffffffffdfffffffdffddg77/effffdcg16/",
  "deg17/effffdcfffbfeg11/cfffbfeg16/ddg21/bfeg11/eg13/dfffffffffdg21/bg15/dg19/bfdfffbg4",
  "1/77ffffffeg10/befffff6fff7f7fffffefff7fffffffeg21/337g165/7g21/3fffffff7fffff7fff3g53",
  "/bfbg156/bfffffbeg29/eg34/beg46/bfffffbg10/7g23/7g41/bg21/7g11/bfffff1fff5f7g17/bg13/b",
  "f7g16/7ffffbfff5fff5g154/dg107/eg20/bfff7fffff7fffff7g37/bg55/7dg17/7fffff3fffffdg10/7",
  "g29/bg23/bg37/7g11/efffffefffffffff7g13/eg15/7f7fffffefffff7g49/3ff2fffff2g30/7g21/bff",
  "f7ffbg24/7g23/dfffffeffff7g16/7fffffffeg21/7g13/cfffffffdfffdfffffeg13/7ff7fffffeffbg1",
  "4/eg14/bf7fffffffff7f7fffffffffbfffffffbfffffbg17/bg24/5ffffffefffff7g11/effffdg53/7g1",
  "2/eg10/dcg133/dfffef7fff7f5fff4f7g15/ef7g13/7g27/5fff4g23/6g149/efffffeg15/7fffffffeg2",
  "1/7fffffffeg30/"]

/-- Packed bitset 87 in the quad geo5r01pos x certificate. -/
noncomputable def certificateQuadGeo5R01PosXMask87 : Nat := sunMask% [
  "g39/77g22/3fffbg13/bg12/7g32/dffdg12/dfffffffdffccg34/ecg41/effffdcg133/dfffffffffdg21",
  "/bg35/bfdfffbg15/dfffdg47/7fffff7g10/7g29/7g166/7g21/3fffffff7g17/7g47/bg156/bfffffbg4",
  "1/bg23/beg46/bg34/3fffff7g41/bg21/7ff5ffffffffbffdffffff5f7ff7g14/bff7g10/bf7fffffdg10",
  "/7ffffffff5fff5g31/7f77ffffffffbfffff7ff7g20/bff3ffff3g15/bg17/7ff3g35/dg23/dg22/bg36/",
  "dg23/eg14/dfffffbfff5fffff5ffff75g16/7ffffffdf5fffff9fffffbfffffffffdg19/dg25/75g23/3f",
  "ffffdg10/7g18/bg10/bg23/bg37/7fffffffdfffefffffefffffffff7fffff7fff7fffefdg13/7f7fffff",
  "ef7fff7g17/efffff7g25/bffafffff2g17/6ffffbfffffff7ffffag16/bffffffb7g23/7g127/7g11/bg2",
  "9/bf7fffff7fff7f7g17/bfffffbg17/bg24/7ffffffefffff7g11/eg58/7g24/cg133/dfffefffff7f5ff",
  "f5f7g15/ef7g17/dg23/5fff4g23/7g155/eg15/7g29/7fffffffeg17/eg12/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo5



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo5R01PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo5R01PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo5R01PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo5R01PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo5R01PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo5R01PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo5R01PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo5R01PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo5R01PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo5R01PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo5R01PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo5R01PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo5R01PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo5R01PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo5R01PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo5R01PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo5R01PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo5R01PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo5R01PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo5R01PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo5R01PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo5R01PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo5R01PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo5R01PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo5R01PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo5R01PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo5R01PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo5R01PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo5R01PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo5R01PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo5R01PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo5R01PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo5R01PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo5R01PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo5R01PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo5R01PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo5R01PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo5R01PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo5R01PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo5R01PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo5R01PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo5R01PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo5R01PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo5R01PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo5R01PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo5R01PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo5R01PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo5R01PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo5R01PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo5R01PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo5R01PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo5R01PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo5R01PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo5R01PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo5R01PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo5R01PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo5R01PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo5R01PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo5R01PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo5R01PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo5R01PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo5R01PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo5R01PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo5R01PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo5R01PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo5R01PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo5R01PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo5R01PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo5R01PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo5R01PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo5R01PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo5R01PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo5R01PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo5R01PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo5R01PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo5R01PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo5R01PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo5R01PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo5R01PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo5R01PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo5R01PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo5R01PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo5R01PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo5R01PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo5R01PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo5R01PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo5R01PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo5R01PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [60, 23895, 42349, 83, 27169, 31151, 7329, 18355, 18510, 18553, 47310, 88332, 31332, 176193,
    159827, 68902, 111262, 71531, 64293, 27228, 41230, 24149, 43654, 176212, 176227, 63958,
    109441, 43892, 41246, 176240, 176258, 43701, 73537, 387, 47457, 18691, 48283, 176273, 8208,
    41626, 47949, 1332, 27379, 20292, 131397, 131419, 85655, 176293, 71641, 100875, 27428, 168494,
    92620, 107702, 96094, 176309, 135116, 176333, 141825, 30398, 176345, 121846, 176354, 33597,
    111316, 8351, 150387, 54512, 27629, 176382, 176395, 93781, 100693, 76769, 25074, 106550,
    176400, 69266, 69082, 27601, 176422, 24331, 8264, 176441, 42833, 64739, 176462, 7876, 47621,
    176479, 55023, 721, 69198, 8876, 24982, 108116, 176488, 7690, 78377, 132775, 54655, 176499,
    176513, 46529, 47084, 8324, 33998, 8406, 131568, 27532, 98696, 70762, 176538, 118360, 33543,
    43117, 8591, 88069, 70723, 24529, 30552, 176550, 36338, 42816, 19683, 151729, 92484, 176566,
    176584, 79667, 89129, 176601, 46860, 44017, 36851, 176622, 173103, 45908, 24704, 3035, 159922,
    55237, 140169, 163810, 46033, 83818, 21507, 176628, 11937, 176646, 85854, 176668, 140472,
    176682, 72148, 144424, 176696, 48408, 169423, 176715, 176725, 101326, 128635, 127462, 142787,
    176738, 142194, 71983, 176760, 176771, 176787, 25174, 72008, 176803, 3170, 65600, 176825,
    1820, 149412, 65617, 26522, 163805, 176832, 152208, 176862, 176872, 140190, 106409, 101539,
    65257, 176883, 46934, 176897, 48772, 172876, 88407, 161462, 159940, 44554, 176923, 3512,
    176940, 176954, 136541, 93102, 58264, 12505, 119194, 58274, 26899, 129451, 119721, 73717,
    25629, 50492, 65383, 64991, 1503, 85948, 79357, 176974, 41661, 112875, 72167, 55905, 106571,
    55497, 176981, 109576, 2241, 76868, 136389, 113369, 112206, 145059, 176997, 56091, 120857,
    57743, 26627, 145111, 177014, 177031, 157045, 96312, 177050, 177061, 95141, 177076, 177097,
    95162, 12290, 177108, 177129, 110978, 49638, 101738, 3452, 177146, 75221, 49679, 177152,
    41741, 66799, 57062, 89579, 90141, 110089, 136089, 37873, 25406, 26861, 156830, 177175, 12488,
    177199, 160000, 26893, 12557, 12603, 12612, 122400, 177207, 96982, 177220, 96631, 67048,
    57494, 85045, 144183, 20195, 46195, 20221, 114124, 177238, 12857, 86024, 177256, 177274,
    44170, 96661, 65772, 80648, 166376, 133772, 114294, 177287, 74494, 12910, 37150, 89935, 3323,
    177307, 96735, 102188, 28636, 30933, 102836, 58624, 73710, 166033, 129371, 72602, 112342,
    127815, 12469, 99769, 177320, 177341, 20175, 58370, 177356, 20177, 21097, 67075, 93144,
    177371, 65369, 101911, 177391, 177401, 1806, 149461, 177420, 102688, 101677, 95078, 165534,
    12135, 50235, 65903, 11236, 177437, 175008, 20807, 177455, 149669, 96567, 177456, 86554,
    121067, 33732, 177474, 177500, 177510, 177523, 75432, 177541, 177555, 90568, 177568, 13277,
    80828, 13330, 4372, 177585, 97235, 177603, 4496, 177624, 146098, 177647, 177655, 177666,
    72869, 177687, 13558, 175100, 177700, 177725, 38419, 4681, 162379, 177737, 177751, 72923,
    173665, 177775, 177784, 177799, 162389, 177810, 177833, 177852, 177860, 32038, 38478, 177887,
    177891, 177909, 115482, 137325, 177928, 177948, 160192, 170562, 177964, 177979, 59641, 152623,
    33117, 177998, 22520, 178008, 59773, 59807, 178017, 178043, 162473, 178055, 178072, 178094,
    4948, 178102, 178122, 178138, 84316, 178159, 161002, 115621, 178168, 178187, 178201, 67603,
    102968, 178218, 81392, 155008, 121606, 178225]
private theorem eq1c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [178253, 130161, 178259, 178272, 178292, 178314, 22725, 119693, 115759, 60656, 178326, 178347,
    126155, 178362, 178378, 178391, 178413, 178431, 178433, 178448, 30120, 178465, 5689, 178480,
    178497, 178521, 178541, 178550, 5800, 171768, 178562, 178585, 178593, 124060, 178615, 61034,
    46884, 178631, 81803, 153164, 178645, 178660, 178680, 178702, 178715, 130703, 121245, 178733,
    141317, 153315, 178749, 147168, 178766, 178776, 178784, 178809, 178818, 178837, 6238, 164980,
    178854, 178872, 178894, 178903, 178927, 178941, 178959, 178968, 6382, 178982, 179000, 6443,
    179012, 179039, 150683, 47182, 6516, 126395, 6586, 104435, 179050, 179061, 174278, 138382,
    179085, 179099, 147808, 52577, 52604, 143557, 104568, 179118, 16452, 179125, 31081, 16484,
    117130, 40097, 179151, 179162, 179183, 138491, 179189, 179207, 179226, 16750, 104949, 62331,
    179243, 52614, 82807, 179258, 179276, 125031, 42124, 179289, 175844, 47202, 40495, 82913,
    138991, 179302, 174424, 95588, 155295, 179325, 88268, 179340, 179356, 93497, 108024, 88680,
    179374, 154014, 179388, 179403, 179414, 179434, 179451, 163062, 179464, 83127, 53166, 179483,
    179498, 148522, 179504, 179531, 179548, 167756, 98156, 159352, 179554, 63161, 105354, 105364,
    40611, 179578, 179589, 139168, 179605, 179630, 179645, 76066, 179657, 179670, 179681, 179710,
    179715, 179728, 179755, 17691, 125620, 63354, 179773, 179783, 179806, 179811, 179828, 179849,
    179863, 179873, 179901, 179912, 179925, 179936, 179957, 179973, 168898, 118024, 179988, 83441,
    27124, 171350, 180005, 18001, 180030, 99710, 180038, 88289, 180053, 180075, 41020, 41031,
    180082, 180106, 53567, 53571, 53639, 53651, 125702, 76746, 180112, 105703, 180137, 141788,
    180157, 180163, 53738, 180183]
private theorem eq1c450 : m1c0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [26, 18328, 180198, 26152, 45748, 45430, 7324, 107646, 35453, 132559, 47259, 24025, 149136,
    180210, 43544, 41203, 53961, 379, 142111, 18621, 24135, 142345, 42807, 7625, 180228, 43590,
    180244, 18630, 45631, 35949, 78745, 105906, 30403, 43613, 63993, 63950, 41262, 27292, 26219,
    43193, 180271, 18461, 64024, 139722, 7477, 180279, 154515, 180289, 69253, 25047, 172723,
    29953, 71500, 54437, 128695, 100836, 180314, 8931, 180328, 106186, 47665, 47312, 18434, 19070,
    48076, 54802, 180336, 139925, 31469, 54463, 24439, 85838, 180366, 142331, 180377, 8508,
    180384, 180401, 140026, 495, 19176, 45815, 135281, 140053, 64883, 8723, 180417, 145593,
    180443, 71811, 54689, 85810, 71136, 180457, 47965, 1454, 19290, 163756, 9380, 149358, 133814,
    55474, 21297, 175870, 180469, 66410, 9625, 169645, 37679, 149504, 47058, 180485, 10578, 855,
    1365, 1110, 48020, 74396, 19558, 25060, 73566, 107729, 131637, 150741, 96150, 48318, 974,
    128030, 180505, 128889, 180526, 180533, 161426, 180559, 101096, 10739, 56045, 30618, 24760,
    180567, 180581, 180599, 20722, 12320, 95213, 172123, 135971, 140273, 12364, 164217, 3597,
    180608, 11355, 96853, 136561, 159984, 142874, 156727, 20938, 30527, 180635, 28807, 180645,
    12634, 180666, 46985, 140866, 102612, 180676, 38342, 160153, 59411, 180692, 180718, 115508,
    180721, 180744, 180760, 84259, 59878, 60051, 180776, 180785, 180807, 170878, 121221, 126166,
    180822, 180840, 172367, 180860, 180877, 180890, 180911, 180922, 180941, 82670, 143577, 110523,
    180944, 147928, 180968, 180984, 105023, 181005, 181012, 154364, 141685, 63593, 41122, 98590,
    111107, 181038]
private theorem eq2 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [63801, 47227, 47270, 23908, 7506, 85548, 7386, 181041, 127, 69549, 65407, 92669, 48193, 181059,
    79221, 19730, 154576, 181074, 48110, 8428, 181090, 1232, 181111, 87196, 114136, 2010, 10702,
    45961, 34248, 25479, 181123, 80681, 181138, 33125, 171342, 23721, 181163, 143913, 181177,
    98594, 118268, 154491]
private theorem eq3 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 24 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [47, 181185, 23983, 26173, 63829, 30247, 7386, 181041, 64192, 142114, 181213, 181225, 101705,
    46118, 72638, 42670, 181237, 181255]
private theorem eq4 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 24 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [47, 47227, 23908, 30247, 26173, 69549, 181279, 47270, 23983, 181041, 78713, 7394, 100781,
    65403, 181287, 92665, 8428, 25030, 19730, 87196, 114136, 154576, 181074, 181308, 181320,
    181213, 181225, 77719, 181329, 181177, 105718, 118268, 53752]
private theorem eq5 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 24 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [181185, 63801, 47270, 63829, 23983, 127, 8385, 23908, 26173, 7386, 53803, 74400, 64597, 48110,
    65403, 33295, 92665, 8164, 79221, 181111, 154576, 2010, 181074, 181351, 20090, 46118, 42670,
    41548, 181375, 171342, 181386, 181163, 141709]
private theorem eq6 : m2 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 24 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [47, 181185, 23983, 26173, 7477, 180279, 45631, 35949, 41302, 134916, 181397, 47410, 78713,
    53803, 43544, 41203, 100519, 181413, 83722, 107677, 63993, 63950, 74027, 47369, 64169, 181435,
    181453, 18815, 74400, 7394, 87384, 64192, 142114, 18570, 181457, 23990, 84637, 7471, 181472,
    70674, 181490, 43749, 19419, 64645, 54362, 93816, 121820, 19006, 87405, 27775, 92501, 79186,
    111207, 556, 181505, 70991, 160880, 19842, 100836, 106186, 26219, 43193, 85920, 74882, 69302,
    149234, 568, 54044, 94722, 19766, 792, 64668, 108250, 54408, 118332, 43767, 26501, 75019,
    47908, 106198, 171430, 111633, 72125, 8547, 157064, 181530, 42851, 48049, 19070, 48076, 36595,
    9905, 9320, 48787, 20090, 181320, 76369, 152006, 50246, 96404, 160064, 3562, 181538, 4216,
    45815, 135281, 140053, 64883, 25015, 19829, 114136, 2010, 181564, 30603, 181575, 181585,
    56623, 166140, 49128, 109926, 175373, 135862, 45476, 155471, 165509, 102727, 84808, 119986,
    152303, 181612, 106834, 34592, 95213, 181625, 58701, 93981, 142874, 43250, 29919, 76415, 991,
    65403, 41384, 181645, 34028, 92665, 101066, 54000, 47998, 83938, 89185, 145011, 79614, 181653,
    9376, 133810, 3045, 181675, 109599, 2262, 106624, 48478, 121980, 48978, 181688, 71159, 44137,
    71069, 149403, 181697, 30842, 2459, 181717, 9696, 151803, 142649, 79325, 42559, 49331, 161804,
    181732, 121564, 49423, 56900, 56382, 96349, 131622, 66702, 44568, 3430, 4101, 2705, 181747,
    140722, 166522, 181774, 122836, 181790, 181806, 181821, 164704, 97333, 181827, 38261, 181843,
    173631, 38342, 157376, 4644, 181857, 180692, 181885, 59458, 181894, 181912, 181932, 181950,
    181967, 158011, 181969, 112482, 176032, 181994, 182006, 29118, 171104, 182022, 182034, 182057,
    182064, 61873, 130992, 174258, 39909, 182093, 116978, 182097, 182127, 182142, 156251, 182145,
    182171, 182181, 182203, 95637, 182223, 91591, 160441, 91626, 32572, 83097, 182231, 98009,
    164141, 87045, 165147, 182255, 182267, 182272, 163396]
private theorem eq7 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [26, 18328, 35453, 132559, 27418, 43672, 53961, 379, 41262, 180228, 27292, 43590, 76766, 182300,
    47312, 18434, 172723, 29953, 181, 141815, 180244, 18630, 180366, 142331, 180377, 8508, 136038,
    182308, 118542, 55644, 182327, 182348, 180599, 12308, 149504, 20861, 180608, 37311, 47058,
    89631, 54802, 69253, 180336, 25047, 180401, 495, 163756, 149358, 149818, 59421, 182359,
    182376, 13909, 115510, 182385, 180860, 82670, 16511]
private theorem eq8 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 24 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [27418, 43672, 106052, 154502, 121794, 64144, 85574, 76484, 181279, 8385, 53857, 182403, 27450,
    84664, 151681, 106175, 909, 78911, 64902, 182420, 149190, 45528, 169112, 19210, 19500, 98706,
    182435, 140209, 8603, 27689, 94142, 8076, 55938, 182450, 79413, 161557, 182477, 87647, 164820,
    182495, 12359, 93948, 156720, 89598, 71811, 54689, 181088, 1234, 68953, 48251, 1427, 19400,
    182509, 30579, 182525, 132991, 10004, 72372, 106431, 94909, 85914, 44248, 28193, 89284, 31891,
    182534, 182547, 182573, 174986, 106896, 2726, 2776, 182577, 182594, 182616, 182632, 182646,
    86719, 182660, 157932, 182677, 180860, 182698, 182711, 182722, 82670, 29400, 182744, 182757,
    182782, 35187, 159317, 182791, 93562, 91806, 182811, 182828, 182832]
private theorem eq9 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 24 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [26, 18328, 32786, 23925, 132559, 27418, 35453, 180228, 160549, 27292, 76484, 181279, 53857,
    121794, 18630, 140110, 182855, 182300, 41612, 180401, 31255, 180635, 8428, 182420, 25047,
    71136, 4123, 37311, 30045, 20938, 181292, 1159, 25030, 54802, 48020, 96148, 55938, 182450,
    79413, 77494, 21362, 182327, 182348, 37015, 9774, 182877, 3420, 86359, 12320, 20861, 2780,
    47058, 92788, 182881, 149818, 182359, 115510, 182903, 82670, 182914, 100095]
private theorem eq10 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 24 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [26, 18328, 35388, 111623, 35453, 43672, 132559, 43590, 35415, 41262, 85574, 8385, 182403,
    64144, 180244, 1257, 135013, 76766, 92814, 150341, 495, 164217, 48110, 64902, 69253, 85810,
    99062, 12308, 140273, 106928, 64606, 8164, 109861, 180336, 1110, 107729, 36516, 55938, 109029,
    118542, 55644, 79413, 161557, 28384, 10860, 106447, 182551, 149504, 58710, 140304, 109751,
    11355, 89631, 59421, 182938, 182376, 13909, 180860, 182953, 17473, 125500]
private theorem eq11 : m7 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 24 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [47, 26, 18328, 45748, 63829, 132559, 47259, 24025, 35361, 45631, 23983, 7477, 180228, 180210,
    105906, 127064, 53961, 27418, 18630, 180244, 23990, 160549, 180279, 182300, 26173, 120571,
    43544, 63950, 118316, 26219, 7394, 78713, 180289, 140110, 180505, 134916, 27292, 84637, 495,
    172723, 181279, 76766, 181, 64192, 108111, 29953, 19006, 25047, 87196, 180401, 24439, 85838,
    8508, 65403, 54463, 182972, 182989, 106186, 72125, 8428, 54802, 93816, 74882, 182348, 107759,
    20090, 20861, 127301, 180271, 92665, 48076, 71136, 1232, 182995, 96148, 79186, 974, 180443,
    163756, 9376, 77494, 19957, 66410, 182327, 37015, 151803, 183022, 9774, 180567, 181320, 89230,
    180581, 76502, 181213, 12320, 183032, 109751, 37311, 136561, 20938, 47058, 180635, 89749,
    144538, 10578, 67154, 107082, 129328, 991, 71129, 135281, 48057, 140053, 26438, 25030, 48020,
    74396, 1454, 114136, 65180, 151872, 3045, 55644, 34158, 71069, 101491, 149403, 30842, 9625,
    2457, 119142, 182877, 181225, 90033, 12376, 93981, 3597, 180608, 181747, 142874, 183052,
    30483, 30527, 4216, 182308, 42933, 151832, 106473, 140866, 41852, 181329, 11781, 12798,
    183057, 183075, 38342, 181237, 157376, 149818, 182359, 180692, 115508, 59878, 183088, 180785,
    170878, 182385, 82670, 138399, 183117, 147928, 180968, 111594, 181001, 7022, 182914, 165147,
    100095, 23618, 183135, 183141, 183157, 154438, 181177, 98590, 183178, 111107, 118268, 53752]
private theorem eq12 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [47227, 30247, 7625, 7324, 42807, 43613, 35453, 41203, 149136, 18617, 30297, 7705, 181041,
    183189, 71811, 132829, 45661, 86359, 136038, 71500, 45815, 100781, 33288, 181287, 19070,
    69253, 8723, 34130, 180457, 48318, 111897, 47648, 145593, 41456, 171486, 134803, 30618, 24760,
    181308, 37679, 172123, 77719, 131771, 183200, 183220, 60051, 180776, 180807, 126166, 180984,
    183245]
private theorem eq13 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 24 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [181185, 47227, 35453, 23925, 43193, 53803, 47337, 47908, 41612, 7705, 86359, 33288, 106198,
    19070, 56623, 30618, 42479, 183252, 3493, 50817, 58701, 180807, 182255]
private theorem eq14 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 24 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [47227, 30247, 7625, 7326, 356, 23927, 100450, 47337, 121794, 30297, 183278, 36201, 181041,
    105893, 183189, 7705, 150375, 132829, 70956, 50547, 71500, 47908, 100781, 909, 33288, 183284,
    19829, 8723, 34130, 48318, 47648, 27871, 183309, 134803, 181308, 109528, 10210, 30970, 3493,
    131771, 11846, 180807, 126166, 180984, 183319, 92380]
private theorem eq15 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 24 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [181185, 26152, 7324, 379, 35453, 18617, 35949, 43193, 53803, 121794, 43590, 180377, 180328,
    41203, 142114, 47908, 47648, 128695, 180599, 149504, 136038, 47312, 100781, 106198, 19070,
    69253, 180336, 180457, 77028, 19730, 180469, 135862, 172123, 58701, 159984, 140722, 156727,
    29919, 183220, 180807, 126166, 180941, 182255]
private theorem eq16 : m12 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 24 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [181185, 26, 18328, 45430, 30247, 35453, 24025, 47259, 23939, 35949, 26173, 180279, 43590,
    149136, 78745, 35967, 43672, 379, 180244, 18630, 181457, 35415, 7477, 76766, 23983, 73577,
    41203, 63993, 18722, 43193, 74400, 53803, 154515, 1257, 128030, 41302, 41262, 7471, 180401,
    29953, 8385, 142114, 182300, 141815, 85688, 172723, 121820, 69253, 181111, 495, 139925,
    180366, 180384, 92665, 31469, 100836, 31203, 183330, 8547, 48110, 54362, 180336, 85920,
    118542, 46061, 181320, 89631, 57362, 18461, 65403, 19070, 181090, 85810, 107729, 131637,
    92501, 113192, 145593, 149358, 133810, 36516, 21297, 11890, 55644, 28384, 142649, 183356,
    20090, 180567, 183372, 10860, 180581, 3420, 21663, 12308, 135971, 140273, 149504, 164217,
    11355, 46118, 112324, 28836, 136171, 180485, 97028, 157038, 142236, 45815, 42859, 77428,
    181645, 64883, 77099, 8164, 1110, 73566, 180457, 2010, 134551, 21259, 183385, 183393, 109599,
    106624, 121980, 169956, 175870, 181688, 71159, 182327, 106447, 180599, 44568, 95213, 120059,
    57016, 136038, 3562, 3597, 42670, 20954, 30527, 183418, 29919, 58299, 136855, 183427, 180645,
    25506, 181375, 36811, 152128, 38342, 59421, 183443, 181255, 180692, 183457, 182376, 59458,
    13909, 180721, 97703, 180760, 183473, 126166, 180822, 183498, 180860, 183512, 180907, 183532,
    180944, 16511, 17473, 87081, 125500, 182272, 183549, 183566, 183572, 17959, 171342, 181012,
    181386, 181163, 141685, 183592]
private theorem eq17 : m1 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [63801, 63829, 24135, 107644, 142345, 30403, 132559, 43544, 180210, 142107, 134903, 48034, 7386,
    35979, 54689, 183606, 142362, 140304, 182308, 71502, 64597, 100778, 33295, 140053, 48076,
    25047, 24560, 180417, 150741, 1454, 111934, 121899, 83794, 180443, 183621, 101096, 3064,
    181351, 10739, 169645, 159984, 41548, 90309, 123074, 157629, 180744, 84259, 110346, 180890,
    143577, 180968]
private theorem eq18 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 24 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [47, 63801, 132559, 111623, 26219, 78713, 24939, 92814, 106198, 48034, 140304, 47908, 100778,
    48076, 101096, 49128, 161597, 3667, 183639, 183651, 76415, 143577, 163396]
private theorem eq19 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 24 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [47, 180198, 107646, 53961, 132559, 142107, 45631, 26219, 78713, 64144, 180228, 142331, 180314,
    43544, 64192, 106198, 121899, 54437, 180608, 47058, 182308, 18434, 47908, 33295, 48076, 54802,
    25047, 79221, 1454, 35571, 55474, 175373, 4101, 172123, 12364, 93981, 159984, 76415, 157629,
    172367, 143577, 180968, 163396]
private theorem eq20 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 24 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [63801, 63829, 24135, 107644, 183670, 111621, 120480, 24939, 64144, 134903, 85740, 183691, 7386,
    85563, 35979, 48034, 183701, 183606, 70071, 90333, 71502, 100778, 78911, 33295, 106198, 25015,
    48006, 24560, 180417, 150741, 121899, 183713, 66271, 3064, 10723, 181351, 142501, 132001,
    183639, 166424, 90309, 180890, 143577, 180968, 141639, 183733]
private theorem eq21 : m17 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 24 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [60, 23895, 23983, 26173, 47291, 47310, 18464, 88332, 41302, 134916, 134933, 109102, 87386,
    74027, 47369, 18568, 107695, 27277, 41230, 24149, 47519, 88737, 29683, 24061, 94596, 18586,
    71531, 27228, 181465, 23998, 71811, 54689, 183748, 69083, 24403, 27600, 131397, 131419, 27450,
    84664, 7935, 183761, 18970, 183784, 68953, 48251, 43804, 132759, 94684, 131463, 111207,
    181490, 183795, 128520, 556, 43749, 31365, 142362, 78882, 45661, 7965, 71615, 176422, 68963,
    183812, 8264, 183831, 92416, 69194, 183854, 909, 78911, 69628, 8872, 171430, 176448, 111633,
    47621, 8603, 71129, 27689, 77099, 139924, 24438, 26416, 85773, 29975, 55029, 183871, 183874,
    181505, 70991, 160880, 19842, 41592, 7658, 108250, 54408, 183890, 24452, 70832, 160646,
    100244, 183919, 32865, 36314, 183920, 88354, 64606, 181292, 71707, 183945, 47074, 131568,
    48239, 106109, 34093, 113635, 88103, 183957, 144297, 73627, 9376, 89059, 183969, 133810,
    169964, 56623, 49128, 119150, 10278, 183988, 25015, 19829, 154583, 181077, 184007, 79580,
    79614, 181653, 36595, 24694, 131614, 184023, 9905, 184037, 37977, 55457, 11859, 55938, 108233,
    79708, 48528, 184056, 10774, 128742, 88121, 79413, 49886, 19793, 184074, 19970, 25195, 10788,
    128865, 184094, 140071, 184106, 182877, 144325, 161594, 112245, 42472, 184119, 106447, 169768,
    65453, 135354, 133151, 135379, 155496, 184132, 184148, 184166, 184183, 132604, 184199, 184215,
    173125, 55888, 3045, 45945, 184225, 181575, 109576, 10004, 55189, 55567, 184251, 49828, 71159,
    184267, 156694, 57743, 166140, 184277, 72374, 21400, 1910, 173401, 9713, 106431, 142630,
    94909, 182477, 87647, 79325, 42559, 112952, 184298, 184310, 108589, 96678, 50090, 89284,
    134566, 95074, 154637, 184323, 94385, 129206, 166449, 28593, 11232, 44516, 182534, 12359,
    136028, 129396, 72620, 122324, 156720, 161886, 184342, 96942, 99174, 56436, 11481, 120876,
    184360, 67063, 109848, 108399, 50891, 25108, 2070, 181675, 1717, 44137, 184375, 108613,
    184393, 145328, 96786, 122658, 118459, 49569, 140243, 21663, 118585, 12290, 177146, 45519,
    44612, 184415, 183032, 184419, 96552, 136089, 74558, 12488, 34349, 34694, 127277, 25433,
    41524, 184435, 184462, 177220, 160080, 152129, 22116, 38042, 184471, 184484, 163961, 46195,
    140916, 12799, 57614, 184498, 79301, 150492, 120526, 80640, 111344, 21589, 89927, 12933,
    184526, 3330, 11202, 90006, 50793, 4123, 174986, 72536, 3452, 184529, 2699, 161841, 10394,
    170032, 182577, 106928, 156830, 109801, 102867, 75387, 58321, 70036, 11546, 156870, 80185,
    34705, 90240, 184554, 90276, 136195, 184572, 96037, 99222, 99246, 155583, 67130, 21128, 28260,
    184583, 4271, 184605, 99258, 57661, 9933, 9567, 11957, 84785, 184614, 120910, 136171, 89749,
    170093, 134623, 184632, 184653, 184659, 184682, 181774, 184702, 170197, 28956, 22353, 184711,
    58950, 181806, 184733, 33806, 184746, 13223, 184761, 184772, 59044, 59094, 166612, 13306,
    164708, 184784, 184804, 13406, 166161, 86693, 38218, 90743, 152569, 38261, 166733, 67385,
    146129, 13490, 184828, 184838, 184853, 183075, 157380, 177700, 184867, 123051, 184886, 184902,
    177775, 184919, 184932, 184951, 184973, 137161, 183457, 32038, 184977, 59462, 146309, 91046,
    137325, 59520, 185005, 22452, 80983, 185012, 185036, 185050, 185063, 185085, 22520, 185095,
    185113, 185132, 185139, 185156, 185170, 81123, 185197, 185211, 157781, 185228, 185247, 5064,
    132197, 178138, 185259, 185270, 185281, 81316]
private theorem eq22c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [142037, 81355, 181912, 14510, 182660, 181932, 157932, 185296, 185315, 185334, 185353, 157991,
    185372, 185387, 115819, 185397, 121154, 121175, 185413, 185432, 185452, 60514, 185464, 185475,
    185496, 185513, 185531, 185549, 132317, 185557, 185568, 185584, 185608, 185629, 123926,
    185637, 170931, 185648, 5647, 76680, 39171, 178465, 185670, 5689, 185695, 178488, 185706,
    178531, 185716, 108751, 120203, 185738, 181994, 61028, 171096, 185744, 185760, 15160, 15169,
    185782, 185801, 185808, 185836, 185842, 130703, 185870, 175259, 153251, 185876, 185897, 15315,
    185912, 130714, 61324, 185935, 116434, 158576, 185937, 15484, 185964, 116489, 185968, 113012,
    174113, 185988, 186011, 158598, 178809, 186023, 186040, 51945, 153566, 186057, 186071, 186089,
    186107, 186122, 186135, 186149, 186160, 186186, 186198, 186223, 186225, 186252, 174162,
    186266, 182022, 182034, 182698, 164432, 126948, 186283, 182711, 186297, 186311, 16072, 138189,
    179025, 186333, 47182, 186342, 126395, 39853, 104393, 186365, 82584, 186375, 138305, 186387,
    165850, 6674, 52579, 182097, 186411, 186427, 143622, 186446, 186461, 104650, 186468, 186483,
    179162, 119812, 186510, 131156, 186526, 104854, 138567, 186528, 16635, 186558, 186571, 110611,
    153686, 186579, 186592, 62329, 186612, 186636, 168143, 186642, 186658, 186673, 167504, 186702,
    186715, 35782, 156177, 186729, 75973, 175844, 186736, 117405, 111614, 143800, 139027, 186756,
    186780, 186791, 186806, 97919, 186817, 155299, 29434, 83016, 186832, 30186, 35097, 182744,
    110767, 17098, 186852, 186873, 17107, 168829, 186892, 156257, 17157, 186900, 168842, 29496,
    32590, 186915, 186929, 186952, 186968, 98066, 93562, 186990, 171291, 187001, 187008, 187033,
    187054, 143822, 187056, 107465, 40611, 91806, 164561, 150877, 125401, 179645, 23515, 76055,
    187086, 187088, 113447, 187109, 187127, 187141, 187158, 187173, 179715, 107607, 182832,
    111095, 179773, 98406, 187184, 187206, 187216, 187240, 30227, 187254, 40817, 187265, 166180,
    187292, 187298, 18001, 160372, 187317, 94582, 187332, 187344, 187364, 187380, 118129, 187394,
    68687, 187415, 32723, 46474, 187435, 33839, 63779, 187441, 53726, 53738, 187471, 76453,
    149118]
private theorem eq22c450 : m22c0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [33853, 87168, 43026, 7329, 18355, 78713, 53803, 74400, 7394, 64192, 142114, 84637, 7471, 45631,
    35949, 30402, 43612, 181397, 47410, 111262, 7477, 64293, 180279, 176258, 43701, 41330, 18540,
    106052, 154502, 27418, 43650, 176208, 43672, 64169, 181435, 187477, 27483, 113627, 187497,
    702, 134480, 1168, 112130, 151681, 106175, 74076, 18594, 47908, 106198, 54362, 93816, 92501,
    79186, 144924, 8638, 187517, 19354, 27728, 187522, 126691, 33912, 78361, 36043, 42833, 64739,
    26501, 75019, 68941, 133215, 48157, 1983, 1427, 19400, 48283, 8208, 43113, 8587, 54000, 83938,
    183022, 183356, 187549, 114703, 45815, 140053, 111316, 110849, 19082, 8351, 144269, 54943,
    182450, 21297, 48478, 181585, 121980, 169619, 187564, 161557, 66410, 36718, 2459, 181717,
    109926, 187569, 65689, 173419, 157045, 50161, 12211, 177063, 177437, 182547, 187599, 187613,
    49679, 3562, 177455, 2776, 114632, 187629, 4216, 26893, 187641, 102926, 187656, 96982, 3794,
    187669, 20221, 34799, 41384, 34028, 101066, 47998, 72167, 1671, 187690, 1758, 34288, 176997,
    3260, 3265, 175373, 135862, 109962, 57780, 49331, 119288, 12883, 50064, 152006, 110025, 96304,
    50183, 56900, 75313, 50685, 50719, 187703, 84835, 118565, 177042, 120971, 96404, 3430, 181625,
    144479, 50817, 58701, 96540, 2705, 43250, 66845, 101854, 183651, 76415, 20175, 26925, 96598,
    135567, 111450, 93995, 187712, 75232, 149339, 187742, 25590, 66096, 93144, 88209, 22184,
    111299, 28299, 22236, 44317, 72311, 121086, 136757, 76632, 41856, 74263, 50999, 181950,
    123709, 181967, 187745, 152876, 123766, 178378, 187765, 187791, 187796, 22888, 178550, 187812,
    187829, 187847, 88625, 174085, 23104, 187871, 187884, 25983, 187897, 187913, 182057, 187928,
    61873, 187949, 187959, 187976, 141334, 187994, 6516, 188006, 16484, 188027, 158865, 188039,
    188051, 126981, 188071, 188093, 124973, 68274, 68295, 182181, 182782, 91591, 159317, 125268,
    94250, 42189, 163210, 188097, 188122, 188129, 68506, 179806, 188151, 17945, 188167, 181012,
    188181, 41020, 41083, 188192, 111107]
private theorem eq23 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [35388, 32786, 111623, 23925, 33968, 188210, 176193, 159827, 100519, 181413, 181472, 18882,
    69552, 70674, 78666, 73521, 85574, 76484, 176333, 141839, 85561, 105895, 47949, 20298, 26308,
    151716, 181453, 18815, 30364, 64002, 29762, 188236, 188250, 106088, 34015, 188257, 9760,
    10850, 83722, 107677, 1159, 33998, 27532, 109861, 121820, 19006, 1763, 188276, 8324, 8406,
    181088, 1234, 76769, 106550, 118332, 43767, 176395, 93781, 34458, 112913, 21466, 142609,
    188302, 85914, 65724, 44248, 11115, 188313, 145709, 36774, 45682, 94860, 176400, 69266, 64622,
    47920, 188334, 64588, 10744, 48911, 127462, 176760, 188338, 24767, 145101, 65617, 26522,
    101376, 176872, 101539, 102727, 145619, 79961, 177287, 74494, 181612, 120952, 28636, 30933,
    134587, 95162, 188359, 101738, 188378, 3660, 37873, 26861, 57240, 188396, 11634, 58427, 21097,
    13130, 101911, 4293, 136748, 155008, 188411, 158380, 174019, 188428, 153545, 178894, 188432,
    45211, 167419, 188456, 188466, 156249, 182145, 159163, 182171, 31091, 35111, 160441, 62860,
    91626, 32562, 188480, 62977, 188510, 105376, 98436, 63606]
private theorem eq24 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 24 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [47, 181185, 35388, 32786, 18342, 188525, 70601, 111623, 23925, 100519, 181413, 88022, 69172,
    92414, 63929, 78666, 105876, 26180, 73521, 18877, 188543, 150392, 31255, 27622, 150341, 31626,
    24260, 188554, 35992, 1159, 48863, 24221, 109861, 188562, 188588, 27654, 165220, 10239,
    188605, 9760, 10850, 47008, 33170, 8122, 100104, 19704, 45711, 34015, 188257, 21466, 142423,
    142609, 188613, 85574, 76484, 131778, 70784, 48160, 8164, 29938, 25030, 94663, 27852, 19500,
    98706, 10702, 113733, 55220, 36899, 45961, 79774, 101364, 188625, 101520, 48695, 161785,
    94362, 129169, 114308, 79522, 50753, 57942, 188648, 188357, 25367, 3660, 28789, 133433,
    158380, 188663, 45211, 188685, 156249, 32562, 53142]
private theorem eq25 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 24 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [47, 32786, 18342, 70601, 100519, 111623, 23925, 105876, 78666, 33968, 70648, 176193, 69552,
    7980, 180244, 188210, 105870, 181453, 35543, 26180, 92414, 176333, 105895, 188543, 33998,
    29762, 31626, 83720, 188554, 1159, 30373, 33170, 106550, 121820, 31255, 19006, 188588, 27654,
    165220, 98706, 151716, 27532, 96148, 151661, 188696, 188257, 10239, 142649, 44252, 64002,
    64388, 19704, 45711, 7710, 188717, 71953, 188733, 188739, 55220, 1763, 21466, 160905, 188764,
    65724, 56247, 20112, 188770, 37945, 76484, 8324, 29938, 176400, 54565, 131435, 27852, 176395,
    77223, 172102, 188798, 48911, 188804, 79774, 44382, 145101, 65617, 188625, 142609, 10257,
    188819, 94362, 177287, 56881, 25322, 181612, 120952, 28636, 188648, 188357, 3660, 188844,
    129303, 70956, 188858, 188869, 167227, 188894, 6238, 188901, 130956, 162891, 45211, 31091,
    188913, 188936, 91626, 32572]
private theorem eq26 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 24 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [181185, 35388, 188525, 70603, 181413, 111623, 23925, 26182, 73521, 188210, 126838, 159827,
    18882, 92446, 33968, 18630, 118300, 18815, 111216, 105876, 63929, 141839, 85561, 18877, 27532,
    188236, 24260, 107677, 35992, 109861, 188955, 47008, 76769, 121820, 19006, 150341, 188562,
    27654, 165220, 19500, 26308, 33998, 107743, 34015, 135034, 8799, 151803, 188605, 85918, 30364,
    1062, 19704, 48041, 45711, 79023, 101011, 9576, 155615, 101366, 188276, 142609, 188974,
    188987, 188302, 159858, 79493, 57909, 79543, 85574, 70784, 8406, 69266, 100951, 94663, 100988,
    93781, 113733, 189001, 48911, 127462, 36899, 21349, 106669, 145101, 189020, 189030, 21466,
    9235, 102727, 145619, 94362, 74494, 86232, 30933, 125992, 149635, 188648, 188359, 10366, 3650,
    20969, 70071, 81392, 157899, 14610, 158380, 175612, 131085, 73388, 189049, 189063, 189082,
    156249, 182145, 189091, 62977]
private theorem eq27 : m23 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 24 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [33853, 47, 181185, 35388, 32786, 7329, 18355, 18342, 188525, 47320, 18442, 70601, 188554,
    35992, 78666, 105876, 26180, 73521, 27249, 7443, 84637, 7471, 71516, 27243, 187479, 150392,
    7747, 27481, 27622, 64269, 92414, 63929, 111262, 18488, 64293, 88719, 150240, 24194, 31626,
    24260, 88030, 106052, 154502, 69180, 19500, 98706, 41612, 92814, 1431, 19404, 189113, 167931,
    8122, 100104, 188562, 188588, 27654, 165220, 33195, 43641, 135213, 48143, 94663, 19704, 45711,
    27852, 69780, 49238, 53923, 47489, 68940, 131778, 70784, 48160, 1982, 29938, 131636, 110849,
    19082, 975, 144924, 187522, 127083, 189001, 44382, 156640, 21466, 101520, 142609, 48695,
    189131, 37113, 80076, 45871, 50413, 20870, 31693, 136558, 78361, 36043, 189138, 133215, 41384,
    19664, 1169, 101066, 48157, 112131, 29747, 189156, 34015, 188257, 35595, 189177, 55907, 27894,
    77346, 113733, 182448, 126706, 36899, 111697, 79774, 189189, 145057, 20517, 161557, 188625,
    175373, 161397, 135862, 35522, 189205, 189230, 26791, 88156, 189237, 161785, 49331, 20676,
    149568, 50068, 94362, 129169, 114308, 189250, 109221, 108634, 11148, 11167, 189279, 56900,
    87714, 79522, 57870, 187703, 28608, 50755, 57942, 30637, 37758, 133016, 34631, 188648, 21684,
    189292, 187613, 25367, 136822, 93034, 80520, 26816, 20886, 187629, 189310, 166434, 11460,
    28789, 172858, 189320, 15066, 178550, 187808, 6516, 189341, 188002, 148394, 154193, 91843,
    125656]
private theorem eq28 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [63806, 47228, 181397, 47410, 100431, 125773, 111623, 23925, 78713, 53803, 180244, 18630, 18877,
    188543, 189353, 189371, 54000, 83938, 8638, 100730, 64836, 27728, 145319, 165157, 50999,
    157899, 187897, 188901]
private theorem eq29 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 24 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [12, 63806, 47228, 18877, 188543, 68990, 77148, 107785, 891, 151449, 47751, 189382, 189395,
    189409, 189432]
private theorem eq30 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 24 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [14, 63806, 23925, 69057, 188543, 64388, 77148, 1159, 180426, 29762, 31255, 8638, 142466, 71982,
    189409, 50999, 121293, 188901]
private theorem eq31 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 24 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [12, 47228, 111623, 7427, 18877, 68990, 1062, 109861, 8728, 188236, 150341, 27728, 189382,
    189440, 163804, 189459, 157899, 187897]
private theorem eq32 : m28 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 24 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [33853, 47, 18342, 18355, 32786, 7329, 70601, 23925, 78713, 18434, 78666, 105876, 45671, 70648,
    26180, 181041, 105895, 47410, 84637, 83720, 127064, 7471, 24089, 180244, 18540, 30373, 74674,
    188554, 29762, 74931, 7747, 92414, 63929, 7477, 64293, 150392, 462, 88719, 35949, 154502,
    31255, 105870, 181435, 189476, 33170, 188543, 31626, 106052, 1159, 88022, 96148, 188588, 702,
    31556, 19500, 45711, 106175, 98706, 48863, 151729, 76823, 1431, 975, 151661, 188257, 765,
    189489, 45815, 189138, 133215, 64388, 19664, 100104, 187517, 27654, 54908, 113621, 165220,
    167931, 144127, 10239, 142423, 176208, 29938, 112131, 25030, 54565, 189156, 144924, 19619,
    54943, 8591, 77346, 21466, 183022, 49238, 80076, 144479, 33195, 76484, 20251, 48110, 101066,
    48160, 1982, 19704, 27852, 100988, 100730, 188717, 19354, 189177, 75019, 188625, 49156, 37113,
    88156, 156383, 37871, 26816, 181746, 136558, 37945, 72311, 75394, 78361, 85920, 131435,
    110849, 8208, 19400, 77223, 189511, 10702, 188733, 151754, 134382, 182450, 189531, 111697,
    21349, 79774, 20517, 66410, 3265, 1946, 20090, 26799, 10934, 188770, 12883, 56302, 50064,
    87710, 94362, 106823, 189250, 77391, 56881, 25322, 96312, 108634, 11167, 56900, 189544, 34572,
    96771, 177433, 42563, 188357, 86397, 187615, 136822, 26832, 20886, 188844, 28789, 114703,
    189320, 73717, 110918, 46189, 57534, 57547, 70956, 98877, 189557, 50999, 189578, 189590,
    51703, 167227, 189609, 164986, 187976, 130936, 187994, 188006, 162891, 45211, 68318, 74634,
    189619, 73423, 188685, 148394, 174535, 188913, 188936, 17128, 40540, 188097, 125656, 76127,
    41020, 63711, 118198]
private theorem eq33 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [53803, 47429, 7394, 111262, 100519, 43707, 69552, 7980, 24525, 78935, 160549, 188208, 176333,
    189635, 181397, 36125, 42833, 27483, 19312, 53857, 27418, 41612, 47751, 142114, 69057, 47008,
    140053, 33998, 48157, 77064, 48283, 27728, 142466, 41667, 106408, 183356, 65724, 182547,
    11456, 68915, 68941, 131778, 41384, 83938, 26553, 176400, 74396, 69216, 176395, 47670, 188739,
    169619, 30609, 41472, 65617, 37639, 188764, 114325, 75209, 66549, 2528, 20870, 3794, 111299,
    33732, 131760, 49771, 189658, 178550, 189668, 45133, 159099, 121426, 31091, 189685]
private theorem eq34 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 24 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [14, 63806, 181185, 188525, 27622, 35992, 189635, 69180, 69057, 70674, 127083, 53923, 41612,
    68940, 131778, 92814, 77148, 142466, 188739, 172102, 36899, 142823, 189409, 166376, 75209,
    57870, 79995, 11456]
private theorem eq35 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 24 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [14, 35361, 47429, 189706, 54039, 69057, 53857, 19312, 69180, 176333, 69552, 27418, 142114,
    41612, 68915, 70674, 180426, 47751, 142466, 30609, 36125, 54386, 77148, 106200, 26553, 74396,
    45503, 69216, 33642, 47670, 188739, 172102, 188804, 189417, 145057, 101971, 37639, 41667,
    166376, 114325, 75209, 94402, 20842, 3492, 145213, 66801, 80691, 156905, 136721, 33732, 2990,
    189721, 189658, 189743, 189744, 189668, 189767, 159008, 159099]
private theorem eq36 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 24 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [181185, 18488, 47429, 53803, 111262, 100519, 188525, 69180, 27249, 27622, 73521, 35992, 181397,
    41612, 47733, 140053, 83938, 8122, 187522, 127083, 83991, 142609, 189776, 45871, 50413, 58659,
    11456, 53923, 36043, 68940, 131778, 41384, 135213, 70784, 48157, 26553, 94663, 8638, 85839,
    27728, 189113, 21297, 36899, 142823, 145057, 135862, 65689, 183356, 149568, 129169, 114308,
    79522, 79995, 50755, 188648, 189292, 187549, 20870, 189658, 5592, 178550, 187897, 189800]
private theorem eq37 : m33 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 24 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [33853, 181185, 188525, 7329, 35388, 18355, 70603, 111623, 53803, 47312, 73521, 26182, 53781,
    126838, 105876, 7386, 85561, 181397, 7471, 107677, 35967, 84637, 95979, 18630, 41330, 188955,
    43052, 35992, 188236, 120420, 64269, 92414, 63929, 111262, 180279, 27622, 139916, 18488,
    45631, 106052, 150341, 118300, 64169, 127030, 47008, 18877, 24260, 154502, 109861, 69172,
    107743, 188562, 19222, 134480, 98706, 19704, 151681, 19500, 19683, 24221, 69285, 131636,
    19404, 34015, 189823, 8799, 25235, 189138, 1062, 19664, 140053, 48157, 8122, 27654, 165220,
    126691, 187497, 43790, 189113, 189837, 188613, 188605, 43650, 1169, 70784, 8164, 100951,
    29747, 189841, 187522, 144269, 43117, 189189, 142609, 69780, 183356, 136558, 66845, 43641,
    85574, 68940, 131778, 41384, 8428, 189865, 94663, 131435, 45711, 64836, 79023, 33912, 35595,
    26501, 36899, 89091, 189230, 189131, 189885, 80076, 44569, 166434, 189901, 79543, 75232,
    189916, 36043, 74882, 1427, 48283, 100988, 19082, 77223, 27894, 113733, 21297, 126706, 187690,
    189928, 45961, 48560, 21349, 34168, 155615, 189948, 161557, 101513, 189213, 181320, 87675,
    49331, 162026, 102036, 34556, 75313, 189957, 187703, 57909, 189969, 28608, 30637, 133016,
    177050, 125992, 122269, 149635, 86309, 188648, 74130, 21684, 10366, 187549, 25367, 93034,
    177451, 128552, 3650, 57151, 187629, 11460, 129451, 11533, 58355, 189989, 70071, 142940,
    86123, 85299, 178212, 107942, 187759, 22888, 187812, 158380, 175612, 190013, 190025, 190045,
    190049, 187897, 190077, 134404, 190085, 189049, 16842, 190106, 189082, 189091, 53142, 190124,
    154193, 163210, 91843, 190130, 179806, 17837, 40909, 190148]
private theorem eq38 : m22 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [78713, 64382, 74400, 181413, 64293, 176256, 18882, 92446, 46495, 33897, 33970, 35415, 141839,
    100488, 47410, 64739, 48127, 187477, 190162, 182403, 43672, 92814, 151449, 64192, 33170, 7427,
    45815, 71658, 133215, 27532, 8208, 8638, 190177, 189440, 140191, 183022, 188302, 136818, 2776,
    160561, 101066, 48160, 1983, 54000, 69266, 106345, 73566, 54587, 93781, 8932, 101091, 135698,
    127462, 127205, 9576, 187569, 188974, 190206, 69431, 65751, 12231, 50413, 187641, 26925,
    169909, 90318, 86554, 190218, 141292, 15353, 6516, 190225, 138598, 62750, 62977]
private theorem eq39 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 24 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [12, 47228, 47, 18342, 150392, 188554, 100488, 88030, 7427, 181472, 156640, 47489, 68990, 41612,
    92814, 48160, 1982, 189382, 55532, 106669, 9576, 189440, 188625, 189237, 190206, 156716,
    96735, 136818]
private theorem eq40 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 24 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [47, 88719, 64382, 78713, 181413, 64293, 18342, 88030, 7443, 150392, 78666, 188554, 47410,
    92814, 64795, 45815, 54000, 100104, 144924, 156640, 72395, 21466, 48741, 136818, 20870, 31693,
    47105, 78361, 47489, 133215, 48143, 101066, 48160, 1982, 29938, 106347, 27852, 8638, 27728,
    180385, 167931, 55907, 55532, 66410, 188625, 175373, 183022, 173419, 161785, 156716, 94362,
    129169, 87714, 50755, 57942, 50413, 189310, 114703, 50999, 6516, 190225, 124783, 139123]
private theorem eq41 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 24 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [12, 23939, 64382, 43076, 149241, 182403, 7427, 190160, 88030, 141839, 18882, 43672, 64192,
    92814, 181472, 160561, 8728, 151449, 101091, 189440, 47914, 68990, 69568, 48127, 106345,
    73566, 190248, 190269, 54587, 8932, 55907, 189390, 190177, 127205, 36545, 106669, 9576,
    189030, 190206, 190277, 96735, 12231, 190291, 37258, 190312, 183638, 83901, 190334, 114538,
    31776, 86554, 116133, 190343, 141292, 190225, 23214, 190353, 190382, 138598]
private theorem eq42 : m38 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 24 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [47, 7329, 32786, 31151, 23925, 35875, 71500, 78713, 121794, 204, 160549, 180244, 84637, 88332,
    83720, 176227, 100519, 78776, 105895, 43707, 190392, 87386, 176193, 7394, 142114, 18568,
    64169, 7477, 23990, 35949, 181435, 69552, 70674, 176208, 18691, 27418, 47461, 190410, 76484,
    100289, 96094, 132829, 176293, 176333, 134355, 462, 131397, 29762, 118332, 176420, 190418,
    45661, 149249, 45528, 181088, 176400, 106550, 47920, 96148, 76590, 54220, 31255, 19006,
    176395, 24403, 8264, 47621, 94722, 30552, 181279, 183871, 765, 183920, 100667, 43749, 111633,
    19312, 190439, 144924, 34093, 54655, 182989, 77128, 98706, 8551, 47084, 182420, 92492, 169112,
    161355, 144102, 113627, 190463, 108248, 74882, 47949, 75019, 8591, 36201, 41612, 1168, 54362,
    106109, 1159, 74396, 100913, 47998, 25030, 71129, 112149, 19727, 19400, 47908, 54689, 71915,
    46554, 64606, 131582, 113724, 20345, 9376, 144172, 86181, 9045, 133151, 145011, 181077,
    190471, 184166, 95992, 161518, 10658, 188739, 172102, 31246, 10774, 156694, 149403, 65617,
    56142, 101539, 189784, 142630, 49256, 65724, 44248, 189489, 56816, 190489, 50161, 4123,
    136028, 70956, 35743, 44017, 190496, 55840, 190518, 96217, 190535, 190559, 135671, 181675,
    144979, 188733, 188798, 10006, 48911, 55237, 48478, 27784, 184056, 176760, 10105, 9499, 69371,
    190561, 176997, 36701, 71069, 72374, 184074, 163805, 190583, 10169, 2457, 176832, 187569,
    41667, 173401, 176862, 37015, 183022, 20090, 69400, 190606, 102688, 190619, 150494, 80640,
    111352, 101677, 85256, 190633, 102123, 88183, 11052, 96303, 96312, 34556, 190654, 188313,
    66706, 95132, 21755, 75221, 144479, 45505, 188378, 90083, 190661, 37311, 66801, 28760, 3660,
    30045, 12469, 2845, 57215, 106995, 72286, 33357, 106473, 50867, 111479, 108395, 50891, 160106,
    136757, 1465, 135379, 36595, 101087, 45945, 113172, 189511, 122045, 190687, 190688, 190719,
    181585, 133965, 176738, 190722, 48978, 76876, 109907, 56035, 56091, 120857, 21400, 3260, 2442,
    79301, 190740, 190755, 109981, 101654, 49399, 119986, 161804, 102066, 184393, 145328, 74494,
    152021, 56926, 190775, 3296, 181612, 84835, 161628, 31891, 96771, 190793, 2606, 190803, 37758,
    119175, 190819, 177437, 42563, 190842, 166033, 49602, 187599, 181625, 26815, 50817, 74543,
    37871, 176940, 94920, 89557, 180608, 190863, 4202, 136089, 36774, 20936, 10458, 177320, 73717,
    37945, 57516, 25629, 102952, 87749, 44317, 11781, 190875, 189557, 127578, 190889, 177274,
    36718, 21507, 80324, 98796, 166376, 113255, 120002, 177287, 190900, 66647, 118459, 190291,
    181225, 2705, 89571, 58192, 136096, 177175, 99769, 42933, 41440, 107033, 33732, 154853,
    156926, 190925, 190930, 115031, 190957, 76418, 190974, 22353, 190977, 190992, 191020, 30069,
    191035, 157199, 59087, 191045, 191068, 191082, 94202, 191090, 75488, 191106, 115219, 115259,
    86719, 13434, 165589, 157278, 115356, 177657, 182881, 191134, 191142, 177687, 191156, 13558,
    191170, 191184, 191202, 191228, 44920, 191240, 191261, 177737, 177751, 191267, 38434, 129719,
    137163, 191294, 181885, 38494, 91046, 191308, 166893, 166901, 191326, 191331, 13983, 162523,
    172042, 149916, 155755, 191346, 191367, 178122, 67573, 191389, 132228, 137683, 172205, 191401,
    191418, 97900, 137768, 178187, 157879, 191427, 191450, 191470, 14545, 191485, 81475, 51032,
    115701, 191503, 185334, 32187, 103166, 182677, 176070, 189658, 188858, 191510, 29071, 51444,
    126155, 191525, 191538, 182385, 191552]
private theorem eq43c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [191581, 182903, 191595, 191610, 187791, 178465, 110318, 187796, 60801, 39234, 191623, 191637,
    185712, 191662, 109291, 130572, 5800, 130595, 191679, 191681, 171098, 171104, 188428, 51679,
    156054, 191702, 143370, 188894, 191722, 191735, 191748, 147238, 178784, 191763, 191787,
    191804, 178811, 178833, 186023, 153545, 191821, 191836, 61510, 127956, 15687, 191846, 186196,
    82268, 191861, 147550, 182022, 6238, 191880, 191903, 191912, 191933, 182711, 191940, 191960,
    191972, 61838, 39798, 191985, 130936, 192012, 192025, 179025, 192042, 39965, 82608, 162909,
    192062, 192071, 128509, 192085, 192099, 74634, 192121, 192139, 192153, 192163, 168474, 82913,
    192190, 125078, 143800, 189619, 192193, 186756, 186806, 159163, 192212, 182171, 192236, 31091,
    192247, 97942, 112744, 150115, 192269, 62732, 192282, 91591, 32572, 83119, 192301, 163076,
    97991, 192304, 154146, 159317, 192330, 192339, 192356, 192379, 188480, 192389, 62949, 84952,
    91714, 40540, 17378, 45608, 192406, 175661, 109358, 192427, 105354, 148652, 179589, 98200,
    144808, 192436, 148711, 143853, 23515, 117809, 179670, 192454, 100095, 187123, 192476, 192482,
    192505, 192512, 125620, 182832, 179773, 23616, 41020, 18128, 118175, 42304, 41093, 70590,
    105703, 192543, 118198, 188192, 192552, 180157, 192567, 63779, 53738]
private theorem eq43c450 : m43c0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [63829, 47259, 27169, 83, 35455, 35361, 23895, 120, 68902, 182300, 134916, 42382, 24509, 43544,
    71531, 63950, 181397, 71516, 192582, 24145, 127064, 139726, 30297, 111262, 47410, 47337,
    180281, 18510, 181, 100429, 45631, 64192, 53857, 27292, 27228, 19048, 176240, 180271, 43892,
    183189, 140110, 26219, 27601, 20292, 176309, 150387, 187517, 64293, 160630, 176345, 176550,
    18686, 149234, 71693, 54802, 27379, 150375, 163702, 111936, 176441, 192600, 24439, 192616,
    54142, 74760, 160880, 42833, 135281, 140053, 93816, 71136, 164801, 556, 568, 19419, 991,
    100781, 8324, 69607, 8876, 33998, 92620, 45503, 180401, 128675, 30430, 72125, 119059, 42479,
    909, 68941, 92665, 8428, 48020, 100967, 41626, 150362, 176566, 54463, 145142, 74025, 42859,
    24529, 1983, 77155, 96017, 192639, 192641, 47957, 42504, 30398, 19766, 87405, 36846, 1503,
    84686, 55888, 65180, 21362, 182348, 34196, 160905, 188764, 9320, 161462, 75148, 11171, 76502,
    73710, 93144, 107099, 100875, 33288, 83938, 1454, 19290, 181513, 176975, 41661, 173103, 55147,
    192658, 192681, 109599, 109602, 133129, 34158, 72008, 77494, 142547, 74193, 165382, 176883,
    10239, 182877, 10902, 84027, 28008, 152006, 50127, 149280, 157045, 192691, 192704, 11115,
    95078, 12184, 66702, 177061, 89393, 192727, 102225, 86359, 58624, 12320, 175008, 56992, 3452,
    177154, 20861, 41741, 110874, 180635, 127301, 21137, 37556, 46195, 20221, 107082, 25047,
    100693, 8208, 114136, 85948, 192739, 192758, 184183, 3035, 176696, 192774, 192792, 128618,
    192808, 142401, 176825, 184373, 19957, 30842, 27961, 152208, 192830, 107759, 176646, 177410,
    66481, 129123, 28504, 25292, 99818, 122486, 56900, 88198, 114074, 174971, 177307, 30877,
    56382, 152318, 120952, 30933, 37762, 177097, 50793, 80142, 30970, 176923, 93957, 93981,
    181747, 136561, 142874, 140722, 188844, 58264, 93855, 192844, 26893, 192859, 20195, 145546,
    50918, 67154, 50547, 34807, 49771, 66179, 118494, 58578, 177541, 59094, 192864, 129641,
    192882, 4372, 4444, 177624, 80956, 13532, 192901, 38419, 177784, 192924, 33385, 181894, 75574,
    115508, 175920, 14297, 183088, 67603, 178225, 132266, 178292, 157991, 192930, 158011, 188411,
    146706, 152922, 192945, 192963, 130401, 178378, 133927, 134138, 189745, 192983, 193007,
    193016, 6204, 193033, 178828, 193041, 162664, 174187, 150683, 193062, 164109, 186357, 82670,
    193080, 52604, 193099, 193118, 193125, 138955, 182203, 154014, 17188, 193149, 148468, 108043,
    163271, 45375, 179605, 174678, 105376, 193154, 161183, 17710, 193171, 183135, 180053, 180075,
    143991, 193187, 181177, 193212, 155430, 193218, 139623, 183178, 92380, 193247, 53752, 180182,
    88003]
private theorem eq44 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [63806, 26, 47227, 60, 7326, 132559, 181041, 159827, 105906, 387, 142111, 164354, 193253,
    180289, 24940, 193278, 64024, 23983, 64739, 183284, 974, 131419, 180505, 79667, 89230, 109830,
    109848, 77798, 54386, 8163, 1013, 8723, 176273, 1332, 64931, 7705, 120431, 183278, 1476,
    98909, 151876, 2205, 55997, 181308, 92695, 96766, 67075, 11846, 59027, 193285, 86702, 193307,
    193323, 193341, 193353, 180106, 183319, 141788]
private theorem eq45 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 24 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [193369, 63845, 244, 180228, 188535, 113319, 85520, 74717, 46801, 113485, 181465, 106052, 23983,
    78361, 18586, 188563, 18540, 19704, 27728, 70648, 54386, 108090, 193378, 8163, 18932, 149162,
    19354, 183882, 64739, 30373, 27450, 47648, 54710, 792, 183957, 69198, 26555, 70970, 36447,
    134969, 84664, 47027, 193404, 47776, 75305, 79413, 71890, 1888, 37635, 159858, 169768, 11957,
    74121, 109848, 105868, 855, 78911, 101066, 77099, 48239, 183284, 34125, 25060, 92501, 69216,
    193410, 145592, 55471, 160393, 121980, 71159, 193426, 49238, 49973, 106823, 122505, 114280,
    66527, 89946, 80390, 65915, 169689, 145381, 156383, 4101, 96540, 12488, 183409, 114703,
    193445, 78528, 120136, 135605, 164704, 123766, 193462, 187871, 193480, 158740, 116978, 193496,
    193508, 193523, 193543, 168829, 193341, 188129, 125559, 117910, 76127]
private theorem eq46 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 24 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [63806, 47227, 193369, 7326, 132559, 244, 188535, 85520, 106052, 387, 181041, 70648, 149162,
    92531, 193253, 73537, 19704, 135309, 18630, 54386, 30373, 27640, 54710, 183957, 45452, 45815,
    54000, 26555, 64931, 134969, 193404, 106646, 74121, 193555, 109830, 109850, 855, 88871, 70970,
    182995, 69082, 36447, 7705, 974, 27450, 193410, 183278, 121980, 55576, 144974, 49210, 49973,
    159858, 89230, 169768, 28198, 106823, 122505, 114280, 66527, 2492, 50688, 193568, 145381,
    156383, 90404, 135605, 86702, 181967, 108704, 187871, 126267, 193480, 193508, 193543, 193341,
    76127, 105756]
private theorem eq47 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 24 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [26, 60, 132559, 26173, 159827, 193278, 180228, 70648, 387, 181465, 105906, 193253, 41384,
    54386, 180289, 69216, 149162, 792, 8508, 183882, 45815, 106198, 68953, 48283, 974, 131419,
    54512, 30373, 89230, 23983, 18630, 64739, 8163, 54000, 7705, 8351, 47027, 183957, 9880,
    151872, 79667, 55471, 2205, 56623, 55997, 79413, 65600, 95141, 3420, 136702, 109848, 88871,
    182995, 76769, 183278, 65104, 98909, 3045, 121980, 182327, 96766, 156383, 4101, 12488, 4216,
    114703, 181530, 59027, 164704, 193285, 183057, 38342, 60096, 60656, 193462, 193307, 158740,
    7022, 193597, 76127, 180106, 141788, 149118]
private theorem eq48 : m44 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 24 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [33855, 60, 70601, 35361, 109100, 134916, 181041, 134933, 24089, 180271, 181397, 188208, 26180,
    78666, 70648, 24145, 85614, 106052, 47410, 74025, 105868, 88022, 47519, 18586, 47291, 74674,
    45452, 53857, 78361, 68915, 18540, 33195, 244, 188563, 183831, 35438, 176448, 556, 193613,
    64293, 27228, 30373, 84664, 46801, 35543, 192616, 181465, 188543, 189138, 193620, 30297,
    78935, 74931, 27450, 188588, 19354, 188257, 106175, 168945, 183957, 88727, 48863, 76823,
    187517, 30579, 165220, 183945, 128542, 183874, 36314, 36125, 25060, 48360, 27654, 151661,
    29975, 144127, 8603, 20251, 54386, 34028, 27600, 105958, 160646, 144331, 69194, 909, 181292,
    77099, 48239, 26555, 164801, 1427, 20280, 45503, 69216, 71707, 19619, 142466, 188338, 37639,
    160905, 106431, 142423, 10278, 159858, 37113, 188770, 25322, 140243, 144514, 57642, 69607,
    19664, 34125, 19704, 92501, 54588, 88374, 100807, 45457, 140096, 83825, 74176, 193642, 88121,
    48589, 79774, 30609, 24799, 184373, 1946, 20575, 45984, 140193, 21466, 10239, 140071, 55798,
    26799, 169768, 152006, 134566, 114325, 108634, 50183, 156383, 95163, 184415, 96540, 144492,
    89652, 109848, 75394, 45815, 183850, 42859, 69628, 33288, 8872, 101066, 8163, 68953, 54565,
    48251, 55189, 79708, 20440, 188804, 71159, 142405, 131917, 34477, 20517, 188625, 128865,
    74193, 48685, 188764, 34317, 9248, 49238, 182877, 149443, 43242, 11957, 184310, 155530,
    106801, 106823, 150910, 114272, 89284, 75209, 2492, 34572, 184323, 89927, 57902, 89956,
    193654, 193679, 120963, 193683, 119857, 145381, 21663, 4101, 20744, 3452, 20842, 122164,
    193702, 72610, 118464, 181746, 182577, 94453, 188844, 142901, 193726, 114703, 96037, 99222,
    112375, 46189, 145546, 156905, 78528, 80613, 12799, 193729, 98877, 49771, 66179, 193745,
    146706, 108704, 189721, 189743, 178321, 14796, 193462, 133927, 86844, 5647, 5689, 141184,
    193766, 193788, 167153, 193794, 167227, 193821, 155185, 52181, 193831, 193848, 193865, 45133,
    193880, 158711, 16104, 193891, 186375, 162891, 131049, 193915, 186673, 35782, 159099, 193929,
    193939, 193966, 182782, 160521, 168829, 193341, 189685, 182791, 167729, 186988, 187054,
    174678, 193154, 187109, 161183, 17710, 76127, 193969, 63711, 46474, 93763, 139645, 187471,
    18318]
private theorem eq49 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [35455, 23895, 23983, 47337, 64192, 45631, 100429, 85520, 181453, 108090, 181, 71516, 29683,
    193994, 176441, 127064, 74717, 100589, 92459, 68941, 41626, 160630, 119059, 183189, 78911,
    27379, 194013, 27728, 72125, 106198, 33998, 92665, 8406, 78924, 194018, 101326, 75305, 135495,
    34158, 142547, 71890, 44170, 194046, 161462, 75148, 57993, 89997, 175008, 111878, 113485,
    100875, 24529, 1983, 83938, 54408, 92620, 47957, 160393, 192681, 56623, 56011, 77494, 1888,
    176883, 42479, 50626, 12133, 120952, 37762, 89393, 194056, 194076, 182594, 194088, 3782,
    127301, 192863, 99246, 111299, 90404, 107099, 118494, 194103, 194113, 158011, 192983, 194132,
    150683, 193125, 194144, 194163, 63096, 105376, 194184, 194193, 181177, 139623, 53752]
private theorem eq50 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 24 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [14, 35389, 18342, 23983, 26173, 47310, 47371, 180281, 69057, 33170, 85520, 92414, 71516,
    100429, 29683, 188554, 127064, 35480, 194013, 64686, 64002, 41592, 48110, 27728, 101971,
    24525, 64388, 7658, 71811, 43939, 27852, 189156, 70832, 151754, 56623, 108589, 94362, 4001,
    187615, 182594, 96942, 158011, 194132, 174113, 119636, 127378, 189767, 150683, 159008, 46364]
private theorem eq51 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 24 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [14, 35389, 23983, 24352, 68772, 35455, 33170, 180281, 85520, 193378, 108090, 71516, 43892,
    183189, 35480, 113485, 100429, 194213, 127064, 855, 33998, 78924, 127500, 27728, 106646,
    142547, 101971, 24525, 64388, 47957, 27852, 189156, 34109, 194238, 176697, 101326, 194240,
    3246, 1888, 75148, 108589, 194269, 156429, 129013, 194277, 194289, 4130, 182594, 194308,
    194103, 158011, 185706, 174113, 127378, 150683, 193125, 131338]
private theorem eq52 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 24 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [18342, 26173, 23895, 23983, 47310, 41302, 92414, 64192, 47369, 100429, 45631, 24525, 33170,
    181453, 29683, 41384, 171430, 47429, 68941, 48110, 975, 181490, 32865, 88737, 41592, 7658,
    71811, 100988, 54908, 119059, 78911, 106198, 33998, 48283, 79186, 189156, 27728, 189177,
    184251, 44170, 106447, 108589, 189320, 64388, 1983, 83938, 27852, 70832, 48528, 56623, 79325,
    92734, 50719, 120952, 12290, 187615, 96942, 99174, 111299, 4293, 107099, 14510, 185629, 86854,
    178488, 185706, 174113, 186149, 194332, 186900, 194341, 105376, 53752]
private theorem eq53 : m49 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 24 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [63806, 63845, 193369, 47259, 35361, 35455, 24499, 134916, 71516, 85520, 244, 18586, 139726,
    47410, 74025, 43892, 106052, 35438, 180281, 74674, 111878, 100429, 105868, 127064, 88727,
    188535, 180271, 193378, 33195, 70648, 19048, 33170, 183189, 18510, 78666, 47337, 24145,
    108090, 176448, 113485, 64192, 127500, 120, 181, 30297, 30579, 183957, 53857, 45452, 74760,
    27450, 46801, 192616, 855, 140096, 194356, 192600, 19419, 54710, 193404, 19354, 155442,
    105958, 30373, 64480, 119059, 92531, 181041, 64931, 160630, 150362, 193410, 47776, 194371,
    69055, 92665, 134969, 76209, 181513, 27654, 87405, 176240, 100781, 135281, 54386, 71136,
    36447, 48360, 41626, 149162, 909, 68941, 8603, 193994, 33998, 77099, 164805, 19704, 111316,
    47957, 69216, 34109, 36980, 42479, 114599, 156383, 57642, 189138, 69607, 8876, 34028, 101066,
    83938, 171444, 96017, 26555, 70970, 92620, 19558, 100693, 88374, 1052, 194389, 2011, 65180,
    142466, 193642, 75305, 106646, 144974, 77494, 142547, 37639, 140193, 160905, 176883, 188764,
    34317, 194046, 194414, 55798, 135921, 106256, 169768, 75148, 125926, 150910, 129013, 11115,
    2492, 114074, 28561, 12979, 12184, 80390, 65915, 194423, 37762, 89393, 144492, 183409, 180635,
    120136, 67154, 135605, 107099, 66179, 45815, 42859, 69628, 33288, 78924, 106124, 77155, 54565,
    92501, 100807, 45457, 142159, 45503, 36846, 192739, 36851, 164624, 98893, 133219, 161426,
    140472, 134513, 83825, 160393, 192681, 101326, 36682, 188804, 113810, 56011, 71159, 101010,
    79774, 79413, 30609, 184373, 49933, 192830, 49199, 49238, 49973, 182877, 159858, 149443,
    101603, 43240, 176112, 194446, 79950, 122505, 114272, 89284, 66527, 66573, 34572, 57902,
    89946, 129192, 30877, 152318, 30933, 11236, 89360, 119857, 145381, 192727, 194076, 20901,
    182577, 194458, 131726, 45887, 182594, 94453, 188844, 114641, 58264, 93855, 140750, 114703,
    109850, 127301, 192859, 129303, 184591, 21137, 145546, 173329, 37556, 177365, 127949, 90404,
    34807, 49771, 58565, 118494, 161208, 194468, 59094, 192882, 4444, 177603, 194481, 80956,
    14484, 194504, 194518, 192930, 158011, 146706, 108704, 141184, 194541, 171028, 194556, 5787,
    6204, 194573, 194579, 147462, 193480, 174187, 194600, 82432, 194618, 193125, 194624, 35123,
    193523, 188913, 193341, 193149, 148468, 194644, 167729, 194660, 194184, 194679, 125559,
    117910, 161183, 17710, 76127, 143991, 76746, 193187, 181177, 63711, 46474, 193212, 155430,
    193218, 139623, 53752, 180182]
private theorem eq54 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [63829, 83, 7326, 68902, 63950, 194692, 42382, 24382, 43544, 193253, 27292, 54142, 128675, 568,
    105939, 176441, 18686, 135309, 27379, 83776, 150387, 149234, 19766, 112911, 34158, 107759,
    28198, 157045, 192691, 11171, 24940, 100875, 140053, 88871, 1095, 54802, 48020, 192639, 19282,
    8344, 556, 183278, 41661, 9970, 133129, 135503, 30842, 194213, 32896, 20657, 66481, 50104,
    152006, 50127, 95074, 50688, 56382, 120952, 109830, 93144, 46195, 194717, 86702, 194725,
    194738, 32530, 194764, 105756]
private theorem eq55 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 24 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [14, 33855, 70601, 26180, 27228, 78361, 68772, 68915, 128675, 194776, 106175, 35480, 69194,
    48863, 193620, 556, 64293, 85614, 18540, 100875, 1095, 68953, 71707, 183874, 3246, 193426,
    128865, 194213, 45984, 184310, 155530, 50090, 152006, 194277, 25320, 84079, 120952, 193654,
    78528, 194798, 193729, 194805, 193821, 194738, 127376, 193848, 147707]
private theorem eq56 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 24 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [7326, 68772, 63950, 194692, 26180, 78361, 42382, 27292, 24382, 35480, 194776, 68915, 48863,
    128675, 106175, 43544, 88022, 54142, 183278, 58550, 188208, 18686, 48020, 64622, 134215,
    149234, 556, 194830, 112911, 34158, 25320, 194845, 187669, 194798, 24940, 112806, 18540,
    100875, 88871, 1095, 25047, 64539, 27379, 19282, 1629, 194856, 9970, 106610, 109602, 135495,
    3246, 193426, 194213, 32896, 20657, 37113, 188770, 50090, 50104, 125871, 194277, 50688,
    120952, 109830, 193445, 46195, 193729, 194717, 80847, 86702, 193821, 194725, 194878, 194738,
    127376, 193848, 147707, 174500, 194764, 105756]
private theorem eq57 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 24 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [70601, 83, 26180, 181397, 63950, 68902, 27228, 43544, 27292, 24382, 78361, 42382, 68915, 48863,
    128675, 106175, 991, 69194, 133215, 27379, 83776, 149234, 792, 144127, 3035, 34158, 11957,
    157045, 64293, 85614, 18540, 100875, 140053, 556, 19766, 183882, 41661, 113948, 194887,
    135495, 193426, 194213, 20657, 49289, 37113, 188770, 155530, 152006, 149280, 50183, 56900,
    120952, 99028, 12505, 99222, 78528, 46195, 193729, 129641, 194805, 123766, 193821, 193848,
    147707, 174457, 168829, 18318]
private theorem eq58 : m54 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 24 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [18355, 26173, 83, 60, 23895, 23983, 53803, 134916, 71531, 18586, 47519, 47410, 181397, 64192,
    18510, 27228, 74027, 53857, 181453, 18540, 64293, 35438, 45631, 26223, 78361, 106052, 181465,
    20298, 176309, 612, 792, 30579, 79071, 176345, 183957, 8324, 181292, 7935, 176448, 176441,
    92416, 29975, 27728, 41384, 24982, 27450, 84664, 19419, 160880, 183945, 29683, 100589, 69302,
    7876, 556, 568, 30373, 92459, 19766, 78462, 183882, 106198, 7846, 47638, 991, 68941, 140053,
    92665, 1983, 93816, 48283, 149162, 181505, 160646, 36314, 42833, 909, 78911, 69607, 64739,
    33998, 54000, 1427, 79186, 64588, 69198, 183850, 133215, 151729, 83938, 72125, 145254, 56623,
    20221, 34028, 27532, 19829, 54408, 68953, 181653, 131614, 24704, 155336, 184037, 134513,
    181575, 160905, 48787, 10278, 161462, 122067, 181732, 194911, 50685, 177063, 12320, 93957,
    2776, 37873, 94453, 22236, 45815, 8208, 145592, 184132, 192758, 25108, 184183, 79614, 55888,
    3035, 3045, 176715, 121980, 79708, 88121, 79413, 71890, 44170, 1946, 188764, 142649, 194914,
    173419, 194939, 114259, 28008, 145619, 150910, 152006, 79961, 172759, 89927, 94385, 166449,
    96349, 193691, 37762, 57993, 58624, 182573, 4101, 175008, 3452, 184529, 41741, 136541, 181747,
    194076, 156720, 182594, 4216, 194953, 96942, 127267, 114703, 181534, 109848, 93144, 87738,
    192863, 4293, 121086, 75394, 49771, 101066, 48251, 92501, 114136, 181564, 194964, 140472,
    182525, 176682, 37977, 9933, 55938, 34458, 128618, 182450, 188804, 48589, 71159, 142405,
    168529, 184375, 176872, 168962, 48713, 194985, 9320, 9817, 184121, 66473, 50626, 50064, 92883,
    134566, 157045, 95078, 56900, 34572, 194998, 184526, 56382, 102781, 120952, 28636, 120963,
    95141, 177089, 58701, 96540, 181538, 142874, 140722, 26861, 177199, 92788, 184343, 119194,
    112375, 111299, 20195, 4271, 107099, 85423, 195018, 184682, 122836, 192864, 95457, 195039,
    192882, 182646, 164708, 184804, 195051, 4496, 195062, 146098, 38261, 146129, 13532, 195076,
    195101, 173631, 4644, 177784, 177810, 32038, 181894, 115482, 123277, 59520, 195119, 38753,
    178172, 5204, 60096, 194103, 14510, 155008, 178272, 181967, 157991, 194113, 123766, 188411,
    192945, 195121, 192963, 193462, 178378, 5689, 178480, 178550, 15160, 132389, 167227, 147283,
    158598, 121658, 193831, 182698, 164432, 186283, 182722, 187928, 130975, 124630, 187994, 47182,
    195144, 186365, 116978, 182097, 186673, 195162, 179289, 35782, 75973, 195178, 193939, 111614,
    117442, 195187, 194144, 179325, 182181, 182203, 182782, 168829, 91626, 98009, 179548, 182791,
    93562, 187054, 161095, 182811, 105376, 193154, 187109, 188129, 195211, 76127, 193187, 105769,
    92380]
private theorem eq59 : m43 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [26, 47259, 35455, 27169, 43193, 35361, 70648, 43544, 127064, 111262, 387, 43654, 27292, 30297,
    63950, 159827, 47369, 107677, 180279, 181, 43892, 24149, 18815, 140110, 27601, 18594, 119250,
    182855, 64645, 64668, 160630, 19842, 24439, 106175, 176240, 27379, 131419, 27471, 180401,
    121820, 54463, 119059, 193278, 100781, 135281, 54802, 71136, 92620, 107702, 8351, 94142,
    144275, 182348, 76502, 180635, 42859, 54512, 1503, 79667, 2205, 1763, 21362, 65600, 9774,
    152303, 86359, 73710, 56992, 49679, 93981, 110874, 136702, 67154, 34807, 8876, 8428, 77155,
    25047, 69082, 41626, 8076, 171430, 41661, 55147, 176668, 176696, 192681, 127462, 195229,
    77494, 176825, 26522, 142547, 30842, 106409, 10239, 182877, 174971, 96766, 152318, 66702,
    102188, 30933, 44568, 176923, 20861, 43250, 129641, 195238, 97333, 177624, 72869, 182359,
    160192, 115510, 84316, 60656, 178326, 181994, 195260, 195269, 195292, 150683, 195301, 82670,
    193082, 52604, 193125, 195327, 17188, 148468, 118991, 195333, 17710, 181177, 141788]
private theorem eq60 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 24 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [33855, 35361, 70601, 109102, 41302, 24089, 111262, 74674, 78666, 26180, 180271, 70648, 43672,
    47310, 43650, 134933, 47369, 105870, 244, 119250, 165220, 7658, 78935, 74931, 35543, 183831,
    106175, 87405, 188543, 88737, 181490, 188588, 47291, 188210, 24149, 18594, 30297, 41592,
    20243, 27600, 111207, 121820, 27483, 151661, 12290, 34774, 88727, 71811, 19704, 54588, 171430,
    19354, 184251, 24799, 106431, 108589, 188770, 114074, 86357, 182547, 187613, 8603, 48239,
    54565, 140096, 27654, 1763, 188338, 21466, 182877, 184310, 114272, 114325, 50183, 154637,
    193679, 12211, 96404, 49569, 90006, 95163, 49679, 182577, 188844, 99174, 194088, 96037,
    129303, 99222, 119787, 98877, 146706, 185629, 141184, 193766, 174113, 165811, 82584, 186375,
    186642, 127003, 121426, 182744, 195327, 186900, 187088, 17710, 46474, 93763]
private theorem eq61 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 24 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [47259, 35455, 70601, 35361, 120, 43544, 74674, 244, 74717, 127064, 70648, 71516, 105868, 47337,
    111262, 78666, 180271, 63950, 19048, 100429, 188535, 30297, 54386, 140110, 88737, 27601,
    88727, 119250, 181, 183831, 46801, 24145, 8163, 69216, 27379, 160630, 188588, 106175, 119059,
    18815, 70970, 19704, 94142, 132759, 183784, 176550, 47027, 47776, 87405, 176240, 100781,
    135281, 8876, 134479, 144275, 47648, 54463, 192616, 96017, 26555, 92620, 164801, 41626,
    149234, 93781, 150362, 19354, 1503, 41661, 184007, 176696, 109599, 1888, 10239, 42479, 188770,
    86357, 172003, 194458, 96037, 37556, 34807, 42859, 33288, 77099, 48239, 54565, 42504, 45503,
    30430, 27654, 151661, 85948, 192739, 176975, 55147, 55471, 192681, 34158, 77494, 142547,
    30842, 21466, 49238, 182877, 75148, 184310, 50183, 114074, 89946, 66702, 80390, 65915, 30933,
    193679, 192727, 188844, 194088, 99222, 145546, 67154, 59094, 129641, 4444, 177624, 80956,
    38288, 182359, 192924, 185211, 84316, 132266, 158011, 146706, 189745, 192983, 193794, 193821,
    195352, 150683, 193891, 165811, 186375, 193125, 186736, 195374, 182744, 174457, 193543,
    193341, 148468, 125559, 161183, 159512, 17710, 143991, 181177, 139623]
private theorem eq62 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 24 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [70601, 27169, 63993, 43544, 43197, 41302, 154502, 63950, 181472, 107677, 43672, 18464, 159827,
    43654, 7471, 18815, 24149, 387, 18594, 140110, 47310, 47369, 18553, 181413, 73537, 88737,
    180279, 27601, 64645, 64668, 151681, 183784, 106175, 64883, 27428, 150387, 27563, 183831,
    150362, 46517, 176240, 41592, 7658, 131419, 27629, 19842, 87405, 1763, 47291, 111262, 135281,
    19070, 19082, 132759, 181490, 121820, 12290, 77099, 25015, 8351, 94142, 8076, 111207, 43767,
    93781, 70991, 19354, 1503, 184007, 132991, 102188, 86357, 182547, 187613, 49679, 37556,
    114124, 8876, 71811, 48239, 69266, 92620, 76769, 171430, 88069, 41661, 176668, 184197, 65148,
    2136, 79667, 109599, 127462, 184251, 49828, 77494, 176825, 26522, 30842, 3269, 109926, 184506,
    106409, 106431, 94909, 108589, 102727, 11115, 50183, 30933, 118565, 12211, 96404, 95162,
    44568, 3430, 93981, 177455, 182577, 96037, 99222, 184605, 11759, 119787, 13330, 195376,
    177624, 72869, 162389, 160192, 185211, 84316, 5127, 195393, 158011, 60656, 178326, 14987,
    181994, 195414, 15560, 195301, 82584, 138319, 186642, 186736, 121426, 182145, 154014, 182744,
    148468, 164141, 98156, 91806, 195424, 180038, 46474, 141788, 111115]
private theorem eq63 : m59 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 24 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [181185, 35388, 18355, 111623, 42349, 7361, 71502, 53803, 64144, 42382, 7471, 35415, 18630,
    47310, 109441, 107677, 181413, 190410, 176256, 85561, 36006, 159827, 18568, 87384, 64192,
    74400, 181435, 181457, 45631, 180279, 181472, 18882, 64169, 47457, 43650, 43672, 18695, 78776,
    85574, 128006, 176309, 183606, 85655, 195441, 141839, 139916, 131419, 188236, 8266, 43767,
    139776, 142362, 149190, 19439, 69266, 1234, 76769, 45682, 107743, 112149, 94318, 121820,
    150341, 93781, 183748, 176420, 176462, 64668, 176550, 189823, 85773, 8385, 79241, 88354,
    181490, 171430, 190162, 71929, 131530, 176513, 113635, 187522, 31203, 72121, 19500, 131582,
    64902, 134793, 19210, 176574, 195460, 64509, 187497, 85920, 54410, 20298, 26501, 183691,
    43117, 92814, 112130, 93816, 48239, 109861, 73566, 34028, 8164, 27699, 77099, 1427, 54996,
    76590, 106198, 71811, 192641, 20284, 181292, 47084, 106155, 128923, 161518, 133810, 89182,
    65453, 89185, 79335, 154583, 184148, 10629, 195475, 195488, 144172, 184225, 127462, 106624,
    55292, 106669, 9576, 195516, 128865, 176872, 9713, 72387, 188302, 25235, 85914, 87443, 195522,
    12211, 102203, 106928, 96942, 70071, 195537, 36851, 65458, 195563, 73659, 194964, 195573,
    2136, 122016, 1651, 72167, 9964, 10004, 109599, 169951, 121980, 184251, 190177, 169619,
    142194, 71983, 184056, 9499, 140581, 111124, 44137, 155615, 145101, 72372, 189020, 26522,
    184074, 10169, 195595, 195615, 181717, 163820, 28384, 65257, 183356, 190755, 181320, 56268,
    56302, 79950, 149280, 11115, 125945, 89927, 50235, 184524, 80025, 65903, 3338, 195631, 145693,
    122645, 106873, 169838, 177050, 4027, 190291, 195635, 190834, 99062, 188359, 12308, 73710,
    26815, 58049, 74221, 93081, 177175, 66845, 195649, 57240, 127267, 57312, 37498, 86500, 25506,
    57436, 120876, 184364, 149339, 195668, 141881, 184132, 9905, 180545, 140504, 106571, 55497,
    55567, 192808, 1758, 48560, 135503, 195687, 34260, 48602, 141901, 184267, 1837, 26655, 109926,
    9696, 177022, 45984, 152208, 184498, 76550, 69400, 145612, 87655, 195701, 119288, 152247,
    102727, 28193, 121726, 102036, 102754, 98933, 159953, 21617, 195724, 11148, 110033, 12950,
    56382, 34592, 152405, 28636, 88480, 122658, 118459, 169709, 80477, 180599, 12290, 140287,
    145709, 72602, 42600, 190669, 177455, 128552, 93049, 112342, 114632, 43250, 2845, 195738,
    93102, 189901, 108695, 183651, 195757, 195766, 26899, 79543, 129451, 20987, 195790, 111450,
    86123, 31797, 36811, 86024, 187564, 120603, 195800, 195819, 140659, 11937, 21567, 69461,
    184393, 96735, 131964, 30933, 155536, 3430, 177121, 56983, 165175, 129371, 75221, 66801,
    42670, 58299, 110158, 43266, 195835, 86554, 58432, 195854, 195860, 157089, 195884, 84158,
    114932, 129516, 195890, 84884, 132845, 195913, 145886, 195927, 182632, 191020, 195940, 90652,
    152499, 133315, 166681, 195957, 115259, 195979, 195989, 196011, 160133, 196022, 146143,
    184828, 13532, 196044, 173631, 44924, 196062, 196074, 196091, 196109, 196113, 73861, 184932,
    182938, 162389, 177854, 99442, 196128, 123140, 137212, 177860, 196150, 196160, 137242, 38490,
    157534, 123248, 196177, 146346, 160192, 170562, 168044, 196192, 166233, 152638, 196216,
    143132, 178008, 146415, 196231, 166926, 196245, 196257, 162473, 196282, 123447, 70253, 95546,
    196296, 91190, 102998, 196312, 81392, 181912, 50963, 196326, 157932, 194801, 107942, 196342,
    67679, 196352, 196383, 130243, 81542, 196387, 5252, 196414, 196421, 196436, 196455, 196478,
    196485]
private theorem eq64c0 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [185539, 196510, 178541, 22907, 60904, 196514, 196543, 196559, 61132, 196570, 196588, 196599,
    119553, 190013, 196619, 15315, 196627, 190049, 130714, 15394, 196652, 196660, 81948, 153315,
    196680, 84369, 196703, 196705, 196729, 126340, 70390, 196742, 162821, 196752, 182722, 193323,
    16072, 82449, 174224, 196771, 141334, 147751, 16117, 6501, 186338, 196793, 124668, 104435,
    196814, 138305, 52493, 196819, 116978, 196840, 196849, 190225, 32413, 179125, 39994, 196865,
    131085, 34956, 104635, 16511, 196881, 196896, 179162, 158865, 144731, 182953, 196915, 196932,
    167419, 155236, 143688, 73388, 16673, 131181, 196949, 196974, 188466, 186592, 16746, 62329,
    196980, 62406, 105004, 196996, 179243, 156249, 192212, 182181, 82994, 197013, 197030, 197055,
    194624, 192247, 171159, 117610, 148360, 182782, 35111, 32544, 193523, 197064, 160441, 186900,
    62860, 83119, 197086, 98027, 197103, 118993, 197114, 197124, 62949, 62977, 154257, 197151,
    159352, 17473, 197160, 187060, 40611, 91806, 179578, 197182, 91815, 87081, 197193, 98235,
    197212, 197220, 190130, 23536, 73468, 197238, 197249, 125541, 197275, 179681, 197280, 163439,
    187173, 197302, 197318, 17691, 197331, 179806, 83426, 179973, 197356, 197367, 118034, 197389,
    188167, 40909, 197396, 166180, 17968, 171350, 18001, 197418]
private theorem eq64c450 : m64c0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [30247, 24025, 83, 27169, 132557, 23939, 60, 69546, 31332, 76766, 41302, 204, 83695, 41203,
    27228, 63993, 47410, 27243, 7524, 41226, 35967, 64028, 134903, 64293, 181397, 24939, 7477,
    18553, 141815, 125775, 35949, 182403, 142114, 41262, 71531, 255, 41246, 18461, 63958, 35979,
    1257, 43193, 69082, 47951, 96094, 27629, 126691, 111262, 197428, 176354, 30552, 70704, 54044,
    139823, 180336, 1332, 183701, 100609, 127490, 24331, 54170, 139925, 70778, 197449, 160602,
    19842, 45815, 64739, 64883, 54362, 85810, 8739, 111207, 69302, 64645, 69198, 64725, 33295,
    181645, 8406, 27532, 168494, 190248, 47576, 495, 75072, 79133, 8547, 161597, 48110, 65403,
    78911, 1983, 1110, 176281, 64400, 131812, 92484, 31469, 136452, 47371, 70723, 68941, 48057,
    1217, 77107, 1027, 46554, 26472, 19282, 135116, 792, 27775, 132620, 41661, 161452, 184215,
    21259, 109029, 118542, 197459, 188974, 188987, 48787, 159940, 75128, 194999, 112324, 12469,
    20175, 197477, 100778, 71641, 54000, 180457, 47965, 70991, 1503, 85949, 45908, 19884, 135440,
    36516, 183385, 169423, 145041, 88139, 197488, 71069, 56674, 197505, 197530, 188605, 176897,
    106447, 121564, 197539, 101685, 163907, 157045, 111372, 197553, 50282, 11236, 188313, 57954,
    66706, 152333, 96404, 155649, 177061, 197569, 164217, 140304, 11355, 4161, 127815, 96567,
    94443, 156830, 177199, 89631, 160000, 57362, 26954, 11555, 96982, 177220, 97028, 69253, 48283,
    25074, 131825, 2010, 176974, 165393, 132604, 24704, 197587, 1719, 128635, 11890, 176738,
    172667, 181688, 176771, 127517, 197615, 56120, 2442, 88981, 46061, 176628, 49331, 11999,
    12013, 102705, 133772, 197628, 65292, 161804, 145619, 49488, 177287, 197636, 28570, 12133,
    50324, 197656, 96416, 56426, 44568, 4101, 95213, 135971, 10366, 49679, 161838, 197677, 176954,
    132001, 90149, 170046, 25406, 12505, 29919, 74151, 80549, 12612, 136177, 102524, 197680,
    197709, 169909, 44745, 136232, 90333, 142236, 184653, 197719, 197740, 197758, 177523, 58935,
    177555, 67303, 146098, 197771, 4644, 197777, 59421, 129719, 132174, 115482, 177928, 197794,
    170642, 197822, 97703, 178017, 130313, 170810, 60769, 178521, 197839, 108743, 197852, 178615,
    124104, 180860, 197861, 197886, 197900, 178927, 197917, 197921, 197945, 188432, 182064,
    197964, 186297, 178970, 197983, 197994, 40029, 16484, 143644, 70425, 198004, 190383, 198024,
    198042, 104951, 62347, 198062, 16826, 198079, 198086, 198111, 98009, 167756, 96060, 188510,
    198112, 17512, 198132, 108972, 179755, 198153, 198165, 76984, 183549, 179849, 179863, 198177,
    198197, 171342, 141639, 92161, 180004, 181386, 40924, 92240, 40948, 198222, 183592, 148981]
private theorem eq65 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [47228, 18328, 63801, 23895, 107644, 35453, 7386, 176193, 78745, 73537, 18621, 73760, 85527,
    154515, 47342, 64044, 139722, 26173, 42833, 48006, 131637, 131397, 128030, 176584, 183372,
    56438, 86472, 86520, 69568, 25025, 48087, 180417, 48034, 36436, 27379, 41626, 74932, 85740,
    88454, 98751, 134551, 181351, 27807, 198239, 198240, 156428, 177341, 166424, 198264, 93291,
    33801, 156485, 115701, 105151, 198274, 179912, 99710, 183733]
private theorem eq66 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 24 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [23883, 18391, 19055, 43590, 18869, 7589, 193250, 319, 166019, 64099, 23998, 154502, 26173,
    36043, 94596, 188589, 41330, 45711, 8638, 126838, 69568, 35905, 100505, 25025, 54074, 69016,
    26424, 33912, 42833, 188955, 84664, 121899, 19766, 29816, 88103, 8876, 128056, 106345, 64932,
    135138, 27450, 128033, 64686, 198290, 55938, 127201, 65202, 198313, 114194, 184106, 20112,
    120910, 50347, 56438, 118302, 909, 71129, 41384, 1365, 24285, 48006, 106109, 19558, 54587,
    79186, 64428, 180442, 24692, 3045, 48512, 127755, 2459, 69780, 135950, 80337, 198329, 112004,
    189885, 89271, 96715, 49563, 86309, 145373, 2634, 177146, 187549, 12371, 140722, 101854,
    152350, 141975, 26966, 198347, 181774, 198367, 146966, 61043, 171104, 198374, 187928, 23240,
    124973, 105151, 97919, 198389, 192356, 94250, 26041, 165121, 17837]
private theorem eq67 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 24 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [18328, 23895, 35453, 23983, 176193, 64044, 43590, 126838, 73537, 23998, 78745, 85527, 69568,
    101066, 154515, 54587, 69016, 19766, 180366, 26424, 47908, 140053, 48251, 131637, 8208,
    131397, 188955, 176382, 183372, 26173, 180244, 42833, 83938, 25025, 111316, 48034, 128033,
    88103, 25098, 24692, 176584, 134551, 55938, 176715, 27807, 198239, 49128, 177031, 109751,
    56438, 86448, 135317, 113192, 106550, 85740, 98751, 165266, 55644, 71159, 2459, 156428,
    189885, 177146, 187549, 157064, 3562, 140722, 198264, 93291, 181774, 183443, 180692, 137458,
    156485, 146966, 183532, 179118, 23240, 198403, 17837, 179912, 187292, 99710]
private theorem eq68 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 24 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [47228, 63801, 23883, 107644, 35453, 19055, 18869, 193250, 154502, 73537, 7386, 126838, 69016,
    36321, 85527, 387, 31494, 45711, 180244, 69568, 188955, 92451, 29816, 88103, 85614, 140053,
    83938, 106345, 36436, 135138, 198290, 36541, 11057, 50347, 56436, 86472, 1365, 135317, 128056,
    131637, 48034, 113192, 64932, 27601, 84664, 64428, 85740, 10684, 2459, 169455, 106680, 184106,
    183372, 135950, 20112, 66507, 163899, 189885, 89271, 145346, 31892, 49563, 86309, 145373,
    2634, 198347, 84122, 33801, 198367, 198374, 82407, 61873, 62361, 124973, 105151, 198389,
    17837, 198430]
private theorem eq69 : m65 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 24 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [33853, 23895, 70603, 23939, 134939, 41302, 7386, 109102, 95979, 18461, 47410, 33970, 105878,
    73521, 126838, 41226, 45452, 154502, 181397, 47369, 118300, 69172, 24061, 94596, 18464, 43052,
    85614, 182403, 36043, 160561, 41330, 43641, 19055, 188589, 92416, 142304, 111207, 18911,
    47623, 111262, 71531, 188955, 27450, 166019, 111216, 70778, 23998, 18877, 19664, 100598,
    134903, 33897, 120420, 84664, 188562, 151681, 34015, 24675, 33912, 88103, 7541, 24221, 69285,
    182509, 198444, 71707, 27654, 26416, 126691, 100244, 48127, 19558, 119935, 165220, 55029,
    8799, 189837, 69568, 189865, 27689, 47998, 69083, 113581, 24452, 184121, 64606, 71129, 78911,
    8872, 106109, 106345, 8739, 190248, 71919, 54587, 19400, 189841, 183945, 127205, 189440,
    101376, 188613, 94909, 188987, 183988, 189131, 20112, 57909, 125992, 96552, 21980, 44756,
    189138, 64725, 24287, 79146, 54300, 64461, 1257, 45711, 69227, 79186, 101091, 77334, 113733,
    1717, 101149, 190722, 36685, 189928, 140147, 9080, 108530, 25195, 142609, 88950, 188605,
    189213, 84749, 184106, 112245, 189885, 118565, 133016, 12231, 96404, 44516, 89982, 96486,
    37872, 34349, 101854, 56436, 189916, 69194, 100778, 183854, 41384, 48057, 69624, 140053,
    25025, 68953, 100951, 48251, 3045, 125855, 197591, 55215, 126706, 36899, 10774, 184277,
    189030, 129002, 184094, 19990, 149430, 197530, 188974, 198450, 69780, 151960, 34481, 106447,
    112952, 87675, 66507, 190206, 79865, 80640, 106801, 110015, 86211, 89271, 198465, 114349,
    110017, 120910, 120925, 166449, 193654, 166476, 86309, 182534, 2626, 44569, 37783, 174986,
    140711, 10366, 187549, 102316, 107911, 183032, 198495, 140722, 126033, 99855, 190312, 156830,
    161872, 75387, 58355, 44729, 34705, 141975, 190334, 136177, 197709, 169909, 85299, 22111,
    152129, 198507, 161014, 198521, 50983, 190218, 198531, 198554, 38983, 198565, 194538, 127329,
    175612, 185744, 5897, 22955, 185782, 198578, 141292, 185876, 110436, 198604, 198618, 82407,
    197945, 138194, 47182, 16180, 198630, 198654, 132496, 104575, 23214, 190353, 23240, 198658,
    198683, 143644, 186468, 189049, 16726, 105151, 97919, 35097, 198691, 182757, 62750, 159317,
    198706, 171291, 96060, 198112, 198132, 187088, 108972, 17837, 187265, 190148, 139430, 198732,
    160372, 83551, 143889]
private theorem eq70 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [132557, 60, 26173, 24939, 142114, 35949, 125775, 193250, 18815, 35905, 141815, 27243, 88737,
    135224, 24331, 35967, 319, 100646, 27632, 1983, 176273, 197428, 79133, 35979, 909, 1332,
    24250, 8638, 8547, 47908, 8324, 65403, 1198, 27532, 132809, 113180, 183385, 177256, 145041,
    198313, 1820, 114194, 145001, 159940, 194999, 136602, 13070, 96567, 18417, 64099, 70723,
    71641, 68941, 54000, 168494, 108250, 19282, 36516, 65202, 127755, 88139, 2425, 49128, 176897,
    161597, 177410, 145619, 163907, 49488, 198736, 73822, 106896, 198756, 95258, 198771, 80549,
    57362, 26925, 80185, 197680, 197477, 84122, 178521, 197886, 198796, 182064, 68047, 198806,
    70425, 198827, 188510, 198835, 163290, 198851, 151396, 171342, 181386, 148981]
private theorem eq71 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 24 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [12, 32787, 188525, 26173, 23983, 88332, 74025, 7483, 7427, 47008, 193250, 63929, 27243, 125775,
    88737, 35992, 35967, 78826, 24250, 47776, 30364, 7658, 8428, 8638, 36545, 46495, 41592, 1062,
    54689, 94663, 198872, 29747, 183890, 34168, 49128, 198883, 129206, 188648, 106896, 136028,
    187629, 107216, 178521, 116133, 190343, 110414, 182064, 198806, 110611, 198902]
private theorem eq72 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 24 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [188525, 23983, 60, 26173, 88332, 134916, 63929, 74027, 142114, 125775, 35949, 46495, 47008,
    88737, 18815, 101066, 111633, 64382, 8428, 1983, 131636, 43749, 183919, 29683, 41592, 7658,
    54689, 131435, 43790, 79133, 47908, 909, 27532, 29747, 92501, 8208, 8638, 35595, 177256,
    173401, 182877, 129206, 93034, 1062, 68941, 54000, 94663, 183890, 19970, 49128, 42559, 57780,
    145619, 198924, 136028, 129396, 136089, 187629, 26925, 197477, 58427, 121175, 198939, 164432,
    126387, 39853, 40061, 104650, 110611, 186806, 198958, 188510, 181386]
private theorem eq73 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 24 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [12, 32787, 26173, 53842, 105814, 132557, 47008, 7483, 193250, 100505, 35905, 27243, 63958,
    35979, 78826, 64099, 125775, 198967, 35967, 1365, 1198, 27532, 111950, 8638, 36541, 36545,
    145041, 46495, 1062, 94663, 29747, 19282, 108271, 65202, 48556, 176770, 79401, 1820, 20530,
    194999, 129206, 96767, 30031, 113271, 50391, 106896, 57110, 102448, 12570, 107216, 178521,
    197886, 116424, 198796, 182064, 39853, 110611]
private theorem eq74 : m70 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 24 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [7329, 23983, 27169, 23895, 60, 26173, 78713, 41302, 27228, 94596, 24061, 181397, 47410, 142114,
    18553, 71531, 182403, 47369, 18815, 41330, 111262, 142304, 35949, 43197, 36043, 154502, 23998,
    47949, 96094, 98662, 19766, 182509, 98653, 176354, 88103, 64606, 8406, 183761, 24331, 47623,
    183831, 8638, 55029, 101066, 108116, 27450, 84664, 64645, 19842, 71707, 88737, 111207, 69302,
    188955, 100646, 568, 176479, 27632, 792, 198988, 26424, 47908, 125780, 54280, 45815, 68941,
    65403, 181645, 1983, 54362, 8208, 69016, 70991, 24452, 100244, 64725, 42833, 909, 78911,
    64739, 27532, 83938, 92501, 19400, 188334, 69624, 8876, 19683, 48157, 54000, 8547, 198993,
    49128, 96982, 33998, 25015, 47998, 108250, 48251, 79614, 25126, 184023, 199018, 3035, 37977,
    166140, 188987, 9320, 183988, 94817, 159940, 109962, 157045, 161636, 131622, 95162, 182547,
    140711, 11355, 74151, 93995, 140053, 48283, 135379, 180442, 165393, 2070, 181653, 132604,
    184215, 24704, 55938, 189928, 177256, 198313, 71159, 65600, 25189, 2459, 184094, 151803,
    188974, 55733, 65689, 66473, 107852, 184310, 96678, 80640, 49423, 49488, 198473, 37160,
    120952, 50282, 96404, 166476, 134587, 73822, 44554, 44568, 12359, 106896, 187549, 45505,
    136028, 157068, 3562, 41723, 2726, 13070, 127815, 96567, 140722, 156830, 177199, 102867,
    173453, 80549, 56438, 20175, 189916, 169909, 66096, 58427, 41384, 68953, 79186, 2010, 30603,
    190518, 140472, 131614, 132991, 176682, 3045, 197591, 77334, 1717, 199027, 79413, 9567,
    112913, 56120, 161557, 189030, 199049, 199066, 101539, 35563, 48787, 194939, 144325, 101627,
    87675, 75149, 49331, 150492, 92879, 161804, 145619, 177031, 74494, 110017, 187703, 198736,
    154785, 11236, 177063, 44516, 160064, 4101, 95213, 101738, 3512, 122325, 58710, 41741, 25398,
    101854, 76415, 26925, 44729, 12612, 90276, 197477, 199073, 182616, 197740, 85423, 197758,
    132085, 184682, 181774, 177541, 22367, 181806, 59016, 177582, 59132, 95457, 184804, 181827,
    72869, 177700, 4644, 123051, 137135, 177784, 115375, 129719, 181885, 199103, 181894, 115482,
    144568, 152659, 199107, 59807, 137458, 14510, 198521, 182660, 185296, 123713, 123766, 182677,
    5689, 103556, 22888, 108751, 199130, 181994, 171104, 185782, 199144, 178715, 185870, 185876,
    199160, 110436, 61324, 178894, 198796, 164432, 188432, 187928, 68047, 186297, 61873, 6382,
    47182, 6516, 126395, 165850, 199183, 197994, 23240, 40029, 16484, 189049, 138626, 199185,
    126637, 186612, 182145, 97919, 182203, 179374, 182744, 182757, 91591, 199200, 199220, 163062,
    198827, 98009, 159317, 171291, 96060, 188510, 94250, 187088, 182828, 17728, 17837, 199241,
    198177, 141639, 63506]
private theorem eq75 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [18328, 24025, 132557, 83, 26219, 23939, 126838, 41203, 35967, 64293, 73537, 176212, 41262,
    134903, 63993, 176193, 74027, 83722, 7477, 141815, 63958, 41230, 181453, 69082, 1257, 74076,
    199253, 135013, 94722, 19419, 197428, 160880, 139925, 151681, 41246, 1332, 131397, 19006,
    199268, 495, 31469, 79133, 64044, 33295, 64883, 180336, 27428, 168494, 85810, 111316, 8076,
    151668, 118542, 164217, 112324, 48057, 176382, 41661, 176584, 176715, 109029, 27807, 188276,
    10860, 84808, 197569, 140304, 12469, 94443, 29919, 26893, 86448, 44745, 142236, 69198, 48110,
    69253, 1217, 176273, 27601, 94142, 111633, 1503, 19884, 85854, 36516, 199290, 128635, 145041,
    176760, 181688, 176771, 88139, 65617, 140190, 188605, 106447, 156428, 197628, 65292, 121564,
    177287, 12910, 181625, 181747, 89631, 12505, 197719, 199304, 177555, 181790, 59421, 177751,
    177810, 13909, 177998, 130503, 178521, 178615, 124104, 180860, 197886, 6738, 199323, 182097,
    104568, 179118, 30171, 95613, 198079, 198086, 148382, 199336, 198112, 171342, 99710]
private theorem eq76 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 24 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [33853, 23939, 70603, 134933, 134916, 95979, 64293, 43052, 105878, 73521, 18461, 126838, 27418,
    88332, 176208, 109102, 74027, 118300, 19055, 199253, 27654, 41592, 33897, 120420, 111216,
    92416, 151681, 27775, 18877, 29683, 43749, 188562, 18464, 33968, 41230, 134903, 74076, 7658,
    189857, 69083, 187477, 556, 19006, 8799, 136089, 96993, 7541, 54689, 45711, 69227, 111633,
    33912, 101149, 173401, 94909, 12013, 57909, 129206, 140304, 2776, 187629, 27689, 106109,
    100951, 1257, 165220, 101376, 188276, 142609, 106447, 184298, 152006, 50161, 114349, 166449,
    118565, 12231, 2626, 174986, 10366, 95258, 129396, 161841, 184419, 37872, 26893, 20969, 75387,
    34705, 85299, 199349, 199361, 185738, 185744, 185808, 199385, 15353, 197945, 138194, 16180,
    104650, 110611, 186806, 95613, 93562, 187054, 198112, 187265, 143889]
private theorem eq77 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 24 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [70603, 83, 63950, 41203, 26223, 134916, 106052, 63993, 70674, 83722, 27418, 47291, 176193,
    176212, 84637, 181453, 41230, 73537, 74076, 1257, 88332, 74027, 18510, 100519, 387, 29683,
    7477, 69082, 94722, 19419, 106175, 18970, 151681, 135281, 107702, 139993, 27629, 92416,
    131812, 76791, 41246, 41592, 7658, 131397, 150387, 160880, 27775, 188276, 18464, 64293, 64883,
    48076, 110849, 43804, 43749, 19006, 136089, 71129, 19829, 111316, 94142, 8076, 118332, 556,
    176395, 181505, 33912, 41661, 79580, 182525, 12896, 140318, 2776, 187631, 26893, 11555,
    177207, 69198, 54689, 106109, 168494, 176400, 106550, 111633, 33543, 1503, 85854, 176584,
    190559, 173127, 199406, 36516, 128635, 181585, 187694, 176760, 181688, 71069, 65617, 1910,
    173401, 140190, 79309, 106431, 94909, 152006, 177287, 50161, 50183, 181612, 129206, 118565,
    188313, 177437, 174986, 2705, 181747, 37873, 29919, 75387, 34705, 184554, 155553, 199349,
    177500, 115054, 177555, 177687, 177751, 177810, 185036, 177998, 199413, 59834, 130503, 185738,
    171096, 185808, 15353, 116434, 182064, 182097, 104568, 179118, 199429, 199450, 199460, 198086,
    182223, 91626, 93562, 167756, 199486, 76066, 182832, 179828, 187265, 181020, 99710]
private theorem eq78 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 24 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [24025, 132557, 70603, 23939, 69546, 41203, 43052, 19055, 319, 35967, 126838, 27243, 118300,
    24939, 64293, 73521, 18461, 63993, 255, 125775, 18869, 134903, 69568, 1257, 29683, 69083,
    7541, 199253, 141815, 92416, 166019, 41226, 25025, 54587, 1332, 197428, 188562, 151681, 79133,
    181453, 128056, 45711, 43804, 8076, 18970, 30552, 128033, 64686, 27775, 41246, 69198, 33295,
    64883, 43688, 151668, 121899, 31469, 70778, 168494, 106345, 77107, 8739, 176273, 54044,
    176395, 131812, 33912, 1503, 41661, 79580, 65202, 176771, 71069, 188605, 161597, 57909,
    140269, 140304, 145425, 75387, 11555, 44745, 100778, 71129, 48057, 106109, 100951, 190248,
    1027, 75072, 165220, 8799, 131825, 85949, 176974, 19884, 24692, 36516, 183385, 145041, 181688,
    88139, 142609, 69780, 106447, 80337, 12013, 198329, 112004, 121564, 101685, 177287, 114349,
    194999, 166449, 118565, 10366, 95258, 34705, 136177, 142236, 184653, 197719, 58935, 177555,
    122875, 67303, 132174, 13909, 185036, 177998, 199491, 127329, 178521, 199361, 185744, 197886,
    116434, 61340, 197917, 197945, 182064, 132496, 70425, 190383, 16726, 105151, 198389, 198086,
    199515, 93562, 26041, 198112, 172479, 198132, 198197, 171342, 148981]
private theorem eq79 : m75 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 24 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [47228, 18391, 23883, 24025, 23939, 132557, 83681, 41302, 27243, 193250, 19055, 94596, 64028,
    181397, 47371, 63958, 154502, 142304, 7483, 43052, 18417, 125775, 118300, 35967, 18869, 7541,
    18461, 100505, 43641, 126838, 255, 47008, 35979, 18553, 73521, 24939, 41226, 35905, 47623,
    64099, 142114, 111950, 69546, 141815, 134903, 182509, 88103, 182403, 85614, 160602, 84664,
    166019, 70778, 1365, 1257, 166086, 54170, 29816, 64645, 199520, 198290, 33912, 188955, 113581,
    75026, 79133, 36321, 7386, 36436, 197428, 64428, 131812, 64686, 19149, 41293, 65403, 135138,
    70991, 199551, 165220, 27775, 41246, 69568, 33295, 64883, 85810, 119935, 176281, 64932, 69016,
    71129, 78911, 27689, 1983, 27532, 135224, 8743, 54587, 45711, 19282, 8351, 108271, 171510,
    161597, 199557, 189885, 44756, 69198, 64725, 41384, 19664, 54000, 47998, 54822, 168494,
    128056, 106345, 77107, 25060, 74690, 85211, 64461, 25074, 114137, 21259, 36516, 10684, 36541,
    127205, 145041, 9080, 189440, 114194, 145001, 19990, 88950, 188974, 176897, 188987, 69815,
    106758, 84749, 184106, 37081, 66486, 66507, 12013, 88593, 198329, 112004, 197539, 163907,
    49488, 11077, 194999, 111421, 188313, 166476, 50391, 89982, 164217, 12371, 197709, 197477,
    26966, 198347, 142236, 100778, 183854, 48057, 140053, 43966, 1198, 1217, 100951, 190248,
    48216, 79146, 54300, 79186, 44017, 131825, 132620, 114754, 180533, 128116, 65482, 25128,
    176682, 71952, 3045, 101091, 55938, 113733, 1717, 21343, 140147, 127755, 88139, 1820, 79280,
    189030, 2425, 20568, 75108, 88981, 69780, 199576, 9778, 151960, 135950, 34481, 20112, 106447,
    87675, 165295, 80337, 92863, 11999, 79865, 65292, 86211, 199586, 101685, 89271, 177287, 95078,
    194844, 49563, 95132, 145373, 182534, 2626, 73822, 145406, 140269, 174986, 140711, 106896,
    2660, 44261, 77619, 10366, 187549, 99084, 197677, 176954, 20969, 80549, 56436, 57362, 26954,
    90248, 11555, 96966, 136177, 177358, 197680, 199611, 169909, 44745, 199619, 84122, 184653,
    197740, 58935, 199642, 67303, 13277, 194710, 199658, 157910, 127835, 130313, 198367, 199677,
    146888, 199690, 67736, 197886, 199702, 199722, 82407, 197945, 182064, 197964, 199741, 138194,
    16111, 45193, 199758, 107350, 198048, 105151, 189091, 198086, 198111, 198691, 199766, 154146,
    192356, 156276, 199786, 198835, 26041, 83305, 165121, 198112, 198132, 17837, 198177, 198197,
    118024, 187265, 190148, 171342, 180004, 181386, 92240, 40948, 198222, 148981]
private theorem eq80 : m64 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [30247, 27169, 107644, 31332, 63993, 199802, 204, 83708, 41203, 85527, 41248, 197449, 69302,
    47576, 119873, 24331, 70704, 199815, 1332, 31494, 27629, 54044, 792, 8701, 183385, 46061,
    75128, 31892, 155649, 177061, 47342, 45815, 71641, 135317, 199829, 180336, 1110, 111327,
    47957, 26472, 111207, 85740, 1503, 113180, 198967, 181688, 199840, 56674, 155382, 199863,
    163899, 161804, 145619, 28570, 11232, 152333, 96404, 12266, 86472, 20175, 177220, 161203,
    33801, 199886, 199888, 199904, 199922, 198430]
private theorem eq81 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 24 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [12, 33853, 70603, 105878, 71531, 36043, 105814, 160561, 47576, 151681, 74166, 78826, 8872,
    24221, 111207, 100598, 111262, 45452, 41330, 71641, 199829, 48251, 26416, 183945, 190722,
    198967, 48512, 48556, 10774, 199940, 106801, 145619, 120925, 166449, 28593, 113271, 125992,
    96404, 141975, 97017, 22111, 161014, 199964, 107216, 199888, 39794, 16726]
private theorem eq82 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 24 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [70603, 27169, 105878, 47410, 63993, 31332, 71531, 41203, 41262, 83708, 36043, 204, 160561,
    24221, 47576, 151681, 181645, 8872, 48157, 199815, 1332, 54044, 19766, 189837, 24704, 183385,
    120910, 177063, 111262, 45452, 41330, 45815, 71641, 111207, 792, 26424, 1503, 169550, 113180,
    198967, 48512, 140629, 155382, 189131, 89003, 49331, 145619, 92934, 120925, 57909, 118565,
    66706, 96404, 176923, 34705, 141975, 177220, 22111, 197719, 161014, 199964, 187928, 39794,
    16726, 97919, 199515, 198732]
private theorem eq83 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 24 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [105814, 107644, 63993, 199802, 105878, 36043, 204, 41248, 83708, 78826, 74166, 160561, 24221,
    47576, 151681, 41203, 69172, 197449, 85740, 89736, 33970, 70704, 94860, 1110, 199977, 111207,
    54044, 54912, 8701, 183385, 194447, 125994, 102926, 97017, 47342, 43624, 41330, 71641, 135317,
    199829, 69253, 956, 47957, 1332, 199999, 113180, 198967, 48512, 48556, 200015, 145081, 199840,
    197488, 155382, 199863, 189131, 163899, 145619, 57909, 28593, 113271, 12266, 72477, 86472,
    152350, 177220, 22111, 58840, 161203, 33801, 161014, 199964, 199886, 107218, 200021, 199888,
    16726, 200047, 199922, 198430]
private theorem eq84 : m80 ||| fastAccum 6555 maskTab 15 pool (0, 4, 4) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 24 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 23 dirs19 dirs23 (0,4,4) (2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 23 dirs19 dirs23 (0,4,4) (2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 23 dirs19 dirs23 (0,4,4) (2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 23 dirs19 dirs23 (0,4,4) (8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 23 dirs19 dirs23 (0,4,4) (4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 23 dirs19 dirs23 (0,4,4) (2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 23 dirs19 dirs23 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 6555) (P := 20) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 23 dirs19 dirs23 (0,4,4) (1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo5.R01.PosX
