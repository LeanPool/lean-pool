/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool3
public import LeanPool.SunFourSquareCubic.A273568QuadGeo3R09Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo3R09Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo3.R09.PosX
/-- Packed bitset 0 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask0 : Nat := sunMask% [
  "g18/44c4c577f7f75cc4f400c0c045c4f5dcdcec10c0f004f0a0a8caf8f7f3b388cac800c28g13/c8f8882",
  "10484ffffffa888b80080804444cf5444f42a6aa20000ffff98881041e00002a1e98af8f3bbb788faca00f",
  "38g13/404884g216/644fc4ffffffe00f905081804c65e45445f46263a34001ffc899f8d041ef4001f0fff",
  "ffffbbbbbc88ff840439g14/009a0g121/2fc9ffffffff6eeeffeecfff6fccffffffffbf99ff2ffeffba8a",
  "ffaeafff3fbbffffa9ff2faag14/2baaf222ff6ffffffa63ff2aaaffaf66ff6766ff6226ff2aaaffefffff",
  "f326ff2aafffag12/abaffa666g15/622ff2600184fffffff00890g13/446f4404090d111f5ccdfccd040f",
  "24000a0efaafaf777ffc88a88e0f28g13/40088022f194ffffffa6fa902af08f66f4c576fcf422f08ff6f0",
  "f6eefccc33f1f122f0b0aafafffff7b3affa8833f39g13/62fa84644ff4ffffffa01f9488cf88444fc4544",
  "ff4004f80400ff48f9f9c904fe0000fa0ecfffcfbbffb88ff88000f8g13/4fff8064c4c4ffffffe4d4f4ff",
  "ffffdcccccffc4f444cfc444c4f4cdfccc54c4e444c4e4fffffff7f7f7cccfccg18/44ceec60008fffffff",
  "e0009f62f2afcccccff464ffc8c88f6c45ffc8988fffffff42f0ag19/40028g13/50088f63a3aefffffff3",
  "b3bf66e6ee66effe76e6fe62e2aa62a2fefabeae7ae2ea62a2aaeaaafbf3b3bbffffff62f2bg13/63baaa2",
  "00fb4ffffffaaffbaffffff555ff5544ff4ffffff028ff5ccdffe124ff0010ff0aaaffafbbffba88fb8000",
  "g21/2024c4g12/00e485c464cfdfecfc117595f064f4afbeae1266ef0024a4a8fefcf337bf88fe8cg24/64",
  "44c4ffffffe444d455d5d54464c554e4f4fffffff444f4ccfcccffffff4444f6ffcefeff77ffcccecc6646",
  "g14/eccccc39119ffffffff9999f11f19f7555df5777fff1519f1111ff999f9f99d9ff3b33bfb99bfff333",
  "bf99fb9f11139g13/51ffbfafaf9fffffffff219f6ff5ff6f77ff7f67ff2f639f6f63ffbfb99fff61ff6f2",
  "1bfaffbffff33bfbffb9f3f339g16/99ff555d5ffffffe66cd4ffffffccccdcd444f4e4f4d4c444f4fffff",
  "fdecdfccf44f6fddfffffffffcfcfdcc466dg13/ceccdc301884ffffffb0019f808880fcccec5444f40860",
  "800400f6f8988c32e6e2f000a0fffffff33bb3aa8a8904038g13/d01880220184ffffffa61190d7dfd5cec",
  "decff45f4024fc1020ff49b9fd91ac1e0f201e0eafbf8f333f38a8b880203ag13/da898875d5d5ffffffe4",
  "c6d467f6e644c4c4fcccfc44c4c46fe6f6fddddd74c4e444c4e5eccefcg12/55d7dg15/cde46444fffffff",
  "fe544f464c4f46444f4fcccfc75f5fd6454f6efdcfc76f6f675fdf5eccefdf777f7eeeefe6446g14/654cf",
  "4fb99dfffffffa21fd10280d1f666ff5e44f58bc8d90202f58a9fd91240f5034ff5aa8af9f333f3aaaafb4",
  "646dg13/420cd16444dfffffffe464d6ccccdfffffff5444ff444fd44444f4ffffff5444f54444f4edcffc",
  "f77ff7cccedcc446dg13/444cdf2f48f4ffffffb200b08a98a85e44e45e45f4c664e40200f48a9aa85f44e",
  "41311b1bf9bf9f333b38f8aa80242ag19/2222a7ffffffa622b32aafa376ffe77666f72272a32222f7ffff",
  "ff7666e7f222a3fffffffbbbbbaaababafafag13/662aa7f000acg13/081f1fcccecf4c4f4f0f8a8f000ff",
  "fbffbbf040e1fffffffaaafafb3fb3fa8af8f002ag15/aaa2a88c9cffffffa00094f080946444f45444f40",
  "040f43333f788989c32faf60000b4a8aafef333bfbaabbef98a9g13/400af4"]

/-- Packed bitset 1 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask1 : Nat := sunMask% [
  "g18/44c4c577f7f754c4f400c08044c4f5ccdccc10c0f000f0a0a8caf8f3f3b388ca8800c28g13/c8f8882",
  "00084ffffffa888980080804444cf5444f42262a20000ffff98881041e00000a1a88af8f333b388fa8800f",
  "38g13/400880g216/644fc4ffffffe00f904081804445c45445f46263a34001ffc899f85041ef4001f0fff",
  "ffffbbbbbc88bf840039g14/00980g121/2f89ffffffff6eeeffeecfff6fccffffffffbf99ff2ffeffaa8a",
  "ffaaafff3fbbfffba9ff2fa8g14/2baaf222ff6ffffffa22ff2aaaffa666ff6766ff6226ff2aaaffefffff",
  "f326ff2aafffag12/aaaffa666g15/622ff2600184fffffff00090g13/444f44040905111f5ccdfcc5040f",
  "04000a0efaafaf777ffc88a8840f28g13/40088022f194ffffffa2f09022f08f66f4c576f4f422f08ff2f0",
  "f4eefccc33f1f122f0b0aafafffff3b3affa8833f39g13/62f880644ff4ffffffa00f90888f88444fc4544",
  "ff4004f80000ff48f9f98104fe0000fa0ecfffcfbbffb88ff88000f8g13/4fff8064c4c4ffffffe4c4d4ff",
  "ffffccccccffc4f444cfc444c4f4ccfccc54c4e444c4e4fffffff7f7f7cccfccg18/44ccc460008fffffff",
  "e0009f62f2afcccccff444ffc8c88f4445ffc8988fffffff40f0ag19/40028g13/40088f62a3aefffffff3",
  "b3bf66e6ee66effe76e6fe62e2aa62a2fefabaaa72e2ea62a2aaeaaafbf3b3bbffffff62f2bg13/62baaa2",
  "00fb4ffffffaaffbaffffff555ff5544ff4ffffff000ff5ccdffc104ff0000fb0aaaffafbbffb888fb8000",
  "g21/202484g12/00a4854464cfdfecfc117595f024f4afbeae1064ef0024a4a8fefcf337bf88fe8cg24/64",
  "44c4ffffffe444d455d5d54444c55444f4fffffff444f4ccdcccffffff4444f4ffcefcff77f7cccecc4446",
  "g14/cccccc31119ffffffff9999f11f19f5555df5555fff1519f1111ff999f9f99d9ff3333bfb99bfff333",
  "bf99fb9f11139g13/51ff9fafaf9fffffffff219f6ff5ff6f67ff7f67ff2f619f2f23ffbfb99fff61ff2f2",
  "1bfaffbffff33bfaffb9f3f339g16/99ff555d5ffffffe444d4ffffffccccdcd444f4c4f4d4c444f4fffff",
  "fdccdfccf44f4fddfffffffffcfcfdcc446dg13/ccccdc200084ffffffa0019f008080fccccc5444f40040",
  "800000f4f898883262e2f000a0fffffff333b3888a8900038g13/401880220184ffffffa2019057dfd5cec",
  "dccff45f4024f81020ff49b9f991241e0f201a0aafbf8f333b38a8b8802038g13/ca898875d5d5ffffffe4",
  "c4d466f6e644c4c4dcccfc44c4c46fe6f6dddddd54c4e444c4e5eccefcg12/55d7dg15/cdc46444fffffff",
  "fe444f464c4f46444f4fcccfc75f5f56444f4efdcfc76f6f675f5f5eccefdf777f7eeeefe6446g14/644cf",
  "4bb99ddffffffa20fd10280d1f666ff5644f58ac8d90200f58a9fd91240f1020ff1aa8af9f333f3aaaafb4",
  "646dg13/4208d16444dfffffffe444d4ccccdfffffff5444ff444fd44444f4ffffff5444f54444f4eccffc",
  "f777f7cccedc4446dg13/444cdf2f00f4ffffffa200b08a88a84644e45645f44644e40200f48a98a85f44e",
  "41311b1bb9bf9f333b38f8aa80202ag19/2222a7ffffffa222b322afa366ffe77666f72262a32222f7ffff",
  "ff7666e7f222a3fffffffbbbbbaaababafafag13/622aa3f000a4g13/081f1fcccecf444f4f0f0a0f000ff",
  "fbffbbf040e1fffffffaaafaf33fb3f88af8f002ag15/2aa2a8889cffffffa00094f080944444f45444f40",
  "040f43333f788989c32f2f60000b4a88afcf333bfaaabbef88a9g13/4008f4"]

/-- Packed bitset 2 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask2 : Nat := sunMask% [
  "g39/bg41/bg31/dg14/bg47/bfffffffff9fffdfdg243/ddg21/dg11/bfbg18/dg23/dg22/dg141/dg28/b",
  "9g18/dg45/bg39/bg17/bg197/bg22/bg29/dg77/dg23/dfffdddg27/dfdg47/dg135/bg58/bbg49/dg56/",
  "bg48/dfdg54/dffdg14/dg140/dg23/ddg53/dg64/bg22/bg15/bffbdg23/dfffffddg24/dffffdg42/dff",
  "fddg135/9ddg21/dfffffdfdfffffbg21/9fffffffbg10/dg23/ddfffffdg29/dg23/dg159/9dg52/dfd9f",
  "ffffffbffbg12/dg21/ddg111/bg19/bg36/bffbfffffffbffffffbffbfbg47/bg15/bg73/dg14/bg62/dg",
  "132/"]

/-- Packed bitset 3 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask3 : Nat := sunMask% [
  "g190/dg245/dg22/dg32/dg217/bg19/dg45/bg39/bg590/bg58/bg107/bg48/dg239/ddg53/dg64/bg311",
  "/dfffffdg48/dg23/dg220/bg53/dff9g45/dg345/bg195/"]

/-- Packed bitset 4 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask4 : Nat := sunMask% [
  "g39/bg41/bg46/bg47/bfffffffffdfffdg245/dg22/dg11/bg20/dg23/dg164/dg28/bdg18/dg85/bg374",
  "/ddg214/bg58/bg107/bg48/dg56/dffdg14/dg140/dg23/ddg53/dg87/bg19/dg274/dg29/dg263/9dg55",
  "/9fffffffbg37/dg256/bg284/"]

/-- Packed bitset 5 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask5 : Nat := sunMask% [
  "g128/bg47/bfffffffff9g249/dg22/dg11/bg20/dg23/dg193/bg19/dg85/bg17/bg356/ddg214/bg58/b",
  "g107/bg48/dg74/dg164/ddg118/bg22/bg49/dg25/dg47/dfffdg137/dg77/dg244/bg53/dff9g45/dg18",
  "7/bg68/bg88/bg195/"]

/-- Packed bitset 6 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask6 : Nat := sunMask% [
  "g39/bg41/bg31/dg14/bg61/dg245/dg34/bg20/dg217/bbg18/dg85/bg215/bg130/dg59/dg47/dg135/b",
  "g58/bbg49/dg56/bg123/dg165/dg53/dg87/bg19/dg354/dg29/dg183/bg56/bfffffffbffbg147/bg56/",
  "bg20/bg49/bg15/bg73/dg14/bg195/"]

/-- Packed bitset 7 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask7 : Nat := sunMask% [
  "g20/eeffffffffdfeffc9feadfdffffdg18/bffaf8fffbfbbfeafa9fef9g13/dffedeffbfcg15/afefffff",
  "ffffefffbffbff9ffbffffffffbfebef9fbbefffbbffffbbff9ffbcf9fffcg15/eg221/efccg18/dffffff",
  "feffcffffbfdg13/efefdfaff8ffffffffbfbbdfaff8g20/effeg141/efffffedg17/efffabaffffafffff",
  "fbfffffdfffffag129/af8g27/efffdfef9fdg13/efffdfafag15/afafffff9g15/efdffffffcg23/dg27/",
  "bffffffffbffafffffffbbffaf8bg20/efeg111/eeeg26/eefefffffffffeg10/eefeg44/eeffffffcg16/",
  "eefdfffffffeeg30/eg37/dfeedfffabag15/efeeffffffffeefeffeaaffffafeffffffffeaeaffafaffff",
  "effffbbbg11/bg16/efeffaffeg18/dffffdfffffeffffff9ffffdg12/9faff8bfbffaffbffbbffff89fbg",
  "24/efdg14/eeffffffffdfeefcdffffffffefcffffffbffeffdfeffcbffefcffffff9ffefeg28/ddg23/df",
  "feefcfffffffffefcg14/effefffefeg14/eg17/eefeg42/dg35/dfffffdg17/dfffffffbf9g34/bfffffb",
  "g11/bffffbbg17/bffffbf9g24/dg18/dffffddfeefcfffeffdg13/effeg20/effcdfeg15/dfeefefffb9g",
  "17/aefffffffffefe9ffa8f9ffafeffffffbffeeefffbacg10/bfbffa8d9fff8g13/dffedefffbacg29/df",
  "fffeffffffcfffffffffbeafffbeafffff8g10/ecg23/effffddg15/eeeffffffffeefcdfeecg15/efeedf",
  "effdfffffdg12/dfffdg21/eeg41/efefffffffffefefffffdfffefdffffffffeefeg20/effeffbbdg15/e",
  "effffffffdfefffffffff9ffeffffffffbfebff9feffdbffbf9ffffffbfaafbdfffdg13/dfeedg21/eefff",
  "fffffdfefffdfffdffffffeffffffffeefffffffefffffeg12/dfefdg15/eeg130/effbffffffffeeg11/e",
  "g10/efeg16/bbbbfebfbbg20/effffbfadg17/bffffffffeffcg20/efefffffffffbffaffbffbffbff8fff",
  "fag127/"]

/-- Packed bitset 8 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask8 : Nat := sunMask% [
  "g30/dfffffdfffdfdg23/bffbfffffbfffffbffdfffdg39/bg21/9g11/bfffff9fbfffffbfffffbfffdg24",
  "9/ddg36/dg17/dfbg11/bfffdffffdg172/dg21/bffffffbg12/dg318/bg357/bg53/bfbffbg87/dg17/9f",
  "bfffbffffbffbffbffffffdg28/dg30/dg23/dg17/dg307/bg157/dg31/dfffdfdg39/dddg28/dg29/dg11",
  "/dg11/bg53/dg29/dg183/bg53/bffbfffffbffbfbg66/dfffffdfffdg47/dg150/bg53/bfffbg31/dg17/",
  "bg59/dg132/"]

/-- Packed bitset 9 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask9 : Nat := sunMask% [
  "g36/9fefdfdffffdg18/bffafffffbffffffff9fffdg61/dg17/dg17/dg249/ddg50/efefdffff8fffffff",
  "fbffbdfaffcg20/effeg147/edg23/effffeg12/dfffffeg129/bg33/dg19/efffdfffeg15/ag32/cg23/d",
  "g27/bg11/ag11/afcg21/efeg112/eeg39/eg58/efffffffcg59/eg37/dffeffffafeg40/efeffffffffee",
  "efffffeffffeffffbbg29/efeffeg21/dffffdg12/9g41/9g59/dg17/bg11/bg11/dg33/dg24/dg15/efcg",
  "17/eg38/effeg42/dg35/dg23/dg137/dg14/effdg13/effeg20/efffdfeg17/effefffbdg34/edf9ffefe",
  "fffffffffeeeffffecg15/aef9fffcg13/dffedefffffdg41/dg11/bfffffbg17/dg29/dg30/dfffdg15/e",
  "feedg27/dg21/eg44/eg11/eg20/effeg20/effefffbdg52/bfffffffdfffbg11/bffffffdg17/dg37/dff",
  "fdffffffeg17/eg20/efdg15/eg156/eg12/eg46/effffbffdg50/efefffffffffbg11/bffcffffeg127/"]

/-- Packed bitset 10 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask10 : Nat := sunMask% [
  "g38/effffffffdg21/eg16/eg19/dg21/bg15/bffbff9ffbg10/efff9fbfffffbbffffffff9ffbffbg19/e",
  "g223/ccg18/dg17/dg13/efefdffffcg12/dfaff8g20/effeg147/eg18/efffbfeffffag12/dfffffeg240",
  "/cg23/dg36/bg11/bffff8bg22/eg111/eeg40/eg10/eeg46/eg114/beg40/afeffffffffefefffbfeg48/",
  "eg18/dffffdg12/dffffdg18/bg11/bfffff9g26/efdg39/eg11/efffffffcg12/dffefeg69/efeg17/eg2",
  "0/eg17/effeg147/bfffffbg101/eg16/effeg20/eg23/effeffffdg37/dffefefffffffffeeeffffecg15",
  "/eefdfffeg13/dg10/cg41/cg10/eeffffeag16/eeg23/efffffdg50/efeeg24/dg70/eg32/effeg20/eff",
  "efffbdg40/eg10/efff9ffffdbffbg32/dfefdg57/eefffffffeg20/eg152/bg54/bffffbbg46/bg32/efe",
  "g21/bffag132/"]

/-- Packed bitset 11 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask11 : Nat := sunMask% [
  "g30/dfefff9ffadffffffdg18/bffafffffbffffefff9fef9g23/cg15/bg11/efffffffff9g11/bfefff9f",
  "bfffffbfffffbfffdfffcfdfffcg239/dg27/efffffffbg15/efefdfaffaffffffffbfbfdfaffeg165/eff",
  "fffeg18/efffabfffffaffffffbfffffdfffffag240/eg71/bfffffeg136/eeg26/eeg11/eg173/bg28/ee",
  "fffffbg22/affffffefffffbg74/dg17/9faffabffffeffbffffffffc9fbg51/dfefffdg23/dg79/eeg11/",
  "efeg17/eg154/bg81/bg53/eefffffeg16/effeg20/effeffeg24/b9g31/9ffb9f9g11/bffffffffbbg16/",
  "b9ddfffbg132/dg26/eeffffeecg47/dg64/efefffffffffefefffffffffeg11/efeg27/bg53/bg11/bg68",
  "/dfefffdfffdg43/dfefdg159/eg12/eg12/eg21/eg31/bdg26/eg23/efeg12/effffffffbffcffffag127",
  "/"]

/-- Packed bitset 12 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask12 : Nat := sunMask% [
  "g120/bffbfffdbdfffffffffdfdfffffbff9ff9g14/9fbffffbbbffffffff9bfbg21/bg224/ddg11/bdfbf",
  "d9dg16/bdfffffdffff9ffffffdg17/dffff9dg19/bg144/dg15/bf9fffffffffbbffffbfbg12/dg20/bg2",
  "1/bbffffbg13/bfffbbbg34/bbfffbg23/bg109/bffddffffffbffffbbfffdfffffdffffffdfbg21/dffff",
  "fffbg10/bfffd9g19/bg27/bg17/bg37/bfffbg23/bfdffddg21/dddg13/dfdfdfdfdfdfdfdfdg19/dfffd",
  "g135/bg11/bg27/bfbg15/bbg46/dfffdg11/bffffffdffffdddfffdffffffdg17/9fbfffbg11/bdffffdg",
  "28/dg12/dffdfdg21/dfdg30/dg138/9g17/dfddffffddffffffffbffffb9ffffb9bffffdg10/bbbg10/9f",
  "fdg40/bg23/bfffffbffffb9fffffdffffbffffffbg11/bdg23/dffdffddg18/dffdfdddfffdffffffddfd",
  "fdfffffffffdfddg21/ddddg16/dffffffdffdg13/ddg10/ddfffdffffffdffffffdg34/dg17/dg10/dg11",
  "/bfffffdg11/dfffffbfffffdfffff9g53/bfffffdg29/dg15/dfdfffdfddg23/dg132/bfbdfffffffbfff",
  "ffdffdffffffffdg12/bffff9bfffffffdfd9g41/dbffdg218/bfbffffffffbffbg62/bbfbfbg25/9g17/d",
  "bg28/bg166/"]

/-- Packed bitset 13 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask13 : Nat := sunMask% [
  "g128/bg47/bfffffffff9g249/dg55/dg23/dg164/dg48/dg245/dg73/bfffdg519/bg123/dg164/ddg118",
  "/bg22/bg49/dg19/dfffffdg51/dfdg17/dfffffffffdg484/dff9g45/dg295/bg49/bg195/"]

/-- Packed bitset 14 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask14 : Nat := sunMask% [
  "g128/bg10/dfffffffbff9ff9g14/9fbffffbbfffffffff9bg248/ddg18/dg17/dg17/dg17/dffff9g20/b",
  "g144/dg27/bfffffbg14/dg20/bg224/ddg22/dffffffdg23/dg18/bffff9g159/dddg13/dfdfdfffffffd",
  "fdfdg265/dg22/dffffdg12/dg17/9fffffbg11/bdffffdg28/dg41/dg30/dg164/ddg53/dg64/bfffffbg",
  "11/dffffbg43/dffffffdg18/dffdfdddfffdffffffddfdg11/dfddg23/dg17/dffffffdffdg25/ddfffdf",
  "fffffdg41/dg17/dg40/dg71/bfffffdg78/dg132/bffdg25/dg12/bg16/9g42/bffdg295/bg30/9g214/"]

/-- Packed bitset 15 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask15 : Nat := sunMask% [
  "g128/bg10/dfdfffffbg20/9fbffffbbfffffffff9bg248/ddg35/bg41/9g165/dg15/bg11/bg20/dg20/b",
  "g22/bffffbg17/bg65/bg112/dg17/dg12/dg23/dg23/bg457/dg22/dffffdddfffdg24/9fffffbg11/bdf",
  "fffdg28/dg12/dffffdg54/dg159/dffffddg21/bg15/bfbg78/bg10/b9fffffdffffbg49/ddg24/ddfffd",
  "g21/dfddg21/dg19/dffffffdffdg13/dg11/ddfffdg13/dg52/dg28/dg11/dg71/bfffffdg53/dg174/dg",
  "41/9g42/bffdg326/9g47/bg166/"]

/-- Packed bitset 16 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask16 : Nat := sunMask% [
  "g128/bg39/9fbfffffbfffffffff9g249/ddg54/dg17/dffff9dg164/dg28/bffffffbg12/dg103/bg141/",
  "ddg22/dg30/dg18/bffff9g47/bg59/bg28/ddg77/dg194/bg105/9fbfffbg11/bfffffdg28/dg72/dg164",
  "/ddg53/dg64/bg22/bg18/bdg137/dg79/dg28/dg29/dg77/dg29/dg23/dg160/dg52/dfd9g41/dfffdg29",
  "5/bffbg242/"]

/-- Packed bitset 17 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask17 : Nat := sunMask% [
  "g20/eeffffffffdfefff9ffadfdg17/bfffbafffafefffffffffafffffb9g21/bf8g15/afafffffdffffff",
  "fbfffag15/efefbfafafffbfffffbfbfffffcfffff8g15/eg223/dg25/dffffffffbafdg15/efdffbfag10",
  "/bfdfffffdfffdg154/effffeefffffeg18/efffabfffffaffffffbffffadffffaeg42/efffffeffeffeff",
  "eg21/bffffeg20/eg17/effeg112/bg17/bg12/eg40/bbffffafffffbg18/eg20/efbbdfffdffffffd9fef",
  "ffdffffcffffffffefffffbfbbffffffffbffbffff9dbfaf9g46/efeffeefeffefeffffefeg34/eg21/eg1",
  "13/abg16/eefefffffeffeeffffebg22/bafafffeg37/effeffdg29/effffffdg13/effe9faffafffffaff",
  "bffbfffffd9fbg24/eg16/eeffffffffdfeefddffffffffeg11/effdfeefefffefeffffffdffeg244/ag29",
  "/efffbg25/ag19/bfbfbg48/efeffeefefffeg16/eg30/eg22/bb9dg30/9ffb9fdg19/bbbbffffffffbfbb",
  "fffb9ddg136/dg17/efffffeffeefcffeecg47/dg15/effeg110/bbg32/bffbg20/bffffffffbfbg39/eg1",
  "7/effffffffdfffffdfffdfdffffefffffffffefffffffeg18/dffedg147/effbffffffffeffffffaaffff",
  "eg30/bbfffbag27/bbbdg15/bfbffffffffeefdg20/eeefffffffffbefaffbfbbfffbffffaag16/effeg10",
  "8/"]

/-- Packed bitset 18 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask18 : Nat := sunMask% [
  "g39/bg29/bg42/9g15/bfbg17/bg33/bfbfffffdfffffdg239/dg34/bbg35/bg11/dg203/bfffffdg245/b",
  "g17/bg53/bbffffbg48/bg11/dg38/bffbfffffdg243/bg109/dg68/bffffffffdg54/dffffddg369/bg35",
  "4/dg29/dffffdg47/dg271/dfffdg47/dg150/bg15/bg36/bbg35/dg15/bg194/"]

/-- Packed bitset 19 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask19 : Nat := sunMask% [
  "g20/eeffffffffdfefff9ffadg24/efffffefffffffffefffffb9g23/cg15/afeg17/eg15/eg17/bffffff",
  "fcfffffcg239/dg34/bag17/efdffffeg10/bfdg164/efffffefffffeg18/efffeg13/bfffffdffffeeg31",
  "2/bg50/effbg12/bfeffffffffeffffffffeg26/dg51/efeffeeg11/eg36/eg136/bg16/effefffffeffee",
  "fffffbg23/eg86/dg17/dfeffefffffeffbffffffffddfbg41/efffffffffdfefffdg23/dg349/bg48/efe",
  "ffeefffffeg16/eg30/eg23/b9dg30/9ffb9fdg38/b9ddg136/dg17/effffffffeeffffeecg47/dg238/eg",
  "17/effffffffdfffffdfffdg16/eg26/dfffdg147/effbffffffffeffffffaaffffeg30/bbffffeg30/dg1",
  "7/bffffffffeg23/eg11/bffag14/ag129/"]

/-- Packed bitset 20 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask20 : Nat := sunMask% [
  "g39/bg20/bfffbffffbg11/bg30/dg15/bg39/bfbg11/bfffffffdfffffdg239/dg34/bbfdg17/dg15/bfd",
  "fffffdfffdg189/bbfffffbffffffbfffffdg318/bg53/bg23/dg26/bffbfffffdg243/bg58/bbg49/dg56",
  "/bffffffffbffbffbg66/dg23/dg17/dg307/bg19/bg354/dg29/dffffdg47/dg130/bg56/bffffffffbfb",
  "g66/dfffffdfffdg47/dg150/bg15/bg36/bbfffbg31/dg210/"]

/-- Packed bitset 21 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask21 : Nat := sunMask% [
  "g20/efffffffffdfeffffffbdg30/eg16/dg23/ag15/afafffffdg11/ag15/efefffefefffffffffbfbfff",
  "ffcfffffcg239/dg34/bag17/eg184/effffeg25/eg17/bffffedffffeeg312/bg53/bg12/bfeg44/dg51/",
  "effffeg12/eg337/eg11/effbffffffffdg44/efffffffffdfefffdg289/ag29/efffbg25/eg19/bg54/ef",
  "feg23/eg272/dg26/efffffefcg47/dg238/eg17/eg14/dfffdfdg14/eg30/dg150/bg15/bbg35/bbg62/e",
  "g23/eg14/effbfbg139/"]

/-- Packed bitset 22 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask22 : Nat := sunMask% [
  "f82301fa2a01ff2609ff225fff3751fa222bf82a6ff8ff0ffffffff82201fffffff8226ff82361fba219f8",
  "2f05f82215fbfb99fa2f01g114/08a8814f20815c64df9975d11820891828af082f89f9ff99882081fffff",
  "f0820e538f0a1f9ef8119b9958920818af89988af894823014a28014f6f4558221f793551582409ffffff6",
  "83f1159f139582043ffffff4f2165f820f1ffffff49280fcf2001ffffff48280b686f0ff82f0f2faf9ff8a",
  "ffffd7f5f38ff1f39ff3fb8af8f3bffff282fffffffff382f7f38af2ffbbf1f6g11/aaff8fafaf8ffce76f",
  "fc6c47ff6467fdf55ffd75f5fd755dfcfcfffcff4ffff55dfc6c4dfffffffc6465fdecedfdef45ff6c45fc",
  "6445fefccdfc6445ffffff1f29f11f2f013bff3f3b37773920090d202f0b2f09ffffff492091g12/393131",
  "f9ef09892c25cd2101fffccdffffff193ff1f93ff1ffbff9193fff5d7ff519fff9d93fff993ff1ffffff39",
  "3ff1ffffff193ff5fffffff9bff1393fff997ff59bffff9ffff1082ff12a2b270f220118201fffffff18f0",
  "193c202f082f0119f91b882041ffffff0c286fb8aaf9f9a2011b3d1588210g13/08f741ffffff6f2e63982",
  "45f9fbdd91f244f8fafff193f5119f559892441ffffff082465bf2469f9af41482cc588acc9fffcc908244",
  "588aff988f8898fb889f8a89f99bdd9ffffff88a9af88bf8999f99d88f889g12/b8a8a9fbafab88a88df8a",
  "c898af8898aa9898927014f6e45ffffff19229f19375119220f09f32f092f6119f3192b2233ffffff09226",
  "53f2221f9aa891b2e05fbf263fffa8f0922011c632f8cf8af4f646f3e62ff1d7f7f1c6f2g13/1df13f4cf6",
  "6g13/7d713fffe22faefa2f8c602faefaaf8ceaff7f3f33593911ffffff59399f593d51793d1f5f7f7ffb3",
  "f3b59ff395d7d75ffffff5939757b3bf3f9fb11ffffffd93911dffddd593d15092341ffffff0f3f411fa4d",
  "f19357138204b68206f0a2f4119f159083041ffffff4f6465b82061ffa2410828458860c18affe9ffffff1",
  "93f1d892f0dff2f0d992f1ffd7f5d192f0f193f3fff2f2f19ff1d0baf0dffffff09ff6dfffffffbaf4dfff",
  "fff89af0d8bff8fffffff4e67455f7d55cfeccddeecdf5f7f55ff644d4e646fceefcdffffff4ee445fffff",
  "f6e6465ffffffffe6f54ffc45ce6445cefcdd4e65c51f33531f39119fbd9b1fbf1f3fb5511f33191f3f3f1",
  "f3f1f1ff5199fb99bffffff1f3175ff3131ffbf91ffffff9ff911fff9991f31f1f8abadfc6c6dffa82ff82",
  "83ff93d75f828adf9f82ffa2f27fbfb3ff82825fffffffe6e67fffffff9bfa5f9bb35fffffffaf8aff8f82",
  "54d67c54f6c455f7ff5ffffff5d7555dfeccdcdfcff4d6f455df5fd4f6445ffffff4d64657d6465fde6554",
  "d6c45cdefcdcfffcd6f666f09f32f5dfdff0ff02f19f13f19f57ffffffff8f8af08ff2f19f1ff08fa2ffff",
  "fff0ff06f3cf22ffbf22f0cf82f88f0af8bf8af08f02f88ab8dffffff1f3111f82f1f1935513a222f88202",
  "f082f0119f11f882001ffffff68f0657c6465f9a2012a2a27882001cefccfffffff0a23f188abeb1f33511",
  "9225ff9375f98aacf083a6f083f411bf35d082261ffffff09227539fe61f9a241f86a45882a619bfbd9fff",
  "fff88f71108f9a12ff10118f11f5ff55f18f10928f92ff8ff0119f11918f1f1ffffff08f5f5ffff65f9f38",
  "128ff0588f1198af98908f10119b31119b9111fb5111bb11f19b55139b11919b1bg14/9b111ffffff19b97",
  "53bf139fbb33319bd1599b1119bf99f99b99f3b37f32a2b232f2a23bbfaff3f3773bf222faa22ff6e2f23f",
  "bf33faabeabffffff2f26677e6667fbbb2f3b3b37aaabag13/2f23f33b3bff3f22f3ffffff3b37ff3af2fb",
  "2a26ff2e6ff33bf3fb2bf2fbffffff2a22f73a32f3fba2f3ffffffaf22f7affafb2a2ff3092301082a011f",
  "7311ffffff1f37533822094c766f082f0119f3f9082205ffffff1b33753862e1fbaff3882bf5982a01bbff",
  "991822054c6755ffffff4f644d5c6c5f5d7d5f5c644dffffff6c6fff5df55d4c6445ffffff4c6c6d7d75f5",
  "fdf7554c6c4fffffffcffcdf4c744d08270ff93d1f8f240fd8241f193dff3aa40f8cfcaf082f0f7ff77f48",
  "2c4fffffff6ef66f38a46ffba63f082cfffa362faafccf28260f"]

/-- Packed bitset 23 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask23 : Nat := sunMask% [
  "f82301f82a01ff2201ff221fff3751fa222bf8222ff8ff0ffffffff82201fffffff8226ff82221f9a201f8",
  "2f05f82201fbfb99f82f01g114/0828810f20815c64df1935d11820890820af082f81f9ff99082081fffff",
  "f0820e538f0a1f9af811939958820818af88988af894823014828014f6f4558201f593551582009ffffff4",
  "82f0159f119482001ffffff4f20657820f1ffffff48280fcf2001ffffff482001282f0ff82f0f2f2f0fb8a",
  "fff7d7f5f38ff0f39ff3fa8af8f3bffff282fffffffff282f6f382f2ff9bf1f6g11/aaff8fafaf8ffc674f",
  "fc6c45ff6445fdf55ffd75f5fd755dfceceffcff45fff55dfc6445fffffffc6465fcecedfdef45ff6c45fc",
  "6445fefccdfc6445ffffff0f28f10f2f013bff3f3b377319200909202f092f01ffffff092001g12/393131",
  "f9af01092805892001fffccdffffff193ff1f93ff1ffbff9193fff5d7ff519fff9193fff193ff1ffffff19",
  "3ff1ffffff193ff5fffffff9bff1193fff993ff19bffff1ffff10823f12a2a230f200118201fffffff18f0",
  "0908202f082f0119f119082001ffffff08206fb8a8f9f9a20119391588200g13/08f741ffffff2f2663182",
  "45f9fbdd91f244f8fafff193f5119f559082441ffffff0824653f2461f9af41082c4588acc9fffcc908244",
  "188aff988f8898fa889f8a89f99bdd9ffffff88a8af88af8999f99988f889g12/b8a8a9fbafab88a88df8a",
  "8898af88988a8890923014f6e45ffffff19221f19375119220f09f22f092f0119f3192b2223ffffff09226",
  "53f2221f9aa89092a05fbf223fffa8f0922010c632f8ce8af4f646f3e62ff1d7f7f1c6f2g13/1df13f4cf4",
  "6g13/3d713ffde22f2efa2f8c602faefaaf8ce8ff7f3f33593911ffffff59391f593d5159391f5f7f7f7b3",
  "f3359ff195d7d55ffffff5939757b3bf3f9fb11ffffffd93911dffddd593911082341ffffff0f2f411f205",
  "f19355118204908206f082f4119f159082041ffffff4f6465382061ffa2410828458820418affc9ffffff1",
  "93f1d092f0dff2f0d192f1ffd7f5d192f0f193f3ffb2f2f19ff1d092f0dffffff09ff6dfffffff9af0dfff",
  "fff892f0d8bff8dffffff4e67455f7d55cfeccddeecdf5f7f55fe644d4e646fceefcdffffff4e6445fffff",
  "f4e6465ffffffffe6f54ffc45ce6445cefccd4e64451f33111f39119fb9991f3f1f1f35511f31191f3f3f1",
  "f3f1f1ff1199fb999ffffff1f3175ff3131ffbf11ffffff9ff111fff9991f31f1f8abadfc6c65ff282ff82",
  "83ff93d75f8282df8f82ffa2f27fbfb3ff82825fffffffe6e67fffffff9af25f93935fffffffaf8adf8f82",
  "54d67454f6c455f7ff5ffffff5d7555dfeccdcdecff4d6f455df5fd4f6445ffffff4d64657d6465fde6454",
  "d6c45cdefcdcfffcd6f666708f32f5dfdff0ff02f19f13f19f57ffffffff8f8af08ff2f19f1ff08f02ffff",
  "fff0ff06f38f02ffbf22f08f82f88f02f8af8af08f02f88ab89ffffff1f3111f82f1f1935513a222b08202",
  "f082f0119f11f082001ffffff08f0657c6465f9a2012a2a27882001cefccfffffff0823f188aac91f33511",
  "8225ff9375f98aacf08226f082f4119f359082241ffffff08226538f261f9a241f82a458822419bfbd9fff",
  "fff08f30108f9010ff10118f11f1ff55f18f10908f12ff8ff0119f11908f1f1ffffff08f1f5ffff65f9f30",
  "108ff0588f1018af98908f10119b31119b9111fb11119b11f19b55119b11919b13g14/9b111ffffff19b17",
  "539f131fbb33319b91599b1119bf99f99b99f3b33f32a2a232f2223bafaff3f37733f222b2a22ff2a2f23f",
  "bf33faaaaabffffff2f22677e6667fba22f3b3b37aaaaabg12/2f23f33b3bff2f22f3ffffff3b37ff3af2f",
  "b2a22ff2a2ff33bf3fb2af2f3ffffff2a22f73a22f3fba2f3ffffffaf22f3affafb2a2ff3082301082a011",
  "f3311ffffff1f37511822094c666f082f0119f3f9082201ffffff193375382221f9aff1082af58822019bf",
  "f990822014c6745ffffff4f64455c645f5d755f5c644dffffff4c6fff5df55d4c6445ffffff4c64657d75f",
  "5fdf7554c6c4fffffffcefccd4c644508270ff93d1f0f240f18241f1935ff18240f88fcaf082f0f7ff77f0",
  "8240fffffff6ef66f38242ffba62f082cfffa262f8afc8f08240f"]

/-- Packed bitset 24 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask24 : Nat := sunMask% [
  "ffefdfffff93ffffffff77dffff7d3ff73bfff6bffffff9g21/6bffffebffffefd9ffff95g10/99ff7fb3g",
  "114/6fffe7ffffff5f77dfffffffff77ff7f6eef4fefcdg20/6ff7fff6e5ffefc5g12/effeddffefcfcfab",
  "cf5fffcfffffff5f77df7ff7df7f37ffffffff6f3fdg21/23ffff22ffffffff4fafcg15/2acf6fef8fffff",
  "8g19/bfffbf3fffbfbfff8g21/2g11/bfdg13/bfff9fafag138/7ffff77fffff6afff3f9g28/7bfffefeff",
  "fafag11/dg117/bff9afffafffffff1f3fbfffffff1fffbf3f3fbg27/2fffffbffdffaffb9fbf9dg18/cff",
  "7f1g12/bfb7ff9ffffb1f3fff9fafff1f3ff1g20/2ff7ff26fdffaff94faff5fffffffffef98faff7fffff",
  "f8fffcfffffffffbf9f9ffffbffffff9ffbaf8fbf89g26/aaadffafabffbf9dffffff8ffa89afababefa7a",
  "fefffefffffff7f77ff7ff7ffffbbff7ff3bf6fefeg21/2fffff66ffffffff7fbfbg10/aafef2fbf7ff7ef",
  "eg11/7f77ff5fffff5f7g41/7ffffffeeg13/effeefdfeeff7fbfbf5fff93ffffffdfffdf7ffff37fbfbf5",
  "fffffffbfbbg20/bbffffbbf7ffffb3g12/dfffddffbf97efa3g16/b7ffbffffb3f33ff7f66ff0f2g23/67",
  "f7ff2afffffaf10faffdffffff8ffff9ffffff1fbf9f8fffbfffffff9fbfdfffffdf9fbfbf5f3fffff2fbg",
  "33/bfdg13/9fff9fffffff7fffd77fffd7g12/7fffd7fff7g10/efcg21/e7f7ffffffffeeff6fffcg10/ef",
  "defe7cfffb3f35ffff7ffffffffbfff7ffff37f33ff5f3fff5f3g23/33ffff73f5ffbff1g15/bf9dfb3f3g",
  "10/eg23/bfffffafff3fag33/bfffffbfbg11/bfffffafdff7fdg18/dff7ffdffffffffeffcfefeg21/77f",
  "fff66edffeefdcfefedg12/ef67ef1ff3bf5g11/1fffbg16/aaf0g32/2affffaaf0fffafffffff9fffaf8f",
  "ffef9ffbbdg14/3fbf1ff7f33f73bf9fbfbf1f3fb9g26/7ff5fffff53fbfb7ffffffdg11/0fe3f38fffebf",
  "fffff3ff7ffffffff9ffbff1f7aef9f7fd3g21/3ffffffe7ffeff3ffefcfffffff9ffbdbffffff8fff95af",
  "ffb7ffffffdff79fffffff9ff7bfbfffbfffff95g21/7fffffff5fffff7bffff7ffffffdfffddafffb71fb",
  "391ffffb3ffffff1fbf9f1fffd33fb3bfffbbbg28/bf7fff3bdffbbb31fff95g12/9fbb9fffffff6fffeff",
  "fffffbfffff3ff7ffbf3fffbf22ffff2fag27/66efffffffbfbfbg130/bf15ffff7g12/1ff7d37f77g40/e",
  "aedffaff39fbffdg12/9f22c7ffe7d5g14/7g11/77g34/6fffff77f5ffffddffffcg10/effff76cf5ff7g2",
  "0/5fffff7ff7ffdffeff7f7g24/7ffffeeefffffff4g11/efffefef66ef"]

/-- Packed bitset 25 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask25 : Nat := sunMask% [
  "g22/dffff7d7ffffffff6g35/ebffffeffbffff9g17/b3g218/abcfdfffeg10/7dg19/ef3g23/3fffffe2f",
  "fffffffcfffcg15/3bdfffffdfffffag29/bg27/2g11/bfdg21/bg138/7g11/6efff7g30/7bfffefefffff",
  "ag129/bfffag13/bg17/3g29/3fffffbfffffafff9fbg26/1g15/7g20/bf3ff5g20/2ffffffefdffaffbff",
  "bg131/e7efefffeg13/7ff7g14/6g25/6fffff6g29/7ffffff7efeg14/7ffdg49/7g39/dg15/df7g19/bg2",
  "3/bffffffff7ffffbg23/97ffeg35/7fff0f6g23/6fffffefffffffff0g25/bfff8g13/bg23/6g67/dg19/",
  "7ffff7g14/eg23/eg11/eeff6g21/dffff7f7dg17/7ffff7ffffffff7fff5g25/7fffff77f5fffffdg18/d",
  "ffff7g44/3g35/bfffffffbg17/bffff7fdg18/dff7g11/eg28/7fffffefffffeffdcfefeg15/77fffff3f",
  "fdg32/eff0g38/aff0g17/dg115/eff7g32/7fef9f7ff7g29/7ffffffffefcg25/ag40/7g29/5ffffffbg2",
  "2/7fffbdbg16/dffffff7fffffffffbg35/3fdfffbfbffffdg16/bdfffffffeg31/3fffffag29/e6g10/bf",
  "bg130/bf3g18/7g50/effffbffbbfbg18/3f7fffffdg68/7ff7fffffdffffcg127/"]

/-- Packed bitset 26 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask26 : Nat := sunMask% [
  "g11/3g77/7g17/3g114/6fffe7g27/effefffeg29/eg29/dfffffefffffdg10/7dg23/dg41/cg16/bdf7g3",
  "9/bfbfff9g49/bg158/6afffffbg29/bg145/eg33/bg43/dg26/7f7g18/dg17/1ffff1g41/7fffffffffef",
  "9g16/cg29/effffffbg28/eg11/dg10/eebfffbfbfff7efefffefffffff7ff7ff7ff7g11/7ff6g41/7g23/",
  "7ff7ffeg11/7ff7ff5g71/effeeg25/dfffdf7g21/bbg99/7ff1g28/7g12/5g11/9ffff9g24/9fffdfffff",
  "dg67/9fffbg53/cg37/6fffcg10/effffffdffff7f75ffff7g12/7g17/5g34/7g23/dfff3f3g40/efffffa",
  "g53/bg31/dff7g48/efffffffdfffeg25/5g11/1g23/0g41/4g11/9fffffbg113/7fffffcfffeg31/dfffd",
  "7g40/cg24/7bffff7g10/9g17/bfffffb5g41/7ffffffdffffdbfffbffff7f7fffff3g10/9fffffdg42/7f",
  "fffbg11/d7g15/b9fffffff6g17/7g14/7ffffffbg174/7g18/5fffdg73/9fffdffffff7g71/7g10/cg10/",
  "efffff7dg25/5g14/eg44/6g20/7ff"]

/-- Packed bitset 27 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask27 : Nat := sunMask% [
  "g11/bg77/5g11/dfffff7g219/bcfffffdg10/7dg23/dg22/7fffff2g12/cg16/acf6fffcfffffcg31/bff",
  "fcg49/bfffffeg140/7g11/6eg34/7g24/dg120/9efffeg66/dffffffdffffdg18/cg23/9g17/9g32/eg26",
  "/8g113/efffefefffeg16/7g11/7ff6g59/efffff7ff7ffeg11/7ff7g74/effeefdffeff7g17/dfffdg109",
  "/bg14/6ff0g26/7f7fffaffffffff0ffffdffffff8ffff9g12/9g11/9g77/9g11/7fffd7g22/dg17/cg22/",
  "7f7g12/6g14/effeff7cffffbfbdg35/dg32/bfdg21/bf9dffbfbg46/eg59/efdffffdg18/dff7g11/eg29",
  "/7ffffffefffffffcfffedg12/eff7effffbg14/1g23/0g32/2efffffff0fffeg127/3ffff7g36/9fffd7g",
  "28/e7g10/cg11/dg11/d5g16/dg23/d5g29/dg11/7ffffffdfffddeffff7g114/efffefffffffbg27/eg28",
  "/eefffffffbg136/9dg21/dg48/dffffff9ffffdg12/9fffcffffff5g71/7g138/"]

/-- Packed bitset 28 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask28 : Nat := sunMask% [
  "g33/3fffffbg49/7g132/7g26/7ff7fffffdfffdg30/7g28/dffffbeg23/dffff7g12/dg41/eg16/bdg35/",
  "bf3fffbg55/bg152/7fffff6afffff9g29/bg23/dg121/ag11/3g17/3g47/dg28/bg15/7g20/3ffff7g36/",
  "6ffff7fffffffffeg18/cg28/bafffffag29/ag11/9g10/aabfffbfbffffefefffeg10/7ff7ff7g14/6fff",
  "eg37/7g26/7efeg17/5g71/effeeg25/dfffdf7fffffffffbg11/bg30/7g51/7g11/3ff7fffff0g28/7g12",
  "/0g11/9g17/cg11/9g77/9g57/cg37/6fffcg10/efdffffdffff7f7dg17/7ffffffff7ff7g40/7g23/dfff",
  "ff7g34/bfffffafffffag41/bg11/bg31/dg51/efffffffcfffeg16/7ffffffff5g11/1g23/0g41/0g11/9",
  "fffffdg118/7cfffefffffff7ff7g14/7ffeffdfffd7g40/cfffffffdfffdg11/b7afffbg11/9g11/bffff",
  "fbfffff95g36/bffff7ffffffdfffdfffffbffffbfbg16/dfffffdg10/bg31/7g16/dg16/bdfffffff6g11",
  "/bfffff7ff7ffffffffbff2g44/bfffbg130/bf3g18/5g51/eg25/dff3d7fffff7g71/7g10/dg10/eg116/"]

/-- Packed bitset 29 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask29 : Nat := sunMask% [
  "fffff7fffbf9fffff9g71/7g17/3g114/6ffaf3g16/dg10/ebfefffbg37/7g11/effebbefffbbfffffffff",
  "bd9ffffdfffff9fffffdg18/1fffbg19/7fffff7g46/bg23/bfffffbfbg35/6g17/ag122/9g29/ebfdfff9",
  "g29/bg22/ddg18/1fffff91g52/7g24/9g10/b7ffff76ffff7cfffdg31/dffddg31/5ffff7g21/7f7fffff",
  "ffffefbg33/dfdg35/7fffffffffef9g114/efffff6g11/7fffff7g17/6g29/7g11/7g17/6fffff7ff7ffc",
  "ffefffffcff3fffff7g23/bg23/7fffbg19/affebfbffag20/7fffbf7g22/bdffff9g66/9ffff9fffdffff",
  "f7g11/7ffdffffb9ff9f9g15/5f7g12/5g11/9ffff9g24/9fff9fffffdg11/bg11/dg43/9fff9g10/7f7ff",
  "ffffcffcddg10/dg10/7ffcfffdg22/dg14/efffd7ffffffcffedffffff7fff7f75ffff7ffffbbffffbf7g",
  "17/5fffffdffff9g15/7ffffffbg23/bd7ffff3g11/dg123/5dg22/dfdg30/dfffdg25/dffdffcfffff9ff",
  "fbffff5g14/cfffbffffbg17/5g14/cg11/9fffbfefffffeg11/bffbbfffffbg16/ebfffffbbbffbbg31/e",
  "g11/effeffffffff6fffffcfffffdfffdg22/effcffff7dfffdg16/7f77g15/dg11/dg10/7f7fffbf5ffff",
  "fffffd9ffff5g18/b5fff99dg34/d7ffffff9ffdddfff3b7ffffff5ff9f1dfffbd5fffbffff5g41/df77ff",
  "fbfffffff5ffff7ffffffdffdfffffbbf7ff7g20/7ff7g11/effffffbffffbbg166/7f7g21/7g20/dffffd",
  "g17/77g16/7g23/7ffffffeffcdd5fffdf7g17/effffffffdddg15/dfffffff7ffffff6fffdg13/6ff6g11",
  "/dff9ffcffffffff7g44/7g14/7g14/dff3ff6ff"]

/-- Packed bitset 30 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask30 : Nat := sunMask% [
  "g11/dg77/7g17/7g114/6g21/dg10/effeg75/ddg10/dg24/5g29/7g70/bfffffbg37/6g17/bg152/ebfff",
  "ffbg29/bg145/6fffffeg71/dg26/7f7fffffffffeg73/7fffffffffefdg132/7fffff7g17/7g41/7g26/7",
  "ffcffffffffeff7fffff7g71/effeg143/7g11/7ffdg26/7f7g12/5g11/dffffdg24/9fffdfffffdg11/bg",
  "55/9fffbg10/7f7g36/efffdg41/dfffffffcffeg11/7f7dg35/dg26/7g31/dg141/7g56/dg29/dg11/9ff",
  "ffffff7g14/cg26/7g14/cg11/9g125/cg35/cg45/dg24/7fffffdg10/dg24/5g41/7g11/dg138/7g14/ef",
  "fffffbg282/7ffffffeffeff7g58/7ffffff6fffdg16/7g17/eg53/7g38/"]

/-- Packed bitset 31 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask31 : Nat := sunMask% [
  "fffffffffbfdg77/7g17/7g227/dg35/5g23/7fffff7g114/6g17/bg122/bg32/dg76/dffffff1g52/7g24",
  "/9g17/6fffffcg71/dffff7g119/dg225/7ffcffefffffeff7g209/dg26/7ffdg26/7f7g24/9ffffdg24/9",
  "g77/9g14/7ffffffffdg26/7ffdg46/7ffffffdg14/7ffdg62/7g31/dg198/dg29/dfffffcfffff9g23/cg",
  "26/7g14/cg11/bg161/eg28/7g47/dg77/7g11/dg15/bg95/bg41/eg299/eff7g23/eg34/7ffffff6g20/7",
  "g14/bffeg92/"]

/-- Packed bitset 32 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask32 : Nat := sunMask% [
  "fffffffffbfdg77/7g17/7g119/7g30/eg41/7g17/eg16/dg59/7fffff7g78/bg53/ag122/9g29/eg59/dg",
  "116/7fffff6fffffeg35/dffdg32/5g347/7ff7ffcffefffffeff3g29/bg23/7g23/effefffffag131/dg1",
  "7/7ffdfffffbffbg17/5f7g12/5g11/9ffffdg24/9g77/9g14/7g35/7ffdg26/dg19/7ffffffdg14/7ffdf",
  "fff7g30/dfffffdg20/7g197/dg32/dg29/dffdffffffff9g23/cffffffffbg17/5g14/cg17/eg113/6fff",
  "ffcg35/cffff7dg23/7g46/5g35/5g41/7g11/dfffff7g147/eg11/bg287/eff5g23/effffffffdg17/dff",
  "fffff7ffffff6g20/7g11/dffbffeg83/dffbfffff"]

/-- Packed bitset 33 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask33 : Nat := sunMask% [
  "fffffffffbg79/7g17/7g154/bg59/bg23/dg24/5g23/7fffff7g76/bg37/6g17/bg122/bg30/bfffff9g2",
  "9/bg23/dg18/dffffff1g52/7g24/9g17/6fffffeg71/dffff7g21/7g11/eg73/7g11/dg225/7ffcffefff",
  "ffeg110/7fffbg124/7ffdg28/7g12/dg11/dffffdg24/bfffbg17/bg55/9fffdg10/7g42/dg42/7ffffff",
  "dfffdg10/7ffdg94/dg17/dg180/dfffdg31/efffff9g23/cg41/cg11/9g125/eg32/effeg28/7g16/dg11",
  "/dg16/bfdg10/9g23/b7g41/7ffffff9fffddffffbg17/bfffffbg53/bg12/7g15/bbffff7g35/effffffb",
  "g289/efffff7g23/eg34/7ffffff6fffdg31/bffeg92/"]

/-- Packed bitset 34 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask34 : Nat := sunMask% [
  "ffff8fffffd1g10/dfffffd9g10/efffff8g22/efffffffdg10/c5fffef7ffffbdffff81g114/dfffd5g12",
  "/dff5d5g12/6fffeg25/7ff7e7g18/cffcfdffffcdfff389ffffd9ffffeffff7dg23/99fff3g17/7fffff3",
  "fdg15/6g11/ecfffffafffffefeg33/bg55/afffeg72/7g23/5fffffdfffff5g24/7ff7g11/6af6fffag25",
  "/7ffdbg22/dg116/5ffffd6fffffeffeeg22/eeg10/dg17/ceffffffdffffff5ffffddff5g17/7ffffffff",
  "effeffffffff9ffdg41/effbg17/9ffcffffffff8g10/9ffffcdfffbebfffddg17/effffff9g27/9edg10/",
  "ddfffefffffce9ffffefdfff9fdfffd5ffffff5fff9f7ffff3g10/bf5ffff5g24/7ffff5ffffff5fffd5ff",
  "fff3ffffffdfff911ff3bfcfffefeffeef3ff7ff1g26/5g20/7ffbg12/ef9ff5ffaffeaf8ffaffffffbfff",
  "fff3ffffffdffd9ffffdf9g17/bg21/dg38/cffbf9ffffffeffffb9ffdff7ff7fbfffffffff6ff4ffff1ff",
  "f3g17/4f7g12/4ffffdffffff8ffff9g11/dg12/9fffdfffffddg10/bg29/eg19/9ffffd9fffbfffffff7f",
  "f7d77ffff7effeefffffff7fffd5fffffffff7ffefffcg22/ceg13/6fffc5fff4ffeffcffeff5cdfff3f3d",
  "ffff3fffffbg11/1g12/dg26/7fffff3f5g12/dffff1fffff9dffff3g10/effffeaffffdbg17/efffffaff",
  "ffbg17/eeg28/caffffeefcffffdg18/dff5g11/eg11/5g17/4fffff7efffffffcfffeddffffdffffffeff",
  "7effffbafdg11/9fffbffff7g14/cfffeffff1g17/4efbff3afffffffcfffefbffcffffffffeg113/6ffff",
  "dcfffeg11/dg19/cfffc7g24/7fffe7g10/c5dg21/d5fffff5g10/dg23/d5g23/7g16/d5dffffddffffdff",
  "fff7g114/6fffeg13/3g17/6fffaffff3g17/6efffffeg13/bg130/95ffff9bffffbffffff1ffffbg42/7f",
  "fffdffffffcg11/bffffb9fffef6ffff5g10/ef5ffddg28/5g23/5f5ffffff6g14/dffdff5ddg12/effeg1",
  "1/dg11/eg11/7g17/7g14/6g14/dffeff6ff"]

/-- Packed bitset 35 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask35 : Nat := sunMask% [
  "g11/bg57/eg19/5g11/dg138/dffdg14/6g29/7ff7f7g18/effcfdg216/eg140/7g11/6ff6g29/7ffdg23/",
  "dg116/5ffffdeg70/dffffffdffffdg21/7g20/9ffdg41/effbg29/cg155/7ffff7g24/7ffff7ffffff7ff",
  "ff7g18/5ff3ffeg11/7ff7g74/effeffcffag20/dffdfffffdg19/bg21/dg38/cffffbg12/9ffdfffff7g1",
  "1/6ff4ffff1fff3g17/4f7g12/4ffffdffffff8ffff9g24/9g77/9g11/7ffff7g36/eg26/cg14/6g11/eff",
  "effeff5fffffbfbg36/dg32/bfdg24/dffffbg51/bg17/eg29/dffffffffcffffdg21/7g11/eg29/6fffff",
  "7ffffffffcffffdg12/eff7fffffbg14/9g23/cffffffff1g17/4ffbff3ffffffffcg131/6fffffeg35/df",
  "fff7g24/7ffff7g11/7g23/5g41/5g41/7g11/dfffff7g132/bg26/7g17/6g218/7ffffdffffffcg17/dff",
  "fff6ffff5g45/7g23/5ffffffff7g14/dg116/"]

/-- Packed bitset 36 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask36 : Nat := sunMask% [
  "g11/dg77/5g11/dfffff7g114/dg35/6g53/cffdg218/ag152/effeg56/dg116/5ffffd6fffffeg64/dfff",
  "fff5ffffdg131/dg41/dg27/9fdg11/dfffffffffeg14/dffff5ffffffdg23/dffff5g29/5ffffffdffff5",
  "g17/75ff7ffcg11/3ff7ffbg26/dg44/affeffaffag110/dffffdg15/dff7ff7g11/7ff5ffff5fffbg17/5",
  "f7g12/5ffffdffffff9ffffdg24/9g77/9g80/dg29/dg14/dg35/dg32/bfdg51/dg29/bg47/dffffffffdf",
  "fffdg21/5g23/dg32/dffffdg24/dg11/9ffffffff7g14/cffffffffbg17/5fffff7ffffffffdg131/6fff",
  "ffcg35/cffff7g24/7g40/dfffff5g35/5g23/7g17/7g11/dfffff7g132/3g26/bg277/dg71/5ffffff6g5",
  "0/dg41/7g14/7g14/dfffff7ff"]

/-- Packed bitset 37 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask37 : Nat := sunMask% [
  "g29/dg39/efffffffdg11/5fffef7fffffdg156/6g29/7g23/effcg13/dg71/dg132/eg100/5fffffdg105",
  "/dg116/5ffffdg33/eg37/dffffff5ffffdfff7g248/5g53/7ffff5ffffff7ffff7fffff7g12/5ff7g14/7",
  "ff7g71/7ffeffeffeffag71/dg38/dg17/9ffdg17/7ff5ffff5fff3g17/5f7g12/5ffffdffffff9ffffdg2",
  "4/9g77/9g53/eg26/eg14/effffffffeffeffeffeg34/dg12/dg32/bfdg51/dg29/bg17/eg29/cfffffeff",
  "dffffdg45/5g17/5fffff7g19/dfffffffff7g20/dg23/cffffffffdg23/7ffffffffdffffffffeg122/6g",
  "41/dffff7g24/7ffff7g11/5g23/dg41/5g23/7g17/5fffffdfffffdfffff7g132/bg17/6ffffffff7g272",
  "/6ffffdg71/dffffff7g131/"]

/-- Packed bitset 38 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask38 : Nat := sunMask% [
  "g11/3g77/5g11/dfffff3g119/7g16/dg13/6g53/effeg18/dg11/dg131/bg55/ag152/6bfefffbg29/bg1",
  "39/5ffffd6g70/dffffffdffffdg21/7g151/9g27/bfdg10/ddfffffffffefbg24/7fffff7g17/7g41/7g2",
  "3/5ff7ffcg11/7ff7ff7g71/effefffffeg49/bg87/7g11/7ff5g26/7f7g12/5ffffdffffff9ffff9g24/9",
  "fffdfffffdg11/bg55/9fffbg12/7g22/dg13/efffdg37/efffdfffffffeffeffeff7fffff7f7dffff7g30",
  "/dg26/7fffffbf5g23/dfffff3g108/dffffdg21/7g47/7ffffffffdffffdg24/dg11/9fffbffff7g14/cg",
  "26/7fffff7ffffffffcg17/eg113/6fffffcg35/dffff7g40/dg24/5fffff7g10/dg24/5g41/7g11/dg138",
  "/3g21/bg282/5g12/7g56/7f5ffffff6g20/7g41/eg29/7g14/6g17/eff6ff"]

/-- Packed bitset 39 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask39 : Nat := sunMask% [
  "fff7f7g27/2fffffag49/7g17/5g114/2fffbfffffff7ff7g11/bbf3ffabf8fff9g29/b7g10/97ffffffbf",
  "ffbfbfff9dffffeg17/dfffffdffffeeg11/dg41/eg16/bdfffff7fffffff3fff9g11/7fffff1f3fff3g35",
  "/6g19/bg135/3g16/64fffff2fffff1dg28/3g23/dg12/7g12/5fffff5g17/9ffffdg23/7g12/3g17/bfff",
  "fdfffff72fffaf8fffad3fffbg11/bfbfffbf0fffa5g36/dfffb7g21/7f7ffffff7ffe7f9fffdfdfffffff",
  "ffcfffffff1fff55g28/6fffffff5fffc7g10/cdg16/cffffecg22/bafffffag29/ag11/9g11/affffbfff",
  "ff76f6fff6g10/7ff7ff77ffff6ffffffef6fff6g37/7fff6g16/7fffff7ffcfffeffffeefffffff5g71/e",
  "fffeg25/dfffdf7fffffffff1g11/bg24/5fffff7g42/5fff55fff7dfffff7ffff37f7ff37fdfffdg24/5g",
  "12/5fff5fffffffdffffdg12/cfff4fffff0f9fff9fffff5fffff0f3fff3fffff2g49/9fff9g19/effeeff",
  "fffdg10/64fffffffefffcg41/4fffffffdfffdddfffddfff7f75g17/7ff7g43/7fffff7g23/dfff7f5g22",
  "/3fffff7fffffafffff2fffff27g23/7g16/bg11/bfffff7fffffff5fff4fdffff5ffffff5ff7fffffedg4",
  "1/77ffffffdfffdg11/efffff7fffffff5fffff5fffff1ff7ff5ff7g14/0g41/4g11/9fffff9g118/7cfff",
  "efdfffdf5ff77g10/ecffffeff4g28/7ffff7g11/cg11/dg11/771fffbffffff5ffff1g10/b3f7ffb3ffff",
  "f35g36/3ffff7ffffff9fff9dbfffbffff777g10/17ffff1fffff5fffffdg36/5ffff3g23/9ffffb9fffff",
  "ff2fff3fffff3fffffff7fff7fffffffbff2ffffff3g29/7fffffffbfffbg130/767g18/5ff75ffff2efff",
  "f66g30/5ffffeg25/9fff5fffff77fffffffffe7fffff7g10/65g36/dfffff7g10/dg17/5dfff77fffff5f",
  "8fff0fffffff5ffffffff60ffffebg35/7fffffff2g15/cfbff7bf"]

/-- Packed bitset 40 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask40 : Nat := sunMask% [
  "fff7g29/3fffffbg182/3fffbfffffff7g14/bbf3ffbbf9fff9g29/b7g24/bfff9fffffeg23/dg17/dg41/",
  "eg16/bdg13/bfff9g19/3fffbg35/eg155/bg16/7ffffffafffff9g29/bg23/dg121/2fffff8fffff3g17/",
  "bfffff0ffffdg36/dg35/7ffeg26/3ffff7g36/7ffff7g28/dffffecg22/bafffffag29/ag11/9g11/efff",
  "fbffffffefeg17/7ff7fffff7ffffffff6fffeg37/7g29/cffffffffeffffffff5g107/7fffffffffbg11/",
  "bg24/7fffff7g42/5g20/3ff7ffbffdg28/7g12/dg29/cg15/bfffffdfffffbg11/ag53/dg19/effeeg29/",
  "cg41/cg11/dddfffdffff7f7dg17/7g52/7g23/dfff7f7g34/bfffffafffffag41/bg31/dffff5ffffffdg",
  "52/7ffffffdg29/5fffff5fffff1g23/8g41/4g17/dg118/7eg11/7g20/eg48/cg11/dg13/3fffbg11/9g1",
  "1/bf7fffbfffffbg37/bg15/dfbfffbg17/9fffff9fffffdg42/7ffffbg23/dffffb9fffffff6fffffffff",
  "bfffffff7g11/bffag44/bfffbg131/eg19/5ff7fffff3g42/eg25/9fffdffffff7fffffffffeg61/7g10/",
  "dg31/8fffafffffff5fffffffffbg49/6g15/efbfffbf"]

/-- Packed bitset 41 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask41 : Nat := sunMask% [
  "g33/ag73/5g118/bg23/bfffffbfffffbg59/9dffffeg17/dg89/7fffffff3g27/bg208/ecfffffbfffff9",
  "g29/bg23/dg25/7g52/7g35/dffffff6fffffcg29/cffffdg36/dffff7g33/eg31/7g41/7g129/76f6fff7",
  "g22/6ffffffef6g45/6g25/cffffffffeg126/1g11/bg24/7g48/5g20/7fffff7ffdg28/7g12/dg39/0fff",
  "ffbg11/0g65/dg40/ecg11/cg41/cg11/ddfffffffff7ffdg94/dfff7fdg142/dg49/dfffdg17/7fffffff",
  "7fffff7fffff1g23/dg41/dg17/dg131/7fff7g11/dffffeff7g28/7ffff7g11/cg11/dg11/7fffffbg11/",
  "1g23/37g41/7g10/dfffffbffff77g11/3fffff3g48/7ffff3g28/bbg17/7g22/6ffffffbg29/7g142/7g2",
  "9/7fffff67g30/7g30/dfff5g34/7dg42/7g10/dg17/ddg10/5f8fff0g16/60fffffbg35/7fffffffeg15/",
  "cfffffff"]

/-- Packed bitset 42 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask42 : Nat := sunMask% [
  "g89/7g17/5g114/6g32/effeg63/ddffffeg17/dfffffdg91/bfffbg23/bg35/eg155/bg23/afffff9g29/",
  "bg23/dg25/5fffffdg17/9ffffdg23/7g35/dffffff6fffefefffeg67/dg26/7f7fffffffffeffbfffffdg",
  "17/1ffff5g41/7g11/dg117/7ef6fffeg13/7ff7g14/6g41/7fffeg22/7ffcfffeffffeefffffff5g71/ef",
  "ffeg53/bg100/7ffdg28/7g12/5g11/dffffdg24/9fff9fffffdg11/bg55/9fff9g19/effeeg29/cg41/cf",
  "ffffffdfffdg10/7f75g17/7g52/7g23/dfff7f5g22/bg17/ag91/dff7g56/dg29/5g11/1fffff5ff7g14/",
  "0g41/4g11/9fffffdg119/cfffeg28/effdg45/cg11/dg12/7bfffbg11/9g23/b5g41/7ffffffdfffddbff",
  "fbffff7f7g10/bfffff9fffffdg42/7ffffbg23/9ffffb9g25/7g14/6ffffffbg174/7g18/dff7dg42/7ff",
  "ffeg25/9fffdffffff7fffffffffeg61/7g10/dg17/ddg12/eg26/eg44/eg20/7ff"]

/-- Packed bitset 43 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask43 : Nat := sunMask% [
  "g33/bfffffbg182/bfffbg22/bbfbffbbfdfffdg42/7g12/bfff9dffffeg17/dg97/bg23/3fffbg35/6g17",
  "2/ecfffffbfffffddg28/bg23/dg120/76fffffcg29/cffffdg36/dg35/7ffe7g17/efffffff7ffff7g28/",
  "6g23/eg119/ef6fff7g22/6ffffffff6g45/6g16/7ffffffffcffffffffeg126/3g36/5fffff7g42/5g20/",
  "3ff7ffbffdg28/5g12/dg29/cfff5fffff0fffffbg11/0g65/dg19/effeeg16/6cg11/cg41/eg11/dg10/7",
  "ff5g64/7fffff7g23/dfff7f5g22/3g11/ag36/7g34/7fffffff5fffdg103/7g11/1g23/dg41/dg17/dg11",
  "8/7g16/7g11/dg36/7ffff7g23/dg13/1fffbg11/1g13/7fff7g59/dfbfffbg115/2fffbfffff7g19/bff2",
  "g36/7g172/bfffffeg31/dg30/9fffdffffff7g28/dg36/dfffff7g40/5f9fff0g17/0fffffbg43/eg15/e",
  "fbfffbf"]

/-- Packed bitset 44 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask44 : Nat := sunMask% [
  "f1bf5fffffc8fffffffc6c44f13555fffffff02242f0f060f130f0f02040fffffff0f840f8a8ecffb9d9f2",
  "2fc0fffffffbfdd9f2f0c20fa1ff88g10/0024ff913dfffffffff4faff04f0ff0120ff0020ff8aacffe9a8",
  "ff0020ff89a8ff022fffff3bffeffeff0020ff5ff7d5cfffccffffff4f6cc4df75d5ffffffff66c64ff4cf",
  "ffeffccfecccfffcce6f64c44fe4c4cfececff6fc5ff75ffeffcccff64c6f0a148f8ffc8fffffff4744cg1",
  "3/0224af0f048f920f9f6667ef8aef8f1315ff0a05cfff8caf2ff49f131fffff8c8f0204a21e7c0f9ffc8f",
  "ffffff124c0b1355ffffffff33f73a1f4423164f0f52440a9acc8ffffffa9fccca9acd8g12/b9fcf82fa44",
  "246ef4g13/466f46d77f5dfffffff6ff46f6ff4c4f6ff4c66f44ceefcc666f45ffffffceefcc56ff45f77f",
  "ffceffcc4f6f4619bff188fffbffffff00244fb33555ffffffff664720f061f1f0f360f04188bcc9e8aac9",
  "11355daaaaeb222f49f333ff9df9d900204313f1539bffdbffffff9bfddb937577fffffff3735313f153ff",
  "ffff7b7373ffffff3771535f7f57bbf9db337f53f777ff9bf9db93715303bf408bffc8ffffff8baff893ff",
  "55fffffff72252ffffff0f22f08baac88faecc23f24083a24c8baaf8032f40f333ff8bfac803224241a140",
  "99ffd9fffffff1244095f555fffffff922f215f0424564ff01a0f4c9acc82128508fa8ccafaaea033f40f1",
  "39ff89fcc901a1c2g108/05a1448dffccffffff89accc99bddffffffff1234745f445012ff4016046fffff",
  "f2120c4012fc4abaaee032f44f131ff89f8ccf121464fa340cffff8ffffff6f2646ffbffdffffffff2242f",
  "ff2405f3bf3ff22c6cffecafff351cfaffccfabc8ff2f4ffff7ffcffac84f32f20fa1428fffc8ffffff0f2",
  "c409f35d5ffffffff66460ff042ffffffff2040efeeef2f20c04f2044afa8c80f2f40fff5ff9fffd9fffff",
  "f00e1c288ffe8ffffff88ecc895757dfffffff4624202ff402362f222766299ffd9266262006044a8e8c80",
  "26fc0f171ff89f9c800f04213b1f18afff8ffffff8aacf89335f5fffffff223f202f2f10b20f02222f2aaa",
  "cf82220f0ffffff8aa8f8fffffff331ff9ff9f98aa8fa63f952e9ffc8g13/57555fffffff1624269f840ff",
  "ffff616440f9fcd8616040f160fce9e8da6f6fffff71ffe9fac961614248b1f88fffc8ffffff0034c8b1bd",
  "dffffffff032ca00f0c811bff98038c888feda3030c80230cc98b9c8023fc8f131ff89f8c800f2caffffff",
  "8cffccffffff803444b33777fffffff033f6a2f266c130f480304f88bccca03044ffffff9ab8ff93ff55ff",
  "ffffecfccc803047c9f548c9ffc8g12/d175fdfffffffc664ed0f458c964f8c06448c8eccaf06458c2664c",
  "e8ecc9cf6f48ff75ffc8ffc8c0676ef4a9cf8cffccffffff042f44g18/04f0440520f40f2044acacccf731",
  "5f0c3f4caeaaef062f44fdb9ffffffff0420560fe1e09fffe8ffffff8f64e49f35f5ffffffff2ae60ff0f8",
  "8f21f02f26e2cface82f20e04f30e48fa8e80f2fe0ff39ffcffcfc0f22e228af40g13/92f40g13/83f4619",
  "ff51292ff109af42aaafef39ff59192f448aafc80a6f40f93fff88ffcaffafea44ef44fcffccffffff446f",
  "44ddffdffffffff47f5effff46557fff4def44cfefce646f4f446f4ceeefee577f55f57fffddffdd4f6f46",
  "41a14098ffc8ffffff02244fb33777fffffff0224a8ff0480120f2a2226298acc8202f4012224c89a8c866",
  "6f46f1f1ff8ff9c800204673bf73eaffeaffffffa22e62f33ff7fffffff33f7366f2622326f2222662aaae",
  "ea222262aaaaeebbbbfbf22f62f333fffbfffb222262g108/11bb5199fffdffffff00b460913555g12/4cf",
  "44499b8f8447544f8bcc8ffffff00344488bcc882ff40f133ff88f8c900f04228a1f0faffeaffffff88654",
  "099355ffffffff823faffffff2ff3f20f2144aaafeaffffff0835c48fa9c81fff51f93fff88f9c8g114/"]

/-- Packed bitset 45 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask45 : Nat := sunMask% [
  "f1bf5fffffc8fffffff46444f13555fffffff02242f0f040f130f0f02040fffffff0f040f8a8ccffb9d9f2",
  "2f40fffffff9f9d9f0f0420fa1ff88g10/0024ff9135fffffffff0f2ff00f0ff0120ff0020ff88acffa9a8",
  "ff0020ff89a8ff022fffff31ffeffeff0020ff5ff5d5cfffccffffff4f64c4df75d5ffffffff66c64ff4cf",
  "ffeffccfecccfffccc6f64c44f64c4cfecccff6fc5ff75ffcffcccff64c6f0a148f8ffc8fffffff4744cg1",
  "3/0224af0f048f120f9f6667ef8acf8f1315ff0205cfff8c8f2ff49f131fffff8c8f0204a21a540f9ffc8f",
  "ffffff12440b1355ffffffff3377321f4402124f0f12440a9acc8ffffffa9fccca9acd8g12/b9fcf82f244",
  "246ef4g13/466f44d77f55fffffff6ff46f6ff44476ff4466f44ceefcc666f45ffffffceefcc56ff45f77f",
  "ffceffcc4f6f4611bff188fff9ffffff00244f913555ffffffff664700f041f1f0f100f04188bcc9a8a8c9",
  "113155aaaaeb022f41f333ff99f9d900204313f1539bffdbffffff9bfddb937557fffffff3735313f153ff",
  "ffff337373ffffff3371531f7f579bf9db137f53f777ff9bf9db13715303bf408bffc8ffffff8baff893f7",
  "55fffffff32252ffffff0f22f08baac88baec823f2400322448baaf8032f40f333ff8bfac803224201a140",
  "99ffd9fffffff1244091f555fffffff122f201f0404564ff0120f089acc82120508fa8ccafaaea033f40f1",
  "31ff89f8c9012142g108/01a14489ffccffffff89accc99bdddfffffff1234745f445012ff4012044fffff",
  "f212044012f44abaaee032f44f131ff89f8ccf121464fa340cffff8ffffff4f2640dfbffdffffffff2242f",
  "ff2405f33f1ff2240cffec8fff351cfaffccfabc8ff2f4ffff7ffcffac84f32f20fa1408fffc8ffffff0f2",
  "4409f3555ffffffff66460ff040ffffffff2040efeeef2f20400f20448fa8c80f2f40fff5ff9fffd9fffff",
  "f00e14088ffc8ffffff88ecc8917555fffffff0624200ff402362f222726299fdd922626200604488e8c80",
  "26f40f171ff89f9c800f04213b1f18afff8ffffff8aacf89335f5fffffff223f202f0f10320f02222f28aa",
  "cf82220f0ffffff8aa8f8fffffff331ff9ff9f98aa8fa61f150e9ffc8g13/17555fffffff1624261f040ff",
  "ffff616040e9fcd8616040f160f4e9e8d86f6fffff71ffe9f8c961614200b1f88fffc8ffffff0034c89135",
  "dffffffff032ca00f0c8113ff90030c888fcd83030c80030cc98b9c8023fc8f131ff89f8c800f0caffffff",
  "88ffccffffff803444b33777fffffff033f6a2f2668130f480304f88bccca03044ffffff98b8ff93ff55ff",
  "ffffccfccc803047c1f548c9ffc8g12/d175fdfffffff0664ac0f458c164f8c06448c8ecc8f06458c0644c",
  "c8ecc9cf6f48ff75ffc8ffc8c0654af4a14f8cffccffffff042f44g18/04f0440520f40f20448cacccf531",
  "5f043f44aeaaef062f44fdb9ffffffff0420560fa1e08fffe8ffffff0f24e09f35f5ffffffff22e20ff0f0",
  "0f21f02f22e28face82f20e00f30e48fa8e80f2fe0ff31ffcffcfc0f20e208af40g13/92f40g13/83f4219",
  "ff51092ff1092f40aaafef39ff51192f4488afc80a2f40f93fff88ffc8ffafca44ef44fcffccffffff446f",
  "44ddffdffffffff47f56ffff44557fff456f44cfefcc646f4f446f44eeefee577f55f57fffddffdd4f6f46",
  "01a14088ffc8ffffff00244fb33777fffffff022420ff0400120f022226288acc8202f4010204489a8c846",
  "6f44f1f1ff8ff9c800204233bf73aaffeaffffff222662f33ff7fffffff33f7322f2622322f2222262aaae",
  "ea222262aaaaeebbbbfbf22f62f333fffbfffb222262g108/11b15199ffd9ffffff003440913555g12/44f",
  "44489b8f8447544f8bcc8ffffff00304488b8c802ff40f131ff88f8c900f04208a1f0faffeaffffff08254",
  "099355ffffffff823f2ffffff2bf3f20f2140aaafeaffffff0831448fa9c81bff51f93fff88f9c8g114/"]

/-- Packed bitset 46 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask46 : Nat := sunMask% [
  "g20/eff5ff7ff7ffffffff6ff7fffdf5f77g16/eg14/ddf6eff5g13/effdf0fa7g16/ag18/aff1df9fffff",
  "fff4fe5ff8fbfffebbfffffffff8bfaff7bg16/5fbg223/eeg20/7fdfffffffff3ffbffffffff7fffff6fe",
  "fffffccg12/efefd8g18/7fbfcg109/1fbg22/7g13/eff77fffff3f9ff66ffdf8affdffeefffffffffabef",
  "ff6fag15/42bfdf33fff7g12/9ffffbd77ff7ffffffff7ff39bfffbffffff7f7ff7g42/dbfffb63ffe6g12",
  "/afeffag14/6ef6ffffffff3fffefeeeeefbfeeabffefffffffabeafaf3efeag12/677fe64fffdg17/e2df",
  "ffd5fffffffff3f2fff9f3fff5ff5ff7f5g18/affbeag18/6fffe2g132/dfffdfffffffffeff755fdf5f5f",
  "fff45eecfffffffefefeg35/c66fafeg13/6fffeg27/7fffffeeefefffeg16/bg20/7f3fff9fa7c6g12/bf",
  "bfffdf7fd5g12/bffff3ffffffff6fe4ffffeg21/bg21/15fff7g12/8ffff8d7fffdffffffff6ffa17fff1",
  "f77fff667ff69ffff9bfefffffffffadefff56eff0g12/46fff2dff7f5g12/cfeffdg14/77f7fffff5fffd",
  "ffefe6fffffffcg12/cffffeg24/73fff7g19/7g13/efb7bfff7fffffff766effbfffeg13/bffff6feg15/",
  "ebffea4g21/cfffffdfffffffff36ff9ffbffffbfffdffcff8fffdfbfbfefffffff9ffbeg19/6g30/77ff7",
  "ffffffff33f6fbfbf7f131fffcf5cffabfccfaffeffffffffafbfff3g17/33fd7d9f7ddg33/efed1fdf9ff",
  "ffffeffdcccbfffefbefffffffffefefcg19/cbffeef4ffcg13/4ffff6g18/dffdfff5f5ff4ff4cceeffcc",
  "g12/eefeef4fffe4g12/d7ffd7g108/39bff5g16/e6g14/bff73bfff7f9bfff4defe6bbbg21/4aefe4g20/",
  "eff4g14/effcg14/7ffffffff7g20/eg11/eg26/6cfa7dg13/8fafffff7g29/66ff9fbfffeg11/8feadfff",
  "eg15/efffdg242/7fff7g12/7ffff7fbfbff66fff7g18/aaffefeeffebg12/62fff3b9bg19/dg31/cfefcf",
  "aaffeg13/afefffdg131/"]

/-- Packed bitset 47 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask47 : Nat := sunMask% [
  "g23/7g65/7g38/bg21/bdf9g14/9fbffffbbfffffffff9bg22/5fbg245/7g11/7ffbg14/7g26/bg18/7fbg",
  "160/bf9fff7fffffbffdg38/3bffffffff7g12/bffffbf7fff7ffffffff7ff3g12/7f7ff7g49/7fff7g17/",
  "bg14/7ff7g20/bg16/bfffbg47/3g23/3g35/bg390/bffffbg61/5fff7g12/9ffffbd7g12/7g15/777ff79",
  "fffffbg11/bfffff5ffff7g12/d7fffffffff7g12/dg22/7fffff7fffdg26/dg30/7fff7g36/7ffff7ffff",
  "fff7g28/7g45/dfffffdg37/bg79/7g10/dfffffdffffffbg41/bg46/5fdg11/dffdg21/dg19/dffffff5f",
  "fdg13/dg30/dffff7fffffffffdg24/7g12/d7g117/7g17/7g35/7g29/7g152/7g29/7fff9g45/dg326/9g",
  "59/bg154/"]

/-- Packed bitset 48 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask48 : Nat := sunMask% [
  "g23/dg14/effffffdf5g34/ddf6eff5g13/effdg329/eg33/7ffbffffffff7g13/eeg17/eg20/bfeg109/9",
  "fbg36/efffffffff3f9ffffffffaaffdg13/efefffffag15/cfbfdg110/3g21/bg14/6ffeffffffff3g15/",
  "ebg10/efeffef3effbg41/bdffff7fffffffff3f2fff9g37/eg23/2g216/7g17/7g31/7g13/eg39/3fff9f",
  "afcg13/bfbfffdg17/bffff3g16/eg21/bg21/d5g16/9ffff9d7fffdffffffff6ffe17fff1f77g15/bfeff",
  "fffffffedffff56eff9g13/6fff2dg17/dffffdg15/7f7fffff7fffdg13/cg12/cg29/73g23/7g13/efb7b",
  "fff7g13/bfffeg18/6g17/ebffeacg21/dg16/6ffdffbg14/efffdg37/eg30/7g12/7ffffbg20/dffbg17/",
  "3g17/33fdfd9g37/efef1fffdg17/effeg11/eg21/cbffeef5ffcg13/dg23/dffffffff7ffffffffeeffee",
  "g12/eefeefcfffe4g126/39bg38/7bffff7f9bfffffffffbg23/4aefe4g20/eg35/7ffffffff7g32/eg26/",
  "6g432/b9bg19/dg37/aaffeg13/efefffdg131/"]

/-- Packed bitset 49 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask49 : Nat := sunMask% [
  "g47/7g41/7g383/bg216/7ffffffff9ff7fffdfbfffdg37/dfffdg110/7g21/bg14/7g28/bg64/dfffd7g1",
  "1/bg12/dg287/7g31/7g53/3g23/bfffdfffdg13/bffff3g11/7g49/5g16/dffffbd7g12/7ffbdffffff77",
  "fff777ff7ffffffbg17/5g17/d7g22/dg22/7fffff7fffdg26/dg30/3g40/7bfff7fffffff7fffffbg22/7",
  "g18/bg26/dg19/bg17/bfffdg81/7ffffffff7fdfffffdffffffbg40/73g45/d5g13/dg44/dffffff5ffdg",
  "13/5g23/dg11/5ffddg30/7g127/9g39/7fbfffff9bffffdfff7fbbg26/7g56/7ffffffff7g122/bg370/9",
  "g58/bbg22/dg131/"]

/-- Packed bitset 50 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask50 : Nat := sunMask% [
  "g23/7fffff7g17/7f7g35/7fff7g60/5dfdffffffff5ffdffdg17/dfffff7g17/5g259/7ffbffffffff7ff",
  "fff7g26/bg20/bg136/7g23/3f9fff7ffdffbg42/bg112/3g21/bg14/7g11/3g11/bg16/bfbfbf3g26/dg2",
  "3/d5g11/3fffff7ffffff7ffff5g18/bffffbg390/bg66/5fff7g12/9ffff9dffffdg12/57fff5f77fff77",
  "7ff7ffffffbg11/bdffff57fffdg13/7fff3fffff5g12/dffffdg14/7ff7fffff7g17/dg12/dg30/3fff7g",
  "19/7g16/7bfff7g13/bg17/bffff7g18/bfffbg22/dg15/7g11/bg17/bg33/7g43/7bfffffbfff739fffff",
  "ddg22/bfff7g20/dffdfffdg36/d5fdg11/dfddg41/dffffff5ffdg13/dg23/dffdfffffdff7g10/dg18/d",
  "ffff5g12/d7g113/9fff5g17/7g17/7fffff7f9bfff7dfff7ffbg21/5bfff5g56/7ffffffff7g59/7ffffd",
  "g13/dg41/9g17/bffbg24/dg242/7fff7g12/7ffff7ffffff77fff7g18/bbg22/77fff7f9g56/dffbg154/"]

/-- Packed bitset 51 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask51 : Nat := sunMask% [
  "g19/d7ddff73fddfffffff42fe3fffffffdbdg17/efffcfcfdfffffff66fc1fffffffffdfdf6ffcg133/df",
  "7fdfffffffff7fff4fffcg17/effff7ff6ff6efffffffff7fffff77ffeffcffff6fcff0a1c8g13/577dg23",
  "/d9f9f1fffffffff9fff9f7f7fff0f0fcg10/dfff35fffffffff028ca63ffeg14/33ffff33g10/bbff3bff",
  "febf37fffffffffbbg35/bffffefbfeaf7eg16/7fffff77ffdfffffff7fff6fffffdg17/cf7g21/df77fff",
  "fffffdff6ffeg24/b37g11/66ff6g18/cffdfffffff11f5fffffffff36fdff77ffffdf9ffef6g111/53bfc",
  "8g19/3ffddfffffff76efeffffffff3bg17/eefdbfffcffffff436fe8f3f7ffeffafafffffffff1g20/9g1",
  "3/36g20/effffffffeff8ff9g16/3dffffffffcfb1g128/d9ffdfdbbfdffffffff177f74ffff5f1bg16/7e",
  "7ef7fffe4ffffff776fe7f33g10/1ffcf5ffbg14/7ff7g42/eg28/7fffffbffcffaff8fafcg13/9f3ddfbf",
  "3fdfffffffff66eeafffebg12/efffefffeeeg37/c1e1f2g12/99fdffd77ffdfffffffc66f64ffff1f373g",
  "15/7e6ffc0f8ffffffff027ff8fff5ff8ffdf8c0f0f25fb1f1g12/9fbfffff3ff5fffffffff7f2fffff7ff",
  "31ffffffffaffff8fff6g26/9ff9f9ffffff63fbf3g19/7fff7fffffffbfffbefffebg13/bfffag18/6fff",
  "fffff7ffffffffebe3eac8fbfbg31/9fffbdffffff9g11/8fffbfffefffbfbfdfffffffafffff9fffff9fa",
  "fbc8fffbg18/9fbddfbf3g11/bfffafffeg22/7eg13/9g11/effcffff74cfcdfdfcg31/d66fefffffffdf7",
  "g12/eeffe6fff7f6eeg24/e767eef5fdeg13/ddg22/cg17/eeffefffffffccffefffffffd6ffeffdfdg122",
  "/2aeff0g13/97g16/87fe69ffff3f97fffffffffaaffefffffff1fffe4ffffff0a6fe0fb7fffaafffaffef",
  "faf5ffd5g13/57fdg15/7fffffffc7fdg14/cef7ffeg14/77fd5ffffffddfffdef6fe7g126/b3ffffff3ff",
  "7fffffffbbffb6fffe3fbf7ffffffffaaffeafff6efaafaeefffffffbefeaf3b7g151/dg12/cfffedg16/e",
  "cffffffeg11/8fffe8ffffffdffffddfffea28eff1g14/7fdfbbg11/aeffag18/aaffeag11/dffffff1fff",
  "f9ffffffe9fff8g114/"]

/-- Packed bitset 52 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask52 : Nat := sunMask% [
  "g38/7g12/dg23/dfffffffff6efc5fffffffffdfdf6ffcg218/2f3g47/5fffffffffbg11/1f0g16/7dffff",
  "fffff039ff63ffeg20/3g11/bbfffbffffffbg10/bbg35/bffffefbfeg133/bg14/6ff7g21/dfffffff9ff",
  "dg12/dg10/dffeg113/73bfeag31/76g11/3g19/effbg11/3efebfbf7fffffbfbg30/9g14/6g35/bg26/df",
  "f3g147/3f7g28/efef7g18/3g11/9ffcf5ffbg60/eg28/7fffffbffcffaff8fefcg19/bg17/bg17/efffef",
  "ffefeg37/efebfag18/dg12/eeeffdg25/efffddfdffffffffdefffafffdff8ffffafcf8fa5ff7f5g23/7f",
  "ffffffff7fffffff7fffdg13/cg42/77fff7g59/eg18/6ffffffff7ffffffffefffeec9fbg33/bg35/bfbf",
  "ffffffffbfffff9fffffffaffcdg42/bg31/eg35/dfddfffdg33/eg25/effeffff7g28/efffeef5ffeg37/",
  "dg17/eeffefffffffcdg10/d6ffeffdfdg122/2afff4g31/a7fffdffff7f97fffffffffaaffefffffff1g1",
  "1/4aefe4fbffffaafffffffffef5ffd5g32/7ffffffff7fdg14/cef7ffeg14/7ffdffffffffdfffdef7fe7",
  "g145/bbffffffff7fbf7ffffffffafffeaffffefbbfafffffffffbefeaf3f7g151/dg17/dg17/dffffffeg",
  "11/efffeg17/eea8fff1g18/bg13/eg21/aaffeeg18/dffff9ffffffebfffag114/"]

/-- Packed bitset 53 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask53 : Nat := sunMask% [
  "g26/3g10/53g34/cfcfffffffff66g12/dfff6g136/df7g11/7fff6g29/7ff6g16/77ffeffcfffffffff6a",
  "1g45/9f1g21/4f0g16/75fffffffff4fdfff3g23/33g22/bg47/bg11/7g23/77g10/7g29/7g23/77g40/37",
  "g12/7ff7g29/75fdfffffffff77ffff77ffffdfdg116/77g23/7g11/76eg10/7g33/577ffff7f7g38/dg13",
  "/7g214/1g11/9g17/7g23/3g16/5ffbg89/7fffffbfffffag40/7g69/eg23/d77g10/d76ff4ffffff3f3g2",
  "1/5fcffffffff5g11/8ffffff1f0ffffb7g22/7g12/7g10/7dg56/67g23/7g16/eg41/6ffffffff7g11/7f",
  "ffffbg38/dg32/bg128/effefffffeffcffdg35/eg11/7g16/effffff6g29/7fffdfdg38/dg30/cg10/d6f",
  "ffffdfdg122/6eg35/c7fffdfffffff7g21/7g12/eg23/7g83/7g156/7g10/bffff6ffffffbf7g20/befag",
  "464/"]

/-- Packed bitset 54 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask54 : Nat := sunMask% [
  "g26/7g11/7g12/dg23/dg10/eg12/dfff6g221/6b3g47/1fffffffffbfffff7fffff5f0g16/75fffffffff",
  "0f9ffe3g23/33g22/bg10/bbg35/bg11/7g23/77g40/7g23/77g54/6ff7g29/9ffdg23/9g117/bbg35/eeg",
  "10/bbg34/effffbfffffffbg32/9g258/7ffff7g18/3g16/5ffbg89/7fffffbfffffag40/7g21/eg47/eff",
  "bg20/dg14/effdg30/dfdffffffffdg11/8ffdfffdf8ffffb7g22/7g12/7g11/dg56/63g59/bg22/6fffff",
  "fff7fffffffffbffffc9fbg57/ag13/bg15/bfffffffafffeg42/bg57/eg11/cdg37/efffffffffdf7g16/",
  "effff7g35/5g40/dg17/eeg10/cdg10/dffffffdfdg122/6eg36/7fffdffffffb7g10/ag10/5g11/5feg22",
  "/5g65/7g197/bg10/ag11/bffag10/eg201/eg11/eg23/b9g22/bbg34/bbg22/dg12/bg118/"]

/-- Packed bitset 55 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask55 : Nat := sunMask% [
  "g20/7ddfffffddfffffff42feg28/efffdfcfdfffffff6efc5fffffffffdfdf6ffcg218/6a3g15/577g29/",
  "1g17/7fff5f0g16/35fffffffff46cff63ffeg14/bbffff3g11/bfffffffffbfbg47/bffffefbfebf7eg16",
  "/7fffffffffdg37/7g21/df77ffffffffdffeg28/3g13/6ff6g29/77fdfffffffff3effff77ffffffdffef",
  "6g111/53bff9g31/76g11/3g26/dffffffd3fffdfbf7g38/9g14/eg62/cff7g128/d9ffdffbg11/1f7ffff",
  "fffff9bg16/7ffff7ffff5g25/3ffdf7ffbg14/7ff7g71/7fffffbffcffaffbg17/dffddfbg22/bg60/e7f",
  "3f3g12/9ffdffd7fffdfffffffd76ff4ffff1f7f3g17/6fff5fcffffffff07fffdfff5ff8ffff9f5f0f3ff",
  "bg15/9fbg29/3g18/eg26/9ffdffffffff77fff7g19/7fff7g12/eg41/6ffffffff7ffffffffefefeffffb",
  "fbg36/dg32/bfdg21/bfbdffffbg84/9g14/dfffffdcfcdfffdg31/dfeg28/e6fff7g28/ef67eff5ffeg13",
  "/ddg22/cg41/d6ffeffdfdg122/2aeff1g13/9g17/87fffdffff7fb7g21/3ffff5fffffffaefe5fbg17/7g",
  "17/7ffdg24/7g37/7ffdfffffffdffffdefffe7g126/b3g17/bbg10/bf7g17/6ffbffafffffffffbfffffb",
  "bg152/dg54/affffdg16/ef6cfff5g14/7fdg61/5ffffdfffffffdfffdg114/"]

/-- Packed bitset 56 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask56 : Nat := sunMask% [
  "g26/7f7fffffffff7f7ffffd7ffffdg23/dfffffddfffefcg10/dfff6ffcg325/23ffeg19/bb3f7fffffff",
  "ff3f7fbfffff337fffffffffabffeg32/bffffefbfeg109/5g23/bfff5g10/67f7fff7ffff3ffffffffaff",
  "cdfefffff9ffddfefffffffff5g10/9ffeff65g109/ebffeg33/eeg10/bbffffffffeffecfebffefffffdf",
  "cffeffffefeffbfbffdffbg32/9fffdg10/2fffff97g23/7ffff8dffffeeg10/9ffdfffffdff7cg147/a7f",
  "fffffff7g17/2fafef3g11/cfefcffff5g11/74f5fbf7g21/bg18/b7g17/efffff7fffffffdg14/7fffffb",
  "ffcfb6ff9faf4g19/9f3fdg13/9fff7g16/eefbfafeg10/ecfffefffffffffdg11/ddffdg19/ddg12/eeff",
  "dg21/dfbfefeffffdfffffddfdffffffdfdfffff9ffcefeff5g25/7g12/7ff5ffffffffdg11/dff7g11/cg",
  "23/cffeff63ff7g33/e67g20/bfeg20/6ffffffff7ffffffffebffefcag23/bg13/bffbffbffbbg10/affe",
  "dffbffffffffdg11/dffbfbfffffaffeefeg28/3f7fffffffff3fffffff7g15/bfefffbfeg17/5g15/7fdf",
  "c9ffeg34/6ffffff7ff9g11/bfceff7efffefff7fffecg10/7fffffffffc9ffeff5ffeg37/dg17/eefeeg1",
  "3/eefeefdfffeffdfdg122/6cg36/3f7f9fff7f393fffffffffaabfef3bff7f1fff7fffffff4fefeffffff",
  "f9fffffffbfffc5ef5g19/ddffdfffffffff7f7fffff7ff57g13/cff7ffefcfffdfefefffdfffdfff7ffff",
  "dffffefff6g433/a9g22/bfff7fffffffff6g21/aaffeg15/efefdg11/89g118/"]

/-- Packed bitset 57 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask57 : Nat := sunMask% [
  "g26/7g445/7g175/5g23/bfff5g10/77f7fff7ffff3ffffffffbfffdg23/7g17/5g159/bg16/bg31/bg32/",
  "dfffdg10/bfffffb7g207/bg27/bfbg37/5f7fbg23/bg72/bffffbfff9fbf5g19/9f3fdg13/9fff7g85/dg",
  "17/dg23/bg17/dg17/dfffffdg38/7g11/dg26/dg23/dffffff7ff7g79/7g23/dg41/bffbg14/bfffdg34/",
  "bg46/bfffffff7g21/bg19/7g15/7fffddg44/7ffbg11/bg40/dbfffff5g40/dg211/3f7fffff7ff93g10/",
  "bg50/5g23/dfffffffff7f7fffff7g17/dg41/7g433/b9g22/bg35/bbg22/dg11/b9g118/"]

/-- Packed bitset 58 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask58 : Nat := sunMask% [
  "g26/7g11/7g47/efeg14/6ffeg325/abffeg20/b3g15/bffffffbg10/abffeg32/bg142/bg14/6ff7g17/b",
  "g11/bg26/bg263/6fffffbg29/bg210/ef7g99/eg28/7g14/bfefeg37/bg21/efffefeg171/7g12/7g68/e",
  "bg36/e6g21/bg22/effffffff7fffffffffbffefeag43/bg45/bfffffffafffeg30/3g11/bg31/eg37/ebg",
  "37/6g21/bffefffefffeg30/bffefffffeg55/eeffeg23/eg165/7g10/b7fffffffffeaffefffffff7g13/",
  "efeg83/eff7ffeg35/eg433/bbg22/bg35/bbg35/bg118/"]

/-- Packed bitset 59 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask59 : Nat := sunMask% [
  "g26/7g11/7g47/efeg14/6ffeg325/ebg23/b7g11/bg10/bg11/bg35/bffffffbg135/bg14/6ff7g17/ag1",
  "1/bg26/bg263/efffffbg29/bg188/7g21/ef3g61/bg77/bfffbfafeg19/bf3g15/bg21/efffefeg15/eg1",
  "68/7g106/e6g44/eg23/eg41/bffbffbg11/ag38/ag46/3g25/efffffeg33/7fffefffeg34/6fffffffffb",
  "g11/bffeff7ffffeg30/bffeg89/eg165/3g11/3g10/affeg21/efeg21/eg35/7g25/efffffeg35/eg433/",
  "bbg22/bg35/bbg154/"]

/-- Packed bitset 60 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask60 : Nat := sunMask% [
  "g38/7ffffffdfffffdg23/dg10/efcg10/dfff6ffcg325/6fffeg33/bg11/7g13/eg37/efbfeg109/dg23/",
  "bg14/6ff7ffffffff3ffffffffafffdfffffff9ffddg11/dg10/9ffefffdg110/bffeg33/eg11/bg19/eff",
  "fffdfffffffffefefffffffdffbg32/9g14/3fffffbg29/bg178/bg29/efef7g33/cf5g44/bg18/eg34/bf",
  "fffffff9fafcg19/9fffdg13/bg21/efffefeg61/dg13/efffdg25/eg15/dg18/effff5g38/7g11/dg56/7",
  "3g37/eg21/bg22/6g17/ebffefcbg23/bg13/bfffffbfffbg14/dg11/dg11/dg10/affeg43/bg31/eg17/d",
  "g15/7fdfd9g37/eg21/bfffff7efffeg29/cbffeff5ffeg37/dg17/eeffeg19/dfffeg127/7dg36/7fff9f",
  "fffff97fffffffffaaffefffffff1g11/4fefefffffffbg13/efdg23/dfffffffff7g25/cfffffeg17/dg1",
  "7/eg433/b9g22/bg35/bbg22/dg11/99g118/"]

/-- Packed bitset 61 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask61 : Nat := sunMask% [
  "g21/ddffff5d5fffffff26fcff3f5f5f775fff360e9fffffff2fafffbe8fdfffbd9f2efc1fffffffbfdd9f",
  "2ffc3g217/0a3g15/5f7g21/0f5fffff5fff666fffaffffffb3fff1a0fffffafff2g18/28ff61efc8g22/d",
  "ffffffff3ffffb9fffffb7ffff52fc8abffe8g12/a9afd8g12/b9fff9efafcag108/1bbg15/33fffff7f7g",
  "11/6cf77f5fff3f1ff62f4cf8affefffffff13fdffaaefefa2afeg10/ddfe6b2eg109/13bfc8g12/9bbfff",
  "ffffddfffffff723dfffffffff3fff8bafca8fffec2ffbffa3b7fc9babf893bfd9ffffff8fffefffffff41",
  "fff0g13/3f7ffd7f5f5fffffffff2fff5f5f7f5f5ff01f0fcffffff21faff8ff8fcaffafag12/89fcffc1f",
  "1f2g108/45e7c4g18/dffddffffffff13fdf45f5f5f1bfff6362fefffffff1afff5f2ff4fbbbg15/9f8cff",
  "121cf5ff3cg13/7ff7g28/7g13/efffffffcfafffcfbbg17/bffcfbaff0fa3cg13/dffddfdff5f5fffffff",
  "fe6cfag13/afc8efffefafaaff4fa2f6afffc82g11/9fffd9ffffffc4e3f2g12/9ffdffdffdfdfffffff66",
  "6ff06fff5f773ff2676faffffff2fe2ff8de8fcacfaff06eff8ffffff8df9f8f4f0f213bg15/9bbdfff7fd",
  "fffffffff33fffa7fffffb3fff23feffffffff23feffffffff9bfeg14/9ffdffffffff77ffd7g19/7f7d5g",
  "12/effff5g17/cfff7ffffffffefeefe6g11/effefdefefce49b3g15/3f7fff7g11/532ff41f7fff1bffff",
  "f3affffffff71b2ff4332ffdbbfff43bg10/9faffc1f2g27/7f7fffffffff333fff3f7fff333ffff31cfff",
  "fffff2f3fffffffffabffff3ffdg11/cff2f1cfddf7fdg18/dffdfdfffffffdfeffd5f5ffffffffefedecc",
  "ffffeffe6ffdf6fffefeeeddffffdg12/cfefeefdfbcg13/1dg22/0cfffffff1ff6ff2efaeffeffffbff0d",
  "ffffaefaef0fffcg13/ddf3df0ff3f0g33/aef0ffffdff31ff2f26eaffffea6fe2ff4f7cfcefeeec2fafe3",
  "fffffffffcffef22e239afe4g13/bbg16/83fef9ffff5f93fff09afeeaaffef39ffff99fff49bbffd0aefe",
  "4ffffff88ffeeffffffc4eg15/d5ffdg14/47fdffffff7f57fffcfefeecfffeee4effff56ffcefeffed7ff",
  "dfffffffddffddcf6fe6dbbbd9g12/13b5dff7f7f7fffffffbbbdf9ffffdf3ffffb3b3ff9bfff933ffff13",
  "b3fdbbbbfb77ffd7g12/d3bddg19/b3bg16/b3ffff7f7f7f337ff2226ebaaffea22f6ffabaafebbbbfbfaa",
  "feafffffffbfffbe22fe2g108/31ffd1g12/bffffff7ffd5g12/6cfff5ffffff65ffcdfaffe9ffffffedff",
  "fda8fff9aaffe9ffffffafffcfe0ffc7acbff1g12/9dffdg14/eag15/efafccaeffeaffffff9f3ff78fafc",
  "89fffd1ffffffeffffag114/"]

/-- Packed bitset 62 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask62 : Nat := sunMask% [
  "g29/7fffffff66ffff7fff5g19/efeg15/6eg16/effdg218/cg41/8g11/eg13/bg11/bfffag18/bfffffff",
  "ccg50/6fcffffffcg12/efafd8g20/afeag133/7g13/eg15/6ffdffbg42/beg219/3g17/bf7fff7fff5fff",
  "ffffff3fff7fff7fffffff7f7fdg18/affbfag18/e3f7f6g132/dfffdg13/45f7fdffffff67e6fefffffff",
  "feg35/e7efffffcg13/7g45/eg13/dg23/dffeffffa3eg37/bg13/efeeffffeg19/7g24/5eff6g12/bffff",
  "fdffffdg12/06fff5g20/efffffffffacffff46eg16/6fff2g38/7g15/effeg20/dg30/7fff7g59/eg18/6",
  "g17/efefeef9f3g15/7f7fff7g11/773ff41f7g11/efffffffffbbeffffffffdbffff63bg18/6g41/3fffb",
  "f7g11/7dffffffffafbfffffffffafffff3g17/3ffdffdf7fdg33/effd5f7ffffffffefefeccffffeg12/e",
  "fefefdg17/cfefeefdffdg37/cg11/6ff6effeffeg13/eefeef4fffeg13/dff7dg110/9bff5g13/bg17/af",
  "fffbffff7ffffff4defeebg23/dbg24/eg35/7ffffffff7g18/efefffffffffefeffeg18/ef6ff6g126/bb",
  "bg16/b7ffff7f7f7ffffff6666ffaafffaabg10/bbbbfbfaag17/bg136/7fff7g12/7efff7ffffff77g22/",
  "bag23/6fff7fcbffdg50/efcdfeffeag14/affag132/"]

/-- Packed bitset 63 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask63 : Nat := sunMask% [
  "g22/dfffffd5fffffff26ffffbfffff7f7g17/efffbeafffffffff2efd1fffffffbffd9f2ffdg218/0a3g1",
  "5/5f7g21/0fffffff7fffffffffbfffffff7fff1f2g28/2aff63ffeg32/bffffbbfffffbg10/bbg34/bbff",
  "fbefbffag133/7g13/6eff7g17/effeffffffff3g11/2efeg11/dfffffeg109/57bff8g12/dfbfffffffdd",
  "fffffff76g21/efffeeg11/cffffffd7fff9ffffffeg16/0g18/dffffdg13/7fff7g19/7fefffffefcg24/",
  "c7f7f6g145/b7fff67fffffbg18/efffff6g24/aeff32fff7ff3g14/7ff7g42/eg34/bffcffaff1fbfdg13",
  "/dfffdg19/bg65/c4e3f2g12/9fffffdffffdfffffffe66ff06fff5f7f3g16/e6fffdeaffffffff06fff8f",
  "fffff8ffff8f4f6f753bg15/9bbg16/37ffff7fffffbg17/7g28/9g11/77ffd7g19/7ffd5g12/effffdg17",
  "/cg18/6g17/efefcefffbg38/dg32/bg23/bffdffbg27/7g11/3f7fffbfffff7f7g17/7g15/3g17/6f7efd",
  "dfffdg31/dfefff5g16/effffeffe6ffff6g27/efefeefdfbeg13/1dg22/0cfffffff3ffffffffeeffeg19",
  "/0fffeg127/3feff4g32/7fefdffff7g12/afffeg12/4ffffffffefe4ffffffafffeefffffff5g17/5ffdg",
  "24/7f5g15/efdfffffffffcfffffff7g10/dfffddefffe7g126/bg19/bffff7g16/aeffeffff6ffffeeg10",
  "/efeg155/ddg12/6cfffdg13/affedfffffffdfffdffffffaafff9ffffffbfffdff0ffcfecbff1g54/eeff",
  "eaffffffff7ff7ffffffdffff1ffffffeffffag114/"]

/-- Packed bitset 64 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask64 : Nat := sunMask% [
  "g29/7fffffff66g12/dg30/ddf6efc5g13/6ffcg218/eg41/9fffffffdfffffffffbffffffbg12/ag22/b8",
  "ffffffeg45/7g14/eg14/bffag18/efbfeg109/dfbg22/7g13/6fffffffff3f1ffffffffaag16/abefffff",
  "eg15/eff2g110/53ffccg12/dbffffffffddfffffff76g11/3g27/dbabf8f3fffbg42/dffffdfffffffff7",
  "fffffff7g30/affbfag18/eff3f2g132/dfffdffffffff3g11/1g18/ag34/babef5ffbg14/7g45/eg13/dg",
  "23/dffaff0fafcg13/dfffdfdg17/bg17/efffefffafffffffffafffc86g23/d5eff6g12/9fffffdffffdf",
  "ffffffe6fff17fff5f77g17/eg10/cffff56eff8g13/6fff25g17/dg59/dg29/77fff7g19/7g39/eg18/6g",
  "17/efefeec9fbg15/7fffff7g13/effd1fffff5g17/3g10/dffffffbg16/e3f2g27/7g12/b7fffbg35/aff",
  "fff3ffdg14/3ffdfddfffdg33/efff5g16/effffeffeg11/eeg20/cfefeefdffeg13/dg23/ddfffffff5ff",
  "ffffffeeffeg13/eefeefcfffeg127/3beff4g13/bg17/a7fffbffff7f97fffffffffaaffeg19/4aefe4g1",
  "9/5eg15/d7ffdg15/7ffffffff7f5g17/7g10/efeffed7ffdg13/ef6fe7g126/b3g17/bbffffffff7g12/a",
  "affeag12/bbbbfbfbefeag168/7g35/afffffefffebg12/efffffacbff5g16/dg15/ag21/aeffeag12/afa",
  "ffadffff9g126/"]

/-- Packed bitset 65 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask65 : Nat := sunMask% [
  "g28/d5fffffffa6ffffbg23/bfafffbebfffffffbfaffdg14/afffbg217/ce7g17/7g21/8g24/b3fffba2f",
  "ffffbfffbg18/2afffdefcg32/bfffff9g17/bfffdg12/e9afd8g20/afeag147/eeg20/bffeffffffffbff",
  "ffffefefffffeg14/ebag111/bbg16/bbfffffffdfffffffff7g21/8fffef2ffffffbbfffbbaffffbbfdg1",
  "9/ebfff0g13/bf7fffffffdg17/7g18/2bfefffffefeaffffag18/ebfffeg108/6fe7eeg36/6g24/baffff",
  "feg28/bafef7ff7eg59/eg13/cg23/dffeff2fafcg19/dffff5ffffffffefefag17/efffefafaaffffa2f6",
  "ffffff3g25/eg21/dffffdg12/0ffff5g18/6fefffffefffffffff0feg20/73bbg16/bg17/b7g27/2bg10/",
  "9bg28/7fffd7g23/5g17/dg17/cfff7g10/eeff6g17/efefce7fb3g17/7g16/7fff5g23/7fb3ffff73ffdf",
  "ffff5fbg15/dff3g45/bg35/bfffffbg17/afffffdf7fdg18/dffffdfffffffdfefffdg25/7ffff6fffefe",
  "feddg17/efefeefdfbdg37/0cg20/effffbffffffffaefaef0fffcg24/dg36/5ffffdg26/7ffffffffd7g2",
  "3/3feff6g34/efbffff7g12/afffef3g10/69fffffffefeg19/eceg35/7ffffffff7g12/cffffefdffffff",
  "6ffeefeffeg18/cf6ff6fbbbdbg13/bb7g38/9bfffd3bfffffbf3fffbbbfb7fffdg13/dbffdg39/7g21/ae",
  "fffeffffffffeefeffffffffag134/7g23/7g12/eefff7g13/bfffbg12/abfffbbbg17/efff7fcbff9g55/",
  "effeaffffffff7ff7ffbff9ffffdg127/"]

/-- Packed bitset 66 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask66 : Nat := sunMask% [
  "ff42ff0f4f5f2ff2104f66564ffe541f421f1f421f0f4a90fffaff6f66fe2fff320f4f30ff623a6f6f360f",
  "42127f575f0f4210ffffffff3f1fff1f1f1fff3f1f3f1f5fff5f9f5f1fff1f1f1f1fbfffff9f3f3fff1f1f",
  "1f9f9fbfff3fbf5f1f1f5f1f1f1f1f1f7f3f3fbf1f1fffffff1f3f1f1ff3111f3313ffffff1f531f1f931f",
  "9f9391fffb993f3f3b3f33331f1f35ff3b337fbf37ff13933f135f1f13119f9313ff028f0f0f8f4ff6ffff",
  "ffff4ffecf1f428f1fff9f0f828fffff8f2f23ef0f1f8f2f0fafff22afffffff0ff78f9f139fdf13ffbf13",
  "9fff464f4f4f4f9ffb9fffffff6ff66f1f420f3f020g10/afa2f222a0f02f80f0f20ff2a2a4f0f04ffffff",
  "ff131f0f0201ffffffff4264ff4f4ffffa40fff242fff6c4ff424ffffacfff42c8fffac8ff626aff4240ff",
  "ff69ff6362ff5b55ff4242ff7f5fff4240ffdbdfff0f00ff2f0ffff200g14/42cfff461ffff280fffbfbff",
  "ff2aff8aa8ffff30fff222ff0a14fff202ff131fff4200ff1313g110/0fff8f8fff8fffff0f2g15/1f1fff",
  "0f0fffffffff2f2fff0f0fff0f0fffff2fff6fafff8fffff1f1fff2f0fffff1fffffaffa2f2fff2ff2f62f",
  "22ff6ff6f73f62ffffffff3f33f3fffefaff33fbffffff6f2ff3fff6f26faaf66f22ff3f33ff3f22f2bfbb",
  "fbffffff4f4f4f0ffa00ff2a024fff6c1f4a0f1f8a0f6f2ba2fffa882f2a2a1f1b110f0f2fff2eaf4f0a04",
  "1f1b131f1f1f0f0a10bf3bb3ffe76eef6f6f6fff6e6ff66e7ff66f7f66ffffffff6f6eeeg26/66ff7f6e6e",
  "6fe76e7ff77fef666fff777fff42000f5f0ffff6442f6242cffecc1f420f1f420fff4290fffa88affaaa0f",
  "42001f5f31ff622feffaf6ffffff5f5f5f2f6222bff337ff13954f4f4f4ff6004f67464fff4c7f662f5f02",
  "0fcf0280fffa886f666e4f020f4f0f20ff22224f0a055f17135f131f4f0f00df9313ff0fff8f8f8f0ff288",
  "ff6646cfffc41f533f1f0a0f0f02cffffa8effffffff0ff00f0fa4ffaaaf4f0a040f12f21f131f0f4200ff",
  "ffffff0f050f4f0fffff058fafaeffff441f4f0fffffffff0fa4ffff8e2fff2e8f5f052f4f24ffffff6fff",
  "44ffffff1f1f1f1f1f179fff1fff42084f4f0f0ff2480f6202ffffff9fca8fffffffff4284fffb992f6faa",
  "0ff2000f4fa0ff62a2ff5b150f420f1f531f0f42009fdb9bff5755df5f5f5fffdd5f7f575ff7557f777f5f",
  "575f5f57fdfffffdffffff5f57577f7f7fff77775fffd5dfdfdfff575fff57d5dff757ff0f1f2f0g15/4ff",
  "f553fef3f1fff3f0f0f93ffff99ffffff0f4ff16fff77ffffff6f0f171f0f9bff1f1f1f0f119f1f33ff131",
  "14f4fcf0ff2001f3ff34ffee49fca8f1f020f0f4280fffa882fa22affffff8f8fb8ff22226f4f440f02021",
  "f135fffffffbfbbbbff13190f2f4f0ff24c0ff20a4ff66c3f622f1f020f0f02fafffaaa2fa22a0f02082f0",
  "f28ff622a4f0a0c0ff20a7f333f1f02089f131bg110/02200f0f0f0ff2000ff2224ff6f41f420f1f220g10",
  "/a882fa22a0f22101fff31g14/42021f13ff1f02109f1313ff82f50f8f1f0ff2148fa2164ff6543ff23f5f",
  "821f0f8294fffa9c2fa23e0f82f4ffffffffa2366f8a960f9256ffffff0f825f9f9f17fffb996fff2f3ff7",
  "132ff2066ff644bffa8ffffa8g16/32e3ff2203fff31fff2226ffa046ff646bffb9f3ff200bffb9bfff6f5",
  "4f4f5f5ff6544f66f64ff6545f465f5f465fcfeefdfffedcff777fffffff4f4ff4fff676ffffff4f47d65f",
  "57dfcfcedcdf57d7ff0effff1f3ffff22fff222ffff66fff422fff02ffff8aafffffafff222fff173fff8f",
  "bfff223fff8aefff022fff1f3fff022fff133fffffff0f0f0f0ff2080f222a4ff66f1f428fff020f8f02c8",
  "fffff82ff22f2ff22a8f8fa8ff22ab4f0a4effffff5f1b1f8f8af89f131bff1b11ff0f8ffffa88ff6f02ff",
  "ffffff4a0fff0ag12/88ffaaaaff2a22ff0f20ff2aa2ff1ff4ff0a02ffffffff2a32ff3b33ffff910fff4f",
  "0fff000fff024fff441fff0f1fffff2fffa2ffffaa3ffffb6fff220fff66ffffaa4fff242ffff21fff1f0f",
  "ff00bfff1f"]

/-- Packed bitset 67 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask67 : Nat := sunMask% [
  "ff42ff0f4f1f0ff2104f66564ff6541f421f1f421f0f4290fffaff6f66fe2fff320f4f30ff62326f6f360f",
  "42125f575f0f4210ffffffff1f1fff1f1f1fff1f1f3f1f5fff5f1f5f1fff1f1f1f1f9fffff9f3f3fff1f1f",
  "1f9f9fbfff3f3f5f1f1f1f1f1f1f1f1f3f3f3f9f1f1fffffff1f1f1f1ff3111f3313ffffff1f531f1f131f",
  "1f1391fffb993f3f3b3f33331f1f31ff33337f3f37ff13131f131f1f13119f1313ff028f0f0f8f4ff6ffff",
  "ffff4ff6cf1f428f1fff9f0f028fffff8f2f23af0f1f8f0f0fafff22afffffff0ff38f1f139f1f13ff9f13",
  "9fff464f4f4f4f9ffb9fffffff6ff66f1f420f1f020g10/af82f222a0f02f00f0f20ff22224f0f04ffffff",
  "ff131f0f0201ffffffff4240ff4f4ffff240fff242fff644ff424ffffacfff42c0fffac8ff626aff4240ff",
  "ff61ff6362ff5b55ff4242ff5f5fff4240ffdbdbff0f00ff0f0ffff200g14/420fff021ffff280fffbfbff",
  "ff2aff8a88ffff30fff222ff0a14fff202ff131fff0200ff1313g110/0fff0f0fff8fffff0f2g15/1f1fff",
  "0f0fffffffff2f2fff0f0fff0f0fffff2fff6f2fff0fffff1f1fff0f0fffff1fffffaffa2f2fff2ff2f22f",
  "22ff6ff6f73f62ffffffff3f33f3fffafaff33fbffffff2f2ff3fff2f26f2af62f22ff3f33ff3f22f2bfbb",
  "fbffffff4f4f4f0ffa00ff2a024fff441f4a0f1f0a0f2f2ba2fffa882f2a2a1f1b110f0f2fff2a2f4f0a04",
  "1f1b131f1b1f0f0a10bf3b33ff676e6f6f6f6fff6e6ff66e7ff66f7f66ffffffff6f66eeg26/66ff7f6e6e",
  "6f676e7ff77f6f666fff777fff42000f5f0ffff6440f6202cffecc1f420f1f420fff4290fffa88affaaa0f",
  "42001f5f31ff622f6ffaf6ffffff5f5f5f2f6222bf7333ff13114f4f4f4ff2004f67464fff447f622f5f02",
  "0f4f0280fffa886f666e4f020f4f0f20ff22224f0a055f13135f131f4f0f00df1313ff0fff8f8f8f0ff200",
  "ff66464fff441f531f1f020f0f028ffffa88ffffffff0ff00f0f20ffaaaf4f0a040f12f21f131f0f0200ff",
  "ffffff0f050f0f0fffff058faf8effff441f4f0fffffffff0f84ffff8c2fff2e0f1f050f0f24ffffff4fff",
  "04ffffff1f1f1f1f1f179fff1fff42000f4f0f0ff2000f6202ffffff9fca8fffffffff4280fffb992f6f2a",
  "0ff2000f4f20ff6222ff5b150f420f1f531f0f42009fdb9bff57555f5f5f5fff555f7f575ff7557f777f5f",
  "575f5f57f5fffffdffffff5f57557f7f77ff77775fff55dfdfdfff575fff5755dff757ff0f1f0f0g15/4ff",
  "f553f6f3f1fff1f0f0f91ffff99ffffff0f0ff16fff77ffffff4f0f151f0f13ff1f1f1f0f119f1f13ff131",
  "14f4f4f0ff2001f3ff34ff6449fca8f1f020f0f0280fffa882f222affffff8f8fb8ff22224f4f440f02021",
  "f131fffffffbfbbbbff13190f0f0f0ff2080ff20a4ff64c3f622f1f020f0f02f8fffaaa2f222a0f02080f0",
  "f28ff222a4f0a0c0ff20a3f333f1f02089f131bg110/02000f0f0f0ff2000ff2024ff6f41f420f1f020g10",
  "/a882f222a0f02101fff31g14/02021f13ff1f02109f1313ff82f50f8f1f0ff2140fa2164ff6543ff23f1f",
  "821f0f8294fffa9c2fa23e0f82f4ffffffffa2364f8a140f9216ffffff0f821f9f9f17fffb992fff0f3ff3",
  "112ff2026ff644bffa8ffffa8g16/32a3ff2003fff31fff2226ffa046ff646bffb9f3ff200bffb9bfff6f5",
  "4f4f5f5ff6544f66f64ff6545f465f5f465fcfcefdfffedcff777fffffff4f4ff4fff676ffffff4f47565f",
  "575fcfcedcdf5757ff02ffff1f3ffff22fff222ffff66fff422fff02ffff8aafffffafff222fff133fff8f",
  "bfff223fff8aafff022fff1f3fff022fff133fffffff0f0f0f0ff2080f220a4ff64f1f420fff020f0f0288",
  "fffff82ff22f2ff22a8f8fa8ff222b4f0a0effffff1f131f8f8af89f131bff1b11ff0f0ffffa88ff2f02ff",
  "ffffff4a0fff0ag12/88ffaaaaff2a22ff0f20ff2a22ff1bf4ff0a02ffffffff2a32ff3b33ffff110fff0f",
  "0fff000fff024fff441fff0f1fffff2fffa2ffffaa3ffffb2fff220fff20ffffaa4fff042ffff21fff1f0f",
  "ff009fff1f"]

/-- Packed bitset 68 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask68 : Nat := sunMask% [
  "g24/effefc9fcfff9fca9g16/efeeffffeeffffefffbbfefefbe8fcb9g21/bf9g15/bfbfffffdg11/9g33/",
  "bfbfffffdfffff9fffbf9g231/dfdg27/dffffffbag15/efabffeffeg26/dfffffcffbffffffffcffeg17/",
  "affffffffcg11/effeg14/dffdg14/dffdffeg14/9ffdg35/cfffffceg18/ag17/bfffdedffffecg15/dg1",
  "13/dg35/dfffdg19/dfffeg17/eg11/efffffffdffffffffeg15/bffefffffbg26/bfbffffffeg10/beffb",
  "feeffbg40/eebbcfffffffdfff9fcfffefeffeffffffffeebbffdffdeg11/cfcf9cffffffff9fbfcf8g36/",
  "effffefffffffffeffefeg34/eeg12/efeg11/dfceg15/eeefffefcffefffffcecfffeefefffffffffeeef",
  "fffecg26/dfdfffeffeg138/dfffddg12/cffeg16/cffceffffeffbbffcfeedcdfbbffffffffdfdbg10/eg",
  "17/effeffffffdfeg11/eg15/effffdg17/effffffffbfffdfbg119/dg21/dfffdfffffffdfffdfdg35/df",
  "ffdfdfdfdfffdfdfffffffdfffdfffafbg19/efffffbfefffbfffffefeg15/efeffdeg15/bfbfbfffffbfb",
  "fbffffbfffffffffbbg19/effefefffffffffabg13/bfebg20/efeffeafaebfffbg18/bfbg23/dbfffff9f",
  "faffcffefeffffffbffefafffffceg11/cffbfdcffbg13/9dg115/ceeeg16/eefffefeffcfffffefcg24/d",
  "g20/dfdfffdfffffcffcffdfdfff9bg35/bg34/bbffff9bffbfdbg10/9bffffdg114/eg16/eeffffffffdf",
  "ffffdfcedfcfeffdg36/cfcfdfffdfdfcfeffedfdfffffceg16/baaffffeffffcfffffdfffffeeg10/eaaf",
  "ffdg11/bbbfff8affffcaafff9fbfffcbg28/eafbffffffbffffffffaafefeeg14/efffefeffffffffbbbe",
  "feeeg13/afebg10/9bbbg16/bbffffffffcg23/eaag12/effbbbbff9fffffcabfffffffffabg116/"]

/-- Packed bitset 69 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask69 : Nat := sunMask% [
  "g29/e9fcfffffcfdg18/efffffefffffeffffbg11/bg347/dg34/bag17/effffffeg44/cg20/affffffffe",
  "g14/eg14/dffdg17/dg17/dffdg35/eg25/eg17/bffffedffffeeg265/bg99/bg13/9feffffffffeg34/9d",
  "g14/eg41/eg65/eg253/dg13/dg19/cffcfffffeffbfffffffddffbg23/eg17/effeffffffdfeg32/dg152",
  "/dg21/dfffdg11/dfdg35/dfffdg19/dfffffffag29/efffbg25/eg19/bfffbg77/eg269/dg26/effcffff",
  "fefcg24/dg38/dfdfffdg216/eg17/eg14/dfffdfdffffdg53/effffffffceg16/bfaffffeffffcg12/eg1",
  "6/dg11/bfbffffafffffbbfffffffffeg48/bbg35/bbg62/cg23/eg14/effbfbbfffffffffag10/eg117/"]

/-- Packed bitset 70 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask70 : Nat := sunMask% [
  "g24/effefc9fcfff9fcadg16/efeeffffeg10/bg11/bg375/dffffffbag15/efefffeg35/dg175/bg29/eg",
  "165/dfffdg23/eg100/bg84/9fefffefeffeffffffffeeg20/cfefbeg12/eg53/effffeg34/eeg12/eg15/",
  "eg22/efdg14/eeg18/edg174/dfffddg12/dg19/cffceffffeffbfffcffffcffbg11/dbg10/eg27/dfeg11",
  "/eg53/bg141/dg11/dg41/dg31/bfbg60/dg20/bg14/bg30/effeg11/eg16/eg54/bg25/dbfffff9ffaffd",
  "g11/bffefafffffceg11/cffbg19/ddg115/eeeeg26/cfffffffcg24/dg32/dffdffffffffbg36/bg40/9b",
  "g17/bg155/effffeg65/eeg16/bg11/cfffffdffffffeg10/eaffffdg11/bfffff8ag16/dbg38/bfffffff",
  "feffefeeg14/efffffefffffffffbfefeg29/bbbbg50/eaag12/effbfbfffdfffffefbfffffffffbbg116/"]

/-- Packed bitset 71 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask71 : Nat := sunMask% [
  "g29/e9fcfff9fcadg16/efefffffefffffffffbg12/9g347/dg34/bag17/effffffeg189/eg18/eg17/bff",
  "fffdfffffeg265/bg28/bg17/bfffffeg46/bbdg11/9fcffffffffeffffffffeffbffdg19/9cg51/effffe",
  "g12/eg36/eeg28/cg22/effffeg12/eg18/eg175/dg17/dg19/cffcfffffeffbffffffffcffbg11/dg39/d",
  "feg185/dg83/dg23/bg83/bg50/eg26/eg26/effeg24/bg26/bfffff9ffbffdg11/bffffbfffffdg15/bfd",
  "g18/dg115/dg29/cfffffefcg24/dg20/dfdg21/dg83/dg159/dfffffdfffdg45/cfdg12/edfffffffceg1",
  "6/bfbffffeffffcg23/eeefffdg11/bbfffffaffffcfafffffffffdg39/bffffffffaaffffeg29/bbbffff",
  "eg27/9bbg18/bg32/eaeg12/effbfbbg10/bg127/"]

/-- Packed bitset 72 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask72 : Nat := sunMask% [
  "g29/e9fffffffff9g18/efffffeg10/bg11/bg345/dfdg27/dffffffbag15/efefffeg29/dfffffcg11/cg",
  "20/affffffffcg14/eg14/dg20/dffeg14/dg38/dg25/ag28/eeg364/eg14/9feffffffffeffffffffeeg2",
  "4/bdffffffffbfbfffeg56/eg35/eg14/eg13/ceg17/efffefeffffffffcecffffefeg16/ecg26/dfdffff",
  "ffeg142/dg33/cffcfffffeffbfffdffffcffbbg10/dg11/eg27/dfeg32/dg17/effffffffbg125/dg21/d",
  "g11/dg41/dg13/dg17/ag29/eg32/dg20/bfffffbfbg53/bg15/eg35/bg18/bfbg24/bfffff9ffaffdg11/",
  "bffefefffffcg12/dg23/dg115/dg24/effffcfffffffcg24/dg40/dfffdg234/eg79/effffffffceg16/b",
  "ffffffeffffcfffffdffffffeg10/eaeg15/bffffffag10/9g180/bbg15/bfbg10/bg128/"]

/-- Packed bitset 73 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask73 : Nat := sunMask% [
  "ffe2ffffdg23/42ffffeafffffffdffffffff7eg10/4fffffe6ffffefffffdg135/3fbfbf5fff551f7717f",
  "fffff7f533f3ff33fdfffdfffffffffbfbfffffff7f5fffffbf37ffff7fffdfd7g12/bfffbfffafefff6g1",
  "9/dfff62eg11/dfffffffffefefffffffffefffff66eg11/efffffffffbbfffffbffff7fffffcfffbfff9g",
  "11/7ffffaff3fbb3g13/2f2affffffff6f6fffff6e6g19/bf9g119/2fffffbf1g21/76cfff77ffffffddg1",
  "0/3g16/73fffaf3dffff2g11/dffff73g111/3fffafffff8fffff1f3g15/3fbfff4f7fffffffffaf3fffff",
  "ffff4f5fffffbfffffbfff9g35/6ffff77fb7ff7ff7ff7f67ffffffff7f7ff7ffffffff3fffffffff6f6ff",
  "ffff6f7ffaff7efag11/ag19/dffffbdg21/bbbg39/bfffffbf9g10/bbffffbffffffffef6f7g10/77f7ff",
  "77fff77ffffffff6f6feg27/77ffffef6fefef6g16/77fffffffcfdfffffffc5ffffffdfffdfdf57dg39/7",
  "7fffffef7g12/efefeg130/bcdfff757dfffdf7f737f7f2a6f4f6fcg19/4fcff5ffeeefffffffcfbffffff",
  "fffcfcbedffffffff7fbfdfdf5fffff0fffffbfffff5f5fcf0g11/efffffffefffafffffff7g15/6g13/df",
  "ff9fffffdg11/5fefffeg16/ecg11/cfffffff6fffefffffff4g21/4fffffffdfffcfdfffdffff7ffdf5ff",
  "f7fffffff7fff5ff7ffffffff7f7ffffffffdg18/7f7ffffff7f7fffff5dfdg11/dffdfff7f7ff3fbfff1g",
  "19/7g11/3fff7ff7g23/7ffffffffdff7ff9g11/9fbfffff77ffffff5f4fdf0ffff5ffffff7fffffdfcaff",
  "3f33ff5f7fd5ffffffafaag16/26a7ffeff59f9f17g20/73ff5f7ffffffffdffffff5ff7ff7f62ffffffff",
  "cfefffffffffafeaffffffff6f6ffdg12/8g11/9ffffddff3g112/2aa74f4f5fffffff9fffbffff7ff5f42",
  "0f3fff6g13/2fbb2fffffff5ffff7g14/cf8fffffff9f9b9fffffffffbfff9f9fbfdfffff9fbf9g15/bbbg",
  "13/bfbbbg21/bbffbf9fffffffff9ffbdf9fff9g115/6fef7fffff77ffffff7fff7ffffeffffeeffffeg30",
  "/67g12/7g17/7ffafffff1g12/7fffff7ffff73ffffa3g16/2bg10/dffffff7ffff8bg16/8bfffffbfffff",
  "fffcfcfdf9ffbdd9fbg12/bfffffeffffefddg18/dfcffdffeeffffcg21/9ffbdfff7ff7g14/7ff7ffffff",
  "fffedg21/eeg10/4fffff6ef7ffdffdffcfdfffffffffeg13/bf8fff5f9fff0fffffff5fff5f7fff0f3fff",
  "ff6fffefffffff7g11/6g15/3feg15/afbfff3f"]

/-- Packed bitset 74 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask74 : Nat := sunMask% [
  "fff3g35/afffffffdfffffffffeg17/6g276/dfff7g23/eg17/66eg11/eg21/7g13/9g11/7g11/3g15/2g1",
  "7/6f6g21/9g149/7ecfff7g19/bg17/3fffeffdffff2g17/7g151/cg23/cfdg114/eg47/bdg22/bg40/bg1",
  "8/bg35/7g14/ef7g37/efefef6g17/7g17/cg15/5fdg39/77g20/efffeg131/cdg10/dfff7f7fff7b7fdf7",
  "g21/effffdfffeefffffffdfbfffffffffdfdbfdffffffff7g13/0g11/7fdfef0g23/bg23/eg13/dffffff",
  "fffdg17/eg16/eeg23/eg29/eg11/efffffdffff7g20/dff7g10/7ffffffffdg20/7ffffff7fffffffddfd",
  "g11/dffdffffffff3fbg23/7g11/3fff7g53/dg48/7ffff7g11/eeg26/dfff7g43/dff7fffffeffffffffc",
  "g11/bffbffffffffeffffdg12/cg11/9ffffddg115/7g24/7ffff5f5fffff7g17/7g27/dg11/dg48/bbg17",
  "/bg22/bffbfdg12/bffdfffdg125/7g16/efffffeffffeg30/6g34/ag24/7ffff7fffffe3g16/2bg17/7ff",
  "ffabg17/bg24/ddg21/eg26/dfdffdffeeffffcg21/dfffffff7g31/dg21/eg11/7fffff7fffffdfffffcg",
  "25/bg11/0g11/dfffff0fbg29/eg33/efffff7f"]

/-- Packed bitset 75 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask75 : Nat := sunMask% [
  "fff6g29/3fffffag182/bfffbfffffff9ffff7fffffffffbbfbffb3fdg33/37g11/7g12/bfffbfffffeg23",
  "/dg47/eg28/bg30/7g11/3g35/6g149/1g22/6cg12/dg28/3g23/dg121/efffff8fffffbg17/3fffff4g41",
  "/9g50/7fffff7g13/7g174/efff7g13/7ff77ffff7ffffffff6g45/6g16/7ffffffffcg225/dg16/37f7ff",
  "b7fdg28/5g12/dg29/dfff5fffff0g11/7fffff0g65/dg19/efffeg16/ecg53/6g11/dg10/7ffdfffff7g1",
  "1/7ff7g19/dg29/7g23/dfff7f7g28/7g11/3ffffff7g23/7g34/77ffffff5fffdg13/7ffffffffeff7ff7",
  "g48/77g24/dg35/dg41/dg17/dff3g115/7ffffdg16/7ffffffdfffff7g30/7g28/dg13/9fffbg73/bg17/",
  "9fff9g115/6fff7fffff7g11/7g10/eg95/7fffff7fffff7g101/bfffffeg31/dg30/9ffbdffffff7g17/7",
  "g10/dg42/7g36/dfff5f9fff0fffffff7fff7fffff0f3g47/eg15/efbfff3f"]

/-- Packed bitset 76 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask76 : Nat := sunMask% [
  "fff3g29/3fffffag182/3fffbg10/75fffffff7ff33f3ffb3fdfffdg29/37ffff7fffffd7g22/eg23/dfff",
  "f6eg11/dg41/eg35/9g11/7g11/3g35/6g149/9g22/6cg11/ddg28/3fffff7dg16/dg121/ag29/3fffff4g",
  "41/bg44/7ff7ff7ff7g11/7ffff7g70/dffffbdg22/bbg47/9g10/bbg13/efff7g10/77f7ff7fffff7ffff",
  "ffff6fffeg35/6fffff7g25/cg17/dfffffdg50/eg14/eg135/ddfff75fffffff7ff37f7ffb7f5fffdg24/",
  "5g12/dg11/dg17/dfff5fffff0fffffbfffff5f5fff0g11/eg35/6g13/dfff9g23/eg16/ecg11/cg41/cg1",
  "1/dfdfffdffff7ffdg17/5ff7g19/dg29/7fffff5g17/dfffff7g28/7g11/3ffffff7g23/7g11/7g16/bff",
  "fff77ffffff5g10/5ffffff7fffffdffeg49/5dfff77g24/5g35/cg41/8g11/9fffffdg118/7dg20/7ffdf",
  "ffdfffff7g47/dfffffffdfffdg13/9fffbg11/9g17/bg43/bg11/dfffdfdfffdg125/7fffffff7fff7fff",
  "fefffffeg36/7g58/7fffff7fffff7g84/ddg15/bfffffeg31/dg30/dfffdffffff7g27/edg42/7fffffdf",
  "fffdg23/bfdfff5fffff0fffffff5fff5f7fff0f3g45/3feg15/efffff7f"]

/-- Packed bitset 77 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask77 : Nat := sunMask% [
  "fffag35/ag17/eg194/bff3ffdg93/dfff7g23/eg11/efffff6feg11/eg35/9g11/7g10/b3g15/6ag16/ef",
  "6g141/bg29/7fcfff7ffffffffdg10/3g17/3fffaf7dg22/7g460/77g13/ef6g35/ef6fefef6g51/5g41/7",
  "g21/efeg132/bcdg10/dfff7f7fff7a6g27/cffdffffefffffffdfbfffffffffcfcfeg23/0g11/7fdfef0g",
  "47/eg13/dg27/eg17/cg23/eg29/6g11/efffffdffff7g20/dff7g19/dg35/ddfdg11/dffdg10/bg23/7g1",
  "1/3fff7g53/dfffffff7g37/bf73g44/bf9f3g43/dff7ffff6fffffffffcfefffffffffbffbg10/effdg12",
  "/dg11/dffffddg260/bbg17/bg22/bffbg17/dfffdg125/7g22/effffeg65/ag29/7fffffeg17/2g23/8g4",
  "3/ddg21/eg28/cffdffefffffcg21/dg25/7g13/dg33/5fffff7fffffdg31/bg11/0fffffffdfffdfffff0",
  "fbg45/7feg15/efffff7f"]

/-- Packed bitset 78 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask78 : Nat := sunMask% [
  "ffe2ff2feg11/e6d75fffd51fe3ff1fe2df2ffaf4ffffff6fe6feafffba0fefffffe2fa6fefbe0fff92g34",
  "4/7fdfffeg15/7fffff9ff6ff3ff79g13/2f26ef8fafff0fafffff2eaf4fafcg13/9fbf9g123/bfbg21/7a",
  "fffffebg18/bffaba9fffff7fffaa3ffebddffffa3fffffffffecfff7ff7g110/2fffafag11/bg15/3f7ff",
  "f1f3fffffffffaf2fff8fafff0f2fffffffff7fafffbg19/7fffffbffaef2g11/a6ff7ff7f73f6ffffffff",
  "f3f3ff7ffffffff37fbffffff6f2ff7fff6f6efaffe6fafffffffffbfbeg28/ae9adffffdbfefff9feb8fe",
  "fabfeffffffafaaebffbfbbbffffffffeafcfaf8e9fbf9bffffff8ffa9afffffffff7eeef6g15/7ff7ff7f",
  "66ffffffff6f7efeg26/66ff7ffeee7g11/effeefff77fffff6c76f7g12/7f7dffffd5f66g10/eefdg16/e",
  "dffffffff6fefeffef7g12/effeeg13/7g13/e7d65ffffd7fe6ffdfea8fefaefeffffff6fe6eecfabaf4fe",
  "ff5ffa2a26fffa75fffdfffffffcfbf88dff7d7ff2fffafag11/e6f6dffffd3f73ff3f7bff0f26g16/aff8",
  "2f2ff4ffaaffcffaf40fbffaffffff9ffbg10/3fff3f7g11/afffffffff9feg11/2fffffffff2fffffcfff",
  "ff2f6g27/9fbfffdfffffffffdf6feg23/eeg10/eeg14/cffffc4feff6g10/df4fffcg10/efcdfffdfff77",
  "ffff7g15/5ff7f57f77ff5f77ffdf7ffdg18/7f7fffff77f75ffff5dg16/ddffff7ff3fbfff3g35/3g41/b",
  "g13/bfffffffff77f56f6g14/75ffff5dfeefffffeef4f66f6ffffffefeefeffffffdg11/6fefe44fefe6g",
  "21/39feg14/79bffffff3ff2fffff28f0ff2feffffff2ffeeafffba82ffffcfff2aecffa8c0fff8affffff",
  "9ffe8adff7dg111/2ea0g15/6b2fffff59feeff1f768g13/2fa7ea8fbff91ffff5g14/ef8affffff9fbef8",
  "ffffffffefff2fefbfffffffffe796g12/7fe39f2ff3f4ffffff7ff3fecfebfcffffffffe3b66febf62fff",
  "f6ffffffdffbdfdfffd7fffbdbg15/7d7ffffd5fffbfffffbdg16/3fffffbfdfffff5fff7f7fffbf7ffffd",
  "7fffffffffbdfffffdg21/eefeffffff5f6fff5f66dfffeg11/77g17/6feffffffcfefdefffffffffededf",
  "7fd7ffeeffff3g11/affffff7fffff2ffffe2ffffag11/22ffffbfffffbfffff22ffffaaffffeg12/ag14/",
  "6f6g11/aefb7fffff3f73ffff76efaf62ffffffff2ffaefaffbebffffffffeaab6fafeg22/7ffff3bb1ff2",
  "fbfffffffffefb2fffffffffag22/aaefffffffff2ff4ff3bf3ffbffcffefa2ffffffffbabfff7g111/"]

/-- Packed bitset 79 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask79 : Nat := sunMask% [
  "g29/d9fefff9feadfbffffdffffffffeeffbfffbbfffffffffbffffefff9fff9g347/dg35/bg15/efefdfa",
  "g13/bfdg170/efffffeg36/bfffffdfffffag129/eg39/dg13/efffdfeg17/eg32/ag24/bg11/bg16/bg23",
  "/eg44/eebbdg11/9fefffffaffeffffffbfeefbffbfbbg12/dfff9eg56/eeg11/eg66/cg27/eeg30/eg63/",
  "effeffffffffeeffffeaafffaefeffffffffeeeeffabag10/bbg55/dffffdbg11/9fbg17/aff8fffffeffb",
  "ffffffffc9fbg23/bg17/efffffffffdfeg11/eg15/dg51/dg28/eg11/eg14/dg45/dg111/bfbg81/bg53/",
  "eefffffeffffeeg10/effeg20/effeffeg24/bdg25/bffefffffacf9ffefeffffffbffeeafffbe8g15/bcd",
  "dfffeg13/dfffdg111/efecg17/effffffffeeffffffcg24/dg22/dg21/eg233/eeffffffffdfffffdfefd",
  "fffeg39/dfefdg13/dg133/effbffffffbffffffffeefffeeffffffffbffaeffffbebfffffffffbbbffeg2",
  "9/bfb9g17/bg32/efeg12/effbffbffbffcffffag127/"]

/-- Packed bitset 80 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask80 : Nat := sunMask% [
  "fff3g29/3fffffag17/eg404/bfffff3fffbg13/2g21/ag19/bg158/eg36/bg11/ag11/cg121/ag29/3fff",
  "ff5g11/eg29/bg28/bg15/7ff7ff7ff3g11/7ffff7g11/bg24/6g45/9g16/bag16/eg18/afffffafffff9g",
  "10/bdbg10/efeg17/7ff7g14/6g41/7g20/7fffff6efeg14/7ffdfffffdg50/eg14/efffeg13/7g17/7fff",
  "ff7g23/7g16/7ffffb7g29/7g21/7ffffffff7ff3ff7ffbff4g28/5fffffffffaf54g11/dg41/dg23/eg41",
  "/dg95/4fffcg12/ddfffdffff7g20/5ff7ff7ff7ff5g10/dg29/7fffff5g17/dfffff7g114/6g17/7fffff",
  "dg11/eg11/effeg25/54fffe7g21/3g17/7g17/affcg11/effeg26/0g11/9fffffdff7g113/ef3g24/9fff",
  "ff1fffeg13/2fffebg28/cfffffff9ffffbg12/2fffbg11/9g13/7fffbf6g11/7g29/3g15/dg10/bfbg16/",
  "dfffffdffffbg23/bg13/5g11/7g15/bdfffffdg31/7ffffffffeg67/7fffeg23/7fffff7g23/eg23/eg50",
  "/7fffff3ff3g20/effaeg17/eg28/7fffffff7g51/eg19/7fffffdg132/"]

/-- Packed bitset 81 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask81 : Nat := sunMask% [
  "g21/7ffffffd7fff3ffffeffffffff5g26/eafbg10/9g347/dg19/7g11/7fffbg15/6fefffbg11/afbfffa",
  "fcg172/eg22/afag10/ebfffffdfffffag129/ag33/3f7fff9fbfffffffffef6fff8fffff2f3g11/afffbg",
  "28/ag24/bg11/bg16/bffffffeffffffffefeffeffeg135/7eeg18/7ff7g14/6g31/eeg35/6cg16/7ffdff",
  "fff5f7g31/efffffffff6ffffffeg50/7fffff7g13/bg17/bfbf7fffffffbbfbg32/ag21/dfffff3g11/0f",
  "2g21/6f7ff4ffaffffffffc0fbg23/bg27/9g13/6fffffffff2fffffcfffff2g45/dg39/eg15/effffcfff",
  "ff6g12/6g21/dffff7g20/5fffff7f77ffdf7fffdg23/7f7fffff77ffffffffdg17/dg49/3g41/bg24/7g2",
  "0/dfffffdffffffffeffef6ffeffffffefeffeg20/effecfefeg22/3g35/aff0g11/6ffeg26/0g17/dff7g",
  "112/eff6g30/5fffeg13/6fefeecfffff7g19/efcg21/eg33/7fffffaffff6ffffff7ffffefffffeffffff",
  "ffeff6ffeffe3g22/7fffbdbg23/7fffbfffffbg17/3fffffffdfffff5fff7fffffbffffffdg17/dg31/5f",
  "7fffdfffffffeg11/77g17/6feffffffdfefdg15/7g131/bfff7fffff3f73ffffffffef6fffffffff2ffae",
  "fffffebffffffffeeffffag24/7ffffbff9g50/efefffffffff3ff6ff7ff7ffbffdffffeg15/7g111/"]

/-- Packed bitset 82 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask82 : Nat := sunMask% [
  "g28/d75fefff5feaffeffffcffffff7ffefeffffff4fffffffeeffffefbecfff9g345/7g37/bg15/6g17/6",
  "feg21/bg149/7efffffeg19/bg16/bffffffdffffag169/dg23/6g46/ag24/bg28/bffffffeffffffffefe",
  "fffffeeg43/bfbbg56/bfbg49/7ff7ffff7fffffffff6f7ffeg26/77ffffffeeg28/e7g15/7f7ffffffff7",
  "g41/6g143/7g21/dfffff7f7fffffffff5f7g21/6ffff4ffaefffffafcdfbfffffffffdffbg10/7g27/dfe",
  "g11/6g21/7g29/dfbg42/eg32/4g17/cg17/dfffdfff77g20/5ff7ff7f7fff5f7g27/7f7fffff77fffffff",
  "fdg25/3fbg39/7g41/bg53/eefffffeffff6ff6ffffffffeefeg20/efffefefeg22/3g26/3ffefffff2ffc",
  "ffffeffffffbffefaffffff6ffffcg12/cg11/9fffffdg115/6ef6g17/7ffffffffeeff7fffeg13/7fefee",
  "ffffff7ffff5g14/efcg12/dg28/bg16/bbg40/bffbg14/bffffffdg139/7fffffffeeffffeg11/7g18/6f",
  "eg32/eeg23/7fffffeffffe6g16/6ag17/6ffffaag17/bg28/bfff7fffff3f7fffff76efff6g12/aeg15/e",
  "eafffefeg27/7ff7g17/7fffffffffeg22/eeefffffffff7ff6ff7ff7ffffffffeg129/"]

/-- Packed bitset 83 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask83 : Nat := sunMask% [
  "g15/b18ffffffcffefe9fffff9ffa9feffffcfffffffffefeeffffeffff7ffffe3fefffbeaffa3ag141/7f",
  "dfff7fbffffffbfffffbff3ffdffffdfffbfffffffbg27/7ffbff7ffffffffdg20/7g11/edfff7g12/eg10",
  "/efffffffcfffffefff66eg10/7efff7fdg15/7f7g11/9g11/7fff5ffffffa2g10/effff6a6fffefffffff",
  "6fff6e6g15/dfdfff5g11/667g11/6ffff7fffff6ffff4f5fffffdfff6fffffffdffffe6fffc74fffffeff",
  "fefefffffffffef6fff7fffff57g10/3ffbg26/dfcg23/3bg20/8ffdfffe6bffffffff4ff9ffff7g244/eg",
  "23/efffffffbg15/eg47/bdbg12/9fff9f9ffbg38/dfffbdffffffffbfbffffbg35/77g13/ef6ffeg32/ef",
  "eeefef6fffffffefefffffff7g16/7fefff7fbffffffff5fdfbf5fffff66fefffaffffffffef77ceff5fff",
  "ff66g16/5fffff6bfag129/39cffffffdfffddff5fbfdf5a1g10/e9fffffffff4ffccffffcffbebfcffffc",
  "ffb3fbdf1f9fcf43f8ffffffff7f7g11/0dg10/7ddfef0g17/bfffffbfff7ffdffff7dffffffefffeeffff",
  "ffff3fbfdfbfffffff5g16/77g17/9g10/7ffffff9fffffbfffff5g10/7g12/3ffff7bg11/dfff77g16/7f",
  "ffdff7fdff7fffdg10/dg14/5fffff7ffffff7ffdffffdffffffff57ffff5ffdffffffff2f3g23/7dg10/3",
  "fff7fffffffbfffffffff5fffefff7fffffffefffffffaffbff1fffbf1ff9ffff7g28/effffffff9f624ff",
  "f77ffffffdfbfaafbffffffdg23/9f37g17/3fbfffffffff7fdffffffdffffdbfffff9ff2ffcffffefffff",
  "fbffbfaeff7fceg11/cfffffeff6fffff7ff9ff7fddg223/bg13/bg22/bbg11/dfffbfbfffdg17/bbbfbff",
  "bffffffffbffbffdfffdg125/7fff77ffeffffeffff7ffffeffefeeg10/7f7g16/6feg18/efeffefffffff",
  "f2g17/7g11/5fffffdg17/afffffdfffffdfffff3fffff8g11/9g31/deg20/cedfcfeefcg17/ecfdffcffe",
  "effcfcffeffffffdfdfffcfcffcdfffffff3bbbfffffffffbbbff7g13/dg17/9fffbbbbffffffff5fffff3",
  "fffffdffffffbbbffffffffbbg12/bg11/0fffffffdfffdf9fff0f9g15/bfffffffefffefcfff7fffffefc",
  "fffffefffffdfffdg11/7f"]

/-- Packed bitset 84 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask84 : Nat := sunMask% [
  "g24/cfffff9fffffffff9g18/eg16/bg11/bg262/edg16/eg10/eg31/efffffdg45/dffffffaag15/efeg3",
  "3/dfdfffdg11/eg29/cg107/dg25/bg28/eeg379/9ffbg42/bdffffffffbfbffffbg50/effffeg35/effff",
  "efffffffefeg47/dffffffffeg44/dffffffffeg138/dfffddffffffdfdb9g25/effffeffffffcffffcfff",
  "bffdfdfdfdfdbg40/eg50/effffffffbfffdfbg141/dg11/dg41/dg13/dg17/afbg61/eg11/eg13/9fffbf",
  "dffbg33/eg11/ag14/bfabg32/bfbg18/bfbg18/dffffdbfffff9ffaffdg11/bffbfeffffffeg11/cg17/9",
  "ffffddg223/bg37/bg40/bbffffbg11/bffffffdg133/effffefffffffffeffeg53/effffeffffffffag29",
  "/dfffffdg17/ag35/9g54/efffffeg20/eg11/eg17/efeg65/bbbg15/bg12/bbg10/bg116/"]

/-- Packed bitset 85 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask85 : Nat := sunMask% [
  "g15/bfdfffffffffeg11/afffffffdfffffffffeg17/eg161/7g14/bff3ffdffffdg87/edfff7g23/eg17/",
  "6feg11/eg21/7g13/9g11/7g27/6ag16/ee6g171/dfcg23/3g21/8ffdffff6g17/7g460/77g13/ef6g37/e",
  "fefef6g17/7g39/7g29/5fffff77g16/7fffff7g132/b9dffffffdfffdfff7fbfff7a3g25/cffffdfffebf",
  "ffffffffbfffff3fbfef47fdffffffff7g13/0g11/7fdfef0g47/efffffffff7fbg11/dg17/7g17/9g23/b",
  "g16/7g12/3ffff7bg11/dffff7g16/7fffdff7g19/dg27/7fffffffdfffffffff7ffff5ffdffffffff7fbg",
  "23/7g11/3fff7g47/3fffff5fffffff7g28/effffffffbff36fff7g45/bf37g38/dg17/dg11/bffbffffff",
  "ffeg34/ddg223/bg37/bg15/bfbg21/bbffbg17/dfffdg133/efffffffff7ffffeffffeg30/6g34/ag53/a",
  "g23/8g11/bg31/dg22/eg26/dfdffdffeeffffcg29/7g31/dg33/5fffff7fffffdg31/bg11/0fffffffdff",
  "fffffff0fbg29/eg17/eg21/7f"]

/-- Packed bitset 86 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask86 : Nat := sunMask% [
  "g24/cfffff9fffff9fffdg35/7fffffffbfff7bg261/edfff7g23/eg17/66eg11/eg21/7g25/7g10/a2g15",
  "/6f6g15/eeeg21/5g119/3ffbg52/3bg20/effdfffe6bg16/7g276/bg84/9ffbg42/bg16/bg35/7g14/ef7",
  "g37/efefef6g17/7g33/5fffff5g35/66g22/6g141/dfffdfff7ffffffbbg25/effffffffebfffffffffb3",
  "fbffffffdf53f9ffffffff7g27/dfeg63/dfbg84/7g30/dffff7g20/dff7ffffffffdg31/7ffffff7g22/7",
  "g11/3fbg23/7g11/3fff7g21/eg19/bffbffffffbf5ffbg33/eg11/2ffff7fffffffffbfaag53/3g20/dff",
  "fffbfffff9ff2ffdg11/bffbfbffffffeg20/7ffffffff9ff7fddg223/bg36/bbg17/bg21/bbffbffbffff",
  "ffffbffbffffffdg148/effffeg11/7f7g16/6g34/ag29/7fffffdg17/ag23/8g66/eg34/eeffffeg29/7g",
  "65/7fffff7fffffdg135/"]

/-- Packed bitset 87 in the quad geo3r09pos x certificate. -/
noncomputable def certificateQuadGeo3R09PosXMask87 : Nat := sunMask% [
  "g16/59g58/7g11/7g250/7g11/edfff7g23/eg13/efff66eg11/efff7g17/7f7g11/9g15/5g23/6f6g11/6",
  "fffeeeg15/dfdg15/677g11/6g10/7ffff4g11/6g13/6g11/efffefeg11/6g51/dfcg23/3g21/afffffff6",
  "g17/7g460/77g15/7g43/6fffffffffefffffff7g16/7g22/7fffff7g29/77g16/5g138/bbfffffffdfffd",
  "fff5fbffffabg25/cffffdfffebg12/bdf1f9fef4bfdffffffff7f7g11/0dg10/7fffef0g35/7dg10/efff",
  "ffffff7fbg11/dg16/77g17/dg40/7g12/7ffff7g17/7g20/dff7g47/7g16/5fffff5g11/7f3g35/3fff7g",
  "25/7g21/1fffbf5g36/eg10/627g49/bf37g17/bfbg18/dg11/bffaffdg11/bffbffffffffeg29/bffffdd",
  "g223/bg37/bg17/bg21/bbffbg11/bffbffdfffdg133/efffffffff7ffffeffeg32/6g20/eg13/2g53/ag2",
  "3/ag11/9g31/dg22/eg26/dfdffdffffffffeg11/dg49/dg33/5fffff7g37/bg11/0g17/0fbg29/cfff7ff",
  "fffeg13/dfffdg11/7f"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo3



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo3R09PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo3R09PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo3R09PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo3R09PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo3R09PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo3R09PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo3R09PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo3R09PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo3R09PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo3R09PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo3R09PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo3R09PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo3R09PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo3R09PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo3R09PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo3R09PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo3R09PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo3R09PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo3R09PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo3R09PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo3R09PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo3R09PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo3R09PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo3R09PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo3R09PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo3R09PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo3R09PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo3R09PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo3R09PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo3R09PosXMask29
private noncomputable def m29 : Nat := certificateQuadGeo3R09PosXMask30
private noncomputable def m30 : Nat := certificateQuadGeo3R09PosXMask31
private noncomputable def m31 : Nat := certificateQuadGeo3R09PosXMask32
private noncomputable def m32 : Nat := certificateQuadGeo3R09PosXMask33
private noncomputable def m33 : Nat := certificateQuadGeo3R09PosXMask34
private noncomputable def m34 : Nat := certificateQuadGeo3R09PosXMask35
private noncomputable def m35 : Nat := certificateQuadGeo3R09PosXMask36
private noncomputable def m36 : Nat := certificateQuadGeo3R09PosXMask37
private noncomputable def m37 : Nat := certificateQuadGeo3R09PosXMask38
private noncomputable def m38 : Nat := certificateQuadGeo3R09PosXMask39
private noncomputable def m39 : Nat := certificateQuadGeo3R09PosXMask40
private noncomputable def m40 : Nat := certificateQuadGeo3R09PosXMask41
private noncomputable def m41 : Nat := certificateQuadGeo3R09PosXMask42
private noncomputable def m42 : Nat := certificateQuadGeo3R09PosXMask43
private noncomputable def m43 : Nat := certificateQuadGeo3R09PosXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo3R09PosXMask45
private noncomputable def m44 : Nat := certificateQuadGeo3R09PosXMask46
private noncomputable def m45 : Nat := certificateQuadGeo3R09PosXMask47
private noncomputable def m46 : Nat := certificateQuadGeo3R09PosXMask48
private noncomputable def m47 : Nat := certificateQuadGeo3R09PosXMask49
private noncomputable def m48 : Nat := certificateQuadGeo3R09PosXMask50
private noncomputable def m49 : Nat := certificateQuadGeo3R09PosXMask51
private noncomputable def m50 : Nat := certificateQuadGeo3R09PosXMask52
private noncomputable def m51 : Nat := certificateQuadGeo3R09PosXMask53
private noncomputable def m52 : Nat := certificateQuadGeo3R09PosXMask54
private noncomputable def m53 : Nat := certificateQuadGeo3R09PosXMask55
private noncomputable def m54 : Nat := certificateQuadGeo3R09PosXMask56
private noncomputable def m55 : Nat := certificateQuadGeo3R09PosXMask57
private noncomputable def m56 : Nat := certificateQuadGeo3R09PosXMask58
private noncomputable def m57 : Nat := certificateQuadGeo3R09PosXMask59
private noncomputable def m58 : Nat := certificateQuadGeo3R09PosXMask60
private noncomputable def m59 : Nat := certificateQuadGeo3R09PosXMask61
private noncomputable def m60 : Nat := certificateQuadGeo3R09PosXMask62
private noncomputable def m61 : Nat := certificateQuadGeo3R09PosXMask63
private noncomputable def m62 : Nat := certificateQuadGeo3R09PosXMask64
private noncomputable def m63 : Nat := certificateQuadGeo3R09PosXMask65
private noncomputable def m64 : Nat := certificateQuadGeo3R09PosXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo3R09PosXMask67
private noncomputable def m65 : Nat := certificateQuadGeo3R09PosXMask68
private noncomputable def m66 : Nat := certificateQuadGeo3R09PosXMask69
private noncomputable def m67 : Nat := certificateQuadGeo3R09PosXMask70
private noncomputable def m68 : Nat := certificateQuadGeo3R09PosXMask71
private noncomputable def m69 : Nat := certificateQuadGeo3R09PosXMask72
private noncomputable def m70 : Nat := certificateQuadGeo3R09PosXMask73
private noncomputable def m71 : Nat := certificateQuadGeo3R09PosXMask74
private noncomputable def m72 : Nat := certificateQuadGeo3R09PosXMask75
private noncomputable def m73 : Nat := certificateQuadGeo3R09PosXMask76
private noncomputable def m74 : Nat := certificateQuadGeo3R09PosXMask77
private noncomputable def m75 : Nat := certificateQuadGeo3R09PosXMask78
private noncomputable def m76 : Nat := certificateQuadGeo3R09PosXMask79
private noncomputable def m77 : Nat := certificateQuadGeo3R09PosXMask80
private noncomputable def m78 : Nat := certificateQuadGeo3R09PosXMask81
private noncomputable def m79 : Nat := certificateQuadGeo3R09PosXMask82
private noncomputable def m80 : Nat := certificateQuadGeo3R09PosXMask83
private noncomputable def m81 : Nat := certificateQuadGeo3R09PosXMask84
private noncomputable def m82 : Nat := certificateQuadGeo3R09PosXMask85
private noncomputable def m83 : Nat := certificateQuadGeo3R09PosXMask86
private noncomputable def m84 : Nat := certificateQuadGeo3R09PosXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [74552, 25306, 20109, 39159, 20193, 51563, 69953, 84762, 136957, 115810, 142, 25764, 38709,
    51614, 230854, 92304, 118671, 118951, 76704, 31673, 70009, 115826, 20559, 31740, 8390, 20525,
    27382, 20708, 28471, 8553, 59168, 145150, 51937, 147, 70119, 95177, 20956, 203158, 20641,
    74592, 183642, 49801, 20772, 150923, 145268, 231909, 115949, 231925, 28532, 20862, 240058,
    217116, 144407, 130379, 624, 52788, 36569, 75074, 198541, 643, 39330, 39447, 145198, 168070,
    9108, 120419, 224143, 50025, 145520, 35892, 32794, 48569, 144161, 207300, 59622, 52350, 59552,
    123747, 21281, 151074, 70913, 165704, 52906, 26331, 9166, 9714, 230406, 84891, 59916, 39625,
    75954, 203234, 70887, 52479, 85456, 32812, 60419, 21118, 25639, 35647, 50905, 213646, 70806,
    196334, 26380, 27473, 118266, 154637, 168754, 221588, 131003, 70633, 166086, 8934, 95960,
    28693, 31934, 9579, 948, 1098, 9874, 166049, 36207, 20941, 52692, 79936, 206365, 175186,
    39761, 232075, 102412, 168042, 766, 82987, 165683, 70494, 30028, 28969, 47340, 52938, 33209,
    1429, 163220, 224237, 274197, 10086, 147425, 34006, 241897, 54364, 280456, 313911, 72640,
    208011, 74889, 60774, 141450, 60816, 223609, 72533, 144091, 151412, 194156, 168934, 204462,
    85656, 80857, 85747, 22321, 33697, 180653, 206722, 83067, 61976, 206638, 208155, 245544,
    144497, 259572, 232038, 208168, 231339, 116180, 23216, 116498, 61138, 146304, 116239, 151360,
    283531, 141470, 216283, 92749, 10881, 110445, 21798, 53255, 53300, 79875, 71123, 30087, 48635,
    51355, 146864, 22399, 11207, 232054, 271506, 33723, 34051, 22438, 23160, 199227, 172314,
    224349, 86853, 33555, 175305, 104658, 169307, 171905, 152219, 48022, 22493, 191252, 218122,
    124891, 232234, 54841, 2750, 229439, 136263, 62521, 50879, 232175, 129734, 146432, 232323,
    231353, 37780, 117450, 3088, 185825, 207186, 2083, 138299, 129883, 246089, 54466, 278119,
    110777, 30149, 53593, 29051, 29608, 232133, 11304, 123979, 274118, 62062, 54703, 213579,
    84994, 97053, 80670, 104744, 118762, 53754, 158553, 223693, 34194, 33831, 47493, 23500, 2791,
    232463, 131912, 103002, 188367, 217197, 224832, 4195, 77668, 120567, 96630, 184097, 232499,
    154117, 143087, 145861, 37706, 232297, 112550, 184609, 54099, 306283, 21634, 22094, 190634,
    63672, 147418, 112026, 152715, 259488, 110450, 116850, 128410, 197062, 212139, 124653, 30328,
    112240, 86899, 168486, 232147, 184018, 230710, 72115, 63812, 147053, 93708, 117241, 30503,
    111066, 87034, 4049, 224784, 112358, 199099, 22673, 119249, 152336, 108865, 117301, 62567,
    63396, 4242, 152375, 232490, 117334, 105282, 185940, 4276, 152428, 39032, 5055, 118791,
    111194, 146461, 11501, 12621, 111871, 12654, 147227, 199709, 40343, 46454, 33020, 151738,
    86723, 72302, 155345, 175825, 41820, 107750, 3059, 41604, 218268, 116738, 30664, 206717,
    71781, 206399, 128290, 146905, 11271, 110970, 13063, 97003, 230930, 306454, 232220, 105041,
    231296, 3669, 62204, 163665, 54980, 12191, 194256, 30384, 111594, 146402, 63448, 152411,
    136846, 180977, 229449, 12478, 46400, 97513, 235601, 75583, 5154, 188413, 64128, 30730, 81254,
    230302, 101097, 137368, 164090, 225198, 232633, 105544, 214651, 237919, 237926, 266778,
    141783, 64354, 184149, 185229, 232671, 168209, 274324, 281690, 318141, 81304, 14510, 254229,
    208934, 232723, 5353, 238032, 232736, 191620, 64824, 232773, 165571, 105939, 232815, 232840,
    254298, 258905, 274469, 5460, 278276, 5480, 98407]
private theorem eq1c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [284347, 222483, 232944, 325415, 109226, 232975, 280718, 5729, 159601, 281816, 87839, 176424,
    297977, 106272, 65562, 309503, 132778, 233020, 98653, 325425, 233049, 233068, 233097, 287718,
    49688, 170024, 106414, 274077, 139600, 65867, 254562, 240683, 233219, 106517, 42659, 170136,
    133141, 233273, 284760, 42672, 88254, 160211, 172942, 229715, 112819, 166980, 298439, 133222,
    233322, 233343, 180668, 122719, 265216, 281877, 220246, 286510, 267131, 112961, 133321,
    172974, 117518, 113062, 220358, 261266, 320503, 242886, 280293, 327394, 283761, 78522, 319876,
    233532, 319524, 136388, 239988, 6688, 212677, 300831, 264375, 250587, 258129, 192346, 187122,
    274107, 142982, 321254, 180837, 279201, 280107, 226316, 155679, 325470, 233631, 245276,
    155721, 282005, 282031, 191085, 282069, 165588, 250891, 277452, 267287, 293403, 278534,
    240767, 233747, 241482, 226535, 181631, 283820, 188656, 226608, 170740, 95555, 161145, 281525,
    73794, 255070, 282080, 113957, 283458, 308910, 233859, 324690, 129237, 67868, 136036, 140759,
    289540, 257255, 134301, 155847, 57632, 28206, 234003, 36061, 275987, 234041, 7653, 288733,
    17087, 34792, 189586, 308328, 273080, 220948, 149499, 17363, 312001, 256216, 198378, 46695,
    234159, 179874, 309328, 46708, 114820, 280178, 38326, 7949, 141038, 129272, 165012, 301454,
    44878, 262674, 238973, 184128, 58256, 90507, 46835, 282378, 45054, 99482, 227491, 90764,
    282390, 275561, 197194, 234521, 115313, 234533, 316344, 244715, 106998, 99638, 99670, 108463,
    49350, 234607, 162719, 227841, 69484, 234678, 210881, 234694, 222587, 25127, 295572, 282495,
    171649, 19665, 253198, 157445, 74422, 228015, 69628, 267963, 285191, 171740, 234790, 150627,
    163066, 234803, 234821, 234844, 79131, 81870]
private theorem eq1c450 : m1c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [36308, 3, 35, 69919, 84736, 58939, 47085, 28292, 123713, 25333, 8163, 31656, 73, 69932, 154027,
    116, 8183, 51623, 25358, 49, 75868, 236047, 192629, 141188, 109777, 48032, 28436, 138154,
    58974, 27288, 288617, 85179, 218, 492, 20671, 130985, 76747, 51838, 8863, 59012, 8841, 36632,
    52134, 52315, 20388, 52597, 92441, 218543, 236934, 36348, 231896, 51925, 79237, 740, 52673,
    92392, 151093, 1393, 102897, 59752, 151188, 211202, 52327, 70603, 60265, 138202, 237055,
    186001, 261504, 21122, 28730, 52844, 48464, 27700, 47355, 33980, 151212, 236058, 151995,
    29210, 10393, 224732, 257573, 117222, 41430, 442, 470, 60105, 110060, 52710, 224116, 46206,
    145551, 47435, 38811, 1561, 222635, 9990, 21753, 110877, 197002, 236573, 71348, 1831, 34093,
    138422, 204772, 34128, 169573, 87229, 55095, 111567, 40683, 166579, 55305, 194427, 63347,
    236167, 22849, 12814, 179210, 105449, 41825, 46517, 289265, 235325, 271253, 113211, 249015,
    265141]
private theorem eq2 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [16, 59108, 150850, 109871, 20274, 277657, 82869, 95819, 79841, 145686, 33352, 119860, 28427,
    82267, 25808, 151176, 71672, 204608, 168390, 74776, 249197, 232248, 138696, 280447, 318593,
    215634, 220985]
private theorem eq3 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 30 m3 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 20174, 165446, 59108, 94164, 150850, 109871, 71673, 204608, 229244, 259544, 85809, 119860,
    152458, 245009, 28088, 215634, 313096]
private theorem eq4 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 30 m4 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [16, 20811, 20274, 150850, 95819, 82869, 33352, 212484, 59227, 32682, 151176, 71673, 204608,
    110103, 118980, 259544, 52946, 74776, 232248, 138696, 87145, 318593, 28088]
private theorem eq5 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 30 m5 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [38690, 25424, 59108, 59102, 109871, 163233, 277657, 94164, 145686, 110145, 165446, 213929,
    245629, 33185, 145648, 168390, 72000, 124306, 280447, 152458, 87145, 245009, 317422]
private theorem eq6 : m2 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 30 m6 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [3, 43, 217010, 69919, 38690, 58939, 47085, 20174, 49823, 69932, 141161, 8183, 27271, 213931,
    25333, 109777, 25388, 165446, 175, 51447, 70147, 8431, 91172, 492, 39462, 231896, 198550,
    47140, 442, 50740, 52134, 8685, 33217, 115979, 116342, 49568, 27288, 198638, 1678, 69989,
    155080, 28730, 59702, 27700, 38811, 144444, 207976, 224071, 71673, 35942, 21155, 218648,
    110202, 189867, 32682, 52014, 82925, 29428, 145549, 45966, 181880, 229244, 9990, 33777, 21369,
    52710, 224118, 143747, 33980, 272326, 26138, 198079, 190711, 82490, 252209, 224732, 61043,
    235012, 32333, 71187, 60105, 100423, 138471, 72518, 172154, 77864, 173815, 151153, 268536,
    76218, 60986, 3318, 197002, 77500, 71421, 154693, 186001, 80886, 219655, 184863, 314203,
    208510, 234991, 122116, 111567, 2816, 34324, 244783, 52625, 59635, 60525, 85681, 86135, 77882,
    2025, 256619, 203538, 85809, 31841, 212600, 138422, 23404, 110997, 71541, 296907, 229377,
    93646, 158055, 2581, 3722, 32071, 33845, 124360, 189811, 105168, 62377, 33898, 211277, 55338,
    77612, 256051, 4166, 151620, 242186, 108986, 242073, 205930, 77703, 4349, 131734, 121785,
    116689, 13678, 235097, 23689, 41829, 83908, 41156, 35769, 312443, 300488, 261783, 290801,
    105744, 236846, 225338, 238026, 298014, 327189, 137457, 194569, 84086, 235158, 98252, 235193,
    238111, 282616, 98344, 257077, 42187, 42301, 236703, 237419, 282917, 272539, 235325, 229711,
    139809, 233354, 272689, 245009, 88567, 67236, 88927, 7148, 314939, 122862, 7234, 164867,
    306101, 89610, 119462, 138099, 68093, 313096, 240384]
private theorem eq7 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [36308, 84736, 73, 51623, 95475, 59102, 59108, 154027, 8527, 245629, 109871, 28436, 59012,
    75868, 94164, 49, 92441, 218, 141188, 59227, 20811, 36632, 740, 222635, 36348, 85179, 151049,
    192771, 60265, 230419, 237055, 84952, 71348, 20671, 150850, 1407, 84875, 47355, 259544,
    110877, 29225, 266612, 34093, 23354, 37367, 12013, 34119, 169573, 116552, 97296, 246116,
    236167, 121828, 14018, 37771, 289265, 194852, 310814, 283855, 182969, 179813, 303354]
private theorem eq8 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 30 m8 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [8119, 84736, 106, 35149, 184930, 81915, 76943, 31698, 59227, 245629, 224063, 228207, 109871,
    51871, 94164, 85127, 70682, 151049, 95720, 224207, 8231, 39379, 52844, 180617, 280414, 100650,
    74618, 20586, 20811, 107463, 47172, 1561, 123801, 263726, 131153, 3309, 84950, 53473, 189320,
    34093, 246116, 2999, 116003, 9947, 21671, 145459, 39689, 192771, 22209, 145715, 21585, 259544,
    29225, 23046, 48789, 188318, 230885, 63107, 11979, 12013, 29329, 137320, 213371, 169617,
    55958, 141578, 53997, 302785, 12416, 50259, 121828, 54126, 318829, 87468, 105828, 325309,
    242435, 5281, 327946, 266824, 303860, 14810, 14904, 94821, 75677, 238313, 198308, 327374,
    284687, 182765, 259007, 24576, 294232, 195878, 286955]
private theorem eq9 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 30 m9 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [8119, 84736, 106, 73, 35149, 31656, 116, 76739, 123713, 28436, 95475, 212484, 59227, 189806,
    49, 59108, 130985, 1407, 70682, 51871, 75868, 36632, 39379, 150850, 92441, 26044, 47355,
    280414, 34093, 36348, 20893, 123801, 60396, 224207, 3309, 199454, 37771, 51156, 116003, 20811,
    52588, 21122, 91338, 1561, 157600, 222639, 145938, 168146, 197015, 218680, 96223, 124197,
    165717, 91218, 131286, 259544, 151434, 71348, 131567, 266612, 72696, 117050, 128358, 224758,
    280482, 246116, 12416, 121828, 87145, 87468, 158947, 235980, 306808, 14810, 289265, 28088,
    283008, 317739, 315568]
private theorem eq10 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 30 m10 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [192617, 73, 25424, 106, 118940, 92332, 28436, 59102, 70326, 49, 59108, 228207, 109871, 8527,
    245629, 224063, 85127, 94164, 36632, 198580, 75868, 31698, 197444, 92441, 59012, 141188, 740,
    212081, 52844, 84875, 235702, 53473, 74618, 36348, 151049, 1407, 157600, 110145, 192771,
    22223, 263726, 131153, 100650, 230419, 84952, 189320, 2614, 302785, 20671, 47172, 21671,
    70907, 91301, 39689, 29225, 61057, 71348, 266612, 168980, 230885, 63107, 12013, 29329, 97232,
    53997, 131690, 236167, 37620, 50127, 197117, 169179, 237888, 41952, 232709, 291697, 273528,
    327946, 264032, 264052, 238134, 148098, 194852, 238313, 250898, 43957, 310814, 283855, 140719,
    179813, 155897, 44729, 294232, 215706, 195878]
private theorem eq11 : m7 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 30 m11 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [36308, 3, 69919, 84736, 69932, 73, 20174, 123713, 31656, 49, 116, 51572, 154027, 236047, 75868,
    109813, 95475, 25358, 58974, 51623, 8491, 76747, 36348, 212484, 36632, 52134, 8427, 492,
    224071, 25388, 92976, 207901, 28436, 20811, 59012, 130985, 74683, 36546, 115979, 59353,
    288617, 122014, 135322, 218, 198001, 27288, 82869, 85179, 92441, 136584, 20388, 171820, 60396,
    218535, 59227, 118184, 48032, 150850, 21050, 33323, 231896, 9030, 21122, 33980, 229244, 39697,
    74776, 442, 32682, 59817, 1407, 33234, 76122, 35942, 47355, 21401, 237055, 154693, 186001,
    35149, 28730, 31793, 71673, 102665, 48464, 1304, 27700, 204608, 151212, 211202, 110103,
    259544, 3309, 265536, 50059, 71348, 282840, 34093, 154185, 100719, 13746, 52014, 71187,
    247960, 9224, 59635, 237028, 1561, 222639, 9990, 235722, 76218, 151995, 77464, 110877, 85809,
    224732, 266612, 146112, 163369, 143627, 94229, 12013, 208494, 169573, 237098, 71541, 234969,
    277945, 296907, 117050, 87229, 100933, 78074, 80705, 55093, 111567, 166579, 131934, 87297,
    261611, 236167, 111710, 172576, 143096, 219511, 47682, 128394, 62757, 166134, 97567, 168887,
    104886, 34372, 207739, 163760, 51065, 14018, 87145, 37771, 41829, 23710, 32579, 55686, 289265,
    235315, 197266, 281870, 235414, 287859, 28088, 88927, 7148, 278553, 138099, 235871, 84575,
    315576, 74042, 114575, 243369]
private theorem eq12 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [16, 35, 28292, 47085, 25333, 58939, 51838, 35171, 35541, 142179, 589, 52597, 109777, 95819,
    740, 8863, 52315, 178981, 102897, 52710, 46206, 59752, 138202, 52946, 3318, 33352, 53443,
    172282, 30112, 261504, 40687, 81014, 104819, 22857, 239940, 46517, 236540]
private theorem eq13 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 30 m13 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [47085, 25333, 58939, 27271, 102643, 49823, 36460, 35541, 109777, 142179, 589, 145681, 197002,
    213931, 84875, 1678, 144444, 2071, 254046, 30112, 116003, 9044, 8863, 29428, 110060, 38811,
    71705, 224207, 136328, 72696, 199550, 163447, 208510, 104819, 158694, 22857, 309918, 139809,
    272689, 229820, 233518, 280860, 126344, 313096, 262597]
private theorem eq14 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 30 m14 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [28292, 35171, 58939, 102643, 58958, 144324, 49823, 32693, 47959, 36460, 1678, 35541, 47602,
    20247, 103086, 172282, 95819, 116003, 740, 142179, 589, 27653, 237494, 77203, 254046, 30116,
    236138, 91129, 70785, 71705, 224207, 52946, 156898, 33352, 169545, 72696, 163447, 72047,
    163944, 104819, 97539, 22857, 239940, 272689, 236540, 126344, 113903, 313096, 262597]
private theorem eq15 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 30 m15 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [43, 28292, 47085, 25333, 59108, 58939, 8183, 213931, 589, 138202, 10393, 109777, 740, 8863,
    52844, 1678, 70603, 3318, 197002, 20671, 46206, 59752, 230419, 136328, 219655, 40683, 81014,
    46517, 272689, 245009, 229820, 310814, 89610, 313096]
private theorem eq16 : m12 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 30 m16 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 43, 217010, 69919, 38690, 58939, 47085, 25424, 20174, 69932, 73, 49, 47097, 8183, 92332,
    58974, 109777, 213929, 25333, 116, 25390, 165446, 224063, 59108, 8527, 51447, 36632, 218,
    8431, 59102, 231896, 141188, 470, 70326, 20606, 109871, 351, 198550, 245629, 82811, 222351,
    76867, 76747, 69989, 27288, 198580, 184442, 8685, 47178, 28730, 168386, 36348, 20671, 115958,
    38811, 70981, 59012, 94164, 115979, 8841, 21671, 1678, 181880, 192771, 110202, 92441, 740,
    155084, 224116, 71673, 212081, 52844, 100423, 305206, 168980, 33185, 151049, 52710, 93407,
    59702, 143747, 145686, 110145, 108813, 235702, 131286, 252209, 235008, 186001, 21208, 52673,
    198711, 21371, 1071, 84875, 52625, 151212, 145648, 70603, 9990, 1910, 138471, 1725, 83132,
    72518, 204971, 230419, 3316, 197002, 146098, 61043, 37367, 116544, 78046, 2614, 182169, 97232,
    122116, 62329, 152458, 139020, 276795, 95401, 110362, 1393, 46206, 151188, 272326, 219314,
    248658, 77864, 1734, 86133, 77882, 100650, 76218, 256623, 29225, 151509, 31841, 72000, 212604,
    63107, 71513, 204772, 12013, 34119, 169575, 180994, 71541, 124306, 2581, 3722, 234991, 53869,
    143150, 124364, 163926, 232442, 102444, 211277, 54052, 63881, 151620, 72834, 108986, 236167,
    77703, 96656, 4349, 244779, 72325, 54132, 146642, 239535, 232618, 125078, 125097, 93892,
    237135, 182423, 236457, 235158, 322455, 273528, 235193, 309421, 148098, 236703, 272539,
    235325, 194852, 238313, 256774, 319905, 310814, 283855, 16541, 140719, 252309, 235925, 7234,
    307623, 313355, 179813, 313096, 130739, 294232, 215706]
private theorem eq17 : m1 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [36308, 74566, 8163, 154027, 28292, 35869, 51925, 28436, 236047, 85179, 277657, 135788, 218543,
    48032, 151093, 236058, 243885, 84952, 155220, 102897, 211202, 110877, 71348, 179293, 280447,
    71644, 41825, 250898, 278668, 44112, 210055]
private theorem eq18 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 30 m18 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [74566, 192617, 118940, 28436, 35538, 492, 85127, 27271, 51925, 91172, 207976, 35869, 25942,
    77379, 84952, 61057, 32682, 29428, 145549, 218648, 243885, 173815, 120053, 91301, 39689,
    33980, 31966, 124206, 131153, 224533, 155220, 13115, 80894, 29329, 208510, 111567, 23689,
    41829, 141731, 237888, 35769, 41952, 159125, 232709, 181129, 238111, 238134, 42301, 237419,
    88567, 250898, 43957, 283306, 161129, 210055, 114546, 260176, 58008]
private theorem eq19 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 30 m19 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [36308, 8163, 154027, 51925, 51623, 28436, 236047, 85179, 207976, 91172, 51838, 492, 48032,
    218535, 237055, 84952, 27271, 31793, 27700, 211202, 110877, 236573, 71348, 155220, 34093,
    41708, 111567, 41430, 179293, 121828, 23689, 41829, 122862, 260176]
private theorem eq20 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 30 m20 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [74566, 8163, 115792, 154027, 118940, 192617, 129787, 85127, 27271, 197995, 51623, 177, 51925,
    91172, 32755, 35869, 84846, 145572, 79312, 51838, 77379, 35538, 247960, 151093, 21426, 95972,
    20893, 218543, 173815, 208408, 277657, 135788, 25942, 29428, 142677, 47435, 27588, 243885,
    124206, 288993, 224533, 116416, 13115, 87229, 131505, 138676, 97387, 12512, 71644, 237888,
    159125, 181129, 159420, 238134, 282624, 236481, 271253, 250898, 43957, 283306, 44112, 210055,
    114546, 58008]
private theorem eq21 : m17 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 30 m21 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [25272, 75778, 69919, 74532, 25465, 224028, 141161, 92355, 272318, 25402, 142205, 8392, 20525,
    224042, 213931, 74618, 198005, 192637, 51737, 47114, 224063, 92304, 95806, 145176, 85127,
    224069, 32682, 26036, 25532, 8243, 198541, 79300, 20641, 515, 31755, 217488, 95177, 32724,
    198525, 50740, 102644, 109922, 192698, 157526, 25711, 20699, 48395, 211164, 206987, 47277,
    224096, 217116, 59353, 59449, 59384, 85323, 47198, 48360, 240077, 74788, 231915, 230866,
    150932, 245076, 197444, 60105, 9208, 224143, 9947, 116218, 204140, 76969, 154820, 52906,
    28746, 48059, 21411, 36569, 92401, 21165, 21386, 21209, 50027, 21369, 166088, 21401, 9874,
    203491, 83006, 144324, 180759, 33343, 33688, 39592, 27553, 145640, 145422, 203368, 52350,
    156817, 77008, 28955, 131095, 118963, 178974, 245988, 198711, 76106, 70787, 36592, 168773,
    165786, 45991, 60169, 228244, 192771, 52444, 204561, 137984, 224179, 9835, 85495, 1052, 21653,
    9219, 96042, 100423, 32463, 80221, 138220, 208097, 59928, 70494, 181586, 52522, 21281, 77158,
    224213, 47209, 1429, 218207, 76921, 145392, 52938, 76249, 77492, 37249, 155095, 269259,
    258752, 94202, 171879, 145747, 21585, 53200, 116833, 128410, 138327, 229518, 22377, 175432,
    189320, 131343, 10497, 48836, 224245, 224345, 173878, 123979, 289885, 38840, 165815, 172133,
    259502, 151387, 168381, 77864, 151153, 243983, 242110, 171966, 180393, 124037, 10107, 192736,
    268536, 261149, 208029, 158203, 92572, 151434, 310462, 137308, 224442, 77971, 120453, 146098,
    23046, 188318, 72624, 1878, 119124, 116473, 104581, 248156, 154052, 23146, 224325, 206789,
    131593, 35323, 35968, 175291, 100396, 175303, 146952, 22493, 86294, 240253, 222432, 184863,
    34166, 204842, 4891, 122463, 55958, 124762, 224784, 37586, 40781, 54126, 119274, 2999, 224709,
    141300, 204440, 131798, 274193, 183685, 39992, 252766, 21798, 77068, 72566, 146000, 27769,
    179224, 152002, 206722, 189716, 271892, 54437, 246228, 80621, 229277, 189913, 10539, 136757,
    224352, 102067, 10788, 224410, 55809, 274126, 93606, 224560, 34112, 110997, 224586, 163618,
    83648, 34186, 163652, 111518, 33831, 41374, 240831, 4926, 72115, 199072, 244028, 23463, 86949,
    53997, 111567, 83698, 143849, 111610, 26847, 241980, 158627, 224832, 124460, 72882, 4221,
    96631, 4246, 274225, 295223, 96656, 138771, 108996, 132095, 40323, 40920, 111819, 137351,
    13541, 147227, 72993, 147252, 203653, 242234, 248411, 22845, 265569, 158452, 4462, 55591,
    224693, 37782, 272278, 79745, 122663, 116756, 123498, 224511, 84933, 172184, 204462, 206385,
    131472, 23324, 119046, 268545, 86332, 172034, 179258, 29325, 194443, 55878, 22537, 62106,
    84994, 163447, 97073, 107784, 219655, 173987, 54806, 128992, 102927, 119886, 137312, 32950,
    224632, 97186, 55006, 123191, 12191, 53872, 186062, 124737, 102944, 124360, 26797, 40269,
    117196, 97276, 224758, 225007, 175484, 55190, 54012, 12260, 203610, 4020, 81039, 55386, 55420,
    61639, 62494, 50259, 225027, 122146, 232468, 218139, 236184, 4318, 102116, 34344, 109485,
    158687, 61739, 143096, 40953, 224917, 175793, 136365, 120610, 283545, 23641, 224937, 49044,
    35735, 203440, 122200, 145885, 109490, 253405, 97645, 184609, 55468, 224960, 158477, 208381,
    55543, 147400, 4663, 83908, 172653, 55684, 3309, 123451, 278030, 91588, 194456, 158055,
    124688, 158341, 179105, 224652, 22578, 179286, 179316, 4159, 112376, 294584, 225056, 248742,
    283246, 246158, 197670, 48310, 152585, 146514, 96789, 147692, 207738, 96872]
private theorem eq22c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [46516, 14052, 174961, 186246, 219804, 312385, 296501, 132287, 225276, 125199, 225308, 64484,
    225338, 105828, 219859, 159202, 257830, 276122, 317366, 291697, 222465, 242435, 179382, 5324,
    46543, 225404, 225418, 132401, 280579, 166268, 159453, 225456, 193565, 132600, 225507, 152866,
    65060, 208994, 42195, 225615, 245189, 106118, 225626, 225644, 5663, 268850, 222493, 14810,
    289944, 225660, 32617, 5737, 108275, 225722, 87851, 305979, 325236, 304952, 304980, 27964,
    225764, 297841, 283621, 203720, 137564, 233099, 301764, 93943, 225802, 94295, 297012, 5818,
    34564, 207229, 176559, 209278, 276273, 323185, 233272, 284606, 144803, 225872, 170195, 125573,
    225902, 194737, 250301, 160257, 225926, 142631, 225961, 56272, 88332, 226070, 180699, 226086,
    283702, 230551, 226133, 238205, 112961, 269694, 88524, 235373, 133301, 226208, 92929, 325874,
    140081, 250503, 230782, 320503, 125901, 306029, 226265, 299114, 308795, 293320, 319524,
    244145, 193034, 322030, 309611, 177251, 120959, 43654, 113439, 133664, 160583, 209703, 94049,
    277579, 155721, 173039, 282017, 265475, 160660, 201403, 286461, 160704, 226415, 320567,
    266113, 149064, 216659, 226428, 226437, 226454, 317956, 226505, 144893, 140586, 136462,
    233763, 113584, 277854, 226513, 226544, 67343, 174387, 283820, 16457, 312315, 188656, 317819,
    226608, 195368, 306353, 226639, 308860, 226684, 89109, 282080, 226710, 236405, 281421, 174494,
    126706, 16673, 7202, 229937, 226736, 315010, 57190, 226805, 89381, 184250, 57313, 140755,
    279833, 226933, 297246, 323072, 283900, 245945, 114292, 257635, 114330, 282134, 283933,
    270194, 233969, 179753, 281153, 128700, 211613, 264578, 39057, 283996, 134371, 319552, 307278,
    325266, 7617, 226959, 7666, 17087, 315076, 198334, 201815, 210205, 227000, 264749, 227024,
    256217, 195826, 292356, 227109, 223474, 74066, 229163, 188807, 227139, 227225, 294232, 215716,
    7949, 134744, 227241, 17743, 17801, 156066, 121221, 294740, 38348, 325291, 44893, 82394,
    324002, 192370, 17974, 171279, 326629, 294792, 227295, 298555, 197868, 183971, 227311, 18139,
    253732, 115131, 99135, 318719, 227333, 262804, 68805, 90584, 18372, 213820, 127409, 162296,
    31472, 227392, 217879, 325931, 18628, 296632, 18640, 223358, 188864, 18721, 284127, 157403,
    90646, 270784, 210659, 302503, 202679, 24871, 244314, 227491, 227510, 227535, 80177, 115282,
    227555, 150103, 190406, 227582, 150154, 263394, 45153, 115313, 69251, 79562, 227621, 284170,
    69329, 19113, 227647, 99690, 227743, 227775, 319025, 313255, 162740, 227792, 223367, 244382,
    320055, 211001, 58700, 33160, 251809, 102031, 306248, 198391, 163035, 234791, 58801, 228074,
    228081, 228108, 183508, 228118, 45582, 163092, 273859, 276340, 79142, 211111, 100185, 91114,
    45666]
private theorem eq22c450 : m22c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35, 8111, 25306, 58939, 39159, 38690, 47085, 20174, 204098, 27271, 20193, 82184, 230, 115886,
    343, 106, 203158, 51447, 76943, 184399, 175, 206, 118940, 33217, 51937, 145148, 80403, 51980,
    36413, 31673, 76729, 20956, 91172, 47140, 52095, 280365, 95885, 20669, 1317, 145459, 32333,
    82893, 79255, 74708, 275730, 115979, 80398, 52014, 248216, 70119, 26138, 79936, 94164, 9398,
    29445, 74864, 28646, 38744, 52810, 145648, 181880, 144444, 219236, 221522, 70633, 35942,
    207302, 38896, 52530, 229244, 189029, 35199, 29416, 120272, 52694, 203294, 39761, 224147,
    155080, 102356, 70907, 59635, 1892, 52823, 1561, 775, 163248, 283444, 60330, 224732, 228297,
    135383, 21694, 1645, 237028, 28877, 70509, 151359, 223609, 32933, 168934, 33777, 118580,
    119116, 3502, 22438, 27833, 71487, 120108, 12013, 29329, 242045, 137337, 213371, 144676,
    124920, 229449, 54156, 27005, 12973, 228207, 82925, 29428, 1304, 218648, 108898, 50147, 3128,
    269240, 46272, 72518, 141497, 145715, 206612, 82490, 285288, 216305, 207186, 110573, 110429,
    2387, 259574, 2429, 137091, 206080, 100558, 185100, 116180, 26720, 111373, 112129, 230885,
    229377, 117126, 158038, 208510, 34214, 237622, 158581, 192872, 193478, 63827, 302785, 63841,
    54041, 211277, 4185, 34324, 146402, 63382, 13489, 175359, 26920, 117432, 257292, 206807,
    23689, 23710, 61840, 52625, 118172, 1678, 31972, 72410, 131349, 60774, 173815, 11670, 110479,
    60986, 221709, 11038, 22321, 203538, 110894, 171969, 121430, 158511, 29225, 146808, 60613,
    257429, 223070, 50852, 229533, 229551, 34051, 231007, 154959, 230347, 26223, 75404, 61579,
    208168, 123429, 104689, 32021, 241398, 2527, 229587, 131824, 87239, 194256, 62272, 189811,
    214449, 147075, 242175, 131912, 55338, 111637, 77612, 131690, 2816, 13947, 225046, 108986,
    63404, 12478, 131734, 55443, 63573, 147418, 87578, 169745, 325309, 42068, 321517, 193579,
    42167, 303860, 108184, 157045, 14904, 139600, 320290, 139650, 15092, 268697, 274185, 139809,
    75677, 197954, 228566, 43068, 267223, 298136, 325368, 265797, 241482, 144006, 31205, 226570,
    252702, 325915, 201544, 67685, 89186, 284494, 7234, 16745, 308910, 209962, 161517, 184745,
    311166, 118441, 243110, 164865, 306101, 281142, 78745, 153452, 308347, 130856, 128750, 315131,
    240384, 115032, 275529, 278830, 106623, 281264, 118855, 173282, 90370, 255780, 109527, 202666,
    230129, 149991, 181425, 24890, 221306, 221320, 284987, 300215, 322267, 299589, 79005, 216133,
    216152, 230176, 252424, 285191, 69770, 183585, 185577, 19957, 240544, 33169, 75765]
private theorem eq23 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [8119, 74552, 49823, 69953, 25424, 192617, 27280, 70009, 69989, 203189, 69932, 109777, 76646,
    35538, 142, 230854, 413, 27382, 20708, 118671, 948, 25764, 120419, 31698, 231896, 49801,
    116003, 107463, 118556, 123747, 198666, 224207, 70147, 184400, 163167, 168754, 9628, 51634,
    144161, 71187, 151219, 105168, 232463, 249816, 151127, 1348, 143747, 59622, 70972, 123801,
    110410, 9502, 151360, 100650, 252209, 110721, 10149, 146304, 34093, 223693, 112240, 234991,
    29883, 151620, 152336, 123678, 13479, 208254, 51871, 70887, 39689, 151074, 168042, 95720,
    124182, 71760, 93558, 85681, 154874, 131287, 83029, 10930, 77203, 180653, 53473, 110777,
    54496, 11207, 271506, 29049, 167193, 54545, 10690, 171905, 100780, 100841, 86899, 199844,
    32071, 131867, 229000, 169617, 55133, 204307, 93708, 82316, 103002, 246116, 87034, 4166,
    105263, 22673, 12416, 204903, 62567, 208334, 167346, 121828, 252520, 238032, 186451, 236681,
    200855, 133222, 122719, 305550, 238863, 259007, 229990, 273080, 17208, 149515, 219072, 90507,
    74194, 122971, 122979, 69220, 45185, 243728, 239305]
private theorem eq24 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 30 m24 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [51542, 8119, 28277, 79171, 25425, 228163, 192621, 203144, 203189, 154026, 142, 35538, 48043,
    104156, 136957, 35649, 31698, 31741, 413, 175174, 39237, 25790, 82823, 59486, 568, 9604,
    28882, 292, 27382, 75077, 1692, 115924, 116003, 59817, 151127, 1060, 145558, 109978, 122334,
    168036, 83519, 252520, 217464, 218097, 104595, 1111, 217665, 85357, 151229, 29118, 52777,
    74746, 198867, 224533, 230255, 20368, 51871, 1131, 35623, 25684, 203348, 91338, 8973, 1573,
    95273, 218178, 9193, 21426, 70972, 102578, 166048, 85681, 96355, 104180, 100650, 10930,
    228383, 53176, 53189, 136235, 237518, 63047, 136604, 271506, 10179, 111299, 318434, 23303,
    53680, 53698, 96984, 130438, 54701, 54907, 183712, 97160, 105077, 3793, 34249, 13242, 158322,
    131867, 228998, 55356, 306283, 232183, 12776, 182254, 14041, 199429, 98041, 301681, 269503,
    292897, 112746, 6223, 6882, 121008, 161027, 114140, 229047, 24839, 118480, 69220, 239321]
private theorem eq25 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 30 m25 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [51542, 84736, 8119, 28277, 49823, 35862, 69953, 25425, 69932, 203189, 36381, 76646, 104156,
    25790, 27459, 116003, 35649, 115924, 28568, 198666, 129787, 20559, 231896, 568, 71187, 178978,
    93376, 104595, 184464, 75077, 21426, 110410, 124116, 124563, 51871, 59817, 35623, 91338,
    59622, 151219, 166048, 230825, 142228, 11737, 230467, 78047, 112240, 82316, 29883, 12776,
    208254, 29994, 14041, 131551, 144161, 70887, 100355, 85681, 96355, 104182, 237518, 286390,
    54496, 306267, 167193, 10707, 111299, 318434, 91452, 23303, 100780, 54907, 183712, 97160,
    105077, 101781, 34249, 158322, 234991, 131859, 2679, 169617, 158369, 93708, 55216, 4166,
    182254, 199429, 323969, 133166, 293248, 112746, 200855, 284687, 133866, 161020, 33104, 161586,
    202120, 273840, 118480, 122979, 69220, 290109, 239305]
private theorem eq26 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 30 m26 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [51542, 28277, 25424, 79171, 27280, 203176, 192621, 69932, 203144, 142, 31741, 48043, 35538,
    35649, 51634, 136957, 413, 31698, 104156, 217037, 141188, 27382, 231896, 948, 109777, 118543,
    175174, 25790, 123747, 123712, 39689, 1692, 28882, 144161, 59817, 104595, 1060, 29118, 168036,
    110030, 151049, 1111, 217665, 21671, 91338, 85357, 95273, 36645, 145558, 109978, 1626, 74746,
    21426, 21313, 228383, 53176, 224533, 188435, 53674, 146304, 100563, 219603, 54907, 97160,
    12888, 70147, 151127, 1131, 25684, 1348, 47344, 143747, 8973, 218178, 70972, 70723, 138383,
    154874, 100650, 110445, 10930, 223974, 63047, 40117, 251899, 11207, 271506, 116281, 154985,
    23303, 230255, 80649, 53698, 232378, 124876, 22514, 96984, 130438, 172065, 124332, 112310,
    158322, 101804, 131867, 129801, 231011, 182254, 55668, 98041, 292897, 246730, 36084, 114957,
    216756, 101899, 122971, 255893, 202713, 45089, 239129, 118480, 45168, 239321, 20039]
private theorem eq27 : m23 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 30 m27 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [43, 51542, 39159, 8111, 25306, 8119, 228154, 28277, 49816, 204108, 79171, 228167, 203189,
    166041, 203144, 20174, 25790, 25573, 20193, 154026, 51614, 161, 183659, 27382, 150786, 79224,
    31741, 94164, 51843, 51447, 104156, 52095, 136957, 95885, 104, 175174, 142804, 28554, 35649,
    51756, 20956, 217464, 123712, 142, 59486, 25503, 74708, 568, 115959, 96051, 129787, 80398,
    52006, 173678, 45973, 28882, 228871, 48383, 95818, 218097, 115999, 145558, 110202, 38744,
    39761, 292, 91172, 1317, 145459, 109978, 25886, 52550, 60063, 28646, 20368, 32333, 48731,
    91498, 60203, 189028, 118317, 35199, 21230, 104595, 116051, 1170, 75077, 1692, 21559, 28877,
    122334, 38896, 60076, 29445, 137043, 53176, 110425, 59817, 224151, 47421, 25684, 1060, 53124,
    118172, 48527, 168070, 100597, 52660, 59854, 185058, 83519, 11722, 172244, 2454, 241368,
    199015, 27005, 29416, 217665, 154795, 35623, 30013, 203348, 35942, 27711, 91338, 1645, 9166,
    94474, 52777, 74746, 70972, 48586, 145504, 207373, 118580, 85731, 85767, 173745, 268746,
    71290, 203580, 229551, 10179, 26674, 241381, 257689, 100590, 165763, 12166, 144676, 63811,
    192872, 83198, 199283, 116728, 11577, 29974, 23689, 182254, 14041, 23710, 12945, 249722,
    228297, 4760, 228207, 1111, 82925, 109952, 60377, 1131, 92542, 70907, 8998, 223839, 198808,
    1573, 9193, 120044, 131349, 108898, 141495, 21743, 302945, 96355, 104639, 131287, 33777,
    11044, 41211, 158511, 60613, 206639, 231007, 154959, 168998, 72666, 27833, 75404, 10707,
    10263, 10754, 96328, 23303, 26720, 230265, 75453, 96984, 230885, 175445, 241398, 172065,
    163864, 157985, 137337, 54907, 183712, 167303, 63764, 251922, 83170, 3793, 53869, 30460,
    216435, 124920, 193478, 55249, 179126, 290747, 138676, 111637, 77612, 229425, 216922, 29933,
    142575, 232183, 12776, 62906, 55534, 22871, 55607, 190635, 224680, 271924, 218267, 94751,
    323969, 122052, 61840, 42068, 321517, 186441, 139600, 125564, 112746, 303117, 278324, 284905,
    6223, 142475, 269782, 228566, 56520, 15674, 140204, 258089, 206257, 34691, 160770, 250892,
    228584, 228601, 239692, 161027, 228633, 231786, 284494, 271477, 311137, 275273, 258280,
    283429, 286914, 134680, 204043, 258537, 92964, 281264, 118855, 106652, 255780, 171428, 24839,
    329431, 221320, 284985, 69220, 45168, 228035, 211057, 69770, 239321, 108542, 100205]
private theorem eq28 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [47085, 35862, 20153, 51572, 38690, 25425, 27271, 192621, 202, 58958, 27288, 33217, 20559,
    39237, 115882, 76729, 229179, 248216, 203158, 413, 51871, 150990, 27426, 184399, 116013,
    144444, 31952, 60330, 52261, 70641, 198867, 189738, 237518, 146808, 70119, 21335, 1304,
    207302, 52625, 85357, 151229, 52823, 219236, 3216, 259574, 53698, 111373, 100806, 23419,
    242041, 117126, 37503, 105131, 55356, 207018, 63573, 34679, 67316, 161517, 171200, 90370,
    285191, 240544]
private theorem eq29 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 30 m29 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [20085, 47085, 38690, 20153, 27260, 192621, 25794, 25425, 59102, 27452, 27288, 35908, 32867,
    107449, 396, 229177, 58958, 33217, 51871, 45739, 36627, 248220, 207953, 203158, 27426, 116013,
    198640, 4500, 12888, 20559, 70119, 109833, 21335, 184478, 52261, 70641, 228883, 213109,
    146808, 95641, 189207, 10645, 131467, 54677, 48851, 53698, 23419, 105131, 203622, 102192,
    170146, 34679, 24828, 171200, 285191]
private theorem eq30 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 30 m30 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [20085, 20153, 35862, 27260, 51572, 25425, 27271, 32699, 25794, 51871, 35908, 32867, 58958,
    27426, 36627, 248220, 36381, 116013, 109833, 93376, 29428, 52823, 60330, 150990, 80821,
    100636, 265536, 105131, 20559, 115882, 70119, 25956, 52261, 70641, 169228, 3216, 237518,
    10645, 138449, 284305, 170146, 244121, 205398, 34679, 206940, 284080, 24828, 171200, 106623,
    90370, 18148, 273734]
private theorem eq31 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 30 m31 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [47085, 27260, 51572, 20153, 38690, 25424, 192621, 25794, 31698, 27288, 33217, 32867, 229177,
    35538, 396, 58958, 76729, 45739, 413, 156684, 248220, 1626, 203158, 27426, 48342, 76949,
    207953, 31952, 21313, 189738, 146808, 72593, 12888, 51937, 21335, 198640, 144449, 207302,
    100360, 219236, 52261, 145736, 213109, 189207, 207410, 123915, 53674, 54677, 53698, 23419,
    117126, 112251, 37502, 105131, 189811, 207018, 139650, 250260, 136373, 67316, 113714, 171200,
    106886, 48276, 285191]
private theorem eq32 : m28 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 30 m32 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [43, 51542, 39159, 8111, 8119, 28277, 25425, 35862, 204098, 20174, 51572, 203189, 8508, 20247,
    25573, 27271, 161, 202, 20559, 115886, 150786, 31741, 36381, 36391, 48043, 92976, 217464,
    32699, 104156, 27426, 115924, 154026, 39237, 20956, 20368, 51871, 104, 79675, 52095, 91172,
    74708, 76729, 32333, 258831, 592, 248216, 123712, 70119, 85139, 1317, 59486, 52006, 26138,
    118317, 116013, 80398, 568, 115959, 93376, 96246, 230825, 1060, 145459, 28877, 60063, 9604,
    29445, 32922, 228869, 129787, 184399, 218097, 59817, 52410, 91498, 122334, 60076, 185058,
    47403, 25684, 75077, 1692, 60203, 74864, 252450, 28646, 150990, 70641, 224147, 102356, 52625,
    151229, 9108, 52779, 100355, 120034, 283444, 35185, 39761, 144676, 228297, 37179, 173678,
    104595, 184464, 93349, 203344, 91338, 1645, 96051, 52823, 1561, 144444, 60330, 3216, 285288,
    216305, 118580, 83519, 158511, 10393, 53377, 11737, 190584, 2454, 199015, 141545, 242041,
    192872, 40653, 124116, 124563, 145676, 52363, 29428, 60377, 1131, 35623, 49562, 52927, 1304,
    53124, 21694, 82241, 118172, 9162, 168070, 21559, 80821, 131349, 108898, 21743, 169228,
    206612, 100636, 33777, 147459, 25889, 154884, 237518, 266281, 60613, 172244, 63047, 130544,
    156744, 306267, 26674, 111299, 13050, 231440, 86383, 123128, 230885, 229379, 54907, 78047,
    3793, 13242, 253537, 63811, 158369, 122626, 248160, 2777, 77612, 257292, 142577, 116728,
    120802, 27645, 112039, 14041, 122052, 4760, 1111, 93045, 35942, 33980, 1573, 151359, 93558,
    85681, 96355, 104639, 104180, 239935, 277426, 11044, 265536, 53473, 223070, 207420, 23077,
    229533, 79382, 231007, 27833, 75404, 10707, 10263, 10749, 318434, 228905, 91452, 23303, 53680,
    29684, 241398, 117041, 183712, 97160, 105077, 242147, 2581, 208526, 158322, 37503, 2679,
    228998, 169617, 158581, 124920, 55216, 30503, 23506, 55356, 118772, 4185, 232183, 118371,
    63573, 55534, 116738, 182254, 23710, 199429, 323969, 131551, 61840, 287148, 301681, 101164,
    325309, 42068, 249203, 302301, 259112, 321517, 159500, 170146, 125564, 186628, 300664, 112746,
    279569, 194760, 223234, 170304, 228517, 284905, 189405, 75677, 84313, 143533, 6882, 318541,
    122801, 34691, 160770, 31205, 308228, 133866, 33104, 197349, 67685, 134089, 326738, 258280,
    114140, 161517, 164865, 283429, 318694, 306507, 267673, 24828, 301732, 275529, 106623, 281264,
    58198, 118855, 90370, 255780, 115175, 38433, 229047, 18768, 244300, 149991, 284985, 69220,
    69770, 240544, 273734]
private theorem eq33 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [20085, 25306, 58939, 25790, 49823, 76646, 51447, 69932, 109833, 80401, 28572, 27459, 154549,
    115979, 30028, 82893, 20193, 123747, 71187, 29416, 47340, 70806, 38810, 48587, 38896, 241834,
    29213, 146808, 31841, 111373, 23689, 29994, 228207, 178978, 207302, 59635, 237028, 100597,
    28882, 85615, 72410, 218680, 72518, 11038, 10363, 79875, 137091, 229551, 30238, 230467, 32021,
    105238, 200258, 244121, 274185, 200855, 272689, 56520, 34679, 265797, 284687, 161020, 161027,
    7539, 316018, 253358, 150061, 322267, 285199, 319586]
private theorem eq34 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 30 m34 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [20085, 25306, 20153, 58958, 166041, 75909, 25790, 109833, 95885, 51614, 35908, 27459, 145164,
    292, 492, 51843, 228167, 48383, 95189, 25503, 59259, 20193, 36627, 142804, 230401, 80376,
    47340, 30013, 59612, 100597, 48586, 38896, 241834, 228383, 11722, 61057, 10179, 83198, 23689,
    27005, 168002, 228207, 178978, 116232, 70907, 70823, 95273, 28882, 116806, 259298, 131287,
    61906, 61251, 11038, 85731, 154959, 171905, 96328, 96984, 55249, 12945, 4743, 284305, 105995,
    78472, 244121, 274185, 160207, 205398, 37953, 160387, 34679, 24839, 100205]
private theorem eq35 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 30 m35 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [20085, 20101, 20153, 58939, 166041, 69968, 49823, 109833, 69932, 58958, 75909, 20301, 27459,
    492, 294, 228167, 25503, 75868, 51843, 28572, 95485, 59259, 36627, 39559, 30028, 48383,
    228199, 93285, 142804, 52479, 20628, 80376, 27653, 47340, 70907, 241834, 239401, 11722,
    123747, 178978, 70823, 91344, 85615, 218680, 72518, 51189, 61906, 31841, 116950, 157942,
    219632, 157985, 4743, 329332, 78472, 244121, 272689, 34679, 265797, 160917, 7539, 296383,
    253358, 221257, 230154, 150061, 319586]
private theorem eq36 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 30 m36 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [228154, 25306, 38690, 58939, 58958, 166041, 228163, 25790, 47085, 51447, 35649, 95885, 203158,
    33217, 80403, 109833, 292, 38744, 25503, 27382, 51843, 82893, 137043, 20193, 95818, 51989,
    142804, 12013, 94164, 8973, 100597, 28882, 21426, 38896, 217140, 53176, 146808, 11722, 110429,
    61057, 111373, 12166, 23689, 27005, 228207, 47140, 70907, 47421, 30013, 207302, 95273, 109978,
    116806, 145648, 27757, 72518, 131287, 228383, 11038, 259574, 229551, 154959, 10179, 53698,
    96984, 117126, 94751, 139600, 274185, 6223, 142475, 228566, 34679, 161027, 24839, 134896,
    322267, 285191, 100205]
private theorem eq37 : m33 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 30 m37 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [43, 51542, 8111, 25306, 38690, 28277, 47085, 20153, 25424, 27288, 204108, 20193, 203176, 79171,
    35538, 20174, 35649, 192621, 31673, 203144, 51634, 25790, 203158, 413, 161, 206, 76729, 31698,
    48043, 228163, 51937, 51447, 27382, 292, 145148, 104156, 136957, 104, 33217, 175174, 118940,
    20368, 123712, 31741, 47140, 156684, 96051, 109777, 248216, 1317, 48527, 94164, 93427, 80403,
    275730, 52014, 8614, 203348, 1060, 145558, 142, 151127, 196991, 74708, 218097, 59817, 219236,
    38744, 163214, 207300, 21694, 1645, 28882, 168036, 850, 95720, 31952, 29416, 21671, 1391,
    39689, 85357, 109978, 29118, 38896, 21313, 59854, 110362, 104595, 27711, 1892, 21551, 76949,
    21426, 70723, 102578, 241869, 285288, 198961, 53176, 110627, 34043, 147513, 257689, 188435,
    230908, 230255, 54907, 117126, 97160, 172535, 203622, 211277, 207018, 63573, 182254, 158841,
    12945, 228207, 82925, 29428, 1131, 47421, 30013, 25684, 91338, 47344, 52625, 8973, 95273,
    9166, 9108, 1626, 70972, 207125, 283444, 131349, 3230, 216305, 228383, 224533, 206746, 93453,
    110425, 40117, 3502, 2454, 182102, 251899, 271506, 231007, 154959, 168998, 29049, 116273,
    53674, 318434, 102813, 23303, 53684, 230265, 130438, 54701, 34214, 158322, 87239, 53869,
    100932, 194256, 103279, 248310, 131867, 72138, 30460, 144676, 55401, 232183, 55497, 23689,
    12888, 94751, 23710, 27005, 1111, 217665, 198808, 143747, 52491, 1573, 218178, 52823, 74746,
    1561, 9193, 207373, 72408, 50147, 198867, 96216, 151359, 100466, 141495, 145715, 175204,
    124056, 32933, 168934, 33777, 104180, 100650, 95288, 10930, 110479, 53189, 144612, 144471,
    129894, 120093, 197002, 110894, 53385, 29225, 146808, 223974, 171996, 63047, 305207, 172012,
    259574, 29276, 3539, 22438, 27833, 47669, 86853, 10263, 124088, 171901, 123431, 53698, 111373,
    96984, 23419, 241398, 12013, 172065, 124332, 62252, 189811, 156787, 55358, 55373, 111637,
    4088, 231011, 12776, 54132, 87370, 5130, 55668, 230970, 231030, 324414, 98041, 169745, 325552,
    125271, 292897, 159482, 105954, 139658, 274666, 56181, 15548, 34654, 231103, 246730, 6223,
    125792, 228566, 160482, 76415, 295048, 67316, 31205, 239692, 289512, 36084, 268966, 114957,
    68548, 92964, 281264, 115219, 318355, 251461, 296802, 68863, 127489, 258605, 106886, 275560,
    221306, 221320, 118480, 69216, 45168, 285191, 239321, 19957, 19983]
private theorem eq38 : m22 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [39159, 82184, 27271, 145129, 141188, 118543, 51980, 95120, 20224, 231187, 115979, 52095, 28554,
    32333, 31902, 217037, 91172, 102829, 35942, 1348, 59635, 168070, 28877, 52530, 60330, 70119,
    39228, 85618, 203294, 230818, 11726, 206080, 146304, 100563, 266662, 139080, 20956, 151049,
    224151, 118172, 36645, 28612, 144444, 110030, 39761, 269240, 173815, 110445, 118580, 212120,
    100328, 10712, 154985, 36916, 80649, 219601, 95362, 163864, 242045, 112310, 232157, 96479,
    101804, 30384, 124920, 147418, 321517, 318011, 325368, 226570, 252702, 130186, 202099, 319326,
    216756, 118855, 185263, 90370, 255780, 255893, 45089, 284987, 300215, 268493, 48276, 20039,
    240544]
private theorem eq39 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 30 m39 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [27260, 49816, 95818, 150786, 91172, 20224, 25794, 396, 32333, 51843, 203189, 154026, 59102,
    48375, 231187, 79616, 568, 28554, 100597, 85563, 145129, 52095, 190702, 28877, 122334, 138169,
    207953, 21335, 1168, 45966, 216255, 189738, 3793, 96479, 323969, 25503, 141188, 183659, 39228,
    45739, 21230, 116232, 223839, 1348, 94474, 52777, 9329, 100360, 71017, 81921, 216271, 185058,
    185770, 60560, 72593, 11726, 189207, 169053, 167303, 34248, 37502, 20956, 115959, 35623, 8998,
    118172, 75077, 85618, 21559, 28612, 145736, 198907, 118580, 83519, 144110, 92759, 40141,
    185125, 72666, 10179, 100328, 54677, 100563, 219601, 175445, 266662, 163864, 63764, 12166,
    158581, 105131, 124920, 290747, 216922, 142575, 139080, 164183, 321517, 250260, 113714,
    202099, 171200, 118855, 185263, 255780, 298421, 184270, 259048]
private theorem eq40 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 30 m40 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [39159, 8119, 49816, 51572, 115882, 150786, 25573, 203189, 217464, 91172, 154026, 145459, 52095,
    28554, 568, 100597, 28877, 122334, 32333, 21335, 8998, 35942, 184399, 21230, 168070, 60330,
    52261, 35199, 83519, 11726, 3793, 252520, 14041, 25503, 70119, 20956, 142840, 109952, 60377,
    35623, 223839, 118172, 75077, 1692, 91498, 52777, 144444, 28646, 185058, 39761, 70641, 72526,
    173815, 118580, 41211, 60613, 10179, 75404, 10754, 100590, 242045, 34249, 12166, 158581,
    124920, 142575, 116728, 321517, 250260, 112746, 252702, 284494, 202099, 315131, 118855, 90370,
    255780, 229047, 284985, 300215, 69770, 108542]
private theorem eq41 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 30 m41 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [27260, 35869, 49816, 154041, 20224, 27271, 141188, 150786, 93279, 32333, 287, 95120, 35578,
    154026, 79616, 48375, 31902, 231187, 130984, 92380, 28554, 145129, 1348, 138169, 207953,
    85563, 217037, 21335, 45966, 94474, 231286, 234980, 96479, 25503, 39228, 118543, 71192, 21230,
    151049, 8998, 183677, 100360, 81921, 216271, 185058, 60560, 72593, 54495, 169053, 100563,
    266662, 37502, 8415, 52672, 102829, 75077, 85618, 21559, 28612, 82673, 110030, 173815, 145736,
    198907, 92503, 53365, 207378, 92759, 185125, 26215, 10179, 100328, 36916, 80649, 219601,
    84989, 100775, 163864, 242045, 48894, 63764, 3793, 34248, 12166, 72080, 147418, 231366,
    164183, 321517, 95689, 229785, 126399, 113714, 202099, 216756, 299791, 185263, 251446, 184270,
    327074, 18717, 255893, 325736, 219024]
private theorem eq42 : m38 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 30 m42 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [8119, 58939, 69919, 84736, 69932, 20174, 49823, 47157, 141161, 92365, 25764, 39187, 76646, 161,
    203189, 145176, 59025, 69968, 92976, 202, 25388, 51737, 20559, 224034, 115886, 36546, 211194,
    108575, 8427, 8508, 116003, 104157, 26044, 8243, 230, 29095, 231896, 59227, 51871, 36391,
    36413, 115979, 180594, 28568, 130379, 47198, 27355, 80398, 218163, 150850, 150932, 52014,
    59439, 9044, 71187, 21369, 49562, 52694, 25647, 21281, 118172, 1561, 1304, 145459, 145644,
    145392, 59809, 29428, 35942, 91338, 224116, 25956, 241850, 110269, 70853, 50025, 9711, 229244,
    39697, 145334, 30028, 93376, 93045, 52938, 71001, 85615, 224207, 80252, 116342, 59635, 241877,
    60169, 47730, 217475, 241834, 144324, 59928, 163248, 39826, 110103, 891, 9471, 151219, 198666,
    80534, 137150, 26138, 189865, 1232, 79663, 28825, 33980, 33588, 28646, 32926, 104168, 95941,
    33688, 123801, 218648, 93085, 92401, 213349, 100355, 39761, 21653, 96074, 21081, 102665, 1920,
    179013, 29167, 306267, 167193, 23160, 54574, 166704, 111299, 230467, 217995, 11306, 192822,
    218680, 33771, 280414, 131798, 138470, 32505, 93558, 85681, 268536, 3309, 2071, 77203, 221709,
    110603, 254046, 77464, 206385, 180653, 116850, 48635, 206638, 194254, 110954, 27833, 40575,
    152219, 123429, 31972, 131349, 218247, 108898, 141300, 259488, 142519, 72518, 151153, 206612,
    26149, 39992, 242117, 100497, 83029, 207186, 138299, 199454, 218215, 163336, 79875, 265536,
    129717, 71123, 189216, 154693, 110777, 276502, 33737, 181930, 30208, 222414, 171905, 111373,
    214311, 72709, 105168, 29883, 93738, 30503, 23506, 185802, 292568, 100719, 206672, 79728,
    180310, 14041, 199429, 124116, 86127, 145764, 146756, 151995, 196375, 76235, 229514, 230457,
    265526, 30112, 223070, 188318, 229533, 232038, 79382, 32021, 54716, 94229, 172079, 290724,
    296907, 119886, 242041, 137320, 112240, 2567, 242048, 136975, 234991, 158341, 169617, 101810,
    241962, 77612, 104809, 4185, 22673, 123679, 242073, 13479, 63448, 152411, 180977, 4349,
    242095, 143087, 137351, 169418, 132102, 147198, 246302, 259665, 111854, 128394, 152526, 97567,
    172615, 235554, 112510, 256291, 182239, 54099, 257292, 121828, 118371, 63573, 22094, 199387,
    4582, 119274, 37808, 132033, 14052, 208123, 244590, 241897, 48119, 41226, 71865, 211356,
    179264, 100806, 11979, 35334, 173991, 71541, 54907, 208510, 213371, 242147, 41355, 100933,
    76294, 62272, 122463, 55093, 32085, 26789, 2709, 242175, 143849, 232463, 77642, 36015, 151620,
    4195, 147593, 22695, 2816, 242186, 12416, 184206, 107971, 61705, 63382, 104245, 232175, 4323,
    151679, 222371, 124795, 283246, 266695, 147225, 12666, 41004, 73013, 111230, 101024, 163786,
    224693, 83081, 323969, 123498, 75246, 80894, 110997, 144217, 12204, 33845, 21967, 55356,
    62403, 206169, 143178, 152396, 50127, 242246, 105335, 265599, 111871, 169491, 49845, 120855,
    271090, 252287, 139109, 257011, 300536, 285332, 30719, 64128, 318829, 237866, 315240, 164125,
    158947, 35769, 175885, 248863, 41860, 5187, 143239, 221858, 197692, 242342, 242357, 168209,
    208827, 242390, 205228, 318836, 318141, 286087, 325309, 242435, 5281, 324241, 286600, 285365,
    132430, 242451, 137457, 165928, 259112, 196475, 159453, 266824, 78407, 104317, 42226, 239592,
    5593, 225626, 316086, 139553, 14810, 322475, 164344, 42373, 14904, 87864, 254384, 42450,
    109703, 304952, 309503, 242559, 245517, 233099, 154442, 194715, 98812, 283644, 183817, 254562,
    285401, 272576, 172844, 285420, 76379]
private theorem eq43c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [235289, 106450, 307940, 209243, 98850, 176562, 160154, 108369, 317890, 33386, 325832, 303684,
    94821, 229715, 73533, 242652, 305384, 309918, 306001, 181245, 194790, 211440, 242672, 133222,
    214056, 233343, 34612, 229750, 56312, 78497, 242748, 75677, 272689, 135537, 265224, 281870,
    179608, 238209, 42916, 328019, 92929, 122737, 170478, 267223, 321924, 84351, 242858, 242870,
    56520, 120881, 43156, 15750, 287822, 31132, 235405, 325842, 6498, 233518, 136886, 137675,
    143990, 309611, 242915, 174328, 285552, 94049, 286174, 226334, 170574, 43727, 282017, 285577,
    201407, 220710, 117587, 265797, 28088, 226428, 118412, 88927, 293401, 247040, 266129, 285584,
    327374, 321421, 240767, 275944, 283820, 284687, 180325, 272029, 308228, 133864, 236399,
    242960, 187376, 183855, 67599, 314939, 170851, 113903, 195398, 243018, 243036, 277021, 89544,
    118441, 317739, 285637, 182969, 164867, 270194, 281103, 210064, 183952, 7539, 7666, 167066,
    114575, 313096, 243226, 128750, 264749, 243274, 49225, 292340, 17518, 270384, 161799, 127084,
    223474, 309342, 153577, 227132, 90075, 188807, 243369, 243413, 68357, 301421, 258459, 315119,
    202080, 319947, 302710, 114904, 303318, 141024, 270461, 294402, 141049, 227241, 164996, 17743,
    84730, 17942, 44878, 137109, 278830, 315708, 294792, 273840, 162035, 238973, 297394, 290076,
    90370, 34850, 109527, 253732, 184128, 329143, 58256, 115175, 18215, 165160, 181556, 326641,
    99184, 218929, 31513, 243571, 285743, 243584, 243647, 227443, 227457, 251556, 264945, 211790,
    202614, 243685, 149991, 24890, 243711, 150061, 34929, 153730, 24922, 282388, 284987, 202729,
    196822, 216050, 180041, 211800, 122979, 300215, 244715, 322267, 79005, 162648, 115410, 243728,
    46907, 294888, 239184, 227659, 213883, 227775, 19329, 309441, 301661, 197907, 25090, 243813,
    245421, 157429, 268468, 227933, 46980, 234735, 171665, 188269, 228015, 162891, 320055, 211001,
    183503, 288228, 165383, 315992, 326451, 91086, 150678, 319586, 45602, 79131]
private theorem eq43c450 : m43c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [31656, 74552, 20109, 39159, 25425, 25344, 51563, 20193, 25306, 69953, 116, 27313, 38709, 76747,
    59012, 47602, 20247, 32699, 91129, 142, 47959, 118671, 36348, 102643, 20301, 35541, 35149,
    75868, 95177, 8332, 74600, 8528, 27382, 51875, 91163, 50740, 8553, 212484, 36460, 95149,
    20956, 32682, 8491, 120419, 213071, 39462, 130985, 280365, 20708, 59702, 145681, 39475,
    171824, 222355, 25620, 49801, 123713, 492, 39379, 142166, 123747, 50905, 21118, 20641, 224071,
    188996, 189806, 59552, 82747, 104136, 20772, 589, 70887, 82869, 59353, 184464, 76122, 21401,
    9166, 1678, 28693, 95485, 217116, 9030, 27653, 71673, 151074, 33209, 33323, 74683, 28730,
    27700, 47355, 21165, 237028, 38810, 157619, 171820, 9224, 109952, 21122, 70806, 45991, 163220,
    33616, 311450, 198079, 34006, 198541, 60105, 52588, 103086, 151212, 85456, 157600, 181880,
    283149, 92422, 27473, 36207, 20941, 107478, 70641, 83088, 32005, 271504, 169565, 184183,
    23710, 13756, 424, 36569, 82925, 20862, 80514, 222639, 110410, 36135, 28969, 206365, 181510,
    102700, 168146, 10280, 108813, 86135, 131286, 168934, 33697, 246078, 172282, 36851, 135338,
    154933, 172314, 86853, 11289, 34093, 103182, 72047, 280482, 23500, 184097, 121805, 112026,
    230406, 27413, 131003, 206717, 124197, 283531, 274197, 33777, 235722, 297688, 50059, 310462,
    173749, 280456, 60621, 163496, 74776, 222712, 23059, 30149, 53593, 34051, 45890, 40590,
    175291, 110979, 252261, 199499, 118729, 72696, 138567, 213579, 166740, 163618, 86899, 232385,
    103247, 80705, 62268, 111567, 47493, 111066, 37573, 246116, 266712, 50879, 111710, 12478,
    118791, 219511, 12621, 168887, 118624, 14018, 152670, 37780, 138886, 4755, 21195, 246195,
    141450, 165717, 144091, 145710, 23002, 259544, 237518, 128410, 138312, 313911, 61313, 219560,
    224349, 197092, 111385, 218122, 97053, 53734, 2469, 184591, 78074, 83688, 103355, 236153,
    102996, 4166, 143596, 62567, 108986, 63396, 104819, 41445, 232499, 103474, 229449, 82646,
    12455, 5055, 4354, 83293, 35735, 166134, 253405, 97656, 72355, 4563, 87145, 55591, 37771,
    132228, 141791, 235980, 81304, 5353, 238032, 64824, 232775, 5582, 159565, 264084, 179515,
    314338, 132756, 244908, 139600, 268626, 273957, 286297, 308637, 287216, 323177, 65920, 235315,
    233322, 66376, 139968, 317150, 88524, 200980, 315853, 235414, 287859, 245276, 73659, 284668,
    121015, 126411, 247069, 260009, 271631, 314083, 133982, 282722, 283008, 226690, 138099, 47865,
    275383, 149329, 34792, 255355, 315576, 140985, 128762, 161705, 262597, 17425, 303251, 315144,
    266069, 299791, 79543, 68711, 227320, 78937, 150085, 18944, 18971, 99690, 36288, 292490,
    107207, 298347, 153825, 45458, 69628, 135279, 119763, 268009, 203118]
private theorem eq44 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [36308, 81903, 27280, 203122, 35171, 58958, 51614, 31740, 192658, 51937, 154027, 142179, 28436,
    8390, 20525, 288617, 20751, 21183, 70140, 94163, 49, 75029, 36632, 70449, 740, 102344, 293032,
    221588, 58974, 118951, 76704, 236047, 70119, 118184, 145150, 33234, 21050, 77257, 257682,
    145198, 9947, 48464, 92707, 192776, 70633, 175186, 21798, 147490, 266612, 186001, 259572,
    146905, 232113, 124891, 163760, 239940, 51065, 51623, 27459, 35647, 85356, 59612, 168754,
    135322, 237494, 110450, 50009, 234940, 137805, 247970, 55804, 47381, 131618, 237098, 234969,
    117050, 72129, 166579, 4040, 191411, 147173, 100968, 283550, 12654, 40343, 223625, 12889,
    236540, 43094, 275180, 189586, 280138, 251403, 252184, 38433, 227636, 293932, 58727, 268726,
    81870]
private theorem eq45 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 18 30 m45 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [8097, 25465, 35862, 58958, 27271, 35171, 106, 33413, 25794, 70119, 248216, 75029, 94163, 9947,
    343, 91172, 118532, 70463, 135789, 70384, 178978, 28359, 81915, 33458, 145194, 70682, 207134,
    29445, 104182, 130000, 31673, 75991, 52927, 35647, 48587, 85485, 144444, 166048, 53235,
    234940, 26237, 26689, 47381, 97039, 55917, 111898, 29950, 27641, 37179, 180359, 143037, 95202,
    26386, 197458, 60330, 48430, 21719, 151434, 131567, 2387, 182034, 208182, 142277, 53834,
    237663, 194256, 50259, 34324, 36022, 50272, 147173, 131734, 311608, 145861, 86723, 223625,
    72310, 51065, 13678, 208254, 305149, 218303, 93943, 176537, 5870, 125560, 265701, 235848,
    28013, 49271, 275529, 281268, 38433, 121422, 69770, 81870, 33169, 35830]
private theorem eq46 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 18 30 m46 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [36308, 81903, 25457, 27271, 33413, 27280, 35171, 203122, 58958, 192658, 59272, 154027, 25794,
    740, 28436, 8390, 470, 94163, 31701, 21183, 343, 184063, 75029, 36632, 70449, 135789, 70384,
    236047, 102344, 178978, 52550, 144444, 192776, 257682, 145194, 8852, 9947, 92707, 82987,
    138343, 266612, 232113, 26237, 26689, 47381, 97039, 191411, 111898, 239940, 27459, 35208,
    85356, 141230, 60063, 135322, 60330, 178974, 70509, 52946, 53235, 191304, 36210, 147490,
    40510, 234940, 186001, 137805, 247970, 10539, 100391, 112170, 55917, 237663, 97259, 72129,
    193814, 147173, 283550, 83333, 30603, 5072, 235848, 28013, 189487, 281268, 251403, 38433,
    245856, 293932, 193228, 33160]
private theorem eq47 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 18 30 m47 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [36308, 27288, 27271, 203122, 35171, 184930, 51937, 49, 236047, 21183, 75029, 8390, 343, 28436,
    118951, 70119, 36632, 145150, 115949, 145198, 9947, 70682, 92441, 29451, 221588, 80857,
    245077, 144161, 144444, 166049, 51156, 70913, 8934, 35892, 26386, 168754, 135322, 239918,
    60330, 175186, 21798, 186001, 259572, 146905, 247970, 232234, 130000, 111898, 29950, 35647,
    207302, 178974, 70633, 110450, 85747, 151434, 131567, 266612, 47381, 120108, 75427, 234969,
    223693, 117050, 237663, 184018, 166579, 224832, 119249, 152336, 12654, 40343, 311608, 86723,
    306283, 139809, 278534, 188656, 226608, 189586, 312001, 281264, 150439, 121422, 69770, 81870]
private theorem eq48 : m44 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 18 30 m48 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [8097, 28277, 35862, 20101, 25425, 39159, 25465, 104, 27271, 129787, 272318, 32699, 59012,
    33434, 20247, 74618, 49462, 28323, 25824, 27459, 36381, 20301, 224028, 8231, 81915, 204098,
    59179, 36460, 35149, 75029, 95177, 75868, 20956, 93268, 104136, 178978, 9947, 59259, 21209,
    145681, 32333, 79675, 515, 76729, 91172, 95858, 59489, 21386, 95485, 492, 115924, 198711,
    8392, 109922, 70119, 35623, 9162, 157526, 85139, 568, 36569, 1111, 217488, 135789, 1131,
    33458, 118569, 27653, 75886, 29445, 224069, 74683, 248216, 142219, 166048, 70463, 123747,
    224147, 1052, 208097, 36592, 21165, 38810, 52823, 52906, 157619, 221522, 50740, 9305, 184464,
    102356, 52578, 70682, 75991, 1692, 75930, 120034, 228252, 52444, 60063, 32463, 70509, 46023,
    424, 104595, 39592, 203341, 103086, 28746, 20854, 157600, 108604, 45991, 222639, 74864,
    221599, 60330, 102753, 228869, 151387, 21743, 144116, 23463, 130000, 37782, 52927, 53124,
    75077, 144444, 224179, 80457, 35185, 70641, 214270, 166612, 41629, 169228, 104182, 239401,
    231007, 26689, 10707, 11289, 230885, 34112, 112234, 244028, 229409, 179316, 138709, 147173,
    266764, 13541, 139025, 224937, 36041, 158452, 27641, 55534, 37179, 47209, 47403, 82921, 47340,
    52479, 48059, 21694, 21401, 143037, 21442, 219300, 258752, 21719, 151829, 3201, 173815,
    285288, 21585, 110486, 53143, 25889, 154884, 310462, 173749, 63047, 39929, 2214, 32523,
    234940, 135338, 224325, 39006, 26237, 35323, 224548, 318434, 31841, 116950, 118709, 129929,
    29325, 224560, 229379, 34249, 63811, 124920, 158369, 193814, 246116, 123652, 40879, 175563,
    158687, 23621, 244041, 40991, 169434, 111898, 146514, 138831, 111981, 55468, 224960, 274265,
    29994, 83908, 138886, 49587, 284621, 223405, 1734, 50042, 118580, 53235, 231808, 53278,
    151434, 135368, 128410, 60613, 216892, 53463, 53473, 131567, 77513, 36851, 2387, 199197,
    285102, 248156, 10539, 48836, 75404, 35707, 154107, 243964, 224352, 224371, 23303, 104997,
    55917, 119195, 78047, 105077, 224632, 2589, 124688, 4926, 40269, 53949, 122626, 204868, 4958,
    40840, 50259, 96612, 36022, 4246, 23589, 151660, 225056, 111819, 136365, 49044, 228442,
    116728, 55543, 51085, 29965, 13664, 208254, 63700, 46516, 182254, 131551, 30677, 283116,
    272426, 298488, 300488, 132240, 287148, 286067, 219859, 101164, 109379, 238063, 159388,
    257076, 225722, 42428, 305986, 93943, 225803, 94295, 164419, 78472, 5818, 87978, 65884,
    148397, 287738, 133009, 91960, 209278, 125564, 244121, 198183, 170304, 139809, 230551, 125729,
    325352, 286134, 229875, 15766, 244145, 292660, 136405, 262263, 73688, 226411, 6918, 43831,
    164735, 216659, 261401, 177374, 31205, 133836, 33104, 319166, 283008, 286186, 283429, 258409,
    201905, 264697, 149507, 188799, 44665, 276012, 306507, 78842, 227270, 275529, 44893, 106623,
    296383, 188835, 281268, 58198, 253358, 38433, 284127, 230143, 244314, 80177, 150085, 150103,
    18971, 268119, 288116, 244348, 234586, 19282, 74312, 258661, 153798, 227941, 212477, 273713,
    251823, 69770, 33169]
private theorem eq49 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [92301, 69953, 100208, 213931, 20193, 27313, 70027, 35541, 343, 59272, 20525, 36348, 80401,
    35208, 123713, 92342, 59353, 70887, 94163, 8553, 32682, 184400, 142166, 27516, 144161, 47355,
    33327, 74600, 25620, 280365, 39559, 52348, 102390, 131015, 110169, 110410, 212484, 39432,
    39525, 91358, 207134, 80800, 266633, 1756, 172231, 30149, 136769, 168877, 118624, 171820,
    70806, 27413, 20941, 102700, 26433, 166633, 168934, 110477, 280456, 54399, 310024, 40590,
    10673, 175291, 146271, 252261, 199499, 82316, 4166, 32557, 155050, 11524, 37076, 104886,
    29950, 146562, 39379, 171824, 59622, 48587, 9735, 206717, 33779, 197042, 36210, 22377, 61976,
    231464, 40105, 271504, 146200, 230748, 232385, 194256, 86949, 224832, 232499, 96692, 147252,
    72259, 130027, 246386, 253405, 184624, 101023, 87145, 23689, 158865, 218303, 245706, 280577,
    282917, 290930, 286297, 319061, 209373, 244486, 188656, 81599, 275322, 195628, 89666, 267532,
    266001, 188758, 157419, 107207, 312840]
private theorem eq50 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 18 30 m50 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [16, 20085, 92301, 25272, 8145, 206552, 35541, 102644, 277969, 31741, 36627, 150786, 58958,
    95806, 59449, 154026, 20525, 74788, 20628, 39432, 245792, 39525, 104526, 27426, 235683,
    115959, 92706, 70823, 91344, 70972, 203394, 21301, 244421, 54399, 10549, 284811, 54126, 92304,
    198525, 145676, 245988, 96246, 218207, 39559, 93408, 1099, 122289, 237494, 252450, 269259,
    1756, 190584, 207420, 23146, 10673, 175291, 199015, 135463, 124563, 4760, 181586, 80221,
    118317, 155095, 219315, 221605, 83519, 172231, 22377, 85862, 151492, 146201, 206789, 91452,
    22599, 86949, 105238, 124460, 204903, 26880, 193495, 96656, 138771, 229449, 77338, 259321,
    35735, 147252, 253405, 199743, 246333, 120845, 61840, 245706, 289944, 290930, 6722, 173039,
    244486, 34679, 275326, 260230, 155997, 244300, 121321, 294435, 162789, 25065, 227913, 323435]
private theorem eq51 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 18 30 m51 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [16, 20085, 92301, 91129, 69953, 100208, 184063, 206552, 35541, 277969, 36627, 27313, 33448,
    59272, 48327, 35208, 239919, 94163, 27516, 59353, 245792, 70972, 8553, 25620, 280365, 39525,
    8332, 212484, 39432, 115959, 145676, 92706, 70823, 91344, 203394, 110169, 33323, 284811,
    168877, 146562, 27426, 171820, 96184, 39559, 59622, 185690, 27413, 36135, 1099, 20941, 102700,
    266633, 26433, 54399, 30149, 23146, 310024, 40590, 10673, 175291, 82316, 179286, 32557,
    155050, 11524, 37076, 87145, 124563, 198525, 96246, 52348, 9735, 104526, 207134, 122289,
    118317, 219315, 1756, 110477, 51189, 36210, 85862, 61976, 231464, 207420, 80620, 144204,
    271504, 10549, 231836, 146271, 232499, 77338, 12542, 184624, 246333, 118624, 23689, 245706,
    280577, 290930, 188648, 27020, 319061, 125446, 253784, 317949, 173039, 244486, 294922, 275326,
    7752, 188758, 155997, 149946, 210985, 183630]
private theorem eq52 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 18 30 m52 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [25272, 75778, 69953, 102644, 343, 213931, 95806, 142205, 70009, 20525, 228207, 27426, 280365,
    80401, 92342, 59353, 59449, 245076, 33327, 8553, 27516, 74788, 145676, 237028, 31673, 92304,
    198525, 184400, 245792, 115959, 245988, 59831, 39559, 21301, 110169, 287153, 54126, 74708,
    70887, 218207, 203394, 104526, 80800, 1099, 118963, 269259, 190584, 60105, 70806, 1317,
    100423, 48587, 27473, 252450, 181586, 70633, 72410, 155095, 10393, 54399, 77971, 259574,
    23146, 10673, 175291, 10788, 199499, 223693, 55966, 82316, 229449, 37078, 83857, 29950, 23689,
    124563, 92706, 122036, 80221, 33777, 85751, 22377, 40105, 271504, 146201, 100396, 102067,
    116913, 53680, 184863, 158322, 194256, 86949, 54041, 4166, 224832, 193495, 232499, 96656,
    138771, 34344, 104877, 35735, 147252, 253405, 248411, 22845, 142577, 146562, 120845, 61840,
    200258, 274415, 282917, 300664, 200855, 225961, 285217, 112961, 250495, 6314, 153224, 173039,
    244486, 201544, 275326, 267532, 155997, 244302, 313191, 118916, 294435, 312840, 25065, 227913,
    285199]
private theorem eq53 : m49 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 18 30 m53 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16, 8097, 92301, 35862, 25457, 58958, 51563, 25425, 25344, 20101, 27271, 20193, 69953, 33413,
    35541, 27313, 91129, 76679, 100208, 49462, 36348, 224028, 33434, 28359, 33448, 28323, 59012,
    184063, 20301, 27459, 75029, 59272, 36460, 75868, 8553, 59179, 95485, 94163, 35208, 25564,
    212484, 32682, 184400, 178978, 123713, 39379, 171824, 213071, 9947, 492, 189806, 59463, 25620,
    280365, 145681, 104136, 135789, 59489, 207134, 110245, 224069, 70463, 142166, 123772, 52578,
    21165, 166048, 51966, 248216, 1111, 27653, 50905, 92422, 33323, 33458, 123747, 224147, 82921,
    184464, 92543, 47355, 103086, 157619, 60063, 36135, 80457, 35185, 70641, 45839, 50740, 96184,
    71673, 39559, 91358, 20862, 180359, 144444, 70509, 20941, 102700, 198079, 32005, 30149, 97296,
    171820, 118569, 9305, 39592, 203341, 52927, 52348, 45991, 222639, 228252, 52444, 180800,
    228869, 83088, 10272, 104182, 173749, 144204, 271504, 310024, 40590, 26689, 184591, 72129,
    22758, 55468, 51050, 55534, 55543, 112026, 39432, 39525, 47403, 208097, 47340, 102356, 143037,
    271057, 27413, 102753, 219300, 266633, 26433, 124197, 1756, 197042, 53229, 52946, 72566,
    172231, 61976, 23059, 231464, 36851, 135338, 10549, 154107, 35323, 146271, 93464, 78047,
    231296, 4926, 23463, 158369, 40269, 122626, 103355, 82316, 229409, 193814, 30485, 232499,
    147173, 244041, 72259, 111898, 224960, 274265, 27641, 146562, 101023, 14018, 37179, 52479,
    206717, 172142, 4778, 214270, 3201, 172176, 23002, 25889, 53235, 231808, 2122, 36210, 237518,
    280456, 63047, 71301, 154920, 138343, 40510, 234940, 2387, 285102, 10539, 163402, 190731,
    10202, 26237, 224352, 173878, 23303, 119195, 163618, 53834, 158054, 34214, 3696, 124688, 4899,
    237663, 217963, 246116, 143596, 138709, 50259, 62567, 36022, 30531, 23589, 151660, 32557,
    23621, 12621, 283550, 246386, 253405, 184624, 118624, 72310, 32110, 30603, 51085, 29957,
    87145, 13678, 55605, 208254, 54221, 83908, 301857, 222464, 287340, 280577, 103659, 257076,
    179491, 147963, 282917, 290930, 225722, 231576, 93943, 78472, 286297, 170060, 176537, 65884,
    287216, 245260, 66451, 137903, 235848, 28013, 236365, 285540, 88879, 121015, 6918, 294922,
    177374, 44065, 275322, 47865, 270223, 161705, 188758, 188799, 49273, 127179, 142116, 7895,
    306507, 78842, 275529, 308385, 167789, 58427, 310333, 231711, 326779, 253198, 35080, 69770]
private theorem eq54 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, 3, -3) (0, 1, 1) c54 =
  m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [36304, 31656, 25306, 740, 38709, 236047, 8491, 470, 188996, 130985, 36207, 76747, 102643,
    52024, 8231, 20247, 82747, 32332, 20716, 95149, 92707, 83011, 81915, 8332, 39223, 21122,
    235722, 54399, 11289, 47381, 48137, 37780, 141207, 9030, 74683, 60105, 70887, 21118, 102731,
    151212, 22186, 192776, 80800, 237494, 197087, 194412, 80307, 137805, 53593, 60652, 224371,
    175291, 100391, 111066, 236153, 102996, 4755, 43291, 275383, 326443, 295690, 36288, 234586,
    150782, 203118]
private theorem eq55 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 18 30 m55 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [35092, 39159, 66, 28277, 109775, 115850, 129787, 76747, 277969, 8231, 20247, 48327, 204098,
    206552, 239919, 70887, 70823, 221522, 203218, 85139, 79623, 36592, 22186, 205895, 29445,
    118317, 46023, 39006, 10673, 81915, 91172, 198711, 1131, 223839, 198800, 8951, 74864, 237494,
    75149, 21719, 173815, 151492, 207420, 224325, 224371, 214443, 5013, 228442, 11524, 37782,
    46516, 101164, 109379, 27020, 287738, 133009, 258409, 267532, 227081, 276012, 288116, 234586,
    19282]
private theorem eq56 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 18 30 m56 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [35092, 39159, 66, 28277, 740, 115850, 109775, 25306, 76747, 277969, 129787, 8231, 48327,
    102643, 36207, 204098, 59125, 100351, 836, 83011, 10673, 51790, 81915, 188996, 95149, 70887,
    92707, 205895, 229499, 79623, 60105, 151212, 22186, 287527, 240113, 237494, 60674, 33779,
    151492, 224371, 100391, 214443, 102996, 131734, 219421, 37780, 186332, 109379, 318165, 323177,
    275383, 24706, 149817, 36288, 19282]
private theorem eq57 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 18 30 m57 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [39159, 28277, 25306, 129787, 8231, 76747, 343, 188996, 8491, 95149, 204098, 20247, 48327,
    70887, 91172, 20716, 221522, 36207, 32333, 75991, 36569, 70806, 80514, 102390, 80800, 32463,
    29445, 34006, 168934, 54399, 29950, 83333, 37780, 81915, 74683, 104595, 1131, 48587, 74864,
    21719, 173815, 33779, 235722, 110486, 310462, 128410, 224371, 175291, 11289, 232385, 103002,
    103474, 158452, 5582, 287738, 323177, 125564, 280107, 195628, 36288, 234586, 19282, 35830]
private theorem eq58 : m54 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 18 30 m58 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [20109, 39159, 25465, 69953, 25306, 20193, 106, 27271, 32699, 35149, 224063, 20247, 213931, 142,
    74618, 70009, 31673, 8231, 81915, 20525, 115924, 74600, 95177, 224071, 50740, 8553, 228207,
    20956, 80401, 492, 32682, 8392, 76729, 32333, 9947, 217488, 91172, 76775, 280365, 343, 92342,
    241822, 49801, 184400, 47172, 59489, 248216, 70887, 70913, 95858, 109922, 144407, 59353,
    171820, 39475, 115949, 217116, 74683, 123747, 33327, 20772, 27516, 184464, 21386, 110169,
    70119, 144161, 36569, 208097, 102390, 27473, 29445, 224147, 165704, 207302, 21165, 27413, 424,
    120272, 48059, 237028, 151074, 45991, 222639, 1098, 79936, 287153, 276355, 102356, 71673,
    52823, 85456, 48587, 77158, 60063, 39625, 26386, 110410, 60279, 74864, 35199, 102837, 1678,
    230406, 144444, 83006, 178974, 124182, 198079, 29051, 60105, 82925, 70682, 70806, 157600,
    102700, 96223, 269259, 110479, 158203, 224732, 271504, 146304, 169565, 23463, 280482, 175376,
    1052, 20862, 26127, 60330, 33616, 70633, 206365, 168146, 219300, 22209, 168934, 110450, 21798,
    80857, 137308, 30149, 22438, 172314, 47669, 142270, 34093, 223693, 229377, 141578, 54041,
    23500, 246116, 72890, 77701, 179027, 248334, 224937, 147252, 271912, 80796, 172122, 112026,
    166086, 8934, 59622, 21694, 151387, 21719, 91218, 141497, 173815, 33777, 172176, 53200, 23002,
    310462, 173749, 128410, 60613, 22377, 53473, 77500, 71421, 23059, 245544, 36851, 259574,
    63076, 248156, 34051, 231007, 75404, 208168, 175291, 169307, 120108, 31841, 230748, 278030,
    268545, 124876, 199499, 100780, 2527, 34166, 199844, 214449, 111567, 82316, 2791, 63869,
    103002, 224784, 4166, 224832, 119249, 62567, 112376, 96612, 4242, 175563, 34344, 131734,
    228442, 35735, 40343, 37078, 86723, 203653, 29950, 121656, 55468, 96872, 129628, 232327,
    13678, 79745, 23710, 50147, 274197, 118980, 53255, 179224, 85747, 123451, 151434, 135368,
    222221, 313911, 206722, 131567, 2387, 219560, 71964, 169036, 224352, 224371, 121498, 23324,
    229587, 34186, 232385, 124688, 194256, 80705, 128358, 224739, 224758, 225007, 241980, 50259,
    34324, 146402, 108986, 63396, 232499, 229449, 5055, 118791, 40920, 175370, 219511, 112454,
    12621, 40991, 259326, 199699, 72259, 111898, 83857, 146529, 253405, 248411, 224960, 235615,
    87145, 23689, 83908, 63700, 268787, 164090, 300488, 174961, 184149, 225338, 222465, 64824,
    5480, 232903, 157045, 282917, 225722, 186523, 157085, 148255, 244912, 233049, 283621, 231596,
    93943, 186583, 305333, 315814, 87978, 65884, 287738, 65920, 209278, 293248, 225886, 125564,
    200855, 66137, 229711, 160254, 166980, 139809, 245260, 233386, 286224, 112961, 326199, 283742,
    6314, 298401, 33097, 319876, 244145, 280107, 235439, 140453, 245276, 73688, 16255, 88899,
    324548, 67290, 247069, 271590, 188656, 281525, 257255, 233942, 262509, 282134, 48221, 318326,
    195628, 89666, 17087, 245280, 268936, 286479, 188799, 74066, 134611, 276012, 7949, 215762,
    286955, 275529, 44893, 281264, 297373, 307373, 284127, 202666, 244302, 313460, 244314, 80177,
    244348, 244751, 243840, 285199, 33160, 69688, 69770, 91097, 115721, 19957, 33169]
private theorem eq59 : m43 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [31656, 74552, 25425, 73, 35862, 47085, 27288, 116, 38690, 38709, 230854, 118671, 25333, 20708,
    51937, 36348, 8491, 228184, 123713, 27382, 95485, 212484, 188996, 145148, 145681, 118951,
    59702, 20301, 75868, 123772, 21122, 145549, 157619, 51156, 9030, 59552, 145198, 50905, 21118,
    107521, 145295, 145938, 59012, 33217, 130985, 25620, 28730, 35892, 47355, 80514, 28969,
    208015, 83088, 165717, 38810, 168042, 181880, 9735, 92422, 203234, 168754, 36207, 20941,
    141450, 108813, 34006, 145803, 152101, 248102, 72047, 121805, 100423, 103086, 9166, 52906,
    31934, 60774, 124197, 283531, 53229, 252209, 33697, 280456, 222712, 53593, 218122, 152336,
    172576, 130000, 146461, 12654, 236993, 168887, 199714, 120419, 39379, 35647, 21401, 221588,
    38744, 131003, 206717, 10280, 82490, 135346, 23046, 224349, 35323, 22493, 62062, 72696, 53734,
    2469, 184863, 86899, 37520, 193364, 103355, 47493, 62377, 108865, 117297, 41445, 96656, 12478,
    83293, 75555, 311608, 104926, 306283, 231353, 235097, 147418, 37780, 137368, 143264, 235980,
    238032, 182445, 191620, 280599, 157039, 98407, 65562, 98653, 225803, 65802, 139600, 287216,
    323752, 323177, 220246, 286510, 113062, 121015, 226608, 271631, 283008, 283413, 187685,
    128762, 312001, 44665, 90507, 58598, 196082, 18971, 107207, 153825, 228784, 150439, 74422,
    99972, 135279, 119763, 81870]
private theorem eq60 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 18 30 m60 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [8097, 28277, 25425, 35862, 38690, 203158, 129787, 102644, 51447, 25908, 25532, 95806, 204098,
    27459, 51937, 21209, 92304, 75029, 38810, 272318, 693, 145681, 74708, 198525, 75108, 20301,
    203234, 157526, 178978, 104595, 166048, 33458, 568, 118569, 36592, 276699, 60292, 121639,
    54126, 135789, 9305, 35623, 100423, 181880, 192771, 221522, 230825, 41629, 146808, 144116,
    139025, 36041, 158452, 37179, 47140, 70463, 27653, 198711, 52927, 103086, 9162, 52906, 143037,
    228252, 118963, 38744, 80221, 165815, 63047, 72608, 234940, 231837, 60652, 173878, 318434,
    230885, 55917, 112234, 55958, 124920, 96656, 130000, 23641, 37782, 131551, 85127, 52578,
    21401, 271057, 52444, 32463, 72410, 168381, 151829, 104182, 285288, 21585, 53143, 11038,
    76249, 231316, 32523, 40105, 135338, 48836, 154107, 156771, 35323, 10707, 100396, 245439,
    22493, 23303, 34112, 137337, 78047, 184863, 117126, 230753, 4926, 86949, 158369, 179316,
    204903, 158687, 23621, 248742, 104877, 49044, 27908, 122200, 274265, 51085, 208254, 182254,
    61840, 30677, 30691, 225146, 87578, 159062, 147843, 42241, 42428, 94295, 250363, 170304,
    286134, 177244, 160747, 216659, 31205, 201544, 226608, 161020, 319166, 283008, 84564, 126998,
    258409, 227270, 316018, 25065, 150363, 153825, 227941, 228784, 212477, 228821]
private theorem eq61 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 18 30 m61 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [8097, 31656, 74552, 25425, 35862, 35541, 204098, 25824, 36460, 272318, 36348, 20708, 20301,
    145681, 27313, 123713, 8491, 21209, 118671, 95485, 212484, 228184, 75029, 70463, 25620, 47959,
    75868, 59552, 75991, 39559, 104136, 50905, 213646, 157619, 59012, 33458, 9030, 277752, 568,
    47355, 9162, 221522, 230825, 83088, 135789, 118569, 178978, 52810, 143037, 166048, 36207,
    228869, 141450, 197042, 53229, 234940, 152101, 26237, 26689, 72047, 37520, 121805, 274265,
    37179, 39379, 27653, 52927, 35647, 103086, 38810, 80514, 9735, 271057, 228252, 32463, 20941,
    206717, 235722, 33697, 280456, 60652, 229567, 182034, 252261, 55917, 179316, 130000, 139025,
    49044, 27908, 96692, 199714, 71605, 138886, 131551, 4755, 21401, 52444, 102753, 10280, 166633,
    151829, 104182, 285288, 222712, 135338, 237524, 40590, 35323, 10707, 173878, 23303, 72696,
    34112, 112234, 2469, 78047, 86899, 53834, 83688, 4926, 103355, 204307, 36022, 147173, 158687,
    86709, 104886, 36041, 97656, 27641, 72310, 208254, 30677, 143264, 42428, 244908, 225803,
    139600, 286297, 176537, 323177, 323311, 220246, 242886, 226411, 244486, 121015, 271631,
    319166, 283008, 84564, 238907, 195692, 258409, 140985, 161705, 270358, 227091, 44665, 308385,
    316026, 188835, 213273, 178223, 150085, 18971, 36288, 234586, 107207, 247805, 153825, 227941,
    268009, 35830]
private theorem eq62 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 18 30 m62 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [8111, 74532, 74552, 47085, 203158, 38690, 76943, 230854, 69989, 136957, 51447, 20708, 25908,
    102644, 118671, 8370, 51937, 643, 70147, 21209, 25333, 272318, 207696, 145148, 145198, 92304,
    20301, 21118, 70907, 33217, 94164, 157526, 75108, 47140, 178978, 118963, 155080, 203234,
    54126, 120419, 20811, 33458, 52810, 96042, 181880, 38896, 221522, 36207, 38744, 20941, 3128,
    204440, 41629, 3556, 152101, 29329, 112234, 85127, 9208, 100423, 27700, 35892, 52906, 168042,
    192771, 168754, 28969, 261618, 60774, 166633, 21705, 252209, 76249, 247970, 38840, 34112,
    55958, 124920, 111610, 179286, 179316, 152336, 121805, 12654, 236993, 36041, 118624, 71605,
    231353, 37780, 135383, 4755, 52429, 9166, 31934, 52444, 9432, 131003, 279288, 168381, 145715,
    82490, 21585, 11670, 60986, 94493, 33697, 29225, 72608, 84950, 271892, 23046, 11207, 53593,
    100558, 10690, 35323, 100396, 173878, 112129, 230885, 2469, 86899, 32071, 4926, 55190, 302785,
    266712, 108865, 117297, 294584, 96656, 158687, 199714, 306283, 77774, 208254, 147418, 228297,
    30691, 225146, 293049, 238032, 182445, 280579, 147843, 303860, 42428, 325236, 254420, 314036,
    256137, 98653, 94295, 139600, 198174, 323311, 122719, 286510, 216659, 226608, 161145, 283008,
    78745, 153452, 220950, 312001, 90088, 90507, 196082, 107377, 75765]
private theorem eq63 : m59 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 18 30 m63 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [43, 38690, 25424, 27271, 192617, 47157, 142, 51614, 136957, 165446, 213929, 118940, 51634,
    207901, 27280, 59025, 35538, 206, 25532, 343, 203158, 20247, 115826, 109777, 27382, 92304,
    217037, 20586, 91172, 118543, 237446, 107463, 145148, 75852, 51937, 515, 51447, 214120, 70147,
    80403, 31902, 94164, 85127, 47140, 141188, 8431, 8527, 35578, 192698, 204548, 241822, 248216,
    165430, 79255, 115979, 175174, 212067, 275730, 231909, 245629, 109871, 224147, 52710, 21671,
    82925, 29428, 102829, 39689, 1678, 141289, 50905, 168042, 9398, 31934, 181880, 93427, 50025,
    38811, 145648, 165687, 47988, 145549, 1304, 96042, 207300, 36700, 79936, 47421, 91301, 237030,
    9166, 36645, 33256, 79663, 32455, 9874, 110030, 166485, 224143, 110362, 155084, 27553, 3088,
    71673, 25989, 273746, 38744, 151049, 1348, 85357, 28740, 189029, 70494, 48546, 21551, 230818,
    224118, 46206, 52834, 145640, 70787, 143747, 8973, 39592, 21371, 232067, 52625, 1892, 279288,
    151359, 83089, 1725, 179062, 182261, 96308, 237523, 131351, 102714, 61213, 138471, 32509,
    263726, 283531, 77864, 151892, 259296, 131287, 82490, 168934, 224281, 172176, 21823, 172202,
    252209, 54278, 53274, 53282, 224533, 71123, 271892, 189320, 237597, 259572, 232040, 189913,
    11207, 30149, 271506, 37268, 154733, 29049, 249281, 11267, 224349, 45890, 10690, 188435,
    146952, 154985, 171905, 123429, 36916, 71513, 80894, 12013, 29329, 242045, 222432, 231296,
    86899, 237721, 168486, 232157, 136975, 163926, 2844, 62521, 152336, 123678, 62567, 50276,
    237685, 96656, 152440, 54126, 23671, 147418, 37780, 37808, 172653, 224705, 52350, 60525,
    224237, 237568, 206001, 40402, 185825, 173815, 198920, 10881, 21585, 10930, 216305, 110479,
    146756, 93570, 27769, 144608, 22319, 110602, 22321, 120093, 3316, 128300, 203538, 53365,
    29225, 41226, 122094, 172264, 1878, 173960, 3539, 10523, 104583, 247970, 120486, 172029,
    33737, 208168, 102077, 116281, 205953, 146304, 100563, 232378, 111373, 84989, 29668, 13115,
    54757, 232232, 11450, 112226, 109596, 180295, 199844, 230753, 3722, 111516, 33831, 237622,
    158319, 53869, 72798, 131867, 230710, 237813, 55133, 2715, 87013, 236789, 62329, 245472,
    47493, 47516, 105245, 104809, 237679, 249816, 146402, 63382, 79909, 22711, 50127, 197117,
    77703, 63448, 132095, 12478, 82032, 61748, 147367, 4467, 63573, 55593, 54132, 169179, 41604,
    83908, 27005, 12945, 3083, 32933, 110445, 60986, 92572, 85731, 2122, 54496, 95318, 26215,
    46082, 219560, 47368, 185785, 94573, 230885, 103157, 100841, 71541, 211261, 117114, 34214,
    158076, 104758, 34233, 87239, 179105, 248310, 124360, 189811, 144542, 105161, 118366, 302785,
    182295, 111594, 194082, 230522, 27902, 55365, 4049, 138676, 78147, 13921, 4166, 4195, 117297,
    225046, 158413, 63404, 105282, 4323, 111720, 225056, 116689, 55468, 120827, 97677, 235099,
    145715, 179005, 53189, 102813, 199777, 83597, 55926, 54980, 251922, 165869, 112310, 169403,
    217178, 83698, 26833, 194332, 124460, 218139, 130584, 78274, 54156, 237827, 103564, 235775,
    298488, 225146, 91765, 237866, 141731, 237888, 237926, 283558, 64393, 225212, 261783, 174961,
    235126, 274274, 232671, 159116, 325540, 197692, 14307, 236846, 142389, 238026, 307892, 181129,
    263902, 179397, 182423, 238032, 256073, 194569, 280597, 155418, 238067, 238111, 327946, 98336,
    257077, 42187, 238134, 148031, 324904, 108275, 306836, 238154, 320290, 139643, 141883, 172820,
    159944, 235289, 42659, 88121, 194737, 250301]
private theorem eq64c0 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [88228, 221934, 160211, 73533, 139793, 298439, 229121, 233320, 286661, 15548, 245009, 319220,
    317150, 42862, 238252, 298743, 271569, 220343, 238293, 117518, 119369, 197958, 170478, 228566,
    318011, 261276, 298136, 238313, 230782, 192232, 129565, 286760, 212705, 167613, 113400,
    218378, 258176, 320567, 82604, 238485, 238506, 122830, 272845, 16296, 88927, 233711, 250898,
    252917, 238570, 238582, 284422, 272029, 113699, 38156, 286847, 233782, 251003, 161129, 238684,
    281527, 244659, 226694, 252972, 238713, 230809, 325607, 57085, 284490, 217623, 67792, 286873,
    122863, 270125, 229937, 34711, 184250, 238742, 161413, 219124, 307977, 238805, 226908, 238822,
    247270, 238863, 323072, 190187, 305639, 44112, 195605, 155847, 317422, 7560, 281142, 281153,
    264588, 114510, 319049, 238870, 238890, 7670, 267474, 74017, 155897, 235511, 123686, 239757,
    313096, 325668, 46765, 46779, 90195, 81685, 294232, 215706, 195878, 57956, 301454, 114957,
    321666, 287001, 119957, 324155, 273274, 255780, 179924, 273292, 287024, 253732, 219072,
    115191, 58337, 106759, 38461, 74194, 178071, 165145, 58386, 171468, 227360, 294247, 284709,
    213820, 162296, 218929, 31472, 178134, 238998, 103945, 239033, 239046, 227391, 127489, 178188,
    304877, 239062, 178204, 58553, 299569, 287061, 18713, 270749, 310834, 157403, 69106, 221262,
    18884, 58598, 255893, 45089, 239129, 118480, 99610, 316344, 309771, 19012, 239155, 265086,
    79572, 243712, 239180, 239184, 108459, 243760, 101525, 216152, 239226, 135102, 230176, 273707,
    127846, 180208, 166453, 123082, 285191, 135198, 38676, 107377, 228074, 239321, 183615, 239347,
    190534, 20039, 240546, 273479]
private theorem eq64c450 : m64c0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [3, 58939, 20109, 115792, 47097, 47085, 51563, 35869, 69955, 69932, 8183, 74566, 154041, 84762,
    129787, 147, 59012, 28322, 20368, 69989, 177, 31740, 59108, 405, 118671, 50741, 230854, 33217,
    231896, 79675, 36391, 20956, 69968, 8553, 32755, 156684, 70009, 150787, 120419, 8685, 211175,
    135788, 35892, 145268, 20686, 217679, 222351, 145198, 102897, 25333, 740, 32748, 39462, 85149,
    39447, 25942, 79924, 59916, 213550, 59622, 52906, 85456, 118266, 154637, 31665, 115949, 93407,
    192771, 196334, 168386, 138180, 9990, 74600, 96247, 116239, 212081, 1071, 100423, 118247,
    32794, 20862, 766, 70981, 80514, 84891, 243885, 1734, 116416, 95120, 70887, 145520, 142677,
    151082, 218178, 145686, 82673, 31966, 138383, 208011, 124029, 86133, 11900, 1031, 213349,
    26331, 92542, 76132, 26355, 21285, 110145, 82987, 204595, 168441, 141332, 219314, 248658,
    60774, 124206, 108813, 60802, 83149, 168918, 92749, 100650, 244590, 241897, 197002, 112104,
    219603, 124876, 72000, 138422, 204772, 37367, 118762, 180994, 214330, 83631, 182169, 97232,
    122116, 108865, 232175, 138992, 63543, 146642, 52788, 35647, 45966, 33209, 207373, 72408,
    259488, 72533, 32004, 76218, 3288, 53145, 92834, 53255, 286542, 116850, 120405, 120053, 71895,
    230748, 94676, 63107, 179275, 240565, 137944, 34119, 124643, 135453, 93646, 12088, 3669,
    62204, 204855, 234991, 33845, 80701, 276747, 175484, 183754, 55309, 131505, 63881, 256051,
    240272, 121536, 120567, 232488, 287192, 5039, 232499, 34344, 118791, 304317, 141649, 158452,
    231353, 194399, 213391, 182353, 116738, 64128, 324194, 239535, 322388, 237135, 311415, 254229,
    168528, 225433, 232736, 64824, 235158, 225456, 273544, 34540, 98407, 236681, 222483, 194068,
    281776, 301914, 325413, 290951, 254562, 305333, 315816, 15213, 233219, 321835, 225902, 235325,
    265638, 225961, 88338, 125729, 42728, 84322, 177030, 318091, 177067, 294206, 205502, 209669,
    274107, 296270, 277452, 43957, 43975, 57059, 314971, 140719, 252309, 235925, 7234, 283458,
    306077, 89544, 255137, 89566, 57632, 179751, 73997, 325809, 177561, 315070, 7653, 210113,
    287961, 204409, 24631, 17087, 114546, 220948, 149493, 17363, 130739, 315129, 301436, 44729,
    216741]
private theorem eq65 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [217010, 49, 8163, 25306, 58994, 218, 145122, 116, 25465, 197995, 20559, 8390, 20606, 25390,
    82267, 470, 73, 121992, 84846, 20708, 52024, 76867, 34006, 79312, 36632, 184442, 145671,
    48462, 27588, 31827, 84924, 277657, 28471, 82811, 20671, 21208, 240803, 203388, 26380, 194427,
    208408, 70119, 27652, 116326, 31798, 47435, 107495, 70708, 163284, 1910, 182120, 78046, 87229,
    184018, 29858, 54052, 2818, 184206, 235754, 72325, 152715, 71644, 94744, 35769, 303601,
    159125, 159420, 292591, 236481, 281877, 15913, 250587, 240360, 293403, 255119, 185373, 140755,
    270285, 251351]
private theorem eq66 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 18 30 m66 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [25306, 58994, 20193, 104, 25465, 175, 203144, 277657, 51737, 108576, 8390, 32682, 79300,
    184442, 166607, 21155, 31827, 206552, 76729, 51843, 116326, 218648, 32724, 171792, 52024,
    80398, 52014, 29416, 27588, 138169, 221614, 332, 228207, 47209, 165704, 33980, 70708, 221569,
    203388, 26380, 118963, 60863, 189983, 131343, 257744, 81092, 60105, 245988, 138220, 184087,
    27652, 1131, 47715, 31798, 75991, 52823, 172133, 22965, 137120, 175204, 92558, 208434, 22537,
    182120, 208510, 53997, 3949, 131690, 268766, 168181, 34324, 235754, 103464, 231011, 146605,
    23689, 12888, 318829, 303601, 105828, 287340, 303860, 323005, 287616, 237419, 5835, 250310,
    135626, 255119, 185373, 327965, 182894, 140755, 44339]
private theorem eq67 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 18 30 m67 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [217010, 25306, 20193, 104, 145122, 218, 25457, 175, 277657, 108576, 8390, 95177, 25390, 92332,
    20559, 73, 76729, 470, 39330, 21155, 92441, 206552, 52024, 34006, 20708, 36632, 20671, 145671,
    218648, 228207, 32333, 79312, 32682, 59552, 52014, 165704, 33980, 26380, 2816, 235754, 81092,
    70119, 28471, 82811, 60105, 28730, 52823, 272326, 1910, 228891, 51355, 96965, 22537, 218120,
    208510, 2581, 184018, 53997, 93708, 62341, 232463, 235077, 257744, 268766, 229449, 117372,
    131735, 72325, 23689, 35769, 287340, 237419, 276414, 125635, 112961, 177076, 250587, 267287,
    293403, 255119, 308910, 75710, 140759, 307623]
private theorem eq68 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 18 30 m68 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [217010, 58994, 25465, 145122, 218, 51737, 197995, 48320, 183659, 20559, 25390, 332, 79312,
    82267, 73, 76729, 115890, 138220, 84846, 31827, 206552, 36632, 20671, 52108, 145671, 27652,
    76867, 34006, 171792, 52024, 184442, 165704, 27588, 249766, 277657, 80398, 116326, 21257,
    221569, 203388, 221614, 131401, 194427, 40812, 208408, 32720, 51843, 47715, 31798, 70708,
    240803, 52823, 80252, 21719, 175204, 54260, 228891, 80312, 208434, 22537, 116988, 182120,
    119886, 78046, 208510, 87229, 29858, 206418, 3949, 48163, 279468, 103464, 81092, 40883,
    131735, 231011, 72333, 12888, 22116, 94744, 318829, 256650, 310871, 303601, 287340, 292591,
    276598, 237419, 236481, 51516, 185373, 249081, 182894, 223256, 251351]
private theorem eq69 : m65 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 18 30 m69 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [25272, 115792, 25306, 75778, 20153, 20193, 35869, 25465, 92355, 47085, 104, 154041, 123712,
    129787, 413, 203144, 141161, 161, 206552, 25402, 47127, 47114, 75895, 26044, 93279, 104156,
    51737, 142205, 20525, 79300, 35649, 463, 33217, 272318, 25790, 20368, 32682, 31673, 76729,
    48043, 156684, 611, 211173, 231187, 8610, 21242, 184442, 39416, 85618, 31755, 8415, 92380,
    280365, 102897, 228207, 193982, 171792, 52014, 79616, 60105, 29416, 21355, 91338, 76969,
    79924, 283444, 241869, 20699, 21155, 138169, 218648, 219236, 79213, 166086, 1645, 21285,
    21559, 154820, 1362, 28612, 1209, 31827, 118963, 163214, 70907, 30013, 145422, 118173, 70723,
    144324, 9835, 82673, 245988, 217665, 92542, 93407, 118247, 21411, 156817, 192771, 39638,
    243885, 239372, 31952, 85563, 52249, 10712, 124088, 22493, 239385, 53674, 96479, 102944,
    185994, 32724, 52672, 1111, 138220, 208097, 165704, 100423, 52491, 203491, 95273, 218182,
    9108, 52823, 21426, 145686, 203388, 26380, 110047, 50147, 96216, 168381, 172145, 151153,
    175204, 100650, 213117, 129894, 189983, 34043, 185354, 129416, 154052, 181930, 204855, 4891,
    124688, 72080, 131505, 4964, 103445, 4246, 103464, 81092, 40323, 232183, 32578, 37852, 47209,
    1131, 45966, 21694, 38896, 197201, 155095, 131798, 145736, 192736, 4831, 33777, 39992, 228369,
    197002, 93453, 110627, 138325, 110425, 212120, 120053, 10114, 116416, 131343, 137091, 248156,
    154959, 224245, 100328, 77546, 60652, 47380, 289885, 55823, 248807, 22537, 172065, 54907,
    53834, 208510, 97232, 208539, 3875, 32085, 257744, 83782, 144560, 111819, 207018, 232557,
    272278, 23710, 123498, 95120, 71192, 151127, 198638, 48059, 172133, 207373, 269259, 1911,
    91396, 75186, 74889, 124206, 242110, 204157, 95288, 110450, 146000, 110894, 29210, 146808,
    63047, 22377, 189307, 119124, 251899, 110816, 194250, 48836, 96225, 172314, 219453, 96328,
    230255, 26720, 172034, 122587, 54701, 124332, 192838, 117126, 229587, 48864, 62204, 186062,
    62274, 37049, 141578, 276747, 53997, 175484, 55192, 111567, 111614, 55358, 199283, 55420,
    217196, 131690, 268766, 239491, 103011, 295223, 242223, 138992, 163719, 26932, 231011, 141649,
    158452, 269319, 23689, 12888, 46516, 139080, 55668, 158841, 231030, 132287, 105828, 208833,
    219869, 84086, 292897, 273528, 159482, 108223, 301671, 323005, 222493, 289948, 194068, 98486,
    287616, 237419, 280722, 139658, 33056, 95689, 231043, 225894, 56181, 250310, 189372, 226070,
    34654, 246719, 229785, 226141, 112961, 246730, 125792, 6250, 140081, 6746, 318091, 319545,
    148535, 215284, 194046, 295048, 216659, 149093, 113584, 117690, 67344, 273639, 239692, 239705,
    140719, 226736, 134207, 247248, 57515, 306077, 295432, 311949, 238907, 198334, 255341, 114546,
    229990, 190927, 44459, 202099, 319326, 216756, 38348, 281264, 185263, 173282, 326637, 90339,
    298555, 291351, 251446, 248478, 99283, 284534, 167114, 284127, 45168, 289773, 46907, 27187,
    19121, 239868, 245345, 99745, 19282, 230198, 313255, 252424, 19351, 279056, 239877, 241196,
    223367, 251662, 329452, 135268, 234791, 69793, 302593, 183585, 211111, 294324, 100185]
private theorem eq70 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [20109, 240037, 69955, 20121, 31740, 168021, 8553, 8392, 115890, 8183, 70009, 287, 150787,
    85243, 50741, 175152, 332, 69989, 145268, 257653, 224069, 8685, 39246, 130984, 116239, 213100,
    25764, 76747, 70094, 32765, 108576, 48337, 145198, 76132, 192637, 59086, 206320, 52906,
    100360, 180617, 207953, 154874, 60560, 51843, 49801, 25942, 1272, 1319, 74746, 120651, 36182,
    28969, 138383, 60863, 240105, 26331, 35647, 52522, 151074, 130484, 196334, 219314, 151387,
    83108, 223609, 92503, 54260, 92759, 291323, 182080, 71895, 146905, 46099, 72000, 2469, 163875,
    182169, 33845, 183754, 37056, 37586, 168181, 108865, 236167, 302868, 235754, 232499, 40883,
    21634, 194399, 208245, 94751, 263937, 305286, 34540, 109666, 236681, 274722, 240320, 212677,
    153101, 148552, 277452, 313844, 181631, 57132, 7234, 73997, 325809, 17087, 315131, 44729,
    58447, 215901, 227392, 213294, 297585]
private theorem eq71 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 18 30 m71 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [51542, 8111, 204108, 28277, 79171, 145129, 70009, 203176, 332, 49816, 20224, 228163, 287, 292,
    8392, 51843, 96051, 31741, 39228, 130984, 28554, 48527, 94474, 1060, 74708, 217488, 224069,
    32765, 116218, 203368, 59635, 145558, 1227, 231286, 97160, 95177, 21335, 203348, 21401,
    109978, 81921, 207953, 60560, 41211, 158511, 54495, 171901, 240253, 37502, 182254, 48320,
    36569, 9219, 1317, 198808, 85368, 74746, 59854, 92503, 171879, 54260, 305207, 29276, 257689,
    217996, 219601, 100775, 254025, 266662, 48894, 203622, 211277, 124762, 37586, 87370, 186246,
    164183, 5818, 139830, 240320, 126399, 283820, 43995, 312315, 128700, 138113, 227295, 115219,
    296802, 215901, 212285, 150103, 258644, 322284, 327460]
private theorem eq72 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 18 30 m72 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [51542, 8111, 204108, 79171, 168021, 8183, 69989, 31741, 292, 287, 8392, 39228, 1060, 76747,
    203368, 96051, 1227, 74618, 74708, 217488, 95177, 224069, 32765, 203348, 59635, 145558,
    100606, 203294, 175303, 97160, 59086, 1317, 109978, 74746, 144444, 269240, 158511, 175291,
    240253, 36569, 116218, 9219, 52522, 1561, 9193, 207125, 171879, 10497, 182080, 29276, 230347,
    10149, 229567, 219601, 48894, 163652, 86949, 203622, 124762, 55338, 37586, 232319, 87370,
    186246, 235193, 305286, 139830, 250503, 277452, 16673, 7234, 315131, 227295, 90370, 115219,
    296802, 58447, 297585, 287312, 150103]
private theorem eq73 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 18 30 m73 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [20109, 35157, 240037, 20121, 177, 73, 79171, 145129, 28501, 8553, 8183, 168021, 115890, 70009,
    49816, 204108, 82777, 198521, 332, 69989, 48320, 240400, 36413, 165494, 39228, 116239, 76747,
    145268, 39246, 145198, 28554, 21257, 130984, 1060, 76132, 120651, 97160, 183659, 70094, 32765,
    1319, 74746, 180617, 36182, 60560, 40812, 302868, 206320, 51843, 36569, 108883, 1272, 48501,
    203348, 96051, 9193, 130484, 196334, 204595, 28969, 185058, 219314, 10280, 83108, 54260,
    129701, 92759, 305207, 291323, 241349, 229567, 46099, 219601, 72000, 2469, 163875, 183754,
    168181, 108865, 235754, 40883, 175719, 194399, 94751, 263937, 109666, 322662, 23845, 176375,
    78467, 139830, 240320, 153101, 126399, 57132, 7234, 79520, 296802, 215901, 213294, 19113,
    101486, 183335, 319025]
private theorem eq74 : m70 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 18 30 m74 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [39159, 58939, 69919, 25306, 47085, 20193, 51563, 69955, 69932, 25457, 8183, 92355, 141161,
    69989, 39191, 147, 175, 123598, 8390, 33217, 20525, 70009, 50740, 32682, 224063, 47114, 31673,
    231896, 108576, 228207, 32724, 32333, 118671, 49801, 70119, 79300, 231187, 280365, 20699,
    257653, 39462, 217665, 52906, 76729, 31698, 224110, 197444, 39330, 145198, 165786, 52014,
    70907, 21155, 70972, 9711, 948, 175186, 144161, 29416, 116239, 208097, 145520, 198666, 166607,
    218648, 70633, 115949, 70913, 59622, 21694, 118173, 204630, 33588, 60105, 52692, 166086,
    35647, 192771, 118963, 100423, 45966, 59635, 100606, 52823, 85456, 144444, 28969, 70509,
    269240, 151387, 33777, 245988, 165704, 151074, 82987, 138383, 50147, 60774, 151153, 100650,
    110573, 22377, 137091, 169036, 175291, 175303, 22537, 241398, 231353, 2999, 272326, 22965,
    72533, 154874, 84935, 4831, 230363, 21798, 310462, 61043, 131343, 281627, 248156, 231007,
    230347, 22438, 172314, 47669, 116180, 22493, 112104, 119046, 219603, 124876, 169565, 112129,
    138422, 223693, 296907, 103201, 2527, 229587, 53997, 214449, 175484, 242175, 62341, 211277,
    87312, 55338, 131690, 34324, 112376, 229449, 81092, 108996, 40323, 131734, 169491, 232319,
    13678, 95401, 23689, 272278, 123498, 31972, 269259, 74889, 190568, 204157, 110450, 261565,
    53255, 222221, 197002, 206722, 83067, 235008, 71421, 119124, 154959, 122522, 241349, 48836,
    35323, 120108, 48022, 54670, 55838, 117126, 208510, 158055, 2581, 4874, 229282, 204855,
    234991, 194256, 33845, 122116, 141578, 63812, 55190, 105209, 62377, 199099, 151620, 224840,
    268766, 50259, 119249, 108865, 232175, 295223, 232499, 34344, 118791, 61739, 121785, 81254,
    230302, 239535, 64354, 105828, 287340, 84086, 235158, 225456, 273528, 235193, 217335, 276598,
    303860, 34540, 250112, 157045, 147993, 235214, 284347, 236681, 222493, 14810, 194068, 237419,
    276414, 84232, 305333, 315816, 207229, 66049, 112721, 130327, 56181, 250310, 129516, 172942,
    125635, 139809, 122719, 230551, 75677, 15625, 112961, 312921, 216659, 277452, 313844, 298771,
    250935, 43957, 140586, 241482, 233763, 117690, 305483, 173161, 182765, 161145, 140719, 38206,
    7234, 16737, 117729, 140755, 306077, 57632, 38265, 47865, 73997, 325809, 315056, 7653, 17087,
    198334, 114546, 260168, 267501, 17363, 315131, 273203, 266233, 171193, 82394, 281264, 173282,
    171279, 326637, 90339, 291351, 251446, 188141, 227510, 69180, 192485, 202713, 221306, 221320,
    117989, 241577, 45168, 322267, 216114, 245345, 241196, 251662, 128082, 234791, 268014, 25195,
    183585, 69844]
private theorem eq75 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 74552, 217010, 84762, 20109, 20174, 31740, 35869, 230854, 150787, 59012, 8553, 20559,
    118951, 129787, 8685, 59108, 95120, 20708, 142677, 116034, 492, 92441, 25942, 25333, 47172,
    175152, 157600, 36207, 74600, 95177, 20956, 740, 39447, 212081, 20854, 766, 70981, 198079,
    120419, 224071, 463, 32748, 21118, 145422, 32794, 218178, 145686, 70473, 118266, 138180,
    243885, 9990, 82673, 208011, 86133, 112240, 34194, 182169, 77668, 36569, 198638, 26331, 92542,
    35892, 33980, 1734, 144091, 77882, 32004, 241897, 241911, 154693, 110777, 168980, 212600,
    63107, 180994, 124643, 93646, 62204, 80701, 184018, 232463, 131505, 188367, 63881, 256051,
    2816, 232488, 138992, 117372, 117385, 22094, 146642, 41829, 64128, 296047, 14146, 35769,
    237135, 105744, 225433, 64824, 132637, 264052, 98407, 326068, 214921, 112819, 194852, 165588,
    250891, 267287, 293403, 43975, 308910, 179813, 179837, 308328, 273080, 220948, 149493, 130739,
    44729]
private theorem eq76 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 18 30 m76 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [51542, 75778, 25272, 204108, 79171, 25402, 413, 26036, 272318, 25790, 74618, 118947, 142205,
    48043, 82184, 156684, 95792, 193982, 51737, 20956, 104, 203144, 154041, 95120, 35649, 217488,
    157526, 1227, 31952, 171792, 245076, 48337, 203368, 28955, 203294, 82673, 95177, 224069,
    80398, 35942, 80221, 1111, 1391, 79213, 21118, 52810, 1463, 47344, 1362, 70723, 38896, 118266,
    144324, 243885, 21313, 189983, 61579, 10712, 71487, 131505, 37852, 36569, 9219, 198711,
    102897, 1131, 1317, 27711, 218178, 76969, 154820, 1561, 283444, 155095, 168381, 131798,
    206612, 192736, 29210, 158511, 120453, 241625, 96225, 100328, 60652, 131472, 173981, 55823,
    80649, 172034, 130438, 54701, 54907, 34166, 53834, 4891, 124688, 97232, 122455, 4926, 86949,
    111614, 124762, 111637, 231011, 158452, 12888, 46516, 105821, 292897, 305286, 15092, 189372,
    139830, 245260, 324991, 138067, 204022, 286955, 235669, 185263, 294792, 227295, 298555, 90370,
    190406, 45126, 135268, 69801, 100185]
private theorem eq77 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 18 30 m77 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [74552, 20101, 49823, 20174, 95806, 26036, 230854, 25402, 106, 413, 82184, 272318, 206320,
    31740, 74618, 118951, 217488, 36413, 20956, 20708, 8685, 25764, 20669, 294287, 8231, 120419,
    74600, 492, 116003, 224069, 157526, 130379, 70682, 157600, 36207, 80221, 184400, 35942,
    203368, 20854, 203294, 21313, 20941, 95177, 39447, 52810, 25639, 59702, 35892, 38896, 26138,
    229219, 28646, 221588, 39761, 53473, 10712, 105168, 246116, 101024, 25333, 79213, 116342,
    1561, 180617, 118266, 144324, 206365, 151360, 41629, 85681, 84950, 23046, 188318, 71487,
    112240, 122164, 235601, 22094, 4582, 36569, 9947, 198711, 70887, 198638, 21118, 145422, 33980,
    75074, 131003, 204440, 280414, 144091, 2083, 141385, 180653, 154693, 110777, 3502, 23160,
    27833, 131472, 62062, 93646, 34166, 32950, 124688, 4926, 124920, 111567, 111610, 124762,
    111637, 77612, 2816, 4242, 232490, 167346, 51078, 35769, 225276, 64824, 98407, 153041, 15092,
    94821, 133222, 67236, 226535, 308910, 164867, 273080, 220948, 286955, 235669, 294792, 90370,
    90507, 313681, 284987, 227715, 196192, 100067, 150665, 163066, 163080]
private theorem eq78 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 18 30 m78 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [115792, 25272, 20109, 35869, 104, 25402, 230854, 413, 154041, 75895, 142205, 206320, 31740,
    47127, 32765, 272318, 129787, 28322, 20368, 8553, 156684, 48043, 85243, 59108, 74600, 51737,
    150787, 8685, 145268, 184442, 175152, 79616, 213100, 203144, 224069, 20669, 157526, 206552,
    8415, 32748, 171792, 193982, 79213, 35892, 20854, 207953, 25333, 25764, 76747, 80398, 39447,
    25942, 102897, 92542, 1362, 145686, 203388, 79924, 138180, 82673, 31952, 10047, 10712, 103445,
    463, 145422, 118247, 32794, 218182, 118266, 155095, 131798, 60863, 175204, 116416, 60652,
    169307, 72000, 112240, 131505, 256059, 138992, 208245, 95120, 47209, 1111, 138220, 26331,
    1131, 33980, 52522, 21285, 243885, 172133, 207373, 219314, 75186, 124206, 32004, 2083, 129883,
    120053, 189983, 110777, 71895, 54570, 241625, 96225, 100328, 77546, 62062, 11900, 63107,
    53834, 62204, 4891, 124688, 182169, 4926, 183754, 111614, 63881, 4242, 236167, 103464, 231011,
    141649, 158452, 232557, 12888, 318829, 311415, 286583, 98407, 301671, 323005, 287616, 43975,
    135626, 255119, 179751, 220948, 130739, 44729, 204022, 202315, 290076, 308088, 190406, 135268,
    163070, 196316, 302593, 298898]
private theorem eq79 : m75 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 18 30 m79 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [240037, 20109, 115792, 20121, 35157, 35869, 25465, 73, 8183, 104, 154041, 74564, 28322, 129787,
    177, 413, 32699, 203144, 35907, 75895, 58994, 20368, 332, 168021, 50741, 48320, 183659,
    240400, 115890, 51737, 25764, 79300, 28501, 82777, 93279, 59086, 81946, 8553, 70009, 47114,
    31755, 69989, 47127, 76729, 463, 32765, 206552, 104156, 27652, 8415, 32720, 184442, 174823,
    70094, 156684, 611, 171792, 211173, 222351, 116239, 28612, 9711, 224034, 206320, 94468,
    185058, 76747, 8685, 85149, 165704, 27588, 21559, 138169, 51843, 33309, 135788, 52014, 145198,
    217665, 76132, 1362, 31827, 163214, 52249, 39462, 80398, 280365, 21355, 9523, 21257, 85368,
    36137, 85563, 145268, 240105, 193982, 25940, 102897, 47715, 145686, 120651, 221569, 33209,
    196334, 39638, 154637, 118963, 31952, 189983, 95120, 184087, 26331, 1272, 142677, 102578,
    180617, 130484, 36182, 28911, 243885, 204595, 82673, 96479, 40812, 92542, 70907, 35647,
    100423, 21411, 21426, 203388, 192771, 219314, 124206, 172145, 144064, 124029, 100650, 286542,
    129894, 240991, 131592, 10712, 228985, 204855, 249386, 32085, 108865, 34344, 232183, 1052,
    138220, 1131, 48059, 31798, 218207, 45966, 21694, 70708, 118247, 21285, 32794, 52823, 20862,
    28969, 21719, 83108, 175204, 60560, 92749, 39992, 54260, 228369, 10993, 93453, 94626, 212120,
    256537, 35921, 185354, 71895, 157826, 23146, 77546, 46099, 230255, 116526, 208434, 179275,
    22541, 37367, 182169, 208539, 80701, 34315, 197644, 206418, 30494, 63869, 55318, 96535,
    168181, 34324, 236167, 302868, 62587, 83782, 81092, 138992, 40883, 63554, 4460, 146605,
    213349, 198638, 76106, 145520, 46190, 93407, 213646, 21390, 118173, 151082, 207373, 72408,
    141332, 50147, 60750, 60774, 137120, 190622, 223609, 168918, 82472, 92525, 60918, 151874,
    3230, 95288, 110450, 22285, 85751, 213117, 241897, 110894, 171974, 29210, 83163, 110627,
    110648, 169246, 116416, 116437, 217257, 2454, 120478, 124626, 10664, 228351, 219453, 289019,
    47380, 110970, 112104, 11900, 124876, 26765, 72000, 63107, 248807, 100675, 2469, 3584, 192838,
    72735, 71567, 93139, 53834, 208510, 158055, 2569, 62204, 163875, 75526, 185918, 72818, 22599,
    276747, 263468, 46140, 206129, 189832, 141590, 53997, 3949, 55192, 183754, 4001, 111614,
    103408, 55358, 197661, 4099, 217196, 131690, 268766, 4246, 165540, 103011, 235754, 118791,
    231011, 141649, 194399, 269319, 208245, 120845, 12888, 22116, 318829, 181069, 303601, 315780,
    132287, 286583, 30803, 105828, 159212, 172674, 159306, 287340, 263937, 327812, 273544, 240844,
    109666, 144382, 323005, 139504, 23845, 194068, 291743, 237419, 301914, 176375, 132982, 233219,
    235315, 189372, 308718, 176671, 226070, 34654, 176699, 125771, 42728, 233421, 133301, 240320,
    6250, 195027, 319545, 78566, 179674, 217747, 205502, 148685, 209669, 149093, 43957, 144006,
    226544, 273639, 135626, 185373, 235907, 57059, 140719, 252309, 57132, 7234, 226736, 182894,
    226821, 7372, 259174, 247248, 306077, 223256, 184783, 50566, 258364, 142091, 315070, 210113,
    44339, 24627, 114546, 301436, 319326, 44729, 17668, 251351, 251370, 215901, 103965, 325857,
    99283, 297573, 213294, 99387, 196038, 150007, 213443, 295773, 257368, 45153, 267854, 287483,
    256505, 213315, 289773, 322628, 253129, 243744, 245345, 284177, 230194]
private theorem eq80 : m64 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 58939, 25272, 69932, 47085, 84762, 118671, 147, 218, 69955, 59012, 230854, 82267, 184416,
    25390, 277657, 20956, 47097, 33217, 74600, 231896, 79675, 52108, 84846, 85456, 59108, 36391,
    116326, 138383, 31665, 94592, 221614, 1734, 71310, 55309, 239491, 208408, 146642, 60024, 9240,
    764, 203306, 80514, 76867, 28758, 118266, 154874, 3288, 197002, 116850, 34119, 118762, 303757,
    87229, 3669, 63360, 232499, 236623, 123255, 213391, 81192, 254229, 64824, 235158, 222483,
    305333, 225827, 225902, 164508, 170655, 133883, 114140, 89704, 325809, 255341, 315129]
private theorem eq81 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 18 30 m81 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [25272, 20193, 75778, 20153, 47085, 49816, 154538, 123712, 142205, 25402, 161, 35649, 145129,
    26044, 272318, 31673, 8610, 25790, 29416, 165494, 110316, 1319, 91338, 52019, 39416, 92380,
    28758, 59939, 239491, 228207, 47209, 1111, 108883, 52408, 9240, 39779, 80514, 218648, 224245,
    22493, 4891, 232499, 236623, 40323, 123255, 33217, 39228, 21242, 48501, 30013, 145422, 52491,
    74746, 203306, 110047, 59854, 91396, 300555, 221614, 146000, 197002, 92759, 157908, 291323,
    34043, 194250, 271529, 53674, 229587, 12189, 144560, 26932, 23689, 186359, 292897, 34540,
    222493, 78467, 33056, 225894, 56181, 257125, 295048, 113584, 79520, 89704, 255341, 290052,
    325936, 281329, 19113, 183335, 251640, 251662]
private theorem eq82 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 18 30 m82 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [58939, 25306, 25272, 20193, 75778, 69932, 47085, 147, 142205, 118671, 69955, 25402, 59012,
    272318, 231896, 82267, 198468, 25790, 31673, 33217, 28919, 74592, 26380, 222221, 59108, 20525,
    92380, 29416, 47209, 1111, 1319, 145422, 80514, 218648, 138383, 23160, 184075, 55309, 239491,
    103445, 232499, 40323, 21242, 52491, 59622, 766, 118266, 1911, 221614, 1734, 154874, 3288,
    197002, 22369, 146905, 204772, 34119, 296907, 229587, 143166, 104245, 4276, 26932, 23689,
    213391, 254229, 34540, 236681, 222493, 78467, 33056, 225902, 56181, 250310, 194046, 305483,
    325809, 17087, 255341, 236772, 58447, 106858, 297585, 251662]
private theorem eq83 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 18 30 m83 maskTab R09.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [25272, 75778, 47085, 142205, 49816, 69955, 123712, 25402, 161, 26044, 198468, 272318, 20956,
    82267, 165494, 25790, 184416, 29416, 110316, 28919, 59949, 33217, 109945, 1319, 198752, 70112,
    74592, 20389, 52019, 60024, 193257, 28758, 239491, 59108, 52108, 39416, 108883, 26058, 9240,
    39779, 80514, 76867, 110047, 197062, 23160, 224245, 184075, 216907, 55309, 104245, 236623,
    123255, 39228, 21242, 48501, 1071, 52491, 84846, 764, 203306, 218648, 300555, 221614, 2025,
    92759, 48757, 146905, 194250, 100762, 45910, 212139, 34119, 229587, 87229, 12189, 287106,
    48163, 4276, 26932, 120802, 21634, 213391, 81192, 34540, 236681, 222483, 78467, 33056, 209420,
    257125, 113584, 181631, 133883, 79520, 314452, 89704, 325809, 255341, 290052, 278981, 325936,
    121288, 270791, 183335]
private theorem eq84 : m80 ||| fastAccum 7395 maskTab 15 pool (4, 1, 2) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 18 30 m84 maskTab R09.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,7,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,5,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,7,5) (0,1,1) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,5,7) (0,1,1) R09.union m2 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,3,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,3,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,1,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,3,1) (0,1,1) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,1,3) (0,1,1) R09.union m7 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,1,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,7,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,5,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,7,1) (0,1,1) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,5,3) (0,1,1) R09.union m12 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,3,1) (0,1,1) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,3,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,1,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,3,5) (0,1,1) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,1,7) (0,1,1) R09.union m17 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,1,3) (0,1,1) R09.union m1 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 29 dirs17 dirs29 (4,1,2) (2,1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-1,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-3,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-1,-3) (0,1,1) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-3,-1) (0,1,1) R09.union m23 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,-1,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-5,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-7,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-5,-7) (0,1,1) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-7,-5) (0,1,1) R09.union m28 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,-3,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-1,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-3,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-1,-7) (0,1,1) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-3,-5) (0,1,1) R09.union m33 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,-1,-3) (0,1,1) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-5,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-7,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-5,-3) (0,1,1) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-7,-1) (0,1,1) R09.union m38 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,-3,-1) (0,1,1) R09.union m22 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 29 dirs17 dirs29 (4,1,2) (2,-1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,7,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,5,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,7,-3) (0,1,1) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,5,-1) (0,1,1) R09.union m44 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,3,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,3,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,1,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,3,-7) (0,1,1) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,1,-5) (0,1,1) R09.union m49 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,1,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,7,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,5,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,7,-7) (0,1,1) R09.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,5,-5) (0,1,1) R09.union m54 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,3,-3) (0,1,1) R09.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,3,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,1,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,3,-3) (0,1,1) R09.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,1,-1) (0,1,1) R09.union m59 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,1,-1) (0,1,1) R09.union m43 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 29 dirs17 dirs29 (4,1,2) (2,1,-1) (0,1,1) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-1,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-3,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-1,5) (0,1,1) R09.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-3,7) (0,1,1) R09.union m65 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,-1,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-5,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-7,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-5,1) (0,1,1) R09.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-7,3) (0,1,1) R09.union m70 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,-3,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-1,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-3,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-1,1) (0,1,1) R09.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-3,3) (0,1,1) R09.union m75 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,-1,1) (0,1,1) R09.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-5,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-7,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-5,5) (0,1,1) R09.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 29 dirs17 dirs29 (4,1,2) (8,-7,7) (0,1,1) R09.union m80 :=
  fastTerminal (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R09.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 29 dirs17 dirs29 (4,1,2) (4,-3,3) (0,1,1) R09.union m64 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 29 dirs17 dirs29 (4,1,2) (2,-1,1) (0,1,1) R09.union m0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 29 dirs17 dirs29 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  fastBranch (H := 7395) (P := 18) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 29 dirs17 dirs29 (4,1,2) (1,0,0) (0,1,1) R09.union 0 :=
  done0

end Sun273568.Quad.Geo3.R09.PosX
