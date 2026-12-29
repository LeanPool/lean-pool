/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool8
public import LeanPool.SunFourSquareCubic.A273568QuadGeo8R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo8R01Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo8.R01.NegX
/-- Packed bitset 0 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask0 : Nat := sunMask% [
  "g289/0fcf4ffffff05f40040ff4067f66600f40a00ff0021ff08ffffff00ff00b2f62f46f402f0f64800f4",
  "00ccfcfdffffff20f401ffffff10f4f0ffffff80f50804f52fffffff10fff076feg14/5026c0ff64445c64",
  "465f3f10g12/5f3d11fbb73f5464007126105124005c64f4ffffff533404daac8a50ac80g12/50a40ffa66",
  "22722622203ff4ffffff01ff0g13/042f10083f80012f0fffffff002f00aaafbf0f6f82622f4000ff004d6",
  "ff4ffffff002fc002ff0214ff80ffffff00ff000faf2f766f66302f00f46cf4ffffffff6444f4654ff7667",
  "ff4644cff7f44f56c6cfffffff46c44f6767ff66444f4ff4ffffffffc65f4fffffff66666fee446f4e4f4f",
  "ffffff4f444f4e4fff66666f47544032cf0ffffff476444cbacc8cf6644532520ffffff03ac08ffffff132",
  "400a3262f176401232600f3b511df7df5ffffffa3266203640ag13/3f50167efffff2622fffffff82ff0ff",
  "ffff0125007165404565c488ad8f446f44092d38g12/a2272ff46512313751106518dd75f5ffffff202702",
  "02254254e5c4ffffff01f50091b55ffa272affffff2f2effffffff2f3722ef2e626f66666f66662f2f222f",
  "2e2g13/af362f2ffff26f26222fa6226f67f7ffffff2f26a22f36f23fa6a6fffffffff7222fa62f7f66f7f",
  "f2622193df3g12/403442cf74c4047440103f00233e2affffff013681bb373f1575132f3641ffffff4c74f",
  "4ffffff88bcf817360290b485ffffff22f6228ff40f32362a10340088aefcg12/c9aefcefeefe89aeg20/9",
  "8aeffaaaeff8cfefca8fffc99fffdfeeefeffffffc8eefc8afefeg18/88aefffeeefe98aeff113ff1fffff",
  "f8126006726ea4d66440126f0012f0f412e08ffffff052604a3f63f05f600272622ffffff4ff6f4g12/1f3",
  "71ff1a680g12/01ae4ff3afe2112ef488ecffffffff89ecffc8efefefeeef8aeeag19/99ffbfefeeef8cff",
  "afa8efaf89ecffccecffffffff98ecff9aecag19/88ecaffeeeefffffff012ff2ffffff012400412f404d6",
  "4f4412700212f00g13/13511a3262f056501ffffff012f084d65f4ffffff152f0003a40651a480ffffff23",
  "ffff0ba40f33ff223f262210ecf2ffffff11e42ff175f15ffc4eg12/1f6c08g13/26f2f746444306f00306",
  "4205c6ff5ffffff10640f7664ce12e480ffffff10f4f011f51fb26622186400113ff9ffffff99bd9973377",
  "bffffff11351f99bf99113d19ffffff11bf19f3373f9dfd9975775d11b5195df5fdffffff113759533d1b3",
  "1f599ffffff11f51911b51f3b373b113539d02cf0fffffff56444502c6055ff4431f40054ffff132c08fff",
  "fff10f480b2362fffffff3036101f35115c64f4ffffff12740012f402g12/14f40010f44fb2262f1024001",
  "13df1ffffff11359553b5d1d575d5117593113f91153f99ffffff113d91b33fbf3777b3b9bf9911fd915f7",
  "5f5ffffff1135f15775d711b591ffffff99fd9911f59fffffff99bd99g13/134f0f024f0f5f4f4f266f2f0",
  "2ff0f33cf9fffffff8aef8f236ffff64f0f026f0f0f4f0fc65f4fffffff624f1f224f2f1a4f4g25/824f00",
  "0fcf0ffffff09640044654045f4c6006400006f8f0f6cffffffff046f10e26faf1f7511317f110064404f6",
  "4f4ffffff006408466446f6e4f4ffffff18f40100e42ff36f22106400g12/8f240f4f244fffffff6f241ff",
  "fffff1f2c2fffffff0f2f0faf362f0f640fff260f8fec8f4f65ffffffff4f664f0f240f5fa59fffffff0ff",
  "40fffffff3f2f2f1f250f193ff1ffffff113511513551ddfddd99bdf911ff1f333f3bffffff113511b3373",
  "f1f751135371115f511g12/51351157ff57f1b591ffffff31f511b3b73f33ff3311b519002ef4ffffff012",
  "6006226625ff644002680812f106f2e2fffffff002602f2262f15f711f1371120f6014ef6fcffffff00260",
  "0223602f0a6ffffffff00f6f800af0f322f6a902600f46df4ffffff55775d4467f445654444654c446ff44",
  "56d4cffffff44ef44ee676f4c65c4f57f5f4f65444c65f4ffffff64654f4f654f54e5ffffffff4ff54444e",
  "54f7f6777dcedcc5d7df5ffffff113d9173ff7355ff55133511153f111f3d19ffffff313f11ffffff35751",
  "1f137111135115d75f5ffffff99bd9f13351355f5d5ffffff11fff191f51fbbbfbb113511223ef2ffffffa",
  "bbeaaf236f2f776772636f2f23f22233efffffffff23622a2362f3ff7f3a2362a22fe22ee76f6ffffff223",
  "6a222762f32b6a2ffffff22f62f2fb62f3236223377b3446cf4ffffff012400482441ffffff4f2402002f1",
  "10f2c18ffffff15f711a2262f1f6480692e0f00f4004c65f4ffffff0024fc022c0211b591ffffff88fc880",
  "0a40f32266a103400002cf0ffffff01250040a4404564c60024af88af88113d19ffffff002f00a2362f96e",
  "4f0f12608317f114c64f4fffffff22440822412f0a481ffffff00f41122a62fffffff10240010bcf2fffff",
  "f91371f456444f56ff4002440ffffff012c08ffffff88ac8cf33f3f146400a8ae9a0064004c64fcffffff0",
  "024000265021aa480ffffff20f40f22a72f32a72a322430447cf4ffffff452405403640457cc4002400042",
  "ff0c12c08ffffff002600a226af8cecc921260088aca85ff5f5ffffff00240232262210a480g12/01ad4f3",
  "ff62f1975f1"]

/-- Packed bitset 1 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask1 : Nat := sunMask% [
  "g289/0fcf0ffffff01f40040ff4067f66600f40000ff0001ff08ffffff00ff00a2f62f04f400f0f60000f4",
  "00ccfcfcffffff00f400ffffff10f4f0ffffff00f40000f40fffffff10fff076feg14/5024405f64445464",
  "445f2f00g12/5f3511f3373f5464007026005024005c64f4ffffff502400daac8a50a480g12/50a40f7226",
  "22722622002ff0ffffff01ff0g13/002f00002f00012f0fffffff002f00aaafaf0f6f00202f0000ff004c6",
  "ff4ffffff002f0002ff0210ff80ffffff00ff000faf0f766f66102f00f46cf4ffffffff6444f4644ff7666",
  "ff46444ff6f44f56c4cfffffff46444f6666ff46444f4ff4ffffffffc64f4fffffff66666f66446f4e4f4f",
  "ffffff4f444f4e4fff66666f46444032cf0ffffff476444cbacc8476444032400ffffff032c08ffffff032",
  "400a3262f076400232600f335115f75f5ffffff232622032402g13/3f40067efffff2622fffffff02df0ff",
  "ffff01250040254045654488ad8f446f44012d08g12/a2272ff465003137110025005d75f5ffffff002500",
  "02250254e5c4ffffff00f50011b51ff22722ffffff2f2effffffff2f26226f26626f66666f66662f2f222f",
  "2e2g13/af262f2ffff22f26222f26226f66f6ffffff2f26222f26f23fa6a2fffffffff6222fa62f7f66f6f",
  "f2622113df1g12/4034404f7444003400003f00233e2affffff003400b3373f1575112f3600ffffff4c74f",
  "4ffffff88bcf802340210b480ffffff22f6220fb40f32362210340088aefcg12/c8aefcefeefe88aeg20/8",
  "8aeffaaaeff8ceefca8fefc99bffdeeeefeffffff88aefc8afefeg18/88aefffeeefe98aeff113ff1fffff",
  "f0126006326624566440126f0012f0f012e08ffffff012600a3f62f05f600232622ffffff4df6f4g12/1f3",
  "71ff1a680g12/01a60ff32f221126f088ecffffffff89ecffc8efefefeeef88ecag19/99fdbfeeeeef8cef",
  "afa8eeaf88ecffccecffffffff88ecff8aecag19/88ecaffeeeefffffff012ff0ffffff012400412f40456",
  "4f4012400012f00g13/13511a3262f056400ffffff012f004d64f4ffffff012f0003240211a480ffffff23",
  "ffff01a40f33ff223f2622106cf0ffffff11640f5175f15ff444g12/1f6c08g12/b26f2f546444306f0010",
  "64005c6ff4ffffff10640f56644610e480ffffff10f4f011f51f326622106400113df9ffffff99bd997337",
  "7bffffff11351f99bf99113d19ffffff113f19b3373f9dfd9975775d1135195d75fdffffff11351913351b",
  "11b599ffffff11f51911b51f33373b113519102cf0ffffff55644450244055ff4410f40054ffff112c08ff",
  "ffff10f400b2262fffffff3026001f35115c64f4ffffff10240012f402g12/10f40010f40f32262f102400",
  "113df1ffffff1135915135d15575d5113591113f91113d99ffffff113591b337bf3777b3b9bf9911f5915d",
  "75f5ffffff1135f15775d711b591ffffff99fd9911b59fffffff99bd99g13/124f0f024f0f5f4f4f226f2f",
  "02ff0f12cf8fffffff8acf8f226ffff64f0f026f0f0f4f0fc64f4fffffff024f0f224f2f0a4f0g25/024f0",
  "00fcf0ffffff01640040644045f444006400006f0f0f6cffffffff006f00a26f2f1f75113177110064004f",
  "64f4ffffff00640046644654e4f4ffffff00f40000e40ff26f22106400g12/0f240f4f244fffffff0f240f",
  "ffffff0f2c0fffffff0f2f0faf262f0f640fff260f8fac8f4f64ffffffff4f644f0f240f1fa48fffffff0f",
  "f40fffffff3f2f2f1f240f113df1ffffff113511513551ddfddd99bdf911ff1f333f3bffffff113511b337",
  "3f1f751131371111f511g12/113511577f57f1b591ffffff11f51133b73f33f733113511002ef0ffffff01",
  "26006226624ff644002600002f002f2e2fffffff002600a2262f15771131371100f6004cf6f4ffffff0026",
  "00022602f0a6ffffffff00f6f000af0f322f22102600f46df4ffffff5575554465f4456544446544446ff4",
  "456d4cffffff446544e6676f44654464674f4f65444c65f4ffffff44654f4f654f54e5ffffffff4ff54444",
  "e54f7f6766dcedcc557df5ffffff11351173f773557f55113511113f111f3d19ffffff113f11ffffff1575",
  "113137111135115d75f5ffffff99bd9f13351355f5d5ffffff11fff111b51fbbbfbb113511223ef2ffffff",
  "abbeaa6236f26776662236f2f23f22233efffffffff23622a2362f2f76f22236222236226e76f6ffffff22",
  "362222362f32b6a2ffffff22f62f2fb62f323622333733446cf4ffffff012400402440ffffff0f2400002f",
  "000f2c08ffffff11f511a2262f0f640020260f00f4004c64f4ffffff0024f002240211b591ffffff88fc88",
  "00a40f322622102400002cf0ffffff01240040244045644400240f88af88113d19ffffff002f00a2262f04",
  "64f0f02600113f114c64f4fffffff02400022402f0a480ffffff00f40022a62fffffff102400002cf0ffff",
  "ff11351f446444f56ff4002400ffffff012c08ffffff88ac88b3373f046400a8ae880024004c64f4ffffff",
  "00240002240210a480ffffff00f40f22a62f322622102400446cf4ffffff01240040244045644400240000",
  "2ff0012c08ffffff002400a2262f8cec8820260088ac885d75f5ffffff00240022262210a480g12/00a40f",
  "3ff62f1135f1"]

/-- Packed bitset 2 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask2 : Nat := sunMask% [
  "g289/0fcf4ffffff05f40040ff4067f66600f40a00ff0021ff08ffffff00ff00b2f62f46f402f0f64800f4",
  "00ccfcfdffffff20f401ffffff10f4f0ffffff00f50804f52fffffff10fff076feg14/5026c0ff64445464",
  "465f3f10g12/5f3d11f3b73f5464007126105124005c64f4ffffff533404daac8a50ac80g12/50a40f7266",
  "22722622203ff4ffffff01ff0g13/042f10003f80012f0fffffff002f00aaafbf0f6f82622f4000ff004d6",
  "ff4ffffff002fc002ff0214ff80ffffff00ff000faf2f766f66302f00f46cf4ffffffff6444f4654ff7667",
  "ff4644cff7f44f56c6cfffffff46c44f6767ff66444f4ff4ffffffffc65f4fffffff66666f6e446f4e4f4f",
  "ffffff4f444f4e4fff66666f47544032cf0ffffff476444cbacc8476644532520ffffff03ac08ffffff132",
  "400a3262f176401232600f3b5115f7df5ffffff23266203640ag13/3f50167efffff2622fffffff02ff0ff",
  "ffff0125007165404565c488ad8f446f44012d38g12/a2272ff465123137511065185d75f5ffffff202702",
  "02254254e5c4ffffff01f50011b55ff2272affffff2f2effffffff2f37226f2e626f66666f66662f2f222f",
  "2e2g13/af362f2ffff26f26222fa6226f67f7ffffff2f26a22f36f23fa6a6fffffffff7222fa62f7f66f7f",
  "f2622113df3g12/4034424f74c4047440103f00233e2affffff013681b3373f1575132f3641ffffff4c74f",
  "4ffffff88bcf817360210b485ffffff22f6220ff40f32362a10340088aefcg12/c9aefcefeefe89aeg20/9",
  "8aeffaaaeff8cfefca8fffc99fffdfeeefeffffffc8eefc8afefeg18/88aefffeeefe98aeff113ff1fffff",
  "f0126006726ea4566440126f0012f0f412e08ffffff052604a3f63f05f600272622ffffff4ff6f4g12/1f3",
  "71ff1a680g12/01ae4ff3afe2112ef488ecffffffff89ecffc8efefefeeef8aeeag19/99ffbfefeeef8cff",
  "afa8efaf89ecffccecffffffff98ecff9aecag19/88ecaffeeeefffffff012ff2ffffff012400412f40456",
  "4f4412700212f00g13/13511a3262f056501ffffff012f084d65f4ffffff152f0003a40651a480ffffff23",
  "ffff03a40f33ff223f2622106cf2ffffff11642ff175f15ffc4eg12/1f6c08g13/26f2f746444306f00306",
  "4205c6ff5ffffff10640f7664ce12e480ffffff10f4f011f51f326622106400113ff9ffffff99bd9973377",
  "bffffff11351f99bf99113d19ffffff11bf19f3373f9dfd9975775d11b5195df5fdffffff113759533d1b3",
  "1f599ffffff11f51911b51f33373b113539502cf0fffffff56444502c6055ff4431f40054ffff132c08fff",
  "fff10f480b2362fffffff3036101f35115c64f4ffffff12740012f402g12/14f40010f44f32262f1024001",
  "13df1ffffff1135955335d15575d5117593113f91153f99ffffff113d91b33fbf3777b3b9bf9911fd915f7",
  "5f5ffffff1135f15775d711b591ffffff99fd9911f59fffffff99bd99g13/134f0f024f0f5f4f4f266f2f0",
  "2ff0f33cf9fffffff8aef8f236ffff64f0f026f0f0f4f0fc65f4fffffff624f1f224f2f1a4f4g25/024f00",
  "0fcf0ffffff01640044654045f4c6006400006f8f0f6cffffffff046f10e26faf1f7511317f110064404f6",
  "4f4ffffff006408466446f6e4f4ffffff10f40100e42ff36f22106400g12/0f240f4f244fffffff6f241ff",
  "fffff1f2c2fffffff0f2f0faf362f0f640fff260f8fec8f4f65ffffffff4f664f0f240f5fa59fffffff0ff",
  "40fffffff3f2f2f1f250f113ff1ffffff113511513551ddfddd99bdf911ff1f333f3bffffff113511b3373",
  "f1f751135371115f511g12/51351157ff57f1b591ffffff31f51133b73f33ff3311b519002ef4ffffff012",
  "6006226625ff644002680012f106f2e2fffffff002602f2262f15f711f1371120f6014ef6fcffffff00260",
  "0223602f0a6ffffffff00f6f800af0f322f6a102600f46df4ffffff55775d4467f445654444654c446ff44",
  "56d4cffffff44ef44e6676f4465c4f57f5f4f65444c65f4ffffff64654f4f654f54e5ffffffff4ff54444e",
  "54f7f6777dcedcc557df5ffffff113d9173ff73557f55133511153f111f3d19ffffff313f11ffffff35751",
  "1f137111135115d75f5ffffff99bd9f13351355f5d5ffffff11fff111f51fbbbfbb113511223ef2ffffffa",
  "bbeaaf236f2f776772636f2f23f22233efffffffff23622a2362f3ff7f322362a22fe226e76f6ffffff223",
  "6a222762f32b6a2ffffff22f62f2fb62f3236223377b3446cf4ffffff012400402441ffffff4f2402002f1",
  "10f2c18ffffff15f711a2262f1f6480612e0f00f4004c65f4ffffff0024fc022c0211b591ffffff88fc880",
  "0a40f32266a103400002cf0ffffff0125004024404564c60024af88af88113d19ffffff002f00a2362f16e",
  "4f0f12608317f114c64f4fffffff22440022412f0a481ffffff00f41122a62fffffff102400103cf2fffff",
  "f11371f456444f56ff4002440ffffff012c08ffffff88ac8cf33f3f146400a8ae9a0064004c64fcffffff0",
  "0240002650212a480ffffff20f40f22a72f32a72a322430447cf4ffffff452405403640457cc4002400042",
  "ff0412c08ffffff002600a226af8cecc921260088aca85ff5f5ffffff00240232262210a480g12/01ad4f3",
  "ff62f1175f1"]

/-- Packed bitset 3 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask3 : Nat := sunMask% [
  "g306/eeg41/7ff7g12/bffffffeeg22/dffffbffffffdfffddg37/efffffffffdg11/bg17/bg17/dffffff",
  "feg27/bg19/bg47/bffbbfbffdg13/eeffffffffdg13/7ffff7g12/eeg59/efffff7ff7g11/7ffffffdg22",
  "/7g35/dg14/7ffddg42/dg21/dg13/efffffffffbg11/dg19/eg21/dg11/bg25/7fff7b6g35/efff7fffff",
  "3f7fffff7fffddfffff7g12/6fffffdg16/5g41/bg12/7fffbbg35/7g24/efffffffffbg12/7ffffff7fff",
  "f7g25/6g20/3ffbg11/7ffbbffff7ff7fffffffff5fffffffefff7g13/7ffd7g25/6g28/ebffffeg30/eff",
  "fffeg10/eg29/eeg29/eg28/77ffff5fff7dffffff7g10/dg13/7ff7ff7ffff7ffff7g24/5fff5g26/7g28",
  "/eeffffeg42/eg10/efffffeg17/deg29/eg28/7bff7f5g11/7bff3g14/bff3bg23/dg48/7bg29/3fff37g",
  "42/7ff7f7g11/7ffff7g12/77ffffffffbffffffff7g11/3ffb7g24/73g17/bffbg14/bffbff7ffffffff9",
  "f7fffffdfffdf7g35/dfffdg11/bg31/d7g32/bg19/dfffd5g18/d7fff7g12/d7fff5fffffff3g39/dffff",
  "fffbfffbg13/bfffbf7fffff7fffffffff9dffffd7g17/57g16/dffffdg37/7fff7f7fffdfffffffbfff7f",
  "bg11/bfffff6g15/5fefff5fefff7g73/7ff7bd7g11/bg17/7ff7bf7ffffffff5ffffffddfffddg40/ddff",
  "fffff3g64/efff3fefff7fffff3fffffffdfffff6g17/7fff7fdg11/dfff7fffffff7fffbg26/bg17/bffb",
  "g17/bg11/9fffffffdfffddg28/bg11/dg11/bg31/5g15/bbg13/bffbbg10/bffffff37fffd77g17/7fffd",
  "7g12/dg11/7bg33/7g46/dg18/7g18/dg15/77g11/7g35/dg11/bfffffdfffffffbffbbg17/9fffffdg18/",
  "dg17/dffffdg46/7g11/77fbg20/7g12/bg28/7g73/7g24/7ff7fffffff6fffff7g23/e6fff7g54/6eff7g",
  "32/7g11/6g16/7ffff7g31/7g40/77fffffffffdg24/ebffbffffffff7ffdfeffffbfffffffeg16/57ffd7",
  "g16/dffffffff2ffbg25/73ff7b4ffffdg11/bg18/effffffeffdf7ffffbdefffdg18/77g32/bfffffff"]

/-- Packed bitset 4 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask4 : Nat := sunMask% [
  "g739/efffff7g95/7g184/7fffff6g35/eg17/7g23/eg77/7g65/eg29/7g30/eg35/7g29/eg17/7g29/6g3",
  "4/eg30/efffffeg40/eeg29/eg34/dg77/dg59/eeffffeg53/efffffeg48/eg28/7fffffdg12/bg17/bg76",
  "/7bg29/bg113/bg29/3g17/bg23/7g22/7g35/dg47/d7g52/dg24/7g16/dg12/bg47/bg23/7g22/7g17/5g",
  "17/dg102/efffffeg77/7ffffdg12/bg23/7g16/dg54/3g64/efffffeg102/bg58/dg89/5g30/bg28/7g17",
  "/7g17/dg12/bg118/dg90/bg46/dg84/bg136/7g24/7g16/7g24/7g58/7g36/7g28/7g36/7g77/bg46/5g6",
  "0/3g58/dg65/"]

/-- Packed bitset 5 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask5 : Nat := sunMask% [
  "g461/dg383/dg154/bg29/7g47/7g12/dg100/bg161/bg18/7g29/7g209/dg17/dg29/7g28/7g203/7g17/",
  "3g17/7g24/dg83/7g46/7g41/bg23/bg47/bg95/bg65/bg24/7g23/7g17/5g47/dg95/dg41/7fffffdg47/",
  "7fffffdg82/7g35/7g66/dg76/bg11/7g35/7g29/bg191/bg42/7g23/7g59/7g101/7g11/7g178/7g11/7g",
  "65/7g144/7g58/7g179/bg48/7g28/bg29/7ffffffdg53/dg60/"]

/-- Packed bitset 6 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask6 : Nat := sunMask% [
  "g616/bg271/dg111/bg25/7fff7f6g53/7g23/6fffffdg71/7fffbg61/efffffffffbg19/7g51/3g271/dg",
  "137/efffffeg53/eg83/7fff7f5g11/7fff3g17/7g73/7g123/bg23/bg47/bg37/dg57/bg31/dg53/dg41/",
  "dg125/7g17/dg189/7fdg173/efff7g19/dg23/7fff7fdg11/dg11/7fffbg175/5g53/7g23/7g17/dg11/7",
  "g119/dg15/7g191/7g77/7g73/7g41/7g83/eg143/7g35/eg47/7g33/bg29/7fcg53/dg65/"]

/-- Packed bitset 7 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask7 : Nat := sunMask% [
  "g413/dg47/dg103/bg173/efffff7g21/dg73/7fffdg287/5g181/6g23/bg11/7g47/7fff7g25/6g65/eg4",
  "7/eg29/eg39/dg17/dg277/bg17/bg77/bg143/bg29/7g17/bg131/7g57/7g19/7fff7g13/7fff5fffffff",
  "3g39/dg25/bg69/dg37/7fff7f7fffdfffffffbfffffbg11/bg23/efff7g79/7fffff7g11/bg17/7g77/3g",
  "405/7g25/bg33/7g113/7g191/7fbg203/eg95/7g65/7g77/bg51/7g25/ag29/7fffffffffdg49/eg23/7g",
  "40/"]

/-- Packed bitset 8 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask8 : Nat := sunMask% [
  "g303/6e6fffffcg22/ccg11/6fffffffffccffffffefff4c5g15/cc5g23/efff5g13/cg20/7ffffff7ffff",
  "6cg22/3dg16/afffff26g16/b4ffffaeg23/4ffff7fffffe6ffff3g13/ag15/af3affffeg15/2f3ag10/ef",
  "ffaffaffff6g23/afffffaag26/6f6eff6g11/77f7ffedcffff7fffffdddffffc7g26/7dccg26/e6e6ffe6",
  "e6fffffcfffffffffef6fff4ffff7fffff75c4ff2g11/6effffecfffff7ffff2dg22/64g11/cg10/b5g16/",
  "a6fffff7g28/7g11/6g13/aaff755ffff5d7ffed8fffef47fffdbag20/7f7ffff7f3ff651bg14/e76fff67",
  "f6ffefceg11/3fff5fffffffbffffffff2g11/372aff6e6efff7ffff6e6effef6fffffag27/b7aag20/bfb",
  "bffbefag16/7afff6ffff7fffff777fff3g17/766fffffdfff7ef6ffff5ffffeeaffffffff36d1ffffffff",
  "7f5ffff7f7g20/bef8ff37f3ffbfcdfffffffffe72fff6ffff3f7bffffccffeg17/eefcffffffffeeg22/e",
  "eg11/efcg26/eefcfffefeg21/eg11/effff3g11/2626ff66eefffffdff2efdffeffffffeefffffffff261",
  "4fffffffffefcffa7b6g26/373fffaf8g16/effffbff7ff6ef4ffeg11/efffffefefffffffffeeag39/efa",
  "fffeeg16/eeffffeeag22/eg16/eg11/a6f2ffff46fff7f5ffbf00ffef47g14/b791g10/5dffffffffaf09",
  "g14/af00ffaeaeffbfbag15/6ffffff33fff777ffeg11/e62fff75f5fffd7g16/cf8g20/7c6dffefafff64",
  "21g14/e4bfff66eeffeffefffffffffefffff5ffffffbfff6464ff3g11/bfbg15/3dbfffffdg15/bf9g10/",
  "ddffff7ffffbd9g16/7ffffbfbfffffdg16/5ffff7fbfff75ffff6g11/7f77ffececffff55fffc00ffffff",
  "fffdcdfffffffffc90g16/b3ff7d19g15/d00ffff62g15/e72fffeffff7f3fff6c4fff3g11/37fffffdfdf",
  "ff7fdff7g14/bffffffffbdf9ffffffff7fffffbffbfffdf9g14/b5fdg23/bfff5g11/dfdg14/36f3ff6ff",
  "7fffdf5ffeefbg11/9ffffffffaef9g14/b7f3g20/a6f3ff26f3ffeffdg26/64f5g20/676cfff5ffff6e6e",
  "ffefeg15/6f7cg38/e4ffff666g16/e7g15/766cg14/263fff645fffffffff6c5g10/ebg21/7d5ffffffff",
  "fec9g15/eedffff67fffff9g21/bf3fff655fffbg11/37b3fff777fffdffffbdf9ffff7g17/31ffffffff7",
  "d7dffb7b3fffdb1g14/bd3fffff77fffffdg10/7g16/d7dg14/67a6ff66f6ffffffff2effffeff7g39/6a7",
  "g14/e6e6ff76a6g15/efeffffffff3g23/7f7fff67f4ffffffff6dfffffff7fffffeffffffffef54ffffff",
  "ff7dfcg10/77g14/e55fff677fffeg13/76fff5ffff7f77ffefdcg14/bfb7ffff77ffffffffbdf5fffff7f",
  "fffbfffffffffbf1dffffffff7d5dffb7b7ffff15g14/bd9fff7f77g17/7fffdffffbfffff755dff3g12/e",
  "abff76f7fff777ff3ef3ffff67fffeg12/77g14/b7affffe23g14/b6ffff762fffffeg11/7g16/7f7ffeg1",
  "1/2722ffffefffffffff2ff2ffff7fffffbafffffffff733g10/eeffafaffff73bg14/a7feff2f22g21/7f",
  "fff3f7bff7ffeff7g12/7effff444fff5d7ff7ceg21/7fd5fffffffffcfcffffeeff7f55g15/44ffffffef",
  "fffcdg11/7fffeg10/7444g14/bfffff66f6fffff7ff6ee7g21/efeffffffff7eefffaffag20/a6e2ff6fe",
  "6ffefeefffffffffeg13/bffe6f6g14/6e6ffff66effffdfff6c4effeffffffeeeg21/ccfffe7feffefeg1",
  "5/e67eff666g29/7ffffdff"]

/-- Packed bitset 9 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask9 : Nat := sunMask% [
  "g335/cg29/efffff5g262/3g11/eg41/ag53/cg47/cg29/eeffffeg203/7g11/ag35/7ffffff7fffffbg16",
  "/effffffeffffeeg11/7g41/eg10/eeg41/ag29/ag58/eg12/effff7fffffeeg10/dg11/7ffffff7g23/cf",
  "ffff7g59/cg77/efffffeg58/eefffffdg47/6g28/7g59/eg11/eg71/ag59/77g10/33ffff77g41/9g16/7",
  "5ffffbg30/7g29/7g46/6g35/eeg28/bg41/bg23/9g11/dg35/bg29/bg30/dffff7fffff37g22/9g41/55f",
  "fff77g16/77g41/dfffffdg47/bfffff9g17/dg65/7fffffdg47/7g23/7fffff7g58/6cg10/6g23/7g47/6",
  "g59/7g11/7g35/7g35/7g29/bg174/6g59/7g17/6ffffa6g59/5g76/dfffff7g17/7g12/7g173/7ffff7ff",
  "ffffbfffff7g64/3g59/eg12/7ffff7fffffbg11/3g11/eg30/effffa6g58/6cg10/eg42/efffff5g16/7f",
  "fffffefffffdg11/7g41/7g10/e7g41/bg22/eefffff7g58/7g11/eeg34/dg29/7effff7g37/"]

/-- Packed bitset 10 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask10 : Nat := sunMask% [
  "g465/eg22/bdg16/eg29/aeg23/4g10/e6g148/7g11/7g12/7g40/7ffeg26/eff6ffe6fffffffeffffffff",
  "fefffff6ffff7g11/2g11/6effffecg47/eg10/bdg16/eg61/baff777ffff7f7ffffag12/eg29/3fffffbg",
  "21/7f7ffffeeg15/7fffffffbffffffff6g17/6efffff7fffffe6fffefffffffeg28/7eg52/7ffff7fffff",
  "f7ffff7g17/7f7fffffdg17/eeg10/dg11/5g30/cff77f7ffffeg21/7f7fffffcdg146/7g11/6e76ff66ee",
  "fffffffffeffffeffffffeefffffffffeedg10/efcffe7f6g51/eg10/eef5g166/eefff7f5ffff00g22/dg",
  "11/7dg11/bg16/00fffeaeffffbbg15/6ffffff33fff777ffeg11/ee3g51/7e6fffefafffeefbg14/effff",
  "f66eeffeffefffffffffefffff7g10/e667ff3g11/bg41/bg18/7g28/bfbg22/5ffff7fbffffdffff6g11/",
  "7f77ffefecffff55ffff00g10/ddg10/dg17/b7fffffbg16/00ffffeeg26/7f3fffffffff3g11/bffffffd",
  "fdfff7fdg38/7g12/dg47/5g11/dg16/bffbff6ff7fffff5fffffbg11/dffffffffag41/eff3fff7f3ffeg",
  "29/e7f7g21/76cfff5g77/66g34/66dg14/7e7fff7f5g10/e5g10/eg35/cg18/dffff67fffffbg23/3ffff",
  "ddg159/6fb6ff6ff6g80/7fa6g26/3g23/7fffff6ff5g47/dg26/efffff6fffffeg26/7ffeffdg159/ebff",
  "ff6ffffff7ffffeg11/eg30/bg28/63g34/7g16/6f76g17/7g11/eg23/eg26/efffff7f76g26/7g30/767f",
  "ff7fffffeg42/eg23/7g11/eg28/667g288/"]

/-- Packed bitset 11 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask11 : Nat := sunMask% [
  "g334/dg53/dg221/7g23/7g11/eg113/dg29/cg35/eg210/7ffffag35/7g12/bg16/7g11/eeg23/bg178/d",
  "g11/5fffffeeg10/d7g10/7ffffff7g23/bfffff3ffffcg23/7bg113/eg107/efffff6g28/7fffffdg24/7",
  "g184/33g22/dg24/bg16/13ffffbffffffbg22/73g53/eg22/6g29/bfffffeeg28/bg47/dg17/dg11/dg35",
  "/bfffffdg23/bg35/57ffff26g22/d6g40/17ffff66g16/7g11/3g252/7fffff7g70/6eg22/7eg46/6g71/",
  "7g71/7g29/bg192/7g64/a6g83/eg10/56g11/eg28/dfffff7g17/7g12/7g41/7fffff7g34/bg23/9fffff",
  "f7g64/77fffff3fffff7g17/7g16/bg29/3g72/3g23/3g10/eeffffbffffffbg22/a6g65/7g29/7g11/eff",
  "ffeeg22/5ffffffeg324/"]

/-- Packed bitset 12 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask12 : Nat := sunMask% [
  "g365/efffff7g17/7g221/bg77/bg340/5fffffd7ffffdg12/ag22/7ffffff7ffff7bg28/eeg11/3g11/bg",
  "29/eg53/ag47/bg46/dffffff7g10/eeg10/dg18/7g23/cg34/7g173/eefffffdfffffdg41/6g34/eg53/e",
  "g143/66fffff5ffff71fffff7g40/6bg16/64g34/73g29/7ffff7g18/bg22/6fffffeg234/dffff57ffff5",
  "1g10/dg11/dg24/bg16/55g65/dfffffdg17/bg29/bfffffbg41/bg41/7fffffdg71/7g64/6cg100/7g41/",
  "7g11/7g131/7g12/9g35/dg28/7g23/7g42/6g58/e7g16/e6g65/5g47/dg10/7g17/5g23/7g11/77g173/7",
  "ffff7ffffffbfffff7g34/efffff63g28/eg53/eg12/3g34/eeffffefffff7g53/7g29/6cg34/dg12/dfff",
  "feeffff5g17/5g331/"]

/-- Packed bitset 13 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask13 : Nat := sunMask% [
  "g306/6fff6f6fff6g13/6fff4cg18/6fff66fffffeeffffcg12/7fff5g12/cffffffdfff5g193/7fff3fff",
  "ffff6g11/efff7fffffff6fffef6fffff6g23/6fffffffffeg29/6g23/eg17/dg17/dg11/cg35/eg35/cg1",
  "9/efffeecffffd7fffe6ffffff4fffccffffffdfffd4g10/c5g11/dg17/7g22/d5g10/b7g24/7fff6e7fff",
  "eeffffag35/777ffff55ffffcg16/7f7fff6edfffccg52/ee6fffee6fffe67fffffeg23/7ffff66ffffeg1",
  "8/7ffff76ffff6ffffbeg11/7ffffff7ffff7ffffeg23/efffffecffffefffff5fffff6eg10/d5g11/7fff",
  "ff5g23/dffff37ffff9dg22/bg30/efffffeg41/cfffffcg29/eg58/ee5fff6cffffff5fffffdffffcg18/",
  "5fffc47ffff6g24/7fff7fffffddg23/7g24/efffefefffefefffag31/eg11/eg27/ag55/7fff775ffffff",
  "fff377fff77g16/75g11/5g11/dg16/75ffffb7g24/7ffff7ffff7g24/7dfffeeg12/7fff4g19/7fff44g2",
  "4/5fffdf7fffeeg28/bfffffcg19/7g11/7fff3fdfffdfffff7fffffffdfff5fffffffdfffdfffffffdg17",
  "/7fffffffff3fffffdg23/bfffff7g23/ee5fff6c7fff26dg17/dfffd5g12/7fffff5g17/5fff557fff66g",
  "12/dfff75g10/bg36/d7fffff5g29/7g10/d5g17/7ffffd7g17/dffffdg41/6fffffcfffff6g23/cg11/cf",
  "ffff4fffff4g17/7fffff6g54/6fff664fffee7fff26dfffdfdg11/cfff54g12/7ffff54ffff4g12/5ffff",
  "f6fff66g12/dfffd5g11/7ffff4g19/7fff7fffffff7fff3fffffff5fff7g19/5fff7fffffffcg17/5fff7",
  "f7fff3fdg11/dg11/7fffbg175/7ffffeg11/7g29/7ffffff6ffff7g17/76fffa6g24/7g34/7ffffff7fff",
  "ffdfffff7fff7fffffffdfff55g11/5g28/dfffff7fdg15/77ffffff7fffffffffdg35/bfdfffffdfffddg",
  "10/ddg11/dg11/dg16/dfffffbg18/dg41/7ffff7ffffff7g30/7ffff7g24/7fffffffff3g17/7g41/efff",
  "ffff6fffa75g17/dfffd5ffffff7fffe6efffff5ffffdg12/5fffffffffa6dfffddg48/6fff664ffffe6ff",
  "fefdg17/dffff5ffffffdffff4fffffefffff5g16/7g12/dg10/77g16/6g23/77fffffeffff76g10/7eg11",
  "/eg10/77g28/77ffffb6g16/7g11/bfffff7g19/efff6ecffffeefffaeffffffcffffeffffffdg11/cfffc",
  "feffffedffffeg16/7fffff6g29/bfffffff"]

/-- Packed bitset 14 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask14 : Nat := sunMask% [
  "g310/eg101/7g193/7g39/efffffff6g87/eg47/eg35/eg61/cfffff7g105/bg25/7fff6f7fffefffffag3",
  "5/7f7g29/7fff6fdfffeg53/eg79/efffffffffbg19/7g33/efffffeg11/7fffff6g59/7g205/5fff7g43/",
  "7g29/7fff7g205/dg189/7g65/bg41/bg43/dg57/bg41/bg139/7g47/5g23/7g17/dg189/7fdfffffffff7",
  "g85/dg53/7fff7g35/7fffffffdg23/7fff7fdg11/dg11/7fffbg175/7g53/7g23/7g29/7g41/7g15/7g61",
  "/dg15/7fffffff7g183/7g77/7g67/7g39/efffffff7g83/eg11/eg249/bg29/7fcfffffefffag43/dg65/"]

/-- Packed bitset 15 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask15 : Nat := sunMask% [
  "g316/eg17/cg53/dg23/dg221/7g11/eg113/dg29/cg35/eg215/ag35/7g29/7fffff7fffffeg203/eg11/",
  "5fffffeg11/dg53/dg203/eg77/7fffffdg209/3g65/7fffffbg65/eg17/eg23/6g35/eg29/bg47/dg17/d",
  "g11/dg35/bfffffdg23/bg41/ag23/dg41/dfffffeg29/bg323/efffff6g23/7g47/6g71/7g35/7g35/3g2",
  "9/bg257/ag95/5g41/dg23/7g53/bg11/dg53/dg71/7g77/3g107/eg35/ag395/cg35/7g37/"]

/-- Packed bitset 16 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask16 : Nat := sunMask% [
  "g316/7g91/dfff7g193/7g27/7fffffff6fffef6fffffeg63/7g71/eg35/eg91/dg15/eg65/bg31/7g45/7",
  "g31/7fff6fffffeg55/7g47/6g29/6g29/7g51/7fffff6g307/5fffff7g29/7fff7g205/dg147/eg17/6g1",
  "9/7fff6g35/eg29/bg61/dg11/dg69/bg113/eg67/7g35/7g11/dg23/7g17/dg191/dg29/dg51/7g13/dg2",
  "1/7g31/7g35/7fff7fffffffcg23/7fff3g13/dg11/7fffbg175/7g81/bg25/7g41/7g15/7fffffffdg69/",
  "7fffffff7g117/bg65/7g37/7g39/3g107/eg35/bg67/eg23/dg257/dg45/efffffffdg27/7g37/"]

/-- Packed bitset 17 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask17 : Nat := sunMask% [
  "g335/dg65/dg244/eg41/eg53/eg47/cg35/eg203/6g11/ag35/7ffffff7fffffdg28/edg52/eg143/eg17",
  "/7fffffeg30/7g29/7g209/dg47/7g28/7ffffffdg52/eg11/eg71/ag59/77g10/77ffff77g16/7g24/dg2",
  "2/bg30/7g29/7g46/6g35/eg29/bg41/bg35/dg35/bg29/bg36/dffffb7g71/7g17/5g47/dg95/dg41/7ff",
  "fffdfffff7g41/7g29/7g58/7g11/7g23/7g24/dg41/dg40/7g11/7g35/7g35/7g29/bg257/b7g59/7g82/",
  "7g17/77g64/ddg35/dg41/dg46/7g77/3g59/eg12/7g34/eg35/a7g58/6g11/eg48/dg29/dg11/7g53/7g7",
  "0/b7g28/bg29/7g11/eg35/dg73/"]

/-- Packed bitset 18 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask18 : Nat := sunMask% [
  "g305/6f6g27/efffffff6g11/6fffff6fffefefff7g13/7fff5fffffff6g62/7dffff7fffff3bg16/bg17/",
  "3afbff2bg13/7ff6efeffeef2ffaag19/affbg38/7fff3fbfff3ffffaffffffffeffag11/eff6ff66g25/6",
  "fff6f6ffa2g19/6fff6g23/ef6ff6ff7ff7ff7ff7fffff7fffffedg19/6ffeff7ff6g20/6ff6effffeefeg",
  "11/7g11/6ffeeg172/75fffffdffffbg11/b9g22/3fffff7fffff3bg17/efffffeffffe6g11/3g10/aeg23",
  "/afffffeg53/afffffbg23/eg17/bg37/7ffe6g11/7fffffffbffaafffffff3ffaffffffff7ff3fffff77g",
  "23/cf7ffe6g25/7ffeeg29/cg31/eg17/eg23/efffcfefffeg25/efffeg23/af7ffeefffffdf3fffbg37/7",
  "ff22g28/7ff7fff2g19/bffeeg28/eg47/afffffag29/eg29/eg26/7ff66fffffdf3ff33fbff37g13/3g11",
  "/7g11/bff3bg13/7ff64ffffeeg13/bg11/3ffa6g25/7fff7ffff7g17/bbg19/7ff6ff3ff2ag28/eefbffa",
  "ffffffff3g11/3ffa6g25/7g11/7ffbffbffbg14/3g14/bff7g23/7g23/3g14/bg24/7ffff7df7ff7fffff",
  "37g22/bg17/3fffff37g16/75f7ff77g13/7ff77fffffff3g27/7fffff5fffffdf7g15/bfffffffbg17/bf",
  "ffbfbfff3g13/7fff5f7fffffffff7fffffffbfffbg37/7fff5f7fffdf3fff7fbfffffbg11/ag17/3fff7g",
  "19/7fff5f7fff7f3fff7g49/6ff6cf7ffffffff7g20/6ff7g17/7g47/7ffffffff7ffeg29/6g11/7g23/2g",
  "11/2fffffafffffag17/6fffff6g29/ag30/dg11/bffffbg17/bg17/bfffffbbg17/dfffffffbffbbfffff",
  "ffbg39/2f6ff66ffff7ff3fffffbff3bg13/2ff2ffffffff7ff3ffffffffaff23g13/7ff64f6ff66fbg11/",
  "bfffbfffffff2ffeeg29/5fffffff7fffffffff7g31/7ff7g23/7fffff7g30/7g167/bfffff7f7ffffffff",
  "fbffff77fbg32/3ffbff33g13/7ffffffff7ff7fff7fffffffbg39/6g17/7ffff77ffffbg11/3g11/effbf",
  "f2ffbff3g14/6fffef6ff66g13/bg11/2ffeg29/6cfffffff3g11/bffbbfffffff3ffbffffffffefffff7f",
  "f6efbff3bg13/6ff7cfffffeg13/3g45/6fffffdfffff7g19/bffeffffffffeffeffafffafbg17/effecfe",
  "ffe6faffeg20/affeg24/7ffff6dfffffdffff77fffff7g34/77ffffeg17/67ffff77ffffe7g22/effffff",
  "f"]

/-- Packed bitset 19 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask19 : Nat := sunMask% [
  "g343/6g21/eg19/7g75/dg67/7g35/ag51/7g65/eg55/efffff7g21/dg59/eg203/7g83/efffff6g11/7g1",
  "1/eg29/eg53/eg29/eg55/7fff6g19/bfffeg19/7fffffffff7g23/cf7fff6g25/7fffeg179/dg47/7g311",
  "/dg61/7fff7g43/7g65/3fff7g25/7g17/bg17/3g41/7g179/bg39/dg25/bg45/dg61/7fff7f7fffdfffff",
  "ffbfffffbg11/bg21/7g19/7fff7g61/7fffff7g29/7g77/7g335/bg63/7fffff7g25/bg33/7g113/7g175",
  "/7g15/7fbg53/7g15/7g127/efffffeg95/7g21/eg19/7g101/bg41/efffcfffff7g25/ag39/dg114/"]

/-- Packed bitset 20 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask20 : Nat := sunMask% [
  "g365/efffff7g239/bfffffbg71/ag23/eg341/bg35/bg29/eg11/3g11/eg29/eg53/ag47/bg41/7g11/7g",
  "11/eg29/7g23/cg209/efffffdg47/6g35/eg23/eg173/efffffdfffffbg47/bg17/cg65/7g23/bg89/eg1",
  "73/dg11/7g65/5g65/dfffffdg17/bg29/bfffffbg41/bg41/5fffffdg47/7g23/7g65/cg299/bg65/dg11",
  "/bg53/6g59/7g17/6g35/eg29/5g113/7g185/bfffff7g41/3g227/cg53/eg89/7g53/ag210/"]

/-- Packed bitset 21 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask21 : Nat := sunMask% [
  "g335/eg29/eg256/bg65/bg138/eg202/7g47/7g36/efffffeg11/7g41/eg53/ag29/eg82/beg10/bg11/7",
  "ffffff7g23/cfffff6g59/cg77/efffffeg59/efffffdg47/6g28/7g203/7g17/3g59/7dg34/bg30/7g22/",
  "bg23/7g65/bg47/bg95/bg30/dffff7g29/bg24/7g16/77ffff77g16/77g41/dfffffdg47/bg23/dg65/7f",
  "ffffdg47/7g23/7fffff7g58/7dg142/7g47/7g29/7fffff7g29/bg47/bg17/bg53/bbg70/bg17/bg24/7g",
  "17/7fffff7g59/5g113/7g173/7g16/77g64/7g77/7fffffbg11/bg42/efffff6g58/7cg53/eg22/7fffff",
  "feg113/bg23/efffff7g58/7dfffffdg70/7g43/"]

/-- Packed bitset 22 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask22 : Nat := sunMask% [
  "g305/7g37/eg11/6fffff6fffefffff7g13/7g75/dg47/efbg101/bfff7g95/7g25/6fffff7g41/6g65/7g",
  "267/6g11/7g41/eg53/eg85/7fff6g23/eg29/7g55/7g177/efffffdg43/7fff6g35/6g23/eg173/eg139/",
  "7fff7g43/7fffff3g89/7g17/bg17/bg17/7g23/7g179/bg39/dg43/bfffffbg83/7fff5f7fffdfffffffb",
  "g17/ag17/7fff7g19/7g69/df7g107/7g177/dg137/7fffff7g13/bg41/bg53/bg33/5g49/7g63/7g175/7",
  "g15/7g37/bg17/7g15/7g109/bg17/eg69/dg53/eg89/7g31/bg21/eg55/bg154/"]

/-- Packed bitset 23 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask23 : Nat := sunMask% [
  "840618ec98ff2622f444800004900f64cf445e4440441f040402490f0f1ffffff60400f2460802a623ffff",
  "fff0042040f40800f400131515171d1f133ff2200c1144cf664cecccc001a21171b1feaaaaaf00210a26f2",
  "6f0020855ff44151313004220c446f5ffffff2406080602f0090f1fffffff0202246fa22f22820020120fe",
  "89af8322e228002160092004f46f4g145/2aef30787ffaaaefa888ef90087fff2a6f255f7f50086f020c6f",
  "08086f1ffffff2086f8048ef84cc6ffffffff008fff1f97f10086f00086f47997f13abef24f86f4f2b6f24",
  "fd6f4g144/1913310f034f23222a2723a2654754f98a88c5e644110f21014f289102ffffffff67464c150f",
  "af09421fffffff0f06040f020001020f0902006f92f43f2e22010614f51311555755f2682f97791ff26b2f",
  "00680f4f6d4ff1791fc5ed4f00682f00f8ffa26affffffff20e88f04688f08681fffffff046a0f4f6c4f88",
  "e89f00680f7078ff337f3f4fec5f0078ffcceccf2f2f23ffffff62ffbf222f22262fa2f22f2f67ef6627ff",
  "22226f22a22ff7ffffff222f2a2f2fa33bbf3fffffff222ff62f3fa2222ff2222f66623ff2f26f22faaffe",
  "223f22f6ff66106021f6492f3373331040f03f5111f04000f5e444904000f060209042f1ffffff31f0fc76",
  "62a21940ffffffff10f2849fc88874544c11f014f050f23a6e229151153672235444c4cffcef46f54f6fff",
  "6644f44f44f544f4f54c4ff64444f46644f46fd5fdf5fffffff4f45c44f4c44cf47fffffff44f6444ff4f4",
  "44f44474ff44ffffff76fe66f4f45464f44c46fffd8a88ff8e99fff7a2fa4a04f14201f0f200f047e6f4ff",
  "44f42262f2f602f1ffffff2230ff0600f0fa08g14/6f66f60200f1464cf46212f0322ef2ffffff8251f0cf",
  "ecfe444f6546454f66666744444566e76ffc44ff45e44544444544e465c44cf5g12/6464d55f55dfffffff",
  "f55755ffffffefefef4544f56454ff767e6f44445dcedccd444c45ffffff46410ffaaeef40001f48130ff6",
  "666f45e44f62a22fffffffcf80ffffffff60000f4405ff6f401fffffff44464f4f000fc2201fff222fe899",
  "ff726e2fc888ff42100f7f4ccff0886f8e898faaaafb2088000fa104f0800445f44f00802088c8a88480f1",
  "fffffff0800cac808019bf1fffffff0282040f8000ffffffbfb3336090ff76ee6600c01544f444f6e66622",
  "22b32623ff22a232fefefeeaabbaffffff67e7f632223f3f7333f333fbffffff26263bffffff2aa23fffff",
  "ff222e36af22ff2222322222326232f2322e3222f236667ef66666761115f51f15ff7337f71115f5999dfd",
  "ff75f555f5f5f115fd1f55f5f11ff5ffffff31f5fd1f15fd3b37ffffffff3137ff5ff7f5111df51135f571",
  "15f5333ff71115f55115fff555f5000a310609ff6f6e66ffffff222f22f0080067ee66fd5d5540482091fd",
  "f1ffffffac08080f08a028081fffffff888a8c0f0820048800000804e898f8322ff20f88f6f01c20ccccdf",
  "11313f17313f3f333f11b13f1331fff37f3f55f57f11353f1575ffd575fffffffff131bf153fbf1ff13fff",
  "fffff1333fff373f11313f1f31bff131ff333f3f11313f99b9bf57757f0f21610f610f2f23f22f23220f21",
  "10ff21046fe7661f31111f7132cf21f1ffffff2f27fag18/cf6f4f0f21002f23222f23226f31f2ff3f3fff",
  "ffff0f31084f6d44feeeef6f6f6ffffffff66666676766ffffff67e6f6666676666e66e666f7ffffffe766",
  "6e66f6f66f667fffffff66f7666f67f66666666666667777ff76ef666e6676f67f666e6667fffffff6154f",
  "f2b622f45444f01580f01400fff5f5f45444faf6f2g19/474cffa141ffffffff11745ff1420f45444f1151",
  "1f016f0f67e66f01416f01401f4544f400033ffffff62a23f420031488113f0021145f4574f0f514f4f31c",
  "000f9ffffff705099ffffff580g15/4f003f600011ffffff6010fffaaebb4000356ff237444455e6666777",
  "77ffe666766666666ff766f6766f67fe66666666667f66f666f7ffffff666f6f7e66e66e667fffffff66e6",
  "66ffffff6f6666666667f6f6f6766e6fefeefe767666ffffff6446ff6667ff7777f76444f56445f5f667f7",
  "65e4f56446f56644f5f555f5fffffff644fd64f4f5g12/644ff56f44f564cff56c44f5ecddfd76eefff444",
  "f7ffffff6444f50200350601ff222233060011f64f75f200f5cfecddg12/83f0g14/0703990a009fffffff",
  "f2f2150f4011420015f2f013ffffff322f73020055821851464cf52f227faebbbf26223f26fa3ffffffff6",
  "223f67eeffa6223f26f23g13/262f3f6f22bf3f333fffffff66223f6f767f26223f26623f6676ff362e3f2",
  "662ff26323f77777fcfccfdc665ff66667646447456f574f64ff5cfecfd464474464474f64cf5ffffff664",
  "47e464cf44e457fffffff464f7f4f44744e4c74464f7466f4f476fe765755f746f47466667673337f662f2",
  "f666667e2a227622f27f2222767ef6762f22762f2f7e232f7ffffff62a22f6622e76fa23fffffff6222276",
  "ff23f6222276222276a36fffaaebffaaabf633f27666667ffffffae898fabaafa800000840104f00000cde",
  "cccf0101fa0f0a080f0f1ffffffa240088402808840ffffffff8242048f400f800100820020f210ffb22e2",
  "280411482104fc444c40812214f01ff2a222a0810004801f2f802f04de4444800044842208802ffffffff2",
  "840084c0280080f1fffffff0c0f0c0f00000800000f01f1ec98f8baaeaaffffff281020dccccf"]

/-- Packed bitset 24 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask24 : Nat := sunMask% [
  "40218ec98ff2622f004000004100f444f445e4440040f000402080f0f1ffffff20400f0440802a623fffff",
  "ff0042040f40000f40001151117151f1326e22004014445444cccccc00022117131faaaaaaf00200222322",
  "f0020045e644111311004220c446f5ffffff2002080402f0080f1fffffff0002042f222f00020000020fe8",
  "9af8322e220002140012004f46f4g145/2a6f30687ffaaaefa888ef80087fff2a6f255f7f50086f000c6f0",
  "8086f1ffffff2086f80486f04cc6ffffffff0086ff1f97f10086f00086f07197f132aef20f86f4f2b6f24f",
  "c6f4g144/11133107030f232222232222454744f98a8845e644010f00014f208102ffffffff65464c050f8",
  "f09021fffffff0f02040f020001020f0102006f12f0332e22010214f11311555755f0682f17791ff26a2f0",
  "0680f4f6d4ff1791f45ec4f00680f0068ffa26affffffff20680f04688f08681fffffff006a0f4f6c4f88e",
  "88f00680f6078ff337f3f4f6c5f0078ffcceccf2f2f23ffffff22ff2f222f22222f22f22f2f67ef6622ff2",
  "2226f22a22ff3ffffff222f2a262fa23b3f3fffffff222ff62f2f22222ff2222f22623ff2322f22aaafbe2",
  "23f22666f66104021f6410f3373331040f01f5111f0400055e444104000f040209040f1ffffff30f0f8366",
  "2a21840ffffffff10f2049fc88854444410f0007050f0326e22115115327222544444ccfced46f54f66f66",
  "644f44f44f544f4f44445f44444f44444f46fd5f5f5ffffff64f44c44f4c44cf45fffffff44f6444ff4f44",
  "4f44444ff44ffffff76fe66f4f45444f44444fff48a88f98e89fff222f20200f00201f0f200f047e4f4f64",
  "4f42262f2f200f1ffffff2200ff0600f0fa00g14/6f66f60200f04644f46210f0322ef2ffffff0210f0cec",
  "cfc444f6546454f666667444445666767f444f545e445444445444465c444f5g12/4444c55d555fffffff5",
  "55755ffffffeeeeef4444f56454f5766e67444455ccdccd444445ffffff46010feaaaaf40000f40010ff66",
  "66f45e44f62222fffffffcf00ffffffff60000f4400ff4f001fffffff44464f4f000f40000f6f222fe898f",
  "f722e2fc8889f40100f4f444ff0802f8e898faaaaaa0080000f8100f0800045e44f00800088c8a88080f1f",
  "ffffff08008048080199f1fffffff0082040f8000ffffff33b3336090ff76ee6600801444d44466e666222",
  "23326233f222232eeeefeaaabbaffffff67e67622223f337333b333f3ffffff22223affffff2a223ffffff",
  "f2222362f223f2222322222326232f2322e3222f2366676766666761115f51715ff3337f71115f5999dfdf",
  "f15f555f5f5f115f51f55f59115f5ffffff31f5fd1515f53b37ffffffff1117f51ff5f51115f51115f5711",
  "5f5333ff71115f51115f55555f50008210609ff666e66ffffff222b22f0080067ee66555d5500482091f9f",
  "1ffffff2008080f088008081fffffff888a8c0f0800000800000800e898f8322ef20f08f4f01800cccccf1",
  "1313f17313f33333f11313f11313ff13f3f55f57f11313f11713fd575ffffffff31313f153fbf19313ffff",
  "ffff1333fff313f11313f1f313f7131ff333f3f11313f99b9bf55757f0f21210f210f2f23f22f23220f210",
  "0ff21006fe7661f31110f61208f21f1ffffff2f23fag18/4f674f0f21002f23222f23226f31f03f3f33fff",
  "fff0f31004f6544eeeeef66676fffffff666666666766ffffff67e666666666666666e666f7ffffff66666",
  "e6666e66e667fffffff6666666f66666666666666667777f7766e66666676667666666666fffffff6150ff",
  "23622f45444f01500f01400f5f555f45444f276f2g19/454cff8141ffffffff01604ff1400f45444f11511",
  "f014f0f67e66f01414f01400f4544f400031ffffff622233400011400111f0001145e4554f0f114f4f31c0",
  "00f1ffffff600019ffffff480g15/4f001f400011ffffff6010fffaaebb4000156f3233444455666667777",
  "77f666666666666666766f6666667e666666666666666e666f7ffffff66666e6666e66e667fffffff66666",
  "6ffffff6666666666666676f6766e66eeeefe667666ffffff6444f56667ff7777f76444f56445f5f666f76",
  "5e4f56444f56444f5f555f5ffffff6444fd64f4f5g12/6446f56f44f5644ff56444f5ecdcfd766ef76444f",
  "5ffffff6444f50200310601ff222233020011f64555f200f1cfecddg12/82f0g14/0600910a001ffffffff",
  "2f2150f0011020011f2f011ffffff322e3302001502101146445526223faeabbf26223f26f23ffffffff62",
  "23f67e67f26223f26623g13/262f3f2622bf3f333fffffff26223f6f667f26223f26223f6676ff362e3f26",
  "223f26323f77777fceccfd46457f66667646447446f574f64f74cfecfc464474464474c644f5ffffff6644",
  "7c4644f44e447fffffff46467f4f4474464474464f746654f4766e7657557546547466667673333766232f",
  "666667622227622327f2222767e66762f2276262f7e222f7ffffff62222f6622a76a223fffffff6222276f",
  "f2276222276222276232f7faaeafeaaabf623f27666667ffffff8e898faaaaaa800000800100f00000cdec",
  "ccf0000f80f02080f0f1ffffffa000088400808800ffffffff8002048f000f800000800000e010ffb22e22",
  "80001480100fc444440800210e01ff2a22220800000801f0f800f04de4440800000840208800ffffffff28",
  "00080c0080080f1fffffff080f040f00000800000f00f0e898f8baaeaaffffff081000cccccf"]

/-- Packed bitset 25 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask25 : Nat := sunMask% [
  "40618ec98ff2622f044000004100f644f445e4440441f000402490f0f1ffffff20400f2460802a623fffff",
  "ff0042040f40000f40013151517151f133ff2200411444f664cecccc00122117131faaaaaaf00210226f26",
  "f0020055ff44151313004220c446f5ffffff2406080602f0090f1fffffff0202246f222f22020020120fe8",
  "9af8322e220002160012004f46f4g145/2a6f30787ffaaaefa888ef90087fff2a6f255f7f50086f020c6f0",
  "8086f1ffffff2086f80486f04cc6ffffffff008fff1f97f10086f00086f47197f132bef24f86f4f2b6f24f",
  "d6f4g144/11133107034f232222272322654754f98a8845e644110f21014f209102ffffffff67464c150fa",
  "f09421fffffff0f06040f020001020f0102006f12f43f2e22010614f51311555755f2682f17791ff26b2f0",
  "0680f4f6d4ff1791f45ed4f00682f00f8ffa26affffffff20680f04688f08681fffffff046a0f4f6c4f88e",
  "89f00680f7078ff337f3f4f6c5f0078ffcceccf2f2f23ffffff22ff3f222f22262f22f22f2f67ef6627ff2",
  "2226f22a22ff7ffffff222f2a2f2fa33b3f3fffffff222ff62f3f22222ff2222f66623ff2f26f22faaffe2",
  "23f22f6ff66106021f6412f3373331040f03f5111f04000f5e444104000f060209042f1ffffff31f0fc366",
  "2a21940ffffffff10f2049fc88874544411f0147050f2326e22115115367223544444cffcef46f54f6fff6",
  "644f44f44f544f4f5444ff64444f46644f46fd5f5f5fffffff4f45c44f4c44cf47fffffff44f6444ff4f44",
  "4f44474ff44ffffff76fe66f4f45464f44446fff58a88ff8e99fff722f20204f10201f0f200f047e6f4ff4",
  "4f42262f2f602f1ffffff2230ff0600f0fa00g14/6f66f60200f14644f46212f0322ef2ffffff0251f0cfe",
  "cfe444f6546454f666667444445666767f444ff45e445444445446465c444f5g12/6464d55f555ffffffff",
  "55755ffffffefefef4544f56454ff767e67444455cedccd444445ffffff46410ffaaeef40001f40130ff66",
  "66f45e44f62222fffffffcf00ffffffff60000f4405ff6f401fffffff44464f4f000f42201fff222fe899f",
  "f726e2fc888ff42100f7f444ff0806f8e898faaaafb2080000fa104f0800445f44f00802088c8a88480f1f",
  "ffffff0800c24808019bf1fffffff0282040f8000ffffff3fb3336090ff76ee6600c01544f444f6e666222",
  "2332623ff222232fefefeaaabbaffffff67e77632223f3f7333b333f3ffffff26263bffffff2a223ffffff",
  "f2226362f22ff2222322222326232f2322e3222f2366676766666761115f51715ff3337f71115f5999dfdf",
  "f75f555f5f5f115f51f55f5f11ff5ffffff31f5fd1f15f53b37ffffffff3137ff5ff7f51115f51135f5711",
  "5f5333ff71115f55115fff555f5000a310609ff6f6e66ffffff222f22f0080067ee66f55d5500482091fdf",
  "1ffffff2408080f08a028081fffffff888a8c0f0820040800000804e898f8322ff20f08f6f01c20ccccdf1",
  "1313f17313f3f333f11313f1331fff37f3f55f57f11353f1575ffd575fffffffff1313f153fbf1ff13ffff",
  "ffff1333fff373f11313f1f313f7131ff333f3f11313f99b9bf57757f0f21610f610f2f23f22f23220f211",
  "0ff21046fe7661f31111f71328f21f1ffffff2f27fag18/4f6f4f0f21002f23222f23226f31f2ff3f3ffff",
  "fff0f31004f6544feeeef676f6ffffffff66666676766ffffff67e6f6666676666666e666f7ffffff67666",
  "e66f6f66f667fffffff66f7666f67f66666666666667777f7766f66666676f67f66666667fffffff6154ff",
  "23622f45444f01500f01400fff5f5f45444f2f6f2g19/474cffa141ffffffff11745ff1420f45444f11511",
  "f016f0f67e66f01416f01401f4544f400033ffffff62223f420031400113f0021145f4574f0f514f4f31c0",
  "00f1ffffff705019ffffff580g15/4f003f600011ffffff6010fffaaebb4000356ff237444455666667777",
  "77f6666766666666ff766f6766f67f666666666667f66f666f7ffffff666f6f7666e66e667fffffff66666",
  "6ffffff6f666666666776f6f6766e6fefeefe767666ffffff6446ff6667ff7777f76444f56445f5f667f76",
  "5e4f56446f56644f5f555f5fffffff644fd64f4f5g12/644ff56f44f5644ff56444f5ecddfd766ef7f444f",
  "7ffffff6444f50200350601ff222233060011f64f75f200f5cfecddg12/83f0g14/0703910a001ffffffff",
  "2f2150f4011420015f2f013ffffff322f730200550210514644f52f227faebbbf26223f26f23ffffffff62",
  "23f67e67f26223f26f23g13/262f3f2f22bf3f333fffffff66223f6f767f26223f26623f6676ff362e3f26",
  "62ff26323f77777fcfccfd46657f66667646447456f574f64ff5cfecfd464474464474f644f5ffffff6644",
  "7e4644f44e457fffffff464f7f4f4474464474464f7466f4f476fe765755f746f47466667673337f662f2f",
  "666667622227622f27f2222767ef6762f22762f2f7e232f7ffffff62222f6622e76f223fffffff6222276f",
  "f23f6222276222276236f7faaebffaaabf633f27666667ffffffae898fabaafa800000840104f00000cdec",
  "ccf0101fa0f02080f0f1ffffffa240088402808840ffffffff8242048f400f800100820020f210ffb22e22",
  "80411482104fc444440812210f01ff2a22220810000801f2f802f04de4440800040842208802ffffffff28",
  "40084c0280080f1fffffff0c0f040f00000800000f01f1ec98f8baaeaaffffff281020dccccf"]

/-- Packed bitset 26 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask26 : Nat := sunMask% [
  "bcfcfdaffffffefeffeefcfcbffff9fffcfcedfcfffdfffcecfffcg12/effefffffefag12/acfefcbffffe",
  "effefbbdfff9fffdfbffffffacfdfffdfffdeffcfcacbfffffbfdffeafaffeefdfbfffbffdffefffffffbd",
  "ff9facefag15/efcffeeg15/aeffafffafafeeafafbfffaffcffffbeafffadafbffdff9fefeg148/efeffa",
  "fag24/efffdg10/eceeffacbg16/eeeffeceeffffffffacafffbfbfffeeaefffffffffdffffbefeffeffef",
  "fffffffeffeg147/dfffdffefffffeefeg13/dfefcfdfefdffffffffeffcfdeeg10/effcfffffffdeeg10/",
  "eefcffeffeffeefffdfffdfffefeffeefefdeefffdfffdfdfffdfeefffbffffffeefffeeecfffffffffdfd",
  "ffedefffffffffacfcffaeeeffffffffefeeffffffffacfdffffffffaeeeffffeg16/cfcffbfffffefeg15",
  "/afaffbffffffefffbfffffffbfffbbffffefefefefafffaaaeefeag20/efebbfbfffffffffaeaffebfbff",
  "fffbffbfeefeefebffbfeeffffeaffffffffbfffffebfeeffffefefbfffbfffeeffbfffbffffeefffeeefb",
  "fffbfffeeafbfeeg17/eafbfeeg11/eafbfefag16/effbfefbfbfffbfffffffffeeefeffcffeffddfffffe",
  "ffffddfffffdffdfdffeffeffeffeeeecfceffdfdg11/edeg18/ecfecefffffefffffffcffccfffffffefe",
  "fefcfcdffdffddfefffdg145/deffdffefcfffeeeffeeeeffffffffdfcfffdeccffdfffffeeeedfeecg15/",
  "eeefffffdfffffffffdffddffffffffefeffdfffffcfcfffefefffeeeffffffddfcecfdg145/ceeffbfefc",
  "ffefefbffefeebfff9dfdffcceffecfadfffcaceebdaceeg10/eeecfeefafbdg18/ef8bffffffbfffbbfcf",
  "effffffffafee9ffdffddffeeefefeeffafafffafaebffffefeffffbbffffffefefffbfffffbfffbbffbff",
  "fffffffefeeffffffffefaeffffffffefeebebfafffefeefebffffffffefabfaefabffebfffffffffeefeb",
  "dbdfdffbdffffbffffffffdfffffffffdg14/bffdfdfdbg14/dffffffbfbfffffffffbdbg11/bg10/dbfff",
  "bfbg16/dfdfdfceef9afefffffeefeffffffbfffbbfffed8fffffffdffddffffffbdg10/effefcffeeaeac",
  "eeffffffffaceebdbfffaafffeeebcffaffdfefafeeffaafeefffdffb9efefdfffffffbffdffbfbfbffffd",
  "g15/dfdffffffffbdfdfffdfdg18/bfbffdfffffffffdbfbfffbfffffffbfffffffffbdffffffffbdbdbg1",
  "0/dffffbdf9ffffcfffaffaffffeeffff99fffdccg11/9fffdbeffadg34/efcfffbf9bffffaafffffbffbf",
  "fag16/99fffffffeeeffefefeffffffffeeeeeg12/efefffeffefefeeefefeeeffffffffeffeeefefefeef",
  "feffffffffeeffeeffefffeeeeeg14/eeffeeeefffffffffefeeeg10/dcg11/ccffff99fffdd9g10/dffff",
  "efag26/bcg10/bfedffbfaaffffeeffff9ffffffaffffffffbd9fffff99fffccffcfdfbg13/efeffffffbb",
  "fdfef9fdfdfffffff9ffffb9fcg13/efdfffffffeg20/bffefebbfffffffcfdfffffefbfcfebfffffbffcf",
  "cfdeefefffffffffeeefeeeeefefffffffffeffeffeefffffffeeffeefeefffffffffefefeffeefeeefeef",
  "fffffffefeeefffffffefeeeefeefeffefefefefeffefeeg22/efffffffffeeeefdfffffdffffffeffcfdf",
  "dfefdefeffffdfdg10/eefdfefeg14/ecfffdffffffeeeffffceffffcfdffffeeffffecffffffffefeffda",
  "feffdafbfffafafbfefefddfffffdfffffdffefdg13/eg19/efbfag15/9dbfef9fefefffffff9fffffffbf",
  "bfffafbfdfffffddffffffffaeffafbffffefebfeefeg16/eeffaffeffaeffbg13/efefffffeebfbfbg10/",
  "efeffffffffeeeebfbfefbffffefffeafbg11/bfffffffffeeffffeffffeeefefefefeg23/efffffffeeeg",
  "10/eefefefefefeeg22/eeffeffeffefefefeg30/efefefffffffeffeeg22/eefffffffeffeffffffffefe",
  "fefffeeefefeeg20/efefefffffeffffeg10/eeffffffffefeeeg289/"]

/-- Packed bitset 27 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask27 : Nat := sunMask% [
  "fdg75/bg12/bdffffbg11/bdfffbfffffbffffffbg18/dffffffffdg20/dg10/bdffdfbdg20/dg55/bg162",
  "/effffbg26/eg15/dffffafbg17/eeg20/bfbg27/effeffffffffeffeg147/dg12/eefeg13/dfffffffeg1",
  "5/deeg10/effefffffffdeg17/effefffffffdfffffffffefffffffdfefffffffffdfffffeeg10/eeg16/d",
  "fdg34/eefffffffffcfdffffffffbfffffffeg16/dg10/eg19/bg31/efffffffbffffag30/bfbg11/bfffb",
  "fbg17/bffbg17/bffffffbfefffffffefbg20/eefffffffbg11/bffeg17/eefbfeeg14/bg25/efffbg13/e",
  "eeg10/ddg17/dffdfdg17/dfffdfdg43/efffffffdffcg16/dg172/eeeg14/dfeffffeffffdg12/eeg51/d",
  "g13/efffffeg10/eeg147/cefffbfffeg20/dffcefffeffadffffbdfffffdg22/bdg18/efcbffffffbffff",
  "bfdg10/affeg16/eg11/eeg22/efffbg37/eeg14/bfefffffffffbg14/eg16/eefebfbffffffdg23/dg22/",
  "bg23/bg35/bg28/cefffbg26/edafffffffdffdfffffffbdg22/bg11/bdffffbfffeaffffffbcfffffdfff",
  "effefffaffeg23/dg47/dg23/dg16/bg17/bg10/dfdg16/bg14/bg15/dg13/bffffffffeg56/bffbffbg25",
  "/effffffffeg31/effefffffffffeg17/efefeg60/efffeg10/ddg35/dg34/eg16/bg13/dg16/dg12/dffd",
  "g29/dfffbfffdg13/bfdg83/dg17/efffeg48/efefefffffffeg30/eeffffffffeffffffeg60/dg24/efff",
  "feg17/dg17/ceffffdffffffeg15/efeg15/bg65/bg15/dfbfffdg21/bfffbg23/bffffffefeg23/effaff",
  "effbg17/effffffffeg32/bg37/eg10/eeffeg29/eg20/effefffffffeeg32/efffffeg34/eg35/effffff",
  "feffeg17/eeg35/eg16/effffffffeffeeg289/"]

/-- Packed bitset 28 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask28 : Nat := sunMask% [
  "fffcg11/eg17/cfeg11/efffffeg23/eg39/dg23/eg10/bfffffeg55/eg23/efffafeg11/eg15/ag11/eg1",
  "50/effffag24/eg17/effffbg17/eefffffeg41/eg346/eg17/eg11/eeg11/dg10/efffffeg18/cg10/eg2",
  "0/bg23/bffffefffeffffffffaffeffeg38/afffffbg17/bffbffffffffbffffffffbg153/dfffffddg17/",
  "dffffdg17/cg41/eeffffffeg10/cg10/effffffdfffffdg159/efdfffeeg23/cg10/eeg22/eefffffdg35",
  "/efffffeffffefffffffdfffeeg149/effffeg47/eg17/eg23/eg29/eg11/eefffffeffffefffffeeg13/b",
  "ffffffffeg17/bg11/eeg22/eeg23/efbffag17/eeg11/dg23/dg113/eg10/eeg17/eg35/eg11/eg35/eg1",
  "0/eg113/bg17/bg56/bg17/bg65/bffbg30/eg43/effeefeffeg37/eeg26/eg17/efeg10/dg36/dg65/dg2",
  "3/dg10/dfbg23/bfffefffffdfffffffbg69/dg23/eg17/efeg21/eg12/eeg27/eg10/eeeg17/eg15/eg23",
  "/eg30/eg10/eg17/eefffffeg34/eg12/effffeg23/bfffffeg83/eg13/dfffffffffbfffffbfdfffffdg1",
  "0/eg34/effffffeg22/efffffeeg17/eg23/effffeg38/eg29/eg23/eg41/eg76/eg29/eg35/eg29/eg289",
  "/"]

/-- Packed bitset 29 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask29 : Nat := sunMask% [
  "g15/eg17/cg41/efbg12/bg17/bffffbg12/ag11/effeffefbfffffbfffffafbg29/9g23/dg23/bfffag13",
  "/bg13/efafffffffffefeg150/eg29/eg20/efbg17/eeg22/bg27/effeg304/efffbg31/efffffffffbffd",
  "ffefeg11/eeffffffffbffdffffffffbfffffffeg29/eg17/bffbg10/bg17/efffffefbfffbag30/bfbg11",
  "/bfffffbg17/bffbffffffffbffffffffbg150/effcfffffddg17/dffffdfffffeg11/dg49/eg10/ceg22/",
  "dg159/efffffeeg23/ecg87/efffffffdfffeeg149/effffeg26/eg20/eg41/eg29/eeg14/efeeffffefff",
  "efeeg22/eg17/bfffffffffefeeg10/bg27/bg10/affffffbg13/eefffffdfffffdg23/dg17/dg95/effff",
  "efffffeefeg15/eg32/effefeffeefeg12/bfffbg13/bfffaffffffeffffffafefffffffbg19/bg65/bg19",
  "/bg17/bg11/bg32/bg16/eg12/bffffbfffeg59/bg30/eg38/effeg32/effeg44/eg11/effeeg10/ddg17/",
  "dg17/dg45/bg19/9g23/9g166/efeg21/eeg25/efefefffffffefeeg37/effffffefeeg22/eg30/eg28/ee",
  "fffffeg34/eg18/cffffffffefefffbfffffbfbfffbfbfbg23/dg35/bfbg15/bfffffbg21/bfffbfbfffff",
  "ffdg10/effbg32/effaffeffbfffbg13/effffffffebg31/bfffbg23/bfffffffffefffffefffffeffeg29",
  "/eg23/efffffeffeg32/efffffeg32/eg37/eg19/efffffffefeg35/eg15/efffffffffefefeg289/"]

/-- Packed bitset 30 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask30 : Nat := sunMask% [
  "fefcfffffffffefeg17/cg13/dfffffdg23/bg35/9fffdfffffffffefdg11/cfdfcg11/eeg28/dffdffdg1",
  "8/efdg27/ag41/eg150/eg29/eg15/dfffffdbg17/eefffefefffffffffdbg22/dfffffffefffffeg303/e",
  "eg30/dg34/eefffffffffefdg16/eg29/eg44/bffffeg11/eag44/bfffffbg17/bffbffeffffeaffffffff",
  "bg153/dfffffddg17/dffffdg17/dfffdfdg43/efffffffdffcdg11/efffddg12/dg145/dffffffffcfffe",
  "eg27/dg13/dg15/eeefffffdg35/efffffefffeeefffffffffeeeg147/cfeffffffeg18/dg13/dfffcfdff",
  "fdg14/eeeffeefeg21/eg18/eg10/eg11/eeeffffeg10/eeg13/bg87/effffeffag14/eefffffdfffffdg2",
  "3/dg21/dg83/dffffffeeg29/eg47/eg18/eg16/eg10/eg107/bfffffbg17/bg11/bg44/9g17/9fffdg61/",
  "bffbffbg17/bfffffffeeeffffffeg44/eeeg15/efefeg44/effeg14/efeg10/dg71/eg13/dfffffeg10/d",
  "g29/dffdfdg25/bfffffdfffdg13/dfdg15/dg43/dfdfffffffbfdg11/dfdfdfeg11/eeffeg37/eeg52/ee",
  "g17/eg44/dg13/dfffdg20/effdfeg17/dfffdg13/ceffffdffffffefffffeg161/ag10/efeg29/eg22/ef",
  "ffffeeg41/effffeg24/efffffffffefefeg29/eg21/efefeg39/efffeg36/eg35/eg10/eg12/efffffeg3",
  "5/effffeg11/eg11/eeg289/"]

/-- Packed bitset 31 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask31 : Nat := sunMask% [
  "fffeg10/eeg17/efeffefeeg33/eeeg20/eg29/eg12/efffffeg10/eg18/eg34/efeeg26/efeg22/eeeffe",
  "g11/eeg149/efbffafffffeffaffbffbffbffffffefeg15/effffbg11/affafffefaffeg38/bfffeg13/bg",
  "304/dg17/dfffffffffeg18/eg10/efcffffccffffdg10/efffffefeffffddg10/cg10/efdffffdfffffec",
  "fffffebg14/bffbg10/efffefeeffffeaffeg29/bg11/affffffffefffffbffefeefffffbffefeaffaffef",
  "ffffbg153/cefffffdg11/dfffffdfffffeffffecefffeeefffcfffffdg35/efffffffefffddfffffcefff",
  "ffffffeeeffffdeg15/cffffbfffffeeg10/bffffffefeffeefeffeefeffeeffffbefbffffffffbfffffff",
  "faffadg35/efbffaffafffffffffdfbg10/efffefffffeeg34/eeeffffcg17/cg35/cfffffcg10/effffff",
  "dffffeeefffffffffefdg15/bfdg10/ccg15/bcg12/cffffdffffeddfffffffffeeffffefefffffffffeee",
  "ffffdffffeeefffaffffffdffffeefffffcffffeg36/efefffffffffcg10/effeg26/eg18/cg17/dffffee",
  "fffffeffffafffffeefeffffffffbg17/ag23/ag11/ag11/eefeg21/eg13/effffffffeeg35/dg17/dg23/",
  "dg41/dg17/dg16/afffffeeg10/bffffffeg41/eefffag29/efeffffeg10/ag23/bg17/bg41/bg23/bffff",
  "fbg192/eeg33/eeffffefffffeeeffffeg12/eg51/efefffeg11/efeg148/cfbfffffffffeg13/bffffdff",
  "ffcdfffffdbfffffffffcg12/dbg33/ddg10/cfffffffbg15/edffffeg11/efeg21/efeg35/effeg11/eef",
  "eg15/eg10/eeffffeffeg20/eg29/edg10/eg17/effffffdg16/eg17/effffffdg10/eg23/afffffeffbff",
  "bffbg16/dg35/dbffag20/bg10/dbffffffffaffbffafdfffffdfffeffffffeffffbg36/efffffeg16/bff",
  "ffffeg17/eg23/effffbeg23/eg11/efeg21/efffffeg11/eg13/eg41/efffeg34/eg37/eg29/efffeg29/",
  "eg11/efffffeg11/efeg289/"]

/-- Packed bitset 32 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask32 : Nat := sunMask% [
  "fffeg11/eg17/eg208/eg29/eg11/eg150/effffeg24/eg17/eg16/bffffffeg424/effffffdg16/efffff",
  "eg18/eg10/eg65/eg41/ag35/bg162/dg47/cg41/eg58/bg24/eg10/eeffffeeg16/bg12/dg35/effffbg2",
  "9/eg41/eeg23/cg35/efffffeg10/eg11/eg11/eg30/dg16/bg18/dg16/eeffffeg11/eefffffdg29/cfff",
  "feg36/eg52/eg41/effffffeffffeffffffeg28/eg23/ag23/eeg23/eg59/dg41/dg83/eg17/eg76/effff",
  "ffeg10/ag83/bg29/bg192/eg40/efffffeeg239/cg11/eg23/dg77/cg118/eeg17/eg16/eg23/eg30/dg1",
  "0/eg17/effffffdg34/effffffdg10/eg23/ag113/bfffffag11/effffffeffffbg36/eg22/bffffffeg17",
  "/eg23/effffbg36/eg101/eg34/eg131/eg291/"]

/-- Packed bitset 33 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask33 : Nat := sunMask% [
  "g452/bfffffbg41/bg438/dg29/dg29/dg28/bg107/bg162/dg101/dg46/bg17/bg29/bg11/bg12/dg40/b",
  "g96/dg59/dg47/dg16/bg18/dfffffdg35/dg17/dg11/dg131/dg34/bg41/bg150/dg41/dg17/dg34/bg10",
  "1/bg23/bg17/bg41/bg510/dg35/dg65/dg11/dg322/bg11/bg101/bfffffbg735/"]

/-- Packed bitset 34 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask34 : Nat := sunMask% [
  "g437/bg11/bg50/bffbfffffbg41/bg17/bg369/dg29/dg11/dg31/bg41/bg32/bg11/bg14/bg11/bfffff",
  "fffbffffffffbg153/dg47/dg53/dg46/bg47/bffbffffffffbg11/bdg40/bg12/dfbg81/dg35/dfffffdg",
  "17/dg47/dg35/dg41/dg17/dg11/dg131/dg76/bg11/bg114/dg23/dg220/bg59/bg29/bg917/bffffffff",
  "bg59/bg23/bg20/bfffffbg735/"]

/-- Packed bitset 35 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask35 : Nat := sunMask% [
  "g440/bg11/bg47/bg373/dg17/dg41/dffffddg53/dg11/dg21/bg71/bg35/bg162/dffffffdg11/dfffff",
  "dg22/dfffffdg54/dg17/dg21/bg17/bg41/bg53/bg78/dg17/dg94/bfdg10/dg16/bdg17/dfffffddg34/",
  "dg178/bg17/bg17/bg23/bg108/dg41/dg41/dg52/bg101/bg83/bg23/bg486/dg30/dffffdg30/dg46/dg",
  "24/dg1153/"]

/-- Packed bitset 36 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask36 : Nat := sunMask% [
  "ffffff8fedffffeebfffffff9ffdbffffcfecfefefffedfecfeceefffffbg14/ecaag12/afeffedfefffef",
  "eeabfffffbfffdffffffff8ffdbfffffffeffeffefffefdfffffefeg19/efffffffdg13/eg13/eg19/efff",
  "efffefefefefffffffefeg11/cfefffdfffffcfeg150/efbg27/effffffff8ffeffaffeffffeffbg14/aef",
  "bcfeg15/dfbffbefeeffdg10/bffbfffdg10/bg300/9fffdg13/dffddfffffffcfefffffffffaffcffffef",
  "ffffffffbfef8ffffd9f8g11/afeeafdfefefdffd9g10/cffffffbfffefffffffffefeecfafffebg10/bg1",
  "7/efefefefafffbaffeffeg24/bfbfbfffffffafafffffbfafffbffbffefeeeffffaffffffffbffffffffb",
  "ffffeg145/effcefcffddg13/dffddfffffefcffecfffffffcffceg17/deffffffeg11/effeeffffffecff",
  "cceffffceg21/ddfcfffffbffdff9fbfffffaffbfffffffffdfffffcfeefeeffffecfeafeefeffaffbffff",
  "ffffbfffffeffefffdg16/effeefaffbffffffeffefeffbfffffffffdffdfbg10/efcfefffefeeg20/cffc",
  "cfffffffffeceg25/dffdg20/efefffdfeffffffcffffffffcfedffdffddfffeeg10/eg30/ccg27/efcfff",
  "edffffedg10/eeefffefefffeeffffefeffffdg10/ecfffffddffffeeffffcffffedg17/dg11/dffffecg1",
  "0/eg41/eg29/eefffffdffffeeffeffeffefefffafaebaffffffffbfbbffffffefefffffefffbfffbg13/b",
  "fafbbffffffafafbfffffffefeefeffffffefaefeffffbfeffefaffffffbffebfffffffefeeffffffffdff",
  "dg23/dffdffdffffffffdffdg23/dg20/dfffffdg29/dg155/bfffbfbfbfffbfbfbg51/bfbfffbfbfbfffb",
  "g15/bfbg11/bg15/bfbfffffbfffffffbffffbafffffaffffeffffffbfbfbbffffeeffffffbffffbffffbf",
  "ffeg49/aaffffffeg32/eeg31/efeeffefeefeefeefeffeg21/eg11/efffeeffffffefeeeeg18/efeeffff",
  "ffffefffeg10/ddg16/d9bfffffffffdfffffdg46/bg12/ddfffff9bfffffbg16/9g166/efeg18/effeeff",
  "ffffeefffeeg14/efefffefeeefefffffffffefeeeeffffffeffeeeffefeffffffeffffffefeeg14/effff",
  "fffeg18/dg11/cffffefffefeeg16/effffffcg14/eg11/efefffffefffeffdg11/cg14/bfffbfdfbfffbf",
  "bfbg19/dfffdg35/9f9fffbg13/dfffbfdfffbfffff9fffffffffbfff9fbfffdfffdfdffffffffeffafbg2",
  "4/effefffffaffebfffffbg13/bfffffffbebfbfbfbfffffffefbebfffffffefbebfffffbffffeffffffff",
  "bg25/effffffefeg29/effffffffeg11/effeffffffffeg17/effeffeefeffeffefffefeg30/efefffeg33",
  "/eg27/efefefefffffffffefeg17/eg17/efffffffffefefeg289/"]

/-- Packed bitset 37 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask37 : Nat := sunMask% [
  "ffffffcffffffffeffffffff9ffdfffffdg11/dfedg26/efbg12/affffedfffffeffefbg18/8g17/efffff",
  "dfffffffeg27/dg47/eg23/eg11/cfefffdfffffcfeg150/eg29/effffffffcffeg28/aeg20/dfffffefee",
  "g20/dg311/9g20/dffffffffefeg17/efffffffffbg11/8g11/afeeffdg31/eg19/ebg10/bg17/eg12/eg3",
  "2/bg11/bfffffbfbfffbffbfffffefffffbffffffffbffffffffbg150/effcefcffddg13/dffddfffffefe",
  "ffedfffffffdg41/effeeg18/eg22/dg10/dg10/effbfffffffffdfffffffeffeeg16/eg24/dg22/eg14/e",
  "g17/bg10/efcfefffffeeg20/effecg61/efefffdfeg15/efefffdfffdfffeeg149/effffeg47/eg71/eeg",
  "10/eeffeffeffefefffafaebeg10/bbffffffefeg27/bfffbbffffffffbfffffffffefeefeffffffefaefe",
  "ffffffeffffaffffffbfffbfffffffefeeg11/dg23/dg262/bfffbfffbg53/bfffbfbfbg19/bfbg27/bfbg",
  "18/bg22/bbffffeg21/eg49/abg39/eeg37/effefeg30/eg11/efffeeffffffeffeeeg18/effeffffffffe",
  "fffeg10/dg17/d9bfffffffffdfffffdg46/bg26/bg16/9g166/efeg18/effeeffffffeg22/efffefeeefe",
  "fffffffffefeeeeffffffeffeeeg11/effffffefeeg158/bfffbfdfbfffbfbfbg59/bfbg17/dfffbfffffb",
  "g15/bfff9fbfffdfffdfdffffffffeffag29/efffffeffeg20/bffffffffebg13/effeg11/ebg45/efffff",
  "fffeg62/eg23/effeffeffefffffeg30/efeg37/eg27/efefefefffffffffefeg35/efffffffffefefeg28",
  "9/"]

/-- Packed bitset 38 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask38 : Nat := sunMask% [
  "g437/bg53/bg17/bg23/bg17/bffbg336/dg23/dg23/dg29/dg11/dg31/bg41/bg32/bg11/bfffffbfffff",
  "fffbg11/bffffffffbffffffffbg159/dg17/dg23/dg53/dg29/dg35/dg31/bg21/dg53/dfbg45/dg11/dg",
  "65/dg17/dg47/dg77/dg35/dg17/dg107/dg161/dg23/dg17/dg23/dg220/bg89/bg74/bg17/bg59/bg764",
  "/bg113/bfffffbg23/bg83/bg627/"]

/-- Packed bitset 39 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask39 : Nat := sunMask% [
  "ffffffdffdg14/9ffdbffffdg25/bg16/bbg12/bfffffdg10/bg18/9fffbg306/bg36/dg16/bg14/bffbg1",
  "8/dffffbg17/bffbfffdg311/9g20/dg20/bg17/bg11/bg11/bfffffdfffffdffdg43/bg10/bg75/bfffff",
  "bfbfffbffbg11/bffffffffbffffffffbg156/dffddg13/dffdg12/dfffffffdg21/dg31/dffddg28/ddfd",
  "g22/bfffffffffdg31/bg21/dg25/bg27/dfbg12/dg33/dg67/dg17/dfffffdfffdg448/dg23/dfffffdg2",
  "48/bfffbfffbfffbfbg55/bfffbfbfbg19/bfbg27/bfbg13/bffffbbfffffbg11/bfbfbbg22/bg53/bbg75",
  "6/bfffffdfbfffbfbfbg59/bfbg17/dfffbfffffbg15/bfff9fbfffdfffdfdg11/bg45/bg13/bfffffffff",
  "bg29/bg613/"]

/-- Packed bitset 40 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask40 : Nat := sunMask% [
  "g15/eg17/efeg39/efeg63/effffffefffffffffeg55/eg27/efeg27/eg11/eg150/eg29/eg17/eg23/efb",
  "g23/bg17/bg17/bg332/eg17/eg11/effffffdg16/eeffffeg18/cg10/eg19/ebg10/bg17/eg12/affeffe",
  "g26/bfbfffffffffafffffbffffffffbffefeefffffbffffffffbffffffffbg153/deffffddg17/dfffffe",
  "ffffecg10/cg19/eg21/eeffffffeffffdfffffceg22/dg10/dffffbfffffeg20/effeeffffeefeffeefef",
  "feg11/bffffffffefffdg35/efeffbg14/bg10/efffefffffeeg23/ccfffffffffeeg58/effffffcg10/ef",
  "ffffffdfffeeg10/eg30/ccg29/effffdffffeg11/eeefffefefffffffffefeffffdg10/eg12/efffffcff",
  "ffedg29/dffffeeg10/eg41/eg41/eefffffeffffefffffeefeg11/bffffffffefffffeg23/afbffffffff",
  "fafbfffffffffeefeg21/efag10/bfffffffffeeg11/dg23/dg17/dg23/dg220/bfffffffbg51/bfbfffff",
  "bg21/bg62/eg10/bbfffffeg11/bffffffffeg49/bbg39/eeg33/eeffffeffeffeefeffeg37/eeg32/eg13",
  "/eg304/efeg21/eeg11/eeg22/eeffeg11/eeeeg16/eg15/eg23/eg30/eg10/eg17/effffffcg34/efffff",
  "fdg34/bg31/dg35/9fffffbg17/bfffffbfffff9fffffffffbfffffbfffffffdg10/eg41/eg29/ebg16/eg",
  "12/bfffffbffffeg41/efeg53/eg41/efffefeg32/eg37/eg29/efffeg47/eg11/efeg289/"]

/-- Packed bitset 41 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask41 : Nat := sunMask% [
  "fafefffefffffafefffefefffbfffffffefeg11/efefffeg23/efffeg19/efffffffbfffffbg11/efffeff",
  "fffffefefff8bffdffbffffeeffffeeedcfffffffbfeg12/dffcfeeg15/aeccg10/dffffffffaaeeeffafe",
  "fffffffffbeeff8befffafefefffffff9bffdffeefdg147/effffaffffeeefafbbff9fffffffbfefefffff",
  "dfffffffceefcf8g12/bff9fdfef8fffefffffffffcag22/9fffbfafefffffffffbbffbg295/bffffffffd",
  "ffffffffeeeffffffdffbfddffffdfffbg11/afeg10/ecdg10/edffffffffcefffffeg10/8eg17/efdg26/",
  "afffffaafeaffbffbffffeg11/eafeeffefeg20/ebg13/aaffefffffeg13/abffbfaeffafeaffefbbffbg1",
  "53/dfffeffcffffffefffddfffffdffffdfcfffffffffeeefcfcfffdfdfdg33/eeffffffefffffffcffcdf",
  "ffffffefefefcffdeg11/dffaeffffbfffffeffeffeeffffbffbfffefefffffffffefeffeefeffbeg10/be",
  "fffffefag39/effffaffag19/deffdfeefcffeeefffeeceg24/dfeeeeffcfcfdg13/dfcddg13/dfffdg15/",
  "efffefefffefefffeeffffffdddfceccdfffffffeefeffffffffefcdffbbfdffffeeffffdg16/bg12/eeff",
  "ffdfffffcdffffffffceeefffafefffffffffaeeff9fdfffeeefffdbfffffbffffffcdg146/abeffffafff",
  "ffeefffefefffbbffbg13/bfefffffffffbbg35/aefeg19/afefffaaffafffffefffffffeeefffffdfdg23",
  "/dfffdfdg11/dfffffffdfffdfffffffffdfdfffdfdg37/dfdfffffffffdfffdfffffffdfdfdffeeg10/ee",
  "g10/bffffffeg47/eg28/aeffffbeffffbfffffafffffbg28/bfffffbfffffbg36/bg22/bbfffffbg16/bb",
  "ffffbbg31/dfffffffffbffbfffff9g16/d9fffdg58/bfffffbffbffbg11/bfd9fffffffeeeffffffeffff",
  "ffffeefeeg21/efefeeeeefefeg11/eeefffefeg13/effeeg16/effffffffeeffeg14/efeffffffffeg14/",
  "ccg57/eg13/dffffeefffffffdffdffcg11/dffdffdfdddfcffeff9fdfffffffffbfffffbfffdfbfffbfbf",
  "ffdfffdfffffff9fffffff9fffdg11/9g43/bfdfffbfffbfdfffdfffffffdfdfdfeeefffffffffefffefee",
  "eeeg25/effeefeg25/efffffffffeeeeg14/eeeeffffffffeeeffffeffeg13/dffffffeg10/eedfdg23/df",
  "eedfdfdfdfdffffffffedfdfdg21/dffeg10/ceffdfcfdfffeffffffeg161/affffebg10/efeg23/efffeg",
  "18/affffffeg15/eeeg17/efffffeffffaffffeffffffbg12/efffffffffefefeg27/efffefefffefeg11/",
  "efeg41/efefeg21/eg12/efefffffffffeeeg10/eeg10/eeg10/eg17/eeffffeg30/effffeg22/efeg289/"]

/-- Packed bitset 42 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask42 : Nat := sunMask% [
  "fafefffefffffafefffffffffbg23/eg59/bfffffbg11/eg13/efff8g17/eefdffffffffbg17/cffeg15/e",
  "fdg20/bffffffbg11/bfeffag17/9bfffffeg150/eg27/bg17/ceefff8g17/dfffffffeg33/9fffffefeg1",
  "0/bg298/bg17/eeefffffffffbg36/ecg28/eg10/aeg17/eg44/bg16/effeeffeg37/bfffffffffeg13/ab",
  "ffbfeeffbfeaffefbbffbg153/dffffffdg10/ddfffffdffffdfdg10/effffdfffffdg43/eg10/eg17/deg",
  "11/dg145/dfffdfeffcffeeefffeeceg26/eeeeffffdg15/dffddg37/efefffefefffeefffffffddfceced",
  "g10/eg10/effffffdg27/bg24/eg18/eg21/eeffffbfffffbffffffedg146/efeg10/eefffefefffbfffbg",
  "13/bfeg69/afefffeeffafffffeffffffffeefffffdfdg27/dfdg19/dg13/dfdfffffdg39/dg21/dfffdff",
  "eeg10/eeg65/eg35/eg10/eg113/bg17/bg37/dg18/9g21/dg58/bfffffbfffffbg11/bfd9fffffffeeeff",
  "ffffeffffffffeefeeg25/eeeeefefeg11/eeefffffeg34/effffffffeeffeg14/efeg23/dcg57/eg19/eg",
  "28/dfffffddfffffff9fdfffffffffbfffffffffdfbfffbfbfffdfffdg15/dg15/dg43/bfdfffffffffdff",
  "fdfffffffdfdfdfeeg10/efffefeefeeg25/effeefeg53/eefeg15/effeg32/effdg25/eeg17/effdfdg35",
  "/eeffffcfffffeffffffeg306/efffffffffefefeg31/efefffefeg11/efeg41/efefeg36/eg10/eeg22/e",
  "eg10/eg59/eg24/eg289/"]

/-- Packed bitset 43 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask43 : Nat := sunMask% [
  "g440/bg11/bg47/bg23/bg41/bg307/dg23/dffffdg30/dg11/dg47/dg33/bfffffbg65/bg23/bg17/bg15",
  "6/dffffffdg11/dfffffdffffdg17/dfffffdg54/dg17/dg21/bg113/bg191/bfdg27/bg25/dg51/bg161/",
  "bg17/bg65/bg29/bg54/dg83/dg52/bg89/bg17/bg77/bg23/bfffffbg17/bg337/dg89/dg23/dg10/dg35",
  "/dg77/dg221/dg65/dg890/"]

/-- Packed bitset 44 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask44 : Nat := sunMask% [
  "fffeg11/eg17/efeg41/eg53/efffffffffeg16/eg53/efeg27/efeg39/eg150/effffag24/eg16/eeg16/",
  "bffffffefffffeg41/eg318/dg17/dfffffdg33/efdg21/efffffeg29/eg38/bfffffbffffeg11/eaffeff",
  "eg22/eg15/affffffffeg14/bffbffeffaffbffefffffbg153/dffffffdg11/dfffffdffffdg11/eeefffc",
  "fffffdfdg33/eeffffffeg10/cg17/deg11/dfffeffffbfffffeg18/efefffffffffefeffeefefffeg10/b",
  "ffffffffeg39/effffaffag23/dffefcfffeeg34/eeeffffcfdg15/cfdg33/efffffefffffeffffeffffff",
  "fdfffeeefffffffffefeg17/dg10/dg16/bg13/effffdfffffeg10/eeefffffefffffffffeeeffffdffffe",
  "effffbg12/eg149/effffafffffeeg13/bg15/eg46/eeg23/effffaffafffffeffffffffeeg35/dg37/dff",
  "fdfdg39/dg25/dg14/eeg17/eg47/eg28/eeffffbeffffbfffffag83/bg23/bfffffbg17/bg174/eg43/ef",
  "feeeefffeg12/eeg22/eeg26/effeg14/efeg23/ddg57/eg18/eg11/dg23/ddffffeffffdg19/dfffffbff",
  "fffdfffdfffffff9g11/dg11/9g45/dfffffffbg21/eg13/eg34/eeg27/eg10/eeeg16/eefffffffffeeff",
  "ffeffeg20/eg14/dg23/dffeg17/effdg38/eg17/eg167/bg36/eg22/affffffeg17/eg23/effffeg24/eg",
  "11/efeg39/eg13/eg41/efffeg34/efeg35/eg29/eg63/efeg289/"]

/-- Packed bitset 45 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask45 : Nat := sunMask% [
  "g145/9fffdg16/dffffffffbg17/dg20/ddg10/dg15/bg16/bbg16/9bffdg169/bbg10/bg17/dfffffdg17",
  "/dg17/dg23/9g18/bg298/bffffffffdg20/bffdffffdg29/ddg11/dg26/bg20/dg26/bfffffbbffbffbff",
  "bg47/bg13/bg23/bbffbfffffbfffffffbbg156/dffffffdg10/ddfffffdffffdfdg15/dg78/dg12/dg310",
  "/dfffbfdg27/bg25/dg51/bfffffffdg146/bg23/bfffbg13/bg71/bfffffffffbg21/dfdg27/dfdg19/dg",
  "13/dfdfffffdg39/dfffffffffdfffdfffffffdfdg244/bg17/bfffffbg331/ddg71/dg19/dg11/dffdffd",
  "fdddfdfffff9fdfffffffffbfffffffffdfbfffbfbfffdfffdg15/dg15/dg43/bfdfffffffffdg11/dfdfd",
  "g167/dg47/dfdg21/dg19/dg892/"]

/-- Packed bitset 46 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask46 : Nat := sunMask% [
  "6f4f4effffff2fee6fffffff5f444f4fc4460f46431ff422cf44460f64420fc40fff44022f66afffffffdf",
  "dcfa2f6cf21fd513efeefa1fdf822f5f021f55ff0fff8fff57134f44c73f1f1fffffffff3fbfffffff5f5f",
  "5f1f9f1f3fffff1fff1fdf5f5f1f1f5f1f1f1fff5f5f3f3f3fffffffdf9fff1fff1f1f9f3f3f3f3f1fdf9f",
  "3f1fdf1f1f9f9f5f9fdf9f9f5f5f5f3f1f53ffffff3f3f3fffffff5f5557ffffff1f15531ff513ffffff1f",
  "17f31f159fbffffb3f373b9f9dffdf9dfb1f3d931f9513ffffff1fdfb7ff5f571f359f1f159f5f97135fd5",
  "572f0f9g19/7ff6ff0f869f0f06df0ff6ff8ffedf0f06df9f9f9fffffffffaebfffffffcf9effffffff1f9",
  "79f2f2ebf5fcfff2f1f9f1f1f9f0f069fffffff6f66ffbf3f33ffffff2ffe22ffffff7f66663fb7332f266",
  "b2ff6f2aff6222fa6622f262f6f66622f2672efaefbefbefa3f3e223fb7332f2623ffffff2f3f26ffffff6",
  "f66efffffffef6667ff4f42ffffffff6f72ffffffff6666ffcccaff4643fffffffff442ffcccaff445fff4",
  "542ff7666ffccfbffdcffff6c42ffd553ff6663ffcfc2ff5f52ff55dfffffffff55fbff55572f2fe6fffff",
  "f2f2ea2ffffff5f44c65fd5d70f04c33ff4a2af4c820f04f2cf8d8f1f6482affeaa9f9dfbcf9efa2f2ea2d",
  "fd5d7bfbfbbffffff2f1f921ff59f6f4f8f5f55936f54c73f3f62ffffff3f3e2fffffff7f77f73fb622bf3",
  "6633ff632bf76g14/3f76223f3622bfbefbffbffb3f3e223fb73f3fb6223fffe2bfbfaaffffffff37ffff3",
  "f3bff76672f0fffffffff3f3fffffffff5fc4ff4fc4ff2f2fff9ff4ff8f44ff0f04ff4f44ffffffff2f36f",
  "f8f8cffcf9cff0ffcff1f95ff2f36ff1fcfff2f5fff5f35ff1f15ff5f55ff4f44ff6f0f42g18/5f64464fc",
  "54f4f045f6ff662cf54425f15576f046f5f55536f2e62dffffbcf9ffacf2cc2ff9f537f37f35fcfc26f5f4",
  "65f55df4f44cfdf555b4f4447ff5f13ffffffff6f22ffffffff4c56ffcc22ff4c57ffffffff4c02ffcc42f",
  "f4c0fff4c02fffffffffcfbffdcfafffc06ffff33ff6f62ffcfcfff5f02ff7fffff4c8fff5d13ff4c476f5",
  "f46ffffffefeeeeffffff7f6e664fc6464f464fcff646cf46564f46464f66ffcf46f66f6666ffdfffdfdef",
  "e4f7f46ffff776fe766dfdfff6f5f565ff7df4f46cf5f57574f4e47g144/3f0f02ffffff3faea2ffffff5f",
  "46c61f8602ffffff1ff6ff9f46131f064f9f260fff5733ffffff9f8efbdf9ffa1f2efaff97133f26221fdf",
  "a23f1f1bffffff1f068f5f57535f57777f0f26ffffff3fae22ffffff5ffe661f86221f06631ff6629f562f",
  "1f1773ffffff1f4623ffffff9f8efbdf9efadfeeee1f97bf3f26623feff2ff1f221f17bf1f57bfdf9fbf5f",
  "66672f0f8affffff2f2ffaffffffff45ce0f85ef0f05cbfff58a8f458a1f05cfff27af4f458a2f27afaf8d",
  "fbef9dfb0f2d9a5ff5dfafafaaffcf8aff1f8affffff0f058f5f159b4f5dcfff4f1fffffffff6e66ffffff",
  "ff4456ffc442fffffffff513fffffffff452ff440fffcc8aff6622ffccfbffddffff6c0affd513fff666ff",
  "ff8fffdf8aff55bfff4c8fff553fffffffbf9f9bffffffbfbfbbffffffff55ff3ff73b5f555f1ff51bff77",
  "ffffffff1f959f1f5d1b3f373b9f9dffdf9dfbffffffff951b3f373bffffff3f1f1b1f559f9f9d9f5f153b",
  "5f555f3f1f33ffffff2f3ff3ffffff7f4467afccabffffff3ff533aff6a32f0e632f042fffffff2f2623af",
  "fefbef9efb2f2d233fb7332ff623ffffffff1f23ffffff3f1fbfff9dbf6f4467afff02g18/dff4c6aff622",
  "9ff5f38ff4028ffc068ff4428ff70fffffffaff6228ffcfbcffcfeaffd02fff5fbeff6669fff82afff029f",
  "ff9faff6affff733eff667ffff06ffffffef6e76ffffff7f44461f95130f04f30ff4028fccfaffffff6f04",
  "0f0f5402ffffff8f8cfbcf9ffbcf7c4f1f95132ff6261fff936f5f461f15ffff04ff5f7f136f4547g144/3",
  "f3f93ffffff2f2eb2g12/5ff5f38ff4c30ff4828ff486ffffff0ff48f0f6482ffefe68facfbcfbcfacfac8",
  "a9fbd9b2f36a2ffffff2f3f925f759f8f2c8f5f3fd3ff65c76f4f56ffffff6f7f7effffff5f4c566fe5f64",
  "ff4576ff456cf64564f4456ff445fff4476ff6f76ffffffcfddfe4ffc565ff557ef6f765fcfd66f5f565fd",
  "5df4f44df5f55d74f44572f0f16ffffff2f2e26ffffff5fc4665f85060f84f70ff4068f44060f04f60fff0",
  "f0f6486af2f2e8fffffcf9cfe0f2c079f95172f26a61fcf866f5f4f1f1f9f8ffc8f5f15574f4467ffff36f",
  "fffff2ffe72ffffff7fff77aff6322ff6732ff632aff6322ff672ffffff2ff6332ff63affffffeffefa6ff",
  "e763ff7f33ff6323fffb22ffff27ff7bg11/bb6ff777ffcf42ffffffff2f22fffffffff54fffc583ff3553",
  "ffff02ff4546fff542ff551fff4502ffff22ff9dfbfffdfeff6d02ffb51fff272affcf82ff1f06ffffffff",
  "0dg14/6f0f02ffffff6f2ee2ffffff5f44c64f8cffcf0fc3fff40fcfccfa4f04426f26af4f44026f2622cf",
  "8ffbcf9cfa4f2c065f9553ffbfbfffcfa2ff9f8f5f159f4f068fffffff6f4447g144/2fff02ffffff2fff2",
  "2ffffff5ffff60fff022ffff3ffffff9fff020ffff22fff0f8fff022fff228ffffbcffffaffff023fff332",
  "fff23ffffff2fff029fff9f0fff8fffffff4ffff7"]

/-- Packed bitset 47 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask47 : Nat := sunMask% [
  "6f4f46ffffff2f6e2fffffff5f444f4fc4460f44430ff402cf44460f44420f440fff44022f662fffffffcf",
  "dcfa0f6cf21fd513afeefa1fcf822f5f021f55ff0fff8fff55134f44473f1f1fffffffff3f3fffffff5f5f",
  "5f1f9f1f3fffff1fff1fdf5f5f1f1f5f1f1f1fff5f5f3f3f3fffffffdf9fff1fff1f1f9f1f3f3f3f1fdf9f",
  "3f1f1f1f1f9f1f1f9fdf9f9f5f5f5f3f1f13ffffff3f3f3fffffff5f5557ffffff1f15531ff513ffffff1f",
  "15f31f151fbfffbb3f37339f9dfbdf9dfb1f3d131f9513ffffff1fdf937f5f571f159f1f159f5f15135f55",
  "572f0f9g19/7ff6ff0f869f0f06df0ff6ff8ffe9f0f06df9f9f9fffffffffaebfffffffcf9effffffff1f9",
  "79f2f26bf1fcfff2f1f9f1f1f9f0f069fffffff6f66ff3f3f33ffffff2ffe22ffffff7f66663fb7332f266",
  "32ff6f2aff6222f26622f262f2f66222f2622afaefbefbefa2f2e223fb7332f2622ffffff2f3f22ffffff6",
  "f66efffffff6f6667ff4f42ffffffff6e62ffffffff6666ffcccaff4443fffffffff442ffcccaff444fff4",
  "442ff6666ffccfbffdcffff6c42ffd553ff6662ffcfc2ff5f42ff55dfffffffff55f3ff55572f2fa2fffff",
  "f2f2ea2ffffff5f44c65fd5d70f04c30ff4828f44820f04f28f8c8f0f4482affeaa9f9dfbcf9cfa2f2ea25",
  "fd5d7bfbfbbffffff2f1f821ff59f0f0f8f5f15934f44c73f3f22ffffff3f3e2fffffff7f77773fb6223f3",
  "6633ff622bf76g14/3f76223f3622bfbefbffbffb3f3e223fb73f3f36223fffa2bfbfaaffffffff37bf7f3",
  "7337f76672f0fffffffff3f3fffffffff5f44ff4fc4ff2f2fff0ff4ff8f44ff0f04ff4f44ffffffff2f26f",
  "f8f8cffcf9cff0ffcff1f95ff2f26ff1fcfff2f1fff1f15ff1f15ff5f55ff4f44ff6f0f42g18/5f44464fc",
  "44f4f044f6ff662cf44425f15534f044f5f55536f2662cffffbcf9ffa4f2c42ff95537f37735fcfc26f5f4",
  "65f15df4f44cf5f15534f4447ff5f13ffffffff6e22ffffffff4c46ffcc02ff4c43ffffffff4c02ff4c42f",
  "f4c0fff4c02fffffffffcfbffdcfafffc02ffff33ff6e22ffcfcfff5f02ff7fffff4c8fff5d13ff4c476f4",
  "f46ffffffefeeeeffffff7f66664fc6464f464f4ff646cf46464f46464f46ff4f46f66f6666dfdfffcfdef",
  "e4f6e467fff776f6666dfdfff6f5f465ff7df4f46cf5f57574f4647g144/3f0f02ffffff3f2e22ffffff5f",
  "46461f8602ffffff1ff6ff9f46021f064f1f060fff5713ffffff9f8efbdf9efa1f2ef2ff97133f26221fcf",
  "823f1f13ffffff1f068f5f17135f57573f0f22ffffff3f2e22ffffff5ff6661f86221f06631ff6229f462f",
  "1f1773ffffff1f4622ffffff9f8efbdf9efadfeeee1f973f3f26223feff2ff1f221f17bf1f17bfdf9fbf5f",
  "46672f0f8affffff2f2ffaffffffff45ce0f858f0f05cbfff58a8f458a0f05cfff27af0f458a2f27af8f8d",
  "fbcf9dfa0f2d8a5fd5dfafafaaffcf8aff1f8affffff0f058f5f159b4f45cfff4f0fffffffff6e22ffffff",
  "ff4446ffc402fffffffff513fffffffff442ff440fffcc8aff6622ffccfbffddfbff6c02ffd513fff666ff",
  "ff8fffdf8aff559fff448fff551fffffffbf9f9bffffffbfbfbbffffffff55ff3fb73b5f555f1ff51bff77",
  "ffffffff1f151f1f551b3f373b9f9dfbdf9dfbffffffff951b3f373bffffff3f1f1b1f159f9f9d9f5f151b",
  "5f555f3f1f33ffffff2f2ef3ffffff7f4467af8cabffffff3ff533aff6232f04632f042fffffff2f2623af",
  "fefbef9cfb2f2c233fb7332ff623ffffffff1f23ffffff3f1fbfff9dbf6f4467afff02g18/dff446aff622",
  "9ff5f38ff4028ff4028ff4428ff40fffffffaff6228ffcfbcffcfe8ffc029ff5f3eff6669fff82afff029f",
  "ff9faff6affff733eff667ffff02ffffff6f6e66ffffff5f44461f95130f04f30ff4028fccfaffffff0f04",
  "0f0f4402ffffff8f8cfbcf9ffa4f6c4f1f95132ff6221fdf936f5f461f15ffff04ff5f1f134f4447g144/3",
  "f3f93ffffff2f2ea2g12/1fb5f30ff4c30ff4828ff482ffffff0ff48f0f6482ff6fe68facfbcfbcfa8fac8",
  "a9fbd9b2f26a2ffffff2f3f821f359f0f248f5f3f93ff64c76f4f56ffffff6f6e76ffffff5f44564fc4f64",
  "ff4574ff456cf44564f4456ff445fff4456ff6f76ffffffcfdcfe4ffc565fd5576f6f765fcfd66f5f565f5",
  "5df4f44df5f55574f44572f0f06ffffff2f2e26ffffff5f44460f84060f04f70ff4068f44060f04f60fff0",
  "f0f44062f2f268fffffcf9cfe0f2c061f95172f26261fcf866f5f4f1f1f9f0ff48f5f15174f4447ffff32f",
  "fffff2ffe32ffffff7ff7772ff6322ff6732ff632aff6322ff672ffffff2ff6322ff632ffffffeffefa6ff",
  "e763ff7f32ff6323fffb22ffff23ff7bg11/bb6ff677ff0f02ffffffff2f22fffffffff54fff8502ff1553",
  "ffff02ff4546fff542ff151fff4502fff722ff8dfbfffdfaff2d02ff951fff2722ffcf82ff1f02ffffffff",
  "05g14/6f0f02ffffff6f2e22ffffff5f44464f84ff4f0f43fff40fcfccfa4f04426f262f4f44026f2622cf",
  "8ffbcf9cfa4f2c025f9513ffbfbbffcf82ef9f8a5f159f4f048fffffff4f4447g144/2fff02ffffff2fff2",
  "2ffffff5ffff60fff022ffff3ffffff8fff020ffff20fff0f0fff022fff228ffffbcffffaffff023fff332",
  "fff22ffffff2fff021fff9f0fff8fffffff4ffff7"]

/-- Packed bitset 48 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask48 : Nat := sunMask% [
  "g292/dfffffff7fff7fffffff5ff557g12/5ffd5g28/7fffffdg14/7ff7f7ffffffdfffffffff57dff7dff",
  "fffffdfff57g45/6fffffeg10/26ffffbg11/eeg10/beg10/b7ffffaeg38/bfbfbg10/eag13/7fbf7fffff",
  "ef6g11/afaeffffffff6fff6f6faeffeffeg14/bfbfbg13/3f3f3g27/cfcg21/e6efffffffffc6cg15/cdd",
  "ffffeffff55cg27/dfffffeeefffcfcfff5fdffff7g20/afaffeffffff2f2ea6ffffffffe6c77ff7f7ffe7",
  "e77ffdffffffff9f25f6efafafff74c7ffffffffbdffffbg12/7f7bfbfbfffffff2fbfbffff7g11/597fff",
  "fffffbfeeg10/ag10/7ffffbf66fff767g26/7777g14/bg12/73fffb737ffffeeffbfbeg14/bg11/cg21/5",
  "ff4ff7fefffffefffdg19/eeffffffff3fb6g10/bfffffffff3f9dff3fb6ff9fcfff7f5ffffff7ffffffff",
  "5f55g10/afeeg26/e76fffe67ffffe6effffffff37f7ffaeefff77f7ffaeefffffffffbffeg14/b7f7ffef",
  "eeff7f66g14/777g21/effeffffffffeefeffeffeg20/eefeffeefffffefefffffffffefffffeg19/eg36/",
  "efdfceg20/efee6fe76fffc74fcfffeeffffffcf47ffffffffcfd7f6g17/eg10/7f7ff777ffdfff6f5f56g",
  "14/d757g296/cffeffffff7fff2fffffffdffeeeg12/5fff6g19/7f5667g15/effffffff5ff7bf7fe76eff",
  "effeff5f6fffd7ffffffffdfdfbfffffffafdf9g25/afefefffcfcfffffefffffff9fcfdfffefafcfdfdfa",
  "fefafbg31/cfcfffdf8g17/9g11/9g10/eeg11/dffff7eg22/4dffffefffffeeffff7fffffdg17/59ffffe",
  "eg11/8ffff5g11/5bfffffffbf9g11/bg11/ddff3ff7fffff5ffdg17/bg11/bfffff9fbdffffbg11/95ff7",
  "g11/3f1fffdfddg37/7fffffffffcffffeg12/dg10/9ff7ffaeg10/e6f7ffffffffbg11/b7f7fff6f7ffff",
  "ffff5ff7g24/afff8eg18/dff4c6aff7fffff5ffcffcfeffffffefff76ffffbfffffffbfffb78ffcfffffe",
  "fefffffffff5ffeff666g10/a6dfffdg11/77g20/6e76ffffff7fc4f67fff7fffffff4ffc7g31/8fdcg23/",
  "636dfffbf7f5ff6dfd5ffffffff5f7f3g153/bf9fffffff2f6eb6g21/4c7g18/affeaf6f76e6ffffffefac",
  "fffffefeffffff9fbd9fffbfa6ffffff2fff9edff5ffffffff5f3fdfffffffffdfdfffffff7fff7g13/7ff",
  "7ffffff5f7fff5fffffffdfff5g10/5g40/dfff7fdf5fffd5dfffffff5fd5dfffffffbfdfdfffffffff3f7",
  "7g12/7fbf77ffffffdfffdfffffff9f17f7ffffff7f75d7bfbfff9g17/9fdfdfffb7f7g14/dg25/bg19/7f",
  "ff77fff7f6ffffffeffefefffffffff676ffffff7ffff72ff6bg10/efeffffff3ffffffff636bfffbe2fff",
  "f6fff7g22/cfceffffffff2fa6g14/e7e7fff7dg16/5d7ffffbfff75c6fffffffffdfffffffeffffffffbf",
  "ffffbfbfffdfceff1f86g24/efdfdeffffffeffefeffffffdfdfdeefffffffdfdg13/cfdeffeffeffffdcf",
  "efffeffefdg15/dfdddfffffffffdffeffdfdg169/efffceg23/eg30/afffafffffceafffaf8g23/bfff7f",
  "ffffffafff2edg23/"]

/-- Packed bitset 49 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask49 : Nat := sunMask% [
  "g315/7g17/dg29/7fffffdg38/dff7g95/eg68/bg29/7g11/7g23/7fffff7g98/6g29/dfffffefffff5g53",
  "/7g20/eg26/eg14/7ffdffffffff9fffffeg20/dg32/affffffff7g11/7g77/7g98/7ff4ff7g11/dg20/ef",
  "fffffff3ff6g26/3ff7ffbg14/7ffffffff7g44/7g11/eg11/7g11/7g35/7g29/7g35/eg29/efffffeg80/",
  "eg29/7ff7ffffffffcg11/cff7g11/7g32/7ff7ffffffffeg20/7g320/dg17/7g80/7g20/bg29/bg23/9g1",
  "1/dg152/7g47/5g11/7g35/dff7ff7ffffffffdg29/bfffffdg35/bfffffdffdg47/cg17/dg17/eg11/eg2",
  "9/7g38/eg23/dff4ffeff7ffffffffcffcffffffffeg23/cffcg20/eff7g68/7g11/4ffcg32/cffcg23/7g",
  "14/dff5ffffffff7g224/7g11/dg38/dg11/7g41/7ff7ffffffff7g11/dg14/5g53/7ffffffff7g11/bg29",
  "/7g11/dg23/7ffdffffffffdg98/7g32/7fffff7g32/7g17/7g53/7g23/7g11/5g11/dg92/eg23/dffffff",
  "ffefffffcfffffeg212/eg59/eg11/efffffdg23/bg11/afffffdg23/"]

/-- Packed bitset 50 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask50 : Nat := sunMask% [
  "g471/6fffffeg10/afffffbg11/eeg22/b7ffffaeg42/bg11/bg39/ag13/7fffag41/3g29/cg23/e7eg10/",
  "6g16/cfdffffeffffd7cg27/dfffffeeefffffcfff5fdffff7g20/afefffffffffaf2eafffffffffefcfff",
  "ffffffefeg13/bfafffefafaffffccg35/bfffffffafbg31/eeg10/ag17/eeg34/7g35/3fffffeeffffbeg",
  "26/eg24/7g10/eg23/eeg11/6g29/6ffffeg12/7g25/eg57/eg11/eg37/efffffeg38/effeg11/efffffeg",
  "20/effeffeefffffefeg35/eg38/dfceg20/efffffffefffcfcfefffefffffffefcfffffffffefdffeg38/",
  "dfffffdg317/cffeg10/2g11/eeg12/dfffeg21/deeg28/7ffffe76effeffeff5f7fffd7ffffffffdfffbf",
  "ffffffbfdf9g29/efffcfefffffefffffffffdfdfffefbfffdfdfffefafbg33/efffff8g17/9g11/9g10/e",
  "g12/dg29/dffffefffffeeffff7fffffdg17/dfffffeeg11/8ffff7g12/bfffffffbg13/bg18/7fffff7g2",
  "0/bg17/bg19/b7g14/bfbg54/dg17/dg10/9fffffaeg10/e6g29/6g10/5g27/efffeg19/dff5eefff7ffff",
  "f5ffcffcfeffffffefff7eg18/cffcg17/5ffeff66eg10/eedg38/efeg24/cffcg32/8ffcg23/6fedg10/e",
  "dffdffffffffdg194/5dg28/7g11/dg36/dfdff7ffffffffdfffdfffffffffdfdg11/7g16/7ffffff5ffff",
  "f5fffffffdfff5g10/5g40/dfffffdf5fffd5dfffffffdg11/bg13/3g39/9f9g17/bfff9g43/dg49/7ffff",
  "7feffffffeffefeg10/7eg15/6bg28/6bfffffffaffffefff7g24/ceg27/7effff7dg17/dfffffbffff5cg",
  "10/dg16/bfffffbfbfffdfceff1f9eg24/efdfdeffffffeg11/dfdfdg11/dg13/cfffffefffffffddg10/d",
  "g18/dg10/dffeffdfdg169/efffdeg23/eg30/efffefffffceffffaf8g27/7fffffffefffaedg23/"]

/-- Packed bitset 51 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask51 : Nat := sunMask% [
  "g315/7g17/dg29/7g47/7ffffffffdg67/afffffbg11/eeg28/aeg94/eg17/eefffffeg34/7g29/dg23/e7",
  "g10/dg17/cffffffeffffd5g35/effffcfffff5g27/efeg23/eg18/dffffffff9fffffefag23/bg15/bfbf",
  "ffffffffafbg18/dg359/eg106/eg29/efffffeeg80/efdg23/eg11/dfffcg11/cfcg11/dg41/dfffffdg3",
  "17/cg21/dg17/dg25/dg35/efffffefffff5ffffff7ffffffffdfdfffffffffafdg27/ag23/9fdfffffeff",
  "fcfdfffbfefffbg31/cg108/7fffffdg41/7g11/dffffffffbf9g23/dffffff7ffffffffdg29/bfffffbff",
  "fffffbg27/bf9g72/dg10/9fffffeeg10/eeg10/bg18/6g10/5g27/bg26/5ffaff7ffffffffcffcfffffff",
  "feg17/bfffff8ffcg20/eff6g65/5g14/cffcg32/8ffcg23/6g14/dff5ffffffffdg332/7g20/dg14/5g53",
  "/5ffffffffdg11/bg41/dg11/9fbg21/bg25/bg72/7ffffffffeffeg26/bg41/affffffff7g124/bg11/1g",
  "27/eg23/dfdg27/cfffffeffeffffdcfffffeffffdg29/dfffffdg171/eg59/eg17/9g23/bg11/afffffdg",
  "23/"]

/-- Packed bitset 52 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask52 : Nat := sunMask% [
  "g292/dg19/7ff777g12/7fff5g34/dg14/7ff7g18/dffff7dg94/eg23/7fffffeg38/bfffbg25/7g11/7g1",
  "1/bg15/6f7g98/7eg11/dg16/ddg10/5cg34/eeg11/dffff7g20/ag26/7ff7ff7g20/9ff5g11/4g11/dg17",
  "/7g14/affffffff7g24/eeg28/eeffff77g28/77g28/3fffff7fffffeeffffbeg48/7ff7ff7g41/3ff6g20",
  "/3fffff3ff6ffbg14/7ffffffff7g44/7ffffff7ffffe6efffffffff7f7fffffffff7f7fffeeg28/7f7fff",
  "fefffffeeg16/7g36/efffffeg21/eg13/eg35/eg36/efffceg24/6ff7efffffffeg11/eff7ffffffffeff",
  "7f6g30/7ff77fffffffeg22/7g299/eg18/dfffeeg12/7g23/7ff667g24/5ff7bf7ff7eefffffeffffefff",
  "f7g12/bfffffffbfff9g25/bfffffffffdg13/dfffdg11/dfffffffbg33/dfffff9g17/bg11/9g29/eg22/",
  "ddg22/dg17/d9fffffeg11/8ffffdg12/bfffffffbg29/3ff7g38/bfffff9g20/5ff7g11/bg56/dg17/dg2",
  "9/6f7g21/7f7fff6f7g36/efffeg19/dff5e6eff7ffffffffcffcffffffffefff76g17/7cffcg17/5ffeff",
  "667g10/eedg53/7g11/4ffc7g31/8ffcg23/63g13/dg11/7fff3g155/bg36/7g27/7f7g24/bfffbfffffb7",
  "ffffffbffffffff7ffffffff7g15/dg25/7ff7ffffffdf7fff5fffffffdfff5g10/5g53/5dfffffff7g11/",
  "bfffdg25/7g35/7ff5g26/9fffdffff7g66/77fff7f6ffffffeffeg12/76ffffff7ffff76ff6bg19/7ffff",
  "ffff63ffffffeeffffefff7g24/ceg27/7f7ffffdg16/7d7fffffffff5c6fffffffffdg24/bfffffceffff",
  "deg24/effffeg18/dfffffeg23/cg14/cfefffeg23/dg188/efffceg23/eg40/cfafffaf9g23/bfff7ffff",
  "fffafffaeg24/"]

/-- Packed bitset 53 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask53 : Nat := sunMask% [
  "g12/bfeeefffffffdfddfffffffeffcfeffffdeeffdffffffffbdffdfffffeefffeeafffffffdfdffaafef",
  "fedfdfbfeffefbbfdfaaefffff9ffdff8fffag17/bfffffffffbfbg25/dfffdfffffffff9fffdfffdfffff",
  "ffffbfffffffffdfdfffffffbfffbfbg11/bfffffffdf9f9fdfdfbfdfff9fdfffdg184/effcffeg10/cg17",
  "/beffffffffef9fffffffffdf9fffefeeffffdfffefffff9f9fff9g11/effeffffffbbg10/eeg27/efefff",
  "ffbffefeafffeafffffeeffeeffffeffffffffafffeafffffbbffeeg13/effffffffeeg10/eeeg15/eg11/",
  "effeffffcffffecg15/cfeg11/cefffeeeffeeg10/efceffdfffffeeefffffcffffffeffdfdg15/dfdfeff",
  "fefffffffbfbfbfffffffffcdcfffffffffcfeg15/8fffcffdefbffe8ffffeafbfbfffef9fffafaeafdfdd",
  "ffffffbg13/bfff9fefcfbfdffdffffdfcfffffebffffffffbfbg17/eg12/eg22/aag20/bfbfffbfbfffbf",
  "bbffffeafffffaffffffffbffffffffbffffeg25/dfcdg14/dffcg10/cfffdffcg11/effdfccffdfdfffff",
  "feffffddfffffeffdfdg18/dg10/dfffeg23/dffddeffffdffffddg19/effcffffffdbfffefadffffbffff",
  "ffeffcdefffffbfffffbffffdaffffffdffddfcffcfffffddg21/effaffffffffcdfffffffeffeeg16/eff",
  "afffcfffffefafffffffffcfbfffffag14/effag27/dfbg10/efffffffefeeg10/eg11/cecfcfffcg11/eg",
  "21/dfffdfdg15/efefefdfdfffffffffdfffffcfcfefdfffffffeeg302/bfaebeg11/efffffeffefffffff",
  "feffffffffbffbffffffbffebbffffffbfbffbfffffeffeefeffffffffaffebg10/affffffbfffbfffffbf",
  "ffeeffffffabffffffffaffaffffffffddcfffffefffcdefffffffffdffbff8fefffffbfffff8affafafff",
  "ffffff9ffbffbdg10/bfbbffcfaafffffeg16/9bffdfcg145/bfffbfffffffbfbg45/bfffbfffffbfffbfb",
  "fbfbfffffbg11/bfbg27/bfbg13/bfffbbffffffag13/efffffffeg17/bfffbffbafffag19/efbffbg16/a",
  "bg11/bg24/afffeg19/dffdeefffffffffdffcffceeffffbfffffee9g17/8ffcfffffffeafffaefffdffef",
  "feee9fffbfeffffedfffffaffeafffffffeffeeg16/efefffffffffdfefffffffffcffcffcfeg30/cffcfb",
  "g18/effeff9ffffbfffffe9ffdfffffcffdfffffeg161/effefeg21/ccfdffcdeg12/cffeefffffcfffefe",
  "ecfecfffffffeefecceffffffefffeeg11/edfffdfcfeeffdfffdg151/bfffbfffffffbfbfbfffffffffdg",
  "29/9fff9fff9fffffdfffbfbfbg13/bd9fdffdbfffffbfffff9fffffff9f9f9f9ffdffdffddfdfdfffffff",
  "bg34/effeffeffffffbg13/bffebffffebfffffffefffffeffeg11/ebfbfffbfeg21/bg21/effeffffffff",
  "fdg11/dg23/dg16/ddfffffffeffedfefffdffffeffeffcffefffffeffffffffeg27/efefefffffffffefe",
  "g17/eg11/efefffefffffffffefefefefffffffffefeg17/efeg15/efefffffffefefeg289/"]

/-- Packed bitset 54 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask54 : Nat := sunMask% [
  "g471/efffffeg29/eg22/bfffefeeg14/dfffff9g21/bg11/eg28/eg10/effffffebfffffefffeeg18/bg6",
  "3/eg11/eg12/eg16/cg13/cfffffffffeeg10/efefffdfffffeeefffffcfffffffffdfdg19/eg11/bfbfbf",
  "ffffffffefcfffffffffeg17/afffcffdeffffecffffeeg13/bg15/bg19/efefffdg15/ebg10/bg17/eg57",
  "/bfffffbfffffffbfffffeefffffaffffffffbffffffffbg62/effffffeg11/effffeeg11/eg11/eg67/eg",
  "33/eg11/eg19/efffffbfffffbfffffeg15/eg28/effefffffffffdfffffffeg20/effefffefffffeg11/e",
  "g25/eg40/eg35/cfcfffeg55/efffefdg17/eg453/ag21/dfdfffffefffcfeg15/cfffffffbfffffdfffef",
  "ag33/efeg23/9g151/bg13/bg63/bfbg17/bg29/bg19/bbg28/eg17/bfffbffbffffag41/abg11/bg24/ef",
  "ffeg19/dffdeeg12/cffcg13/edg17/cffcffffffffefffeefffdffeffeeeg11/edfffffeg32/efeffffff",
  "fffdfefffffffffeffcffcg32/cffcg23/effdffffbfffffedffdfffffcffdg170/efeg21/ccg19/cfffef",
  "ffffcfffffffefecffffffffefecceg10/eeg11/edfffffcfefffdfffdg151/bg11/bfbg41/9fffbg13/bf",
  "ffbg20/dg22/dfff9ffdg56/effeffffffbg22/ebg13/effeg11/ebfbfffbfeg43/effeg21/dg23/dg17/d",
  "g10/edfeg11/effdffefffffeffffffffeg27/eg47/eg17/eg11/eg341/"]

/-- Packed bitset 55 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask55 : Nat := sunMask% [
  "g24/dfddg17/dffffdffffffffbg30/bfffffdfdg11/dg15/9g347/dg31/bg21/dfbg23/bg221/dg41/dg4",
  "1/dg30/dg28/bfffffffffbg23/bfbfffdffdg32/dg16/bg86/bfffffbg20/bffffffffbffffffffbg174/",
  "dffdffffffdfffffdg29/dfffffffdg47/dfffffffffdg24/bfffffffffdg31/bg21/dg55/bg46/dg67/dg",
  "17/dfffffdg499/bg17/bg213/bg11/bfbg59/bfffbg19/bg29/bg15/bffffbffffffbg43/bffbg804/bg1",
  "1/bfbg63/bg13/bfffdffdg22/bfff9fffffdfffffdfdg69/bg104/dg11/dg59/dg10/dg465/"]

/-- Packed bitset 56 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask56 : Nat := sunMask% [
  "g38/dffffffdffffdffffffffbfffdg26/bg17/bfdffbffffff9ffdg350/dg31/bg23/bg21/9g223/dg41/",
  "dg23/dg59/dg17/bfffdffdg26/bfffffffdg21/bg11/dg16/bffffffffbg77/bfffffbg14/bfffffbffff",
  "ffffbffffffffbg221/bg11/bg17/bg59/bg41/bfffdfffffffbg11/bg100/dfdfffdg61/dg472/bg47/bg",
  "16/dbg64/dbg150/bg13/bg63/bfbg17/bg29/bg15/bffffbffffffbg43/bffbbg58/bg102/dg29/dg11/d",
  "g68/dg35/dfbg36/bffdg452/bg11/bfbg41/bg17/bfffbg13/bg27/dfffffbg83/bg41/bg74/dg41/dg28",
  "/dg465/"]

/-- Packed bitset 57 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask57 : Nat := sunMask% [
  "g15/effffffffdfddg17/dffffdffffffffbg15/eg14/affffedfffffeffefbffdffbefffffbfffff8g59/",
  "dg13/dg69/dfdfffdfffffdg191/cffeg10/dg17/beg22/bfffefeeg14/bfffffdg11/effeg160/eg11/ef",
  "feg26/cg14/effffffffeg11/effeffdfffffeeg13/eg20/dg29/edg10/eg17/ag12/efffffeffbfbfffff",
  "ffffafafffdg23/bfffffffeg19/ebg10/bg17/eg12/eg44/bfffffbfbfffbfbbfffffefffffaffffffffb",
  "ffffffffbg150/eg23/dffdfeffffdffffddg29/dfffffffdg11/eg22/eg12/cfffffffffdg21/effaffff",
  "ffffcdfffffffeffeeg16/eg12/eg11/dg22/effbg29/bg10/eg10/eg23/ecfcfffeg55/efffefdg17/eg4",
  "63/ag12/dg28/ag17/eg29/bg183/bg11/bfbg59/bfffbg19/bg29/bg20/bg28/eg17/bg53/abg40/eg19/",
  "dfffeeg12/cffffeg30/cg11/efffeeffffffefffeedg29/efffeg28/dg11/dfffffdg67/bg189/efeg21/",
  "eeg29/efffefefefefffffffffefeeeeffffffefffeeg11/effffffefeeg158/bfffbfffffffbfbfbg59/b",
  "fbg15/bfdffdbfffffbg13/bfbfbf9ffdffffffdfdfdg45/effeffffffbg22/ebg13/effeg11/ebfffffff",
  "eg43/effeg21/dg40/ddg22/effeffdffefffffeg36/efffeg11/eg17/eg29/efeg11/eg47/efffeg289/"]

/-- Packed bitset 58 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask58 : Nat := sunMask% [
  "efeffeffffffafeeg10/cg11/cffffffeffffcffffffffbcfeeffffdefebfeeg14/afeefefffffbfffffb9",
  "fdffaaffffadfdg14/bg192/dff5g17/dg11/7g32/dg14/7ffffffffdff7g10/7g36/6fffffeg10/afffff",
  "bg11/aeg10/bg11/b7ffffaeffffeg78/eg17/eg10/eeffffeeg64/6g11/6g11/67g10/c6g16/cfffffe6f",
  "fffd7g10/eeg10/efffffdffffff6g16/57g10/55ffffffffaf6fffffffffaf2efbffffffff4dg10/effff",
  "ffdffff4fffff8ffbcfadfffffcfffffeg10/bffbbffffbffdfffffbffbffffffag17/dfddfbffffffff7f",
  "faffffffffbg20/eg35/eg20/bffbffbffffffffefffffefffffag14/bffbg155/eg57/eg11/eg17/efeff",
  "fffbg11/efffffeg17/bg20/effefffffffffdfffffffeffeeg16/effeffecfffffcfeg35/eg36/effffef",
  "fffffffeffeffffffffeffffffffeffcfffcfffffffefffffcg11/dffeffffffffdg14/effffffefeffedf",
  "dg23/dg299/effefffffffffefag11/efff7feffceg10/5fffff9ffbffffffffdeg10/dffffffffaffeffe",
  "fff7ffffe7feffeffafffffeffd7g10/9fffffffffeffffag11/bffffffffcg11/cffffffffeffffffffdf",
  "ffffffffcfdffeffefffffffffeffffbefeffag14/cffafffffag14/dffbg33/5g17/5g17/dfffffdfffff",
  "7fffffdg17/dfffff7g17/7g11/5ffffffffbffffbffffffffbffbffffffff7ffffff7fffff7fffff7ffff",
  "7g12/7ffffffffbff7ffbfffffffbffbfffffffff7fbg12/bffffbfff7g10/3fffffffffbf7fffffffffag",
  "43/bfffafaeg10/e6g10/bfffbfbfffffffffeff6g38/ag26/5fefff7fffff5ffcff4g13/e9ff7g14/8ffc",
  "ffffffffaffffefff5ffeff6feg11/eg29/efffffffffefefffffffff5fefffffffff6ffcff4feg30/8ffc",
  "g23/6fefffffbfffffedffdffffffffdg443/bg11/bf3g27/dff5ffff5fffff9g15/bfbfffbg13/bg11/b7",
  "g16/dg11/ddg41/7ffffffffeff6fefffffbfffffafffffffff6ffbff6g13/eeffefeg11/abfffffaffffa",
  "fff7g13/bg11/ag53/bffffffffdg20/effeffaffffffffbfffffdffefffffeg24/effffeg18/dfdffeg30",
  "/efffffffdg11/dfffeffffeeffffeg14/dfffffffffdfdg165/affffag23/eg30/eg11/bfffff8g10/bff",
  "fffag11/bffffffeffffedg23/"]

/-- Packed bitset 59 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask59 : Nat := sunMask% [
  "g330/dff5g29/7g47/7ffffffffdg50/6fffffeg10/afffffbg41/aeg119/eg64/7g23/e7g10/cg17/cfff",
  "ffeeffffd7g10/eg63/ef6g11/6eg10/eg11/effffffdffffcfffffffffefag41/bfffffffffag17/dfddg",
  "10/7ffeg29/eg71/efffffefffffeg173/eg57/eg49/efffffeg38/effeg17/eg26/eefffffefeg35/eg47",
  "0/effeg23/efff7feffeeg28/deg19/eg14/effeffeffefffffeffd7g10/9fffffffffeg25/dg11/cg17/d",
  "fffffffffcfdg41/cg78/7g29/7fffffdg41/7g11/dffffffffbg13/bg18/7fffff7fffff7ffff7g21/bff",
  "7ffbfffffffbg57/bf7fffffffffbg43/bfffafaeg22/bg15/effeg38/bg26/5fefff7fffff5ffcff4g13/",
  "eg18/8ffcg20/effefeg11/eg29/efffffffffefefffffffffdfeg12/cffcg32/8ffcg23/efeg11/edffdf",
  "fffffffdg443/bg13/3g27/dg13/bg15/bfbfffbg25/bg72/7ffffffffeff6feg11/eg12/bff7g13/eg17/",
  "ebfffffaffffefff7g25/eg83/eg14/bg14/eg24/effffeg18/dfdg33/efffffffdg11/dg29/dg177/efff",
  "feg23/eg30/eg17/ag35/effffedg23/"]

/-- Packed bitset 60 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask60 : Nat := sunMask% [
  "g12/bg25/dg11/dffffffffbg30/bg10/bffffff9fdffbbffffbdg16/bg380/bg11/bg245/dg41/dg36/dg",
  "53/dg10/bfffdffdg26/bfffffffdg15/bg17/dffdg13/bg113/bg17/bg251/bg105/dg122/dg65/dg361/",
  "dg17/9ffbg20/dg68/bg32/dg17/dg32/bg20/dg177/bg13/bg63/bfffffffbg57/bg11/bg43/bfffbg25/",
  "bg57/bg38/dffdffdg14/9g17/dffdffffffffbffffffffdg86/dffdg32/dffdg38/dffdffffffffdg443/",
  "bg11/bfbg41/bg17/bfffbg13/bg42/dg262/dg465/"]

/-- Packed bitset 61 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask61 : Nat := sunMask% [
  "g14/eeg22/cffffffeg13/bg32/effeg23/bffdg14/bg333/6fffffeg10/ag47/eeg83/eg34/eeg100/cg1",
  "7/cfffffeffffff7g10/eg41/7g21/eg13/6eg22/effffffdg10/8fffcfedg26/bg23/ag17/dffdg13/ag2",
  "9/eg59/bg17/efffffag17/bg155/eg57/eg29/efeg17/eg44/effeg44/ecfffffefeg509/eg11/bg17/ef",
  "feg11/5fffffbffbg20/dffffffffaffeffeffffffffeg14/effdg59/cffffffffeffffffffdg14/eg23/e",
  "g14/cffffffffeg69/7g17/dg11/7fffffdg41/7g11/dffffffffbg13/bg18/7fffff7fffff7ffff7g24/7",
  "ffbfffffffbg57/bg11/bg43/bfffafeg23/bfffbfbfffffffffeg41/bg38/5ffcff4g13/eg18/cffcffff",
  "ffffaffffeffffffeffeg13/eg29/efffffffffefeg21/effcffcfeg30/cffcg23/eg13/edffdffffffffd",
  "g443/bg13/3g27/dg13/bg17/bfffbg13/bg42/dg41/7ffffffffeff6feg11/eg29/eeffefeg18/effffef",
  "ff7g25/ag53/bg29/eg20/dffffffffeg84/eg28/eg30/dg167/affffag54/eg17/ag16/eg18/effffedg2",
  "3/"]

/-- Packed bitset 62 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask62 : Nat := sunMask% [
  "g471/6fffffeg10/ag29/bg11/b7ffffaeg83/eg100/6g23/e7g11/6g16/cffffffefffff7g10/eg17/dff",
  "ffff6g16/d7g20/af6fffffffffaf2eg10/eg11/effffffdg10/afffeffffffffeg44/ag17/dffdg10/7ff",
  "ag29/eg77/efffffag17/bg155/eg57/eg37/bg11/efffffeg38/effeg17/eg20/effefffefffffefeg35/",
  "eg78/cg59/efffffdg325/effeg23/efff7feffeeg16/9ffbfffffffffeg10/dffffffffafffffffff7fff",
  "fe7fefffffbfffffeffdg47/dg11/cg17/dg53/cg78/5g29/7fffffdg17/dfffff7g17/7g11/dffffffffb",
  "g13/bg18/7fffff7fffff7ffff7g27/bfffffffbg12/7g44/bf7fffffffffag43/bfffag25/bg15/eff7g3",
  "8/ag26/5fefffffffff5ffcff4g13/eg18/8ffcg17/5ffeff6feg11/eg29/efffffffffefefffffffff5fe",
  "g12/cff4g32/cffcg23/6feg11/edffdffffffffdg443/bg11/bf3g35/7fffffbg17/bfffbg56/dg41/7ff",
  "ffffffeff6fefffffbfffffeg15/7g13/eg17/bbfffffaffffafff7g13/bg11/eg53/bg29/eg14/bfffffd",
  "ffefffffeg53/eg30/eg371/"]

/-- Packed bitset 63 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask63 : Nat := sunMask% [
  "g144/7f7fbg11/bfffffff7fffffffff3fffffff5fff5fff7f7f5f7f5fffffffff7f5fffffbg19/5fffbf7",
  "fff3fffffbf7f7fffffffffdf7fffffffff5f7f5g147/7g30/6fffff6fffff6fffffeff0f37g16/aeg20/3",
  "fb7ffafaeffffffff7f7fff1fffff0ff6ffffffff6fe6ffbf3fbbffffffaffeag16/73b7ff66f6ff6fffff",
  "eaa2fa67affffffffe76effa6ffeg23/3f262fffffff6f7ffeffffff6f66ffffffffef6e6fff6ff7ffffff",
  "ff6ffeffffffffe7e6fffecefff6c7fffffffff4e6ffecdfffffffff65c6ffffffffeg18/7d7ff66efffff",
  "ceff7ff6fff5dg15/7fdfaf2fffffffff2f2eg10/efffffffff5feg11/7dff3f2eg10/ecffffffff9fbdg1",
  "4/dfffffbg11/6fbfff3fffff6feg17/3fe3g10/afffffff7ffff7ffff2fffff677fff76ff7g15/7f7f77f",
  "fbfe2bfbg15/bfbf3f3fbf33ffffeeffbffaffffffff3ffffffffbffffff3f2fffffffff3f3fffffffff7f",
  "f7fffffeff7feffffff7ffff66ffbfaeg16/b6ffbfaeg14/bfbfff3f36ffbfffff7f7fffff37ffbff7ff7f",
  "ffffff66ff6f2fe3g18/dfedcefff75f5fe45f6ff666ff74ef5f35d7ffffff7f7557ffaeeadg19/bff37f3",
  "7f3ffefce6f7ff65f75df4f6cffdfff7bg11/bffffffffeffaffffffffedfefffefaffeeg10/eefaffeefe",
  "fffffffffcg11/cg19/bfffffag11/eg17/bfffeff7f7fe7ffffffffeeeeffffffffeffefff6567fe64fef",
  "f66fff66766f6656ffffffeff6f6g30/7ff777ffffff6f7fff7ff7ff6f6effffffd76f6ef7g144/3fefaff",
  "fffff3ffef2ffffff5fe7c6fff706g14/ee375fe7dg10/777ffffff9feg18/713ffeeeebfffba7g11/1fe6",
  "ff7fff53fff7777feff7ffffff3fae2g11/eeffffff5fefef5fff66ffffff1f3f7fffffff7f6667ffffff9",
  "faeg14/9fb7ff7f6666bfeffeff3fff1f37ff1f77ffdfffbf5f66673f6fafffffff7f6g12/5dffff7efdfe",
  "fcg15/6fdfffffff7ff5cfffe7afbfedg14/5ff5dfbfefafffefcfff7fffffffff9ffdff7fff9f5f7defff",
  "6fbfffffffff6e76ffffffffef56fffe42g10/57fffffffffe52ffffffffeecefffef2g22/13fffe66ffff",
  "8ffffffeff7fbfff6effffff3fffffffbfbfffffffffbfbg12/7fffff7ff5ff5ff7ff7ffff77g14/7f7dff",
  "ffbfff9fbdg16/b5ff7g13/3fffffffff9fbdffffffff5f75ffff3ff3ffffffff3ff3fffffffff5f7fffef",
  "bfffffffff5f7fff6f7ffaefbg38/b7f3fff6f3ffffffff3ff3g20/6cf7efffeg19/dff5e6ffffffdff7f7",
  "cff4f6fffcfeefff76g18/cffcg17/5ffeff666g11/edfffffeg11/eff667g14/7e76g15/713ffffff4ff4",
  "5ffffcfag24/cfbcg20/6ff676dfff9b7f7ff61f3fffff34ff5fff1f6f7557g144/bfffb7fffffffffeb6g",
  "15/7f7fff6e76ff6efffffa6g12/6f6fe6ffffffafaeg20/2f76a6ffffff7ffff67f77bfaf2eff7ffff7ff",
  "6ff76f6ff7ffffff7f7f7fffffff5fedd6fff7ff5ff557ffff56ff67764fe556fffffffff576fffff6g18/",
  "5ff557efff7fffefff6f7ff67ff5df5f75ff5fffd7cfefdfbfffbfffffff3f3f37g15/717g14/75371fb7g",
  "10/7fd7ffbfbf9g17/9fbd9fff7ff7ffffff7fffff1f3f9f9ffdffdfffdf5f75g17/e7fffffff7fff7ffff",
  "6fafffeffeff6ffffff3afff6feffffff6fff7ffff6beg18/3ffffbfff6bbbfffba6ffffa7ff7bg11/bb7f",
  "f77fffeg11/2f32fffffffff77ffff7f3fff557ffff56ff6576fff753ffffffff65d6ffffb2ffbdg16/b71",
  "fff2f3effff9aff7ff6ffffffff2g15/6ffff7ffffff6f7ee7ffffff7ff7e7fffeg11/76fffffff6f76f7f",
  "fffff7f76f7fff6efeg20/77g11/eg13/6f76ffffffff6f7667g288/"]

/-- Packed bitset 64 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask64 : Nat := sunMask% [
  "g465/eg41/eg23/7fffffeg38/bg11/afffag17/3fffffefeg11/afff7g11/6fffffffeg23/3fffag64/7e",
  "g11/c7g15/cdg11/cg30/7fffeefffffcg10/7g20/eg11/6ffeg38/bg14/eg11/dg78/afffffff7ffff7ff",
  "ffafffff67g28/7g25/bfff7f3ffff7ffffeefffffag17/bffffff7g11/7g11/7ff7fffffeg41/6g20/bff",
  "fff7ff6g17/7ffffffff7g39/dg11/5ffffeeefffffffff7d7g15/eeg24/bfffff3ffffcffffffeg16/7bg",
  "35/efffeg23/efefffffffffeg37/eg36/7g32/effffffffeffeefffffffeff6ffffffffeffefeg30/7ff7",
  "7g30/7g150/3g11/3ffff3ffffff7ff7f7ffff37g21/7g12/7fffffffbg21/33g30/7fff73ffffff7g11/7",
  "fff2g11/eeg12/dg23/7ffe6g25/dff7ff7ff7eefffffefffffffff7g12/bfffffffbg39/dg17/dg11/dff",
  "fffbfbg17/dfffffffffbfffffdg23/bg35/57ffff43g10/dg11/d3g17/3g22/13ffff67g28/3g34/7g38/",
  "7g11/dffdg17/5ff7g58/7fffffffffdfffffeg65/7f7fff6f7g60/dff5e6g12/cffcffffffffefff76g18",
  "/cffcg17/5ffeff667g11/eg39/e7g17/3fffffffcffcg32/cffcg20/7ff67fdfffbg19/7fff3g166/eb6g",
  "22/e7g24/7g11/effeg20/2ff7a6g11/efff7ffffffff7g23/7fff7g29/dfffffffefff5g64/7ffffffff7",
  "g11/bg16/7g16/57g42/9g17/9ffddffffff7g51/effffffff7fff7ffffefaffffffeffeg13/effffff7ff",
  "ffffff6bg19/3ffffffff6bffffffefffffafff7g13/bg22/b2g17/3g21/7f3g11/effffbg29/befffffef",
  "ffffeg24/6g11/7ffff7ffffff7fffe7g24/effff7g15/7eg22/77g11/eg319/"]

/-- Packed bitset 65 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask65 : Nat := sunMask% [
  "g160/bg25/dfffdg23/dg29/bg11/bg13/dg11/dg182/eg11/eg10/bg17/aeg22/bfffefaeg14/bfffffcf",
  "feffffffffeffeg290/efag11/bg11/eg11/eg17/ag12/effffffffbfbg15/dg23/bfffffefeg17/bffbg1",
  "0/bg17/eg12/eg30/bfbg17/bfbfffbffbffffeefffffbffffffffbffffffffbffffffffeg30/eg22/eg18",
  "/effffeeg58/eeffeg23/dffdceffffdfffffdg29/dg41/ceg44/effaffffffffedfffffffeffeeg16/eg1",
  "2/eg11/dg55/bg20/eeg10/eg11/eecfefffeg79/efefffffffffefeeg161/eg12/efffffeg78/eg14/eeg",
  "16/efffffffffbfaebg12/effffffffeffffffffeffffffffbg12/eg10/bg23/effebfffffffbfffffffff",
  "bg13/eeffbg13/eg41/eg17/efffbg17/dfffffffeg54/eg17/ecg11/dg22/ecffffefbg22/bbfffeeffff",
  "f8g16/effffffbfffffffffbg11/bg59/bg23/bg17/bg11/bg17/bffbg11/bg89/bffffffffbffbg48/dff",
  "deeg12/effefeg30/cffcg17/dffeffeeg19/eg11/effeeg16/efeg16/dfffffffcffcdffffffbg24/cfbc",
  "g20/effefedfff9fffffffbfbffffffcffdfff9feg164/efeg21/eeffffeeg19/efffefffffffefeeg20/e",
  "ffeeeg11/effffffefeeg41/dg82/eg18/dffffffffefefffbg11/bfbfbg57/bfbf9g17/dfffbg19/bfbfb",
  "f9fffffffffdfdg38/efffffeffeffeffffffbg13/effffffffebg28/ebfbfffbg23/bfffffffffeg11/ef",
  "feg53/eg32/effefffffefffffeg52/eg17/eg29/efeg33/eg25/efffeg289/"]

/-- Packed bitset 66 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask66 : Nat := sunMask% [
  "g434/7g36/6fffffeg28/eeg22/b7ffffaeg10/7g31/bg11/eg17/bg21/ag13/6fffag31/3fffffffff7g2",
  "9/6g11/7g11/e7eg10/6cg11/efffeg11/77cfffffffffeg23/e6efffffcfff7fffffffdg19/af6fffffff",
  "ff3f3g11/eg11/eg17/2g12/effffffffbfbg15/dg17/7fbg29/7feg11/bg12/7ffffafffff77g26/7f7g3",
  "3/bf37ffffeefffffag17/bffffff7feg21/7ff7g22/eg24/6ffffeeg20/7ff6ffffffff7ffffffff7ffff",
  "ffff7g38/ddfffffdffffddg34/efbg23/bfffffbffffdeg10/dg12/bg20/effeffffffffeffffffffeg20",
  "/effefffffffffeg11/eg25/eg38/7feg21/effffff7f6ffe74fefff6fffef77ff6fffffffffeffffeg30/",
  "7ff777ffffff7f7g20/7g294/7fefffffffff7fff3g12/effffffffefff5ffffeffffffff3fffffffff7f7",
  "677ffffffdfbg15/dff7ff7fe776ffffffff3fffdg11/dfffbfffffff3f7fafffffff7f7g13/dfffffefff",
  "efeg15/efffffffff7fffcfffefafbg17/7g15/cfff7g19/9g11/bg10/eg12/5g17/5g22/ecffffeg29/e6",
  "g29/3fffffffbg13/bg12/7fffff7fffff7g10/7g17/7fffffbfffbfbg17/b7g16/3g44/7fffffffffdg17",
  "/df7fffff7ffbg48/7f7ffffffff3ff7g24/efffeg19/dff5e6fffffffff7f7cffcf6g11/6g18/cffcg17/",
  "5ffeff666g11/edg37/7ef6g15/7ffffffff4ffcg32/cffcg20/7ff6f6dffffbff7ff6dg11/5g170/ef6g2",
  "1/ee7g10/e7g12/6f7fefffffffefeeg24/e6ffffff7ffffefff7ffffffff7g13/7fffffffff7f7f7fffff",
  "ff7ffddffff7ffffff5fffff5fff7f7g16/7g26/7ff7g14/7f7ffffff5dfffffff7g11/bg11/3f3f77g16/",
  "d7g14/7f77g14/7fd7ffbfff9g17/dffdfffffff7g16/dg11/dg40/7feffffffeffeffffff3bfffffeffff",
  "ff7fff7ffff6bg28/6bbbfffbb6ffffafff7g13/bffffffffeg11/6ff6g15/7f7fff5dfffffdg12/7fffff",
  "fff77defffffffffdg25/effffdeff7ff6g24/6g11/ef7ff7ffffff7fffe7g38/77f7fff7efeg20/7g12/e",
  "g319/"]

/-- Packed bitset 67 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask67 : Nat := sunMask% [
  "g144/7f7g13/bg17/3fffffffdfffdfffffff7f7g11/7f5fffffbg49/dg11/5f7g180/eg20/5fb7g16/eeg",
  "22/bfffefaeg14/7fffff4ff6ffffffff7ff6g148/6g11/7g12/7g13/7g14/ecg10/7ffeffffffffeg20/7",
  "ffe6g13/6g20/7fffef2g11/2g21/dfeg15/7f6eg11/eg10/bdg14/dg19/bfff7fffff6g19/3g13/bfffff",
  "ff7ffff7ffff2fffff67fffffeg30/bg17/bfff7f7fbff7ffffeeffbffbg17/bffffff3f6fffffffff3f7f",
  "ffffffff7ff7fffffeg41/6ffbfeeg14/bfffff7g23/bff7ff7fffffff66g30/dg41/dg41/cg177/7g11/e",
  "eeeg15/effffef4ffffeefffffffff66g11/efeg44/7g12/eg10/6ef7g146/efffffffffbffefbffffff5f",
  "f7f7ffff06g18/5ff7g12/7fffffff9feg19/13ffffffbfffbag12/1ff6ff7fff77fff7777fefffffffff3",
  "fee3g25/dffffeffffff5f7fffffffff7f7e7g25/bfffff7fe676bfeffeff7fff3fffff1ff7ffffffff5f6",
  "6773f7fffffffff7f7g51/7ffffffff7bfbffdg14/dfffffffffbfffffffff7g15/7fffbf7f7dffff6g25/",
  "57fffe42g10/dg10/eg19/7g22/33ffffeeg11/efffffffffeffffff3fffffffffbg11/bg12/7g40/7ffff",
  "fffffdffdg16/bfff7g13/3fffffffffdffdffffffff5f75g16/3ff3fffffffff5f7g26/ag41/bff3fff7f",
  "3ffffffff3ff3g20/6ff7g24/dff5g14/effeffffffffeg47/eff66g19/eg14/66g16/e7g17/1g10/cg32/",
  "cffcg20/7ff67fdfff9fffffff3ffffffff7ff7fff3f7f777g162/6g22/e7g24/7g11/eg23/6fffe6g11/e",
  "7fffffefffff7fffffffeff7g12/7f7g12/dffffffff7ffff7g12/7g22/7g24/efffffffefffffffff7fff",
  "ff7ff5g10/efffbg11/3fbfb7g17/7g18/3g13/7fdfffffbf9g17/9fff9ffffff7g12/3fffbf9ffdffffff",
  "ffdffdg17/eg17/effffffffeffeg20/6fff7ffff6bg28/6bfbfffbfffffff7fffbg11/bf7ff77fffeg11/",
  "6f76g17/7g11/eg20/7ffeg34/7efffffefffff6g24/6g23/7ffffffffeg12/efffffff6f76ffffffff7ff",
  "ffffff6eg23/7g11/eg13/effeg10/7667g288/"]

/-- Packed bitset 68 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask68 : Nat := sunMask% [
  "f9f3f9f5f1fbf3f3f3f5f5f5fbf9f9f1f9f5f1f1f9f1fbf9f1fff1fffffffbf9fff5f5f5fff3f3f1f1f3f1",
  "f1f1fbf3f3f1f9f1fffffff1fff1fffffff5fffff5f1f1f3f3f3fff5fdf0fff8f4f340f2227afeeecfff73",
  "51f13b51f133fff1fb48f4a64ffffffffbabcff466fcff2240f02642f02af0fa2262f22a62fffffff12f44",
  "fffffff06252f6f2e2f322f2f4eef6f666fef4f564fe6676f46454fffffff57d55g13/5e544feecdffeedc",
  "ff46447f66646f46c46f464f4fc6f44f57d55fffffff46f4ffffffff464d6fdf555f76666f4ef44f6f2f8f",
  "4f149f6237afdfdddf33359fb3b7bf13ff9fffffff4e44cf9b9dffae9cffcefccf12648f0204ffab8f8fca",
  "248f33b7bfffffff52f4cfffffff0205af4f46ef3226af4e44cf131f9fff373f33b73fffffff37951f1395",
  "1f135f9f1fb7df1b559f9b9fffbb9dff575d5fdffdff1715ff131f9g19/13f51fffffff13153f5f153f333",
  "73f5f5f5f131fff4f3fff222fff465fff333fff139fff335fff1fafff0affff8a8fffaa9fff465ffffffff",
  "f020fff222fff822fff22afffffffff92g10/4f4fff4f0fff32afff5f5fff060f9f4f1f9f666fff4e4fdff",
  "fffff179f9f1f1f9f3fag15/ae9ffffecfdfffffff060fbf9f9f9f8effbf068f9fffffff06g10/060fbf4f",
  "0f9f76g10/222faf6f362f22272f7755ffb33d3fff953f333fbf3fa4afaa44afbffdffaf9cff6e446f3335",
  "3f33173f620f6fa2342f23af2fffffff66f46fffffff220f3f6f042f32662g15/343ff3373ff6656ff33df",
  "ff3b53ff33fbfffa4affa642ffaadfffabffff6766ff3242ffaacaff22f3ff2f42ffaacag20/6252fff242",
  "ff6666fff647ff75fffdfdccff6776f56d44fff5d5f57df5fffffff5ff4ef5e544fdeddffffddff56544f5",
  "6744g13/d67fff56d44fffffff56f45fffffffd6556f5f546f7777ff5e5f4g145/173fdfff144f36676f56",
  "446fbf9fdf179fdf171fdf5fe4ffbeeeef9e8dffbe9cffffffff16254f17157fffffff963f4f16844fffff",
  "ff16f46fffffff16056f7f064f3ef66f5ec44ffa2f8fff340ffa272fff646ffb351ffff55fff7fffffafaf",
  "faf60ffafdfffabcfffffffffa240ffaa42ffa2f0ffa240ffaa44g20/a273fff351ffa263fff644ffa2f8f",
  "ffbc8ffffffff6f66ff33f5ff3b51ff33fdfffff8ffa6c0ffaadfffbbffff6644ffaac8ff2f43ff22f0fff",
  "fffff2a42ffffffff3f51g15/2f1ff2263ffe666f262faf6f363f2e272f67e66f37373ffff77f37ffbfbfb",
  "fff2f762fffbfffbebeff66666fa626ff26262f266fffa6263f26a62fffffffa6f62fffffff262f2f6f362",
  "f7e666feeeeef9b9f9f5f1d1f333f3f575d5f331d5ff39d1f133f9g13/9b9fffbb9dff575d5f1b3d1fffff",
  "ff139f9ff77fff57fd5fffffff13fd1fffffff333f3fdf9d9ff33fffdfdddf160f8f5f1d1f37377f56444f",
  "37353ff7951fffffff1fb4cf1e4cff9e8dffbf9cfffffffff7355f160f2f964f0f96251f16840fffffff16",
  "g16/5f040f3626af5ec4cf030f8fff1c8f2b3fafcfcccf331d9f33ffbfffffffffac8f0b4c9fcb8dffeb9d",
  "ff474fcf232c8f130faff74fcf832c8f038feffffffff3fc8fffffff030daf4f0c8ff32eaf4f4cfff20fff",
  "6f362f63272f46f64f3f751f13951f131fff1ff59faa7f2f8a8dffaf9dffffffff02340fffffff620f0f8a",
  "acff13951fffffff02f40fffffff0205fffff60f72262fee667f8a4f8f4f549ff367af4654cf3f55bf9bdd",
  "9f337f9fffffffaacc8f8acdffaadcffffe6ef02648fffffff02ff8f82f68f33f5ffffffff02f48fffffff",
  "82f5af5f559fffffff4e44df5f1fdfff154f62276f46f54ffb9fdf57d55g13/4b454fcefdffee9dff46454",
  "fffffff4e056f420f4fc6f5cfcaadcfffffff53f55g13/5f155f72276f4f55ff8aff8f6f3f2f22276f4646",
  "cf33173f93971f1f1f9f1fa68f0a470f8fffffaa9effcf4e4f02668f0206ff0fff0f82260f33860fffffff",
  "02f60fffffff0287ff4f061f32a66f4e464fc6ffcfcff40fe6f76fe6f66ff7f55ff3fdff9fff9f9ff48fcb",
  "f40f8afdffaafeffc6f44fffffff82f42f87ff0f8af60fc6f44fffffff82f40fffffff93f5ffcff40fb2f6",
  "ag13/4ff4ff67f77f56f45ffffddf57f5ff77ffdf5ff4df6ef67fffffffeefcff46fc5f46f55f46f47ffff",
  "fffc6f45fc6f45fffffff46f45fffffff46f57ffff65f7ff77f4ef47g145/222fbf6f363f22273fef667f3",
  "337bf33f73f33bfbf3fa6bf2af63fffffffabbeffff667ff2267f22263ff22f3fa2663f63e6ffffffff62f",
  "63fffffff22f73f6f263f3a263f6f7e7f260f8fff9f8f62272fffdfdfffffff33953f331f9fffa4cf2a460",
  "faf8dffaa9cff66444f22240f22042f664fcfaaacff2a8g10/2ff0fffffffaf05af6f040f3226af6e44eff",
  "b0fffff160ffffffff74c4ffffffff3df1fffffffffa48ffb640ffb9dfffbfefffff44ff3240ff3f42ff33",
  "f1ff3262ff3a58g10/40ffffffff3553fffa42ff3ff2fff444f0fff8f4ff40f2ff7ff4ff54fffffff5ff55",
  "f9fff9g10/40f8ffdffaffcff4ff44f8ff40f0ff4ff4fff0f9ff40f0ff40g19/4ff5ff4ff40f3ff6ff4ff4",
  "4g144/"]

/-- Packed bitset 69 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask69 : Nat := sunMask% [
  "f1f1f9f5f1f1f3f3f3f5f5f5fbf9f9f1f9f1f1f1f9f1fbf9f1fff1fffffffbf9fff5f5f5fff3f3f1f1f3f1",
  "f1f1fbf3f3f1f9f1fffffff1fff1fffffff5fffff5f1f1f3f3f3fff5f5f0fff8f4f340f22272fceecfff33",
  "51f13b51f133fff1fa48f0a64ffffffffaabcff466f4ff2240f02242f022f0fa2262f22a62fffffff02f40",
  "fffffff02252f6f262f322f2f4e6f4f666fef4f544f66676f46444fffffff57d55g13/4e444fcecdffeedc",
  "ff46444f46644f46446f464f4fc6f44f57d55fffffff46f4ffffffff46456f5f555f76666f4ef44f0f0f8f",
  "4f148f2227afdfdddf33159f33b7bf13ff9fffffff4e44cf9b9dffaa9cffcefccf02248f0204ff8a8f8f82",
  "248f33b7bfffffff02f48fffffff0205af4f44cf3226af4e44cf131f9f7f373f33373fffffff33151f1395",
  "1f131f9f1fb59f1b551f9b9dffbb9dff57555fdffddf1315ff131f1g19/13f51fffffff13153f5f151f333",
  "73f5f5f5f131fff4f1fff222fff464fff333fff139fff131fff1fafff0affff8a8fffaa9fff464ffffffff",
  "f020fff222fff822fff22afffffffff02g10/4f4fff4f0fff322fff5f5fff060f9f4f1f9f666fff464fdff",
  "fffff179f9f171f9f1fag15/ae9ffffecfdfffffff060fbf9f9f9f8eff9f068f9fffffff06g10/060fbf4f",
  "0f9f76g10/222faf6f362f22272f77557f33153ff3953f331fbf3fa4af2a442faffdffaf9cff66446f3335",
  "3f33153f220f2fa2242f22af2fffffff66f46fffffff220f2f6f042f32262g15/342ff3373ff6646ff335f",
  "ff3b53ff33fbfffa4affa642ffaadfffabffff6666ff2242ffaacaff22f2ff2f42ffaacag20/2252fff242",
  "ff6666ffe646ff75fdfdfdccf76776f56544f77555f57df5fffffff5ff4cf5e544fdeddffffddff56544f5",
  "6744g13/d67fff56d44fffffff56f44fffffff56556f5f544f77777f5e5f4g145/171fdfff144f36276f56",
  "444fbf9fdf179f5f171fdf5fe4ffbeeeef9e8dffbe9cffffffff16244f17157fffffff962f4f16844fffff",
  "ff16f44fffffff16056f5f044f36f66f5e444ffa2f8fff340ffa272ffe644ffb351ffff55fff7fffffafaf",
  "faf40ffafdfffabcfffffffffa240ffa242ffa2f0ffa240ffaa40g20/a252fff351ffa262ffe644ff22f8f",
  "ffbc8ffffffff6f66ff33f1ff3b51ff33f9fffff8ffa640ffaadfffbbdfff6644ffaac8ff2f42ff22f0fff",
  "fffff2a40ffffffff3f51g15/2f0ff2262ffe644f262faf6f362f26272f66666f37373f77f77f37ffbfbfb",
  "fff2e662fbfbfffaebeff66666f2626ff26262f262fffa6262f26a62fffffff26f62fffffff262f2f6f262",
  "f76666feeeeef9b9f9f5f1d1f333f3f575d5f331d1ff39d1f131f9g13/9b9dffbb9dff575d5f133d1fffff",
  "ff131f1ff77fff57fd5fffffff13fd1fffffff333f3fdf9d9ff33fffdfdddf160f8f5f151f37373f56444f",
  "37151ff7951fffffff1fa48f1e44ff9e8dffbe9cfffffffff7351f160f2f160f0f96240f16840fffffff16",
  "g16/5f040f36262f5e444f030f8fff1c8f232fafcfcccf331d9f33bfbfffffffffac8f0b4c8f8b8dffab9c",
  "ff474fcf032c8f030faff74fcf832c8f038f8ffffffff3fc8fffffff030daf4f0c8ff32eaf4f4cfff20fff",
  "6f362f22272f46f44f3f151f13951f131fff1ff59f2a6f2f8a8dffaf9cffffffff02240fffffff020f0f8a",
  "acff13951fffffff02f40fffffff0205fffff40f32262f6e666f024f8f4f548ff267af4644cf3f559f9bdd",
  "9f135f9fffffff8acc8f8acdffaadcffff66ef02648fffffff02ff8f82f48f13d5ffffffff02f48fffffff",
  "02f5af5f559fffffff4e44cf5f1fdfff154f62276f46f54ffb9fdf57d55g13/4a454fcefdffea9dff46454",
  "fffffff42056f420f4fc6f54fca8dcfffffff53f55g13/5f155f72276f4e45ff02ff8f6f3f2f22272f4646",
  "4f33171f13971f1f1f9f1fa68f0a460f8fffffaa9eff4f464f02260f0206ff0fff0f82260f02860fffffff",
  "02f60fffffff0207ff4f060f32262f4e464fc6ffcfcff40fe6f76fe6f66ff7f55f93f5ff9fff9f9ff48f8a",
  "f40f8afdffaafeffc6f44fffffff82f42f82ff0f82f40fc6f44fffffff82f40fffffff93f5ffcff40fb2f6",
  "2g13/4ff4ff66f77f46f45ffffddf57f5ff57ffdf5ff4df6ef67fffffffeefcff46f45f46f45f46f47ffff",
  "fffc6f45f46f45fffffff46f45fffffff46f57ffff45f77f77f4ef45g145/222fbf6f363f22273f6f667f3",
  "3373f33b73f333fbf3fa6bf2af63fffffffaabeffff667ff2263f22263ff22f3fa2263f22a6ffffffff22f",
  "63fffffff22f73f6f263f32263f6e667f220f8fef9c8f22272fffdddfffffff33951f331f9fffa48f2a440",
  "faf8dffaa9cff66444f22240f22042f664f4faaacff228g10/2ff0fffffff2f052f6f040f32262f6e444ff",
  "30fffff140ffffffff7444ffffffff39f1fffffffffa48ffb440ffb8dfffbfcfff7f44ff3240ff3f42ff31",
  "f1ff3262ff3840g10/40ffffffff3153fff040ff3ff2fff444f0fff8f4ff40f2ff7ff4ff44fffffff5ff55",
  "f1fff9g10/40f8ffdffaffcff4ff44f0ff40f0ff4ff0fff0f8ff40f0ff40g19/4ff5ff4ff40f3ff6ff4ff4",
  "4g144/"]

/-- Packed bitset 70 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask70 : Nat := sunMask% [
  "g295/5f5f5g19/dfdfdg19/eeg10/6ecfff6fff6fcecg15/7fdf7fffffff6g15/efdfdfdffffffffeffcff",
  "fffff4fdfdfffffffdfdfdff3f79ff7f7fff7g17/bdfffffdg10/277af9346ffefcfcfffffff77f7ffffff",
  "ff7bg11/7e7efcfcefff6e7af4e46cg10/73g13/bff73f77f7ffb7ffbfbg12/bg11/7g40/3bff3g17/bf33",
  "f73f7fff7fffffff7f3fffffffff56dfff333fff5b9ffff7ffff9fag17/dfff56dg16/eefffffffff7feff",
  "fffffffbg13/efffffafff32g29/ecg10/7dg28/edffffeeg10/64fffffdg22/eg11/6g30/766ffffffff7",
  "d7fff77f7g15/eeeg15/defffecfeff777fff757fffecfeffffffff7ef6ffffffffefe6ffffffff6ef7fff",
  "ceeg21/3fbffffffffeefefffffffffbffff7ffffffafag26/33faffbafbffeg35/6afafffafaff6efeg15",
  "/dedffffffff7d75fffdffff7ff5g10/eeg15/dg10/7777g21/d66g20/7f76fffdeeff7ffffffffcg153/3",
  "f6fffffff77ee6fbfbfdf37ffdff7bfffffeeg15/eg10/76376g31/3fff6g15/aeffbefeef7fff4g22/eg3",
  "3/efffffeg11/efefffeeefffeeg11/eeg33/eeeffffeeg12/8ffffffffeffeff3ffdff3ff9ff3g17/bg11",
  "/7fffffeffeff2ffbffeg11/7ffeg29/9fffffbffeffefffffff6f363fffffff77f77ff7b73fffff7fffff",
  "ffffbg18/effffffffa7b6ffa72g15/67ef6fffffffaffeeffffffff7af2fefbeafffeeeg13/5f1fffffff",
  "ff7g12/39fffbbbg15/9bdfffffdfffdg17/dg11/57g10/bg12/3ffffdf9ffffbbfffffdg155/bf8g17/9g",
  "15/afafffffffdg11/cfefcfafbfbf9fafbfffefcfffffffcfefeg11/efffffffffafafcfbf9g19/7f36ff",
  "fffffff6f65f3f7f5fffffffb3bfffbfffdfffffff8abg39/7fff7fffffff2aff7g19/72a6fffe667fffff",
  "ff4ffe9fffffffffd6cf3f5fbf9bdf9fb3g16/eacffffefeffffffff6676efffffffceffcg32/2f7afffdf",
  "9fffffff4e66dfffffffff37fffffffff6f7fffffffff7d7g28/dffff6e7g10/97fffecg11/eg10/bg23/a",
  "fffffff7g21/7d7ffffffff9fbfbfffbg15/9g11/dfdfff7377bf9717g14/7fd77fffffffbfffbg13/dfbf",
  "bfffffffff577g10/6cfffffffe6f66ffff77ff3ffffbfffbg13/8afffffefeffdff7dfffffffeff67ffff",
  "fdfffffffc7g10/aafefffffffff3ffffcffe8fb2f6ag13/4ff6fffffffff6f65fffffff5ffffff7ffffdf",
  "fedg14/efeff46ffdf7ff7fff6f67g14/7f6ffffffffeefeg18/df7ff77g157/7fbf3g13/33bfbffffffff",
  "3bfbfffbg28/3ffffbfff3g13/77g10/7fff3g11/3fffbfbfffffff7fff7fffffffffbfbg19/bbbfbfffff",
  "ffffbeffffffffefbg10/efffffabeffaebfffeeg10/eg25/bfbfefbebfbfbebfeefeg10/168fffffffffd",
  "fdfffffffffdg11/beaffffffffbfffffffefffffffff376aff3f7bfffffdffffffff7e7eg20/7ffbfffae",
  "afffffffff46cfffffffcffe4fffffffdfff7g13/bg17/8g11/cfffcffffeafffffffcfffcg37/effeafff",
  "feg151/"]

/-- Packed bitset 71 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask71 : Nat := sunMask% [
  "g355/7fffff7g23/7g11/7g17/dg23/cg18/7g11/7g17/bg22/9fffffeg23/7bg16/effffffeg46/b7g17/",
  "bg11/7g41/bg23/7g28/57ffff7g12/7ffffdg23/56g17/eg10/7g11/bg23/72g77/eg95/7fffff7g47/7f",
  "ffff7g17/7g11/eg71/7g35/3fffffbfffffeg47/6g83/7g251/7g70/7g23/bg90/efffffeg47/eg35/7g1",
  "1/3g29/7g82/eg11/77fffff7g47/7ffffa7g16/77g10/ag17/eg23/dg29/bbg16/bg11/dg29/77g10/bg2",
  "4/bg226/bfffff9g17/dg29/dg36/7ffff7g11/b3g16/aag40/7g11/2ag58/7g11/bg18/bg17/7g89/7g47",
  "/eg17/eg23/bg23/ag64/bg17/7bg22/7g11/bg17/dg35/e7g34/aag22/eg17/e7g10/aag16/efffffb2g2",
  "9/7g17/7g28/7fffff7g24/7g214/7g12/7g35/3ffffbg17/77g10/7g102/efffffaffffbffffffeg10/eg",
  "102/bg17/3fffff7g17/7g52/cg11/dg17/bg17/bg11/eg17/eg41/eg160/"]

/-- Packed bitset 72 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask72 : Nat := sunMask% [
  "g297/5g59/cfffffff7fffcg49/dg11/dfffffffcfdg13/dg50/affafdfcfffefcfcg33/efefcfefffffef",
  "afce4fcg164/6g17/7ffffffeg22/6g17/eeg35/efffffeffff7g29/ecg10/7dg34/eeg11/cfffffdg22/e",
  "g11/6g31/eg35/eg21/eg17/eg43/eg22/3fbffffffffeefefffffffffbffff7ffffffffag26/7bfafffaf",
  "bffeg35/6ffffffaffff7efeg16/edg11/5g22/eeg29/7g22/eeg28/eeg11/cg153/3f7ffffffff7ee6fbf",
  "ffdff7fffff7bfffffeeg27/ebfeg31/bfffeg15/aefffffeefffff4g22/eg51/efeffffeefffeeg12/eg3",
  "5/effffeeg12/8ffffffffeffefffffdffbfffff7g17/bg11/7fffffeffefffffbffeg44/9fffffbffeg12",
  "/bg35/bg27/efbeffefag19/efffffffefffefffffffffafafffbeafffeg15/dfdg22/7dg21/dg29/dg12/",
  "7g23/7ffffdg13/dg157/8g17/9g17/efffffffdg13/efcfffbfbfffbfbfffefdg11/eg11/efffffffffaf",
  "efdfbf9g22/efffffffff6feffbg11/bbffffbg11/8ag52/aag29/efeg12/bg13/bfffbfffffffb7g17/bg",
  "17/7g47/3ffbg27/3g10/6g47/6eg11/9ffffecg22/bg23/bg48/bg15/9g13/dfffffffff9f9g45/dg13/5",
  "g12/eefffffffe6fe6ffffffff3ffffbg17/aag22/effe7g14/7g10/aafefffffffff3ffffefffefb3feeg",
  "13/cffefffffffff6ffdg14/7g29/6ffdg10/e7g14/7feffffffffeefeg24/7g159/bf3g13/bg12/3bfbff",
  "fbg28/3ffffbfff3g14/7g14/3g11/3fffbfbg11/7fffffffffbfbg20/bg12/beg10/bg16/bbfffafffffe",
  "g39/bfefbebfbfbfbfeg13/1e9fffffffffdfdfffffffffdg11/beaffffffffbg17/3ffafffffbfffffdff",
  "ffffff7ffeg20/7ffbffffeag19/effecg11/7g13/bg17/8g15/cffffeafffffffefffeg37/effebffffeg",
  "151/"]

/-- Packed bitset 73 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask73 : Nat := sunMask% [
  "g355/7fffffffff6fdg17/7g11/7g17/dfffdg19/cg24/7fffff7g17/bg17/2ffff93g16/77g28/cffffff",
  "7g20/bg19/77fffff7ffbg14/bg52/7fff3g17/bf77f77g25/56ffff7fffff5ffffff7ffffdg23/56g28/7",
  "g35/77g29/eg11/7g35/eg85/eeffffffff7f7ffffff7g17/eg20/effeff7f7fff7f7g15/7g11/efe6g11/",
  "7g29/bffffffffeffeg14/7g35/3ffaffbffbg41/bffffffff7ffeg16/edg11/7g11/5g10/eeg28/77g22/",
  "eeg22/77ffffeeg167/efffffff77feefffffdf37ffdff7fffffffeg26/76f76g31/7g20/effbffeeg28/e",
  "g53/efffeg19/eg35/eg18/8g11/efffffdffbff9ffbg17/bg23/bffbg17/eg29/9g19/eg11/77ff7ffff7",
  "g44/e7f6ffe7g16/67ffefffffffeg17/effeag19/dg11/7g12/3g22/9g11/dg29/57g28/dg171/9g17/dg",
  "17/bfffffffdg21/bfbfffbg13/dg27/bfdfff9g32/6ff5f7fff5fffffffbg17/8ag40/7g11/2aff7g37/d",
  "g14/7df7fffffdfffdff7g35/7f7g47/7ffffffdg32/6f7fffffffff7f7g33/6f7g39/bg23/bg29/7g10/9",
  "fffbg37/73g22/7g29/dfffbg22/eefffffffe6f76ffffffff3ffffbg17/aag13/7ffffffffeff67g13/e7",
  "g10/aag16/efffefb3f6eg13/effefffffffff6ff5fffffff7ffffff7fffffffeg20/66ffdf7ff7fffff67",
  "g14/7f6ffffffffeeg25/77g175/7g12/3ffbg32/3ffffbfff3g13/77g10/7fff3g11/bfffffbg44/bg35/",
  "efffffafeffag17/eg29/effeffbg20/ebg11/dg22/eaffffffffbg17/3f6aff7f7bg14/7f7g24/bffffea",
  "g19/cffecfffffffdfff7g31/9g11/cfffcfffffag49/effeaffffeg151/"]

/-- Packed bitset 74 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask74 : Nat := sunMask% [
  "g297/7g46/eg11/eeg11/eg69/cfdfffffffffdfdffffbg36/dg15/9fffffefcg22/bg16/efefffffeg33/",
  "bg12/7g29/7g41/bg23/7g173/ecg46/eeg11/cfffffdg142/eg66/3g10/eg24/ag28/3bfffffaffffeg36",
  "/bfffffbffff7eg305/3g11/efffbfbg10/7ffffffeg29/bg33/bg19/afffbg91/effffeeg47/eg34/bg11",
  "/7g17/bg11/7g84/bg35/bg29/bfffafag27/ag13/bfffefbfffffeg15/df9g45/dfffffffdfffdg30/7g1",
  "0/bg17/df9fffffbg197/afffffffffdg11/dfefffafbfff9fbfffffefffffffffcg29/cfbg34/6ffffbg1",
  "1/b3g16/8ag52/aag23/3g162/3g10/6g42/dffffeeg11/9ffffeeg22/bg54/dg33/dg23/9fdg27/bg17/d",
  "g35/e6g34/8ag10/dg11/eg17/c7g10/aag16/dffffff3g16/cg30/7g28/dg30/7g10/eeg202/bg12/3g35",
  "/3ffffbg18/7g54/bg35/bg11/bg10/efffffabfffafffffeeg40/efffffbfbg17/1g11/dg129/cg11/dg1",
  "7/bg17/9g29/eg41/eg160/"]

/-- Packed bitset 75 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask75 : Nat := sunMask% [
  "fbfbfdfffffffbfffbfffffffbfff9fffdfdfbf9f9fffffdfffffdfffffffbfbfffffdg11/9fffbfffbg19",
  "/bfffbg17/dfffffffffdfdf8fffcfeg11/eefdffffffffbfbfdf9bffffdfbccfcfeeffffffffbfbcfffee",
  "fcffeffeffffdffbbffffffbffffffefffffffffbfeefffffffffafefffffffbbbfffdeefeffeeffffffef",
  "ffeefeffeeg12/ddg14/effcfffeffffffcfffeeffffffeefffeceffeffcffffdg15/efeg17/ddg10/eefe",
  "fafdfffffffffbfafffffdfbbffffbbbfffdfff9fffffffcecfcfdfdfffef9ffffeffcfdeff8fff8fffabf",
  "feg33/afefefffeffbafafdfdfdg146/bg12/bffffeg11/bbfffffffffbfbffffeffffbaafffbfbffffeg1",
  "2/afffbag22/bag22/bbafffffffff9fffffefffffeeffffeeefffffffffbf9fff9f9fffffbg15/ef9ffff",
  "edg11/ag27/aeg11/eg22/aag19/dfffbffbffffdffbbffbffffcbfeafebfbffdfffffffffefcfffffdbff",
  "fffffeag14/bg20/bffbfefffffbbfebg16/effffbfbffeefefffffffffbfffffbfbfffffafffeeaffeeg1",
  "0/efeeffffeafffafeg17/ag20/effafffffffffeeffffefffffdffffffcffffffefffdddffffdffffdfdg",
  "10/cefffdfdg22/ccg23/eg10/eg17/defffffffffdfdg145/dfffdffffcfffeefffffceffffffdg13/dff",
  "ffffeeeffdfddfffffeffffffffdefddfffddg17/eg11/eg10/eg12/effdecedg21/ecfffbfdg27/afdfff",
  "ffcfffffffffefcffffecfffag13/eg21/eeg10/bafffffecg146/afafeffffffffeefffefefefbg11/bff",
  "fffbfbg11/bfffbfbg19/eg25/afffaffffffffeafafffffefffefffeeefffffdfdg27/dfdg19/dfdfffff",
  "dfffffdfdfffffdfffffffdfffdg37/dfffdfffffffdfdg156/effffbfafffdddffffd9g15/accffbdg11/",
  "9dffffcfcffffc8fff8fefffffdfffbdffffffeg20/bafeffffdcffbbfafffccfffafffffffeffefffffee",
  "ffffbg11/9bffff9ffdffffffffaafdg50/aafefffffffffag11/bfefffefeffaeeffffffeffffffffeffe",
  "efbfffbfffffffbfffbfffffffeaeeafaaeffffffeffffeeefffffafffffffaeffeg19/bafebffffffffaf",
  "fag13/eefeg11/dg11/dcg37/efddg16/ddffcfffcfffffdfffffeg25/dffddfffefffcfffff9bg10/bfbf",
  "ffffffdfbbffbfbbffdf9f9f9fffff9ffbdf9fdg13/dfdfffffbfff9fff9fff9g37/dfffdfffbfffdfdfdf",
  "ceffcfeffeffeeffefeefeeffffffffbffffbfffff9fffdfcffecf8afffffffeg17/eef9fffffffffdg13/",
  "aafeeffffffffbffffcfffefbbfeeg13/eg12/effdfffffdg13/dfffdfeeg10/effffffeffdfdeffdg17/d",
  "g13/eeg11/effffffffdg303/efefffffffefefeg27/efefefefffefeg11/efeg11/efefffeg23/eg21/ef",
  "efefefefffeffffffeg10/eefffffffffbg12/aefffbeefffbbffffffeg21/bg35/bg11/bffffffeeg289/"]

/-- Packed bitset 76 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask76 : Nat := sunMask% [
  "g341/dg14/eefffffffefffeffffeffdg20/eg20/dg11/efefeg19/dfbg23/dg18/effeffeffafffcfffab",
  "ffeg33/efffefffffffefafdfdfdg164/eg29/efffffeeg10/eg12/effffeg58/9g17/eeeg11/dfffbg30/",
  "eg41/eg11/eg23/eg19/dg11/dg11/efffffeg15/eg17/eg49/eg27/eefefffffffffbfffffbfbfffffaff",
  "fefeffeeg19/afffag40/eg12/efffffefffffdffffffcg12/dffffdffffdg12/eefffdg49/eg28/deg11/",
  "dg310/eg33/eg17/effffffeefffeg13/eg33/bffffffeeg146/eg17/efffeg19/bg65/afffeg11/afffff",
  "eg15/dg29/dg21/dfdg69/dg13/dg175/9g15/efeg21/efcfffffbfffafffffffdg11/eg21/afefffffcff",
  "fbfbffffffffafffffffefffffffffeffffbg11/bbffffbffdffffffffaag52/aag11/eg11/bfefffefeff",
  "afeffffffeg11/eefbfffbfffffffbg11/eaeeafeaeg19/afffffffafffeg32/affag14/efeg11/dg11/dc",
  "g57/ddffffffcfffffdfffffeg28/ddg13/9bg29/bffffffbg15/dg13/dg11/9fffdg41/dg11/dfdfffeff",
  "ffffffeffffffffeefeeffffffffbffffbg11/effeefaag25/effbg23/aag16/efffefbbfeeg13/eg12/ef",
  "fdg19/dfffdfeeg17/effdg23/dg13/eeg370/efffffeg29/eg53/efffffffeffffffeg11/eg22/befffbe",
  "efffbg29/bg35/bg18/eeg289/"]

/-- Packed bitset 77 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask77 : Nat := sunMask% [
  "g145/9g29/bfbg11/bfffdg32/dg10/bg16/bg22/bbbg177/bfffffbbg16/dfdg21/dfffffffdg52/bg328",
  "/bfdfffffdg29/dg39/bg35/bg27/bg25/bg21/bg23/bg23/bfffffffbbg24/bg17/bg47/bg65/dffffffd",
  "g17/dffffdg17/dg78/dg329/dg27/bg25/dg51/bfffffffdg146/bg23/bg17/bg81/bg21/dg29/dg21/dg",
  "13/dg57/dg11/dfdg215/dg11/dg431/ddg44/dffdffffffffdfffff9g11/bfbfffffffffbfffffbbfffff",
  "fdg11/dfffdg71/dg11/dfdg219/dg534/bg12/bg76/bg11/bg297/"]

/-- Packed bitset 78 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask78 : Nat := sunMask% [
  "fbfbfffffffffbg11/bg55/bg27/bg35/8fffffeg11/eefdffffffffbfffffdfffffffbdffcffeg15/eg13",
  "/dg10/bg16/bg22/bbbffffeg150/eg27/bfffffdg11/cfcfffdfdg10/efffffeffffffcg41/eg10/beg29",
  "7/bg11/eeffffeeeg11/dfffdg30/edg11/bg27/aeg34/ag27/bg16/effefffffbg21/bg23/bg20/bffbfe",
  "fffffbbfeg17/effffbffffeeg11/bg17/eeffffeg18/effffag53/eeffffefffffdffffffcg10/dddffff",
  "dffffdfdg10/effffdg49/eg10/eg17/deg11/dg309/edfffffdg27/bg17/effffffeg18/eg21/eeg10/ba",
  "fffffecg146/eg17/efffeg19/bg65/afffeffffffffeffafffffeffffffffeffffffdg29/dg21/dg13/dg",
  "57/dg11/dfdg167/dg47/eg11/cg52/bffffffcg48/dg63/bg11/bg11/bg10/eeeffffffeffffffffeffee",
  "g25/eeeeefefeg11/efefffffeg44/effeg14/efeg23/dcg71/dfffffeg28/dg14/9bg10/bfbfffffffdff",
  "fffbfbbffdfdfdfdg11/dfdg15/dg55/dfffdfffffffdfdfdg13/efffefeffeeg19/bfffffeffeefag53/a",
  "ffeg18/efbffeeg13/eg12/effdg25/eeg17/effdg23/dg13/eeg334/efffeg31/efffffeg15/eg41/eg23",
  "/efefffeg10/eg10/eeg22/befffffffffbbg64/bg18/eeg289/"]

/-- Packed bitset 79 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask79 : Nat := sunMask% [
  "g181/9bffffdfbdffdg32/dfffbffffffbg16/bg12/bg189/bfffffffbfffdg11/dg31/dfffbbg36/bg341",
  "/dfff9g31/dg39/bg68/dg23/dg17/dg100/bfffffbg41/bg65/dffffffdg17/dffffdg12/dffffdg78/dg",
  "10/dg348/dg17/dfffffdfffbg55/dg188/bg65/bfffbg11/bg21/dg29/dg21/dfdg69/dg13/dg174/dbg4",
  "6/dbg16/dg35/dg50/dbg17/bfdg51/bg187/dg70/ddffdg41/dffdffffffffdfffffdg35/bg13/dfffdg1",
  "3/dg11/dg45/dg11/dfdg39/bfffffbg11/bg131/dg29/dg547/bg10/bg65/bg309/"]

/-- Packed bitset 80 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask80 : Nat := sunMask% [
  "fbf7fff7f7fff3f7f3f7fff5fffffff3fffdg11/dg23/dfff7f3f3f7f3fffffffff7f7fffff5fffffff3ff",
  "f3g13/7f7fdf7fffffffffdg145/666fff6f7effee6f6f564f4g31/eg12/6cffff7ee6f46cc7ffffffffef",
  "ccff7fd5fffffff66g10/76ff6fdf5ddfffffffceffcf6fefff6fdfffffffffdg11/bfffff5g17/9bdg16/",
  "aefff5e4g10/b7g27/3fefffcf4fffffefff4e4g147/d7ffff7f7ffff66fff565fff7fffffdfdffff75fff",
  "dg11/decg10/6dfffffffffdecg10/66ffffeg11/7g10/7fefff5f4fff77ffff5f5fff06ffff7f7fff66ef",
  "ffcecfffffffff57dfff1g30/ecfffffffff075g10/efffff6g11/6g11/6ffffff7g15/2a6fff6f76fffff",
  "fff7755ffbffd7fffd5ff337fbfffeeafffffffbg12/eccef73773f3357bffffffff27feff7ff3fffffff6",
  "6f66fffffff32ef3f6f45efbbeeag15/76ffff7fbff66feffffffff7f7bff3ffbffffeafffffffffeg16/3",
  "66affaefbffffffff2f6effefeag20/6f7afff67fff7e6efff6effff5fffffdcffffffff5fd55ffffdffdf",
  "df5g10/eefffffffdfdg11/d4ef7f777g15/7fffffff4fffffff7ff67g10/76fff55ef7ff7ffffffcg145/",
  "177fffff5fff36676f76666fbfffdf97dfff175fffdfeeffffffff9ecg15/76676f1f5f7g25/3ff66fffff",
  "ff3fefef7fe7fffffeef5ecf4g10/efffefffffffcfffffdfffffdg21/ag17/afffffeeefffffffffeecff",
  "fefcg21/eeffffffdfffbeeffffecfffe6ffffffefffffffffef66fffff5ffff51fff7fdfffff8g20/ef4f",
  "ffeeeaffef43g14/ef42g10/73g15/6fdfffe63ffe667f6e6fff6f7fff6e67ff77f77ffff7bfffffff77g3",
  "4/e6f6ff66663ffffffff6667ff6f63fffffffe6ff6fffffff76ef2f7f77efffeefffeeeef9bdfffff5fff",
  "337fff7g12/3dg21/9bdg11/dfff7b7g16/77ffff7g10/77g10/33ffffdfdffff7ffffdfdfff16efff7fff",
  "fff7f77ffeeeef7ff53ff7f51fffffffdffcdfffffff9feg16/7f77f37efbffffffffee75ff7f60g25/5fe",
  "fcf37e6af5ef4ff9bffffff7fff3b7fefdfefcf7fff9f33ffbfffffffffefafffffffdbeg10/7efcf73ffa",
  "fff6fbg14/7ffeg19/bfefaf5f6fcff3ffbf7f6ffff25fff7f76ff63773f66f67f3fff1fffffff1f5fffbf",
  "fd9fffffffaadg34/afcfff7f51fffffff22ff3g26/e767fce4fff7ff6ffff67ff4676cf7ff7ffffffff77",
  "7fdg13/cecg15/6f66eg16/6cff7f7ffffffff66ffeffffffff6f7efdff7dffffffffef6dfffffffff55ff",
  "fa67fff6f5fffffffff7d5g45/ecdfffffffff6f7fffefdfffffffff3f7g16/55fff3f7ffff55ff9bffff7",
  "fffff337fffff77ffbfffbf9bdf9f1f5f9g13/9g13/dfdfff77bf17dg10/3775ff7f71g25/dfffdfffffff",
  "5f575feffffffffeffe6f76fe6f66ffffffff3ffffbg17/aag22/eff67ffffffffafeg14/a2f6ffffffffb",
  "7f7ffefffefb3f6eg13/6ffcff77ff7ff6fddffffddf5ffdff77ffdfdffcdg20/6fedf6fff7ff6feg11/quadGeo8R01NegX_c5",
  "ff6fcffffffffe6g11/eg10/7fff7ffeff7g145/337fff6f76ffafefbfefff7f3ff7bf33f73f73ffbfffeg",
  "24/6fff3f67f23e63ffffffff7667ff7g13/63fffffff33f73f6f67ff3be6bf7f7f7f667fffffffff66776",
  "g14/7ff7g11/efffffffeg12/6ffef7677ff6677g15/eg11/7ff6g13/6ff7ff77f7ef6e77efff4fffff76g",
  "10/4e5ffffffff7df1g10/c9ffffffffbdg12/4dff366bff7f53ffffffff3667ff7f5g11/63ffffffff3f7",
  "3fffeffff7ff7fff445g288/"]

/-- Packed bitset 81 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask81 : Nat := sunMask% [
  "g307/5fffcg31/eg21/6fcfff7g17/5fffffffeg15/efdg11/cfffcg56/bg17/effffdg47/eg11/6eg166/",
  "76ffff7fffffdffffff7g29/6g29/eg28/7fffff77ffff7g24/eg11/7g35/eg29/eg55/eg11/5fffffd7ff",
  "ffdg12/ag20/effeffffffff7f7bg26/efeeg11/3g11/bg26/effeg10/7fff7ffffffffag29/affaffbg40",
  "/7affffffff7ffeg16/cffffffff5ff7fffffdffdfff7g10/eeg29/7g23/cg22/76fffffff7ff7ffffffcg",
  "163/77feefffffdfb7fffff7fffffffeg26/7eff6g31/bg17/7ffffffffeef7fff4g22/eg51/efffffefeg",
  "15/eg37/eg29/76fffff5ffff51g34/5g11/5bg16/52g11/bg22/73g25/77ff7ffff7g44/eefeffe6g17/e",
  "g10/eeffeg13/7g35/7g12/3g22/bbg16/7g60/7g34/7ff57ffff55g19/dg21/7ff7g19/75g25/5fffff77",
  "f7ff5ff5g24/dfffffdfbg15/bfffffffdg15/dfffffbfffffbg41/bfdg35/76ff7f7fff5g13/bfffdffff",
  "fffaag44/5fffffffaag29/eff7g10/effffffff47f6cf7g12/7g16/eeg16/7g50/7eg14/ef6dg20/6f7ff",
  "fffffff7f7g63/eg35/bfffffff7g23/7ffffffff9bffbg19/9g44/73g25/dg14/7g11/effffffffe6f76f",
  "fffffff3g22/aag22/eff67g25/aag22/b3f6eg16/cfffffffff6ffdffffdff5ffffff7fffffffeg21/6ff",
  "df7ffffffffeg15/efcffffffffeeg22/7fff7ffeg172/7g12/7g40/efff3g29/bg25/7fff7g32/7ff7g11",
  "/eg20/7ffefffffffeff7g44/6fffff7ff7ef7ff7g11/eg11/edg22/eg24/dffffefff7f5g17/5g41/4dg2",
  "88/"]

/-- Packed bitset 82 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask82 : Nat := sunMask% [
  "fbg11/bg21/dg11/dg29/bg31/bfffbg29/dg289/efeg27/bfffffdg17/dfdg16/effffffcg41/efffefcf",
  "ffffefffffdg160/eeg40/eeg10/eg12/eg16/eg30/eg15/aeg10/eeffffeecg11/dfffdg30/ecg11/dg16",
  "/eg11/eg79/eag29/bg23/bg23/bfefffffbbfeag153/dffffffdg10/ddfffffdffffdfdg10/eefffffffd",
  "fdg43/eg10/eg16/ddg12/dg145/dfffffffdffffeefffffeeg20/dg13/dg16/effffffdg30/eg10/effff",
  "feffffffeffdecfdg28/dg27/bg17/effffffeg18/eg21/eeg10/befffffecfffeg17/effefffffdffffdd",
  "g11/8g20/efdfffeffag20/effag11/bg26/effffefefffffffffeeeg93/efffeffffffffeefafffffffff",
  "effffeefffffdfffffdg23/dg35/dg59/dg11/dffffeeg42/eg54/eg35/effeg24/efffffffffbg23/dg13",
  "/eg11/eg45/dg13/effffag10/efffffeefeffbfff9fffffffdfdfffbfff9fffffffaadg36/dffffffbfff",
  "ffffaaffbg26/efeffeeeffffffeffffffffeefeeg31/eeeg15/efffeg32/effeffffffffeffeg14/efeg1",
  "0/ddg11/dg106/ddg11/dff9g11/bg15/bfbfffdfdfdfdg13/9g13/dfdg55/dg11/dfdfdfeg11/eeffefee",
  "ffeffffffffbg22/aag52/eefeg20/bbfeeg26/effdfffffdg13/dfffdg20/effdfeg21/dffeg10/eeg11/",
  "eg167/bg10/efeg29/eg88/bg22/efffeg29/efffffffeg15/eg41/eg23/eg16/eg10/eeg23/eg29/eg52/",
  "eg11/eeg289/"]

/-- Packed bitset 83 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask83 : Nat := sunMask% [
  "fbg11/3f7g55/dfff7f3f7f7g19/5fffffffbfffbg13/7f7g13/dg289/6fffffffdg21/bfffff7g18/bdg1",
  "6/effff7e6g39/bfefffef4g11/4g147/d7g11/66fff7fffff7fffffdg23/deeg10/6g29/eg28/5f6fff77",
  "ffff5f7fff26g10/76ffffeecg11/dfff7g30/eefffffffff37dg16/eg92/ag29/bg59/bg16/6ffff7ffff",
  "6eg12/7g22/eg17/7efffaeg42/7ffff6ffff7ffffff7g11/ddffffffff7fd7fffffdffdfff7g10/eeffff",
  "fffdg45/4g10/eg11/76fff5fff7ff7ffffffdg145/17ffffff7fff36677f76e67fffffffdfffff5fffffd",
  "feeg26/7e7f7f3f7g27/bffeg14/7fefffffffff5eef5g146/efffffffeg11/eefffff5ffff55g34/7ffff",
  "fffffeg17/ef42g11/bg15/6ffffff73ffffffffeffffff7ffffe67g57/efefff66g16/eg11/effeffffff",
  "fffef2fff7g10/eeeefbbffffff5fff337fff7g13/dg21/bbg18/7g53/dffff7ffffffdfff16g11/7f77ff",
  "fffff7ff77ffff51fffffffdffcdfffffff9feg19/7f37g19/60g27/efff37f7ffdefdg10/7fff7b7fffff",
  "ffdf7fffdfbg23/dbg11/7ffdf7g53/5f7fffffffff7f7ffff7g10/777f7f76ff7f7fff5fffffff5fffffb",
  "fff9fffffffaag44/1ffffffffag29/eff7feffffffffeffffe7ff6ff6ef7g11/7g17/eg17/7g50/7eg16/",
  "6g10/55ffff67fff7f5g10/d5g46/cg52/3f7ffff55ff9bg10/bbfffffff7ffffffff9fff9f5fffdg13/9g",
  "15/dfff7fbf5g20/7g26/dg11/5fd7dfeg12/6ff6fe6ff6g55/eg29/eeg22/b3g22/77ff7ff6ffdfffffdf",
  "ffffff7fffdfdfffdg20/6ffdf6fff7g20/eg10/eeg29/eg148/73g12/efffeg17/7fffffffeg24/7fffff",
  "fff7g41/7ff7fffffffffbffff7f7fffeeg11/6776g17/7g11/eg20/6ffef7fffff667g16/eg14/eg13/6f",
  "ffff7g20/6g11/e7g22/eg28/7eg23/7g11/eg16/eg11/667g288/"]

/-- Packed bitset 84 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask84 : Nat := sunMask% [
  "g297/7g13/5g45/cfffffff6fffcg19/dg29/dg11/efffffff7fdg21/bg23/dfdg16/effffff4g41/efffc",
  "f6fffffefff5f5g153/7g11/76ffff7g12/7g17/eeg10/6g24/eg33/7fefff77g18/7g10/ecg10/7dg34/e",
  "eg40/eg11/6ffffff7g36/dfffffdfffffdffffffbffffebg20/efdg30/bg20/bffbffffffffbffbg15/7g",
  "10/6efeg17/bfffffafffffffffeg16/77fafffeg13/eg26/6ffafff6ffff7efefff7g12/cg10/d75ffffd",
  "g17/eeg27/7f7g23/cg22/77fff7feffff7ffffffdg153/5fffffffff77e67fbfffdfb7ffffbg17/bfdg15",
  "/76777fff5g27/3ffeg10/efff7feffffffeff7fff5g22/eg33/eg17/effffffeeg17/eg34/efffffeeg21",
  "/eff6fffff5g38/efffffeffag35/3g17/dfffff3ffeg10/7f7fffffffff77f77ffff7g44/effeffff6g11",
  "/e77ff7f6ffffffffefff6ffffffff7ef2fff7fefffeg17/5g22/7dg21/dfdg11/dfffff7g17/7ffff7g23",
  "/7ffffdffffff7ffffffdg155/7g19/9f7g15/afffffffdg13/efcf7fffafffeg19/eg21/efef5f7fcffff",
  "fbf7f7g11/76ffffffff76f6ff3g11/bfffffbffdffffffffaag41/7g10/2ag29/e76ffffffff7ffeg11/6",
  "ef7g12/7g16/eeeg15/6f7feg16/7eg26/ef7eg14/ef6g10/57fffffffff7f7g58/dg12/7g15/bf7g21/bf",
  "ffffff7g23/7ffffffbfbbffffffffbg13/9g13/dfffff77bg15/777ffff7bg25/dg11/5f577g10/efffff",
  "fffe6f66ffffffff3ffffbg17/aag25/6g26/aaf6fffffffff7f7ffefffefb3f6eg13/6ffcfffffffff6fd",
  "dffffdfffffffff7ffffdffddg20/6ffdf7fff7ffffeg11/d5ff7feffffffffeeg184/7f7g15/7fffff77f",
  "ffff3ffbg32/7g18/7f7ff7g14/3g11/3fff7fff7bffbf7f7f7g32/7g14/efffffffeg12/7ffeff777g50/",
  "6fffff7ff7efef77g10/76g11/eg23/ebffffffffbg17/77ebffff7g15/7f7g12/bffffffff3ffbfffeg11",
  "/66g289/"]

/-- Packed bitset 85 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask85 : Nat := sunMask% [
  "g151/cffcg11/dfffffdfffffdffbfbfff9fbcffceeeg14/deeffffebefffffdffaeefffffag16/eg12/af",
  "ffefeeffffafffceeg58/eeg10/eeg16/eg23/eg40/cg13/ddffbbbdffffbg15/dffdg10/ddfffefffffaf",
  "fffff8dffabcfffff2g16/bg12/efffcf6ffffb2fffce4dg26/b7g11/7ffffbg24/7g17/bg22/b3g197/ec",
  "g10/7dg11/eg17/dffffecg11/cfffffdg22/eg11/6ffffff7g24/eg17/dfffffdg11/efffefeg15/eg17/",
  "eg43/eg33/6fffff33fffffbffff73g11/effffeeg16/7bfffffaffff6eg34/6afffff6ffff76fffff6g12",
  "/cg11/effffddffffdg12/effffddg23/eg23/eg28/7cg10/dg156/efffffffff7eeffff9ffff7fffff7bf",
  "ffffecffffeeffffbffffffcfffffffffebfffff9dg10/3ffff7feg21/eafffffeefffffefffefcg23/eg5",
  "1/afeffffeefffaeg12/eg21/eeg10/bffffffeeg21/7fffff3fffffbfffff7g17/bg11/7fffffbg11/bg2",
  "3/3g23/3g28/efeeffffbg15/bfbffffffeffffbg17/beffffag11/effffffeffffffffag13/afffeffeff",
  "ffefffffeeffffffffdffdg16/5ffff7fdfff7g16/dfffffffddffd7g17/7ffffff7ffff7g11/7g11/7fff",
  "fdffdffff7fffffddg155/cg16/bdg16/acffefecffffffffeffdffffefffafbeffffbg30/eg10/afffeff",
  "cffffaffffffdg11/efffffffff6feffbg11/bbfffffffdffffffff8ag52/a2fefffffffff6fffffffefff",
  "3fefffefeg164/e6g28/dfdg11/dffff6eg11/dfffcecg39/df7fffffffffcg24/7dffffbbg11/bg11/dff",
  "fdg11/dfdg11/9g11/3g15/b3g16/dg11/df5g12/effffffffe6fefffffffff3g16/cffeff8ag25/eff97g",
  "11/7g10/a2g11/3ffffcffffff3feg14/cffcg11/cfffffdfffffffff7ffffdfffffeefeg11/effd6fffff",
  "6fffffffcg11/dfff7g10/e6feg356/bfbfffffbfffeffeffffbfffeffeg10/bfffffffffeg41/effeffbf",
  "beg17/eg10/dg23/beffffecg11/eg10/bffffffdg47/cg20/effeg11/dg14/bg14/cff8ffffffffdffdg1",
  "7/eg41/cffcfffffeg151/"]

/-- Packed bitset 86 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask86 : Nat := sunMask% [
  "g344/eg94/cg13/dfffbbbg57/efcfffffag16/bg12/efffef6fffffeffffe6g27/bg12/7g29/7g40/b3g1",
  "97/ecg59/cfffffdg22/eg11/6g31/eg35/eg39/eg43/eg70/eg16/7bfffffaffffeeg35/afffff7ffff7e",
  "g18/eg11/eg23/eg53/eg28/7eg167/eg10/eeffff9g10/7bfffffeeg17/efffffffffebg22/7feg21/eef",
  "ffffeefffffeg29/eg51/efefffffffffeeg12/eg40/eeg27/bg11/7g17/bg11/7g41/7g232/dfffffffdf",
  "ffd7g24/7ffff7g11/7g11/7ffffdg13/dg191/ag27/afbfffffbg41/afffefffffffbg18/efffffffffef",
  "effbg11/bbg16/8ag52/aag19/efffbfefffefeg164/eeg42/dg17/dfffcecg39/df7fffffffffdg25/dg3",
  "3/dg11/dfdg11/dg27/bg17/dg13/5g12/effffffffeefeg32/8ag25/eg15/7g10/a2g11/3ffffdffffff3",
  "feg14/cffeg11/eg15/7ffffdg20/effd7g13/eg15/7g10/e6feg364/bg11/bg17/bfffffffffeg41/effe",
  "ffbfbg18/eg10/dg42/eg65/eg20/effeg26/bg17/cg29/eg41/effefffffeg151/"]

/-- Packed bitset 87 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask87 : Nat := sunMask% [
  "g151/dffdg17/dfffffdffbfffff9fbdffdg32/dg10/bg29/bg15/dg155/dg17/bbffffffbg15/dg31/dff",
  "fbbg23/bg354/dg29/dg114/dg135/bffffffbg47/bg72/dg17/dg101/dg214/bg23/9dg40/bg106/bg244",
  "/bg65/bg89/dfffffffdg63/dg13/dg191/bg18/dg16/bg41/bffffffdg38/bg11/bbg16/bbg52/bbg240/",
  "dg17/dfffdg41/dg11/dg30/bg24/dfffdg13/dg11/dg45/dg11/dfdg34/bg16/dfffffbbg28/9g23/bbg1",
  "1/bffffdg637/bg386/"]

/-- Packed bitset 88 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask88 : Nat := sunMask% [
  "g398/eg40/cg17/bbg47/effffffcfffeg24/bg12/efffcf6fffffefffce4g310/ecg10/7dg29/dg17/cg2",
  "8/eg11/6g31/eg23/dg11/eg39/eg43/eg33/6g12/bffff7bg17/eg16/7ffffffaffffeg35/6ffffff6fff",
  "f7eg18/cg17/dg17/eg53/eg28/7cg167/efffffffff7eefffffffff7ffffffbffffffdg10/bffffffcfff",
  "ffffffeffffff9dg15/7feg21/eefffffeefffffeg29/eg51/efeffffeefffeg13/eg40/eeg21/7fffffbf",
  "ffffbfffff7g17/bg11/7g41/3g52/eg23/bg65/ag66/7g22/dfffffffdg29/7ffff7g11/7g11/7ffffdg1",
  "3/dg191/ag35/bg41/ag11/bg18/efffffffff6feffbg11/bbg16/aag52/a2g19/efff3fefffefeg164/e7",
  "g42/dg17/dfffcg41/df7fffffffffcg30/bg28/dg13/dg11/dg11/7g33/dg11/df5g12/effffffffe6fef",
  "ffffffff3g22/8ag25/eg26/a2g11/3ffffcffffff3feg14/cffcg11/dfffffdfffffffff7ffffdg20/eff",
  "f7g13/eg11/dfff7g10/e6feg404/eg50/eg17/eg10/dg23/beg17/eg17/dg47/eg301/"]

/-- Packed bitset 89 in the quad geo8r01neg x certificate. -/
noncomputable def certificateQuadGeo8R01NegXMask89 : Nat := sunMask% [
  "g154/dg17/dg10/bg11/eeg29/dg27/eg12/ag16/eeg58/eeg52/eg40/cg17/bbg22/dg31/8fffabeg22/b",
  "g12/efffeg12/e6g310/eeg59/cg28/eg11/6g67/efffefeg33/eg43/eg52/7g17/eg16/7ffffffafffffe",
  "g35/ag30/cg17/dg17/efffffdg47/eg29/cg167/eg10/eg17/bg11/eeffffbffffffcg16/ddg10/3fffff",
  "feg22/effffffeg11/dg75/efefffffffffaeg53/eeg27/bg11/7g17/bg11/7g17/bg23/7g232/dfffffff",
  "dffff7g24/7ffff7g11/7g11/7ffffdg13/dg156/eg34/affffffeg23/effffbg30/eg10/ag30/efffffff",
  "ffeffffbg11/bbg16/aag52/aafefffffffffefffffffefffffffffefeg164/eg29/dfdg11/dg17/dfffcf",
  "eg39/dg11/dg30/bg24/dfffdg13/dg11/dg27/bg17/dg13/5g12/effffffffeeg28/cffeffaag25/eg26/",
  "a2g11/3ffffdg23/effeg27/7g10/eefeg11/eg17/eg15/7g10/e6feg356/bg26/eg20/eg68/eg34/bg18/",
  "eg17/dg47/cg20/effeg26/bg14/effcg29/eg41/cffcg157/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo8



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo8R01NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo8R01NegXMask1
private noncomputable def m1c450 : Nat := certificateQuadGeo8R01NegXMask2
private noncomputable def m2 : Nat := certificateQuadGeo8R01NegXMask3
private noncomputable def m3 : Nat := certificateQuadGeo8R01NegXMask4
private noncomputable def m4 : Nat := certificateQuadGeo8R01NegXMask5
private noncomputable def m5 : Nat := certificateQuadGeo8R01NegXMask6
private noncomputable def m6 : Nat := certificateQuadGeo8R01NegXMask7
private noncomputable def m7 : Nat := certificateQuadGeo8R01NegXMask8
private noncomputable def m8 : Nat := certificateQuadGeo8R01NegXMask9
private noncomputable def m9 : Nat := certificateQuadGeo8R01NegXMask10
private noncomputable def m10 : Nat := certificateQuadGeo8R01NegXMask11
private noncomputable def m11 : Nat := certificateQuadGeo8R01NegXMask12
private noncomputable def m12 : Nat := certificateQuadGeo8R01NegXMask13
private noncomputable def m13 : Nat := certificateQuadGeo8R01NegXMask14
private noncomputable def m14 : Nat := certificateQuadGeo8R01NegXMask15
private noncomputable def m15 : Nat := certificateQuadGeo8R01NegXMask16
private noncomputable def m16 : Nat := certificateQuadGeo8R01NegXMask17
private noncomputable def m17 : Nat := certificateQuadGeo8R01NegXMask18
private noncomputable def m18 : Nat := certificateQuadGeo8R01NegXMask19
private noncomputable def m19 : Nat := certificateQuadGeo8R01NegXMask20
private noncomputable def m20 : Nat := certificateQuadGeo8R01NegXMask21
private noncomputable def m21 : Nat := certificateQuadGeo8R01NegXMask22
private noncomputable def m22 : Nat := certificateQuadGeo8R01NegXMask23
private noncomputable def m22c0 : Nat := certificateQuadGeo8R01NegXMask24
private noncomputable def m22c450 : Nat := certificateQuadGeo8R01NegXMask25
private noncomputable def m23 : Nat := certificateQuadGeo8R01NegXMask26
private noncomputable def m24 : Nat := certificateQuadGeo8R01NegXMask27
private noncomputable def m25 : Nat := certificateQuadGeo8R01NegXMask28
private noncomputable def m26 : Nat := certificateQuadGeo8R01NegXMask29
private noncomputable def m27 : Nat := certificateQuadGeo8R01NegXMask30
private noncomputable def m28 : Nat := certificateQuadGeo8R01NegXMask31
private noncomputable def m29 : Nat := certificateQuadGeo8R01NegXMask32
private noncomputable def m30 : Nat := certificateQuadGeo8R01NegXMask33
private noncomputable def m31 : Nat := certificateQuadGeo8R01NegXMask34
private noncomputable def m32 : Nat := certificateQuadGeo8R01NegXMask35
private noncomputable def m33 : Nat := certificateQuadGeo8R01NegXMask36
private noncomputable def m34 : Nat := certificateQuadGeo8R01NegXMask37
private noncomputable def m35 : Nat := certificateQuadGeo8R01NegXMask38
private noncomputable def m36 : Nat := certificateQuadGeo8R01NegXMask39
private noncomputable def m37 : Nat := certificateQuadGeo8R01NegXMask40
private noncomputable def m38 : Nat := certificateQuadGeo8R01NegXMask41
private noncomputable def m39 : Nat := certificateQuadGeo8R01NegXMask42
private noncomputable def m40 : Nat := certificateQuadGeo8R01NegXMask43
private noncomputable def m41 : Nat := certificateQuadGeo8R01NegXMask44
private noncomputable def m42 : Nat := certificateQuadGeo8R01NegXMask45
private noncomputable def m43 : Nat := certificateQuadGeo8R01NegXMask46
private noncomputable def m43c0 : Nat := certificateQuadGeo8R01NegXMask47
private noncomputable def m44 : Nat := certificateQuadGeo8R01NegXMask48
private noncomputable def m45 : Nat := certificateQuadGeo8R01NegXMask49
private noncomputable def m46 : Nat := certificateQuadGeo8R01NegXMask50
private noncomputable def m47 : Nat := certificateQuadGeo8R01NegXMask51
private noncomputable def m48 : Nat := certificateQuadGeo8R01NegXMask52
private noncomputable def m49 : Nat := certificateQuadGeo8R01NegXMask53
private noncomputable def m50 : Nat := certificateQuadGeo8R01NegXMask54
private noncomputable def m51 : Nat := certificateQuadGeo8R01NegXMask55
private noncomputable def m52 : Nat := certificateQuadGeo8R01NegXMask56
private noncomputable def m53 : Nat := certificateQuadGeo8R01NegXMask57
private noncomputable def m54 : Nat := certificateQuadGeo8R01NegXMask58
private noncomputable def m55 : Nat := certificateQuadGeo8R01NegXMask59
private noncomputable def m56 : Nat := certificateQuadGeo8R01NegXMask60
private noncomputable def m57 : Nat := certificateQuadGeo8R01NegXMask61
private noncomputable def m58 : Nat := certificateQuadGeo8R01NegXMask62
private noncomputable def m59 : Nat := certificateQuadGeo8R01NegXMask63
private noncomputable def m60 : Nat := certificateQuadGeo8R01NegXMask64
private noncomputable def m61 : Nat := certificateQuadGeo8R01NegXMask65
private noncomputable def m62 : Nat := certificateQuadGeo8R01NegXMask66
private noncomputable def m63 : Nat := certificateQuadGeo8R01NegXMask67
private noncomputable def m64 : Nat := certificateQuadGeo8R01NegXMask68
private noncomputable def m64c0 : Nat := certificateQuadGeo8R01NegXMask69
private noncomputable def m65 : Nat := certificateQuadGeo8R01NegXMask70
private noncomputable def m66 : Nat := certificateQuadGeo8R01NegXMask71
private noncomputable def m67 : Nat := certificateQuadGeo8R01NegXMask72
private noncomputable def m68 : Nat := certificateQuadGeo8R01NegXMask73
private noncomputable def m69 : Nat := certificateQuadGeo8R01NegXMask74
private noncomputable def m70 : Nat := certificateQuadGeo8R01NegXMask75
private noncomputable def m71 : Nat := certificateQuadGeo8R01NegXMask76
private noncomputable def m72 : Nat := certificateQuadGeo8R01NegXMask77
private noncomputable def m73 : Nat := certificateQuadGeo8R01NegXMask78
private noncomputable def m74 : Nat := certificateQuadGeo8R01NegXMask79
private noncomputable def m75 : Nat := certificateQuadGeo8R01NegXMask80
private noncomputable def m76 : Nat := certificateQuadGeo8R01NegXMask81
private noncomputable def m77 : Nat := certificateQuadGeo8R01NegXMask82
private noncomputable def m78 : Nat := certificateQuadGeo8R01NegXMask83
private noncomputable def m79 : Nat := certificateQuadGeo8R01NegXMask84
private noncomputable def m80 : Nat := certificateQuadGeo8R01NegXMask85
private noncomputable def m81 : Nat := certificateQuadGeo8R01NegXMask86
private noncomputable def m82 : Nat := certificateQuadGeo8R01NegXMask87
private noncomputable def m83 : Nat := certificateQuadGeo8R01NegXMask88
private noncomputable def m84 : Nat := certificateQuadGeo8R01NegXMask89

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [48124, 69634, 34320, 108718, 93938, 43536, 34500, 260650, 217458, 34487, 109173, 266320,
    293730, 104176, 124477, 94047, 26773, 63159, 293749, 125495, 69732, 10165, 27254, 293767,
    94114, 208, 26898, 42544, 243497, 44551, 285997, 129743, 66320, 558, 293784, 112122, 128532,
    69958, 293792, 186665, 10926, 293819, 293831, 136245, 293847, 163046, 52632, 52681, 70160,
    128512, 10686, 293858, 139865, 37771, 125196, 115507, 260150, 68356, 64049, 79262, 269894,
    195359, 1455, 11709, 35261, 269908, 100910, 272039, 199740, 28597, 35994, 150872, 35054,
    72770, 11146, 40540, 158389, 293886, 28407, 124524, 293888, 28264, 220359, 104549, 293917,
    1807, 293931, 148693, 104500, 129862, 293942, 70852, 228059, 68329, 70353, 189277, 188156,
    70371, 53731, 43826, 101057, 12019, 80308, 293960, 27830, 125658, 37888, 45394, 35400, 128629,
    39560, 28727, 293982, 293984, 294005, 39517, 66991, 104615, 64770, 95316, 28502, 11684, 64792,
    193466, 140326, 79652, 80454, 52896, 115758, 294021, 112327, 128748, 294047, 80237, 64817,
    29407, 14723, 97377, 294061, 12339, 65030, 294079, 254507, 147618, 125808, 294094, 228219,
    14233, 72080, 294096, 139426, 239837, 73145, 13380, 1847, 189625, 188281, 62124, 96205,
    294124, 180522, 147304, 294138, 294158, 189665, 294174, 236744, 2475, 54219, 127717, 229421,
    180465, 284806, 101736, 294189, 2689, 294201, 294210, 294226, 104866, 71804, 104883, 294251,
    294256, 187424, 104911, 208900, 95834, 287807, 240995, 209526, 13215, 206537, 142267, 13373,
    140292, 147250, 294276, 130095, 12650, 292418, 208856, 12688, 116144, 211638, 205741, 271491,
    259709, 158985, 12808, 229306, 169181, 151450, 294289, 2750, 35555, 82904, 197405, 294305,
    55635, 63372, 196536, 195866, 270753, 116735, 54171, 72017, 54571, 50153, 130051, 226616,
    116832, 72287, 218260, 187781, 102034, 294326, 170807, 31232, 83301, 137218, 190375, 73408,
    55780, 294342, 4226, 123770, 56381, 110299, 132384, 83964, 211183, 294366, 294369, 294384,
    294402, 208981, 237026, 30816, 294416, 52975, 29576, 97518, 71726, 43975, 294437, 107340,
    294460, 294474, 81373, 294482, 196434, 243802, 164216, 143165, 294509, 294516, 189355, 236763,
    15034, 116862, 218281, 294541, 129189, 280110, 115069, 294557, 261602, 294575, 222900, 167453,
    180938, 160991, 226639, 222927, 140711, 241340, 127885, 131872, 226939, 84675, 169273, 127478,
    117689, 83532, 294579, 40959, 294600, 144006, 252891, 125921, 16943, 30129, 294617, 175967,
    211021, 105651, 244103, 85699, 198377, 46497, 294629, 105121, 55259, 4851, 188557, 55979,
    17215, 47011, 131149, 131177, 261732, 46591, 98217, 294644, 144367, 262387, 294660, 51133,
    181726, 294680, 137551, 84018, 294702, 294710, 294723, 117277, 63473, 18144, 104732, 109976,
    85498, 29242, 118163, 44336, 294737, 40525, 5162, 226721, 168967, 233851, 294758, 14345,
    128891, 284833, 159239, 115044, 261969, 50717, 239863, 17895, 212307, 102085, 48545, 127621,
    236820, 159267, 294783, 280133, 140387, 50921, 152484, 98027, 140421, 140801, 105558, 144026,
    294786, 109871, 187170, 195897, 68705, 294803, 294828, 180705, 84844, 15409, 31373, 150110,
    270401, 50977, 126005, 244090, 294834, 167178, 55168, 73896, 98072, 167530, 41152, 102210,
    151891, 294863, 131127, 30216, 291695, 294876, 288126, 164659, 83743, 294883, 132333, 50248,
    30275, 15700, 294896, 40397, 167614, 113424, 262171, 105764, 46592, 41215, 294922, 117154,
    294934, 190292, 132513, 294957, 206095, 252929, 209701, 206786, 117216, 141005, 294963,
    132719, 123451, 3580, 294990]
private theorem eq1c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [117297, 17679, 295002, 181187, 17688, 295022, 267201, 31972, 17756, 199990, 291668, 16947,
    73774, 295030, 212737, 41150, 118126, 84988, 295043, 284908, 132148, 190230, 295057, 166060,
    85260, 35773, 261795, 209361, 74047, 131474, 295085, 105245, 295098, 295113, 244398, 195743,
    273767, 295127, 144627, 295143, 181833, 41381, 295158, 45629, 295169, 295190, 295203, 295231,
    295240, 295263, 295271, 295290, 150158, 295304, 250937, 147956, 171514, 190886, 295312, 86308,
    295335, 125321, 133121, 295345, 295366, 133137, 295384, 18619, 295404, 295411, 295439, 133209,
    295453, 148000, 47217, 251001, 295465, 230247, 18756, 251031, 251061, 256218, 182136, 295484,
    213294, 235764, 295492, 220887, 218747, 295514, 244632, 19019, 295527, 295550, 295557, 145222,
    295579, 113932, 69502, 295588, 295607, 19136, 295619, 295645, 295651, 240833, 148129, 213443,
    295665, 295695, 295701, 256370, 177612, 295718, 295742, 62565, 295756, 57093, 32215, 295769,
    171812, 19528, 295782, 295801, 196277, 295818, 295834, 57207, 295848, 295868, 137970, 19722,
    19736, 182471, 295873, 295894, 295908, 295926, 295940, 188747, 295960, 87285, 206996, 106196,
    141303, 295980, 207033, 148256, 87400, 295989, 296008, 219011, 32367, 296018, 20314, 267393,
    285085, 296042, 256599, 296059, 296071, 6742, 296086, 296101, 182750, 296122, 20377, 296138,
    253108, 296147, 202708, 296170, 296182, 296197, 36990, 296214, 296233, 296253, 20754, 296256,
    296285, 296288, 198978, 197964, 296318, 296335, 296345, 296355, 214281, 98961, 296378, 296396,
    296406, 75005, 296424, 102593, 296442, 57849, 296453, 296475, 128093, 166894, 161113, 296491,
    119346, 296511, 7224, 106298, 296523, 296531, 256797, 296546, 296564, 199032, 7463, 32796,
    32815, 7474, 296582, 75578, 296604, 154389, 296620, 296631, 75642, 296653, 296669, 296687,
    186117, 257019, 119761, 231589, 245608, 296688, 119792, 296718, 257102, 119809, 214716, 58859,
    296733, 296748, 207508, 296752, 296771, 296791, 296808, 296829, 296839, 296860, 109103, 99238,
    296869, 296888, 296906, 203291, 296920, 173279, 75839, 296928, 214996, 296944, 264281, 296972,
    22494, 296991, 8180, 8244, 197047, 114452, 173484, 297003, 215145, 297018, 225168, 297037,
    129289, 297055, 155370, 242243, 120616, 297063, 297083, 241623, 155437, 297095, 238116, 90180,
    297106, 106583, 23023, 297132, 297138, 59456, 297153, 297182, 297196, 297203, 297219, 297246,
    238235, 99568, 297256, 297268, 99635, 297282, 44499, 195041, 259611, 9138, 90793, 297304,
    297316, 297338, 215798, 297353, 297362, 184497, 33564, 297389, 297395, 297420, 297429, 297445,
    297468, 297486, 297494, 234541, 297510, 60311, 166694, 297522, 297549, 227533, 33682, 297556,
    297582, 197197, 297592, 24121, 297604, 66087, 297626, 297647, 297653, 297670, 297682, 297706,
    121569, 24309, 234569, 297727, 297742, 297758, 265087, 77263, 297767, 297786, 220738, 77358,
    177852, 186348, 204375, 189097, 91726, 216365, 148399, 297805, 297809, 297827, 297840, 297871,
    24685, 252255, 148404, 121804, 297879, 126758, 134276, 297899, 185074, 100121, 297910, 297925,
    160209, 297943, 297966, 297983, 241974, 77940, 134540, 297997, 298007, 298019, 216661, 25040,
    298043, 25092, 25113, 298052, 298070, 78169, 246674, 148461, 298086, 298110, 298127, 249389,
    257935, 232801, 257949, 246703, 298141, 298156, 60777, 141590, 60814, 169105, 247801, 298161,
    60878, 298191, 298193, 204500, 78350, 298213, 185286, 254435, 135067, 254453, 298228, 298251,
    157116, 246841, 298258, 298284, 298298, 298309, 298330, 138439, 64331, 106808, 148525, 234837,
    298347, 298352, 298369, 185503, 298394, 298407]
private theorem eq1c450 : m1c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1c450 := by decide +kernel
private noncomputable def c1c900 : List Nat :=
  [298424, 298447, 298448, 298471, 135520, 93135, 252608, 298495, 298497, 298515, 258230, 298543,
    298550, 122501, 100341, 298566, 204831, 298591, 26074, 298601, 122666, 298608, 93444, 61303,
    298638, 122721, 298644, 298667, 298686, 298701, 205090, 298714, 52505, 139276, 298732, 127203,
    298742, 298752, 146947, 298779, 298792, 239382, 298802, 34265, 210677, 227960, 298827, 208632,
    142685, 37453, 298839, 139287, 298849, 233524, 208061, 160644, 78722, 298877, 258371, 298884]
private theorem eq1c900 : m1c450 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1,
  1) c1c900 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) ((c1c0
  ++ c1c450) ++ c1c900) = m1 := (fastChain (fastChain eq1c0 eq1c450) eq1c900)
private noncomputable def c2 : List Nat :=
  [93897, 69611, 126919, 63941, 103001, 298903, 52557, 195215, 9964, 160686, 58, 38776, 94252,
    205406, 69994, 10392, 103018, 64504, 260659, 233537, 208664, 52582, 208507, 27081, 37635,
    69825, 49238, 79096, 285429, 94231, 64530, 298924, 298929, 64607, 79024, 69886, 252744,
    239546, 107232, 240706, 198491, 293176, 298953, 79405, 672, 298975, 298987, 228026, 150309,
    44002, 150342, 10500, 217476, 109308, 10574, 101526, 169439, 26765, 288, 34642, 10153, 37659,
    298994, 27777, 104080, 124451, 70963, 29266, 63293, 286845, 198159, 70544, 39467, 79673,
    53920, 11442, 129772, 48258, 53808, 188174, 48895, 315, 129677, 37593, 49581, 299023, 30728,
    180330, 48488, 39349, 289936, 49520, 115690, 284626, 299031, 259234, 104421, 61752, 12115,
    1290, 70704, 79618, 267671, 115832, 158913, 40552, 52653, 165977, 70347, 299041, 217595,
    168425, 79731, 243539, 130458, 161832, 79151, 142065, 299058, 64872, 53833, 35948, 115925,
    48603, 101568, 1644, 299083, 112298, 95010, 199760, 158935, 53897, 169513, 299099, 127514,
    239800, 40678, 259188, 95980, 128942, 70661, 49862, 1494, 71068, 1429, 299119, 43934, 115773,
    44087, 105257, 103380, 299124, 198335, 299149, 299167, 3777, 223146, 112402, 299176, 209024,
    130397, 299187, 72821, 179345, 206429, 250258, 49753, 299211, 2095, 2800, 109527, 185907,
    29788, 299229, 235731, 299236, 61915, 61926, 290169, 130238, 161567, 180625, 147656, 299252,
    236812, 299271, 198606, 131861, 299286, 198618, 196654, 15984, 180035, 56152, 35784, 299302,
    131406, 195453, 128950, 132736, 299324, 12235, 34883, 158044, 28179, 123233, 229057, 35134,
    150990, 95417, 221442, 38145, 239601, 35474, 288095, 299328, 81037, 189660, 198291, 243619,
    239760, 169872, 81171, 299351, 72848, 299364, 226753, 299391, 299392, 211792, 54124, 151280,
    206444, 299422, 299438, 299442, 50509, 200194, 46178, 116339, 13110, 95809, 167285, 200258,
    136673, 299461, 83028, 235473, 14957, 116000, 103696, 299482, 48530, 14248, 163410, 299495,
    253542, 12559, 101907, 164255, 116823, 228237, 163432, 181319, 290820, 113135, 299515, 299521,
    95613, 170294, 181368, 256064, 195321, 244312, 258520, 127296, 127460, 180971, 188342, 299539,
    299567, 236694, 15229, 162201, 16741, 198729, 74495, 44298, 153404, 56096, 299569, 109946,
    105781, 144323, 209356, 85267, 62416, 83985, 117190, 196669, 97054, 200631, 206102, 299596,
    30386, 267177, 18115, 84112, 267192, 63794, 260108, 5054, 143679, 105832, 138850, 3645, 5137,
    273650, 5262, 206852, 262299, 3677, 254071, 299606, 299618, 20124, 189392, 126596, 245088,
    299637, 274890, 214244, 248395, 119118, 176880, 7004, 224714, 299653, 299671, 299695, 299704,
    299719, 299740, 90046, 299758, 173701, 276036, 299770, 299789, 208601, 299794, 156724, 299814,
    299834, 299849, 174852, 299866, 42216, 174949, 299878, 299892, 299908, 299920, 299942, 135804,
    217248, 228013, 266098, 100511, 45150]
private theorem eq2 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, 3, 3) (0, 1, 1) c2 =
  m2 := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26, 26584, 71, 38757, 136220, 44574, 10335, 369, 125182, 64106, 70236, 299960, 287238, 12052,
    79991, 35433, 149044, 36134, 160795, 39380, 39527, 95109, 35983, 70815, 68502, 46255, 140016,
    39549, 101101, 205700, 45378, 129901, 208245, 266550, 37973, 28711, 27774, 28204, 2560, 84386,
    272202, 200332, 143118, 271416, 299972, 228301, 226703, 299986, 237208, 228400, 17542, 96065,
    84108, 62014, 131507, 31946, 300004, 146154, 300029, 231811, 300033, 193135, 300058, 122548,
    241944, 300070]
private theorem eq3 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 7, 7) (0, 1, 1) c3 =
  m3 := by decide +kernel
private theorem sp3 : fastSparse 24 30 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [46, 267824, 9974, 26660, 100654, 63084, 48811, 34409, 199395, 27153, 80055, 136421, 113115,
    108425, 252720, 241170, 79723, 95244, 71102, 161529, 300094, 101948, 15018, 162154, 300108,
    83165, 300127, 300136, 125294, 195880, 224379, 47605, 77677, 300153, 300171, 78159]
private theorem eq4 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 5, 5) (0, 1, 1) c4 =
  m4 := by decide +kernel
private theorem sp4 : fastSparse 24 30 m4 maskTab R01.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo8R01NegX_c5` for the quad geo8r01neg x case. -/
noncomputable def quadGeo8R01NegX_c5 : List Nat :=
  [46, 26, 9974, 63084, 38757, 100654, 71, 300190, 78819, 44574, 34413, 64156, 369, 70236, 125484,
    136220, 136421, 35015, 49879, 39527, 95109, 46255, 793, 116221, 143118, 300123, 190141, 96065,
    126786, 300070]
private theorem eq5 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 7, 5) (0, 1, 1) quadGeo8R01NegX_c5 =
  m5 := by decide +kernel
private theorem sp5 : fastSparse 24 30 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [267824, 26584, 26660, 100654, 71, 63084, 38757, 79456, 44721, 136220, 48815, 148642, 10335,
    125182, 208478, 44574, 80055, 129901, 1653, 71013, 37973, 28711, 64027, 290143, 200332, 96687,
    83161, 226703, 300192, 122548]
private theorem eq6 : m2 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 5, 7) (0, 1, 1) c6 =
  m6 := by decide +kernel
private theorem sp6 : fastSparse 24 30 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [46, 267824, 100654, 63084, 94094, 268012, 63100, 78814, 34523, 66905, 267994, 26856, 152,
    43594, 78819, 199395, 27153, 44721, 109198, 112108, 27777, 124451, 37619, 300209, 252720,
    252744, 241170, 239546, 28045, 147203, 27924, 94602, 94979, 221345, 103018, 64504, 298998,
    104084, 37870, 300224, 101049, 157783, 329, 10235, 104126, 66972, 70073, 94711, 79282, 45818,
    10596, 39292, 80055, 136421, 198491, 150309, 836, 42742, 39467, 79673, 48488, 46029, 115690,
    46079, 1513, 96139, 34968, 94790, 300240, 300257, 187503, 64750, 39349, 299031, 101582, 1644,
    198465, 150403, 70410, 95076, 95457, 70963, 286845, 11523, 124933, 11851, 109388, 150510,
    61752, 150856, 124922, 115834, 217567, 217645, 79723, 34852, 161529, 208822, 286030, 180256,
    68486, 64872, 95244, 70505, 71102, 300283, 112298, 28564, 80268, 107906, 105301, 188407,
    116651, 101721, 80743, 189717, 250149, 40678, 259188, 270919, 49581, 61696, 80549, 107065,
    28179, 123233, 151010, 115815, 272347, 299023, 115890, 300300, 180782, 300316, 300335, 28857,
    206429, 2095, 197479, 228189, 300094, 299229, 101948, 161567, 72218, 163432, 179464, 220520,
    254948, 188453, 300343, 44298, 212042, 46954, 241286, 41000, 66812, 167516, 161998, 206734,
    161493, 12115, 269618, 196002, 299324, 282186, 300363, 150990, 158280, 163897, 188384, 5303,
    158913, 12080, 200023, 196581, 13621, 300376, 300394, 299392, 250240, 54853, 300400, 288171,
    247095, 101193, 45490, 169250, 200194, 300423, 72986, 167096, 66490, 136976, 235731, 235547,
    31077, 226850, 180625, 130520, 228237, 167408, 181339, 73255, 140374, 300439, 117625, 117646,
    83199, 299271, 300452, 212326, 125851, 131861, 15196, 300477, 4242, 236841, 74495, 300484,
    300501, 300517, 30071, 180721, 15449, 300542, 196217, 196635, 218092, 4875, 179573, 300547,
    123174, 28108, 107963, 52894, 300569, 185748, 36072, 112402, 45428, 29408, 292460, 2438,
    170674, 30782, 209024, 193530, 185806, 222600, 13739, 300579, 151280, 29624, 300593, 178122,
    236513, 299442, 54867, 65305, 166332, 2970, 300611, 269671, 30962, 13261, 129333, 299482,
    149167, 149021, 14248, 169963, 96643, 138753, 269685, 130268, 300627, 127072, 83165, 236812,
    300127, 198606, 50802, 18001, 300650, 118065, 117735, 285748, 151750, 30125, 137431, 4615,
    151810, 236887, 63405, 45545, 206671, 144091, 132101, 286848, 3349, 300661, 300687, 300692,
    85029, 3526, 300712, 14595, 32010, 144642, 113645, 300727, 300751, 144674, 300757, 113667,
    300777, 300796, 86333, 18551, 18562, 182053, 258529, 300811, 300828, 300836, 5808, 227027,
    230390, 18935, 300852, 300878, 300886, 300908, 188668, 300926, 86900, 300942, 213564, 202164,
    300950, 191269, 182956, 74875, 300972, 300981, 229178, 301002, 301022, 99050, 301034, 301053,
    58103, 301068, 119472, 32879, 301080, 301100, 102692, 22719, 173496, 301112, 99400, 301125,
    301138, 23003, 301154, 301169, 177206, 301193, 301202, 301230, 301241, 232570, 301261, 301267,
    301283, 301307, 299834, 301325, 299866, 301330, 42216, 299892, 240224, 301359, 301365, 301377,
    25153, 259023, 122107, 258008, 269758, 301395, 235922, 301418, 247622, 52189, 301439, 219971,
    219995, 204540, 301442, 301470, 301474, 146716, 301500, 111168, 301506, 233161, 160497, 34081,
    301524, 301544, 301555, 135440, 93117, 301580]
private theorem eq7 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, 1, 1) (0, 1, 1) c7 =
  m7 := by decide +kernel
private noncomputable def c8 : List Nat :=
  [93897, 69611, 9964, 160686, 125529, 46043, 48815, 34413, 69994, 10392, 301597, 48831, 48895,
    129677, 107232, 240706, 285429, 94231, 44589, 38879, 293176, 228026, 205414, 69668, 79405,
    298975, 169513, 299099, 49520, 259234, 10153, 37659, 165977, 299041, 217595, 79731, 169439,
    26765, 299058, 35948, 12235, 1429, 44087, 95010, 95417, 199760, 272438, 299167, 54804, 130397,
    158724, 31164, 73299, 244312, 188342, 3153, 223014, 165986, 268242, 70704, 79618, 80400,
    268488, 130317, 288095, 81037, 268522, 189695, 28614, 96334, 2108, 12456, 164166, 299461,
    139102, 181263, 299495, 55708, 301613, 301620, 181319, 299252, 170294, 181370, 258520, 127460,
    299286, 16741, 284940, 301633, 132953, 137808, 301656, 301670, 259095, 268862, 301695, 290354,
    224379, 248395, 119185, 89843, 173701, 47605, 300192, 156724, 301705, 238611, 174852, 301723,
    299878, 301729, 126786, 299942]
private theorem eq8 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 3, 3) (0, 1, 1) c8 =
  m8 := by decide +kernel
private theorem sp8 : fastSparse 24 30 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [48815, 34413, 93921, 9987, 43580, 93982, 205383, 161221, 125529, 46043, 80, 66770, 48501,
    64487, 160723, 27265, 161378, 107008, 10153, 37659, 48185, 211431, 104061, 52703, 94350,
    107836, 100748, 163758, 139971, 95101, 301746, 10048, 157886, 61612, 27410, 301772, 260844,
    260862, 109445, 109415, 69890, 27196, 95451, 249577, 301787, 853, 112185, 243575, 195806,
    199456, 28080, 28688, 115741, 79811, 35138, 169532, 79456, 300190, 80356, 28381, 147423,
    28390, 48841, 222007, 221999, 11729, 301802, 107384, 170945, 200547, 140016, 45378, 289957,
    107047, 130317, 189695, 71106, 272784, 301821, 109557, 73062, 301828, 56295, 201247, 84448,
    85642, 125880, 241356, 250356, 301846, 29260, 290028, 48910, 38990, 301862, 112590, 116626,
    116684, 197568, 301876, 177963, 113041, 163105, 95753, 4031, 101795, 209550, 164166, 272841,
    301620, 211915, 287388, 217720, 218229, 83201, 15120, 301890, 301907, 255751, 244074, 301935,
    16885, 170875, 105613, 15401, 301948, 4642, 159419, 301952, 247205, 301982, 166399, 98123,
    301989, 206713, 62381, 132953, 259095, 302009, 302027, 302042, 255368, 127152, 231312, 302056,
    8676, 302078, 302094, 134089, 302107, 216553, 122139, 221903, 134829, 302122, 141740, 302141,
    25923]
private theorem eq9 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 1, 1) (0, 1, 1) c9 =
  m9 := by decide +kernel
private theorem sp9 : fastSparse 24 30 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [93897, 69611, 111283, 160686, 100628, 9964, 46043, 48501, 9987, 34413, 93921, 220084, 10048,
    161314, 44589, 160723, 300190, 80, 94231, 94350, 299099, 301597, 129677, 285620, 79731,
    123126, 104061, 37659, 61816, 302152, 222007, 299041, 107047, 49520, 150955, 70835, 95010,
    199760, 228361, 14440, 85642, 188342, 299286, 262065, 97951, 299058, 290028, 1429, 28381,
    147423, 70544, 95417, 268488, 130317, 116626, 268522, 54303, 299461, 181263, 139052, 110064,
    299495, 301620, 170211, 181319, 31164, 299252, 250421, 181370, 127460, 302164, 83446, 15229,
    16741, 255751, 16769, 132953, 302178, 191679, 302201, 119185, 99296, 89843, 302211, 173701,
    8676, 302239, 156724, 121842, 302247, 302258, 92213, 301723, 302278, 302295, 235899, 126786]
private theorem eq10 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 24 30 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [93897, 69611, 114813, 9964, 157734, 160686, 125529, 64487, 93921, 48815, 9987, 42614, 301746,
    111312, 38879, 27265, 79456, 66770, 285429, 107836, 169513, 48831, 48895, 38822, 299041,
    302308, 10153, 52703, 11674, 48841, 11546, 289957, 79731, 259234, 299058, 35948, 49633, 49721,
    160963, 302333, 299252, 244312, 125880, 194187, 72426, 12235, 29266, 28381, 147423, 48910,
    44087, 199760, 268488, 268522, 189695, 197568, 17773, 164166, 299461, 170722, 299495, 301613,
    49710, 170211, 181319, 218229, 113135, 302340, 170294, 302362, 258520, 73495, 299286, 16741,
    165986, 16769, 149996, 259095, 302042, 302369, 248395, 154097, 119185, 159762, 198027, 89843,
    302397, 300192, 302409, 302421, 301705, 302432, 302247, 302452, 92213, 25056, 299942]
private theorem eq11 : m7 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 24 30 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [46, 93897, 69611, 63941, 26660, 160686, 58, 100654, 38776, 34413, 10392, 63084, 46043, 169402,
    301597, 220084, 260659, 78819, 285429, 94231, 103018, 63100, 169421, 37635, 124451, 109198,
    44589, 26765, 199409, 69872, 329, 111319, 300190, 129677, 64607, 107232, 240706, 27153,
    101049, 302477, 69668, 101526, 169439, 302492, 252720, 142065, 48831, 39292, 198491, 79405,
    10574, 136421, 64156, 79673, 298998, 104084, 39349, 242133, 70236, 70544, 95010, 177871,
    300240, 165977, 48488, 123126, 259234, 71102, 95417, 208822, 94654, 299041, 150707, 64872,
    28179, 199760, 299023, 40552, 94790, 169513, 70704, 1429, 101568, 70835, 151010, 115832,
    239546, 260844, 100976, 61752, 196006, 49879, 299324, 96139, 124922, 115813, 95206, 200023,
    127514, 185806, 117402, 261330, 206429, 161567, 299252, 14440, 188342, 50816, 16741, 37659,
    299058, 53833, 80549, 268242, 107065, 70963, 290028, 45378, 28564, 130317, 3777, 180782,
    112402, 302510, 209024, 268522, 72821, 13617, 300376, 302523, 54303, 151280, 206444, 49753,
    40678, 181263, 137015, 302534, 299495, 301620, 259188, 163432, 179464, 31164, 241233, 83198,
    83201, 85642, 299271, 244312, 212326, 125851, 300477, 128942, 3138, 97951, 236841, 44298,
    300501, 302553, 252967, 128950, 302574, 302582, 206173, 16345, 70661, 12115, 49581, 34852,
    299119, 95244, 115773, 161529, 12174, 268488, 81037, 2438, 30782, 2506, 268125, 1950, 300394,
    28614, 222600, 299364, 286946, 299392, 180607, 299422, 2095, 299442, 2800, 46847, 302598,
    301821, 272841, 299474, 254932, 73092, 130213, 130238, 55708, 96643, 302613, 164255, 152237,
    300635, 15018, 181319, 218228, 254948, 300108, 170294, 83161, 236812, 181368, 302638, 127296,
    300127, 127460, 302164, 116919, 299539, 299286, 299567, 15229, 223014, 198729, 74495, 300484,
    159293, 16769, 159302, 16798, 302645, 302670, 51169, 96065, 302672, 31876, 63794, 299302,
    260108, 127893, 116584, 143679, 105832, 30551, 153060, 55577, 16359, 212713, 5262, 262299,
    144642, 301633, 199295, 132953, 302696, 44372, 301656, 293071, 213068, 189392, 126596, 302717,
    237853, 302729, 302738, 302766, 6879, 44418, 224379, 274890, 159673, 119104, 302772, 301002,
    220278, 114444, 302794, 59246, 302807, 155453, 173701, 302816, 23003, 156724, 302843, 301271,
    301283, 257785, 121856, 299834, 300153, 299847, 299866, 302859, 301723, 243073, 302876,
    301359, 299916, 126786, 243414, 299942, 302893, 302899, 302918, 302929, 141973, 302958, 26450,
    129656, 302967, 302986, 302999, 185721]
private theorem eq12 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26, 9974, 52557, 52582, 79096, 107784, 9964, 233537, 34642, 94009, 94248, 69850, 66940, 369,
    53808, 125484, 53441, 115690, 48895, 315, 211478, 11312, 284624, 288, 37593, 95516, 103380,
    252744, 39380, 95109, 1533, 30728, 180330, 198159, 267671, 158913, 53897, 189476, 793, 130397,
    4286, 212042, 165986, 132736, 35015, 12235, 150955, 115925, 1290, 28367, 80400, 243539,
    149044, 299187, 116221, 299211, 167096, 299461, 40695, 235731, 290169, 143118, 73079, 161832,
    258520, 241286, 3677, 301693, 245088, 303014, 303037, 120849]
private theorem eq13 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 7, 3) (0, 1, 1) c13
  = m13 := by decide +kernel
private theorem sp13 : fastSparse 24 30 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26, 267824, 100628, 9964, 112108, 9987, 64504, 80, 284624, 46079, 66940, 161314, 198465,
    217567, 180256, 252744, 125484, 44754, 300343, 212042, 165986, 104061, 10235, 35015, 150955,
    115925, 209420, 129982, 1644, 61816, 116049, 116626, 189991, 12762, 101193, 167096, 299461,
    101948, 262065, 255751, 241286, 118535, 8676, 299892, 25161]
private theorem eq14 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 5, 1) (0, 1, 1) c14
  = m14 := by decide +kernel
private theorem sp14 : fastSparse 24 30 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 9974, 100630, 69765, 52559, 79096, 107784, 94009, 103025, 80, 34642, 9987, 160723, 66940,
    69850, 104270, 115528, 125484, 180330, 53808, 288, 303055, 180256, 284624, 37593, 161314,
    95109, 95516, 101948, 4286, 123457, 78899, 35015, 150955, 115925, 97312, 1533, 63293, 28367,
    300569, 286837, 80400, 44754, 284670, 267671, 303067, 116049, 149044, 81066, 1918, 180561,
    12762, 267705, 116221, 81252, 13752, 177963, 299461, 40695, 110064, 290169, 143118, 258520,
    140544, 303073, 118535, 303090, 303014, 299892]
private theorem eq15 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 7, 1) (0, 1, 1) c15
  = m15 := by decide +kernel
private theorem sp15 : fastSparse 24 30 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [267824, 103001, 52557, 69994, 94248, 9964, 38879, 78814, 27777, 112108, 39467, 199395, 64504,
    150342, 293176, 298953, 80055, 115690, 284626, 160723, 34642, 48895, 180256, 299031, 37593,
    252744, 10153, 241170, 180971, 131861, 212042, 165986, 288, 10235, 12235, 79723, 1290, 63293,
    198159, 95516, 158935, 198465, 189695, 130397, 200135, 101193, 54867, 167096, 12456, 299461,
    299229, 290169, 253542, 301613, 101948, 117625, 256066, 195321, 258520, 300343, 46954, 241286,
    301695, 120849, 299794, 174852, 42216, 299892]
private theorem eq16 : m12 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 5, 3) (0, 1, 1) c16
  = m16 := by decide +kernel
private theorem sp16 : fastSparse 24 30 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [267824, 93897, 69611, 126919, 9974, 9964, 38776, 63084, 58, 48815, 69994, 100654, 125529,
    42584, 48831, 42614, 233537, 44721, 285429, 94231, 64504, 78814, 94067, 69825, 27777, 112108,
    38879, 169439, 26879, 79038, 10235, 161317, 79456, 48895, 298929, 107232, 240706, 199395,
    157783, 303107, 205414, 217476, 26765, 27394, 241170, 79151, 301597, 79282, 298975, 150309,
    109308, 80055, 148642, 39467, 298998, 104084, 42807, 299031, 125182, 35948, 29266, 142749,
    217595, 64750, 302308, 49520, 115690, 12235, 34852, 95244, 303120, 79731, 299058, 49581, 1290,
    123233, 112298, 125777, 34968, 299099, 61752, 61696, 49633, 79618, 44087, 1644, 252744, 80551,
    1513, 150856, 150990, 188388, 1653, 115834, 260862, 124610, 94804, 196581, 261344, 2095,
    303144, 166332, 239800, 299229, 130610, 181319, 244312, 72426, 299286, 10153, 68486, 140016,
    286845, 48910, 299083, 115813, 80400, 272347, 199760, 268488, 198652, 112402, 209024, 189695,
    299187, 300316, 299211, 299438, 299442, 17773, 300419, 109527, 72986, 303161, 164166, 299461,
    40678, 303172, 303189, 301613, 259188, 163432, 181339, 300441, 109824, 302333, 95980, 117625,
    83199, 300452, 211971, 131861, 188342, 300476, 301907, 125880, 44298, 212042, 165986, 17367,
    303200, 303224, 179939, 56152, 230025, 208951, 79723, 46124, 299119, 71102, 115773, 299023,
    208822, 105255, 158913, 117368, 236431, 288095, 45428, 292460, 268522, 221128, 54124, 206429,
    151280, 250258, 30877, 189741, 200194, 2896, 13110, 167096, 12456, 2970, 158572, 40103, 29788,
    247686, 13261, 40695, 14957, 139102, 14240, 243302, 211915, 201247, 131615, 170211, 211924,
    303244, 116823, 228237, 158724, 152249, 140374, 113135, 299521, 299252, 95613, 170294, 302362,
    83165, 303257, 256066, 303276, 258520, 300123, 198606, 127460, 125294, 16741, 195880, 255750,
    241286, 153279, 18009, 56096, 303290, 105781, 15895, 212649, 41227, 206745, 83985, 117190,
    136890, 226703, 98318, 85355, 97062, 117200, 303311, 299596, 35784, 30386, 123953, 194402,
    242474, 303318, 301670, 259095, 144945, 301695, 5808, 87243, 145804, 303341, 303356, 106223,
    303375, 299606, 20114, 303379, 248395, 303406, 300981, 301112, 299740, 243014, 276036, 303415,
    47605, 303436, 303445, 303468, 99768, 303486, 303492, 300192, 156724, 121812, 299822, 301705,
    301325, 156835, 303518, 225817, 42216, 300171, 174949, 299892, 303522, 25083, 301381, 25153,
    243097, 299942, 303541, 233228, 303552, 217146, 303573, 303592, 93259, 122643, 226151, 303601,
    226228, 303631]
private theorem eq17 : m1 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [26584, 26660, 195213, 208664, 49238, 199366, 160686, 260659, 288, 277815, 205402, 103048,
    37614, 10335, 11442, 208478, 27315, 48488, 129677, 37593, 285704, 27810, 289936, 34642, 315,
    49862, 260878, 239546, 104421, 12115, 48601, 63293, 30728, 180330, 49935, 266550, 28711,
    199210, 64027, 299167, 36444, 179464, 31164, 196654, 268242, 123197, 95417, 49721, 71013,
    158935, 40552, 52653, 3777, 36134, 300394, 49753, 290143, 303637, 130458, 61915, 200332,
    299495, 302613, 180625, 254948, 181370, 144323, 301633, 299618, 219107, 303663, 166644]
private theorem eq18 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 3, 7) (0, 1, 1) c18
  = m18 := by decide +kernel
private theorem sp18 : fastSparse 24 30 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [26584, 46, 157734, 160686, 109198, 93921, 103018, 66770, 289938, 46029, 37614, 111312, 286030,
    150403, 217645, 239546, 208478, 290976, 179464, 31164, 188453, 329, 52703, 11674, 101582,
    49721, 150766, 48620, 71013, 158935, 254472, 130133, 303667, 197568, 300394, 288171, 300094,
    299495, 218229, 254948, 160963, 250777, 302042, 301291, 299860]
private theorem eq19 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 1, 5) (0, 1, 1) c19
  = m19 := by decide +kernel
private theorem sp19 : fastSparse 24 30 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [46, 298903, 195215, 10392, 205402, 160686, 44589, 63100, 109198, 124451, 79673, 27153, 103018,
    10500, 228026, 298987, 48488, 289936, 136421, 27265, 288, 129677, 286030, 39349, 315, 252720,
    239546, 37659, 179464, 31164, 195321, 299271, 34642, 329, 115925, 260878, 63293, 198159,
    95417, 161529, 40552, 150403, 130317, 299167, 300394, 28614, 288171, 300593, 293253, 300094,
    83028, 181263, 61915, 299495, 161567, 220520, 254948, 188453, 181370, 127296, 125851, 180971,
    301633, 303663, 299834, 299866, 299878, 299920]
private theorem eq20 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 3, 5) (0, 1, 1) c20
  = m20 := by decide +kernel
private theorem sp20 : fastSparse 24 30 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [26584, 26660, 157732, 303687, 195213, 49238, 199366, 277815, 34927, 66770, 288, 93921, 27265,
    37614, 103048, 282304, 254330, 208464, 30728, 11442, 34640, 64557, 286030, 289936, 315,
    111312, 260878, 28711, 300094, 36444, 171087, 103089, 104421, 268242, 290976, 115868, 70971,
    107963, 123197, 49935, 198159, 49721, 71013, 158935, 303698, 303721, 254472, 142995, 267691,
    189636, 54760, 303667, 36134, 95753, 14906, 290143, 35590, 61915, 200332, 170722, 299495,
    302613, 181370, 218131, 206802, 250777, 166644, 303728, 299866]
private theorem eq21 : m17 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 1, 7) (0, 1, 1) c21
  = m21 := by decide +kernel
private theorem sp21 : fastSparse 24 30 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [100654, 63084, 43580, 93982, 152, 34521, 66907, 43594, 124477, 94047, 161378, 69728, 329,
    78947, 10153, 104061, 107008, 27250, 42529, 10235, 37659, 52703, 45762, 100700, 510, 136224,
    142037, 64043, 79021, 68307, 128532, 27777, 69958, 124451, 27110, 10468, 100748, 163758,
    100765, 303759, 37870, 300224, 217477, 101527, 303764, 68995, 68342, 303777, 210872, 42858,
    94979, 221345, 123174, 1277, 80616, 28214, 1812, 158271, 205850, 185748, 111296, 293198,
    196103, 12005, 115579, 138725, 180210, 37729, 11476, 303806, 303811, 66956, 64572, 107110,
    39428, 79766, 303827, 103185, 42723, 268129, 301787, 112185, 103239, 80021, 70410, 95076,
    10937, 61739, 189133, 80145, 303843, 80273, 885, 34977, 157923, 935, 69379, 107139, 236159,
    108317, 211491, 139889, 115741, 48841, 28298, 79811, 222007, 45300, 220350, 150441, 80190,
    303868, 94683, 247836, 115758, 35904, 28371, 147409, 12066, 128748, 160743, 100933, 35155,
    39329, 70835, 49633, 169542, 39160, 303880, 39306, 269894, 269908, 43761, 79839, 53668,
    303894, 220375, 100917, 150856, 124922, 95457, 28478, 104604, 11523, 254485, 286167, 28080,
    70704, 79618, 28688, 112590, 116038, 116684, 303908, 229421, 29504, 280991, 13621, 303931,
    303950, 2726, 177963, 95753, 179444, 166268, 300423, 243746, 109725, 163945, 287807, 253976,
    164166, 269612, 130009, 301802, 301620, 107384, 14298, 116798, 116459, 303952, 303979, 143018,
    54776, 46786, 2553, 116202, 221476, 303984, 116251, 103632, 163105, 82002, 39993, 82050,
    101795, 304010, 178792, 66490, 304026, 136469, 35640, 221405, 29770, 304044, 105340, 35652,
    304062, 129333, 29818, 96600, 304078, 80862, 169963, 160938, 130520, 137032, 304087, 140358,
    229500, 81615, 304104, 147250, 270063, 301862, 304113, 2358, 13487, 180403, 222037, 304128,
    54092, 304147, 96216, 199822, 101649, 304166, 169861, 222739, 304178, 229389, 116144, 97428,
    136669, 103581, 301876, 211649, 36195, 304202, 29550, 28614, 226574, 81252, 304223, 223184,
    28869, 270010, 221145, 300593, 35555, 197405, 54151, 54867, 2120, 72955, 52989, 304226, 35590,
    164456, 12456, 95852, 188433, 222048, 304243, 170182, 304257, 304278, 72039, 49779, 272841,
    103731, 211915, 209604, 152212, 304293, 167377, 131615, 304310, 243819, 109807, 84448, 169972,
    117551, 294541, 196601, 196617, 304331, 291371, 74461, 84675, 102157, 39798, 159293, 241346,
    243892, 83545, 30069, 132001, 159382, 4525, 304351, 152612, 179575, 96963, 96022, 85217,
    83911, 31759, 144408, 220852, 85372, 67314, 304362, 3606, 47153, 152121, 170616, 150143,
    200798, 81686, 210964, 304380, 228346, 82881, 2131, 2168, 233717, 217817, 220520, 72287,
    217987, 170250, 304396, 162137, 250421, 36474, 228254, 304404, 101997, 117604, 241238, 102030,
    261602, 299271, 31221, 131807, 233753, 304423, 243357, 304443, 304448, 211972, 131861, 131872,
    105478, 127644, 55798, 127343, 73495, 304472, 139464, 139118, 170859, 46954, 56381, 304481,
    278167, 243915, 118065, 41033, 117789, 162277, 36532, 253930, 16929, 55134, 304496, 15409,
    241360, 200495, 200506, 66585, 137427, 53143, 149269, 140868, 304523, 300657, 237165, 212382,
    304530, 164659, 131149, 304556, 304568, 304591, 304599, 15691, 18038, 14595, 113445, 123788,
    229989, 153404, 65684, 171022, 117143, 303290, 171218, 185882, 65238, 303224, 304610, 14650,
    304639, 199965, 139536, 181601, 116563, 98350, 250580, 109612, 302582, 304648, 103476, 304665,
    153060, 30620, 273650, 102363, 164802, 166075, 153080, 117354, 304680, 43991, 166245, 116710,
    304694, 72218]
private theorem eq22c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [140625, 304715, 73202, 40177, 14380, 83199, 83200, 304735, 72410, 304751, 107437, 304760,
    304781, 300477, 301906, 4190, 131952, 304793, 40291, 243876, 41000, 127651, 144026, 304801,
    137375, 30041, 304825, 244090, 206024, 187187, 55155, 4637, 167182, 221229, 212362, 151846,
    149080, 304847, 98076, 304863, 304865, 229729, 304884, 169288, 30216, 144187, 132275, 102237,
    304907, 50248, 304922, 17314, 190522, 304938, 304953, 303200, 143627, 29168, 181165, 123868,
    190556, 97052, 252929, 30400, 31791, 304963, 56196, 304981, 54718, 67585, 72669, 132719,
    41270, 170571, 223470, 84114, 304994, 223059, 302574, 305013, 200706, 56228, 85543, 5120,
    201524, 267220, 72906, 169704, 179464, 212249, 229913, 65371, 140411, 212042, 68705, 16885,
    305024, 30020, 244103, 5529, 294629, 209291, 140934, 301991, 294883, 3474, 305052, 85191,
    117154, 17756, 140578, 143737, 305058, 85892, 273722, 295111, 305080, 305103, 221517, 305108,
    305131, 181844, 305147, 300737, 194405, 150158, 132953, 305160, 44918, 305179, 305189, 295312,
    213067, 190954, 288488, 259095, 258543, 305205, 305226, 305233, 56735, 274116, 251033, 305258,
    305269, 148060, 305290, 98694, 113875, 213294, 110452, 305303, 305318, 258580, 86518, 244633,
    244651, 305340, 256248, 305359, 305369, 305386, 201818, 6116, 243226, 305401, 305412, 234082,
    295645, 305428, 201958, 182280, 218827, 237622, 295695, 145414, 305440, 305464, 305480,
    305499, 213581, 305514, 305524, 305541, 137954, 305553, 295835, 305577, 305588, 305606,
    295868, 305622, 305633, 305660, 305673, 118613, 305683, 305704, 305722, 305730, 223943, 19918,
    305757, 305775, 305783, 182616, 305796, 245005, 139693, 202583, 305810, 242048, 305830,
    230735, 305848, 36946, 305871, 305877, 305888, 256565, 57693, 220604, 305919, 138181, 32486,
    102504, 305920, 305949, 305963, 182791, 6798, 172083, 280863, 305983, 305997, 87763, 159607,
    306006, 280178, 306025, 306040, 306061, 306064, 306086, 306103, 228515, 306113, 74875, 306128,
    75005, 6920, 306145, 306161, 129254, 126623, 306189, 306202, 306218, 7052, 306237, 191725,
    306243, 58025, 306270, 306273, 296489, 119408, 306292, 306318, 45637, 75348, 67767, 177101,
    256796, 88457, 110748, 306324, 296564, 306344, 254602, 267410, 306352, 47454, 21363, 119621,
    306373, 306397, 58311, 306414, 119663, 183358, 21546, 176385, 306418, 306440, 306456, 306475,
    287147, 21689, 32999, 194824, 21832, 306489, 58709, 306504, 306523, 306542, 114411, 224812,
    88953, 21993, 89040, 119763, 306552, 306573, 154683, 89074, 110784, 124179, 306587, 306596,
    306612, 119879, 296733, 306627, 183689, 33159, 22241, 306654, 203252, 306669, 306674, 106408,
    125040, 306691, 306715, 259913, 306733, 306747, 159945, 89520, 245719, 306759, 306782, 306786,
    306807, 306822, 103936, 275899, 106451, 173394, 306844, 306855, 215145, 197084, 306867,
    306886, 306911, 306925, 257311, 306942, 225261, 167967, 306952, 306968, 238036, 306979, 99411,
    306996, 155423, 301125, 106574, 106579, 307021, 307036, 22985, 307054, 307059, 176486, 280865,
    279964, 307079, 307089, 99619, 194925, 307113, 90600, 307131, 23370, 8855, 203430, 307141,
    192730, 307163, 307178, 155753, 293369, 307194, 307200, 307224, 307235, 33500, 179985, 259657,
    307248, 232097, 307264, 307293, 307310, 307323, 307339, 267548, 297338, 184486, 307348,
    307362, 307383, 203738, 297394, 90915, 307403, 307418, 257545, 307426, 307448, 307469, 91129,
    208400, 307477, 278677, 307493, 225452, 47737, 307506, 91257, 307530, 307537, 307554, 307569,
    307584, 307609, 307627, 307647, 307654, 307669, 250080, 307683, 307707, 307713, 307734]
private theorem eq22c450 : m22c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1,
  1) c22c450 = m22c450 := by decide +kernel
private noncomputable def c22c900 : List Nat :=
  [307749, 297727, 225622, 307761, 9785, 307785, 307792, 307810, 77261, 307838, 276827, 42091,
    9850, 168159, 100041, 307852, 77481, 307858, 234611, 307886, 297823, 146294, 300192, 42106,
    257733, 307898, 307912, 307930, 121840, 232686, 246565, 91911, 307950, 307965, 307982, 238612,
    254254, 307987, 148427, 308014, 302107, 216521, 129628, 216553, 77985, 92252, 301734, 134636,
    308019, 308037, 308060, 25058, 308068, 238743, 308088, 126786, 42344, 308108, 257949, 308122,
    308129, 122151, 308152, 25268, 60760, 204404, 246774, 60777, 308173, 308189, 308198, 298161,
    60878, 308212, 134976, 78350, 25488, 204597, 308225, 308245, 308258, 92714, 185317, 308275,
    308303, 277300, 308312, 61047, 239007, 122402, 286154, 252599, 61078, 25617, 135236, 279001,
    25640, 308324, 308347, 265729, 185388, 277402, 308358, 308377, 308397, 308412, 308427, 258223,
    308443, 298352, 25774, 308462, 308474, 308488, 308499, 308515, 298447, 298448, 308534, 308554,
    298471, 138536, 308570, 308586, 62969, 249446, 308599, 308622, 111219, 303552, 303592, 308629,
    146901, 308652, 93326, 308657, 279104, 135863, 308678, 93490, 100462, 308697, 228969, 308719,
    226329, 34221, 34228, 160544, 61431, 66287, 308731, 252695, 308749, 106866, 64432, 239397,
    308755, 242828, 308775, 37470, 26450, 302986, 168309, 308788, 236040, 308807, 136168, 308828,
    308833, 229019]
private theorem eq22c900 : m22c450 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0,
  1, 1) c22c900 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1)
  ((c22c0 ++ c22c450) ++ c22c900) = m22 := (fastChain (fastChain eq22c0 eq22c450) eq22c900)
private noncomputable def c23 : List Nat :=
  [12, 93921, 9987, 93938, 43536, 66867, 66305, 80, 66770, 63100, 78814, 10165, 293767, 78819,
    44721, 199395, 27153, 109198, 10370, 112108, 48512, 205383, 161221, 94350, 107836, 252744,
    239546, 123075, 94061, 267994, 26856, 243497, 44551, 104325, 455, 293745, 125491, 199516,
    10670, 125529, 46043, 34927, 103025, 66397, 169567, 272013, 26739, 80268, 107906, 66320, 558,
    10437, 70219, 125192, 79258, 1417, 2299, 179922, 52777, 308860, 94571, 35138, 169532, 115402,
    52616, 45818, 10596, 43789, 94163, 308867, 229277, 104273, 195806, 308888, 199456, 79535,
    179226, 157953, 42719, 272039, 28597, 300257, 187503, 269618, 1455, 151071, 35261, 43757,
    12080, 180782, 300316, 199717, 80082, 71509, 158389, 300363, 158908, 95627, 95141, 150910,
    163897, 28407, 1783, 151047, 147424, 260208, 116626, 200023, 208993, 81731, 308898, 197568,
    196581, 196002, 35069, 161422, 53851, 28179, 123233, 95401, 188384, 53747, 63308, 308913,
    117368, 2506, 54227, 71106, 29529, 2750, 63372, 272784, 71943, 95316, 112509, 39517, 107065,
    79723, 95333, 70505, 300283, 61719, 272347, 161529, 66991, 115919, 80454, 107267, 36072,
    127008, 193530, 143026, 308929, 152131, 308944, 50459, 288171, 113041, 308969, 101193, 4031,
    308990, 161921, 83086, 308998, 181312, 254948, 84520, 116886, 85642, 170807, 83301, 309012,
    125880, 3098, 50844, 65460, 16738, 241286, 130859, 195897, 300542, 158772, 170945, 200547,
    309030, 218092, 309049, 262171, 240496, 116528, 309064, 153598, 62094, 113574, 29260, 107963,
    300569, 38990, 30762, 189576, 42898, 294201, 158333, 236511, 294251, 54416, 130563, 236763,
    167408, 300439, 117625, 102034, 294575, 73408, 125851, 127885, 169273, 4242, 300501, 3185,
    205999, 66812, 222272, 260292, 188493, 206626, 309074, 255330, 67227, 170875, 31352, 301948,
    15462, 5479, 67266, 127124, 233905, 229577, 309098, 273181, 309119, 151810, 85709, 4689,
    85752, 260307, 168640, 164323, 45558, 309131, 286848, 105135, 218079, 40381, 55925, 309140,
    301980, 309162, 206690, 85062, 309168, 237168, 309193, 206713, 164701, 229824, 309215, 206734,
    309216, 178164, 56096, 294644, 17295, 132414, 175849, 83926, 36787, 147853, 84006, 309242,
    230024, 113508, 252966, 14675, 16200, 123485, 84200, 50353, 282608, 5162, 5262, 74119, 309262,
    128986, 85885, 32010, 32026, 309273, 273817, 113645, 309290, 290935, 177515, 86053, 309296,
    309326, 18603, 285557, 86437, 309335, 237399, 300836, 309352, 227027, 248291, 259108, 107590,
    309374, 309376, 309397, 300870, 244687, 309420, 309427, 234065, 133414, 309444, 309468,
    230502, 309486, 309492, 86881, 309507, 191134, 255117, 213556, 202151, 309522, 309548, 241524,
    309564, 309583, 309591, 244907, 118603, 182522, 309608, 57329, 227070, 240477, 309625, 224169,
    274624, 245051, 309643, 41522, 32463, 309660, 172067, 309673, 118925, 309694, 107621, 309704,
    68890, 309721, 309735, 296253, 191571, 309749, 292667, 300972, 191616, 309771, 309783, 309804,
    172373, 255368, 309815, 309830, 245380, 309854, 296620, 21426, 178484, 21452, 214568, 260243,
    309869, 203018, 196964, 275523, 309879, 309893, 302058, 225230, 309915, 309925, 309945,
    309966, 301138, 309981, 309995, 287589, 297203, 310009, 310028, 37290, 207586, 9138, 257492,
    69194, 310040, 62789, 257681, 310054, 68120, 310074, 310081, 310111]
private theorem eq23 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, -1, -1) (0, 1, 1)
  c23 = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [111283, 114813, 157734, 100628, 112225, 310115, 27223, 34741, 34673, 94291, 37619, 300209,
    217458, 266320, 293728, 104176, 69890, 27196, 48501, 64487, 310143, 27645, 107885, 26979,
    103125, 199573, 157886, 61612, 310144, 112142, 80356, 28390, 109445, 109415, 252766, 53690,
    248844, 39416, 94094, 268012, 95244, 71102, 838, 42740, 80308, 27830, 293980, 293984, 96195,
    29408, 170674, 189665, 260844, 52855, 1110, 35998, 150876, 161332, 1193, 260862, 34968, 94790,
    94804, 95206, 104387, 310173, 105301, 80743, 12137, 42653, 95130, 35953, 1513, 196124, 52878,
    96139, 68520, 112307, 71003, 158143, 95681, 116651, 64817, 12339, 101721, 139389, 310176,
    310203, 201049, 101378, 44879, 259277, 294680, 85498, 100910, 49879, 1567, 299324, 290028,
    48910, 150990, 1653, 199740, 35277, 294276, 130091, 68572, 147304, 294138, 40654, 211638,
    205737, 200098, 158985, 82848, 310214, 96293, 81870, 67135, 250274, 14864, 82957, 30908,
    180828, 44212, 40087, 54171, 236610, 43123, 294509, 218260, 95975, 102005, 243863, 294342,
    128933, 152449, 40959, 310236, 310240, 175967, 188557, 310258, 113422, 110299, 310284, 179939,
    47088, 310303, 226529, 137592, 248054, 84161, 223487, 113550, 206173, 310306, 208981, 144627,
    310335, 310337, 295453, 251061, 310358, 209779, 247356, 283074, 310369, 145636, 57207, 106196,
    6742, 253260, 32796, 260598, 231554, 310396, 155214, 297362, 310414, 43456, 77508]
private theorem eq24 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -1, -1) (0, 1, 1)
  c24 = m24 := by decide +kernel
private theorem sp24 : fastSparse 24 30 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [46, 267824, 111283, 114813, 157734, 100628, 100, 26694, 34661, 68231, 10361, 94459, 310430,
    94204, 124481, 193331, 198428, 129150, 157843, 49217, 48501, 64487, 157866, 106968, 310144,
    112142, 838, 42740, 150470, 79844, 111507, 177, 103089, 78899, 139971, 43861, 95101, 109259,
    52855, 288035, 150881, 1193, 29407, 29408, 294061, 170674, 42653, 125645, 161509, 1110, 1120,
    310436, 49606, 63703, 161332, 205826, 158143, 158291, 163709, 166947, 46981, 167223, 253589,
    104295, 139028, 260844, 64758, 128635, 150707, 129931, 95130, 1513, 95372, 196142, 96139,
    68520, 125777, 48953, 54022, 260862, 44100, 28729, 95695, 200809, 40582, 69407, 229327, 38187,
    253741, 12372, 201597, 139389, 310457, 310214, 81870, 49692, 71310, 30908, 242171, 44212,
    43123, 53038, 162121, 218261, 102005, 243863, 294343, 5413, 152449, 82668, 310236, 5451,
    166340, 310464, 310487, 16923, 310497, 117068, 84864, 143433, 195342, 55906, 131083, 83699,
    132249, 167237, 68758, 96981, 153362, 113408, 144627, 310523, 310529, 310547, 310575, 310589,
    295453, 310597, 310613, 310636, 148099, 310641, 310670, 310679]
private theorem eq25 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -3, -3) (0, 1, 1)
  c25 = m25 := by decide +kernel
private theorem sp25 : fastSparse 24 30 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [46, 111283, 157734, 100628, 100, 112225, 310115, 26694, 34413, 94459, 285429, 266320, 34673,
    49217, 293730, 310430, 366, 198428, 27196, 27645, 199573, 124481, 268012, 61612, 222298,
    157843, 199532, 157866, 211533, 310691, 109415, 26979, 109259, 310144, 129931, 71102, 1193,
    838, 111507, 103089, 78899, 104084, 310716, 310729, 129982, 42653, 80356, 95244, 158143, 1757,
    1243, 34968, 95206, 293980, 96195, 293223, 170674, 180828, 48501, 139971, 260844, 64758,
    129959, 128635, 299324, 282186, 52855, 125645, 1110, 310436, 196124, 288035, 196142, 112307,
    54022, 28729, 105301, 64817, 294138, 139389, 44212, 97747, 83444, 252874, 46981, 14579,
    253589, 1567, 268242, 95130, 290028, 35998, 95372, 96139, 205826, 61816, 158291, 284671,
    260862, 199740, 44100, 294276, 12339, 253741, 310457, 81870, 35576, 82962, 161882, 161897,
    30908, 71366, 177393, 163628, 40087, 310751, 43127, 294509, 53038, 212193, 102005, 226916,
    294343, 128933, 73639, 259277, 116979, 310753, 117068, 15582, 167223, 252901, 132249, 153362,
    113422, 254993, 38515, 84161, 206173, 74087, 67617, 208981, 310335, 295453, 293084, 310775,
    310369, 310788, 310679, 310801, 287854, 310830, 310836, 44410, 275212, 155214, 76420, 99457,
    8588, 310851]
private theorem eq26 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -1, -3) (0, 1, 1)
  c26 = m26 := by decide +kernel
private theorem sp26 : fastSparse 24 30 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [267824, 114813, 100628, 157734, 26694, 310115, 112225, 100, 48815, 10361, 94231, 217458, 94291,
    157843, 104176, 94204, 34944, 129150, 69890, 310143, 103125, 193331, 94094, 157886, 37720,
    49217, 79614, 106968, 211533, 310691, 109445, 107885, 43861, 112142, 52855, 95244, 48953,
    42740, 177, 103089, 78899, 298998, 53486, 205531, 97305, 80511, 42653, 71102, 28390, 158129,
    48620, 94790, 94804, 293984, 29408, 189665, 286901, 200098, 64487, 95101, 139028, 128635,
    35953, 95372, 49606, 52878, 150881, 161332, 150990, 158280, 1193, 158291, 95525, 260862,
    44100, 28729, 95681, 147304, 12339, 80743, 310214, 302342, 74401, 259405, 167223, 261768,
    104295, 260844, 100910, 64758, 11674, 125645, 115869, 1120, 1513, 150876, 196142, 48910,
    68520, 80400, 35277, 229327, 64817, 211638, 101310, 96293, 310879, 108392, 81870, 67384,
    71259, 188320, 193690, 30908, 242171, 310885, 44879, 212193, 218261, 95975, 212262, 243863,
    152453, 40929, 40959, 82668, 116979, 310236, 262099, 310464, 16923, 105595, 46981, 113356,
    195342, 5603, 110299, 310911, 97033, 179939, 310303, 85389, 144627, 310337, 293084, 310924,
    310931, 310950, 310613, 209779, 32261, 287854, 310968, 87334, 310978, 224527, 153894, 253260,
    310993, 276322]
private theorem eq27 : m23 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -3, -1) (0, 1, 1)
  c27 = m27 := by decide +kernel
private theorem sp27 : fastSparse 24 30 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 46, 267824, 93938, 43536, 111283, 114813, 93921, 9987, 100, 26694, 10014, 43564, 43600,
    43842, 63100, 78814, 311010, 242096, 34669, 68239, 205383, 161221, 10361, 94459, 103089,
    78899, 104325, 455, 157843, 49217, 259178, 311032, 252744, 239546, 100675, 235265, 157866,
    106968, 150470, 79844, 311048, 39370, 224, 10258, 217619, 39037, 112021, 311063, 139971,
    95101, 195806, 199456, 220364, 104558, 115402, 125512, 52616, 111546, 310144, 112142, 43861,
    109259, 308867, 229277, 158389, 95627, 95141, 28407, 39131, 64792, 193464, 281641, 253589,
    104295, 11131, 12294, 300357, 129931, 161509, 1417, 28349, 1120, 2299, 63703, 205826, 168479,
    112564, 163897, 48953, 187049, 101124, 260208, 308898, 311078, 260844, 70883, 196002, 11674,
    161422, 30712, 125645, 38111, 1110, 288035, 95372, 150881, 196142, 161332, 70618, 188384,
    61816, 63308, 160813, 158291, 260862, 311089, 252816, 311114, 223570, 159033, 29664, 12443,
    210978, 200280, 223340, 292958, 31352, 309162, 199717, 139028, 100910, 64758, 35069, 158371,
    53851, 80633, 1379, 45286, 151071, 158908, 310436, 49606, 150910, 43757, 189540, 95401, 53747,
    28557, 39659, 151047, 54022, 199740, 44100, 129905, 223123, 229327, 253741, 64977, 180462,
    45325, 101159, 49179, 29612, 308944, 188320, 294233, 49692, 71310, 294267, 308990, 82962,
    226786, 311129, 176949, 292895, 4076, 311146, 84418, 96661, 131639, 280801, 256087, 162119,
    218261, 84520, 45505, 85642, 193741, 189784, 113162, 125880, 5391, 65443, 294343, 3098, 5413,
    166033, 164597, 311160, 73621, 72503, 311168, 310226, 166340, 53112, 36511, 229526, 140446,
    310489, 30089, 105595, 72547, 15462, 84864, 127126, 4546, 309098, 46981, 273181, 194260,
    84931, 244342, 170961, 311184, 85752, 167223, 55906, 45556, 218079, 309140, 252901, 198161,
    132235, 167243, 152724, 68758, 15658, 85053, 159532, 113408, 310547, 311202, 311227, 311232,
    244462, 311253, 144844, 310589, 234035, 311273, 113932, 244687, 311282, 133488, 255117,
    295740, 177643, 311297, 311317, 311335, 311346, 311368, 256861, 311376, 248103, 311397,
    203651, 215894]
private theorem eq28 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, -3, -3) (0, 1, 1)
  c28 = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [29, 26591, 285429, 94231, 310430, 94204, 311418, 311432, 104273, 79535, 157734, 100628, 10290,
    157824, 115786, 28424, 4368, 36690, 27653, 163355, 52855, 95130, 68520, 1193, 95695, 311453,
    29408, 188316, 170674, 80702, 69023, 139389, 310214, 195663, 299364, 13110, 44212, 178013,
    112830, 67266, 113299, 163232, 311464, 68737, 280514, 147802, 168640, 152716, 310613, 237552,
    148099, 311474, 310641, 310679, 245380, 69194]
private theorem eq29 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -5, -5) (0, 1, 1)
  c29 = m29 := by decide +kernel
private theorem sp29 : fastSparse 24 30 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [49213, 29, 26591, 310430, 94204, 69897, 27191, 646, 205496, 115786, 28424, 178768, 101310,
    310214, 195663, 310879, 177393, 40066, 163628, 44212, 178013, 112830, 152716, 275232, 276414]
private theorem eq30 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -7, -7) (0, 1, 1)
  c30 = m30 := by decide +kernel
private theorem sp30 : fastSparse 24 30 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [49215, 26591, 34413, 100628, 79535, 310430, 63124, 48501, 69897, 27191, 45194, 34624, 163355,
    29260, 95130, 28424, 311497, 311507, 44212, 178013, 4368, 46972, 112830, 152716, 311525,
    245380, 275232, 187354]
private theorem eq31 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -5, -7) (0, 1, 1)
  c31 = m31 := by decide +kernel
private theorem sp31 : fastSparse 24 30 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [49213, 29, 48815, 157734, 104273, 94204, 157750, 64489, 69897, 27191, 150248, 78834, 27653,
    115786, 68520, 38990, 310214, 195663, 38225, 311547, 112830, 132270, 152716, 36690, 21284,
    276414, 311563, 69194]
private theorem eq32 : m28 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -7, -5) (0, 1, 1)
  c32 = m32 := by decide +kernel
private theorem sp32 : fastSparse 24 30 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [12, 46, 93938, 43536, 111283, 100628, 9987, 93921, 63124, 26694, 100, 34413, 242096, 78814,
    63100, 285429, 78899, 293730, 94061, 198428, 124481, 157843, 239546, 103025, 49217, 45171,
    45194, 68231, 94459, 205383, 267994, 310430, 161221, 366, 43665, 259178, 79262, 311573,
    111507, 10670, 210750, 10370, 157866, 10290, 285704, 150470, 94825, 104325, 311048, 94571,
    104558, 26979, 45818, 310144, 195806, 10749, 163897, 52616, 111546, 139971, 95101, 109259,
    70108, 179220, 42653, 95141, 112564, 293745, 48501, 310716, 308860, 229277, 1193, 28597, 1243,
    94946, 109477, 42719, 163355, 199532, 268242, 158389, 95627, 288035, 300283, 54022, 1757,
    187503, 70883, 1110, 158908, 35998, 196124, 123233, 63703, 205826, 187049, 210978, 253589,
    104295, 64758, 128635, 64792, 44746, 129982, 1403, 1417, 151071, 129951, 196142, 189540,
    193464, 188384, 115919, 38990, 220459, 308913, 196152, 260208, 116626, 200023, 188316, 294061,
    139389, 82962, 272784, 71943, 16296, 199717, 29260, 80082, 39517, 35069, 39131, 35930, 125645,
    95130, 70505, 310436, 35261, 95401, 63308, 158143, 160813, 158291, 284671, 260862, 311089,
    199740, 44100, 188260, 229327, 170674, 69023, 193530, 253741, 12372, 12777, 142941, 200098,
    311106, 72848, 13634, 101159, 223570, 201620, 187425, 272476, 161882, 311507, 30908, 177393,
    239811, 44212, 53038, 181312, 254948, 5391, 311597, 5413, 292958, 252874, 195897, 46981,
    309119, 200547, 105732, 14579, 38515, 220871, 74087, 62094, 150707, 53851, 95372, 96139,
    61719, 272347, 28557, 189636, 67084, 38187, 80773, 310457, 180462, 71142, 81870, 49179,
    308944, 13829, 71726, 49692, 311497, 71366, 241325, 161929, 310751, 43127, 212193, 280801,
    102005, 311601, 97770, 85642, 83301, 113162, 196555, 226916, 311619, 16680, 65447, 294343,
    226940, 50844, 259277, 310226, 105566, 115097, 112830, 72547, 67266, 117068, 127124, 4546,
    309098, 311464, 36586, 311637, 4689, 68737, 147802, 244342, 15582, 193789, 311653, 115151,
    96953, 137459, 218079, 189887, 55925, 309030, 309140, 83699, 252901, 190225, 144199, 132249,
    167237, 206690, 85053, 153362, 113422, 229824, 309215, 211054, 311664, 311688, 149096, 50353,
    282608, 5262, 309262, 74265, 310523, 181860, 310547, 311232, 144844, 311704, 311726, 285557,
    18698, 295453, 310775, 311736, 282964, 113932, 133368, 237552, 6236, 310641, 255117, 310679,
    241497, 19491, 133601, 254553, 145695, 41522, 118796, 311759, 182669, 191332, 191428, 311764,
    311790, 309704, 311335, 166889, 311793, 311525, 311819, 245380, 311836, 178484, 183762,
    311848, 311868, 75984, 89593, 311885, 309893, 283840, 215300, 311892, 106549, 301138, 76463,
    311904, 128354, 9165, 187354, 9313, 311931, 311948, 311563, 310851, 91525, 103974, 311958]
private theorem eq33 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, -1, -3) (0, 1, 1)
  c33 = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [310113, 80, 78799, 112108, 100796, 220084, 78819, 34673, 10351, 48512, 44551, 64156, 34434,
    169567, 177, 10048, 161806, 109198, 679, 46043, 27196, 61612, 646, 300300, 199395, 107808,
    140326, 310691, 293980, 180782, 80356, 34968, 109415, 1869, 34624, 26856, 104273, 79535,
    100976, 95004, 136439, 28108, 147424, 838, 293223, 68416, 253941, 65610, 95316, 269618,
    282186, 300363, 290028, 150910, 43757, 142811, 53747, 199767, 151047, 294276, 255692, 124946,
    294138, 12339, 241208, 29529, 13684, 308990, 13110, 40087, 131639, 127286, 128933, 82668,
    310753, 273181, 85752, 168640, 131083, 254993, 63794, 194343, 303073, 165897, 128986, 67617,
    32026, 311977, 309326, 300836, 309522, 21452, 311999, 312001, 310054]
private theorem eq34 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -1, -5) (0, 1, 1)
  c34 = m34 := by decide +kernel
private theorem sp34 : fastSparse 24 30 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [49215, 267824, 26591, 10014, 157772, 311010, 300300, 69897, 79844, 37619, 199456, 34669, 10258,
    112142, 34434, 79535, 160795, 290028, 53747, 61816, 28729, 72873, 71310, 4076, 131639, 15270,
    46972, 30089, 73775, 65608, 131083, 231304]
private theorem eq35 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -3, -7) (0, 1, 1)
  c35 = m35 := by decide +kernel
private theorem sp35 : fastSparse 24 30 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [49215, 157772, 10014, 112108, 80, 10048, 157757, 107808, 293980, 300300, 78799, 100796, 27196,
    64156, 679, 222251, 199395, 46043, 646, 10351, 34673, 37619, 34624, 34669, 34434, 95316,
    160795, 269618, 290028, 1523, 80356, 168479, 70618, 142811, 13684, 200146, 72873, 308990,
    40087, 194161, 126219, 16817, 65608, 131083, 152979, 144495, 131536, 303073, 67617, 312028,
    311999, 312042]
private theorem eq36 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -1, -7) (0, 1, 1)
  c36 = m36 := by decide +kernel
private theorem sp36 : fastSparse 24 30 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [267824, 43600, 10014, 112108, 34669, 48512, 169567, 311010, 106968, 115402, 311032, 104273,
    166947, 112142, 79844, 177, 10258, 628, 308867, 64606, 199456, 79535, 38111, 49606, 161332,
    168479, 199767, 1869, 71310, 13110, 180828, 125880, 65608, 100910, 95316, 158371, 107065,
    12294, 30712, 1379, 45286, 28349, 1120, 290028, 80356, 150910, 28407, 70618, 53747, 161362,
    28729, 147424, 308898, 312049, 299364, 38225, 188320, 308990, 4076, 196434, 131639, 15069,
    45505, 294783, 128933, 30089, 84864, 273181, 170961, 85752, 168640, 55906, 131083, 32026,
    311202, 244462, 310575, 310589, 312072, 310597, 309420, 148099, 295740, 309522, 177643,
    275212, 23149, 312091, 312099]
private theorem eq37 : m33 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -3, -5) (0, 1, 1)
  c37 = m37 := by decide +kernel
private theorem sp37 : fastSparse 24 30 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 267824, 93938, 43536, 114813, 157734, 93921, 9987, 157750, 100, 26694, 48815, 311010,
    63100, 78814, 94231, 103089, 104176, 123075, 129150, 193331, 252744, 49217, 34927, 157843,
    125133, 150248, 34661, 10361, 161221, 205383, 94204, 26856, 34944, 139343, 311032, 125196,
    12107, 177, 287964, 199516, 48512, 106968, 157824, 211478, 312123, 79844, 455, 39370, 52777,
    220364, 107885, 10596, 125567, 199456, 112142, 300363, 115402, 125512, 139971, 43861, 95101,
    308888, 312142, 12294, 95627, 158129, 64487, 125491, 179922, 53486, 308867, 272039, 97305,
    52855, 157953, 27653, 79614, 94855, 312144, 139028, 80511, 70505, 150881, 95141, 80400, 28407,
    300257, 11131, 161509, 1120, 28179, 150876, 52878, 150910, 161332, 311089, 252816, 253589,
    104295, 29260, 196002, 112509, 64794, 45286, 95372, 158241, 43757, 70569, 2299, 193466, 48620,
    79976, 44100, 28729, 95695, 29407, 80702, 308898, 197568, 196581, 97413, 54227, 13578, 71106,
    29529, 188320, 312166, 260844, 70881, 100910, 64758, 161422, 53851, 42653, 125645, 38111,
    115869, 1455, 49606, 300283, 68520, 66991, 53747, 281641, 158291, 38990, 151047, 280360,
    147424, 193515, 46259, 36072, 40582, 229327, 311453, 29408, 253741, 138774, 312049, 310214,
    310879, 81870, 38225, 67384, 104867, 46350, 3974, 29664, 176949, 200258, 200272, 38304,
    180828, 223340, 162121, 127103, 193741, 16738, 241286, 82668, 259405, 200438, 170945, 167223,
    40381, 261768, 262171, 116528, 241017, 97033, 85389, 107065, 1379, 95333, 1513, 196142, 95401,
    125777, 200809, 220411, 85598, 1914, 152139, 108392, 209457, 311547, 107340, 71310, 312183,
    308990, 311129, 30908, 242171, 4076, 128824, 44879, 83086, 218261, 218286, 45509, 212262,
    96769, 151657, 244042, 170807, 189784, 243863, 43171, 143352, 125880, 166033, 152453, 40929,
    116979, 310236, 222272, 310464, 36511, 188493, 206626, 310489, 16923, 61957, 105595, 291667,
    310497, 15462, 312193, 5479, 158772, 84891, 14525, 273181, 255937, 113299, 311464, 194260,
    113356, 73935, 200535, 147802, 311184, 85752, 211127, 152580, 260307, 168640, 195342, 45558,
    198161, 152716, 15708, 113408, 312219, 309216, 56096, 85211, 17295, 132414, 312230, 132646,
    217918, 31792, 312244, 144627, 290935, 123936, 311202, 312262, 244462, 310589, 18686, 310597,
    209741, 312283, 312299, 133297, 113891, 310613, 244687, 148099, 311474, 312318, 312330,
    295740, 288710, 312346, 32261, 254060, 57270, 182522, 145766, 312358, 254126, 312381, 312399,
    274624, 312412, 159710, 312425, 300972, 312433, 312454, 312470, 224702, 309815, 312495, 20978,
    311525, 195951, 195957, 21284, 312499, 312516, 312536, 119847, 310993, 106483, 173483, 311397,
    37290, 311563, 215874, 69194, 184581, 312555, 312562, 312590, 312602, 312608]
private theorem eq38 : m22 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, -3, -1) (0, 1, 1)
  c38 = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [112227, 66770, 34381, 109198, 128494, 42614, 44721, 94291, 49297, 10370, 243497, 148642,
    220096, 66397, 301746, 111507, 26924, 112108, 44005, 125529, 69890, 157886, 205496, 115890,
    27153, 140014, 11684, 211533, 293986, 300316, 28390, 94790, 109445, 62191, 78834, 267994,
    104273, 79535, 80082, 52894, 28581, 124610, 29310, 42740, 200770, 312631, 286901, 31544,
    199717, 158201, 35069, 299061, 151071, 158908, 48910, 158280, 163897, 80454, 12080, 3770,
    64817, 46736, 147304, 170126, 211638, 96293, 299364, 308944, 151206, 71943, 53038, 95975,
    167460, 73621, 262099, 67266, 309098, 143433, 218079, 5603, 178359, 178164, 218131, 312649,
    310911, 299596, 32010, 309296, 237355, 259108, 309376, 228595, 196964, 207586, 312669]
private theorem eq39 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -5, -1) (0, 1, 1)
  c39 = m39 := by decide +kernel
private theorem sp39 : fastSparse 24 30 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [49213, 46, 29, 43564, 48174, 242096, 115890, 27191, 150470, 300209, 195806, 224, 68239, 310144,
    220096, 104273, 128635, 35069, 11674, 48910, 208245, 180462, 49692, 62219, 73621, 143433,
    31544, 166061, 132235, 132270, 85092, 312682]
private theorem eq40 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -7, -3) (0, 1, 1)
  c40 = m40 := by decide +kernel
private theorem sp40 : fastSparse 24 30 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [46, 43842, 43564, 109198, 68239, 10370, 66397, 242096, 157866, 52616, 259178, 79535, 163709,
    310144, 150470, 111507, 224, 298928, 104273, 195806, 229277, 27914, 299061, 1110, 28349,
    310436, 160813, 62191, 200098, 299364, 49692, 85642, 31546, 268208, 128635, 80082, 35069,
    158389, 30712, 158908, 48910, 28390, 189540, 205826, 168479, 272347, 112564, 70618, 28557,
    80454, 199740, 129905, 260208, 180462, 30816, 308944, 82962, 311507, 13110, 239811, 95975,
    50717, 65443, 312703, 73621, 67266, 84864, 309098, 143433, 84931, 55906, 218079, 132235,
    312710, 310523, 310529, 310547, 311232, 144844, 259108, 311273, 309376, 113932, 310641,
    191134, 312733, 47369, 235043, 276322]
private theorem eq41 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -5, -3) (0, 1, 1)
  c41 = m41 := by decide +kernel
private theorem sp41 : fastSparse 24 30 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [49213, 48174, 43564, 109198, 66770, 301746, 63135, 140014, 115890, 293986, 34381, 128494,
    69890, 148642, 44005, 103145, 27153, 125529, 205496, 49297, 300209, 94291, 78834, 220096,
    68239, 158201, 30712, 28349, 48910, 49921, 28390, 80454, 208245, 12080, 96293, 308944, 62219,
    151206, 151344, 97673, 117475, 312739, 143433, 31544, 218141, 310911, 312766, 140989, 239921,
    312772, 215102, 312669]
private theorem eq42 : m38 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -7, -1) (0, 1, 1)
  c42 = m42 := by decide +kernel
private theorem sp42 : fastSparse 24 30 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [46, 111283, 43536, 100628, 108718, 9987, 34413, 80, 63100, 285429, 220084, 69709, 160723,
    78819, 199395, 34521, 66907, 266320, 26856, 124477, 285620, 27223, 27254, 37659, 34673,
    267994, 37619, 161314, 103025, 94009, 64156, 558, 293745, 94114, 312795, 27196, 61612, 212,
    46043, 104061, 101049, 94350, 109198, 69728, 42759, 48501, 10370, 10290, 239562, 249577,
    136253, 233552, 48185, 300190, 302492, 52681, 147203, 272150, 210775, 139971, 79286, 45818,
    49369, 229277, 10926, 66956, 303777, 169466, 179226, 312814, 79262, 115528, 303806, 70108,
    53808, 247836, 312821, 300283, 96139, 124922, 222007, 11851, 115804, 27830, 124506, 95206,
    217567, 187503, 39349, 104506, 299030, 242133, 125166, 115919, 838, 208729, 109415, 312836,
    80268, 293980, 80145, 196031, 180256, 193476, 107906, 300300, 49673, 108317, 79673, 252758,
    208714, 221064, 70505, 61816, 70835, 35998, 71102, 2299, 34968, 293942, 43934, 208822, 158389,
    123233, 45378, 35261, 169223, 299082, 1779, 5303, 199740, 260844, 104420, 49879, 282186,
    95130, 1110, 300569, 199717, 71509, 64872, 293917, 28108, 158111, 140326, 161529, 11523,
    12115, 160795, 195829, 39517, 268242, 150955, 158908, 28597, 35015, 196006, 107065, 80356,
    199748, 269618, 150707, 49581, 70704, 3777, 180782, 200023, 294138, 210964, 253741, 2506,
    304178, 268125, 71955, 300094, 40678, 312861, 291569, 290028, 151071, 312872, 170674, 304166,
    139379, 81113, 54303, 71657, 12872, 310203, 72906, 67162, 36280, 169704, 2131, 82957, 82962,
    52846, 302598, 272784, 312881, 38324, 14164, 272841, 12467, 143090, 181293, 255324, 13325,
    158670, 31077, 312907, 16730, 311597, 65456, 255751, 84988, 218412, 83743, 312918, 85405,
    131384, 312943, 153060, 105301, 303952, 294276, 301862, 222039, 130317, 96216, 180522, 12688,
    169863, 116684, 68416, 12762, 46786, 12779, 142941, 211748, 180465, 35315, 39929, 312947,
    179321, 28614, 42898, 294201, 187079, 69462, 300400, 177963, 151450, 29624, 63347, 285507,
    55645, 308990, 71366, 241325, 35605, 95848, 236610, 54526, 243659, 72047, 13261, 139052,
    200319, 149167, 250413, 38370, 169963, 287388, 126087, 308998, 164526, 159219, 228361, 312961,
    166842, 116877, 102005, 294334, 85642, 31221, 131807, 153198, 180938, 65371, 123407, 300477,
    300343, 223422, 3138, 262065, 139464, 139118, 5419, 236841, 123770, 74495, 131952, 159293,
    278167, 195897, 310753, 117022, 187187, 311653, 38413, 161998, 200547, 237165, 218092, 55979,
    312981, 301982, 313000, 131139, 313011, 313031, 167237, 206690, 301991, 15691, 40397, 261732,
    126368, 29210, 110349, 313043, 250580, 252967, 302574, 302582, 123485, 43315, 295075, 50353,
    62094, 278262, 130091, 69407, 45417, 12650, 299176, 193530, 206261, 185806, 300368, 300394,
    158333, 2793, 4031, 55662, 67176, 313059, 196536, 303637, 294509, 84435, 218228, 72287,
    254948, 229668, 84493, 167429, 50656, 236812, 50717, 83218, 84575, 152325, 189806, 300127,
    311619, 55759, 125851, 143944, 194161, 15196, 162200, 4173, 186429, 304793, 300484, 300501,
    40291, 244075, 140801, 105566, 313076, 68719, 16887, 36532, 313091, 151742, 180705, 180721,
    313109, 125983, 291668, 72547, 67266, 108058, 220833, 164323, 105135, 55925, 188531, 309030,
    170480, 105732, 161008, 151978, 144218, 167597, 313133, 311664, 170571, 105202, 63473, 311688,
    295002, 181187, 84190, 5262, 313138, 128986, 200135, 67135, 180607, 82904, 313161, 82060,
    82091, 107204, 199903, 2970, 13329, 43123, 300635, 102034, 190387, 211972, 4190, 255418,
    310240, 43241]
private theorem eq43c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [4642, 63405, 15526, 311464, 196635, 218079, 300661, 35754, 72669, 3580, 69427, 218557, 144642,
    284940, 137743, 313178, 313185, 313211, 295231, 300751, 86053, 132953, 288471, 248703, 177545,
    102433, 313223, 300811, 295404, 5751, 86437, 310575, 295453, 47243, 300836, 118535, 313238,
    148060, 249633, 313252, 98682, 98694, 313268, 313286, 251061, 244651, 311736, 305359, 19000,
    313296, 240460, 295557, 300878, 313316, 313333, 6162, 305412, 234086, 213434, 313346, 133490,
    86900, 313372, 295665, 295695, 313386, 230524, 182314, 313392, 213564, 313411, 198916, 19458,
    114077, 313430, 57207, 310830, 313452, 313470, 234253, 32478, 313480, 182750, 313498, 313511,
    313522, 251544, 172067, 313542, 251583, 313554, 6968, 306145, 119104, 191679, 313571, 313587,
    313601, 301002, 255370, 313628, 306273, 119304, 99050, 313640, 119408, 313657, 45637, 313678,
    313693, 119557, 313707, 313712, 32796, 313736, 109086, 313745, 313769, 313776, 256923, 58398,
    254207, 283605, 313804, 281178, 210134, 313811, 313834, 210169, 245557, 313854, 313865,
    313886, 183762, 22275, 43443, 22366, 231747, 120133, 120151, 311999, 313897, 215025, 313916,
    311868, 176908, 8124, 155100, 313930, 220691, 313949, 173469, 313963, 313981, 106496, 313991,
    314005, 173505, 314020, 314032, 314051, 302211, 120540, 283861, 314076, 90080, 314087, 120631,
    238084, 173663, 301125, 155437, 173701, 106579, 314101, 307032, 76463, 59446, 297132, 297219,
    299770, 314126, 173855, 314130, 314159, 8676, 45020, 314162, 23271, 312042, 90588, 128354,
    8786, 155615, 302078, 314179, 314207, 114593, 33519, 195070, 314208, 9056, 314224, 314246,
    314261, 215751, 314275, 90908, 195123, 297389, 91052, 47778, 62789, 314288, 193248, 179055,
    314308, 314321, 314337, 228797, 314364, 314375, 246400, 9771, 314397, 314412, 121761, 297809,
    297827, 301261, 279492, 125399, 121804, 314420, 314432, 100121, 121842, 297910, 314457,
    241976, 77926, 238647, 302258, 225880, 302278, 299892, 301359, 314479, 314492, 281314, 302295,
    314509, 175019, 314520, 129636, 314542, 314553, 249379, 257935, 238818, 257939, 122107,
    226043, 246720, 246757, 60777, 287886, 221903, 235922, 314570, 122199, 314580, 146598, 78350,
    314601, 25510, 122382, 308258, 60989, 314620, 314624, 298243, 314648, 139227, 314665, 308324,
    162900, 141732, 314677, 314702, 100283, 93002, 314710, 289859, 298424, 108672, 298469, 314734,
    314745, 93117, 314758, 138668, 298752, 314783, 66287, 233401, 314788, 302893, 314805, 258328,
    210677, 234963, 106916, 122923, 314822, 217434, 124352, 314834, 302986, 314855, 139287,
    314866, 314889, 298879, 168370]
private theorem eq43c450 : m43c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [26660, 34320, 69634, 9966, 58, 260650, 157757, 34500, 314903, 107784, 124447, 301597, 293730,
    34487, 208511, 26765, 125474, 69958, 193319, 157782, 142065, 104084, 44551, 66940, 69668,
    10048, 129743, 27153, 466, 103018, 239546, 63159, 44589, 293847, 111319, 10351, 10354, 112122,
    69872, 293831, 124451, 221345, 147423, 314921, 300232, 150492, 235403, 10574, 129982, 12019,
    189476, 42742, 293984, 94191, 128509, 142098, 94602, 94711, 70661, 95109, 48488, 43592, 66972,
    308860, 34735, 101526, 266513, 123126, 298998, 115408, 101582, 115813, 269908, 42670, 284624,
    95316, 101101, 11709, 293888, 28564, 44780, 54022, 293935, 34977, 53723, 879, 136421, 70468,
    39292, 80549, 196124, 111844, 66991, 44752, 115832, 80021, 299041, 188156, 35904, 97312, 1429,
    288035, 28179, 299022, 39560, 94790, 64087, 70236, 49862, 299324, 101057, 286837, 142811,
    70852, 101644, 42605, 188281, 180561, 130429, 72821, 294013, 72778, 40540, 209420, 95244,
    107963, 70544, 151010, 208765, 36019, 314929, 149044, 14733, 1918, 36217, 200955, 12808, 2601,
    253966, 294189, 67362, 147618, 181263, 301620, 101948, 226850, 4226, 244103, 140544, 67614,
    50409, 70866, 95010, 95417, 79654, 12174, 38990, 271391, 128748, 28727, 205897, 116049,
    116626, 223146, 292418, 30782, 314945, 268522, 314972, 178090, 302523, 314976, 54129, 187424,
    270753, 314995, 136976, 125808, 315009, 31031, 123361, 270919, 44879, 40206, 14440, 84545,
    83201, 170807, 55780, 83444, 72448, 97951, 16760, 116944, 31272, 170421, 149964, 241360,
    175967, 229570, 4546, 14518, 4636, 209291, 260307, 4851, 315028, 17215, 15708, 315049, 221436,
    14583, 262171, 123451, 294990, 29192, 63794, 144495, 85498, 123457, 200698, 206173, 294737,
    55577, 303073, 315068, 299058, 64792, 300363, 115925, 150856, 195359, 80237, 62124, 123277,
    111397, 239601, 96205, 12339, 250618, 261330, 206444, 116256, 209115, 261177, 13019, 299422,
    299442, 54412, 116308, 14906, 151331, 71951, 72017, 14957, 14233, 303198, 73092, 130238,
    138753, 262316, 286973, 140375, 218260, 178266, 241233, 187781, 112750, 117657, 127296, 50744,
    226639, 190375, 315079, 127621, 294342, 226939, 128942, 15229, 169273, 83532, 144026, 84777,
    255330, 180677, 16947, 304496, 117048, 117058, 212737, 127126, 211119, 41089, 142404, 105112,
    102210, 132140, 315100, 136876, 190421, 166399, 132204, 262152, 315118, 31605, 14595, 51169,
    96065, 302672, 109976, 315126, 29242, 44336, 305013, 153023, 153605, 98386, 41383, 86005,
    295263, 250894, 302696, 171555, 302178, 196804, 285539, 315145, 86487, 315161, 315182, 315191,
    315203, 315230, 315245, 305401, 315253, 253835, 310369, 315268, 315284, 171812, 295801,
    196277, 315302, 67719, 315324, 296101, 62628, 296138, 302772, 159739, 315330, 255481, 301022,
    187247, 315347, 253283, 75507, 21264, 7463, 21357, 296604, 315371, 192098, 315387, 166161,
    59134, 315404, 173279, 75839, 214996, 296944, 106549, 155453, 302816, 307339, 9181, 315411,
    301202, 310040, 297678, 160129, 297742, 265087, 286773, 77358, 315436, 100043, 210490, 225724,
    315442, 24685, 315458, 216459, 299834, 300153, 315476, 129305, 78092, 298043, 78169, 126786,
    308108, 52189, 315489, 122275, 185286, 315516, 78477, 315532, 238951, 298317, 269823, 233051,
    315549, 301506, 315562, 266125, 78566, 26450, 302967]
private theorem eq44 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [26591, 69611, 26, 52559, 26898, 160686, 217458, 266351, 169439, 290, 254643, 205406, 37933,
    100654, 94047, 104615, 27081, 10235, 293784, 303055, 853, 228042, 14484, 284670, 104218,
    303067, 209024, 294210, 40695, 36339, 5451, 201309, 250393, 315573, 287248, 44660, 39527,
    299119, 196088, 28407, 267671, 315594, 189660, 208856, 236744, 2558, 127514, 282490, 4007,
    81344, 104911, 303161, 82316, 302534, 142156, 315611, 4341, 15323, 130896, 31333, 108042,
    105613, 201284, 197705, 143679, 30551, 138850, 295022, 126596, 134014, 199032, 302807, 296972,
    306822, 315617, 315642, 134788, 315661, 278922, 285362, 254453]
private theorem eq45 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 24 30 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [26612, 315672, 93982, 290, 310422, 100654, 42529, 10468, 157843, 44575, 10165, 94061, 270381,
    45212, 161221, 68252, 175724, 392, 303764, 10235, 44638, 286883, 315695, 39428, 52616, 64043,
    64931, 205438, 42844, 27110, 753, 53696, 27785, 293784, 104273, 70073, 10647, 104615, 1052,
    198469, 49408, 315709, 94571, 129442, 29260, 42643, 1193, 11259, 229033, 150511, 2095, 315725,
    36339, 112801, 73527, 50939, 252788, 295043, 309131, 85062, 62380, 85543, 303835, 161493,
    28082, 34852, 129988, 158271, 163897, 272017, 80966, 112429, 29457, 101193, 304278, 286876,
    40177, 130681, 117625, 45334, 268658, 18009, 15317, 61954, 315742, 3349, 304523, 151943,
    113422, 69087, 143677, 5265, 126421, 149995, 18464, 315748, 315764, 315783, 315799, 248291,
    315821, 182436, 182669, 315832, 6934, 315841, 88075, 88246, 315864, 177658, 315884, 21178,
    315894, 210102, 260584, 22425, 168062, 315904, 99619, 315929, 315944, 315963, 122085, 156949,
    157144]
private theorem eq46 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 24 30 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [26591, 26, 315672, 52559, 100, 48216, 160686, 310422, 10468, 26898, 161221, 44638, 68252,
    303764, 44575, 34700, 38909, 260724, 286883, 39428, 94231, 270381, 315981, 268094, 42544,
    27110, 148674, 10647, 853, 303055, 315709, 35069, 196088, 249953, 294208, 82316, 4341, 164282,
    105613, 252788, 14484, 56020, 62380, 315573, 35969, 129988, 63293, 28407, 28557, 104218,
    193931, 189660, 112429, 114934, 282490, 13684, 84355, 2095, 81344, 315725, 199910, 303161,
    40695, 36339, 142156, 15323, 31329, 61954, 201284, 85763, 151943, 164713, 161618, 143677,
    138014, 126596, 134014, 57812, 315884, 32879, 176361, 315894, 315991, 260584, 88894, 192447,
    296972, 173322, 204284, 316010, 188072, 315661, 157144]
private theorem eq47 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 24 30 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [69611, 160686, 63084, 266351, 26898, 217458, 290, 100654, 94047, 329, 27785, 112108, 303764,
    10235, 129442, 70073, 10165, 285997, 37933, 165977, 70410, 94231, 27110, 228042, 316025,
    293784, 79405, 104615, 853, 49408, 303055, 161493, 35400, 35069, 34852, 158271, 163897,
    198465, 205741, 294210, 4007, 104911, 15034, 159267, 44298, 50939, 117735, 15449, 105832,
    287248, 303835, 35054, 269894, 299119, 150876, 28407, 268488, 236744, 29457, 151280, 2095,
    46847, 50153, 299495, 139426, 40191, 14345, 31164, 284833, 159239, 129189, 117625, 45334,
    55773, 127460, 16741, 212042, 18009, 31329, 30129, 126005, 294834, 161618, 294392, 143679,
    17679, 30551, 5105, 295022, 144627, 113645, 295203, 315748, 315764, 274096, 256181, 316036,
    126596, 315841, 302201, 199032, 32879, 302807, 296972, 316057, 316066, 23023, 99629, 316093,
    156724, 134540, 297997, 122085, 204540, 254453]
private theorem eq48 : m44 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 24 30 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [14, 157757, 78799, 63124, 93921, 93982, 310113, 293730, 161378, 42529, 157843, 10048, 510,
    43592, 161221, 68231, 64527, 45171, 64043, 69958, 239546, 392, 107808, 107008, 10468, 10153,
    38909, 100748, 310430, 111546, 94061, 63599, 27785, 68248, 107784, 205438, 34434, 52616,
    124451, 44638, 303764, 293763, 94825, 198428, 139062, 314921, 28298, 220350, 27410, 79811,
    100765, 115579, 310144, 195806, 94571, 45300, 315695, 259568, 27110, 303880, 308860, 199532,
    157866, 220375, 107110, 115741, 80021, 94946, 259216, 1407, 198469, 268094, 10351, 253589,
    303827, 104295, 95004, 80082, 28371, 189133, 222292, 210750, 176831, 39306, 288035, 100976,
    42723, 124605, 150856, 310436, 147409, 272347, 308913, 180587, 70883, 115758, 129982, 42643,
    10937, 35103, 1296, 196124, 111844, 79944, 158271, 1193, 163897, 272430, 54022, 196152,
    316108, 254672, 180337, 3843, 200098, 152131, 200146, 103632, 35576, 315028, 35069, 43918,
    254485, 64792, 136439, 28082, 1523, 80373, 1812, 64908, 188384, 142811, 28690, 158291, 1243,
    301787, 130284, 188412, 260208, 116626, 85596, 143018, 288057, 293223, 142834, 314945, 236493,
    2553, 280991, 258437, 178090, 226574, 82002, 316117, 187425, 82102, 14888, 151155, 50066,
    2269, 163399, 212193, 181312, 316134, 304331, 188337, 4142, 30056, 309098, 193789, 309131,
    132249, 85062, 137516, 304362, 159537, 41310, 117354, 161493, 294013, 95316, 38110, 129951,
    49633, 206227, 189540, 70573, 112307, 71003, 199767, 284671, 147250, 193931, 189636, 124946,
    239751, 12339, 163101, 52971, 13684, 81252, 13718, 126063, 176028, 272476, 169250, 2896,
    71951, 82316, 310751, 170749, 73255, 14380, 147665, 212249, 36474, 101997, 152288, 117604,
    127286, 261602, 178285, 102057, 304751, 83301, 268658, 316148, 226916, 316172, 301906, 304472,
    65139, 97975, 113177, 46954, 304481, 18009, 126219, 73639, 50939, 105008, 31272, 137376,
    201256, 304825, 127124, 46981, 167182, 35735, 84956, 105698, 229729, 304351, 96953, 3349,
    132140, 218097, 113422, 14583, 211054, 56217, 218157, 152946, 316187, 152979, 3606, 305013,
    273650, 303073, 74265, 273817, 316200, 305131, 18294, 86155, 316209, 141178, 316233, 311726,
    252995, 315799, 18698, 274116, 251033, 305290, 145114, 310775, 315182, 316245, 315213, 234067,
    6116, 243226, 206941, 316270, 292636, 316276, 244879, 305499, 19646, 36946, 305877, 305888,
    191332, 316297, 191428, 316311, 118941, 228589, 88075, 316333, 7052, 316351, 316353, 88246,
    316378, 309815, 187883, 177658, 38655, 256796, 316384, 58220, 316415, 47454, 7595, 210102,
    316419, 32999, 194824, 162583, 255253, 316446, 210227, 106408, 306691, 315404, 316454, 89482,
    120216, 316467, 311885, 309893, 311900, 312001, 316494, 301138, 106574, 316498, 243053, 90443,
    287406, 9165, 307339, 316518, 311931, 310851, 316533]
private theorem eq49 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [260650, 157772, 34500, 9966, 100654, 193319, 10165, 42844, 27153, 10235, 298994, 44589, 79043,
    189476, 69668, 42742, 111319, 104084, 44551, 39292, 115813, 34977, 70371, 150492, 69872,
    53723, 13533, 268012, 175724, 115408, 104273, 95244, 45762, 45212, 35038, 129988, 107963,
    79654, 12174, 266513, 149120, 46720, 30782, 112726, 73527, 179120, 72778, 80549, 97312, 68520,
    95417, 70852, 28564, 150924, 42670, 13487, 254919, 206284, 229389, 29529, 36217, 101318,
    168904, 127432, 299442, 294243, 250421, 129198, 83409, 187174, 66812, 170421, 147483, 316548,
    241360, 229570, 102210, 316572, 4851, 190421, 15708, 14595, 158835, 123455, 96065, 29192,
    67614, 309262, 98386, 165897, 250894, 196812, 295421, 56735, 316584, 315161, 316603, 310369,
    302027, 145529, 309522, 182436, 245059, 316609, 161081, 301022, 67790, 88429, 296604, 21546,
    75839, 285108, 297003, 22719, 106549, 173806, 316625, 99619, 316648, 316656, 315411, 297678,
    204284]
private theorem eq50 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 24 30 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [49215, 114812, 154, 100654, 63084, 100, 34500, 10014, 157772, 329, 78947, 111507, 34624,
    114841, 258405, 34977, 107832, 94683, 43580, 10235, 52703, 26979, 303759, 79043, 104273,
    42844, 112108, 53723, 115408, 27359, 11131, 129988, 112564, 44100, 211769, 96963, 45762,
    100796, 37729, 97312, 49905, 95141, 150924, 42670, 53038, 250421, 315742, 316572, 30216,
    83699, 166400, 14595, 166075, 312028]
private theorem eq51 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 24 30 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [49215, 114812, 34341, 100654, 34500, 329, 193319, 100, 157772, 9966, 100769, 114841, 42844,
    107832, 108785, 80320, 150492, 175724, 44589, 107181, 258405, 53723, 111507, 79043, 104273,
    69445, 129988, 80237, 44100, 249953, 316672, 115408, 112156, 11131, 108759, 72778, 95141,
    266468, 158275, 150924, 36217, 250049, 169910, 228344, 168904, 299443, 268595, 170421, 85752,
    316572, 144151, 4851, 190421, 158835, 123455, 206173, 98386, 166075, 299662, 67790, 88429,
    59207, 297003, 316656, 204284]
private theorem eq52 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 24 30 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [63084, 157772, 100654, 43580, 100, 152, 303759, 112108, 124481, 107832, 329, 242096, 298994,
    48512, 107181, 79043, 10235, 27153, 42742, 111507, 100796, 258405, 34977, 52703, 268012,
    104273, 169567, 80320, 136224, 104084, 44551, 142098, 311048, 10749, 150470, 45762, 111296,
    95141, 44100, 2358, 30908, 252874, 96963, 37729, 29260, 128635, 53851, 300363, 49905, 95627,
    107963, 12005, 196142, 28564, 187049, 285725, 303979, 13487, 116038, 254919, 2492, 200071,
    253941, 29529, 81870, 97527, 54151, 13110, 53038, 170250, 250421, 115046, 163198, 105478,
    316548, 310487, 241360, 55871, 85752, 144151, 152612, 30216, 83699, 15708, 14595, 158835,
    123451, 38515, 309262, 165897, 166075, 143737, 305108, 181856, 309326, 56735, 133368, 310369,
    213517, 309522, 20258, 301022, 312028, 21078, 67790, 249838, 214522, 225003, 197084, 106549,
    99619, 194925, 90800, 250080]
private theorem eq53 : m49 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 24 30 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [26591, 315672, 26612, 58, 9966, 100, 157757, 48216, 78799, 34500, 293730, 111546, 10468,
    208511, 139062, 43592, 310422, 63599, 45171, 161221, 64043, 157782, 68252, 10048, 48894,
    157843, 27153, 107784, 111319, 157866, 44589, 111507, 66940, 38815, 44575, 175724, 112116,
    27110, 466, 44638, 315981, 142065, 193319, 69668, 285634, 303764, 42742, 79731, 38909, 208675,
    70371, 125474, 63159, 69871, 148674, 112156, 753, 11186, 198428, 270381, 314921, 66972,
    104295, 94571, 12107, 150492, 70468, 115408, 142098, 286883, 300232, 42670, 303868, 259568,
    268094, 39428, 34718, 10351, 27410, 235403, 69872, 94602, 129988, 147423, 266513, 104397,
    53723, 10354, 10647, 64931, 54022, 112058, 27793, 315709, 48192, 97316, 111844, 28564, 44780,
    124559, 80551, 44660, 129982, 150856, 310436, 79944, 189540, 68520, 142811, 13533, 314972,
    28525, 42643, 35073, 1296, 124605, 150773, 63293, 107963, 80237, 286845, 1193, 272430, 299022,
    39560, 193931, 149044, 149120, 85596, 208211, 205907, 293223, 180337, 36217, 250049, 13718,
    54129, 294208, 63372, 14888, 151331, 294075, 123361, 164282, 149964, 61954, 252788, 127124,
    4546, 309131, 132140, 315028, 14583, 31605, 29192, 105823, 143677, 123457, 200698, 315573,
    161493, 294013, 72778, 43918, 64794, 209420, 35103, 1455, 1523, 196124, 288035, 70573, 64908,
    123524, 95417, 44752, 11259, 36029, 38990, 80966, 116049, 288057, 46720, 123277, 292418,
    124946, 314945, 112429, 81066, 1918, 180561, 13684, 126063, 168904, 39958, 116256, 261177,
    299422, 104883, 294251, 270898, 221159, 199863, 186701, 315725, 2269, 136976, 13152, 147618,
    286876, 36339, 123638, 280083, 292467, 67446, 316698, 270919, 310751, 36418, 143178, 110109,
    180873, 72297, 178266, 14438, 117604, 17870, 127286, 129198, 241233, 163198, 82550, 84545,
    107393, 151675, 45334, 178285, 117657, 316715, 107222, 201256, 315742, 309098, 46981, 41089,
    35735, 284892, 85752, 304343, 102210, 316572, 85763, 304523, 144159, 36616, 4851, 190421,
    262152, 153358, 15638, 151943, 132275, 137516, 15708, 62380, 69087, 158835, 51173, 123455,
    96065, 18115, 161618, 316187, 67614, 3606, 223059, 50322, 41310, 131446, 206173, 30575,
    303073, 208315, 316721, 153605, 98386, 165897, 316751, 110374, 86005, 295203, 149995, 171404,
    102403, 18464, 315748, 315182, 56874, 315203, 310371, 182436, 315302, 316760, 57670, 315324,
    296101, 62628, 315884, 187247, 315347, 67790, 21178, 259213, 32999, 260584, 316775, 120216,
    173322, 316789, 316812, 316817, 297003, 99296, 231907, 22719, 275947, 235070, 155315, 316494,
    316840, 316860, 307339, 276415, 316656, 315929, 219574, 204284, 156949, 25562, 315518, 238951,
    316878, 316895, 316899, 93068, 93135, 62939]
private theorem eq54 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [26660, 260650, 69634, 48165, 52559, 100831, 316917, 34487, 298994, 49862, 249953, 124447,
    94711, 80302, 56020, 94191, 195230, 95316, 11709, 112307, 79654, 271391, 188156, 150511,
    80717, 46292, 72821, 241360, 14484, 117048, 316939, 244103, 105112, 303055, 70661, 267663,
    35069, 300357, 35969, 1429, 101101, 66991, 189625, 80993, 223146, 30782, 29457, 314976, 13784,
    81953, 82135, 81344, 270753, 82316, 12540, 84777, 5461, 211119, 17215, 262171, 105187, 285441,
    315068, 164809, 250894, 19642, 138014, 57812, 296604, 315991, 192098, 316946, 22372, 315411,
    316974, 316010, 188072, 315661, 316977]
private theorem eq55 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 24 30 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [49215, 14, 34341, 93921, 52616, 157821, 34434, 63124, 27785, 93982, 100765, 161378, 107008,
    79043, 64527, 94061, 317001, 249953, 150511, 195806, 39306, 1407, 158271, 240996, 114841,
    107808, 267663, 39131, 69445, 12294, 112307, 150924, 128651, 228344, 299443, 82102, 82135,
    82316, 170749, 229729, 85062, 105187, 162583, 59207, 316467, 312001, 315411, 311931, 316533,
    317019]
private theorem eq56 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 24 30 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [34341, 48165, 52559, 34609, 100831, 114841, 52616, 93982, 68231, 157821, 316917, 34434, 27777,
    27306, 107808, 100765, 317001, 253604, 124447, 94061, 195806, 317039, 12294, 45238, 95342,
    317043, 249953, 310113, 195230, 49862, 79654, 271391, 301787, 150511, 80302, 1891, 254672,
    80717, 2553, 240996, 97681, 164557, 241360, 285441, 94191, 267663, 69445, 300357, 34883,
    35969, 101101, 28690, 150924, 1243, 70384, 180404, 189625, 130339, 30782, 270077, 46292,
    128651, 81921, 13784, 81953, 237078, 201042, 82135, 82316, 227810, 12540, 170749, 178974,
    181349, 40327, 30056, 14484, 316939, 105187, 260631, 315068, 218583, 316276, 57812, 286327,
    162583, 88875, 22372, 316467, 315411, 316533, 317019, 316010, 188072, 315661, 316977]
private theorem eq57 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 24 30 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [260650, 69634, 93921, 79043, 298994, 100831, 52616, 93982, 161378, 64527, 34487, 100765, 44611,
    27785, 34434, 34977, 124447, 94061, 195806, 94711, 158271, 229033, 249953, 70073, 112307,
    66991, 79654, 271391, 301787, 150511, 2553, 241360, 244103, 85062, 303835, 34735, 49862,
    35069, 69445, 300363, 28371, 101101, 28690, 188156, 70384, 116626, 30782, 169852, 206284,
    81953, 101193, 82135, 116735, 12540, 170749, 137093, 5461, 304496, 96953, 3349, 262171,
    105187, 317066, 126421, 250894, 317086, 316245, 253835, 145529, 316297, 315832, 296604,
    242208, 312001, 315411, 316533, 265087, 165606]
private theorem eq58 : m54 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 24 30 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [93938, 69634, 63084, 260650, 93982, 93921, 100654, 510, 293730, 64043, 10048, 63599, 268012,
    27153, 43594, 63159, 94061, 27785, 329, 161378, 239546, 104084, 112108, 103022, 10235, 161221,
    69958, 52616, 129743, 10165, 27110, 44551, 298998, 303764, 52799, 94711, 94602, 300224,
    124451, 221345, 317091, 46029, 45762, 115579, 27645, 220375, 70073, 100976, 147423, 42742,
    27410, 129982, 79811, 293767, 303880, 104273, 107110, 104615, 49408, 39428, 269908, 35138,
    107047, 150492, 169532, 310173, 136421, 70410, 95076, 39292, 34852, 158271, 66991, 115741,
    220359, 229033, 150403, 222292, 303835, 35069, 28371, 196124, 68520, 112307, 28690, 28564,
    39562, 80021, 272039, 240979, 310436, 107963, 142811, 112185, 198469, 65030, 100910, 299324,
    95244, 272347, 293878, 94790, 188281, 299229, 226850, 129959, 42723, 80549, 28082, 163897,
    101193, 63372, 46823, 294075, 142948, 304044, 147618, 81504, 301620, 101948, 270919, 130268,
    44879, 117604, 261602, 170807, 83301, 175967, 193789, 113422, 294737, 85543, 179120, 153598,
    309262, 117354, 161493, 95316, 29260, 115758, 300363, 269894, 188384, 38990, 128748, 42983,
    116626, 96205, 30782, 169854, 206284, 116144, 36217, 152131, 151280, 97535, 103632, 294243,
    54867, 187424, 71943, 254507, 129333, 50153, 168925, 97636, 130061, 138753, 310751, 40177,
    294758, 316134, 170270, 115046, 116886, 117625, 117646, 317116, 31232, 233753, 131872, 83446,
    294342, 4226, 212042, 83532, 41000, 250356, 66812, 117735, 5461, 241360, 252788, 304825,
    244090, 5479, 206024, 117068, 127124, 149247, 309098, 85752, 209291, 166399, 304530, 288126,
    206734, 67585, 63794, 5105, 282608, 303073, 208981, 64792, 150856, 28179, 61719, 63308,
    180503, 13487, 260084, 12339, 229389, 258437, 43017, 13621, 176028, 308944, 223184, 13831,
    311497, 4007, 299442, 169250, 13110, 116735, 196434, 136976, 73062, 14298, 116798, 116459,
    243819, 236763, 84448, 73255, 179464, 250421, 304404, 101997, 159239, 280110, 131770, 107437,
    302638, 73408, 127621, 301906, 169273, 18009, 50939, 205968, 255330, 15317, 16943, 304496,
    161970, 144091, 309131, 286848, 102210, 3349, 212382, 166060, 85062, 137516, 15708, 164701,
    14595, 294963, 123451, 117277, 29192, 144495, 294384, 131444, 206173, 5162, 5265, 153605,
    165897, 126421, 86333, 285557, 18747, 256181, 248291, 18870, 86487, 316245, 315213, 317132,
    244683, 209779, 300908, 295607, 310369, 201989, 145529, 295718, 309522, 295801, 316760, 67701,
    305877, 67719, 198947, 6742, 296138, 315832, 102593, 317146, 301022, 309815, 58103, 278307,
    21078, 67790, 75448, 199032, 21264, 317163, 317170, 249838, 47454, 32879, 296604, 214849,
    75708, 166161, 59134, 106408, 225003, 317187, 22427, 155214, 301100, 297003, 99296, 301112,
    242208, 225230, 309915, 306968, 301138, 297203, 99619, 90670, 9106, 220988, 177206, 310040,
    297678, 316533, 310414, 100041, 307852, 232570, 134089, 307898, 185074, 302107, 134540,
    315963, 317215, 25040, 301377, 235899, 25161, 78169, 317227, 126786, 42344, 317232, 292062,
    204404, 60793, 169105, 134829, 52189, 25425, 317253, 92714, 78477, 301500, 317279, 279001,
    233031, 169129, 233051, 277402, 308377, 25774, 301506, 233161, 185503, 302141, 93121, 61431,
    252695, 239397, 302918, 26450, 317292, 229019, 165837]
private theorem eq59 : m43 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [69611, 9966, 34320, 58, 64504, 34500, 26898, 266351, 107784, 94094, 152, 128509, 28045, 125495,
    69872, 217458, 129677, 142065, 94979, 27924, 69668, 252744, 66940, 285997, 293784, 10574,
    101526, 94628, 161806, 195806, 94047, 302152, 853, 79731, 123126, 94163, 44589, 53696, 70371,
    42605, 142098, 115832, 879, 115408, 40540, 288035, 115813, 12174, 299041, 39416, 97377,
    130429, 200955, 2095, 181263, 44298, 115925, 1429, 101582, 150876, 11709, 12019, 12080,
    188156, 109388, 180561, 46765, 299422, 123361, 14279, 218260, 14440, 83201, 131861, 128942,
    97951, 127478, 56373, 241286, 15449, 85498, 287248, 315068, 72778, 299058, 79723, 1523,
    151010, 95417, 28407, 293888, 208765, 70852, 80454, 52896, 160743, 64817, 314945, 12808,
    229306, 101795, 46847, 200194, 240995, 314995, 14957, 125808, 130238, 139426, 13380, 262316,
    286973, 15034, 14345, 140375, 127286, 129189, 241233, 187781, 239863, 45334, 17895, 302164,
    55780, 116919, 226939, 170421, 252891, 149964, 30129, 126005, 196217, 299302, 200698, 294402,
    143737, 144627, 113645, 274096, 317310, 315182, 206890, 315230, 253835, 189392, 296101,
    302201, 7463, 317324, 22719, 106549, 301154, 297682, 160129, 317332, 210490, 195982, 24685,
    299834, 297997, 240224, 298043, 298070, 298156, 317352, 185286, 254453, 78490]
private theorem eq60 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 24 30 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [14, 43580, 26694, 310115, 303759, 45171, 107008, 205438, 78899, 100748, 152, 42529, 10468,
    252744, 157843, 310430, 161806, 125491, 94628, 10153, 163758, 45300, 125529, 157866, 160743,
    52703, 139062, 94163, 128509, 466, 195806, 199532, 136224, 107784, 66972, 310144, 104295,
    308860, 94571, 80616, 288035, 1193, 28298, 39416, 80082, 95627, 301787, 180587, 198428,
    104325, 253589, 42643, 49633, 158291, 12080, 293223, 46765, 200146, 115979, 35576, 131639,
    252874, 98350, 70883, 1567, 254485, 53851, 115925, 136439, 1455, 129951, 12005, 1812, 64908,
    71003, 80454, 54022, 130284, 308913, 303979, 2358, 304147, 199822, 314945, 189665, 2492,
    112964, 2553, 310457, 200955, 226574, 81252, 2726, 95753, 108840, 72955, 30908, 286973,
    181312, 212249, 127286, 97770, 178285, 304751, 243357, 268658, 226916, 304448, 131861, 304472,
    46954, 73639, 170875, 14518, 55871, 65610, 84956, 96953, 132140, 30216, 315028, 96963, 132249,
    255952, 14583, 54718, 158835, 218157, 164802, 143737, 32026, 113645, 18440, 305183, 305290,
    310775, 315182, 206890, 234067, 206941, 317370, 315302, 287854, 36946, 191428, 256796, 21363,
    317384, 23618, 317396, 307339, 250080, 310054, 195982]
private theorem eq61 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 24 30 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [9966, 58, 157757, 270381, 34500, 139062, 45171, 310422, 10354, 128509, 45212, 205438, 136224,
    107784, 107008, 69668, 94094, 392, 293784, 10468, 44638, 293847, 115408, 285634, 314921,
    10574, 26765, 42529, 466, 69872, 10351, 195806, 235403, 44589, 142065, 66972, 302152, 45300,
    315695, 79731, 70371, 49531, 123126, 753, 129442, 34735, 288035, 879, 157843, 97312, 115813,
    266513, 42605, 272017, 142098, 40540, 28525, 42643, 189540, 95417, 53696, 160743, 205568,
    130429, 180587, 104295, 151010, 1193, 79654, 272430, 208765, 11259, 12174, 104604, 54022,
    188156, 293223, 200146, 140622, 123361, 212249, 14440, 127286, 113177, 31272, 14518, 55259,
    14583, 31605, 140544, 94571, 199532, 72778, 35904, 254485, 115925, 1523, 12019, 70573, 64908,
    123524, 71003, 36029, 70852, 101634, 28727, 301787, 314929, 80966, 314945, 254919, 112964,
    180561, 314972, 189717, 200955, 302523, 261161, 163399, 12540, 14279, 262316, 286973, 218260,
    178266, 112750, 45334, 178285, 268658, 128942, 229708, 170421, 149964, 41089, 4636, 295043,
    96953, 132140, 315028, 151943, 96963, 158835, 51173, 96065, 316187, 200698, 98386, 168967,
    317066, 282894, 305290, 315182, 206941, 253835, 302027, 315302, 182669, 305888, 189392,
    296101, 6934, 88246, 317414, 187247, 22719, 106549, 23618, 307339, 9181, 315411, 311931,
    315442, 317434, 51887, 280008, 299834, 298043, 122085, 165606, 188073, 185317, 298394, 317449,
    308474, 62939, 78750, 168362]
private theorem eq62 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 24 30 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [34320, 43580, 64508, 270381, 66770, 300209, 78814, 26898, 94047, 136224, 205383, 94163, 107008,
    152, 125529, 26739, 217458, 94094, 125495, 107836, 28045, 42544, 100748, 285997, 163758,
    94979, 52703, 42529, 69872, 27924, 252744, 157886, 107139, 66972, 195806, 37870, 235403,
    151047, 45300, 160743, 68356, 94571, 128612, 1429, 289957, 199456, 80616, 1513, 150876, 12080,
    48841, 301787, 148693, 293984, 39416, 45394, 39467, 80082, 40540, 136439, 12019, 1193, 293888,
    109388, 79766, 292460, 97377, 80743, 211721, 301802, 301828, 14279, 95975, 46954, 164802,
    28478, 79618, 115815, 1653, 71003, 70852, 104604, 80454, 28727, 29408, 199822, 101721, 189717,
    310457, 115979, 65305, 269612, 35652, 109557, 304078, 159155, 137032, 218260, 83200, 243357,
    131861, 56381, 170875, 85498, 153047, 170616, 1567, 254485, 79723, 28525, 28407, 53747,
    109445, 2358, 64817, 147304, 189665, 236744, 71106, 226574, 46808, 127432, 50459, 95753,
    179444, 312181, 14864, 164166, 304062, 40130, 13380, 116862, 129189, 83199, 15120, 17895,
    304448, 55780, 125891, 241286, 40959, 285748, 301948, 126005, 196217, 4637, 159438, 84956,
    304884, 201349, 317467, 188557, 30216, 96963, 305013, 143737, 32026, 144627, 273817, 113645,
    305183, 305290, 107590, 302027, 189392, 306218, 166894, 58156, 7463, 231741, 317476, 264281,
    22719, 302058, 306952, 301154, 307339, 9181, 297362, 33564, 9785, 195982, 297805, 315442,
    298156, 204597, 185286, 317496, 298352, 317511, 298394, 135440, 308554, 205151, 236040]
private theorem eq63 : m59 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 24 30 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [267824, 93938, 114813, 48124, 157734, 93921, 48815, 66770, 94231, 42614, 78814, 124447, 27265,
    217458, 34521, 66905, 27153, 44721, 267994, 94047, 38822, 34741, 69732, 10153, 300209, 26856,
    94291, 111312, 34927, 277815, 148642, 66320, 208, 125491, 409, 69890, 157886, 94118, 125529,
    52703, 157783, 112108, 107836, 27250, 94437, 64487, 48512, 157824, 293839, 95451, 161480,
    211431, 94542, 27394, 79456, 39240, 293847, 28045, 281557, 10596, 39288, 95101, 180210,
    293792, 308867, 161403, 53656, 68995, 27724, 308888, 254330, 125196, 312142, 64572, 11442,
    80190, 317527, 1513, 150856, 70505, 124933, 48841, 11186, 317544, 80308, 94804, 300257,
    217645, 39348, 317564, 42807, 129864, 299031, 112509, 109445, 42740, 109467, 158026, 286030,
    80268, 115890, 317583, 303843, 925, 107906, 293986, 235466, 236159, 39467, 248836, 94872,
    139990, 11674, 300283, 1417, 95244, 150876, 49633, 94790, 34852, 71068, 70852, 100910, 161493,
    71505, 53832, 279573, 140016, 1455, 28179, 28407, 107963, 68520, 161332, 158280, 1653, 267670,
    260862, 95457, 11684, 79723, 124605, 52894, 112298, 1783, 1807, 151047, 272039, 150910, 80400,
    49721, 66991, 208245, 158913, 95431, 128726, 28390, 272347, 188388, 71013, 79618, 125777,
    299023, 12080, 229327, 117368, 304128, 236431, 81686, 147304, 299187, 300316, 196581, 286211,
    211901, 101948, 259188, 82495, 48910, 43757, 95681, 148987, 96216, 29408, 143050, 71106,
    221128, 37948, 67135, 188320, 72906, 82881, 252856, 28922, 169704, 201049, 13035, 317594,
    17773, 66453, 235547, 267039, 130476, 236462, 317615, 66528, 95921, 159155, 211915, 200358,
    81594, 308994, 218229, 261960, 127103, 313076, 140846, 180705, 118126, 303290, 317617, 171098,
    208227, 303952, 254472, 193513, 46259, 200770, 222037, 112590, 292418, 304166, 236744, 169861,
    189695, 80743, 46786, 211638, 301876, 82848, 206311, 226570, 108392, 209471, 308944, 294303,
    206449, 317633, 95753, 82904, 178122, 159093, 255892, 294251, 45490, 54416, 228193, 44203,
    12456, 268305, 5350, 240995, 71931, 209550, 142949, 129333, 29008, 66511, 149021, 168925,
    49710, 258508, 96643, 304301, 317657, 233717, 131615, 226616, 228237, 73202, 181339, 170250,
    304396, 162121, 176092, 109824, 160963, 188453, 83199, 222900, 229913, 317677, 304423, 243357,
    73388, 3071, 243863, 55788, 125880, 317683, 162184, 194187, 3105, 65460, 50864, 144006, 41033,
    109857, 222272, 16885, 137377, 317701, 310487, 218038, 16929, 301948, 300542, 294617, 127111,
    200495, 55871, 170945, 167516, 200535, 304865, 151916, 262171, 5603, 116528, 144296, 17295,
    181553, 35773, 303200, 303224, 36787, 179117, 230025, 14650, 317714, 105796, 317731, 317751,
    36072, 223146, 64137, 208856, 201597, 205737, 229306, 223162, 114977, 81228, 113041, 116283,
    236511, 166332, 72978, 167096, 73079, 217721, 140625, 304715, 179087, 140374, 300439, 16527,
    299514, 117625, 84538, 83165, 96769, 117644, 212284, 312739, 190109, 317767, 149180, 126141,
    198606, 294783, 250658, 84665, 55827, 241274, 255750, 56381, 241286, 40959, 317789, 317807,
    69247, 139480, 50184, 229552, 164290, 200438, 5479, 31425, 158772, 233905, 149247, 85709,
    105112, 168640, 190230, 170093, 198161, 67553, 31564, 83743, 300547, 3451, 301989, 294893,
    30275, 15708, 18038, 312918, 178164, 30316, 56096, 190292, 294957, 15968, 137551, 132646,
    217918, 317820, 304981, 222600, 28829, 116230, 179337, 303984, 151450, 49771, 189741, 82957,
    293253, 244211, 317832, 14380, 241238, 73329, 73408, 152449, 18009, 130920, 196217]
private theorem eq64c0 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [273181, 137431, 206671, 55204, 147802, 301952, 310258, 63467, 206796, 304963, 109965, 305058,
    317855, 317866, 250777, 317876, 132792, 305080, 85941, 32010, 144627, 177515, 310529, 295154,
    197737, 300757, 32073, 282841, 44385, 190863, 291399, 259095, 18603, 295345, 258529, 317903,
    5717, 133196, 5808, 290354, 218705, 145059, 313268, 251061, 310924, 313296, 213343, 244662,
    201841, 300878, 249026, 317912, 19086, 317928, 300886, 317950, 295619, 295645, 251216, 311280,
    86792, 145414, 317952, 305444, 19366, 317975, 213564, 87040, 32213, 213581, 317994, 19458,
    305577, 312346, 313430, 114116, 57207, 318000, 318026, 57329, 240536, 223909, 57384, 295980,
    318047, 211244, 145962, 146012, 202494, 318050, 245148, 187705, 312772, 318066, 312412, 20561,
    87788, 110636, 302042, 318081, 318097, 318112, 214244, 296285, 306086, 198978, 74875, 296355,
    248395, 230984, 312433, 128059, 75005, 313554, 318133, 255461, 318150, 254157, 318174, 288951,
    318190, 154097, 119235, 253206, 110674, 318193, 318217, 318231, 183049, 318255, 318258,
    318275, 227313, 227343, 313678, 231202, 296531, 32749, 318301, 197321, 317170, 249838, 254184,
    231312, 318317, 154369, 318335, 88651, 51377, 318336, 172670, 318355, 318383, 172946, 58802,
    231641, 224928, 224949, 173091, 318387, 318413, 309879, 318418, 257180, 318435, 192342, 59056,
    173394, 306867, 318458, 173496, 318474, 318494, 301112, 302056, 302397, 128209, 99377, 299730,
    318499, 22874, 306979, 318525, 90080, 76764, 248139, 318535, 318552, 203460, 318564, 318577,
    289415, 33486, 318601, 318620, 203581, 318626, 318651, 169040, 9103, 203694, 297362, 318662,
    107703, 318677, 318691, 195143, 307403, 91052, 318712, 318722, 23950, 318738, 312590, 215995,
    318755, 318782, 106647, 318793, 312669, 318812, 210833, 318817, 174459, 197260, 312608,
    259681, 301241, 318841, 318850, 148385, 297805, 77520, 297809, 77584, 318875, 187990, 257775,
    318889, 318906, 302421, 281968, 24877, 160206, 301325, 302432, 302452, 299860, 252293, 77898,
    77946, 318916, 318939, 298043, 25056, 25092, 318946, 134726, 298110, 232801, 259023, 257939,
    318965, 259994, 69312, 60779, 242071, 141590, 277198, 301395, 284381, 318976, 66757, 318996,
    60936, 319019, 92714, 204663, 319034, 302122, 42421, 106766, 319046, 298317, 138450, 308412,
    319059, 234816, 319080, 298352, 141751, 319096, 146816, 169370, 319115, 298469, 302141,
    301580, 34100, 319129, 298493, 319148, 319157, 122501, 111200, 319180, 303592, 242731, 319198,
    247652, 319208, 319225, 252657, 319238, 141851, 66231, 319258, 61303, 210638, 303631, 319268,
    138646, 205090, 319293, 34221]
private theorem eq64c450 : m64c0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [9974, 69634, 34320, 160684, 38776, 34500, 63135, 260650, 78869, 199366, 69709, 48831, 104176,
    109173, 27085, 169439, 208464, 128532, 35177, 101048, 79151, 298998, 243497, 37614, 301746,
    205414, 285997, 199395, 107840, 64504, 252744, 26773, 38879, 52681, 161317, 49297, 94448,
    293784, 79038, 136245, 27777, 94979, 28381, 37963, 37870, 43964, 160773, 109308, 101057,
    48620, 199210, 836, 293982, 37665, 66383, 53612, 70073, 27924, 105255, 28711, 115690, 154,
    104126, 179922, 45857, 217476, 266531, 302308, 104084, 94466, 80551, 269894, 1644, 269964,
    289938, 79694, 139028, 68486, 72770, 70815, 195359, 80454, 148693, 319297, 319321, 69379,
    80055, 319338, 79282, 61754, 39517, 290976, 270038, 52878, 115813, 103239, 79731, 43826,
    35400, 49580, 150881, 123233, 44087, 303698, 12066, 34968, 107257, 125182, 104736, 293942,
    158201, 70971, 12019, 150990, 103380, 49407, 107295, 142995, 54219, 109527, 61696, 139359,
    39841, 29266, 71102, 300569, 293886, 293896, 150766, 104623, 125679, 189636, 97377, 36134,
    115008, 101372, 104911, 242155, 166281, 13147, 195866, 300094, 164166, 136976, 301613, 294096,
    116832, 294629, 319351, 206802, 319360, 53981, 29260, 128629, 115758, 28500, 35948, 12235,
    46124, 112544, 105278, 268488, 104627, 292460, 299176, 12688, 303667, 197568, 142875, 271491,
    158305, 104866, 237059, 255634, 107352, 303161, 250149, 123331, 136693, 139426, 158675,
    226850, 36418, 50650, 131682, 302333, 302340, 294326, 83301, 319379, 301907, 72420, 259277,
    44316, 259401, 105566, 316715, 111662, 195897, 30129, 200422, 211021, 5529, 4689, 304846,
    115140, 311184, 309120, 188557, 212382, 200587, 139134, 319402, 319410, 218131, 15895, 144367,
    171087, 149316, 179939, 294680, 209701, 117216, 299596, 239921, 206142, 294047, 124922, 11709,
    193464, 163897, 199760, 158935, 64817, 294158, 266719, 243619, 239751, 189665, 29521, 13752,
    123569, 267966, 169910, 54124, 151280, 319433, 218219, 211817, 212162, 261344, 299438, 319448,
    300611, 29788, 247686, 137020, 228219, 130051, 164255, 236763, 116862, 113135, 218260, 218281,
    95980, 159239, 85626, 115069, 187781, 256066, 319461, 40213, 190375, 211971, 116508, 319480,
    294342, 300485, 105518, 130847, 130871, 118065, 55116, 147498, 105613, 83598, 181463, 143406,
    108058, 139518, 50992, 188518, 55168, 195328, 17130, 295043, 45556, 319501, 67539, 295057,
    304530, 149287, 50248, 152027, 309168, 319515, 319532, 117169, 143627, 294660, 181726, 226520,
    294718, 226703, 98318, 303311, 319543, 144601, 319559, 290957, 319574, 149996, 319585, 303318,
    98592, 133137, 319611, 18617, 319620, 220887, 218747, 319638, 145222, 86598, 209777, 6281,
    218827, 197879, 86975, 319660, 319665, 319685, 319708, 319718, 295960, 141303, 224046, 319733,
    312423, 303379, 303406, 301068, 309830, 253661, 306373, 21379, 306521, 319752, 119792, 319774,
    119809, 192231, 296748, 319779, 207516, 301100, 243014, 319803, 90137, 319808, 238441, 192848,
    174041, 297282, 203627, 319837, 297353, 219534, 106609, 189069, 210397, 166694, 297522,
    297549, 227533, 60412, 319843, 319870, 307886, 300192, 297899, 100121, 319886, 92091, 319894,
    42216, 300171, 52025, 319904, 292782, 246703, 319920, 319940, 252467, 204540, 298243, 269793,
    319957, 111785, 319968, 319986, 320003, 106808, 157325, 301555, 320031, 303552, 303573, 61252,
    100431]
private theorem eq65 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [29, 93897, 26584, 195213, 42544, 9964, 266320, 27069, 26765, 34640, 42945, 94252, 79919, 63084,
    124477, 294005, 208507, 329, 112122, 64557, 243575, 27848, 85018, 115868, 39048, 303721,
    112402, 71804, 320033, 302613, 162015, 267131, 96981, 293534, 31723, 104421, 158389, 150970,
    115773, 49962, 37973, 320056, 303980, 12650, 180522, 299342, 252782, 302523, 320066, 294189,
    81321, 239800, 226808, 14137, 43118, 303172, 218347, 166399, 320094, 108087, 107544, 320103,
    320121, 209330, 46592, 209356, 206745, 83985, 242540, 299608, 119720, 58819, 215798, 307448,
    303445, 297486, 290748, 298347, 279016, 146755, 320138]
private theorem eq66 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 24 30 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [53382, 100618, 43580, 34640, 94196, 63084, 78947, 27110, 49217, 136221, 293767, 123075, 104079,
    27102, 205383, 126942, 26834, 94326, 68342, 329, 38944, 28317, 129809, 79766, 115402, 142037,
    272081, 348, 93998, 10468, 27359, 111522, 124459, 112122, 79535, 48873, 94711, 294005, 44642,
    150407, 45266, 320147, 52777, 39104, 52855, 37881, 158129, 38990, 139371, 109389, 178831,
    206429, 320033, 170761, 162099, 248261, 301934, 260292, 212737, 229577, 159476, 304953,
    103193, 1277, 300363, 109994, 28688, 208822, 5303, 205631, 243315, 136543, 197556, 288171,
    109758, 152212, 300635, 72352, 320168, 125851, 190123, 127651, 310236, 147773, 113253, 66585,
    236887, 320188, 144192, 320121, 186607, 83987, 85885, 85907, 320201, 320218, 320233, 320254,
    139626, 302181, 320267, 145162, 320282, 312399, 305997, 41648, 320290, 320315, 109114, 22692,
    76313, 320324, 320339, 320362, 168084, 210340, 291972, 111028, 320370, 204089, 91815, 320393,
    246602, 141654, 62923]
private theorem eq67 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 24 30 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [93897, 9964, 100654, 27069, 42544, 266320, 34640, 63084, 124477, 10235, 124459, 109198, 68342,
    329, 39104, 94711, 293767, 129743, 79919, 217595, 95076, 285429, 10468, 27848, 142091, 112122,
    298975, 294005, 243575, 45266, 64557, 1277, 300363, 53747, 208822, 5303, 39562, 150403,
    130095, 294189, 81321, 71804, 170761, 163432, 261969, 294600, 4875, 85029, 293534, 117190,
    103193, 158389, 35998, 115773, 124524, 269908, 243315, 180522, 268522, 206429, 30877, 299442,
    299461, 125808, 54571, 300635, 181319, 179464, 170294, 16607, 320168, 127621, 140711, 125851,
    140387, 165986, 98027, 127661, 41152, 4851, 131127, 108083, 46592, 206745, 30367, 132513,
    83985, 132636, 294366, 144622, 320411, 320218, 139626, 133121, 295453, 227027, 320426, 299606,
    305997, 98961, 249799, 245244, 320447, 198027, 320339, 301169, 215798, 303445, 297486, 91815,
    297966, 297983, 299942, 298347, 301506]
private theorem eq68 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 24 30 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [29, 26584, 100618, 195213, 26694, 48458, 9964, 94196, 27110, 42544, 205383, 38944, 126942,
    68342, 136221, 49294, 64527, 129718, 28317, 79766, 285429, 104079, 447, 169568, 26898, 10468,
    115488, 48873, 243575, 320147, 64557, 150970, 53745, 291475, 252782, 71806, 301934, 250678,
    159476, 85018, 166399, 320103, 181112, 31723, 158389, 1379, 39549, 198159, 109994, 39048,
    81652, 136543, 299342, 320457, 302523, 178831, 320468, 320066, 206429, 167057, 151206, 226808,
    43118, 320033, 302613, 272923, 113253, 241137, 320090, 108083, 144192, 320121, 83985, 132636,
    320492, 320502, 242540, 299608, 231628, 320362, 23404, 320517, 192891, 210340, 301169, 320370,
    246216, 297486, 320541, 141654, 146755, 289878, 320548]
private theorem eq69 : m65 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 24 30 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [12, 63135, 34381, 157750, 9987, 43580, 112227, 104176, 107008, 78947, 49217, 301746, 100700,
    152, 34661, 205383, 38909, 142037, 125133, 128532, 252744, 94326, 140014, 161378, 27110,
    37659, 64527, 163758, 125512, 94204, 208641, 123075, 124459, 126938, 199366, 348, 220096,
    115402, 27777, 38944, 68342, 10161, 312123, 129150, 34468, 37963, 45300, 303868, 301772,
    115741, 303759, 138725, 52777, 199456, 112142, 28298, 129809, 291314, 10468, 179922, 79614,
    39306, 106968, 11476, 100917, 79811, 103239, 312144, 100866, 70573, 169568, 150407, 49297,
    253589, 104295, 103185, 147409, 29310, 147424, 37720, 107139, 287964, 303880, 320573, 150881,
    107065, 28381, 49606, 158111, 124922, 124610, 268129, 69221, 54227, 139028, 242860, 1277,
    52855, 300363, 270038, 320586, 52878, 29293, 11026, 61739, 158129, 48620, 311089, 128748,
    29325, 109650, 147283, 220478, 13578, 193690, 82002, 151344, 161921, 180828, 200422, 97305,
    196002, 158201, 28080, 125645, 28214, 35214, 35239, 49921, 193466, 53747, 28688, 28581,
    115712, 286167, 112185, 217935, 303979, 29388, 104627, 286901, 67086, 54776, 282395, 308898,
    197568, 320606, 189726, 112645, 71231, 71633, 320608, 320628, 320650, 168887, 103632, 104867,
    107352, 95852, 109725, 71911, 170284, 196617, 244319, 320660, 16738, 116979, 260292, 48654,
    16923, 229577, 73935, 85752, 218106, 65684, 55408, 320687, 220852, 299061, 12137, 115869,
    45286, 1407, 35953, 70835, 70529, 158241, 160812, 5303, 104623, 80454, 111397, 64817, 46736,
    1914, 116144, 320457, 29529, 252782, 286946, 250240, 46350, 82125, 13070, 81369, 151206,
    35590, 293508, 81391, 97673, 310885, 300635, 170761, 220520, 217987, 261909, 320699, 143185,
    36474, 212262, 131774, 83200, 72352, 170807, 152342, 244251, 131823, 304781, 167460, 131872,
    262354, 105478, 127343, 140411, 304472, 97923, 4190, 40929, 4303, 300517, 259405, 310236,
    30051, 4525, 84891, 55155, 139518, 236887, 159438, 85728, 201333, 98076, 167223, 45558,
    144187, 313010, 132314, 320706, 319402, 153404, 218141, 85211, 143627, 144408, 140989, 320721,
    31792, 117255, 38501, 132684, 85892, 273722, 295111, 312244, 320201, 212909, 123936, 133044,
    137847, 320751, 320757, 320776, 237399, 320790, 305269, 320812, 305369, 206909, 320822,
    320844, 287566, 182280, 19327, 309505, 237622, 319679, 320855, 319708, 87128, 32261, 320869,
    57247, 145766, 320891, 312358, 202583, 305810, 242048, 32588, 291069, 182908, 320899, 300972,
    306128, 312462, 228595, 320924, 309815, 312495, 320929, 195957, 251784, 306373, 312499,
    320951, 310993, 22692, 320968, 309893, 128173, 320979, 321007, 306942, 76313, 321023, 321031,
    307141, 192730, 23461, 321041, 168084, 160041, 307264, 321057, 321074, 111028, 321089, 297394,
    321116, 186565, 321126, 321144, 211348, 307530, 307537, 121393, 319870, 232380]
private theorem eq70 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [34500, 48174, 260650, 160684, 63084, 35177, 293767, 93998, 199395, 329, 104080, 38879, 27297,
    199210, 205414, 836, 298998, 161317, 243497, 79282, 80551, 70353, 43954, 69379, 79024, 319321,
    28769, 94094, 26834, 94466, 79535, 71102, 27102, 136224, 28500, 46124, 300569, 109994, 70640,
    266531, 292460, 170130, 206290, 248261, 189844, 229854, 103502, 293942, 68486, 12235, 95130,
    115815, 293896, 303698, 269964, 35470, 270063, 44117, 136669, 151280, 294193, 54378, 321162,
    13044, 242155, 71943, 165859, 140716, 73495, 118065, 105566, 181463, 30129, 55168, 181070,
    309120, 212382, 221113, 30262, 200587, 206734, 113428, 309216, 319532, 178359, 226703, 97089,
    209701, 319360, 206134, 319559, 218534, 221517, 45619, 319582, 98592, 145162, 309376, 249051,
    209777, 302009, 57081, 321169, 305997, 321199, 74832, 312423, 161113, 301053, 253661, 321206,
    231278, 231630, 207516, 301100, 76283, 321219, 307224, 297282, 321235, 321260, 156294, 227533]
private theorem eq71 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 24 30 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [49213, 111282, 43592, 63084, 100654, 26694, 260650, 43564, 48174, 10235, 42529, 78834, 177,
    53435, 185735, 69379, 94346, 150441, 93982, 329, 104061, 107885, 100765, 27297, 79535, 93998,
    109198, 319321, 94466, 753, 64758, 12294, 109994, 187049, 48347, 132001, 128494, 136224,
    303811, 103502, 95627, 123251, 303698, 269964, 73495, 82668, 118065, 16866, 310497, 244090,
    181070, 320188, 229989, 215102]
private theorem eq72 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 24 30 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [100654, 48174, 63084, 93982, 26694, 43594, 100765, 109198, 193331, 94346, 311010, 10235, 10370,
    104080, 27297, 26735, 329, 199395, 836, 177, 128494, 185735, 69379, 104061, 94094, 79535,
    66397, 27682, 45762, 298998, 243497, 53612, 39370, 125567, 79844, 136224, 293198, 64758,
    95627, 97428, 81870, 132001, 261768, 303811, 68486, 11131, 196101, 95372, 300569, 95141,
    123251, 95401, 163897, 38990, 28729, 44117, 321278, 81637, 312631, 303908, 46303, 136669,
    2553, 299364, 28869, 321285, 30908, 71943, 117604, 236820, 17948, 73495, 139464, 82668,
    118065, 105566, 310497, 244090, 159382, 309098, 321301, 38413, 212382, 30262, 167237, 309216,
    178359, 229989, 85191, 97089, 209701, 85389, 221517, 309296, 18686, 305258, 309376, 251151,
    209777, 312330, 32368, 305997, 87763, 312423, 306270, 321326, 306654, 215102, 301100, 240168,
    314224, 260412, 321260, 321337]
private theorem eq73 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 24 30 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [49213, 111282, 166775, 63084, 260650, 10235, 35177, 26694, 48174, 160684, 10067, 53435, 93998,
    94346, 27443, 43954, 27682, 26834, 38879, 26735, 185735, 319321, 177, 27297, 79535, 64758,
    294047, 109994, 66999, 291475, 321346, 94466, 193454, 103502, 282177, 1610, 95627, 293896,
    187049, 64389, 151281, 321162, 116308, 2168, 242155, 321363, 189857, 181463, 30129, 309098,
    321301, 181070, 200587, 319532, 229989, 179939, 97089, 209701, 161113, 231278, 231630, 299724,
    321235, 321260, 121237]
private theorem eq74 : m70 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 24 30 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [43536, 34320, 100654, 34500, 43580, 9987, 63084, 100700, 104176, 142037, 301746, 208641, 94094,
    199395, 152, 26773, 123075, 124459, 10235, 107008, 252744, 298998, 109198, 64508, 329, 205383,
    128532, 115402, 285997, 293767, 10468, 243497, 104084, 68342, 321389, 70073, 37870, 27924,
    27777, 94979, 129853, 46079, 136224, 138725, 310143, 100917, 94711, 28381, 124610, 836,
    301772, 48620, 115741, 10165, 11476, 39306, 79535, 294005, 45266, 79766, 269894, 289957,
    43954, 35138, 104387, 169532, 80055, 70410, 95076, 79282, 39517, 1277, 208822, 79811, 104549,
    139371, 198465, 37720, 103193, 68486, 35400, 28080, 95130, 35953, 147409, 52878, 53747,
    103239, 158201, 49606, 300569, 151025, 28597, 301787, 150407, 13380, 107065, 40532, 71102,
    150990, 199740, 34968, 54219, 136976, 161567, 300363, 115815, 28688, 95525, 268129, 288171,
    321397, 2750, 250149, 300094, 164166, 30962, 261394, 304078, 294096, 239833, 126086, 170807,
    83301, 131872, 105478, 259277, 310236, 73935, 188557, 240496, 309216, 65684, 229854, 144367,
    304953, 29260, 115758, 196002, 163897, 269908, 5303, 80454, 38990, 128748, 147250, 35470,
    63340, 292460, 189665, 197568, 286933, 29529, 294193, 300593, 104866, 321293, 82002, 299442,
    161921, 242155, 300611, 72017, 200319, 268566, 54571, 169963, 73145, 72218, 116832, 179464,
    116862, 218260, 302340, 261602, 3054, 137218, 304443, 236820, 309012, 125851, 15196, 4156,
    320660, 40929, 152484, 127651, 66812, 105613, 304496, 84844, 309098, 5529, 220833, 85752,
    195342, 45558, 55925, 169290, 30216, 212382, 159478, 144187, 321415, 85029, 301846, 206734,
    218131, 110299, 132414, 30367, 299596, 31791, 161422, 95333, 123233, 124922, 193464, 270063,
    64817, 101142, 136669, 321433, 259709, 30816, 299364, 250240, 151280, 311547, 81321, 312181,
    308990, 304236, 13070, 300423, 82987, 71911, 253976, 269612, 130009, 301828, 226850, 300635,
    170761, 236763, 159239, 102034, 83200, 304735, 303276, 316168, 127621, 241340, 55798, 127343,
    73495, 169273, 212042, 241346, 300517, 83545, 205999, 118065, 105566, 260292, 48654, 73774,
    241360, 229577, 151810, 55168, 236887, 45545, 132160, 304530, 131149, 309168, 320119, 321442,
    319519, 178359, 186607, 294644, 17418, 179939, 294723, 294366, 209701, 239921, 141005, 206134,
    85885, 102376, 144601, 321461, 320411, 290935, 113667, 320267, 221626, 218747, 309376, 295588,
    249051, 209777, 290407, 310369, 300942, 295701, 202142, 255113, 319679, 320855, 320282,
    295960, 106196, 321473, 63863, 202583, 319733, 305997, 296253, 300972, 306218, 309804, 172373,
    321490, 301002, 301022, 161113, 159762, 253260, 309830, 301080, 321516, 321522, 321536,
    306523, 306542, 310396, 320951, 207516, 301100, 309893, 173624, 242243, 301169, 297282, 9056,
    314224, 307264, 215798, 219534, 156117, 260412, 23814, 321260, 301193, 278637, 321553, 204089,
    60412, 307530, 319843, 321337, 321571, 165454, 321586, 286540, 300192, 42106, 252265, 301267,
    302409, 301291, 297899, 185074, 174845, 297966, 320393, 216553, 25040, 258008, 122139, 308152,
    221903, 169119, 298193, 219995, 25488, 204540, 321609, 277300, 61047, 301474, 111143, 319957,
    321629, 252599, 308324, 320003, 321643, 321663, 301555, 308554, 321671, 93121, 25923, 62969,
    61199, 321694, 303552, 135863, 226228, 228969, 226329]
private theorem eq75 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [93897, 160684, 69634, 38776, 103018, 260650, 42544, 27069, 199366, 268012, 43594, 66383,
    147203, 293749, 79038, 266320, 48895, 79151, 221345, 94602, 205414, 239546, 37614, 129743,
    112122, 217476, 109308, 1002, 26924, 199456, 124477, 11546, 243575, 299041, 302308, 43789,
    38879, 111522, 70353, 49407, 53612, 61752, 319297, 94466, 80549, 46124, 150881, 293886, 53690,
    79731, 107295, 14723, 206429, 166281, 301613, 163432, 269618, 195359, 101057, 35998, 44087,
    1644, 158935, 43826, 150510, 138751, 142995, 54124, 240965, 123331, 294516, 72279, 254948,
    302333, 95980, 299271, 301907, 72426, 294342, 4875, 319410, 293534, 294680, 64770, 293942,
    95316, 72770, 61696, 12235, 158389, 139359, 49921, 161529, 293896, 199760, 100933, 104627,
    12339, 180465, 158305, 299392, 163105, 30877, 196536, 195866, 65030, 29788, 125808, 139426,
    164255, 218281, 302362, 294326, 303257, 320168, 102085, 190375, 167460, 140711, 211971,
    280133, 300485, 105518, 294600, 98027, 130847, 196635, 4851, 131127, 200587, 131177, 139134,
    85191, 149316, 83964, 35784, 144622, 295453, 227027, 6281, 319660, 133572, 194572, 319708,
    141303, 20114, 182956, 312423, 321710, 301053, 321718, 319752, 321740, 319779, 296752, 198027,
    297353, 91726, 134276, 100121, 297983, 301330, 42216, 246703, 135208, 106808, 298347, 321750]
private theorem eq76 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 24 30 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [12, 93982, 100, 112225, 100765, 125133, 161378, 348, 103089, 163758, 43594, 78947, 27110,
    239546, 49217, 94204, 26924, 293745, 1002, 37659, 100748, 28298, 46043, 106968, 100933,
    104061, 34468, 43789, 66383, 107840, 79614, 199456, 45762, 199366, 104126, 179922, 253589,
    52777, 112142, 52855, 150881, 205850, 45300, 53690, 95141, 147424, 112185, 69221, 129150, 455,
    104295, 269618, 125645, 70835, 158129, 138751, 286901, 193690, 198233, 151344, 73621, 261768,
    139536, 139028, 95316, 12137, 28214, 35214, 196103, 158241, 35261, 95401, 158935, 28581,
    311089, 35277, 286167, 303979, 321278, 104774, 54092, 104627, 96195, 101649, 54227, 320606,
    97428, 2553, 81870, 221145, 177963, 280458, 179444, 35590, 166281, 95852, 242171, 310885,
    220520, 36474, 212262, 102030, 72352, 299271, 131807, 131823, 304781, 167460, 143352, 140411,
    16738, 130847, 259405, 84754, 132001, 16923, 200422, 244090, 84891, 139518, 159438, 115140,
    38413, 31544, 206713, 123788, 85191, 97089, 320721, 30400, 85892, 305189, 102426, 227027,
    259108, 321768, 319620, 293084, 19327, 309505, 133572, 319708, 32261, 145766, 242048, 164954,
    306373, 321788, 321802, 321740, 196964, 306654, 307293, 297394]
private theorem eq77 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 24 30 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [69634, 93982, 103022, 104079, 80, 37619, 63100, 42544, 124477, 45762, 161221, 43789, 161378,
    43594, 46043, 272013, 266320, 293749, 268012, 94350, 147203, 26898, 100748, 163758, 129743,
    221345, 104061, 78947, 79038, 94602, 239546, 61612, 189133, 104126, 199456, 160773, 300224,
    199717, 28298, 100933, 260150, 52777, 247670, 44087, 107047, 195806, 269618, 35998, 96139,
    205850, 222007, 293931, 112185, 293982, 53690, 37888, 79673, 72770, 52855, 101057, 293886,
    28581, 147424, 150510, 39428, 105301, 14723, 30782, 240965, 73062, 107384, 239643, 220520,
    128933, 123788, 293942, 28478, 95316, 128629, 49879, 12137, 80549, 70704, 104604, 188407,
    116651, 54092, 170674, 13739, 198233, 242171, 304026, 312881, 304044, 56295, 140358, 116798,
    72287, 299271, 131807, 301906, 294342, 206713, 96022, 31689, 294680, 35069, 158389, 161529,
    10959, 35277, 286167, 109415, 96195, 180522, 294138, 12339, 97428, 250274, 13831, 2726,
    177963, 54378, 308969, 2202, 95852, 272784, 65030, 82368, 301620, 229500, 294509, 254948,
    102030, 294326, 107393, 301890, 102085, 140711, 300477, 83532, 132001, 175967, 244090, 159438,
    151846, 151865, 280423, 84956, 304847, 196635, 131127, 301982, 3526, 85191, 143627, 85892,
    305189, 237399, 295453, 227027, 259108, 302009, 241524, 20114, 182956, 306202, 255368, 301053,
    32796, 7474, 306373, 21379, 321740, 306587, 173484, 306968, 297353, 321810, 60311, 321830,
    321855, 91726, 257935, 319920, 269758, 204404, 204500, 78350, 78361, 78502, 308427, 106808,
    308586, 321869]
private theorem eq78 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 24 30 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [160684, 38776, 63135, 104079, 260650, 34468, 125133, 94196, 94448, 66383, 27102, 348, 45762,
    199366, 161378, 205414, 268012, 94326, 112122, 27110, 38944, 52681, 94466, 95308, 37963,
    109308, 169439, 78947, 107840, 49297, 79038, 199456, 160773, 38879, 79151, 104126, 28298,
    129809, 11546, 299041, 70353, 302308, 259241, 27359, 39104, 45857, 150881, 319297, 49217,
    80551, 303698, 266531, 49407, 205631, 53612, 12235, 45286, 293886, 10959, 158129, 111522,
    100933, 199666, 107295, 69221, 253589, 139028, 28478, 28500, 242860, 61696, 52855, 139359,
    37881, 46124, 43826, 286901, 151344, 123331, 81472, 320699, 167460, 72420, 140411, 259405,
    130871, 198377, 115140, 319402, 206802, 79614, 52777, 104736, 293942, 128629, 12137, 39855,
    1407, 35214, 321878, 101057, 49921, 293896, 158935, 12066, 286167, 112185, 125679, 105278,
    188407, 142995, 44117, 104774, 104627, 197556, 112645, 211851, 166281, 303161, 240965, 248942,
    103470, 95980, 72352, 320168, 131823, 116508, 319480, 294342, 105518, 130847, 113253, 132001,
    200422, 212737, 84891, 139518, 304846, 67539, 200587, 139134, 319532, 98217, 149316, 226703,
    97089, 303311, 38501, 85892, 132992, 56740, 319620, 302009, 6281, 19327, 319708, 141303,
    20114, 312399, 305810, 312423, 301053, 195957, 253661, 306373, 21379, 321788, 22692, 320324,
    106609, 321896, 91815, 100121, 42216, 280058, 321912, 321933, 319920, 271237, 308212, 204500,
    160375, 308347, 321944, 289879, 321964, 321976]
private theorem eq79 : m75 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 24 30 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [29, 100618, 53382, 38776, 160684, 26694, 63135, 48458, 34381, 260650, 104176, 125512, 27110,
    27085, 34468, 154, 94196, 208641, 125133, 205383, 142037, 101048, 126942, 301746, 129676,
    49217, 199395, 199366, 161317, 106968, 38879, 177, 37614, 94381, 136221, 26834, 293784, 10468,
    107840, 38944, 447, 79151, 35177, 205414, 95308, 68342, 836, 299041, 64527, 266417, 70353,
    208464, 26773, 34593, 115488, 193454, 27359, 115804, 129150, 104079, 104126, 37963, 253589,
    52777, 311573, 43954, 319336, 94466, 53612, 37870, 28317, 220350, 291314, 169568, 269964,
    79766, 123052, 49297, 301772, 160773, 79024, 27924, 28381, 109994, 266531, 319321, 310163,
    94448, 48873, 272081, 139028, 150568, 320147, 46083, 272286, 79694, 68486, 270038, 303702,
    233613, 158201, 45286, 95130, 320586, 49606, 124922, 115813, 48620, 49962, 105278, 28769,
    35402, 49580, 242860, 52855, 294047, 70971, 300569, 11026, 158111, 163879, 198159, 10959,
    158129, 63315, 147283, 286901, 112625, 67086, 148753, 36134, 206290, 320457, 123569, 320650,
    2750, 71806, 237059, 293508, 242155, 321363, 123331, 239833, 259401, 130871, 200420, 229577,
    139518, 311184, 45556, 159476, 144192, 139134, 181112, 171087, 149316, 31723, 83987, 65709,
    206142, 29260, 12235, 290976, 37881, 39841, 1407, 35214, 321878, 52878, 150881, 29293, 49921,
    35261, 193464, 293896, 150766, 5303, 104623, 115712, 142995, 189632, 104627, 136543, 54760,
    46736, 266719, 12688, 282395, 170130, 197556, 303667, 178831, 71231, 272117, 45477, 321999,
    71680, 54124, 2689, 294201, 218219, 212162, 321162, 48964, 82125, 151206, 250149, 95896,
    107361, 151524, 322004, 279889, 320033, 294096, 109758, 226850, 236434, 149193, 320168,
    131823, 40213, 167460, 140716, 211971, 17948, 249768, 319379, 125891, 105478, 40252, 319480,
    72420, 124751, 179515, 82619, 221208, 40929, 116944, 105566, 301934, 147773, 48654, 304801,
    125916, 147498, 68452, 113253, 181463, 322022, 30129, 4517, 132094, 309098, 66585, 321309,
    55168, 181070, 241137, 201333, 320188, 85752, 167223, 67539, 132314, 315049, 189908, 110287,
    319515, 319532, 178359, 218141, 15829, 211137, 17416, 179939, 206780, 55408, 144408, 181165,
    196669, 226703, 132636, 97089, 303311, 209701, 319360, 38501, 320254, 139626, 322045, 322050,
    133121, 302181, 237361, 218696, 319611, 145162, 319620, 221626, 209777, 319665, 322072,
    319708, 319718, 141303, 322084, 224046, 320924, 153985, 191804, 275065, 154179, 161113,
    159762, 301053, 322097, 224775, 219262, 231278, 189202, 306373, 275233, 322118, 231630,
    173060, 320315, 320362, 307141, 322143, 291972, 320370, 106609, 189069, 321260, 246216,
    321126, 91269, 156930, 169105, 271237, 322145, 106749, 111785, 322160, 319968, 322180, 62923]
private theorem eq80 : m64 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [9974, 34500, 34320, 157767, 195213, 61565, 322203, 109173, 104080, 103380, 291475, 69709,
    70073, 63712, 250678, 37665, 79356, 53981, 28500, 35953, 195359, 80454, 109389, 43826, 285718,
    116127, 109525, 108058, 294629, 322217, 17130, 212382, 85018, 64557, 39517, 70815, 39539,
    44087, 163897, 53747, 105255, 80445, 243315, 292460, 299176, 2475, 242003, 271489, 252782,
    320066, 291637, 322227, 61898, 255634, 248942, 195897, 211021, 319501, 321415, 152027, 319410,
    123783, 290847, 322253, 98592, 320808, 320492, 320502, 322256, 253661, 322272, 192848, 320517,
    297282, 322294, 134911, 146755, 289878, 320548]
private theorem eq81 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 24 30 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [49213, 12, 166775, 9987, 115402, 68991, 220096, 157750, 124459, 43580, 303759, 161378, 107008,
    27297, 38909, 123075, 43655, 109389, 291475, 303880, 199456, 1277, 70573, 180470, 53435,
    140014, 103502, 35953, 66999, 112564, 281641, 80445, 252782, 320628, 291637, 151281, 2170,
    322313, 4303, 260292, 55155, 322253, 228595, 320929, 195957, 253661, 322329, 320951, 23461,
    121237]
private theorem eq82 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 24 30 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [34500, 34320, 9987, 27297, 104080, 61565, 115402, 43580, 107008, 38909, 109173, 303759, 43697,
    124459, 220096, 69379, 69709, 123075, 199456, 70073, 1277, 139371, 291475, 94711, 53981,
    39517, 28500, 35953, 112185, 109389, 303979, 260292, 294629, 212382, 103193, 45857, 28080,
    70815, 147409, 66999, 163897, 53747, 103380, 43826, 139950, 35470, 63342, 292460, 197568,
    259709, 291637, 288171, 322227, 248942, 55819, 4303, 195897, 84891, 236887, 304530, 321415,
    322253, 139600, 98592, 56740, 320267, 249051, 6281, 320855, 320282, 320891, 228595, 321490,
    253661, 119809, 320951, 297282, 321944]
private theorem eq83 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 24 30 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [166775, 157767, 195213, 293635, 61565, 53435, 115402, 43580, 34661, 68991, 322203, 220096,
    124451, 79048, 140014, 303759, 43655, 107126, 69709, 123075, 10689, 199456, 61724, 112564,
    64916, 897, 291475, 112227, 79356, 53981, 28500, 103380, 112185, 109389, 63712, 303979,
    109650, 116127, 149057, 180470, 42831, 83507, 212382, 290847, 37665, 103502, 97305, 28080,
    70815, 229057, 39539, 66999, 163895, 80445, 139950, 285718, 200047, 292460, 127057, 2475,
    103578, 252782, 291637, 222612, 310192, 322227, 61898, 322339, 322313, 248942, 50112, 248231,
    229948, 4303, 322217, 85018, 218106, 322357, 319410, 322377, 322253, 322393, 320822, 320502,
    320929, 253661, 322329, 320951, 23461, 322409, 99685, 322294, 134911, 146755, 289878, 320548]
private theorem eq84 : m80 ||| fastAccum 10005 maskTab 15 pool (0, 4, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 24 30 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9
    done10 done11
private theorem done13 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 23 29 dirs23 dirs29 (0,4,4) (-2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7
    done12 done17
private theorem done24 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 23 29 dirs23 dirs29 (0,4,4) (-2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 23 29 dirs23 dirs29 (0,4,4) (-2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 23 29 dirs23 dirs29 (0,4,4) (-8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 23 29 dirs23 dirs29 (0,4,4) (-4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 23 29 dirs23 dirs29 (0,4,4) (-2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 10005) (P := 24) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 23 29 dirs23 dirs29 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo8.R01.NegX
