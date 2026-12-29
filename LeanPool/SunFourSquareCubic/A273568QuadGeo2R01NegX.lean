/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R01Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R01Neg X -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R01.NegX
/-- Packed bitset 0 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask0 : Nat := sunMask% [
  "153ff1446ff41f3ff1333ffff13df11b3ff1083cf1086cf011fdf5f12cf053bdf9042cf0ffffffffeeff80",
  "2cf0fffffffafcfdc9aff9g108/0127080964001f351101271ff17511513f110124ff01260411f5110f240",
  "0ffffff053428612404ff660f012c080fa40f8bfc98c9afc8402f68406450dfbfff44245ff13551513f51f",
  "226f3402456d9fdd9ccbcc842eccf5c64e4e8acccff666040fcf040a5c0cafce9d9bfd9cdefce456454fff",
  "ddd67667ffdfddd557ff5ffffffcfeeccffffff67e6664fecfd6564646d6c44ff6644ff6ec445e444dffcc",
  "ccdeffc88fe88226622ff751144645ff13513117ff90024f1646444fffffff0240052ac88042420746cc4f",
  "f6608012c1080f410aafc88c8af880f2f80006f001f3f11006f1ff1ff1119ff11002ff1002f80ffffff146",
  "f0042bf8c0f2f20313f15ffffffff2f2140af008aff88cbaf8a053e28196c085fbd1ff12c1ff13f19fffff",
  "f0bfcf941fc0911fd19012c0867efcc2f2f2a656c4cff7f1d333f3b15bd198ffc88g114/26f623046404ff",
  "ffff002c1ff9fd9f113f19f024fff226a211f5111135116faeaa04f420282424ff66004c6c448fac888afc",
  "c9c8af88f226ffa6662fbf373fa2363fffffffb33f3fa226ffe6f66ff3f73fa2262fe2aeafe66e7fa2262f",
  "ffffffa2ff2fbfa6afeefeefeaafbf1577118c64049f751104641ff57d15377f338cecf904640017f53104",
  "ff005ffd9f26662224e404ff660f046c008ceccf8efc88ffffffa826203177113fb731a8ae9ff93711713f",
  "152026f120ff0075f755202600f3bff9242e20646644ff66f0a8aefa20a600ffffffe8af88202620646f54",
  "9fbff90f24ffffffff113f1100a4f111351111f5914f644cf6eccc842424202f04ff6600f8ac88a2a6228a",
  "fc88c8af9a6c66f44f64ffffffff4c64fffd75f55f7ff54c65f54c64f45df5f56e6ff64eecfc4c64f46ee6",
  "f7fffffffd6cfc4cfff4cefcfdeeeffeg108/44664488ef881f355100241fff3711ffffff2226f30f24001",
  "1f79f26262243ac8827a62a202404ff6680082f0110a4018afc88ccaf8802260302f4861f35134f645ffbf",
  "dff9bbf9b2224f3aaad8a13f51302246342aefa8eacaaa3262eff6606023c0a02af0f9bfd9bcaaf9e91a68",
  "030e5841ff591d0af9ff3bdf111bf911fa4f110a480ffffff12af9076feaa36a6a2f4f4c4fff7b131bd915",
  "5f5d5fffffff8af88g108/00f600f0f4081fff1100f41ff1f511ffffff00f6f121f60091ff1100f40842fd",
  "a815f531f0f404ffffff02fc00fff414dafcc8c8ff8822f62f31f51f1fb51f80a51ff1f51f11bf3f55f5ff",
  "1fa40fd1f51f80a60f53bd9fffffff20a40fffeeffffffff08a40f9afc9fcfafbf322623bafeeabfbfbbff",
  "ffffffbfbbffffff7666f7766e6633f73ffaeeaaf2aebfb6a622362626ff6622322e22ffe62abafeaffbaf",
  "aa9026001074801f37111024fff13511113f111074f1f0240013f511106420ffffff162420302584ff66f0",
  "f02cf010a4809afc8ad8af89"]

/-- Packed bitset 1 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask1 : Nat := sunMask% [
  "113ff1446ff41f3ff1333ffff13df1133ff1003cf1002cf011fdf1f12cf053bdf9042cf0ffffffff6eff00",
  "2cf0fffffffafcf9c9aff9g108/0127000164001f351101271ff13511113f110124ff01260011f5110f240",
  "0ffffff053420212404ff660f012c000fa40f8bfc98c9af88402f60406450dfbfff40245ff13551513f51f",
  "226f3402452d9fdd9c8bcc842accf546464e8acccff666040fcf040a540cafce9d9bfd9cdefce456454fff",
  "ddd67667ffdfddd557ff5ffffffcfeeccffffff6766664fecfd656464656444ff6644ff6e4445e444dffcc",
  "ccdeffc88fe88226622ff351144645ff13513113ff10024f1646444fffffff0240052ac88042420746444f",
  "f6600012c1000f410aafc88c8af880f2f00006f001f3f11002f1ff1ff1111ff11002ff1002f00ffffff102",
  "f0042bf880f2f20313f15ffffffff2f2100af008aff88cbaf8a013e28116c081f3d1ff12c1ff13f19fffff",
  "f03fcf901fc0911fd19012c0867efcc272f2a656c4cff7f19333f3b11bd198ffc88g114/22f623006400ff",
  "ffff00241ff9fd9f113f11f024fff2262211f5111135116faeaa04f420202424ff6600446c448fac888afc",
  "89c8af88f226ffa2662fbf373fa2363fffffffb33f3fa226ffe6f66fb3f73fa2262fe2aeafe6667fa2262f",
  "ffffffa2ff2fbfa62feefeefeaafbf1577110464001f751104641ff57511377f338cecf904640017f53104",
  "ff0057fd9f266622246404ff660f046c008cec8f8efc88ffffff2026203177113f3731a8ae9ff13711313f",
  "112026f120ff0075f75520260073bff9242620646644ff66f0a8aefa20a600ffffffe8af88002620446f54",
  "9fbff90f24ffffffff113f110024f111351111f5114f6444f6eccc042420202f04ff6600f8ac8822a6228a",
  "fc88c8af9a4c66f44f64ffffffff4c64fffd75f55f7ff54c65f54c64f45df5f56e6ff64eecfc4c64f46e66",
  "f7fffffffd6cf44cfff4cefcfdeeeffeg108/44664488ef881f351100241fff3711ffffff2226f30f24001",
  "1f71f22262243ac88272622202404ff6600002f0110a4018afc88c8af8802260302f4021f35134f645ffbf",
  "dff9bbf9b0224f3aaad8a13f51302242342aefa8eacaa232626ff6602023c0202af0f9bfd9bcaaf9a11a68",
  "010e5801ff59110af9ff3b5f111bf911fa4f110a480ffffff12af9072feaa36a6a274f4c4fff7b131bd915",
  "5f5d5fffffff8af88g108/00f600f0f4001fff1100f41ff1f511ffffff00f6f121f60011ff1100f40042fd",
  "a815f531f0f404ffffff02fc00fff4109afc88c8ff8822f62f11f51f1fb51f00a51ff1b51f11bf3f55f5ff",
  "1fa40f11f51f00a60f53bd9fffffff20a40fffe6ffffffff00a40f9afc9fcfafbf322623bafeaabfbfbbff",
  "ffffffbfbbffffff7666f776666633f73ffaaeaaf2aebf362622322626ff6622322e22ffa622bafeaffbaf",
  "aa1026001074001f37111024fff13511113f111034f1f0240013f511102420ffffff162420302504ff66f0",
  "f02cf010a4009afc8ad8af89"]

/-- Packed bitset 2 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask2 : Nat := sunMask% [
  "g330/66ff7g14/bfffbg31/7g41/bffffcfffffeg10/d7g10/dg30/6g35/dffffdeg113/7fffff7bffb7ff",
  "ffbbffff7ffbffbbfbfffffbfffbg19/bffbffffff7g52/dffffffffbffddfffffffbg26/ddg34/ddg114/",
  "e6ff7fffff3g20/3ffbg18/bg13/6g28/eeffffffffbbfeg20/7ffffffff7g28/eefffff6ffffefff7g19/",
  "eeffffeefffff7ff7ffeffbfffffdfffff5fffffbff7ffbg29/9ff6ffffffff7g31/effffd7ffff7fffffd",
  "g11/bg11/3ffffff7ffffdg11/9fffff76g40/56efff7g22/dg13/5ffffdg18/6g27/ddeeg10/eg34/7fff",
  "fff7g11/eefffffefff76g23/eeffffeeg220/66fff7ffffffdfffdg43/7g35/dg23/dfffbbdg10/bg34/b",
  "bg40/bbg108/d7ff7df7ffffdfffdddfffdfffffddg11/7ffffffdg11/dffffdg10/7g140/efffffafffff",
  "fffbg11/bffffffff7g23/6g35/efffffbffbg109/"]

/-- Packed bitset 3 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask3 : Nat := sunMask% [
  "g330/66g95/bffffeg17/7g83/eg113/7fffff7g24/bg292/e7g29/3g64/eeg11/eg94/eeffffeeg226/7e",
  "g40/5g53/eeg10/eg89/eeffffeeg220/66g94/dg228/7fffff7g40/dg174/eg29/7g59/eg118/"]

/-- Packed bitset 4 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask4 : Nat := sunMask% [
  "g334/7g114/dg11/dg196/b7ffffbg11/bg35/bffffff7g65/dg35/dg35/dg118/7g29/bg71/bg113/7g11",
  "4/7g107/7g41/dg47/dg335/7g118/bg47/bg41/bg113/7dg11/dg11/dg35/dg10/7g155/bg11/bg187/"]

/-- Packed bitset 5 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask5 : Nat := sunMask% [
  "g330/7fff7g97/efffffeg11/7g41/6g155/7fffff7fffbg11/7g301/efff7g91/eg341/6g41/5g383/6g5",
  "9/7g65/dg45/bg41/bg157/dg11/dg15/7g245/bg109/"]

/-- Packed bitset 6 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask6 : Nat := sunMask% [
  "g331/6g53/7g147/dg145/bg29/bfffffffff7g73/bg27/dg35/dg115/6g29/3g407/efff7g91/eg329/7f",
  "ff7g319/7fffdf7g33/7g175/efffffeg29/7g23/6g154/"]

/-- Packed bitset 7 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask7 : Nat := sunMask% [
  "g14/3fffff3g11/bfffff3g23/bfffff2g35/bg115/aaffffabff37f3ff373fffffffff7f7fff37g11/7f7",
  "g20/266fff663g17/bbffefeeg10/5cffffffff755fff7fd5ff7f7fff77f7g21/dcfff64f7ffecefff6664",
  "g15/cefffffdfffffdfffffddfffdddfff77ffffdddg39/5f7fffffffff75dg15/dddfffffdffff88ffff6",
  "efffdb9fffffffffdf3ff7fffff3df1g20/bd8fff2ff6ff6cefff6e4cg15/efaffef88ffffc7ffffcfffff",
  "57g10/57ffff7g36/7ffff7g23/cfffffcfffffa8ffff8cfffdfffffd9fffff99fffffffffdg11/dg12/cc",
  "fffffefffdffffff9dg15/d89g118/b3fffffcfffffffffd1fffff9fff3f3fff37g11/5f5ffffffffbg36/",
  "efbffaf9g113/ddfffffcff7d5fff7dffff7f5dfffffffffdfdfffffffffdfdfffffffffddfff7efffffc6",
  "fff7e4g29/afffffbbfff7b3ffbfbfffb7f3ffbfbfffb7g22/bffbffaff6ffe7ffffe7f2g28/afffff5dff",
  "fff9ff75g10/3f3fffbff1fffffffff5f5fffffffffdg35/cf9ffefdg221/e6ffff88ffbf5fffb51fffbf9",
  "dg21/7g10/bdf8ffa6fefff46fffe6a2g15/e88ffefcfffffa3fffffffff73bff777g15/37f3fffffffff7",
  "f7ffffffffbffaffaefeff267fff6626g17/bffaffeffffa8ffff8cffff99ffbfffffbfffffbfffffbff9g",
  "22/aaffbfffffffefffffb9g20/bf98g113/affff7affff73g10/73g23/7g17/7ffff7g24/afffffag21/5",
  "fffff5g11/5g11/dg11/dg11/4g23/dg12/bbfffffbffbfbbffffffffbfbbffffffff7ff7g32/3f7fff7fb",
  "3g16/bfffbfbbffffdcffffccffffffff75ffff755fff7f7fff75f5fffffffff7f7g14/64f6ffffffff66f",
  "5g15/eeeffffdd"]

/-- Packed bitset 8 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask8 : Nat := sunMask% [
  "g334/7eg16/ddffff7g29/cffffff7g34/dg18/dg11/dg71/dfffffdffffeeg10/bbg46/ag11/eg29/bg35",
  "/7g36/7g40/eeffffaeg16/ddg34/ccfffffeg29/dg142/9fffff3g71/9g125/dg47/dg11/6g60/bg35/bf",
  "ffff6g53/9g35/5g47/9g232/eeg16/ddg35/cfffffeg29/dg10/e7g10/bbg35/7g11/ag10/7g24/bg10/e",
  "cffffeeffffbbg46/aag10/eg29/bg162/7g22/7g155/bg11/bg71/bfffffbg109/"]

/-- Packed bitset 9 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask9 : Nat := sunMask% [
  "g14/bfffffbg17/3g23/bfffff6g35/bg115/bfffffbbffbffbffbg17/3g35/6effff6e3g36/efffffffff",
  "5ffffffddff7fffff7g24/dcfff64ffffecffff6664g22/dfffffdg10/ddg10/dddg39/7g12/ddg15/dddf",
  "ffffdffff9dg10/bbg11/bg34/cg10/efffffe6cg22/99g112/ecffffeg17/ddg34/ccg16/ddg17/dg142/",
  "dfffffffffbg23/bg43/dg113/ddfffffeffffdg12/dg34/dfff7eg11/e4g29/efffffbbffffbg12/bg35/",
  "bffffffffe7ffffeff2g41/bfffdg41/dg37/bg232/b9ffffdg11/ddg35/affeg11/efa6g16/99g10/eg11",
  "/bbfff7g16/3g12/7g10/bffaffaeffff26ffff6626g17/bg11/effffaeffffbbg46/aag16/bbg22/bg238",
  "/5fffffdg11/dg23/dg11/6g23/dg19/bffbfbbffffffffbffbg44/7fffffffbbg16/bfffbfbbffffddfff",
  "ffdfffffffff5fffffddg10/dg28/e6g10/e6f5g24/"]

/-- Packed bitset 10 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask10 : Nat := sunMask% [
  "g454/7fffffdg71/dg11/aag10/bbg11/bg34/ag11/eg24/bffffbfffffdfffffdfffff57g10/dg42/7fff",
  "f7g23/dfffffdfffffeeg22/dg35/cefffffeg28/eg120/bfffffeg10/5fffffdfffff7g71/dg113/dffff",
  "ffeffff5g47/dg47/affffffbffffbfffffbffffffbg35/bg59/bg83/bg232/9bg10/9fffff9g36/bg35/b",
  "g22/3bffff7g42/afffffeffff7g24/bg10/aeffffeeffff9bg46/aag10/eg29/bbg118/7fffff7g59/7g1",
  "55/bbg11/bg70/bfffffbg109/"]

/-- Packed bitset 11 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask11 : Nat := sunMask% [
  "g352/d5g11/7g22/cffffff7ffffeg29/dg17/dg11/ddg71/dfffffdffffd9g11/9g23/9g22/dg41/dffff",
  "ff7g23/7g41/7g40/eeffffecg16/d9g34/ccfffffeg28/ddg142/dg77/dg113/dffffffcffffdg12/dg11",
  "/dg22/dg47/effffffbg17/3g35/bg46/efffffdffffffbg23/3g11/7g47/bg232/ccffffdg11/ddg35/cf",
  "ffffeg29/dffffdg119/eefffffbg46/eag10/eg30/eg113/bfffffbfffffbg10/73g41/7ffff7g24/bfff",
  "ffbg125/bg23/7g65/bg108/"]

/-- Packed bitset 12 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask12 : Nat := sunMask% [
  "g330/7fff76ffffff7g41/efffeffffff6ffffeeg30/cffffecffffcfffffd7fff7ffffffd5g29/4ffffdg",
  "30/dffffcdffffdefffeeg10/b7g10/bf7g33/bg11/efffffff6fff3g11/bfffffbf5fffdf7fff57dfff57",
  "5fffffffffdf7fffdg25/5fffdffffff7g16/7fffffffdfffdg11/6effff4e7fff5fffff7fffffddffffff",
  "7g23/6fffccfffffefffffdffffff7fff7fffffffcfffccg118/77ffff54ffffffdfff5fffffdfdfff5g13",
  "/dfff55g17/6g12/efff5fffffffefffffdfffddg108/5fff55cfffcddfff555g29/7fff77ffffff5fffdg",
  "19/dg11/cfffccffffffeffffcfffff77g16/dffffff7g11/7ffffdg11/dfffff6fffff4ffffffeg23/eff",
  "fff6ffff4ffffff5g11/5fffff7g11/5ffff5g17/5fffffcg18/effffcdg221/5fff55dfffddffffff7fff",
  "5fffffddffffff7g11/5fffdfffffff5ffffdg10/77g18/dffffdffffff6fffe7efffefffff377fff7g25/",
  "7ffff7ffffff7g15/7fffffff7fff3g11/bfffffffdfffccffffecdfff9fdg11/dfffdg29/aefffffeffff",
  "ecg10/9g17/bdg108/dfff5dffff7fffff55g10/ddg22/77g11/dfffff7ffff75ffffffdfffdg11/dddfff",
  "ddg124/bg11/bg23/bg31/7fffbg11/bfffffbg11/cg17/dfffff5g17/5g47/efffffdf"]

/-- Packed bitset 13 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask13 : Nat := sunMask% [
  "g330/7fff7g97/efffffeg11/7g41/cg41/dfffffffffeg11/bg47/bg11/eg143/6fffff7fffff7fffff7g",
  "41/eg35/eg119/7g215/7g103/eg11/7g101/6g41/5g53/dg345/7g103/dfffbfdg45/ag11/eg29/bg125/",
  "7g59/7g25/dg129/bg89/bg109/"]

/-- Packed bitset 14 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask14 : Nat := sunMask% [
  "g454/7g89/eg11/bg47/bg11/eg41/5g17/dg71/dg11/eg11/dg11/dg35/cg35/cg137/5g11/7g71/dg125",
  "/dg47/dg35/cg449/dg11/5fffffdg95/3fffff7g53/7g35/eg11/9g47/ag11/eg29/bg119/7fffff7g11/",
  "dg47/7g23/dfffffdg125/bg89/bg109/"]

/-- Packed bitset 15 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask15 : Nat := sunMask% [
  "g450/7fff7g79/dg89/eg33/7g77/7g41/7g41/eg23/7g11/eg133/dg15/7g13/dfff7g49/dg119/efffff",
  "dfffff5g29/7fff7g31/dg15/eg19/7g23/7g47/eg29/eg41/dg389/efffffffff3f7fff7g25/7g39/7g35",
  "/bg47/ag11/eg29/bg119/7fffff7g35/7g23/7fffffffdg17/dg129/bg89/bg35/7g17/7g55/"]

/-- Packed bitset 16 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask16 : Nat := sunMask% [
  "g334/7g60/7g53/dffff7ffffffdg82/eg11/bg47/bg11/eg29/bg12/7g59/7g40/efffffeg17/ddg34/cd",
  "g34/cdg118/7g215/7fffffefffffdg47/dg54/7g59/7g89/dg47/dg346/bg59/7g35/edffffefffffbg47",
  "/ag11/eg29/bg125/ddg10/ddg35/dg10/7g23/ddfffffdg124/bg11/bg77/bg109/"]

/-- Packed bitset 17 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask17 : Nat := sunMask% [
  "g221/ag11/bg17/3g17/3g47/bfffffefefffef6ff7eg16/75f7ff7ff7fff7g19/7fffffffff7g19/7fff5",
  "g11/dg17/dg11/dfffffdg55/7fffdfffffdfffffdfbffbbf3ff33ffffbbf7g11/3fffbf7fff3g19/3ffbf",
  "ffff77g31/bffbffffff7fbffb3ffffbbg10/33ffff77g28/bfffff37ffff7g14/bfffbfbffbbffffbbfff",
  "faefbffaag13/bfff9fffffffbg11/bfffbg10/ecffffaeffffeg18/9ffffbdg115/6ff2ffeg11/7g11/3f",
  "f3ff3g11/3g20/afffff3g20/bfffffeffag113/7ffeffafffffbff7fffff7fffff7ffbg29/bfffff2ffff",
  "f6g14/eg17/affbaf3ff33g13/bff33f7ff77f3g23/3fffbg25/bg11/affaaffff23ffff77fffffbg13/bf",
  "f33fbfff3fffffffbfff3g22/6g14/efff3fbffbbfeg227/effeefffffdg10/7dg19/7g15/dfffffeg19/6",
  "fff5fffffdfffffdf7ff67g31/7g23/efffeffffeeffff6g35/e2ffffe6ffffbbf7fffff7fff3g11/7g19/",
  "6ffaaffffbfffffeg14/7fff7fffffffaffaag109/7ff73f3fffbfffffbfffffffbff73fffffff3g11/7ff",
  "fbfffffff3fffbg10/7g18/7fffffffbfffbg109/affaffaffefffffbg11/bffffffff7fff7fffffff3g11",
  "/2ffbg32/bffbffbffag109/"]

/-- Packed bitset 18 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask18 : Nat := sunMask% [
  "g353/7g107/dg71/dg143/7g41/7g25/bg35/bfffdfffffffbg27/cfffffeg29/dg115/6g29/3g65/bg125",
  "/eg17/7g93/7g107/7g323/eg17/dg35/dfffffeg37/7fff7g107/7fffff6g17/7g11/7g23/eg41/eg325/",
  "efffffeg29/7g23/ag35/bg118/"]

/-- Packed bitset 19 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask19 : Nat := sunMask% [
  "g353/5g11/7g29/7g65/dg71/dg11/bg11/bg23/3g71/7g11/bg11/7g41/7g29/bfffffbg11/eg17/9g35/",
  "cfffffeg29/dg467/bg35/bg41/ag41/3g11/7g47/bg233/eg17/dg35/dfffffeg155/efffffbg11/bg35/",
  "ag41/ag113/3g11/bg89/bg149/7g174/"]

/-- Packed bitset 20 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask20 : Nat := sunMask% [
  "g353/dg41/7g53/dg11/dg71/dg130/bbg10/bbg34/bffffff7g28/bfffffbbfffffeffffbeg17/dg35/cf",
  "ffffeg29/dg148/bg71/bg113/7g71/7g36/efffff7g17/bg35/bg53/7g323/eg17/dg35/dfffffeg29/dg",
  "11/7g70/7g36/efffffeffffbbg46/bag40/bag112/7g71/7g155/bg11/bg12/7g174/"]

/-- Packed bitset 21 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask21 : Nat := sunMask% [
  "g251/7g17/7g55/eg27/5f7fffff7fff7g53/7g41/dg71/dg119/7g23/7fffff7g35/7g19/bfffffbg39/d",
  "g35/cfffffeg29/dg115/eg29/bg203/7fffff7g65/eg17/eg23/bfffff7fff7f3g53/bg15/eg31/bfff7f",
  "bg15/7g43/bg317/eg165/7g23/eg29/7g11/eg113/7g89/7g157/7fff7g55/bg118/"]

/-- Packed bitset 22 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask22 : Nat := sunMask% [
  "g12/202039028021040021bac8f92f2a230000f501122f0002af0300299fb9f9f999bf00422g13/02fa214",
  "10f23g18/06810faf8b8f5645ff0699ffffffff07032f06212f060f0f9fd9ffff99ff8edb8g13/0ef18f46",
  "0f2g13/323af222a2f2ffffff3ffaff622a226233f6ffffffa2f2af666677bfbbfbfbffbf32622ag12/22f",
  "322666f66g12/a00f1000a00004020f1040f10408012222f6232a2f9999ff80f0809ff9f9ff999f004f00g",
  "12/13f131408f00g12/2401124083003515111041f0644d442001f4010f4f00012fffffffbf99fbf9999f8",
  "fcba8g19/0ff00g13/22232f5cf44f54645f151fffcccccff00f4f5f20ff0082ff80040ffffffff999ff0d",
  "f20g13/2f22aff0f00g12/65e45645e44445ec6555e4f455fd55f5ecf4ffffff45f46ff5ec54dffdfdfdff",
  "df45e64g13/67f4f6f5ff44g12/ac8a98ffffff0f0081104fff00080044fff415030f11113f0000009f9ff",
  "9f999ff004210g12/02f080480ff0g12/20403000c0f06e62231050f0004c280f40f4ffffff00f02f48402",
  "4fffffbf9d9bff04230g12/03f030444f20g12/a100f18080f19f80f198c8f980f9f18104f5g12/8000f1b",
  "fbbfbf999ffe262f3g12/82f0f1c00ff5g121/2223ea2a22e3d00f9fffffff888886000fc21020f22002f7",
  "0001abf99fdffffff22520g19/600f09g12/b5009f8f88884f44e51440f04c4ce44400f4ffffff0600af07",
  "00c1fffffffd99bf4443f0g12/06f090g19/9081f089f1f1c001fffffff08081fffffff898a9f18203f080",
  "01f9f99fffddddf4e465g13/0af03f480f1g121/e6465400a284040205ffffff000a0f000ff401030ff002",
  "2f8202249f9bfdffffdf0f4205g12/22f204500f05g12/3f6232afaaaa4f44453f4ff03ffa220f80f41f13",
  "ffff002f8f0002ff99f9ffffff0ffb04g15/0004f4fc4g12/2040f02080100cf00154c4f4000c009999ff0",
  "1021f44446f080f08ff99f9f99f9f00f200g12/02f800511f15g13/00018008000acc8893150f0ffffff11",
  "11f501f2ff22ff2f0000009f99fff9f99f004201g12/82f00f400f08g13/cd8f86099ffffffff7050f4601",
  "8f06014f46332ffffffff60f0f0ff99fff99bffe8dbf8g12/62f0f4e01ff8g12/32ae3633bf33362e63fff",
  "fff322e22322ff6332e2f3fae2f3fae23bffffbfbbfbf326ef2g12/3fff22762f6g13/200014f4c4540404",
  "951041f44008140040fccd8a9f00003f5000949f99fdf99d9f0042f4g12/12f05440cf14g12/35311126b2",
  "2224104110f0f20258000010f401120f04102fffffff9f99f9fd99dff8da8cg12/0fff00g24/46c44445c5",
  "4fffffff444c4f4c4ffcf5cfff46556f666677dffffdfddddf4546c4g12/66f666445f44"]

/-- Packed bitset 23 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask23 : Nat := sunMask% [
  "g12/202031028021040021bac8f92f2a230000f501122f00022f0300219fb9f9f999bf00422g13/02f2214",
  "10f23g18/06810faf8b8f1641ff0619ffffffff07032f06212f060f0f9f99ffff99ff8edb8g13/06f10f46",
  "0f2g13/3232f222a2f2ffffff3ff2ff222a222233f6ffffff22f22f666677bfbbfbfbffbf326222g12/22f",
  "322666f66g12/200f1000a00004020f1040f10008012222f623222f9999ff00f0009ff9f9ff999f004f00g",
  "12/13f131400f00g12/2001120083003511111041f0644d442001f4010f4f00012fffffffbf99fbf9999f8",
  "fcba8g19/0ff00g13/22232f5cf44f54645f151fffcccccff00f4f1f20ff0002ff00040ffffffff999ff05",
  "f20g13/2f222ff0f00g12/65e45645e44445e46555e4f455fd55f5e4f4ffffff45f46ff5e454dffdfdfdff",
  "df45e64g13/67f4f6f5ff44g12/a88a98ffffff0f0001104fff00080044fff411030f11113f0000009f9ff",
  "9f999ff004210g12/02f000400ff0g12/20403000c0f02662231050f00048200f40f4ffffff00f02f00402",
  "4fffffbf9d9bff04230g12/03f030404f20g12/a100f18080f19f00f198c8f980f9f18104f5g12/8000f1b",
  "fbbfbf999ffa262f3g12/82f0f1c00ff5g121/2223e22a22e3500f9fffffff888882000fc21020f22002f3",
  "0001abf99fdffffff22520g19/600f09g12/35009f8f88884f44e51440f0444ce40400f4ffffff0600af07",
  "00c1fffffffd99bf0443f0g12/06f090g19/9001f089f1f1c001fffffff08081fffffff898a9f18203f080",
  "01f9f99fffddddf4e465g13/0af03f480f1g121/66465400a204040205ffffff000a0f000ff401030ff002",
  "2f0202249f9bfdffffdf0f4205g12/22f204500f05g12/3f2232afaaaa4f44453f4ff03ffa220f00f41f13",
  "ffff002f0f0002ff99f9ffffff0ff304g15/0004f4f44g12/2000f020801004f0015444f40008009999ff0",
  "1021f44446f000f00ff99f9f99f9f00f200g12/02f000511f15g13/00010008000ac88893150f0ffffff11",
  "11f501f2ff22ff2f0000009f99fff9f99f004201g12/02f00f400f00g13/898f86091ffffffff7050f4601",
  "8f06014f46332ffffffff60f0f0ff99fff99bffe8dbf8g12/62f0f4601ff0g12/322e3633bf33362e63fff",
  "fff322e22322ff6332e2f3f2e2f3f2e23bffffbfbbfbf326ef2g12/3fff22722f6g13/200014f4c4540400",
  "151041f40008140000f4898a9f00003f1000149f99fdf99d9f0042f4g12/12f054400f14g12/31311122b2",
  "2224104110f0f20218000010f401120f00102fffffff9f99f9f999dff8da8cg12/0fff00g24/46c4444545",
  "4fffffff444c4f444ff4f54fff46556f666677dffffdfddddf454644g12/66f666445f44"]

/-- Packed bitset 24 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask24 : Nat := sunMask% [
  "g12/bfbff9ffbffbfdfdfffefdf9efeefffdfcfdbdbfffafefffefbdf9bfbdf9ffbfffaceeg14/eefeffff",
  "bffbg20/afefffbfdffffdffeffdffffffffefafefafafefffbfcffffdffffbdffefffdg13/efffffefbg1",
  "5/bfbffbfeaefag30/aeffafffffffbfbfffffffbg25/eeeg22/eeeeeffffdffffdfdefefcfffffffefeff",
  "fffffffeefdccfffdfdfffddfeeefeeg15/dffeefffcg22/bfffff9dg10/ddg12/bfffbfffffffbffffbff",
  "ff9fbffff9g22/99g17/bfffffffdffddfdffffffffccg16/effffdcg10/ddffdffe8g15/efbffffd8g15/",
  "dffffeefffdfdfdfdfcffffffddfdfffdffffffefffeffffdfdfffdfdfdffdfedfeg14/efffffffffddg17",
  "/9g10/9dfdffffeffecceffffebdff9fbfffbfefff88fffff9fdffffbdff99g12/effea9g18/bfffbbfeef",
  "faffffbfbcfef8efeefeeffcfcg12/eefdaefffffbfffffffceeb8g15/dbg40/cfffffdffedg16/eebdffb",
  "fbffffdffffefeg15/eefeffeeag131/eefeg14/eeeceffeffffefcg11/dffffffdffffffeffecg19/efef",
  "ddg20/eeaefffffffffefaffeeeg14/eeffffffffbg10/bffeeffag13/efebbg26/bg29/afffbeffffeebd",
  "ffbffffffdfdfffefeg14/eefcffeeeg128/dfeeeeffdffddffffffeffecfffffffadef8ffeafafeebfecg",
  "10/dfafee8dg20/bffdg12/bfffbbffffaaffffdg18/ebg13/bffaffbffbffffffbfff8eg16/8bffefdg18",
  "/bfefefafffffffefeffefeeeeffffffffbfbfffffffeebfaaffbffbffbfbfeefeeeg12/eeffafffbg19/b",
  "9feefaaffff9fbdfff9fffffffdfffdbffffffeffeffeff88bfffffffff9fbdff99g19/eef9cg15/dfbfeb",
  "g10/efcfefffcfefcfcfeffbg12/dfaffbdffffbffffefffbg13/efdfffeg16/bfbfbfffffbbffbg11/eef",
  "ffefffebfafffbfffbfffbfbfbffffbffbfbfbeeg19/bbfeg16/bfbffffeeefffdfd9fbdfdfffffddffcfe",
  "ffefbf9fbfafbffebd9ffffdfffdbd9faceeg17/ddfeeeg19/b9ffffbbg17/dfdfffdg23/9fdffdffdff9g",
  "17/99g31/dfddfffffffefeccfecfffcg23/dfdfdg20/eefeffffffff"]

/-- Packed bitset 25 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask25 : Nat := sunMask% [
  "g12/bfbfffffbffffdfffffeg11/dffffbdffffafefffffffffbfffffffbg22/effffffbg31/dg10/dg14/",
  "bfffffffffdffffdfffffdg44/bffffbg37/effeg43/eeg140/dg96/bfffffffdffdffdg43/ddfffffeeg1",
  "5/efbffffdag15/dg11/dg35/dfffffdg11/eg54/dffdg10/effffebdffffbfffffefffcefffffbfdfffff",
  "ffffbg12/efffebg18/bffffbg13/dg13/dg17/dfffffffbg27/dg47/dg22/bdfffffffffdg22/eefeffee",
  "eg153/effeg18/dg16/ecg80/eeffffffffbg14/effag44/bg41/bdffbg29/eefeffeeeg136/dffdg19/bf",
  "ffffffbfffffbg13/dg27/bg15/bffffbg10/dg19/bg19/bffbg10/eeg16/cbffefdg126/bg12/bdg11/df",
  "fffbffffffeffeffeffeabfffffffffdfffffdg20/effdeg17/bffbg22/dg21/bffbfffffbg47/bg11/bg3",
  "5/bg11/bfffffeg39/bg12/dfdffbdfffffffdfffcfeffefffffbg14/dfffdg25/dffeg22/bg115/dffdg1",
  "3/effffeg48/eeg10/"]

/-- Packed bitset 26 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask26 : Nat := sunMask% [
  "g17/bfffffffffdfffffffbg27/dfffffdg29/eg28/afffffffdg21/efffffag12/dg34/bg20/bffeefbg8",
  "0/eg139/dg11/dg30/bg11/bg22/dg29/dg11/dg22/dg11/ddfffffeg16/effffffdeg27/dfffffeg29/df",
  "ffffdg55/bg10/dg18/eg16/cefffffbg11/bg16/eg40/efefffefffffdfeg122/bfffffbg35/bg131/eg2",
  "4/effffffcg29/cg23/dg36/afffeg16/eg26/ag17/bg69/dg11/dg23/dg136/eg29/efefffbfeg66/bfff",
  "ffbg38/bfffffbffbg11/eg16/ebffeg128/bg10/dg29/efffffeag10/dfffffdg24/eg17/bg15/efffffc",
  "fffffcg28/bg24/dg22/bg35/eg11/bg11/bg47/bg13/dg23/dfffffffffbg11/bg29/eg20/bfffffbg52/",
  "dfffffdg18/bg34/dfffffffffeedg58/effffffff"]

/-- Packed bitset 27 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask27 : Nat := sunMask% [
  "g12/bfbffbffbffffffdfffffdg14/bfffffbg11/bfbdfbffbg21/effeffffbffbg20/bfffffffdffffdff",
  "fffdg16/afffffffdffffdffffbdg28/bg15/bfbffbffbg45/bfbfffffffbg167/dg77/dg29/dg11/dg34/",
  "ddfffffeeg22/dg16/dg11/dfffffcffffffdg22/dfffffdffffffdffffeg24/dg29/9g11/dfeffffebfff",
  "9fbfffbfefff8afffffbg10/9bg12/efffabg18/bfffbg11/bg16/dg17/dbg34/dbg49/eg17/efffffffbg",
  "35/bg153/effeffffffeg25/effecg47/bg33/effffffffbg10/bfffeffag16/bbg26/bg42/dg208/bfbg6",
  "5/bbffffbg42/ag16/aeg16/abg130/bbg12/bg17/bfffffffffefffffaabfffffffff9fffff9g23/9g18/",
  "bffbg44/bffbfffffbg47/bfbg57/bfbg23/bg19/bfbg12/dffbffdfffffdfffffeffefffffbfag12/dfff",
  "fbdffefeeg17/dg24/bbffffbg53/dfffff9g17/bbg34/dg11/dfeg53/eg11/"]

/-- Packed bitset 28 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask28 : Nat := sunMask% [
  "g14/bfffffbffffdfdfffeg11/dfcfffdbfffffeg11/bdffffbffffeeeg22/bg31/dg10/dg24/dffffdfff",
  "ffdg49/bfffffbg31/eg47/eg140/ddg11/dg29/bg11/9g22/ddg28/ddg11/dg22/cg17/ecg22/dcg27/df",
  "dg39/dfdg35/dg28/ddfdg15/efdg14/ccfffff9fdfffffffff9g17/9g51/dfdg99/dg22/bg194/dfffeg1",
  "8/dffffffdfffffffffecg23/ddg35/eg19/eeg22/eeffag79/efffffeg13/dg23/dg133/dfffffffdfffd",
  "g26/bfffffbffdg38/bffdg17/bfffffbg44/bffbg10/eeg17/bg131/9fffffbfffffffdfff9fffffffdff",
  "fdfffffffeffeffeffc8g10/dfffffd9g19/effdcg17/bffbg18/dfffffcffffbg14/bffbdffffbg24/dg2",
  "2/bffffffffbffbg23/ag11/bffffffffbffbfffffeg20/bg20/bg10/dfddffdfffffffdfffdffffffbg18",
  "/dfffdbddg22/ddffeeg20/bg83/bg31/dfddg10/dg31/dfdfdg32/"]

/-- Packed bitset 29 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask29 : Nat := sunMask% [
  "g15/efbfffefbfffcfbfffefbg15/eeffffefffffcebg16/eg18/bg26/efffffafdfffeg17/efffffag43/",
  "dfffag26/bg14/eeg22/eefffffffbg50/bfdbfffffbg16/dg15/bffffffffbfffffbffffdffffffbg17/b",
  "ffbffbg17/bffbffbffbfdbg10/dg27/bffbffffdffffffbg22/dbg15/eg11/eeg11/dg16/effffffcg10/",
  "ddfffffeg16/eefffffdeg27/dg29/cffffefdeg10/dfffffdg16/dffffffdg15/aefafffffffffecbffeg",
  "19/efffbfffffbeceffbffbg11/ag16/eg22/cfffffeffffeeeg10/effffedg11/cfffffdg59/dfffffffb",
  "ffbcfbfffefbfffdfffffcg16/befbffbffbfffdg23/efbffbg128/effaffffffffbg20/efcfffffffffaf",
  "ffffbg13/cg41/dg11/effffefafffcg23/cg11/dfffffffag38/addfffbfffffbg13/dfffffffffefdfff",
  "afffffeddfffbffffffddg22/dffffefdg123/eefeffefffffag11/efffffag11/beffffbg59/effefffff",
  "bffeg17/eg20/affbffbg11/eg16/ebffeffeg23/bfffddbg10/dffffdg18/dffffffbffffdfffffdg16/d",
  "dfffffdg15/efdaffffffffeccffffffefffffffffdfffffeg10/edeafffffffffddfffffcg24/eg15/cfb",
  "g15/efffffefffffcfffffeg47/cfffffffbg14/bg29/ag18/eebfffffbg11/bg17/bffbg17/afdfffffff",
  "ffefdfffeffeffefdfffefffffefdfffffffffafdeg17/eg22/dg16/ddbfffffbffffdg10/ddg30/bfffdd",
  "fffffdg17/dbg26/eeg18/dg21/eeg12/dg31/"]

/-- Packed bitset 30 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask30 : Nat := sunMask% [
  "g21/efffffcfffffeg29/cg64/eg11/eg23/bg47/bg66/eg317/eg17/dg23/eg35/dg94/eg12/effffeg96",
  "/efffffeg11/effffedg11/eg112/bfffffbg35/bg131/ag47/bg78/cg35/dg95/dg11/dg23/dg130/efff",
  "ffeg17/efffffeg11/beg94/eg23/bg35/eg125/eg12/eg23/eg95/efffffdfffffeg47/dg22/bg107/ag2",
  "3/eg11/eg11/ag215/eg45/"]

/-- Packed bitset 31 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask31 : Nat := sunMask% [
  "g27/dg136/bg47/bg125/bg89/bg23/bg47/bg114/dg59/dg29/dg41/dg22/bg41/bg11/bg215/bg35/bg1",
  "31/bg47/bg78/dg35/dg107/dg23/dg292/bg66/dg71/dg35/dg17/dg29/dg77/dg53/dg22/bg29/bg59/b",
  "g17/bg132/dg35/dg140/"]

/-- Packed bitset 32 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask32 : Nat := sunMask% [
  "g17/bfffffbfffdfbg71/bg62/bg47/bg26/bg215/bg59/bg23/bg75/dg59/dg97/bg11/bg41/bg11/bg15",
  "5/bfffffbg35/bffbg35/bg131/bg47/bg78/dg35/dfffffffbg44/bg42/dg11/dg23/dg160/bg86/bg41/",
  "bffbg62/bfffdg17/dg25/bg27/dg53/dg17/dg11/dg49/bg27/dg53/dg22/bg29/bg59/bg17/bg110/bg2",
  "1/dg31/bfffdg140/"]

/-- Packed bitset 33 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask33 : Nat := sunMask% [
  "g27/dg108/dg27/bg47/bg125/bg25/dg15/bg19/dg27/bg23/bfffffffdg39/bfffffffdg71/dg23/dg10",
  "/dg59/dg29/dg41/dg64/bfffffbfffffbg96/dg89/dg22/bfffffbg35/bg131/bg47/bg13/dg64/dg35/d",
  "g48/dg23/dg23/dg10/dg23/dg292/bg163/dg11/dg47/dfffffdg70/dg53/dg22/bg107/bfdg11/dg11/d",
  "g65/dg41/dg41/dg17/dg47/dg67/"]

/-- Packed bitset 34 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask34 : Nat := sunMask% [
  "g12/bffdfbfffefbfffcfbfffcffbg11/bffeafbg21/bg19/effefbefffbg21/afffefffdfdfedff8ffdff",
  "ffffffafffffefafffcfefdfdfffffffbdffcfffdg13/cfffdfdfbg23/aefbg18/efbfffffffffafffbfff",
  "eeffffbfffffffbg19/effffeefeg131/bfbbfffd9bdffdffffffdg11/dfbfbfbfffffffffbfffffbdffdf",
  "fffbg22/9bg27/efffffdffffffcg10/edg10/efefffffffffddfffffeeg15/eeeffffdeg15/dffffffffc",
  "ffcffdfecffdfffdg21/ecdfdfffffffffdfcg27/dg13/bffffbffffffcffc9b9fefffafeeafcfffff9fff",
  "afbfffbfefff8adffffbg10/bbg12/efffaecg17/bfffbffffeffeffebf9ffffffffebfdfedffffffffaff",
  "fffdffdbg17/beg12/cffcbeg23/bfffffbfffffbffeg29/effbffbg32/bffbg131/afag15/efafffefffb",
  "fff8fffffffffeffeffbg13/8g21/af9bg14/bdg16/efffffecefffedg10/afaffffffbffffffffbdbffff",
  "ffag16/bag21/dbfffbfbfdfffbfffffffbfffbg11/bfffffffdffdbfffbffffffdg26/efafbg129/efeff",
  "fffbfffffffefeeag15/bfafffffffffbg55/bbffffabdg17/dfefffdfffffffafaffffffaffbfffffffff",
  "dffffeg16/aadfeffeg21/efbcffdffffecffffffffdfbdg14/cfef8effbffbffbfdfdfffceg12/cffd8ed",
  "fbf9g17/bbg30/dfffffffffefdfefaadfffffffff9fdfff8g19/dfff9ag15/dfbg15/cffeffefffffcffe",
  "g29/eg17/effdfeeg19/bfbg27/bg29/bg25/bfffbg15/bfbdbfffeeffcffdbfffffffcfecffffedffcffe",
  "bfbfafffdfecbfffffffffbdffcg20/cffcfefbg16/dbbffffbbffffdbdffdfffffdg26/dffffbfffddg23",
  "/bbg26/eeefcfffdfffffffcfeecfcg20/effdfffffffffdg19/effeffffffff"]

/-- Packed bitset 35 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask35 : Nat := sunMask% [
  "g23/bfffcfbfffcg14/bfffafbg21/bg19/effeg28/afffefffdfdffdffcffdg14/efafffffffdfdffffff",
  "ffdffeg17/cfffdfdfbg23/aefbg39/effffbfffffffbg162/bfffd9bdffdg20/bfffbg16/dffdffffbg22",
  "/9bg27/efffffdffffffcg22/eg12/dfffffeeg22/dg16/dg11/cfffffeffffffdg22/cg12/dfeg27/dg25",
  "/cfffdfffffffeffeefeg17/efffceg30/efffeg37/dg29/dg35/dg28/bfffffbfffffbg38/bg35/bg133/",
  "bg17/efffffffbfffcg29/cg23/bbg38/eeeg15/ag19/bffffffag16/bag26/bfffdg38/dg180/bfffffff",
  "ffefeg15/bfag65/bbffffbbdg23/dg51/bfdg26/efbfffffffffeg26/efffeeffbffbg28/aeffbg51/dg1",
  "1/dffffedg11/dg46/bg30/eg29/eg17/effffeg20/bfbg27/bg55/bg19/bfbfbfffeeffcffdffffffffcf",
  "fcffffedffcfffbfbfafffdffcg11/dffcg20/cffdg21/bbg10/dfdg45/dg23/bbg26/eeefcfffdfffffff",
  "cfeecfcg23/dg29/effeffffffff"]

/-- Packed bitset 36 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask36 : Nat := sunMask% [
  "g23/bfffffbg71/bg39/dfffffdg16/bg47/bg26/bg215/bfffffffffdg41/dfffffffbg57/dg41/dg59/d",
  "g97/bfffffffffdfbg41/bg11/bg69/dg85/bfffffbg38/bg35/bg218/bg39/dg35/dfffffffbg39/dffff",
  "bg42/dg11/dg265/bfffffbg107/bfffdfffffdg11/dg25/bg27/dg131/dfbg15/dg11/dg76/bg29/bg77/",
  "bg108/dfbg15/dfffffdg31/bfffdg140/"]

/-- Packed bitset 37 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask37 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bfffbfbg21/bg61/dffdff9ffdg16/bfffffffdg13/dfffdg13/dfffdfffbg23",
  "/bffbg20/bg23/bfffffffbg159/bffbffffbfdffdg20/bfbfbfffffffffbffffffdfffffffbg22/9g34/d",
  "ffffffdg35/dg29/dg41/dg22/dg12/dg29/dg43/dg21/dfdg35/dg33/bf9fffffffffbg41/bg42/bfffff",
  "bfffffbg38/bg35/bg133/bg17/bfffffffbfffdg29/dg23/bbg14/bg41/bfbg17/bffffffbg44/bg15/bg",
  "26/dffffbg175/bg11/bg89/bg19/dfffffdg51/bfdg28/bfffffffffdg11/dg18/dfffbffbffffdfdfffd",
  "g13/dffd9fdfbf9g49/dg29/dg23/dg22/bg104/bg29/bg55/bg21/bg21/dg15/bfbg23/dg23/dfffbg16/",
  "dfbg12/dffffffffdg36/dg23/bbg42/dfffdfdg23/dg41/"]

/-- Packed bitset 38 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask38 : Nat := sunMask% [
  "g17/bfffefbfffcfbfffeg17/eag23/bg22/effffffbg21/afffffffdfffeffffffdg16/bg17/bg25/dfff",
  "bg23/eefbg38/eeg174/bbffff9bg10/dg42/bg22/9bg40/dg34/ddfffffeg16/effffffdeg27/cg12/dg2",
  "2/cg12/dg29/dg18/bfffffffffedbffeg31/cefffffbg11/bg16/eg28/efffffeg11/effffedg17/dg61/",
  "bfffffbfffffbffeg32/bffbg32/bffbg131/afbg29/8g15/bg13/cg21/af9bg39/cg35/dbffffffag44/b",
  "fbfffffbg23/bg10/dbg10/dg28/eg131/efffffffbfffffffffeg17/bfag66/bffffbbg20/eg20/affbg1",
  "4/eg16/abffeg26/bg40/9ffffffbffffdfffffdg17/9fffffdg59/efffefaag10/9fffffcg24/eg17/bg1",
  "5/efffffefffffcg53/dg22/bg59/bg25/bfffbg17/bg13/bfffffffffefffffefffffffbfffffffffefbf",
  "ffffffffbg29/efbg18/bg10/dg42/bffffdg23/bbg26/eeffffffdfffffffffeedg22/eg12/dg31/"]

/-- Packed bitset 39 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask39 : Nat := sunMask% [
  "g13/abffdfaaefffdbdfdfaeffdffeefffdfcg10/befffbaefdffbdfffffffffag17/afefdffag22/eefff",
  "ffbfdffeg18/afffffag22/eg17/efffffebfeg14/afffbfaeefag14/eefeg13/affffffeffffffffbfbg2",
  "9/eeg16/abg23/efdfffffffffaefffbbdfffafee8fffdfbfffddffbffeag13/bfdf9fabfe8g16/dbffbff",
  "fffbfddg10/ddfffffffbbg17/bffbfbffdg29/ddg13/bg14/ddfbffffffffdcfffcfcfffffffbfeffffff",
  "cg10/dfffbffeg14/bfeefffffccg27/dfdg27/dg11/dg29/dfffffffdg28/ddfbg15/eg13/bfeccfffff9",
  "fbfffffbfff8g13/bffc9g23/dfeeefcg15/efefffdfcg27/dg45/bfffdfdfffdffbffdfffffdfffdfdg19",
  "/bbffdffbffffffdg21/efcfdg134/aefeffbdg17/cfcfffeffffbeffffffdfffbdfdg10/cg23/cdg21/ef",
  "cfffffffdfff8fffcfcg15/efffffeeg10/dfffffff8g15/cd9g22/dg11/dg11/dg10/eg11/edg10/dg23/",
  "dffffffdg122/eeffdffeffdfdfffdffffffffeffffcfffff9fffffbbefffbbffdg16/edg19/aafedg14/e",
  "ffffffffaffffffffeffbg14/bg11/efefffbffbg10/eeg16/ebffefeeg121/aafd9fceefcfdffdff9fffc",
  "fffffffdfffdf9fefffafffffeffc8fffffffbffdfffffddg13/afffffeffecg13/efffbf8bg10/cffffff",
  "fcfffefcfffbbefffffffffafefbffbdfffbfffffafffbg13/bfdfffafffbg13/aaffffbfffbffbg22/bae",
  "g10/aefbfffffbfbfffffag21/bg20/afdffdfffffdbfdffdeffcffefdffdffffffag20/dg25/efffdfeef",
  "dg15/bfd9fffffbg11/bfffdddfdfdfdfbbg17/bdfffffdfffbffdg17/d9g44/ecdffcfffdfffffffefdff",
  "ffeefffffffdfffdg21/efefffeffef"]

/-- Packed bitset 40 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask40 : Nat := sunMask% [
  "g13/abffffaaffffdfdfdfafffdffeefffdfcg10/befffbafffffbg10/ag17/bffffffag31/dffeg47/eg2",
  "3/effeg14/afffbfaeefag14/eefeg13/ag17/bg29/eeg41/efdfffffffffeg10/effeefffffffffddg22/",
  "dffffffecg17/bg10/ddg19/bg21/bg34/ddg13/bg14/ddfbffffffffddg55/bfffffffffdg27/dfdg27/d",
  "g49/dg31/bg29/bffeffffffffbfffffbg45/dfffefeg21/dfcg73/bg25/dg22/bg173/eefeg21/cg25/dg",
  "10/cg23/cdg23/efffffffdfffafffffdg41/ag16/ddg22/dg11/dg11/dg34/dg23/dg165/bg11/bg41/bg",
  "18/effffffffag26/bg11/effffffffbg10/eeg17/bg127/afffbfeeffeg31/efffffeffeag37/efffeg13",
  "/efffbfabg18/cfffefcfffbbg14/bffbffffbfffffeg17/bfdfffafffbg14/affffffffbffbg23/eg11/a",
  "ffffffffbfffffffeg21/bg20/afdg14/dfffcffffdffdffffffag20/dg31/eeg17/bfd9g22/dffdfffdfb",
  "bg17/bg10/bffdg17/d9g44/ecdg21/effffffffdfffdg32/"]

/-- Packed bitset 41 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask41 : Nat := sunMask% [
  "g27/dg106/bfdg21/bfffffbg173/bg25/dfffffffffbfffffbg19/dg27/bg23/bfffffbfdg21/bg17/bff",
  "fffffdg59/dg11/dg94/dg29/dg292/bg12/dg22/bfffffbg167/bg47/bg13/dg125/dg23/dg23/dg34/dg",
  "23/dg172/bg101/bg17/bg161/bfdg11/dg47/dfffffdg45/bg24/dffffbg48/dg22/bg109/dg23/dg65/d",
  "g41/dfffffffffbg17/bg13/dg65/dg67/"]

/-- Packed bitset 42 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask42 : Nat := sunMask% [
  "g17/dfffefffffdfffffffdg21/efffffefdfffdg29/efdg26/efffffffdg21/efffffag47/bg20/bffeef",
  "bg14/eeg22/effffffffbg76/dg24/9fffffbffffdffffffbg17/bfffff9g17/bg10/dg42/bffffdg29/dd",
  "g28/dg11/ddg15/effffffcg10/dffffffeg16/effffffdcg27/dg41/dg29/dfffffffdg47/eg15/eccfff",
  "ff9g11/ag16/eg24/dfffeg17/efffffdfcg77/dg17/dfffdfdg20/bffdffbg30/eg136/ag47/bffdg10/c",
  "g60/8fffcfdg33/dfffffffag15/cd9g22/dg11/dg11/dg10/eg12/dg10/dg23/dffffffdg123/efffffeg",
  "17/eg17/beffffbg68/bg44/bffbg11/eg16/ebffeg125/efdbg10/dg22/eg12/eag10/dfffffdg24/eg17",
  "/bffbg18/cfffffdfffffeg17/dg29/dfffffffbg14/affffffffbg38/affffffffbg29/bg20/afdg11/df",
  "ffeffcffefdfffffffffeg20/dg29/dffeg19/d9fffffbg16/ddg40/dg17/d9g44/eedg21/eeg44/"]

/-- Packed bitset 43 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask43 : Nat := sunMask% [
  "g19/bfffffffdfffffffdfffffffdg35/bg17/bfffdg34/dg98/bfffbg31/bg17/bg74/dfffffffffbffff",
  "fbffffffffbfffffbfffddffbfffbg13/bfdf9fbbff9g20/bfffffbfdg20/bg21/bg34/ddg31/bffffffff",
  "fdg13/bg41/bfffffffffdg27/dg29/dg49/dg31/bg47/bg17/bg27/dfffffdg103/dg19/dg22/bg12/dg1",
  "67/dg17/dfdg23/dg10/dg48/dfffffffdfffbfffffdg41/bg16/ddg22/dg11/dg11/dg34/dg23/dg133/d",
  "fffffdg25/9g33/dg47/bg26/bg20/bg29/bg169/bfffffffffbfffffffbg23/bg29/9bg24/dfffbbg14/b",
  "g13/bfffbg15/dfffbfffbg23/bg38/bffffffffbg29/bg22/dffdg11/dfffdffffdffdg27/dg53/dg21/d",
  "dffdfdfdfbbg17/bffffffdffffffdg18/9g45/ddg16/dg13/dfffdg32/"]

/-- Packed bitset 44 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask44 : Nat := sunMask% [
  "ffff9b2f0f023f3f337f1f132fff023f4f0f2f0f0faf8f8a2fff063f7ff3af8f8a2f0f22ffaf02ffffff3f",
  "1f1fff9f132f0f0f3f3ff3g112/ae2fae223f3fb32f2e22g12/2f2e2f2faea22ffe22ffffffafaeaa2f3ef",
  "fff6e226f2e327f7f7f3fbf332f2f3a3f3fb3g112/ce5f44c6ffffff5f44475f5c465f4c4fffffff7f44c6",
  "ffffff7f6f76dfcdceff5466ff44f7dfccce5f555f5ff5575f6446ff5fd7ffff8affffff1fd5330f94024f",
  "d4461fe4ff0f8f0f4fc6c6fff5133fbfbfafaeaaffffffff84034f8f021f955f5f95132f8602bfdf9bffff",
  "cb8f05431f15730f04fb1ffc431f644f1f044f8f0cc33ff4f32f2f63ff8cff0f1463ff3543ffffffff375f",
  "fff5732f14c71f1fdbffff8a4ff4471ff73f1ff5130fff02ffffff0ff40f0fff820ff40f2fff228fff8a2f",
  "f622fff4824ff4921ff51f1fff130ff4221fff9fffff9a8fcccabf77b38f5f02ffffffff460fff663fff44",
  "82aff402af7f228fcf8ecf5422ff66f2cf44029f559fbfd5138fecfag10/eaff4446ff55730ffc420f1643",
  "1f444f0f044f0f04c24ff446ffffff8f8cfa2f266fff4f46fffffffff55f1f95532f26f25f3fd3ffff8f4f",
  "444f1f153f1f151f2ff40f1f6c0f0f240f0f84affff50f6f6f6f8f8e9f0f4f2fff040f4ff40f1f171f1f95",
  "1f0f040f9f9f9fffffff8f44421f55330f44321f5f13ffffff8fccaf8f44831ff602ffffffcfccfa0f4422",
  "ffffff4f44421f5d3fffffff0f44021f5f93ffffaf2f26223fb73faf262a2f36223f6f2f2f262f3f26a22f",
  "ff622f2f22afaeeb2f2622ff26226f26223f3f3f3fb7b36f2622g11/befccff9f9ffb8f8cfb9f9dfb9fcdf",
  "faffcff8f8cfbfffcfbefffff9f9dfb8f9ffbffffffcffcfb9f9dff9f9dfbafaefbbf9ffbfffffacf9cffd",
  "f9dfbcf9cfacf9cfadffcffffbeffff9cfbcffcfaefbffacfbcfacf9cfaffbefadfdcffdf9dffffffffcf9",
  "dfadfbffbfffffacf6c469f7d331f2c021f3e025f6c0f0f2e0fffffff8ffc8a6f2ff2ffacfaffffffff2c0",
  "2ffffff3f3f3f9fbd9bff2c221fbff3ffff9b1f9593ffffff3fb73f1f9513g12/5fd5d71ff5177fff779f9",
  "dfb1f9533ff9513ffb7371f951fffffff1f95135fdfdfffffaa2f2f223ff73b6f666effffff3f66ffff2f2",
  "f3f37b33ff733ffffffafaeaaaf2e22ff2632ef66223f373f3fbf333f3e2a3f3fb3ffff8e1fcfaa1fffb31",
  "fcfc21fdf831fdfcf5fdf8f1fcf83ffffff3fffa29fcf8a9fdfe2ffff8f5fff821fff9f1fdf93ffffff1ff",
  "f93ffffce2f1f22ff5f3baf9f9fff1fff3f5f0fffffff7f5fd72fff222fff22ffffff2f1f23ff1f026f3f2",
  "a3f1f1f3fff77af5f023f3fbfffffdf1f1f9f3f3fbf1f159f1f159fff559f1f5f9f3f37bf3ff7bf3f3fbfb",
  "f9f9f1f15bfff159f5f1fff1f159f7fd5dfff159f3f1f9fffff9fff0d8f1f17bf2f848f4f54cf1f559f0ff",
  "48f0f048f0ff49f2f2fafdfcccfff44efff048f4f04cf9f159f1f959f0f04ff1f5fbfffff9bff1513df9db",
  "b5f151b5f1f53df551f5f15ff5f15f37ff7737f7ff3dfdddfffffffff555f7f3733ffffff5fd557ffffbbd",
  "f1f9fffffcf4ff4f7ff55775f44474f744f5fd55f4f45cf4f45c74ff5477f7f77ffffff4f44e7ffffff4f4",
  "4475f555f5fd5d76f44475f5fd7"]

/-- Packed bitset 45 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask45 : Nat := sunMask% [
  "ffff9b2f0f023f3f333f1f132fff023f4f0f2f0f0faf8f8a2fff063f3ff3af8f8a2f0f22ff2f02ffffff3f",
  "1f1fff9f132f0f0f3f3ff3g112/ae2f2e223f3f332f2e22g12/2f2e2f2f2ea22ffe22ffffffafaeaa2f3ef",
  "fff2e226f2e327f7f7f3fbf332f2f323f3fb3g112/ce5f4446ffffff5f44475f54465f444fffffff7f44c6",
  "ffffff7f6f76dfcdce7f5466ff44f7dfccce5f555f5ff5575f6446ff5fd7ffff8affffff1f95330f94024f",
  "d4461fe4ff0f8f0f4fc6c6fff5133fbf3fafaeaaffffffff84034f8f021f955f1f95132f8602bf9f9bffff",
  "cb0f05431f15730f04f31ff4431f644f1f044f0f04c33ff4f32f2f63ff8cff0f1463ff3543ffffffff375f",
  "fff5732f14471f1fd3ffff8a4ff4471ff73f1ff5130fff02ffffff0ff40f0fff820ff40f2fff228fff8a2f",
  "f622fff4024ff4121ff51f1fff130ff4221fff9fffff9a8fcccabf77338f5f02ffffffff460fff663fff44",
  "82aff402af7f228fcf8e8f5422ff66f2cf44029f551fbfd5138fecfag10/eaff4446ff15730ff4420f1643",
  "1f444f0f044f0f04c24ff446ffffff8f8cfa2f266fff4f46fffffffff55f1f95532f26f21f3fd3ffff8f4f",
  "444f1f153f1f151f2ff40f1f640f0f240f0f04affff50f6f6f6f8f8e9f0f0f2fff040f4ff40f1f171f1f95",
  "1f0f040f9f9f9fffffff0f44421f55330f44321f5f13ffffff8fccaf0f44831ff602ffffff8fccfa0f4422",
  "ffffff4f44421f553fffffff0f44021f5f93ffffaf2f26223f373f2f26222f36223f6f2f2f262f3f26a22f",
  "ff622f2f22afaeeb2f2622ff26226f26223f373f3fb7332f2622g11/befccff9f9ffb8f8cfb9f9dfb9fcdf",
  "faffcff8f8cfbfffcfbefffff9f9dfb8f9ffbffffffcffcfb9f9dff9f9dfbafaefbbf9ffbfffffacf9cffd",
  "f9dfbcf9cfacf9cfadffcffffbeffff9cfbcffcfaefbffacfbcfacf9cfaffbefadf9cffdf9dffffffffcf9",
  "dfadfbffbfffffa4f6c461f3d331f2c021f3e021f6c0f0f2e0fffffff8ffc8a2f2ff2ffacfaffffffff2c0",
  "2ffffff3f3f3f9fbd9bff2c221f3ff3ffff9b1f9513ffffff3fb73f1f9513g12/5fd5d71ff5177fff779f9",
  "dfb1f9533ff95137fb7371f951fffffff1f95135fdfdfffffaa2f2f223ff7336f6666ffffff3f66ffff2f2",
  "f3f37b33ff733ffffffafaeaa2f2622ff26326f26223f373f3fb7333f36223f3fb3ffff8e1fcfa21fffb31",
  "fcfc21fdf831fdfcf1fdf8f1fcf83ffffff3fffa29fcf8a1fdfe2ffff8f5fff821fff9f1fdf93ffffff1ff",
  "f93ffffce2f1f22ff1f33af9f9fff1fff3f5f0fffffff7f5fd72fff222fff22ffffff2f1f23ff1f026f3f2",
  "23f1f1f3fbf772f1f023f3fbfffffdf1f1f9f3f3fbf1f159f1f159fff559f1f1f9f3f37bf3ff7bf3f3fbfb",
  "f9f9f1f15bfff159f5f1fff1f159f7fd5dfff159f3f1f9fffff9fff058f1f17bf2f048f4f54cf1f559f0ff",
  "48f0f048f0ff49f2f2fafdfcccfff44efff048f4f04cf1f159f1f959f0f04ff1f1fbfffff9bff1513df9db",
  "b5f15135f1f535f551f5f15ff5f15f37ff7737f3ff3dfdddfffffffff55577f3733ffffff5fd557ffbfbb5",
  "f1f9fffffcf4ff4f7ff55775f44474f744f5f555f4f454f4f45c74ff5477f7f77ffffff4f4467ffffff4f4",
  "4475f555f5fd5576f44475f5fd7"]

/-- Packed bitset 46 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask46 : Nat := sunMask% [
  "ffffffefcfdebfbfbfff9f9fffffbfbfdfbfbfbfffffffffbfff9g15/cffeffffceg10/dfffffffff9f8fb",
  "fbg117/3faeb6bfbfbf7f2f36g12/3f3fffffffffaffefeg21/e6effffffff7f7fffffffbfffbfbfbg117/",
  "dfcfdfffffff5fc45fffdfdf5fdg23/ef76ffdffeffdff6g24/dfeffeffdg15/3ffff7g12/7ff7ff3g23/b",
  "fbg11/ef67ffffffbfb77fffffffbfbg17/e75fffffffffccffffffdffff7g22/efe7ffffffffdff7fff5g",
  "11/75fffffffffdfdg25/5fff5fffffdfffffff7g11/6ffc4fffff7eefffce6ffffefffcfeffffffdffd7f",
  "ffffffcffdeeg122/4656ffffffdffc56ff9fff9f555fbf37ffffffffcff456g12/ef3g18/ddfffffffafa",
  "fffdfbfdg13/bfbfffffbfbfffffffbfffbg17/bfffffffafffbfefefffffbfbfffffffbfffbfffffffefe",
  "fefbfbfbg10/ede5f55f75f5ff7ffdfdg19/7ff667ffffffffddg20/dffdffffffffcfddceg12/afa6f73f",
  "b7bfbfa6bfffbfbfffffff3fb7ffffffff6fffe7ffafafbfbfff6faff7fff6efffffffffbfbfffffffefaf",
  "ag13/efcfff9f9fffdffdffffffff9fddffbg29/cfbg17/bdffffffffafafffbf9g11/beg16/bg24/effff",
  "bffeffbffffffffeffbefeffffffffbg14/effbg117/bf9f9fffffff3fb73fff9f9g19/5ffdd7ffff77bf9",
  "dff5fdg15/9fbddfffffffbfbfbg13/afffbfffffff7fe67eg14/bfffffffff7ff777ffffffafbffeefaff",
  "fffa63effffffbfb73fffffffbfbfbfffbfffffffffbfcffebfffbfffcffeffdfdfbfdfdg25/bfffaedfff",
  "ffffffcfffffff9fff9g17/bfffffff7fff76ff5f3fff9f9fff9fff7fdf5g23/26ffffff6fdfffff3f07ff",
  "ffffff7f1g11/dg28/7ffffdddffff7g30/dg11/dfffffffdff5dg10/ddfffffdg117/171fdf9dbf5f151f",
  "ff9fdfffffffffbg12/777g21/ddg23/bfdfbf9g109/"]

/-- Packed bitset 47 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask47 : Nat := sunMask% [
  "g30/bfffffbg11/bg53/bg335/dg11/5ffcffffffff5g107/7ff7g50/bg167/7g23/eg38/dg134/dffcfff",
  "fffff9g17/dff5g35/dg14/dg65/eg56/effdffdff5g29/7ff7g11/dg20/dffdg11/dg14/aff6ff3fffffb",
  "ffeg14/3ff7g20/bg53/eg23/dg407/ag41/7ff7ffffffffag23/bg29/bfffffbg17/bg29/bg23/bg158/d",
  "g56/dffdg11/dg134/7g32/7g164/"]

/-- Packed bitset 48 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask48 : Nat := sunMask% [
  "g10/dfffffffffdg11/dfbfbg11/bfff9g15/cfffffffdg21/df8g135/eg55/eeffffffff7f7g15/bg119/",
  "cfdfffffffffc7ffffffffdfdg23/ef7effdffeffdg115/eg10/7g28/ef7fffffffffccg11/7g34/dfffff",
  "fdg11/75fffffffffdfdg35/dg23/5ffffffeefffcefffffffffcg12/7fffffffcffdeeg122/cf5eg14/9f",
  "ff9fdf5fbfbg29/bg33/dfbfdg15/bg15/bfffbg17/bfffffffefffffffefffffffbg19/efffffffbfbg12",
  "/efff7g10/dfdg23/6fffffffffddg34/dddg15/efffffb7bfffe6ffffbg12/7g12/efffafafffbg12/eef",
  "ffffffffbg27/efcfffffdg15/9ffdffbg29/dg29/afffffffdg227/dg12/7ffff9g35/bfffffdg17/bg11",
  "/bg15/efffbg49/efbffeffaffffffefeffffffffb73fffffffffbfbfffbfffffffffbffffeffffbfffcff",
  "fffffffbfdfdg29/eedfffffffffcfffffff9fff9g17/bg15/5f3fffffffffdfffffdf5g23/2effffffffd",
  "fffffff9fffffffff7f5g11/dg33/dfdffff7g42/dg10/7dg10/ddfffffdg119/1g17/dg47/dg139/"]

/-- Packed bitset 49 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask49 : Nat := sunMask% [
  "g20/dg11/dfffbg11/bg19/dg29/dfffffbg335/cg11/cfffffffffdfdg29/dfffffdg35/dg90/7g40/dg4",
  "7/dg29/dg69/eg23/dg11/cffdg142/9fff9fdfffbfbg29/bg33/dfbg17/bg15/bg29/eg35/efffffffbg1",
  "2/efffff7ffffdfffffdg35/ddg20/dg11/cfddg14/bfe6ffffb7ffffeeg14/bfb7g16/afffffbfffffbg1",
  "7/bg27/efcfffffdg15/9ffdffbg59/efefffffdg59/bfffffbg23/bg17/bg225/ag53/efbg21/bfb7g16/",
  "bfffffffffbfcg17/dfffbfdg51/bg37/5fffffdfffffdfffffdg35/dg17/7g54/7g65/dg124/5fffff9df",
  "fff7dffff9g189/"]

/-- Packed bitset 50 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask50 : Nat := sunMask% [
  "ffffffefffdeg10/9g11/bfbg11/bfff9g23/cg11/dg11/8g352/77fffffff5g65/dffffeg23/7g15/7g42",
  "/eg41/5g17/dg42/7g16/7g11/dg29/7fffffdfffffff7g15/dfffffffefffceg22/7fffffffcffdeeg124",
  "/56fffffffffc5fffffff9ff55ffff7g48/dfffffffafffffdfffdg120/efffdf7g30/7g14/dg32/effdce",
  "g12/affff7ffffbffff6bfffffbfffffff3ff7ffffffff7g27/eg37/eg14/dffffffff9ffdffbg59/ag233",
  "/bfff9g10/73fffff9g19/5fffdg31/9g11/bg17/afffbg37/7g11/effffeg18/bfff3fffffffbfffbg13/",
  "bffffeffffbg11/dfbfffdg29/aeg10/cfffffffbfff9g17/bg17/bfffff9g11/dg41/cg11/9g11/dg28/7",
  "ffffffdg35/dg11/dfffffffdfffdg10/ddfffffdg131/3g77/bfffffbg109/"]

/-- Packed bitset 51 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask51 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bfffafbg15/bbffffbbg18/efffaffffffbg128/bfbbg21/efeg12/efffffffb",
  "fffffffbbffeefag152/efeffffddfffdg11/ddg10/effeffffffffdffffffdffdfcfcefffffffffdfffff",
  "fcfffffdg41/cg24/eg10/dfffffeeg10/dg11/dg22/efffffcg12/dfffcg17/ddffffdffffffddg16/dff",
  "ffffdfffffdg25/cfffdfffffffeffccfcffffeffffdfffffffefffcefffffffffdffdfffdg13/efffeedg",
  "21/bfffffbbg16/bfffdg13/bfffdfffffdfbbfffffbffdfbbg10/bffffffbg20/dffbfffffbfffffbffdf",
  "ffffafeffffffeg14/dffeffbg23/9fffffeffeffbffbg15/dffffffbfaffc9f9fffffcfffffcffcffffff",
  "9fefffefefffdfdfffbfffff9fcffecg10/d9fcffddfdfffbg23/bbbfff9fffffffbffeaffffeffbfffcg1",
  "2/effffbbfffffffffeceg16/9bffffbbg14/bfbfffaeafffffbbffffffffeeeg15/afaeg16/bfffeefaff",
  "ffffffbfbfffafabg20/dffbfffffb9ffffbffffffbffdffcfcfffffffffeffffffffdffdfbffbffffffff",
  "fefbg14/affbffdg17/9ffbffffffcg13/bfffffdfffcfffffefbfffffffffdffffbfffffbdfdg15/efbff",
  "effbffbg15/dffffbfbfbfff9fffffffbfae8fffffffbfff9fffag18/dg16/bd9fffffffffbg25/bfdfffb",
  "bg12/dfdfffdg17/dfdg13/bg15/bdbfdfdg36/eg26/efffeeffbffbg10/bbg16/aeffbfbbg16/bbg12/bf",
  "dfffffff8fffdg13/eeffdfeedfdffbffffdfdfffag19/dfff9bg17/bg36/effffeg11/bfffffbeg17/eff",
  "ffeg20/bfbg11/dfffddff9fff9fffffffbfffbfffffffffdfffdfffbfffff9fdfdg11/dddfffbf9g21/9f",
  "bfffeeefcffdff9fddffcffcefffccffcfffbfafafaffffdefffdffffffdffcfceg10/9dffefadffdfdfbg",
  "16/dfbffffffdfffdfdffdfffffdg23/ddg10/ddg23/bbg26/eeefcfffdfffffffcfefcfcfffffcg17/dg1",
  "1/cfcecg13/efefffffffff"]

/-- Packed bitset 52 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask52 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bfffbfbg16/bffffbg19/efffeffffffbg128/bffbg36/efffffffbg11/eeg15",
  "4/eg11/dg11/ddg10/eg11/dffffffdffffefeeg22/dg41/dg41/eeg22/dg22/efffffeg16/dg23/dfffff",
  "fdg24/dg59/dfffffffefffcefffffffffdg20/efffeedg28/bg16/bfffdg13/bfffdg19/bg42/bfffffbf",
  "ffffbffdfffffbg29/bg35/bffbg15/dg14/9g11/dffdffffff9fffffefefffdfdfffffffffbg19/cffddf",
  "dfffbg53/eg12/eg15/eeg17/dg23/bfffaefffffffbg26/ag23/eefbg14/bfabg20/dg48/dffdfbg12/eg",
  "16/bfffffdg126/dffffbg15/bfbfdg15/ag18/dg28/bg32/bg38/dg29/bg69/efffeeffbg13/bbg16/bff",
  "fbfbbg16/bbg12/bfdfffffff9g17/efffffeedffffbffffdfffffag23/bbg17/bg78/eg47/dfffdg21/df",
  "ffdfffffffffdg23/dg21/9fffffeeffffffff9fddffdffdffffffffdfffffbfaffffffdg11/dffefeeg16",
  "/bdffffdg20/bg58/dg139/"]

/-- Packed bitset 53 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask53 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bfffffbg16/bg164/bffbg44/bg179/dg35/dffffffdffffffdg23/dg41/dg35",
  "/dg29/dg41/dg22/dg12/dg29/dg43/dfffffffffdg11/dg37/dg28/bg20/dg17/dffffffffbg11/bg17/b",
  "g20/dffbfffffbfffffbffdg71/bg147/bg11/bfffdg18/bg10/dg17/dbg35/bg26/bg26/bg38/dg21/bff",
  "dg23/dffffbg35/dg131/bg17/bg111/dfffffdg19/dg30/dffdfdg71/bg35/bg47/dg17/dfffffdffffff",
  "fffdg23/dg22/bg104/bg107/9g21/dg17/bg13/dfffffffffdg23/dfdg20/bg12/dg33/dg11/dg67/dfff",
  "dfdfffffdg17/dg41/"]

/-- Packed bitset 54 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask54 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bfffffbg16/bg164/bffbg44/bffffffffbg286/dg65/dg63/dfffffdffffffd",
  "g17/dffffffdg59/dg11/dg10/dg26/dg28/bg20/dg17/dfffffdffffffffbg23/bg23/bfffffbfffffbg3",
  "8/bg23/9g11/bg18/dg14/9g11/dffdffffffdg11/dfdfffffffffdg16/dffffffffdg28/bg12/bg11/bg2",
  "2/bg28/dbg26/bg35/bg65/dffbg11/bfffffffffdffdfdg18/dffdfbffbg11/bg17/bffdg131/bg15/bfb",
  "g98/bg38/dg107/bg35/bg20/bg12/bg13/dg17/dfffdfdffbg53/bg59/bg44/bg17/dg15/bg13/dfffdff",
  "fffffffdg16/dffffffdg21/bg39/bg70/bg58/dg139/"]

/-- Packed bitset 55 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask55 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bfffbfbg16/bffffbg19/efffeffffffbg128/bfbbg36/efffffffbfffffffbf",
  "fffeg154/efeffffddfffdg23/eg11/dffffffdffdffffeg16/cfffffdg41/dg35/dfffffeeg22/dg22/ef",
  "ffffcg12/dfffeg18/dg11/ddg29/dg25/cfffdg13/cffffeffffdfffffffefffcefffffffffdffdfffdg1",
  "3/efffeedg21/bffffffbg16/bfffdg13/bfffdffffffffbg10/bg39/dffbfffffbfffffbffdg29/dfffff",
  "bg35/bg139/dg16/effffffeg28/ecg39/bg14/bg26/ag19/bffffefbg16/bbg20/dg21/bg26/dffffbg35",
  "/dg147/bfffbg15/bg73/bfdg17/dfdfffdg19/dg13/bg17/bfdfdg63/efffeeffbffbg28/aeffbfbg18/b",
  "g14/dg32/edg11/dg28/bg17/bg60/eg17/effffeg20/bfbg31/bg27/bg23/bg21/9fffffeeffcffdfffff",
  "fffdffdffffccffcfffffafaffffffdffffdffffffdffcffeg17/dffdfdg20/bffffffdfffdg47/dg23/bb",
  "g26/eeefcfffdfffffffdfffdfcfffffcg17/dg11/cffecg13/eg11/"]

/-- Packed bitset 56 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask56 : Nat := sunMask% [
  "g23/bfffffbff7fffbg11/bg19/7ffbg23/baf7fffff7g117/bffffbffffffff6efbg36/efeffeffbfffff",
  "fefeff2effff7ffffffffbff7fffbf3g119/57g10/67ffffffffdf5g12/dg16/cffeffdffffffdffffeffe",
  "fffffffff7g10/7g90/7g11/7g17/7g10/eeg11/7g34/dffffffdg11/7fffff7fffff5g47/7g20/effffef",
  "ffffffffcg11/7ffffffffeff7fedg13/dffbff7ffbff7ffbg14/7fffff7g17/cfffff5ffffffffbff6fff",
  "ff7fffffdffbffeffbg14/dffffffffbfffffbfffffbffdfffffbg29/bg23/9g11/bfffffffffdff7ffffb",
  "5fffff7ffffffff9fffffdffdffdff5g14/efffffdfefffffffffeff6ffdffffffff7ff8ff5ff9fbg11/df",
  "fffff7g20/dffdffdff5ffdg11/efddfeg12/eff6ffdfdfffffffffdff5g14/bff7fffff7ffffe6g14/bfb",
  "7fffff7g10/ag11/affffffeffffaeffffbg11/ag17/dfffffdffbg11/b9ffdfffffdffdg20/dffdffffbf",
  "ffffffffefbffffffffdffbafeffbbfdg17/bffbg30/efffffffbffeffffffffbffffffffaffffffffbfff",
  "ffffffefbffaffbg20/bffeefffffefbffffffbfbfffffffffeg13/eg14/bffffffbfbfffffbffbfffffab",
  "fbg11/dffbfffffffff7fffffffbg15/5g22/dffffffffbffbfffff97g10/bg20/bg21/7g11/7g14/efeff",
  "effaffffffefefff7fbffb7g10/bffbffbfffffffff9fdffbfffffbffeffbffffffbfdg26/effcffedffff",
  "bg12/9g17/bg11/bffffbfffffbg41/eg17/bfffffeg12/efffffbg11/dfdg23/57ffff7g23/dg29/d7fff",
  "ff5g124/57fbff9dfbff77g14/dfbdg35/dg140/"]

/-- Packed bitset 57 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask57 : Nat := sunMask% [
  "g36/bg11/bg19/7g153/bg13/eeg40/effeffbffffffefeffffffff7g15/bfbg119/dg11/e7ffffffffdfd",
  "g12/dg16/cffeffdg24/7g101/7g11/7g28/eg12/7g34/dg18/7fffff7g53/7g20/effffefffffffffeg11",
  "/7ffffffffeffffeg14/dfffff7fffff7g17/7g23/cfffff5g17/7g29/dg29/bg29/bg35/bg17/bg15/bg2",
  "9/efffffffeg27/efffffbfbg18/7g29/7g14/efddfeg18/dg14/5g14/bffffffff7fffff7g14/bfb7g16/",
  "bg11/bg17/bg29/dfffffdg15/9ffdffffffffdg53/efffffbfdg17/bg41/bffeffffffffbffffffffefff",
  "fffffbg14/eg282/efeffefffffffffefeffffffffbg17/bfffffffffbfdg21/bfdg51/bg29/bg52/eg56/",
  "dg23/57ffff7g54/7fffff5g124/dfffff9dfffff7g16/bg177/"]

/-- Packed bitset 58 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask58 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bg22/bg167/bg44/bg33/bfbg395/dffffffdg107/dg26/dg16/bg11/bg38/df",
  "ffffdffffffffbg23/bg14/dffffffffbfffffbfffffbg38/bg23/9g11/bfffffffffdffffffffdg14/9ff",
  "fffdfffffdffdg20/dg29/dffdff9g169/bg59/dfffffdffbg11/bg12/dg20/dffdffffbg11/bffffffffd",
  "ffffffffbbfdg17/bffbg38/bg20/bg66/bfbg77/dffbg17/bg38/dg153/9ffffbfffffbg12/bg31/dfffd",
  "ffffbg30/bg11/bffffbfffffbg84/bg11/dfdg23/dg29/dg36/dg127/bfffdfbg198/"]

/-- Packed bitset 59 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask59 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bg47/eg142/bg38/effeffbffffffefeg24/bfbg318/7g29/eg11/7g34/dffff",
  "ffdg17/7g53/7g20/effffefffffffffcg20/effffedg13/dffbff7ffffffffbg38/dfffff5ffffffffbg1",
  "7/bfffffbg14/dg14/bfffffbg38/bg23/9g11/bg18/dg14/9g11/dffdg14/efffffdfeg27/affdff9g47/",
  "dff7g14/effffeg33/7g29/7g16/bg17/bg11/bg47/dfffffdffbg11/b9ffdffffffffdg23/dffffbg20/d",
  "fffafffffbfdg17/bffbg38/bffeg17/ag47/bfffffffffefbffffffbfbg38/bg14/bffbfffffag174/efe",
  "fffffeffffffeg38/bffffbfffffbg12/bg40/bg42/bffffbfffffbg41/eg36/efffffbg11/dfdg23/57ff",
  "ff7g53/d7fffff5g127/bfffdfbg198/"]

/-- Packed bitset 60 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask60 : Nat := sunMask% [
  "g23/bfffffbffffffbg11/bg19/7g27/af7g140/bg36/effffeffbffffffffeg20/7fffffbg119/dg11/e7",
  "g10/dg12/dg16/dffeffdffffffdg131/7g17/7g11/eg46/dffffffdg92/effffefffffffffcg20/eff7fe",
  "dg16/bff7ffffffffbg38/dfffff7ffffffffbg20/eg17/dffffffffbfffffbfffffbffffffffbg29/bg35",
  "/bg33/bg29/eg35/ag56/7g19/eg33/7g17/7fffff7fffff7g34/bg41/bg17/dfffffdffbg21/dffdg20/d",
  "ffdffffbg24/afeffbffdg51/efffffffbg20/ag18/effffaffbg119/dffbfffffffff7fffffffbg15/5g2",
  "2/dg29/bg54/7g14/effffeffaffffffefeg20/bfffffbfffffffffbg10/bffeffbffffffbfdg32/edffff",
  "bg53/bg41/eg17/bg18/eg17/dfdg23/d7g65/5g131/dfbg18/dffdg35/dg140/"]

/-- Packed bitset 61 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask61 : Nat := sunMask% [
  "ffffbf2f7fbf3f3fb3ffbfb3bffffbffffff3f3fffafefff3fffbf3f7fffffffff3f6ff3ffafag21/bfaf7",
  "f3ff3g112/aebfefba3f3ff3ffae22g12/3f3g35/6faf6f6e3g19/7f7ff7g112/ce7feg11/e76fdffddf5f",
  "fdg20/7fef7g10/dffffffffdfefceg16/ceffffd7ffff9g10/7b3g10/dffffeg17/7ffffffbfffffag10/",
  "e8fffff0ag15/efaffff9bffffffffef7f7ff577ffe4ffdffddf7ff4ff5ffdffdfeff7g18/5ff4fffffddg",
  "23/cfdfffdfffffee5fff7f7ffffffff777ffffdfffffff5ffdff4ffff65ff7df6fff6fefffce7ffff7fff",
  "cff5ff7d7g12/cffceedfffdffffffefffffaff77b3ffff32ffffffff76g10/64f2g10/afffffaeff74f3f",
  "f6effff663g16/cg13/eff6ff6fff573fffc52dfbfdb1f74ff9f3dff8ff4f2g12/cfbffa3f26g26/afbefb",
  "5f3fd3g114/effffeff7777ffe6f6ffffdg10/dffef64ff7ff7eg10/dffff66f7ffffff6f764g29/afffef",
  "b2ffb7bfffa6aeffbffbg14/e6f2ffffffffafffffbffbffffffffeeefffeef2g14/beaag12/efeg27/bg1",
  "7/efffffffbdff9fbg12/eg14/afbeg230/1fffb3ffffffffbfbf9fbd9bg12/5ff5f71ff79fffffffffbff",
  "b9fb5fbg10/37g12/9fbd9b7fffffffffafafffbffff73fffe67eg14/3fffbfbfff3ff7bfffffffefbfaab",
  "f2effff2fbfff7733g12/bfbfaaff3fb7fffffebfffbeffffbbffeffa9fff9f9fffffdfffffffeffbg10/e",
  "fffffaa9ffffbffff8fdfffbbg22/9bfffffe7ffff7ff7ffbffbfffffffff7f7fffffffff7f7ff7efffff6",
  "g11/7f3fffff3fffff7ffbg12/effffa7f3fffffffdf1f7fbf3fbfbfffbd9f9fbfdfff77ff1f7fff3f3fff",
  "3ff7bf3fffbfffff9f1f37ffff7d9f5f7g17/bd9f7f3f9fffffffff7fff3f37ffffe4ffdffdff1f75ff5ff",
  "dff9f24ff8ff7ffaf2fffdffdg10/2cffcf66g14/bfbdff5f7g13/73ffffbbffff1bdfffdbffffffdfffff",
  "5ffff37g27/dfffffbbg16/bfdfff9fffffcf6ffff7ff75f7ffe447dffddf5ff5ff5f7dff4f6fffcfffff7",
  "f7f7fffffff5f64f7ffffff4f6667g12/effeff5f7fd7"]

/-- Packed bitset 62 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask62 : Nat := sunMask% [
  "ffffff6fffff3g23/3g11/bg171/aebfffba3ffff3ffff3g13/3g39/eg143/ceg15/77fffffdf5g23/7fff",
  "7g41/ceg10/9g11/bbg10/dg35/bg11/cg24/bffffdg11/7g17/dg71/cg11/eeg22/dfffffffdffdffffff",
  "ffdfffffefffffefffceg30/cffdeeg125/efffffffffc5fffffdfbg65/afffffdfffdbg119/eg16/dg19/",
  "7g20/eg42/affffffbfff7bffff6bffffffbg35/bg10/eg37/eg29/bg17/effffffffdg32/ag233/9fffbb",
  "g10/bfffff9bg18/5ff7g13/bfff7g26/bfffbg13/afffbffff73ffff67g25/3ff7ffffffffeffffafffef",
  "fffffbg19/bffffbg11/ebfffbeffffbbg12/9fffffdg27/aag10/cg29/bbg17/bg83/bg75/7g162/bbfff",
  "f3ffffffbg70/bfffffbg109/"]

/-- Packed bitset 63 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask63 : Nat := sunMask% [
  "g20/bffbfffffbg12/afefffbfffffbg16/bffbg29/bffbg128/aebbg52/bfefeeg154/efeffffddfdffdg",
  "22/eg21/dfefeeg16/cfffffdg29/dg47/dfffffeeg22/dg22/efffffdfffffeg10/eg30/ddg29/dg29/dg",
  "10/dffeffffeffffdfffffffefffcefffffffffdffdfffdg13/efffefdg21/bffffffbg23/bg10/bfffffb",
  "ffffffbg10/bg93/bg35/bg139/dg13/efffffffffeg25/effecg39/bfbfffaeaffffffbg14/eefaffffff",
  "ffaffffffffbg14/effag16/bag69/dffdg14/eg14/eg249/bfdffffbg18/dg16/bg16/bg17/bg67/efffa",
  "affbg13/bbg17/effbg19/bbffeffbffffffbg16/bg10/efffffaadfffffffffdfdfffbg23/9bg17/bffbg",
  "47/bfffffbg26/effbg15/bfbfbg25/bfbfffbg27/bg23/bg19/bfbfffffeeffdffdff9ffdffdffdffffec",
  "ffcfffffafafffdffdg10/bdffcfeeg17/dffdg22/bffffbbg52/dg23/bg27/eeefdfffdfffffffdfffffc",
  "fefffcg17/dg11/cfeeeg13/eg11/"]

/-- Packed bitset 64 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask64 : Nat := sunMask% [
  "g36/3g11/bfffbfff7g11/6fffffffeg23/ag135/aeb7g52/efffeeg154/e7fffffddfdg23/7fef7g21/ef",
  "eeg16/cg23/b7g10/dg29/bg17/cfffffaeg22/dg22/6fffffdg19/7g27/dg24/dg35/dfffffff7ffdff5f",
  "ffff7fffdfffffffefffce7ffff7fffcg20/efffeedg19/7fb3ffffbfffffffff7g11/7g13/afffffefff7",
  "ff7ffffffffefbg48/7ffffffff7fffff3ffffffff7g20/3g29/bfffffbffbg122/77f7fff7f7ffffdg15/",
  "77ff7fffeg28/eeg39/b7bfffa6bffffffbg26/ag18/eefffeefbg60/bg26/dffdfbg12/eg14/efbg254/b",
  "g12/dff5ff5g17/dg31/bg69/efffeeffag13/bg17/bfffbg19/bbffefffffffffbg33/eedffffbffffcff",
  "fffbg23/bbg17/bffbfffffffff7f7fffffffff7f7ff7g18/7g29/efffffffbg31/dffff7ffdg29/dfffff",
  "ffffdg23/dfffffdg126/bg10/dfffffffdfffff7g33/dg23/bg115/"]

/-- Packed bitset 65 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask65 : Nat := sunMask% [
  "g12/3f3fffffbg15/7f7fffffffff3fffff7f7fffffffffbf6fffffag29/bg123/3f3ff3ffbf3g51/6fbff",
  "feebg154/77fdffddf5g27/7g10/dg12/dg17/dg23/bbg10/dg29/bg16/edfffffeeg15/efaffff9bg16/7",
  "7ffffffdfffdf7fffff5g29/dfffffffffdg25/dfffdg29/dfffffffdffdffffffffdfffffefffffefffce",
  "fffffffffdffffffdg13/cffdeg139/dfffffff7fffff7dg20/dfbg33/effeffdfbg125/7f7g31/7g19/7e",
  "g11/ecg40/7bfffffbffffffbg26/effffffffbffffffffeeffffeffag86/bdffbg14/eg14/effeg246/bf",
  "9fbf9bg18/9g13/bffbbfbffbg10/bg17/9bg21/73ffff77g25/7ff7ffffffffefbffaffaeffffafbfffff",
  "bg18/bffbg19/bbffffff9fffffbfffffdg21/efffffaa9fffffffffdfffffbbg22/9g18/bffbg47/7ffff",
  "f3ffffffffbg36/3fffbfffffbfbg11/7g11/bfffff3fffbfffffbf3fffffffffbg23/bg19/3ffffffff7f",
  "ffffdff1fffff5ffdffffffffcfffffafffffdffdg35/dffdg21/bbffff3ffffffbg18/7g33/bg17/bg21/",
  "77f7fff7ffdffddf5fffff5f7dffffffffdg17/5fe6f7ffffffffeeg17/effffffff"]

/-- Packed bitset 66 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask66 : Nat := sunMask% [
  "ffb0f8fffff9f223faf02ff8f171fdf02ff9f428f8f4f4fcf133f9f020f8fbaafaff20f8ff22fef220faf1",
  "39f9f931f9f1f3fdf020fff4f144ffffeafff1g11/3d5f4ff44fcf9f9f4ff44f5f3f0f7f37bfffffffff14",
  "0f4f154f6f5c4f5ff77f5f1f1f5f5fdfcf340f22f7ffffffaf227f2f232faff3377f23f72f32272f7f777f",
  "33bf3f2327ag13/2227ef22272f33b7bf333f3f3f37bf62272f4f444ffffccfffffffff4f4f57fd5f57f55",
  "f666e6fffffff566fff5755dfcecccff6445fce444fe6644f5fd55f575f5f5f55df5e5c4ff3151ffffd9f3",
  "f153f331fffbb9ddf77f57f331d1f7f75ffb33f1f3315ffbbbfbff33f3fffffff77555f33b73fffffffbf1",
  "f9ffffddf13959ffffd9f13951g13/13f71f57df5f7ff77fffffff33b7bf9b9dfff3951f13955ff7d75fff",
  "ffff139f1f3fbfbf13951f1f1f9fffffbf131f9f1f3f9f5f5fdf57ffdf131f9f5f5fdff33f9f575fdfdf9f",
  "9ff31f9f131fdf3f1fff73bfbf131f9f5f1f9ff31f9f1faccffffe8f1fb58f3fbf8f1ff5dfffffff1fa4af",
  "5ff4cf1fbfaf1fa58f9fac8fffff8f9fb4ef3ff48f1fb59f1fff9f1ff59fffffffaa662ffffcff1e540f0e",
  "4f0f9b755f8afc8f1a440f6f44ff3a6f0ffffffffaccfffa440g13/9bdd9f5f5f5f1fd5fffa444feaaffff",
  "ffdff9b9dffcaffff9f9dfffafdff8a8dffefffff9bafff8a8dff9b9dffffffff8f9dffaafdff9b9dff9b9",
  "fffdf9dffcecdffaa9ffffffcffaa9cfffedfffbb9dffaafcffaa9cffefdcffbafffffa9dffaadcfffedcf",
  "faa9cffbabfffffffffbb9fffbfddffab9cff46444fffffcf46544f464f4f57df5f4ff46fc64c4f4f444f5",
  "f6f4f5644cfcecdeff6444f46444f66444f57d5df5f5f5fffffff66444f82242fffffff1f351f8aafcf133",
  "55f16f40f02245g13/82258faaacffffffff02244f22242fffffff1b3f5f1f359f02240ff2262ffffcef06",
  "152f020f2ff3357f22f62f0af42fffffff122f2f0204af8a8cffff262f464f6fffffff13953ff3ff3f3f55",
  "bf4644ff222f2fffff8f42ff0f024f0f131f5ff3ff0f131f1f6f6f6f1a6f0f028fcf8e8f9ff20f0f0f2f4f",
  "22ff0f139f1f171f1f9f9f9f020f0f8aacaffffc9ffffffff66f5fd775dfc2f40f8f340fcf744ff62f0ff2",
  "248f8fae8ff664ffa2344fa2240fd3b51f933f9fffffff8aecg11/c8f22b62f0f8f0f13b55ff3f51f02940",
  "f5fdfdf12efff26a6afcecccff2850fffffff2f840f33951f139f3fdfbd9f46840g109/22f72ffffc8f0ff",
  "40f02ff0f17ff5f02ff0f13f51f4ff44fffffff0ff48f8ffc8ff2f48f46f44f22f49f1ff51f13ff1f1fff9",
  "f02f44g109/83052ffffdaf1af52f120f2f13157f52f5ff020dff4f456f126f2f8a05affa8ffff3552f021",
  "56ffffffff3f57ff75f3f1f1dbf4217af4f040ffffd9f4ff40f4f0f0f5f555f4ff60f7f151f5f75ff5f2f0",
  "fcf8c8fcf8c8fffc40f4f044fffffffff951f5f1f1f5f55ff4f0f0f3226affffeaf3a362g19/32272f7f66",
  "7f3a2f2f7226afbbaeaff227fff2366fbaaeaf33f73f333f3fff37bf32662f4ec44ffffecfffffff4e4f4f",
  "5f55df4ef44f4e444g13/4ec4cfcecccffe644f4e5fff6e445f5fd55f7f7f7f5f55df4f4c5"]

/-- Packed bitset 67 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask67 : Nat := sunMask% [
  "ff30f8fffff9f223faf02ff8f131fdf02ff9f020f8f4f4fcf133f9f020f8fbaafaff20f8ff22fef220faf1",
  "39f9f131f9f1f3fdf020fff4f144ffffeafff1g11/355f4ff44fcf9f9f4ff44f5f3f0f7f37bfffffffff14",
  "0f4f154f6f544f5ff77f5f1f1f5f5fdf4f340f22f7ffffffaf227f2f232f2ff3377f23f72f32272f7f777f",
  "333f3f2327ag13/22276f22272f33b73f333f3f3f37bf22272f4f444ffffccfffffffff4f4f57f55f57f55",
  "f66666fffffff566fff5755dfcecccff6445f46444f66644f57d55f575f5f5f55df56544ff3151ffffd9f3",
  "f153f331fffbb9ddf77f57f33151f7f75ff333f1f3315ffbbbfbff3373fffffff77555f33b73fffffff3f1",
  "f9ffffddf13951ffffd9f13951g13/13f71f57df5f7ff77fffffff33b7bf9b9dfff3951f13955f77d75fff",
  "ffff139f1f3fbfbf13951f1f1f9fffffbf131f9f1f3f9f5f5fdf57ffdf131f9f5f5fdff33f9f575fdf9f9f",
  "9ff31f9f131fdf3f1fff33bfbf131f9f1f1f9ff31f9f1fa4cffffe8f1fb58f3fbf8f1ff5dfffffff1fa4af",
  "5ff4cf1fbfaf1fa58f9fac8fffff8f1fb4ef3ff48f1fb59f1fff9f1ff59fffffff2a662ffffcff1a540f0a",
  "4f0f1b755f8afc8f1a440f6f44ff3a6f0ffffffffaccfffa440g13/9bdd9f5f5f5f1f55fffa444faaaffff",
  "ffdff9b9dff8affff9f9dfffafdff8a8dffefffff9bafff8a8dff9b9dffffffff8f9dffaafdff9b9dff9b9",
  "fff9f9dffcecdffaa9ffffffcffaa9cfffedfffbb9dffaafcffaa9cffefdcffbafffffa9dffaadcfffedcf",
  "faa9cffbabfffffffffbb9fffbfddffab9cff46444fffffcf46544f464f4f575f5f4ff46f46444f4f444f5",
  "f6f4f5644cfcecdeff6444f46444f66444f57d55f575f5fffffff66444f02242fffffff1f351f8aafcf133",
  "55f12f40f02245g13/02258faaacffffffff02244f22242fffffff133f5f1f359f02240ff2262ffffcef02",
  "152f020f2ff3357f22f62f02f42fffffff122f2f0204af8a8cffff262f464f6fffffff13953ff3ff3f3f55",
  "bf4644ff222f2fffff8f02ff0f024f0f131f5ff3ff0f131f1f6f6f6f126f0f020fcf8e8f9ff20f0f0f2f4f",
  "22ff0f139f1f171f1f9f9f9f020f0f8aacaffffc9ffffffff66f5fd7755f82f40f8f340fcf744ff22f0ff2",
  "248f8fae8ff664ffa2344fa2240f93b51f933f1fffffff8aecg11/c8f22b62f0f8f0f13b55ff3f51f02940",
  "f5fdf5f12efff22a6afcecccff2850fffffff2f840f33951f139f3f9fbd9f06840g109/22f72ffffc8f0ff",
  "40f02ff0f13ff5f02ff0f13f51f4ff44fffffff0ff48f8ffc8ff2f40f46f44f22f41f1ff51f13ff1f1fff9",
  "f02f44g109/03052ffffdaf12f52f120f2f13157f12f5ff0205ff4f456f126f2f0205affa8ffff3552f021",
  "56ffffffff3f57ff75f3f1f15bf02172f4f040ffffd9f4ff40f4f0f0f5f555f4ff60f7f151f5f75ff5f2f0",
  "fcf8c8fcf8c8fff440f4f044fffffffff951f5f1f1f5f55ff4f0f0f32262ffffeaf32362g19/32272f7f66",
  "7f322f2f3226afbbaeaff227ff32366fbaaeaf33f73f333f3fff37bf32662f4e444ffffecfffffff4e4f4f",
  "5f555f4ef44f4e444g13/4e44cfcecccffe644f4e5fff6e445f5fd55f7f7f7f5f55df4f445"]

/-- Packed bitset 68 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask68 : Nat := sunMask% [
  "g109/7ff67fffffffff9g11/3f5fffffffff9f9ffff64f7fbf3g15/570f6fbg17/7f1g11/bg109/cfffdg1",
  "5/dfffffffff77f77f76ee7g19/cfdefff6ce5fefcg15/d7df5fffdfffdfdfdff71f1fffffffff9fbfffdf",
  "ffbb9fdff7f77f331f1g26/bffbg25/bfdf9fffffdfdf9f9fffffffff9f9g13/3bf7bf57df5ffff77g13/d",
  "b9fffffffff3fbg15/9bdfbfffffffdfdfdg14/bbfbg20/7g11/7g14/bfffffbg19/b3ffbfffffbffbffbf",
  "dfaeg10/bfbfffffffdfffdfffffffffaeffffffffdfbfbfffffffdffecfffffafbg17/9fff9fffffdg115",
  "/efag15/dfffff9f9fffffffffbbg10/9bbg21/afdg16/bdfffdf9fffcfcffffedg11/dg16/eg12/deg16/",
  "dffffedefffffeg16/dfffffdffffffeffc6c7g10/dfdf57dfff57dfdf6ff7efd6cfdfffcfcg13/dfdffff",
  "6ffef6fc7g16/dfdfffffffefcfcffefebfffffffffbfbfffffff3337ff76f76f3f37g21/bbg27/bbg10/a",
  "bbeaff6263fffffffff9fffd75fffffffffa2f63fbaf63fffffff933f3g19/ef5g16/bffbfbfdfbfcfcg27",
  "/dfdfffffffdfffdfdfffffffdfffdfffffffcfffdfffdfdfefeg15/dfffdfdfdfdfefefeg127/5fffff5f",
  "f7g20/77g10/dfdfffffe76g19/d7df7fffffffdfdg127/bf7g11/6aff2f3fff3ffffe7g13/effeaffafef",
  "f6ffeg14/bbff7fffffffabfeeg110/7ef3g11/bg20/aafffffe7eff7g17/3ffffffb7g15/7ff3ffffffff",
  "fbfbfefaebg11/dfdfdfffdfdfdfdfff9fff9f9fffffffdfbfdg16/eafffaeg18/bfdfdfffff9f8fbfafbf",
  "ffffffffbfbg19/32af3fffe67f3fbg11/beg10/b6g22/bfffbfeeff5ec6dg13/5f5fffdfdfdfcefeff7f4",
  "65g26/efe6g21/7f7fdfdfffdfffd"]

/-- Packed bitset 69 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask69 : Nat := sunMask% [
  "g325/cg29/77g28/cg29/dg48/7ffff7g192/bg76/bbg11/bffffdg23/dg23/dg11/dg29/dg125/eg47/bg",
  "167/c6g16/57ffff5g11/deg22/dg48/eg22/bbffff77ffff3g24/bg28/bbg11/bg34/b3ffffbag10/9g42",
  "/bffffbg71/eg203/77g40/dg143/7g41/eg42/bg238/dg11/dg17/dg47/dg11/bg35/3ag10/3g166/"]

/-- Packed bitset 70 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask70 : Nat := sunMask% [
  "g123/bg11/3f5g16/e4fffbf3g17/9fffbg17/7f3g11/bg109/efffdg55/efdefffefeffffcg16/7df5fff",
  "dfffffdfdfffff1g11/bg53/bg39/bg11/9g22/7g24/dg11/bg17/dg11/dg17/bfbg32/7g20/bg20/7ffbf",
  "ffffbffbffbfdffeg24/dfffffffffafffffffffdfbfbg10/eefffffafbg17/9fff9fffffdg115/efag15/",
  "dfffffffbg21/9bg22/bg25/bfffcg115/eg11/dffff7fffff7dfdfffffeff6efffffcfcg15/dffffeffeg",
  "21/dg18/eg10/bfbffffffff7ffffffff6g26/bbg40/bbfbfffae3fffffffff9fffdfdg27/9fbf3g21/dg2",
  "1/bfdfbg33/dfffffffdg13/dfffdfffffffefffffffffdfffeg23/dfdfeg183/eg20/7g140/bg17/3g10/",
  "eg14/effeaffag26/7fffffffabfeeg111/ef7g32/aag10/7g17/bffffffbg16/7ff3fffffffffbfbfffff",
  "bg13/dg11/dfff9fffbg11/bfdg17/bfffag29/bf8fffafbg32/7afffffee7fbfbg11/beg10/bg71/eg30/",
  "eeg21/7f7fffdffffffff"]

/-- Packed bitset 71 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask71 : Nat := sunMask% [
  "g137/dg11/9g11/bg17/ag23/9g11/bg109/cfffdg25/7g29/effeg26/dfff5fffffffdfffdg41/5g59/df",
  "ffffdfdfff9g11/9g13/3fffbff7ff5g49/9g11/dg21/bg20/7g26/bfffffbg19/bfffbfffffbffbffbfdf",
  "feg12/bg11/dg19/dfffbg10/ecfffffag19/dfff9fffffdg115/eg17/dg18/bg10/9bg52/cg113/cff7g1",
  "2/df57ffffffffdf7ffffff6ffdg29/eg40/eg21/bf7ff7g30/bg40/ebfeaffff63g14/7g17/aff3ffffff",
  "f93ff3g41/bfbfffbfcg248/7g21/7g20/eg161/bf7g15/bfffff7g19/effeag29/7fffffffabfeeg113/3",
  "g11/bg58/7g18/7g11/bfeffebg13/dg11/dfff9fffff9g11/dg17/ag23/bg11/8g38/7ff7fffffff3g53/",
  "bffeg109/"]

/-- Packed bitset 72 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask72 : Nat := sunMask% [
  "g123/bg11/3g11/bg11/bg23/bg17/7g123/cg59/efdg27/d7dfffffdg11/3g11/9g10/b9g10/b7g226/7g",
  "53/bffffdfag11/bg33/dfbg39/dg125/efag15/dfffffffbg21/9bg48/bfffefeg47/dg17/dg29/dfffff",
  "dfffffffffd6eg15/d7dffff7dg10/eefffffcg17/dg11/dg17/dg16/eg12/bg10/7g12/bg22/bbg27/bg1",
  "1/abbg17/9fffdfdg27/9fbg23/dg21/bfdg35/dg21/dg11/eg37/dfffeg204/7g184/eg29/bg11/abg150",
  "/bg35/bg29/bg21/dg11/dfffffffbg11/bg23/bg23/dfffffbfffffag35/afffffffffbfbg11/bg11/bg2",
  "3/bg116/"]

/-- Packed bitset 73 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask73 : Nat := sunMask% [
  "g13/abffffaaffefff9fdfafffdffeefefcfcfcf9bbffffaaffffbffeffbffffffbfffaeaffffb9fffffff",
  "ffbfbfdfebcg30/dg14/effeg23/dfffffdffeg23/effeg14/afffbfafefafffffffaffffffeefeg13/ag1",
  "7/bfffffaeafag19/efeg52/eg10/effeefffffffffddfffffddg15/dddffffecg13/bfffbffbfffffbfdg",
  "20/bbg11/bffbffbffbg34/ddg13/bffddg13/bfffffffffdg13/bfbg15/bfbfffffffdg13/bfbffffbdfd",
  "g17/bf9fff9fffdfdfdfffdg14/bbg11/bfffffff9fbfffdfbfbffffbbfbg15/df9g23/8ffffddg16/eefd",
  "fbfffffbfffffbeefffffbfbfbdffbfffcg13/bffd9g19/dfff9fdecf8ffbffffdfff9fffdfdfffcg22/bg",
  "17/bdf9fffffffffdg21/9ffdffdbffffffbdg11/dffeg11/afaffffbg10/bfddfffefdg16/bfffffcdg14",
  "/afffffffdfffff9dffag11/efdg11/bg12/dffbffdffbfbg17/ddffefdeg17/ddffeefefffdfdffffffff",
  "ecfcfffcecg23/dffffffffeecffffdfdg15/cdcg13/dfff9fdeffcfffffffdfffaffffddg14/efffffffe",
  "g11/ddffefeag16/ddffffd9g16/dffffcfefffbdg11/dg10/bffffffeffffbeg10/dg11/9g11/ddffffee",
  "g14/caff9faffffffbffffffff9fffffdfefffef9fffffaaffffefffbfffff9fbfffdfaeffaffbff9fffff",
  "ffbfffdfabffbg23/dfffffdg10/ddfffffdfffffffffbfffffbffffffdffffbddfffbddfffffdg16/dg24",
  "/ag40/effffffbg10/eefffffbg11/bg127/afffbfeaffag11/bg19/affeffeffeaffbg10/bfffbg13/bff",
  "fffeffeeg122/affffffffbg14/eg18/affffbbffffbffbfffbg10/bg14/bfffffbg16/dffdg11/dfffcff",
  "ffdffdg26/ddffffddg22/dffefffcg14/bffbg21/efefffeeffffbffffbbg10/bffffffbfffbfaeaffbg1",
  "4/bfffffag39/dddg14/efeffeffffffffddfffdffffeecg25/"]

/-- Packed bitset 74 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask74 : Nat := sunMask% [
  "g19/bbffffff9fffbffffffeefffdfcfff9bbg10/bfffffbg10/eeeg17/bffffbdg30/dg74/eg173/effee",
  "fffffffffdffffffddg15/dddfffffdg28/dg42/bg52/dg58/bg29/dg21/bfffbg39/bfffffffbfbg33/bg",
  "23/9ffffddg17/efdfbg12/eefffffbfbffdffffffcg16/ddg25/dfdfbffbg12/dfffffcg22/bg30/dg35/",
  "bg34/bg10/bfdffffeg18/bfffffdg126/dg12/dffffffffecfffffcg34/eedg22/ddcg35/eg28/eg15/ef",
  "feg23/bg16/dffffdffffffdg11/dg10/bg23/dg23/ddg33/bffffffff9g11/ef9fffffbbffffefffbffff",
  "fdfbg23/bfffdfabffbg23/dg16/dffffffdfffffffffbfffffbg19/dg47/bg58/eeg17/bg149/bg25/eff",
  "eaffbg28/bfffffeffeeg122/eg23/eg18/bg10/bffffffbg31/bg16/dffdg11/dfffdffffdffdg27/dfff",
  "fdg23/dffefffeg39/efffffefffffbffffbbg10/bffffffbfffffeeeg17/bg45/ddg20/eg13/dffffeeg2",
  "6/"]

/-- Packed bitset 75 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask75 : Nat := sunMask% [
  "g19/bfffffff9g15/dg31/bfffbg17/bfbg36/dg98/bfffbfffffffbg23/bg17/bg109/dg23/dg36/dg20/",
  "bg15/bfffffbg67/bg23/bg19/bg21/bfbffffbg30/dg137/bfffffbg11/bfffbg17/bg31/dg17/dg87/db",
  "ffffffbg34/bg12/dg23/bg132/dg28/dg36/dg44/dg11/dfffbg40/dffffffbg22/dbg16/dg10/bdg11/d",
  "g10/bg47/dg156/dg16/bfffffbg12/dfffffdg23/dg24/bg47/bg29/bg149/bg19/bfffffffffbg31/bg1",
  "41/bg38/bffffffffbg29/bg22/dffdg11/dffffffffdffdg32/dg82/bg16/bffffffbfffffffbg17/bg45",
  "/ddg34/dg32/"]

/-- Packed bitset 76 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask76 : Nat := sunMask% [
  "g13/abffffbbffffff9fffaffffffeefffcfcg10/aaffffbfffffbffffffbfffaeg16/bfbffffbg31/dg50",
  "/eg23/effeg14/afffbfbfffbfffffffaffffffeefeg13/ag17/bfffffaeffag19/eg65/effeefffffffff",
  "ddg22/dfdffffecg13/bfffbg10/dg42/bg34/ddg13/bg17/bfffffffffdg13/bfbg17/bfffffffdg13/bf",
  "bfffffffdg27/dfdfdg39/dg35/dg28/dg22/bg12/effffffffbfffffbg20/dg26/dfffdg21/dg81/dffff",
  "fffbg34/bg12/dg23/bg132/dg10/dg17/cg25/dffffffffefdg23/ddg17/bg17/eg20/eg23/effag40/dg",
  "10/bdg11/dg10/bg11/bg11/dg23/dg139/dfffffdg10/dffffffdfffffffffbfffffbg12/dffffffdg47/",
  "bg47/bg10/eeg17/bg127/afffbg17/bg19/affeffeffeaffbg10/bfffbg13/bfffffeffeeg122/affffff",
  "ffbg14/eg18/effffbfffffbffbg29/bg22/dffdg11/dfffdffffdffdg27/dffffdg23/dffefffeg14/bff",
  "bg21/efefffefffffbg16/bffffffbfffbffeg18/bfffffag39/dddg19/efffffffffdfffdffffeg27/"]

/-- Packed bitset 77 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask77 : Nat := sunMask% [
  "g27/dg15/dg92/dg41/dg220/dg23/dg36/dg42/bg52/dg58/bg59/dfffdg19/bg11/bfffffffbfbg12/bg",
  "20/bg28/dg20/dfffffffbfffffbfffffffffbfbdg50/dfdg17/dg84/dfffbffffffbdg26/bfbffffbg10/",
  "bfddfffffdg16/bffffffdg148/dfffffdg81/dg11/dffffffffdg35/dg29/dbg16/dg11/dg11/dg34/dg1",
  "1/9g11/dg34/bffffffffbg13/9fffffbbffffffffbfffffbfbg12/bg10/bg50/dg16/bfffffbffffffdff",
  "ffbg30/dg24/bg77/bg149/bg29/bffbg28/bg181/bffffbffffffbg10/bg20/bg16/dffdg11/dffffffff",
  "dffdg32/dg178/ddg29/dffffdg32/"]

/-- Packed bitset 78 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask78 : Nat := sunMask% [
  "fff7fffffffffbbffff3bffff575fff87fffff2efffcf4fff137fff924fffbbfffffa4fffffffffa66g15/",
  "3f7fffdbdfff7ff7fffffeg16/7dffefffffffdfff6fffff7f7fff7f77g10/5fff7f5fffff7dg14/7f5fff",
  "effcff6ff7ffffffafbbffbf3b7ffff377ffaffffff2e72f7f7f7f33ffff2f6g15/3267ff26676g13/3f77",
  "bfeeffffcfffdfffffcfffffffff5ffff7ff5f57ffdff6ee7g13/dfdfffefdccfff4fdfde4ffff7755g15/",
  "57dfdfdccffff57fffffffbffdbfbffffffffddf7ffffffffd1g13/3ff5g12/bg10/ddg13/bfff9fffffdf",
  "1ff5dfffffff9bdd9g13/17ff9fffdfdg13/33f7ffffddffffffff93ddfffff75g13/7fffff9bdd9f1f7fd",
  "fffffbf9fdfbf1f7fff5fdfdf57ffdffbdf9f5fffdff77fff5f5fffffff9ffb7f9f175fff3f7g15/7f5f9f",
  "fbdf9fdffedffffeff9fff9fbffffffffddfffffffffecffffffef9fffffffedfffffccfffff8f9ffdffbf",
  "fddg16/d9g115/efeg15/dg23/eg18/bdfffffffff9fdffffeg22/cedg113/e4dfffffcfffddfffffffff7",
  "dfdffffffff6cecfffcg10/6e4ffffddfffeefeffffffffee4g21/edccfeffeg12/bffbfffff7777f77ffe",
  "ff6e6g14/e26ffffbg11/667ff667f2g27/66fffffeffbfddbf9b5ffff3f57ffffffffaf43fffffff127ff",
  "f82f4ffafdcffffffff564g21/3f55bfceddg113/cfffffeg15/775dg10/45fffffcff67ffff264fffffec",
  "ffe6ffff275fff66f5g20/ag14/9fffffbffffffff7f5dff7g14/dffeg14/cffeff8g10/c0g16/d9ffefcg",
  "110/3fff7ffffeefffffbf3bffff7fffff37ffbff7f77f6fff6fffffff2ff6ffeffeaffaffff7ff7ff37f7",
  "bg13/bfffbfaafeeg111/ef7fffffffbbffbf3bffff73f77ffffffff2efffffffff72ffffbfe7fffffffff",
  "bffbf32g22/bfffbfffffaf4f7fdfffffdfdffdff5f5fff5f55df5fffdfffd5df5f7fffffffffcfeg11/cf",
  "cf5f65g20/7f55ffffdfcf7feffffffeafbbffbg20/7ef6f7fef7f3bg23/bffffbfeeag16/7bffffeafdfe",
  "cdffffecfffffff5f5fff5f55fffffffffec44g27/6fcfffffff6e6f5g13/7f77fffffff"]

/-- Packed bitset 79 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask79 : Nat := sunMask% [
  "g136/dg77/dg110/cfffdg20/7ff5f57fffff6ff7g19/effcffffffdffeg28/dffdg17/dg11/ddg11/5g59",
  "/dfffffdf9ffddg10/d9g13/37ffffffffdg22/dfffffffff7g28/dfffdg74/7g34/dffedffffeffffffff",
  "bffffffffddg19/9g14/ccfffffag28/ddg115/eg17/dg23/eg18/bg40/cg116/dffffffcffffdffffffff",
  "f7ffdffffffff6ffdg22/dffffffeg40/eg12/bg13/7g42/eg37/eg12/bg20/aff3fffffffdg47/bffdbfc",
  "g231/9fffffbg10/ddg35/dfffffag29/bffffdg119/eefffffbfbbg10/bg11/eg17/effeag37/abfeeg11",
  "3/7g11/bg89/af6g17/5fffff5fffffdg86/eafffffbg20/7ff7f7fff7f3g56/eafdffcdffffecfffffff5",
  "fffff5ff5g12/5g29/eg36/"]

/-- Packed bitset 80 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask80 : Nat := sunMask% [
  "g13/bbffffbbffffdfdfffaffffffeefffcfcfff9bfffffaefffbbfffffbdfffffffffaeeg15/bffffffbg",
  "31/dg10/dg29/dfffffdg23/dffffffeg14/bfffbfbg11/affffffeefeg13/afeg15/bfffffaeefeg19/eg",
  "65/effccfffffffffdffffffddg15/dffffffeg29/dg11/ddg29/bg35/dg13/bffdg14/bfffffffffdg22/",
  "dg18/dg23/dg25/dfdfdfdg23/dfdg13/dg35/dg28/ddfffffffffedffffffefdffffffffdfffffccfffff",
  "bfbfffffbfffdg16/d9g176/bg10/bffffffeg22/eg128/dg10/dfdffffffffecfcfffcg10/eecfffffdg1",
  "6/ecg23/cdg17/bg17/eg19/eg23/eeffag99/dg23/dg145/dg10/dffffffdg10/dffffffdg10/dffffffd",
  "g41/bg53/bg10/eeg17/bg131/bffbg14/bg19/effeffeffeaffbg10/bfffbg13/bfffffefffeg122/bg23",
  "/eg11/effffffeg10/bffbg29/bg22/dg14/dfffffffddffdg11/cfeg11/dffffffdg22/ddg21/bffbg21/",
  "efefffefffbbg28/bfeeeg17/bfffffag38/ecddg29/dfffffffeeeg26/"]

/-- Packed bitset 81 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask81 : Nat := sunMask% [
  "g14/bffff3bffff5fffffaffffff7ffffcfffff1g11/bbg34/bffffffbg31/dg10/dg29/5fffff7ffffffd",
  "g38/bbffbf3b7ffff777ffbffffff7g10/3g23/36e7fffeeg22/eg29/7ff5f77fffff7ff7g19/efdcffffc",
  "fdffecfffffffdg15/dffffffdg17/dg11/ddf7fffffffff5g41/dg23/dg13/9fdd9g13/9fffffffffdg21",
  "/ddffffffffdfddffffffdg22/d9g13/dfffff7fffff5fffdfdfffffffffdf5fffdg17/dfffffdf5g33/dg",
  "13/9fffffbffffffffddg17/efdg14/ccfffffbf9ffffffffddg17/9g176/bdfffffffffdffffffeg22/ee",
  "g127/dfffffffff7ffdg11/dfffeg18/dfffeeg11/ecg52/7f7f7g42/e7ffffeffag37/bffffffb7g29/7f",
  "ffffffffbfdg33/bfdfffeeg236/bg10/ddg17/dg20/effbg10/eeg16/d9ffefcg126/bfbbg10/bg11/eg1",
  "7/effeaffbg14/bg19/abffeg121/bfffbf3ffffffff77g19/7g21/bfbg23/bfffbg25/7f7fff5f5fff5ff",
  "fffffdfff7f7g23/cfffdf6g23/dg21/bbffbg20/7ff7fffff7f3g24/bffffffffbg23/bg25/5f55g10/df",
  "5g27/6fdffffffffeefdg24/"]

/-- Packed bitset 82 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask82 : Nat := sunMask% [
  "g136/dg10/dfffffffff7f7fff7f77g14/7g25/dfffeg173/effeefffffffffcfffffffdg15/dfffffffdg",
  "17/bfbffffffffdg26/7g15/bg35/dg16/dg14/3g23/b3g16/bg31/dg19/bfbg30/7g20/bfbg27/bfffffb",
  "g28/ddfffffffffefffffffffdg14/eefffffafbffdffffffdg16/ddg133/dg42/bg10/bfdffffeg22/efd",
  "g126/dfffffffff7dfdffffffff6cfdfffcg22/effeffffffffeedg42/bffffffff777ff7fffeff7f7g15/",
  "77g22/effeg45/5g18/7g10/7ffffff7g16/5g23/ddffffdg137/75dg11/dfffffcfff7fffff7fffffffef",
  "ffffffff77ffffefdg41/bg10/7dg17/dg23/ag10/ecg17/bg131/bf7bg10/7fffbg19/3fffffeffeaffaf",
  "fff7ff7g20/bfffffeffeeg122/bg23/6g19/7fffffffffbg38/bg19/5g11/dfffdfffffffff7g25/efff6",
  "g31/cg14/bffbg20/7efff7fef7fbg31/eeeg23/ag38/ec7dg29/effffffffeeg26/"]

/-- Packed bitset 83 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask83 : Nat := sunMask% [
  "g109/dffdg23/dg17/eg23/dg11/eg14/dfffffeg116/dg45/7fffff7ffffefeefffefeffffcffff7fdfff",
  "ffffff7dfffffdfffffddfff73dg14/bbdffffb9dfffffffff77g28/bg42/bdg11/dg21/7g17/3g13/dfff",
  "fbfffffdg10/79g11/dfffbfbg17/7g28/73g11/bg22/7bg16/3ffff9fbdg23/dg10/edfffffeffdfbg11/",
  "aeffffffffbffdg14/9fffffdg24/efdffdfdffffffdffeffffffeeg23/effffffdg16/ddffdfdfffdfdff",
  "ffffcffffbg12/dfffbffffffbdg20/9bffffbffffffbg10/bffdfffefdffffbdffffffffdfbfffcfedg28",
  "/ddffeg13/deg23/cffffdg17/dfffffdfffefdcffd7g16/d7dffff7g11/6efffffcg10/7g11/effffffcf",
  "fffecg11/dg11/cfffffbg15/bbfffff7ffffbg23/b3ffffebbeg14/e6g10/bfbfffffffffb3ffffffbg12",
  "/dffffdffffffdg11/dg10/bg23/dg11/9g11/dfffffffffb7g16/bbfffff3dg10/7g10/9fffffb3ffffeg",
  "11/bfefffe6fffff7ffffbfffff9fdfff83ffffffbdg16/7fffff7dg10/7dg16/7fffffaffffffdffff3ff",
  "fff6fffffbdffff7g11/edg93/7g11/7g131/7g40/effefffag23/7ffffbfffffe7feg111/7g35/eeg10/7",
  "g17/bffffffbg10/7fffff7g11/3g19/dffdg11/dffffffffdg10/7g23/7dg11/dg10/7fffcf7ffff73g34",
  "/76fffffffffbf3ffffbffffffaefffbffffffbfffffeefff7g12/7fffffffffdffdg33/e6dg20/efeefff",
  "efeffffdffffe4ffffffdffff7fffdf5fffff7ff"]

/-- Packed bitset 84 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask84 : Nat := sunMask% [
  "g109/dg44/eg230/efeefffefeg22/dfffffdg11/bg17/dffffb9g10/7g180/bg17/7g28/73g34/7g17/3f",
  "fffdfbg45/dfbg39/dg127/bg23/bg21/9bffffbg41/dfbfffeg31/dg17/deg23/effffdg17/dg12/effdg",
  "17/d7dffff7g11/7ffffffdg29/dg17/dg40/7g29/7ffffebbeg26/bg12/3ffffffbg17/dg53/dg23/dg35",
  "/dg21/dg11/eg13/eg21/dfdfffefffffffbg17/7fffff7g11/7g23/ag11/3g17/7g106/7g11/7g131/7g4",
  "0/effefffeg23/7g10/effeg148/eg10/7g24/bg10/7fffff7g34/dg11/dg43/7g35/bg34/7efffffffffb",
  "fbffffbffffffaeg10/bg10/7g22/dg36/eeg23/eefffefeffffdg17/7fffdfdffffffff"]

/-- Packed bitset 85 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask85 : Nat := sunMask% [
  "g109/dffdg23/dg68/dg230/dg21/bfdg82/bdg11/dg58/bg33/bfbg47/bg11/bg40/bffff9ffdg23/dg20",
  "/dg13/bfffffffffbffdg20/dg29/dfdg89/bg12/dg10/bdg26/bffffffbg10/bffdfffffdffffbfffffff",
  "ffdfbffffffdg28/ddg16/dg24/dg82/dg173/bg12/dg11/dg11/dg34/dg11/9g11/dfffffffffbg17/bff",
  "ffffbg22/9fffffbbg16/bg23/9fffffbbfffffffdg35/dg22/bffffffdffffbg30/dg285/bg28/bg186/b",
  "ffffffbg48/dffdg11/dffffffffdg35/dg179/dg34/dg21/dfdffffffff"]

/-- Packed bitset 86 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask86 : Nat := sunMask% [
  "g136/dg17/eg23/dg32/eg168/7ffffeffefffefeffffcg23/dfffffdg21/bbfffffbfdg39/bg42/bdg11/",
  "dg21/7g17/3g18/bg29/dfffbfbg46/7bg52/3ffffdg26/dg10/edffffffffdfbg12/effffffffbffdg142",
  "/bg16/bffffffbdg26/bffffffbg10/bffdg22/bfffcfedg32/eg13/dg24/cg28/dfffeffcfff7g23/7g11",
  "/7ffffffdg59/dg58/7fffffffeg39/7ffffffbg12/dffffdffffffdg11/dg34/dg23/dg57/dg11/eg41/c",
  "ffffffffdg22/7g12/dg22/bffffffdffff7g29/eg106/7g172/effefffag28/bfffffe7feg111/7g35/eg",
  "29/bffffffbg48/dffdg11/dffffffffdg34/7g27/cf7fffffbg34/7eg11/bffffbffffffbefffbffffffb",
  "g72/dg20/effefffffeffffdg23/dfffff7ff"]

/-- Packed bitset 87 in the quad geo2r01neg x certificate. -/
noncomputable def certificateQuadGeo2R01NegXMask87 : Nat := sunMask% [
  "g109/dffdg23/dg17/eg50/dfffffeg173/efeffffeffffffeg36/dg21/bfdg188/bfbg17/7g28/73g34/7",
  "bg16/3ffffdffdg23/dg20/dg26/dg45/efdffdfdffffffdg41/dg16/ddg17/cffffbg12/dg10/bdg20/9b",
  "ffffbg17/bffdg10/bfffffffffdfbfffcg31/ddg16/deg23/cg58/dg16/7ffffffdg29/dg87/b7ffffeff",
  "eg39/7ffffffbg12/dg23/dg34/dg11/9g11/dg34/bg22/9fffffbbffffeg11/bfeg21/9fffffcbffffffb",
  "dg22/7g12/dg22/bffffffdffff3g12/dg17/dg105/7g131/7g40/effefffag28/bfffffeffeg147/eg11/",
  "7g17/bffffffbg10/7g37/dffdg11/dffffffffdg62/eg152/dg22/eefffefeffffdg21/dfdffffffff"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R01NegXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R01NegXMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R01NegXMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R01NegXMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R01NegXMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R01NegXMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R01NegXMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R01NegXMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R01NegXMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R01NegXMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R01NegXMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R01NegXMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R01NegXMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R01NegXMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R01NegXMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R01NegXMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R01NegXMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R01NegXMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R01NegXMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R01NegXMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R01NegXMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R01NegXMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R01NegXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R01NegXMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R01NegXMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R01NegXMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R01NegXMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R01NegXMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R01NegXMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R01NegXMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R01NegXMask30
private noncomputable def m30 : Nat := certificateQuadGeo2R01NegXMask31
private noncomputable def m31 : Nat := certificateQuadGeo2R01NegXMask32
private noncomputable def m32 : Nat := certificateQuadGeo2R01NegXMask33
private noncomputable def m33 : Nat := certificateQuadGeo2R01NegXMask34
private noncomputable def m34 : Nat := certificateQuadGeo2R01NegXMask35
private noncomputable def m35 : Nat := certificateQuadGeo2R01NegXMask36
private noncomputable def m36 : Nat := certificateQuadGeo2R01NegXMask37
private noncomputable def m37 : Nat := certificateQuadGeo2R01NegXMask38
private noncomputable def m38 : Nat := certificateQuadGeo2R01NegXMask39
private noncomputable def m39 : Nat := certificateQuadGeo2R01NegXMask40
private noncomputable def m40 : Nat := certificateQuadGeo2R01NegXMask41
private noncomputable def m41 : Nat := certificateQuadGeo2R01NegXMask42
private noncomputable def m42 : Nat := certificateQuadGeo2R01NegXMask43
private noncomputable def m43 : Nat := certificateQuadGeo2R01NegXMask44
private noncomputable def m43c0 : Nat := certificateQuadGeo2R01NegXMask45
private noncomputable def m44 : Nat := certificateQuadGeo2R01NegXMask46
private noncomputable def m45 : Nat := certificateQuadGeo2R01NegXMask47
private noncomputable def m46 : Nat := certificateQuadGeo2R01NegXMask48
private noncomputable def m47 : Nat := certificateQuadGeo2R01NegXMask49
private noncomputable def m48 : Nat := certificateQuadGeo2R01NegXMask50
private noncomputable def m49 : Nat := certificateQuadGeo2R01NegXMask51
private noncomputable def m50 : Nat := certificateQuadGeo2R01NegXMask52
private noncomputable def m51 : Nat := certificateQuadGeo2R01NegXMask53
private noncomputable def m52 : Nat := certificateQuadGeo2R01NegXMask54
private noncomputable def m53 : Nat := certificateQuadGeo2R01NegXMask55
private noncomputable def m54 : Nat := certificateQuadGeo2R01NegXMask56
private noncomputable def m55 : Nat := certificateQuadGeo2R01NegXMask57
private noncomputable def m56 : Nat := certificateQuadGeo2R01NegXMask58
private noncomputable def m57 : Nat := certificateQuadGeo2R01NegXMask59
private noncomputable def m58 : Nat := certificateQuadGeo2R01NegXMask60
private noncomputable def m59 : Nat := certificateQuadGeo2R01NegXMask61
private noncomputable def m60 : Nat := certificateQuadGeo2R01NegXMask62
private noncomputable def m61 : Nat := certificateQuadGeo2R01NegXMask63
private noncomputable def m62 : Nat := certificateQuadGeo2R01NegXMask64
private noncomputable def m63 : Nat := certificateQuadGeo2R01NegXMask65
private noncomputable def m64 : Nat := certificateQuadGeo2R01NegXMask66
private noncomputable def m64c0 : Nat := certificateQuadGeo2R01NegXMask67
private noncomputable def m65 : Nat := certificateQuadGeo2R01NegXMask68
private noncomputable def m66 : Nat := certificateQuadGeo2R01NegXMask69
private noncomputable def m67 : Nat := certificateQuadGeo2R01NegXMask70
private noncomputable def m68 : Nat := certificateQuadGeo2R01NegXMask71
private noncomputable def m69 : Nat := certificateQuadGeo2R01NegXMask72
private noncomputable def m70 : Nat := certificateQuadGeo2R01NegXMask73
private noncomputable def m71 : Nat := certificateQuadGeo2R01NegXMask74
private noncomputable def m72 : Nat := certificateQuadGeo2R01NegXMask75
private noncomputable def m73 : Nat := certificateQuadGeo2R01NegXMask76
private noncomputable def m74 : Nat := certificateQuadGeo2R01NegXMask77
private noncomputable def m75 : Nat := certificateQuadGeo2R01NegXMask78
private noncomputable def m76 : Nat := certificateQuadGeo2R01NegXMask79
private noncomputable def m77 : Nat := certificateQuadGeo2R01NegXMask80
private noncomputable def m78 : Nat := certificateQuadGeo2R01NegXMask81
private noncomputable def m79 : Nat := certificateQuadGeo2R01NegXMask82
private noncomputable def m80 : Nat := certificateQuadGeo2R01NegXMask83
private noncomputable def m81 : Nat := certificateQuadGeo2R01NegXMask84
private noncomputable def m82 : Nat := certificateQuadGeo2R01NegXMask85
private noncomputable def m83 : Nat := certificateQuadGeo2R01NegXMask86
private noncomputable def m84 : Nat := certificateQuadGeo2R01NegXMask87

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [30860, 44130, 22320, 68782, 59122, 28368, 184545, 70575, 117524, 16982, 28892, 77918, 134050,
    22679, 68981, 167168, 64007, 44309, 40249, 22599, 184565, 78663, 163656, 406, 17170, 27952,
    59442, 320, 65836, 259, 6990, 22705, 184584, 45034, 172737, 68351, 71046, 7172, 17507, 184605,
    22514, 102112, 72758, 68804, 179169, 50900, 50788, 183007, 31930, 59510, 184611, 59565, 44784,
    8286, 140273, 17795, 31983, 7809, 158487, 68997, 80752, 184626, 17735, 25549, 73149, 184645,
    184656, 113049, 8206, 184683, 86217, 24363, 51484, 184702, 175845, 97538, 18375, 178336,
    184711, 84421, 184727, 40473, 24147, 1313, 78348, 72947, 70726, 43508, 40609, 51278, 45613,
    134431, 98758, 33672, 50968, 173978, 27973, 61287, 86040, 44826, 1356, 18062, 61370, 136296,
    51937, 151971, 66163, 73473, 184744, 155242, 91451, 184757, 8935, 184777, 184788, 184808,
    23098, 184822, 18418, 79616, 61336, 114343, 118453, 184842, 184853, 64183, 184871, 81701,
    136806, 71156, 45656, 184891, 158533, 115189, 8792, 169567, 79929, 112362, 38826, 184907,
    8571, 106733, 138368, 64452, 137862, 146690, 68485, 174679, 98951, 170378, 92341, 73361,
    125636, 73545, 163766, 128947, 170392, 156615, 184915, 184929, 119538, 108912, 129840, 18530,
    159018, 156750, 1610, 107200, 155484, 184958, 141373, 184969, 184985, 78916, 185004, 66360,
    113378, 137552, 99010, 92168, 98011, 154674, 129899, 45919, 96156, 66182, 185011, 93171,
    74200, 19939, 113905, 46198, 92669, 185037, 112540, 31069, 185044, 23564, 185064, 12045,
    127934, 99757, 32338, 127506, 185082, 85123, 99766, 141116, 108542, 61405, 42583, 9732, 1708,
    120959, 92181, 185094, 88055, 77249, 71460, 23473, 73415, 185104, 81848, 185123, 117861,
    79830, 35795, 185138, 70405, 185162, 20227, 73926, 121964, 173079, 41499, 119917, 154783,
    53972, 2465, 185170, 98825, 173141, 185199, 185213, 185230, 114254, 147810, 82457, 185234,
    24757, 185253, 127719, 35623, 19506, 34928, 35212, 54252, 67079, 151536, 128651, 108075,
    66633, 185273, 20476, 185281, 38771, 107225, 9889, 52591, 9908, 20116, 185307, 26631, 26667,
    87885, 3187, 175878, 146953, 185317, 137430, 185337, 127621, 147408, 23119, 74284, 3873,
    109008, 118550, 113876, 20283, 109035, 39134, 61922, 2525, 69363, 122054, 185348, 114194,
    151569, 65294, 26304, 38863, 18864, 84786, 185369, 134763, 185381, 92863, 146999, 184079,
    42711, 61965, 10405, 90093, 185400, 10519, 99709, 18807, 69238, 80809, 169091, 185417, 185431,
    71729, 182481, 30247, 185446, 12133, 74384, 185462, 115860, 91046, 115925, 181043, 64615,
    185478, 12382, 185503, 185515, 74600, 185529, 178527, 185551, 109689, 35914, 185560, 148030,
    116088, 103387, 130569, 177021, 82881, 185576, 103472, 185592, 185610, 185621, 130676, 185638,
    82960, 185657, 155183, 142647, 185676, 36184, 185690, 185703, 91112, 12870, 136004, 88637,
    185723, 150610, 185738, 156382, 72581, 185752, 185775, 74721, 83172, 150139, 185783, 185806,
    185809, 83225, 74775, 185825, 185855, 185857, 152726, 185881, 130982, 4892, 185893, 185919,
    185925, 131067, 185939, 139044, 116474, 47713, 185964, 131128, 185978, 185991, 186000, 159255,
    186030, 186045, 186058, 157850, 80189, 135258, 186071, 160851, 36828, 186087, 186098, 184517,
    186121, 98459, 186138, 186154, 186175, 186184, 118094, 186194, 21085, 186213, 186239, 186241,
    156893, 32859, 123060, 131596, 131636, 131654, 161175, 116918, 186266, 106205, 186286, 186293,
    14406, 186312, 21483, 136465, 186334, 144157, 186336]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [5717, 99113, 14555, 113266, 106470, 144190, 186357, 186382, 186396, 14664, 113119, 186404,
    139471, 104366, 186421, 62952, 132033, 186437, 186459, 163337, 180183, 14816, 132111, 186468,
    33034, 62994, 72150, 163224, 186489, 115092, 186500, 169923, 186524, 186528, 186557, 186575,
    123846, 70037, 186583, 37659, 107021, 186596, 104874, 186613, 186627, 186642, 186668, 186687,
    186695, 186708, 186732, 126528, 107913, 112827, 118646, 186750, 6586, 97244, 186767, 100692,
    186772, 141589, 186792, 128471, 177920, 30643, 186809, 67707, 95164, 154237, 141721, 186825,
    147256, 144814, 186846, 154291, 140905, 111806, 15844, 186857, 57851, 49633, 163054, 15886,
    135675, 186875, 186895, 186897, 186924, 186940, 30696, 186950, 186972, 30731, 186983, 160310,
    70195, 186996, 21768, 16177, 187016, 49939, 76469, 105561, 83942, 58378, 16381, 85992, 187039,
    40199, 187053, 187062, 187084, 187091, 58632, 76556, 187115, 187129, 63650, 85559, 187143,
    187154, 187176, 187185, 89475, 187214, 126676, 124567, 156701, 133889, 187222, 187245, 38414,
    91483, 187248, 90601, 38430, 89557, 50149, 99217, 135827, 114154, 187264, 22204, 136541,
    159999, 187285, 90644]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, 1, 1) (0, 1, 1) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [59097, 44107, 6802, 25008, 22263, 63733, 6844, 97486, 33549, 118223, 79447, 40405, 64937,
    187303, 58, 25048, 25000, 101932, 187326, 65791, 167681, 40286, 167192, 163987, 145441, 98113,
    78275, 64970, 22792, 59178, 27940, 136244, 120486, 78207, 167153, 127336, 33606, 33594, 7128,
    31910, 50472, 127131, 17225, 23989, 103, 59388, 124862, 179029, 59255, 187337, 187355, 119803,
    91749, 65002, 40856, 91549, 163283, 50929, 154579, 134116, 64166, 102061, 28431, 91685, 42075,
    44552, 25226, 784, 28722, 91715, 23185, 81440, 69406, 44514, 96076, 151750, 19268, 28071,
    96197, 45106, 167312, 81432, 890, 187361, 184248, 51437, 187391, 141274, 41375, 91782, 7924,
    69148, 8126, 25528, 24298, 68427, 167251, 31511, 86189, 1311, 80741, 45017, 1185, 19597,
    45140, 60006, 68015, 168436, 125446, 2798, 61388, 2022, 2898, 60964, 125584, 187397, 62028,
    54235, 145730, 1100, 28622, 7647, 18358, 78813, 87668, 34732, 26034, 89773, 26591, 187423,
    23073, 86537, 51883, 187436, 119228, 87819, 61694, 47454, 187449, 100531, 35162, 10642, 88013,
    122388, 71712, 20693, 187463, 187483, 187500, 32826, 187519, 187532, 187539, 187565, 187573,
    132302, 15012, 187584, 187601, 49550, 176127, 57764, 15837, 83705, 105293, 178124, 155083,
    187631, 27766, 187638, 187650, 156294, 187677, 156343, 112292, 159972, 67936, 167701, 59071]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [26, 16808, 25077, 167147, 16952, 63926, 23969, 50275, 71, 25029, 7423, 553, 113165, 137739,
    147582, 71244, 9116, 60926, 93403, 29893, 152710, 167508]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [46, 167712, 63806, 39820, 6854, 16868, 120531, 17409, 176244, 422, 46395, 44905, 84625, 29919,
    9116, 60926]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [26, 46, 23969, 50275, 63806, 71, 25029, 39820, 6854, 158436, 50387, 167147, 84625, 51000, 553,
    187694, 9116, 187699, 47472, 148400]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [16808, 167712, 23969, 50275, 63806, 71, 25029, 39820, 16868, 31254, 31297, 25077, 25462, 29919,
    137739, 51280, 60926, 73793, 69490, 151698]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [46, 167712, 6802, 25008, 22263, 63733, 63806, 39820, 59178, 27940, 279, 25173, 98113, 78275,
    23989, 103, 59342, 167836, 22411, 42329, 152, 28506, 25129, 315, 39900, 50350, 120531, 17409,
    50387, 31297, 65002, 40856, 44937, 1019, 187715, 77921, 91549, 163283, 24067, 187729, 31511,
    80741, 119803, 91749, 167786, 17144, 118294, 119188, 31491, 18225, 65179, 137833, 34043,
    155721, 44529, 187747, 29626, 8132, 17764, 17949, 89715, 60170, 68403, 32065, 51058, 25308,
    60147, 136737, 44761, 24190, 187760, 59959, 1069, 1295, 44514, 96076, 91685, 42075, 65886,
    42428, 107097, 43625, 45739, 1691, 187786, 89864, 10926, 52200, 159817, 187805, 134542, 35356,
    138202, 96651, 10156, 81887, 45106, 167312, 42375, 18037, 18358, 87668, 178364, 77150, 73755,
    187813, 81178, 2182, 187833, 46471, 51784, 46612, 9842, 69493, 64472, 129952, 73609, 77291,
    65259, 54358, 118480, 46218, 47479, 11193, 10107, 187842, 11876, 138217, 66985, 141958, 26777,
    160109, 31378, 187867, 90064, 32655, 187876, 187899, 22919, 86053, 126907, 187913, 97938,
    45520, 151750, 51619, 187921, 19268, 119228, 26089, 19977, 90942, 101116, 102747, 11051,
    61694, 41419, 187948, 130041, 187966, 67022, 92836, 108124, 93318, 54600, 187982, 187993,
    188008, 188018, 4150, 109696, 27078, 148039, 103500, 188038, 4390, 188062, 36089, 142692,
    116212, 188075, 83052, 188091, 188111, 5237, 13899, 188113, 108375, 188141, 112663, 188149,
    188165, 43279, 6421, 188176, 176127, 188202, 15833, 188210, 188232, 105293, 187627]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, 1, 1) (0, 1, 1) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [59097, 44107, 25000, 6844, 97486, 101932, 187326, 176244, 422, 64970, 22792, 158436, 31254,
    188253, 31423, 124870, 44196, 78553, 29579, 33594, 7128, 51437, 187391, 81499, 22757, 179029,
    59255, 7770, 25896, 34232, 50650, 184248, 141274, 68427, 86189, 1100, 1311, 28622, 45017,
    98138, 73112, 44552, 25226, 134458, 34732, 100776, 26034, 67301, 20993, 32826, 188267, 63103,
    15012, 83705, 155083]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [158436, 31254, 64970, 22792, 176244, 422, 124839, 97829, 31269, 41111, 188274, 7024, 28908,
    238, 127350, 42180, 81347, 150493, 97841, 50659, 134194, 87616, 118446, 188291, 141837,
    120688, 17874, 188316, 65819, 91497, 30905, 129415, 97619, 17297, 78553, 29579, 17349, 135915,
    51280, 187694, 81499, 22757, 86227, 59869, 60411, 188329, 167332, 125622, 53672, 183018,
    25528, 24298, 46393, 44907, 42400, 98978, 91703, 60329, 134458, 79912, 1996, 28113, 53530,
    100776, 138046, 120979, 40560, 149902, 142298, 107064, 33832, 102442, 52883, 4001, 188342,
    188353, 188383, 62344, 13843, 188397, 188413, 188425, 188436, 119482, 177448, 188455, 131830,
    188472, 188483, 80541, 188503, 188515, 188537, 63174, 188557, 112099]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [59097, 44107, 70291, 25000, 97486, 6844, 63828, 31269, 135860, 7024, 176244, 29579, 64970,
    158436, 187694, 91497, 59255, 188253, 28908, 141205, 81499, 18393, 46395, 44907, 25896, 73112,
    60329, 142298, 79661, 68427, 7768, 45017, 90710, 76925, 91703, 89880, 134458, 34732, 19111,
    141896, 188571, 61551, 61086, 138454, 147678, 105956, 188580, 188436, 188604, 188610, 188483,
    15012, 188626]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [59097, 44107, 72365, 25000, 6844, 95798, 97486, 41111, 28166, 188274, 422, 78553, 22792, 31254,
    51280, 65819, 179029, 31423, 238, 100407, 18011, 22757, 7770, 46393, 44905, 98138, 91703,
    61551, 33832, 68427, 25898, 45017, 188644, 188671, 60329, 73258, 100776, 188677, 26034, 8630,
    138454, 93196, 3740, 79661, 2345, 105956, 188397, 32826, 157936, 131830, 188698, 94398,
    188704]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [46, 59097, 44107, 16868, 40405, 25008, 6802, 22263, 97486, 25000, 58, 25048, 63806, 27940,
    188723, 167681, 158436, 39820, 163987, 188253, 102074, 29579, 7128, 135860, 50387, 167147,
    176244, 64970, 179029, 59255, 102093, 98113, 17409, 65002, 188748, 44196, 31423, 188765,
    187694, 39900, 188769, 91549, 119803, 41375, 81499, 64166, 23989, 102061, 73112, 25308, 51437,
    8126, 46395, 45106, 7647, 42075, 187326, 1158, 31511, 149970, 45017, 89880, 134458, 188784,
    151750, 187805, 96949, 28071, 24298, 68427, 86189, 25896, 81432, 890, 1295, 31545, 117717,
    168436, 87755, 188813, 34732, 187699, 2898, 178332, 188820, 86539, 19268, 188833, 142298,
    188851, 41419, 11193, 10107, 187842, 46982, 29756, 102666, 91370, 118294, 8270, 68403, 167312,
    28622, 42375, 19597, 87668, 90710, 96076, 77953, 1547, 73755, 26447, 26454, 107252, 170234,
    52122, 182261, 60543, 40560, 187929, 51883, 61086, 10940, 54358, 11051, 79661, 61705, 2344,
    138202, 187966, 105956, 188874, 188880, 35707, 165093, 188897, 187993, 188922, 27078, 103500,
    148400, 188935, 163311, 20993, 188946, 188972, 32826, 188580, 188987, 187519, 188604, 75358,
    161277, 48439, 56530, 161369, 123520, 94194, 180636, 188999, 104519, 15012, 80621, 133132,
    15833, 83709, 135659, 189021, 188626, 189036, 105293, 156556, 189054, 27766, 90609, 159972,
    189058, 95781, 162893, 189083, 124811, 59071]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [26, 6854, 63733, 33549, 33606, 68376, 167153, 50472, 78275, 189102, 120484, 59384, 16893,
    18393, 23969, 6844, 33980, 167192, 23185, 60006, 51000, 125446, 101932, 145441, 167251, 1100,
    68015, 129260, 91685, 84625, 154579, 61388, 115219, 47454, 187449, 145730, 136368, 71712,
    4130, 55009, 189108, 178124, 189120, 155083, 187627]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [26, 167712, 63733, 6844, 78275, 91497, 44552, 189102, 63828, 120484, 40856, 44529, 129260,
    84625, 7768, 141205, 18393, 156792, 115219, 47479, 92713, 10156, 188483, 63115, 189120]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [26, 6854, 169382, 33551, 16893, 167153, 44389, 63830, 68376, 50472, 189102, 97619, 126871,
    33980, 68445, 101932, 120484, 112833, 72968, 189151, 23969, 167251, 60006, 129260, 84625,
    141205, 66046, 174265, 23595, 136368, 97064, 189159, 189181, 178124, 189120]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [167712, 64937, 33549, 63733, 101932, 22792, 6844, 59384, 59178, 187337, 33594, 120531, 78275,
    50929, 120486, 40856, 51000, 184248, 91782, 97619, 18393, 47454, 1100, 1311, 80741, 18037,
    23185, 91685, 84625, 44552, 154579, 125446, 9116, 3040, 96651, 11876, 67301, 55703, 57764,
    178124, 155083, 187627]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [167712, 59097, 44107, 6854, 79447, 6802, 25008, 63733, 6844, 25000, 58, 25048, 39820, 59178,
    7137, 65791, 31254, 63806, 145441, 31423, 78553, 28040, 33594, 28166, 31297, 25077, 422,
    22792, 179029, 59255, 59235, 78285, 120531, 40856, 17394, 124870, 188253, 51280, 189187,
    50350, 159075, 163283, 187361, 91749, 22757, 134116, 103, 28431, 98138, 51058, 187391, 69148,
    167312, 44905, 78813, 91685, 101932, 64260, 80741, 68032, 68427, 73258, 100776, 46578, 19268,
    81887, 52375, 25528, 96197, 7770, 1311, 45017, 81432, 890, 1069, 189207, 119355, 189225,
    125446, 73793, 51775, 125584, 26034, 2334, 73238, 151750, 51881, 19977, 129952, 73609, 77291,
    46836, 189247, 33832, 189249, 107826, 79496, 113064, 119188, 77004, 45106, 1100, 32065, 18037,
    188644, 18358, 68015, 44514, 1843, 71097, 60888, 138328, 187833, 151940, 113325, 164454,
    84855, 189277, 149902, 86537, 51627, 188570, 114379, 61551, 26089, 52200, 101116, 138454,
    3740, 26690, 11876, 11516, 12021, 99739, 113950, 188008, 188028, 148039, 54879, 152356,
    151698, 189289, 32826, 188698, 189305, 187565, 94398, 56881, 189321, 63103, 15012, 189330,
    189356, 113007, 189372, 189381, 189392, 104907, 189410, 184142, 146160, 189429, 189445,
    188704, 111758, 148830, 176127, 189469, 189484, 57764, 80639, 189488, 155087, 187627, 146403,
    189511, 156294, 189535, 189536, 187677, 76697, 105753]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [16808, 16868, 22263, 118221, 127336, 120502, 78207, 31910, 98113, 70928, 136244, 124858,
    158467, 100407, 50275, 97486, 33982, 40286, 45140, 91715, 25462, 168436, 187326, 163987,
    28622, 1185, 19597, 69070, 29919, 42075, 50929, 2798, 18993, 187436, 87819, 74094, 62028,
    91312, 10642, 189567, 72294, 49550, 189570, 15833, 83705]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [16808, 46, 22263, 97486, 98113, 65819, 25226, 70928, 95798, 136246, 65002, 187745, 69070,
    29919, 25898, 100407, 18011, 18993, 189594, 69493, 189611, 134542, 165701, 188397, 189570]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [46, 187303, 118223, 22263, 187326, 64970, 97486, 124858, 27940, 187355, 7128, 17409, 98113,
    154579, 136244, 65002, 25462, 141274, 7924, 17297, 100407, 187436, 31511, 86189, 28622, 42375,
    91715, 29919, 42075, 25226, 50929, 168436, 60926, 79986, 54358, 159817, 189625, 188267, 49550,
    15833, 83705, 27766]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [16808, 16868, 16824, 118221, 158467, 78207, 189639, 95796, 120502, 31910, 70928, 17297, 127365,
    33982, 150991, 136244, 187326, 99315, 159434, 41165, 50275, 1185, 45140, 69070, 18011, 29919,
    176624, 92331, 119045, 74094, 189657, 189670, 148803, 49550, 189570]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [22263, 63733, 16824, 169382, 63806, 39820, 72375, 85, 44170, 33560, 189686, 28908, 59204, 238,
    65836, 6990, 152, 22409, 42331, 28506, 87397, 42043, 29458, 63820, 478, 84400, 25077, 167147,
    59178, 27940, 42375, 18037, 102179, 1265, 50746, 189704, 127350, 42180, 78220, 118290, 119184,
    189726, 45069, 25215, 179169, 17349, 183007, 135915, 78297, 149223, 120774, 18349, 189743,
    1220, 189752, 541, 119674, 7871, 22524, 102126, 120849, 40308, 86468, 17619, 65179, 137833,
    22957, 25561, 44987, 1343, 24147, 1313, 24129, 189763, 128792, 28026, 136071, 108834, 8036,
    189790, 189795, 64309, 42364, 65137, 41180, 68134, 134117, 64167, 70336, 73019, 85669, 184238,
    189812, 43811, 43574, 189825, 189848, 25338, 24190, 187760, 46393, 44907, 60147, 136737, 7768,
    25898, 121199, 169056, 189869, 19170, 167332, 125622, 92331, 174265, 189882, 2696, 189893,
    164370, 115463, 164384, 189910, 71140, 125500, 184958, 2121, 145502, 189935, 2149, 146820,
    162944, 189950, 102391, 142285, 138082, 176470, 34683, 96156, 189960, 189972, 45510, 184757,
    97938, 8935, 45520, 69484, 189998, 1877, 77163, 190009, 190027, 73755, 190033, 26452, 190059,
    91990, 125526, 187833, 99475, 151942, 60997, 51748, 138356, 190078, 174679, 8630, 137916,
    141896, 73545, 9865, 106783, 80952, 142298, 11067, 3757, 190090, 33832, 74265, 81967, 121998,
    190099, 74004, 184079, 66539, 44001, 190113, 35564, 163382, 61965, 54127, 190131, 86595,
    90142, 190145, 54269, 138288, 148013, 43625, 45739, 66403, 93171, 9371, 19943, 190175, 113220,
    109246, 82209, 10991, 190177, 92665, 11125, 185037, 80979, 190204, 73878, 134589, 77405,
    42682, 41301, 69599, 173079, 68144, 136931, 10196, 32613, 53031, 85016, 118737, 142182, 61889,
    85042, 173141, 35879, 99688, 147978, 142246, 35153, 40785, 24473, 122122, 99725, 190208,
    11624, 125828, 3542, 190232, 122399, 109508, 109535, 68679, 11798, 190254, 77987, 60568,
    19977, 65251, 41419, 84970, 138209, 151052, 190265, 145590, 159126, 3839, 136836, 96363,
    42738, 53085, 82420, 90768, 190285, 60598, 121592, 115448, 79475, 53422, 176902, 190297,
    129659, 3259, 52823, 109297, 35048, 29722, 127913, 20330, 190319, 190329, 54024, 99513, 26359,
    117931, 117946, 142421, 190338, 190365, 12243, 190373, 12279, 190387, 154805, 190404, 136677,
    190428, 103355, 141433, 190443, 88445, 190451, 190471, 55005, 190481, 190502, 190516, 88505,
    190532, 152412, 190549, 55155, 190574, 190580, 55173, 152433, 4579, 119703, 85306, 190600,
    152481, 190614, 190630, 190643, 4759, 130830, 69820, 190663, 74721, 135157, 135189, 190672,
    190690, 190706, 190731, 190737, 20786, 190754, 64696, 190776, 190796, 148295, 122727, 185855,
    86919, 87532, 190814, 160736, 79673, 190826, 62565, 55694, 36714, 5008, 190832, 190851,
    190873, 190882, 139088, 147350, 75015, 190896, 103772, 190926, 188397, 190943, 5142, 159257,
    119482, 5183, 190946, 55848, 190968, 190989, 119266, 190997, 48115, 153104, 191008, 93830,
    191024, 36990, 191048, 191063, 43058, 43080, 191080, 191090, 56305, 143908, 191113, 153233,
    14178, 143984, 139309, 191129, 14290, 75280, 191139, 110994, 139318, 191155, 191182, 186286,
    64813, 171633, 191198, 128202, 139405, 21487, 191208, 191222, 5747, 191236, 191258, 56598,
    119283, 48651, 123509, 114928, 186363, 144196, 191265, 101373, 188472, 147164, 191290, 139530,
    191311, 94359, 80464, 75548, 191319, 5816, 150766, 191342, 191353, 29058, 188483, 191360,
    132394, 153648, 191376, 21546]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [191403, 132454, 191421, 137232, 136483, 111517, 191438, 191442, 107558, 191465, 191484, 191490,
    191508, 117407, 191528, 186613, 72250, 191544, 172065, 57398, 127074, 94900, 191561, 191575,
    75985, 15460, 191585, 191602, 105042, 191616, 191643, 97244, 57572, 191648, 120305, 49251,
    191679, 94993, 191692, 191708, 191714, 191736, 191751, 191761, 63470, 191780, 88946, 33267,
    111761, 95246, 161769, 191797, 77818, 57824, 191811, 133370, 191824, 162848, 191841, 133419,
    191868, 105299, 21759, 191876, 128483, 173555, 90541, 95437, 191901, 191916, 191933, 76463,
    133575, 161890, 191946, 191953, 58333, 173597, 191971, 191986, 192011, 87277, 145139, 174332,
    192025, 192045, 192056, 192075, 187639, 105637, 192087, 192099, 76601, 192116, 192138, 192159,
    140201, 30810, 87317, 192167, 112293, 89633, 16763, 87357, 192184, 192198]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [12, 59122, 28368, 42307, 41969, 117524, 16982, 22312, 24026, 50387, 31297, 76870, 59160, 39900,
    50350, 192211, 22433, 120531, 17409, 184561, 78659, 34043, 155721, 78553, 29579, 7275, 29417,
    167786, 17144, 28517, 164043, 156709, 59479, 135851, 126885, 140273, 17795, 124839, 97829,
    76899, 59293, 34062, 115132, 60212, 65926, 163676, 179950, 96081, 28207, 72666, 33640, 31469,
    59363, 95960, 25434, 108578, 65985, 192236, 51055, 78344, 51274, 120752, 17586, 113169, 1251,
    29626, 8132, 118446, 188291, 192248, 141837, 120688, 108858, 51484, 184702, 141811, 120799,
    24333, 50865, 120668, 8014, 38610, 192256, 51117, 87423, 97538, 178336, 71065, 60139, 178364,
    77150, 184915, 184929, 192283, 69417, 119538, 192292, 121798, 108912, 45340, 19746, 52200,
    138200, 42400, 1069, 98978, 1295, 135956, 126907, 187913, 121718, 51969, 3679, 60411, 66088,
    192317, 2037, 2069, 127796, 2848, 192320, 188329, 192346, 60959, 38806, 192359, 127847,
    192370, 23346, 152141, 9887, 192397, 101671, 192400, 114511, 87853, 79823, 30057, 192418,
    147950, 192438, 30126, 162360, 127900, 3948, 90996, 192458, 93412, 96922, 7475, 1169, 61370,
    136296, 78406, 18985, 192471, 159448, 107097, 163701, 192495, 73169, 1691, 192503, 24413,
    45891, 9842, 29795, 192519, 69493, 192542, 129952, 73609, 192559, 192560, 47372, 140482,
    54358, 164739, 192585, 118480, 101197, 46901, 47479, 66892, 47504, 10078, 96333, 192594,
    109291, 10107, 187842, 164769, 11876, 96342, 98363, 88104, 79033, 141956, 127675, 10254,
    160109, 146999, 3428, 192618, 68889, 31031, 120124, 10405, 32655, 19433, 187876, 18708,
    192627, 35150, 102932, 92992, 54181, 35899, 100883, 12045, 192650, 86109, 54302, 128816,
    26330, 73739, 85123, 115677, 134405, 114619, 170807, 192662, 192677, 170937, 192696, 192718,
    192722, 192746, 36151, 119440, 192764, 110037, 192776, 192784, 74801, 192808, 192819, 128138,
    4946, 110359, 192834, 143310, 189657, 13816, 192861, 188436, 192867, 143537, 178753, 192882,
    192907, 110755, 108375, 32859, 192927, 192936, 186293, 131830, 27475, 80449, 75561, 112700,
    189161, 75648, 132282, 192959, 182767, 15309, 192965, 70037, 192988, 6421, 193005, 193018,
    128471]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [70291, 72365, 23989, 103, 95798, 63828, 40251, 22597, 70993, 193027, 259, 22705, 64007, 44309,
    22721, 24067, 187729, 59411, 98113, 78275, 134050, 167168, 59342, 167836, 70717, 17203, 65077,
    120741, 31269, 41111, 45613, 134431, 193040, 70990, 31491, 18225, 193071, 17677, 193072,
    114306, 179797, 183671, 61208, 62086, 22919, 24503, 44937, 1019, 95989, 86053, 68403, 45106,
    167312, 32065, 184871, 81701, 178306, 182224, 79912, 187813, 78836, 1610, 8792, 53530, 46471,
    92168, 45830, 38826, 107225, 9394, 185307, 26667, 11136, 146953, 185230, 34928, 147339,
    193099, 193109, 193125, 193136, 4390, 142692, 159202, 193157, 23687, 193171, 182596, 177448,
    67448, 178822, 111265, 63174, 193194]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [46, 167712, 70291, 72365, 95798, 63828, 22805, 43431, 16917, 295, 7520, 34222, 70579, 209,
    176244, 422, 193214, 59356, 31269, 41111, 34016, 193230, 158917, 66071, 7794, 29219, 7969,
    164256, 193040, 70990, 17008, 434, 17970, 17568, 66134, 118420, 112381, 990, 175276, 125167,
    28677, 69115, 9394, 11136, 24535, 33685, 86227, 59869, 120367, 151901, 178306, 182224, 1494,
    86305, 114269, 120372, 179424, 78836, 112850, 45830, 140372, 174517, 53587, 66833, 32262,
    117809, 26617, 193238, 3151, 193261, 89915, 2356, 96595, 92699, 97671, 40083, 193276, 19360,
    102865, 158565, 39150, 183362, 4390, 193284, 82957, 193300, 142692, 90342, 193318, 118399,
    188579, 193171, 193329, 193348, 193373, 193391, 188701, 111265, 193407, 56726, 132031, 193421]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [46, 70291, 23989, 103, 95798, 63828, 158436, 70993, 193027, 167168, 167836, 22705, 22721,
    42342, 64007, 91586, 98113, 70579, 193214, 17203, 38885, 120741, 158917, 66071, 31269, 86053,
    84592, 69115, 17677, 193040, 193436, 434, 1019, 118420, 7662, 120684, 151897, 169411, 179797,
    134263, 19163, 179029, 24503, 44937, 31491, 45106, 167312, 65855, 175845, 59830, 86227,
    193449, 89882, 193072, 178306, 193463, 179424, 79912, 78836, 34739, 193476, 38826, 174517,
    185307, 33813, 96595, 11136, 97671, 193276, 102865, 147339, 193099, 170842, 193136, 4390,
    193491, 182596, 193348, 160851, 111265, 104550, 6603, 156149, 193194]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [167712, 72365, 103, 23989, 63828, 95798, 31254, 193027, 70993, 134050, 59342, 259, 59411,
    70952, 44309, 100368, 78285, 209, 59356, 70717, 69015, 65077, 158917, 66071, 41111, 22919,
    7458, 28677, 193071, 34446, 70990, 17008, 44937, 66134, 34348, 51390, 120363, 115329, 28917,
    122265, 183671, 59255, 1019, 95989, 45106, 167312, 18225, 1133, 43492, 18375, 59869, 124939,
    73256, 114306, 182224, 66721, 8792, 23302, 53530, 112850, 9749, 45830, 9394, 117809, 78055,
    89915, 146953, 40083, 158565, 39150, 193109, 152324, 193125, 142692, 159202, 138829, 193512,
    193171, 193529, 67448, 193543, 178822, 56726, 132033]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [12, 46, 167712, 59122, 28368, 70291, 72365, 28448, 28434, 22312, 24026, 39900, 50350, 22813,
    43439, 63859, 146641, 124839, 97829, 34016, 193230, 44451, 59217, 16917, 295, 28517, 164043,
    119830, 600, 7520, 34222, 17512, 184598, 162778, 193560, 193576, 25946, 72666, 33640, 188291,
    141837, 368, 7074, 69061, 129255, 28677, 69115, 158917, 118446, 66071, 120688, 78728, 70634,
    45610, 51484, 184702, 134424, 44857, 120811, 60212, 65926, 7794, 164256, 193595, 72436, 25551,
    60761, 114284, 73149, 38902, 129326, 193040, 70990, 193613, 136575, 38668, 180558, 180764,
    41230, 66134, 51117, 87423, 118420, 112381, 990, 43492, 59830, 175276, 125167, 81515, 147449,
    52591, 87885, 86570, 179542, 10208, 162360, 163409, 175325, 174084, 183352, 193618, 61983,
    192458, 90099, 95960, 25434, 44937, 1019, 141811, 45089, 42400, 50723, 50865, 98978, 86227,
    59869, 65383, 135956, 121718, 1813, 34947, 192292, 86305, 164413, 64367, 60820, 114259,
    121798, 125222, 193645, 60411, 99389, 9090, 1977, 66088, 127559, 192317, 180801, 155368, 2037,
    35251, 113849, 2848, 193663, 175923, 28137, 72480, 107279, 188329, 41259, 192346, 60959,
    24613, 26499, 193670, 127847, 121281, 138075, 121297, 23346, 193691, 1761, 140372, 174517,
    66833, 107301, 117813, 52202, 192559, 54358, 130000, 193238, 3151, 89915, 193703, 138200,
    96599, 96333, 52770, 11876, 81896, 114328, 71522, 141956, 3378, 90028, 19360, 107802, 193712,
    121530, 183362, 187878, 129710, 142224, 74356, 193736, 193758, 193774, 193782, 193802, 193808,
    27088, 4390, 55072, 193835, 193284, 82957, 193846, 142692, 4690, 90342, 36292, 116297, 118399,
    188579, 192861, 193348, 193373, 193870, 101286, 193878, 193903, 193906, 48259, 193929, 193945,
    143705, 32859, 27475, 188701, 56726, 132031, 193956, 27516, 144456, 123809, 193969, 97216,
    70037, 193991, 123895, 194011]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, -3, -3) (0, 1, 1) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [29, 16815, 17008, 434, 193214, 59356, 17685, 98923, 95798, 63828, 135851, 126885, 179029,
    59255, 113169, 1251, 65985, 51055, 29219, 7969, 125118, 45192, 91802, 98156, 194026, 194040,
    61352, 61370, 136296, 135978, 169411, 115329, 194049, 194067, 147950, 127900, 192718, 55135,
    88534, 194091, 192764, 160653, 180564, 194105]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [31757, 29, 16815, 17008, 444, 193214, 59356, 70952, 42342, 758, 125016, 23507, 194113]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [31759, 16815, 63828, 17022, 434, 42342, 31269, 193214, 98127, 98923, 135851, 22640, 84592,
    51055, 7662, 18368, 76925, 194049, 52462, 66796, 152141, 107224, 25843, 146534, 192519,
    185369, 147950, 96774, 90996, 179556, 194133, 194149, 14682, 186437, 194170, 57153]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [31757, 29, 95798, 17008, 444, 70952, 41113, 59356, 78285, 17685, 126885, 50402, 7458, 65985,
    175842, 188671, 34348, 52462, 194067, 66796, 26666, 79823, 46901, 65492, 52705, 134763,
    192438, 183318, 127900, 125736, 194187, 79259, 80148, 93672, 186087, 194205]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [12, 46, 59122, 28368, 70291, 63828, 16982, 59160, 192211, 434, 39900, 50350, 179029, 22312,
    176244, 22705, 29203, 59293, 43431, 70579, 98127, 167786, 193214, 42342, 44451, 7520, 184258,
    29417, 91586, 7588, 59479, 135851, 16917, 31225, 295, 97829, 164043, 124839, 19597, 95915,
    120583, 17795, 163676, 44684, 28207, 51278, 60226, 69077, 193436, 192236, 31269, 33640, 29219,
    84592, 51117, 60257, 175276, 69115, 162778, 70634, 95960, 25434, 60212, 7794, 113169, 129326,
    76925, 193576, 8014, 158917, 66071, 98923, 108852, 136575, 184561, 17203, 45084, 184702,
    65926, 173997, 91802, 128622, 118446, 141837, 120684, 86053, 141811, 17586, 60761, 118420,
    7662, 125167, 120714, 120811, 29626, 193040, 8413, 61370, 86305, 9090, 121241, 38826, 96922,
    74187, 30940, 44937, 193595, 65855, 50723, 1069, 98978, 59830, 59869, 8451, 1813, 184929,
    193072, 192283, 169411, 192292, 179424, 79912, 77190, 1977, 194049, 2037, 107279, 188329,
    192346, 194067, 23346, 134323, 152141, 19295, 174517, 3151, 193261, 30057, 2356, 138200,
    11136, 151039, 109291, 185317, 136641, 127621, 10208, 162360, 193276, 163409, 121530, 53106,
    192458, 187876, 73739, 1019, 1027, 112381, 73149, 86227, 135956, 120367, 151897, 178306,
    164413, 127557, 192317, 134478, 28113, 2087, 125472, 113849, 2848, 192320, 194220, 60959,
    38806, 193670, 46554, 92181, 127847, 140372, 86608, 25843, 146534, 192519, 185369, 35356,
    101197, 193703, 194224, 33813, 96599, 66892, 174572, 194246, 47504, 52770, 52265, 11876,
    97671, 147950, 96342, 127675, 149427, 3378, 90028, 19360, 107318, 90996, 193712, 163124,
    41606, 54302, 128816, 194259, 194276, 134405, 130149, 114619, 192677, 193802, 62317, 192696,
    192718, 192722, 4390, 109917, 194288, 194308, 193284, 55197, 194321, 142692, 194344, 128062,
    4690, 90342, 145842, 118399, 143133, 192819, 4939, 194366, 194372, 122821, 193348, 193369,
    192867, 101286, 79315, 75211, 192907, 193945, 97064, 194384, 136469, 194412, 194425, 162603,
    27475, 188701, 14682, 193407, 94261, 186437, 100914, 194432, 67557, 189159, 194463, 75648,
    132282, 132315, 193969, 97216, 6421, 194011, 156149, 193005, 105060]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [7024, 50387, 158436, 64060, 193025, 209, 135860, 155721, 63787, 22721, 24026, 42010, 22450,
    115132, 29579, 791, 120531, 65985, 44432, 38885, 1137, 758, 51055, 89882, 22640, 167312,
    120799, 112336, 18368, 77150, 145618, 194478, 192418, 92863, 26330, 47653, 17144, 7739, 51484,
    68403, 31491, 192256, 184584, 27973, 87423, 175845, 184645, 7475, 136296, 78406, 108912,
    193463, 187813, 127796, 194483, 1691, 134263, 194502, 192397, 52202, 114511, 47479, 10078,
    11324, 146999, 180009, 31042, 69238, 86109, 74174, 44072, 54600, 160509, 194527, 4962, 91192,
    182596, 194531, 163845, 123342, 123402, 75434, 139417, 194133, 194149, 135464, 75561, 104472,
    194547, 33050, 194573, 57153, 194581]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [31759, 16815, 167712, 22813, 42010, 63787, 24067, 7074, 22450, 51055, 70990, 22640, 120688,
    7739, 134424, 66134, 87423, 38902, 18368, 129255, 99389, 92005, 134263, 24613, 66796, 138075,
    46103, 107224, 11024, 3302, 96774, 86570, 193618, 3521, 153096, 143705, 194133, 194149,
    194170, 27516, 144456, 57153]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31759, 141093, 7024, 63787, 64060, 42010, 29579, 22813, 112833, 42017, 120531, 22721, 791,
    137416, 22450, 758, 22640, 24067, 134424, 167312, 120799, 34582, 38885, 18368, 7739, 68403,
    31491, 192256, 25551, 27973, 175845, 184645, 38902, 73112, 129255, 1137, 193463, 46400,
    187813, 1691, 19131, 134263, 136081, 138075, 194504, 46103, 192397, 194607, 11088, 47479,
    146999, 40135, 180013, 3521, 65593, 47653, 74174, 48158, 194531, 48213, 103916, 194618,
    194638, 14474, 194641, 75434, 144157, 194133, 194170, 104472, 194547, 33050, 194573]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [167712, 22813, 28448, 34016, 28517, 42016, 41374, 17008, 34222, 209, 7074, 120799, 184598,
    193560, 51055, 24026, 740, 120688, 70990, 72666, 134424, 164256, 66134, 25551, 114284, 38902,
    18368, 65985, 136296, 72480, 1691, 192418, 40083, 180764, 41230, 45089, 1133, 87423, 990,
    188291, 194660, 114306, 78406, 114259, 41259, 92088, 24613, 154629, 138075, 147732, 9842,
    192397, 66833, 117809, 52202, 118480, 89915, 47479, 96333, 3302, 128024, 82957, 194091, 12870,
    160653, 116297, 188579, 56726, 75561, 194685, 57153]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [12, 167712, 59122, 28368, 72365, 95798, 117524, 76870, 22433, 17008, 50350, 39900, 59255,
    24026, 422, 259, 78333, 76899, 22805, 209, 78285, 59356, 17144, 70952, 59217, 7500, 34222,
    7275, 100368, 17430, 156709, 126885, 16917, 295, 42011, 124839, 28517, 97829, 68015, 194697,
    68313, 140273, 179950, 96081, 194718, 78348, 108578, 34446, 59879, 194720, 41111, 72666, 7458,
    7969, 87423, 990, 164211, 28677, 193560, 78728, 95960, 25434, 65926, 164256, 114284, 188671,
    1251, 25946, 120668, 158917, 17685, 192248, 66071, 193613, 78659, 70717, 51484, 23166, 60212,
    45192, 44927, 180748, 188291, 51390, 120688, 22919, 66134, 193595, 120752, 50865, 112381,
    44857, 160024, 34348, 8132, 78655, 70990, 136296, 114269, 8792, 72480, 65451, 93412, 54549,
    1019, 96014, 45089, 42400, 1133, 60761, 43492, 1295, 86227, 65383, 61313, 184915, 114306,
    115329, 69417, 121798, 60411, 99389, 66088, 194049, 2848, 71181, 53492, 53530, 112850, 41259,
    194067, 127847, 101671, 53587, 66833, 32262, 9394, 52200, 9437, 194739, 192585, 26631, 102413,
    79823, 89915, 114328, 141956, 162360, 164976, 109035, 193618, 39150, 192458, 90099, 54181,
    44937, 38577, 25551, 125167, 59869, 120363, 151901, 121718, 34947, 182224, 192317, 134478,
    42452, 155368, 2037, 127796, 42583, 194220, 60959, 24613, 120979, 174626, 194757, 192370,
    23346, 193691, 10926, 29795, 19986, 107301, 117813, 78055, 88068, 192542, 20078, 140475,
    140482, 54358, 130000, 193238, 88094, 46901, 65492, 52705, 134763, 43668, 71522, 192438,
    127900, 3428, 158565, 183362, 194769, 19433, 129710, 142224, 194794, 53192, 35150, 92992,
    194813, 35899, 137946, 183595, 74356, 114619, 194831, 192662, 192677, 4390, 55072, 128028,
    194842, 193284, 82957, 194848, 142692, 119440, 192764, 90342, 162406, 194866, 167455, 152525,
    194895, 126127, 194902, 74764, 74801, 194921, 194935, 100332, 13742, 120203, 143310, 189657,
    194953, 13816, 152913, 188579, 192861, 193329, 80148, 5207, 186087, 193906, 48259, 193945,
    108377, 193543, 192927, 123222, 56726, 132027, 80449, 193956, 104765, 192965, 194965, 194011,
    194978, 189670, 186631, 195001, 195022, 195035]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [188274, 31297, 31254, 80702, 70995, 70579, 28166, 34043, 68969, 59411, 22312, 31224, 135888,
    34062, 78553, 28725, 17409, 51055, 167730, 69015, 30963, 65985, 125016, 73256, 50402, 45106,
    34530, 24333, 175842, 178364, 118768, 42556, 192400, 90093, 102932, 195051, 167786, 184702,
    28937, 38610, 18225, 32065, 45034, 51117, 17735, 61287, 18375, 1169, 61370, 119538, 159448,
    107097, 28917, 140356, 9749, 46471, 38806, 105921, 192397, 69493, 47372, 114511, 138200,
    67003, 195056, 10405, 41518, 185400, 192627, 195080, 31094, 130435, 4150, 195093, 126128,
    150154, 28838, 110359, 116509, 47827, 195108, 194187, 79259, 195130, 194207, 103959, 178822,
    195149, 57259, 24940, 195160, 75899, 181896]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [31757, 29, 46, 43439, 31224, 68969, 135888, 368, 187729, 193040, 65985, 50402, 118446, 45610,
    28937, 51117, 72436, 118420, 175842, 69061, 127559, 28917, 52462, 28137, 107279, 73355, 26666,
    61653, 26722, 10208, 73971, 195176, 174084, 125736, 194187, 79259, 193870, 93672, 193878,
    194207, 195190, 193991]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [46, 43439, 28434, 193230, 164043, 17522, 187360, 434, 7520, 70579, 368, 24333, 17512, 162778,
    65985, 22312, 193040, 118446, 18170, 33640, 45610, 7794, 72436, 118420, 175842, 73149, 129326,
    51055, 61370, 107097, 9090, 192400, 102865, 180764, 41230, 51117, 65855, 50723, 175276,
    141837, 8470, 193072, 86305, 159448, 195210, 1977, 127559, 121207, 125258, 28137, 9842,
    174517, 69493, 192559, 114511, 118480, 3151, 138200, 96595, 195176, 130676, 193835, 55135,
    128058, 118399, 194105, 110359, 195219, 193348, 194207, 188701]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [31757, 137403, 188274, 68969, 80702, 31224, 78553, 43439, 99315, 17523, 17409, 59411, 28725,
    22502, 135888, 125016, 50402, 187729, 45610, 45106, 69015, 96404, 24333, 175842, 28937, 38610,
    18225, 32065, 72436, 17735, 61287, 73149, 30963, 69061, 98138, 18375, 71401, 107097, 28917,
    170291, 28137, 140356, 2194, 9749, 46471, 102722, 69493, 114511, 61653, 11165, 67007, 82389,
    73971, 10405, 195080, 195051, 182343, 28838, 116509, 47827, 195108, 79259, 93672, 195243,
    195149, 183488, 195250, 195272, 195292, 157023, 195300, 186687, 181896]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [46, 70291, 28368, 63828, 68782, 158436, 39832, 28410, 16982, 33980, 91497, 135851, 22705,
    167147, 44237, 97619, 42331, 167168, 39900, 179029, 135860, 50387, 120531, 22409, 17144,
    176244, 98113, 24045, 25173, 324, 29579, 22721, 167786, 24067, 184561, 59442, 188723, 65836,
    192211, 25129, 31269, 91586, 25290, 31287, 189704, 135915, 68351, 192256, 25896, 44834, 81499,
    187694, 188748, 24503, 17586, 195326, 163676, 1019, 173978, 184702, 158487, 189790, 44684,
    8206, 108858, 195342, 141837, 42364, 149242, 156569, 30905, 89715, 128599, 86053, 46395, 1220,
    7475, 84429, 40473, 40535, 141811, 38885, 175845, 65179, 86227, 51062, 99001, 169974, 108812,
    167312, 51117, 40310, 27973, 45239, 73112, 29626, 102138, 145456, 66002, 68403, 7794, 17735,
    1069, 184645, 73149, 189825, 51278, 72968, 95960, 184584, 98978, 76925, 118294, 31491, 60204,
    41348, 164384, 77080, 125622, 163766, 178306, 169411, 51969, 31682, 60820, 149292, 180464,
    108912, 179424, 107097, 66714, 187813, 179797, 66328, 2848, 189935, 45739, 146554, 42474,
    193668, 8571, 138356, 45919, 71445, 195344, 174679, 45548, 92355, 194224, 35805, 69226, 23528,
    31042, 187876, 195365, 41606, 29032, 32378, 102666, 193072, 192283, 160321, 192479, 79912,
    141874, 26454, 2037, 188784, 19087, 156792, 192320, 69447, 79777, 195389, 138046, 60964,
    51738, 38826, 125560, 194502, 66182, 195401, 120416, 84843, 18616, 51585, 192397, 28967,
    25843, 192519, 102747, 52670, 193239, 11088, 2356, 10027, 26185, 96595, 147773, 25856, 109291,
    53749, 187842, 102442, 195419, 42682, 79033, 29847, 10196, 162360, 92863, 10254, 11358,
    192618, 4001, 195428, 69361, 32655, 107359, 188866, 88269, 23595, 32338, 130133, 122399,
    96922, 4087, 74174, 10807, 81282, 195447, 9599, 64367, 71156, 195469, 157423, 80792, 61405,
    127557, 156750, 194220, 60959, 195480, 107759, 195501, 195506, 158977, 188571, 152141, 19295,
    80014, 136791, 80952, 194607, 142298, 185307, 81848, 134542, 87853, 61705, 11125, 138202,
    187948, 47479, 66892, 194246, 195529, 53790, 98363, 96774, 127621, 67022, 109365, 195543,
    193276, 3378, 92836, 92486, 88120, 195552, 195572, 136836, 66578, 187893, 3542, 88284, 195597,
    74187, 170704, 121706, 26357, 130246, 60444, 140356, 19761, 9842, 65259, 96759, 3873, 146999,
    53020, 142182, 90996, 39158, 195613, 195619, 195646, 190373, 193099, 195661, 115967, 115974,
    74537, 176980, 195679, 189560, 109689, 103355, 109696, 27078, 116124, 152338, 71769, 118373,
    192696, 145790, 160509, 28812, 55050, 195689, 190481, 195706, 195715, 195740, 4495, 167420,
    195748, 195766, 195789, 71845, 122501, 165354, 36198, 130810, 188075, 67230, 195792, 83052,
    160609, 91112, 195819, 195824, 4759, 118399, 195842, 194527, 13363, 87532, 128138, 55638,
    194366, 195862, 195884, 195888, 122821, 91192, 195916, 148399, 186000, 195931, 188436, 55833,
    188987, 195949, 119519, 192867, 131395, 195954, 188604, 70835, 195981, 195994, 196005, 143537,
    116713, 157986, 196022, 196032, 192907, 196051, 108375, 163845, 191063, 163546, 21172, 196078,
    158784, 196084, 143752, 143788, 196099, 196125, 43054, 196128, 159302, 135354, 196144, 196173,
    196179, 196205, 135427, 97064, 5547, 196209, 139405, 14406, 153356, 48407, 21483, 56530,
    120241, 80274, 191208, 194425, 48632, 196232, 113266, 14592, 196253, 188472, 191290, 139471,
    146077, 104366, 188610, 48835, 104472, 196266, 196276, 196296, 194547, 168594, 191342, 189159,
    153537, 104517, 188483, 104550, 196309, 196324]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [111517, 188165, 57028, 118980, 6278, 108740, 100081, 188537, 196344, 186524, 182767, 15318,
    191484, 147207, 194011, 107021, 196353, 196375, 196384, 196411, 191616, 196420, 6667, 163272,
    37852, 57671, 33911, 196438, 67724, 196448, 196478, 67771, 196490, 196506, 196520, 188202,
    144816, 196531, 186857, 196556, 49695, 196572, 144893, 196579, 196604, 196623, 196634, 144974,
    87186, 196645, 21759, 105381, 196657, 137522, 23861, 191901, 196677, 196701, 191923, 166759,
    76465, 148968, 196709, 63536, 178196, 58412, 196734, 196745, 187053, 162000, 196754, 159483,
    149152, 84149, 196774, 196797, 196809, 159561, 23944, 31174, 76806, 196820, 87357, 196842,
    136531, 196863]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1,
  1) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, 1, -1) (0, 1, 1)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [25008, 25002, 16868, 58, 44130, 22263, 22320, 6846, 77918, 64970, 169382, 22679, 23989, 44196,
    196871, 78319, 68376, 117524, 188253, 127135, 27940, 102061, 70575, 28892, 7024, 31225,
    135881, 17409, 406, 44309, 189102, 28504, 1295, 155721, 68445, 128737, 7588, 65002, 141205,
    34043, 23023, 187768, 7768, 31511, 84596, 17785, 61287, 188769, 112833, 136737, 60170, 8270,
    45106, 7307, 87426, 192236, 146795, 890, 45034, 178344, 184605, 7340, 184727, 8126, 59279,
    120714, 129260, 59959, 64166, 32065, 81432, 24147, 42428, 184711, 89880, 19002, 187699, 86539,
    60741, 45613, 42375, 25549, 87668, 90710, 97538, 60287, 81440, 157033, 61313, 77150, 81745,
    87755, 18977, 134458, 34962, 178332, 1708, 99460, 169004, 185102, 24666, 121390, 127611,
    40560, 173780, 184808, 151750, 81243, 42698, 70416, 51484, 28071, 164201, 79616, 136296,
    26447, 159018, 1610, 188805, 194483, 2194, 170234, 129426, 150552, 194757, 167948, 188820,
    91451, 174265, 9384, 188851, 2344, 41419, 79830, 3187, 71491, 175878, 113430, 196881, 20330,
    11394, 102900, 122054, 69238, 34928, 67079, 24824, 96394, 1356, 18062, 25308, 196905, 1813,
    77016, 90925, 1478, 77054, 115219, 137552, 96270, 31697, 134263, 138345, 38806, 106045,
    196924, 109228, 61086, 196930, 60568, 154709, 30995, 192585, 138454, 11051, 26667, 87885,
    52737, 92713, 11193, 10107, 150948, 147678, 147950, 11276, 86561, 196958, 23115, 26235,
    145670, 86588, 154783, 127901, 196973, 92893, 109151, 53972, 69357, 196985, 53356, 3611,
    18834, 86121, 141291, 147842, 180017, 187993, 78436, 197007, 197020, 130569, 148050, 145818,
    155183, 197033, 55277, 136145, 90335, 28817, 159220, 83589, 188580, 197053, 197056, 93657,
    197087, 197103, 197114, 197125, 159942, 197142, 173798, 14212, 197157, 75434, 5747, 180636,
    14555, 197183, 132111, 182696, 150740, 63034, 197195, 173371, 14978, 182726, 21579, 94727,
    197201, 197216, 197236, 197262, 197279, 139841, 197281, 97295, 154237, 197302, 197313, 141721,
    197339, 189181, 155055, 186897, 189120, 189054, 186972, 197357, 166741, 160310, 197368,
    197385, 197402, 197421, 197437, 159972, 189083, 124811]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, 3, -1) (0, 1, 1) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [44107, 16815, 26, 33551, 16893, 97486, 167681, 67982, 184545, 134050, 17225, 17170, 25575,
    124862, 172737, 167215, 7647, 23194, 60006, 84625, 34016, 7435, 184891, 99766, 20476, 63806,
    1313, 1137, 127156, 189151, 2898, 142278, 197453, 184788, 136368, 85123, 160891, 197460,
    58134, 189058, 22204]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 7, -1) (0, 1, 1) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [197480, 16836, 417, 63806, 33640, 44432, 137416, 279, 59160, 29148, 105820, 59293, 42010,
    193206, 43459, 197492, 22953, 84466, 90685, 197509, 197533, 42043, 23194, 102126, 87616, 865,
    60139, 8071, 97829, 78220, 134431, 41332, 25561, 113169, 81347, 7520, 197536, 65985, 197560,
    189727, 44907, 65855, 7662, 7665, 120811, 164097, 197572, 31930, 17795, 42180, 189803, 78407,
    28113, 146820, 188329, 29976, 197584, 11474, 31336, 60257, 19597, 59832, 60006, 1137, 189812,
    81154, 44761, 179955, 2727, 179980, 184891, 2149, 151843, 98249, 155812, 102391, 26030, 81626,
    47333, 73566, 197612, 185123, 98038, 33813, 10156, 109297, 197626, 122025, 127957, 134405,
    125412, 85883, 197635, 138678, 191005, 191048, 131464, 67435, 189625, 197660, 197667, 197692,
    197696]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 5, -3) (0, 1, 1) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [16815, 26, 197480, 33551, 97486, 193206, 120484, 67982, 167681, 137416, 44432, 42010, 59160,
    17170, 197492, 17795, 25575, 197509, 197533, 8071, 184545, 59255, 31930, 102126, 97829, 78220,
    134431, 41332, 189727, 18900, 28622, 23194, 84625, 179955, 146820, 72547, 11474, 25197, 27952,
    22953, 19597, 7665, 60006, 1137, 189812, 90690, 189151, 134444, 19652, 151149, 29976, 129899,
    142278, 197626, 179999, 113471, 122025, 11974, 11718, 134405, 85883, 160604, 191048, 5498,
    32999, 197722, 94800, 197696, 197739]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 7, -3) (0, 1, 1) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [44107, 97486, 6802, 39820, 59160, 167681, 184545, 137416, 242, 67982, 167215, 134050, 279,
    44432, 28908, 59178, 64007, 17795, 33580, 81347, 17170, 134431, 23194, 51437, 22953, 96076,
    102126, 87616, 7435, 189803, 63806, 44907, 1313, 1137, 189812, 189151, 81154, 44761, 184891,
    28113, 34732, 19111, 184985, 142278, 102313, 8630, 184788, 79661, 147751, 185123, 52770,
    10156, 197626, 102006, 11718, 85123, 134405, 115925, 197758, 186030, 32999, 197660, 186489,
    147237, 58990]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 5, -1) (0, 1, 1) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [14, 16824, 63733, 169382, 22312, 85, 126884, 63787, 72375, 193025, 238, 7024, 28504, 59204,
    59160, 137416, 59149, 97829, 44432, 40879, 434, 43431, 28908, 29203, 42043, 42010, 478, 25197,
    22450, 193214, 59293, 33640, 184258, 128745, 112833, 102126, 119014, 29417, 7588, 192236,
    70634, 68376, 7520, 34043, 155721, 193040, 44639, 189795, 31225, 25434, 113169, 78297, 115132,
    179168, 60226, 136071, 100755, 106399, 66071, 40239, 18037, 7662, 681, 183007, 189812, 128622,
    158917, 118446, 17874, 162928, 25338, 145622, 7739, 25561, 19597, 1343, 196905, 189848, 85830,
    45084, 78220, 42236, 7768, 44907, 84592, 193595, 45040, 129326, 23194, 120811, 68134, 77150,
    184929, 9650, 189910, 194478, 147451, 187825, 188329, 134263, 30078, 64071, 77000, 30940,
    29219, 65855, 60257, 44987, 189743, 18368, 59830, 60287, 120714, 1137, 120684, 197560, 89882,
    90925, 34947, 197772, 192292, 86305, 9090, 45656, 28113, 24368, 92026, 1691, 19131, 174003,
    80851, 155812, 38806, 92181, 102391, 34683, 134323, 174517, 86608, 185037, 80979, 30105,
    30126, 162988, 157341, 190329, 197777, 193720, 121534, 70416, 192650, 73739, 108193, 130149,
    17785, 22957, 18349, 25549, 44916, 60139, 1813, 61370, 1478, 115463, 180788, 121798, 108542,
    193463, 73747, 96242, 43625, 179735, 194483, 2194, 100835, 52055, 98182, 129426, 150556,
    138056, 197792, 189960, 46793, 115680, 175137, 101122, 192542, 11067, 197814, 92665, 174553,
    193703, 41419, 33813, 11136, 61153, 96640, 52770, 52265, 136641, 3259, 147950, 11276, 113430,
    85871, 197626, 90028, 163409, 74004, 127913, 66539, 81999, 54509, 61767, 190319, 90033,
    192458, 43753, 190145, 11684, 62044, 148013, 194259, 32751, 194276, 82657, 115839, 12279,
    192677, 197635, 190451, 64660, 55173, 55197, 193300, 197838, 190630, 197855, 79673, 4939,
    4962, 197868, 118919, 186045, 119482, 139212, 193348, 191005, 163147, 153150, 197087, 186235,
    193945, 197142, 197878, 162828, 194384, 75434, 197891, 197908, 5747, 197926, 48651, 27475,
    194133, 48690, 135452, 135462, 186437, 80449, 132072, 197940, 197954, 150740, 150766, 5855,
    33050, 194463, 191360, 197660, 14978, 6421, 97244]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, 1, -3) (0, 1, 1) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [6846, 22263, 63806, 23989, 141093, 22298, 24051, 17409, 44196, 417, 406, 29458, 167836, 65985,
    59178, 189686, 105820, 90685, 120559, 197572, 27940, 173997, 120901, 29148, 189727, 890,
    86470, 79616, 197968, 121243, 34962, 74200, 192418, 70575, 7172, 42375, 108781, 61287, 87426,
    187913, 87755, 29238, 18985, 134458, 19002, 134297, 96270, 31697, 125277, 179494, 107225,
    179875, 61086, 9883, 93175, 53585, 9384, 81243, 52239, 114558, 79010, 86561, 197988, 109035,
    196985, 93313, 26878, 28260, 69238, 19542, 121684, 188580, 143350, 160855, 75209, 159942,
    43058, 21267, 198006, 189625, 100918, 63034, 111400]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 3, -5) (0, 1, 1) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [31759, 72364, 39820, 141093, 22263, 63806, 154, 29458, 18127, 6988, 65985, 70579, 22640, 59178,
    295, 72409, 64060, 91802, 59479, 24129, 17203, 60212, 84501, 86468, 125472, 121241, 134424,
    1027, 17568, 890, 34582, 173997, 175276, 9116, 134478, 107279, 173740, 138086, 73387, 10926,
    140372, 190177, 52823, 40135, 11961, 163382, 93313, 79475, 65593, 43058, 198006, 93948,
    194638, 14474, 198023, 191311, 198038, 105060]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 1, -7) (0, 1, 1) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [31759, 72364, 63969, 22298, 141093, 63806, 22373, 70579, 6846, 158460, 6988, 65985, 406,
    105820, 64060, 112381, 198058, 100972, 198071, 72409, 121241, 120841, 42375, 890, 34582,
    173997, 60761, 108781, 61287, 91802, 60006, 134458, 19002, 151917, 107279, 31697, 125277,
    179494, 107225, 53585, 74200, 73566, 109116, 81243, 52239, 114558, 86561, 179762, 40135,
    163382, 93313, 26874, 121684, 160855, 198089, 198006, 93948, 198108, 153721, 132554]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 3, -7) (0, 1, 1) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [39820, 63806, 23989, 22263, 17409, 152, 6988, 64060, 295, 167836, 29458, 70579, 175276, 65985,
    59178, 189686, 86468, 91802, 27940, 197572, 70336, 24129, 173997, 112336, 112381, 97538,
    120583, 125472, 121241, 192346, 23346, 74200, 192418, 119184, 44937, 42375, 120849, 61287,
    87668, 59479, 87426, 8413, 187913, 136296, 18985, 19002, 134478, 107279, 138082, 9883, 93175,
    53585, 60568, 19977, 52202, 190177, 73878, 69238, 79475, 190404, 198127, 90342, 160736, 5183,
    160855, 75209, 159942, 43058, 116769, 21267, 186357, 144196, 100918, 28291, 132282]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 1, -5) (0, 1, 1) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [16815, 197480, 16836, 58, 6846, 25105, 42010, 24051, 59160, 63787, 126884, 23989, 141093,
    28504, 44432, 127135, 31225, 70634, 193206, 169382, 137416, 22312, 22298, 28908, 59148, 70575,
    44196, 406, 97829, 135881, 85830, 17409, 7024, 444, 29203, 40239, 105820, 70579, 42043, 43459,
    172760, 187768, 7520, 128745, 197536, 146795, 60170, 158460, 81347, 34043, 197492, 100972,
    179955, 30944, 22478, 7307, 7588, 17889, 127443, 865, 8071, 68376, 78297, 78602, 197509,
    112833, 44639, 189727, 681, 31930, 66071, 197533, 60139, 64970, 61287, 50764, 179218, 42428,
    25197, 78220, 41332, 18900, 8270, 30940, 84501, 50723, 100755, 87426, 189812, 90690, 145622,
    96042, 890, 84592, 34582, 113169, 23194, 60006, 129260, 120811, 196905, 17874, 77150, 188329,
    77000, 42237, 42375, 17785, 25561, 44916, 59832, 120714, 1137, 141205, 197560, 18968, 90925,
    151149, 9090, 26447, 159018, 28113, 121243, 146820, 2194, 174003, 29976, 134261, 150552,
    99260, 184777, 40560, 86608, 74200, 73566, 127901, 118721, 179999, 196985, 28071, 50968,
    31511, 164201, 45040, 65855, 24333, 19597, 90718, 7662, 60287, 1265, 1295, 79616, 89882, 2727,
    81745, 19652, 61370, 87755, 78407, 18977, 134458, 19002, 10882, 125469, 134297, 194483,
    151843, 98249, 99460, 155812, 96270, 31697, 125277, 179494, 138056, 197792, 73811, 39022,
    60520, 51855, 101086, 40678, 174265, 179245, 184808, 86539, 107225, 179875, 179360, 93175,
    53585, 47333, 9384, 114491, 175612, 197612, 97671, 185381, 9457, 113430, 86561, 196958, 30107,
    30126, 157331, 163409, 197988, 145670, 86588, 158574, 196973, 134785, 19407, 99655, 69357,
    113471, 122025, 93313, 26878, 11474, 81273, 19542, 192650, 62044, 194259, 121684, 102975,
    109550, 96394, 125412, 85877, 198138, 193300, 55277, 90335, 153150, 198089, 197087, 131464,
    159942, 197142, 197878, 198108, 99993, 75434, 197891, 5747, 194133, 178823, 75461, 198154,
    197236, 113784, 197279, 15529, 139841, 198162, 58093, 188557, 198181, 197385, 197696, 146247,
    101589, 178983, 192045]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, 3, -3) (0, 1, 1) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [16868, 25002, 44130, 22679, 33551, 6988, 65808, 102061, 63887, 78319, 38496, 78588, 120484,
    28892, 189151, 198197, 59279, 28622, 59959, 147950, 109035, 22438, 60741, 51484, 7340, 44494,
    119811, 118254, 61313, 1617, 188813, 151917, 81589, 198222, 45520, 70887, 198233, 154709,
    9509, 26245, 194774, 72547, 69238, 74152, 141106, 198245, 110734, 173798, 14212]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 7, -5) (0, 1, 1) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [31759, 14, 63733, 22373, 119014, 6988, 33640, 118446, 189795, 25338, 295, 72409, 1343, 29417,
    22450, 40879, 59293, 84466, 198265, 107279, 120841, 7768, 44907, 91833, 129326, 151917, 66766,
    102391, 147950, 11300, 162988, 26245, 179762, 61767, 197777, 163382, 197592, 194276, 48158,
    143625, 93948, 165885, 48690, 132072]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 5, -7) (0, 1, 1) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [25002, 63733, 22373, 33551, 6988, 102061, 78319, 33640, 63887, 72409, 65808, 43431, 118446,
    22450, 59279, 59293, 129326, 84466, 44494, 42180, 189151, 198265, 198287, 198197, 194478,
    147451, 107279, 147950, 109035, 28892, 193025, 22438, 72758, 68431, 44946, 29219, 18368,
    81440, 118254, 34947, 1617, 188813, 151917, 118325, 100835, 80851, 66766, 81589, 198222,
    198233, 154709, 20155, 158937, 26245, 61767, 197777, 163382, 43753, 197592, 69238, 182481,
    173798, 93948, 48690, 111219, 132072, 198299, 198311, 39673]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 7, -7) (0, 1, 1) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [25002, 63733, 44130, 22263, 22679, 63887, 33640, 78319, 155721, 102126, 118446, 189803, 59959,
    40879, 1343, 28892, 22450, 59293, 18062, 84466, 127350, 42180, 44761, 23023, 147451, 169004,
    147950, 22438, 7768, 44907, 87668, 97538, 128622, 151917, 138345, 102391, 198222, 45520,
    151750, 9883, 154709, 175137, 138454, 188851, 109297, 158937, 109151, 197777, 109035, 43753,
    197592, 43058, 173798, 165885, 197926, 14555, 27475, 132072, 186459, 133547, 39673]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 5, -5) (0, 1, 1) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [59122, 39820, 44130, 63733, 22263, 63806, 77918, 64970, 59160, 23989, 59204, 238, 7024, 28506,
    27940, 117524, 28908, 279, 59178, 44309, 478, 59293, 17409, 189686, 42043, 167836, 40239,
    33640, 65006, 97829, 33580, 189102, 155721, 197536, 189803, 29458, 1295, 90685, 43459, 97841,
    42180, 112336, 17349, 87616, 187760, 44907, 45034, 84592, 34062, 115132, 31930, 102126,
    127350, 86470, 81347, 34043, 179169, 50659, 189812, 65985, 60170, 59959, 119188, 22957, 541,
    183007, 17795, 136071, 68134, 7172, 32065, 18037, 65855, 25561, 87668, 189848, 136737, 44761,
    145622, 45613, 7768, 31511, 24333, 97538, 17874, 188329, 8935, 198324, 18349, 1343, 17677,
    33727, 184929, 187833, 167332, 184777, 86539, 51627, 53585, 74200, 197612, 118480, 183018,
    121534, 45106, 42375, 120799, 24147, 60329, 25308, 187913, 77150, 184915, 136296, 78406,
    18985, 198347, 134458, 73755, 1610, 28113, 19111, 184985, 38806, 60520, 198357, 45520, 141896,
    9887, 93171, 60568, 9384, 52200, 188851, 120004, 185037, 41419, 192418, 80979, 10078, 11185,
    71276, 147950, 145590, 68144, 30126, 74004, 3948, 70416, 34928, 19543, 192650, 194259, 165093,
    61287, 73019, 184853, 61370, 9632, 136806, 34962, 2149, 146820, 151843, 1691, 92181, 102391,
    26030, 34683, 169004, 45983, 40560, 107225, 47348, 190297, 192400, 192542, 54358, 192577,
    77325, 53672, 9448, 52770, 10107, 46982, 11876, 138217, 81887, 11276, 109297, 86561, 159126,
    29722, 197626, 26874, 102900, 197584, 122054, 92987, 69238, 53356, 11684, 18834, 108075,
    169091, 134405, 11798, 190254, 77987, 30247, 170807, 197758, 12382, 192677, 190428, 55005,
    148064, 192722, 12671, 119703, 197838, 122569, 198380, 131067, 159220, 185949, 83589, 141548,
    186037, 160855, 198385, 186121, 13945, 158761, 193892, 186194, 75209, 194398, 136465, 161369,
    198402, 56636, 14555, 32999, 186357, 148517, 80449, 186459, 63034, 191360, 188149, 186489,
    198423, 198439, 198452, 94727, 63174, 63189, 99156, 186549, 6421, 198468, 95164, 141721,
    88946, 189054, 128483, 188557, 197696, 16239, 198490, 39673, 192035, 22074, 198507, 145388,
    50149, 154521, 99217, 124699, 198522, 198530, 162206]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, 1, -1) (0, 1, 1) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [44107, 25002, 25008, 6846, 58, 22320, 167681, 64007, 44196, 17170, 152, 28892, 40856, 406,
    78663, 134050, 259, 59342, 59363, 78275, 68376, 134431, 178344, 187715, 8126, 67982, 128737,
    17764, 184605, 19002, 51484, 18225, 7662, 129260, 18393, 119830, 118446, 60147, 17949, 79616,
    115219, 64472, 79830, 185082, 85123, 141205, 87426, 64166, 61313, 89880, 198559, 107200,
    185004, 137552, 96270, 134263, 47290, 129426, 185094, 176665, 89864, 184788, 184808, 151750,
    61086, 19977, 20116, 138454, 11051, 26667, 61694, 81243, 147678, 23119, 26235, 42698, 96394,
    185503, 198566, 130569, 148050, 155183, 198580, 188580, 143350, 188117, 197103, 48598, 194133,
    189120, 159972]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 3, -1) (0, 1, 1) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [14, 16824, 169382, 72375, 29203, 152, 193027, 85, 78553, 193214, 24026, 6990, 22312, 78659,
    7588, 192236, 31225, 68376, 7520, 128737, 42342, 434, 7662, 29417, 193040, 66071, 59363,
    78220, 120811, 1137, 59479, 158917, 118446, 84400, 85830, 45084, 7739, 30940, 193595, 60257,
    59830, 23194, 42428, 189893, 19002, 9090, 45340, 155812, 134263, 129426, 61694, 190177, 73739,
    44987, 120714, 197572, 60139, 89882, 115463, 77163, 24368, 127796, 24596, 194483, 92026,
    174517, 86608, 19977, 20061, 11067, 174553, 33813, 11136, 73878, 85871, 190329, 31031, 180009,
    192458, 43753, 79475, 194276, 54600, 115839, 190404, 146470, 88505, 198602, 193300, 160736,
    119482, 5183, 191005, 153150, 186235, 75434, 139417, 197908, 5747, 48651, 191265, 27475,
    194133, 135462, 132072, 75561, 150740, 28291, 197660, 191442, 97244]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 1, -3) (0, 1, 1) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [6846, 58, 16824, 22565, 44196, 169382, 24051, 28892, 31225, 29203, 63787, 42010, 193206, 406,
    85830, 126884, 59342, 29148, 68376, 7520, 72750, 44432, 22599, 137416, 134431, 22312, 25481,
    7588, 865, 8126, 113169, 129260, 120811, 140269, 66071, 23023, 434, 84400, 78220, 60257,
    23194, 120714, 184605, 128737, 120559, 29417, 118446, 70575, 30940, 19597, 7662, 1265, 1137,
    42428, 79616, 19002, 9090, 134263, 121390, 81626, 198220, 179875, 890, 17785, 87426, 179218,
    196905, 120684, 146795, 1813, 89882, 87755, 24368, 194483, 115219, 155812, 137552, 96270,
    31697, 125277, 73811, 45430, 174479, 176665, 189998, 61086, 86608, 20061, 82163, 149391,
    20116, 11051, 11067, 26667, 174553, 81243, 33813, 136655, 3259, 113430, 86588, 81999, 192458,
    43753, 86121, 115839, 130569, 148050, 193300, 90335, 188580, 143350, 191005, 153150, 197087,
    186235, 75434, 197891, 197910, 5747, 27475, 194133, 178823, 14664, 135462, 150740, 197195,
    197660, 169269, 198611, 175090, 49592, 189120, 133547, 197421, 38140, 198635, 159972, 198649,
    124760]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 3, -3) (0, 1, 1) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [25008, 16824, 22320, 22565, 103, 28892, 169382, 152, 259, 40860, 187729, 64007, 17170, 27952,
    24026, 22599, 134050, 78275, 78553, 18225, 50350, 6990, 59342, 78663, 59363, 22312, 124839,
    134431, 29417, 120688, 84400, 150493, 17764, 146795, 52521, 115677, 51484, 113169, 178336,
    43508, 118446, 60139, 60147, 24190, 17949, 79616, 60411, 46471, 190177, 79830, 11136, 146953,
    78220, 42428, 80772, 61313, 18530, 134478, 185004, 137552, 31697, 97938, 138386, 73545,
    189998, 89864, 19977, 11051, 26667, 61694, 46198, 33832, 185138, 92460, 160109, 31031, 10405,
    192458, 190145, 85123, 54600, 148051, 4390, 88505, 198660, 36089, 198580, 160736, 119482,
    177448, 188455, 156893, 5747, 198674, 131830, 191265, 101373, 14664, 75548, 155697, 169269,
    97244, 198698, 198713, 84199, 146781, 127094, 135827, 162893]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, 1, -1) (0, 1, 1) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [167712, 59122, 72365, 30860, 95798, 31254, 39832, 28410, 117524, 33982, 65819, 126885, 259,
    25077, 78319, 17297, 134050, 22409, 59255, 28166, 50350, 42329, 17409, 31297, 167786, 78285,
    422, 180719, 279, 59446, 78553, 187729, 17144, 59411, 320, 78659, 7137, 6990, 22433, 315,
    41111, 100368, 134152, 198725, 50746, 17349, 172737, 7770, 38610, 7232, 22757, 17394, 51280,
    95989, 120752, 636, 179950, 50968, 44937, 51484, 68997, 184656, 17916, 192248, 194718, 41180,
    108834, 188291, 60251, 97928, 17949, 129415, 175861, 22919, 44905, 120774, 1169, 184719,
    184727, 174485, 69015, 50865, 18375, 137833, 25304, 59869, 97979, 25640, 26382, 45106, 86468,
    87423, 61287, 98138, 65045, 8132, 34504, 59742, 18208, 32065, 164256, 17735, 184645, 1295,
    25551, 43811, 159434, 78348, 25434, 45034, 42400, 188671, 119188, 18225, 40462, 96234, 164370,
    198746, 167332, 125636, 115329, 182224, 119538, 109202, 43614, 184476, 3679, 125222, 43625,
    158533, 155370, 138004, 1672, 141373, 125526, 121879, 1691, 112850, 46471, 174616, 183671,
    125578, 142285, 23346, 53554, 179506, 73545, 145649, 19986, 23487, 11016, 2442, 141956,
    195056, 198763, 53192, 93382, 113064, 87480, 114306, 102479, 18985, 69417, 129839, 198771,
    198789, 1996, 2022, 113208, 112394, 8792, 140356, 92034, 43659, 78916, 53530, 64416, 151940,
    46578, 127847, 192370, 189594, 2317, 98025, 198803, 155850, 102722, 140373, 69285, 32262,
    117809, 198827, 117831, 149391, 129952, 109586, 192585, 147913, 107064, 114511, 46901, 52705,
    102425, 130041, 47564, 11916, 88104, 52883, 160109, 3875, 74310, 66509, 85016, 43989, 31031,
    142182, 120124, 192458, 90093, 11516, 112540, 119045, 11555, 35153, 61195, 195080, 70460,
    108057, 93412, 198833, 147833, 90153, 193645, 136806, 192317, 134478, 198852, 198879, 92061,
    38941, 2239, 19146, 185004, 24615, 120959, 45459, 109552, 114379, 9887, 9371, 69493, 90942,
    52200, 198891, 88068, 192542, 102413, 2345, 79823, 198896, 73621, 11165, 190090, 146953,
    33832, 10156, 185162, 99586, 99606, 145590, 29856, 26775, 53020, 68889, 109035, 125736, 39150,
    108124, 43751, 53125, 93318, 142224, 90116, 39194, 99688, 198914, 35603, 122094, 85748, 99513,
    54549, 138244, 151843, 34990, 194502, 118480, 138217, 53790, 92804, 192438, 10196, 196985,
    10405, 69363, 185431, 187982, 142421, 188008, 198930, 198955, 130412, 130435, 198960, 198987,
    192662, 109652, 198994, 199008, 158621, 74659, 190443, 199032, 155505, 148051, 193125, 199041,
    181098, 77607, 55014, 4344, 154820, 185610, 12643, 188062, 199058, 199084, 36089, 142616,
    190549, 199097, 199104, 82957, 199122, 4579, 71883, 31105, 199144, 27182, 114694, 71919, 4798,
    39437, 118036, 12951, 199159, 195089, 13137, 190690, 199172, 74764, 199197, 83294, 199204,
    192808, 110210, 138894, 150154, 194935, 28838, 13642, 199220, 116509, 199240, 20908, 190896,
    189291, 193512, 199263, 189657, 188397, 199274, 199291, 116606, 199311, 119482, 80189, 55848,
    36828, 110671, 55969, 157936, 199322, 28858, 13899, 48115, 160920, 199343, 99850, 48182,
    188463, 178753, 186194, 186239, 193945, 56149, 36990, 199352, 199365, 199379, 199394, 199417,
    14290, 37210, 199430, 176350, 199449, 131830, 80329, 186382, 189305, 62811, 80351, 199469,
    151393, 80449, 199473, 94398, 199488, 199510, 199522, 15052, 150326, 199544, 199566, 150790,
    123633, 75680, 104611, 75714, 199570, 129135, 123720, 199599, 23748, 199601, 107539, 161611,
    100244, 192959, 98887]
private theorem eq64c0 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [199624, 192965, 117372, 191465, 57259, 63262, 6421, 199633, 117407, 186596, 144579, 199653,
    189670, 199677, 199685, 21600, 186613, 189392, 72250, 107578, 199696, 199715, 195035, 106522,
    126528, 63425, 199729, 149694, 67707, 199758, 197313, 199775, 199790, 136700, 199800, 148845,
    133271, 199808, 159332, 140053, 199829, 199854, 144898, 144936, 199864, 199884, 199897,
    188232, 199914, 77858, 39563, 37950, 159058, 182058, 199920, 111979, 49939, 199950, 191953,
    58268, 89247, 199963, 199979, 191971, 16403, 199993, 40195, 166857, 192045, 38214, 63593,
    151776, 124444, 200008, 129227, 21995, 87295, 200027, 200036, 89402, 200052, 200070, 192145,
    133885, 133889, 105736]
private theorem eq64c450 : m64c0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1,
  1) c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-2, -1, 1) (0, 1, 1)
  (c64c0 ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [6802, 25000, 6854, 25048, 22320, 63733, 44130, 97484, 28892, 22792, 16824, 68981, 103, 124870,
    50357, 44237, 120502, 16982, 31423, 17229, 59178, 28431, 184545, 77918, 188274, 42011, 29367,
    120531, 163656, 64007, 70928, 154, 1069, 34043, 150991, 118227, 17430, 40856, 18011, 155721,
    24190, 29585, 80741, 25898, 7462, 27973, 38731, 159075, 99315, 60147, 17764, 77004, 167312,
    29605, 34476, 108578, 97509, 184584, 81432, 97546, 17507, 72830, 40473, 69148, 24097, 69070,
    160024, 44761, 134116, 68403, 890, 1313, 65886, 84421, 73258, 115224, 73793, 51881, 134431,
    43447, 18037, 188644, 18358, 108781, 73151, 178336, 69406, 115111, 178364, 8451, 169043,
    189225, 192479, 108542, 200086, 9740, 45726, 100776, 26528, 2334, 78044, 60520, 34825, 173766,
    149902, 19268, 23098, 200105, 182434, 103064, 96197, 184702, 91867, 18418, 61370, 46400, 2087,
    61456, 60888, 9722, 66360, 113325, 92168, 105921, 51767, 73238, 39022, 184777, 92331, 188570,
    19977, 9889, 71460, 9908, 74209, 200122, 189249, 35048, 82352, 113876, 32310, 200136, 61939,
    185230, 185400, 82457, 176486, 93032, 1356, 18062, 51058, 24571, 65383, 81690, 25983, 200152,
    18993, 129579, 28917, 200163, 136604, 18530, 128911, 127796, 2110, 142140, 200190, 107225,
    26089, 52591, 33795, 73609, 77291, 189611, 93196, 78966, 3740, 84970, 200204, 35447, 109291,
    182273, 105956, 47037, 93263, 20175, 147951, 73926, 96759, 90003, 155902, 127900, 115616,
    174095, 2521, 200222, 122340, 20377, 185213, 200226, 125365, 200247, 12012, 109500, 10549,
    195660, 64615, 148039, 54927, 88465, 200262, 200274, 200291, 200317, 200333, 88637, 83096,
    20651, 13183, 200343, 200358, 47713, 178646, 143253, 146868, 200378, 108256, 173285, 178728,
    101301, 163151, 158761, 143630, 200384, 153162, 200401, 200429, 75315, 200433, 188698, 112639,
    200450, 149611, 101429, 200468, 200484, 173828, 15239, 200502, 153745, 113572, 200525, 172065,
    181896, 184142, 107913, 200541, 148803, 63485, 154291, 189484, 189570, 200559, 111806, 186875,
    196579, 76196, 186895, 200569, 76355, 128499, 166811, 85992, 200584, 200598, 200619, 156294,
    76697, 105753]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, -1, 3) (0, 1, 1) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [59097, 29, 16808, 118221, 158467, 6844, 65791, 16960, 70575, 127131, 167168, 27952, 200629,
    59388, 68351, 17069, 45140, 91720, 78813, 29919, 193230, 87605, 79929, 185064, 19506, 39820,
    24147, 30973, 60026, 41165, 189924, 125584, 125651, 184822, 74094, 12045, 79382, 6325, 200648,
    187214, 189536]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -1, 7) (0, 1, 1) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [63754, 33942, 176243, 39820, 72666, 167730, 22502, 25173, 76870, 17262, 76899, 17026, 31224,
    59348, 24225, 24554, 1339, 41020, 200659, 34139, 200675, 87397, 91720, 22524, 134194, 18127,
    71065, 31529, 124839, 59782, 45613, 189726, 44987, 1251, 150493, 34222, 50718, 51055, 71082,
    78221, 46393, 1133, 44857, 129363, 34348, 164095, 72794, 50900, 140273, 127350, 65145, 159449,
    60411, 19674, 120979, 176470, 168464, 71570, 200698, 45140, 43492, 164211, 30963, 68015,
    43574, 25616, 17709, 59959, 64341, 8750, 200715, 200726, 2149, 121276, 79929, 102391, 19761,
    18632, 79636, 77249, 78055, 134542, 120032, 106715, 142318, 73963, 190319, 35128, 125819,
    35899, 134822, 42105, 88333, 200744, 55703, 147438, 94367, 112730, 200761, 107558, 57729,
    57806, 200782]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -3, 5) (0, 1, 1) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [59097, 6844, 25008, 63806, 76870, 65791, 70575, 22502, 38496, 16960, 17069, 167168, 25173,
    167730, 238, 27940, 44309, 140273, 72718, 150493, 27952, 45613, 91720, 187391, 1339, 44514,
    22524, 134194, 87605, 65145, 39820, 46393, 24147, 30963, 43574, 41165, 25616, 59959, 189924,
    79929, 120979, 129899, 188677, 26034, 96171, 141896, 184822, 61551, 77249, 101029, 130000,
    134542, 35128, 137928, 113480, 35899, 12045, 103387, 103504, 147438, 185991, 186396, 200789,
    148871, 200812]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -1, 5) (0, 1, 1) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [29, 16808, 63754, 118221, 6844, 59348, 136246, 16960, 65791, 22502, 31224, 167730, 76868,
    27952, 24554, 140273, 200629, 34139, 200675, 31529, 70575, 179029, 50900, 22524, 124839,
    78221, 59782, 45613, 189726, 80710, 1100, 91720, 29919, 17709, 176470, 109377, 168464, 17170,
    40879, 45140, 1339, 30973, 68015, 129363, 43574, 72928, 41165, 87686, 40014, 115327, 19674,
    189924, 184985, 184301, 73963, 47613, 106068, 35128, 113480, 35899, 42105, 85262, 158062,
    200820, 200840, 107558, 200789, 200782, 58501]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -3, 7) (0, 1, 1) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [12, 169382, 22263, 16824, 24026, 72375, 135850, 68969, 85, 70995, 28908, 188274, 152, 189686,
    76868, 22502, 149843, 124839, 167730, 25197, 17008, 22805, 238, 78333, 87397, 31224, 63820,
    40879, 135888, 59356, 76899, 72666, 7500, 118235, 22524, 99315, 108788, 7275, 17430, 108578,
    78728, 120502, 34222, 34043, 155721, 70990, 140301, 65137, 42011, 95960, 1251, 149223, 34062,
    183006, 64309, 194720, 102097, 158917, 200861, 127409, 42375, 34348, 179169, 44587, 43574,
    180748, 189848, 66071, 188316, 120688, 64146, 118772, 28937, 22957, 44987, 68015, 24571,
    25338, 22740, 189726, 23166, 200878, 46393, 25898, 7458, 31346, 60761, 114284, 91720, 44857,
    8036, 178364, 184913, 200880, 81513, 42556, 71140, 60411, 73747, 28917, 53660, 8266, 25877,
    96014, 7969, 18349, 25561, 1133, 108781, 43492, 175842, 164211, 30963, 160024, 51390, 73256,
    71082, 25983, 129502, 164413, 114269, 121798, 71401, 107097, 1937, 91889, 200726, 127796,
    2121, 71181, 2149, 42583, 72480, 112362, 120979, 200898, 19736, 93171, 82209, 88094, 89915,
    200927, 52823, 114332, 71530, 182434, 3948, 159145, 137647, 54078, 18708, 54181, 183595,
    10607, 173990, 73151, 189743, 1343, 38731, 71065, 65383, 136296, 189893, 1466, 192292, 200152,
    46400, 33733, 10865, 99348, 24586, 61456, 145494, 9726, 2914, 45739, 53504, 187825, 9749,
    1708, 105921, 45845, 9865, 200932, 174503, 19943, 19977, 107301, 9394, 78055, 194749, 140475,
    174019, 130000, 159810, 200951, 66892, 89968, 175203, 101202, 3247, 96685, 74265, 3259,
    200965, 109297, 82383, 109371, 162360, 155902, 127900, 127913, 200136, 54045, 163382, 90099,
    129710, 35128, 129722, 54127, 112546, 150577, 194813, 86599, 137946, 88333, 114619, 190365,
    200982, 103281, 103311, 141433, 190532, 201004, 193318, 190663, 194895, 138833, 194921,
    190731, 126128, 29306, 201020, 176513, 139088, 200378, 195108, 108256, 147438, 152913, 190926,
    197868, 79259, 192861, 201038, 192867, 201050, 186087, 195124, 108375, 186286, 48690, 201061,
    188472, 113119, 62850, 56726, 94367, 200468, 111476, 201086, 197205, 153745, 101808, 194011,
    107017, 194978, 201092, 172065, 181896, 201108, 72273, 191561]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, -3, 1) (0, 1, 1) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [97484, 63733, 39820, 103, 137403, 29352, 33953, 120531, 124870, 176243, 163656, 59342, 84400,
    51055, 27940, 59204, 17026, 200659, 126861, 72794, 59178, 44927, 201127, 17262, 78221, 81432,
    40308, 18418, 125298, 26528, 65449, 192400, 46198, 184545, 71046, 18037, 27973, 60287, 34476,
    126907, 189225, 192479, 201144, 157263, 200163, 136604, 2164, 115224, 100776, 19691, 200105,
    201165, 119728, 137628, 87849, 3740, 26667, 134545, 193263, 185033, 200122, 96759, 127621,
    130316, 92835, 174095, 106006, 185400, 88202, 115768, 175978, 100328, 55703, 146868, 201174,
    201192, 188698, 132037, 153648, 200484, 201201, 201220, 194967]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -5, 3) (0, 1, 1) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [31757, 70290, 63806, 137403, 63733, 39820, 28504, 84400, 865, 65838, 51055, 50402, 209, 27940,
    16917, 80702, 34011, 45192, 156709, 189763, 70717, 18311, 65926, 40308, 174626, 65449, 45610,
    17970, 38577, 81432, 96404, 990, 44927, 99389, 173726, 162948, 60926, 194220, 66403, 193238,
    35356, 53705, 54459, 82389, 92835, 74004, 190329, 190285, 182343, 102025, 190989, 5304,
    123222, 153648, 201220, 104638, 195292, 195300]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -7, 1) (0, 1, 1) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [63806, 39820, 103, 63733, 120531, 28506, 65838, 80702, 16917, 59342, 84400, 209, 990, 51055,
    27940, 59204, 40308, 45192, 59178, 72794, 184238, 189763, 34530, 44927, 125167, 178336, 68313,
    66088, 2848, 174626, 65451, 192400, 46198, 118290, 1019, 18037, 27973, 18358, 17619, 156709,
    34476, 78655, 126907, 61370, 192471, 99389, 162944, 115224, 194220, 66403, 113220, 87849,
    193263, 185037, 41419, 84970, 138200, 185400, 190285, 117946, 103137, 193284, 190706, 100332,
    201245, 13816, 5142, 159257, 101373, 132037, 153648, 200484, 37491, 201201, 194967]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -5, 1) (0, 1, 1) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [31757, 70290, 7043, 29352, 137403, 39820, 100711, 209, 97484, 25102, 65838, 51055, 163656,
    17026, 80702, 125167, 201256, 117582, 45749, 34011, 65449, 1787, 81432, 18037, 193595, 27973,
    45192, 96404, 45140, 44927, 60287, 99389, 157263, 200163, 2164, 115224, 100776, 8879, 25822,
    200105, 201165, 137628, 26667, 46198, 193263, 120032, 145568, 82389, 130312, 92835, 74004,
    174095, 175978, 160900, 93767, 132037, 201220, 104638, 201271, 75826]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -7, 3) (0, 1, 1) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [28368, 63806, 22320, 22263, 63733, 39820, 28892, 22792, 76870, 103, 189686, 28908, 152, 188274,
    59178, 16982, 238, 25173, 64007, 27940, 63820, 76899, 120531, 59204, 87397, 59342, 127409,
    72666, 40860, 124839, 72718, 70928, 34043, 50718, 65145, 84400, 1069, 200659, 24225, 50659,
    127350, 34530, 135915, 134194, 24190, 46393, 184584, 7458, 34062, 115132, 50900, 22524, 42180,
    40308, 150493, 155721, 97841, 183007, 43574, 51055, 44761, 17764, 118294, 1343, 179169,
    140273, 7871, 8036, 64309, 68403, 71046, 42375, 18358, 1133, 44987, 25338, 60147, 59959,
    118772, 134431, 80741, 25898, 120799, 178336, 188316, 60411, 184757, 159798, 22957, 189743,
    193071, 201293, 184915, 73755, 125622, 91451, 187929, 51881, 9842, 53672, 46198, 193263,
    142318, 114332, 167312, 18037, 24333, 1313, 91703, 51058, 178364, 126907, 184929, 61370,
    192471, 159448, 89817, 127796, 187833, 100776, 92168, 120979, 129899, 188677, 24666, 97938,
    201303, 8630, 93171, 19977, 192400, 77283, 47372, 82209, 109262, 87853, 185037, 200122, 84970,
    138202, 47574, 189249, 30126, 182434, 127900, 136836, 3948, 85042, 163382, 185230, 18708,
    115769, 194813, 99739, 27973, 85669, 64183, 136296, 201326, 71156, 107097, 2121, 2149, 42583,
    121276, 45726, 26528, 102391, 176470, 19761, 201341, 149902, 73609, 65259, 54358, 46836,
    130000, 187805, 26667, 69542, 66892, 192418, 129659, 109283, 28239, 11876, 28250, 183018,
    130312, 201353, 71570, 113876, 32310, 155902, 190319, 174095, 54024, 82420, 35128, 129722,
    185400, 200226, 12012, 185253, 35899, 99709, 99725, 190208, 11624, 114619, 190338, 12302,
    190387, 185529, 170937, 103472, 103504, 88505, 201004, 55230, 71867, 119440, 201373, 83225,
    200343, 185839, 200358, 146868, 188091, 190926, 201385, 55785, 185991, 159257, 36775, 192867,
    186121, 177448, 158761, 201406, 201419, 186167, 201430, 108375, 201446, 113111, 104318,
    132037, 186459, 201459, 94727, 201479, 123818, 186524, 194967, 194988, 186627, 104907, 153936,
    200789, 107913, 154014, 189484, 15886, 186875, 162848, 191933, 201499, 112099, 58333, 200782,
    201517, 201524, 201544, 89365, 41902, 133808, 201560, 187143, 201579, 126665, 89475, 124556]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, -1, 1) (0, 1, 1) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [59097, 25000, 6802, 97484, 25048, 44130, 65791, 44309, 124870, 27952, 28506, 77918, 65002,
    163656, 184565, 167168, 22705, 167836, 31469, 98113, 120502, 45613, 97546, 77921, 69148,
    16960, 118227, 60170, 17507, 115224, 184702, 31491, 69070, 34348, 100407, 600, 120688, 136737,
    89715, 18418, 18993, 71460, 46218, 185044, 12045, 18011, 34476, 134116, 73258, 8451, 81741,
    28917, 136604, 18530, 156750, 129864, 61456, 9732, 99010, 102715, 187786, 19268, 23098,
    184822, 119228, 107225, 26089, 200105, 93196, 3740, 41419, 137430, 105956, 103064, 2525,
    20377, 93032, 85160, 195660, 64615, 82881, 88637, 201588, 79259, 201192, 188698, 43275,
    200525, 201604, 189570, 156294]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -1, 3) (0, 1, 1) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [12, 169382, 16824, 85, 78333, 28506, 70993, 72375, 29579, 59356, 22312, 65836, 24026, 184561,
    17430, 108578, 42011, 120502, 34222, 118227, 70952, 17008, 34348, 7275, 158917, 70990, 31469,
    189726, 44857, 30963, 156709, 66071, 120688, 29458, 22740, 28937, 23166, 96014, 60761, 43492,
    91720, 164211, 65886, 115463, 28917, 200726, 61456, 72480, 115224, 19746, 66403, 119228,
    54181, 25561, 160024, 72794, 71065, 73256, 189893, 1877, 38806, 200898, 105921, 19736, 147718,
    9865, 174503, 9394, 78055, 113220, 88094, 89915, 41419, 165039, 79033, 52823, 67003, 109371,
    162360, 54045, 190285, 137946, 117946, 157560, 103281, 4150, 119703, 135112, 193318, 190706,
    110359, 200378, 201245, 147438, 79259, 192861, 190943, 201050, 195124, 191008, 186286, 101373,
    188472, 94367, 101808, 107017, 75899, 172065, 181896, 201108, 191561]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -3, 1) (0, 1, 1) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [6802, 169382, 44130, 22567, 23989, 77918, 16824, 28506, 22705, 65006, 24067, 44309, 17170,
    27952, 22312, 40249, 167168, 98113, 29579, 31491, 39900, 65836, 184565, 167836, 31469, 24026,
    97829, 45613, 7275, 118446, 29458, 81347, 60170, 97509, 46699, 100883, 184702, 97538, 1251,
    70726, 71065, 120688, 136737, 89715, 187760, 18418, 187813, 188329, 66403, 9394, 71460,
    185307, 189726, 65886, 31478, 8451, 200163, 18530, 156750, 194220, 137552, 158544, 174679,
    45520, 187786, 69484, 119228, 107225, 26089, 74200, 185104, 142298, 41419, 79033, 162360,
    146999, 20318, 32655, 54127, 12045, 195661, 4150, 142692, 119703, 188075, 201622, 201594,
    190706, 190882, 190943, 188436, 5183, 186058, 93743, 169799, 186286, 30440, 188472, 188537,
    63174, 186583, 172065, 104944, 27799, 201647, 201653, 201668, 187185, 189535]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -1, 1) (0, 1, 1) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [97484, 25048, 169382, 22567, 124870, 16824, 33953, 77918, 42011, 78333, 68969, 31224, 59348,
    163656, 22740, 135850, 17262, 167836, 120502, 34222, 91580, 167730, 40249, 22502, 45613,
    24026, 129275, 17430, 18127, 69148, 44857, 69070, 1251, 201695, 158917, 29585, 17008, 29458,
    189726, 91720, 164211, 160024, 17507, 118227, 126861, 7275, 120688, 184545, 96014, 102179,
    30963, 68015, 34348, 65886, 18418, 28917, 72480, 115224, 78044, 141390, 18632, 134545, 81432,
    38731, 59708, 34476, 24571, 51390, 97509, 65383, 73256, 189225, 18993, 157263, 200163, 136604,
    18530, 200726, 127809, 77224, 200898, 105921, 76973, 102715, 69484, 107225, 9865, 26089,
    174503, 200105, 78055, 194749, 3740, 88094, 147773, 150369, 165039, 137430, 96685, 109371,
    162360, 127913, 200136, 200222, 200247, 195660, 64615, 103281, 200317, 193318, 143253, 200378,
    147438, 79259, 192861, 186058, 182597, 195124, 169799, 201192, 188698, 94367, 153745, 101808,
    107017, 172065, 181896, 201108, 72273, 189570, 137345, 83776, 49754, 76355, 201710, 161957,
    201723, 201738, 41913, 156294]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -3, 3) (0, 1, 1) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [29, 63754, 33942, 25048, 97484, 115027, 31224, 33953, 76868, 68969, 135850, 103, 137403, 154,
    167730, 17229, 42011, 78728, 59348, 16824, 22502, 24026, 29352, 238, 149842, 184545, 124870,
    163656, 124839, 29367, 22740, 120531, 188274, 17022, 127409, 78333, 17026, 209, 87397, 24225,
    155322, 24190, 34222, 118235, 50718, 17764, 97509, 25102, 150493, 155721, 24554, 117582,
    170206, 17709, 76892, 17430, 29605, 18127, 167281, 29539, 31529, 120502, 149223, 140301,
    34139, 97908, 99315, 78221, 50900, 44587, 158917, 200675, 71065, 22792, 27973, 175250, 59708,
    65886, 40879, 59782, 189726, 77004, 80710, 18311, 96014, 45089, 102097, 34476, 43574, 72928,
    118772, 19576, 7458, 81432, 96404, 45140, 91720, 44857, 69070, 1251, 24571, 188316, 178364,
    60411, 200879, 8266, 18037, 173990, 43492, 44987, 38731, 30963, 160024, 18011, 71082, 19626,
    25983, 115327, 46400, 19674, 91889, 28917, 9722, 72480, 66360, 113325, 120979, 176470, 65449,
    91451, 155806, 149902, 46198, 88094, 120032, 184301, 201747, 147951, 96759, 96197, 173978,
    80741, 120799, 188652, 1133, 31346, 91867, 102179, 1069, 108781, 68015, 34348, 73256, 18418,
    87686, 169043, 64341, 189225, 136296, 192479, 159449, 200086, 200715, 157263, 200163, 136604,
    200724, 24586, 127809, 2164, 2914, 115224, 100776, 38960, 19691, 8863, 105921, 19761, 167948,
    78797, 24666, 151528, 46704, 92331, 51881, 51903, 23098, 26667, 134545, 183164, 193263,
    185033, 200122, 106715, 201769, 26766, 142318, 93263, 97676, 66933, 47597, 41475, 90003,
    73963, 130316, 92835, 47613, 168464, 158565, 42711, 24707, 200136, 115616, 174095, 3948,
    159145, 137633, 200222, 122340, 106006, 90099, 201783, 112546, 18708, 115768, 175978, 194813,
    138224, 121601, 134822, 42105, 93032, 201796, 200291, 200317, 193318, 79259, 182597, 201819,
    114792, 153162, 184346, 200401, 200435, 201835, 112730, 200468, 200484, 111476, 153745,
    201271, 101808, 75826, 184379, 172065, 181896, 72273, 148921, 16153, 191923, 112060, 41859,
    112099, 200782, 112213, 200619, 149015]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-4, -3, 3) (0, 1, 1) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [6854, 25000, 22320, 68981, 118221, 65838, 91490, 28431, 38541, 44237, 242, 125042, 136246,
    77918, 41165, 201851, 24097, 1100, 44761, 127621, 127900, 192212, 184702, 43447, 72830, 50588,
    201869, 51356, 8451, 201875, 8879, 51775, 201895, 141388, 97938, 180825, 93211, 35447, 10167,
    109377, 149428, 201911, 185400, 152086, 127920, 142955, 173828, 200502, 137248]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -5, 7) (0, 1, 1) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [31757, 12, 22263, 100711, 108788, 65838, 72666, 189848, 120688, 65137, 16917, 34011, 22957,
    7275, 25197, 135888, 76899, 41020, 28711, 99389, 1787, 46393, 25898, 114284, 65339, 107052,
    2149, 8879, 10167, 200965, 145568, 200927, 74004, 71578, 127900, 54078, 101254, 137946,
    197868, 201050, 104638, 166335, 183488, 197223]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -7, 5) (0, 1, 1) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [25000, 22263, 22320, 63733, 68981, 38541, 72666, 44237, 34043, 22524, 120688, 65145, 44761,
    25197, 22957, 77918, 135888, 76899, 1356, 41020, 127350, 42180, 29585, 59959, 81513, 45726,
    127900, 192212, 46393, 25898, 18358, 178336, 180748, 129579, 2149, 8879, 141388, 97938, 19268,
    87849, 175203, 35447, 105956, 189249, 47037, 200927, 127621, 109371, 71578, 190319, 52331,
    192861, 201050, 186121, 153648, 173828, 166335, 201092, 107913, 201499, 161957]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -5, 5) (0, 1, 1) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R01.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [25000, 22263, 100711, 118221, 65838, 28431, 44237, 72666, 38541, 34011, 91490, 22805, 120688,
    135888, 76899, 24097, 114284, 41020, 50588, 127350, 8017, 28711, 41165, 201851, 81513, 42556,
    99389, 127621, 127900, 77918, 70995, 192212, 68804, 23168, 45021, 7969, 175842, 69406, 51356,
    164413, 77175, 1937, 10865, 107052, 201875, 8879, 51775, 201895, 141388, 93211, 35447, 93225,
    10167, 200965, 200927, 109371, 74004, 71578, 52331, 185400, 178527, 197868, 75101, 201050,
    173828, 104638, 201499, 201929, 38153]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (0, 4, 4) (-8, -7, 7) (0, 1, 1) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R01.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,7,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,5,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,7,5) (0,1,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,5,7) (0,1,1) R01.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,3,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,3,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,1,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,3,1) (0,1,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,1,3) (0,1,1) R01.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,1,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,7,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,5,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,7,1) (0,1,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,5,3) (0,1,1) R01.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,3,1) (0,1,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,3,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,1,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,3,5) (0,1,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,1,7) (0,1,1) R01.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,1,3) (0,1,1) R01.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (0,4,4) (-2,1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-1,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-3,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-1,-3) (0,1,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-3,-1) (0,1,1) R01.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,-1,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-5,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-7,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-5,-7) (0,1,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-7,-5) (0,1,1) R01.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,-3,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-1,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-3,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-1,-7) (0,1,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-3,-5) (0,1,1) R01.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,-1,-3) (0,1,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-5,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-7,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-5,-3) (0,1,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-7,-1) (0,1,1) R01.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,-3,-1) (0,1,1) R01.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (0,4,4) (-2,-1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,7,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,5,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,7,-3) (0,1,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,5,-1) (0,1,1) R01.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,3,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,3,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,1,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,3,-7) (0,1,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,1,-5) (0,1,1) R01.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,1,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,7,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,5,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,7,-7) (0,1,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,5,-5) (0,1,1) R01.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,3,-3) (0,1,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,3,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,1,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,3,-3) (0,1,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,1,-1) (0,1,1) R01.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,1,-1) (0,1,1) R01.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (0,4,4) (-2,1,-1) (0,1,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-1,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-3,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-1,5) (0,1,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-3,7) (0,1,1) R01.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,-1,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-5,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-7,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-5,1) (0,1,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-7,3) (0,1,1) R01.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,-3,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-1,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-3,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-1,1) (0,1,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-3,3) (0,1,1) R01.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,-1,1) (0,1,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-5,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-7,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-5,5) (0,1,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (0,4,4) (-8,-7,7) (0,1,1) R01.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R01.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (0,4,4) (-4,-3,3) (0,1,1) R01.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (0,4,4) (-2,-1,1) (0,1,1) R01.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (0,4,4) (-1,0,0) (0,1,1) R01.union 0 :=
  done0

end Sun273568.Quad.Geo2.R01.NegX
