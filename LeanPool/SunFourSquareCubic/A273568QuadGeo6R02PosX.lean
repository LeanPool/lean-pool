/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool6
public import LeanPool.SunFourSquareCubic.A273568QuadGeo6R02Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo6R02Pos X -/

@[expose] public section

namespace Sun273568.Quad.Geo6.R02.PosX
/-- Packed bitset 0 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask0 : Nat := sunMask% [
  "f6ff4ff7fff6f6ff67f7ff75feff4cfffffffcffcff4ffc4fcff44f5ff5ffcffccf4ff46f4ffc4feffeff5",
  "ffcfffff44f5ff55f5ff5ff5fffff7fffff22a2g20/88001fffffff888cdf00881fffffff7777ff44655ff",
  "ffffff018ffeefeff110cff4fc01f00201fffffff5800fffaag124/0a4ff54ff4fffaabf20221f80a0ffff",
  "ffff8ca8cf00288f0fa00f3f31ffdceccf002f0f4ff88faeeaaf112aff2f622ff4644f57775f18f0ff222f",
  "afa6a2ff54cf4f2f2f3f95131ff1200fffffff80284f0ff82f0f84cf1311ff66f66f00800f40180fffffff",
  "9148ff0f400f00300f13155f1880ffffffffbaa8ffdcefcfbfeaff98aadf98a8cfffffff9ca8cfffffff9f",
  "e8cf99b9ffdcfccf9ca8fff8b8cfbfeaef99a8ff9ff8cffbbaefdfffdf98affffbbfff2f8fff5fcfff6fa2",
  "ffaa8affc2c0ffffffffd6ccff02f8ff8fafff57f5ff46e4ff0290ff4298ffafeaff1388ff0fc0ff02a9ff",
  "5fd5ffda88ff23affff2a3fff77f7fff6ffff2233fff233ffffffff22b7fff2b3fffb33ffffffffeeffff6",
  "6f7ff23bfffffffff32bffff633ffaabbffffffffa23fff22f3f65c4ffffffff6f667f44465fccc44fffff",
  "ffc44c4ff44ccfcfc54f7777ffcceccf64444f755d5feeeeef554cff4f544f4474ff57d55fdc44ff777f7f",
  "2ff3ff5fdf4f3ff33f8f823f8f825fffffffff8a4f8f8a2f1f931f1fd3ff6fe74f2f824f5ffb1fafeaaf5f",
  "8aff8fc60f0fa30f9f9bff1f82ff2faf2f2080ff544f5f2f62ffffffffa8889fffffffaaaeffffffff0f80",
  "3f1111ff54f4g14/aeeabf736affcfccff00201f57755fff22ff333f3ff6e6ff544f5f6fefff7666fff666",
  "6fffffffc44c4f444c5f6ff66fffffff54644f44f44fc45c6feeffef554cffefeeef44f44f57555f5c54ff",
  "666f6f22a2ff74efff2fa2ff0082g14/8098ff8088ff0f80ff1191ff44efff0080ff4098ffffffff1188ff",
  "0fc0ff42a8ff9391ff1888ff6fefff28c0ff5c4fcf7fe67f4c4eff881f0fffffff8808ff0f081f8f800f19",
  "17ff4f644f99111f481a0ffaeaaf3b3aff0f400f08200f9f1fdg13/20a1ff54ef4f3fb33f00f39f80a10ff",
  "fffff8aa9cff9a98f0faf0f11b1ff54e54f00f10fe8bb9faafbff1fa9ff8fe98f00f10f13b35f98a1ff22e",
  "fffa8c1ff544fcf6ff27f00425f80404fffffff8f494f10485f0ff04f1155ff666f6ffffffff0f94ffffff",
  "ff348ffffffff88e8cff3515f984fff227f6fffffff746f6f2f223f012f1fa0220fffffff84b8ff00280ff",
  "fffff1f39ff44f44f18240fffffffeeeeef1128ff8fe88f00300f13315f1f2fff22af2f7199ff5d5fff3f3",
  "3ff1137ff9113fffffffff77fff1159ff3f91ff1115ff5575ff1511ffffffffbbffff1159ff1ff1g14/1d1",
  "1ff333ffffa98fff6df4fff323ff2121ff21a0ffffffff3195ffa988fff900ff3f1fff674fff2100ff3f80",
  "ffffffff33affff500ffa300ff39f5ffa1ffff23f2fecccff56cf4f6fe67f44dfffc4f54fffffffc4ec4fc",
  "ccfcf4fc44fffffff46e54f55d55f44dc4feefeef77eeff4ff4ff44e4cf57d55f5cc4ff77ff7fffffffdfc",
  "fcf3f223f20021fc4200fffffff80484f100e4f0f8f8f115fff4c6fffa2ff2f51191faaeaaf1518ff8f400",
  "ff0220f57555f3a2fff662f2f3195ff554f6f2f363f03061f898c8g13/810c8f1f9f3f1f15ff5564cf0f14",
  "0f49fc0fffffff118cff5f445f23266f9b9ddf3b2effafafaff4c4ffdecfcf6f667f44465fcccfcfffffff",
  "e44cff454c4f6fe66ff5f5ff44644f46445fc45c4fffffff554fff5f555f4464ff5755ff5c44ff766f6g12",
  "1/2581ff766f7f2ff33f34031fa6233ffffffff4f95f240f1faf811f3773ff66677f25011fec99ffaeebff",
  "3509ff2f415faca99f37115fbf01ff373f3f2093g14/00071f82010fffffffcc4d4f544d4f2fa7af5555ff",
  "446d4f151f1fffffffaaebaf1f29ff0f410f00210fffffff1911ff223f2fa8faff74ffff2ff3ff20f6ffa0",
  "f2ffffffffa0faff20faff2ff2ff39f3ff7cf7ff20f2ffe8faffaafaff75feff2ff6fff0f2ff33f3ff38f3",
  "ff33ffff22a6ff766fffffffffeababfa222ffffffffa22a7f222a3f3fb33f3373ff6666ff22327f623a3f",
  "ffffff336eff6fe23fffffff3b3b7f3b22fffffffff086fff44f4fff22bffffffff0400ffffffff0084ff0",
  "4f0fff800ff333fff5744ffa8a9ff0980fffeaaff108ffffff4ff8a88ff3f17ff8f0fff22f2ff08fffff4f",
  "4fff223ff2223ff000fffffffff8184ff0880fffb22ff111fff6666ff0f80ff218fffaeaeff32affff4f0f",
  "f1311ff3115ff8f0fff22f3"]

/-- Packed bitset 1 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask1 : Nat := sunMask% [
  "f6ff4ff7fff6f6ff67f5ff75fcff44fffffffcffcff4ffc4f4ff44f5ff5ffcffccf4ff44f4ffc4feffeff5",
  "ffcfffff44f5ff55f5ff5ff5fffff7fffff22a2g20/80001fffffff8888df00081fffffff7777ff44655ff",
  "ffffff018ffeeeeff1108ff0f401f00201fffffff1800fffaafbg122/0a0ff54ff4fffaabf00221f8020ff",
  "ffffff88a8cf00280f0fa00f1f31ffcceccf002f0f4ff80faaeaaf1128ff2f622ff4644f57755f18f0ff22",
  "2f2f22a2ff544f4f2f2f3f11131ff0000fffffff80084f0ff80f0f800f1111ff66f66f00000f40180fffff",
  "ff1108ff0f400f00200f13115f1800ffffffffb8a8ffdcefcfbfaaff98aadf98a8cfffffff98a8cfffffff",
  "9fa8cf99b9ffdceccf98a8ffd8b8cfbfeaef99a8ff9ff8cfbaaaefdffddf98affffbbfff2f8fff5fcfff2f",
  "a2ff8a8aff8280ffffffffc6ccff02f8ff8f8fff57f5ff46e4ff0280ff4298ffafeaff1388ff0fc0ff02a1",
  "ff57d5ff9a88ff22affff2a3fff77f7fff677ff2233fff233ffffffff22b7fff2b3fffa33ffffffffeefff",
  "f66f7ff23bfffffffff32bffff633ffaabbffffffffa23fff22f3f64c4ffffffff6f667f44465fc4444fff",
  "ffffc44c4ff44c4f4fc54f7777ffcceccf44444f555d5feeeeef554cff4f444f4464ff57555f5c44ff777f",
  "7f2ff3ff5fcf4f3ff33f0f821f8f821fffffffff8a4f0f8a0f1f931f1f93ff4fe74f0f820f5ffb1fafeaaf",
  "1f8aff0fc20f0fa30f9f9bff1f82ff2faf2f2080ff544f5f2f22ffffffff88889fffffffaaaaffffffff0f",
  "801f1111ff44f4g14/aaeabf332affcfccdf00201f57555fff22ff333f3ff6e6ff544f5f6f6f7f66667ff6",
  "666fffffffc44c4f444c5f6fe66fffffff44644f44f44f445c4feeffef554cffefeeef44f44f57555f5c54",
  "ff666f6f22a2ff54cfff2fa2ff0082g14/8088ff0088ff0f80ff1191ff44efff0080ff4098ffffffff1188",
  "ff0fc0ff00a0ff1391ff1880ff6fefff2880ff5c4f4f6f667f4c46ff880f0fffffff8808ff0f081f0f800f",
  "1911ff4f644f19111f48180ffaeaaf3b2aff0f400f08200f1f1f5g13/20a1ff54ef4f3fb33f00f31f80a10",
  "fffffff88a9cff8a98f0faf0f11b1ff44e54f00f10fc8b99faaebff1fa9ff8fe98f00f10f13b15f18a1ff2",
  "2afff20c1ff544f4f2ff27f00425f80404fffffff8f494f00485f0fc04f1151ff666f6ffffffff0f94ffff",
  "ffff148ffffffff88e8cff3515f184fff227f6fffffff546f4f2f223f002f1f80200fffffff8028ff00280",
  "fffffff1f31ff44f44f00200fffffffeeeeef1128ff8fe88f00200f13315f1f2fff222f2f3191ff555fff3",
  "f33ff1113ff9111fffffffff77fff1119ff1f91ff1111ff5575ff1111ffffffffbbfbff1119ff1ff1g14/1",
  "911ff333ffffa98fff65f4fff323ff2121ff2100ffffffff3195ffa988fff900ff3f1fff674fff2100ff2f",
  "80ffffffff33affff500ff2300ff31f5ffa1ffff23f2fecccff54cf4f6fe67f44cfffc4f54fffffffc4cc4",
  "fcccfcf4fc44fffffff44e54f55d55f44dc4feefeef77eeff4ff4ff44e44f57d55f5cc4ff77ff7fffffffd",
  "fcfcf2f223f00021f80000fffffff80084f00080f0f8f0f111fff446fff22ff2f51191faaeaaf1108ff0f4",
  "00ff0200f57555f3a2fff222f2f3195ff554f4f2f263f01061f898c8g13/010c0f1f9f1f1f15ff45644f0f",
  "040f41fc0fffffff110cff4f445f23262f9b9ddf3b26ffafafaff4c4ffdccfcf6f667f44465fcccfcfffff",
  "ffc44cff444c4f6fe66ff5f5ff44644f44445f445c4fffffff554fff5f555f4464ff5755ff5c44ff666f6g",
  "121/2481ff766f7f2ff33f24031fa6233ffffffff4f95f240f1f2f811f3733ff66677f24011fec99ffaeeb",
  "bf3509ff2f411faca99f37115f3f01ff373f3f2081g14/00031f80010fffffffc44d4f444d4f2fa32f5555",
  "ff44654f111f1fffffffaaebaf1f09ff0f410f00210fffffff1911ff223f2fa8faff74ffff2ff3ff20f2ff",
  "a0f2ffffffffa0faff20faff2ff2ff31f3ff64f7ff20f2ffe8faffaafaff75feff2ff2fff0f2ff33f3ff38",
  "f3ff33ffff22a2ff766f7fffffffaaaabfa222ffffffffa22a7f222a3f3fb33f3333ff66667f22223f623a",
  "3fffffff332aff2f623fffffff33337f3a22fffffffff080fff44f4fff223ffffffff0000ffffffff0084f",
  "f00f0fff800ff333fff4644ff8889ff0180fffeaaff108ffffff0ff8a88ff3f15ff8f0fff22f2ff08fffff",
  "4f4fff223ff2223ff000fffffffff0084ff0080fffa22ff111fff6666ff0f00ff018fffaeaaff32affff4f",
  "0ff1311ff3115ff8f0fff22f3"]

/-- Packed bitset 2 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask2 : Nat := sunMask% [
  "g148/eg10/eeg47/cffffcdfffbfcg11/dfffag180/bg28/bbg10/eg17/ag18/afbfffffdfffeeg10/eeg1",
  "7/dg17/cg11/cffffecfffffcffffbdfffffdg16/eg17/efdfffffffffefeg23/dffeeg16/beg10/bg30/e",
  "fffffaeg11/dg10/eeg17/dg11/cfffffcffffefffffacfffffcg11/dfffffdg22/eg11/eg11/eg29/eg17",
  "/afffffeg23/bg131/dfcfffffbfffffffffceg10/eeeg23/dg15/efffffafffffceg24/bg27/dg101/cfd",
  "g15/eg40/efffffedg11/efffffeffffeg17/eg19/effffdg18/eg15/bfdfffffffffeeefffeg12/ecffff",
  "cdfffffdg34/eg23/eg16/bbg22/affeffbbg10/bg25/dffffefcfffbg11/edg10/eg16/bbffffffddffff",
  "ffffefffffbffffffefffffeffffaffffffbffffffdfffag132/efefffbfbg10/eg11/eg16/bg10/efeg16",
  "/eg16/bbg10/ebfbfffddg22/dg28/bddfffffdg15/bg13/dg17/dg18/effffeffffdfdfffffdg40/cffff",
  "fcg16/defffefdffffdg13/efffddffffdfcg52/ddfffffffffdcffffffefffeefffffdg148/ddffffcfeg",
  "15/cg29/ddfffffdfffffdfffffdg10/ecffffdffffffeg18/efffdfffffdg11/dfffffcg11/eg28/ecfff",
  "ffdg11/efffffdffffeffffffdg10/eg140/bfffdfffffeg41/cdfffeddg10/adffffedg10/dffffffdfff",
  "fbfffffdg19/dg15/eg25/dg14/befafffffffffcg22/bbfag28/eg11/eg35/eg11/eg11/eg28/eg30/eg2",
  "9/eg16/eeffffeg11/bg25/eg52/ddffefefffefeffffffeg156/"]

/-- Packed bitset 3 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask3 : Nat := sunMask% [
  "g213/ddg17/dfffbg180/bg28/bbg90/dg35/dg11/dg99/bg120/bffffffdg11/dfffffdg340/dg53/dg23",
  "3/dg34/bfdg34/dg83/bg22/bfffffbbg112/bg35/bg180/bg46/bbg11/bfffffddg22/dg28/bddfffffdg",
  "15/bg13/dg17/dg28/dg71/dg29/ddg89/dg148/ddg52/ddfffffdg28/dg360/dg118/dg23/bg227/bg254",
  "/"]

/-- Packed bitset 4 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask4 : Nat := sunMask% [
  "g148/eg59/cfffffdfffffcg11/dfffag180/bg29/bg28/ag18/eg11/eg30/dg17/eg11/cfffffdfffffcf",
  "fffbdfffffdg34/eg41/eg17/eg47/eg12/dg29/dg11/efffffeffffefffffacg17/dfffffdg76/eg17/eg",
  "29/bg149/cg53/efffffafffffdg53/dg101/eg17/eg59/eg53/dg34/bfdg11/eg17/cffffdffffffdg34/",
  "eg41/bg29/bg36/dg22/edg28/bg29/eg17/bffffffdfffeg132/eg18/eg28/bg12/eg16/eg16/bbg10/eb",
  "fffffddg22/dg28/bfdg21/bg13/dg17/dg28/dg48/efffffeg16/dffffffdffffdg17/dg72/eg10/eeg15",
  "4/dg23/eg65/dffffffeg22/dg17/dfffffcg41/cg17/eg17/dg10/eg150/eg59/edfffffdg10/dg107/dg",
  "22/bbg131/eg60/eg16/eeg16/bg84/efffefeg163/"]

/-- Packed bitset 5 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask5 : Nat := sunMask% [
  "g208/dffffddfffffdg11/dfffbg180/bg28/bg91/dg29/dfffffdfffffdffffbdg99/bg61/dg29/dg29/d",
  "g17/dg130/bg131/dg83/dg155/dg131/dg34/bfdg34/dg83/bg118/bg59/bg180/bg46/bbg17/ddg51/bd",
  "dfffffdg29/dg17/dg28/dg71/dffffffdffffdg18/dffffdg233/ddg52/ddfffffdg28/dg287/dg66/dg1",
  "6/dg17/dg89/dg23/bg227/bg78/dg175/"]

/-- Packed bitset 6 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask6 : Nat := sunMask% [
  "g236/ag180/bg29/bg10/eg17/eg18/afbfffffffffeeg65/eg52/eg41/eg17/eg10/bg30/efffffag54/e",
  "g10/efffffaffffffeg52/eg41/eg17/efffffeg157/eg15/eeg52/efffffbfffffeeg24/bg129/eg17/eg",
  "148/bg12/eeg22/eg41/eg40/bbg22/affefffbg10/bg48/eg52/bffffffefffffeg22/ag299/bg23/bg50",
  "/eg58/eg48/eg387/eg41/eg17/eg10/eg158/bg183/efafffffffffeg23/bfeg129/eg60/eg16/efffffe",
  "g11/bg25/eg58/eg12/eg156/"]

/-- Packed bitset 7 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask7 : Nat := sunMask% [
  "ffffcg23/cdfffffffdg11/dffcffffffffdffcdfdffdfffffcffffffffdffcfffffddfdffdffdffdffdg1",
  "2/abag21/bbafffffffffb9fffca99g14/ceg11/e9g11/bcffefdcffdbb8ffffffffda98fffabg125/bg15",
  "/eabffffbbg11/bfffcaffffffbfffffbffffeffffcg11/eeffffdfbg10/eg17/abfffffbbg14/dfbf9fff",
  "af8fffffffdfbfdfffffffcfacdfdfb9ffeeffffdffd9ffeb8afffffffdfecffefec8fdeb8ffdfbdffdef8",
  "g11/cffdfefcfffffffdeeeffffefcg11/dfffffffdfeccfdfffffdefcffdfecfffefcefffefefdfeeg11/",
  "effdfffffdfeg11/8fffdfeg17/ccffffffffdfffffcaf9ffcfafffdffdffceefffcfdcfffef8ffefeffff",
  "f88ffefcfffdaa9ffdfddffda88ffebfffffbbbg23/bfffffffffbbfffffbbbfffbbbg21/bbg11/bffffff",
  "bffbbbg10/bbfffbbg126/bffffffefffffffcfffbfff8bg12/dfcf9bffdf9b9fffdfffefefdfefcecffff",
  "fffffefafff8affffdf9fdfabffffffffdfcaffefbfag123/efffdfcfdfffffffffefffffefefffffffffd",
  "fdg11/efffffffdfffdfdfffffffdfffefffefdfcfffffffffdfffffdfffffdfdg10/aaaffffefffffffff",
  "caaag14/dbbfffcab9ffdfbdffdbf9ffceefffcfecg17/8ffefecffdbb9ffdbb9fffeaaffeffffffff8ffd",
  "fdfffffffffdfdeffff9f8fffffffdfdfffcfb99fcfb88fffffffcfffdfffdd9fff9fafffffafffbaffefd",
  "ccfdff8g28/efdffffffffefb9fffa9g10/bfdfffa99fffafbfffb9fffefddffffddfffbfbffeffffffabf",
  "fffeffffef9ffffbbfffeedfffefffffac9ffdfdfefffffffcacafffbd8ffffffffdfdfffdbf9ffcfffffd",
  "fddffeeeg23/d8fffffffffae8fffbd9ffdacfffeaffefffffffffefefffffffefefffffaaag13/effbaff",
  "fffffffbfffeefeffffeeafffffffeeefefffefffefeeafffbbffffbbffffafffeebfbffbbbffffdg16/b9",
  "bg14/dfdbffff9bffdbffffdg18/bffffdfdbg20/df9bfffffffffedcffffdfcffffffffedfdfffdecffff",
  "fffffdfdffeddcfffdccffffffffeffffffdccffffdg11/effffdfcffffcffffdfffffdg10/eceffdfcfcg",
  "17/cfffffffdfffdfcfcfcfdfceefffffffceefdfffdffffefeefefffefffeeffffffffdfeeffdfdg21/df",
  "dfcfffffffeb9adfffb8g15/abfefcfbf8ffbg18/99bfeaffafffbafffffd9ffabaffdfddfffabffffebfb",
  "fffdfffffefffffffffcfce9fffcedg13/cfef9fdfdfbfdfffffffefffffffbffffebfffffffdfcfffffce",
  "dfffeeffdfdfffffeeffefffbfffccffdfdfffffffffeecedg15/dfffdffddg14/eefdfcfccdffedfeffff",
  "fffdfcfffffdddfdeecffdfddffdeccfffeffeg123/8bffffeg10/e8b9fffabbg11/dffe8f9fff899ffffb",
  "g10/cd9ffe9g11/89fffffddffea9ffff9g16/bfbg14/dbbffffbbbbfffffffdg13/bfbfdfffffdffdffdf",
  "ffbg13/dfb9fffffdffdbb9fffffffffbf9fffbbg125/aeffffefffffffffeebaffffabg10/bfffefebbg1",
  "9/effeffffbbbfffffffffefffefeebfffffffffbbffffaafffffffffaffffffffeg14/bff8g14/effffff",
  "f98ffbfbfffffcdffffedffef8afffffag11/cffafffffbfffffaf8fffag123/"]

/-- Packed bitset 8 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask8 : Nat := sunMask% [
  "g148/eg59/cfffffdfffffcfffffffffefcfffag180/bg22/effffffbg10/eg17/abg25/dfffeg30/dg15/",
  "efeg11/cfffffdfffffcffffbdfffefcg18/eg15/efdg39/eg17/eg60/dg29/dg11/efffffeg11/cg11/df",
  "ffffdfffffdg124/bg133/eg15/cg41/cg11/efffff8fffffdg18/effffffbg131/dg15/eg148/bfdg11/e",
  "g17/cffffecfffffdfffbbg43/dg41/9g11/efffbg41/efdg11/dfffedg28/bdg28/efffffeffffefdffff",
  "bffffffdfffeg132/efeg15/eeg40/eeeffffffffeefefffeg17/bg10/ebfbg27/dg28/bg23/bg50/effff",
  "fffffdfdfffdedg40/ecg16/effffdffffffeffffdg17/dg70/efeffffffefffeeg59/dg76/ddg16/dffff",
  "feg11/dfdfffeeg58/cfffffdffffffeffffdfffffeeg10/dg17/dg47/cfdg15/cg10/effffffdffffeeff",
  "ffeg126/dg23/eg43/bffeg12/cdfffffdg10/dg85/bg22/dg17/dfffbbg131/eg60/eg16/efffffeg11/b",
  "fffffag19/eg58/efffefeffffffag26/efefffag123/"]

/-- Packed bitset 9 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask9 : Nat := sunMask% [
  "ffffcg23/cg20/dffcg14/dffdfffffeffffffffdffcg11/dffdffdg56/dffdg41/dg11/dg142/bg15/efb",
  "g21/eeffffffbg28/effffffbg10/eg17/effffffbg15/dfffffffefdfffffffdfbfffffffffdfbfdfdffd",
  "g26/dfeefffffdfffffcffdfbffffffeg14/dfefefffffffdfefffffefcg11/dg13/dg25/efefffeg23/eg",
  "15/dg20/cffffffffdfffffdg11/dffdg11/cfffffeg11/cfffffffffefdffdffdg15/bbg34/bbfffffbff",
  "fffbfbg21/bg23/bg11/bg139/efffffffdfffbfffeg13/dfdf9fffdf9f9fffdg12/eg10/efafff8effffd",
  "fffffag12/eg130/efffdfffdg15/efeg11/dg80/eaeffffeg27/dfffffcefdffdfbdffdffdffffffffefe",
  "cg17/cffffecffffbdffffbfffffaeg14/dg21/cfffffffdfdfffcfbd9fdfbf8g15/dd9fffbfefffffafff",
  "beffffdcfffffcg28/efdg11/bfffedg10/bfdfffffffffafbfffbdg11/ddfffbg11/afffffeffffffdg21",
  "/acg16/aeeg14/dfdfffdffdffdfffffdfdg29/dcfffffffffeecffffdffffbcffffeg125/bbg39/dfdfff",
  "ffffffdbg28/dg25/9g10/efeffffffdffffffffedfdffffedfffffffffdfdffedfdfffdedg15/dedg16/e",
  "ffffdffffffeffffdg16/eceffdg21/eg13/cfcfefdfdeeg15/dffffffeefffffefffeeg11/effdfdg34/b",
  "ffdffffdg20/dfff9g26/bg13/dffffffffdffdfffbg12/dg15/dfdf9g19/dfffffdfdg19/bg13/dffffff",
  "fdg30/cffdg11/effedg19/dffddg19/cffedfffffefffffffdffffffffdfffffeffdffdfffffeffffffeg",
  "123/dg19/bg17/dfffff9fffdf9g17/9g15/ddfffffdfffffdg21/bg16/dbbg33/dg11/dfffbg13/dfbdff",
  "fffdffffbdfffffffffbg132/aeffffeg11/beg20/efefbg27/bg11/efffffeeg10/bfffffaefffffffffa",
  "g26/cg22/dg18/dfffffefffffag14/eg11/bfffffeg123/"]

/-- Packed bitset 10 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask10 : Nat := sunMask% [
  "g122/ebeg22/beg14/de9g16/eg25/dg11/dg10/9cffffbg125/bg15/eg23/cag22/cg12/eg42/bg15/dff",
  "fffffag21/cffcffdfbdffeg14/effffffffdffdffffecfffffcffdfbffffffcg11/cffdfefffffffffdfe",
  "fffffeg34/efcffdfeffffffeffffefffdg14/effdfffffffeg15/dg20/cg14/cfffffefffffdffdffefff",
  "ffcffffffffeg11/dg11/dffdffdg16/bg41/bg65/bfffffbg149/ag17/dg17/efffffcg11/eg11/dg18/e",
  "ffffbg125/efffdfcg11/efffffeg83/dg46/bffffdfbffffffdffdffdfffeeg24/dffffecfffffdffdbbd",
  "ffffbg15/dg19/bg15/cfffffcffcffffffffeg32/cfffffcg28/eg17/adg16/bg11/bdg34/effffffdg11",
  "/dg10/cdffffdg18/cg14/dfffffdfffffdfdffffeeg36/cffffdfffffcg17/eg11/efffffaeg35/effffe",
  "g10/eeg23/bfffffeffffefffffbbg22/bbg15/dfdg39/dg25/9g10/edcffffdg10/edffffffeg15/edfff",
  "fffcfffffffffeg30/dffffffcffffdfffffdg10/eeeffdfdg33/cfdfffdffeffffffffefeg10/efeg23/e",
  "g38/effefffffcg15/effffcg30/eg13/dfffffeffdfddfffffffffeffffffdfffffefffffffffcfceffff",
  "eeg14/cg41/dfffffffcffffffeffdfdfffffeeg11/eg17/eg44/eg32/eg11/eg130/cg16/ecfffffbg16/",
  "efffffffdg16/dffffeg13/dg16/dg16/bg16/dffffffbbg36/dffdg17/dffffffffdfffffdfffffffffbf",
  "ffffbbg125/afffffeg12/eg20/eg23/eg25/eg11/bfffffaefffffffffag23/bg17/efffffffdg11/dfff",
  "ffffffeg35/bfffffag123/"]

/-- Packed bitset 11 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask11 : Nat := sunMask% [
  "g28/eg47/eg11/eg35/bg23/eg59/efffffefffffag11/ag130/bg17/bg35/bg22/effffffbg28/abfffff",
  "bbg18/bfffeg11/bg18/bg16/bag11/eg10/baffffbffffffag16/efeg15/eg53/efffffeg35/bfffffeg1",
  "7/eeg41/efffffag10/eaffffefffffabg10/eafffffffffbbbg34/bg48/bfffffffffbbbg16/bg133/eg1",
  "1/bfffeg41/eeg10/efafffbg11/abg16/bfbg147/eg94/bbg16/bbg17/bg16/bg12/eeg17/effffeefffb",
  "bffffbbfffffeg91/afffbfffffffeg33/eg12/bbfffeg11/bg17/bbg16/bg11/efffffeffffffbffffbbf",
  "fffeg36/eg59/eg10/eeg28/efeg15/eeg40/eeeffffffffeefefffeg17/bg10/ebffffbbg52/bg91/eg41",
  "/eg17/eg11/eg95/effffffefffeeg51/bbbg52/bbfffbffbffffbfffffffffbbg227/eg12/eg10/eefffe",
  "ffeg124/bg18/bg34/bg29/bg11/bg21/bg17/bbg76/bbbg11/bfffbg126/bfffffeg11/bbffffeg11/bg4",
  "7/efffffeeg10/bbffffeg10/bffffffffeg46/bg11/efffffeffffffag11/effbfffffbfffffffafffag1",
  "23/"]

/-- Packed bitset 12 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask12 : Nat := sunMask% [
  "g123/eeg23/efffffffffbefffff9fdg15/eg24/cffffdddffffcdfffffffffacffffeg137/bg27/bfff9f",
  "ffffffbfbfffffffcfbfffag13/bfffffbfffbfffffcffffffffbg22/afafbfdfffdffbff9fffffffabeff",
  "fbfffbfcffcffbf9dfffffeeg10/eefffffff9ffcff9fdd9f8ffcffff9dfffbfeg11/cffffefcfbffeg12/",
  "dfffffffffefefffffffdffcg11/ccf9feefffffeefffeeff9fffff9ffdfffffeg10/efffffffffefeg11/",
  "bg12/cg10/efffbfffffcffffffffdffffefff8ffefffffeffffeefffffcff9fffffaffffffffdffffag53",
  "/bg55/bg147/dfcg27/efeg21/efcfffcfcfffffffffeeg10/dfdfffffcfff9ffffffeg20/bfeg23/eg15/",
  "bfbg23/eg15/bg25/efffffcfdg37/eg35/dg11/efffcg15/eg15/bfeeffdfdg15/bbffffbf9ffffffdffb",
  "bfdffffefffbffeg14/dffcff9fdfffdffdfffb9dg10/efffefecg10/eeffdfffffffff9fffffffefefffb",
  "fff9fcffcffbfbfffffeeff9fff9ffffeg11/effdffddf9ffd9fffbg18/dffffefdfbfbfbfdffffffffdff",
  "ffffffafefffffff9fcfffffffbdfffffddg19/9ffdffbfffbf8ffdbfffbffffffdffffeg131/efefbfbfb",
  "ffffffffbfeffffffffafffffbfffbfffffffbfbffffffeeffffeeg32/bbg11/effffffdffffffffbfffff",
  "dffffffbg16/bfdg18/dg15/bffffbffdffdffdg17/dg16/dffffffeffffdfdffffedg15/dfdffffcg17/e",
  "cffffeeg10/effffddfffffccfffdg13/efefecffffdfffeffeg20/efefffffffdfcffdg10/efcg10/eeff",
  "ffeeffffeffdffdffdffddfffffffffedg23/eg11/cdfffffffffefefffdfdfcg32/eefdffcffdfdddffff",
  "eefffddg10/efffffdfffffffefffffffffdg23/dfffdg19/dg15/dfffffdfdfffeffeefffdfffffeeffff",
  "efefffceffffcg11/dfdfffffdfffffffefefffffffffeffeg10/eedfefcedg23/dfeffeffffdfffffeeg1",
  "48/dfdfffffbg39/dfbg16/dg16/9g15/efdg15/dffffffbffbfffffffefefefffffffeg17/dfffbg13/bf",
  "ffffffdfff8fffaffffffffbbfffffffefeffeg23/effffffffafffffbfffffeffeffbg20/eg11/effbfff",
  "fffffeg20/efeeg32/afffffbfbg18/effaffeg14/bffeffffffbfffffffffbfffffaeg11/effffffeffff",
  "fbffffffffbfebffffffffbffefffffbffffcg11/dfffffebffffefffffeaffffcg11/ceffffdfffbfeg12",
  "7/"]

/-- Packed bitset 13 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask13 : Nat := sunMask% [
  "g213/ddfffffdg11/dg305/dg29/dfffffdfffffdffffbdg161/dg29/dg29/dg17/dffffbg257/dg83/dg3",
  "24/dg65/dg52/bg36/dfffffdg76/bg47/bg191/bg46/bbg18/dg59/dg23/dfffffdg17/dg28/dg71/ddff",
  "fffdffffdg18/dffffdg251/dg71/dg11/dg23/dg11/dg47/dg35/dg155/dg47/dg18/dg16/9g17/dg89/d",
  "g251/bfffffbg72/dg175/"]

/-- Packed bitset 14 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask14 : Nat := sunMask% [
  "g124/eg23/eg16/9g47/ddfffffdg10/bcg266/dg29/cffcffbf9dfffffeg11/eg11/dffffddfffffcffff",
  "bdfffffeg11/cffffeg54/cffdfeffffffeffffefffdg14/eg10/efffffffffeg26/dg20/effffffffdfff",
  "fffffcg20/dg17/dg58/bg257/efffffcg11/eg11/dg18/eg136/cg75/dg72/bffffffbffffffdfffffdff",
  "ffeg40/bbdg10/efffffecg47/cg10/eg12/eg17/dfffffdg28/eg27/bg11/efffffffbg27/9g163/eg16/",
  "bfeg14/bg11/bfbffffffeg39/bbg11/effffffdg21/bg18/dg18/dg23/dfffffdg17/dg28/dffffffeg23",
  "/cg41/dfffffcg20/efeeffffdg39/dg13/eg12/eg34/eg36/cg20/cg43/ddfffffefffffdg10/eg23/dg2",
  "3/dfffdg19/dg15/dfffffffdffffffeg10/eeffffeffffffeg59/effeg32/eg11/eg148/dg47/dg18/dg1",
  "6/bg135/effeg23/eg23/effbg20/eg23/eg20/efeg33/bg26/effag17/bg19/bfffffaeg33/bg25/dg11/",
  "dg11/eg29/dfffbfeg127/"]

/-- Packed bitset 15 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask15 : Nat := sunMask% [
  "g165/9g54/dg10/bdg237/bg28/dffffffbg16/bfffffdffdffbf9dg29/dg11/dffff9dg17/dg59/dff9g1",
  "7/9g62/dg29/dg29/dg17/dg58/bg203/dg59/dg35/9g299/bffffffdg71/dg47/dg47/dg104/9g180/bg1",
  "6/bg11/bfbg46/bbg40/bg18/dg18/dg23/dg23/dg59/dg47/dffffdg18/dffffdg39/dffdg59/dg35/dg2",
  "0/dg55/ddg34/dg23/dfffdg35/dg19/dg323/dg35/9g177/bg11/bg107/bfbg21/bg17/bg19/bfffffbg6",
  "0/dg11/dg41/dg133/"]

/-- Packed bitset 16 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask16 : Nat := sunMask% [
  "g124/eg23/eg59/cffffddfffffcg11/cg184/bg77/efffffffdg28/cfffffdg17/eg11/cfffffdfffffcf",
  "fffbdfffffeg16/eg19/dg35/dfffeg78/dg29/dg11/efffffeg11/cg17/dg264/eg53/dfffeg11/eg11/d",
  "g18/eg22/eg107/efffffcfdg124/effffdg30/dfffffdg11/eg17/cffffdg30/cg10/eeg12/dg22/cg41/",
  "dfffffdg23/dffffefdg16/dg28/bffffffddg39/bffffffdg136/efeg16/eg28/bg12/eg33/bbg18/dg59",
  "/dg23/dfffffdg17/dg28/dfdg28/cg17/efffffeg11/effffddfffffdffffdg13/efffeeffffdg55/dg10",
  "/effffffeffffeg59/dg59/dffffdg11/ddg16/dg17/dg71/dffffffeffffdfffffeeg10/cfffffdg11/dg",
  "47/cg35/dg155/dfdg45/dg18/dg16/dg124/bg13/eg23/eg23/eg23/eg11/eg11/eg22/eg66/eg17/eg16",
  "/bfffffaeg18/eg40/dg11/dfffffefffffeffffffag26/bfeg127/"]

/-- Packed bitset 17 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask17 : Nat := sunMask% [
  "g11/eg16/eg42/effffeg11/efffffeeg26/bfbg23/eg47/eg11/efffffafffafeg11/afffag126/bg16/b",
  "bg35/bg22/eefffffaefffffffffeg11/efffffabfffffbbg18/bfffeeg10/bg18/bg17/eg11/eg11/eg11",
  "/afffffffffbbfffffffeffffffffbbffffeeg11/bg16/bbg11/eg11/efefffag10/bg24/bfffffeg10/bf",
  "bg47/efffffeffffefffffeaffffebfffag11/eeafffffffffbbbg22/eg11/bg29/eg17/abffffebfffag1",
  "8/bg133/efffffffffbfbfffeg42/eg10/efffffaeffffeeag23/bg147/eeg42/effffeg23/eg18/effbbg",
  "16/bbg17/bg16/bg12/eefffffeg11/effffeefffffffffbbg16/bffffffeg16/eg29/bbg22/aefafffbff",
  "fffffaffbg23/bfbffffefeffffffffbfbbffeeg11/bg17/bbg12/effffffffbffffffabffffebaffaffff",
  "ffbbfffefbfffag245/bbbg15/bbg34/bg23/bfffffffbfffffbg17/bg18/eg14/efeg41/eeffffeg21/ef",
  "eg18/eg76/effffffefffeeg51/bbbg57/bffbffffbffffffbffbg210/eg17/eg10/eg11/eeffffeg127/b",
  "g18/bg34/bg29/bfffffbg17/bfffffffffbg17/bbfbg56/befafffffffffefeffbg13/bfffbbg125/bfff",
  "ffeg11/bbbffeeg11/bg18/bg11/eg16/efffffeabfffffffffbbffffeg10/bbfffffffeg14/eeg29/bg11",
  "/eefffffeffffffafffefffffffeffafffffbfffffefbfffabg122/"]

/-- Packed bitset 18 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask18 : Nat := sunMask% [
  "g214/ag21/ag143/bbg35/bg29/bg10/eg48/eeg10/bg18/bg88/eg59/eg10/bg30/eg60/eg10/efffffef",
  "fffffbg52/eg41/eg17/afffffeffffag18/bg133/efffffffffbfffffeg53/efffffafffffeeag23/bg14",
  "7/eg112/bbg17/bg16/bg12/eeg22/eg35/eg46/bbg22/aefefffbfffffffaffbg30/efeg10/bffffeg11/",
  "bg17/bbg21/bffffffefffffebg10/bg10/ag263/bg35/bg23/bg13/bg36/eg58/eg48/eg83/eg345/eg17",
  "/eg10/eg17/eg181/bg35/bg45/bg59/bffag11/eg20/bg132/eg11/bg17/bg30/eg16/efffffefbffffff",
  "fffbg25/eg15/eg42/eg12/efffefffffffeg20/eg123/"]

/-- Packed bitset 19 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask19 : Nat := sunMask% [
  "g11/eg16/eg47/eg47/bg89/eg17/ag130/bg53/bg22/effffffbg28/bbg29/eg11/bg18/bg17/eg35/ag1",
  "8/eg15/eg53/efffffeg35/bfffffeg60/efffffeg10/efffffeffffbg12/eag10/bg35/bg58/bg18/bg13",
  "3/eg15/eg53/efffffbg31/bg147/eg95/bg35/bg16/bg12/eeg22/eefffffffffbbg97/afffbfffffffeg",
  "33/efeg15/eg11/bg17/bbg12/eg15/efffffefefffffffffbbg256/bbg51/bg23/bg31/bg35/eg41/eg12",
  "5/effffffefffeg112/bffbg14/bg228/eg23/effffeg181/bg173/bfffbg126/bfffffeg17/eg11/bg18/",
  "bg11/eg16/efffffeeg10/bbffffeg19/eg58/efffffeffffffag11/effffffffbfffffffbfffag123/"]

/-- Packed bitset 20 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask20 : Nat := sunMask% [
  "g148/eg65/afffffeg11/efffag143/bbg35/bg29/bg10/eg17/bg26/bfffeg30/bg17/eg23/eg11/eg18/",
  "eg15/eg41/eg17/eg41/eg60/efffffeffffefffffeffffffbg16/eeg101/bg22/bg133/eg11/bfffeg53/",
  "efffffafffffeeag23/bg147/eg112/bbg34/bg13/eg22/eg109/efffbfffffffeg33/eg12/bbfffeg29/b",
  "bg28/efffffebbffeffffffbbfffefffffeg263/bg35/bg23/bg13/bg36/eg16/eg41/efffffeg21/efeg9",
  "5/effffffefffeg341/eg17/eg10/eg11/eeffffeg146/bg34/bg35/bg45/bbfbg56/bffbg32/bbg131/eg",
  "11/bg48/eg16/efffffefbfffffffffbfffffeg19/eg58/efffffeffffffag11/eg14/efffffag123/"]

/-- Packed bitset 21 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask21 : Nat := sunMask% [
  "g214/ag225/effffffag59/eg11/bg18/bg87/eeg59/ag41/eg60/eg16/effffffbfffbg48/eg41/eg17/e",
  "g10/bg18/bg149/eg53/efffffbfffffffbg23/bg147/eg91/eg39/bg29/eeg22/eg10/bbg143/eg17/eg2",
  "9/bbg28/efffffebefffffffffbg334/bg13/bg51/eg43/eg132/eg574/bg35/bg105/bg35/bg132/eg29/",
  "bg47/efffffebbfffffffffbbg39/eeg29/bg11/eg13/eg11/effffffffbg11/abg122/"]

/-- Packed bitset 22 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask22 : Nat := sunMask% [
  "403af9c06219f3f259502239c12219ffffffe222ffffffffc8bb9bc8be9f412219ccabd9ffa21941a21df5",
  "f65dffffff62ff5ff1f25bf8bad9faaabbg120/802818917f19f2fa58b3fbbbaf6898ffffffcff8ffa1291",
  "a88b898c0289fa0e818842838fffffff1a818f3f81980f898bbffdff1f818f8b8bcf22a3f40281840601ff",
  "2f85866f67ec12018ffffff4024f9702df84f311c48ff9f4f2018d53119ff6f3841a81cf12039fffffff2f",
  "f5ff1f018f8b898f2223f00ff18096f5ffbff99006f3f816f18ffffff406ff92fff3a99ff99406f9f806ff",
  "8846f18ffffff41ef38f16f19006f1af2ff5ff1fff8f8ff98f27f3afffffffcecdcf6ffdcf4f47ff5e45cf",
  "ffffffce5fdf4e55cf4f45cf4e4dff4e45cffffffffe45dffe4dcf7e67ffffffff6ffffffffdcfcfcdcfff",
  "fff0968f801f21cf3f018ffffffcd645dffffff6120ff21213801b0190120bf2f223a8f2018ff201947f45",
  "ff1211915601f23ff5ff1f118fbbabaf3223a222bfa117199f6f55f446f7ce5655cffffff4221f920211cf",
  "0311800619fffffff942119ff2118f5e55cf1f11900619822fffffff99cf8f998f22bba99bb99fffffff3f",
  "b3b113f39953119ffffff513ff9ffffff11391b1f3f9f33333b953119ffb999fffffff13119117139bbff5",
  "ff1f11ffffffff33b3b402c1af0641af3f41c002f38812c1cfffffff025f9a8fd9800b41800249ff4745ca",
  "4aff8g14/351920641822ff5ff1ff18f8bd98ffa63ac8b899d8fcd9ffffddc8afbfeba899ffffffc8a8f9e",
  "8a9ddc9ba9ffea8ffc8a899cca8f9ffa89de9a999fdecddc8e89beaffdffbf899fff899faaabb012a3c117",
  "33df3fa3c23623ec52a3cffffff4122fdffffff0f323c0122bf01223cffffffffa23c41a23cff223d11ff3",
  "c23ff7ff1f23cfdg10/00783f32623ff2f03f10603f8961bfffffff6662ffa8e9bfcff8bf4464ff88e8bf9",
  "6603fff6f3f49f03ff1e07f88e9bf26ff7ff1f03ff8fcbff26a3f036c3801643ff3f038476f7ca7223afff",
  "ffff120fb21213f217038f9a8ff0120f88520b8ff22fa41e438f1203925607823ff7ff9f8f8fffffff3223",
  "af32a3ef97ff8f3f818f33a7af56c5cfffffff1f8f9fffffff33a58f12c9ff56c5cf52f18ff2818f5aa18f",
  "5281ff16a18ffff5ff1f818g13/12818f97119f3f018f1307af12018fffffff120f9f131f9f13058f322bf",
  "f12818ffffffff2018f1a01cff2019fffffff3ff5ffff119f9b89cf32f7ag120/51391d51711bf7f55df13",
  "13fddfdddffffff5575ff71f19f51311df1b19ff13119d53119ff311b51b159ff333bffffff73ffdff1f51",
  "9f9b999f3337bf02838f06038f3f179f02f78f1b038fffffff220f9f02138fcf47cf464fff4647cfd3179f",
  "ffffff5a078f1203bf064b8f2ff7ff1f03afbbabaffffff8caad888e899fefcfeffffffada89affffffcfa",
  "ff9a8f99aa8bf98c8af9f88a8988ca89fffaabac9a898f9ac9999f99daaffdff9f8daf8b99affffffa8af9",
  "g11/1f202f3ff12f1fffffff66ffff302f1f203f1f202f9f202f1fac2f1fff2f1f61af1ff12f9f306f1f22",
  "fffff1ff1ff8bffff2ff3fdf7f7d99ff9bfbff99113f39b9bf99ffffff513ff9f17f1ff57f5g13/bf3f19f",
  "fbf1f51bf99f5ff5d537f19f3ff5ffffffff9bf99f33f3b10fa1810f298fff298903238f7323ag12/30331",
  "a1032feffffff103298943ff8fffffff9ba98f1b31b107218bafffff1f218fcba9cf2323a2a6bba406198f",
  "6f1d81171bfc1619cffffff62e3fb206198ffffff00619f0061f8ffffffff61986be3baf169992f67ba22f",
  "ffff1f1d8fcffdef263fa13391b57755ff7f55d137139933119ffffff5331f93f3319b333fb13319f13315",
  "99731f9ff311953b119f7351b37f1f9bbff5ff3f91ffbb9d9ff777f2b2b3a2363baf3f33a33233ab32b3af",
  "fffff63f7fbffffff23337f2b23bf2f233ba723faffa37a67af3bfb273b67677eabfffff3ff3bfbbfbaf32",
  "33ag120/44fc5c0f601cf2f01c82203ca1201cffffff51f9fdf2215c20301d0030ff6f667e8fa01cff203f",
  "41e11cffffff00601c2aff5ffff01cfcfcdcf222fe002cf889ee9ff2f4f80024b88f2418ffffff402ff922",
  "273a44745f40249f1135198f2418ffa41841acfaf3363b00e418aaffdff1fc18fcbc98ffa63a9f3999ffff",
  "fffff018ffffffaf2f3eg12/aff118cf7ffc9f3f9f8ff4188f205fff6f5ecfa01cff201b9f6418afff5fff",
  "f018ffbbbaff22fa"]

/-- Packed bitset 23 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask23 : Nat := sunMask% [
  "402af9406219f2f219402239c12219ffffff6222ffffffffc8ba99c8aa9f402219ccaa99ff221941a219f5",
  "f65dffffff62ff5ff1f219f8ba99faaabbg120/802818917f19f2f818b3fb3b8f2818ffffffcff8ffa0291",
  "888b89880289f802818842818fffffff1a818f1f81980f818b3ff5ff1f818f8b898f22a3f40281840601ff",
  "2f01866f67ec12018ffffff4020f96021f84f301840ff9f4f2018d53119ff2f1841a018f12019fffffff2f",
  "f5ff1f018f8b898f2223f00ff18006f1ffbff99006f3f816f18ffffff406ff92fff3a99ff99006f9f006ff",
  "8846f18ffffff41ef18f16f19006f18f2ff5ff1fff8f8ff98f26f3afffffffcecdcf6ff5cf4e47ff5e45cf",
  "ffffff4e4fdf4e55cf4f45cf4e4dff4e45cffffffffe45cffe45cf7e67ffffffff6fffffdffdcfcfcdcfff",
  "fff0128f801f018f3f018ffffffc5645cffffff4120ff21211801301801209f2f223a8f2018ff201845e45",
  "ff1201901601f23ff5ff1f018fbbabaf3223a222bfa117119f6f55f446f7cc5655cffffff4021f9202118f",
  "0311800219fffffff842118ff2118f5e55cf1f11900611822fffffff998f8b998f2233a99b999fffffff3f",
  "33b113f39913119ffffff513ff9ffffff1131191f3f9f33333b953119ffb999fffffff1311911711933ff5",
  "ff1f11ffffffff3333b002c18f06418f2f418002f38812418fffffff024f9a8fd9800341800249ff4645c8",
  "42ff8g14/351900641822ff5ff1ff18f8bc98ff263ac8a899c8e899feffddc8afbfc9a899ffffffc8a8f9e",
  "8a999c8b89ff8a8ffc8a899cca8f9ffa899c9a899fdecddc8e899eaffdff9f899ffb899faaabb012a3c117",
  "33df3f23c23223e81223cffffff4122fdffffff0f323c0122bf01223cffffffff223c41a23cff223d01ff3",
  "c23ff7ff1f23cfdfeffffffff00683f22623ff2f03f00603f81603fffffff6262ffa8e9bf8ff8bf4464ff8",
  "8e8bf84603fff6f3f41e03ff1603f88e8bf22ff7ff1f03ff8f8bff2623f01283801603ff3f038456f7ca32",
  "23afffffff120f921213f013038f9a8bf0120f8852038ff22fa41a038f1203901603823ff7ff9f8f8fffff",
  "ff3223af32a3af16ff8f3f818f32a3af56c5cfffffff1f8f9fffffff13818f1289ff56c5cf52f18ff2818f",
  "1a818f1281ff16818ffff5ff1f818g13/12818f17119f3f018f12038f12018fffffff120f9f131f9f13018",
  "f322bff12018ffffffff2018f1a018ff2019fffffff3ff5ffff119f9b898f32f3ag120/513919517119f7f",
  "55df1313fddfdddffffff5575fd71f11f513119f1319ff13119d53119ff311951b119ff333bffffff73ff5",
  "ff1f119f9b999f3333bf02838f06038f3f139f02f38f12038fffffff020f9f02138f4747cf464fff4647cf",
  "53139fffffff1a038f12039f06038f2ff7ff1f038fababaffffff88a89888e898fefcfcffffff89a898fff",
  "fffcfaff9a8f99888bf9888af9f88a8988ca89fffaabac9a898f9a89999f999aaffdff9f898f8b898fffff",
  "fa8af9g11/1f202f3ff12f1fffffff66ffff202f1f203f1f202f9f202f1fa42f1fff2f1f61af1ff12f1f20",
  "6f1f22fffff1ff1ff8bffff2ff3f5f7f5d99ff99fbff99113f3999bf99ffffff513ff9f13f1ff57f5g13/9",
  "f3f19ff3f1f51bf19f57f5d117f19f3ff5ffffffff9bf99f33f3b10fa18107218fff218103238b3323ag12",
  "/3033181032f8ffffff103218943ff8ffffffd9ba98f13319107218baffdff1f218f8ba98f2323a226bba0",
  "06198f2f1981171bf816198ffffff6263fb206198ffffff00619f0061f8ffffffff619863e3baf161992f6",
  "3ba22fffff1f198fcffdcf263fa13391957755df7f55d133139933119ffffff5331f93f31193333fb13319",
  "f1331199731f9ff311953b119f331191371f933ff5ff3f11ffbb999f7777f232b3a23633af3f33a23233aa",
  "3233affffff63f3fbffffff23333f2323bf2f233aa723faff233a63af3af3233b67677eabfffff3ff3afbb",
  "fbaf3233ag120/44fc5c0f601cf2f01c00203c81201cffffff51f1fdf0211c00301c0020ff6f667e8f201c",
  "ff201f41a01cffffff00601c22ff5ffff01cfcfcdcf222fe002cf888ec9ff2f4f80024388f2418ffffff40",
  "2ff922273a44745f00249f1135198f2418ff241841a4f8f3263b006418aaffdff1f418f8bc98ff263a9f39",
  "19fffffffff018ffffffaf2f3ag12/aff118cf7ffc9f3f9f8ff0188f201fff6f5ccfa018ff20198f6018af",
  "ff5ffff018ffbabaff22fa"]

/-- Packed bitset 24 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask24 : Nat := sunMask% [
  "g246/df7ffdg12/effedg13/ef6d5effffffcf6cdfffee5dffff7eg11/dfffc5dcffddfffffdfffff7ffff",
  "cfcff6efffff8dfffe4ffffffffeffeffcfffdg13/7f6fff4f71df6fff9f4f229fdff19fffffbf5fb9ffff",
  "20g12/dffff99fffffffff22bfffff1c4g11/8fffbf8ffffcffffff5g11/9ffff94fff9fafffff8fff19ff",
  "ffff5ffffdffff79dfffdfffff5g11/b8g14/ecfcfffffffffefffff67cfffffffff5fdfffd5dfffffffff",
  "4ffffe65g10/67ffffdfdffe67g17/dffffcfcffffffff69ff4ff7g14/cff75g13/2ff13f0fffff0f21bf2",
  "f633f8ff11fffff3g11/1f5ff5ff6fff5ffff33fffffffff7f7fff7bffff77ffffffffdg17/7f73fb7ff11",
  "ffff11b5ff1ffffffffdff11bfff3fffffdfffff51b5fffdg16/9bbff7bbbfffbbdg12/9fbfb9g12/df3ff",
  "9ffffff1f791b9fbf9fbfbbbf9ff9b9g14/737b5ff57fffff5g15/3b3bfffcfefff7feffffff8ffff8fffe",
  "g11/5f9affdfc4ff4f84ff4fffff6fdag20/5f96ff4ff6g14/dfbfff6fbffba9ddffffdffffffcfafbfeff",
  "bfbffffffffb9f9efedddcfff9fffa8g11/afffffabfffbbf9ffeeffcffcdfffffdffff99fffffffffbbbb",
  "ff2affdffffdffffffeffbffcffafcffffff5f3bfdffffff5f7ffdcfaag17/afeffbffdff6effffffff6g2",
  "5/7b3fff66g14/dg11/7f73ffbfefbfdffbbfdf7fff9feaff9ff23fffffff7ffbffffe37fffffff7fff7ff",
  "fffbffffebffffe3ffffffc4ff5g14/eff37afffffffff5ff6ff1ff6ff3bfffffff4ffbfddff1b9fff3fed",
  "ffff9fff33bfff5ff6fff7g16/3fbfffabefffffcfffffffffafafffedcfffffffff9f9fffffffffafbfff",
  "c9ffffe5dffff18fffa3efffbfffff81fffff7fffff5ffffd9g22/5g10/bafffffag11/1ffff7fffff70ff",
  "ff22ffff2abg15/b9ffff219g11/dffff5bfffb8ffff2g125/bbfddf75g14/dffffdffffff5f75fffff9ff",
  "5f75fdffbg18/3g10/7g24/bffff7fffffecfdff64fdffffffffeffdfff67g10/5fdff657dfff47dff64g1",
  "1/57dg14/667ffff4ffffff7ffffd7ffffeg10/eefccfecfdg17/effffffdffffdeffdfefffffddfefffff",
  "ffffcffcfffffffedffdfdffecfdffffffeffffffffdfffffffeg24/afbfbfffff9fffffff7fffffff7fbf",
  "2f7f9f2f3f9g17/bf7fbfffffffbf7fffdf6g13/bfffffffbfff7f7dg14/bfb9bfffbdffffff7f3ffbffff",
  "7fff7f7g13/bfff3bffff3f5ffffdffff7d5fff7fffff7g11/b9ff3f3bfffa1eg15/abag18/3ff71ag12/b",
  "ff2ffbffffafffffffffbfffff31b7ff7g11/b5ffffefefff63bff7bbeff6ffcffffffbffbbfcff7dcffff",
  "fffffbffaf619cffffffffeddg16/7fefffbffffe99dffffffeffffffff9dffffffefff3ffff7d9fff77ff",
  "ffffff9fffb99ff739ffffff5f75fdbf7759ffffff1f759f3f775d9ff5f9g14/751b7ff7ffffff5ffffdg1",
  "6/7fff7f77ffffffffbfbbffbffbbbffffff7ff7fbffffff3ff3fffff3ff3fb3bfbff3fbfffbg10/bfbf7f",
  "f7g12/bfffbfbbff33bg124/c5c4f6fffffffff8febbcg21/77e2f701d0ff0ff6f667f8ff0fffff23g13/6",
  "ff45g10/11ffffcfcffffffff2ffcffeg11/aff8fffff8g11/9g10/5fff6fffffff5fffff59ffff7effbff",
  "bff3f7bffff5fffffdfffffffffbffaffaf7bg24/effffeg12/effddcdffffddfffdffffeddcffcdffffff",
  "fdffdfdffeeffdffcdfffffdffffddffffffeffeeff"]

/-- Packed bitset 25 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask25 : Nat := sunMask% [
  "g363/9g20/cfffdg13/7f6fff5f79dfefff9f4f67dffff1bfffffbfffb9fffff9g28/efffffff1f7g11/9f",
  "ffbf8g11/5g16/94fff9fefffff9fff99ffffffdffffdffff79dfffdfffff7g11/bg16/cfdfffffffffeff",
  "fffefdg11/dg15/dffffeedg10/efffffffdfffeg23/eg10/69ff7ff7g14/cff75g13/2ff73f8fffff0f23",
  "bf6f63bf8ff11fffffbg11/1f5ff5ff6ffffffff33g15/7bffff7g27/7f7bff7ffbfffffb3bg21/bg14/7g",
  "20/bbg138/effffff9ffff9fffeg14/bffffffffcf84ff4fffff6ffag20/df97ff7ff6g145/7efffffffdg",
  "15/efeg45/efffffffdg38/7b3fff76g28/73ffffefbffffbbfff7fffffeafffff33g17/7g11/7fffffbff",
  "ffebg13/6ff5g14/eff37afffffffff5ff6ff3ff6ffbffffffff4fffffdff9b9fff3fedffff9fffb3bfff5",
  "ff6fff7g30/dg11/bfffeddfffffffff9fdfffffffffafbffff9ffffeffffff9g10/bfffff89g17/bg22/5",
  "g10/beg17/5g10/7fffff66fffffebg22/d9g16/5bfffbcffffeg125/bbffff7dg19/dffffff7f7g17/bg5",
  "4/bg10/edffff7dfdffffffffeffdfff7g11/dfdff677ffffd7dff67g11/5fdg16/7ffff5ffffff7g21/ee",
  "ffeg22/effffffdffffdeffffefffffddfefffffffffcffcfffffffedffdfdfffcfdffffffeffffffffdg3",
  "2/bfbfbfffff9fffffff7fffffffffbfffffff2fff9g17/bfffbfffffffbf7fffdf6g147/1g17/bg19/bff",
  "f3eg23/eg18/7g15/5g15/7g26/cg12/ef6ffeffffffffeg20/eg11/dg32/7dbfff77ffffffff9fffb9bff",
  "7bbffffff5f77fdbf77fbffffff7f75ff7f77df9ffdf9g15/d9f7ff7g28/7fffff7fffffffffbfbbffbffb",
  "bbffffff7g20/3ff7fbfbg10/bg12/bf7ff7g16/bfbg130/effeg11/bffbbg25/bfffbffffeffeffeffaff",
  "bfffffabg16/eg11/bbffffeg10/2g20/9fffff8g22/5fff7fffffff5fffffddfffffefffffbffff7bffff",
  "5g15/bfffffeg123/"]

/-- Packed bitset 26 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask26 : Nat := sunMask% [
  "g264/effedg25/dffddfffff5fffff7eg15/e5fdfffdg16/cfcfffeg11/6g18/dg22/3dfffffdfffffdfff",
  "fb9g10/bfffff2g29/6ffffff5f6g11/8fffff8g11/7g17/cfffdfbfffffdfffdfffffff5fffffffff7g11",
  "/7g28/cfefffffffffefffff6fcg11/dffff7g10/cffffff5g10/7g11/67g22/efdg12/eg17/efffdg13/e",
  "ffbbfffffffcffdffafffbf9ff99fffffbg11/9fdg47/dg17/7ffbfb7ffbfffffd1b5ff9ffffffffdffd1f",
  "fffbg14/5fffdg17/bbg10/bdg12/dffffdg12/dffff9g10/9g16/9b9g15/7ff5g34/efffffeffffff8fff",
  "f8fffeg11/5fdaffffffff4fc4ff4ffffffffag20/7ff7fffff6g16/bfffeffffff9dg12/cfffffeffffbf",
  "ffffffff9f9eg14/8g17/ebg10/effdfffdg49/cffeffffffff5g17/dffeg17/eg20/6g27/3ffff6g14/dg",
  "11/7ff3g11/bbfdfffff9fffff9fff3fffffff7ffffffff37g11/7g16/e7ffffffd7ff5g18/7bfffffffff",
  "5g11/3ffffffff7ffffffff1b9fff3g11/33fffffff7fff7g23/bg16/ag17/df9fffffffffafbffffdg11/",
  "9ffffefffffbfffffa9g40/5g11/ag17/1g11/4fffff2ffffffbg16/9fffff3bg22/8g133/dfff7g26/5ff",
  "7fffffbfffffffdg21/7g35/bg133/ceg35/effffefffffddg11/cffcfffffffedffdfffffeffffffffeg1",
  "6/eg24/bg17/7fffffffffbfffffbf2g21/bg11/bf7fffff6g147/9eg17/bg18/3fffbg13/bg10/eg16/9f",
  "7g22/eg10/bg19/dfffddg28/dg29/bg35/9ffff7ffffffff9ffff99ff73dffffff5ff5fdbfff7bffffff5",
  "ffddf3fff5f9ff5f9g15/71f7g35/7g17/bfffbbffffff7ffffbg15/3ff3fffbg10/bg14/7g153/ddg15/b",
  "fcg23/efffd9dfffcg11/8fffffabg17/dg16/cfcg11/cg17/afffff8g11/bg10/5g11/5fffff59fffffeg",
  "10/7fffff5g18/affff7g25/effffeg12/effffeg16/dfcffddg16/effdfffdg18/efffeff"]

/-- Packed bitset 27 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask27 : Nat := sunMask% [
  "g246/dg17/effedg13/efff7effffffdffcdfffff5fffff7eg11/dffff5dcfffdfffffdg22/bfffff7g18/",
  "dg22/bdg10/3dffffbg11/bg18/dg16/7ffffff7f5g11/8fffff8ffffdffffff5g16/9ffffffefffff9g11",
  "/5ffffdffff7dg10/7g28/cg11/efffffefdg11/dffff7g10/4fffff75g10/7g35/cg14/dg17/efffdg13/",
  "eg11/dfffffefffff8g21/dfdfffffffffdg22/bg14/dg17/7ff3fb7ffb7ffff95b7ff5g11/57ffff3g13/",
  "bg33/bg14/dffff9g12/dffff9fffffffffbdfdfffdg10/bf9g18/dfffffffffdg22/dfffffffeffffff9f",
  "fff8fffeg11/5fbbffffffffcf85ff4fffff7ffag22/96fffff6g20/eg146/effeffffffff7g20/eg17/eg",
  "47/b7ffff6g14/dg11/7g14/bffdffffffffbffdfff7fffffff7ffbffffff7g11/7g16/e7fffffff4ff5g2",
  "9/5ff6ffbfffffbffffffff5ffbffdff9f9fff3fedffff9ffff7g11/7g16/7g25/bfffeddfffffffff9f9f",
  "ffffffffafbffffdg12/dfffffffffbffffffdg11/dg28/5g11/eg17/5g11/efffff6g23/dffffffdg22/c",
  "g134/dg29/dg16/dg57/bg134/cg22/effffffdffffdeffffefffffddg11/cffcfffffffedffdfdfffffdf",
  "fffffeg41/bg17/7g17/3g41/6g27/7g18/dbffffdffffff7ffffbffff7g19/bfff7bffffff5ffffdffff7",
  "d5fff7fffff7g17/7fffffdg18/eg18/3g23/bffffeg18/7g40/eg16/ddg28/dg18/eg11/dg174/bffffbf",
  "fffff7ffffbg15/3ff7fffffbffffbfffbg14/7g26/7g140/8ffbfcg22/7efff9dd9ff0ff6ff77f8ff0fff",
  "ff2g18/5g16/cg31/afffff8g11/bg10/5g11/5ffffff9fffffefffffbffff7bffff5fffffdg17/7g121/"]

/-- Packed bitset 28 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask28 : Nat := sunMask% [
  "g388/dg22/bffffffdfffffdfffffdfffffbffffbfffffag29/bffffff5f7g11/8fffff8g11/5g11/bffff",
  "fcfffdfafffffdfff5fffffffdfffffffff7g11/7g28/dg11/efffffefdfffffffffdfdg15/dffffffdg10",
  "/efffffdfffffeg25/dg12/7g17/efffdg13/3ff53fafffffcfffff2fff3fcff75fffffbg11/1f5ffdff6f",
  "ff7g55/7ffbfb7ffbffffff3b7ffbg12/7ffffbg12/bf7g21/bbfffbg127/efff7ffffffff8ffff8fffeg1",
  "3/dbffffdeffefe4ff4ffffffffeg20/dff7ffdffeg22/bffff9dg12/cg20/9f9fffdddffffbffff8g11/e",
  "fffffafffffbffffffffdffcdg43/effffffffefcffffffdg17/cffeg17/eg20/6g27/7g19/dg11/7ffbg1",
  "4/dfffffdfffffdffe7g17/7g11/7g24/d7ff5g17/37bfffffffff5g11/bffffffff7ffffffff7fdfff3g1",
  "1/b3ffffdff7fff7g30/efffffffffefag17/9fffffffffaffffffdfffff5fffff5ffffefefffbfffffa3f",
  "ffff7fffff7g28/5g17/bg11/1g11/bfffff6ffffffbg22/b9g22/8g133/dfff5g26/5ff5fffff9g29/7g3",
  "5/bg133/ceg38/dffffffffdg11/cg10/edffdfffffcffffffffeg51/bfffffff7fffffffffbfbfffbf2g2",
  "1/bg11/bf7fffff6g147/1g16/bg20/3fff1g13/bg20/bfffffb9f7g33/bg13/bffbffcfffdg10/bffbff1",
  "9g10/ddg22/bfffff9bg35/9ffff7ffffffff9ffff9bff73fffffff5ff7fdbfff59ffffff1ffddf3fff5fd",
  "ffffdg15/d1f7g35/7g11/bffbffbffbbbffffff7ff7fbffffffbffbfffff3ff7fffbg10/bg14/7g21/bbf",
  "ffbg126/ddeg14/bfdg24/afffbf8ffcffffffffcffffffffabg13/effcg17/cfdg11/cg17/8fffff8g11/",
  "9g10/7g11/5fffffddfffffeg10/7fffff5g18/bfffffbg120/"]

/-- Packed bitset 29 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask29 : Nat := sunMask% [
  "f3fffffafafbfff3fbfffffff7f73ffffffff2f3g11/bbbfffeffffffbffffbfbfff2bg10/efffffffff2f",
  "f7g10/efffafabbg121/7ff3afffffbg12/effe9g25/cffcdff7ff9g14/7fdfff7f8ffd7ffddg15/8bcfff",
  "afff3fffff2f2fffffag11/79ffffffff2f7g11/35fffffdfffff9ff7fb1ffffffff3ff5ffff2fffffffff",
  "2ff7ffffffffbff9ffbfbbffbff582bfffffffff98effff83g10/76fffbefff7efbfff9ffffdfb7ffff8ff",
  "f5fffffff53fffffbg11/bff7g11/dffbff7bfffffffffcfefffffefefefff7f4fffffffffef5fdffff5df",
  "7f57dfffcfff7ffdg10/efffffddff7f6fffffffff6g13/cdffffffffbffffag17/cfffdffffffffbffffe",
  "g11/cfffffafffbf9fff9g14/bffffdfffdfbg18/bffbff3fffafffffffff55fdfffffe7f57fffffff47f9",
  "f9fffffff3fd194ff1ffffffffd7f51ffff3g11/1ff5fffdd6bg11/bffb8fffbbbfbff9bfffffffffbffdf",
  "ffffd7f59ffffffffbfffbfffffff3ff9f7g14/9bg19/5ffffffbg17/bfbbffbfffafffefafff5fdfefff8",
  "fbff3ffffffffef5fdfefffcfbf51dfff5dffefffffffffag15/dffffffddfaff7ffffffffbfd9afffebbf",
  "fffddfffcfbffffffceffffebfdg14/eefdddfbff9ffff9ffdfff9g10/ebg10/cffdfffdffbg13/bbbg21/",
  "e7g20/7g14/7g22/efff7ff7ffffeffffffffeg24/bff3ffaf2fffffa7fffffffeg11/6ef3g11/bbffff6f",
  "fafffbfbfff3fffffff7bf7fffbg10/ag12/bfffffaff3ff3fff933f5fffff1f9ffffffb7ff3ffffffff3f",
  "5fbfffffff3f1fffff9ff3fffffbff9b9fff3fbfffffff3f9fff7fffd33ff7g14/bfbbbf3ffbffbfffbfff",
  "dfffffbg17/9f9fffffffffbfdffffdff7ffdff7ff9g11/bffff9fff7ffddg33/1fffffa9g10/4ffffffff",
  "f7f1g11/ddffff2fff7ff9g10/3bffffdbffff3g23/89g128/3ff3df3f3fbfff77ffffbg15/7f7g13/dg21",
  "/7bbffff7ffff3fffffffff3g11/bfbbg248/bffbg13/bffffff3g10/6g12/3ffbf3g21/bffffffff3ffff",
  "77ffff22g17/bffbffffffdbbfffbffffb9fffffdg12/dg29/bffff9ffffbfdbg10/dfffdffbg11/bff99f",
  "bffbffbffbbg10/bbdffbfbg18/7ff7g14/dfffbfdffffbg10/bffbf3ff7ffffffbg23/bffbbf3fffffff3",
  "fbffffffd7ffdffffffffbfbfbfff5ffffffffbffddg26/bf9ffffffffb3g14/dffff3fbffff3f7fffffff",
  "ff7d9ffff99fff3fffffff5ffffdffff7dffffff9g11/9ffff9g10/3fffffff7ffffdbg29/63f3faffffbf",
  "ffffffb3ffbfffffff63fffbg15/7ff2fffbfaffffafffbfbg12/77ffffbbg146/7dfffffffff93cfffafc",
  "g25/bf53dfff0g11/0fdfff3bfffff3g11/7ffag13/cfcfaf2fff7fffdbbfffffffff9aefff9afff5fffff",
  "ff62fffbeeffffffff5f6fffdf3fff9fffff19ffffbffbg10/7fff5ffag15/9ffff3bffffbg10/4fffffff",
  "fafffbg13/eff5dg13/8fff9f8ffcdg16/4ffdfffdfbg15/bffff6ff"]

/-- Packed bitset 30 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask30 : Nat := sunMask% [
  "f3fffffafafbfff3fbfffffff7f73ffffffff2f3g11/bbbfffeffffffbffffbfbfff2bg10/efffffffff2f",
  "f7g10/efffafabbg121/7ff3af7fffbg12/effe9g25/cffcdff7ff9g14/7fdfff7f8ffd7ffddg15/8bcfff",
  "afff3fffff2f2fffffag11/71ffffffff2f7g11/35fffffdfffff9ff7f31ffffffff3ff5ffff2fffffffff",
  "2ff7ffffffffbff9ffbfbbff3ff582bfffffffff98effff83g10/76fffb6fff7efbfff9ffffdfb7ffff87f",
  "f5fffffff53fffff3g11/3ff7g11/dffbff7bfffffffffcfefffffefefefff7f4fffffffffef5fdffff5df",
  "7f57dfffcfff7ffdg10/efffffddff7f6fffffffff6g13/cdffffffffbffffag17/cfffdffffffffbffffe",
  "g11/cfffffafffbf9fff9g14/bffffdfffdfbg18/bffbff3fffafffffffff55fdfffffe7f57fffffff47f1",
  "f9fffffff3f5194ff1ffffffffd7f51ffff3g11/1ff5fffdd63g11/bffb8fffbbbfbff9bfffffffffbffdf",
  "ffffd7f59ffffffff3fffbfffffff3ff9f7g14/9bg19/5ffffffbg17/bfbbffbfffafffefafff5fdfefff8",
  "fbff3ffffffffef5fdfefffcfbf51dfff5dffefffffffffag15/5ffffffddfaff7ffffffffbfd9afffebbf",
  "fffddfffcfbffffffceffffebfdg14/eefdddfbff9ffff9ffdfff9g10/ebg10/cffdfffdffbg13/bbbg21/",
  "e7g20/7g14/7g22/efff7ff7ffffeffffffffeg24/bff3ffaf2fffff27fffffffeg11/6ef3g11/bbf7ff6f",
  "fafffbfbfff3fffffff7bf7fffbg10/ag12/bfffffaff3ff3fff933f5fffff1f9ffffffb7f73ffffffff3f",
  "5fbfffffff3f1fffff9ff37ffffbff9b9fff3fbfffffff3f1ff77fffd33ff7g14/bfbbbf3ffbffbfffbfff",
  "dfffffbg17/9f9fffffffffbfdffffdff7ffdff7ff9g11/bffff9fff7ffddg33/1fffffa9ffffffff7f4ff",
  "fffffff7f1g11/ddffff2fff7ff9g10/3bffffdbffff3g23/89g128/3ff3df3f3fbfff77ffffbg15/7f7g1",
  "3/dg21/7bbfff77ffff3fffffffff3g11/bfbbg248/bffbg13/bffffff3g10/6g12/3ffbf3g21/bfffffff",
  "f3ffff77ffff22g17/bffbffffffdbbfffbffffb9fffffdg12/dg29/bffff9ffffbfdbg10/dfffdffbg11/",
  "bff99fbffbffbffbbg10/bbdffbfbg18/7ff7g14/5fffbfdffffbg10/bffbf3ff7ffffffbg23/bffbbf3ff",
  "fffff3fbffffffd7ffdffffffffbfbfbfff5ffffffffbffddg26/bf9ffffffffb3g14/dffff3fbffff3f7f",
  "ffffffff7d9ffff99fff3fffffff5ffffd7fff7dffffff9g11/9ffff9g10/3fffffff7ffffdbg29/63f3fa",
  "fff7bfffffffb3ffbfffffff63fffbg12/7ff7ff2fffbfaffffafffbfbg12/77ffffbbg146/7dfffffffff",
  "13cfffafcg25/bf53dfff0g11/0fdfff3bfffff3g11/7ffag13/cfcfaf2fff7fffdbbfffffffff9aefff9a",
  "fff5fffffff62fffbeefffff7ff5f6fffdf3fff9fffff19ffffbff3g10/7fff5ffag15/9ffff3bffffbg10",
  "/4ffffffffafffbg13/eff5dg13/8fff9f8ff4dg16/4ffdfffdfbg15/bffff6ff"]

/-- Packed bitset 31 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask31 : Nat := sunMask% [
  "g244/7eg18/effedg25/dffddfffffdg22/effdfffddg15/cfcfffeg30/dg23/dfffffdfffffdfffff9g11",
  "/dg29/bg11/7f6g11/8fffff8g11/7g23/bfffffdfff7fffffff5g21/7g28/dfefffffefffefffff4g18/7",
  "g10/cffffffdg10/eg11/eg38/ag17/efffdg25/cfffffafffbf9fff9g19/dfffdg30/eg12/dfffffeffd7",
  "fffffff5ff9fdfffffffffd1d4ff9ffffffffdffd1ffffbg14/5fffdd6g15/bcg10/9g10/bffdg33/9g16/",
  "9bg19/5g34/efffffffff7fffffffcg15/5fdfffffffff5fdfff5g13/eg41/efffeffffffddg12/cfffffe",
  "g35/dfffdg10/ebg13/dfffdg16/bbg22/eg59/effffff7g13/eg47/eg11/7g23/afffffbg11/7g17/eg28",
  "/d7ff5fffff1fdffffffbg14/5g11/1fffff9ff3fffffbff9bdfff3g11/bfffffffdg28/bg10/dfffffbg1",
  "7/9fdg11/dffffdfffffdfffff9g16/bg41/1fffffa9g10/4g11/1g11/dfffff2g24/bg28/8g133/dfff3f",
  "ffff7g23/7g13/dg33/3g23/bg266/bg17/7g15/bf3g21/bg19/6g28/dbfffffffffbffffffdg12/dg29/b",
  "fffffffffbfdg11/dg21/bdg10/bg11/bg25/7g17/dfffffdg15/bfffffff7g53/dfffdg29/dg187/6ff3f",
  "eg12/bfffbfffffff7g20/7ff2fffbfeffffefffbg14/7g153/7dg15/afcg27/53dfff0g11/0fffff3bg17",
  "/7g16/cfcfff6fffffffdg11/dffffffeg11/7g15/5f6fffff7fff9fffff1dffffbg13/7fff5g18/dffff7",
  "g65/dfcffddg19/dfffdg25/"]

/-- Packed bitset 32 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask32 : Nat := sunMask% [
  "g15/7g21/2f3g11/bfffffeg11/bfffff3g11/efffffffff2g13/efffeg129/eg21/eg29/eg29/cfffffff",
  "dg15/cfcg13/3g29/3g41/3g17/3g11/bg16/6bfffffffffd9ffffff3g10/76g11/bg10/b7ffff9g11/53f",
  "ffffbg11/bg31/cg11/efffff6fffffffffeg11/7f5fffffefff7g13/eg11/efffffffff6g28/ag47/cfff",
  "ffafffff9g18/bffffdfffffbg28/eg12/dffffffffdffffffff4ff9fdfffffffffdff4g11/dffffffffbg",
  "11/dff5ffffd6g16/cg21/bffdffffff7f5g21/bg19/9g20/5ffffffbg27/eg19/bg23/bg11/efffffffff",
  "eg23/dfbg27/dfffcg17/dg32/dg14/eg14/dffffffbg13/bg23/eg59/eg169/d73f5fffff1fdg19/3f5ff",
  "fffffff3f1fffffbff3fffffbff9fdfff3fffffffff3fbg39/bfffffffdfffffbg17/9fdg19/7fffff7g23",
  "/7fffdg33/1fffffeg11/4fffffffff7f1g11/dfffff2g17/3g35/8g135/3f3fffff7fffffbg15/7f7g47/",
  "bfffffffff3g11/bfbg266/bffffff7g10/eg17/bg30/3fffff7ffffe6g27/dg11/dg60/dg11/dffffffbg",
  "11/bfffdg66/dfffffdg30/bg47/7g71/7g40/dg17/dffffdg12/dg11/9ffffdg23/dbg29/63f3feg13/3g",
  "10/e3g19/7ff2fffffeffffefffbg14/77ffffbbg147/dfffffffff9fcfffafeg25/bfffffff2g11/1fdff",
  "f3g21/bg13/cfcg12/bbfffffffffdag17/6g17/6fffff7g18/bg10/7ffffffbg15/dg66/8fffffaffdg17",
  "/dffdg29/"]

/-- Packed bitset 33 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask33 : Nat := sunMask% [
  "g245/eg21/eg26/effcg29/eg23/cfcg13/3g29/3g41/3g29/bg16/2bfffffffffd9ffffff3g10/76ffffe",
  "ffffefbfffdffffffb7ffff9g11/73fffffbg43/cfefffffefefefffff6fffffffffefffdg15/cfff7g13/",
  "eg11/eg23/cg14/ag30/bffffeg11/cfffffafffff9g18/bg39/efffffffff7ffdffffffff5ffffffff4ff",
  "9fdfffffffffdfffff9g11/5fffff3g20/6g16/cg21/bffdg30/3g19/9g55/efffffefffffffefffefbg23",
  "/bg11/efffffffffeg37/bfffeg11/dfffcffffffffcffffffbg16/eg14/9ffdg14/eg35/bg23/eg59/eg1",
  "1/effffffffeg148/d37f5fffff1fdg19/7f5fffffffff3f1fffff9ff3fffffbff9fdfff3fffffffff3fbg",
  "39/bfffffffdfffffbg17/9fdg11/dfffffff7fffff7g61/1fffffeg11/4fffffffff7f1g11/dfffff2fff",
  "7g13/3g35/8g133/dfbfbfffff7fffffbg15/7f7g13/dg33/bg21/bfbg273/7g10/eg17/bg30/3g10/eg28",
  "/dbbg101/bfffdg66/dfffffdg18/bg41/7g17/7g220/63f3feg13/3g10/63g19/7ff2fffffaffffefffbg",
  "20/bg164/afeg25/bf5fdfff0g11/0fffff3g35/cfcg11/dbbfffffffffdaeg16/6affffeeg10/efffff3g",
  "10/dfffffffbg33/dg21/dg50/affcg17/eg32/"]

/-- Packed bitset 34 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask34 : Nat := sunMask% [
  "g15/7g41/eg17/6g24/7g16/eg149/edg29/dfffffdg16/dfffffdffffffddg15/cfcfffeg30/dg29/dfff",
  "ffdfffffdg11/dg41/5f7g11/cfffffcg11/7g21/dfffffffcfff5fffffff5g21/7g17/7g10/dg11/effff",
  "f4g11/5ffffff5g10/effffffdg22/7g56/cfffdg25/cfffffefffffdfffdg19/dfffdg30/eg10/7fdffff",
  "feffd7fffffff5ffdfdg10/7f4g11/dfffdg16/dff5fffdd6g16/cg10/dg13/dg71/5g34/efffffffff7ff",
  "fffffcg17/dfffffdfff7fffff7g13/eg15/dfffffffdg21/effffffddg12/dg26/dddg12/dfffdg10/eg1",
  "4/dfffdg40/eg59/eg80/7g23/eg17/7g17/eg28/dfff5fffff5fdg21/5g11/7ffffffff7ffffffffdfdff",
  "f7g19/d7g64/dg16/dfffffdfffffdg58/5fffffedg10/4g11/5g17/6ffffffdg46/cg133/dfff7fffff7g",
  "23/7g35/7g11/7g308/7g17/7g35/7fffff6g185/7g17/dfffffdg20/7g47/7ffffffffdfffdg16/5g12/d",
  "g28/dg29/7g18/7fdffffddfff7fffffff5ffffdffff7fffffffdg11/dffffdg10/7fffffff7ffffdg30/6",
  "ff7feg45/7ff6fffffeffffeg18/7g154/dfffffffffdfcfffefcg33/eg11/dfdg39/cfcg23/dfffffdeff",
  "f5fffffff7g15/7f6fffff7fffdfffff5g19/7fff5g18/dg51/ddg13/cfffdfcffddg16/dffdfffdg25/"]

/-- Packed bitset 35 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask35 : Nat := sunMask% [
  "g241/7ff7ed7g16/effedfffffffeffcffefff7effffffdffcdffffd5fe7fe7eg10/7df7fe5dg10/dg10/c",
  "fcfffffff3fffcfff6g17/65cfffffff2fefff6fffefff31dffffdffff31ff7fb3dfffffef3ff5ffff23g1",
  "1/5ffffffffbfffdffffff8bff780bg10/8affff83ff79ffffff52g11/bfff9ffffff9fffff97g10/53fff",
  "dfbff7dg10/7ffffffffafffcg15/cfffffffffefefff7fefdfffffffefffdf7ff7g10/cdffff55g10/77f",
  "fffffff7f67g20/efcddffffff9bffff8g17/efffdfffffffebffffebffffffffdfdfffffafffbf9fffbff",
  "fffbffffffffbff9fffffffbfffdg19/effffag12/cg17/4ff3f96ffb7efff9185ff1g11/53ffff3g11/7f",
  "9ffffffeg15/98fffffffbff99g12/dbffbbg12/57fff9fffffff3ff9fdfff9ffffffff7f1bffffbbfffff",
  "fff7f7g12/dg19/cbfffafbfffaffffff9ffffafbfe3cfffffffbf5ffabfffffbf4185ff4dffff55fag20/",
  "719g10/dffffffffbfdf8ffffffcbffd9g12/cfffbfebfffbfffffffaf8f9effffffffefffff8ffdff99g1",
  "0/ebg10/eddg10/dg10/abbffffffefffff7ffbg14/e7feffffffff77g16/7ffeg17/afff3fffffffaffff",
  "ffffeg23/dfff3ffff2g14/cg11/6ff2ffaffbfffff9bf5ff4ffaffbff9fff3fffffff5fff3ffff27fffff",
  "ffbfff7g17/7fcffff847f4g27/7f4ff6bfbfff3f0fffff8ff5ff1ffcff8f8fff2fe53ff39f3f23dg10/7g",
  "20/3ffbffbfffbfffffffbfafbf7feddfffffffff8f9fffffffffafbffff9ffffffff7ffbbfffffff7ffdf",
  "f7fa9g11/dg28/1fffffffffbfafaf3f7f9fffffff3f0fdfffffff7f4ddfff2fffff9g15/3ff9dg25/bf8g",
  "128/d3fffddbfbfbfffffffffbg14/77g15/dg12/d7fbf9g15/bffffffff7g12/bfbg128/cffffcceg21/e",
  "g12/eefffefefffcdg11/cefcfffffefedffffdfffefdg19/efffeg24/bbffbff3g10/efffffbffffff2ff",
  "bfbfffffeg15/bffffffff3g10/eg23/dffffdbbfffbg24/dffff9g24/bfffbbffffffdbfffdffffddg19/",
  "bff99ffffffd3ff98fbfffbfffffffaffbag19/2fffffafffeffffffdfff9fd6fff8g10/ddf3ff9bg22/9g",
  "14/7g16/d7ffddg13/7g14/dg30/dg22/dg127/bfffbf63f3fag12/b3ffbbffffff63fffbg12/3ff3bf2ff",
  "fbfa7f7fafffbfeg18/bg16/eg145/bfbbeg19/2fb7efbfd9dfff0fffff77ffff0fffff23ff7fffdg16/df",
  "fffffffefcdcg11/dabg10/aafffbaffffdffffff6afffbaafffbfeff5fffffdf3fff5fafff79fffffffbf",
  "ffbffff7bg10/dg11/dfffff7g25/effffeg24/dfffdffffddfcffcffffffffdffffdfffeffffffffefffd",
  "g12/effffff"]

/-- Packed bitset 36 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask36 : Nat := sunMask% [
  "g246/dg20/eg26/dffcg13/eg11/dfffffdg21/efeg131/d0g11/8g10/dg23/9g24/7ffffdfffffdg23/cg",
  "15/cg11/efffffefdg11/dg15/dfffff7g47/cfdg12/8g35/eg11/dfffffeg77/dg17/7ff3fb7ffbfffffd",
  "fffff5g11/5fffff3g13/bg23/bg11/dg17/bg12/5ffff9g12/dg14/3g55/eg12/9ffffag15/5g11/4f85f",
  "f6fffff5g25/9g23/9g132/7g20/effffffff7g20/eg17/eg53/2g26/7g14/bffdg23/7g46/d4ff4g29/5f",
  "f6ffbfffff2ffffffff5ff9fffff8f8fff2fefffff9fffffdg41/bfffffffffefbfffefdfffffffff9f9ff",
  "fffffffafbg17/bg57/1g11/efffff7g11/1g11/4fffff2fffff9g47/8g133/ddffbfbg41/dg57/bg133/c",
  "cg22/eg23/cdg14/cg13/dfffffdg23/eg60/bg41/eg28/dbffffbg24/dffffbg29/bg41/9g11/eg17/ag3",
  "6/dg10/ag17/bg59/dg59/dg161/bg17/bffffff7ffffbg15/3ff7g10/bfffbg187/eg23/efffdfdfff0ff",
  "fff7fffff0fffff2fffffffdg27/cfcg11/deg16/bfffffdffffff7ffffbg18/7g10/9g11/bfffffbg150/"]

/-- Packed bitset 37 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask37 : Nat := sunMask% [
  "g245/eg21/eg35/dg25/dg21/cfcg43/2g29/7g11/3g29/bg16/0bg10/9bfffff3g10/76g11/bfffdfffff",
  "fbfffff97g10/73fffffffffdg19/bg19/cfffffffffefefff7fefffffffffefffdf7g13/dfffff7g47/cg",
  "14/8g30/bffffebg10/dfffffafffffbg18/bg39/eg12/cg17/4ffbfdeffbfefff9fcfff5g11/5fffff3g1",
  "3/dffffffeg16/cg25/bg29/3g17/7f3g61/eg11/efbg23/bfffcg35/dg19/bfffeg11/dg12/cg23/effff",
  "ffffefffff9ffdff9g11/eg13/dg21/bg33/7g31/eg17/eg20/eg32/2g26/6g20/6ffafffffbg11/7g17/b",
  "g28/d7ff5g29/5g11/1fffff9ff7ffbfffff9fdfff3g13/dg37/bg11/bfffff7g13/9fdg25/7g11/7g49/1",
  "fffffffffbfefffbf7fffffffff3f1fffffffff7f4fffff2fffff9g47/8g133/ddbfbg43/dg55/bfbg133/",
  "ddg46/ddg11/dffdg19/dg55/7g10/eg12/7ffffbg30/bg10/eg28/dbbg28/dg42/bfffffffffdg19/bfff",
  "dg11/efbg11/bg40/dfffffdffffeg13/bg41/7g17/7g17/7g45/dg156/63f3feg13/3g10/63g19/7ff2ff",
  "fffaffffefffbg20/bg162/bfffeg19/bfbfefbfdfdfff0fffff7fffff0fffff3g35/cfcg11/dbbg10/aag",
  "16/6affffaag16/3fffffaffffdfffffffbg103/dfffffdg50/"]

/-- Packed bitset 38 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask38 : Nat := sunMask% [
  "g247/7g19/eg29/cg31/dg21/efeg49/7fffefffffdg13/7fffdfffffeg42/effffe2bg10/bbfffff7g11/",
  "2g11/bg10/bffffff7g10/7g30/bg19/cfffffffffefefff7fefffffffffefffff7g13/dfffff7g47/cfdf",
  "fffffdfffff8g29/ebffffeg11/dfffffag59/effffeg12/cg17/4ffbffeffbfffffdfefff5g11/7fffff3",
  "g20/eg16/eg11/dg13/bg16/5g12/3g17/7f3fffffbg51/bg15/efbg11/bg11/bfffcg35/dg19/bfffcg13",
  "2/7g18/7g31/eg17/eg44/dffffffff2g26/6g17/dff6g20/7g41/cffffd4ff4g29/4fffffbfffff6fffff",
  "fff7ff1fffff8fcfff2fefffffdfffffdg37/bg11/bfffff7g13/9g27/7g61/1g11/efefbf7fffffffff3f",
  "0fffffffff7f4fdfff2fffff9g47/8g128/dffffdg47/dg15/bfdg37/bfbg128/dffffddg46/ddg14/dg13",
  "/dfffffdg55/7g10/efffffbffffff7ffffbg41/eg23/dffffdg30/dg46/dg29/dffffffdffffdfbg11/af",
  "ffeg25/bg10/dg10/cg13/bg41/7g17/7g17/7g45/dg157/3g17/3g10/e3g19/7ffaffffff7fffefffbg37",
  "/eg145/bfffeg19/3fbfefbfdfdfff0fffff7fffff0fffff3fffffffdg27/cfcg11/dabg10/aag16/6afff",
  "faafffffeg10/3g10/dg168/"]

/-- Packed bitset 39 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask39 : Nat := sunMask% [
  "g246/dg20/edg10/dg14/dffcdfffffdg22/efdg21/cfcg34/5g23/5fffffdfffff9fffff3g11/5g17/7g2",
  "3/7f0g11/8g17/7g23/bfffff9g11/7g21/7g28/cg11/efffffeg13/dffff7g10/cfffff7dg10/7g11/eg2",
  "3/cfdg12/8g21/dg13/eg11/dfffffafffbf9fffbg67/dg17/7ffbfb7ffbfffff91b5ff1g11/53ffff3g11",
  "/7fbg22/bbg10/bdg12/dfffbg13/5ffff9g10/9fdfffdg10/bbg16/7g37/efffffag11/ag15/5g11/4fcf",
  "ff5g31/9g21/dfag10/ddg12/cfffbg16/9f9effffffffefffff8g17/ebg10/eg59/effffffff7g20/eg17",
  "/eg11/effffffffeg27/3ffff2g26/7ff3g11/bbfffffffbfffffbfff3fffffff7fffbg35/7ffffffd7ff5",
  "g29/5g11/3fffff9ff7ffbfffff9f9fff3g11/3g12/7g23/bffffffbfffffffffbffffffdg10/9f9ffffff",
  "fffbfbffffdg11/bg16/bg41/1g11/afffff7g11/1g11/4fffff2fffffbg18/9g28/8g133/ddffbfbg24/7",
  "g16/dg33/bffffffff7g14/bg133/ddg46/ddg11/dffdg19/dg82/bfbg21/bg19/eg28/dbffffbg24/dg29",
  "/bffffbg17/dg22/b9g10/9eg16/bbg36/dfffffdffffag10/dffffffbg58/dg29/dg30/dg156/6ff3fag1",
  "6/bfffffff7ffffbg15/7ff2fffbfaffffafffbfeg183/bbeg21/b7efffd9dfff0fffff7fffff0fffff2bg",
  "34/cfcg11/deg16/bg12/7ffffbg10/5fffffff7fffdfefff79g17/bg28/7g65/dfcffcg17/eg25/efffff",
  "f"]

/-- Packed bitset 40 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask40 : Nat := sunMask% [
  "fffffffff3fffff25ffff2fffffb9g22/bbffffedfffff1ffffbdffff23g10/75g11/7g16/abg125/bg19/",
  "affa9eg15/ddfffffffdffbdfffffdf8ff8bcfffffffff9fffff99fcfffdcg15/cfcfffag11/3fffffadg1",
  "1/dg10/7g11/3ffffffdfffffdffffb9fffffbffffbfffff3g29/abfffff5f6fffffffffdf0fffff8g11/7",
  "g11/bfffffcfffdfafffffdfff5fffffff5fffffffff7g11/7g28/dg11/4fffff4dg10/5ffffff5ffff67f",
  "fffeffffff5g10/efffffdfffff77g36/c2ffbfefff4fcffffffcffcdg13/7ff5fdafffbfcfffff3fff3f9",
  "ff01fffffbffffdfffff51f5ffc5f6fff7g10/bbg12/efffffffffd5f5ffffceffd7fffffff7ffbg12/3e4",
  "ffbdfffffffdff99dfffbg11/d9f4fffdc6g15/bcfffbbfffff9g10/bff5g29/bfffbfffffffbfffbfbffb",
  "bg19/5ffdg23/bbffffffefff7fffff4fc1ffffcfffcfefffffffff5fdfffdfdbff6fe1ff6ffffffffbfff",
  "feg15/dff7ffcfd7g20/effffff9dg12/cg17/dff9fdfffdddffffbfffffffcfffdfcff8fffffebffffbff",
  "ffffffcffcdg16/bbg11/7cfffffffffefefffffffffe7g10/7g11/77g22/67g23/7g23/7f3ffbfffff8ff",
  "fffaffdffdffffffff7ffbffffffffeffaffdfffff8fffffdffc7fffff7f5ff9ffffff7fdffdffefff7g23",
  "/3d7ff5fffff13dfffffdbffb7g10/1ffffffffbff3fffffbff3fffffbff1bdfff3fffff5fffff33ffffdf",
  "d7fff7g16/bffffffbefffffefffafefffafeg17/dfffffffffafeffffdfffff5fffff1ffffe7efffbffff",
  "fb9ffffe7effff7g28/1fffff21g10/03g10/5fffff5fffffafffff2ffffff1g16/1fffff33g11/7g10/8b",
  "g132/dfff1fffff5fdg18/5ff5ff7ff5g29/3g11/3ffffffff7g14/9g13/cfffffffff1fffffffcfff3g11",
  "/1fdfff5fdfffefefff6g11/57dg21/cfcg15/ag132/bg11/bf3g17/7g11/bfffbf3fffffbfffbfffffbff",
  "fffbg11/bf7fffff6g21/bg125/1f7ffffffffb9ffffbfffff3g14/7fff5g13/1fffffdg14/bfffff39f7f",
  "ff5g23/bfffffbffff5fffff5df1ff1ffdfffdg10/bfffff5g11/7df5g14/bbf7ff3fffff9bf7fffff7g20",
  "/bffffff9f7ff7fffff55d9ffdfd9ff53fffffff5ff5fdffff5dbff7ff1fffdfffff5f9ff5fdfff7fffff5",
  "ffffff1f7ffffdg17/dg12/2ffbfeffffff3ff3febffb3efffffffff7ffffffffaffbfffff3ff2fff3g10/",
  "37e7g11/7fff7eg16/bffffbbg125/dcfffffffff89cfffafcaff8feg22/bf8ffeffefffff9ff99dfffabg",
  "13/cffcdfeg14/cfcg11/cg11/cfffffcffff1eg11/dg10/7g11/1fffff1cffffbeg10/3fffff5g17/bcff",
  "ffbfffffbg19/efffbg16/ddg13/8fff9f8ffddg16/d9fdffddg17/bfffffff"]

/-- Packed bitset 41 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask41 : Nat := sunMask% [
  "g21/6ffffff9g35/1fffffdffff63g11/5g11/7g163/bffb9g16/dffffffffdfffdfffffdfeffffeffffff",
  "fffdffffff9fcfffdcg15/cfcfffbg11/3g18/dg22/bffffffdfffffdfffffdfffffbffffbg35/bbfffff5",
  "f7g11/0fffff9g11/7g11/bfffffcfffdfafffffdfff5fffffffdfffffffff7g11/7g28/dg11/effffffdg",
  "10/dffffffdg17/dg16/dg44/affbg18/dg16/dffbfffbfffffffbfffbfdffedfffffbg11/9fdffcffeg15",
  "/bg35/7fffffff7ffbg12/3f7ffbg17/bg12/bf7fffff7g15/bffffbbg126/efff7ffffffff1g28/dfffff",
  "f1ff6g32/7ffdfdg28/9dg12/cg20/9fdfffdddffffbg13/dffeg11/bffffffffdffcdg30/cg22/7g10/7g",
  "12/7g22/77g23/7g43/dg11/7g17/dfffff8fffffdg11/dg11/dfffffeg27/bdfff5g14/bffbg11/5fffff",
  "fffbffbffffffff3ffffffff7fdfff3fffffdffffffbfffffff7g34/efffffffffeg19/dfffffffffbffff",
  "ffdfffff5fffff5ffffe7efffbffffffbffffe7eg33/1g17/bg11/5g11/bfffff6ffffff1g23/3g22/cbg2",
  "52/dg33/dfdfff5fdfffffffff6g13/dg21/cfdg15/eg146/7g17/7g11/bfffbf3g21/bg11/bf7fffff6g1",
  "47/1g37/7fff5g13/9fffffdg14/bffffff9f7fff5g43/3ff7ffdfffdg16/5g12/dg16/bbffffbffffffbf",
  "ffffff7g27/9f7ff7ffffffffdfffffbff73fffffff5ff7fdffff5dffffff9fffffffff5g10/7fffffdfff",
  "fff1f7ffffdg30/3ffbffffffff3ff7ffbffbbg10/7ffffffffbffbffffffff3g14/bg42/bg125/dcg18/b",
  "ffbg24/bf8ffeffffffffdffffffffabg13/cffeffeg14/cfcg11/cg35/dg10/7g11/5fffffdfffffbeg10",
  "/3fffff5g17/bcffffbfffffbg23/bg17/dg17/9fcfffdg17/9fdfffdg17/bfffffff"]

/-- Packed bitset 42 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask42 : Nat := sunMask% [
  "g15/6g41/eg17/67g190/edg29/dfffffdffffefefffffffffdfffffdffffffddg15/cfcg15/7fffffeg12",
  "/dg10/7g11/7ffffffdfffffdfffffdg16/7g36/5f7g11/cfffffcg33/dfefffffdfff5fffffff5g21/7g2",
  "8/dg11/efffffcg11/5ffffff5g17/5g16/dfffff7g56/cfffdg25/cg11/dfffdg19/dfffdg30/efffffff",
  "ffd5fffffffeffdg24/7f4g11/dfffdg16/dff4fffdd6g16/cg10/dg13/dg71/5g34/efff7fffff7g23/7g",
  "17/7g13/eg52/ddg12/dg26/dfdg12/cfffdfdffdfffffeg14/efffdg77/7g23/7g67/dg29/dfffffcffff",
  "fdg11/5g11/dfffffeg28/dfff5fffff5fdg21/5g11/7ffffffff7g14/7g19/d7g64/dg16/dfffff5fffff",
  "dfffff7g52/5fffffedg10/eg11/5g17/6ffffff5g22/7g12/7g10/cg253/dfffffffff5g23/5fdg15/6g1",
  "1/5fdg39/eg182/7g35/7fffff6g147/5g11/dg25/7g17/dfffffdg20/7ff7fff7g34/7fffff7ffdfffffd",
  "fffdg16/5g11/7dg19/7ff7fffffdffffffff7g29/7fffffffff7fdfffffdg16/dffff7dffffffdfffffff",
  "ff7g25/7ffffdg30/7g32/7g20/7g17/7g11/7g153/ddfffffffffcdcfffefffffcg29/eg11/dfdfffeg18",
  "/dg16/cfcg23/dg10/dg23/7g11/5fffff5g23/5g18/dg51/ddg13/cfffdfcffddg16/dffdfffdg25/"]

/-- Packed bitset 43 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask43 : Nat := sunMask% [
  "g264/effedg25/dfffdfffffdfeffffefffffffffdffffffdfdfffddg15/cfcfffeg11/3g18/dg22/3ffff",
  "ffdfffffdffffb9fffffbffffbfffff3g29/abfffff5f6g11/8fffff8g11/7g21/dfbfffffdfffdfffffff",
  "5g21/7g28/dg11/efffff6g11/5ffffff5g10/effffff5g10/eg11/7g38/ag17/efffdg25/cfffffbfffbf",
  "9fff9fffffbg11/9fdg47/dffffdffff7fffffff7ffbg12/3f5ffbffffffffdffd9ffffbg12/9f5fffdd7g",
  "15/bdfffbbfffffbg13/dg33/bg16/bbg19/5g26/bbffffffeg12/9ffffcg15/5fdfffffdfff7ff1ff6fff",
  "fffffbg23/7ffffd7g20/effffff9dg12/cg26/dddffffbfffffffcfffdg10/ebffffbffffffffdfffdg16",
  "/bbg59/7g22/e7g67/dg11/7g17/dfffff8fffffdg11/5g17/eg28/d7ff5g14/bg14/5g11/3ffffffff3ff",
  "fffbff9bdfff3fffffdfffff3bffffffd7g20/bg13/efffffffffafeg17/dfffffffffbffffffdfffffdff",
  "fff9ffffefefffbfffffb9g40/1g17/6g11/5g11/bfffff2ffffff9g16/9fffff3bg22/8g506/bg17/7g15",
  "/bf3g15/bfffffbg11/bf7fffff6g21/bg125/1g16/bg20/7g17/dfffffdg14/bfffff39f7g33/bg19/dff",
  "fdg16/5g12/dg22/bfffffbbg28/bffffff9g13/9ffffd9fff3fffffff5ffffdffff5dffffff9fffdfffff",
  "5f9ffffdg16/9f7ffffdg30/6ffbfeg12/bfffbg28/7ff2fffbg10/bfeg12/7g26/bbg125/ddg15/afcg28",
  "/bffffeg11/9fffffabg17/dg16/cfcg11/cg17/cg28/7g11/5fffff1cffffbeg10/bfffff5g18/cffffbg",
  "46/ddg17/dfcffddg17/dfdfffdg25/"]

/-- Packed bitset 44 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask44 : Nat := sunMask% [
  "g15/6fffff6ffffffdg35/5g10/67g11/dg179/dg16/dffffffffdfffdfffffdfcffefcfffffffffdfffff",
  "fdfffffdcg15/cfcg15/7fffffeg12/dg10/7g11/7g12/dfffffdg53/5f7g11/4fffffdg33/dfefffffdff",
  "f5fffffffdg21/7g28/dg11/effffffdg10/dg41/dg43/cfffffffffefeffffffdfffdg16/dfdg18/dffed",
  "g22/edfeg39/7g11/7g23/7f4fffdg29/dfffffdd6g16/cg131/efff7fffff6fe7g35/7ff6g66/ddg12/cg",
  "26/dfdg12/cfffdfcffeg101/77g22/77g23/7g25/7g17/dg29/dfffffcfffffdg11/dg17/eg28/dfff5ff",
  "fff7g23/5g20/7g14/7fffffdg14/7g34/efffefefffeg19/dg16/dfffff5fffffdg58/5fffffeg11/77g1",
  "0/5fffff5g11/6ffffff5g46/cg253/dfffffffff7g41/6g13/dg21/efdg15/eg372/5f7g20/7g14/7g17/",
  "5fffffdg21/dfffff5g40/7ff5ff5ffdfffdg16/5g11/7df5g35/7g27/df7fffffffff7fdfffffffff7g12",
  "/dffff5dffffffdfffffffff5g23/dffffffdg30/7g11/7ff7ffffff7g10/7g20/7fff7g10/77g167/dcff",
  "fffffffefefffeg32/cffeffffffffdfffddfffeg17/effeg14/cfcg23/eg34/7g11/5fffff5ffffffeg16",
  "/5g18/cg52/dg13/cfffdfcfffdg17/dg31/"]

/-- Packed bitset 45 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask45 : Nat := sunMask% [
  "g120/4368488bf8f8g12/016afccf685f0368490568c8416848336e7a23ee6e23fb6e2f6a7eafeaea89ff5",
  "f4fe85f5f795fffffffff684a41784a56644c456ffcg12/666e6ecfeecfffffff446fcccceccc56644c44e",
  "64cf4ff6cffffffcfeecceeff5f4ff44f4f644c4464cdff666effffff4233480f65f8ffffff2a276f01a34",
  "8cf314f0fa149002fc81f315d1a2ffa00214e00f1682f276effa9ca88ff5f4f2f4fff654c082149g12/737",
  "15949f0f8ffffff4824c86022f9cf204f40384ffffffff8a8c8f2204840604e40f0e8efaaeecfa8c8c8ff5",
  "f4f244f4f644854f049ff6048d1f15f5b35598164f8ffffff08344888aef89ff55f44646d113fd9ffffff1",
  "664480f244c00f4692f266f8faee888ffffff366f4f644f002469ff24485f355b422f49016ff9fffffff8a",
  "fcf002f4fef6f6f60ff5900ffc9022ff9122f49666f6f01ff692f2f6f8fafcd8fff5f4f2fff4f6f4900af4",
  "9ffffff412fcb5f315b3f75fbffffff1f355bffffff9f3f7f3f337b1ff1df1f315bffffff1f315f1ff17b3",
  "f337fffffff9fffffff3f7fdff9dbffffffff715bff317bfa2269f3f2ffffffff4aa6480222488f2a5f466",
  "f4dceeeef0a224b1222c822226e03f2682f32ee8ffac8eeff7f4f224fcf624f02226fffffff4f224a43204",
  "80161f8ffffff0d27f80122488f225f01f04999b9dff1204857644cf1344c21ff6f2f226e8ff8c88fff5f4",
  "f204f4f60c8ffffffff2fc941324ag120/77777f55f5fdffffff4df46f45764cdf755f45e44d4ff4cc4f64",
  "4c57644c45744c4ff46e6f666ecfecdccdff7f4f654fffecccffffffffe44c45645e5f33594f62g14/cfba",
  "c8cf224f6f2ffdcfaadc5f33595f2f48cf2a5c4ff368g16/5f4f224f5ff2484f2a49ff22485f2a4a4f2048",
  "4f60f8ffffff4f64fc4f2248cf204f6f644d4fa0dc4f2248ffffff4f205ccff8e86f326ecfafd8cfff5fff",
  "644fff6048ffffffff20484f304a62f4e999f8f9ffffff2af6eb00f2cd8ff0cf8cf8c904f0c922f2eb96f0",
  "c9f3f2ef11f1f92ff3ef8ffac998ffdf4ff0cf4ff0db22f6ebffffc961f0cfdaa8c84fe0f8ffffff48f4c8",
  "c023c9cf20cf40f1c9d13fd94020f85220e84820cd6ff2faffffffcfa8c8c8ffdf6f22ff4f60c85820d9ff",
  "a8f84121cbeb626a2362faffffff2b767a23626eff7f7f27637f23ffea23626a3362fa63fa6ebff2faff62",
  "6fafeaeaabff7fef626f7f737b23e26bff726a6b666a533ac84178f8g12/403ac8cf3acf447ccdc8b8c940",
  "38c8fffffff038cc40f8e87g11/c8ffdf4f38cfff78c8443fcfff38ca4138cac6644cc564fcfffffffc6c4",
  "cc4e64cdf755fd5f55dc464cdc4645cd664fcceecfcc4f46cef667efffdddeeff5fcff64fdfe54cdc64fff",
  "f644cc5644eceaec8c9edg14/e8aec8cfaccfc8ace9ccacc8f8ecc8daacf8c8fcdce8fce8efafeecfacc8e",
  "affffcfefcfefedc8d9bdd9ffacdad9efcadfa8ccg12/0cac4c042a4fff286f04286f0628cc04286c162ff",
  "c04b8fcffffff3f3a6e8fa8ccaeffff4f284f4fec4e04284dffffff6f2a6e43346989ecfbffffff082469a",
  "8aee99f247f01246944f4ed0024f9g12/00f4693fbf7f8facf988ffff4f247f4f6669f8ade9ff2469e9ace",
  "b4fff4899g10/0cff482aff6affff4fffffff08ffc808ff483aff4808ff4c08ff682ffffe8fffcf88ffff4",
  "fff4f4fff680cff49ffff4849ff4a6e6f6e456ffcffffff4fff4df77fddef6f6f66ef6f446fccfffffffe6",
  "f4c5fff5dffffff6f6f6ecfefcccfff5fffffff5f7f5fc56f4dffff4e456f6e4f20ce8f60f8ffffff0f24c",
  "80f22c8cf64df0f20c90f2fd81f31d97f64dc3f31df1ff1f9efaaeeffffff8fffdf4fa0cf4fe0c80f21e9f",
  "fffff5f20da7aa26af36ffaffffff2aa66f322a7abfb3ff22626bffffff22226a32f26a2a2f6e23ff6a2fa",
  "66effffffaaff7f6fa27f6f636a66766fffaaea63226afabfc8g13/a244ff6666cff204g14/2214ff2f058",
  "f33ffdf6ff6cffaeeeffa8f8faff5fff204fffe048f62149ffbf59f3304a4a30484576ffffffff8f345811",
  "335f8f304ff030498230c8f9b9d9f2304a08704c00f0fc3f337f8fb8f8a8ff5fff304fffffff003049fff0",
  "c841344bf22148016ff8ffffff88adc80023f88f21ff62fb6b0021e844654cf2214811f15d01f1683f236e",
  "ffa9caaaff7f4f234fcfe9cc00214bff214a41a3fag120/"]

/-- Packed bitset 46 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask46 : Nat := sunMask% [
  "g120/43684889e8f8g12/016af88f684f0168490168c8016848336a6a236a6e23fa6a2f6a6eafeaea89ff5",
  "f4f684f5f795fffffffff684841684a46644c456ffcg12/66666ecfeccfffffff446fcccceccc56644c446",
  "44cf4ff6cffffffcfecccccff5f4ff44f4f644c44644dff666effffff4221480f61f8ffffff2a276f00234",
  "88f214f0f2149002fc81f3159122ff800214c00f1682f236effa9c888ff5f4f2f4fff654c002149g12/533",
  "15941f0f8ffffff4824484022f8cf204f40204ffffffff8a8c8f2204840204c40f068efaaeecfa8c8c8ff5",
  "f4f204f4f604840f049ff204851f15f5335590164f8ffffff08244888aef89ff55f44644d113fd9ffffff1",
  "224480f244c00f4682f266f8facc888ffffff266f4f644f002449ff24485f355b422f49016ff9fffffff8a",
  "fcf002f4fef6f6f00ff4900ffc9002ff9122f49666f6f00ff692f2f6f8fafc98fff5f4f2fff4f6f49002f4",
  "9ffffff412f4b5f315b1f71fbffffff1f355bffffff9f3f5f3f337b1ff1df1f315bffffff1f315f1ff17b3",
  "f337fffffff9fffff7f3f7fdff9dbffffffff315bff315bf22248f3f2ffffffff0a26480222488f224f466",
  "f4dceeecf02224812224822226e02f2682f226e8ffac8ceff5f4f224f4f624f02224fffffff4f224a43204",
  "80160f8ffffff0924f80122488f204f01f04999b9dff1204857644cf1204c01ff6f2f226e8ff8c88fff5f4",
  "f204f4f6048ffffffff2f4841204ag120/77777f5575fdffffff4df44f45664cdf755f45644d4ff4cc4f64",
  "4c57644c45644c4ff46c6f666ecfeccccdff5f4f644fffecccffffffff644c45644e5f33594f62g14/cfaa",
  "c8cf224f4f2ff9cfaac85f33595f2f484f224c4ff268g16/5f4f224f4ff2484f2249ff22484f224a4f2048",
  "4f60f8ffffff4f64fc4f2248cf204f4f644d4f20c84f2048ffffff4f204ccff8e86f226ecfafc8cfff5fff",
  "644fff6048ffffffff20484f204a42f0c989f8f9ffffff2af6eb00f2c98ff0cf88f8c900f0c922f2eb12f0",
  "c9f2f2ef11f1f92ff2ef8ff8c988ffdf4ff0cf4ff0c922f2ebffffc941f0cfcaa8c84f60f8ffffff48f4c8",
  "4022c8cf20cf40f0c9513fd94020f85220c84020cc6ff2eaffffffcfa8c8c8ffdf6f22ef4f60c84020c9ff",
  "a8f84120ca63626a2362faffffff2b666a23626abf7f7f23626f23ffea23626a3362fa23f26e2ff2faff62",
  "6fafeaeaabff7f6f626f7f737b23626bff626a63626a4238c84178f8g12/403ac8cf38cf447ccdc8b8c840",
  "38c8fffffff038cc40f8e87ffbffffffffc8ffdf4f38cfff78c8403fcfff38c84138cac6644cc564fcffff",
  "fffc644cc4664cdf755fd5755dc464ccc4644cd664fcccecfcc4f46cef666edffdddccff5fcff44fcf644c",
  "c464ffff644cc5644ecaacc8c9ecg14/c8aec8cfaccfc8acc9c8acc8f8acc8daacf8c8fcccc8fce8efaeee",
  "cfacc8eaffffcfafcfcfecc8d9bdd9ffacc8c9afcacea8ccg12/0c2c4c042a4fff284f04284d0428cc0428",
  "4c162ffc0428fcffffff2f2a6e8fa8ccaeff7f4f284f4f6c4c04284dffffff672a6e42246989ecf9ffffff",
  "08246988aee98f246f00246944f4ed0024f9g12/00f4693f377f8face988ff7f4f246f4f6469f8ace9ff24",
  "69c9aceb4fff4899g10/08ff482aff6affff4fffffff08ffc808ff481aff4808ff4c08ff682ffffe8fffcf",
  "88ffff4fff4f4fff4808ff49ffff4849ff4a666f6e456ffcffffff4fff4cf57f5def6f6f666f6f446fccff",
  "fffff66f4c5f7f5dffffff6f6f6ecfefcccfff5fffffff5f7f5f446f4dffff4c456f4e4f20c80f60f8ffff",
  "ff0f24c80f22c8cf64cf0f20c90f2fc81f31d95f64cc1f31dd1ff1f9afaaeeffffff8fffdf4f20cf4f60c8",
  "0f20c9ffffff4f20ca62226af36ffaffffff2a266f22226abf337f22226bffffff22226a32f26a222f6e22",
  "ff6a2f226effffffaaff7f6f226f6f626a66666fffaaea63226afaafc8g13/a244ff6664cff204g14/2204",
  "ff2f048f33ffdf6ff6cffaaeeffa8f8faff5fff204fff6048f22049ff3f59f3204a4230484574ffffffff0",
  "f344811335f8f304ff030490030c8f9b9d9f2304800304c00f0f83f337f8fb8f888ff5fff304fffffff003",
  "049fff04841304af22148016ff8ffffff88adc80023f88f21ff22f36b0021c844654cf2214811f15d00f16",
  "82f236effa9c8aaff7f4f214fcfe9c8002149ff21484121fag120/"]

/-- Packed bitset 47 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask47 : Nat := sunMask% [
  "g123/e6g28/85ffffcfffff8ffffff4ffffe7ffffeeffffb7g10/aefffffdg10/d5g10/8cg35/6ffffefff",
  "ffffff5fffffeffeffefeeffeffeg16/eeg20/5f7g16/b3ffff75g10/77ffffbfffff31fffffdfff43g10/",
  "ebffffeb9fff4f9g11/bfffdg13/7fffd73g15/3f37g14/d75ffff3fffff31fff8befffffffffcffcff6f0",
  "4ffaffeff3fffffffeeffffffff9ffdg10/54ff5f35fffffeffff7fffbf7dffdfeg16/bffffff75fffffff",
  "f53g10/7766fffbfcff1fe7fff3feffffeeff9g13/76ff13f7ffffefffffffff2fffffdg20/5fffff7ff9f",
  "ffff0fffffafffff7ff5ffefffff3ff7g17/dg11/dg14/5fffffff17ffff5g12/5g16/7fffff1ffffff5g1",
  "0/9dffffbg29/ddg10/bfffff7fffaba6g16/77fffffeg23/7ff232effffffff7fe7fff33fffffag17/66f",
  "f33f7g10/6ffffff7ffffdg23/a7ffffcg12/7ffffe6ffffcffffff7g10/aeg16/cg12/effffeg129/5f5f",
  "ffffffffdf5ffff7fffff75fffff4g35/6fffffffffdg13/cg11/cg16/7g17/bfefffbaffffbfffffbafff",
  "fff5fffff4fffbaffffff7g17/dg10/e6fffbbdfffbbdffffefffff0cffff5g11/5g11/84ffff4g12/4g10",
  "/afffff8fffff2eg11/dg10/ccg16/4fff7f7fffdfeg18/dffff2fffcfefffffafff2fffff7f3dffbfafff",
  "7g17/bffdg11/dff7f7ffffffdff5f6fffefedffff4g16/7fcfff74cffdf5ffff7ffffcfffffe74effefcf",
  "ffffeg11/efffdffdg10/ccfff77fffffcfffff5fffffffff776g10/777fff7f6g14/3fffff3ff7ff3f2ff",
  "ffffeg10/eeg26/3f37ffffbeffffefffffbdffffdg16/3fdfffbbg29/ddg23/dg22/9dffffffff6f5cff5",
  "75g10/7f5fffff6fff755ffdfdfff677ffffff5ff675fffefdfff4ff7fff7g25/4ffd7ffffffdfffff5fff",
  "ebecffffdg27/8befffcbcfff8ffcffffffffafefffffcffffffeffffeeg20/dbfdfffbcdffdfffffffcg1",
  "5/dff5fffff4ffffe6ffdfffffffefff4fffff7g26/eg16/c6ffdff5g10/efff7ff7ffffeg11/5ffffffef",
  "fff57ffff5fff4f4fff5g19/d7g10/efffdg13/6effdfffffffeeffdfcfffffffffdg20/efffffefffffff",
  "fcfffffeffefffffeffeffeffcg14/eff9g14/effdffffffffeg130/cffff74g10/75ffff3ffffff4g10/3",
  "g11/75dfffbbfffff9fffffag28/33g135/bffeg16/77fffffeg20/2ff6ff2f77g17/eg22/76ff7f77g14/",
  "ab2g22/3f7fff326fffffffff3afffbfffff6766fffffeff2fbffff33fffffffffbg17/3f37ffffaefffff",
  "ffffbf4fff7g17/3fffff3g11/3fffffff4fff3f4fffffdfffffffff3fefffffeg17/cfffff5fffbfeg127",
  "/"]

/-- Packed bitset 48 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask48 : Nat := sunMask% [
  "g124/7g28/9g11/9ffffff5g47/7g10/9dg153/bfffffb9fffffdfffdg23/df9g51/7ff7g15/77ffff3fff",
  "ffbbg21/7fb7g26/bg19/b7g17/dg29/dg29/dff1ff7fff3g10/9g14/7fff7f7g14/7g26/5ffffffffdfff",
  "ff1fffffbfffff7ff5g11/7g17/dg26/7ffffffff7ffff7g29/7fffffbg71/7ffffff7g16/7g30/7ff33bf",
  "ffffffff7ff7fff33g24/7fff3f7g10/7ffffff7ffffdg23/bfffffdg12/7fffff7ffffdg304/7g23/bbff",
  "ffbffffffbffffff5fffff7g11/7g52/ddffff5g11/5g11/bfffff5g12/5g16/9fffff3g45/7g35/dg11/3",
  "fffff7g11/7g17/bg29/7g13/5g16/7ffffffdfffff5fffffffffdg35/dg25/dfffff7g22/77ffff7f7g14",
  "/3fffff3ff7ff3fbg125/ddg23/dg22/ddg11/dfff7g11/7f5fffff7fffffdffdfffff7ffffffff5g14/7g",
  "32/7fff7g19/dffffdg27/dfffffdfdfffdffdg58/ddg10/dg15/dffffffff5ffffffffdg11/5fffff7g44",
  "/7fffff5g14/7ff7g16/5g11/dfffffffff5f5fff5g19/d7g14/dg300/7ffffffdg22/7g12/9fffffbg28/",
  "7bg156/7g26/3ff7ff3ff7g41/7g45/3f7fffbbg11/bfffffffff77f7ffffffff3fbffff33fffffffffbg1",
  "9/bfffffbg40/bg19/5fffff5fffffdfffffffff3g31/5fffbg129/"]

/-- Packed bitset 49 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask49 : Nat := sunMask% [
  "g268/eg14/7g13/eefffffeg16/eeg20/5g24/75g10/7fffffbg16/63g10/efffffffdfff4f9g11/bfffdg",
  "17/d7g16/bff7g32/ag11/effeff6ff6ffffffff3g32/6ff7ffffffffeg11/dffdfeg33/77g10/7f76ffff",
  "fcff5feffff7feffffeeffdg14/6ff57f7ffffefffffffff2fffffdg20/5ffffffff9fffff2fffffefffff",
  "7ff7g11/7g17/dg26/5fffffff9fffff5g12/5g16/7fffffbffffff5g16/bg29/dg11/bfffffffffbfb7g4",
  "7/7ffbbg10/7ff7fff33fffffbg18/7ff77f7g10/7ffffff7g34/cg12/7ffffe6ffffcffffff7g10/aeg16",
  "/cg12/effffeg250/7g29/bfffffbaffffff7fffff6ffffeffffff7g28/e6fffffffffbbfffffefffff9ff",
  "fff5g29/4g12/6g10/efffff8fffff2g23/ceg16/6fff7fffffdg41/2fffff7g11/7g17/bg29/5fffffeff",
  "fffff5g16/7g10/df5fffffffffcfffffe76effffcg17/efffdg13/cefff7ffffffcfffff7g22/777fff7f",
  "6g14/3fffff3ff7g11/eg10/eeg26/7ff7ffffbeffffeg66/dg46/bdffffffff6ffcff57g11/7f5fffff6g",
  "14/67fffffff5ff67g10/6ff7g29/6ffd7g16/effeg32/9befffffffff8ffeg16/dg11/eeg20/dffffffbe",
  "g27/dffffffff4g16/efff7fffff7g43/c6ffdg13/efff7ff7g16/5ffffffeg41/7g10/eg17/eeg16/efff",
  "ffffffdg35/eg14/efffffeffcg14/eff9g14/effdffffffffeg388/77g29/7ff3f77g41/7ff7ff7g39/7f",
  "7g15/3ag11/6ffffffeffffbffff33g30/7ffffaeg33/3g17/3fffffff5fff3f4fffffdfffffffff3fffff",
  "ffeg17/efffff5fffbfeg127/"]

/-- Packed bitset 50 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask50 : Nat := sunMask% [
  "g153/9g35/bg41/9dg35/7g14/7g59/5g25/dg16/bffffffdfffffdg16/bg12/dg51/3ff7g50/7ff7fffff",
  "fff3g35/7ff7g14/bf7g22/bffffff75g20/7ff7fffffdff1ffffff3g10/9g13/7fff17f7g14/3g26/5fff",
  "fffffdfffff3fffffbfffff7ff5g11/7g17/dg26/5fffffff3fffff5g12/5g16/7fffffbffffff5g46/dg1",
  "7/7fffffb7g47/7fffbbg12/7fff33g23/7ffff7f7g10/7ffffff7ffffdg23/bfffffdg12/7fffff7ffffd",
  "ffffff7g28/dg268/7g43/5fffff7g11/7g41/dg10/bfffff5g23/b7ffff5g12/5g16/9fffff3g12/dg10/",
  "dg21/7g47/3fffff7g11/7g17/bg17/7g11/5g13/5g16/7fffff75fffff5fffffffffdg13/dg21/dg18/7f",
  "fffffdg28/77ffff7f7g14/7fffff3ff7ff7f7g45/bff7ffffbg72/dg47/dffffffff7ffffff7g11/7fdg1",
  "1/dffdfffff7ffffffffdg14/7g35/d7g24/dg27/dg11/dg53/dg11/dg23/dffffffff5fffff7g14/7ffff",
  "f7g43/dfffdffdg14/7ff7g16/5g11/dfffffdfff7g25/d7g14/dg13/7g15/dfdg69/dg17/9g17/dg144/7",
  "5g16/7ffffff5g22/75g11/9fffffbg185/77g26/3ff7ff3f77g40/7fff7ff7g16/3g22/7f7fff337g10/b",
  "g10/77g11/bffff33g30/7ffffbg12/7g27/7g19/5fffff5fffffdfffffffff7g31/5g133/"]

/-- Packed bitset 51 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask51 : Nat := sunMask% [
  "g124/6g40/9ffffff4fffff7g29/dg11/5g10/9cg147/7fffffbg12/dfff4g23/4f9g33/d77g18/7g16/7g",
  "15/afefffffffffeffeff7fb7ffeffeg11/effffffffbg14/6ff7f3ffffffeg11/dffdfeg54/cffdfeffff",
  "ffeffffeeffdg14/effdfffffffefffffffff6fffffdg20/5ffffffffdfffff0fffffafffff7ff5ffeffff",
  "f3ff7g17/dg11/dg14/7ffffffff7ffff7g12/7g16/7fffffbffffff7g64/7fffefe6g16/7g30/7ffbbg10",
  "/7ff7fff33fffffeg18/6ff33f7g10/7ffffff7g34/cg12/7fffff7ffffeffffff7g10/eeg29/effffeg25",
  "0/7g29/bffffffbffffff5fffff5ffffeffffff7g29/efffbbdfffbbdffffefffffefffff5g29/4g12/4g1",
  "0/efffff9fffff3eg23/cg20/7fffffdg41/2fffff7g11/7g17/bg17/7g11/7fffffefefffff5g16/7feg1",
  "0/5fffffffffcffffff7dfffefeg21/dg14/eg10/cfffff7g10/76g10/777fff7f6g14/3g11/7fbffffffe",
  "g38/7f37g10/effffffdffffdg16/3g37/dg23/dg22/ddffffffffefdcff57dg10/7f5fffff6ffffffffdf",
  "dfff7ffffffff5g14/6g32/4ffd7ffffffdfffff7fffefeeffffdg27/cfefffcfdfffcg11/efeg18/eg28/",
  "eg27/dff5fffff4g20/6fffff7g44/6ffdff5g10/efff7ff7g16/5g21/cfdg24/7g14/dg14/eg10/eeffff",
  "efffffffffdg35/dg17/effeffcg17/9g14/effdffffffffeg135/77g10/75ffff7g29/7g12/9fffffbg28",
  "/73g138/eg17/7fffffeg23/6ff3ff7g17/eg23/6ff7ff7g14/efeg22/3f7g26/7ffffffffeff2fbffff33",
  "fffffffffbg17/3fbfffffaeg15/7g17/3g25/5fffff7fffffdfffffffff3fefffffeg17/cfffff5fffbfe",
  "g127/"]

/-- Packed bitset 52 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask52 : Nat := sunMask% [
  "g246/d56g15/ef6f6g13/e7efefffffffdff4efcfff6ff7ff6g17/7fffffffdffdg11/eefffffffef3bcfe",
  "ff5ffffffffeaffffe3afffffffffefaffff6affffff55ffaffffef214ff5f17fef27g12/7fffffffff6d4",
  "g20/bff7febg10/ebffffe6g11/2g11/affeff6ffefffff7ff7g17/eff7fffffffefff6g11/eg14/16cfff",
  "ffffff9bedffbag16/3g13/5cfff264ff5f4ffff2f6ffffffffbg12/6dg11/cffffffffc26fdf85g16/e22",
  "fdfffffffe0ffffa2fffff6ffffd6ffffef6fffffffffaf3g13/dfffffffef7fdg13/c57fffdf7bffbf7ff",
  "fffffffdfffdg16/3ffbffbfffff55g16/37fbf737g19/dff9dg10/ddffffffffbfb7ffbf3fffffffffbbf",
  "dfdfbfdfffffffd7g13/75fdbbbdffffffff7f37fff33g12/7fffffffdf7b5g15/7fdfff395f8ffbffffff",
  "ff9fbfffcf3g12/9g11/c4fdf7ecfff7c4fffff7fef7g13/5g10/8cfffffffffbfffcfff5g127/ddg16/quadGeo6R02PosX_c7",
  "7fffffffffe7eefffffeffffffffd76effff7fffffffffeffefffffffffdg13/eg20/df7b7fff62g14/cff",
  "fefffffffefefffefeaffffffffdfefefffeaffffff6g17/7fffffffdffa6g13/dfff7fcf6dffcf70g29/4",
  "ffefaafffff6ffffffffdf717ffff8ffeff2g38/cf7f6ff3fffff9f8fffffffffafefff7ffcg10/8ffffff",
  "fffafefff6ffcffff6eff5f1g12/dffeffdg10/8dg14/5ffcfffffffdff1ffffffffe9fefff32fffffffff",
  "d1f1fffffffff5f4fff322ffcff0fffff2g18/dfffffffcf78cfffffffffb8ffc56fcfebefffaf62ffffff",
  "fffbffffe36f7g14/3ffeff7f66g10/bfffff2ffffeaeg11/7fffffffff7b7g10/befffffffdbfbffddg17",
  "/bg11/dfeg27/dfbg15/bg13/ag11/affcg125/ceefefc9eg16/effefffffffc9acfffffffff8ffefdaadf",
  "ffffffffcfcefffbg10/eg24/beg26/8fffffc72f6fffffffefefffafafeff7ff6f972fffafbg13/6g19/c",
  "fef6g15/7f7fd77f7g13/dg17/dg33/7fffff7g21/7g21/cffffffbg11/eg22/eeffeffbg10/8fffeffeg1",
  "7/bg10/cg15/eg14/76g16/77fffffffffeeeg16/eefeg13/ef6f6g21/7f7g13/e77g125/bg15/bbbffff3",
  "3fffffffffb3g16/b3f3ffbf3ffff7ffffbfbg23/7bg10/bbfff77ffffbbg48/77ff3f3fffffffff7ff7ff",
  "fbg10/bff7g10/bg15/77g21/8fbedg19/efbeeffffddffff0ffef776ffff0ffbf337g11/7g22/8cfdf7ff",
  "ffa7fffa9efffffffffaaefffff7fffffffffeaffffaaeffffcff5ffa6fdfbfff5fffff7fffff7fffffdff",
  "fff7fffffffffefdg13/efeg123/"]

/-- Packed bitset 53 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask53 : Nat := sunMask% [
  "g247/56g17/7feg14/7ffeg10/eefffff6ff7ff7g28/dg29/5g16/bg11/afffffag17/31fffff5ffffa7g2",
  "2/6g25/7g14/bg17/2g11/affeff6ffeffffffff7g59/deefffffffffdfeg21/7g13/5cfffe64ff5f4ffff",
  "efeg21/edg11/cg15/dg20/dffffffff0fffff2fffffefffff6g32/dg26/dfffffffbffff7g13/dg16/3ff",
  "fffbfffffd7g16/3ffff73g23/bg11/dg11/b7ffff7g27/7g14/7g14/7f37fff33g22/7bg24/5g47/6ffff",
  "fcfffff5fffff7g17/dg29/5g128/dg18/7g10/7eeg22/7g12/efffffffffdg13/eg24/7fff66g18/effff",
  "fffffeffffffeg12/efffeeffffff7g28/eg23/dfffff4g29/4fffffafffffeg11/1fffff8fffff2g42/6f",
  "fffffffdfcg18/cg10/8fffffffffefffffeffcffffeeg17/dg32/dffeg10/5g16/7g10/df5fffffffffdf",
  "effff66fffffcfffff6g18/dg10/cg11/cg16/66fffffffffbffffff7f7g14/3ffeg16/bfffff2g29/bg11",
  "/beg10/bfffdg61/bg15/bg13/bg11/bg132/effdeg28/9acfffffffff8ffeffaag12/dg40/beg34/bf6g1",
  "5/efeff7fffff7ag41/eg19/7fffff7g65/7g27/7g85/effeg17/bg26/eg14/7g18/7g10/eeg16/eeg17/6",
  "feg21/7g167/7g10/7g17/7f7ffff7ffff7g30/7g73/7ff3f3g16/bg24/bg40/bedg21/beeffffdfffff0f",
  "fff776ffff0ffff33g35/8eg14/deg17/7g10/bffffffeffffdff7ffb6fdfffff5g17/dg15/eg141/"]

/-- Packed bitset 54 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask54 : Nat := sunMask% [
  "g247/5g18/7g15/eg11/dffcffcg50/effffffffefffffeg29/efffffffbg15/ef3fffffffffef3g23/7g2",
  "7/ebg11/bfffff7g11/2g11/ag17/7g59/1fefffffffffbfefffbbg16/3g13/dffffb7fffff5ffffbg10/b",
  "g25/cffffffffdfffff8g18/bbfffffffffe8ffffeefffffeffffdfffffeg11/eg42/dffffdffbffbg11/d",
  "g20/3ffbffbfffffdg17/7ffff73g47/bg32/dg32/3ffffbbg22/7g39/dfbg33/df7fffff7g47/bg154/77",
  "g29/7effff7fffffffffeffeg44/dffffffff6g26/efffffeg11/dg65/effdffcff0g29/4ffffbbfffff6f",
  "fffffffdf71fffff8fffff2g51/9g17/7g13/8g27/7f9g45/dg13/1g11/efff37g10/1f1fffffffffdf4ff",
  "ff32fffff9g34/7g11/b8ffff7g123/dg36/dg31/bg41/bg128/cfffffcbg28/cg12/affffdfbg12/dffff",
  "bg36/eg33/77fffffffffefffffafbffff7ffffff3fffeg35/eg23/dg17/dg17/dg61/7g21/dffffffbg11",
  "/eg40/dffffffeg17/bg41/7g17/77g47/7g41/7g148/77g10/7g19/7ffff7ffff7g30/7g17/7g141/cfbe",
  "g20/efbffffffdfffff0ffef77fffff0ffff33g35/cffff7fffffffffa9g10/aaffffff7fffffffffeafff",
  "faafffffcffffff7fffbg179/"]

/-- Packed bitset 55 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask55 : Nat := sunMask% [
  "g282/eg11/dffcffcg59/eg37/bfffffbg15/ef3fffffffffefbg23/7g27/eg11/ebg17/2g11/afffffeg1",
  "1/7g28/eg30/17efffffffffbbeffffbg16/3g13/5ffff36fffff5ffff3g10/bg12/7g12/cffffffffcfff",
  "ff9dg28/e0ffffe6fffffeffffd6ffffef7fffffffffeg25/7g15/cdffffdffbffbf7fffffffffdg20/3ff",
  "bffbfffffdg17/7fffff3g47/bg22/bg24/7g22/33g22/7g27/8g47/dg17/eg41/cg151/7fffffffffe7fe",
  "g22/7fffffffffeffeg44/dfffffff76g26/efffffeg11/dg59/dfffffeffdffcff4g29/4ffeffbfffff6f",
  "fffffffdff1fffff8fffff2g51/9g31/8fffffffffafffffeg13/9g15/eg29/dg13/5g16/7g10/df5fffff",
  "ffffdfeffff76fffff4fffff6g28/7g12/cg27/bffffff7g16/3fffff7f6g11/bfffff6fffffeg22/7g12/",
  "bffffffffdg68/bg15/bg25/bg128/cfffffc9g28/c9bcfffffffff8fffffabg12/dg15/eg25/eg34/bfff",
  "ffffffefffffeffffff7fffff7bg39/eg23/dg17/dg17/dg61/7g21/dffffffbg52/dffffffeg17/bg10/e",
  "g30/7g18/7fffffffffeeg34/ef7g23/7g15/eg151/7g10/7g17/7f7ffff7ffff7g30/7g72/7fffff7g80/",
  "efbeg20/efbffffffdfffff0ffef77fffff0ffff33g35/cg14/a9g10/aaffffff7fffffffffeeffffaafff",
  "ffcfffffa7g57/eg125/"]

/-- Packed bitset 56 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask56 : Nat := sunMask% [
  "g247/56g17/7g17/eg12/cfffffffff7g61/5g16/bg16/6affffff5g10/21fff5f9ffff6g23/6g40/bg17/",
  "2g11/bg17/7g59/decfffffffffdfeg21/7g13/5fffff7fffff5ffffeg23/eg12/cg10/7g23/7g10/0ffff",
  "f2g18/6g11/3g23/7g16/d7fffff7bffff7g30/3fffffbfffffdg17/7ffff73g47/bg33/7g18/bg10/7f3f",
  "fffbbg22/7g17/7g269/7g10/7eeg22/7g12/eg46/7bffff66g28/efffffebg10/efffffeag59/dfffff4g",
  "29/4fffffbfffff6g11/1fffff8fffff2g51/dg31/8g23/efff7g47/dg13/5fffffffff9feffff7g10/1f1",
  "fffffffff5f6ffff22fffff8g34/7g11/b8ffff6g126/bfffdg29/dg31/bg41/bg130/effffdeg29/eg10/",
  "dffffffeg12/cg41/eg34/bg17/affff7ffffffag41/eg23/7g95/7g88/eg17/bg41/7eg17/7g10/eeg17/",
  "eg17/6g167/bg23/3g10/3g19/3ffff3ffff7ffffffbg23/7g17/7g143/bg23/bffffffdfffff0ffff77ff",
  "fff0ffff33g35/8ffff7fffff7ffffdeg17/7g10/bffffffeffffdffffff6g41/eg17/eg123/"]

/-- Packed bitset 57 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask57 : Nat := sunMask% [
  "g120/dffdcf8ffcg14/cfffffffecffafeag12/efffeeffffeeeffffbfffffbffafeaef8fffdg10/bg11/8",
  "efffffffd7f56fefeg15/efef6ffffefffffffff7g13/6efcfff6ffdg10/effeefeg18/5g16/efffcfbf75",
  "ffffffffbf3fffefafffff75ffffabffbf2fffbfffffffafffef754ffff57fefa76fffebefafffdg10/7ff",
  "ff7f7g14/3ff7feg12/bffffeg12/ag11/affeff6ff6ffffffff3g10/efffeffeg10/effffff7ff7g13/db",
  "f5dfd166g14/cfaffffff55ffffffff7g10/d7f54fcf674ff1f4ffef2fefffeeefe9g13/4fff57f7ffffcf",
  "fffffffc2ffff9deg10/bbfdfef2f5fff6fffe8ffffb2ffffdefffff2ff5fef6fffffff7fffff7fefefdfe",
  "fffdfffffffeg17/c5ffffdff1ffbf75g10/7f5fffffffffbfffffb3ffbffbffdfff7fffffffdf75dffff3",
  "fffff37fffffff9g11/dff9g11/bfffff77ffbfb6g19/dfafcfffffffffefffffffffdfff6g14/3f37fff3",
  "2effffag14/dff2ffd77f7fffffffdff7fffffd6f8ffdg14/cffffffffaff8ff8g12/6fdffe4ffffc5ffff",
  "f7fefff6feffeef8fffdg10/8g14/cfff5g127/dffdg14/cf7fcffffddfcfecfffffeg16/7fffffffffeff",
  "eefffffffcg14/cg10/edefffffdfffffffff66g14/cfffeffff7ffefeffffffeffdfff7fdfff6fff7efff",
  "fff7g28/6ffdf7f7g11/effff1ffdff4g23/a6ffff4ffffffffdfff6g10/77ffff8fffff26g22/cg11/cef",
  "fff7effbffffb9fcg14/efffcffffadfaff8fffffffffaffeffeffcffffeeffff9ffefffffafffcffag10/",
  "eg17/edfdffdeffcfcfe5g14/cf6fffff64ffccf5fffffffffcfffffe66efcff4fffff6ffffffffefeeefc",
  "cffdfffffffcff6ffdf7fffffecffffffffebf7g14/bb777fff7f7fffffffffe3ffb3fffff7ff6fffffffe",
  "fff6ffff6ffffeeefffffffeg14/3fff7ff7ffffbeg13/dg26/bdg29/dg20/bg13/bg11/bffdfffdff6ffc",
  "ff57g11/7fdfffffcfff7fdffdfffff66g10/66g10/6g17/eg17/d7g13/cfceffefc9eg25/efc9acffffff",
  "fff8ffeffaag12/dg14/eeg16/ddffffffeeg27/dfdffefefefffefeffffffff7eefff7ffeff7eg27/eg11",
  "/effcfffdg14/efd7ff7fefeeg11/5ffefefefffecffcg30/ef77fffff7fffecffceg10/eff6g20/cfffff",
  "f9g16/efffeg14/eg16/cfffeffcg10/efffef88g10/cfffffddffffffffeg14/7g18/7fffff6fefeeefff",
  "ff7g10/e6g15/ef6f6fefffefeg18/7ff7fffffefe7g245/affeg14/bf57fffffeffff1g15/2ff6ff2f37g",
  "17/effff9fffeg13/1fff7ff7g39/7fdfff36cfffffffff3ag10/70ffef75cffff0ffff33ffaff8ffag21/",
  "dffffcefffffcffaff5f89efffffffffbbffffdf7fffff6fffeeffffba6ffffcff6fff6f4fffff5ff9ff7f",
  "ff6fffffefcfag18/dff5fffffefeg125/"]

/-- Packed bitset 58 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask58 : Nat := sunMask% [
  "g120/dffdcf8ffcg14/cfffffffecffafeag12/efffeeffffeeeffffbfffffbffafeaef8fffdg10/bg11/8",
  "efffffffd7f56fefeg15/efef6ffffefffffffff7g13/66fcfff6ffdg10/effeefeg18/5g16/efff4fbf75",
  "ffffffffbf3fffefafffff75ffffabffbf2fffbfffffff2fffef754ffff57fef276fffebefafffdg10/7ff",
  "ff7f7g14/3ff7feg12/bffffeg12/ag11/affeff6ff6ffffffff3g10/efffeffeg10/effffff7ff7g13/db",
  "f55fd166g14/cfaffffff55ffffffff3g10/d7f54fcf674ff1f4ffef2f6fffeeefe9g13/4fff57f7ffffcf",
  "fffffffc2ffff99eg10/bbfdfef2f5fff6fffe8ffffb2ffffdefffff2ff5fef6fffffff7fffff7fefefdfe",
  "fffdfffffffeg17/c5ffffdff1ffbf75ffffffffbf7f5fffffffffbfffffb3ffbffbffdfff7fffffffdf75",
  "5ffff37ffff37fffffff9g11/dff9g11/bfffff77ffbf36g19/dfafcfffffffffefffffffffdfff6g14/3f",
  "37fff32effffag14/dff2ffd77f7fffffffdff7fffffd6f8ffdg14/cffffffffaff8ff8g12/6fdffe4ffff",
  "c5fffff7fefff6feffeef8fffdg10/8g14/cfff5g127/dffdg14/cf7fcffffddfcfecfffffeg16/7ffffff",
  "fffeffeefffffffcg14/cg10/edefffffdfffffffff66g14/cfffefff77ffefeffffffeffdfff7fdfff6ff",
  "f7effffff7g28/6ffdf7f7g11/effff1ffdff4g23/26ffff4ffffffffdfff6g10/77ffff8fffff26g22/cg",
  "11/ceffff76ffbffffb9fcg14/efffcffffadfaff8ffffffffbaffeffeffcffffeeffff9ffefffffafffcf",
  "bag10/eg17/edfdffdeffcfcfe5g14/cf6fffff64ffccf5fffffffffcfffffe66efcff4fffff6ffffffffe",
  "feeefccffdfffffffcff6ffdf7fffffecffffffffebf7g14/bb777fff7f7fffffffffe3ffb3ffffb3ff6ff",
  "fffffefff6ffff6ffffeeefffffffag14/3fff7ff7ffffbeg13/dg26/bdg29/dg20/bg13/bg11/bffdfffd",
  "ff6ffcff57g11/7fdfffffcfff7fdffdfffff66g10/66g10/6g17/eg17/d7g13/cfceffefc9eg25/efc9ac",
  "fffffffff8ffeffaag12/dg14/eeg16/ddffffffeeg27/dfdffefefefffefeffffffff7eefff7ffeff7eg2",
  "7/eg11/effcfff5g14/efd7ff7fefeeg10/75ffefefefffecffcffffff7g23/6f77fffff7fffecffceg10/",
  "eff6g20/cffffff9g16/efffeg14/eg16/cfffeffcg10/efffef88g10/cfffffddffffffffeg14/7g14/7f",
  "ff7fffff6f6feeefffff7g10/e6g15/ef6f6fefffefeg18/7ff7fffffefe7g245/affeg14/bf57fffffeff",
  "ff1g15/2ff6ff2f37g17/effff9fffeg13/1fff7ff7g39/7fdfff36cfffffffbf3ag10/70ffef75cffff0f",
  "fff33ffaff8ffag21/dffffcefffffcffaff5f896fffffffffbbffffdf7fffff6fffeaffffba6ffffcff6f",
  "ff6f4fffff5ff9ff7fff6fffffefcfag18/dff5fffffefeg125/"]

/-- Packed bitset 59 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask59 : Nat := sunMask% [
  "g153/dg35/bg11/bffffffdg22/9g36/7g14/7g59/5g24/7g11/7fffffbffffffdg10/3g11/bffffffdfff",
  "ffdg11/bg17/7ffff7g16/3ff7g44/bfffff7ff7ffffffff3g35/7ff7g14/bf7dff577g16/bfffffffdfff",
  "fffff7g11/7ff7fffffdff1ffffff3g10/9g13/7fff57f7g14/3fffffdg20/5ffffffffdfffff3g11/3ff5",
  "g11/7g11/dfffffdg26/5fffffff1fffff5g12/5g16/7fffffbffffff7g16/bg29/dg23/b7g47/7g17/7ff",
  "f33fffffbg17/7ffff7f7g10/7ffffff7g47/7fffff7g11/7g47/7g130/dg16/7ffffffdfffffdg59/dg11",
  "/dg16/7g43/7fffff7g11/7g52/1fffff5g23/b7ffff5g12/7g16/9fffff3g51/dg41/bg35/bg29/dg13/5",
  "g16/7fffff75fffff5fffffffffdffffff77fffffdg21/dg18/7ffffffdg28/777fff7f7g14/7fffff7ff7",
  "g50/7ff7ffffbg41/bg77/bfffffffff7ffdff57g13/dg11/dffffffff77g10/77g10/7g35/d7g13/dg38/",
  "9bdfffffffff9fffffbbg12/dg33/dg35/dg29/7fffff7g43/dg21/7ff7g16/5g11/dg36/7g10/dg17/7g2",
  "7/dg59/dg17/9g17/dg397/77g26/3ff7ff3f77g40/7fff7ff7g39/7fffff37g10/3bg10/77g11/bffff33",
  "g45/bff5ffdg24/7g11/7ffffdff7fffff5fffffdff9ffffff7g28/dff5g133/"]

/-- Packed bitset 60 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask60 : Nat := sunMask% [
  "g273/efffffffff7g13/6ffcg59/eg25/bg11/bfffbfbfffbfffffffbfffeg11/efbg51/eg12/bg17/ag11",
  "/afffff6g11/3g28/eg26/5fff176g16/bffffffdfffffffff7g13/5fffff7fffff6ffff3g10/9g25/cfff",
  "fffffcfffff9dg11/bbg11/7fffe8fffff6ffffdefffff6ffffef7g33/eg17/cdfffffff9ffbf7g23/bfff",
  "ffb3ffbffbffdg20/3fffff3g23/bg11/bg11/bg22/bg40/bf3ffff33g23/bg26/cg29/cg35/eg41/cg131",
  "/dffdg16/7ffffffdffeffefffffeg16/7fffffffffeffeg23/eg28/76g23/7ffeffffffffeffdfffffdff",
  "fffff7g60/1ffdff4g23/bfffff4ffffffffdg14/7fffff8fffff2g35/cg134/dff5g16/7fffff74ffdcf5",
  "fffffffffcfffffe76ffcff4fffff6g26/cffeg11/cffffffffeg18/bffffff7g12/3fff3fffff7g19/6ff",
  "fffeg35/bg41/bg51/bg13/bg11/bg128/cfffffc9g28/c9bcfffffffff8fffffabg12/dg15/eg25/eg57/",
  "7fffff7g40/eg23/dg35/dg83/dffffffbg59/eg17/bg10/cg49/7fffffffffeeg34/ef7g318/7g21/af3g",
  "41/bg64/bag11/0ffef75fffff0ffff33g35/cg14/a9g10/bbffffff7fffff7fffeeffffbafffffcffffff",
  "7g10/bffffff7g39/eg125/"]

/-- Packed bitset 61 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask61 : Nat := sunMask% [
  "g126/8ffcg23/dg23/efffffefffffbfffffbffbfffff8g14/bg11/cffffffffdff5g29/efffffffff7g13",
  "/6ffeg23/eg18/5g16/eg25/bg21/bfffffffbfffeg23/eg19/7g52/ag11/afffff6g11/3g17/eg10/efff",
  "fff7g19/7fff176g16/bg16/7g11/7fffffff7fff1ffffff3g10/9g13/7fff57ffffffeffffffffcfffff9",
  "dg24/7fffe9fffff6ffffdefffff6ffffeg23/eg11/eg17/c5fffffff9ffbg32/3fffffbffdg11/dff5fff",
  "ffbg14/9g14/bg11/bg11/bg22/bg42/bffff33g23/3ffff7g21/cg29/cg35/eg11/cg29/cg131/dffdg23",
  "/dffcffcfffffeg26/effeffffffffcg14/eg28/76g23/7ffeffffffffeffdfffffdg47/df7g18/1ffdff4",
  "g23/bfffff4g23/7fffff8fffff2g35/cg134/cff5g16/7fffff74ffcdf5fffffffffcfffffe76ffcff4ff",
  "fffeg26/cffeg11/cg11/7g22/7g12/3fffffffff7g25/effffffffeg18/7fffffffbg41/bg77/bg15/77g",
  "34/7g11/67g10/7g17/eg18/7g15/cfffffcbg28/c9bcfffffffff8fffffbbg12/dg14/eeg16/ddfffffff",
  "eg57/7fffff7g28/eg35/dg83/dg35/dffffffbg35/eg23/eg16/9bg10/cfffffdg43/7fffff7g39/ef7ff",
  "fffffffeg18/7g11/7g293/2fffffaf7g41/7fff7g42/7fffff36g10/bag10/74ffeffffffff8ffff33fff",
  "fffffeg26/cg15/9g24/7fffeefffffafffffdg17/9ffffff7fffffffffeg18/dg10/eg125/"]

/-- Packed bitset 62 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask62 : Nat := sunMask% [
  "g268/6ffffefffffffff7g13/6efffff6g38/5g24/75g16/bffffffdg10/3g11/bfffff75fffff5ffffbff",
  "ffffbg39/bff7g32/ag11/affeff6ff6ffffffff3g35/7ff7g14/bf7dff576g16/bg16/7g11/7f74fff774",
  "ff1f6ffff3feffffffff9g17/57f7ffffefffffffff2fffffdg20/dffffffff9fffff2fffffefffff7ffdg",
  "29/dg26/5fffffff1g18/dfffffffffbfffffb7fffffbffffff7g16/3g29/bg11/bfffffffffbfb7g21/bf",
  "dg23/7g14/7f77fff33fffffbg17/bfff77f7g17/7g47/7fffff6fffff7fffff7fffffeg41/7g130/dg16/",
  "7ffffffdfffffcg22/7g12/eg23/cg28/76g18/effff7g11/effffff7fffff6fff7fffffff7g28/eg23/1f",
  "ffff4g23/a6ffff4g23/7fffff8fffff2g42/effbfffffdg41/afffffeg29/bg29/dfffffefffffff5g16/",
  "7fffff74fffdf5fffffffffcfffffe76effff4fffff6g29/effff7ffffffcfffffffffbg24/7f7g14/3fff",
  "ff7ff7g22/eeg26/7ff7ffffbeg40/bg51/bg25/bffffffdg122/effeffdg29/9bcfffffffff8ffeffbbg1",
  "2/dg33/dfffffffeg27/dffffffffefffffeg14/7fffff7g47/dg14/eff7ff7g65/7g56/dg35/eg20/effc",
  "g17/9g26/eg14/7g18/7fffffffeffeffffff7g10/eg18/7feg26/7ffffffffeff7g296/7ff3f77g44/7ff",
  "7g39/7fdg15/3ag11/0ffff75cffff0ffff33fffff9g24/dffffceffffffffbfffffdg18/7fffff7g16/df",
  "f6fff7f4fffff5ff9ffffff7fffffffdg20/dff5fffffeg127/"]

/-- Packed bitset 63 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask63 : Nat := sunMask% [
  "g247/76ffcg14/7eeg14/66feefefeeef666eff4e64df6ff6effffffffeeccffff5fffffffffecddf5f5dg",
  "16/bffff65fffffffffa37ffffb3g10/bdfff22fffff79fffafffff121fff1f1ffffe7ffffe9fff9g12/65",
  "fff9f1g15/3fd5g14/8f4cffff6f9fffffff1fdfffffffff8fcc9f2f44ff0fffff0f4e8g10/ddf9ff5ffff",
  "ccfffff4ff5f5ffffffcg14/decfdfffffffdf44ffffefdfffffffffdfdf7g11/7e44fffe44ff5f4ffffe6",
  "efffeeedg14/e54ff5ff7ffffcfffff7fff23ffff5g18/3f4ffffffff1fffff2ffeffafffff26f4ff66fff",
  "f1ff6fff2feg11/5fffffffff6fdff7ff7ffffffff57fffff39dfff75g10/775g15/33fbfffbfffff95bg1",
  "5/1ffff33g18/7ffff9dbfffffffff9dfff77fffbfb7g14/bb759g13/77ffdffffffff7b5bffbfdfffffff",
  "f3f379ff33fffffbf9ffff7fffffdfff735ff3f77fffffffff7ffff3ff7g14/dfff9fff27g10/1fbfbfbff",
  "f1f868f7f46ff1f47df9ff6g10/8e8ffff7ffff66ffff0f8g10/eff5f6feg121/77ffff5f5fdfffffffff6",
  "ffff7efefffffff7f5fdg19/575fdfffffefffefffffffdg17/dfffffffffcg10/3b7fff66g16/baefffff",
  "ffff3fffffaaffff7b5fff2f4fffeafffff36g17/5ffff76ffff24fffffdfffbacffffefffffafffff4g13",
  "/dg15/5fffffafefffae8fffffffff0fdfff8f8fff2fefffff8ffff7ffff5effff468g15/6fef7fffffdfc",
  "fdfffffffeffebfffecdfffffffff9f9fffffff6fafbf6f8cff7feeff7fffdfffbeffffbcffdffdfffffef",
  "fffcdbg13/dfefffbacdffff5fffffffff9f4ffff3g10/1f5fffffffff17efff764eff9fceg15/ecfff9ff",
  "dfffffffffeccffff5ffffbcfff76ffffbeeffff66fefffffffb777bff7a6efffffff77ffff3ffeaffffff",
  "fffafff3ff6ffff2faffffffffeeeeffff7ffff66ffffbfbf3f37ffffaefff6efef33afff57efcg15/af8f",
  "ffffff77ffffbfeg15/57ffdf3fafag13/9g13/bf9ffffffffbaffff7ffef66dcff575fdfffffffe6d5dff",
  "f76dfffffffffdfdf66feffc7d5df665fffffffff4f56dg16/5ffff7ffffe54dfdfdg15/eeeeffdedg19/d",
  "fffffffdfdfdfefefefcfceefeecfffcfcfffffcffffefeefffcecg10/efffffeefdfdfffffeg27/cad4ff",
  "fba4g15/aaeffef8fffeag17/bbffffe9cg10/e5fffec4ffdfdg11/efff33d7ffffefffffffffa3469ffbe",
  "edffffffff3ff9fefeeg22/77bffbffffffcfffbfffffff67fff766bffffffffbdfffffeffffff6ffdg14/",
  "edg19/affeeg13/8ff6df8ff6cfffffeffffeff9g14/effdff7fffffeffdfffefe7feffdeffcg10/dfff7f",
  "ddg14/6feefffffffeefcfffffddffffffff6fefffefccffffdfffffffff7fdff5ffdfffffcff57ffffff9",
  "dfff75g10/75d9ff73fbffffffff71f9ff7ffbffffffff75dfff71dffff1f9fffbg12/dffff7dffff9d9ff",
  "f1g16/bffff77g10/bb7ffff3bfbfffffff373fbg13/3f3ffff7ffff7fffbffbg10/bfffffff7ffff73fbf",
  "fffffffbffff777fffbbg16/b377g27/7b7ff3f37ff77ffff7ff7fffbffffffbfbffff7ffff77ffffbfbf7",
  "f37ffffffff777g22/bddfff335ffffffff1fff9f23eebf9f9d9f2f0fff8704df0f0ffff33g17/44ffffff",
  "ff9f15ffff8cfffffffff2fffff6g17/3ff8g11/bff2ffaffff5fff6f5fffff5ffffff9ffaffeffefdafff",
  "f7fffffffffefdcffff5fffbfdfffeffeg120/"]

/-- Packed bitset 64 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask64 : Nat := sunMask% [
  "g363/bffff7g10/e7fffffbg12/dfff22g10/bfffffbbbfff1f1g10/effffbg13/7fffdf7g15/bff7g14/c",
  "f5cg14/dg11/8ffcff3fd5ffafffff3g17/9ffdg11/4ff5f7ffffffeg14/deefffffffffdfeg36/dfffefc",
  "ffdfeffffefeffffeg18/effdfffffffefffffffff2fffff5g20/5ffffffffdfffff2fffffafffff7ff5ff",
  "efffff3ff7g17/dg11/dg14/7ffffff7bffff77g29/7fffffbffffff7g16/7ffff7g24/bg11/bfffff7g12",
  "6/7g47/7fffff7ffffeffffff7g10/eg17/ag12/effffeg129/5f5g11/6ffff7g12/5g35/eg35/dg16/6g2",
  "9/bfffffabffffff5fffff5ffffaffffff7g17/dg10/acfffffdfffbbfffffefffffefffff4g29/5g12/eg",
  "10/efffff9fffff2g23/e6g20/7fffffdfeg18/dg20/7fffff7fbdffffffff7g20/dg11/dg21/ecdffff5g",
  "16/7g10/df5fffffffffdffffff7dfffffeg21/dffdg10/ecffff7fffffcg16/66g10/777fff7f6g14/3g1",
  "3/bffffffeffff2g33/7f37ffffafffffeffff3bfff7g35/bg23/3fbg15/9g25/bfffffffffefdcff57dff",
  "fffffffe6f5fffff6g10/dfff66ffffcff5ff77g10/4f77g28/74ffdg17/eeeeffdedg27/dfffffefefffd",
  "ffeffffffffefefffffcffffefeffffeg21/dfffffffeg27/cff4fffff4g16/efffeg49/e6ffdg13/efff3",
  "ff7ffffefffffffffef46fffffeg14/efeg23/77g28/6eg16/effffffeffdg14/eg38/effeff8g17/9g14/",
  "effdffffffffeg268/7ffff3g10/bg17/3g11/7g17/bg13/3g10/bffff7f7g148/7f7ffffffffbffffff7e",
  "fffffffff3fffffaffeff2f3ffff73g27/bf3fffffaefffffffff2fffff6g17/3g17/2fffffff5fff7f7ff",
  "fffdfffffffffefffffeg19/dfffff5fffbg129/"]

/-- Packed bitset 65 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask65 : Nat := sunMask% [
  "g247/76g18/eg15/76g11/6efffffe7ff7ff7g17/7g14/7g19/bffffe5fffffffffefffffff7g10/bffff6",
  "2ffffffdfffaffffff23fff5f1g11/bfff9g12/6ffff9g17/bff7g14/bg17/7g11/bfffff2g11/7g20/7g1",
  "1/7ff7g23/decfffffffffdfedffffeg15/7g13/5dfffe65ffdf5g28/eg12/cfffffffff27ffff5g20/dff",
  "ffffff5fffff2fffffbfffff6ffffff6g25/dfffffffff7fdg14/57fffff7bffff7g13/dg16/3fffffbfff",
  "ffd5g16/1fffff3g35/dfffffffffbfb7g14/bbfdg14/7g14/5fffbfdffffffff7f37g17/7fffffffff7f5",
  "ff3ff7fffffffff7fffffff7g22/eg11/dg11/c7ffffefffffe7g16/dffffff7g28/eg129/7g29/7g24/7g",
  "12/eg46/7b7fff66g34/eg11/7fffffeaffffff7g17/7g11/7g16/eg11/5g29/5fffffbg17/bfffff9ffff",
  "f3g24/7g16/7fff7fffffdg19/edg10/9g11/efff7ffdffffefff7g13/bdfffffdg11/dg14/dfeg11/5fff",
  "ffffff9feg15/1f5fffffffff5fefff766fffffeg17/dffffffdg11/dfffffffffbcfff76g124/bfbfffdg",
  "61/bg41/bg129/eeffffdeg40/dfffffeeg12/cg11/dg21/dfffffffeg27/cffffffff7g15/bg10/ebg46/",
  "dg18/7f7g33/bg31/7g27/7g11/bg16/dg35/eg23/cg17/9g35/e7ffffdeg13/dfffffdg15/7g10/eefdg2",
  "3/dfffffdfffffffff7fdff5ffdffffffff57g125/bffff77g10/bbg16/3g17/3f3ffff7ffff7g17/bg12/",
  "7g11/bffff777g142/bfdg20/23efff9fddff2f0ffff767ff6f0fffff3g30/5ffff8g10/2fffffeg35/aff",
  "fffff5fff6fffffff5g17/dfffff7fffffffffefdfffff5fffbfffffeg123/"]

/-- Packed bitset 66 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask66 : Nat := sunMask% [
  "g247/76g17/7feg14/77g11/66efffff6g34/dfff5g19/bffff75fffffffffaffffffbg11/bffff22g10/a",
  "ffffff31fff1f1ffffeffffffbfff9g13/dfffdg17/bff7g14/bfeeg14/bg11/affeff6f66ffffffff3f7g",
  "30/6ff7ffffffffeg14/deefffffffffdfeg21/7g11/7f74fffe74ff5f6ffffefeg26/5ff7ffffefffffff",
  "ff2fffffdg20/5ffffffff9fffff2fffffefffff7ff7ffffffff3ff7g17/dg11/dg14/5ffffff39ffff7g1",
  "3/dg15/b3fffffbffffff5g16/3ffff7bg23/9dg10/dfffffffffbfb7g47/5fffbfdffffffff7f77fff33f",
  "ffffbg17/b5ff7ff7g17/7g34/9g12/7ffffe6ffffc7fffff7g10/9g17/8g17/eg129/5fdg11/effff7g12",
  "/dg22/7g12/eg35/dg16/67g18/eg16/ag12/6fffeaffffff7g28/a6g10/bfffffeg11/4g29/5fffffafff",
  "fffeg10/1fffff8fffff2g23/ceg16/6fff7fffffdfcg18/cg10/9fffffffff6fffff6ffcffffeeff7g13/",
  "bdfffffdg10/cdg14/dffffffefdffff5g16/7g10/df5fffffffffdffffff64effffcg21/dffdg10/ccg10",
  "/cfffffffffbefffff66fffffffffbffffff7f6g14/3g25/2g29/bfff7ff7ffffbeffffffff3fbfff5g59/",
  "7fbg15/9g25/bfffffffff67dcff575fffffffffeefdfffff6g10/dfff66ffffcff5ff665fffffffff5f77",
  "g28/d4ffdg17/eefeffdeg28/dg11/cffeg16/cg33/dfffffffeg27/cffefffbf6g15/effffeffffffbg17",
  "/bg25/6ffdg17/77f7g23/eg41/7g29/eg26/dg14/eg20/eg20/eff8g17/9g14/effdffffffffeg266/bbf",
  "ffff3g10/bg17/3f3ffff7ffff7ffffffbg10/bg13/bg10/bffff7f7fffbbg16/bbg31/7ff3f77g15/bfff",
  "fffbg17/bfff7ff7g33/bfffff7f7g15/3eg11/2ffff776ffff3ffff33g30/7ffffaefffffffff2fffffeg",
  "17/3g17/afffffff5fff6f5fffff5fffffffffafffffffdg17/dfffff5fffbg129/"]

/-- Packed bitset 67 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask67 : Nat := sunMask% [
  "g363/bg15/eg18/bffff66ffffff9fffaffffff23fff1f1g15/9g12/67fffdfdg15/3fd5g14/8fdcffff6f",
  "9fffffffdfdfffffffff9fce9f2f44ff2fffff0fce8g13/9fffffffccfffff4ff5f5ffffffeg14/dfefdff",
  "fffffdfefffffefdg11/dg20/eecg10/eeg26/dfffffffefffffffff2fffff5g20/4ffffffffdfffff6ffe",
  "ffbfffff66f6fff6ffff1ff6fffffeg11/dfffffffff6fdff7ff7ffffffff77fffff7bffff7g29/73fffff",
  "bfffffb7bg15/7fffffbg23/bg11/bffff7g124/3ff7g14/dfff9fff6g21/1fd79fff4eff5f67dfbff6g12",
  "/bg15/6g12/effff6feg122/7ffffdfffdg15/efefffffffff7fdg29/efffeg46/7b7fff76g28/7fffffef",
  "fffffbffffff6fffeaffffff6g23/effff26g16/eg11/5g29/5fffffbfefffbeg12/dfff9f9fff3fefffff",
  "bfffffffff5effff76g28/cfdg10/ebfffecdfffffffff9fdfffffffffafbfffccffffeeffffffdfffbeg1",
  "1/dfffffefffffdg20/bacdffff5fffffffff9fcg15/9f5fffffffff1fffff766eff9feg21/9ffdfffffff",
  "ffeecffff5ffffbcfff76g125/bbg23/bfdffffffff7g72/bffff7ffffeedeff57dfdfffffffeedfdfff7e",
  "dfffffffffdfdf66feffdfd7df667fffffffffdf5fdg27/76ffdfdg15/eeeeffdg21/dg11/dfefefefdffe",
  "eg15/cffffffeeg22/effdfdfffffeg27/ebfcfffff4g17/efffffffffbg37/5ffffffffdg18/3g16/bbff",
  "9fffffdg41/bg26/7g11/bg13/6ffdg14/eg20/effeeg19/8ff6g14/9g14/effdff7fffffeffffffeg123/",
  "dffff77g11/dd9fff7fbffffffff77fdff7ffbffffffff75ffff77dffffdf9g16/dg11/dffff5g16/bffff",
  "77g10/bbffffffbfbfffffffbg17/3f3ffff7ffff7fffbg13/bfffffff7ffff73g10/bffff777g149/bfff",
  "ffffffbfffffefeeffbfbfffafefffeffeffffbfffffbg17/eeg10/bfffffaefffffffff2g26/8g14/6fff",
  "ffff5fff7f7fffff5ffffffdfffffefffffbg14/efdfffff5fffbfffffeg123/"]

/-- Packed bitset 68 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask68 : Nat := sunMask% [
  "2f40022f7232ffffff0f42208ffa88g18/1f5951g12/dffddd5ff002fffafa0f4800ffffff4ff0341f430f",
  "fff420bfffbbbf3f1f3fff3fffffff1f1f3f9fff1f9fdf9fdf9fffdf5fdf3f3f3f1f9f1f3f1f1f5fff5f5f",
  "ffffdfffff5f5f5f5fff5f5fff3fff1f1f1f1f3fbfffbf3f13133f1131ffffffff31319ff3159fd99fffff",
  "ff1f51913f3b339f11113f135fdffddd7ff113dfddfd1ffd115f575d5ff1351f151fdf5575bfbbbb2f528f",
  "ff12afffffff2f82af8fffcfcfcfcf5f17ff2fc28f9f1bdf8f128f4f46cf4ff7cf4ff28f8f8aff0f0acf6f",
  "f6ef5ff2af2f039f5f4fefafabaf3ff3087ff339ffffff0fff288ff2ff9ffa8f5ff3ffaff2aa1ffb190ff6",
  "082ffaff5fff5d7ff22a8ffafc0ffa685ff75f4ff22c0ff30f1ff628affbafffc8cfffd8e8ffffffffc8ef",
  "fffac8fff9ffffddfdffc8c8fffbfbffd9f9ffcecg10/8caffc8f8ffeaeafffffffff8ecffc9cffffce8ff",
  "ffffff08042f1820ffffff0f8f2faffa898fc8ff5f13f16f44c59f9f990f02000f321f4ff44c4ff202ffff",
  "ff0f0c004f545c6ff1240f010f1f0420ffffff6f3a226f3a23g12/effa2aeffbaf7f3bf36f7aa27f3f336f",
  "fa236f3b2f6ffe666ffaf2fffefeffbeae7f7fff6ffa266f3f2fff3e22efbbag121/2ffa002f3a23ffffff",
  "0f2820fffa10ffeaaf5f1ff18f48807f3b330f08f00f0a0fcffc4f4fff028fa8f8ff19115f5ddd4ff8a48f",
  "898f1f2f2fafababaf08802ffe21ffffff0f0820ffffff8fc88fdf99f10f48f41f1f114f0812ffffff4ffc",
  "6f4ff8ff8f8af80f0c004f5c4c4ff8242f2b2fffffffbfbbbb6ff4c4fffdfdffffff4ff564dff664cffccf",
  "5ff5f74ffcd45ffd554ff445cff64f4ff4544ff447cffcfcg12/4ff5644fff4fffffffeffffe2f0a402f3a",
  "6affffffff2a668ffa40cfcecf5f1bf10f6fc05f1b510f0f400f0aff4ffe446ffa428ffbf80f0f404f5ecc",
  "4ffa6f2f2b6fbf6ee2afffea2f11002f116fffffff4f5120aff3429fdf8f5f31f10f51809f99f9ffffff0f",
  "1f0f4ff5546ff1f28f9df82f3b22ff554cfff12cffffffff1f60g12/2ff620ffffff2ff2208ffa888ffa8f",
  "dffbf10ff2801ffbf10ff2000ff20f4ff6444ff2229ffbff1ffa286ff64c4ff2240ff30f1ff620ffffff2f",
  "04f22ff022ffffff0f402f8ff302dfdb9f5f31f31ff1b31f191f6f44462f020f4ff4d6g12/0f08026f74ff",
  "cffcae0f010f1f04a2ffabaaaf6222affabag12/8ff2008ff98f5f51f1ffffff5fff11ffffff0fc20f4ff4",
  "44fff88fcfccfc0f48005f5d5ddff9ac3ff33fffffffafebabff99993f1131ffffff1f5131fffb999ffbff",
  "5f51f1dff9995f19111f1f119f9f9fffffff5ff5139f99f91f1f115f555d5ff135bfbbbf3f9531bfbffbaf",
  "c8c9ff5f61ffffff8f40f18ff2458fcfcfdfd9f9cf40c19fd9d98f4045af424fcffdcdeff04fcfccfdaf6a",
  "63cf544dcff0658f514fbff663affbeb2f00483f1173ffffff5f11718ff6c0g12/0f40d01f19714f44f58f",
  "aadf5ff5554ff4468f8cf80f0840ffffff4ff86f0f014fffffffafabea3f33f3bff131ffffff1f1135fff3",
  "119fd99f7f33fb1f51911f19111f51199f9b9fffff555ff113df99f91ff9115ff55d5ff1f55f555f3f1531",
  "g126/3f08012f1120ffffff4f10b0ffffffcfc88f7f33ff8f40801ff9f3af8ff80f22ff4ff5f4cff8fa9f8",
  "8f9ff08805f555d4ff4252f010f5f4464afabaa2f2236g12/2f2034cff6548fcc9f5f91f50f409c5f39150",
  "f041f4fc6ff4ff45fcff8beafaaff8f989c6f767e4ff2345f511f1f0f36ffffffff04a8ff546cffffffff2",
  "62afff62affcc8fff17f9ff4488fffd19ff0408ff060fffff4cfff4faff8cf8ff0c0aff56fcfffcacff050",
  "fff0f2cffffff3f1f513f1b31ffffff3f33f3bff3339fdb9f5f13f91ff7f11f1b595f57551f131fffffff5",
  "ff313dfdffd1f3b115f575ddffbbd1fff1f1f1731bfbfbbfff000ff1422ffffffff0220fff2f0ffc88fff1",
  "1ffffc888ff9999ff0f20ff8e8ffff444ffff02ffc8f8ff4c44ff544cfff8acff01fffff428ffbbaaaff88",
  "8afd8a8ffffff8fc8a88ffa98ffffffdff9f9bfeeaa9ff9998fdc88cfcecfcffdcccff88eg12/cfdceecff",
  "9bc9fcb8f9fcca8ffffffff0100ff1020ffffffff01f0fff290ffe88fff11f1ffffffff1d15ff62aaff020",
  "ffffcccffff02ff88f8ff2a22ffdf4cfff024ff1fffff0620ffabafafff80afffa0ffffff8fffa0afffa28",
  "fffcfdffff18fff90dfffd38fff808fff8fcfffc6cfffc2cffffcffff80cfffccdfffb58fff9fbfffa2aff",
  "faa"]

/-- Packed bitset 69 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask69 : Nat := sunMask% [
  "2f40002f7222ffffff0f40208ffa88g18/1f5911g12/dffddd4ff002ffeafa0f4800ffffff4ff0340f410f",
  "fff420bffbbb3f1f1f3fff3fffffff1f1f3f9fff1f9fdf9fdf9fff5f5fdf3f3f3f1f1f1f1f1f1f5fff5f5f",
  "ffffdfffff5f5f5f5fff5f5fff3fff1f1f1f1f3fbfffbf3f11113f1131ffffffff11319ff3119fd99fffff",
  "ff1f51913f3b331f11111f131fdffddd5ff113dfddfd1ff9115f555d5ff1351f111f5f5575bfbbbb2f028f",
  "ff12afffffff0f02af8fff8fcfcfcf5f13ff0f428f1f1b9f0f028f4f46cf4ff6cf4ff28f8f8aff0f0a8f6f",
  "f6ef4ff2af0f039f5f4fefafabaf2ff2083ff339ffffff0fff288ff2ff8ffa8f5ff3ff2ff2aa1ffb190ff2",
  "082ff2ff5fff5d6ff22a8ffaf80ffa085ff75d4ff22c0ff30f1ff628affbafffc8cfffd8e8ffffffffc8ef",
  "fffac8ffd9dfffddfdffc8c8fffbfbffd9f9ffcacg10/8caffc8f8ffeaeafffffffff8ecffc9cffffce8ff",
  "ffffff00002f1020ffffff0f0f2f8ffa898fc8ff5f11f14f44c59f9f990f00000f021f4ff4444ff002ffff",
  "ff0f08004f545c4ff0240f010f1f0420ffffff6f3a226f3a23g12/effa22effaaf7f3bf36f7aa27f3b336f",
  "fa236f3a2f6ffe666ffaf2fffefeefbaaa7f7f7f6ffa266f3f2f7f3e22efbbag121/2ff8002f3a23ffffff",
  "0f0820fffa00ffeaaf5f1ff10f48803f3b330f08f00f0a0f4ffc4f4fff028f88f8ff19115f5d5d4ff8248f",
  "898f1f0f2fafabab2f08002ff821ffffff0f0820ffffff8fc88f5f19f10f48f01f1f110f0810ffffff4ffc",
  "4f4ff8ff8f88f80f08004f5c4c4ff8242f2b2fffffffbfbbbb6ff444fffdfdffffff4ff464cff644cffccf",
  "5ff5f54ff4c45ffd554ff4454ff64f4ff4544ff447cffcfcg12/4ff4644fff4fffffffeffffe2f0a402f3a",
  "62ffffffff2a628ffa40cfcecf5f1bf10f4fc01f1b510f0f400f0aff4ffe444ffa428ffaf80f0f404f5e4c",
  "4ffa6f2f2b6f3f2e62affbea2f11002f112fffffff0f11208ff3008fdf8f5f11f10f51809f99f9ffffff0f",
  "130f4ff5544ff1f28f99f82f3b22ff554cfff124ffffffff1f20g12/2ff220ffffff0ff2208ffa888ffa8f",
  "5ff3f10ff2801ffbf10ff2000ff20f4ff6444ff2029ffbff0ffa004ff64c4ff2240ff30f1ff620ffffff2f",
  "00f22ff022ffffff0f002f8ff2029fd99f5f11f31ff1931f191f4f44460f020f4ff456g12/0f08024f54ff",
  "cff8ae0f010f1f0422ffabaa2f6222affaaag12/8ff2008ff88f5f51f1ffffff1fff11ffffff0f420f4ff4",
  "44fff88fcfccfc0f48005f555dcff8ac3f733fffffffafebabff99993f1131ffffff1f1131fffb999fd9ff",
  "5f11f19fd9991f19111f1f119f9b9fffffff5ff1139f99f91f1f115f555d5ff135bfbbbf1f1531bfbfbbaf",
  "c8c9ff5f61ffffff8f40f18ff2418fcfcfdfd9f98f40c19fd9d98f40418f424fcffccdcff04fcfccfdaf6a",
  "63cf544dcff0658f414fbff663afebeb2f00403f1171ffffff1f11718ff240g12/0f40d01f19514f44f58f",
  "8adf5ff5554ff4468f88f80f0840ffffff4ff06f0f014fffffffafabea3f33f33ff131ffffff1f1131fff3",
  "119fd99f7f33f31f51911f19111f11119f9b9fffff555ff1139f99f91ff9115ff55d5ff1f55f555f1f1531",
  "g126/2f00012f1020ffffff0f0020ffffff8fc88f7f33ff0f40801ff9f18f8ff80f02ff4ff4f4cff8fa8f8",
  "8f9ff08005f555d4ff0250f010f5f4464afabaa2f2236g12/0f0034cff6548fc89f5f11f50f40941f19150",
  "f001f4f46ff4ff45fcff89eafaaff8f889c6f767e4ff0341f111f1f0f34ffffffff0408ff546cffffffff2",
  "62afff62affcc8fff15f9ff4488fffd19ff0408ff060fffff4cfff4faff8cf8ff0c08ff54fcfffcacff050",
  "fff0f28ffffff3f1f113f1331ffffff3f33f3bff3339fdb9f5f13f11ff3f11f1b115f57551f131fffffff5",
  "ff313dfdffd1f1b115f575ddffbbd1fff1f1f1731bfbfbbfff000ff1020ffffffff0020fff2f0ffc88fff1",
  "1ffffc888ff9999ff0f00ff8a8ffff444ffff02ff88f8ff4c44ff544cfff8acff01fffff420ffabaaaff88",
  "8afd8a8ffffff8fc8a88ffa88ffffffdfd9f9afeaaa9fd9998fc888cfcecfcffccccff88ag12/cfdccccff",
  "8bc8fc98f9fcca8ffffffff0000ff1020ffffffff00f0fff200ffc88fff11f1ffffffff1911ff2222ff020",
  "ffffcccffff02ff88f8ff2a22ff5f4cfff024ff0fffff0420ffabafafff80afffa0ffffff8fffa0afffa28",
  "fff8fdffff18fff909fff918fff808fff8fcfffc4cfff82cffffcffff80cfffccdfffb58fff9fbfffa2aff",
  "faa"]

/-- Packed bitset 70 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask70 : Nat := sunMask% [
  "ffffbg23/eeg46/affffffaffffbag10/bfffffafffffbg11/bg33/bg17/bg43/bfffbfbfffffbg130/bg3",
  "4/bfffffeeg12/bg21/eg18/abfffabbg10/bg29/eg11/bffffffeeg10/bg16/babg11/afffffffffbafff",
  "fbefffffbffffbfffffbfffffeg17/eeeg27/bg23/efffffffafffffffffaeffffbeg16/bbffffeg17/eeg",
  "15/eg25/efffffag11/bg11/bg11/bg10/bfbfffeg17/efeffffffffbffffffefefffffffffbg11/efeg17",
  "/efffffffffag16/bbg149/eg17/efeg21/efffffffbfffefafffffbfffffffffabg16/bfbg147/eeeg15/",
  "efeg23/effffeg23/efffffeg12/efffbfbfffeg18/eeffffffffbbffffefeeffffffffbg12/eefffffebf",
  "ffffafffffafffeeffffaefffabeg12/eg129/eg17/efeg15/efefffffffffbbg12/eg21/efeffffbffffb",
  "bfffffbg12/bg23/efffffffffbg29/efeg17/efffffffffeffffag11/abfag123/bbg51/bg23/bfffffff",
  "bg23/bg35/eg15/eg25/efffffeg23/efffffeg42/eg14/eefeg28/effffefefffffeg14/bbg10/abfeg57",
  "/bg17/bfbfffffbfffffbfffffffffbg185/eeeg41/eg10/efffeg11/effeg124/bbg32/bg17/bfbg21/bf",
  "ffffffbbg22/bg106/bbg11/bfffbg126/bfbfffeg17/eg11/bffffeeeg11/bg11/effffbg17/eeffffbff",
  "ffebag16/bfbg21/efeffffffffbg18/bbg10/effffffebfffefafffffafffffefffbffffbfffffffbfffa",
  "g123/"]

/-- Packed bitset 71 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask71 : Nat := sunMask% [
  "g106/ag256/bg76/eg18/effffeg12/bg41/bg18/bg30/efffffffffbffffffeg16/bg53/bg23/efffffff",
  "efffffffffbg23/bfffffeg60/eg52/bfbg93/ag239/ag19/bg226/eg12/efffbg35/bg29/eeg22/efffff",
  "bffffbbeg142/eg47/bbg34/efefffffffffbg257/bg76/bg109/eg35/eg96/eg35/eg485/bg52/bg177/b",
  "g132/eg29/bg53/eeffffbffffebeg16/bfbg51/bg11/eg11/efag11/effffffffbg11/bg123/"]

/-- Packed bitset 72 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask72 : Nat := sunMask% [
  "ffffbg71/bffffffaffffbg17/ag256/bg34/bfffffeg35/eg18/affffabbg10/bg41/bg18/bg16/bbg22/",
  "bffffffefffffbffffbg83/eg24/eg16/bg40/eg25/efffffbg11/bg23/bg10/bg34/bg18/bg41/bg185/e",
  "feg21/eg13/efffffbfffffffffeg187/eg23/eg34/eg12/efffbg35/bffffefeg22/eeffffffbfffffbff",
  "fffbfffeeffffbffffebeg178/efeg10/bg12/eg33/bg113/effffbg11/bg126/bg160/eg25/eg35/eg57/",
  "eefeg33/efeg32/effeg57/bg17/bfbfffffbfffffbfffffffffbg384/bg33/bg19/bg29/bbg22/bg106/b",
  "g12/bfffbg162/bfffffeg12/bg16/bg17/efffffbffffebg52/bg19/bg18/bfffffag20/bfffffffbfffa",
  "g123/"]

/-- Packed bitset 73 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask73 : Nat := sunMask% [
  "g28/eg47/ag29/bg17/bg33/bg73/bg130/bg34/bg41/eg18/eg17/bg29/eg11/bg18/bg16/bag12/effff",
  "fffffbfffffbffffffbg16/eg17/eg53/efffffffeg33/bfffffeg60/efffffag35/bg10/bg34/bg60/bg1",
  "7/bg149/eg41/eg11/efeg15/eg19/bg147/eeg42/effffeg42/efffbfffffeg28/bbg16/bg12/eeg22/ee",
  "ffffbffffbbg143/eg17/eg29/bbg12/eg21/efefffffffffbbg112/effffbg11/ag126/bg186/eg125/ef",
  "fffffeg111/bfffffffbg15/bg229/eg26/effeg124/bg53/bg160/bg12/bfffbg126/bfffffeg17/eg11/",
  "bg18/bg11/effffbg17/eeffffbfffffbbg51/bg19/bg17/effffffag11/effffffffbfffffffbfffag123",
  "/"]

/-- Packed bitset 74 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask74 : Nat := sunMask% [
  "g83/ag22/ag256/bg34/bffffffeg34/eg18/affffabbg10/bg41/bg18/bg40/bffffffeg10/bfffffbg53",
  "/bg23/efffffffafffffffffafffffbg17/bbffffeg60/eg52/bg85/efffffffffbg185/efeg21/eg19/bf",
  "ffffffffeg187/eg23/eg34/eg12/efffbfffffeg28/bbffffffeg22/eeg12/afffffffffefffffbfffffb",
  "eg12/eg129/eg35/efefffffffffbbg12/eg33/bg53/bg29/efeg17/efffffffffeffffag11/bbfag123/b",
  "g186/eg35/eg60/eg35/eg20/bg11/affeg57/bg25/bfffffbfffffffffbg418/bg19/bg21/bg155/bg132",
  "/eg29/bfffffeg12/bg34/efffffbffffebg17/bg34/bg19/bg24/bg15/bffffbg11/bg123/"]

/-- Packed bitset 75 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask75 : Nat := sunMask% [
  "ffffbffffbfeffffffff76fffffbbg22/bg23/a3ffffbffff7f3g11/3fff777g261/bbg28/37g10/3bffff",
  "33g18/bfffffffff3ffffff6g10/77g11/bbfffff3ffffbffffffffefffffbffbfffffeg17/bff2fffbf3f",
  "ffffffff7ffffaffffffffafffffffff7fffff3f6fffffffffbffffbbg22/eg64/eg35/6ffeaffbfefffff",
  "fefefffffffffafeaffffffff7f7fffffbfbfffffff3fff3feff67fffffbeffffff2fff3ffff67f6fff3f6",
  "f677fffbfbfffffffff7fffffbbg18/3fefffbfff3bg10/3f3f6ffbbf7fff3g10/bg12/bfffffff6fffff6",
  "fff7fffbfbffffbbg139/ef6g12/eg16/3fffefafffffffffeffefffffffeffffffff3fffffffffefffffe",
  "feg19/beag11/efefffffffffefeeffffbbg10/bfbfffbfbfffffffeffeg11/bg11/efeg29/eg12/eff7ff",
  "ffff7feg11/7fffffffff7g23/7g19/efff7f7fff7g12/effff7faffbg10/6fffffff7fefeeffff7bff7ff",
  "fffff7f7fffffff3ffffffffe7fffff7ffffbff2fef7ffffeff6fff7fefeg141/effffeffffffeff6fffff",
  "fffeffbbfffffff7ff7fffffbffefffbfffff7fefff7efffffffffbff7fff7ffff67e7fff3f6ff7g16/6ff",
  "fbffbffffffffef6fffbffb3ffffbbfffffff7ffffffffbbf6f6fff3fff3feffeg14/6f6f7ffffeffffffb",
  "f7f7f7fffffbg16/bg20/effbg32/effeg14/eg32/bg29/bg10/73g20/bg20/bffbf3fffffffff7g25/eg4",
  "1/77g10/e7g35/6ffffff7g21/effebfbbg14/bff7g14/7g11/7fefffbg14/efeffbfff2fafffffffffeff",
  "ffffff7g16/7fffbffbg17/3bg10/3ffff77ffff7bbfbf73bfbfffbg10/bbfffffffbfffbffff7g10/7g13",
  "7/7f3fffbbg10/77g12/bg25/3g20/bffffbfbffff77f7fff3f7f777fffffffffbfbg22/7fffff7g10/bff",
  "ffff7g11/7ff7g14/bbfffbbffbfbfbffff7ff7fffff7ff7g16/7fbg15/77g12/bffff7ffff77g10/3fbff",
  "fff3g15/bfffff3f3ffff7ffffffbffff77fffbfbg13/bffbg10/7fffbffb3fbfffbffff7g10/3bfffffff",
  "f3fff7g10/b7fffffff7f7f7g11/bf7fff7fffbfbfffbfbg127/ag11/effeffbffbbg23/bfafffbg16/abg",
  "16/effefffbfffeg17/efbeffbffeffffffffefffffffbfffefffffbg13/7fffefbfffff3g11/befffffff",
  "fbf3fffff7fffff3g11/bfffafbfffffbfag11/efffffbfffbg31/bfffbfeg21/bg11/bfefffffffffbfff",
  "ffff"]

/-- Packed bitset 76 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask76 : Nat := sunMask% [
  "ffffbg23/bg47/3g11/3g11/3ffff77g291/bg11/7ffffffbg18/bg28/7g11/bffffff7g53/bg11/7g23/7",
  "fffff3g11/bg160/bg10/7g19/3fffff7fffffbg11/3ffffe7fffff3fffff7fffffbfffffffff7g36/bg10",
  "/7ffffffbg251/eg54/bg33/bbg18/bg10/eg23/efeg52/7g23/7g23/7g23/7fffff7g17/7g23/7fffffff",
  "ff7bg10/7f7g16/effffff7g16/eg180/bg10/7g12/bfffff7fffff7g29/3ffff7g16/7g25/3ffffbbg29/",
  "3g23/7g17/7g46/bg113/bg10/73g124/77g11/7g35/7ffffff7g96/eg69/3g11/7fffff7g11/3g35/7g15",
  "0/7g88/77fffff7ffff7g41/7g17/7g29/bbg11/bffff7g11/7g58/77g12/bfffff3g15/bfffffff7ffff7",
  "ffffffbffff77fffffbg34/bbg10/7g10/7g49/bg11/bfffbg150/bg30/bg16/abg16/effffffbg57/bg13",
  "/7fffffbfffff7g11/beg34/bfffafffffffbg23/bg35/bg23/bg11/bg11/bfffffff"]

/-- Packed bitset 77 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask77 : Nat := sunMask% [
  "g21/6g53/e7g11/7g310/7g17/7g35/6g30/7g65/7g23/7fffff7g40/eg103/eg12/eg23/7g17/7fff7fef",
  "f67g17/7ffff67fffff7g47/7g23/7f6g41/6g220/eg47/eg12/eg47/effeg23/efeg29/eg15/7g30/7g23",
  "/7g23/7g115/6g164/eg42/7g83/7g35/7g23/7g328/7g35/6g390/7g55/7g32/77g46/7g23/7g14/7g32/",
  "7ff7g87/7g23/7ffff7g54/7g10/7g20/7fff7g11/7g181/effeg32/eg20/eg17/effeg75/7g11/7g29/7g",
  "43/eg47/eg53/"]

/-- Packed bitset 78 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask78 : Nat := sunMask% [
  "ffffbg16/6ffffffbg46/e3g11/7g16/77g304/bfffff3g18/bg28/7g11/bffffff7g19/bg29/3fffffbff",
  "fffffff7g23/7fffff7g40/eg140/7fffffffffbfffffff3fff3feff67fffffbg11/3ffffe7fffff7ffff7",
  "7fffffbg35/3g10/bg12/3f7ffbg17/bg12/bfffffff7g15/bffffbg246/beg12/eg20/bg12/bg13/effeg",
  "11/bg11/efeg29/eg15/7ffffff7g23/7g23/7g23/7fffff7g19/eg32/bg20/bffffffffeg26/6g154/eff",
  "fffffffeg29/bg12/7fffff7g10/bg11/e7eg51/b3g22/bg12/3g23/7g17/7fffffbg166/3g56/7g68/7g1",
  "1/7g35/effffff7g167/bg23/bfbg21/bg11/bg155/3g55/3g20/bffffffbfffff7g10/77g34/7g23/7g11",
  "/7ff7g14/bbffffbffffffbfffffff7ffffffff7g18/bg40/7g18/3g23/3g17/7g37/bffbbg10/7g11/bff",
  "ffffff7g14/bg36/bg133/eg17/bffbg24/bfag20/abg16/effeg28/eg46/7g11/7g11/beg16/7g17/bg11",
  "/bg19/bfffbg35/bfeg21/bg23/bfffffff"]

/-- Packed bitset 79 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask79 : Nat := sunMask% [
  "g76/7g11/7g16/77g292/7g65/7g18/7g65/7ffffeg18/7fffff7g209/7g17/7ffffe7fffff7fffff7g442",
  "/eg23/efeg52/7g23/7g23/7g23/7fffff7g82/eg23/eg216/7g77/7g40/eg18/7g17/7g298/7g11/7g35/",
  "6ffffff7g46/7g77/7g53/7fffff7g11/7g35/7g311/7g47/7g11/7g59/7g42/7ffff7g11/77g41/7g10/7",
  "g275/eg17/eg78/7g187/"]

/-- Packed bitset 80 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask80 : Nat := sunMask% [
  "fffeaefff6feffffff3ff66afffeaag18/3ffffbg18/7ff62afffefa7ffe2efffffffffe3fbff73ffff6fb",
  "ffffffff7f3f7g21/3g19/7f7f3f7fff7f7fff3fffffff7g11/7fff7f7fff7f7fff3fff7f7fffff3g130/2",
  "efff7fffffffff3ff6efffffefffffffffbfff3fefffbf7bffbf33bf7f66effff7ff7ff3afbfaeff7ffaeg",
  "10/2afff67g10/abfffff33f7g11/3fff6afff2ffffffff7ffbffffffff3ffbfb3ff73f3ffaff7fff7f7ff",
  "22abffffe7ffa6a7ff77ffff22fbff3ffffff2bbffbffffffeffffefeffffffffeeeffffeeeg32/eeeg10/",
  "eeffffefefffeeeg10/efffeffffffeefffffffff2aff7f7eg17/eeg13/7f6effbffffb7f6f7f3f7a3f7ff",
  "e6f7fff2bffffff7ffe2b7ffe7f7ffb3fbf2b3fffae2bffffffff3bffff7g19/3fffffff7f3bff7ffbbb7f",
  "ff3b7ffb3f7f3b3f7fffff7ffbg12/bf7fffff7ffbbfffffffffbf3bffbbg125/efefffeffffffff3ffffa",
  "fffeg14/bffefafffffb3ffffffffefffffeg11/efafffffbffffff7ffeg14/bffffbffaaag13/bfafeg15",
  "/bbffbffbffbfffbbffabbg10/efffffaffbfeefbfffeeffffeeffffbffbfabbfffffffbfbbfbfff6eeg12",
  "/7ff7effffeeefffffffff7ffffffff7g14/6ef7ffffe7ff6eg19/7ff7eg18/efffa6fff7eg10/6a6g15/7",
  "bffff6febff7f7bff7f7fffeafffffe6ffffb7bfffffbffff6bfffeeffffaeffffbffffeefffffffbfff72",
  "e7ff7ffffffff7fff6efff36affffff7fb7ff3ff3aabffbfbffffff3fffff7ff77f7ff3fabfbffafffb2af",
  "ff76efff72g25/7ffefeffffff3ffe6afffaaafffffffffbff3ffaaa3ffbfb3ffb3f7ffe7f7fff6efffaab",
  "bfffff7ffe6e7ffe6effff2fbffb3g15/26ff7ff7ffffffff3f6e6fffff2fffffff7ff7ff7ff7bf3f7ffff",
  "f677f3f2e2g19/7fff2g10/eafbf373fffa6ffffag125/bbffff77g17/bffffffff7f73fffffbff7f7fff7",
  "fffffffbfffffffff7ff7ffffffff7fffff7fffff7ff3g11/7ffbfbfffffeaefff7g11/62fbfff2eg10/bf",
  "fff62ebffffffff637fff626fffffeg16/a6bfff6fffff26fff7f7ffff6fbffffffffeeee7g21/eeg12/7f",
  "fefe7fff7f7fefffffeeff7fffffffff6efffefe7ffe6effffff7ffe6fffff7g22/7ffffffff7f7f7ffff3",
  "3fffffff7ff7ffbf73bbff7bfb3f733g13/7ff33bffbffb7ffb3b7ff77f7ff3ffff777fffb7fbg129/e2g1",
  "5/befag12/7f37ffbf76aeg12/3f2efffffffefffefaffeefbfffeaa7ff77ffffeafff6f7fffe66fbfaffa",
  "ff73bg13/3f6bfffff7g11/bff3f63bffffbffffefff7fe7ff7ffffffffbbfbfeffffffbbf7ff7ff7ff3ff",
  "ff73bfffefbfffffffff37bfff77g10/377bfff73bffffffff37ffff77fbfffffbff373fff373g10/7g12/",
  "3ffff7ffffffbfff37ffffff7fffffffff3fff7f7fffffffff3f33fffff3bbffffff7f33ffffffff3f7bfb",
  "fff7ff7fb3bg19/7ffbbf7ff7fffffbbfffffffffbfbbbfbg126/aeffffeffffffffbfebeffffabg10/bff",
  "bffeabffffffbfffbg16/aag16/eeffffbffbfebbfffeeefffffffff2ffeg17/bfffffaffffffffbg11/7f",
  "3fff7fbfff2f6fffffeeffff2afffffafffffafffffeffffffff3fffffaf2bffag123/"]

/-- Packed bitset 81 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask81 : Nat := sunMask% [
  "ffffbg23/eg47/ag11/ag11/bfffffbg17/bg95/bg11/bg130/bg34/bfffffeg12/bbg21/eefffffaeg10/",
  "eg16/abfffffbbg22/eg11/bg18/bg16/bag10/aeg10/baffffbffffffag16/eg17/eeeg51/efffffeeeg1",
  "0/eg22/bfffffeg17/eeg15/eg25/efffffag10/eaffffeffffffbg10/eag10/bg34/bbg59/bg17/bg149/",
  "eg17/eg23/eg11/efag15/eg19/bfffbbg33/bbg16/bbbg22/efbfffffffffefffffbg16/bbfbg27/efeg4",
  "1/eg51/bfffffeg29/bffffefeg22/eeffffbg12/effffeeffffbfffffbfffffeg12/bg82/bbg11/bg28/e",
  "g17/efeg15/efefffffffffbbg12/efffbg11/efefffefeffffbffffbbg112/effffbg11/ag126/bg144/e",
  "g15/eg25/eg17/eg11/eg48/eg15/efeg28/effffffefffeeeg105/bbfffbffbffffbg10/bg185/eeeg39/",
  "efeg10/eg10/eefffeffeg124/bg53/bg29/bg11/bg118/bbg11/bfffbg126/bfffffeg17/eg11/bfffffe",
  "eg28/bg17/eeffffbfffffbbg42/effffffffbg19/bg11/efffffaffffffafffffefffffeffffffffbffff",
  "fffbfffag123/"]

/-- Packed bitset 82 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask82 : Nat := sunMask% [
  "fffebg13/7ff6fbfffebbg23/bg21/63ffffeffffff7g11/7g262/ag17/7g29/bfffff3g18/bffffeg23/7",
  "g11/bffffff3g13/3g17/7g11/bfffff3fffffbfffff7fff7g17/7f7fff7fffff7g11/bg28/efffffeg47/",
  "efffffeg41/ag23/eg14/7fffffbg11/3fff3f7ffe7fffff3g11/3f7ffeff7fff7ffffb3fffffbg10/bg24",
  "/3fffffff7ffbff7ffbffffff3b7ffbg17/bg12/bf7fffff7g15/bffffbg140/3ffffafffeg14/bg11/3g6",
  "4/bfffabg34/bfffffbffffffbffffbg17/bfffffffbfffffffffeg23/bfbfffefeg12/7ff7fffffefeg45",
  "/6g20/7g26/a7g16/eg17/bg29/e7fffff7g11/7g16/bg18/3g13/7ffffffff37g10/7g11/bfbffffff7ff",
  "fff7ff7fffff3g12/3ffff7g37/effffff7ffeg29/bfbg10/7f7fff7ffffeg12/7f7ffe7effff7ffffb3g1",
  "6/eg14/3g17/7g11/bg11/3fff3g23/3g17/3g136/bg23/bffffffff7ff3fffffbg29/7g47/eg19/bfff3g",
  "17/3fbfffffffff7ffffff7g28/7ffffff7g12/bfffffffffefeg23/eg12/7fffffffff7f7g22/efffefef",
  "fff7fffffff7fffffffff7g41/bg17/bfffffffbg21/bg11/bg155/3g18/bg18/bfffbg13/3g22/bffffbf",
  "7ff77g11/7g12/bfffbbg13/3ffffffff7g11/bff3ff3bg28/bbg11/bf7ff7ff7ffffffff3g18/bg16/7fb",
  "fff73bfffffffff7fffff7fbfffffbg10/3g10/7g12/3ffff7g11/7g32/3ff7fffffbbbffffff7ff7fffff",
  "fffbffbffffffff7fffbg23/bg23/bbg144/bffffffffag11/bffffffbfffffffbg20/abg16/eg11/bg19/",
  "eg17/bfffffag22/7g11/7g12/efffffag29/bg126/"]

/-- Packed bitset 83 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask83 : Nat := sunMask% [
  "g18/7fff7g65/7g11/7g23/3g23/3g25/7fff7f7fff3g23/7f7fff7f7fff3g11/bg130/bffff7fffffffff",
  "7ff6g16/bfff7feg13/bf7f66fffff7ffffffbg10/ag11/2bffff7g10/abffffff3f7g11/7g17/7g21/3ff",
  "fffff7fff7g17/7b7fff7fffff3g11/bg16/efefffffffffefffffefeg32/eeg11/eg11/eg23/eg10/7bff",
  "7ffeg17/eg14/7g17/7f7eff7fff7fffffbg11/3f7ffeff7ffbbfffff7g15/3bffff7g27/7fbbff7ffbg20",
  "/7ffffffffbg23/bg16/bbg140/bffffbfffeg14/bffeg17/eg19/bfffffbfffffffffeg19/bg138/7ff7f",
  "ffffefeg36/7ffffefff6g20/7g26/b7fff7eg28/7bffffeg11/7f7fffeafffffe7g17/7g10/afffffbfff",
  "ffeg14/7ff7ffffffff7fff7ffff3fag15/bbag12/7fffff7ff7fffff3fefffffbfffb3bfff7fffff73g25",
  "/7g11/3fff7bfffabbfffffffffbg14/bffb3f7ffe7f7fff7ffffabg10/e7ffffeffffff3ffffb3g15/3ff",
  "f7ff7ffffffff3f6e7g13/7g19/677f7f2eg24/3g10/ebffff73fffbeffffag125/bbffff7g18/bfffffff",
  "f7f7g89/7g11/6ffffff7g16/eg11/6fffff67g24/7g10/77fffff7g42/eg12/7ffefeffffff7fefffffff",
  "ff7g10/efffffffffe7fffffff7ffe7fffff7g31/7f7f7fffff3fffffff7fffffbf7fbfffffff3f7fbg17/",
  "bfffbfffffffbf7fff7f7fffffffff7fffbg133/7g39/7ffeg12/7f6g14/eg12/7fff7g11/7g12/eg18/7f",
  "fffffff7g14/7f67g10/efff7ff7g32/7ffffffff7g16/7fbfff77g10/77fbffffbbffffffff7fffff77fb",
  "ffffffff77bfff77bg23/bffff7ffffffbffff7g16/bg15/3fb3fffff3bbffffff7g20/7ff7fb7bg23/bf7",
  "ff7fffffbbfffffffffbfbfffbg141/bfebfffffabg10/bfffffebg28/abg16/efffffbfffffbbffffeg10",
  "/3g26/ag26/7fffffff7g12/efffffbfffffbg20/bfffffag123/"]

/-- Packed bitset 84 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask84 : Nat := sunMask% [
  "ffffbg71/3bfffffaffff3g11/3fffff7g256/3g34/bg18/3g18/bfffeg18/2fffff7g11/bffffff7g53/b",
  "g11/7fffff7g11/7fffff7fffff3g11/bg88/eg41/bg40/7g25/7fffff3bg10/3ffffe7fffff3fffff7fff",
  "ffbbffffffff7bg34/bg18/bg41/bg209/eg11/efafffffbfffffffffeg19/bfffbbg33/bbg16/bbbg21/e",
  "efbfffffffffefffffbg16/bbfbfff7g67/eg47/efffb7g33/7bffff7g24/e7fffff7ffffffbffff7bfffe",
  "fffffbfffffbg192/bg11/7eg16/7ffffefeffff3ffffb3g15/7g53/6g42/eg16/bg126/bg34/7g84/bg23",
  "/7g28/eg36/7fffff37fffff7ffffffbg62/eg19/7ffffefeg22/7g40/7g17/7g10/73g17/bfbfffffbfff",
  "ffbfff7fffff3g144/7g88/77g28/bbg22/7g11/bffff77g29/bbg11/bffff7fffff3fffff7g16/77bg33/",
  "bfffff77g10/3fbg29/bffff7ffffffbffff7g41/7g71/bbg11/bbffbg162/bg18/bg16/ag17/efffffbff",
  "fffbg52/bg19/bg17/bbfffffag28/bbffag123/"]

/-- Packed bitset 85 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask85 : Nat := sunMask% [
  "ffffbffffbbg65/7ffffffaffff3eg10/3ffff37g256/3bfffbbbg21/efffff37g10/7g29/eg18/afffff3",
  "bg10/bffffff7ffffbbg22/abffffbg18/3g11/7fffff7g17/7ffffa3fffff3fffff3ffffbfffffbfffffb",
  "g23/bg23/bg23/eg17/afffffbg17/bbffffbbg21/eag10/7g25/7fffff7g11/3ffffe7fffff3ffffb3fff",
  "ff3fffffffff7bffffbbg29/bg10/7ffffffbfbg29/efffffffffbfeg207/eg13/afffffbfffffffffefeg",
  "22/bfffffbg21/eeffffbbg18/bbfffffffffeg10/eefbfffffffffefefffbg23/7g23/77g23/7g16/77ef",
  "fff7g29/7g12/efffb7ffffbg18/7ffffeffff3bg10/7f7g16/efeffff7ffffffafffffafffefffffbffff",
  "fbfffffffbfffffeg130/bg23/bg10/7g11/bbbg10/7eg16/7g10/b3ffff37ffffffbg15/bg23/bg35/efe",
  "g17/efffffffffefeg14/bffafff7g119/bg34/73g19/bg23/bfffffbfffffffffbfffffbfffff7fbfffff",
  "ffffbg28/eg12/7g11/37g17/7ffffeg11/7fffffa7ffffb7ffff77bg15/bg17/7g16/7fffff7g29/aefeg",
  "21/3g10/abfefff3fffffbg17/7g11/7fffff7g11/3fbg23/bfffffbfff7fffffbfffff7fffff7g251/3g2",
  "3/77fffffffffb3g12/7fffff7g10/77fffffffffbfffffffbg10/b3ffff7ffffff7fffffffff7g31/bfff",
  "bfffff77g12/3g21/bfffffff7bfff7g11/7bfffff3g34/77fffffffff37g10/7f7g46/bbfffff7ffff73f",
  "ffbg133/bg28/bg18/bg34/efffffbbffffbg52/bg11/7f7fffffbbg52/bbffbfffffffbfffffbg77/bg11",
  "/bg11/bfffffff"]

/-- Packed bitset 86 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask86 : Nat := sunMask% [
  "g83/ag279/bbg33/bg41/eg18/efffffbbg10/bg35/afffffbg18/bg40/affffffbg10/bfffffbg53/bg41",
  "/bfffffbg17/bbg27/eag72/bg16/bg53/bg31/efffffffffbg209/eg13/bfffffbfffffffffeg211/eg47",
  "/efffbg79/ag15/bfffffbg13/eg177/bbg12/eg33/bg47/bg35/efeg17/efffffffffeg16/bffag123/bg",
  "35/bg112/eg167/beg23/bg10/abfffffbg53/bg31/bfffffffffbg418/bg19/bg21/bg318/bg18/bg34/e",
  "fffffbfffffbg52/bg19/bg57/bg123/"]

/-- Packed bitset 87 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask87 : Nat := sunMask% [
  "g76/7ffffffeffff7g11/7ffff77g292/7g65/7g18/7g65/7g23/7fffff7g100/eg108/7g17/7ffffe7fff",
  "ff7fffff7g114/eg207/eg31/eg87/eg23/efeg51/77g23/7g16/77effff7g29/7g84/eg11/eg201/7g24/",
  "7eg33/7g83/eg209/7g125/7g47/7ffffff7g46/7g53/eg23/7g401/77g23/7g16/77g34/7g59/7g42/7ff",
  "ff7g11/7g42/7g10/7g293/eg78/7g187/"]

/-- Packed bitset 88 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask88 : Nat := sunMask% [
  "ffffbg71/7ffffffaffff3g11/3fffff7g256/3g95/afffff7g11/bffffff7g28/bg24/bg11/7fffff7g17",
  "/7ffffa3g11/bffffbg59/bg23/eg17/bg23/bg29/bg36/7fffff7g11/3ffffe7fffff3fffff7fffffbg10",
  "/bg53/bg41/bg209/eg13/ag15/eg24/bg34/bg18/bg10/eg11/efbfffffffffefefffbg23/7g23/77g41/",
  "7effff7g29/7g12/efffb7g23/7g40/effffff7ffffffbfffffffffefffffbg185/7g12/bg11/7eg16/7g1",
  "1/3ffff7g47/bg35/eg29/eg23/7g119/bg35/bg59/bg23/bg89/7fffffb7fffff7g94/efeg21/7g17/3g2",
  "3/7g17/7g11/3g25/bfffffffff7fffffbg263/bg23/7g60/bg16/7g59/7g12/bg29/7ffff7g11/7ffffff",
  "bg34/7g71/bbg11/bg166/bg18/bg34/efffffbbg77/bg53/bbg126/"]

/-- Packed bitset 89 in the quad geo6r02pos x certificate. -/
noncomputable def certificateQuadGeo6R02PosXMask89 : Nat := sunMask% [
  "g76/7ffffffeg21/77g358/7g90/7g17/7ffffeffffff7g203/7g23/7g11/7g114/eg207/eg29/efeg87/e",
  "g11/eg11/efeg27/7g23/77g23/7g16/77effff7g29/7g12/eg83/eg35/eg165/7g24/7eg33/7g83/eg29/",
  "efeg17/efff7g342/7g94/eg23/7g401/77g23/7g16/77g34/7g59/7g59/7g41/77g77/7g226/eg266/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo6



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo6R02PosXMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo6R02PosXMask1
private noncomputable def m2 : Nat := certificateQuadGeo6R02PosXMask2
private noncomputable def m3 : Nat := certificateQuadGeo6R02PosXMask3
private noncomputable def m4 : Nat := certificateQuadGeo6R02PosXMask4
private noncomputable def m5 : Nat := certificateQuadGeo6R02PosXMask5
private noncomputable def m6 : Nat := certificateQuadGeo6R02PosXMask6
private noncomputable def m7 : Nat := certificateQuadGeo6R02PosXMask7
private noncomputable def m8 : Nat := certificateQuadGeo6R02PosXMask8
private noncomputable def m9 : Nat := certificateQuadGeo6R02PosXMask9
private noncomputable def m10 : Nat := certificateQuadGeo6R02PosXMask10
private noncomputable def m11 : Nat := certificateQuadGeo6R02PosXMask11
private noncomputable def m12 : Nat := certificateQuadGeo6R02PosXMask12
private noncomputable def m13 : Nat := certificateQuadGeo6R02PosXMask13
private noncomputable def m14 : Nat := certificateQuadGeo6R02PosXMask14
private noncomputable def m15 : Nat := certificateQuadGeo6R02PosXMask15
private noncomputable def m16 : Nat := certificateQuadGeo6R02PosXMask16
private noncomputable def m17 : Nat := certificateQuadGeo6R02PosXMask17
private noncomputable def m18 : Nat := certificateQuadGeo6R02PosXMask18
private noncomputable def m19 : Nat := certificateQuadGeo6R02PosXMask19
private noncomputable def m20 : Nat := certificateQuadGeo6R02PosXMask20
private noncomputable def m21 : Nat := certificateQuadGeo6R02PosXMask21
private noncomputable def m22 : Nat := certificateQuadGeo6R02PosXMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo6R02PosXMask23
private noncomputable def m23 : Nat := certificateQuadGeo6R02PosXMask24
private noncomputable def m24 : Nat := certificateQuadGeo6R02PosXMask25
private noncomputable def m25 : Nat := certificateQuadGeo6R02PosXMask26
private noncomputable def m26 : Nat := certificateQuadGeo6R02PosXMask27
private noncomputable def m27 : Nat := certificateQuadGeo6R02PosXMask28
private noncomputable def m28 : Nat := certificateQuadGeo6R02PosXMask29
private noncomputable def m28c0 : Nat := certificateQuadGeo6R02PosXMask30
private noncomputable def m29 : Nat := certificateQuadGeo6R02PosXMask31
private noncomputable def m30 : Nat := certificateQuadGeo6R02PosXMask32
private noncomputable def m31 : Nat := certificateQuadGeo6R02PosXMask33
private noncomputable def m32 : Nat := certificateQuadGeo6R02PosXMask34
private noncomputable def m33 : Nat := certificateQuadGeo6R02PosXMask35
private noncomputable def m34 : Nat := certificateQuadGeo6R02PosXMask36
private noncomputable def m35 : Nat := certificateQuadGeo6R02PosXMask37
private noncomputable def m36 : Nat := certificateQuadGeo6R02PosXMask38
private noncomputable def m37 : Nat := certificateQuadGeo6R02PosXMask39
private noncomputable def m38 : Nat := certificateQuadGeo6R02PosXMask40
private noncomputable def m39 : Nat := certificateQuadGeo6R02PosXMask41
private noncomputable def m40 : Nat := certificateQuadGeo6R02PosXMask42
private noncomputable def m41 : Nat := certificateQuadGeo6R02PosXMask43
private noncomputable def m42 : Nat := certificateQuadGeo6R02PosXMask44
private noncomputable def m43 : Nat := certificateQuadGeo6R02PosXMask45
private noncomputable def m43c0 : Nat := certificateQuadGeo6R02PosXMask46
private noncomputable def m44 : Nat := certificateQuadGeo6R02PosXMask47
private noncomputable def m45 : Nat := certificateQuadGeo6R02PosXMask48
private noncomputable def m46 : Nat := certificateQuadGeo6R02PosXMask49
private noncomputable def m47 : Nat := certificateQuadGeo6R02PosXMask50
private noncomputable def m48 : Nat := certificateQuadGeo6R02PosXMask51
private noncomputable def m49 : Nat := certificateQuadGeo6R02PosXMask52
private noncomputable def m50 : Nat := certificateQuadGeo6R02PosXMask53
private noncomputable def m51 : Nat := certificateQuadGeo6R02PosXMask54
private noncomputable def m52 : Nat := certificateQuadGeo6R02PosXMask55
private noncomputable def m53 : Nat := certificateQuadGeo6R02PosXMask56
private noncomputable def m54 : Nat := certificateQuadGeo6R02PosXMask57
private noncomputable def m54c0 : Nat := certificateQuadGeo6R02PosXMask58
private noncomputable def m55 : Nat := certificateQuadGeo6R02PosXMask59
private noncomputable def m56 : Nat := certificateQuadGeo6R02PosXMask60
private noncomputable def m57 : Nat := certificateQuadGeo6R02PosXMask61
private noncomputable def m58 : Nat := certificateQuadGeo6R02PosXMask62
private noncomputable def m59 : Nat := certificateQuadGeo6R02PosXMask63
private noncomputable def m60 : Nat := certificateQuadGeo6R02PosXMask64
private noncomputable def m61 : Nat := certificateQuadGeo6R02PosXMask65
private noncomputable def m62 : Nat := certificateQuadGeo6R02PosXMask66
private noncomputable def m63 : Nat := certificateQuadGeo6R02PosXMask67
private noncomputable def m64 : Nat := certificateQuadGeo6R02PosXMask68
private noncomputable def m64c0 : Nat := certificateQuadGeo6R02PosXMask69
private noncomputable def m65 : Nat := certificateQuadGeo6R02PosXMask70
private noncomputable def m66 : Nat := certificateQuadGeo6R02PosXMask71
private noncomputable def m67 : Nat := certificateQuadGeo6R02PosXMask72
private noncomputable def m68 : Nat := certificateQuadGeo6R02PosXMask73
private noncomputable def m69 : Nat := certificateQuadGeo6R02PosXMask74
private noncomputable def m70 : Nat := certificateQuadGeo6R02PosXMask75
private noncomputable def m71 : Nat := certificateQuadGeo6R02PosXMask76
private noncomputable def m72 : Nat := certificateQuadGeo6R02PosXMask77
private noncomputable def m73 : Nat := certificateQuadGeo6R02PosXMask78
private noncomputable def m74 : Nat := certificateQuadGeo6R02PosXMask79
private noncomputable def m75 : Nat := certificateQuadGeo6R02PosXMask80
private noncomputable def m76 : Nat := certificateQuadGeo6R02PosXMask81
private noncomputable def m77 : Nat := certificateQuadGeo6R02PosXMask82
private noncomputable def m78 : Nat := certificateQuadGeo6R02PosXMask83
private noncomputable def m79 : Nat := certificateQuadGeo6R02PosXMask84
private noncomputable def m80 : Nat := certificateQuadGeo6R02PosXMask85
private noncomputable def m81 : Nat := certificateQuadGeo6R02PosXMask86
private noncomputable def m82 : Nat := certificateQuadGeo6R02PosXMask87
private noncomputable def m83 : Nat := certificateQuadGeo6R02PosXMask88
private noncomputable def m84 : Nat := certificateQuadGeo6R02PosXMask89

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (1, 0, 0) (0, 1, 1) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [221771, 54784, 63124, 75475, 49498, 164249, 54368, 75516, 75527, 155140, 22449, 22404, 109547,
    27559, 22681, 75799, 119891, 75764, 83120, 249173, 33565, 22494, 99536, 33628, 9286, 29956,
    169981, 231394, 129871, 83088, 261602, 22696, 52552, 63344, 9513, 232510, 103433, 23004,
    63371, 88727, 127191, 80256, 100832, 100760, 185108, 111896, 537, 49534, 83174, 134868,
    271070, 63667, 307409, 104220, 55104, 31145, 644, 86793, 117767, 173110, 144845, 76022,
    111856, 27727, 241999, 155276, 76322, 76791, 188601, 242940, 146381, 52984, 63802, 103467,
    103984, 23820, 120569, 56673, 250422, 83627, 55511, 55533, 10616, 31689, 131678, 104520,
    55995, 23882, 109633, 31605, 35369, 893, 64403, 41353, 144014, 84052, 163078, 247046, 52966,
    170387, 250458, 184643, 185179, 258521, 64556, 970, 182993, 76521, 160921, 55717, 82170,
    155056, 64140, 28780, 200891, 76775, 34476, 104360, 112113, 224971, 10158, 101087, 91790,
    252579, 83545, 76834, 226039, 27985, 236688, 23710, 91696, 10290, 83731, 27868, 11063, 184868,
    101435, 104492, 76294, 127355, 130283, 27842, 104452, 34852, 63955, 39140, 251112, 92072,
    65113, 3389, 144882, 41470, 121356, 196808, 102913, 215531, 39295, 282939, 11362, 220126,
    307435, 65023, 177189, 102591, 114206, 253165, 202470, 252789, 307441, 2269, 3300, 64926,
    146925, 152034, 39169, 185219, 306109, 23987, 207171, 41585, 252800, 303242, 78081, 78104,
    25152, 153308, 145871, 131838, 173750, 35944, 134964, 81254, 48521, 197951, 235511, 147111,
    121409, 3488, 83820, 2083, 231737, 185545, 181658, 252822, 3556, 65480, 131967, 122855,
    232617, 121948, 127779, 11844, 11865, 252751, 39313, 252761, 137558, 42386, 87256, 57938,
    102683, 135014, 252886, 147885, 3587, 114523, 248972, 192161, 176561, 203412, 134256, 32009,
    90185, 231780, 58834, 118301, 102253, 235816, 51548, 252950, 4055, 138272, 133784, 253119,
    66337, 1688, 160607, 137591, 307464, 188849, 226253, 247271, 242243, 92677, 12161, 30220,
    181423, 163107, 56775, 307387, 57691, 38171, 215671, 24014, 137479, 2562, 261885, 164918,
    28937, 3426, 133736, 247440, 49683, 11313, 129627, 30259, 101219, 66026, 235781, 121995,
    127652, 307476, 53428, 132327, 181444, 112542, 67639, 92931, 207258, 135177, 188735, 67688,
    253010, 92316, 243537, 252908, 252918, 103614, 203151, 3640, 134249, 147610, 192332, 250467,
    201665, 122269, 4582, 113863, 207459, 230084, 43497, 307501, 159516, 57469, 89803, 52038,
    232753, 249506, 284440, 159575, 253292, 4044, 128518, 136296, 253312, 222603, 121823, 129542,
    147695, 67143, 122554, 118928, 278015, 192025, 307506, 165823, 146047, 290986, 14983, 106636,
    171653, 265305, 77228, 80629, 297394, 114227, 266036, 243145, 209239, 252710, 90069, 173777,
    100025, 252720, 81340, 56670, 307525, 207397, 209266, 253173, 14277, 39365, 13211, 114494,
    307543, 190260, 86343, 250507, 270952, 39496, 176599, 198258, 4541, 122297, 105428, 224087,
    58850, 30466, 250531, 3843, 177494, 166818, 58475, 205686, 115273, 306218, 115280, 166874,
    154367, 122396, 165705, 253421, 145031, 161771, 144731, 191984, 39571, 154395, 147719, 68808,
    297719, 48887, 190311, 166489, 253363, 172916, 92469, 78727, 43234, 121605, 105943, 253004,
    122231, 165612, 29140, 105465, 42542, 114646, 253226, 161782, 77663, 43685, 307553, 291085,
    307579, 222657, 253535, 307590, 211114, 307603, 78885, 241725, 274532, 87754, 244060, 32666,
    190398, 198372, 263543, 263555, 307627, 307639, 307655, 139356, 300692, 238564, 307673,
    287437, 154534, 69603]
private theorem eq1c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) c1c0 =
  m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [253658, 171775, 256404, 113136, 306311, 53546, 84475, 253673, 204140, 148662, 197072, 253701,
    204162, 266860, 16163, 212098, 16199, 307692, 307698, 212125, 307713, 44193, 271432, 253734,
    253744, 307738, 307755, 211544, 253765, 253792, 207952, 139628, 44307, 307764, 70168, 249734,
    253900, 157108, 87882, 238664, 307780, 167449, 208154, 193080, 204307, 307800, 44470, 244493,
    94627, 208176, 270447, 294142, 116853, 44530, 186598, 82810, 157331, 17234, 217065, 256571,
    256605, 303426, 254175, 235233, 307819, 90746, 206228, 82884, 250874, 307824, 254255, 71253,
    307841, 44919, 214518, 264176, 123589, 71421, 71427, 307869, 307882, 208478, 307899, 233633,
    289535, 259452, 287881, 307912, 290617, 307929, 307938, 30610, 193648, 124003, 128820, 153378,
    45614, 303142, 307955, 307982, 167992, 300575, 290713, 289658, 72015, 157865, 286959, 187142,
    288085, 283486, 307997, 193859, 256683, 273765, 308004, 245039, 308023, 254495, 36770, 290529,
    72304, 308036, 308062, 308066, 152950, 254598, 194037, 245401, 248154, 264330, 201861, 201876,
    179329, 245453, 308086, 308102, 308124, 254752, 96387, 254768, 249941, 274027, 308130, 125053,
    72895, 39907, 250001, 234112, 254831, 308149, 96479, 236478, 308171, 8090, 280758, 96565,
    29579, 308180, 241632, 286203, 152574, 254867, 194173, 308196, 163278, 96748, 280829, 308211,
    254901, 221031, 308228, 308254, 308266, 194234, 84947, 221058, 239469, 213087, 306875, 303044,
    303067, 308286, 292322, 125502, 221088, 308298, 260179, 286264, 254966, 254988, 245784, 73396,
    150908, 255020, 255036, 308313, 189713, 255094, 47102, 308324, 49244, 153677, 213251, 187938,
    276034, 304713, 180237, 286497, 308336, 255260, 129820, 126177, 113348, 308356, 188067,
    239780, 117235, 203519, 97570, 255308, 182805, 308375, 74132, 255340, 20533, 308392, 188193,
    288503, 308413, 260445, 308417, 255382, 199514, 108412, 308432, 287046, 286586, 308455,
    135880, 260472, 117389, 308466, 255468, 21206, 255514, 255526, 85113, 308493, 172522, 286631,
    97915, 175178, 205545, 308509, 130222, 308513, 180799, 255616, 201253, 264972, 308532, 136028,
    255663, 260620, 194840, 151768, 194945, 219188, 299266, 47790, 47793, 194974, 255744, 74855,
    255798, 248581, 98007, 308548, 188359, 255846, 255913, 255920, 255936, 308564, 255968, 49353,
    188400, 269794, 169759, 308591, 308602]
private theorem eq1c450 : m1c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, 1, 1) (0, 1, 1) (c1c0 ++
  c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [3, 35, 90912, 75437, 75402, 29829, 75452, 9137, 163200, 22356, 89, 48199, 40838, 75494, 9179,
    22809, 82074, 127002, 214839, 103806, 129384, 169953, 22439, 232518, 22533, 214797, 22862,
    412, 85829, 225892, 63533, 99638, 279, 75905, 35357, 55077, 203310, 34202, 75782, 240167,
    83418, 134834, 50878, 82156, 9268, 86781, 85365, 83285, 160452, 64397, 129883, 342, 134893,
    119988, 109558, 27666, 37252, 114109, 206011, 308621, 31121, 63743, 63883, 55625, 265794,
    129454, 104434, 81038, 89538, 55840, 232153, 120546, 83363, 151960, 10486, 66468, 66549,
    23207, 27639, 103492, 160487, 260708, 80490, 25075, 136966, 89398, 80782, 55732, 23358,
    183521, 134934, 257056, 10868, 23139, 155530, 159059, 159371, 225726, 92650, 176396, 4354,
    164223, 220017, 226323, 308638, 258203, 65786, 4380, 188775, 189018, 24588, 132027, 31984,
    4558, 156234, 278712, 148102, 104920, 38566, 31806, 64283, 30149, 55791, 23374, 75830, 249246,
    111580, 120406, 11108, 164746, 109728, 64519, 37963, 170522, 257546, 80612, 99712, 111164,
    155815, 297332, 161078, 89738, 105013, 166026, 160629, 257578, 2366, 28883, 84113, 240306,
    308640, 232974, 82596, 68485, 137775, 138390, 251667, 77470, 135146, 226856, 114455, 57268,
    128252, 143330, 81398, 37677, 234928, 231769, 31953, 260778, 176583, 43336, 243579, 4525,
    110085, 78342, 175731, 276508, 93838, 52609, 58908, 236333, 67866, 257628, 138875, 67893,
    175756, 260904, 260931, 258853, 156271, 156283, 171399, 49996, 122415, 166390, 144765, 160704,
    106989, 241742, 285415, 308661, 181966, 308680, 296947, 139438, 154576, 258246, 257702,
    257727, 285664, 222811, 257157, 49799, 256476, 257429, 263725, 257453, 304100, 257728, 5421,
    280080, 308695, 256588, 242652, 59399, 26280, 291687, 308708, 71161, 308724, 123687, 17551,
    257783, 17593, 308740, 149828, 308760, 308782, 194074, 163351, 286984, 46469, 308792, 228991,
    260080, 84967]
private theorem eq2 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, 3, 3) (0, 1, 1) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [38256, 16, 9188, 155307, 169, 85308, 119940, 31024, 222148, 34280, 86009, 22666, 127598,
    146802, 10381, 28127, 101112, 104550, 215621, 28194, 240331, 53348, 33985, 58296, 32427,
    25634, 198276, 177366, 131460, 68142, 228102, 208490, 222983, 289546]
private theorem eq3 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 7, 7) (0, 1, 1) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 20 30 m3 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [16, 40789, 108, 9188, 222148, 249193, 63089, 86009, 22344, 85308, 9447, 196713, 33573, 249212,
    243111, 27524, 63284, 91015, 163436, 127598, 23757, 181787, 9471, 28127, 49902, 119103,
    240331, 33985, 87499, 248986, 278694, 67927, 101798, 118088, 14747, 261309, 105526, 177366,
    123025, 113951, 256486, 308808, 280308, 140338, 222983, 280772]
private theorem eq4 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 5, 5) (0, 1, 1) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 20 30 m4 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [38256, 16, 9188, 155307, 119871, 85308, 143031, 222148, 34280, 196713, 151935, 9447, 146802,
    22666, 164752, 136200, 28127, 215621, 256247, 28194, 257600, 66808, 138112, 33985, 230917,
    14747, 308808, 71237, 228102, 308827, 194113]
private theorem eq5 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 7, 5) (0, 1, 1) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 20 30 m5 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [37179, 40789, 49465, 158858, 169, 27472, 249185, 242783, 119940, 33573, 27524, 27684, 146802,
    22666, 63284, 10422, 127598, 10381, 119103, 22344, 9471, 77164, 112246, 103911, 82359, 38941,
    159084, 25634, 278694, 105526, 112845, 131460, 266417, 237415, 113951, 308833, 257811, 135737]
private theorem eq6 : m2 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 5, 7) (0, 1, 1) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 20 30 m6 maskTab R02.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo6R02PosX_c7` for the quad geo6r02pos x case. -/
noncomputable def quadGeo6R02PosX_c7 : List Nat :=
  [3, 52524, 75439, 75452, 91, 52751, 40789, 257021, 22344, 279, 22809, 63177, 137150, 242810,
    99638, 143016, 412, 82146, 86771, 48212, 249193, 35357, 225680, 119988, 164322, 225892, 63533,
    252607, 27524, 9810, 82194, 91595, 275260, 452, 9447, 203310, 206011, 243111, 34202, 22931,
    114094, 91759, 241154, 466, 256233, 249212, 163436, 308621, 50878, 49874, 31810, 120458,
    64531, 9423, 117879, 52560, 10484, 314, 176308, 297606, 9538, 10854, 137249, 23495, 85917,
    86031, 222183, 38564, 49902, 10475, 1319, 203613, 80490, 38483, 10240, 22908, 23860, 100871,
    23680, 120546, 77247, 37355, 88873, 80748, 112246, 215143, 100912, 55800, 38504, 202554,
    170362, 159059, 159381, 176377, 147030, 261833, 53089, 3362, 249462, 243418, 65384, 93004,
    263372, 88502, 132027, 35822, 14551, 99783, 248986, 145021, 200373, 164752, 76760, 77949,
    91015, 89398, 30151, 159021, 1067, 197793, 159047, 49677, 161078, 53053, 175596, 56693, 2366,
    164223, 128060, 66549, 2475, 57745, 65820, 4380, 145832, 147187, 138390, 232807, 101654,
    143330, 132398, 24588, 98926, 234928, 138497, 308850, 272923, 14469, 242136, 106093, 4525,
    13418, 2786, 258659, 67741, 258793, 278694, 13564, 101798, 4613, 14684, 148061, 122574,
    266767, 166571, 24274, 91903, 64861, 154066, 2253, 12121, 161098, 131163, 224851, 36180,
    185909, 3451, 261869, 147298, 137512, 92201, 241621, 77470, 159430, 256298, 81398, 147572,
    36246, 122134, 256304, 84214, 106098, 58278, 250524, 43398, 143344, 80735, 57407, 232749,
    171324, 2867, 93838, 119211, 115301, 209339, 278712, 175777, 43548, 118088, 122411, 173524,
    216068, 4024, 112844, 219848, 13696, 173272, 138303, 66246, 48854, 4744, 145040, 308872,
    308891, 265431, 243395, 230721, 12814, 32516, 170903, 24850, 256380, 152088, 78684, 211619,
    87353, 99014, 24892, 207533, 160704, 162587, 238423, 139177, 15780, 94474, 242411, 308898,
    139374, 308921, 5180, 308937, 302104, 195571, 308951, 222811, 214487, 192823, 256476, 256486,
    308967, 308983, 107393, 281824, 171924, 256499, 308993, 309016, 300400, 256588, 128691, 95125,
    305326, 123431, 71094, 291687, 289061, 309031, 59653, 309055, 123687, 17551, 309070, 276766,
    262444, 309074, 309100, 71603, 17697, 309112, 309121, 306615, 26388, 45736, 309147, 301137,
    132883, 256698, 309163, 196467, 33006, 258281, 296707, 79536, 286114, 304488, 249925, 146632,
    214410, 240658, 200577, 96600, 280772, 266373, 46682, 179763, 309181]
private theorem eq7 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, 1, 1) (0, 1, 1) quadGeo6R02PosX_c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [35, 90912, 29829, 75402, 22356, 63089, 40838, 9179, 48199, 214841, 34225, 127002, 103806,
    169953, 22533, 9188, 82074, 214797, 99564, 103763, 75905, 240167, 196713, 86009, 134834,
    22862, 75782, 37252, 83418, 85829, 136173, 9471, 31806, 64397, 232518, 215012, 9268, 1349,
    25075, 28380, 136966, 103911, 80782, 89538, 23139, 196601, 127598, 159371, 226227, 160573,
    240331, 65357, 189018, 249299, 181787, 80401, 260708, 265794, 64283, 129454, 55625, 23358,
    120406, 64519, 64036, 104328, 209123, 151960, 120385, 80612, 111253, 185433, 82519, 297332,
    92650, 176396, 87154, 166026, 242014, 240306, 86394, 308638, 65786, 135146, 110040, 31953,
    159486, 243579, 175731, 119181, 258674, 84231, 58908, 67927, 260904, 156271, 105526, 145552,
    283109, 130011, 215911, 308680, 296947, 304100, 280080, 140073, 134369, 242652, 17420, 308708,
    280308, 17593, 222983, 194074, 86196, 46469, 125206]
private theorem eq8 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 3, 3) (0, 1, 1) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 20 30 m8 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [90912, 63089, 49463, 40838, 34225, 214841, 83535, 50724, 99560, 127315, 242783, 22826, 9188,
    214824, 9471, 50789, 85829, 129419, 136173, 127598, 63492, 226073, 137184, 30056, 48246, 9830,
    86009, 129904, 243047, 34297, 28069, 209123, 242796, 80333, 89538, 248908, 75977, 196601,
    34319, 100696, 170260, 22596, 256854, 103911, 127438, 76395, 256868, 138477, 31053, 246959,
    210839, 28358, 160492, 219707, 98605, 23378, 64036, 243091, 226227, 160573, 242014, 240331,
    2486, 103839, 249299, 176526, 25623, 3653, 247231, 247577, 122333, 258674, 156225, 198334,
    344, 243078, 105082, 63937, 27740, 76814, 164711, 63994, 33865, 83382, 243130, 25108, 92650,
    87154, 98669, 256901, 98685, 251143, 135146, 296439, 127865, 128248, 57290, 105271, 267378,
    36291, 251684, 256326, 112717, 138585, 58877, 84231, 181787, 243628, 3902, 220199, 42554,
    211856, 258837, 249425, 256937, 138751, 256947, 122702, 132540, 15494, 249151, 285250, 309189,
    178092, 309200, 259216, 309217, 242652, 308708, 244821, 247983, 257764, 123508, 100533,
    309242, 59686, 208490, 309254, 45495, 244991, 157934, 309266, 152455, 245424, 301202, 309281,
    46620, 146320, 214782]
private theorem eq9 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 1, 1) (0, 1, 1) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 20 30 m9 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [30, 90912, 119871, 214797, 207, 22533, 222148, 34225, 127315, 82074, 127002, 9188, 257048,
    214824, 50789, 103763, 158990, 63492, 196713, 120044, 151904, 38344, 103806, 242796, 134834,
    100696, 38284, 37252, 9832, 91925, 256868, 104228, 210847, 30056, 41406, 241055, 23738, 22596,
    80333, 64397, 136200, 248908, 76395, 263221, 175428, 120385, 344, 28358, 260708, 28380,
    222225, 64036, 83382, 309303, 104789, 256901, 145849, 122333, 258674, 3902, 138706, 151921,
    105082, 25075, 120632, 55625, 23358, 89538, 41373, 75830, 76814, 120406, 63930, 64519, 33865,
    85580, 159139, 297332, 89638, 92650, 160573, 166026, 247323, 28913, 154262, 82283, 65357,
    120711, 56998, 43295, 267378, 36291, 31953, 176583, 84200, 256326, 98967, 119180, 67927,
    243628, 252942, 156271, 283109, 253427, 154383, 215911, 253331, 67170, 173585, 283142, 256947,
    238242, 15494, 78719, 257402, 308680, 186466, 44181, 198568, 280080, 171885, 309217, 5585,
    100533, 17593, 308760, 308827, 309266, 300501, 194113, 295913, 163351, 301202, 125206, 303009]
private theorem eq10 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 3, 1) (0, 1, 1) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 20 30 m10 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [37179, 75402, 29829, 35, 40838, 9179, 63089, 48199, 27472, 22862, 38284, 99564, 48246, 240167,
    63492, 63504, 309320, 31373, 40290, 75782, 9471, 127598, 91364, 242783, 215012, 85829, 256868,
    83161, 11045, 28069, 225726, 226227, 232518, 246959, 80333, 37252, 129454, 104434, 136966,
    55732, 159085, 160573, 42137, 202574, 110040, 1357, 103911, 27740, 104975, 219707, 76042,
    215201, 85580, 80612, 88969, 185433, 87154, 131951, 186141, 130332, 135146, 249299, 186008,
    197014, 143224, 243563, 145970, 58400, 58908, 177505, 90262, 258837, 156271, 42653, 215911,
    198334, 285298, 37749, 257247, 292104, 309340, 96422, 309345, 163943, 224148, 309281, 46620,
    309370, 214782]
private theorem eq11 : m7 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 1, 3) (0, 1, 1) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 20 30 m11 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [3, 90912, 75421, 75439, 22356, 75452, 89, 108, 9161, 214797, 127002, 82074, 50726, 9188,
    119871, 143031, 169953, 207, 143016, 9179, 103806, 222129, 22533, 91427, 50789, 50221, 103763,
    100696, 82156, 9268, 119813, 279, 99638, 38344, 35357, 63179, 412, 9538, 222148, 27524,
    240167, 120058, 48212, 34221, 196713, 83418, 203306, 134834, 63861, 34202, 151904, 249193,
    40849, 242680, 170080, 55077, 210847, 89538, 64397, 164322, 109558, 206011, 64252, 297606,
    241055, 249212, 85365, 175428, 265266, 134893, 243111, 31806, 104434, 222225, 23495, 309383,
    23951, 23738, 10486, 9447, 91015, 183521, 230885, 64036, 120546, 104328, 258182, 23207, 27639,
    28127, 25075, 81038, 55791, 23358, 41373, 134934, 109728, 23139, 92041, 161078, 4354, 215421,
    261833, 256247, 2366, 135121, 27666, 37252, 260708, 28380, 215143, 231685, 10475, 257056,
    11108, 164746, 170374, 41392, 151960, 80612, 99712, 297332, 221521, 112132, 3322, 78021,
    257578, 164223, 240306, 192097, 308640, 226323, 66549, 65357, 243438, 185909, 120711, 189018,
    232807, 226856, 143330, 226409, 155925, 192157, 257600, 200775, 4525, 2786, 258659, 248986,
    12659, 119180, 38044, 258674, 258793, 67927, 278712, 14747, 156283, 230721, 256947, 166569,
    136200, 80401, 105082, 89398, 30149, 49902, 55625, 100912, 75830, 76814, 249246, 23378, 1067,
    10047, 64519, 37963, 170520, 170238, 159059, 90964, 82535, 155815, 49677, 89638, 89738, 53053,
    176377, 92650, 105013, 166026, 215621, 236201, 28913, 266339, 120761, 86394, 2498, 103847,
    257375, 12347, 257584, 4380, 121011, 92201, 235053, 145849, 138390, 251667, 226782, 138425,
    15211, 252354, 136725, 145927, 66084, 128248, 81398, 147578, 37677, 250927, 112611, 132398,
    24578, 234928, 33985, 84214, 43336, 14469, 243579, 118235, 4558, 87499, 68554, 171324, 67866,
    138875, 175756, 93902, 119209, 209339, 295169, 4613, 39534, 252942, 175777, 200373, 258837,
    68640, 176990, 258849, 156271, 261309, 216068, 253245, 283109, 165759, 215911, 238235, 309406,
    39090, 143270, 238242, 87353, 225797, 207533, 160704, 285296, 161868, 235137, 192558, 309417,
    296947, 209407, 285472, 44061, 309435, 265498, 308937, 258246, 285664, 257157, 49799, 192823,
    227719, 79041, 309449, 59269, 134369, 308808, 228102, 123687, 280308, 17593, 308740, 308760,
    308827, 306615, 140584, 309460, 39826, 244990, 266240, 264316, 194074, 309480, 86196, 258281,
    309490, 283664, 264502, 85005, 196908, 309504, 169025, 276020, 258364, 73443, 286361]
private theorem eq12 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, 3, 1) (0, 1, 1) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [38256, 35, 16, 75402, 29829, 34280, 9137, 40838, 85308, 80228, 63883, 85829, 308621, 80490,
    91759, 37299, 160452, 22666, 151935, 38566, 265794, 129454, 111580, 155530, 222183, 160629,
    211983, 65786, 201560, 66808, 138112, 230917, 2867, 67893, 260904, 243628, 309528, 253331,
    284668, 71584, 6977, 286984]
private theorem eq13 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 7, 3) (0, 1, 1) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 20 30 m13 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [30, 257021, 40789, 214824, 242796, 257048, 27488, 127315, 229978, 158990, 34280, 89253, 119988,
    118895, 34225, 163436, 52560, 172817, 52751, 111939, 248908, 91759, 222183, 242810, 23860,
    176355, 131620, 53089, 88502, 67253, 151921, 76760, 88873, 80748, 80490, 55800, 54051, 10854,
    82349, 30203, 114159, 256868, 159139, 102416, 241538, 211983, 224851, 249462, 121286, 65786,
    65384, 66808, 230917, 99783, 57407, 122961, 266816, 243628, 265319, 253331, 138303, 211402,
    152088, 94474, 206126, 308993, 284668, 45255, 309266, 301202, 266373, 187697, 264698, 286372]
private theorem eq14 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 5, 1) (0, 1, 1) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 20 30 m14 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [38256, 30, 80207, 257021, 214824, 80228, 27488, 34284, 229978, 127315, 118895, 27963, 111939,
    91759, 37299, 52751, 160452, 22796, 131620, 53089, 232411, 220056, 67253, 34225, 151935,
    265794, 129455, 55800, 103942, 30203, 10071, 211983, 287297, 258422, 224851, 249462, 121286,
    65786, 66808, 230917, 67893, 243628, 152214, 265319, 253331, 258448, 284668, 309551, 309266,
    286984, 250060]
private theorem eq15 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 7, 1) (0, 1, 1) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 20 30 m15 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [35, 75402, 163200, 22809, 40789, 129384, 85829, 40838, 214841, 85308, 99560, 50878, 75905,
    163436, 22862, 119988, 232518, 34225, 31121, 308621, 80490, 265794, 137249, 52560, 64531,
    242014, 65384, 220056, 132027, 137150, 170260, 151935, 38566, 80782, 55800, 111580, 55840,
    155530, 222183, 185433, 48481, 185862, 176396, 160629, 82592, 308638, 65786, 201560, 263372,
    177285, 231769, 66808, 159486, 242136, 78342, 103626, 36041, 57407, 2867, 67893, 260904,
    148102, 253331, 241742, 285415, 242411, 186466, 287443, 222811, 148786, 308708, 289061, 71584,
    163351, 286984]
private theorem eq16 : m12 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 5, 3) (0, 1, 1) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 20 30 m16 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [3, 37179, 35, 75402, 29829, 75452, 40789, 63089, 257021, 40838, 49465, 103806, 48199, 9179,
    91364, 52749, 27472, 22356, 22344, 279, 22533, 99564, 89, 22809, 119988, 48246, 85829, 63533,
    309320, 249185, 9735, 215012, 63177, 27524, 240167, 22862, 242783, 50878, 232518, 86781, 9471,
    75782, 31373, 63284, 344, 127598, 75905, 23680, 83363, 10484, 38564, 31806, 11045, 80401,
    112246, 24274, 136966, 89538, 104550, 226227, 309560, 31121, 104920, 103492, 80490, 129454,
    103911, 100871, 185433, 159059, 160573, 215310, 42137, 243438, 138390, 241621, 189018, 110040,
    132027, 278694, 177616, 9423, 77949, 38483, 30149, 55732, 23585, 23374, 120406, 257056,
    219579, 80612, 203841, 99712, 111164, 82519, 51415, 154127, 201560, 92201, 130332, 77470,
    138425, 164032, 135146, 249299, 24588, 98912, 234928, 88502, 159486, 256304, 99782, 67741,
    145970, 232739, 175731, 119181, 258793, 25634, 58900, 119189, 156234, 243662, 148061, 14696,
    258837, 58534, 156271, 105526, 177366, 230104, 49988, 122415, 173524, 253245, 166390, 219848,
    215911, 131460, 202708, 122570, 309579, 287376, 309592, 266417, 115902, 237206, 309607,
    308898, 139374, 154576, 222811, 72633, 79536, 248297, 309340, 304488, 282470, 274014, 245570,
    309345, 240668, 199005, 286984, 254848, 163943, 224148, 306128, 242544, 309281, 46610, 260080,
    214782]
private theorem eq17 : m1 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, 1, 3) (0, 1, 1) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [169953, 169, 75494, 158858, 22439, 9139, 246917, 160452, 225892, 214797, 119940, 104148,
    309629, 129384, 37252, 63883, 10422, 80782, 183521, 164746, 206011, 35357, 214897, 85520,
    265794, 64283, 82359, 117879, 257546, 151960, 155815, 93524, 92650, 202574, 235053, 251667,
    251072, 31953, 243579, 78342, 276508, 52609, 224104, 66958, 112845, 242666, 241742, 181966,
    5281, 256476, 194074, 308792, 257811, 135737, 274123]
private theorem eq18 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 3, 7) (0, 1, 1) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 20 30 m18 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [27451, 169, 40290, 120026, 63504, 242810, 412, 80333, 9447, 119940, 235663, 137150, 164322,
    225892, 28069, 77247, 35357, 76647, 49874, 206011, 154066, 48535, 42653, 214897, 104148,
    265794, 104975, 219707, 55800, 82359, 1319, 159085, 35729, 2253, 65820, 243765, 202574, 56998,
    251667, 232807, 35822, 243579, 248986, 285298, 94474, 259081, 5281, 286114, 280772, 135737]
private theorem eq19 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 1, 5) (0, 1, 1) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 20 30 m19 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c20 : List Nat :=
  [169953, 169, 22439, 9139, 242810, 214797, 225892, 164322, 412, 134834, 137150, 9447, 37252,
    309629, 243111, 129384, 35357, 63883, 265794, 80782, 23495, 49874, 206011, 27666, 88873,
    64283, 55625, 55800, 117879, 151960, 197793, 155815, 35729, 92650, 185909, 251667, 36246,
    31953, 243579, 248986, 276508, 52609, 67927, 200373, 283109, 181966, 5281, 256476, 194074,
    46469, 280772, 135737]
private theorem eq20 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 3, 5) (0, 1, 1) c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 20 30 m20 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [27451, 169953, 169, 126976, 75494, 158858, 22439, 63504, 75566, 80333, 63442, 9139, 129384,
    119940, 137150, 37275, 50764, 77247, 214797, 80782, 92650, 42653, 214897, 104148, 85520,
    265794, 64283, 104975, 120443, 219707, 51315, 28069, 275103, 38444, 77975, 159085, 202574,
    258880, 235053, 251072, 33985, 243579, 276508, 52609, 220185, 145995, 243623, 93223, 66958,
    267730, 309635, 5281, 33006, 309656, 280768, 257811, 135737]
private theorem eq21 : m17 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 1, 7) (0, 1, 1) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 20 30 m21 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [54784, 246884, 75439, 22295, 22344, 49463, 27593, 54368, 75605, 242810, 22542, 48214, 27661,
    80281, 214849, 82098, 242783, 83527, 99536, 219458, 54937, 214813, 49482, 63179, 22809, 83120,
    100777, 31053, 222159, 22494, 232092, 129419, 242821, 22696, 22919, 34746, 86274, 55015,
    235952, 103433, 435, 537, 9740, 170159, 242858, 170051, 242835, 170160, 137229, 133625, 63492,
    214919, 242879, 164475, 225664, 117767, 9965, 270113, 9883, 242917, 271068, 119721, 63474,
    104239, 127220, 242953, 28424, 24274, 63937, 219625, 117879, 243062, 1413, 10475, 202552,
    101100, 146763, 91903, 52788, 252637, 130387, 104520, 155276, 34297, 89561, 237106, 188688,
    243030, 209123, 137266, 55468, 235730, 159330, 1061, 35837, 11114, 76838, 11063, 183178,
    155296, 243091, 83344, 41357, 181326, 55511, 50934, 37903, 190038, 89121, 34319, 222183,
    104280, 64715, 54638, 41373, 64036, 176304, 50968, 114120, 243045, 76760, 100855, 127687,
    159021, 55613, 55821, 83382, 279733, 83306, 243078, 38481, 219707, 144461, 64217, 76049,
    49617, 251598, 84058, 76814, 112109, 64567, 31485, 35341, 159327, 82313, 10799, 160492,
    127438, 55371, 103488, 215717, 145832, 102913, 56948, 89943, 243130, 221521, 173368, 196263,
    243290, 146581, 56731, 56310, 232974, 1982, 82411, 154127, 243436, 57786, 290846, 243455,
    11205, 2649, 128103, 230029, 39272, 202481, 41472, 181429, 243468, 188813, 223412, 37925,
    161583, 24018, 78193, 185567, 11358, 270302, 57163, 263343, 243178, 243209, 92589, 164893,
    309668, 87154, 243145, 309691, 131891, 211983, 28888, 98675, 166092, 143123, 120641, 247118,
    147092, 143281, 2498, 162666, 53339, 91968, 2041, 56835, 51424, 243327, 132254, 226370,
    181658, 134991, 243503, 31751, 200843, 133740, 48691, 243513, 197740, 43227, 121171, 243158,
    243359, 81349, 309696, 92860, 257629, 166819, 52029, 243628, 152214, 24850, 166569, 111617,
    123237, 171680, 57585, 220397, 23960, 155703, 87149, 12109, 98669, 131163, 243302, 137453,
    144909, 251143, 35944, 41660, 221969, 64975, 98707, 38988, 122855, 11819, 128133, 206369,
    173262, 137556, 243365, 163143, 105996, 15283, 58094, 25621, 105271, 24588, 156160, 192157,
    36291, 147935, 115231, 215790, 243563, 243568, 58278, 14519, 216174, 147945, 210202, 181760,
    57407, 58834, 138197, 83874, 203166, 68581, 171354, 90262, 58475, 156225, 51526, 173844,
    25668, 243638, 243658, 173867, 106298, 93979, 36408, 243909, 200381, 243818, 258853, 165684,
    223453, 88547, 106403, 42704, 222603, 243706, 147677, 66246, 138305, 119785, 77619, 82667,
    48887, 309722, 118932, 226667, 165822, 173585, 243395, 42899, 138751, 77688, 238242, 152088,
    132530, 92454, 13939, 211099, 192370, 115573, 3122, 305268, 67479, 25006, 82727, 113032,
    271265, 243219, 159085, 221536, 64885, 11567, 2405, 215317, 77454, 215383, 135110, 138042,
    152775, 102952, 118161, 132350, 240368, 189029, 189050, 138477, 197986, 89694, 176526, 231483,
    115093, 111677, 13284, 77033, 93068, 121662, 222425, 176872, 2740, 243541, 197012, 118202,
    102231, 242136, 3640, 161684, 200261, 13418, 118208, 81439, 237952, 118224, 232907, 249485,
    90228, 58441, 3905, 111695, 119250, 159273, 29212, 198315, 14846, 13698, 147423, 138272,
    114712, 198334, 105619, 68812, 48854, 4744, 155977, 13807, 78608, 28655, 87654, 309406, 24826,
    105678, 170882, 28663, 93318, 25901, 165914, 207337, 203457, 92501, 135358, 42011, 39113,
    39759, 192225, 243749, 243247, 243418, 235758, 127865, 92316, 177309, 203151, 147899, 103627,
    2867, 144540]
private theorem eq22c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [122978, 161771, 173878, 53445, 309739, 25754, 191992, 112896, 77612, 81491, 15557, 90433,
    243948, 78826, 148392, 243977, 69116, 235141, 119602, 207626, 251230, 197308, 244166, 244188,
    244195, 5148, 244234, 244261, 16067, 16101, 16151, 309755, 44125, 309764, 244300, 212135,
    309787, 309800, 263776, 183970, 44334, 139764, 116582, 244421, 309822, 139786, 149034, 279385,
    189968, 26155, 244505, 309837, 167660, 196313, 70472, 293581, 116877, 193195, 244575, 154727,
    244579, 309842, 84615, 244604, 178616, 309857, 44752, 244630, 309877, 228011, 157301, 103132,
    157314, 94984, 95003, 59239, 17234, 244694, 244719, 195696, 309892, 95060, 240607, 222884,
    244720, 154760, 70930, 305326, 17289, 182310, 251284, 71004, 299671, 17328, 79281, 103179,
    26296, 90750, 163840, 309915, 309922, 140135, 289412, 244821, 268195, 71253, 309950, 6261,
    95279, 309963, 196643, 59686, 59748, 45270, 309982, 244917, 302763, 309988, 209669, 225314,
    309121, 308827, 208603, 102041, 310006, 26519, 244970, 290515, 244991, 86142, 72185, 245017,
    310018, 150182, 245039, 140723, 72273, 88012, 39852, 46028, 310033, 245152, 18273, 310063,
    245253, 310064, 7647, 26677, 46238, 301182, 81865, 245289, 79471, 310091, 245305, 245338,
    245353, 150353, 286008, 245365, 245401, 293677, 309480, 189609, 310098, 72681, 90813, 310116,
    293389, 245424, 292183, 163906, 245455, 245462, 245500, 310131, 259891, 310146, 96247, 286114,
    60663, 310162, 60686, 273980, 245535, 286152, 141135, 254768, 18868, 249115, 72849, 72867,
    179514, 125053, 72893, 245606, 245616, 131293, 271973, 310191, 245651, 79660, 239323, 269224,
    18965, 240681, 61108, 81914, 245701, 310197, 242503, 289912, 234168, 228893, 310214, 310238,
    298679, 61241, 280787, 8284, 168656, 199149, 96759, 264417, 46620, 310255, 279536, 308266,
    225523, 245727, 162258, 8651, 239556, 205045, 130781, 229105, 310269, 245760, 8740, 19720,
    96924, 187597, 245786, 310287, 301311, 310291, 73434, 19795, 305677, 97018, 310317, 83055,
    245909, 245934, 269345, 245951, 252203, 288449, 239611, 264736, 174970, 293489, 194446,
    180109, 304622, 310331, 169308, 175015, 61904, 306941, 246277, 191177, 310347, 274295, 113394,
    20647, 246316, 286547, 20688, 310356, 310379, 40083, 310393, 182821, 246341, 20937, 246373,
    255392, 246389, 229556, 110872, 310415, 175062, 108496, 272277, 277719, 169487, 21142, 279608,
    208863, 246442, 133289, 175120, 246485, 47594, 62726, 269745, 97915, 225581, 52375, 235447,
    310418, 117427, 310445, 126577, 142420, 199711, 180785, 130228, 199749, 246579, 108864,
    264986, 246598, 180876, 299214, 151681, 151750, 265055, 80045, 246633, 97959, 300101, 248558,
    310459, 169619, 310478, 188359, 169643, 241959, 172615, 240049, 246767, 282777, 221324, 47955,
    30884, 201270, 172684, 21908, 310494, 109317, 183799, 246842, 131034, 310511, 195245, 246853,
    22235, 310515]
private theorem eq22c450 : m22c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1,
  1) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, -1, -1) (0, 1, 1)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [35, 257021, 214797, 258492, 98415, 40290, 22565, 22449, 113757, 249193, 34202, 119988, 127146,
    48246, 9286, 40789, 9188, 201535, 408, 98446, 164300, 279, 83161, 75799, 214841, 246959,
    86781, 33555, 23004, 137150, 91489, 9447, 164322, 9515, 35357, 9830, 80333, 31145, 9810,
    226073, 27978, 131055, 127598, 49498, 83207, 22596, 344, 145488, 23050, 49874, 109694, 163436,
    91759, 51027, 200170, 170499, 235939, 100339, 137184, 129904, 1042, 100912, 249217, 10229,
    82229, 223544, 242972, 1524, 196727, 247002, 27740, 23860, 248908, 23255, 10854, 100871,
    28069, 10567, 120256, 249212, 182993, 129511, 37343, 9840, 200891, 80312, 36112, 27880, 22834,
    144863, 30056, 88873, 101427, 89398, 51145, 111566, 164711, 89426, 226107, 206069, 10510,
    127349, 10240, 215143, 76346, 55881, 11362, 164752, 76775, 28358, 91011, 104975, 64508, 56075,
    52966, 120387, 80496, 131074, 25108, 41585, 261269, 65336, 282973, 207226, 221558, 146601,
    165006, 181492, 258898, 235781, 249299, 77010, 234928, 251684, 32011, 248986, 166812, 101798,
    58962, 14684, 42588, 202690, 173580, 122574, 77885, 25064, 80748, 1576, 77949, 34852, 49902,
    127410, 55800, 136911, 170362, 10484, 160593, 65113, 76891, 207056, 76699, 171102, 127713,
    30220, 303242, 224851, 133654, 234897, 247338, 137465, 215671, 209261, 153166, 51444, 56877,
    92201, 222532, 104863, 296727, 11865, 121108, 42307, 121134, 118076, 25372, 57938, 58694,
    56662, 247168, 209276, 13164, 128252, 81394, 137849, 263292, 163534, 132410, 98912, 43324,
    93709, 145949, 308850, 143224, 106093, 303748, 247231, 15390, 99783, 247577, 122333, 295112,
    249497, 84227, 13564, 278710, 90286, 42554, 25722, 12680, 4012, 253421, 243673, 249388,
    122475, 201726, 249439, 138303, 133786, 14004, 310532, 183693, 84005, 3159, 262729, 93411,
    68471, 283044, 153633, 129715, 265343, 102591, 164017, 114192, 226237, 146901, 236573, 2366,
    31538, 53089, 209239, 3362, 56775, 249462, 183276, 57745, 65384, 147298, 11714, 57836, 137522,
    57855, 103556, 98691, 102439, 232619, 128149, 201465, 197756, 11395, 104902, 166293, 241621,
    144963, 135014, 58036, 122134, 293892, 132398, 192292, 248972, 272923, 192322, 80735, 14551,
    201665, 14617, 58826, 232749, 171314, 145021, 13460, 93838, 106201, 54136, 67866, 105465,
    3826, 24617, 220199, 175777, 39540, 41880, 156581, 144400, 136310, 166451, 53226, 122541,
    81589, 89897, 58619, 4823, 57606, 159660, 138347, 249530, 222657, 251864, 15654, 156863,
    69723, 5180, 213852, 249651, 110535, 90595, 271432, 259216, 222811, 307736, 310557, 224546,
    16571, 26210, 160848, 251248, 217033, 81805, 233472, 190643, 265551, 128691, 146107, 135449,
    247983, 123543, 267122, 209621, 310569, 59780, 17551, 271657, 36734, 45348, 309074, 306615,
    26388, 262028, 248061, 277083, 179164, 310588, 310600, 140817, 124688, 18507, 252011, 248169,
    96144, 296707, 196493, 310622, 310632, 304488, 282466, 249955, 308130, 289883, 249983, 250016,
    305565, 280758, 168547, 310653, 310660, 301212, 288249, 280772, 266373, 143748, 84947, 84967,
    158597, 19428, 8630, 146320, 310681, 231133, 310698, 251456, 229568, 129084, 74406, 308455,
    27127, 262943, 250181, 250240, 274405, 293278, 310708, 225602, 310731, 265004, 250281, 256074,
    211291, 277980, 260687, 310750, 310755, 248660]
private theorem eq23 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, -1, -1) (0, 1, 1) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [52751, 91, 75475, 27472, 75452, 100647, 50724, 91358, 27524, 129871, 134801, 22681, 127315,
    109547, 83088, 22647, 75764, 34772, 29956, 970, 63533, 215057, 134868, 250422, 80301, 55055,
    297185, 231710, 206011, 99928, 55540, 307409, 242940, 23230, 23378, 98619, 100667, 131699,
    10256, 104492, 120614, 23495, 120218, 22404, 98605, 37628, 1319, 23563, 223572, 3488, 25273,
    250505, 53491, 53022, 39123, 50878, 100760, 127548, 83731, 63955, 250795, 33865, 77247,
    226253, 188865, 89986, 161098, 131838, 173758, 41470, 235511, 11697, 155081, 36235, 164050,
    78314, 134256, 101281, 93902, 66914, 148061, 154367, 41840, 165705, 284440, 66264, 68871,
    173650, 285046, 293310, 15145, 80559, 160921, 103911, 127448, 91696, 31810, 164787, 37355,
    156054, 104605, 155660, 215310, 147078, 154262, 91037, 3451, 261869, 252751, 185598, 43234,
    130042, 14220, 25512, 226409, 122231, 3653, 215987, 258675, 278694, 221828, 253204, 84281,
    87309, 144731, 114946, 25926, 159309, 176735, 293928, 162587, 44095, 148662, 148692, 212098,
    308951, 139980, 189353, 244773, 251300, 250874, 95326, 44970, 123687, 280298, 208490, 268369,
    310768, 310795, 289535, 157595, 263123, 254612, 199074, 310803, 152574, 205826, 280829,
    310823, 214782, 145802, 288503, 74283, 310834, 37009, 255382, 288749, 175178, 142516, 310849,
    310878]
private theorem eq24 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -1, -1) (0, 1, 1) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 20 30 m24 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [54774, 35271, 34174, 27472, 114050, 219417, 91358, 119887, 50724, 119934, 50801, 172724, 34832,
    113820, 27552, 100647, 55055, 80301, 232002, 22624, 127315, 127268, 104104, 83285, 231710,
    55540, 55219, 50819, 100667, 23495, 99928, 29958, 34887, 214095, 164430, 10256, 247020, 64556,
    183504, 64680, 108, 1444, 1466, 56017, 34527, 40343, 55323, 78314, 67935, 100760, 1677, 98525,
    76330, 99623, 51154, 98605, 10458, 84068, 102542, 76123, 112341, 76587, 11697, 2082, 36235,
    122915, 43408, 101281, 271314, 66922, 210706, 84281, 41854, 9572, 136967, 103911, 63768,
    55976, 39140, 35614, 188681, 37594, 164801, 147200, 117951, 185475, 247312, 185246, 154262,
    57685, 91037, 131730, 128094, 25273, 155081, 247397, 50373, 51869, 85609, 220096, 39295,
    185331, 77431, 128160, 14220, 186168, 93694, 101654, 90170, 181759, 3653, 52607, 258659,
    215997, 295101, 258675, 221828, 253204, 177479, 310881, 148464, 310908, 183940, 250559,
    308951, 227933, 247776, 70619, 310921, 310929, 280298, 84882, 289817, 295822, 248217, 292165,
    268940, 271910, 273932, 248278, 310948, 199075, 288272, 137064, 152574, 205826, 158472,
    254881, 145802, 26988, 281106, 310834, 310961, 239933, 310985, 49320, 304904]
private theorem eq25 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -3, -3) (0, 1, 1) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 20 30 m25 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [54774, 90912, 37830, 52751, 34174, 75452, 119871, 114050, 35271, 50801, 109547, 91358, 22681,
    119934, 50724, 127315, 113820, 55055, 54571, 34225, 146718, 134868, 970, 302052, 29956, 9686,
    196713, 23230, 85892, 99928, 55219, 23495, 64556, 214095, 100666, 29891, 100760, 247020,
    64109, 120218, 64680, 9572, 10047, 219650, 206011, 34527, 183504, 67935, 22655, 34887, 51290,
    102542, 76123, 250795, 263194, 31500, 188865, 102597, 303629, 185246, 263347, 247208, 78314,
    271314, 123004, 138875, 93902, 66922, 211856, 84281, 154367, 41840, 248742, 68871, 114946,
    43751, 164430, 134919, 1677, 63768, 39140, 35614, 98605, 63930, 131128, 188681, 23264, 164787,
    164801, 236820, 226253, 185475, 215310, 154262, 91037, 128094, 306080, 2082, 92809, 220096,
    56572, 252751, 185598, 143155, 14220, 186168, 93694, 248949, 122915, 250505, 200775, 209300,
    215987, 295101, 258674, 253204, 87299, 248803, 290431, 177479, 15145, 293928, 309189, 310908,
    308951, 247776, 295049, 189353, 251300, 310921, 291742, 310929, 289535, 84882, 18314, 311005,
    289817, 294309, 135652, 258281, 199075, 137064, 303028, 264538, 281106, 310834, 310961,
    304904, 281470, 311016]
private theorem eq26 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -1, -3) (0, 1, 1) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 20 30 m26 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [54774, 91, 35271, 34174, 75485, 91364, 75452, 27472, 40827, 219415, 119887, 100647, 83088,
    113820, 34832, 9154, 249173, 75764, 27552, 232002, 104104, 103378, 80301, 231710, 215057,
    127268, 251, 134868, 246973, 134801, 23033, 50819, 252545, 55540, 29958, 55219, 100667,
    158909, 183242, 1444, 56017, 31373, 22404, 50878, 100760, 143106, 247020, 258521, 64556,
    40343, 120218, 55533, 144306, 52152, 224971, 224312, 1677, 83731, 84068, 102542, 1319, 91710,
    250789, 55323, 31500, 77247, 173758, 11697, 2082, 175708, 197882, 36235, 101281, 101744,
    148061, 42598, 58652, 41091, 103911, 63914, 10256, 37594, 164787, 37355, 32221, 104605,
    251123, 311027, 185475, 215310, 66564, 25273, 261869, 56446, 39295, 184229, 38843, 28246,
    252751, 77431, 77470, 242324, 90170, 232995, 3653, 215987, 295101, 258675, 271314, 278694,
    221828, 181787, 66922, 166339, 3902, 215553, 166863, 41854, 165705, 162587, 177798, 148662,
    259094, 250559, 212098, 308951, 70547, 189353, 244773, 250892, 310929, 289061, 311046, 310795,
    157595, 289815, 248195, 248217, 292165, 268940, 199074, 152574, 205826, 158472, 310823,
    254881, 205001, 50069, 311058, 310961, 239933, 113475, 49320, 50121, 304904, 85264]
private theorem eq27 : m23 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -3, -1) (0, 1, 1) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 20 30 m27 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c28c0 : List Nat :=
  [54772, 102202, 35271, 34174, 37556, 40290, 98415, 246899, 258482, 219417, 168, 114050, 34225,
    91413, 100666, 33555, 40869, 108, 232002, 9247, 119887, 9188, 83323, 30944, 29958, 27552, 408,
    50801, 172724, 22565, 251, 22624, 104104, 257556, 246959, 23004, 54956, 86781, 9538, 113820,
    119934, 89204, 55027, 50819, 153255, 127268, 181282, 80301, 100758, 33633, 170191, 262, 54571,
    170038, 155293, 231710, 241988, 164430, 271096, 86798, 22931, 34527, 27628, 247020, 120458,
    64556, 48312, 1177, 56163, 23264, 131372, 170142, 10529, 215181, 76322, 203597, 55446, 214027,
    55323, 246976, 196727, 99928, 10655, 37343, 55219, 160578, 27878, 170499, 23921, 241044,
    55403, 247002, 214095, 129511, 103473, 282399, 154023, 77163, 224312, 100913, 23255, 1236,
    120256, 183504, 223544, 31392, 1677, 98525, 39136, 34267, 1466, 119730, 10047, 127361, 197437,
    261263, 164512, 34887, 242972, 9840, 63768, 55976, 1027, 98597, 1452, 136911, 219933, 235670,
    76123, 30056, 236616, 23393, 225909, 64680, 10637, 91011, 28148, 127410, 215142, 1042, 35614,
    99623, 23860, 247062, 56017, 82229, 40343, 131074, 152038, 176783, 221558, 76585, 172868,
    11697, 11714, 181492, 155889, 247423, 11786, 128160, 37363, 247208, 232720, 110149, 77589,
    215997, 278694, 67935, 25722, 24946, 43751, 28358, 112246, 136967, 104975, 111566, 23050,
    222225, 127448, 10458, 100871, 188681, 37594, 1628, 76137, 111140, 64228, 213734, 147200,
    185475, 242253, 78081, 131730, 144283, 43127, 153152, 128094, 247379, 83821, 222534, 50373,
    92809, 220081, 85609, 220096, 197710, 235762, 172892, 56585, 114327, 185598, 121108, 11924,
    42350, 197756, 57938, 35805, 297690, 247168, 144963, 176829, 14273, 36235, 186168, 77010,
    247523, 121636, 14367, 192292, 77559, 154316, 105320, 251684, 200255, 3653, 247577, 14617,
    258659, 248990, 311086, 185763, 36052, 122333, 267594, 271314, 207463, 24596, 138874, 210704,
    4629, 166863, 155348, 42598, 153354, 311090, 123148, 170484, 99007, 201592, 192063, 285208,
    68309, 181811, 118413, 105818, 81613, 143435, 82470, 159660, 164760, 80559, 49902, 76346,
    63930, 131128, 55881, 219578, 80604, 65025, 102591, 165173, 164801, 155793, 311106, 98772,
    165217, 137985, 302184, 89649, 247312, 261269, 173382, 303242, 101545, 65384, 11625, 2078,
    2082, 2692, 247397, 103556, 247142, 39295, 128149, 247157, 86404, 105031, 201465, 240344,
    129628, 65564, 42307, 185331, 11395, 85618, 14220, 138401, 57969, 13125, 147505, 144983,
    15192, 103580, 132371, 93694, 237790, 130521, 281807, 143224, 181759, 92369, 303748, 201679,
    247231, 52607, 66865, 3717, 113862, 36066, 232739, 295101, 66922, 41814, 215553, 253204,
    282508, 68255, 265431, 175809, 173285, 177133, 13836, 165837, 247626, 67301, 270174, 114854,
    67343, 285243, 106720, 68409, 101824, 104042, 58619, 68471, 127963, 153633, 296472, 311135,
    148464, 16013, 5170, 210956, 87796, 259152, 90603, 263708, 16228, 227371, 16741, 311151,
    167476, 44470, 216854, 118641, 227933, 272673, 281548, 247800, 70619, 298111, 247845, 311163,
    81805, 284237, 223930, 123424, 251321, 178806, 267072, 123543, 273548, 196881, 302702, 84748,
    311169, 95438, 311195, 311208, 311218, 311237, 140817, 189619, 248195, 248221, 292165, 271910,
    273932, 60575, 18791, 248278, 311251, 289883, 72936, 310948, 311275, 248325, 311291, 199075,
    288272, 137064, 311306, 205826, 19225, 158472, 311326, 279521, 264595, 311328, 46999, 205134,
    187741, 311352, 286372, 19976, 9018, 311365, 248518, 231133, 108180]
private theorem eq28c0 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, -3, -3) (0, 1, 1)
  c28c0 = m28c0 := by decide +kernel
private noncomputable def c28c450 : List Nat :=
  [20842, 27109, 311384, 311392, 302339, 310961, 281327, 172502, 310985, 206695, 211611, 311416,
    281370, 142598, 248581, 142623, 200756, 286731, 255892, 276140, 248607, 183787, 308596,
    311437, 211291, 85234, 277980, 260687, 118835]
private theorem eq28c450 : m28c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, -3, -3) (0, 1,
  1) c28c450 = m28 := by decide +kernel
private theorem eq28 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, -3, -3) (0, 1, 1)
  (c28c0 ++ c28c450) = m28 := (fastChain eq28c0 eq28c450)
private noncomputable def c29 : List Nat :=
  [35, 22313, 37830, 214797, 50724, 119961, 225992, 98446, 91358, 201535, 40952, 55055, 9154,
    83285, 127146, 83161, 226073, 131055, 91790, 55540, 40789, 10229, 91489, 34832, 127315,
    248908, 48328, 133971, 100339, 119915, 183242, 10240, 64109, 22655, 196776, 10121, 31508,
    112341, 2366, 83796, 176488, 52581, 270952, 43408, 99783, 101744, 128465, 84281, 3159, 76775,
    103911, 63914, 236699, 51154, 120614, 170362, 23710, 52966, 249204, 147078, 185246, 3362,
    56777, 137457, 138031, 35764, 25273, 2720, 39301, 13164, 112583, 248972, 106093, 258675,
    12680, 248742, 248803, 4302, 57606, 177798, 247776, 103926, 310921, 152361, 178885, 311445,
    289817, 311456, 250016, 305565, 280768, 286238, 26988, 260230, 249060]
private theorem eq29 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -5, -5) (0, 1, 1) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 20 30 m29 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat :=
  [22261, 22313, 66, 40886, 50768, 50724, 119961, 38371, 9154, 22655, 91358, 48163, 63371, 9969,
    131651, 215066, 127336, 55540, 54867, 63240, 185213, 28753, 248693, 119915, 30012, 88426, 380,
    53029, 64298, 287246, 127146, 34755, 55055, 127315, 11045, 28399, 215153, 104496, 48328,
    50294, 117981, 3301, 215487, 252777, 294985, 101744, 175775, 84281, 3196, 80257, 22619, 10121,
    103911, 236699, 55682, 144863, 85892, 100259, 98810, 34363, 23974, 41584, 3362, 83796, 176488,
    215470, 138031, 120996, 155079, 171252, 163246, 153594, 249100, 226192, 57088, 197774, 39301,
    11899, 184914, 215367, 247547, 35396, 163594, 219834, 128465, 3881, 170817, 89864, 81012,
    216106, 305928, 220365, 57606, 177798, 16049, 118611, 247749, 311483, 247776, 140073, 271661,
    157617, 103238, 248104, 280772, 286238, 26878, 311499, 260230, 169788, 248890, 275683]
private theorem eq30 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -7, -7) (0, 1, 1) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 20 30 m30 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [22261, 22313, 214797, 66, 214824, 80207, 40886, 50768, 37830, 50724, 119961, 38371, 55055,
    63371, 83285, 215066, 91358, 48163, 22655, 127336, 102389, 248908, 91790, 54867, 119915,
    63240, 10229, 3159, 127146, 34755, 127315, 29927, 185213, 215153, 38747, 287246, 248693, 3301,
    57178, 294985, 84281, 181858, 91489, 210839, 10121, 28399, 236699, 55682, 85892, 41203,
    219650, 100259, 261406, 184909, 3362, 137457, 83796, 176488, 215470, 266319, 144180, 92201,
    163246, 249100, 39301, 11899, 13164, 67659, 247547, 170817, 89864, 106618, 216106, 305928,
    290431, 57606, 16049, 247749, 247776, 217103, 152361, 157617, 103238, 292003, 248104, 280772,
    286238, 292514, 311512, 296301]
private theorem eq31 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -5, -7) (0, 1, 1) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 20 30 m31 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [88356, 35, 40827, 27472, 100647, 119961, 131651, 9154, 225992, 98446, 111266, 55540, 40789,
    226073, 91489, 88426, 40956, 380, 183242, 10229, 100339, 34755, 34832, 83161, 48328, 258521,
    11045, 248908, 164555, 31508, 2366, 185246, 83796, 176488, 252777, 101744, 148058, 63240,
    22619, 200883, 85869, 10121, 63914, 83732, 114341, 51154, 10854, 63994, 34363, 112341, 109931,
    215310, 56777, 137457, 99733, 57088, 206358, 76979, 35396, 163594, 13362, 219834, 12680, 4302,
    52629, 57606, 177798, 237810, 140073, 293318, 271661, 283318, 311445, 229568, 113475, 275683,
    310755, 311533]
private theorem eq32 : m28 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -7, -5) (0, 1, 1) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 20 30 m32 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [54774, 102202, 80207, 35271, 257021, 37830, 214797, 34174, 50724, 98415, 127146, 119915,
    114050, 214824, 100666, 40869, 33565, 9286, 34225, 22655, 91358, 119887, 91427, 9188, 22565,
    172724, 83161, 408, 50801, 63371, 201535, 127315, 118895, 113820, 22624, 23004, 35357, 48163,
    54956, 54571, 9830, 146718, 83285, 91489, 196713, 170191, 55055, 302052, 302011, 242972,
    22931, 55219, 9758, 170499, 85892, 10229, 137184, 248908, 163436, 214027, 55323, 247002,
    99928, 23563, 127336, 76330, 34527, 51027, 223544, 196727, 210839, 10121, 23264, 82229,
    203597, 23495, 75977, 247020, 64109, 185128, 261263, 129511, 37343, 164430, 27740, 35614,
    10854, 219933, 64508, 76123, 30056, 188681, 37963, 64556, 10510, 100259, 10529, 248693, 9572,
    55976, 10242, 119730, 100871, 10047, 219650, 80496, 183504, 131074, 214095, 34887, 136967,
    91011, 215142, 98605, 131128, 127448, 52966, 250795, 64680, 128094, 92809, 67935, 9840, 63768,
    39140, 51145, 84070, 55881, 37594, 64228, 170415, 152038, 282973, 90047, 11625, 43127, 76587,
    11192, 247397, 92201, 220095, 143155, 249299, 247208, 77010, 78314, 52581, 77589, 215997,
    270174, 24892, 166640, 77885, 80559, 28358, 104975, 49902, 120614, 102542, 226253, 119104,
    261406, 302184, 185475, 24342, 261269, 185246, 154262, 224851, 137465, 11697, 226539, 147298,
    2082, 11714, 54617, 57855, 251731, 181492, 185598, 42350, 57938, 57178, 12520, 144963, 78240,
    209276, 13164, 132371, 186168, 118176, 122915, 101654, 247547, 128248, 137849, 290885, 248972,
    210695, 33983, 154316, 143224, 181759, 251684, 270952, 303748, 3653, 43408, 99783, 247577,
    258659, 122333, 295101, 271314, 93902, 66922, 210706, 84281, 41840, 170484, 201592, 192063,
    285208, 68309, 305928, 12873, 115510, 105818, 248742, 3159, 43751, 283064, 159660, 76775,
    134919, 1042, 111566, 222225, 63930, 165173, 92041, 164801, 236820, 104803, 147200, 176377,
    155660, 207056, 51415, 146901, 236573, 30220, 3362, 91037, 247336, 57745, 267534, 134235,
    137522, 2113, 85609, 220096, 197710, 247144, 232619, 122866, 201465, 118076, 185331, 136594,
    128160, 197756, 11395, 14220, 297690, 119145, 201656, 135014, 14273, 93694, 89790, 147595,
    281807, 122211, 192322, 250467, 122955, 15390, 14617, 67741, 207463, 123004, 253204, 132140,
    170810, 311090, 132514, 89864, 106618, 25835, 67339, 249151, 285243, 148223, 68409, 101824,
    84005, 290431, 58619, 85998, 93411, 4823, 57606, 153633, 129715, 91159, 101854, 209387,
    303944, 139177, 309189, 244030, 310908, 110535, 308951, 90603, 271432, 307736, 251936, 118641,
    186619, 154699, 227933, 247776, 272673, 298111, 295049, 311541, 301743, 117061, 217033,
    264074, 212376, 247930, 310929, 211203, 84748, 311558, 163006, 265561, 84882, 18314, 152812,
    292027, 289817, 140817, 251994, 187385, 294309, 135652, 252026, 248168, 311583, 268915,
    311594, 248278, 79643, 311456, 311251, 245570, 310948, 305565, 311612, 280772, 199075, 288272,
    311625, 137064, 61439, 205826, 19225, 239385, 46999, 255085, 97077, 206139, 249164, 292514,
    311512, 281106, 9018, 277613, 20577, 310834, 310961, 281327, 260509, 111787, 248581, 203402,
    29708, 308596, 304904, 175300, 211291, 98279, 310879]
private theorem eq33 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, -1, -3) (0, 1, 1) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [22261, 35, 52751, 119871, 104164, 258492, 40789, 50768, 75452, 86781, 119961, 164322, 246959,
    137150, 145488, 29927, 23230, 163294, 235939, 131055, 27878, 55800, 164711, 10458, 120256,
    278710, 29956, 29891, 64634, 38747, 1466, 133971, 243254, 263301, 83680, 81394, 241342,
    211856, 87299, 262729, 181858, 136659, 127410, 100912, 23860, 136907, 41203, 1524, 10567,
    91759, 263194, 261833, 303242, 234897, 306080, 121134, 15245, 132398, 258674, 156211, 138875,
    24617, 132456, 155348, 68871, 68471, 261747, 293930, 249530, 115859, 87820, 103926, 252444,
    311644, 233666, 225284, 233692, 309074, 196493, 266373, 27127, 256074, 277980]
private theorem eq34 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -1, -5) (0, 1, 1) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 20 30 m34 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [22261, 22313, 119871, 258482, 27695, 40886, 50768, 104096, 38371, 91413, 119961, 232002,
    229978, 55027, 86781, 29927, 252298, 56163, 164316, 262, 89204, 29891, 163294, 102389, 155293,
    55682, 246959, 282399, 86798, 256854, 27878, 109697, 231682, 10458, 40343, 83732, 23860, 1452,
    1466, 134941, 136907, 41203, 120256, 10637, 117951, 3301, 83821, 37363, 294985, 211856,
    114854, 63240, 154023, 127410, 100913, 99623, 127989, 38747, 50294, 127361, 263194, 10655,
    103477, 311106, 66486, 303242, 131730, 266319, 28988, 134190, 144180, 306080, 120849, 163238,
    165398, 190235, 185316, 173504, 13125, 176829, 247523, 114506, 138874, 132456, 132076, 2953,
    101358, 165837, 118413, 181858, 68471, 127963, 261747, 173312, 16013, 210956, 87796, 87820,
    311163, 81805, 311649, 233666, 103238, 7589, 46169, 187662, 187741, 286372, 269695, 27127,
    172502, 248607]
private theorem eq35 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -3, -7) (0, 1, 1) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 20 30 m35 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [22261, 22313, 52751, 119871, 104164, 27695, 100696, 40884, 50768, 80533, 38371, 91413, 119961,
    75452, 55027, 229978, 144828, 252298, 262, 29891, 29927, 183158, 163294, 102389, 76181, 9268,
    86798, 131055, 41008, 155293, 55800, 231682, 10458, 136907, 23120, 235939, 88433, 211856,
    87353, 29956, 88873, 1466, 134941, 91759, 11507, 3301, 258593, 263301, 83821, 189089, 87299,
    112997, 202646, 154023, 100913, 51161, 38747, 41203, 114159, 1524, 50294, 188663, 287246,
    263194, 10655, 51718, 49677, 311106, 66486, 65239, 251524, 57666, 28988, 306080, 33713,
    190235, 173504, 90156, 66084, 241342, 114510, 156211, 138875, 132456, 121684, 101358, 230721,
    114878, 68871, 181858, 136659, 261747, 115859, 87820, 252444, 190671, 233666, 309074, 262842,
    292013, 311670, 311687, 172502, 276142, 248607]
private theorem eq36 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -1, -7) (0, 1, 1) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 20 30 m36 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [35, 168, 258492, 91413, 40789, 50768, 104104, 119961, 232002, 27695, 80301, 34832, 98446,
    55027, 164322, 86781, 226073, 31145, 29927, 145488, 181282, 133971, 262, 89204, 246959, 80312,
    27880, 155293, 249217, 235939, 29958, 50819, 131055, 10458, 1466, 40343, 278694, 100758,
    127410, 99623, 164711, 1444, 41203, 1524, 120256, 83821, 190235, 247523, 106093, 278710,
    100913, 23860, 170362, 219578, 10567, 263194, 102591, 117951, 41585, 173382, 303242, 56775,
    234897, 131730, 153152, 51232, 2078, 247423, 258898, 39301, 121108, 121134, 13125, 36235,
    66809, 232720, 200255, 14551, 32011, 101281, 248990, 138874, 132456, 249366, 155348, 262729,
    68471, 259152, 103926, 81805, 233472, 273548, 59780, 309074, 248217, 271910, 273932, 289883,
    255351, 311384, 27127, 172502, 277980]
private theorem eq37 : m33 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -3, -5) (0, 1, 1) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 20 30 m37 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [35, 54774, 22313, 35271, 37556, 258492, 219417, 40827, 27472, 119988, 33555, 119887, 40290,
    22567, 246899, 9188, 127268, 100667, 164300, 408, 100647, 104104, 22619, 98446, 83161, 134801,
    9154, 113820, 40789, 143059, 251, 29958, 27628, 232002, 91489, 246959, 50819, 22624, 86781,
    131651, 131055, 80301, 34832, 55219, 226073, 55540, 33633, 111266, 231710, 27552, 88426,
    183242, 252545, 247020, 64556, 31373, 127598, 100339, 55533, 246973, 10229, 55323, 196727,
    224949, 214095, 63240, 242972, 23255, 143106, 120256, 197433, 1677, 130299, 222018, 27740,
    10240, 10256, 27880, 1177, 56017, 23710, 23921, 10047, 127361, 34830, 51154, 1444, 119730,
    144863, 76632, 23264, 48328, 40343, 42598, 224312, 104922, 112246, 136967, 101427, 34852,
    99623, 23860, 1236, 136911, 170362, 188681, 23393, 258521, 10929, 34363, 234897, 3717, 114558,
    112717, 13564, 42537, 58960, 166863, 42588, 24946, 262729, 93411, 52152, 25973, 200891, 85869,
    103911, 63914, 98525, 34267, 127410, 222225, 10854, 63994, 102542, 37594, 1628, 76137, 234891,
    131074, 111252, 112341, 25108, 311027, 147230, 152038, 2366, 247312, 43123, 153152, 201564,
    155195, 11697, 181492, 247423, 165501, 240344, 226395, 11924, 197882, 252777, 12487, 242330,
    147505, 144981, 36235, 13171, 272923, 143224, 106093, 3653, 3685, 4541, 248990, 311086,
    215997, 267594, 295101, 271314, 101744, 54155, 278694, 128465, 4629, 81613, 53000, 58619,
    153983, 77885, 57606, 63768, 39136, 23050, 164711, 10458, 219578, 102591, 165173, 164017,
    37355, 92601, 164861, 137985, 251123, 89649, 185475, 23773, 303242, 56777, 77323, 131730,
    183276, 203636, 86069, 144283, 215671, 65384, 11625, 221558, 53109, 35764, 25273, 165006,
    2082, 222532, 197976, 31563, 92214, 2720, 39295, 247461, 38843, 105027, 122866, 28246, 121521,
    121108, 76979, 127793, 92243, 121134, 175708, 185331, 77431, 128160, 43234, 42407, 25387,
    36007, 57928, 56662, 166293, 13125, 25436, 144963, 14277, 147572, 13362, 132410, 192292,
    250819, 4518, 80735, 135222, 201665, 52607, 232868, 36041, 145021, 258675, 207463, 249497,
    66922, 278710, 90286, 210706, 3902, 93223, 310532, 68461, 177487, 68471, 129715, 311710,
    162591, 115812, 177798, 16013, 69723, 311717, 250559, 273384, 139864, 227933, 247800, 251248,
    237810, 247845, 302647, 284237, 244773, 249769, 251321, 310929, 247983, 123543, 209621,
    251381, 311169, 17551, 249868, 271661, 283318, 311195, 311741, 311445, 311208, 311757, 311218,
    84882, 282466, 259978, 289883, 310948, 250016, 305565, 311291, 168547, 280768, 224148, 288286,
    311770, 168636, 152574, 205826, 96701, 158472, 282655, 145802, 90869, 26988, 97384, 151099,
    260230, 282732, 311058, 311782, 200663, 255382, 311799, 229568, 311384, 261225, 310961,
    239933, 242592, 113475, 129110, 310985, 151460, 49320, 151510, 50121, 304904, 256074, 62925,
    260687, 275683, 98295, 310750, 248660]
private theorem eq38 : m22 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, -3, -1) (0, 1, 1) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [257021, 91364, 119860, 117, 102363, 246917, 91, 30944, 83088, 50801, 225992, 22404, 75764,
    23033, 164322, 9830, 163285, 137150, 40956, 134868, 23524, 23004, 50878, 309318, 223544,
    31508, 9840, 91766, 249219, 99783, 3159, 33738, 83731, 1042, 100912, 75830, 64490, 241199,
    100871, 37628, 1319, 28069, 23974, 282973, 203331, 80719, 247577, 14684, 148061, 260931,
    159660, 41091, 224971, 252687, 80312, 1552, 1576, 104975, 114341, 55800, 76346, 23680, 28767,
    52966, 1524, 219666, 77247, 32221, 104605, 215310, 173750, 43149, 42137, 76585, 120961,
    120996, 261869, 2692, 77392, 92201, 153594, 56446, 282939, 184229, 201465, 252751, 65564,
    42307, 130042, 235781, 247168, 13164, 249299, 247548, 231768, 308850, 232995, 251684, 131414,
    58408, 24617, 215553, 132467, 283064, 91159, 311821, 271432, 70547, 26210, 250892, 289061,
    44970, 123607, 146488, 157595, 289815, 140817, 311837, 7955, 310681, 191550, 250181, 211291,
    311533]
private theorem eq39 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -5, -1) (0, 1, 1) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 20 30 m39 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [88356, 102363, 168, 119934, 246917, 83323, 30944, 50801, 63149, 98415, 158874, 34225, 262,
    172724, 251513, 225992, 137150, 23004, 380, 203597, 257556, 55446, 40956, 50878, 91413, 34887,
    55027, 296674, 37607, 223591, 219666, 223544, 31508, 129511, 9840, 215181, 91766, 1042,
    248908, 127448, 1466, 56163, 159401, 242253, 282973, 176783, 85618, 68516, 43751, 104138,
    1576, 114341, 75830, 120424, 23680, 236616, 28753, 28069, 164801, 104605, 117962, 109931,
    215310, 215981, 251535, 155750, 102868, 56585, 114327, 201465, 129628, 65564, 297690, 247169,
    80719, 186168, 35396, 163594, 231768, 251684, 303748, 258659, 113862, 36052, 36066, 219834,
    4302, 91159, 159660, 148464, 259152, 311842, 123424, 261554, 71383, 270781, 248518, 197176,
    281196, 311870, 27109, 211291, 311533]
private theorem eq40 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -7, -3) (0, 1, 1) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 20 30 m40 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [257021, 214797, 34174, 102363, 34225, 108, 127146, 83323, 225992, 114050, 98415, 50801, 172724,
    30944, 201535, 100843, 119934, 164322, 91413, 83285, 9830, 164430, 76322, 99928, 23004, 40952,
    56163, 223544, 37343, 83207, 76123, 247002, 31508, 129511, 282973, 99783, 34887, 9840, 100913,
    35614, 248908, 127448, 1466, 235670, 1319, 56877, 50373, 145949, 251684, 68516, 25722, 3159,
    43751, 159660, 28358, 91011, 1042, 55800, 98597, 170499, 100871, 55881, 52966, 261263, 183504,
    164801, 147200, 31538, 185246, 91037, 43149, 76585, 120996, 83821, 92201, 201465, 185598,
    65564, 42307, 235781, 14220, 297690, 247168, 13164, 249299, 186168, 77559, 248972, 308850,
    303748, 247577, 258659, 122333, 24617, 215553, 253204, 132467, 155348, 4302, 91159, 148464,
    59780, 289817, 140817, 297070, 137064, 9018, 248518, 310834, 211291, 310755]
private theorem eq41 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -5, -3) (0, 1, 1) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 20 30 m41 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [88356, 75527, 136153, 117, 102363, 246917, 30944, 119860, 83323, 50801, 158874, 23033, 75764,
    63543, 22404, 251513, 100843, 9830, 137150, 40956, 225992, 50878, 31508, 91, 34887, 251606,
    28405, 223591, 136922, 248690, 51297, 91766, 37605, 64490, 241199, 56163, 23680, 37628, 1297,
    28069, 219666, 77966, 109931, 203331, 85618, 80719, 68516, 99783, 43751, 99560, 33738, 1552,
    104975, 114341, 10847, 75830, 120424, 235670, 28753, 1319, 77247, 77975, 104605, 215310,
    23974, 251535, 173750, 282939, 184229, 65564, 38996, 247169, 249299, 231768, 42453, 209299,
    251616, 36066, 38050, 148061, 260931, 34424, 207705, 123424, 251354, 250892, 271570, 259434,
    44970, 71383, 123607, 155436, 197176, 281188, 311870, 191550, 235436, 311533]
private theorem eq42 : m38 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -7, -1) (0, 1, 1) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 20 30 m42 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [257021, 75439, 90912, 22295, 75452, 52751, 214797, 9188, 22404, 164322, 119871, 50789, 214824,
    242796, 91482, 100779, 22655, 279, 29956, 127146, 54937, 82146, 214813, 33555, 27524, 249185,
    48212, 214841, 27559, 230854, 100696, 127315, 34225, 82060, 55055, 9538, 229978, 118895,
    22596, 80333, 63371, 197575, 63474, 257048, 185108, 302052, 229965, 196713, 54395, 31170,
    210839, 173110, 137184, 200170, 9832, 41001, 131055, 9921, 41008, 252298, 75937, 170080,
    144845, 163294, 136173, 242858, 248908, 80490, 55717, 41373, 10854, 76814, 222225, 170362,
    103465, 136200, 109667, 215143, 206011, 33865, 944, 80748, 55800, 54051, 82349, 30056, 64036,
    263194, 170238, 98619, 247002, 99928, 105082, 1067, 136907, 11108, 1628, 86934, 91759, 241154,
    86031, 64612, 23563, 231044, 23577, 134919, 131678, 23495, 11087, 235939, 249212, 89150,
    104293, 89398, 219625, 89561, 256868, 86716, 31500, 38145, 28127, 80559, 82313, 88873, 27740,
    1184, 137249, 10510, 127349, 27842, 49902, 63955, 263221, 164630, 206313, 76181, 31485, 10242,
    243062, 64508, 64217, 75977, 10655, 91015, 55613, 309303, 28358, 1576, 64403, 39140, 64885,
    207056, 163444, 261833, 137591, 65025, 24312, 159047, 159139, 164846, 221521, 248752, 53053,
    49604, 226253, 311887, 176377, 155660, 188865, 247271, 92650, 102597, 146901, 188764, 89986,
    154262, 226323, 224851, 91037, 251143, 2498, 201615, 147298, 41472, 153772, 137727, 65480,
    215531, 143155, 243158, 173262, 137558, 263347, 3239, 164797, 49677, 297332, 93502, 89638,
    89738, 161282, 200866, 155678, 260794, 159089, 87154, 2333, 14206, 12266, 2418, 232974, 78104,
    120641, 147092, 155544, 137479, 155081, 137520, 181658, 235053, 80698, 137785, 122855, 252348,
    232619, 31771, 101041, 243178, 311890, 11395, 173826, 81349, 307478, 309696, 112053, 119180,
    258674, 216032, 156225, 3902, 177136, 87353, 305268, 39123, 283044, 30309, 67585, 263301,
    38798, 303629, 241538, 211983, 53089, 23987, 56310, 234897, 1968, 30108, 92201, 279759,
    185290, 100025, 11865, 185598, 25372, 263343, 81340, 143304, 28585, 87465, 112542, 226782,
    90156, 249299, 250945, 102730, 132398, 226409, 159445, 66749, 132014, 103614, 308850, 147610,
    250467, 43398, 209300, 32011, 243796, 93130, 99783, 248986, 185729, 256326, 67741, 138219,
    295112, 197891, 67866, 138875, 24617, 50464, 93902, 209339, 278710, 243628, 4613, 14684,
    175785, 36386, 211856, 163633, 58530, 87299, 119250, 48595, 165759, 249416, 122475, 249425,
    138303, 133784, 278617, 68148, 165782, 77663, 230721, 263450, 166569, 15494, 249151, 24892,
    68858, 81589, 248742, 207339, 114946, 310528, 101838, 25926, 14047, 89897, 92501, 14095,
    85998, 173650, 284826, 261523, 293930, 101854, 209387, 261478, 260863, 121356, 185909, 128094,
    3469, 28535, 102913, 147316, 127652, 231460, 118161, 161670, 101654, 14331, 128248, 114494,
    263372, 58125, 122134, 293898, 152932, 156151, 263292, 248972, 250505, 78314, 200775, 52581,
    112665, 14469, 251684, 37703, 101725, 4525, 181596, 143348, 39496, 14551, 258659, 276397,
    30464, 249497, 4629, 106298, 114615, 68065, 132084, 134299, 166390, 43589, 29212, 262715,
    66199, 206474, 249388, 253427, 154383, 144400, 173272, 131213, 129542, 106557, 253350, 166451,
    118393, 216081, 83980, 132514, 243405, 143270, 256947, 191768, 152088, 42929, 238263, 92469,
    133806, 68871, 110343, 112977, 93411, 43751, 153983, 123299, 285046, 15145, 118158, 24342,
    215486, 57938, 132327, 242309, 226744, 58710, 138058, 296439, 66084, 67688]
private theorem eq43c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [39422, 84214, 154316, 159235, 307501, 3826, 33763, 293864, 24728, 308872, 263461, 39710,
    148334, 148338, 249530, 139061, 311905, 311930, 263504, 110397, 139177, 309189, 311948,
    311957, 311975, 295220, 309417, 286926, 251900, 43894, 52186, 308680, 209407, 32666, 94474,
    190415, 214448, 263545, 206126, 311988, 263571, 312005, 275947, 295239, 107134, 312018,
    222749, 212039, 296968, 15884, 157011, 242721, 233149, 263584, 43969, 312041, 177985, 154530,
    90533, 312059, 312064, 276589, 263638, 167007, 263660, 44095, 148692, 258233, 312093, 212125,
    312098, 308951, 278778, 257157, 307736, 294792, 244332, 139593, 198568, 16266, 16312, 312117,
    44290, 5421, 204245, 233341, 263769, 263776, 116573, 273230, 312139, 312155, 253900, 309217,
    259311, 263850, 265831, 182139, 263900, 263907, 36595, 263920, 204307, 119540, 167612, 263992,
    94735, 91271, 94736, 107632, 312167, 298055, 247771, 100162, 154699, 312178, 44664, 44681,
    149406, 312195, 309857, 312216, 311541, 278502, 191299, 54231, 117061, 217033, 103132, 157314,
    264025, 254104, 157339, 309449, 59269, 240607, 264074, 312238, 40589, 264080, 160175, 59330,
    182273, 70930, 184784, 90750, 309922, 312242, 287745, 6175, 312271, 250874, 244817, 312285,
    44867, 59601, 100533, 264195, 305345, 140221, 133856, 274625, 59724, 266209, 238932, 45090,
    312302, 312312, 59780, 312333, 266226, 123719, 312351, 45255, 309982, 268369, 45348, 225284,
    309074, 259466, 208534, 259484, 149828, 95553, 308827, 306615, 6992, 45800, 244970, 312363,
    309266, 245017, 150129, 256698, 146251, 95783, 45922, 312383, 262234, 214072, 289766, 46063,
    268596, 263055, 310063, 179164, 263123, 259807, 81851, 245264, 46238, 81865, 245281, 307267,
    88023, 312388, 168529, 264316, 145450, 264330, 264342, 310116, 295847, 283636, 124831, 309490,
    312402, 312429, 312432, 312459, 194113, 301202, 306113, 183457, 312471, 46509, 205954, 289930,
    46524, 8335, 168737, 239385, 264538, 312482, 309181, 250060, 163048, 312499, 283931, 84989,
    152641, 125480, 260179, 158662, 290370, 312522, 218238, 73443, 264662, 312532, 97054, 180001,
    264696, 264710, 19992, 249164, 264736, 303201, 245997, 73667, 246000, 305952, 97352, 260205,
    134796, 151088, 312550, 312561, 203079, 218795, 20577, 246312, 250677, 310834, 189875, 180565,
    194670, 175062, 118766, 261235, 47521, 108634, 264853, 219016, 47594, 277738, 172544, 235447,
    260560, 126484, 250234, 130222, 312590, 129141, 151589, 308513, 126556, 255555, 264943,
    199711, 180785, 264972, 264986, 196566, 151724, 151750, 265004, 142516, 136035, 265011,
    265055, 47738, 199854, 288893, 265056, 153898, 194913, 21713, 88228, 219208, 312600, 183765,
    119044, 208983, 299489, 200021, 172615, 255944, 201270, 312615, 172676, 21908, 98098, 272436,
    312630, 109307, 21935, 183799, 151805, 281470, 75222, 142909, 85255, 48050, 263152, 48104,
    195245, 310755, 169943, 22247]
private theorem eq43c450 : m43c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1)
  c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, 1, -1) (0, 1, 1) (c43c0
  ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [221771, 30, 75421, 80207, 27488, 143016, 205, 164278, 63124, 249173, 63179, 143031, 49498,
    50726, 9179, 75605, 151904, 119891, 52552, 412, 129871, 38284, 111939, 99638, 35357, 75516,
    127002, 38348, 22449, 312642, 99550, 103763, 242680, 75843, 209093, 9447, 158990, 9268, 9513,
    117767, 146750, 100832, 37252, 100760, 88395, 155056, 85365, 120090, 76022, 222148, 27666,
    89253, 134834, 35369, 250422, 185179, 258521, 64680, 10616, 120044, 1524, 176355, 241055,
    162695, 172817, 9372, 151921, 35615, 170387, 797, 223572, 76760, 84052, 51673, 25075, 38586,
    104452, 104492, 119730, 91843, 266028, 164744, 41392, 265253, 197270, 155290, 41317, 114173,
    91925, 10047, 120546, 940, 164543, 252942, 200891, 164752, 10158, 129455, 81036, 27858, 55791,
    100912, 131128, 10475, 257056, 55861, 76834, 31605, 55533, 121011, 243365, 34561, 13446,
    90185, 258797, 132436, 306212, 265319, 284440, 309406, 32516, 166543, 41948, 66337, 184585,
    1011, 51290, 101087, 104434, 101435, 55625, 1413, 38747, 35837, 129460, 117879, 226039,
    114159, 82170, 112035, 104789, 253165, 188849, 202478, 155847, 78021, 312665, 242268, 163107,
    308640, 121286, 2562, 261885, 282976, 37912, 243328, 164987, 56998, 104863, 25316, 258622,
    43275, 3587, 252908, 270952, 134256, 202662, 87497, 122961, 271193, 58838, 128410, 224087,
    165618, 123004, 177505, 156211, 175756, 3905, 283109, 127873, 4055, 253331, 238235, 122608,
    105678, 166489, 166550, 270174, 265305, 77164, 103492, 23378, 88919, 247046, 30203, 82535,
    161078, 37354, 307441, 28468, 2269, 92638, 65668, 11525, 117926, 92677, 283019, 166026, 64926,
    215621, 185219, 287297, 209239, 164223, 240306, 57666, 258422, 31709, 159204, 303242, 82283,
    90016, 153308, 249462, 195322, 207116, 41631, 173758, 144161, 3426, 51224, 4380, 266076,
    144955, 2083, 57816, 3532, 56923, 155909, 42240, 252749, 43234, 252720, 130042, 235781,
    276321, 293955, 235709, 197466, 223635, 191352, 267378, 295163, 198229, 122231, 192319,
    192332, 118235, 190301, 312679, 105392, 90228, 159516, 177494, 166818, 58475, 67927, 205686,
    121690, 152214, 156271, 216068, 123025, 121768, 216206, 67098, 145040, 177632, 118928, 67339,
    78719, 41975, 87754, 263555, 307639, 312691, 113120, 238564, 307673, 263119, 256404, 113136,
    309435, 148662, 265498, 308937, 266860, 69778, 259144, 49799, 70402, 287665, 221656, 309830,
    281512, 294142, 113244, 254255, 257755, 71421, 149690, 123687, 130614, 312708, 289497, 17593,
    230189, 233692, 312727, 287881, 307912, 312741, 312763, 217326, 17768, 72023, 168101, 312777,
    152789, 36766, 265871, 288203, 266518, 19123, 312796, 312801, 61422, 84951, 312831, 125502,
    179865, 190965, 290053, 258364, 312836, 245884, 312849, 20067, 188181, 288503, 113423, 304824,
    108456, 108476, 308455, 135880, 196061, 239966, 180681, 85113, 108664, 312869, 302435, 312895,
    302457, 180973, 312909, 151768, 312922, 246714]
private theorem eq44 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, 3, -1) (0, 1, 1) c44 =
  m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [38256, 91407, 50221, 169953, 37299, 40849, 155140, 22533, 109571, 80533, 246930, 127213, 83088,
    230831, 54368, 34221, 80294, 271070, 9286, 34284, 22796, 241999, 240224, 75475, 76207, 31806,
    183521, 103942, 64519, 23738, 54533, 89538, 76791, 249246, 104417, 109633, 56673, 55840,
    80814, 151962, 182993, 307387, 290826, 220054, 170707, 289264, 57407, 215911, 24826, 33628,
    261602, 76775, 80401, 260708, 23358, 50284, 38727, 86844, 163078, 10071, 207171, 28913,
    192093, 252800, 197951, 235511, 3488, 252822, 85602, 121095, 56670, 66808, 230917, 243579,
    266106, 247588, 12659, 165705, 156283, 222493, 222603, 93301, 258448, 284668, 309551, 71427,
    308760, 124252, 85005, 308392, 312930, 288522, 74283, 196034, 97791, 20927, 312952, 312973]
private theorem eq45 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 7, -1) (0, 1, 1) c45 =
  m45 := by decide +kernel
private theorem sp45 : fastSparse 20 30 m45 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [54784, 27593, 37830, 37299, 242821, 136, 219458, 109571, 22796, 91427, 91358, 80533, 27936,
    155140, 40935, 80294, 54899, 242810, 219441, 9686, 129425, 271070, 76042, 55468, 34284, 344,
    80814, 163436, 134087, 134858, 64634, 240224, 137266, 34527, 118076, 57407, 76207, 9572,
    28424, 23861, 23254, 163078, 55881, 63819, 10071, 215609, 226257, 43324, 118208, 289264,
    66930, 24826, 211402, 285208, 159323, 127438, 155276, 51137, 63930, 127448, 100871, 219650,
    52966, 188663, 64228, 2236, 243252, 92073, 102416, 87149, 236573, 3362, 192093, 243302,
    247336, 3410, 65384, 28988, 54609, 247427, 98691, 243209, 36291, 143215, 242136, 4480, 247577,
    122333, 232907, 173844, 175797, 14747, 41840, 266960, 222493, 41880, 171500, 222603, 192063,
    171702, 300678, 87820, 116802, 304270, 196643, 100195, 310018, 292372, 182821, 255968, 308596]
private theorem eq46 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 5, -3) (0, 1, 1) c46 =
  m46 := by decide +kernel
private theorem sp46 : fastSparse 20 30 m46 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [38256, 37299, 119941, 54899, 40849, 109571, 155140, 80533, 91358, 127049, 246930, 242821,
    35310, 27936, 34221, 22796, 9286, 344, 52536, 86953, 75808, 102414, 34284, 241999, 219441,
    76207, 27963, 134819, 104431, 103942, 163436, 240224, 34527, 151962, 9572, 99945, 28424,
    249246, 63930, 55881, 63819, 80814, 290826, 128125, 24441, 118076, 185367, 289264, 24826,
    33826, 80401, 160492, 23358, 50284, 109633, 30169, 86844, 182993, 65279, 236573, 87021,
    192093, 66529, 3410, 28988, 3488, 252822, 170707, 130482, 85602, 127500, 176425, 54526,
    230917, 4480, 118208, 192352, 32382, 266106, 232907, 57479, 222493, 215911, 171500, 105584,
    144546, 192063, 285208, 171702, 258456, 304270, 284668, 309551, 312980, 100195, 124252,
    282180, 292372, 73466, 188122, 97791, 312973, 255737]
private theorem eq47 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 7, -3) (0, 1, 1) c47 =
  m47 := by decide +kernel
private theorem sp47 : fastSparse 20 30 m47 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [54784, 164249, 22533, 169953, 37299, 40849, 75475, 155140, 75764, 80533, 22796, 54368, 83088,
    127213, 242810, 104228, 271070, 9286, 34284, 31145, 52560, 344, 49534, 241999, 163436, 240224,
    9572, 249246, 55995, 57407, 211402, 261602, 224971, 23358, 89538, 76791, 23860, 63930, 56673,
    163078, 52966, 182993, 307387, 121095, 118076, 122333, 36408, 165705, 156283, 215911, 285208,
    76775, 80401, 160492, 260708, 130283, 83731, 30151, 23820, 155276, 22834, 109633, 86834,
    100871, 10229, 151962, 177189, 251112, 2236, 243252, 65113, 266928, 102416, 147030, 312994,
    235028, 87149, 236573, 207171, 28913, 3362, 192093, 56775, 215671, 65384, 235511, 3488, 3516,
    252822, 56670, 114523, 36291, 230917, 118208, 4558, 29148, 173844, 175797, 14747, 222493,
    41880, 222603, 52120, 192063, 252380, 307627, 285472, 244493, 71427, 26388, 100195, 124252,
    295913, 266373, 313022, 266563, 308392, 188193, 74283, 20927, 97804, 175178, 255968, 308602]
private theorem eq48 : m44 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 5, -1) (0, 1, 1) c48 =
  m48 := by decide +kernel
private theorem sp48 : fastSparse 20 30 m48 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [30, 261378, 35271, 80207, 54784, 34174, 27593, 37830, 22565, 91358, 219458, 48163, 91427,
    80281, 119890, 104164, 63177, 137150, 242821, 83527, 98415, 143031, 114050, 75605, 50724,
    27936, 35357, 412, 80533, 443, 40935, 129419, 38348, 55015, 9268, 344, 83161, 119915, 54344,
    29891, 271070, 183158, 129425, 209093, 29927, 137229, 22919, 170099, 170160, 267318, 151921,
    215035, 88395, 219650, 82229, 1524, 63492, 28424, 176355, 137266, 55468, 243091, 223544,
    100259, 265237, 76042, 76395, 241055, 163436, 129511, 242879, 185213, 114173, 85892, 118908,
    188663, 34527, 134087, 86953, 34319, 35341, 64680, 202249, 9686, 76760, 23254, 64634, 131128,
    34297, 243014, 117879, 91740, 112109, 83382, 23729, 214027, 183013, 10616, 9840, 48444, 84058,
    119730, 170499, 10047, 52966, 111508, 82170, 64228, 162695, 76207, 159323, 129455, 51145,
    91902, 100871, 55881, 188681, 247020, 120387, 243219, 104829, 66922, 9572, 77164, 103492,
    98605, 127448, 38747, 83547, 183504, 80604, 243254, 236820, 65687, 87149, 56731, 197815,
    258622, 11362, 118076, 235709, 43279, 2740, 102231, 87497, 118241, 53491, 211372, 222603,
    170484, 265305, 113032, 57606, 76775, 243078, 100855, 127438, 111566, 114159, 104789, 37354,
    243130, 104803, 147208, 11507, 290935, 34955, 78021, 243302, 243418, 163122, 76918, 2649,
    48420, 56923, 235758, 65446, 252332, 247427, 24481, 11358, 270302, 24557, 177309, 210695,
    252908, 242136, 39463, 181759, 4480, 92365, 270952, 118208, 3653, 247577, 57407, 122333,
    232907, 123004, 156211, 67935, 121690, 243638, 253204, 105517, 253421, 53477, 121789, 216206,
    159601, 41880, 171500, 115355, 42801, 232955, 198334, 68812, 52115, 122541, 311090, 165822,
    24826, 211402, 285208, 252380, 166640, 112997, 4284, 313037, 105870, 91159, 159660, 188833,
    37903, 104975, 1413, 1042, 63930, 120614, 144470, 42019, 265349, 309674, 166026, 236573,
    13004, 98675, 251524, 144147, 262141, 57666, 282973, 184186, 159204, 247336, 3410, 57745,
    53339, 66564, 51224, 28988, 230029, 39272, 11714, 247397, 54609, 223412, 56948, 265391,
    183608, 201465, 42307, 197756, 243209, 14220, 189114, 122206, 42467, 243563, 122211, 122955,
    201679, 147945, 313046, 118285, 295101, 177494, 41840, 111287, 216064, 313069, 276412, 148175,
    77629, 77640, 123133, 42899, 309406, 81006, 166550, 257381, 270174, 67339, 192063, 92454,
    13939, 148223, 105818, 165914, 99032, 53250, 195541, 82727, 136659, 4823, 58658, 261747,
    129715, 271332, 197067, 251875, 103038, 281823, 177976, 113120, 307673, 263105, 69602, 256400,
    313079, 265498, 204189, 44109, 87820, 309764, 235227, 211545, 182001, 16352, 5394, 207981,
    84539, 195662, 178267, 70364, 116802, 81724, 313103, 107626, 204355, 178616, 274563, 295049,
    32840, 71253, 196643, 233666, 233692, 265561, 265578, 39833, 168101, 100195, 256687, 254494,
    291931, 168372, 289817, 273869, 313112, 266373, 46620, 46682, 313126, 308266, 283897, 313151,
    8740, 19720, 19795, 230769, 245884, 301365, 255085, 269345, 288449, 311687, 50526, 290125,
    303708, 158806, 313163, 188181, 313175, 108481, 234651, 260509, 119695, 310418, 142420,
    313196, 246714, 169655, 255968, 313208, 277923, 308596]
private theorem eq49 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, 1, -3) (0, 1, 1) c49 =
  m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [221771, 119941, 143016, 219441, 22449, 40884, 38284, 38381, 75843, 127159, 100832, 99638,
    37252, 27963, 242810, 9513, 100760, 134868, 225892, 170191, 203562, 64299, 35310, 109520,
    9447, 23820, 104492, 51161, 55989, 64715, 99550, 158990, 117767, 30203, 63819, 164543, 224087,
    226071, 51290, 55791, 231682, 10229, 247046, 91925, 223572, 92073, 284163, 134256, 58475,
    52107, 100912, 23861, 10475, 88919, 35327, 235730, 85572, 51718, 253165, 155847, 80842, 2337,
    164223, 90016, 3426, 130471, 48667, 12389, 252751, 43234, 197466, 243365, 186193, 42452,
    13418, 58278, 138519, 98965, 58838, 51527, 132076, 166366, 266960, 121768, 253331, 32516,
    78719, 263555, 171885, 276686, 70184, 6054, 289497, 289535, 295614, 313224, 282180, 313246,
    313261, 182821, 246442, 197201, 135984]
private theorem eq50 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 3, -5) (0, 1, 1) c50 =
  m50 := by decide +kernel
private theorem sp50 : fastSparse 20 30 m50 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [22261, 75421, 49463, 22542, 40869, 127159, 232092, 40884, 50768, 50801, 119963, 219441, 38381,
    22344, 27963, 86274, 127080, 9883, 54571, 35310, 146718, 104239, 10097, 170191, 76049, 22624,
    117767, 270113, 37583, 155276, 51161, 134941, 41203, 30203, 76838, 265749, 64715, 165684,
    220397, 99536, 159021, 63819, 23120, 55511, 92073, 226539, 33713, 42213, 206369, 173867,
    291029, 201592, 114878, 90954, 155293, 23861, 231682, 102542, 10229, 37594, 64567, 206030,
    261263, 258534, 235730, 164801, 93524, 3301, 284163, 78116, 91968, 65807, 2078, 163238,
    166206, 85609, 185331, 271314, 51526, 132076, 210704, 223453, 136310, 68182, 112896, 28655,
    153023, 25835, 285243, 115573, 132166, 202646, 301743, 295614, 311670, 236434, 137064, 313275,
    246442, 281327, 294663, 21421, 52473, 191223, 276142]
private theorem eq51 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 1, -7) (0, 1, 1) c51 =
  m51 := by decide +kernel
private theorem sp51 : fastSparse 20 30 m51 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [22261, 75421, 22542, 143018, 127159, 40884, 50782, 38276, 119963, 219441, 38381, 75843, 86274,
    27963, 9513, 9883, 170191, 80814, 54571, 85320, 35310, 109520, 104239, 10097, 51161, 89711,
    9447, 313282, 37583, 23230, 55749, 104494, 41203, 30203, 164543, 224960, 100912, 231682,
    91933, 63819, 23120, 76838, 120169, 223572, 92073, 130471, 33713, 165684, 28622, 90317,
    186126, 9372, 90954, 51290, 55791, 1201, 23861, 37594, 120337, 64567, 206030, 235730, 265253,
    11414, 164801, 48510, 93524, 154208, 137977, 65239, 155719, 56240, 284163, 78116, 65807,
    166206, 43234, 197466, 132456, 51527, 132076, 84269, 121768, 219856, 68178, 52107, 153023,
    25835, 123220, 78719, 106739, 132166, 77824, 105849, 70499, 189353, 313296, 299783, 289535,
    295614, 236434, 302984, 312796, 168608, 137064, 97062, 176172, 281327, 135984, 313325, 313342,
    181105]
private theorem eq52 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 3, -7) (0, 1, 1) c52 =
  m52 := by decide +kernel
private theorem sp52 : fastSparse 20 30 m52 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [22257, 221771, 49463, 22542, 40869, 143016, 22449, 40884, 22344, 38381, 9513, 242810, 9447,
    9286, 225892, 256854, 170191, 104239, 64715, 117767, 155276, 104494, 247046, 30203, 223572,
    58475, 99536, 54571, 76123, 63819, 37594, 64299, 165217, 76587, 206369, 173867, 165684,
    136310, 122570, 32516, 153023, 285243, 51290, 100912, 23860, 231682, 10229, 76838, 35327,
    55511, 235730, 93524, 164223, 145832, 43234, 243365, 271314, 166819, 51526, 173844, 132076,
    266960, 4012, 66246, 28655, 25835, 132530, 78719, 271432, 208073, 289535, 72023, 313224,
    137064, 162258, 313275, 313246, 310961, 246442, 133289, 281327, 21421, 21681]
private theorem eq53 : m49 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 1, -5) (0, 1, 1) c53 =
  m53 := by decide +kernel
private theorem sp53 : fastSparse 20 30 m53 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c54c0 : List Nat :=
  [16, 261378, 80207, 37830, 27488, 49498, 91358, 9179, 143018, 205, 119941, 91427, 242821,
    219441, 63179, 119890, 104164, 136, 75843, 224839, 143031, 75605, 109571, 155140, 99550,
    222148, 412, 80533, 27936, 50724, 103763, 9268, 38284, 75808, 9447, 344, 54344, 9513, 38348,
    34746, 54899, 109520, 27963, 158990, 214991, 151904, 203562, 226071, 100832, 85365, 29927,
    35310, 29891, 158942, 51161, 50869, 9686, 91577, 76022, 37583, 215035, 129511, 242680, 64680,
    55410, 10616, 27772, 114173, 164744, 80814, 99606, 183013, 104264, 99945, 76042, 176355,
    64068, 241055, 55468, 134087, 64567, 86953, 102414, 100259, 88395, 51114, 104494, 266028,
    219650, 184643, 137266, 162695, 34527, 120341, 196720, 313282, 90954, 63763, 81036, 35615,
    23861, 55861, 64228, 163436, 64260, 223572, 184585, 103492, 1011, 51673, 119730, 63819, 10047,
    793, 188663, 50420, 265253, 76207, 151921, 9572, 77164, 48444, 234875, 51137, 64634, 34297,
    30169, 257056, 91933, 76834, 91740, 10071, 247020, 120169, 38449, 50992, 159323, 51290, 55791,
    100912, 10206, 91902, 63930, 23254, 85892, 41392, 82170, 164543, 104789, 82535, 243252,
    161593, 104803, 155847, 161244, 189922, 78021, 159204, 258622, 185367, 186193, 110113, 87497,
    118241, 224087, 66922, 66930, 28622, 211372, 24826, 166543, 76775, 10158, 129455, 127438,
    1413, 23378, 120614, 131128, 38747, 35837, 129460, 266921, 30203, 55881, 52966, 183504, 98635,
    243219, 253165, 92073, 104829, 226257, 65685, 92679, 65279, 65768, 87021, 84122, 251524,
    144147, 262141, 308640, 243302, 90016, 243418, 299545, 3410, 76918, 57745, 238062, 54609,
    56923, 24441, 57125, 293955, 43279, 197466, 177309, 99769, 198229, 143215, 270952, 118208,
    138519, 202662, 203787, 192352, 247577, 118285, 122333, 232907, 58838, 154176, 165618, 177494,
    156211, 121684, 51527, 252942, 313346, 3905, 265319, 266960, 216064, 222493, 216206, 219856,
    53491, 253331, 171500, 4128, 128567, 52107, 122608, 311090, 114826, 285208, 192078, 67367,
    105818, 166640, 185800, 112997, 43787, 105849, 91159, 159660, 188833, 243078, 34860, 100855,
    1042, 22834, 127448, 88919, 188681, 51718, 266928, 37354, 236820, 50336, 166000, 283023,
    236573, 242268, 39169, 313361, 13006, 209239, 3362, 192093, 57666, 66529, 247336, 290826,
    53339, 65807, 190125, 3426, 51224, 11676, 28988, 11192, 11205, 266076, 83680, 252332, 155909,
    48667, 25316, 24481, 43234, 235781, 12461, 235709, 122206, 210695, 252908, 4480, 192322, 2786,
    32028, 34561, 32382, 266106, 312679, 4597, 105467, 123004, 93883, 67927, 175797, 41840,
    253245, 283109, 127887, 177004, 266844, 223740, 121768, 148175, 115355, 66230, 78589, 77629,
    123133, 115419, 166550, 257381, 78719, 106739, 68324, 253389, 206412, 106816, 67414, 39685,
    201415, 50040, 77824, 43771, 77092, 136659, 57606, 186126, 129719, 197067, 103038, 263555,
    267027, 15905, 312691, 113116, 113120, 263105, 69602, 197074, 265498, 204189, 266860, 87820,
    313381, 214486, 313403, 161131, 171885, 276686, 70184, 263831, 257471, 313412, 116802, 107626,
    313427, 118660, 186667, 189353, 254069, 313296, 17180, 135449, 307824, 304270, 300945, 313451,
    6461, 312980, 289497, 233666, 6734, 233692, 272262, 306602, 313465, 295614, 17768, 175513,
    132874, 313224, 100195, 36766, 36770, 124334, 168372, 313479, 313499, 313513, 289792, 39867,
    233843, 289817, 311672, 236434, 302984, 96602, 312796, 168608, 282180, 204976, 168691, 313126,
    306817, 240697, 292372, 172322, 133096, 313523, 258364, 245884]
private theorem eq54c0 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, 3, -3) (0, 1, 1)
  c54c0 = m54c0 := by decide +kernel
private noncomputable def c54c450 : List Nat :=
  [301365, 312849, 97062, 50526, 187815, 125921, 33230, 97328, 303708, 187883, 97588, 313543,
    313261, 272133, 113423, 294643, 62502, 108476, 108481, 312869, 302435, 135984, 302457, 312909,
    313554, 312973, 312922, 313569, 255968]
private theorem eq54c450 : m54c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, 3, -3) (0, 1, 1)
  c54c450 = m54 := by decide +kernel
private theorem eq54 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, 3, -3) (0, 1, 1)
  (c54c0 ++ c54c450) = m54 := (fastChain eq54c0 eq54c450)
private noncomputable def c55 : List Nat :=
  [38256, 221771, 164278, 63124, 129871, 38381, 146750, 127002, 22796, 99638, 120090, 155056,
    22449, 100760, 209093, 34284, 27666, 52536, 134834, 1524, 185179, 127115, 35357, 37252, 940,
    55533, 23585, 28424, 240224, 89379, 261885, 247427, 104863, 104716, 241200, 177505, 165698,
    9372, 111939, 224960, 80401, 104434, 185213, 101435, 55625, 155290, 117879, 226039, 65294,
    130317, 41432, 82283, 37912, 121011, 252822, 170707, 252749, 24549, 57479, 43548, 105584,
    144546, 67098, 101377, 270174, 171702, 71421, 312763, 310018, 124252, 288203, 125502, 20067,
    196061, 239966, 108664, 234733, 237166]
private theorem eq55 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 7, -5) (0, 1, 1) c55 =
  m55 := by decide +kernel
private theorem sp55 : fastSparse 20 30 m55 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [22257, 75421, 27593, 127018, 80281, 35271, 50782, 40884, 34174, 22565, 38381, 119963, 22919,
    443, 55115, 129425, 98415, 119915, 83527, 10097, 265237, 28424, 91907, 170075, 48163, 9372,
    1524, 211402, 219458, 127115, 129419, 170191, 10121, 23845, 37594, 23729, 258534, 163122,
    33713, 105517, 90317, 153023, 209093, 242879, 28707, 185213, 112231, 231682, 170499, 89711,
    82229, 214027, 265775, 48510, 137977, 28833, 87149, 65247, 2337, 266339, 188953, 65446, 42307,
    104716, 241200, 24549, 105562, 41880, 52115, 81006, 270174, 102773, 195541, 4284, 58658,
    181634, 256400, 265510, 70364, 274563, 301753, 19189, 230769, 313585, 208917, 292887, 313613,
    52475, 313342, 169788]
private theorem eq56 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 5, -7) (0, 1, 1) c56 =
  m56 := by decide +kernel
private theorem sp56 : fastSparse 20 30 m56 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat :=
  [22257, 75421, 127018, 50782, 40884, 22565, 38381, 119963, 127002, 83527, 98415, 119915, 435,
    146750, 267253, 55115, 265237, 155056, 170075, 9372, 10121, 86844, 23729, 48163, 163384,
    27666, 52536, 1256, 133970, 258534, 219458, 127115, 22919, 129419, 112231, 23585, 23845,
    117869, 940, 206030, 243246, 261885, 33713, 200825, 177505, 249351, 105517, 90317, 94040,
    63285, 111939, 28707, 101087, 185213, 120546, 89711, 82229, 214027, 265775, 92591, 65138,
    102416, 312994, 28833, 156093, 159168, 65247, 130317, 170579, 2337, 128031, 266339, 100399,
    67623, 121011, 121095, 12388, 42307, 104716, 241200, 175756, 83940, 57479, 105584, 144546,
    52115, 290172, 270174, 102773, 195541, 4284, 118480, 181634, 256404, 265510, 107571, 294142,
    313622, 193842, 288203, 248104, 19189, 125502, 230769, 47227, 304998, 313585, 196057, 208917,
    234733, 313342, 169788]
private theorem eq57 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 7, -7) (0, 1, 1) c57 =
  m57 := by decide +kernel
private theorem sp57 : fastSparse 20 30 m57 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat :=
  [221771, 75421, 34174, 27593, 22565, 38381, 22796, 99638, 98415, 40935, 34284, 22919, 127002,
    129425, 219458, 35357, 117767, 100760, 91907, 155056, 22449, 1524, 209093, 129419, 37252,
    28424, 64299, 185179, 940, 48163, 134834, 84052, 202249, 83527, 120140, 185213, 240224, 37912,
    104863, 104716, 241200, 2740, 92365, 3653, 57407, 177505, 175756, 105517, 211402, 28707,
    101087, 104434, 104975, 155290, 111566, 10475, 91843, 100871, 104272, 65138, 28464, 2269,
    65668, 2337, 247427, 102439, 252749, 42307, 24549, 242136, 134256, 166818, 43548, 41880,
    241007, 123067, 165822, 270174, 171702, 271332, 238564, 307673, 256404, 265510, 221656,
    294142, 187033, 125502, 230769, 313246, 234465, 108664, 313636, 313613, 308596]
private theorem eq58 : m54 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 5, -5) (0, 1, 1) c58 =
  m58 := by decide +kernel
private theorem sp58 : fastSparse 20 30 m58 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [221771, 54784, 27593, 143016, 91358, 49498, 50724, 40789, 22681, 83128, 75799, 249173, 219458,
    109547, 137150, 22449, 75605, 40935, 412, 99638, 52552, 242783, 35357, 34202, 31053, 9447,
    9513, 63179, 344, 209093, 9286, 246959, 242810, 86771, 83161, 271070, 103433, 134868, 9810,
    117767, 27978, 100760, 250422, 40290, 134858, 235952, 23004, 225892, 23378, 76395, 970, 35638,
    223544, 55511, 214919, 219650, 185179, 64715, 307409, 63492, 23860, 63930, 55989, 85892, 1524,
    163436, 151921, 10229, 241055, 137266, 76760, 100912, 35615, 28424, 117879, 52966, 28069,
    34527, 134087, 182993, 35327, 104280, 223572, 9572, 154148, 101427, 23820, 104492, 76346,
    34297, 120546, 200891, 54638, 159021, 98605, 120614, 247046, 112113, 83382, 120218, 302227,
    84052, 38481, 22834, 91903, 127448, 90047, 159323, 76775, 34852, 104975, 127438, 164730,
    100871, 112109, 250795, 111508, 82170, 82535, 81096, 161078, 80842, 78021, 65384, 243328,
    12389, 24481, 112377, 118076, 307435, 135121, 81398, 138497, 58278, 118208, 58834, 58877,
    89803, 306218, 42554, 36408, 284440, 53491, 222603, 106636, 265305, 164752, 243078, 51290,
    160921, 160492, 104520, 155276, 10475, 76838, 91696, 146864, 215609, 253155, 87149, 92677,
    98669, 171098, 2366, 3362, 164223, 282973, 90016, 243418, 131838, 173758, 35944, 147109,
    146467, 261869, 56948, 183608, 56572, 296727, 11331, 11358, 43234, 130042, 127840, 102670,
    14210, 243365, 24557, 181444, 15245, 209276, 15283, 138477, 36246, 25623, 105271, 24578,
    252908, 43324, 36291, 176561, 145949, 256304, 295163, 4480, 2786, 134256, 247577, 313046,
    57407, 122333, 258797, 90228, 58850, 68581, 58475, 205686, 66930, 43548, 202690, 253421,
    222493, 41880, 114712, 200406, 68812, 122541, 122570, 77640, 67193, 118932, 183648, 309406,
    32516, 211402, 257381, 67339, 78719, 171680, 243130, 155629, 104803, 309674, 290935, 50336,
    236573, 39169, 31538, 147078, 98675, 144161, 41470, 57745, 53339, 134964, 48521, 3426, 4380,
    241271, 223412, 98691, 104863, 39295, 128133, 201465, 252751, 42307, 197756, 235781, 42407,
    191352, 250309, 13164, 39365, 231483, 253010, 137849, 13284, 241342, 3587, 198229, 242136,
    122231, 13418, 192332, 201679, 198258, 118285, 232749, 83874, 2867, 13460, 138585, 250531,
    106201, 105465, 262698, 159516, 173844, 154367, 200373, 111287, 219848, 216206, 253312, 14846,
    13696, 66246, 173585, 77688, 166550, 270174, 285208, 211619, 148223, 159713, 94303, 197040,
    162587, 222657, 238423, 87754, 244060, 139260, 244070, 253630, 259039, 263555, 139374, 308919,
    238564, 307673, 178045, 256404, 154576, 244232, 309435, 253673, 271432, 276633, 70106, 211544,
    227412, 16339, 5585, 16571, 208073, 244493, 59252, 265551, 313653, 128691, 95121, 251300,
    71094, 26296, 135449, 267130, 71421, 304289, 17551, 149724, 309070, 289535, 283351, 26388,
    72023, 313224, 100195, 310018, 152789, 36766, 266518, 258281, 266266, 296707, 19123, 168568,
    96600, 239346, 266373, 280829, 308211, 46620, 46682, 313134, 162258, 313671, 26846, 146320,
    130185, 276020, 312836, 266563, 288503, 231133, 113423, 310698, 182821, 304824, 274724,
    287046, 108496, 308455, 196061, 246442, 21277, 250181, 62726, 313682, 197201, 142420, 135984,
    293278, 225602, 142566, 313699, 175193, 98024, 240049, 255968, 313724]
private theorem eq59 : m43 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, 1, -1) (0, 1, 1) c59 =
  m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [30, 75475, 80207, 37830, 89, 164249, 22344, 63124, 164278, 207, 143031, 129871, 75764, 38344,
    37252, 127002, 119988, 83088, 222148, 75843, 38284, 314, 55104, 100832, 76022, 151904, 103763,
    31145, 120044, 75516, 158990, 89253, 127213, 155056, 99550, 88395, 119891, 134834, 256233,
    91925, 41392, 35369, 54368, 226073, 241999, 170387, 89426, 258521, 64680, 55533, 10616,
    164543, 236243, 41948, 224971, 51673, 81036, 83731, 163078, 83545, 114159, 176355, 114120,
    10486, 120385, 104789, 37354, 31709, 2562, 235511, 56670, 98965, 177505, 252942, 165705,
    253331, 303656, 101087, 104434, 130283, 104452, 38747, 92041, 65113, 2269, 147030, 64926,
    185219, 209239, 28913, 258422, 56775, 51438, 3488, 144955, 164987, 2083, 3516, 56923, 252822,
    114523, 270952, 87499, 266816, 224087, 123004, 156211, 166818, 67927, 119211, 52038, 253206,
    148061, 152214, 175797, 265319, 39571, 4057, 231826, 69603, 148662, 265498, 266860, 302104,
    279370, 69989, 161131, 171885, 313412, 70296, 308993, 254255, 17593, 233692, 287881, 307912,
    312763, 168101, 95748, 61422, 310803, 152574, 179694, 308266, 84947, 125502, 313022, 286372,
    308392, 188181, 188193, 313742, 21206, 175178, 151768, 308602]
private theorem eq60 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 3, -1) (0, 1, 1) c60 =
  m60 := by decide +kernel
private theorem sp60 : fastSparse 20 30 m60 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [30, 246884, 34174, 49463, 37830, 22344, 22542, 91427, 80207, 80533, 48246, 98415, 113757,
    54899, 22565, 129419, 38344, 22919, 29891, 242821, 31145, 183158, 49874, 170160, 99536,
    256854, 164430, 137229, 82229, 55468, 88395, 162695, 34319, 10616, 119890, 54571, 226073,
    89426, 247020, 64680, 202249, 9840, 119730, 170499, 64228, 130387, 129511, 66922, 83527,
    76207, 127410, 64634, 114159, 114120, 120387, 235730, 82411, 37925, 78193, 247427, 38988,
    102231, 295101, 156211, 67935, 51526, 243638, 220199, 253204, 165684, 105517, 211372, 309722,
    28655, 165822, 24826, 9686, 77164, 103492, 51673, 37903, 1042, 51145, 23254, 131128, 114173,
    188681, 243219, 93524, 37354, 104829, 127713, 262141, 56731, 56775, 243302, 247336, 51438,
    28988, 2649, 247397, 56923, 252822, 270302, 243209, 197012, 118202, 243568, 87499, 123004,
    166819, 173867, 41840, 148175, 171500, 177041, 232955, 123067, 81006, 132540, 41983, 25901,
    69602, 87820, 212135, 313753, 182001, 16352, 310557, 313103, 196643, 233692, 310006, 168101,
    313772, 313112, 308266, 19720, 230769, 255085, 286372, 188181, 288531, 27127, 313636, 250281,
    265129, 246714, 169655, 308596]
private theorem eq61 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 1, -3) (0, 1, 1) c61 =
  m61 := by decide +kernel
private theorem sp61 : fastSparse 20 30 m61 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat :=
  [30, 80207, 37830, 63124, 91427, 205, 98415, 143031, 22565, 54899, 80533, 27936, 37252, 38348,
    222148, 129871, 22919, 100832, 75843, 9268, 129419, 151904, 38284, 129425, 76022, 155056,
    158990, 88395, 119891, 55468, 34319, 99550, 76207, 162695, 9686, 104452, 64228, 247020, 64680,
    10616, 136, 91925, 63819, 41392, 176355, 129511, 164543, 102231, 66922, 226073, 184585, 51673,
    55791, 155290, 51145, 76042, 64634, 30203, 83545, 114159, 104789, 243254, 37354, 37912, 92365,
    98965, 156211, 67935, 121690, 253206, 105517, 253331, 232955, 9840, 77164, 48444, 103492,
    129455, 101087, 23254, 131128, 38747, 243219, 92589, 236820, 2269, 226257, 209239, 231424,
    251524, 262141, 57666, 258422, 159204, 247336, 28988, 54609, 56923, 130471, 247427, 25316,
    215336, 270302, 243209, 197466, 210695, 270952, 87497, 312679, 232907, 266816, 123004, 166818,
    41840, 148175, 171500, 198334, 231826, 41983, 103038, 113120, 263105, 69602, 148662, 265498,
    266860, 87820, 69989, 171885, 5478, 276686, 70184, 313412, 70296, 70402, 221656, 313103,
    196643, 17593, 233692, 287881, 17768, 168101, 313112, 61422, 284352, 308266, 258309, 292372,
    313523, 230769, 245884, 188181, 307090, 313636, 246714, 308596]
private theorem eq62 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 3, -3) (0, 1, 1) c62 =
  m62 := by decide +kernel
private theorem sp62 : fastSparse 20 30 m62 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [49463, 75475, 91, 63124, 22344, 129871, 22565, 98415, 22809, 100647, 75516, 113757, 129419,
    48246, 75764, 83535, 83088, 225680, 99536, 49874, 55104, 31145, 242940, 127598, 100832, 22919,
    170117, 76022, 55468, 155056, 130387, 63533, 256854, 129904, 23050, 209123, 119891, 119979,
    27880, 111566, 104452, 89426, 34319, 54368, 51145, 56673, 163078, 120256, 243091, 104605,
    2269, 77010, 197012, 266767, 24850, 226073, 241999, 224971, 120632, 219707, 252637, 120387,
    104789, 77247, 92589, 235511, 2649, 37925, 185567, 215543, 58694, 56670, 104902, 93004,
    102231, 106093, 98965, 67935, 243638, 220199, 253204, 148061, 42588, 165705, 253331, 122554,
    28655, 138751, 28663, 99014, 25901, 101087, 77949, 100855, 55881, 85386, 10484, 65113, 156054,
    303242, 56775, 243302, 247336, 215671, 51438, 3451, 3488, 39272, 2083, 252822, 102439, 270302,
    243209, 138390, 270952, 80735, 87499, 266816, 224087, 166819, 173865, 41840, 105517, 112844,
    147677, 82667, 309722, 256380, 132540, 78727, 253535, 69603, 148662, 265498, 212098, 259216,
    279370, 253792, 70402, 163840, 247983, 44970, 196643, 160869, 123687, 310768, 157595, 288085,
    254495, 242503, 310803, 152574, 168656, 308266, 84947, 286372, 153677, 113394, 74283, 62470,
    255382, 272277, 313778, 307090, 288749, 21206, 27127, 175178, 151768, 250281, 169643]
private theorem eq63 : m59 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, 1, -1) (0, 1, 1) c63 =
  m63 := by decide +kernel
private theorem sp63 : fastSparse 20 30 m63 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c64c0 : List Nat :=
  [35, 257021, 27472, 91, 30944, 40789, 54368, 40290, 91364, 134801, 22404, 91407, 34202, 100667,
    222159, 48246, 113757, 83088, 230854, 119988, 63177, 249185, 137150, 99560, 99536, 235641,
    22826, 29956, 100647, 75764, 33738, 164300, 82060, 33844, 86781, 258502, 80333, 344, 435,
    9471, 9423, 63284, 226073, 80301, 537, 76108, 185108, 91595, 31145, 9830, 55262, 309318,
    129904, 313793, 9600, 215057, 134868, 231710, 98477, 131055, 37576, 164475, 242953, 50878,
    50978, 76042, 55800, 241199, 154036, 63533, 37200, 104473, 219595, 202554, 38564, 1357, 80312,
    37628, 64531, 258521, 91759, 308621, 64556, 127598, 80748, 50934, 249219, 230674, 23680,
    10886, 10929, 31373, 159001, 55371, 23581, 10240, 164711, 100871, 143106, 1319, 28069, 49874,
    85917, 203618, 55403, 100339, 55533, 10616, 77949, 63937, 131074, 261704, 35656, 55540,
    101427, 104975, 206069, 290776, 38444, 112246, 103911, 83731, 84068, 136911, 63994, 91907,
    10222, 183845, 28708, 91843, 86890, 10484, 224971, 104920, 86031, 86304, 200891, 27880,
    203582, 41091, 83306, 38483, 10256, 164752, 219707, 103488, 159085, 64885, 175596, 243290,
    209239, 207171, 81203, 90047, 207226, 42137, 83820, 261869, 258556, 65594, 104902, 160607,
    80629, 114192, 225726, 77247, 77975, 226237, 92072, 37355, 2253, 104605, 206425, 160573,
    87154, 215310, 98669, 3358, 225737, 25137, 211983, 98685, 146581, 171138, 56775, 232412,
    258707, 243418, 120956, 1982, 100317, 2554, 153152, 155195, 134966, 3426, 48535, 120961,
    53109, 25273, 129569, 33712, 181516, 11819, 12389, 282939, 128149, 38843, 28246, 207145,
    258618, 57125, 197740, 127793, 260829, 101202, 38996, 43234, 25372, 58694, 56670, 242330,
    152932, 24588, 98912, 210176, 272923, 242136, 232995, 106093, 58276, 155328, 99680, 248986,
    112717, 57452, 191964, 258821, 14696, 37454, 111287, 48878, 258585, 15550, 25973, 64845,
    102591, 82519, 159093, 56693, 242014, 12161, 66534, 215317, 247104, 1856, 120795, 240331,
    147271, 65384, 252710, 201564, 68485, 121404, 147111, 243455, 2649, 24443, 222532, 161583,
    247440, 183608, 252751, 203331, 215334, 183543, 226395, 258563, 130042, 243359, 92262, 197882,
    252777, 102961, 275841, 156118, 258748, 58036, 249299, 92983, 58111, 164050, 274503, 121662,
    105287, 147935, 39422, 14469, 143224, 35822, 243563, 192332, 130541, 181596, 14519, 201665,
    238110, 32383, 106137, 145021, 144540, 230084, 43497, 177490, 181787, 115280, 101798, 114602,
    42588, 258837, 226626, 171471, 243673, 106403, 25754, 68797, 13682, 147719, 53226, 77612,
    24728, 93394, 78759, 68371, 248743, 310532, 15086, 213768, 77885, 170975, 25064, 113057,
    183201, 12109, 191616, 173750, 203636, 221969, 28504, 121409, 92186, 13067, 235053, 188960,
    39295, 121995, 138390, 77470, 242317, 209276, 159430, 138058, 256298, 188735, 128252, 197014,
    200261, 3653, 235117, 36016, 58826, 176959, 271193, 67810, 258675, 207463, 249487, 93838,
    84227, 278694, 57469, 278710, 93917, 90286, 58962, 220199, 148061, 93944, 177362, 253411,
    173524, 216068, 4712, 132104, 156577, 258867, 166431, 195504, 127679, 48854, 53519, 25946,
    14047, 53000, 4784, 192225, 176735, 12955, 303242, 181694, 203755, 80735, 58400, 232749,
    13473, 132435, 261518, 42653, 118314, 165768, 3122, 57617, 160704, 285250, 94282, 253490,
    162587, 258963, 139104, 258979, 69223, 251230, 249590, 177798, 259002, 313812, 295220, 313831,
    186317, 265460, 286939, 115902, 214448, 259039, 237206, 263543, 111227, 198401, 313844, 43966]
private theorem eq64c0 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c0 = m64c0 := by decide +kernel
private noncomputable def c64c450 : List Nat :=
  [69519, 192611, 308898, 139374, 107173, 44017, 103070, 154563, 253652, 107216, 259059, 204113,
    148662, 259081, 148683, 198464, 259126, 259184, 259206, 308951, 297889, 259216, 222811, 44209,
    259247, 294792, 313867, 171819, 313880, 157038, 313898, 161136, 183978, 212225, 70240, 265833,
    157144, 70536, 313912, 16957, 312188, 70576, 174348, 5822, 186696, 259334, 94864, 157288,
    139980, 113333, 313934, 103122, 146073, 244694, 195696, 103136, 144417, 313937, 154760,
    244773, 59392, 313960, 313975, 313985, 299765, 250892, 289061, 247983, 249800, 307841, 44949,
    59676, 244857, 71346, 238952, 84733, 123687, 314008, 249852, 6505, 6515, 17551, 249868, 36734,
    149762, 310795, 157595, 309112, 259466, 193558, 262178, 314030, 311757, 212603, 259500,
    314040, 259514, 135535, 140395, 197368, 303140, 160216, 149945, 259557, 314059, 314064,
    133880, 273657, 259594, 276974, 259603, 193741, 7253, 259664, 124096, 54731, 314095, 254512,
    259727, 161518, 168372, 18246, 46004, 140784, 46122, 254566, 259765, 36788, 290317, 245261,
    168409, 259807, 314110, 314119, 193994, 314130, 289815, 140817, 268728, 18401, 60308, 254612,
    248169, 314145, 314168, 293371, 293389, 258288, 306738, 79536, 275148, 297054, 310146, 314182,
    304488, 282466, 254793, 259978, 205808, 72895, 289883, 7955, 260021, 250016, 305565, 260058,
    314200, 310653, 61176, 33055, 152546, 154915, 241634, 280768, 224148, 61255, 279484, 280791,
    199074, 49170, 26710, 310803, 183117, 152574, 311300, 309281, 314218, 158472, 266373, 19243,
    46610, 162628, 278259, 223135, 19372, 279536, 264524, 179763, 314236, 260108, 146320, 214782,
    260121, 314254, 73271, 194283, 298936, 97157, 281084, 314260, 151042, 97324, 61836, 33230,
    310331, 310681, 314280, 27023, 221214, 218594, 169357, 296094, 314290, 260230, 141856, 223982,
    314317, 202382, 199306, 260278, 308350, 130199, 246178, 103325, 188055, 314323, 189817,
    213327, 20533, 20577, 281200, 108180, 113394, 311058, 223281, 240718, 314347, 97759, 314353,
    229568, 191550, 314368, 314389, 169491, 27127, 49288, 194810, 47578, 49320, 50121, 314413,
    314429, 21341, 250234, 117435, 180825, 151658, 260579, 199814, 151746, 260592, 260629, 314439,
    277949, 256046, 27367, 314459, 98275, 310849, 142918, 88332, 310878, 126912, 118835, 75313,
    48070, 314464, 63012, 22247, 275056, 314495]
private theorem eq64c450 : m64c0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1)
  c64c450 = m64 := by decide +kernel
private theorem eq64 : m0 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (2, -1, 1) (0, 1, 1) (c64c0
  ++ c64c450) = m64 := (fastChain eq64c0 eq64c450)
private noncomputable def c65 : List Nat :=
  [37179, 3, 221771, 27451, 63089, 22344, 22449, 29829, 54784, 48199, 52749, 75494, 40838, 164249,
    246899, 49465, 63124, 126976, 75452, 242783, 119860, 33628, 75485, 27524, 249173, 109547,
    214897, 49532, 242940, 83120, 257024, 257055, 22809, 33565, 120026, 235663, 279, 241999,
    75566, 9513, 88727, 252542, 35369, 80256, 23004, 250422, 389, 109633, 91696, 214379, 10158,
    80490, 129454, 103984, 251606, 114341, 23585, 64490, 76647, 48523, 130332, 53925, 101087,
    24274, 136966, 39140, 27868, 52966, 24310, 251112, 202574, 314509, 185545, 252822, 200353,
    88502, 37644, 224087, 220235, 144731, 219848, 127191, 252673, 24256, 11045, 160921, 127355,
    23374, 120406, 88918, 23393, 164846, 188853, 309560, 87149, 164918, 80477, 266717, 28992,
    38965, 265391, 241621, 132350, 188997, 135150, 253173, 103580, 80719, 39008, 81394, 115136,
    279823, 93709, 176561, 138497, 132027, 147945, 58314, 57406, 88705, 3813, 52623, 105467,
    145995, 257628, 13560, 243623, 232753, 51548, 243662, 93223, 66958, 166878, 243900, 58534,
    165705, 122411, 223725, 198292, 39571, 222603, 133784, 184289, 253535, 4936, 87758, 244060,
    309592, 309635, 281823, 94512, 273084, 107149, 233236, 257247, 113136, 167052, 314516, 314532,
    253701, 307738, 223876, 307764, 262069, 308086, 309340, 96422, 314557, 274027, 125082, 8090,
    280758, 310660, 308211]
private theorem eq65 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, -1, 3) (0, 1, 1) c65 =
  m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [75402, 117, 119940, 22356, 103806, 22439, 158858, 55268, 232518, 103433, 63626, 37275, 169,
    50764, 9286, 9139, 129384, 235511, 27593, 134582, 24018, 253004, 85829, 104148, 85520, 76775,
    51706, 28131, 120443, 51315, 63955, 104360, 224199, 182993, 159059, 215252, 243145, 197951,
    121356, 251072, 33985, 209299, 175731, 25644, 83896, 94200, 156234, 156271, 105526, 258941,
    291115, 256404, 148825, 192835, 314560, 96314, 274014]
private theorem eq66 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -1, 7) (0, 1, 1) c66 =
  m66 := by decide +kernel
private theorem sp66 : fastSparse 20 30 m66 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [117, 119940, 158858, 37275, 164322, 27593, 145488, 242810, 408, 183242, 9286, 246959, 34832,
    183871, 155481, 50764, 83161, 134582, 164659, 51706, 970, 130387, 34319, 88426, 85869, 28131,
    159021, 155276, 10854, 219676, 271265, 170678, 65820, 262149, 24018, 147505, 247552, 209299,
    58834, 25644, 94200, 66922, 175777, 314590, 201726, 258941, 107201, 256404, 294923, 124732,
    314560, 270998]
private theorem eq67 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -3, 5) (0, 1, 1) c67 =
  m67 := by decide +kernel
private theorem sp67 : fastSparse 20 30 m67 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [75402, 119940, 49498, 240167, 55268, 164322, 103433, 408, 246959, 22862, 169, 9286, 242810,
    145488, 182993, 235511, 83161, 104550, 970, 130387, 65023, 196794, 253004, 85829, 85520,
    76775, 51706, 155276, 63955, 163078, 236598, 159059, 159028, 35729, 147230, 65820, 121356,
    231737, 252918, 209299, 58834, 314590, 67007, 258941, 94474, 256404, 314560, 286114, 194173,
    309370]
private theorem eq68 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -1, 5) (0, 1, 1) c68 =
  m68 := by decide +kernel
private theorem sp68 : fastSparse 20 30 m68 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [117, 119940, 103806, 22439, 158858, 37275, 40849, 50736, 145488, 27593, 169, 85520, 155481,
    50764, 34832, 134582, 164659, 56158, 28405, 1179, 130387, 83161, 85829, 104148, 51706, 28131,
    10854, 236598, 219676, 32194, 159059, 243145, 170678, 306080, 24018, 25513, 247552, 33985,
    209299, 102766, 25644, 94200, 41797, 105526, 314590, 258941, 291115, 106966, 178060, 294923,
    124732, 314560, 270998, 26731, 314598]
private theorem eq69 : m65 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -3, 7) (0, 1, 1) c69 =
  m69 := by decide +kernel
private theorem sp69 : fastSparse 20 30 m69 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [37179, 246884, 22313, 22295, 126976, 22344, 75485, 136, 127005, 27593, 9154, 52706, 22567,
    75605, 22542, 119887, 117, 219415, 258492, 246899, 75494, 30992, 119860, 114050, 214849,
    136153, 251, 232092, 22624, 49480, 242783, 82209, 98446, 113820, 83161, 33555, 408, 34746,
    22809, 27552, 120026, 252562, 100777, 251513, 176290, 183242, 52753, 137229, 314610, 127268,
    75799, 83128, 246917, 27628, 127220, 102513, 242879, 64490, 314633, 242810, 31326, 130387,
    104280, 196727, 41160, 86062, 33633, 183871, 33696, 55561, 50314, 63914, 251606, 1413, 91710,
    120383, 34319, 775, 248690, 246959, 159327, 28405, 89561, 144863, 76372, 137342, 260748, 9407,
    335, 224310, 130299, 127687, 99623, 75830, 219625, 112077, 10978, 23131, 66564, 165006,
    147178, 260761, 145832, 57062, 104863, 173580, 88426, 34832, 1400, 1552, 91903, 1061, 1179,
    30187, 56017, 41204, 170362, 23393, 219676, 24310, 271265, 42079, 2041, 266717, 28992, 41472,
    215698, 181492, 272976, 81298, 92243, 121134, 251744, 11924, 57163, 165513, 104753, 118202,
    216148, 118224, 247231, 232907, 58834, 297645, 257629, 38050, 13560, 166819, 58469, 66922,
    132467, 260931, 220235, 67007, 4124, 147677, 114721, 278617, 278602, 115573, 305268, 135358,
    54638, 252673, 243078, 85869, 159330, 101100, 114341, 91766, 243062, 23358, 23050, 23860,
    119730, 136922, 243014, 64185, 11114, 243030, 11143, 185444, 165155, 164017, 160950, 34363,
    87149, 243145, 314648, 249077, 221558, 170678, 91968, 202574, 230029, 132254, 226370, 243468,
    219813, 24018, 11245, 184229, 122866, 121521, 11899, 243178, 202520, 92834, 147505, 163143,
    14277, 103580, 80719, 13171, 243537, 251072, 147899, 223653, 138497, 4518, 209299, 131414,
    215987, 83874, 256338, 262696, 90262, 51526, 128465, 243638, 166349, 232753, 175777, 93223,
    267641, 138630, 166372, 163637, 48581, 42598, 106310, 243909, 200373, 279779, 68692, 223725,
    135299, 88547, 144731, 314590, 138713, 66246, 133786, 106523, 200791, 128591, 112896, 68812,
    145042, 122574, 14095, 93411, 181855, 42011, 289217, 220397, 207705, 259016, 314670, 294923,
    139593, 309800, 310557, 198592, 216676, 149034, 113268, 314677, 309842, 160848, 247800,
    174372, 96247, 314699, 18868, 311837, 168547, 282156, 205826, 96701, 264417, 282655, 202340,
    314719, 125291, 309364, 314732, 229008, 239469, 152645, 223174, 218554, 155445, 20572, 142142,
    255382, 110880, 239933, 172480, 235436, 47594, 62726, 310445, 126577, 219109, 256048, 175311,
    281644, 85254, 221377]
private theorem eq70 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, -3, 1) (0, 1, 1) c70 =
  m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [221771, 27451, 129937, 27524, 22449, 50764, 214897, 48199, 31053, 50705, 33628, 241999, 389,
    223544, 75566, 249173, 235663, 242821, 53925, 31689, 24274, 51706, 23524, 279733, 83627,
    77964, 49683, 235781, 88502, 9286, 224032, 242962, 134582, 103998, 120328, 155276, 1297,
    11087, 164610, 188853, 314743, 83504, 314509, 131176, 42264, 105060, 133671, 57190, 36235,
    248972, 279823, 42453, 230916, 159234, 190301, 99783, 102766, 3826, 121669, 138248, 138670,
    314753, 4744, 306303, 167052, 124975, 60838, 314778, 314786, 308211, 305626, 314598, 188193,
    176148, 133408]
private theorem eq71 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -5, 3) (0, 1, 1) c71 =
  m71 := by decide +kernel
private theorem sp71 : fastSparse 20 30 m71 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [88356, 54774, 35271, 54784, 80281, 80336, 37556, 40956, 86274, 129419, 55015, 55027, 22619,
    55511, 102363, 49463, 50736, 225992, 30064, 77964, 128133, 39318, 119281, 242821, 242962,
    51706, 136967, 155276, 223591, 10458, 235670, 122855, 247461, 11358, 77431, 133671, 12487,
    42407, 36235, 231768, 42453, 156225, 138248, 3902, 166863, 148392, 167052, 197176, 281188,
    311870, 246842]
private theorem eq72 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -7, 1) (0, 1, 1) c72 =
  m72 := by decide +kernel
private theorem sp72 : fastSparse 20 30 m72 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [54774, 54784, 22449, 80281, 27661, 9740, 37556, 129419, 86274, 50819, 40956, 252545, 249173,
    55015, 242821, 223544, 224949, 23524, 49463, 22619, 28424, 11087, 55511, 164322, 100912,
    30064, 55323, 128133, 132027, 119281, 242972, 104520, 24274, 27740, 159021, 155276, 10458,
    102542, 237106, 117879, 188688, 176304, 290846, 120996, 98707, 122855, 11358, 133671, 235781,
    12487, 42407, 36235, 105271, 231768, 42453, 99783, 3685, 57407, 221828, 156225, 166863, 3159,
    92501, 244234, 271432, 5893, 157303, 189353, 286114, 245606, 50069, 197176, 169487, 246842]
private theorem eq73 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -5, 1) (0, 1, 1) c73 =
  m73 := by decide +kernel
private theorem sp73 : fastSparse 20 30 m73 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [88356, 221771, 54772, 27451, 63089, 40956, 37269, 50705, 48199, 80336, 164659, 214897, 31689,
    24274, 55511, 102363, 50736, 111874, 242962, 51706, 136966, 103998, 120328, 11087, 164610,
    188853, 122855, 42264, 133671, 36235, 66769, 231768, 42453, 3826, 156225, 121669, 138248,
    102268, 167052, 197176, 176148, 261680]
private theorem eq74 : m70 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -7, 3) (0, 1, 1) c74 =
  m74 := by decide +kernel
private theorem sp74 : fastSparse 20 30 m74 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [37179, 235624, 22295, 22344, 75475, 49463, 22449, 54784, 75452, 242783, 27524, 33565, 9286,
    164322, 98446, 258492, 408, 49482, 9515, 100777, 83128, 83161, 34772, 249173, 242810, 145488,
    242940, 494, 22809, 242981, 27978, 9946, 63667, 232536, 246959, 176294, 183871, 130387, 75799,
    215035, 183178, 222198, 55511, 158909, 506, 223544, 104280, 31689, 241999, 85386, 970, 55410,
    83627, 127191, 10854, 91696, 23524, 103378, 256864, 86062, 34746, 117879, 11063, 11087,
    279733, 34319, 76521, 243078, 103984, 163078, 170362, 184857, 84052, 127355, 24274, 100912,
    38504, 109633, 144863, 52966, 235511, 2083, 10158, 104520, 159021, 155276, 22908, 91903,
    23860, 10475, 103467, 25217, 202574, 230029, 145832, 56446, 128133, 42307, 235781, 42407,
    57938, 252918, 88502, 132027, 13418, 57407, 58834, 159516, 175777, 66264, 4744, 159327, 54638,
    252687, 88873, 160921, 34852, 27740, 11114, 164017, 35729, 215403, 261833, 91968, 57786,
    262149, 165006, 243468, 196808, 104863, 11317, 57148, 121134, 137827, 197756, 104753, 81398,
    243537, 3587, 248972, 234928, 36291, 176575, 138497, 118224, 134256, 14551, 247231, 147945,
    232907, 258797, 224087, 13560, 89803, 36408, 243909, 165705, 144731, 67007, 66246, 133784,
    198334, 278602, 305270, 53022, 80490, 215143, 271265, 65113, 243130, 156054, 173356, 87149,
    261849, 196794, 231737, 185290, 215543, 92013, 11358, 314800, 241621, 185612, 25512, 135146,
    253173, 14277, 114494, 263372, 147572, 293892, 93068, 105271, 132398, 93709, 147899, 215790,
    4472, 161684, 122231, 2815, 32011, 99783, 250531, 105465, 262696, 3826, 138616, 90262, 58469,
    166339, 200373, 12680, 3996, 145031, 219848, 39571, 154395, 201726, 14846, 145040, 122574,
    115573, 207339, 261942, 67414, 15557, 211446, 159309, 92501, 262729, 102566, 39123, 293310,
    113032, 32136, 220397, 138347, 307579, 243977, 314824, 244060, 94474, 37749, 222722, 107139,
    256404, 5180, 314837, 110535, 271432, 16334, 192835, 310557, 307764, 16571, 277102, 124732,
    228769, 179391, 96223, 254693, 286114, 81872, 60838, 249981, 8090, 280758, 96600, 96701,
    308211, 311327, 314719, 205001, 8418, 308266, 84947, 229008, 239469, 8630, 8740, 256992,
    50069, 61822, 54325, 188193, 262895, 74337, 255382, 108434, 74406, 308455, 314854, 314872,
    246442, 264853, 250181, 62726, 151419, 260520, 151429, 205545, 274405, 196566, 274420, 21549,
    225602, 310731, 180943, 312970, 126742, 40741, 48027, 136869, 188554, 22235]
private theorem eq75 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, -1, 1) (0, 1, 1) c75 =
  m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [3, 27451, 63089, 221771, 48199, 246899, 29829, 40838, 63124, 235663, 104104, 33628, 109547,
    49532, 55268, 137184, 120026, 35369, 49498, 252542, 88727, 250422, 164249, 279, 257024,
    214897, 176304, 35357, 23585, 182993, 81254, 48523, 75566, 103433, 34832, 9447, 24256, 129454,
    136966, 63914, 159059, 251112, 121356, 185545, 37644, 76760, 76775, 101087, 120569, 76322,
    63955, 76453, 88969, 93506, 309560, 51240, 28992, 186141, 314509, 181658, 253004, 80719,
    101654, 252908, 250507, 257884, 250467, 58314, 101744, 3821, 29140, 209339, 232753, 93223,
    122411, 222603, 285298, 253535, 309579, 309592, 94512, 257247, 113136, 253701, 307736, 212204,
    146632, 163943, 309370]
private theorem eq76 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -1, 3) (0, 1, 1) c76 =
  m76 := by decide +kernel
private theorem sp76 : fastSparse 20 30 m76 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [54774, 246884, 22542, 27593, 219415, 27552, 119860, 242821, 129419, 9154, 52706, 75605, 9740,
    80281, 214849, 251, 137184, 50819, 137229, 246973, 127268, 113820, 75494, 27661, 183242,
    232092, 104104, 34832, 271068, 1444, 176304, 163285, 242879, 34297, 56031, 196727, 248690,
    235952, 103433, 314633, 101100, 28424, 250789, 51027, 33696, 49617, 23004, 1400, 1552, 127438,
    1413, 89561, 10510, 10799, 314648, 11697, 57076, 37674, 247577, 166819, 152214, 242972, 85869,
    127548, 159330, 130299, 243062, 23358, 23374, 1042, 75830, 64490, 219625, 136922, 252637,
    147230, 42079, 2041, 290846, 51240, 132254, 185545, 24018, 25315, 184229, 122866, 76979,
    270302, 165513, 147505, 80719, 36235, 197986, 89694, 106042, 247552, 176886, 186229, 250819,
    308850, 58247, 216174, 101295, 257629, 156225, 66922, 93223, 42598, 81589, 14095, 135358,
    314891, 25006, 68471, 191810, 306303, 244234, 16101, 311821, 314910, 216565, 314916, 189609,
    248217, 96144, 245424, 273980, 314778, 96872, 310356, 239933, 235436, 47594, 246842, 314929]
private theorem eq77 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -3, 1) (0, 1, 1) c77 =
  m77 := by decide +kernel
private theorem sp77 : fastSparse 20 30 m77 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [246884, 29829, 52751, 48199, 242821, 31053, 22647, 22565, 33628, 129419, 279, 231394, 75605,
    80281, 88727, 214849, 214897, 127315, 119721, 250422, 63492, 137184, 100760, 34297, 109547,
    307409, 184141, 271070, 38159, 30056, 182993, 98619, 27661, 103433, 28424, 64490, 23495,
    35341, 80525, 232092, 224032, 235952, 23230, 28358, 101087, 176308, 51027, 249388, 214841,
    9447, 242879, 1576, 127438, 51145, 23050, 63955, 89561, 23563, 48523, 185545, 49683, 101219,
    112391, 185950, 101654, 270952, 2786, 247577, 122333, 166819, 243628, 222603, 249439, 253350,
    23004, 76760, 55717, 159330, 49902, 243062, 247046, 226039, 252637, 10510, 243328, 147298,
    181658, 24018, 57076, 232617, 11865, 263343, 25621, 250819, 308850, 118208, 216174, 90185,
    58854, 54136, 166812, 156225, 52038, 232753, 152214, 154367, 202690, 165684, 122411, 173878,
    293864, 138303, 68812, 266978, 106797, 173650, 135358, 25006, 82727, 293928, 25046, 222657,
    253535, 244234, 253701, 307736, 244310, 309217, 245424, 277277, 277297, 280829, 213087, 19720,
    288503, 246312, 310356, 36978, 314944, 314960, 194670, 218958, 313778, 97878, 133408, 314989,
    246842, 85255, 126902]
private theorem eq78 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -1, 1) (0, 1, 1) c78 =
  m78 := by decide +kernel
private theorem sp78 : fastSparse 20 30 m78 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [221771, 246884, 63089, 27451, 126976, 29829, 48199, 246899, 40838, 31053, 242821, 9154, 75494,
    117, 119860, 75605, 52706, 27593, 251, 33628, 389, 120026, 137229, 183242, 184141, 235663,
    34832, 252542, 314610, 214897, 119721, 88727, 251606, 314633, 75566, 257024, 22624, 134582,
    1400, 129454, 101087, 130299, 120561, 64490, 10978, 250422, 80525, 102627, 48523, 185545,
    165513, 101219, 52038, 220235, 222603, 85869, 1552, 51706, 136966, 28131, 114341, 23374,
    75830, 89561, 136922, 250789, 219676, 260748, 98619, 164918, 2041, 28992, 314509, 282977,
    181658, 24018, 131176, 49683, 122866, 92243, 133671, 92834, 57190, 147505, 207411, 276337,
    80719, 247552, 279823, 37644, 209299, 58854, 3821, 145995, 257629, 166819, 121669, 66922,
    93223, 66958, 122411, 107201, 314910, 294923, 198592, 314992, 314916, 273980, 314699, 110880,
    239933, 260559, 234733, 219109, 315009, 133408, 314989]
private theorem eq79 : m75 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -3, 3) (0, 1, 1) c79 =
  m79 := by decide +kernel
private theorem sp79 : fastSparse 20 30 m79 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [37179, 221771, 246884, 22297, 27451, 63089, 22344, 37269, 129937, 126976, 75485, 40838, 48199,
    103806, 246899, 27524, 52706, 9154, 31055, 75494, 50764, 117, 158858, 75566, 119860, 27593,
    235663, 408, 214897, 145488, 242940, 98446, 242783, 389, 83161, 102513, 176294, 75799, 252542,
    183242, 120026, 314610, 241999, 22624, 49480, 33633, 9513, 129425, 50736, 314633, 37843,
    23006, 55561, 249173, 88426, 34832, 31326, 38201, 130387, 31689, 53925, 242695, 85869, 164659,
    224310, 51706, 136966, 63914, 64490, 144863, 1297, 54584, 91710, 219676, 214379, 65984,
    104753, 9407, 335, 54638, 134582, 24256, 129454, 1552, 1583, 24274, 130299, 39140, 28405,
    75830, 160537, 10978, 23131, 23393, 164610, 207050, 164017, 102627, 81254, 202574, 147178,
    24018, 131176, 262320, 121134, 57163, 48563, 133671, 57190, 14388, 88502, 131414, 58469,
    243623, 138670, 220235, 133784, 252673, 28131, 27868, 103998, 251606, 91766, 23358, 120328,
    23374, 99623, 120406, 1061, 1179, 136922, 243014, 112077, 64187, 32194, 307464, 118018,
    170678, 2041, 80477, 266717, 28992, 165006, 226370, 219813, 104863, 235765, 252347, 42264,
    81298, 122866, 105060, 92243, 11924, 243158, 132350, 122070, 189005, 135150, 222380, 290603,
    247552, 176886, 223653, 138497, 230916, 209299, 118224, 2817, 102766, 83874, 119181, 25644,
    3821, 261932, 250531, 94200, 145995, 121669, 138248, 51526, 128465, 93223, 163637, 260931,
    156283, 122411, 144731, 314590, 39571, 4124, 138713, 24127, 34000, 68812, 278602, 122574,
    94303, 184289, 69031, 107201, 178060, 306303, 167052, 294923, 262390, 308833, 198825, 179225,
    190884, 314992, 245357, 314916, 124732, 305839, 96321, 270998, 273980, 314699, 124975, 315039,
    310660, 264417, 308211, 282655, 202340, 125291, 315051, 296002, 239469, 314598, 213113, 74144,
    288493, 255382, 308455, 117375, 239933, 172480, 175120, 235436, 21549, 111461, 180943, 133408,
    314989, 194950]
private theorem eq80 : m64 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (4, -3, 3) (0, 1, 1) c80 =
  m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [3, 22449, 52749, 22439, 119940, 63124, 83120, 279, 22809, 169, 127233, 127152, 219530, 111874,
    80256, 56158, 250422, 209817, 159415, 75452, 88727, 10158, 101087, 63768, 1088, 236598,
    121357, 25513, 39008, 224087, 52623, 66958, 258941, 291115, 257429, 262069, 315071, 161527]
private theorem eq81 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -5, 7) (0, 1, 1) c81 =
  m81 := by decide +kernel
private theorem sp81 : fastSparse 20 30 m81 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [88356, 54772, 75605, 64611, 22542, 50705, 27552, 119887, 40956, 242962, 137229, 246959, 219530,
    111874, 34852, 101100, 127687, 57062, 121521, 236003, 66769, 251072, 231768, 42453, 216148,
    132467, 16101, 20572, 269617, 142142, 47594]
private theorem eq82 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -7, 5) (0, 1, 1) c82 =
  m82 := by decide +kernel
private theorem sp82 : fastSparse 20 30 m82 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [54772, 22449, 136, 75605, 27552, 83128, 29829, 184141, 75452, 50705, 246959, 137229, 127233,
    183871, 104280, 22809, 80256, 159327, 250422, 223544, 165372, 52038, 88727, 243078, 127687,
    159415, 101219, 25436, 251072, 58834, 215987, 224087, 89803, 66922, 132467, 66958, 267641,
    166878, 3996, 256400, 277102, 161527, 20572, 110880, 255487, 260559]
private theorem eq83 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -5, 5) (0, 1, 1) c83 =
  m83 := by decide +kernel
private theorem sp83 : fastSparse 20 30 m83 maskTab R02.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [88356, 54772, 75605, 64611, 119940, 50705, 27552, 169, 235476, 40956, 184141, 111874, 250422,
    219530, 209817, 127687, 134156, 76647, 275333, 121521, 236003, 101219, 112566, 39008, 251072,
    128316, 253397, 166790, 52623, 166878, 142142, 313778, 260559, 315074]
private theorem eq84 : m80 ||| fastAccum 8265 maskTab 15 pool (1, 0, 3) (8, -7, 7) (0, 1, 1) c84 =
  m84 := by decide +kernel
private theorem sp84 : fastSparse 20 30 m84 maskTab R02.flagTab = true := by decide +kernel

private theorem done3 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,7,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq3
    sp3
private theorem done4 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,5,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq4
    sp4
private theorem done5 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,7,5) (0,1,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq5
    sp5
private theorem done6 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,5,7) (0,1,1) R02.union m2 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq6
    sp6
private theorem done2 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,3,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,3,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq8
    sp8
private theorem done9 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,1,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq9
    sp9
private theorem done10 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,3,1) (0,1,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq10
    sp10
private theorem done11 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,1,3) (0,1,1) R02.union m7 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq11
    sp11
private theorem done7 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,1,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,7,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq13
    sp13
private theorem done14 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,5,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq14
    sp14
private theorem done15 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,7,1) (0,1,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq15
    sp15
private theorem done16 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,5,3) (0,1,1) R02.union m12 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq16
    sp16
private theorem done12 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,3,1) (0,1,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,3,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq18
    sp18
private theorem done19 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,1,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq19
    sp19
private theorem done20 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,3,5) (0,1,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq20
    sp20
private theorem done21 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,1,7) (0,1,1) R02.union m17 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq21
    sp21
private theorem done17 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,1,3) (0,1,1) R02.union m1 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 19 29 dirs19 dirs29 (1,0,3) (2,1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-1,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq24
    sp24
private theorem done25 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-3,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq25
    sp25
private theorem done26 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-1,-3) (0,1,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq26
    sp26
private theorem done27 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-3,-1) (0,1,1) R02.union m23 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq27
    sp27
private theorem done23 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,-1,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-5,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq29
    sp29
private theorem done30 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-7,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq30
    sp30
private theorem done31 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-5,-7) (0,1,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq31
    sp31
private theorem done32 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-7,-5) (0,1,1) R02.union m28 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq32
    sp32
private theorem done28 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,-3,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-1,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq34
    sp34
private theorem done35 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-3,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq35
    sp35
private theorem done36 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-1,-7) (0,1,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq36
    sp36
private theorem done37 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-3,-5) (0,1,1) R02.union m33 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq37
    sp37
private theorem done33 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,-1,-3) (0,1,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-5,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq39
    sp39
private theorem done40 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-7,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq40
    sp40
private theorem done41 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-5,-3) (0,1,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq41
    sp41
private theorem done42 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-7,-1) (0,1,1) R02.union m38 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq42
    sp42
private theorem done38 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,-3,-1) (0,1,1) R02.union m22 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 19 29 dirs19 dirs29 (1,0,3) (2,-1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,7,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq45
    sp45
private theorem done46 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,5,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq46
    sp46
private theorem done47 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,7,-3) (0,1,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq47
    sp47
private theorem done48 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,5,-1) (0,1,1) R02.union m44 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq48
    sp48
private theorem done44 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,3,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,3,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq50
    sp50
private theorem done51 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,1,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq51
    sp51
private theorem done52 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,3,-7) (0,1,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq52
    sp52
private theorem done53 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,1,-5) (0,1,1) R02.union m49 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq53
    sp53
private theorem done49 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,1,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,7,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq55
    sp55
private theorem done56 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,5,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq56
    sp56
private theorem done57 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,7,-7) (0,1,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq57
    sp57
private theorem done58 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,5,-5) (0,1,1) R02.union m54 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq58
    sp58
private theorem done54 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,3,-3) (0,1,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,3,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq60
    sp60
private theorem done61 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,1,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq61
    sp61
private theorem done62 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,3,-3) (0,1,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq62
    sp62
private theorem done63 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,1,-1) (0,1,1) R02.union m59 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq63
    sp63
private theorem done59 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,1,-1) (0,1,1) R02.union m43 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 19 29 dirs19 dirs29 (1,0,3) (2,1,-1) (0,1,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-1,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq66
    sp66
private theorem done67 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-3,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq67
    sp67
private theorem done68 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-1,5) (0,1,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq68
    sp68
private theorem done69 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-3,7) (0,1,1) R02.union m65 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq69
    sp69
private theorem done65 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,-1,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-5,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq71
    sp71
private theorem done72 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-7,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq72
    sp72
private theorem done73 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-5,1) (0,1,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq73
    sp73
private theorem done74 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-7,3) (0,1,1) R02.union m70 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq74
    sp74
private theorem done70 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,-3,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-1,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq76
    sp76
private theorem done77 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-3,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq77
    sp77
private theorem done78 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-1,1) (0,1,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq78
    sp78
private theorem done79 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-3,3) (0,1,1) R02.union m75 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq79
    sp79
private theorem done75 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,-1,1) (0,1,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-5,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq81
    sp81
private theorem done82 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-7,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq82
    sp82
private theorem done83 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-5,5) (0,1,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq83
    sp83
private theorem done84 : Certified 19 29 dirs19 dirs29 (1,0,3) (8,-7,7) (0,1,1) R02.union m80 :=
  fastTerminal (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok R02.flagTab_ok eq84
    sp84
private theorem done80 : Certified 19 29 dirs19 dirs29 (1,0,3) (4,-3,3) (0,1,1) R02.union m64 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 19 29 dirs19 dirs29 (1,0,3) (2,-1,1) (0,1,1) R02.union m0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 19 29 dirs19 dirs29 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  fastBranch (H := 8265) (P := 20) (Q := 30) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 19 29 dirs19 dirs29 (1,0,3) (1,0,0) (0,1,1) R02.union 0 :=
  done0

end Sun273568.Quad.Geo6.R02.PosX
