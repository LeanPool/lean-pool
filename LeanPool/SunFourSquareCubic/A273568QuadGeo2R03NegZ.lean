/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568QuadGeoPool2
public import LeanPool.SunFourSquareCubic.A273568QuadGeo2R03Tab
meta import LeanPool.SunFourSquareCubic.CertificateHex

/-! # Quad Geo2R03Neg Z -/

@[expose] public section

namespace Sun273568.Quad.Geo2.R03.NegZ
/-- Packed bitset 0 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask0 : Nat := sunMask% [
  "f1090af93b1bf9ff8af34f0afffffffffbfbg13/9f98af55f5ef509fbg13/3092af32f2fffffffffabaef1",
  "1f0a89400a9d711b8cf00a8a4f1af9511ff9f8aag12/88500accdf5f9c49g14/ea622aaa626fea622aaa66",
  "2e88520ag114/9f311b95f11b935f1bb3333f91f13bg12/91111bd5575f9511fbg13/3111bbbbbbfb3b3bb",
  "ff777fd1111b850f0bf9bf9fc0ff0a82cf2a800f0e91ff2ag12/803f0bc4df5e940ffag12/ca0f4aaaff2f",
  "f23f2bf33f3f801f4afbf88a99b99b88f88a9acf8a88898fb9ffaag13/8b88afcdede9df9g14/caf88aeaa",
  "aafbaaaaaaaeaaeffffff81f00ab3333b80f08ef24f0e80010eb3f22ag12/80100acc565e9400fag12/quadGeo2R03NegZ_c20",
  "00aa2222fa2aa2af2222f88988ae7666ef77f7ff2f22baf6ffaa22baeb3f22ag12/af362ae6767eg18/e22",
  "2faffffffe666eeb2223eb3333bfff88a9ff99b8fff8a8fffce8ff9ffdffceeg12/9ff99fcffefe9ffbfbg",
  "12/eff88aaffaafaffaafffffffaff88acf448a993d9bccf4de8a4f8a8c258e9bf4aag12/989c8ecf56de9",
  "f84fag12/ea26aaae26afaa26fbaa66ae8814ca83002eb3f73b82f42ac24f2affffff93f02ag14/98fafff",
  "fffde01fag12/caf8aaffffffa2222fffffffc6547e8f0f1a9f3f1b9fff1baf6f2aff8f8f9fff6ag12/8f1",
  "f0acfdf5e9f0ffag12/ef0f0aaf2f2faf2faaaf2f2f8f1f0ff544eed57ddfcff5ceffffffcf45fef5f5eg1",
  "3/c456cfc476ded444feg12/c644fee666eff777ffee66efffffff9101fa99b99b90f70fb34f0b91210e95",
  "f52g13/9f130ad457g20/d2030fb2233fb2f32abaabae90311ag108/a9898ad1b11b80f88a83cf2a82910f",
  "91f17bg12/8f9f8ac4df5ff4c4feg18/a2a22fa2a22aa2a62ec0d08a91020a9333fbf1f28a834f0a8f8f8e",
  "9ff22g19/c55e5e9512fag12/c30a8ae3222fa327ffa3222e899afag109/10f0b91393b80fa1b935f1bfff",
  "fff95f82bg12/88180fc4fe5ff408g14/c2f90bba6a2fa23e2bffffff80f8fb8f898a9f311bffffff9f5f9",
  "b9f010e9ff4fag12/8ff01acffede9f00fag12/ef000aff666fafafafffffff8f580ae362ffb333fff2f2f",
  "aa26ffaa363feb3f2fag12/e332faeefefeb622fag12/e222ffa222ffb33ffba22afea23ffab186fabf315",
  "bb3f27ebf5f4fb3014ef5fc6eg12/b110faf5565eb500g15/3806ab3226fb3626ef32feeb1104fffffff99",
  "bf9fcff44fa24f0a80010e91f0fag18/c4f65eb622fag12/c20f8ab3333fa2262aaa2a2ec454ff9df88f9f",
  "31ff85f0ff8f5f8fc45d5fd5f02g13/8c500fc45f5ff412g14/c6901fa732bff6766fa6f22fa6ff2f"]

/-- Packed bitset 1 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask1 : Nat := sunMask% [
  "f1090af13b1bf1ff0af34f0afffffffffbfbg13/9f98af55f5ef509fbg13/3092af32f2fffffffffabaef1",
  "1f0a89400a9d711b8cf00a8a4f1af9511ff9f8aag12/88500acc5f5f9c41g14/ea622aaa626fea622aaa66",
  "2e88520ag114/9f311b95f11b935f1bb3333f91f13bg12/91111bd5575f9511fbg13/3111bbbbbbfb333bb",
  "ff777fd1111b850f0bf9bf9fc0ff0a824f2a800f0e91ff2ag12/803f0bc45f5e940ffag12/c20f4aa2ff2f",
  "f23f2bf33f3f801f4afbf88a99b99b88f88a9acf8a88898fb9ffaag13/8b88afcdede9df9g14/caf88aeaa",
  "aafbaaaaaaaeaaeffffff81f00ab3333b80f00ef24f0e80010eb3f22ag12/80100ac4565e9400fag12/quadGeo2R03NegZ_c20",
  "00aa2222fa2222af2222f88988ae7666ef77f7ff2f22baf6ffaa2232eb3f22ag12/af362ae6767eg18/e22",
  "2faffffffe666eeb2223eb3333bfff88a9ff99b8fff8a8fffce8ff9ffdffceeg12/9ff99fcffefe9ffbfbg",
  "12/eff88aaffaafaffaafffffffaff88acf448a99359bccf4de8a4f8a8c258e9bf4aag12/989c8ecf56de9",
  "f04fag12/ea26aaae26afaa26fbaa66ae8814ca83002eb3f73b82f42ac24f2affffff93f02ag14/98fafff",
  "fffd601fag12/caf8aaffffffa2222fffffffc6547e8f0f1a9f3f1b9fff1baf6f2aff8f8f9fff6ag12/8f1",
  "f0acf5f5e9f0ffag12/ef0f0aaf2f2faf2faaaf2f2f8f1f0ff544eed575dfcff5ceffffffcf45fef5f5eg1",
  "3/c456cfc476ded444feg12/c644fee666eff777ffe666efffffff9101fa99b99b90f70fb34f0b91210e95",
  "f52g13/9f130ad457g20/d2030fb2233fb2f32abaabae90311ag108/a9898ad1b11b80f00a83cf2a82910f",
  "91f17bg12/8f9f0ac4df5ff4c4feg18/a2a22fa2a22aa2a62ec0d08a91020a9333fbf1f20a834f0a8f8f8e",
  "9ff22g19/c5565e9512fag12/c3020ae3222fa327ffa3222e899afag109/10f0b91393b80fa1b935f1bfff",
  "fff95f82bg12/80180fc4fe5ff408g14/c2f90bb26a2fa23e2bffffff80f8fb8f898a9f311bffffff9f5f1",
  "b9f010e9ff4fag12/8ff01acffede9f00fag12/ef000aff666fafafafffffff8f500ae362ffb333fff2f2f",
  "aa26ffaa363feb3f2fag12/e332faeefefeb622fag12/e222ffa222ffb33ffba222fea23ffab106fabf315",
  "bb3f27ebf5f4fb3014ef5f46eg12/b110faf5565eb500g15/3006ab3226fb3626ef32feeb1104fffffff99",
  "bf9fcff44fa24f0a80010e91f0fag18/c4f65eb622fag12/c20f8ab3333fa2262aa2222ec454ff9df88f9f",
  "31ff85f0ff8f5f0fc4555fd5f02g13/84500fc45f5ff412g14/c6101fa732bff6766fa6f22fa6ff2f"]

/-- Packed bitset 2 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask2 : Nat := sunMask% [
  "ff5ffbffffbbffffeag38/5ffefffdfbg15/dg16/effeffdffaff5ebbfffffffdf7fbfffffffff7fffdffa",
  "ag13/d57fffffffffdg18/77bbfe7eg15/b5ffbg218/7ffbfbffbff3ffeg14/bg17/a7fabg26/7ffbffffa",
  "fffffffff7ffff77ffbfffffffffdg16/efaff9ffag14/8feefffdeg23/dbffaefafffffffffeg119/7efe",
  "fffffffaf6efffffffffefeefff7fbg14/76g28/77fbg14/7ffffb7ffbg110/7ffff9fffffcg66/7ffffee",
  "g23/7ffffff7fbfffffag15/5fbg27/dfbg15/dfbg23/eg11/bfffffbffffffffeffffffffeg14/5fffffd",
  "ffffffffbg17/bff6g17/5fffff5g13/eeffffffff6ffef7g17/e7fefff7ffeg25/e6feg21/5ffefdfdg17",
  "/7eefdf5eg15/dfeffcd7g22/77fff777bg14/8g114/dfbbf9f5fbf1fdg11/7fff1f5g16/dfbbfffffffdf",
  "dg40/dffffffffefff7ffffffebg47/bg17/bf3e7efffffffffeffffbfffag158/7feffefeg27/e6eeg24/",
  "bfff5bbg16/bffff5g17/7bbfffffffffdg17/5ffff7g17/7g124/3g12/7feeg19/95efbff5ffffdg21/bf",
  "3feg13/ef15g13/bffff4g11/7ag28/7g29/7g10/efffffdg16/7g12/7ffffdfdg16/57ffff5g24/7fff77",
  "7g20/"]

/-- Packed bitset 3 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask3 : Nat := sunMask% [
  "ff7fffffffbg70/dg16/efffffdfffff7ebg22/7fffdffaeg13/d7g29/77bffefeg15/b5g221/7ffbffffb",
  "ff3g35/e7feg27/7fffffffefffffffff7ffff77ffbfffffffffdg16/efaffdffag14/8ffefffdg24/dbff",
  "effefffffffffeg120/efefffffffaf7g19/bg14/77g28/77g21/b7ffbg121/eg71/eg57/bg29/bg15/dg2",
  "5/eg11/bg14/effffffffeg14/7fffffdg29/6g23/7g23/6ffeg56/6g26/efffdg17/7eefdffeg17/efffd",
  "7g22/77fff7f7g15/ag117/bfffffbf7g13/7fff7g21/bg59/eg79/7efefffffffffeffffbfffeg160/eg3",
  "2/eeeeg29/bbg16/bg23/bbg32/7g17/7g139/eg72/eg16/bffff7g11/7bg28/7g40/eg22/7g12/7ffffdg",
  "18/77g29/7ffff7g21/"]

/-- Packed bitset 4 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask4 : Nat := sunMask% [
  "ff5fffffffbfffffeg46/dg17/dg16/efffffdfffff5ebg26/dffaeg44/77bffffeg16/5g221/7ffbfbffb",
  "ff3ffeg14/bg18/7g29/7fffffffafffffffff7ffff77g12/dg18/aff9ffag14/9fffffffeg23/dbfffffe",
  "g130/efefffffffaf6eg18/bg14/77g28/77g21/b7ffbg115/bg72/7g44/ag89/eg11/bg23/eg14/5fffff",
  "dffffffffbg20/6g23/5g23/7ffeg29/eg26/6g23/dffefffdg18/eefdffeg21/d7g22/77fffff7bg14/ag",
  "116/bbfbfffbg19/7g20/bbg59/eg80/e7efffffffffeffffbfffeg163/efeg28/eeeg24/bffffbbg16/bg",
  "23/bbfffffffffdg17/5ffff7g17/7g139/eeg23/bg47/eg16/bffffeg12/bg69/eg22/7g12/7ffffdg18/",
  "57ffff5g24/7g26/"]

/-- Packed bitset 5 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask5 : Nat := sunMask% [
  "ff7ffbfffffbg53/bg15/dg16/effeffdffefffefbfffffffff7g11/7fffdfffag49/eg240/7ffbfffffff",
  "bg35/affabg26/7fffffffafffffffff7fffff7ffbfffffffffdg16/efaffdffag14/8ffefffdg24/dbffe",
  "ffafffffffffeg119/7efefffffffbf7g10/efeefff7fbg15/7g28/77g21/b7ffbg193/eeg23/7ffffffff",
  "bg21/5fbg29/bg15/dg25/eg26/effffffffeg20/dg29/6g23/7g23/7ffeg22/eg33/6feg24/efffdg18/e",
  "efdffeg17/effddg31/bg14/8g117/bfffdfbf3g13/7fff5f5g19/bg50/dffffffffeg59/bg19/7efeffff",
  "fffffeffffbfffag160/eg32/e6eeg29/bbg16/bffff5g17/7bbg32/7g17/7g137/7feg20/9fffbff5g28/",
  "7g15/ef17g13/bg16/7ag28/7g40/eg22/7g12/7ffffdfdg17/7g29/7ffff77g20/"]

/-- Packed bitset 6 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask6 : Nat := sunMask% [
  "ff5ffbffffbbfffffag38/5ffefffffbg15/dg16/efffffdffafffebffffffffdg13/7fffdffaeg45/7bff",
  "ffeg238/7ffbfffffff3g17/bg17/e7feg27/7fffffffafffffffff7ffff77g12/dg18/aff9ffag14/8fff",
  "ffffeg23/dbfffffag132/efffffffaf7g10/efeeg20/77g28/77g21/b7ffbg121/cg72/eg38/ag17/bg45",
  "/dg25/eg11/bg14/effffffffeg20/dg29/6g23/5g23/6ffeg20/7feffffffeg26/6feg21/dffeg22/eefd",
  "ffeg17/effedg31/bg14/8g117/bfff7fbg15/7fff3g21/bg59/eg11/bg47/bg20/efefffffffffeffffbf",
  "ffag160/effefeg28/eeeg24/bfff5bbg16/bg22/7bbg32/7g17/7g137/7feg24/bffdg30/eg13/eff5g13",
  "/bg17/bg69/eg22/7g12/7ffffdg18/77ffff5g24/7ffff7g21/"]

/-- Packed bitset 7 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask7 : Nat := sunMask% [
  "ffdbffffffbfffffeg34/9bfffdffffffdg17/dffffefafffffffffebffffdfffffd2befffffffdfeeefff",
  "ffffbfbfff9ffaeg27/bg17/3bfffeafffffffffee7fefcdffeg121/5f5g11/bbfffffbbg13/9d1bbfff7f",
  "ffdf9fbg15/1fbfffbg11/7fff3fffbffffbbfbffbff3ffeafffffffbfffffbg29/7g21/bffffaffffffff",
  "3fffff2fffefffebafdfdg15/8fdaff9ffaag13/9fdfbfcfefefdg19/dbbfffeaffffffffefffeg117/efe",
  "fffffffaf6ebfffffffaefaffbffbbg15/7fbfeg25/7fbg15/7fffbfffbfffafefffffbg23/eg15/bfffff",
  "efefffbfbg17/bfffbg22/d7fff9fdfffdf7fffffffffdfdg21/9ddffffd7fffffdg17/7fffff7g11/7g11",
  "/bfffffffffbf6fag13/3fffbg27/3feg37/7fffeg11/bg14/cffffffffeg14/dffbffdffffffffag17/bg",
  "26/dffeg10/efffffffffcffeg29/eg26/efefffffffffeg11/dbfefffffffff7effffffff1fbaef5ffeg1",
  "5/dfffffd7g23/3bffff3bg14/2fffeg111/bbaf3f7bbg15/bfff7g20/bbfffffffffefeg31/be7fef7fff",
  "efff7g51/7fffffff3fbg15/bfbfff7fffffffffbfbfffbfffbg110/dfbbf3fffbf2fefbg32/d9bff6feff",
  "f7fcg19/bffeeag14/2fffbfffbbafff5bbg15/baefffffeg15/1bbfffefefff4g17/1fbffe6eg132/efff",
  "7g16/efeeg21/3fbfffffefff2g17/3fbffe2g10/effeg13/bffbg14/cdfeff9g23/dg32/bffffffffaeff",
  "ffddg12/7fff7g11/5ddfffdffbg15/d1bff5dffffff3g17/3ffffffbffffffff7fffff7ffff"]

/-- Packed bitset 8 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask8 : Nat := sunMask% [
  "ffdg13/eg46/dg17/dg16/efffffdfffffdebg26/dffaeg45/7bg21/dg224/bfbffbfffffeg14/bg29/7g4",
  "1/7g13/dg18/bff9ffag14/9fffffffeg23/dbg136/efefffffffffeebg17/bg15/7fbg27/7fbg19/bfffb",
  "g115/bg117/ag89/eg11/bg23/eg14/dfffffdffffffffbg17/bg26/dg56/eg50/dffeg22/bffdffeg21/d",
  "7g23/7g21/afffeg112/bbfbf7fbg19/7g20/bbg117/7fbg17/bg19/bfffbg112/bbfbfffbg43/efefff7g",
  "50/bbfff5bbg16/bg23/bbfffffffffdg17/5fbg137/eg45/7fbfffffefff7g17/7fbg17/eg16/bg87/eg4",
  "0/dg18/d7bfffdg24/7g26/"]

/-- Packed bitset 9 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask9 : Nat := sunMask% [
  "ffdg60/dg17/dg16/efffffdfffffffbg10/eeffffffffbfffffdffag47/bg16/7fffdg169/7g23/5g21/7",
  "ffffffffbbg10/effffffffbg35/7g35/7fffff3fffffffebefffdg15/bffbff9ffaeg19/dfefeg21/dbg1",
  "8/eg145/bffbbg47/bg19/bfffbfffefefffffbg23/eg21/efefffffbg17/bg31/bfdg46/dffffffdg61/a",
  "g85/7fffeg11/bg71/bg26/dg56/eg38/eg11/dffefffffffff7effffffff3ffbfffffeg21/d7g24/bg20/",
  "afffeg299/bg13/bfffffbfffbg112/bbf3fffbg43/efefff7g50/bbfff7bbg47/efff7g17/7fbg137/eff",
  "f7g49/efff7g17/7fbg17/eg16/bg87/efffffdg28/7g29/ddffffff7g17/7g15/7fffff7ffff"]

/-- Packed bitset 10 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask10 : Nat := sunMask% [
  "ffdfffffffbfffffeg39/dffffffdg17/dg16/efffffdffffffebefffffffdg17/dffaeg45/7bg246/bfff",
  "ffff3ffeg14/bg29/7g21/bg13/3fffff7g11/dfdg21/9ffag14/9fffffcfeg23/dbg14/eg123/efffffff",
  "af6eg34/7fbg27/7fbg19/bfffbg115/9fffffdg111/ag17/bg27/7g43/eg11/bg23/eg20/dg26/bg26/df",
  "feg53/eg50/dffefffffffff7g12/bffdffeg15/dfffffd7g23/7g21/afffeg112/bbfbf7fbg19/7g20/bb",
  "g119/bg17/bg13/bfffffbfffbg163/efefff7g51/bfff5bbg16/bg22/7bbfffffffffdg17/5fbg137/eg4",
  "5/7fbfffffffff7g17/7fbg17/eg16/bg87/efffffdg12/7fff7g36/d7fffddg24/7g15/7g10/"]

/-- Packed bitset 11 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask11 : Nat := sunMask% [
  "ffdbffffffbfffffeg34/9g11/dg17/dg16/ebffffdfffffffbeg19/bfbfff9ffaeg27/bg17/3bg148/7g4",
  "1/7g23/7g21/7ffffffffbbg10/eafffffffbg35/7g35/7fffff2fffefffffffdfdg21/9ffag14/9fdfffd",
  "feg163/eg47/bg29/bg19/bfffbg115/9g48/dg54/bg13/ag45/3feg37/7fffeg11/bg23/eg17/bg11/eg1",
  "7/bg26/dffeg92/eg11/dbfefffffffff7effffffff3fbbff5ffeg15/dfffffd7g23/3bg142/7g21/7g31/",
  "eg34/effff7g59/7fffffff7g17/bfbg13/bfbfffbfffbg110/dfbbfbfffbfffefbg32/dbbff6fefff7fcg",
  "19/bg27/bfbfff7bbg16/bg22/bbbfffefffff6g17/3fbg137/eg45/3fbfffffefff6g17/3fbg14/effeg1",
  "6/bg87/efffffdg28/7g24/d1fff5dg24/3g15/7g10/"]

/-- Packed bitset 12 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask12 : Nat := sunMask% [
  "ff5fdg11/deg34/eeg26/dfffff6fefffffffffeffeff5ffefff7dffdfffffdf5dg10/7fffdfdeeg13/df7",
  "dffcffdg22/7fffefffffef7eeg230/7g13/dg32/effefffffffff6g17/5ffffeffeffe7fefff7ffffe5ff",
  "efffffffdfddg20/dffeg14/dffcffcdedg22/ddffeffefffffffffeg12/7dg10/5dg10/deffff7eeg21/6",
  "defff6feg15/5dg10/efeg11/eff77g11/7g12/eeg21/7g28/77fffffffffe6feeff6ffeff7g118/dfffff",
  "dg48/eg22/eeffffeeg17/5ffffff7fffffffeg15/5g19/effffffff67feg15/dg10/6eg10/5ffeg10/dff",
  "fffdfffffffffeffffffffeg17/effdfdfff6g19/dfff6g11/6fffff5fffff5g13/deffffffff6ffeg22/e",
  "fff7fdfff7g23/6fefff7g17/dg23/efeefdfdeg17/eefcdg46/cg114/dffffdf5fffdfdg11/5fff5f5g21",
  "/ddffff7g23/7fffff7f7g10/dfffff77g11/7feg38/7ffffffffeg14/7ffff76fefffffffff6ffffffffe",
  "g110/7g10/6g19/eeg17/effefefff76eg27/6feeg17/dffff5dg22/5g17/7dg33/7g17/7ffffff7fffff7",
  "fff6f7fefffffffff7fefff7g17/7fefefefff7f6g27/7fffffffffef6fffeg31/dg17/dffffffdg24/dg2",
  "1/ddg30/5effff4g23/6ffffeg17/dg11/e6efffeg13/dffff7fff7g12/7dfffdfcg15/df7cfff5fdff77g",
  "17/d7fff77efff776eg13/"]

/-- Packed bitset 13 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask13 : Nat := sunMask% [
  "ff7g13/dg81/effeff5ffeg15/5g11/7fffffffeg290/7g13/dg32/effefffffffff7g17/7ffffeffeg14/",
  "e5g12/dg21/dffeg14/dffcfffdfdg22/ddffeffefffffffffeg24/5g17/7g23/7fffff7g46/7g12/7g12/",
  "eeg21/7g28/77g16/6fffff7g118/dg77/eeg23/7ffffff7g23/5g29/7g17/dg25/eg35/eg17/effdfffff",
  "7g23/eg23/7g23/7ffeg22/efff7fdfff7g23/6feg47/eefdffeg17/eefddg46/cg119/df5fffdfdg15/5f",
  "5g51/7g18/dg88/7efefffffffffeffffffffeg160/effffffff77g54/7g23/5g17/7dg33/7g17/7g142/d",
  "g17/dffffffdg46/ddg30/7eg28/7g40/eg22/7g12/7ffffdfdg17/7ffff7fffff7g17/d7ffff7g21/"]

/-- Packed bitset 14 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask14 : Nat := sunMask% [
  "ff5g14/eg80/effefffffeg13/df7g15/dffeeg45/7fffeg240/7g46/effefffffffff6g17/7fffffffeff",
  "fffffff7ffffe5ffeg218/7g12/7g12/eeg21/7g28/77g16/6fffff7g118/dfffffdg48/eg22/eeg23/dff",
  "ffff7fffffffeg15/7g28/77feg15/dg25/eg35/eg20/dfffff6g47/5g14/effffffff6ffeg22/efff7fff",
  "ff7g23/6feg21/dg25/eefdfdeg17/effcdg46/cg114/dffffdf5fffdfdg11/5fff5f5g27/7g23/7g18/dg",
  "20/eg47/eg19/7efefffffffffeffffffffeg110/7g49/effefefff7eeg53/5g23/5g17/7g34/7g17/7g16",
  "0/dffffffdg46/ddg31/eg33/eg35/eg22/7g12/7dfffffdg17/7ffff5fffff7g18/7ffff7g21/"]

/-- Packed bitset 15 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask15 : Nat := sunMask% [
  "ff7g13/dg35/eg27/dg17/effeff5ffeg15/5dg10/7ffffffeeg15/7dg273/7g13/dg35/efffffffff6g17",
  "/5g23/5g126/5dg18/eg21/7g52/7g12/7g13/eg21/7g28/77g16/6fffff7g118/dg54/eg22/eeg86/eg38",
  "/dffeg35/eg17/effdfffff6g23/eg11/eg11/7g13/dfffffffff7ffeg22/efff7fffff7g23/7feg48/efd",
  "ffeg17/eefddg46/cg119/df5fffdfdg15/df5g70/dfffff7g12/7g49/eg14/7fffff6fefffffffffeg130",
  "/7g19/eeg26/7g55/7g23/7g17/7g34/7g17/7g142/dg24/dg46/ddg30/5fffff4g23/7ffffeg35/eg22/7",
  "g12/7dfffdfcg17/7g10/7g17/d7ffff7eg20/"]

/-- Packed bitset 16 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask16 : Nat := sunMask% [
  "ff5g13/deg34/eeg34/efffffffffeffefffffefff7dffffffffdffdg14/dfdeg50/efffffeffeeg230/7g",
  "13/dg35/efffffffff6g17/5g11/7fffff7fffff5g114/7dg11/dg11/effffffeg21/6deg33/efeg14/7g2",
  "5/eeg21/7g28/77fffffffffe6feeff6ffeff7g118/dg54/eg22/eeffffeeg17/dg14/eg44/effeg15/dg1",
  "0/eeg10/dffeg35/eg17/effdfdfff6g23/eg11/6fffff5fffff5g23/7g29/7fdfff7g29/7g17/dg25/eef",
  "dfdeg17/eefddg46/cg114/dffffdfffffdg17/5f5g27/7g23/7g25/7g13/eg47/eg20/efefffffffffeg1",
  "19/7g10/6g43/efff7feg27/6feeg17/dffff5g23/5g17/7g34/7g17/7ffffff7g23/7fefff7g17/7fefff",
  "efffff6g93/dffffffdg24/dg21/ddg30/5effff5g23/6ffffeg29/e6efffeg13/dffffffff7g12/7dffff",
  "fdg17/7efffdfdfff7g17/d7fff77ffff777eg13/"]

/-- Packed bitset 17 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask17 : Nat := sunMask% [
  "ff9bfbfffbbbffffeag17/bg15/9fbffdf7effabfbg15/d2affaf2fffffffffabaeffff6afff33fffffffb",
  "dff7g10/b3ff9ffaeg18/ecffffbcfbg14/eff32eaefb6ffbf33fffffffbff3g119/33bf7ff7ffffffff3b",
  "33ff3f73bg12/bbbbbbf7f77g20/3f3bbbbbbbfb3b3bbffff7ff7f33b9fdf3bffffffe0ff6afffffffaeff",
  "e91ffbag12/91ff3bc4df7ef5effbg13/aff6aafffaff3ffbbf3ff3g118/3bbbbf7bba2fffefffffff2afa",
  "ebbf7aag12/b3b3bbeef6feg18/e2f6aaf6aaefbbbbbbffffffbfbafaffff7fffff7ff3ff7ffffffffaaba",
  "eg21/77g26/2f2fafffffff7f7ffb2aafeb7ff3bg108/dfdfff99ffffddg11/effffdg25/dfff9fag15/ea",
  "g11/bbfffaag10/9f9bbfbbf7fb8bffeag12/bbf6aag24/dfa3feg12/cffdeeffffffbbb3bfffffffdfd4f",
  "e9f9ffb9ffffbg18/dffffeg12/9ffffbcfdffe9faffeg12/effffag12/bfafff9f9fffffd7ffdffdffeff",
  "fefffffffffe7fefff5eg16/7ffdff6ffdff6g14/cff4ffefffeffff7ffefeeefffffffff93fbffffffdff",
  "f6ffffffff3f32ed5f52g13/df9f7bdfd7g20/dff3aff2ebfff3f33bffffffd4b1fag108/bf9bbbf9f1bb9",
  "8ffebfffffff2b32f91f57g13/9f9fbbfffffff4f6g20/b2fa2fb3f33fbaae2fd4d0fbdff77g21/afaeg24",
  "/e7ff7fddbbfag12/d3fbbbe3ab2fffffffa3ab2e9dfbfag110/df3bffffff80ff7bg30/9f993fc4fe7ff4",
  "aag14/c2f92bbaea2fbbbf3bg12/9f9bfb9ff13bg16/3e9ff4g14/9ff13bcffefe9fa6fag15/13bffee7ff",
  "fbfbfffffff9fd83ag110/bffbfffffffbg11/bbg22/9f9fbfddffffdfbg15/bf9fbfffffffbfbfffbbfff",
  "fd99ffffffff9fffbg15/af2e9g27/7ebfaffag20/bf3fbfbf3bafaf2edfdg12/3fff7g11/7ff7ffffdg16",
  "/d57ff4df7ff4g17/6f3fff7fffff7f77ff6ff6ffeffef"]

/-- Packed bitset 18 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask18 : Nat := sunMask% [
  "ffdffbffffbbfffffag38/dffefffffbg20/efafffffffffeffffffffafff3bffffffffdg13/bbff9ffaeg",
  "25/dfbg17/3bffffbg241/bfffffff3g17/3g29/7eg20/bffffaffffffff7g239/bg37/7g29/3fbg14/ebf",
  "ffffffbg115/9fffffdg48/eg48/bfffffffbfffffag15/7fbg27/3feg41/eg11/bg23/eg17/bffdfffffe",
  "ffeg17/bg26/dg23/effeg58/eg21/dbg23/baefdfdag15/dfffffdg24/bfffffbg15/cg114/dbbbf9f5bb",
  "g15/bfff1f5g16/dfbbfffffff5g45/bfff7g59/bfag15/bfbffebefffffffffebfefffffag110/dfbbfff",
  "ffff6fffbg32/d9bffefefff7eeg17/9ffffeeag22/bfbfff5bbg16/befff4g17/1bbfffefeffe6g22/eeg",
  "133/bg45/bfbfffffffffbg17/bfbg34/bg15/efeg33/eg25/bfffffffffefffffdg12/7fff7g36/d5fffd",
  "dg24/3g15/7g10/"]

/-- Packed bitset 19 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask19 : Nat := sunMask% [
  "fffbfffffbbfffffeg34/9g29/dg16/ebg12/bg22/bbff9ffag20/dfffffffbg17/bbg142/bbbg13/bfbbf",
  "ffffbbg43/bfbfbg28/bbg10/eafffffffbfffffdg23/dfffefdg17/bg327/bg14/effffffffbg115/9g71",
  "/bg31/bfffffffbfffffag13/bfefbg29/eg41/efffffbfffffbg41/bg11/eg17/bg33/dffffffefffffff",
  "ffeffffffdeg22/eg40/eg12/bg12/effffffffbfbbefdfdag46/bbg164/dfdg27/dfeg34/eg90/bfbg13/",
  "bfbg120/bbg11/bg33/bbffefefffffeg17/9fbg27/bfbffffbbg16/befffeg17/bbbfffefefffeg17/bfb",
  "g23/eg159/bfbfffffffffbg17/bfbg34/bg15/eg71/eg60/dfffdg25/bg26/"]

/-- Packed bitset 20 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask20 : Nat := sunMask% [
  "ffdg53/dg64/dg17/dg23/dfffffdg310/dfffffffdg490/dffffddg94/dfdfffffffffdg65/dffdg22/dd",
  "ffffffffdg41/dfffffdfdfffdg41/dfdfffffdffffffdg44/dfffffdg17/dffdg28/dg28/dfdg22/dg161",
  "/dffffdffffddg16/ddg16/dg12/dg40/dg233/ddg34/dffdffdffffffdg16/dffdg26/dfdfffdffdg23/d",
  "g14/dffdffdg47/dfddg161/dffffdg24/dg22/ddffffffffdg23/dg71/dg38/dg17/dfffddffffdg46/"]

/-- Packed bitset 21 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask21 : Nat := sunMask% [
  "g10/bg51/bg19/bg29/bg26/dg23/dfffffffbg17/bbffffffffbfbbfffffffbffbg119/bfbg36/bbbbbbg",
  "25/bfbbbffffffbbbbbbfffffffffbbg18/bg13/dg16/99fffbfdfffffdfffbg13/bg11/bffbbg123/bbbb",
  "bffbbg36/bbbbbbg28/bbffffffbbbbbbffffffbfbbfbg81/bg14/bffbffbffffbg114/99g22/dg48/bg16",
  "/bbg10/bfbbbfbbffffbffffbg72/bbbbbg13/9fbffb9ffffbg18/dg17/9ffffbdfffffdg22/bg12/bg20/",
  "dg23/dg20/dfffffdg17/dffdg28/bbfbg25/dfdg16/bffbg28/bffffffffbfbfbg127/dffffdg17/ddg16",
  "/dg53/dg65/ddg16/dffffbg18/9g118/bffffff9ffffbg32/bbfffffffffdbbg17/9fbffffffbffffbg18",
  "/9ffbbbg18/dg17/9ffbbbdfffffdg31/bfbfffffffbffbbbg159/bfbfffffffffbg50/bfffbg19/dg31/b",
  "g27/bfbfbbbfffffdg38/dg17/dfffdfffffdg19/bg26/"]

/-- Packed bitset 22 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask22 : Nat := sunMask% [
  "f188f4f1fa85f99f9cffce44f1a8c4ffee6fffffffff8f04f19845ffffffff8c44ffffffff8f2ff58cfeff",
  "fffff3c805f3aaf6f1885c13ff089ffff973fa2a57ff5c91fa08d5fe4cg10/8855fecfffffff5ff228ffff",
  "ff17f22873f2aaffffff13f31f57f64c11f2f8g109/1d151f1f11115f11fffffff33fb3377f777ffffffff",
  "9f11199113ffffff73b33bg12/51911bffffff9b99995ff55511d11f918200ffffff119000dfccfc1188f8",
  "fdccfcffffffff8f3091d141ffffff718001g12/59911fffffff13808157e65511ff0873fa2291f02011f0",
  "0077ff4499f88855ff44g10/8011f0f1ffffff51f00fffffff11f11151f00affffff1bf4f1f3f030ffffff",
  "fdfccc99f888f9999ddfcccf998f88ddccccffffffffafafb99889fffffff9f98affffff99a989d98c8bff",
  "ffffbb8889bbaaaa99888811c800f5fd55919801ffffff118c00d5ec44ffffffff9f11119821ffffff518a",
  "20ffffff11c810518afaffffff13dc011ba800119808f98eac99fe8a999fa8dfceccb99f9g15/8fa8999e9",
  "9ffffffd98e98fffffffdcecfd99f9bffffffdfae8ffbaf8cb98e88998aff99f99fb9999fdfcccfbd88afd",
  "fccg10/afaff9988fffffffdf88cfffffff99888ff99d9ffffffffb8a8fdffcef99888f33a222b7f22233b",
  "22277ef6633aa2277ee66ffffffffaf22g12/7bb222ffffffbbaaaaf7ef6effffff33a22333b33333a23a1",
  "f8c509ff058ffffff7fef76ffffff5ff454ffffffff9f5f9ff8dbffffff5fc454ffffff1f91517fa27afff",
  "fff9f80d11fa870ffffffff85f2fffdd31f958f5fecc61fcc8b5fc4ceffffffff8f821ff783ffffff5f848",
  "2ffffff1fa482df8cfaffffff1f86831fa483fffffff18100fffffff9d002f7cd44f1f808f5c444fffffff",
  "f8f00f39041fffffff18000g13/9988ffffffff7c4f5f3a201f3a22ag12/519c0f57cc4455cc4655c44cff",
  "ffffff8f00d99c89ffffff55c645ffffff51848453860effffff53854157b5115184085dc446f7f66655d4",
  "46dfccce75cc4f55c446ffffffffef4655d447ffffffd5c456ffffff55c44655c54effffff5fc5475fe446",
  "55c5fefbd9d9ffffff9999d957fd55g20/9f511f9151ffffff55d5ddffffff33b37fd999dbg12/13b1f111",
  "91593fa223bffaaabfbaaa7fee663faa227ff766ffffffffaf223fb223ffffffffaaaaffffff3fa2227fef",
  "2affffff3fa2237fe66f3faf2a15c00099f000119000ffffff11880055f4fcffffffff8f005f9205ffffff",
  "f5c544ffffff11848f57c44fffffff1bf00113a00f118008ff8208fff208g14/aa2effc64fffffffff9f8c",
  "fff209ffffffff820fffffffff860fff931bffffffff8209ffa209ff8208g108/11a0089ff88f11bf1957f",
  "c4f19a80855ecg12/8819b009ffffff51a808ffffff13a00851a81affffff77e6fff3a00a11a40abfafaab",
  "dff88ffffffdfcfccdfcfccdddffdg10/ccfd9ff9ffffffdf8f88ffffffddcfccdd8fag13/9faf88dd9fff",
  "33a26f91ff4f33ba6fdfcf4f11884f55d55g13/11904fffffff59804fffffff11915f73a2ffffffff13c25",
  "f13af4f118f4f"]

/-- Packed bitset 23 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask23 : Nat := sunMask% [
  "f188f4f1fa05f99f9cffce44f1a844f7ee6fffffffff8f04f19845ffffffff8c44ffffffff8f2ff18cfeff",
  "fffff38805f3aaf6f1885c13ff089ffff933f22a57ff5c11fa0855f64cg10/0855f64fffffff5ff228ffff",
  "ff13f22873f22affffff13f31f57f64c11f2f8g109/19151f1f11111f11fffffff33fb3377f777ffffffff",
  "9f11119113ffffff73b333g12/51911bffffff9b99995ff55511911f118200ffffff119000dfccfc1188f0",
  "fdccfcffffffff8f30119141ffffff718001g12/51911fffffff13800157e65511ff0833f22291f02011f0",
  "0077ff4499f88855ff44g10/0011f0f1ffffff51f00fffffff11f11151f00affffff13f4f1f3f030ffffff",
  "fdfccc99f888f9999ddfcccf998f88ddccccffffffffafafb99889fffffff9f98affffff99a989d98c8bff",
  "ffffbb8889bbaaaa998888118800f5fd55119801ffffff118c0055ec44ffffffff9f11119821ffffff518a",
  "20ffffff118810518afaffffff139c0113a800119808f98eac99fe8a999fa8dfceccb99f9g15/8fa8999e9",
  "9ffffffd98e98fffffffdcecfd99f9bffffff9bae8ffbaf8cb98e88998aff99f99fb9999fdfcccfb988afd",
  "fccg10/afaff9988fffffffdf88cfffffff99888ff99d9ffffffffb8a8fdffcef99888f33a222b3f22233b",
  "22277ef6633aa2277e666ffffffffaf22g12/73b222ffffffbbaaaa77e76effffff33a22333b33333a23a1",
  "f80509ff050ffffff7fef76ffffff5ff454ffffffff9f5f9ff8dbffffff5fc454ffffff1f91517fa27afff",
  "fff1f80511fa070ffffffff85f2fff5d31f958f5fecc61f8c835fc4c6ffffffff8f821ff783ffffff5f848",
  "2ffffff1fa482df8cfaffffff1f86831fa483fffffff18100fffffff19002f7cd44f1f800f5c444fffffff",
  "f8f00f39041fffffff18000g13/9988ffffffff7c4f5f3a201f3a22ag12/51940f57cc4455cc4655c444ff",
  "ffffff8f00d99c89ffffff55c645ffffff51840453860effffff53854153b51151840855c446f7f66655d4",
  "46dfccce75cc4f55c446ffffffffef4655d447ffffff55c456ffffff55c44655c54effffff5fc54757e446",
  "55c5fefb99d9ffffff9999d957fd55g20/9f511f9151ffffff55d555ffffff33b37fd999dbg12/13b1f111",
  "91593fa223bffaaabfbaaa7fee663faa227ff766ffffffffaf223fb223ffffffffaaaaffffff3fa2227faf",
  "2affffff3fa2237fe66f3faf2a11800091f000119000ffffff11880055f4f4ffffffff8f001f9205ffffff",
  "f5c544ffffff11840f57c44fffffff13f00113a00f118008ff8208fff208g14/aa2effc64fffffffff9f8c",
  "ffb209ffffffff820fffffffff860fff931bffffffff8209ffa209ff8208g108/11a0089ff88f11bf1957f",
  "c4f11a80855e4g12/0811b009ffffff51a008ffffff13a00851a01affffff77e6fff3a00a11a40abfafaab",
  "dff88ffffffdfcfccdfcfccdddffdg10/ccfd9ff9ffffffdf8f88ffffffddcfccdd8fag13/9faf889d9fff",
  "33a26f91ff4f33b26f5fcf4f11884f55d55g13/11904fffffff51804fffffff11915f73a2ffffffff13825",
  "f13af4f118f4f"]

/-- Packed bitset 24 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask24 : Nat := sunMask% [
  "ff99fff9ffbg38/df9g11/c6g14/5fdg15/baaffffffff3fffbfffffff7ffeeeffffffbbfbbffffeg26/7f",
  "f2g14/7bf3bffffffffbf3bffff7ffbbfffeg111/575g19/7ff7777f777g12/5df577ffffff77f7g14/55f",
  "57g20/7ff7fbfbf3fffffff7fff6fffffff39bffffdg17/dff7ffffffff1bf2g13/79ff7fffffffffbfbff",
  "7ffffb3ff2ffffbb3f5f6fdfff6efffffffb9fbbff5fff5g13/9f3f1fffffff1f3bg16/bbbffffffbbf6f3",
  "f3f2f6g15/eeg13/ddfffdddfcfdg13/ddffdg24/dg13/eeefffffffffcfedg10/77bffffbfffffffbff3g",
  "19/3fbff3g24/7ffffbg10/77ffffffbbbffbfffffd9ffefb9g35/9g11/dffef8g17/bg24/9ffbg21/df9b",
  "fdfccg15/9d9bfffffffdff8g15/9fdbffffffffbeefffffffffbefffbffbffbffebf3fff72g42/7bfa76g",
  "13/7ff7fffffffb3ffb3f3fbf7b3ff3a3f9df5fffff9g21/5fdg12/bffdfbffffff7ffff4g12/7ffffbfff",
  "fffbfb7f3fffffeffffffffd7f7ffffff7ff7ffffffffdfdfffffcg15/7ff7ffffffff5ff7f7g12/dg13/e",
  "ee7ffe6g10/99f9fffffffff5f2fffffff1fbfdg19/b9ff1g37/7fff7fffffff3affag295/bfbfbg13/bbb",
  "ffbbfffbg108/3fd531fbf531fff4f1ffffff3b9937g18/7f93b5fffffff7f57dg12/77ff7fffffffbbf6f",
  "3ffffffb3fff9ff9fb9fff6a9g14/bf3fffc67g17/b9fffffffff6g17/73bffffffffaf2fffa6ffffbf2ag",
  "114/bffeag13/3g23/3ff33bffffff7fbe2g16/bbbffffffffe6ffffa3febfaf3fffffffbfffag13/dfdff",
  "fdddg27/dfbfag37/dfdfffffffffb7ffff3fff7fffffff35ddff77df7g13/bfb37fffffffffb17g14/7f3",
  "g15/7ffffb7ffff"]

/-- Packed bitset 25 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask25 : Nat := sunMask% [
  "fffffff9ffbg52/deg33/ebg12/bg10/eeffffffffbfbbg34/3g18/bg16/7g197/dg21/7g20/effffffffb",
  "g35/7ffeg32/7fffff3ffffffffbffdfffffffeeffffffffbffbffdg29/dffbg17/bg14/bfefeg142/bg54",
  "/bg19/bfffbg11/bg51/efag17/bg27/bg23/9g35/8g17/dg29/bg13/ag45/afeg37/3fffag83/bg122/eg",
  "12/bg23/bg75/3fffeg299/bg13/bfbfffbfffbg112/bbfbfffbg49/7f5g48/bbfff7bbg51/7g19/bg15/7",
  "g126/bg52/eag16/bfbg17/eg16/bg20/dg32/ag68/5fdfff7g31/1g17/bg15/7fffff7ffff"]

/-- Packed bitset 26 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask26 : Nat := sunMask% [
  "fffdfffdg55/deg32/bfbg24/efffffffbbffbffffeg29/bg18/bg19/bbg236/efffffffbbg35/bffeg37/",
  "bbfffffffbbffdfffdffffefffffffb9ffbffdfffdg25/9ffbg16/bbg14/bfafeg39/eg91/bg65/bg18/bf",
  "fffbg135/9fffffdg29/9g17/dbg25/bffbffffffbfbffffag79/bfbffbbfffag11/dg21/dfdg29/dg17/b",
  "g48/dg53/dg32/dfdg101/bg297/bfbg13/bfbffbbg224/b9g27/eg29/eg35/efffffffag118/ag52/eag1",
  "6/bbbg30/bg17/dfffffddg32/bg37/dg11/bfffffbg11/bdfdg53/bg26/"]

/-- Packed bitset 27 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask27 : Nat := sunMask% [
  "fffbffffffbg52/cg17/dg16/abg12/bg22/bbg34/bg17/bbg243/bfbg11/effffffffbfffffdg29/9bg40",
  "/bffffffffbbfdffffffffeffffffffbffbffdg29/9g35/bfefeg197/bg19/bbffbg171/cg39/bfffffffb",
  "g13/ag45/efeg37/bfffaffbffffffffbg53/eg17/bg134/bbg21/bfbg75/bfffeg297/bfbg13/bbbfffbf",
  "ffbg112/bbfbfdbbfffffbg45/dg39/bfffbffbfbbffffbbg51/eg18/bbg15/eg178/beg17/bfbg14/afff",
  "ffbg13/bg20/dg30/bg107/b9g17/bg26/"]

/-- Packed bitset 28 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask28 : Nat := sunMask% [
  "fffdfff9ffbg52/cg34/aag25/eg15/eg29/ag15/bffbg19/bg252/dg29/9g17/9g22/bbfffffffbbbfdg2",
  "3/dg29/9fbbg32/bfafeg197/bg18/bfbffbg140/ecg29/9g15/bffbg25/bffbffffffffbffffag45/efeg",
  "31/bfbffbbffbafffdg29/dg31/eg17/bg17/eg105/eg10/b9fbg101/bg299/bg13/bbfffbbg115/dbffbf",
  "fbg52/dg38/bg37/eeg29/eg34/aeffffbfbag114/bg56/eg17/bfbg14/abffbg11/bg23/ddg32/bg37/dg",
  "11/bg74/bg26/"]

/-- Packed bitset 29 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask29 : Nat := sunMask% [
  "fffdfff9ffafffbfbffffffff9f8ffffeg11/efeffbfbg11/ceg28/dfffbaag14/bg10/effffffbbffbeff",
  "feg13/eg15/afeg15/efefffffffbffbfffffffbbfffeg111/bfbg18/bbfbbg19/bbbbbbfffffffbfbfbg1",
  "3/bfbbbffffffbbbbbbffffffbfffbg15/bfefffffffb9fffffdeg28/9ffeg14/9g12/bfffffffffbbffff",
  "fffbbg11/efffffffbbfebeg17/efbfbfbfffffffbffafffffffbbfffffffbbbffffffbbfffffbfabeg31/",
  "dfffdfdfcfdg10/efbbbbbbfffffffbfbabfffffff9fdbff9fdbfffffffbbb9b9g12/dffdb9ffffffffbfb",
  "bg12/ddfdfdg12/bfbfbbg10/bbffffffddfdbffffffbfffffffffdfdffffff9fbff9g124/bfffffffbdff",
  "ffffeg16/bffbg11/efffffffb9efeff9ffbg11/bfffffefffffffbfffffffffabffffeag29/eg16/eefff",
  "fffbfffaffffffeffffffbbffbbfbffbfbbffbafffdfdfffffdg21/dfdg17/bg11/cg17/ag17/eg33/efff",
  "ffeg42/effffffeg27/dfdg21/cg18/edffbbg27/dfcg13/dffffffffafabg16/eg13/dffdg12/eeg13/df",
  "eedffffffffedg26/dg116/dg10/bff9g29/dg26/bfffddf9fbg13/bbbg24/eeffffffffeefeg14/efeeg1",
  "5/eg10/eg23/eeefffffffbff9bffbffafffbfffffffffbbb9bg15/efefffbg12/dfffffffffbadfffffef",
  "fffffffbbf9ffffffffbfbfefffffbg21/aebfffeeg12/ecg15/eg10/bfag15/bfb9ffaeafffbfaag114/b",
  "fffag13/bfbaffffeg13/efbfffbbfffffffffeag16/abbg14/abffbfffbfbfffbg19/dfeffffdg32/bfff",
  "fffffdefffddffbg19/dfffffbfbbffb9ffffffbfffffffffb9e9fffdg16/bbbg21/b9fdfffbg23/bafff"]

/-- Packed bitset 30 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask30 : Nat := sunMask% [
  "fffffffdg55/deg28/dfffbfbg32/bbffbg34/ag27/bffbfffffffbbg236/efffffffbbg35/bg40/bbffff",
  "fffbbg11/efffffffbbffbg32/bffag16/bbffffffffbfffffbfafeg39/eg90/bbg46/bbg17/bg18/bffff",
  "bg124/bfffffffbg47/bfffffffffbg25/bfffffffffafffffeag54/bfffbg14/bffbbfbffffbbfffag11/",
  "dg21/dfdg29/dg17/bg57/eg79/dg89/dg11/bg233/bg65/bg13/bg26/eg46/eg35/eg149/eg29/eg12/bg",
  "17/b9fffefffffffag114/bfffag13/bg38/eag16/bbbg18/bfffffbfffbg19/dffffffdg32/bg37/dg11/",
  "bdg16/bdfdg44/bg35/"]

/-- Packed bitset 31 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask31 : Nat := sunMask% [
  "fffffff9ffbfffffbg32/bfbg11/cg29/dfffbbag25/eg15/eg29/afeg15/efefffffffbffbffffffffbg2",
  "51/dg29/9g17/9g23/bfffffffbbg46/bfbfffffffbffbg26/bfffffbfafeg54/bbfbbbg19/bffbffbffbg",
  "73/bfbfbbg11/bg17/bg20/bg127/bg15/eg19/bg20/beffffdffbg25/bg16/ag58/bffffffefffffffbff",
  "bbfbfffffbffbffffdfdfffffdg21/dfdg29/cg17/ag17/eg39/eg49/eg27/dfdg44/bbg27/dfdg13/dg30",
  "6/ddfffbg13/bbg83/eg23/efffffffffbff9bffbffbg52/dfffffffffbfffffffefffffffffbf9g46/eeg",
  "29/eg30/b9ffaeffffbfbg157/bfffbbfffffffffebg16/abg16/bffffffbfbg30/dg42/eg39/bdg40/bg2",
  "3/bbfffffbg23/bbfff"]

/-- Packed bitset 32 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask32 : Nat := sunMask% [
  "fffffff9ffbfffffbffffffff9f9g35/dg29/dfffbfbg32/bbg65/bg11/bg234/bfffffffffb9g35/dg30/",
  "bg18/bbg19/bbffbg62/bffffffffbg32/dfffdg43/9ffbff9fdbg10/dfdg16/b9g27/dfdg47/bg20/bg12",
  "7/bfffffffbg48/9fffffdffbg11/bg13/bg10/bg64/bg14/bffbbfbffbffbffbffffdfdfffffdg21/dfdg",
  "47/bg137/dg73/dg15/dffffffffbfbg31/dffdg27/dfffdg153/dg43/dg30/dff9fbg13/bg252/bfbg18/",
  "dg44/bfb9ffffbfffbfbg133/bfbbg53/bbg16/bffffffbfbg23/dg48/dffffddg28/bfbbffb9g16/b9f9g",
  "44/b9fffffbg23/bbfff"]

/-- Packed bitset 33 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask33 : Nat := sunMask% [
  "fdfbfff9ffbfffffbeg29/efbbbg10/aefeffffffffeffffdfcfeg14/aafefffcfeffffbg11/bg13/dg29/",
  "dffbffffffffbffffffbfbbfffffffbbfbbfdfffff9ffbg111/bfbfbffffbbg36/bbbbbbfffffffbbbfbg1",
  "3/bfbbbffffffbbbbbbfffffffbfbbfdg11/bfffbag29/ebbfffbfffffff9effbg12/d9ffbffffffffbffb",
  "bffefff9bffbffffbbb9fffbb9fffbag12/dg16/efffbfbfffffffffag11/bfbg12/bffffbfff8beg12/bb",
  "ffbbffffbg31/bbbbbbg21/bfbfffebbffffffbbbbbbffffffbbbabab9ffbbfdg40/bbbbbffffffff9aafa",
  "ffffffbfebfafbfbfaffffffbbfffffba8febbffbbg109/dffff99ffbg19/dfecg16/bfbfffffffdfaafff",
  "fffffbfeafffbg11/bbbbfdffcfffbaaffbbbbbfbffffbbffffag14/eeg10/effeg15/efeffffffffeafbf",
  "ffffeffffffbbbbbffbbbbfbbaababfbffbfffffbg21/dg14/bffffbffffffffeffeg17/affffffffbffbf",
  "fadfeg36/dfecg10/effeg12/dfeefeg12/dffcg14/dffcfffffffffbbbfbg10/bg15/ecg13/efbbbfbfff",
  "ffff9bffbg13/dfcg135/dg28/dfecg10/eg15/dffeg32/dfefffdfedg62/ddg10/bfffffddfffbg12/dbb",
  "fff9bg113/dfbbbffffff9fffbbg26/efffffbbbffffffffdefffffffffbfeeffdffeffffffffbbfbfbdfe",
  "dff9baffbg32/eeg17/bbbfffffffffeg10/eefffffbbbffffffffbbbfffaabfffbabag120/bffffbg30/b",
  "bfffbfffffffbaaffffffffbfeafbfbfag15/bbbffbbfeffbfbfbbbdffbbg18/dg16/eg14/affaffffffff",
  "effeg20/afbedfbfffffffffbbffffbg20/dg27/9abffffffffbffffffbfbg15/bffffbbefff"]

/-- Packed bitset 34 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask34 : Nat := sunMask% [
  "fffbffffffbg40/bg10/beg17/dg16/aag12/bg58/bg17/bbffffffffbfbbfffffffbg161/bbbbbbg25/bf",
  "bbbffffffbbbbbbfffffffbffbg18/ag30/bbfffbfffffff9fffbg13/bg11/bffbbg126/bbffbbg36/bbbb",
  "bbg28/bfffffffbbbbbbffffffbfffbag83/bg18/bbfffbg138/dffcg26/dffeg15/bg11/bg11/bffffbfb",
  "bbfbffffbbffffag15/eg31/eg24/bbbbbfffffffbbbfbabfbffffffffbg36/bffffbg11/eg17/bg57/dg2",
  "6/dg17/dg20/eg10/bbfbg44/bffbg353/bg13/bbfffbbg116/bbg11/bg32/bbbg37/bbfffbffffffbbfff",
  "bg33/eg17/bbbfffffffffeg17/bbbffffffffbfbg11/bag161/bffffffffbbg17/bg16/bg15/bdffbg19/",
  "dg31/bg35/afffdg11/bfffffbg49/bbg17/bg20/bfffff"]

/-- Packed bitset 35 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask35 : Nat := sunMask% [
  "fffbfff9ffbg38/bfbg11/eg10/eg24/ag12/bg58/bffffffffbffffffbfbbffffffffbffbg124/bfbg42/",
  "bbbbbbfffffffbfbfbg24/bbbbbbfffffffbffbg13/bg48/9g17/dg11/bffbffffffffbffbfffffbbg41/e",
  "fffffbfffffffffeg13/bg12/bffffffffebeg54/bbbbbbg21/bfbffffbbffffffbbbbbbg60/bfbfbg12/b",
  "g11/bfffffbg162/dfecg18/bg10/ag10/eafffbg13/bfffffffffbefffbfbbfffffffbbffffag14/eeg10",
  "/effeg15/efefffffffffbfbfffffeffffffbbbfbffbfbbffbafbg12/bg21/dg31/eg17/ag17/eg39/dg13",
  "/eg33/eg17/eg10/bbfbg44/bbg333/dg10/bfffffddfffbg13/bg121/bbfffffffbg37/bbbg22/efffffe",
  "ffffffffbbg11/bg36/eeg29/eg11/eg16/bfbffffebfffbfbg157/bffffbfffffffffeffffffffbfeafff",
  "ffag17/bg14/bg23/dg43/eg39/bbg55/bffffffffbffffffbfbg21/bffff"]

/-- Packed bitset 36 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask36 : Nat := sunMask% [
  "fffbfff9ffbg38/bfbg10/bg18/dg17/bg89/bg23/bg120/bbg36/bbbbbbg36/bbbbbbfffffffffbbg18/b",
  "g30/bbfffbfffffff9fffbg12/dg12/bffbbg168/bbbbbbg28/bbffffffbbbbbbfffffffffbbg63/bbg17/",
  "bg17/bffffffbg115/99ffbg19/dffdg29/bg15/bg13/bg11/bffbfbbbfbfffffbffffbg72/bbbbbffffff",
  "fffbbbfbfbffbfffffbg36/bg34/bg57/dg26/dg17/dffdg28/bbfbg27/dg16/bffbg27/dg164/dg137/dd",
  "g16/dffffbg13/bg122/bbffffff9ffffbg32/bbbffffffffdg28/bffffbg63/bbbg27/bbbffffffffbg11",
  "/bbbg158/bfffbfffffffbfbg15/bfbg15/bfbg14/bg23/dg31/bffbg38/bg10/bg25/dg27/9bbg15/bfbg",
  "26/"]

/-- Packed bitset 37 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask37 : Nat := sunMask% [
  "fdfffff9ffbfffffbeg31/bbbg10/effeffffffffeg24/ag89/bffffffffbbfbg123/bfffbg42/bbbbbbg3",
  "6/bbbbbbg10/bg13/bfffbg31/bg12/deg15/ddg11/bffbg17/bbbffffbbfffbag12/dg16/efffffbg36/b",
  "ffffbffffbeg54/bbbbbbg28/bbffffffbbbbbbg10/bfbdffbffdg53/debg10/effffffbffffffffbg155/",
  "dfecg16/bfbg10/bg10/eefffbg12/bbbfffffffffaeffbbbbffbfffffbffffag14/eeg10/effeg17/eg17",
  "/efffffffbbfbffbfbbfffaebg12/bg21/dg28/eg20/affffffffbffffffdfeg39/eg13/eg17/eg15/eg17",
  "/efffffffffbbbfbg10/bg15/edg15/bbbfffffffff9fffbg13/dfdg303/dg16/ddfffbg13/bg121/bbfff",
  "ffffbg38/bbffffffffdg28/bffbfffffdg40/eeg40/eefffffbbfffffffffbbfffffbbfffbebg121/bg35",
  "/bffffbffffffffebg11/efffffag17/bffffffffbffffbbdfffbg18/dg16/eg17/bffffffffeg40/bg53/",
  "deg16/bg24/efff"]

/-- Packed bitset 38 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask38 : Nat := sunMask% [
  "fffffff9ff9fffbf9efffefeffffffffeeg10/bffffbfbg12/deffffffffeg16/bff9ffbfag38/dg16/bg1",
  "5/bfbffffffbffffffbfbfbffffffbbfbfffffffffbg113/bfffbg38/bffbbbbbbbfffffffbfbfbg24/bbb",
  "bbbfffffffbffbffdg10/9fbfbfdffeg11/eg10/bfffbffbfffffffff9g16/ddg11/bbbbffffefffbfffff",
  "fffbbbffffbbfffbafffffeg23/abffffbg22/bg13/bffffffffebag27/eg26/bbbbbbfffffffbfbfaffff",
  "fffffbbffffebbffffffbbbbbbg12/bdf9bbg40/dfbfbfbffffffffdfbfbffffffbde8ffdffbfag15/abaf",
  "fbg112/dg10/bfbfbfdfedffffffffdfedg16/bfbg10/9dffffffffde9fffdfd9fffffffffbb9g13/bbbff",
  "bfffffbbfbffaffeffeffffffffeg11/effeg17/eg10/bffffffefffffffbbfbbfbffbbfbafbffffdfffff",
  "ffbffffffffeffefffffffffddfffffffffbfdffffbg12/deg10/dffffffag15/afag27/eg11/eg49/eg25",
  "/bb9fbg10/9affedfeffffffffecg10/effffbbbfffffffffbfbfag13/dfcg11/dfffbfabbfbffbg17/dg1",
  "3/dfeddfffffffffefdg14/dffdfffffffffecffdffedg11/dg10/dg111/bfffbg12/dg27/dbg13/dffdff",
  "fffffbfffffddffdbg13/bfffbg11/bfffffbffbffaffeffeg20/bffffffffbg11/bffffffffeffffffffa",
  "ffffffffbffbffffffffaffffdf9bfffff9fbg20/dg12/dfffffbffffffffdfddfffffffbdfdffffffdfff",
  "ffffbbf9fffbfb9ffbfddg33/eedfffffffffbfdeg16/dfffffffffeedfffff9fffffffffbf9bffff9bffa",
  "ebg110/dg10/9fbfdbdffcg24/dbbfbffbfffffffff9dbffffff9ff9fffdf8g17/afffffddfbffffbbdfff",
  "bffffffffeffeg22/defffffbg19/defdfddg20/dfffffffbbbbffb9ffdfffffffffeg13/dg13/bbfbffff",
  "fffff9ffdfffffffbdf9fffbg23/bafdf"]

/-- Packed bitset 39 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask39 : Nat := sunMask% [
  "fffffff9ffbfffffbg32/bfbg22/eg24/ag71/bffffffffbffffffbfbfffffffffbg11/bg117/bg42/bbbb",
  "bbfffffffbfbfbg24/bbbbbbfffffffbffbg13/bg48/9g17/dg11/bbg10/bffffffffbg42/efffffbg36/b",
  "ffffffffebeg54/bbbbbbfffffffbfbfafffffffffbbfffffbbffffffbbbbbbg16/bbg42/bfbfbg12/bg17",
  "/bg144/bfffbg13/dfedg18/bg10/9g10/ebffffffbg10/bbg13/bg10/bbffffag29/eg17/eg10/bffffff",
  "efffffffbffbbfbffbffbffbg34/dg31/eg17/ag17/eg39/eg49/eg27/dg13/bg32/bbg13/bg13/dfcg24/",
  "bg278/dg16/ddfffbg13/bg121/9bfffffbfbg50/dg26/bbf9fffffffffbg36/eeg41/eg16/bfbbffffbff",
  "fbfbg157/bffffbg18/bffbfffffag17/affffffffbg73/efffddg34/b9g53/9g10/bffffffbg23/bafff"]

/-- Packed bitset 40 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask40 : Nat := sunMask% [
  "fffffffbff9fffffdg32/bfbg12/dg32/bfbg55/bg31/bfbfbffffffbbg129/bg42/bbbbbbg36/bbbbbbg2",
  "6/bg29/bg46/bbg19/bg42/bfffffbg46/bg55/bbbbbbg21/bbfffffbbffffffbbbbbbg16/bbg44/bfbg20",
  "/dfffffffffbg20/bg127/bg13/dffdg18/bg10/ddffffffffdf9fffdfd9g10/b9g154/dg10/bg38/bg149",
  "/bg32/bbg27/dg26/bg17/dg13/dffddg11/dg14/dffdg10/dg187/bg13/dffdg13/ddfffbg13/bg15/bff",
  "fffbfffffbg65/bg176/bg19/dg11/dfffffdfffffffffbf9bffff9fffbfbg157/bffffbg27/bg17/bffff",
  "ffffbg45/dg26/dffdfddg28/bfbbffbbg40/bbg11/dg10/bdfdfffbg23/bbfff"]

/-- Packed bitset 41 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask41 : Nat := sunMask% [
  "fffffffbffbffffffeg14/eeg15/bfbg13/eg33/ag80/bffffffffbffffffffbbfbg123/bfffbg42/bbbbb",
  "bfffffffbfbfbg24/bbbbbbfffffffbffbg17/bg31/bg42/bffbg17/bbbffffbffffbag29/abffffbg22/b",
  "g23/beg54/bbbbbbfffffffbfbfafffffffffbbfffffbbffffffbbbbbbg12/bdffbg56/dfbffffffffbdeb",
  "ffdffbg17/abg116/dg14/bg13/dfedg16/bfbg10/bfffffffffde9g16/bbbg154/dg10/bg38/ag15/efeg",
  "39/eg49/eg41/eg14/ecg47/dg11/dg231/bg45/bg13/dg16/ddfffbg13/bg122/bfffffbg41/bffffffff",
  "dg10/bdg16/bbg11/bg36/eeg40/eeg19/bffffbfffaebg126/bg29/bbffffbfffffffffbffffffffbffbf",
  "ffffbg17/affffffffbffffbbffffbg35/efffffbg19/defffddg28/bfbbffbbg53/dg10/bdf9fffbg23/b",
  "afff"]

/-- Packed bitset 42 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask42 : Nat := sunMask% [
  "fffffffbff9fffffdg32/bfbg39/bfffffffbg38/dg16/bg31/bfbfbffffffbbg125/bfffbg42/bbbbbbg3",
  "6/bbbbbbg26/bfbg27/bg47/bbbg24/bg35/bfffffbg22/bg23/bbg54/bbbbbbg21/bbg13/bbbbbbg15/bf",
  "bg44/bfbg20/dfbfffffbfbg15/bbbg115/dg14/bffffdffffffffdffdg18/bg20/dfdffffffbg10/bbg15",
  "4/ddfffffffffbg38/bg17/bg238/dg13/dffddg182/bfffbg41/bg30/ddfffbg13/bfffbg11/bfffffbff",
  "fffbg65/bg11/bg13/dffffffff9g41/bg19/bdg16/bfffffffff9g51/bg49/bbffffbbg115/dg14/dg31/",
  "bfbffbg18/9ffbfffffbg17/bffffffffbffffbg47/bg19/dffdfddg20/dfffffffbbfbffbbg64/bdf9g32",
  "/"]

/-- Packed bitset 43 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask43 : Nat := sunMask% [
  "f88f88f9ff99f8ef88f8ffd8ffffffff9ff8f8ffa8f8ffa8ff8f88f99f99f88ff8g14/8f88faffaafcefff",
  "facff8fcff88a8d988fdfffda9d9c9a9f9c8ffffffa8d9a8ffffffaaffaaa8d998bddd99a8dba9ffffffee",
  "ffeeafdb8aa8f9a8f8f988fffffffdfb99g114/99f99988d98aecfdccffffffc89988f8f9a988a9c888898",
  "8999999g13/ccdffbf99998889a888a988cccffcfcf9888f8888ffffffcfc888affac8ffffff9f9898fff8",
  "a88f88888f8989bf99998f8fa8ffffffffcccc8f8d88g12/cfccfcfffccg109/c9a88899fd9b89e88fa9f8",
  "f8ffffffc9f988f9f8a8cdecce89a98899b99dg12/ddfdddfffffffdecff89a89889e8f8fdf8f88c8f889f",
  "f9999df999g19/cfcecffffffcffdcc9d99998cfaafffffffcccccc9f898c8c8faf8da8888cc8f8ffffffc",
  "9f8f8fdfdfdcdfcfdadf8f8ffffff89f8fcfdfcff89f8f889fff8b9f9f98ffaf8ffffffddfdfd8ff9f889f",
  "8f8c9f8f8f9fdf9fdf8f8cfcfce99ff9b99df9ba8ffcaffffff88bf8ffeffeeg12/9d9ffbf88faaffffffc",
  "ceffeafafae88cfaeaaaffa88fffaffff8a98c9c8bbfbff88c8c8a8f8caffffff8898c8f8f8e88c8ac8fff",
  "fff99f9d9cccfecg12/8f89c88888e888a8cf88c8f8fcf8c88889f8ddfdfdc8d8b8aafafaffffff889998f",
  "8f8f888889888c998999999888fbcffffffdceddc8ff9d8f888b8aaaabf88c8f8fcf8988f89f89ff9998fc",
  "888fff9d9ffffffaf9888fff8a8ff8888afabaa9f999f8f8aafffffffcfcccc8f89898f88a88fa88fafc8f",
  "ffff888f88988f9f999fffffff8f9c8fffffff8d98ff8f9aff8f988ff8988f99d9ff99bb9fffffffcedccf",
  "f8988fae9a8fbffbbf8ebf9fcf9ff9ff9d9fffffffffdddfff9d9ffffff9ff999fff9b9fff9999ff9df9ff",
  "999dffffdffffffdfffdd9ffd999ff9f99ff9999ff9f9fff99fccceccfdffddccceccedffccffffffccdec",
  "ffeffedcccfcccccfccffffffccceecffffffccceccffdfddcccfefcceecccccefcfefeec9b999999f99ff",
  "dddfdbffdfdffffff999999f9f9b9bdb999dddddd999999dd9bb9ffffffddfddd9f99999999b9ffffffdfd",
  "dfdfdf999ffccfcdffdfdcfccfceffcfcffffffcfdcfcfffcfccfccfccfedfcdfddfdcfcefcffffffffccf",
  "fcfedfccfccfccffcfdcfccfcfffdfcaebaeaffffff8dd8caacf9d8ffffffac98c8fcf8ec8c98f88c99c89",
  "fb9d98c9aeaffffffccdecc8ff9c8ff98e89ebcc88cd9f8ffffffcccccc99f9d98ac8f8b9f9d9ffffff889",
  "8c8f8f8e8aafffa9889c89b99f9988ae8ffffffcccccfff99d9aabeeaf9b9dffffffffcf8c88ff8a8bbf9b",
  "f9df9b9acfce8ffffff88f8a8f8f8a8fdf9b9f8f9a8b9f9bb88faafffffffccfcec8fffe8fffffff8f8bad",
  "9f9fffcffa8f99999f9f999f9d9bffffddffffffff99bfff9f9b9f99999f9f9f9f9999ffddg10/dfdddfff",
  "dddfdddfdfbfbbbf9ddf9fdf999cff8889fff99ffffffaff8c8ffffff8ff889fff9a9ffccccffffffbf999",
  "98f8facffffffcfccccffffff8f88af8faa88afeafafff9888a98c8ffffffc8d8cea9f8c8ffffff88b8d8f",
  "8f8ec8898f8aabfea999ddb88dae8ffffffdcdcfd8f9bd88898e898b8ecfffffffcf8c8"]

/-- Packed bitset 44 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask44 : Nat := sunMask% [
  "f88f88f9ff99f8ef88f8ffd8ffffffff9ff8f8ffa8f8ffa8ff8f88f99f99f88ff8g14/8f88faffaafcefff",
  "facff8fcff88a8d988fdfffda9d9c9a9f9c8ffffffa8d9a8ffffffaaffaaa8d998b9dd99a8dba9ffffffee",
  "ffeeafdb8aa8f9a8f8f988fffffffdfb99g114/99f99988d98aecfdccffffff889988f8f9a988a9c888898",
  "8999999g13/ccdffbf99998889a888a988cccffcfcf9888f8888ffffff8fc888affac8ffffff9f9898fff8",
  "a88f88888f8989bf99998f8fa8ffffffffcccc8f8d88g12/cfccfcfffccg109/89a88899fd9b89e88fa9f8",
  "f8ffffff89f988f9f8a8cdecce89a98899b99dg12/ddfdddfffffffdecff89a89889e8f8fdf8f88c8f889f",
  "f9999df999g19/cfcecffffffcffdcc9d99998cfaafffffffcccccc9f898c8c8faf8da8888cc8f8ffffff8",
  "9f8f8fdfdfdcdfcfda9f8f8ffffff89f8fcfdfcff89f8f889fff8b9f9f98ffaf8ffffffddfdfd8ff9f889f",
  "8f889f8f8f9fdf9fdf8f8cfcfce99ff9b99df9ba8ffcaffffff88bf8ffeffeeg12/999ffbf88faaffffffc",
  "ceffeafafae88cfaeaaaffa88fffaffff8a9889c8bbfbff88c8c8a8f8caffffff8898c8f8f8e8888ac8fff",
  "fff99f9d9cccfecg12/8f89c88888e888a8cf88c8f8fcf8c88889f8ddfdfd88d8b8aafafaffffff889998f",
  "8f8f8888898888998999999888fbcffffffdceddc8ff9d8f888b8aaaabf88c8f8fcf8988f89f89ff9998fc",
  "888fff9d9ffffffaf9888fff8a8ff8888afabaa9f999f8f8aafffffffcfcccc8f89898f88a88fa88fafc8f",
  "ffff888f88988f9f999fffffff8f9c8fffffff8998ff8f9aff8f988ff8988f99d9ff99bb9fffffffcedccf",
  "f8988fae9a8fbffbbf8ebf9fcf9ff9ff9d9fffffffffdddfff9d9ffffff9ff999fff9b9fff9999ff9df9ff",
  "999dffffdffffffdfffdd9ffd999ff9f99ff9999ff9f9fff99fccceccfdffddccceccedffccffffffccdec",
  "ffeffedcccfcccccfccffffffccceecffffffccceccffdfddcccfefcceecccccefcfefeec9b999999f99ff",
  "dddfdbffdfdffffff999999f9f9b9b9b999dddddd999999999bb9ffffffddfddd9f99999999b9ffffffdfd",
  "dfdfdf999ffccfcdffdfdcfccfceffcfcffffffcfdcfcfffcfccfccfccfedfcdfddfdcfcefcffffffffccf",
  "fcfedfccfccfccffcfdcfccfcfffdfcaebaeaffffff8dd8caacf9d8ffffffac98c8fcf8ec8c98f88c99c89",
  "fb9d98c9aeaffffffccdecc8ff9c8ff98e89ebcc88cd9f8ffffffcccccc99f9d98ac8f8b9f9d9ffffff889",
  "8c8f8f8e8aafffa9889c89b99f9988ae8ffffffcccccfff99d9aabeeaf9b9dffffffffcf8c88ff8a8bbf9b",
  "f99f9b9a8fce8ffffff88f8a8f8f8a8f9f9b9f8f9a8b9f9bb88faafffffffccfcec8fffe8fffffff8f8ba9",
  "9f9fffcffa8f99999f9f999f9d9bffffddffffffff99bfff9f9b9f99999f9f9f9f9999ffddg10/dfdddfff",
  "dddfdddfdfbfbbbf9ddf9fdf9998ff8889fff99ffffffaff8c8ffffff8ff889fff9a9ffccccffffffbf999",
  "98f8facffffffcfccccffffff8f88af8faa88afeafafff9888a98c8ffffff88d8cea9f8c8ffffff88b8d8f",
  "8f8ec8898f8aabfea999ddb889ae8ffffffdcdcfd8f9bd88898e898b8ecfffffffcf8c8"]

/-- Packed bitset 45 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask45 : Nat := sunMask% [
  "g16/dg35/eeg26/cfceffffeeffefffffeffeffffeefffffffdfffffdfddg14/dfdfeg13/dfdfffdfdfffe",
  "g22/eefffefefffeg129/dg21/dfdeeg13/cfdeefdfdg27/effeefeffeffffffffcfdg14/dfffdg13/dg17",
  "/cfffefffdfffffeffeg14/cfceg22/eg116/dfdfffffddg13/effffeg18/ddg37/efeffeefefdfcg50/ef",
  "ffeg27/effeffffffefefeeefeefeg121/dg26/eg19/dfdg21/efffeffeffeffeg28/ddffdg14/dffeeg25",
  "/eeffeg12/eg11/efeeeffffffffefceeg12/dffdg14/effffeg12/cffdfedfddffffeg23/eefeffffffff",
  "eefffffefeg12/dffddg61/dfddg57/dfdeg17/eefdddg22/effffeeg16/cfdg117/dffffddg16/cdfeg14",
  "/cg12/eeeg26/eeeeffffeefffefeg11/dfffffdg14/dffdg14/ddfdffddddg20/dfdddg20/dg34/effffe",
  "g26/effeg12/effffeefeffeeg10/eg36/effceg13/ddfdffdffffffefeg14/cffdcffffffffefeeg20/df",
  "dg21/dfcg15/cfdfeg31/efefeg13/cfcg11/dfffdfdg17/dg15/dfdfefffffffefeg14/dg12/efffeffff",
  "fffefffeg31/dg17/dfdfffdddg23/dg21/dfdg32/cffceg22/dffffeg27/efeeefefeefffffdg35/cfeg1",
  "3/effeefffdg22/dffffffeeefffeeefffffffcffee"]

/-- Packed bitset 46 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask46 : Nat := sunMask% [
  "g16/dg35/eeg38/efffffeffefffffeg15/ddg34/dg43/eg244/dg35/efffffffffeg162/dfffffddg18/e",
  "g57/efeg64/eg39/efeeffeffeg121/dg83/eg81/eg27/eeg10/cfeg35/eg17/effdfffffeg23/eg36/ddg",
  "147/dg48/dg117/dfffffdg264/eg23/eg54/eeg56/effeg174/efffffffffeg39/efffeg56/dg46/dg37/",
  "cg28/eg30/eefffeffffffdg35/cg53/efffffeg14/"]

/-- Packed bitset 47 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask47 : Nat := sunMask% [
  "g16/dg35/eeg28/eeffffefffffffffeffefffffefffffffdfffffdffdg14/dfdg21/dfdg27/efffffefff",
  "eg240/dfffdg13/dg21/efffdfffffeg17/dfeeg148/dg13/effffeg19/dg37/efefffffffdfcg54/eg37/",
  "efefeeffeefeg121/dg77/eg34/dg49/effeg24/efeeeg10/cfeg12/dg17/effffeg17/edfdfffffeg23/e",
  "g11/eg90/dg57/dfdeg17/eefdddg27/eeg16/cfdg117/dffffddg16/ddg322/effeeg28/eg18/eg10/eg2",
  "1/dfdg21/dfcg15/dfdfeg31/efeg15/cfcg55/efffffffffeg27/efffefffffffeg35/dg17/dfdfffffdg",
  "23/dg21/dfdg32/cg26/dffffeg27/efeeefefeefffffdg35/dg18/eg41/eg13/"]

/-- Packed bitset 48 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask48 : Nat := sunMask% [
  "g52/eeg28/eefffffeffffffffeffefffffeg336/dfffdg13/dg25/dfffffeg17/efeeg148/dg18/eg18/d",
  "g44/efffffcg98/efeeg123/dg46/dg27/eg37/dfffdg48/eg24/effeeg10/cfeg12/dg22/eg17/edfdfff",
  "ffeg23/effeg17/eg12/dffddg147/dg172/dg76/eefeffffeeg178/effeg17/eefefffeg10/eg60/dg27/",
  "eg11/eg98/efeg15/efeg15/dfdg17/dg17/dg11/eg27/eg11/efffeg142/eg27/eg30/eefefeefffffdg3",
  "5/dfeg17/eg33/efefffefeg12/"]

/-- Packed bitset 49 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask49 : Nat := sunMask% [
  "g52/eeg28/eefffffeg16/effffffffdfffffdg17/dfdg15/dfdfffdfdfffeg22/eefffffefffeg151/dfd",
  "g18/eefdfdg27/efffefeffeffffffffcfdg14/dfffdg13/dg21/efffdfffffeg19/eg149/dg18/eg69/cg",
  "85/eg14/eeg123/dg74/effeg34/dg18/dffeeg25/eeffeg24/efeeeg10/dg14/dg22/eg17/edfddffffeg",
  "23/eefeg15/efeg12/dfffdg122/dfdeg17/eefdddg27/eeg136/dffffddg76/eeeeffffeefffefeg32/df",
  "fdg15/dfdffddddg45/dg145/deg14/dfdffdffffffefeg18/eg10/eg21/dg41/dfdg33/efeg15/cfcg15/",
  "dg19/dg15/dfdfffffffffefeg27/efffefffffffefffeg51/dfffffdg107/dffffeg27/efeeefefeeffff",
  "fdg35/dg18/eg41/effffffffcffff"]

/-- Packed bitset 50 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask50 : Nat := sunMask% [
  "fddf9bf9ff9bf9ff9bg17/bfdg15/bff9f9bfdbffbg16/9bffffbbg11/bffff9bfffb9fffffffbdffdg14/",
  "9f9bg19/bdfd9fbdg19/b9fbffbbffbfbg11/bbg115/bffbbbg19/bfbbg13/bbbbbbfbfbbbg20/bbbbbfbf",
  "bbbbbbbbfffffffffbbbffffbbg10/9bg12/9fff9bg12/bfffbbbfdf9b9ffffbffffffffdfffdfdfdg15/d",
  "g118/bbbbbbbffbbbbffbg14/bfbbbg12/bbbbbbg36/bbbbbbfffffffffbfbbd9f9bbfffdbg25/dfdg11/d",
  "ffffffffbdfbfffffffffdddffffdddg13/bdd9fbg120/99ff9f99ff9g13/dfffdg20/ddg16/dg22/99fff",
  "fffff9f99dbffbbfbff99ffdbg13/9fbdbfdfdg38/dfdddfffffffbbbbfffffffffdf9dbff9ffbdfffffdf",
  "ffbbg12/dffddg13/bffdfb9f9f9bdg11/dffdfffffffbg12/bfdfffffffffdfdffffffddg22/ddffffdg1",
  "4/dffddfdg17/dfdddg15/ddfffffddff99bfbg25/9f9bffdfdg11/bbbf99d9ffdg18/df9ffffbfffbffbb",
  "f9fbfbg114/dddfdffdffdfddffdg13/ddffdg26/dg10/dddg21/dddfffffffff9b9f9f9bf99g19/9df99b",
  "g13/dfdff99999bddfbfbffffffdffdffdf9b9bbfbfbbffffffdfddfffdf9g113/bfbffffff9dffdbg12/b",
  "df9dbg12/bdb9ff9fb9dbfdbbffffffffdddffffff9dbffbbffbffffb9ff9fbg12/99f9dbbbfffbg13/9ff",
  "fffdg10/b9b9fb9b9dfb9fbffbffffffddddffff99dbffbg16/df9db9fffbbbbfdbf9dfffbg12/9bfdbfff",
  "fdfffffffff9fdbbbbffbfddg10/ddfdffdg15/bbg13/bfbfbfffffff9g17/9g17/9f9fbf9b9dffdg11/df",
  "dfffffdfffffffffbfbfbfbfdfbfdf9dfffffbb9fffbbg18/bffffbg23/bbfbfffffffffdfdfffffffffbf",
  "ffbfbfbfbbbffffbffffbbfbffdffffffffbg19/ddffdg17/99fdffdg11/dfdfffffbffffbbfffbbg10/df",
  "9df"]

/-- Packed bitset 51 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask51 : Nat := sunMask% [
  "ffdfdg11/dg65/dg29/dffffffffdffdg14/dfdg21/dg284/dg13/dg25/dfdg487/ddffffddg42/dg51/df",
  "dfffffffffdg92/dffffdg51/dfdfdg51/dffffffddg43/dfffdg19/dffdg28/dg28/dfdg21/ddg161/dfd",
  "ffdffdfddffdg13/ddg76/dfffdg25/dg47/dfffdg20/dg124/ddffdg16/dg15/dfdffdg26/ddg31/ddfdd",
  "g20/dg17/dfdffdg48/dfdg159/dfdfffdg25/dg21/dfdffffffffdg105/dg28/dg22/dfdg44/dffff"]

/-- Packed bitset 52 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask52 : Nat := sunMask% [
  "fddffff9ff9ff9ff9g44/dbg19/9fffffbg17/9ffffbffffffffbdg17/dg28/bdg19/bffbffbg17/bg119/",
  "bbbg36/bbbbbbg27/bbbbfbfbbbbbbbbfffffffffbbg17/9bg16/dg13/bfffbbffffff9ffffbg12/dfffdg",
  "136/bbbfffffffbffbg31/bbbbbbg36/bbbbbbfffffffffbfbg60/bffbg32/bffbg122/99ff9f99ff9g13/",
  "dfffdg61/9bg10/bbfbffbbffffbffffbg72/bbbbg16/9ffbdg23/dffddg16/dffffffffdg22/bg12/bg11",
  "/dfdffffffddg22/ddg25/dg17/dffdg17/dfffffffff99bfbg25/dfdg17/bbbfffffffdg20/dffffbg138",
  "/dfdfffdg13/dfffdg61/dg11/dfffdg25/dfffdg25/ddg16/dfff9bg12/dg122/bfbffffff9dffdbg32/b",
  "bfffffffffdbbg17/9dbffbbffbffffb9ff9g39/dg16/b9bbfbffffff9ffffbg15/bdbg21/bdbg109/bfbf",
  "bfffffffbg35/9f9fbfffffffdg19/dfffffffffbfbg11/9dfffffffbfffbg49/bfbg27/bfbfbbbg15/dg2",
  "8/ddg26/dg19/bg24/df"]

/-- Packed bitset 53 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask53 : Nat := sunMask% [
  "fffffff9ffdbf9ffdbg17/bg17/bffffffffbg19/dbfffffbg31/dg17/df9g21/dfdffbg20/bg167/bbg14",
  "/bfbbbfffbfbg45/bfffffffbg10/dg13/dfff9g17/bfffffffbffffbg14/dfdg135/bbbbfbffbbffffbg1",
  "6/bfbg69/bfbffbfbfffffdg28/dg11/dg29/dg15/df9g123/9ff9fd9ff9g17/dg61/d9g10/bffbfffffff",
  "fddffdbg13/dffdffffdg65/dffffbffbffffffdfffbg34/dffdf9ffbg58/dg23/dffffdg14/dg25/ddg17",
  "/dg10/bbfbg25/dffbg16/bbbfdg24/dffffffbg135/dffffddg94/bbbfbffbfd9g19/9ff99g14/dfdffdd",
  "b9fbfffbfbg14/bb9bg12/dffdg149/ddg14/dfdffdg26/ddg32/9fddbfbfffbg31/9fdfbffffffbg44/9f",
  "bbffffbfbfffffdfffbg12/bffdfffffdfffffffff9fdfbbg54/bfbfbfffffffbg35/bf9fbffb9g23/dg17",
  "/dfbfffbg12/bbg18/bffffbg23/bbfbg33/bffffbfffffbg33/ddg51/bg21/"]

/-- Packed bitset 54 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask54 : Nat := sunMask% [
  "fddfdff9ff9ff9ff9g45/bg19/9fffffbg50/dfdg26/bg20/bfffffbg138/bbg36/bbbbbbg36/bbbbbbfff",
  "ffffffbbg17/dg13/dfffdg13/bfffbfffffffbg21/dg146/bffbg31/bbbbbbg36/bbbbbbfffffffffbfbf",
  "ddfdfffffdg40/dg11/bg17/dg17/9g123/9ff9ff9ff9g13/dfffdg61/d9ffffffffbffffffffbfffffbff",
  "fbg72/bbbbg11/bfbffdg27/dffddg73/dfdfffffffdg22/ddg46/ddg16/dfffffffffddg28/dg19/bbbg3",
  "3/bffffffbbg130/dfffffdg13/dfffdg73/dffffffbff9g19/ddffdg47/9bg12/dg131/ddffdbg13/dfdd",
  "g14/db9g10/bbg17/9dbffbbffffffffdffffbg19/bfffbg30/b9bbfbg27/bdbffbg18/bfbg121/dg35/dg",
  "68/bbg48/bfbg27/bfbfbbfffffbffffbfffffdffffffffbg19/ddg56/bg13/bff"]

/-- Packed bitset 55 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask55 : Nat := sunMask% [
  "feefeefdfffdfdfff9fdfffdg11/8g16/eafffffffeeg19/c8fffffefffffffbfffbg13/dfffdfdf9f9fdf",
  "dffffffffbdf9f9g13/9f9f9fdfdfdg21/bfbfbfffffffffdg127/9fbfffdffbbfcfdeffffffffdf9ag14/",
  "dfdeefdf9fbg25/efffafeffeffdg10/bfaafaffffffdffddfeffedcffffffdfffbdg15/9bfbf99f9bfaff",
  "affffffffccfcffeddcg12/cfccfcg117/beafbfffbfffb9ffffffcfffffffffbf8g13/bfba8fbfbg19/dg",
  "20/effdffffffffbfbbfffbfbg43/db9f9feg11/cecfcffeddcg10/ddfdecf9fffffffbfffbfffffddffdf",
  "dfffdfdffffffdffffdg13/bfff9fbfdfdfffffbffffffdffdfffffdfbbfffffdffffffbfff9ffffffefff",
  "eefdfffbg42/9dfffbfffffag11/effffaffffffeeffffe99fffaffffffbffbfbffffffdffddfecfccefff",
  "ffffdffecg19/dfff9ffefeeg14/abfaffffffefeecg25/dffdfdeffefeffffffdffdfcg17/edfddffffef",
  "ffffffffdffdfdfffffffffefeg20/bbfbffffffdff99g17/b9g15/bbfdfffffffbbg11/dfdfffdfffffff",
  "fdfffdffff9fffffffffebfaag13/effeefffffffdf9bg16/baafdfdfffffbfffffffffcedffffeffafeeb",
  "fafffffffdebfbg116/eefefdfffffdffffeffffcg25/dfffcg18/dfcffcfffffdffffffceeefecdcefcff",
  "ffffbbbbbbf9fbg20/9ff9bdg13/dfdfdd999f9fffbfbfffffffdfdfdfffdfdbbbfffffffffdfddfdg115/",
  "effeeg12/edfddcg30/dg17/cdfefcfffdccffffffdffeddfffffcffffffeeeeeefdfffdfffff9fdfdddff",
  "fffffffbebg13/9ffefffffffbfbfffffffffdcccffffb9d9aabeg20/affbeafbfbffddf9f9fffceffffff",
  "fbdf9ecg13/9f9f9bbfbfbg12/ccfcfcffffe8fffffffefefeg13/bfbfbfffbfbfff9bffffddg10/bg15/b",
  "f9f9fbb9g19/dfffddg16/df9ffffffefffeefffff9fffffffffcefffffffbfffe9g18/bff9f9bfafeeg18",
  "/bfaeffcfefefafeafaffffffbaffeag15/eccffffffbdf9f8g16/eefbfffbbffbeafffffffdfdfdffffff",
  "fabefafffeecg12/"]

/-- Packed bitset 56 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask56 : Nat := sunMask% [
  "fffffffdfffffdg21/eg16/eeg28/eefffffeg241/dg23/dfdg17/deffdg35/effeg25/dfffdg13/dg25/d",
  "fffffeffeg14/effeg148/dg18/eg62/eg129/dffdg14/dg131/dg27/effffffeeffffedg27/dg17/eeg29",
  "/eg24/effeeg25/dg22/eg17/edfdfffffeg26/eg30/dffddg82/dg60/eeg26/effeffeg136/dg82/eefef",
  "fffceg278/dg27/eg110/efeg33/dfdg17/dg17/dg31/efffffffefffeg154/eg27/eg23/eeffffffefefe",
  "eg41/dfeg17/eg33/efefffefeg12/"]

/-- Packed bitset 57 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask57 : Nat := sunMask% [
  "fffffffdfffdfdfffdg17/dg46/ddg35/dfdfffdg13/dfdg21/dfdfdg187/dfdg21/dfdg62/dfffdg13/dg",
  "25/dg25/dg13/dffffdg130/dg18/dg65/dg276/dg41/dg23/dfffdg14/dfffdg84/dffffdg36/dfddg62/",
  "dfffdg18/dg18/dg26/dg17/dg39/dg23/dg167/dfffffdg364/dg26/dddg17/dg126/ddfffdg15/dfdg47",
  "/dg81/dg23/ddg16/dfdg17/dg23/dg21/dfdg81/dg74/"]

/-- Packed bitset 58 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask58 : Nat := sunMask% [
  "fffffff9ff99f9ff99fdfffdffffffffbff9f9fff9ffffffffbffbfffffffbbg19/99fffffbg29/dffdffd",
  "g14/ddfdg12/bbfbfffdddfdg20/dbfffffffdg133/bffbffbffbbg21/bfbffffffbbbbbbfbfbbbg30/bbb",
  "bbbg12/bffbg30/bffffbffffffffbfffbfffffffbg157/bbfbfbffbbfbffbg14/bfbbbfbfbfbffffffbbb",
  "bbbbbfbbg31/bbbbbbg14/bfbffffddg26/dfdg33/dfffffffddfffbfffffbbbffdf9fffffffffbfbfbfdf",
  "ffdddfffdfdg10/9bfffdfdg11/bfffbf9fbfdfffbfbffffffddfffdfffbf9fffffffbfbfbf9fff9g13/9f",
  "f9bd9ff9bfdffdfffffffdfffdg19/9dfffbfbfffbg18/bfffffbffffbd9fffbffffffbbfbfbfbffffd9df",
  "f9fdffdffffffffb9fddg19/9ffd9g20/b9ddffffffbbbbff99f9fbfffffffbfbfbffffffd9dfbdg12/9b9",
  "999fdfbg14/999999g12/ddfffdfffffffffbf9ffffffbbfbfbffffffbfbbfbffff99dfff9g17/99fff9f9",
  "ffffffbfbbbf9fdf9g37/bff9g10/bfbbg26/dbbffdfbg11/bbffd9fbfffbbg16/dfb9fffbf9ffffbbfdfb",
  "f9ffffffbffbg26/bffbg20/bffbg25/bbffbffbffbfffffbfbg13/dffddfdffdffffffdffffffdfdfdfff",
  "fffdg30/dfdffdffffffffdg21/bbbbbff9fd9g12/dffffff9b9999fffbfbg12/999999fffbfbffffffdff",
  "dffff9b9dg12/dffdfdg146/ddddfffdg32/dddffdfffdddg12/dffffdg19/bfffbfdffdfffffffffbbfbf",
  "9f9f9ffffffbbbffbfb9ff9bbg10/ddddffff99f9bfbg21/bfffbbfbffbfddffb9fdg10/bbf9bdf9f9f9ff",
  "fffffbfbbbbff9bg13/ddfdfffffffbfffffffffbbbg13/bfbfbf9fdfbf9ffbfffffdffffffffbbbg15/bf",
  "bfbfbb99g14/dfffdfffdddfffffffbfbbbfffdfdg10/bfffffb9g10/dfffffffbfff99fff9f9g12/bff99",
  "9bfbfffffffffdffdfdffffffff9fffbfbbbbbffbfbfffffffbbbfffffffffdffdffdffdg10/ddg20/bffd",
  "g14/dfdg10/bffffbbbg14/"]

/-- Packed bitset 59 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask59 : Nat := sunMask% [
  "fffffff9ff99f9ff99fdfffdg11/9fffffdg20/bg19/99fffffbg29/dfffffdg15/dfdg19/dfdfdg21/bg1",
  "91/bfbg82/bg25/bg162/bffbbffffbg16/bfbg82/dg28/dg33/dfffffffddg16/9g123/9ff9fd9ff9g13/",
  "dg23/9dg40/d9g22/ddfffdfdffdg12/dg19/dfff9g21/bg38/dfffbdg12/9ff9b9g18/df99g14/dffffdf",
  "ffffffffbfbg30/dfff9g17/b9fffdfdg12/9g41/bff9g41/bbg20/dg31/bfffffffffdfbfbg121/dfffff",
  "dg27/dg30/dfdffdg37/bfd9g19/9ff9bdg18/d999f9fffbfbffffffdffdg20/dffdfdg147/dg38/ddfffd",
  "fffdddg17/dg19/bfffbfdffdg10/bfbfffdfdg13/b9ff9bg11/ddddffffb9f9ffbg28/bffbfddfff9g12/",
  "bff9bdfffdfdg12/bffbg14/ddfdg45/bffffffffdg32/bb9g19/dfffddg16/dfdg16/b9g18/bfffb9g18/",
  "bffff9bfbg33/bffffbg28/dg10/dg21/bg17/dfdg10/bg21/"]

/-- Packed bitset 60 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask60 : Nat := sunMask% [
  "fffffff9ff9ff9ff9g20/dg44/9g58/dg21/dg25/bg144/bg37/bbbbbbfbfbbbg30/bbbbbbg46/bg13/bff",
  "fbfffffffbg168/bg17/bfbbbg12/bbbbbbg36/bbbbbbg49/dfdg33/dfffffffddg16/9g123/9ff9ff9ff9",
  "g13/dfffdg20/dg40/d9g17/bffffd9dffbffffdffffffffb9fdg20/9ffdbg30/bbbbg27/bffbg13/9b9db",
  "bfdg16/d99ffbg12/ddg23/bfffbg16/9bdfff9g17/9bfffdffffffffbfbfbfdfdf9g81/dffffdg18/dg81",
  "/bg52/bbfffffbg10/bg16/dfffffdg13/dfdfdg37/dfdg40/bffdg19/9b9fdbg18/d99fdbg36/dg240/bf",
  "ffbffffdg14/dg10/bbbffbff9ffbg12/dddffffffffbbfbg142/dffffffffdg35/dg14/dffffffffdg35/",
  "bbg18/bffffbfffdg20/bfbg27/bfbbbbfffbfbg28/dg10/ddg20/bg17/dg12/bffffbbg15/"]

/-- Packed bitset 61 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask61 : Nat := sunMask% [
  "fffffff9ff9ff9ff9g65/bg57/ddg21/ddg24/bg141/bg31/bfbffffffbbbbbbfbfbbbg30/bbbbbbg60/bg",
  "11/bg186/bfbfbfffbfbffffffbbbbbbg36/bbbbbbg51/dg33/dfffffffddfffbg12/9g15/dffffdg17/db",
  "g17/bfffbf9fffffffbg27/bfbfbf9g17/9ff9ff9ff9g44/bg22/bg11/d9g131/bffbg13/bbbfbbg19/bbg",
  "40/bfffbg16/bbdfffbg31/bfbbbfdfffbg81/dg108/bg23/bg25/bbffbffbffbfffffbfbg16/dfffffdg5",
  "7/dg40/9ffdg19/bbfffbg60/dg240/bffffffffdg12/bg12/bbbffbff9ffbg14/dffffffffbbfbg31/bg1",
  "9/bff9bffffbg11/bbbg21/dg17/bbbg25/dffffffffdg35/dg14/dffffffffdg35/bbg10/dfffffffbfff",
  "9bfff9fbg16/9g31/bfbfbbfffbfbg28/dg11/dg20/bg17/dg12/bffffbbg15/"]

/-- Packed bitset 62 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask62 : Nat := sunMask% [
  "95911f999f9f999f1fd7dd5fffffff93d11ff3d1ffffffffb1b17fffffff91b35fffffffd5d55f99f11ff3",
  "fb3fbbbfffdff31fbfdd9g13/b9b5fffffdg10/ddfff9dfffbbbfffbfb1ffffffffb9b1g11/7ffbff1ffbf",
  "99ffbbb3fff9f1ffbfd1ff99ff5bd9ff5bb9ff5bdfff5ffffffffbff5ff9fffbffffffb9ff7bffffff9bff",
  "dbffffffddff5f99ff5bf9ff5bbbff7fddffdfbfff5ff7ff7fbbff3bfff7ffffff7g14/bfbfbb3b3fbb3b3",
  "3bffffffb3bb7bfffffff7f77fb3f3bbb7bb3bbbbbbbf3ff7bf7f33ff3d13bfbdfbbbbd53bdfdfffffffff",
  "9bf9bbf3d1fbb3f33bb3f13bffffff93f17bffffffd7d57fd7f57g14/3f13bffffff9f9f1b9f9f1bbfbf3b",
  "dfdfffffffff9f9f1bffdffbbfbf3bbfbffbffffff9fbf5bffffffdfdf5fffff1bbf9f1bbfbffbdfff1bbf",
  "df1fb3b33bffffffbbb73bf7ff7ffffffff3f33bfbf3ffffffffb3bb3bffffffb3b3fbfffffff7f77fffff",
  "ffb3bb3bbbbbbbffffffbffbbfb5951f9d9f9fddf55fdfddg15/5d1ffb7b33fb5b13fffffff95b15ffffff",
  "ff5df5f9df19fb5991fbfb3ffd7f15fb7ff1ff9d9bbf9df9bd9dd9bdfdddfffffffbbfffbfdfdffbbfbbbb",
  "9f9bbffffff9ff9dbffffffdddddf99f99bb9df9bfbfbbbffffffbfd99ff7f7ff999f9fb99d9fd7dddffff",
  "fff9391dff1d1fff3b3ffbfbfbffffffff1f1dfffffffd5d5ff93f1dfbf9b9fbfb3bfd1f99fbfdb9f91911",
  "bbbbfff99ddbbf7dd5ffffffff3b33fffffffb3b33bg12/d5f55g13/9ff99bf5991bbbb33bd1f11bb7d11f",
  "99959bffffff99b51fffdd7fffffff9b951bfff7ffbfb73fbdbd3fffffffddff5fffffffddd55f9df59bff",
  "fffffbbfffd9fdfbbfd53f91911b999f5b9f951fd7dd5fffffff93f11bf1d1fbb3bb3bb1b13bffffff91f1",
  "fbg12/99f99bffffffbbb33bf1f15bb7f15f9b911bf9ff1b99951bffff7fffffffbbd11bf9d1fbbbb33fb9",
  "b1bbffffff99b55bfffffffff77fddfddfb9999bbbb73bd9f11bffffff9ff11f999f1bf99d5bg12/9f911f",
  "f1dffbf3f33bf9b9fbffffff91b15bffffffd5d75f91f11bb1991bbbb3bbd1f11bb7d11fffffffdf9f5bdf",
  "ffdbffdf5fffffffdf9f5bffdffbffbf7bffbf7fffffffdfff5fffffffdfdf5fffffffff9f5bffbf7fdfff",
  "5bffff7f999fff999f5f9d9f5bd7dfdfffffff979fdbf1dffbb3bf7bbfff7fffffffddffdg13/99ffdbfff",
  "fffbbbf7fd1ff5bffffff9395fb9b9ffb9b9dfbd7ddffffffff9b95fff3d5fbb3b7fbb7b7fbffffff9bb5f",
  "bffffffd7d7ff93f5fbb39dfbbfb7fbd7f5ffb7d5ffb3f33b9fdf1b99959bf7ff7fffffff93911bf1d1fbf",
  "3b33fb1b13bffffff91b15bffffffd5d5fff1f11bb1991bbfb33bd3f11bb7df1g13/d9953bg12/93911ff1",
  "f1ffb3b33bb1b13bffffffd7f55fffffffddd55f91f19bb19b7bbbb37bdff11bb7d11f919f1b999f1fddd5",
  "5fd7dd5fffffff93911bf1f1fbf3b33bb1b13bg18/d5d55f9bf11fb1999bbfb3bbf3f33ff7d55f91f15bff",
  "ffff99b55fd7fd5g14/1f1ffb3f77bb1b5fbffffff99b9dbffffffd5f5ff91f95bffff7fbbb37bf1f15fff",
  "f15f91919b999f3bddd55fdfdd5fffffff939f1bf1d1fbf7f77fbfb13bffffff91b15bffffffd5d55f91f1",
  "5bffffffbbbbbbd1f11bf7d11ff1911bf99f9bf9f53bffdf5ffffffff3911bf5f5fffffffff1b33bffffff",
  "fdfddffffffff5d57ff3ff3bf1991bfbb33bfffffff7d19f"]

/-- Packed bitset 63 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask63 : Nat := sunMask% [
  "fddbbff9ff9ff99f9g17/dg14/9b9fffffffff9bbg15/9fd9ffffbbg10/b9fffff9g14/9g34/bffbffffff",
  "ffbg20/bffbffbfffffffffbfbfffffbff9ffffbdffffbfffffbdg29/bg11/9ffffbffffffdfffffdffffb",
  "ffffffbfffffdg21/bbg36/bbbbbbffffffbfbbfbg18/bfbbbbbbbbbbfffffffffbbfffdffffbfffbfbdfb",
  "bdg29/bbf9bbffffffdg17/dffdg136/bbbbfffffffbbfbbg30/bbbbbbg32/bbfbbbbbbbfffffffffbbfbd",
  "df9fbdff9g38/dfdffffffffbdbbfffffffffddffffdf99fffdfdfbffffffff9dfffff9g115/99ff9fb99f",
  "9fdg11/dfddg29/bfffffffffdddfffbfbg10/bbbfd9f9bfffdb9fbbbbbbbbffffbfffbbg63/bbbffbbbbb",
  "bbbbffbfbbbfffbbf9f9f9bg24/dfdddg13/bffdbfffffffdg11/dfdfffffffbbffffffffbfffdffdfbfff",
  "fffdddfdffdffdg22/ddg14/dg10/ddg16/ddfdg15/dfddffffffffb9b9bffff9bf9dffbg14/ddg15/9f9b",
  "bfffffff9bffbg13/dfddfffb9fbfbbfbbfbfbbbffffff9fff9ff9ff9ffbffdbg12/dffddg14/9fffbffff",
  "ffbdfffbfffffffdffffdbff9bbfffbbbbffbbd9fdbbfffd9g11/dbdfffdbg12/dfdfdg15/bfffffffffdg",
  "11/dfdg11/9fdfffbfffffffdfffffff9b9fffdbffdfffffffdg11/dfdfdg25/ddg16/ddffdbg12/d9fffb",
  "g117/bbbffffffd9df9bg15/ddg14/bbbbfffffffd9bbfbffffffdddffffbf99bff99fbfffbbbdbf9dbfff",
  "fbg14/bfffbg14/dfdg14/9bbbbg19/ddffff9fb9bffbbfffbbbfffffb9bffdb9g109/99fbdbffffff99bf",
  "ffdg29/b9fdfbffffff99bbffffffffdffdffd9f9ffffffffbbfbfbf9f9dffff9df9fbf9bbfffbbffffffd",
  "g11/dfdg19/bbffffffbfbfffffffffdfdg15/bfbfbbffff9bffdf9ffb9bdg27/dddg26/dg11/dfdfffbg1",
  "1/bfbg11/9df"]

/-- Packed bitset 64 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask64 : Nat := sunMask% [
  "fdfbfff9ff9ff9ff9g32/9b9fffffffff9bg16/dfd9g16/bffffffdg14/dg67/bg23/bffbg10/bfffffbg3",
  "0/bg16/bg24/bg27/bbg36/bbbbbbg36/bbbbbbfffffffffbbg14/bffbg31/bbg10/dg17/dg140/bbbffff",
  "fffbffbg31/bbbbbbg36/bbbbbbfffffffffbbfbdff9ffdffdg40/dfffffffffdfbg17/bffffffffbfffff",
  "fff9g122/99ff9fb9ff9g13/dg48/bg16/dfffffffffdfbbbbbfbbffffbfffbbg72/bbbbg11/bbfffbffbg",
  "24/dffddg13/bffdbfffffffdg21/bbffffffffbfffdffdffffffffdfffffffffdg22/ddg25/dg17/dffdg",
  "17/dfffffffffbbbfbg27/dg17/9fbfffffff9fffbg13/dffdg14/bfbbg125/dbdfffdbg12/dfffdg15/bg",
  "117/ddg16/ddffdbg12/dg124/bffffffd9ffdbg31/bbg10/9bffbg13/bffdbg11/bdg45/dg15/bbfbg27/",
  "bdbffffffffbbg11/bdg109/bbfbfbffffff99g34/bbfdfbffffffd9fbg14/ddfdg15/bf9fffffddfffbff",
  "bbffffbg50/bg78/ddg26/dg17/bg11/bg13/9df"]

/-- Packed bitset 65 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask65 : Nat := sunMask% [
  "fdfffff9ff9ff9ff9g32/bfbg47/bg89/bg15/bg10/dfffffdg65/dfffffdg17/dg59/bbbbbbg36/bbbbbb",
  "g25/bffbg31/bg215/bbbbbbg36/bbbbbbg13/dfffffdffdg62/dfffffdfbg17/bdfffffdg115/99ff9ff9",
  "ff9fdg11/dffdg39/dfdg17/bbfdg124/bg27/ddg47/bbg17/bg39/dg44/dffdg59/dg45/dfdg33/9ffbff",
  "bffdg16/ddg14/bfffbg25/bff9ffffffffbg13/ddg127/dg59/ddffdbg12/dbfffbg119/bffffffd9ff9g",
  "32/bffbg19/ddffffffffdg11/bbdfffdg24/bg63/bbg10/bfffffbbbg114/ddg10/ddffffdg53/dffdffd",
  "dfdg18/dfffffffbffffbbffffbg18/dg22/bg18/dg68/ddg38/dfdg15/bg13/ddf"]

/-- Packed bitset 66 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask66 : Nat := sunMask% [
  "fddffff9ff9ff9ff9g32/bbg30/d9g106/bfffffbfffffffffbfbg19/bfffffbg30/bg41/bg27/bbg36/bb",
  "bbbbg36/bbbbbbg64/bg176/bg34/bbbbbbg36/bbbbbbg13/ddfdfffffdg52/bfffffffffdfffffff99fff",
  "dfdg10/9g123/9ff9ff9ff9g13/dg65/d9g120/dg27/dfddg38/dfffffffffbbffffffffbffffffffbffff",
  "ffdfdffffdffdg38/dg28/dffdg58/dg49/dg35/bg22/dg19/bffffffbffffbg17/bbfffbbbfffbffffdfb",
  "g16/dbffffdbg12/dfdfdg15/bg21/dfdg11/9fdfffbg17/dg75/dfffdbg12/ddg130/d9dfdg17/dg14/bb",
  "g10/bbffbffffffdddfffffffdbff9ffbfffffbdffffbg19/bfffbg14/dg16/9bbfbg19/ddffffffbfbffb",
  "bg141/dg35/dg68/bbg48/bfbfffffffffdfdg15/bfbfbbfffffbffffffffdfdg27/dddg38/dg17/bg16/"]

/-- Packed bitset 67 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask67 : Nat := sunMask% [
  "fdfffff9ff9ff9bf9g32/bfbg47/bg21/bg67/bg15/bfbffffffffdfffffdg11/dg53/dfffffdg17/dg59/",
  "bbbbbbg36/bbbbbbg64/bg211/bbbbbbg36/bbbbbbg13/dfffffdg65/dfffffdfb9g16/bdg121/99ff9ff9",
  "ff9fdg11/dffdg47/bg11/bbfdg149/dffdg38/dfffffffffbbg17/bg13/dg70/ddfdg36/dffdg68/dg35/",
  "9fffffdg13/dffddg18/bg28/dbg10/bg121/dg17/dg59/ddffdbg12/dbfffbg126/d9ffdg32/bg22/ddff",
  "ffffffdg12/bdbffdbg23/bg199/dg10/ddffffdg53/dg27/dg18/bg18/dg41/dg68/ddg38/dg17/bfbg14",
  "/"]

/-- Packed bitset 68 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask68 : Nat := sunMask% [
  "ddffff9bff9fddffdfdffdffffffffdffddg13/bbfbg38/bbffffdffbg89/bffffffffbbfbfff9fbg164/b",
  "bbbbbg36/bbbbbbg28/bg28/bbffffbbg55/bffffbbg10/bg29/bbffffbg41/bfffffbg54/bbbbbbg36/bb",
  "bbbbg13/dffffffffbg39/bbbg20/dfffffffb9g16/bdg121/9bff9ff9ffbfdffdffffffffdffdg18/bg20",
  "/dfdfffffbg11/bbfddg123/bg27/ddfffffffffbfbg29/dffffd9bg17/bg27/dffffffffdffdg44/ddfdg",
  "15/dg20/dfddg64/dfffffffffdg26/bff9ff9bfdg13/dffddg11/bffbbg28/bffbffffffffbg124/99g16",
  "/dg28/bg30/ddffdbg12/d9fffbfffffffbfffbfbfffbffbg32/bfffffbg25/bfffbffffffffbffbg13/bf",
  "ffb9fff9bd9ff9g13/dg21/bg19/ddg16/bfffbbdbff9bg20/bffbg26/bffbg47/bfffffbg11/b9fff9fdf",
  "ffffdffdg22/bbbbg27/ddfdff99ffffddfbfbfbbfffbbffffffffdg10/ddffdfdg53/ddg23/dffdffffff",
  "fbffbfbbbfffbdg38/bfbg19/dfddfdbf9fbg13/9fbdffffffff9fbfffbffdg22/ddg38/dfdg15/bfbg14/"]

/-- Packed bitset 69 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask69 : Nat := sunMask% [
  "ddffffdbff9fdfffdfdg30/bfbg47/bg89/bg15/bg166/bbbbbbg36/bbbbbbg28/bg29/bffffbg212/bbbb",
  "bbg36/bbbbbbg13/dg71/dfffffffbg17/bg129/9ffbfdg11/dffdg39/dfdg17/bbfdg124/bg27/ddfffff",
  "ffffbfbg29/dfffffbbg17/bg127/dg101/bfffff9ffdg13/dffddg11/bffbg29/bffbffffffffbg125/bg",
  "16/dg28/bg30/ddffdbg12/dbfffbg120/dfffbfdfff9g35/bg19/ddg20/bfdbff9g21/bffbg77/bfffffb",
  "g115/dg10/ddffdfdg53/dg35/bffffbbffffbg41/bg19/dffdfdffffbg16/dffffffffbfbfffbffdg22/d",
  "dg38/dfdg15/bfbg14/"]

/-- Packed bitset 70 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask70 : Nat := sunMask% [
  "fffffffbg41/bfbg39/bg97/bffffffffbbg172/bbbbbbg36/bbbbbbg28/bg28/bbg67/bg10/bg29/bbfff",
  "fbg47/bg54/bbbbbbg36/bbbbbbg13/dg48/bfbg20/dffffffff9g16/bg129/9ffbfdffdffffffffdffdg1",
  "8/bg20/dfdg17/bbg126/bg27/ddfffffffffbg31/dffffffbg17/bg127/dg101/bfffff9bfdg13/dffddg",
  "11/bfffbg28/bg11/bg124/9g17/dg59/dffffbg17/bfffffffbfffbfbfffbffbg64/bfffbffffffffbffb",
  "g13/bffffbfffdg19/dg21/bg19/ddg16/bfffffffff9g21/bffbg26/bffbg47/bg121/dg14/dfdg53/dg3",
  "5/bg52/bg19/dffdg23/dffffffffbfffffbg25/dg39/dfdg32/"]

/-- Packed bitset 71 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask71 : Nat := sunMask% [
  "dfffffdbff9fdfffdfdg11/dfffdg14/bfbg44/dg92/bg17/bg164/bbbbbbg36/bbbbbbg28/bg28/bbffff",
  "fbg211/bbbbbbg36/bbbbbbg22/bg62/dffffffff9g16/bdg121/dbff9ff9ffbfdg11/dffdg47/bg11/bbf",
  "ddg123/bg27/dg42/dfffffbbg17/bg84/ddfdg36/dffdg101/bff9ffbffdg13/dffddg14/bg41/bg124/9",
  "g17/dg28/bg30/ddfffbg12/d9fffbg119/bffffbfd9ff9g35/bg19/ddg20/bbdbff9g21/bffbg26/bffbg",
  "47/bg132/dfffdfdg53/dg24/dffdg18/bdg38/bg23/dffdff9fbg13/dfbdg14/bffdg22/ddg38/dg19/bg",
  "14/"]

/-- Packed bitset 72 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask72 : Nat := sunMask% [
  "fffffffbg40/bbfbg38/bbg97/bg15/dfbg164/bbbbbbg36/bbbbbbg28/bg28/bg218/bbbbbbg36/bbbbbb",
  "g62/bbbg20/dg25/bg129/9ffbfdffdffffffffdffdg47/bg11/bbfddg123/bg27/dg42/dfffffbg18/bg1",
  "24/dfddg64/dg36/bffdff9ffdg13/dffddg15/bg40/bg124/9g17/dg59/dg17/dffffbg11/bfbfffbffbg",
  "32/bg31/bg15/bg134/bffbg26/bffbg47/bg17/bffffffdg62/dffdff9g10/bffbfffbg20/dfffdfdg53/",
  "ddg23/dg22/dg40/bg25/bg17/bg17/bffdg23/dg38/dg34/"]

/-- Packed bitset 73 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask73 : Nat := sunMask% [
  "fffffff9bf9ff9bf9fffffdg14/bdg40/bffbg17/9g21/bg17/ddfffddfffbbbfffffbg30/bffff99fffff",
  "ffffbf9g18/dbffffdbffffdg18/bffffffbg11/bg21/dfffffffbfffffffffdg14/bffbg26/bfbfbfbfbf",
  "bbbbbbbg36/bbbbbbg22/bg28/bffbfffbfffffbg46/bbg128/bbffbg19/bfbffffffffbbbbbbg36/bbbbb",
  "bg19/dbg28/dd9g22/bbfffffffffdfffffdfddfff9f9g10/9dg14/dffffddffffdg18/dffffbbfbbbfbff",
  "bbffffffbffbg15/9fbbbbfffbffbfbfbg19/9ff9ff9ff9fdfffdfffffffdffddffbfffffbfbg15/bfbg15",
  "/bfbffbffb9fbffbbfd9ffbg127/d9bf9g13/dfddffffffffbfbfbg25/dddg22/9fffbg13/9bfdbdfbf9ff",
  "fffdg14/bfbfbfbbbbfbfbbbfffffffbbfbfbg13/9f99bg31/dffdg21/dfdffddg43/dg35/bbg18/dffdg1",
  "1/bfbfffffbffffffbffbfbffffffdffffffff9fbbff9bbbffbbfdff9bbg16/dbffffdbg12/dfdfdfffdff",
  "bffbfffffbg21/dfdg14/bffbg33/dg23/bfbffbbg30/dffdbg12/d9fffbg235/bbffbg12/dfdffff9ffff",
  "bbfffbbbbffbg18/dfdffff9fffbbf9fffffffffdg21/bfdfdfdfdfffdfffffffffdddffffbfffffbbbfff",
  "bbbg18/dfddffffff9g10/bbbg25/dffdfffffdg50/dg26/dg17/bbdfdfdfdfffdg11/dfffd9fbffffffbf",
  "fbbfffffffbffbffffffffdfddg14/bfbbbbdff9bbg13/bffdg11/dfffffffffdfdffdg35/ddg11/bffffb",
  "bg15/"]

/-- Packed bitset 74 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask74 : Nat := sunMask% [
  "fffffff9ff9ff9ff9g20/bg44/bg58/dg47/bfffffbfffffffffbg128/bg28/bffffffffbbbbbbg36/bbbb",
  "bbg51/bg12/bg176/bfffbg19/bfbffffffffbbbbbbg36/bbbbbbg49/dfdg23/bfffffffffdfffffffddff",
  "f9fdg10/9g123/9ff9ff9ff9g13/dfffdg55/bfffffd9g131/bffbg13/dfddg38/ddg23/9fffbg16/dg129",
  "/dffffdg44/dg55/dffdg19/bffffffbffffbg17/bbfffffbfffffdffdfbg16/dfffffdg13/dfdfdg37/df",
  "dg115/dbg12/dg240/bfffbg19/9g10/bbbffbg18/dfdffffffffbbfbg142/dg59/dg44/bbg27/9g20/bg1",
  "1/dffdg14/bfbbbbfffbfbg40/dg38/dg17/bbg15/"]

/-- Packed bitset 75 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask75 : Nat := sunMask% [
  "fffffff9ff9ff9bf9g83/bg88/bfffffbg11/bg19/bfffffbg72/bg27/bg26/bfbffffffffbbbbbbg36/bb",
  "bbbbg51/bg12/bg176/bfffbg19/bfbffffffffbbbbbbg36/bbbbbbg19/dg29/dg35/dg14/dg10/bg123/9",
  "ff9ff9ff9fdg11/dffdg47/bffffffffbffbbfd9ffbg145/dffdg38/dg28/bg13/dg71/dfdg33/dffdg23/",
  "dffdg44/dg35/bg19/dffdg19/bg30/bffdbbbfffbfdfffbbg16/dbffffdbg12/dfffdg15/bg21/dg19/bg",
  "33/dg29/bg30/dffdg13/d9fffbg239/bg12/dg41/dg11/bg144/dffdg102/bdfffdg22/9g11/bg20/dffd",
  "g14/bffbfbfffbfbg13/bffdg23/dffdg35/dg18/bg15/"]

/-- Packed bitset 76 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask76 : Nat := sunMask% [
  "fffffff9ff9ff9ff9g65/bg57/ddffffffffbbbg36/bg141/bffbg28/bfbfbfbfbbbbbbbg36/bbbbbbg241",
  "/bfffbg19/bfbffffffffbbbbbbg36/bbbbbbg49/dg24/bbfffffffffdg12/9g12/bg15/dffffdg24/dfff",
  "fbffbfbfffffbfffffffffbg27/bfbfbg19/9ff9ff9ff9fffffdg38/bg22/bg11/d9g215/bfffbg17/bdff",
  "fbg27/bbbfbfbbbg87/dffffdg81/bg21/dg11/bfbg12/bffbg17/9ffbffbffbffbffdff9fbg16/dfffffd",
  "g13/dfdfdg39/dg75/bffffbg48/dg240/bg23/dg10/bbbffbg20/dfffffffffbfbg142/dffffffffdg50/",
  "dg44/bbg10/dg11/dffff9fbg48/bfbbbbfffbfbg28/dg11/dg38/dg12/bffffbbg15/"]

/-- Packed bitset 77 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask77 : Nat := sunMask% [
  "fffffff9bf9ff9bf9g172/bfffff9g31/bffffdbg64/dfffffffbg24/bffbg28/bfffbfbfbbbbbbbg36/bb",
  "bbbbg51/bg59/bg129/bfffbg19/bfbffffffffbbbbbbg36/bbbbbbg49/dfbg33/dg25/bg15/dffffddfff",
  "fdg18/dffffbffbbbg31/dg13/bfbg19/9ff9ff9ff9fdg65/bfffffffffbfd9g130/dg59/dg28/bg13/9bf",
  "fbdfbfbg26/bbbbfbfbbbg92/dg44/dg36/bg33/bfbfffffbg18/dg11/bff9ffbffbffdff9fbg16/dfffff",
  "dg109/dg23/bffffbg48/dbfffbg236/bg57/dg11/bg11/dg21/bfdfffdfdg26/bbbg24/dffdffffff9g11",
  "/bbg28/dg56/dg46/dfffdg22/9g32/dffdg14/bffbfbdff9fbg13/bffdg62/dg18/bg15/"]

/-- Packed bitset 78 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask78 : Nat := sunMask% [
  "fffffff9bf9fd9bf9fdg11/dff55ffffbffffffffb3f3g35/bffffffffdfffbg44/bfffffbbfffffbg30/b",
  "ffbffbfffffffffdfbg123/bff3g11/7g14/bfbffffffffbbbbbbg25/7g10/bbbbbbf3ff7bg21/77g22/7g",
  "12/bg29/7g17/3g128/bfffbg19/bfbffffffffbbbbbbg36/bbbbbbg25/df7g21/5f3fff7fffff7f7g21/5",
  "g25/bg15/9ffdfddffffdg18/dffffbffbbbg28/dfd9fb9fbfff9bfffbbbg19/9ff9ff9fd9fdg11/dff5g1",
  "1/bg35/9dfbfffffbff3bfddg130/dff55fffff7fffffffdff57ffff7g32/dff75fffffbg13/dffffbg13/",
  "9bffbffb7ffd7g17/3f3ffb3bbbfbbb3bg25/d9f9bg32/dffdfddg20/dffdg40/dfffdg32/bbf1bfffd5g1",
  "3/dff5dffffffff3fbfbfbbbfbg22/5g13/bbfbg138/7bd7g11/7g10/b3fffbbg29/d9g11/bffffd9fffbg",
  "236/b7fbg12/dff7ffffffffbfbffbg24/dff7ffffffffbffffbffffffdg19/bfbfdffdffffff7g10/5g10",
  "/bbbbg24/dffd5fdff91ffff99fffbfbbfffb3g19/dfff5fd7ff7g14/5fffff7fffff7g22/d5ffffffff7g",
  "11/7ff5ff7g14/dffffddfddg13/dffffffbf9ffffffffbffbg20/dffdfffbfbffffffffbbfbfbf9fbfbg1",
  "3/bbf9bg10/7g11/5ff5g11/3ffbbg19/dg18/bf3bg12/"]

/-- Packed bitset 79 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask79 : Nat := sunMask% [
  "fffffffbfffffbbfbg22/bffffffffbbfbg48/bg44/bffffffbfffffbg30/bg15/dfbg153/bfbffffffffb",
  "bbbbbg36/bbbbbbg64/bg47/bg152/bfbffffffffbbbbbbg36/bbbbbbg49/dg35/dg25/bg123/9ffdff9ff",
  "9fdg62/bffffffffbffbbfddg134/dg65/bg18/bg13/dg70/ddfdg33/dffdfddg23/dg40/dg36/bffdffff",
  "fdg30/bfffffbg37/bg142/dg28/bbg29/dg17/dffffbg236/bffbg26/bffbg72/dg31/bbbbg27/dffdff9",
  "9fffffffffbfbbg24/dfffdfdg53/dg24/dg17/dffffddffdg20/bf9g11/bg20/dffdg21/9fbg15/bffdg2",
  "6/dg35/dg18/bg15/"]

/-- Packed bitset 80 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask80 : Nat := sunMask% [
  "g49/bfbg35/bg63/bbfffffbg36/bg11/bg164/bbbbbbg36/bbbbbbfbfffbg106/bg163/bbbbbbg36/bbbb",
  "bbg85/dg25/bg123/bffdffbffbfdg62/bffffffffbffbbg197/dfffffbg18/bg24/dg59/dffdg36/dfddg",
  "64/dg39/dfffffdg26/bffffffbg40/bg142/dg29/bg29/dg22/bg236/bffbg102/dg62/dffdff9fffffbf",
  "fffbffbfffbg20/dfffdfdg53/ddg46/dg38/bg23/dfffbfbg15/bfbg15/bffdg62/dg18/bg15/"]

/-- Packed bitset 81 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask81 : Nat := sunMask% [
  "g13/bbfbg31/bg51/bg44/bg43/bfffffbfffffffffdfbg123/bff7g11/7g14/bfbffffffffbbbbbbg36/b",
  "bbbbbf7ff7g236/bfffbg19/bfbffffffffbbbbbbg36/bbbbbbg49/5fbfff7fffffff7g21/5g25/bg15/df",
  "fdfddffffdg18/dffffbffbfbg31/dffdfffffdffffbfbg19/bffdffbfd9fdg26/bg35/bffbffffffffbbf",
  "dg131/dff55g22/7g32/dg23/dffffbg13/9bffbffb7ffdg18/bfbffb3bbffbbf3bg62/dffdfddg23/dg40",
  "/dfffdg36/bfffdg31/bfffffbg36/bg143/dg23/bffffbg48/dffffbg236/bg57/dg11/bffffbffffffdg",
  "23/dffdffffff7g49/dffdffdff9dffffbfffffffbg28/dg56/dg41/dffffddg23/bfbffffffffbg23/dg1",
  "8/bfbfbf9fbfbg13/bffdbg10/7g50/dg18/bf3bg12/"]

/-- Packed bitset 82 in the quad geo2r03neg z certificate. -/
noncomputable def certificateQuadGeo2R03NegZMask82 : Nat := sunMask% [
  "g100/bg44/bg49/bg11/bg126/7g11/7g14/bfbffffffffbbbbbbg36/bbbbbbf3ff7bg259/bfbffffffffb",
  "bbbbbg36/bbbbbbg25/dg23/5fbfffffffff7g23/5g25/bg20/ddg23/dffffbffbfbg31/dg15/bg22/dffb",
  "fdbfdg26/bg35/bg11/bbg136/d5fffff7g53/5fffffbg18/bg14/bffbffbfffdg18/3fbffbbbbffbbffbg",
  "65/dfddg64/dfffdg35/5ffffd5g26/bffffffbg40/bg140/7bdg82/bg236/bg57/dg16/bg26/bfffdffdg",
  "59/dffdff9fffffbffffbffbfffbg24/5g20/5g11/7g23/5g20/7fffff7g19/ddg23/bfbffffffffbg48/b",
  "fbg18/dbg10/7g14/dg11/bffbbg19/dg18/bf3bg12/"]

open Sun273568.Quad Sun273568.Field Sun273568.Quad.Geo2



private noncomputable def m0 : Nat := 0x0
private noncomputable def m1 : Nat := certificateQuadGeo2R03NegZMask0
private noncomputable def m1c0 : Nat := certificateQuadGeo2R03NegZMask1
private noncomputable def m2 : Nat := certificateQuadGeo2R03NegZMask2
private noncomputable def m3 : Nat := certificateQuadGeo2R03NegZMask3
private noncomputable def m4 : Nat := certificateQuadGeo2R03NegZMask4
private noncomputable def m5 : Nat := certificateQuadGeo2R03NegZMask5
private noncomputable def m6 : Nat := certificateQuadGeo2R03NegZMask6
private noncomputable def m7 : Nat := certificateQuadGeo2R03NegZMask7
private noncomputable def m8 : Nat := certificateQuadGeo2R03NegZMask8
private noncomputable def m9 : Nat := certificateQuadGeo2R03NegZMask9
private noncomputable def m10 : Nat := certificateQuadGeo2R03NegZMask10
private noncomputable def m11 : Nat := certificateQuadGeo2R03NegZMask11
private noncomputable def m12 : Nat := certificateQuadGeo2R03NegZMask12
private noncomputable def m13 : Nat := certificateQuadGeo2R03NegZMask13
private noncomputable def m14 : Nat := certificateQuadGeo2R03NegZMask14
private noncomputable def m15 : Nat := certificateQuadGeo2R03NegZMask15
private noncomputable def m16 : Nat := certificateQuadGeo2R03NegZMask16
private noncomputable def m17 : Nat := certificateQuadGeo2R03NegZMask17
private noncomputable def m18 : Nat := certificateQuadGeo2R03NegZMask18
private noncomputable def m19 : Nat := certificateQuadGeo2R03NegZMask19
private noncomputable def m20 : Nat := certificateQuadGeo2R03NegZMask20
private noncomputable def m21 : Nat := certificateQuadGeo2R03NegZMask21
private noncomputable def m22 : Nat := certificateQuadGeo2R03NegZMask22
private noncomputable def m22c0 : Nat := certificateQuadGeo2R03NegZMask23
private noncomputable def m23 : Nat := certificateQuadGeo2R03NegZMask24
private noncomputable def m24 : Nat := certificateQuadGeo2R03NegZMask25
private noncomputable def m25 : Nat := certificateQuadGeo2R03NegZMask26
private noncomputable def m26 : Nat := certificateQuadGeo2R03NegZMask27
private noncomputable def m27 : Nat := certificateQuadGeo2R03NegZMask28
private noncomputable def m28 : Nat := certificateQuadGeo2R03NegZMask29
private noncomputable def m29 : Nat := certificateQuadGeo2R03NegZMask30
private noncomputable def m30 : Nat := (sunMask% ["g2592/"])
private noncomputable def m31 : Nat := certificateQuadGeo2R03NegZMask31
private noncomputable def m32 : Nat := certificateQuadGeo2R03NegZMask32
private noncomputable def m33 : Nat := certificateQuadGeo2R03NegZMask33
private noncomputable def m34 : Nat := certificateQuadGeo2R03NegZMask34
private noncomputable def m35 : Nat := certificateQuadGeo2R03NegZMask35
private noncomputable def m36 : Nat := certificateQuadGeo2R03NegZMask36
private noncomputable def m37 : Nat := certificateQuadGeo2R03NegZMask37
private noncomputable def m38 : Nat := certificateQuadGeo2R03NegZMask38
private noncomputable def m39 : Nat := certificateQuadGeo2R03NegZMask39
private noncomputable def m40 : Nat := certificateQuadGeo2R03NegZMask40
private noncomputable def m41 : Nat := certificateQuadGeo2R03NegZMask41
private noncomputable def m42 : Nat := certificateQuadGeo2R03NegZMask42
private noncomputable def m43 : Nat := certificateQuadGeo2R03NegZMask43
private noncomputable def m43c0 : Nat := certificateQuadGeo2R03NegZMask44
private noncomputable def m44 : Nat := certificateQuadGeo2R03NegZMask45
private noncomputable def m45 : Nat := certificateQuadGeo2R03NegZMask46
private noncomputable def m46 : Nat := certificateQuadGeo2R03NegZMask47
private noncomputable def m47 : Nat := certificateQuadGeo2R03NegZMask48
private noncomputable def m48 : Nat := certificateQuadGeo2R03NegZMask49
private noncomputable def m49 : Nat := certificateQuadGeo2R03NegZMask50
private noncomputable def m50 : Nat := certificateQuadGeo2R03NegZMask51
private noncomputable def m51 : Nat := certificateQuadGeo2R03NegZMask52
private noncomputable def m52 : Nat := certificateQuadGeo2R03NegZMask53
private noncomputable def m53 : Nat := certificateQuadGeo2R03NegZMask54
private noncomputable def m54 : Nat := certificateQuadGeo2R03NegZMask55
private noncomputable def m55 : Nat := certificateQuadGeo2R03NegZMask56
private noncomputable def m56 : Nat := certificateQuadGeo2R03NegZMask57
private noncomputable def m57 : Nat := (sunMask% ["g2592/"])
private noncomputable def m58 : Nat := (sunMask% ["g2592/"])
private noncomputable def m59 : Nat := certificateQuadGeo2R03NegZMask58
private noncomputable def m60 : Nat := certificateQuadGeo2R03NegZMask59
private noncomputable def m61 : Nat := certificateQuadGeo2R03NegZMask60
private noncomputable def m62 : Nat := (sunMask% ["g2592/"])
private noncomputable def m63 : Nat := certificateQuadGeo2R03NegZMask61
private noncomputable def m64 : Nat := certificateQuadGeo2R03NegZMask62
private noncomputable def m65 : Nat := certificateQuadGeo2R03NegZMask63
private noncomputable def m66 : Nat := certificateQuadGeo2R03NegZMask64
private noncomputable def m67 : Nat := certificateQuadGeo2R03NegZMask65
private noncomputable def m68 : Nat := certificateQuadGeo2R03NegZMask66
private noncomputable def m69 : Nat := certificateQuadGeo2R03NegZMask67
private noncomputable def m70 : Nat := certificateQuadGeo2R03NegZMask68
private noncomputable def m71 : Nat := certificateQuadGeo2R03NegZMask69
private noncomputable def m72 : Nat := certificateQuadGeo2R03NegZMask70
private noncomputable def m73 : Nat := certificateQuadGeo2R03NegZMask71
private noncomputable def m74 : Nat := certificateQuadGeo2R03NegZMask72
private noncomputable def m75 : Nat := certificateQuadGeo2R03NegZMask73
private noncomputable def m76 : Nat := certificateQuadGeo2R03NegZMask74
private noncomputable def m77 : Nat := certificateQuadGeo2R03NegZMask75
private noncomputable def m78 : Nat := certificateQuadGeo2R03NegZMask76
private noncomputable def m79 : Nat := certificateQuadGeo2R03NegZMask77
private noncomputable def m80 : Nat := certificateQuadGeo2R03NegZMask78
private noncomputable def m81 : Nat := certificateQuadGeo2R03NegZMask79
private noncomputable def m82 : Nat := certificateQuadGeo2R03NegZMask80
private noncomputable def m83 : Nat := certificateQuadGeo2R03NegZMask81
private noncomputable def m84 : Nat := certificateQuadGeo2R03NegZMask82

private noncomputable def c0 : List Nat := []
private theorem eq0 : 0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (0, 0, -1) (1, 1, 0) c0 = m0
  := by decide +kernel
private noncomputable def c1c0 : List Nat :=
  [27932, 67959, 25023, 22210, 95799, 63794, 97487, 70295, 16838, 197482, 25119, 124, 50297,
    127364, 50305, 28392, 40419, 167729, 170018, 28438, 31212, 76895, 59315, 159, 50409, 120516,
    76911, 72647, 72659, 188732, 64026, 38554, 7104, 482, 102077, 24497, 64281, 45124, 7648, 1357,
    60330, 50673, 118224, 147496, 50694, 189697, 44541, 81138, 197496, 1368, 65868, 91592, 17461,
    137711, 79460, 99312, 66268, 134182, 225268, 179949, 184689, 61278, 81437, 42069, 70652,
    100377, 118296, 72762, 40459, 200876, 147539, 128780, 174434, 73082, 17960, 164195, 59717,
    207347, 114302, 136749, 86064, 29679, 64302, 117654, 51440, 91413, 98761, 90721, 175272,
    72429, 193580, 157204, 134106, 95929, 207077, 66056, 168920, 95973, 203956, 17917, 189200,
    60917, 53511, 212316, 120431, 207407, 121116, 225676, 206489, 40627, 115370, 60404, 193648,
    101640, 73349, 87757, 8490, 9673, 120370, 190039, 2803, 172855, 151846, 60937, 98241, 176441,
    65431, 65108, 142124, 45437, 160269, 92243, 220605, 46010, 92260, 121937, 187789, 184797,
    96467, 187928, 78858, 46989, 115713, 42497, 26219, 195582, 90117, 122085, 100884, 231301,
    180258, 194495, 2157, 77037, 105944, 52177, 127584, 174475, 176671, 151747, 42661, 145658,
    87825, 26641, 212481, 88095, 96311, 176874, 102838, 102851, 96624, 242774, 102446, 142399,
    142306, 157317, 97662, 92411, 46285, 150006, 130203, 26822, 66116, 98213, 23533, 24710,
    122330, 114206, 128851, 108054, 182350, 99714, 234122, 203920, 176296, 9583, 71667, 29036,
    4093, 35725, 4114, 125871, 71715, 82638, 4135, 136561, 113612, 158999, 170367, 225635, 9831,
    73390, 178420, 80936, 212320, 129646, 101678, 86631, 176851, 29263, 47375, 69518, 170497,
    189612, 79743, 52701, 185036, 35769, 10057, 146960, 47062, 20221, 47073, 127646, 115571,
    127660, 74329, 52916, 66209, 43701, 35845, 39114, 142189, 217407, 71301, 88173, 185252,
    160452, 19473, 256341, 114236, 86027, 239718, 226487, 53389, 54300, 53442, 127513, 169111,
    102986, 79843, 164680, 125422, 213023, 201139, 102222, 188565, 98291, 19934, 79993, 114408,
    106736, 101111, 241222, 119739, 81059, 61113, 89898, 74226, 151024, 53836, 26232, 46296,
    66581, 200225, 88205, 47199, 3613, 74428, 152187, 220647, 165104, 198944, 228271, 247701,
    181068, 77534, 74590, 185532, 178524, 147012, 210119, 247757, 138622, 54938, 256365, 235899,
    232313, 256379, 79166, 231373, 219362, 142599, 253026, 85278, 88528, 247497, 182545, 109989,
    225789, 152471, 128054, 242934, 247853, 246434, 218778, 36524, 248543, 148262, 202245, 122664,
    103617, 150162, 256399, 137653, 160755, 160234, 217761, 244075, 149508, 203371, 75142, 217864,
    146890, 188602, 184514, 28859, 119619, 236232, 175638, 101341, 56109, 230802, 251810, 100588,
    169700, 103986, 147133, 234208, 221697, 232513, 93967, 215786, 204769, 253231, 256401, 215850,
    161241, 212973, 67462, 171656, 171677, 221081, 171688, 111153, 171744, 131802, 236907, 68911,
    149521, 111290, 252734, 146501, 81029, 75515, 149612, 171809, 256422, 211720, 107492, 244401,
    177759, 114833, 163944, 248338, 37423, 248463, 148665, 217086, 15056, 104607, 132329, 48972,
    104633, 237943, 232956, 94630, 256446, 219913, 49126, 155696, 166373, 243011, 256461, 153725,
    119158, 238557, 234591, 215423, 235144, 21590, 181895, 70101, 256471, 228677, 124050, 223276,
    153976, 100669, 247168, 256489, 256500, 124106, 216985, 100684, 256516, 154967, 212109,
    117513, 27703, 256531, 212722, 154212, 221099, 144857, 249315, 49631, 49640, 105222, 188219]
private theorem eq1c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0) c1c0
  = m1c0 := by decide +kernel
private noncomputable def c1c450 : List Nat :=
  [15877, 245701, 191859, 238149, 58007, 172375, 174902, 154399, 135712, 253128, 16055, 21728,
    253818, 128492, 174959, 203343, 230291, 238199, 124376, 182090, 89170, 58161, 215711, 95512,
    91242, 256556, 95595, 83977, 187038, 161946, 239149, 226267, 245045, 231744, 133743, 176391,
    76504, 128568, 133838, 256574, 105677, 214260, 202930]
private theorem eq1c450 : m1c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0)
  c1c450 = m1 := by decide +kernel
private theorem eq1 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 1, -2) (1, 1, 0) (c1c0
  ++ c1c450) = m1 := (fastChain eq1c0 eq1c450)
private noncomputable def c2 : List Nat :=
  [167715, 29121, 22264, 77893, 28369, 33949, 30874, 6863, 39788, 63834, 72627, 63906, 22321,
    33977, 22499, 7000, 65829, 31426, 25101, 193200, 71000, 40250, 135893, 141089, 22644, 43401,
    188277, 44289, 78546, 59464, 40985, 59299, 70666, 17259, 84411, 29501, 314, 81323, 184173,
    24100, 134086, 42025, 34254, 79682, 50899, 87650, 25265, 162736, 17354, 173945, 45171, 77126,
    140243, 18894, 43442, 45048, 91800, 7679, 65960, 127380, 203138, 244927, 78699, 173695, 59948,
    89724, 95893, 8439, 41344, 84343, 136060, 200860, 162300, 30942, 141751, 24523, 29479, 25705,
    128741, 207070, 69043, 18112, 168901, 167224, 105865, 41371, 208776, 117803, 25674, 106065,
    102927, 39216, 29168, 18199, 25395, 34580, 45090, 78810, 73148, 120824, 34328, 1802, 8456,
    73275, 41390, 129501, 78016, 218367, 173720, 136617, 3000, 71197, 3038, 46613, 66379, 190079,
    34826, 217350, 172840, 147889, 175130, 235536, 175880, 35825, 66517, 100527, 141995, 217117,
    98802, 180901, 20317, 10387, 10412, 151576, 114208, 86350, 200895, 18978, 81582, 179042,
    71159, 99397, 9702, 9735, 210728, 107267, 129593, 61014, 108042, 106734, 248389, 164473,
    147612, 179449, 32233, 225622, 9902, 247485, 100452, 242756, 102749, 211254, 164730, 130006,
    92613, 185309, 134537, 98786, 224440, 115703, 86699, 176283, 35809, 69573, 150073, 248445,
    32583, 35501, 86752, 160102, 168473, 180138, 159150, 35141, 150590, 53231, 152087, 159164,
    93423, 100830, 205572, 248282, 243302, 201001, 130728, 12862, 217604, 152601, 241899, 161024,
    62667, 131949, 139525, 219783, 247997, 48917, 166132, 178867, 248548, 226801, 6050, 108516,
    233689, 139641, 139704, 126503, 172112, 227085, 154405, 49847, 218207, 252380, 67856, 58311,
    40373, 252269, 246930, 89453]
private theorem eq2 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 3, -4) (1, 1, 0) c2 = m2
  := by decide +kernel
private noncomputable def c3 : List Nat :=
  [70588, 22534, 262, 59339, 30881, 187738, 89666, 33966, 126873, 180716, 149220, 68972, 65820,
    17366, 7347, 44150, 120771, 96217, 34057, 106616, 65028, 214383, 17296, 146646, 45006, 628,
    72890, 40466, 158570, 149440, 34125, 134169, 84830, 180739, 24262, 64314, 51664, 1656, 189953,
    195499, 40058, 147591, 152013, 45590, 32167, 52584, 20101, 222415, 66940, 3457, 115642,
    218737, 122535, 48321, 247616, 114057, 37901, 154424, 234305, 128500, 231647, 83931, 150255]
private theorem eq3 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 7, -8) (1, 1, 0) c3 = m3
  := by decide +kernel
private theorem sp3 : fastSparse 18 24 m3 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c4 : List Nat :=
  [149845, 184554, 70588, 262, 59339, 22534, 30881, 187736, 65820, 97835, 125104, 125079, 65028,
    44150, 96217, 72890, 44754, 214383, 22686, 45604, 7243, 195317, 134169, 40466, 165000, 127726,
    127337, 34125, 120771, 1247, 137815, 84830, 29693, 24262, 69181, 51664, 2057, 106664, 152013,
    45598, 220548, 32167, 142288, 222415, 66940, 52997, 3457, 115642, 66606, 150111, 218737,
    48321, 247616, 64789, 153427, 228536, 196277, 215943, 234305, 231647, 83931]
private theorem eq4 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 5, -8) (1, 1, 0) c4 = m4
  := by decide +kernel
private theorem sp4 : fastSparse 18 24 m4 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c5 : List Nat :=
  [22709, 16988, 97629, 68972, 30881, 33966, 180716, 59418, 44150, 89666, 65820, 455, 7347,
    127337, 34057, 22865, 106616, 17296, 146646, 101983, 45006, 125104, 248483, 126842, 158570,
    149440, 183596, 22812, 34125, 22931, 129368, 91697, 168403, 1656, 195499, 40058, 20101, 92443,
    203467, 61793, 115642, 233274, 48321, 197135, 183399, 112901, 37901, 154424, 150255]
private theorem eq5 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 7, -8) (1, 1, 0) c5 = m5
  := by decide +kernel
private theorem sp5 : fastSparse 18 24 m5 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c6 : List Nat :=
  [149845, 70588, 262, 59418, 22534, 97629, 30881, 97889, 180716, 149220, 68972, 97835, 17366,
    65028, 34057, 214383, 17296, 146646, 127337, 45006, 125104, 172742, 40466, 158570, 184653,
    137815, 120871, 1385, 91697, 628, 51664, 189953, 198804, 235518, 46728, 45598, 32167, 20101,
    142288, 222415, 10065, 71572, 115642, 11446, 39143, 70441, 12130, 197135, 114057, 153427,
    80426, 228536, 231647, 256586]
private theorem eq6 : m2 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 5, -8) (1, 1, 0) c6 = m6
  := by decide +kernel
private theorem sp6 : fastSparse 18 24 m6 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c7 : List Nat :=
  [167715, 29121, 22264, 77893, 23953, 33949, 30874, 6863, 39788, 72627, 262, 184554, 65829, 7000,
    149845, 25101, 40250, 135868, 44289, 135893, 22534, 70588, 97889, 78556, 59339, 127337, 59464,
    134086, 29501, 184173, 42025, 155718, 118678, 59299, 63971, 301, 84411, 81323, 77126, 50899,
    79682, 50443, 33986, 125104, 7243, 192253, 22686, 170081, 125079, 175815, 72993, 208778,
    173945, 95893, 141777, 38649, 65028, 97835, 18195, 1385, 173695, 31961, 18894, 45090, 78810,
    73104, 120871, 100404, 65960, 128741, 24247, 756, 190000, 203200, 141751, 41344, 29693,
    168901, 216268, 200860, 146800, 73275, 214383, 46613, 127726, 62016, 24523, 91800, 41015,
    207070, 150998, 78016, 76947, 218367, 91873, 222654, 247740, 136617, 107267, 98176, 71197,
    209320, 106664, 138071, 106734, 45460, 86430, 60532, 46728, 152129, 238997, 100452, 147889,
    77329, 175881, 35817, 216910, 66940, 42517, 136135, 196888, 168473, 35141, 202062, 142028,
    99730, 45604, 118261, 30938, 34580, 44835, 137815, 8644, 18932, 41390, 61361, 155441, 200895,
    81578, 179042, 195462, 173720, 100775, 2238, 18562, 9189, 194762, 61014, 121016, 91909,
    137873, 198804, 34826, 147612, 125643, 152013, 45598, 32167, 247485, 232896, 32483, 142288,
    222415, 224440, 115703, 46193, 176283, 10065, 70903, 69573, 150073, 150954, 32583, 120090,
    245073, 160102, 52931, 141995, 194119, 209873, 35107, 10391, 10404, 185407, 84764, 159164,
    107113, 232338, 213477, 218737, 217604, 241899, 122679, 79313, 193938, 143715, 234207, 248302,
    247616, 248317, 153427, 228540, 247997, 248324, 132087, 247520, 181677, 117182, 236126,
    219838, 48917, 166251, 173852, 215943, 189673, 186715, 49847, 247659, 231647, 205438, 146402,
    238892]
private theorem eq7 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 1, -4) (1, 1, 0) c7 = m7
  := by decide +kernel
private noncomputable def c8 : List Nat :=
  [28369, 63732, 63834, 117521, 141089, 163663, 31426, 22321, 17259, 193200, 63906, 22499, 40985,
    17354, 43401, 71000, 29168, 188285, 24100, 84343, 34254, 105865, 162300, 25705, 34328, 127380,
    203138, 69181, 41371, 65909, 1802, 8456, 51909, 175122, 114208, 187736, 25395, 45048, 1247,
    86350, 127160, 134169, 24262, 149996, 2057, 164567, 248389, 53553, 66379, 126951, 32135,
    128948, 81208, 134537, 86699, 248445, 47131, 106069, 130332, 100527, 165000, 150590, 39216,
    100830, 243302, 62667, 111274, 131949, 132198, 178867, 6050, 108516, 139704, 126503, 198481,
    89453]
private theorem eq8 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 3, -8) (1, 1, 0) c8 = m8
  := by decide +kernel
private theorem sp8 : fastSparse 18 24 m8 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c9 : List Nat :=
  [39795, 63732, 28369, 44137, 117521, 163663, 141091, 31300, 63906, 178296, 17296, 63823, 59418,
    1247, 158897, 34254, 91617, 66070, 105828, 184726, 181003, 188285, 18251, 96217, 25697, 1178,
    91697, 127380, 65909, 1802, 180815, 175122, 187736, 24303, 25395, 34347, 127160, 17633,
    134169, 156598, 120661, 69181, 188753, 8456, 214386, 66379, 84678, 26066, 81208, 184497,
    134537, 69231, 3790, 106069, 130332, 32309, 165000, 185208, 129713, 100830, 219016, 256603,
    143831, 214528, 111048, 192924, 223085, 111274, 80426, 211084, 126503, 89453]
private theorem eq9 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, 1, -8) (1, 1, 0) c9 = m9
  := by decide +kernel
private theorem sp9 : fastSparse 18 24 m9 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c10 : List Nat :=
  [28369, 63732, 63834, 117521, 141089, 22644, 22321, 17259, 193200, 63906, 22499, 40985, 17354,
    43401, 71000, 24100, 43442, 188285, 22955, 184653, 25705, 34254, 162300, 59418, 29168, 25427,
    91697, 34328, 127380, 203138, 105865, 188753, 1802, 8456, 175130, 106065, 25395, 45048, 96217,
    98139, 86350, 84343, 134169, 69043, 129501, 149996, 248389, 53553, 66379, 126951, 78714,
    185309, 86699, 248445, 47131, 71572, 100527, 39143, 70441, 74075, 80426, 131949, 178867,
    226801, 6050, 108516, 126503, 89453]
private theorem eq10 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 3, -8) (1, 1, 0) c10 =
  m10 := by decide +kernel
private theorem sp10 : fastSparse 18 24 m10 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c11 : List Nat :=
  [63732, 117521, 31300, 163655, 141091, 22321, 127107, 17259, 193200, 163988, 40985, 29168,
    59791, 34347, 84343, 18085, 91617, 59418, 22955, 1243, 184649, 162300, 32309, 1074, 96215,
    98139, 91697, 34328, 203138, 120661, 188753, 184726, 51909, 183675, 47131, 106069, 70441,
    25395, 45048, 18359, 86350, 134169, 214386, 248389, 32135, 45568, 81208, 138588, 138154,
    184497, 3849, 130332, 71572, 165000, 39143, 185208, 74075, 241546, 219016, 101313, 143831,
    80426, 178877, 226801, 166266, 211084]
private theorem eq11 : m7 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, 1, -8) (1, 1, 0) c11 =
  m11 := by decide +kernel
private theorem sp11 : fastSparse 18 24 m11 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c12 : List Nat :=
  [70283, 167715, 33949, 77893, 72627, 115036, 63834, 68972, 50365, 71000, 22321, 193200, 24085,
    97629, 70706, 135893, 43401, 22709, 65829, 22499, 127337, 188277, 44289, 59418, 22359, 40985,
    7000, 79682, 31426, 27967, 34174, 25101, 149220, 59464, 628, 17296, 84411, 24100, 50899,
    98930, 314, 78546, 128741, 34057, 17354, 172742, 59948, 208776, 126842, 17259, 84343, 136060,
    192253, 146646, 107672, 45006, 45048, 141777, 34479, 40250, 40539, 64264, 45090, 72918, 24156,
    184653, 7679, 77126, 34254, 203138, 244927, 51349, 51413, 69085, 18894, 101983, 108802, 18898,
    29479, 98139, 41344, 43819, 103016, 117801, 179042, 78714, 29168, 18199, 118284, 22955,
    129368, 45171, 86350, 1385, 167224, 105865, 41390, 207100, 220849, 162300, 136617, 52474,
    126951, 34826, 217350, 53787, 47131, 47150, 106065, 101835, 100527, 98802, 180901, 18685,
    102927, 173945, 24077, 43442, 50973, 120871, 91697, 34328, 207070, 184475, 81578, 193647,
    9057, 99397, 138316, 9702, 100810, 157294, 222640, 247730, 46443, 9735, 248389, 96170, 179449,
    235518, 84587, 114373, 69497, 117822, 100452, 242756, 134388, 102749, 218616, 47427, 175130,
    115703, 46193, 52725, 176283, 147674, 52791, 35501, 202037, 245073, 86752, 217113, 61793,
    180138, 10412, 53231, 151261, 158595, 82647, 130381, 136952, 245179, 118851, 210930, 130767,
    251179, 217604, 252473, 152601, 243782, 241899, 5180, 36770, 251977, 42864, 193938, 197135,
    191147, 214132, 83880, 252461, 191924, 124388, 63520, 105554]
private theorem eq12 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 3, -4) (1, 1, 0) c12 =
  m12 := by decide +kernel
private noncomputable def c13 : List Nat :=
  [22264, 39788, 63906, 167127, 33966, 31463, 16988, 89724, 141089, 59250, 81323, 455, 127380,
    59299, 8439, 187336, 35825, 44333, 140243, 34580, 78810, 18978, 89991, 158570, 66517, 141995,
    22812, 189719, 30942, 22931, 24527, 125104, 96112, 25705, 178346, 120824, 52011, 26469, 86430,
    172840, 32233, 203467, 92473, 90016, 20317, 10391, 35141, 114208, 159164, 100822, 181010,
    54595, 233274, 48321, 174778, 41864, 228760, 150255]
private theorem eq13 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 7, -8) (1, 1, 0) c13 =
  m13 := by decide +kernel
private theorem sp13 : fastSparse 18 24 m13 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c14 : List Nat :=
  [22264, 6863, 39788, 29121, 118214, 97889, 89724, 25265, 59299, 8439, 127380, 118261, 34580,
    141751, 125104, 78810, 25705, 168901, 158570, 66517, 19384, 141995, 30938, 91800, 96112,
    120824, 65960, 115140, 18112, 18978, 173720, 52011, 172840, 45598, 20317, 10391, 151576,
    35141, 159164, 74075, 54595, 256608, 76440, 233151, 150255]
private theorem eq14 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 5, -8) (1, 1, 0) c14 =
  m14 := by decide +kernel
private theorem sp14 : fastSparse 18 24 m14 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c15 : List Nat :=
  [22264, 39788, 118214, 167127, 33966, 78307, 31463, 16988, 59222, 167, 184256, 127380, 78203,
    8439, 173974, 64126, 175862, 140243, 25251, 34576, 193563, 61345, 90016, 158570, 44333, 22812,
    28067, 189719, 8267, 30938, 995, 22931, 24527, 96112, 178346, 120824, 115148, 78395, 184489,
    52523, 84494, 92309, 32233, 46099, 211254, 52745, 203467, 157337, 92473, 145664, 10391,
    121036, 35141, 103096, 54595, 77711, 174778, 251589, 233883, 41864, 233151, 187096]
private theorem eq15 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 7, -8) (1, 1, 0) c15 =
  m15 := by decide +kernel
private theorem sp15 : fastSparse 18 24 m15 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c16 : List Nat :=
  [118214, 17014, 78307, 120503, 63885, 89724, 25251, 173974, 64126, 141751, 125104, 194030,
    44333, 34580, 78810, 126800, 645, 84837, 90016, 147955, 19384, 61177, 28067, 8267, 30938, 995,
    22931, 24527, 91800, 96112, 178346, 120824, 65960, 183743, 9006, 117704, 78395, 51651, 180546,
    26469, 188826, 52523, 92309, 179237, 46099, 52745, 32583, 170583, 157337, 145664, 71572,
    109418, 20317, 10391, 35141, 159164, 74075, 54586, 103096, 183827, 77711, 204536, 76440,
    233151, 187096]
private theorem eq16 : m12 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 5, -8) (1, 1, 0) c16 =
  m16 := by decide +kernel
private theorem sp16 : fastSparse 18 24 m16 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c17 : List Nat :=
  [77893, 23953, 118214, 6863, 39788, 22321, 39830, 115036, 184554, 17014, 141091, 301, 50365,
    7000, 81323, 40985, 163988, 193200, 24085, 124867, 102091, 410, 97889, 127337, 59464, 78556,
    314, 84411, 65159, 184173, 29168, 28938, 43442, 125104, 78810, 184653, 42025, 64126, 86491,
    18199, 65960, 28644, 50583, 81054, 212457, 73148, 1385, 70950, 50899, 172742, 34580, 45048,
    120871, 141761, 188753, 59934, 18894, 30938, 91640, 22955, 73104, 84343, 244927, 65028, 51053,
    76928, 59418, 40539, 24523, 194030, 22902, 69200, 106734, 118261, 129368, 18085, 65064, 43819,
    150998, 162300, 98176, 79951, 203200, 108802, 137815, 86350, 91697, 203138, 51031, 107188,
    176777, 129817, 2711, 18557, 68494, 34826, 134558, 70903, 24741, 127726, 91800, 96112, 193647,
    9057, 158540, 9702, 145541, 112356, 46565, 121016, 91905, 248389, 78714, 184497, 87846, 3737,
    109106, 216078, 183165, 32583, 120437, 47131, 196888, 3849, 145665, 19384, 167395, 11446,
    39143, 35107, 10391, 10412, 70441, 151576, 115767, 107113, 32346, 81088, 79084, 169098,
    211320, 41015, 168901, 51651, 173720, 136617, 26469, 9735, 9248, 60488, 179451, 125642,
    235518, 45598, 117822, 242756, 138154, 106754, 142288, 185309, 46193, 216910, 245073, 71572,
    217113, 99638, 109418, 159164, 74075, 169084, 3593, 122247, 29769, 69260, 241546, 256624,
    115934, 210930, 159184, 90208, 223820, 256643, 130767, 103531, 251179, 185774, 129051, 190749,
    83380, 4871, 90458, 256608, 234207, 153381, 202517, 123588, 144177, 256659, 80426, 228536,
    139506, 104467, 68508, 48917, 178867, 6026, 226801, 256682, 243173, 111467, 248865, 211863,
    107548, 183476, 119143, 68932, 37598, 256703, 6451, 21602, 139641, 225000, 225009, 256708,
    172172, 210981, 249328, 178031, 83766, 173528, 256730, 133482, 76440, 205438, 149095, 187186]
private theorem eq17 : m1 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 1, -4) (1, 1, 0) c17 =
  m17 := by decide +kernel
private noncomputable def c18 : List Nat :=
  [167715, 33949, 29121, 22264, 30874, 63834, 72627, 65829, 71000, 135893, 149845, 22499, 25101,
    40250, 63971, 97629, 24077, 59299, 45006, 45090, 96215, 149220, 29479, 136060, 192253, 22686,
    44289, 173945, 22534, 24100, 7243, 118678, 34254, 175811, 200860, 208776, 214383, 79682,
    95893, 141751, 7679, 41344, 141777, 167224, 105865, 173695, 179042, 71197, 152137, 247485,
    147889, 175130, 102927, 226623, 185407, 35141, 45604, 128741, 125079, 207070, 115140, 29693,
    216268, 107586, 41390, 200895, 81578, 147860, 214386, 9189, 138073, 46728, 9902, 100452,
    115703, 86699, 175881, 35809, 230391, 100527, 141995, 18685, 205572, 54595, 12130, 241899,
    204536, 111274, 104357, 245401, 236126, 6050, 166251, 189673, 83880]
private theorem eq18 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 3, -8) (1, 1, 0) c18 =
  m18 := by decide +kernel
private theorem sp18 : fastSparse 18 24 m18 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c19 : List Nat :=
  [0, 167715, 29121, 30874, 63732, 22264, 59130, 72627, 127107, 65829, 163655, 59339, 25101,
    22534, 155718, 135868, 96215, 59299, 50443, 44289, 173945, 59791, 18359, 182931, 24247, 91617,
    184267, 128741, 190000, 214383, 63971, 79682, 141777, 29693, 175815, 200860, 173693, 146800,
    32108, 183675, 247485, 185407, 22686, 7243, 7279, 107586, 100802, 210728, 214386, 71197, 9189,
    170442, 138073, 108621, 119216, 100452, 134388, 147889, 175881, 230391, 130332, 32309, 141995,
    35143, 84764, 62016, 54595, 225728, 224041, 256751, 74755, 108359, 101313, 107704, 104299,
    117182, 236126, 219838, 173852, 161579, 189673, 111596, 37695, 211084, 186715]
private theorem eq19 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, 1, -8) (1, 1, 0) c19 =
  m19 := by decide +kernel
private theorem sp19 : fastSparse 18 24 m19 maskTab R03.flagTab = true := by decide +kernel
/-- Ordered certificate data `quadGeo2R03NegZ_c20` for the quad geo2r03neg z case. -/
noncomputable def quadGeo2R03NegZ_c20 : List Nat :=
  [70283, 31755, 0, 79682, 17076, 25251, 22534, 17367, 108846, 24077, 59791, 41344, 105865, 52474,
    45006, 71439, 184968, 92040, 78922, 102927, 64582, 77428, 62068, 109546, 115679, 60725, 52384,
    102660, 103921, 197135, 204536, 131658, 247390]
private theorem eq20 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 3, -8) (1, 1, 0) quadGeo2R03NegZ_c20 =
  m20 := by decide +kernel
private theorem sp20 : fastSparse 18 24 m20 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c21 : List Nat :=
  [31755, 0, 127107, 59130, 63732, 23968, 95829, 163655, 22534, 22686, 24077, 194722, 17076,
    107933, 59791, 7840, 17796, 91617, 25101, 124845, 60123, 63971, 45604, 45006, 108846, 121916,
    7279, 26384, 107586, 41166, 73182, 142109, 45418, 183675, 170442, 108621, 120824, 173695,
    41371, 195462, 78922, 52474, 214386, 38946, 194065, 9846, 119216, 60546, 247485, 61722, 92758,
    32309, 107794, 114582, 118749, 82463, 82487, 84764, 113493, 77428, 62068, 77474, 39318, 52384,
    142075, 191133, 131658, 37339, 197934, 211665, 161385, 104299, 245360, 206382, 29061, 235087,
    233569, 72224, 111596, 177919]
private theorem eq21 : m17 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, 1, -8) (1, 1, 0) c21 =
  m21 := by decide +kernel
private theorem sp21 : fastSparse 18 24 m21 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c22c0 : List Nat :=
  [63732, 67957, 6809, 22210, 39788, 97485, 22253, 179073, 23953, 95829, 28426, 221316, 50394,
    22686, 127107, 25139, 17296, 76887, 44253, 312, 29372, 44425, 135868, 28438, 102077, 78556,
    97889, 97835, 59418, 120516, 127337, 76911, 59372, 17076, 7104, 17190, 45115, 69405, 118296,
    45604, 66268, 31500, 96112, 137815, 45274, 91697, 90892, 25265, 17461, 79701, 100767, 91592,
    17796, 25582, 40539, 1103, 29479, 180730, 22515, 225268, 163924, 120615, 125079, 120871, 1385,
    174434, 78001, 24523, 129314, 1269, 137767, 756, 168901, 136749, 129366, 234077, 140327,
    91617, 8365, 194722, 188753, 201286, 7830, 77007, 73148, 34479, 97978, 137780, 184726, 98761,
    73031, 44913, 68010, 173695, 44717, 29536, 105828, 33687, 195333, 69010, 125468, 180815,
    60893, 193648, 214386, 101642, 38946, 2329, 71402, 173720, 102222, 2147, 136615, 107259,
    73508, 64403, 32428, 19134, 2238, 100847, 41249, 98176, 150936, 9189, 25674, 120431, 227435,
    155409, 160086, 147612, 172840, 45568, 136326, 23262, 129817, 194656, 18452, 182352, 91947,
    200089, 146839, 121274, 32108, 138038, 183675, 100190, 138073, 197800, 138111, 189269, 213143,
    30002, 52544, 149899, 162766, 9866, 28963, 52193, 192408, 84913, 134558, 11113, 243792, 88081,
    136634, 10079, 70903, 52791, 32583, 157317, 101229, 216910, 160102, 130332, 8644, 66685,
    42200, 85852, 8676, 214457, 160323, 51651, 150926, 66168, 51700, 2803, 23304, 222654, 194065,
    184908, 84678, 170402, 96184, 198334, 170722, 73554, 247485, 142288, 26636, 179203, 87842,
    61722, 185036, 77383, 129671, 130032, 183806, 213054, 119754, 47110, 108976, 46285, 145665,
    74331, 101835, 32309, 66529, 114578, 196984, 10391, 53193, 84764, 102584, 107113, 243722,
    26933, 47199, 102008, 213015, 31594, 222534, 76947, 2791, 217097, 8795, 174456, 188565,
    119216, 81760, 129646, 92394, 29801, 86639, 170736, 46801, 138406, 81810, 184497, 164731,
    119739, 61113, 170497, 47392, 87825, 79654, 80969, 46193, 154739, 175881, 187452, 170595,
    32612, 209873, 39143, 165054, 11965, 175902, 108112, 180976, 90117, 185252, 9581, 4042, 3593,
    53442, 208834, 157398, 77474, 52384, 122247, 142075, 82638, 136577, 81742, 32153, 81208,
    10970, 176874, 40095, 42691, 66192, 150006, 217113, 173193, 192450, 200225, 184327, 256343,
    127142, 213057, 122397, 29769, 206340, 147460, 82665, 115827, 142422, 256756, 155256, 198941,
    115930, 225728, 77530, 198997, 12383, 178524, 103319, 229721, 74614, 180044, 256783, 256790,
    168480, 4226, 135036, 256803, 235899, 79166, 256603, 125887, 39334, 40688, 235912, 256643,
    195709, 55074, 181146, 109926, 162996, 227540, 145812, 209653, 247495, 156005, 242055, 71869,
    106866, 222561, 67215, 256825, 55342, 4781, 247853, 100322, 28841, 247605, 20953, 110451,
    108271, 205756, 230794, 204425, 228917, 79288, 5155, 131262, 256845, 230750, 231961, 193371,
    236043, 256859, 48073, 157917, 67342, 5262, 216088, 207837, 222944, 116696, 179587, 256870,
    233435, 247365, 240535, 101313, 56109, 14015, 100588, 30354, 32878, 225076, 137586, 196122,
    56312, 110926, 153225, 216461, 209973, 202470, 21386, 14286, 72078, 94077, 68737, 215784,
    213759, 252082, 139367, 212963, 77741, 131778, 104182, 80276, 197934, 14519, 123499, 171775,
    120261, 211665, 161385, 123614, 62797, 179605, 178841, 144247, 62942, 209725, 171809, 247534,
    104467, 214587, 181688, 243004, 48917, 29061, 178877, 244504, 163235, 72177, 235087, 244902,
    101445, 246760, 256682, 243173, 215899, 149671, 173852, 199598]
private theorem eq22c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1, 0)
  c22c0 = m22c0 := by decide +kernel
private noncomputable def c22c450 : List Nat :=
  [49143, 119143, 126318, 205011, 218324, 108746, 243366, 228662, 195248, 94807, 6429, 6451,
    256893, 253764, 166405, 29076, 153824, 57339, 63317, 228677, 124050, 186715, 256898, 49156,
    250264, 177919, 15577, 95058, 253568, 155641, 237195, 83682, 245016, 76140, 189575, 141616,
    247552, 249315, 210981, 199849, 218157, 178042, 87152, 154380, 49717, 149734, 49728, 76293,
    133482, 135729, 186976, 124203, 49873, 128500, 230291, 196674, 245033, 247659, 135780, 231647,
    89180, 16287, 208533, 205438, 250019, 149095, 128553, 76504, 58674, 128570, 22031, 208641,
    89484, 233911, 16652, 84065, 218512, 145364, 180514, 192175, 160295, 76816, 178261, 242224,
    226303, 238517, 230671]
private theorem eq22c450 : m22c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1,
  0) c22c450 = m22 := by decide +kernel
private theorem eq22 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -1, -2) (1, 1, 0)
  (c22c0 ++ c22c450) = m22 := (fastChain eq22c0 eq22c450)
private noncomputable def c23 : List Nat :=
  [27932, 6863, 25023, 77893, 63794, 44137, 95799, 115036, 117521, 50409, 28511, 31300, 72627,
    127364, 65829, 25101, 163655, 7000, 50297, 63971, 184554, 301, 72669, 79682, 31212, 17274,
    170018, 59339, 178296, 68333, 16888, 29572, 482, 81437, 50443, 33986, 38554, 22534, 59299,
    1331, 1357, 18195, 86064, 78810, 155718, 184173, 42025, 170081, 203120, 39851, 72762, 45124,
    1243, 7279, 118680, 114302, 184689, 100404, 213122, 81138, 207070, 184661, 189150, 233188,
    65028, 125039, 183223, 1368, 84630, 41015, 141245, 17873, 137747, 164144, 26384, 81152,
    247470, 65909, 208778, 128780, 101625, 81323, 64073, 1178, 182931, 179949, 162782, 189794,
    198285, 108621, 34125, 64126, 78632, 51247, 216268, 170147, 151846, 212316, 46613, 207407,
    86549, 28936, 30938, 18251, 64281, 91800, 60330, 72429, 25309, 175815, 61361, 81179, 45460,
    46728, 246329, 45598, 32167, 238997, 77329, 78858, 115393, 107958, 196888, 26822, 100873,
    18177, 24303, 73104, 129261, 22858, 193580, 146800, 51909, 221335, 117704, 87749, 201139,
    119863, 84559, 195462, 91873, 99397, 99483, 214383, 106734, 160269, 19831, 32135, 147591,
    89784, 174270, 42661, 152013, 9831, 176859, 241222, 11068, 86087, 176283, 26720, 11215, 47073,
    42517, 90948, 230391, 53936, 141995, 217407, 2518, 182463, 88010, 101857, 11807, 95973,
    125104, 44835, 65960, 29621, 18932, 225676, 176647, 220849, 60404, 26469, 60917, 154656,
    209320, 45834, 45437, 105944, 102242, 176671, 8977, 98291, 178420, 101111, 32483, 89898,
    115526, 222415, 165018, 102851, 82330, 92749, 102446, 118513, 11917, 20240, 3773, 184316,
    89991, 245073, 106069, 29273, 66525, 43707, 66116, 11446, 61969, 69360, 185208, 39187, 35143,
    128851, 106803, 53389, 2566, 54300, 79084, 80074, 35696, 108081, 141125, 20469, 244048,
    185514, 165173, 219354, 88528, 214935, 171399, 42941, 193938, 196073, 256922, 93967, 123134,
    111048, 244353, 48397, 171677, 256942, 228540, 246678, 244401, 256951, 248338, 5909, 70029,
    132329, 112782, 166266, 132506, 75800, 243755, 107548, 104845, 70042, 37695, 181876, 124106,
    218529, 27703, 105088, 239093, 98087, 250673, 135621, 133244, 159329, 57844, 191831, 166637,
    197683, 58095, 105693, 256968, 154518, 244037]
private theorem eq23 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -1, -4) (1, 1, 0) c23
  = m23 := by decide +kernel
private noncomputable def c24 : List Nat :=
  [167715, 39795, 22264, 33949, 70295, 30874, 16838, 59130, 40250, 25119, 262, 59315, 44289,
    135893, 50899, 72993, 22560, 7648, 25697, 45170, 118224, 70666, 167729, 61278, 99312, 198842,
    29121, 63823, 84411, 65014, 17633, 156598, 157204, 200860, 66070, 68450, 97508, 152129, 92409,
    52931, 181003, 173945, 187736, 34347, 189830, 46607, 60532, 26066, 92662, 69231, 150954, 3790,
    99620, 130203, 88205, 62016, 11631, 99730, 86027, 85278, 139344, 117182, 43188, 166354,
    215943]
private theorem eq24 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, -1, -8) (1, 1, 0) c24
  = m24 := by decide +kernel
private theorem sp24 : fastSparse 18 24 m24 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c25 : List Nat :=
  [0, 44104, 39795, 44124, 22264, 22321, 124867, 40250, 44289, 283, 163988, 44974, 25923, 70666,
    17014, 63935, 212449, 40502, 63823, 65014, 96215, 45170, 25715, 17633, 180109, 157204, 18287,
    66070, 68450, 8295, 108942, 3007, 185103, 80878, 9218, 47120, 135893, 33601, 86048, 25463,
    28667, 51065, 41166, 108045, 46607, 69231, 92706, 92409, 3790, 97613, 198842, 138256, 109194,
    10821, 85278, 247146, 107704, 186494, 229263, 27572, 166354, 128472]
private theorem eq25 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, -3, -8) (1, 1, 0) c25
  = m25 := by decide +kernel
private theorem sp25 : fastSparse 18 24 m25 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c26 : List Nat :=
  [0, 167715, 22264, 70295, 40765, 59130, 25119, 22493, 141091, 28392, 40250, 44289, 262, 22321,
    17014, 50899, 72993, 7648, 118224, 167729, 59464, 200860, 207347, 84411, 61278, 1074, 96215,
    59717, 162300, 210728, 170442, 92890, 29121, 163988, 173945, 135893, 34347, 28667, 190037,
    152129, 134700, 19934, 189612, 69231, 92409, 152155, 100516, 35107, 70441, 4420, 85278,
    144511, 72224, 225000]
private theorem eq26 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, -1, -8) (1, 1, 0) c26
  = m26 := by decide +kernel
private theorem sp26 : fastSparse 18 24 m26 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c27 : List Nat :=
  [0, 23968, 22264, 40765, 70295, 59130, 187296, 22321, 22493, 283, 17014, 124867, 163988, 70307,
    167818, 59717, 63935, 1074, 7840, 68450, 124845, 18889, 86048, 34347, 25923, 25715, 51065,
    193562, 18287, 190037, 3007, 170442, 9218, 121916, 47120, 107794, 152155, 59295, 33601, 28667,
    50981, 8295, 41166, 149347, 46607, 134700, 189612, 204073, 3790, 19447, 181003, 88205, 138256,
    109194, 71715, 109883, 130767, 107704, 186494, 166354, 72224, 215943, 111596]
private theorem eq27 : m23 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, -3, -8) (1, 1, 0) c27
  = m27 := by decide +kernel
private theorem sp27 : fastSparse 18 24 m27 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c28 : List Nat :=
  [0, 6863, 59130, 22321, 44137, 77893, 115036, 22493, 145448, 126892, 39830, 50297, 17014, 65829,
    63971, 31208, 184554, 188254, 287, 301, 70307, 163655, 178296, 167818, 68986, 59170, 7000,
    17274, 68333, 137409, 193207, 50443, 59339, 72669, 184267, 163988, 40873, 33601, 28072, 81337,
    28936, 81439, 141245, 96215, 25463, 182931, 164077, 7279, 184689, 18195, 23170, 189150, 63935,
    18889, 81138, 179949, 150468, 125039, 41166, 22534, 78748, 81487, 618, 28667, 184661, 137747,
    65028, 68450, 26384, 16888, 140244, 59295, 108800, 1331, 25923, 84630, 180109, 69107, 193562,
    175815, 164144, 146814, 108621, 71055, 45124, 1357, 45170, 213122, 162782, 50981, 793, 862,
    8295, 189588, 46609, 80878, 183223, 41224, 64073, 86039, 86048, 18251, 78632, 129261, 100404,
    51065, 194030, 18287, 170147, 189874, 120884, 61361, 19667, 212316, 52053, 192498, 170442,
    18177, 134430, 34125, 46398, 45204, 141210, 22858, 25715, 29621, 51909, 43585, 200145, 60802,
    1981, 32093, 3007, 99483, 46490, 167765, 214383, 108045, 163723, 106734, 207409, 193246,
    82290, 107958, 11215, 47120, 179540, 97613, 107794, 141995, 69632, 32654, 35143, 45228, 1178,
    7312, 1793, 225676, 184862, 127733, 125224, 195462, 125541, 106680, 46607, 9218, 9831, 101026,
    9372, 176859, 114397, 10953, 47384, 233061, 82267, 92631, 11068, 115393, 3152, 138469, 157307,
    86087, 3750, 73860, 26720, 92706, 118513, 11917, 170582, 90950, 230391, 202037, 115596,
    183568, 39948, 11446, 217405, 248984, 10412, 19447, 181003, 82449, 182463, 100873, 35581,
    93376, 198842, 106803, 138256, 53389, 92507, 2581, 10743, 53463, 130247, 109194, 10821, 62159,
    256982, 103257, 193772, 185514, 165173, 210129, 251045, 4285, 179385, 219354, 88501, 12628,
    193843, 214935, 142703, 225802, 55355, 71922, 29298, 119463, 99817, 201422, 256994, 224688,
    116883, 48472, 246678, 244401, 163313, 236134, 132150, 14985, 186494, 70029, 132369, 166266,
    248874, 215395, 30585, 27572, 166354, 104845, 135561, 108644, 72224, 208323, 111596, 243810,
    124106, 244464, 49206, 218529, 105088, 218044]
private theorem eq28 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -3, -4) (1, 1, 0) c28
  = m28 := by decide +kernel
private noncomputable def c29 : List Nat :=
  [44104, 39795, 44124, 31300, 25023, 50409, 28511, 124867, 117521, 63794, 40250, 72627, 25101,
    114175, 79682, 1368, 150481, 179106, 114302, 70666, 63823, 24170, 59150, 124845, 65014, 30938,
    44974, 41015, 17633, 157204, 108942, 137557, 185103, 207407, 40502, 29572, 1032, 64126, 38723,
    65960, 7840, 66070, 84559, 204005, 77317, 222415, 3190, 69231, 136905, 92409, 116004, 111048,
    256951, 132506, 137235]
private theorem eq29 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, -5, -8) (1, 1, 0) c29
  = m29 := by decide +kernel
private theorem sp29 : fastSparse 18 24 m29 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c30 : List Nat := [6798]
private theorem eq30 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (7, -7, -8) (1, 1, 0) c30
  = m30 := by decide +kernel
private theorem sp30 : fastSparse 18 24 m30 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c31 : List Nat :=
  [23968, 187296, 31300, 50409, 25023, 124867, 63794, 158461, 225597, 170018, 45762, 114175,
    124845, 164015, 64126, 25101, 30938, 1074, 41015, 496, 38501, 50525, 73104, 34347, 86350,
    164240, 44694, 66761, 207407, 152155, 92870, 59299, 29572, 1032, 44974, 91800, 65960, 7840,
    60070, 193580, 220849, 78949, 77317, 204073, 170543, 231777, 159164, 39220, 234675, 74075,
    78381, 209302, 94241, 206373, 256951, 117196, 176454, 238559, 238487, 246771, 212062, 257022]
private theorem eq31 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, -5, -8) (1, 1, 0) c31
  = m31 := by decide +kernel
private theorem sp31 : fastSparse 18 24 m31 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c32 : List Nat :=
  [31755, 39795, 44124, 31300, 63786, 225597, 45762, 158461, 91557, 67975, 6982, 50475, 1074,
    73105, 24170, 45450, 448, 60036, 96010, 1032, 71109, 86350, 496, 44694, 194484, 66761, 65159,
    7840, 60070, 234016, 188307, 179483, 149347, 204073, 71572, 240253, 190219, 78381, 190897,
    216485, 94241, 247586, 149656, 231545, 238487, 257020, 169281]
private theorem eq32 : m28 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (5, -7, -8) (1, 1, 0) c32
  = m32 := by decide +kernel
private theorem sp32 : fastSparse 18 24 m32 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c33 : List Nat :=
  [0, 23968, 6863, 187296, 59130, 70295, 22321, 63794, 95799, 77893, 115036, 126892, 22493, 17014,
    114175, 283, 39830, 31212, 163655, 301, 127364, 63971, 196, 124867, 184554, 163988, 17029,
    124845, 72669, 164103, 70594, 170018, 182931, 7279, 81138, 596, 70950, 59791, 28936, 213122,
    91557, 201864, 1074, 50899, 29415, 18085, 216243, 65028, 59717, 18195, 86491, 28667, 137747,
    189794, 170147, 108621, 121916, 64126, 41015, 7840, 72419, 162782, 50981, 182254, 170442,
    170322, 9218, 64073, 72762, 30938, 24497, 172810, 45124, 78810, 184649, 73104, 34347, 193078,
    99483, 226635, 120437, 64273, 91800, 25923, 65960, 194030, 51053, 18966, 201139, 190037,
    45437, 91905, 106734, 189612, 107794, 19384, 43707, 118749, 88010, 71715, 69260, 29532, 45204,
    7243, 86350, 121116, 1793, 1981, 172855, 26469, 9831, 178420, 212320, 73403, 176859, 165018,
    216078, 115407, 82283, 204073, 115727, 71572, 107326, 100516, 11446, 40155, 88151, 70441,
    32669, 88205, 82487, 39220, 71667, 138247, 128888, 47633, 53389, 10743, 20437, 4089, 90746,
    256624, 257027, 219352, 213396, 177062, 228860, 36094, 130767, 214935, 257053, 103531, 197828,
    225833, 56025, 21036, 99819, 191133, 244353, 111091, 139385, 245993, 202517, 68911, 107704,
    153427, 94241, 80361, 140852, 244401, 163313, 94463, 14985, 178921, 212260, 97145, 111467,
    228996, 215395, 123739, 243755, 107548, 72224, 111596, 112821, 256489, 94961, 257022, 257063,
    239093]
private theorem eq33 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -1, -4) (1, 1, 0) c33
  = m33 := by decide +kernel
private noncomputable def c34 : List Nat :=
  [27932, 118214, 65829, 44137, 72627, 50297, 155718, 25023, 7000, 86064, 34125, 42025, 79682,
    167729, 50443, 22534, 17960, 84630, 114302, 79951, 59339, 59464, 65159, 61278, 81437, 118224,
    26384, 9202, 68333, 212457, 60330, 189150, 207407, 84411, 108802, 1331, 42069, 100377, 164144,
    207347, 61361, 212316, 138555, 141995, 24085, 50409, 25101, 72647, 184689, 175815, 146800,
    18932, 225676, 99397, 60917, 19934, 130006, 11068, 92411, 47073, 196888, 230391, 130203,
    26822, 127911, 217407, 11515, 115767, 35143, 100884, 80074, 11807, 253026, 88528, 108359,
    48758, 246678, 248338, 132329, 155696, 37695, 124106, 27703]
private theorem eq34 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -1, -8) (1, 1, 0) c34
  = m34 := by decide +kernel
private theorem sp34 : fastSparse 18 24 m34 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c35 : List Nat :=
  [70307, 6982, 225597, 65829, 50297, 44137, 158461, 7000, 178296, 50443, 42025, 17274, 41166,
    59339, 22534, 84630, 146814, 72995, 63935, 25463, 125039, 45798, 167818, 86048, 81437, 1331,
    60330, 183743, 26384, 46613, 207407, 50409, 59295, 33601, 108800, 100404, 193562, 189150,
    164144, 44694, 81753, 61361, 99397, 3007, 174614, 167765, 214375, 170450, 163723, 35143,
    59299, 68333, 78748, 41224, 193580, 175815, 862, 8295, 18932, 162958, 169552, 212316, 149347,
    101026, 10953, 78949, 54350, 11068, 109113, 20240, 230391, 26822, 127911, 217407, 19447,
    11515, 82449, 106803, 78381, 109194, 193772, 12628, 88528, 225802, 108359, 171744, 149574,
    246678, 256951, 70029, 132329, 227788, 166266, 124106, 154079, 49206]
private theorem eq35 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -3, -8) (1, 1, 0) c35
  = m35 := by decide +kernel
private theorem sp35 : fastSparse 18 24 m35 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c36 : List Nat :=
  [31755, 118214, 27932, 225597, 50297, 50583, 7000, 6982, 42025, 158461, 41166, 38561, 81437,
    91640, 25459, 60330, 100377, 26384, 45798, 79951, 80698, 61278, 50409, 448, 50486, 102091,
    212457, 17960, 108802, 42077, 22902, 44694, 174614, 207407, 72647, 40989, 29168, 65159, 41224,
    22955, 212316, 78949, 130006, 52701, 47062, 47073, 69591, 196888, 130203, 127911, 217407,
    250926, 82449, 115767, 100884, 113493, 77428, 10821, 171688, 111153, 256422, 206382, 196264,
    132329, 256703, 27703]
private theorem eq36 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -1, -8) (1, 1, 0) c36
  = m36 := by decide +kernel
private theorem sp36 : fastSparse 18 24 m36 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c37 : List Nat :=
  [6905, 6982, 225597, 44137, 50583, 158461, 34033, 42336, 120538, 80698, 17274, 68076, 164015,
    102103, 41166, 84630, 16888, 448, 86048, 25463, 194709, 45798, 79951, 63935, 167818, 34125,
    193562, 44694, 9202, 167765, 102091, 33601, 183223, 7779, 100404, 147556, 193580, 235457,
    189150, 862, 174614, 167925, 215979, 59170, 65159, 41224, 129261, 22902, 60336, 61315, 197766,
    162958, 169552, 92040, 78922, 25661, 107770, 107216, 192388, 77261, 10953, 78949, 54350,
    130006, 11068, 11211, 118513, 121448, 69591, 230391, 113886, 127911, 256243, 19447, 250926,
    82449, 115767, 10821, 134950, 130381, 181247, 27176, 178830, 206382, 246678, 196264, 70029,
    246746, 57421, 154047]
private theorem eq37 : m33 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -3, -8) (1, 1, 0) c37
  = m37 := by decide +kernel
private theorem sp37 : fastSparse 18 24 m37 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c38 : List Nat :=
  [0, 23968, 187296, 59130, 70295, 22321, 44137, 22493, 115036, 124867, 17014, 31212, 39830, 287,
    68978, 70307, 188254, 6982, 301, 120538, 163988, 158461, 163655, 225597, 16888, 59170, 34033,
    34057, 34289, 196, 448, 124845, 33601, 182931, 7279, 164103, 596, 102103, 167818, 17274,
    91557, 201864, 63935, 120328, 50525, 81337, 72453, 44557, 59717, 164015, 17029, 18889, 60036,
    213122, 189150, 22426, 183223, 28936, 34347, 84630, 28471, 51428, 125039, 72995, 194709,
    41166, 28072, 64065, 108800, 184649, 60277, 73104, 60070, 147556, 28696, 121916, 1074, 86048,
    91800, 25463, 25715, 28667, 38654, 193562, 50981, 137745, 44694, 45798, 108621, 9218, 78748,
    42383, 45124, 86350, 25923, 100404, 65960, 7840, 7312, 862, 1620, 99483, 174614, 41224, 45204,
    129261, 1178, 141210, 60336, 120884, 87682, 164388, 197766, 170442, 167765, 154675, 60993,
    149347, 107216, 54350, 11068, 115393, 82298, 69309, 41411, 11211, 120437, 214597, 121448,
    184316, 47120, 152155, 52372, 78381, 183039, 172810, 188307, 86509, 81753, 168443, 61361,
    127733, 201313, 195458, 79910, 9096, 200168, 179483, 129876, 169060, 66740, 66761, 213099,
    106680, 192388, 101026, 10953, 78949, 73427, 26656, 193246, 193701, 138469, 134562, 61749,
    10158, 204073, 118513, 115727, 73927, 90948, 196945, 73965, 230391, 168473, 113886, 107794,
    142204, 217407, 88151, 82057, 19447, 82449, 108673, 82485, 214754, 39220, 53389, 10711, 92507,
    209302, 53463, 92535, 109194, 32758, 71715, 90746, 10821, 54647, 103207, 115958, 256982,
    243229, 257073, 192705, 88501, 228860, 213546, 130767, 116320, 207666, 203371, 36734, 5189,
    143484, 159650, 99817, 234131, 99879, 224688, 111091, 48472, 221731, 100237, 216596, 94241,
    178830, 140852, 230537, 246678, 163313, 14985, 70029, 97145, 215395, 30585, 104632, 238559,
    94768, 6352, 111596, 238487, 57421, 154047, 257022, 175740, 105088]
private theorem eq38 : m22 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -3, -4) (1, 1, 0) c38
  = m38 := by decide +kernel
private noncomputable def c39 : List Nat :=
  [6863, 77893, 95799, 114175, 63794, 126892, 7000, 40873, 81138, 178296, 63971, 146814, 170018,
    50443, 72669, 18195, 184689, 1331, 41015, 8295, 170322, 163723, 80878, 65829, 59339, 72762,
    51065, 164144, 65028, 68450, 170147, 26384, 201139, 190037, 170450, 46609, 68333, 34125,
    29532, 162782, 175815, 1981, 32093, 3007, 214383, 46607, 106734, 176859, 92631, 3750, 137433,
    11917, 170582, 3403, 71572, 107326, 11446, 40155, 88205, 106803, 130247, 193772, 12628,
    214935, 225802, 256994, 244401, 132150, 212260, 166266, 228996, 124106, 154079, 244464, 49206,
    218529, 218044]
private theorem eq39 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -5, -8) (1, 1, 0) c39
  = m39 := by decide +kernel
private theorem sp39 : fastSparse 18 24 m39 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c40 : List Nat :=
  [31755, 44116, 39814, 63786, 63971, 7000, 81138, 77893, 137409, 140244, 81323, 50475, 24162,
    146814, 70667, 50443, 18195, 120633, 26384, 80878, 72669, 86039, 23170, 50871, 188299, 68450,
    170147, 8295, 52053, 170450, 163723, 163108, 46609, 137433, 136253, 68333, 65159, 101983,
    34125, 71109, 45228, 91676, 84461, 179431, 19667, 32093, 45680, 3007, 46490, 214383, 175942,
    88072, 82267, 92631, 11832, 114416, 3141, 73626, 170582, 3403, 107823, 11446, 180012, 187900,
    218843, 234248, 212260, 248874, 218975, 186548, 208323, 196386, 244464, 218529]
private theorem eq40 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (3, -7, -8) (1, 1, 0) c40
  = m40 := by decide +kernel
private theorem sp40 : fastSparse 18 24 m40 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c41 : List Nat :=
  [6863, 39814, 77893, 124863, 95799, 63794, 167790, 63971, 80698, 70667, 229764, 170018, 72669,
    81138, 50899, 120633, 65028, 170322, 79951, 72762, 29532, 50871, 170147, 51053, 190037,
    182254, 68076, 65159, 101983, 71053, 18043, 118428, 84461, 70950, 235457, 188299, 22902,
    151899, 89757, 193078, 92040, 167925, 225682, 163108, 176859, 71572, 107326, 11446, 40155,
    88205, 115767, 88243, 130381, 224016, 36094, 143992, 226790, 196264, 117177, 94463, 6276,
    196386, 244464]
private theorem eq41 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -5, -8) (1, 1, 0) c41
  = m41 := by decide +kernel
private theorem sp41 : fastSparse 18 24 m41 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c42 : List Nat :=
  [31755, 22284, 22231, 39814, 124863, 31771, 137409, 167790, 127364, 70667, 50475, 170096, 24162,
    31245, 91676, 7412, 18113, 26384, 190037, 170322, 140244, 173972, 27983, 50871, 120633,
    188299, 170147, 99356, 170450, 163723, 163108, 25169, 25251, 60220, 46398, 118428, 84461,
    51984, 194212, 46490, 175942, 88072, 92631, 114416, 213174, 3141, 137433, 170582, 3403,
    107823, 180012, 187900, 88205, 82076, 48178, 143992, 117177, 6276, 253530, 184377, 196386,
    244464, 218529, 246850]
private theorem eq42 : m38 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (1, -7, -8) (1, 1, 0) c42
  = m42 := by decide +kernel
private theorem sp42 : fastSparse 18 24 m42 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c43c0 : List Nat :=
  [0, 67957, 23968, 118214, 97487, 33966, 25119, 6907, 145448, 127105, 24085, 135868, 108756,
    25101, 168889, 91512, 22671, 40250, 225593, 167185, 193200, 24077, 312, 33986, 40989, 127337,
    25251, 17076, 7104, 27967, 482, 40525, 120328, 17190, 212457, 28049, 108791, 96134, 129274,
    70950, 43915, 7413, 40945, 24527, 45229, 184653, 42077, 43415, 107933, 17549, 64126, 91640,
    34057, 115134, 50583, 180200, 108846, 41224, 17960, 43442, 18220, 18898, 8267, 30938, 173974,
    64281, 22955, 45204, 129368, 45171, 1269, 34479, 51146, 188753, 34559, 60127, 107586, 7779,
    128793, 129404, 22902, 182987, 51480, 40539, 24537, 193580, 29168, 229785, 43819, 183743,
    41166, 120824, 66056, 18267, 24135, 95929, 71053, 86491, 45274, 91697, 18441, 9057, 81168,
    61446, 92040, 2982, 129436, 228183, 34580, 184863, 218595, 9673, 180546, 193647, 102356,
    218678, 200172, 9702, 169892, 113612, 18557, 51740, 170434, 79951, 184908, 28543, 46606,
    160341, 195499, 9218, 9006, 103016, 129819, 8478, 118775, 193078, 60391, 179430, 200089,
    45657, 2157, 142109, 101642, 52053, 45418, 100190, 100797, 29993, 79803, 151213, 8457, 121720,
    121755, 45284, 213212, 190037, 112859, 214386, 107721, 164545, 107729, 114373, 98291, 101652,
    212320, 200930, 19311, 69497, 117822, 61594, 77267, 69518, 47427, 3737, 109106, 102851,
    183807, 97658, 100511, 71572, 180901, 61866, 40155, 71610, 130080, 100886, 234101, 182350,
    151760, 99751, 68203, 211310, 77428, 127469, 20454, 142154, 46099, 25823, 178416, 77261,
    115515, 220621, 30027, 170722, 10931, 130177, 86655, 114408, 138154, 31005, 112485, 81810,
    106754, 170497, 130006, 109250, 113396, 52701, 114416, 46897, 69311, 200117, 92680, 114518,
    96311, 66449, 238676, 129671, 187848, 73903, 11263, 98357, 47150, 90950, 196944, 52851, 92827,
    52918, 217113, 61177, 195568, 61884, 11446, 71588, 10383, 53073, 187395, 164878, 61196,
    128851, 114236, 151273, 239726, 4036, 169084, 226450, 32346, 19548, 39954, 65308, 20424,
    10795, 176760, 195585, 108212, 176859, 61137, 61743, 179263, 119566, 151228, 134599, 10158,
    52791, 179524, 23492, 136943, 19374, 101835, 52969, 107821, 66116, 180138, 11361, 187861,
    2514, 91471, 226623, 10644, 163134, 100195, 12082, 125871, 92535, 119939, 147456, 219244,
    256624, 91390, 244048, 228257, 130421, 12290, 190399, 219264, 229147, 85196, 242819, 35919,
    118849, 138622, 178531, 210930, 159184, 120465, 250788, 71813, 254868, 213398, 207490, 85261,
    253036, 152428, 82946, 257091, 130767, 233085, 71869, 224105, 252485, 20567, 148197, 152521,
    13092, 183135, 148262, 207132, 257116, 122679, 150162, 158629, 4871, 131026, 36639, 249495,
    217730, 155269, 257125, 99779, 211365, 108229, 171343, 171375, 221648, 202371, 181418, 21007,
    131180, 131213, 5119, 244308, 241078, 181515, 131356, 224350, 77711, 28859, 216092, 108337,
    42864, 246251, 236544, 67387, 257145, 191050, 204544, 42981, 131491, 234507, 37010, 21234,
    206596, 159967, 257159, 198002, 175199, 237256, 163559, 14176, 241679, 110974, 223048, 203117,
    62675, 131658, 113093, 30419, 78268, 131693, 131731, 252082, 30477, 221081, 203279, 48558,
    116995, 230004, 139418, 5757, 111153, 72120, 123588, 75455, 94226, 48749, 113117, 245360,
    80426, 257170, 227245, 187556, 151420, 220390, 48797, 226738, 206382, 257192, 194557, 226028,
    178885, 80590, 104585, 161531, 219853, 132329, 37453, 94524, 208184, 49040, 144353, 257211,
    154937, 248865, 171930, 226860, 249695, 226868, 211863, 68932, 94658]
private theorem eq43c0 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1, 0)
  c43c0 = m43c0 := by decide +kernel
private noncomputable def c43c450 : List Nat :=
  [37598, 183652, 37639, 230196, 245060, 239805, 202669, 233980, 238499, 253537, 172105, 94926,
    21656, 118644, 250268, 256708, 124153, 172172, 257227, 95030, 27703, 167649, 63397, 257246]
private theorem eq43c450 : m43c0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1,
  0) c43c450 = m43 := by decide +kernel
private theorem eq43 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 1, -2) (1, 1, 0)
  (c43c0 ++ c43c450) = m43 := (fastChain eq43c0 eq43c450)
private noncomputable def c44 : List Nat :=
  [70283, 70295, 27932, 25023, 77893, 22210, 115036, 167127, 16988, 50305, 50297, 127364, 68972,
    22321, 63885, 50409, 22709, 63802, 59222, 167729, 170018, 44541, 76911, 137679, 50525, 28392,
    44333, 50694, 645, 22615, 137711, 72659, 59464, 25059, 102091, 146646, 158897, 72429, 78546,
    40459, 24156, 59404, 995, 22931, 18085, 102199, 64026, 61264, 200876, 136060, 65064, 25949,
    40627, 121775, 184489, 77048, 108802, 45006, 164195, 178346, 69107, 225676, 9032, 121122,
    78395, 117801, 207100, 99397, 138316, 194495, 136617, 107672, 118284, 7629, 86072, 86350,
    1385, 121742, 51972, 64216, 184970, 77037, 157317, 157337, 122085, 81088, 109546, 115679,
    59418, 118296, 18894, 101983, 184689, 18199, 24505, 72918, 96225, 84461, 220851, 201139,
    117618, 19903, 119218, 19934, 66428, 86631, 52604, 102749, 87825, 183165, 46193, 86697, 88095,
    52745, 106424, 53787, 109005, 146852, 106065, 184073, 81994, 195562, 23533, 18685, 39118,
    185254, 160452, 74075, 65575, 108054, 93423, 158595, 10606, 10619, 71667, 195360, 90170,
    88257, 3613, 23599, 126990, 169111, 115822, 193740, 185445, 234888, 187980, 115876, 130381,
    182528, 156456, 4218, 136391, 36221, 249484, 152557, 246434, 218778, 194515, 193493, 36603,
    74880, 152817, 203371, 201032, 93703, 5285, 79339, 42917, 101341, 103921, 174778, 159684,
    147133, 62653, 191147, 62690, 215850, 111138, 240651, 153381, 94192, 211659, 153402]
private theorem eq44 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 3, -4) (1, 1, 0) c44
  = m44 := by decide +kernel
private noncomputable def c45 : List Nat :=
  [167715, 63834, 22292, 71000, 33541, 43401, 167, 31463, 183, 159, 72647, 188732, 79460, 30881,
    44289, 102077, 24100, 164076, 188277, 25164, 78334, 70706, 28938, 71024, 78203, 140243, 22812,
    28067, 59973, 128741, 141777, 115148, 179042, 84411, 119189, 45090, 87670, 51349, 203956,
    105865, 61345, 60404, 168847, 92233, 73390, 81760, 114397, 100452, 176874, 174062, 203467,
    92473, 53231, 183827, 72568, 126091]
private theorem eq45 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 7, -8) (1, 1, 0) c45
  = m45 := by decide +kernel
private theorem sp45 : fastSparse 18 24 m45 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c46 : List Nat :=
  [63834, 79682, 71000, 95799, 188277, 159, 16910, 72647, 188732, 44289, 22605, 102077, 24100,
    71026, 17014, 84411, 28938, 141777, 194030, 125104, 50740, 179042, 26469, 151846, 35834,
    28547, 72762, 51349, 203956, 8365, 105865, 60404, 66413, 73390, 100452, 176874, 127646, 52298,
    20317, 250926, 82463, 53231, 82551, 211320, 248607, 183827, 79146, 210119, 5180, 75142,
    247889, 56589]
private theorem eq46 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 5, -8) (1, 1, 0) c46
  = m46 := by decide +kernel
private theorem sp46 : fastSparse 18 24 m46 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c47 : List Nat :=
  [63834, 68776, 22292, 33541, 167, 16910, 183, 72647, 189706, 38510, 78203, 162747, 44289, 22607,
    24100, 79460, 25164, 22541, 78334, 70706, 29221, 114341, 140243, 22812, 7748, 80711, 78801,
    141779, 7299, 28676, 179042, 98228, 92233, 217421, 22359, 59791, 119189, 27975, 87670, 98969,
    96062, 115148, 8365, 105865, 61345, 1460, 73177, 115482, 151160, 100452, 136910, 174062,
    203467, 20317, 250912, 82463, 185427, 54596, 142402, 248607, 64666, 171130, 126091, 152737,
    252434, 219736]
private theorem eq47 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 7, -8) (1, 1, 0) c47
  = m47 := by decide +kernel
private theorem sp47 : fastSparse 18 24 m47 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c48 : List Nat :=
  [22292, 95799, 16910, 17014, 102067, 162747, 189706, 7299, 25164, 71026, 113591, 102455, 114341,
    22607, 59791, 28938, 29221, 50740, 78766, 119189, 80711, 28676, 194030, 108902, 3675, 91984,
    45691, 92233, 17316, 50475, 68380, 65159, 72762, 98969, 115042, 203956, 8365, 1460, 188803,
    141407, 100452, 164947, 176874, 47552, 136910, 212523, 127646, 35834, 250912, 82463, 211320,
    71739, 54596, 225702, 183827, 79146, 249097, 222371]
private theorem eq48 : m44 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 5, -8) (1, 1, 0) c48
  = m48 := by decide +kernel
private theorem sp48 : fastSparse 18 24 m48 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c49 : List Nat :=
  [31755, 70295, 25023, 77893, 22321, 63802, 31212, 50305, 24025, 163988, 124867, 127364, 95799,
    17014, 167729, 76911, 102091, 184173, 97889, 72659, 170018, 70594, 45046, 645, 50899, 91594,
    65028, 28392, 17367, 22870, 170147, 102067, 61264, 164195, 216243, 189769, 78546, 86350, 1385,
    99312, 125104, 50921, 34347, 51413, 59717, 51053, 212316, 125569, 96196, 28938, 40459, 7854,
    26386, 91905, 59418, 59791, 101943, 108802, 118261, 172810, 8365, 146839, 78922, 52474,
    147882, 98176, 46565, 121016, 24497, 41247, 61421, 71439, 64216, 184956, 26469, 9735, 217361,
    53495, 112356, 174614, 194065, 170322, 164567, 26641, 115713, 3283, 46296, 52298, 20317,
    39118, 88173, 54185, 128888, 53442, 211320, 109546, 91025, 88317, 65159, 73104, 65960, 117618,
    217097, 172855, 174303, 9831, 9846, 19934, 66428, 101670, 86631, 198227, 90935, 134374,
    106736, 184497, 96300, 115379, 183165, 46193, 176872, 102838, 47131, 69591, 127646, 3367,
    73972, 141950, 202037, 53936, 152072, 42286, 114582, 61778, 183572, 42759, 194119, 11458,
    217407, 70441, 32669, 155218, 88205, 82463, 35581, 185254, 122085, 185071, 74075, 71667, 3613,
    113493, 78380, 169098, 169111, 52384, 99073, 71715, 10821, 69260, 190941, 203371, 224544,
    80212, 135312, 5285, 227300, 253885, 201429, 101341, 240565, 56129, 256608, 147133, 184339,
    56461, 153339, 62690, 215784, 165967, 215854, 238625, 245993, 171688, 222371, 202517, 227995,
    201066, 250225, 226790, 244415, 249601, 94463, 118147, 252155, 33044, 178877, 80563, 98505,
    41679, 49012, 101469, 147190, 111467, 228996, 247412, 237943, 236467, 57128, 230173, 104764,
    33882, 6459, 72224, 257257, 182811, 223276, 112821, 139731, 27647, 210572]
private theorem eq49 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 1, -4) (1, 1, 0) c49
  = m49 := by decide +kernel
private noncomputable def c50 : List Nat :=
  [70283, 27932, 50297, 68972, 22210, 39788, 44541, 50409, 137679, 79460, 301, 124845, 113729,
    158540, 17917, 184489, 84411, 72647, 59464, 45006, 72918, 120871, 69085, 118296, 45124, 91800,
    137815, 84461, 203956, 107188, 2803, 184970, 77037, 185036, 157317, 66581, 160452, 65575,
    108054, 81088, 115679, 213023, 5180, 36770, 79303, 257269, 251977, 103921, 191147, 68911]
private theorem eq50 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 3, -8) (1, 1, 0) c50
  = m50 := by decide +kernel
private theorem sp50 : fastSparse 18 24 m50 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c51 : List Nat :=
  [6811, 95829, 27932, 39788, 22686, 50409, 124845, 194722, 301, 25923, 448, 22210, 127414, 6980,
    120871, 81138, 1167, 25459, 7279, 106734, 207407, 18199, 78810, 174434, 137815, 89694, 91617,
    114302, 100847, 118296, 18894, 38561, 41123, 66006, 60330, 73182, 53511, 1733, 120431, 121916,
    32583, 157317, 45124, 91800, 22515, 168901, 107188, 77037, 98241, 99483, 183675, 188565,
    87825, 185036, 92411, 118749, 90117, 229114, 108054, 152113, 77474, 122247, 197934, 161385,
    117078, 149521, 256422, 219913, 126318, 124068, 177919]
private theorem eq51 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, 1, -8) (1, 1, 0) c51
  = m51 := by decide +kernel
private theorem sp51 : fastSparse 18 24 m51 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c52 : List Nat :=
  [6886, 27932, 167127, 22652, 59222, 68972, 25059, 106616, 448, 120855, 137679, 6980, 45006,
    113307, 151802, 229766, 168403, 26530, 22607, 7279, 64026, 18199, 1167, 24314, 7629, 118680,
    28080, 113591, 80698, 146646, 50475, 45097, 72918, 179106, 24162, 29710, 184489, 184970,
    77048, 22709, 25432, 66006, 60330, 107188, 114302, 92233, 53511, 19754, 86697, 157317, 106424,
    149440, 91004, 17316, 118296, 101983, 183223, 119189, 60220, 995, 86064, 25715, 175826, 8300,
    45691, 178334, 98241, 115235, 1733, 107770, 119218, 192387, 247482, 52604, 9921, 47375, 88095,
    52745, 43670, 92443, 109005, 157337, 234848, 118749, 229114, 160452, 65575, 10606, 127931,
    115679, 201032, 156833, 79339, 103921, 191147, 107158, 137161, 240651, 94192, 70004, 132063,
    80474, 257293, 202620, 6050, 48994, 97194, 232956, 154019, 6536, 227004, 129169, 49310]
private theorem eq52 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 3, -8) (1, 1, 0) c52
  = m52 := by decide +kernel
private theorem sp52 : fastSparse 18 24 m52 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c53 : List Nat :=
  [6811, 187313, 95829, 27932, 39788, 136253, 68972, 22686, 25059, 168386, 301, 22210, 124845,
    194732, 6980, 448, 25923, 229766, 127414, 29411, 18199, 1167, 24314, 283, 22607, 22807, 7629,
    188650, 25459, 89694, 64333, 209320, 80698, 38561, 41123, 66006, 91617, 8415, 134325, 43670,
    50475, 101983, 183223, 25432, 60220, 995, 91800, 69085, 24162, 107188, 8300, 146824, 99483,
    183675, 19754, 188565, 88081, 160429, 243714, 90155, 140775, 192938, 219728, 211665, 117078,
    112627, 126318, 6536]
private theorem eq53 : m49 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 1, -8) (1, 1, 0) c53
  = m53 := by decide +kernel
private theorem sp53 : fastSparse 18 24 m53 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c54 : List Nat :=
  [25023, 22210, 22239, 167127, 95799, 6886, 50305, 63802, 16988, 68972, 28430, 17419, 63885,
    22652, 196, 22607, 59222, 16910, 22709, 44333, 167729, 193029, 25164, 70594, 25059, 50475,
    76911, 68380, 61264, 44541, 170018, 22615, 645, 91520, 106616, 78604, 7299, 120615, 146646,
    17316, 59404, 40459, 448, 120855, 137711, 189706, 175795, 119189, 68419, 1107, 162747, 7878,
    164113, 78766, 34347, 158897, 50694, 164103, 777, 113591, 156447, 60220, 72918, 65332, 178346,
    50740, 99312, 97978, 96196, 80711, 7629, 78801, 98969, 1385, 34033, 115042, 117555, 137745,
    995, 229766, 235457, 29693, 91759, 168403, 8300, 121775, 218367, 45691, 113893, 77048, 138027,
    52094, 164537, 30979, 108802, 26380, 200876, 1099, 29221, 175272, 73104, 96225, 41344, 43504,
    44891, 175826, 29710, 114341, 9032, 61345, 137994, 99397, 184489, 73177, 136617, 183043,
    92156, 174614, 225682, 19754, 168998, 66802, 107770, 61101, 72762, 107672, 7226, 51413, 34313,
    8365, 118757, 108902, 42200, 85852, 1460, 78395, 108924, 217097, 137851, 64216, 188803, 92233,
    115235, 170322, 73203, 185092, 87785, 134718, 179467, 52604, 102749, 9921, 96300, 129979,
    137629, 142288, 86697, 52745, 109005, 40576, 35834, 193268, 157337, 130063, 146852, 184073,
    152072, 20317, 39118, 91004, 220804, 90774, 113951, 23599, 40807, 91025, 59418, 101951,
    118284, 84461, 203754, 220851, 157280, 92162, 149345, 129646, 25828, 150359, 141407, 98769,
    140448, 29810, 46800, 247482, 90935, 154717, 134388, 155493, 101111, 149392, 241508, 92613,
    149409, 175130, 187936, 136651, 136910, 142306, 43670, 40095, 20196, 92443, 3283, 53863,
    127646, 96805, 10272, 42286, 100527, 242810, 136838, 42759, 149440, 88173, 185350, 229112,
    155218, 250912, 11574, 256343, 54545, 9583, 99520, 127931, 35676, 78380, 4070, 39973, 109546,
    134860, 54596, 142402, 185445, 221428, 234880, 130381, 182528, 79146, 4218, 199067, 210191,
    236517, 231906, 12974, 249484, 152557, 222757, 219472, 257305, 62442, 103604, 193493, 152764,
    128670, 148382, 122845, 210313, 85353, 246551, 93474, 119081, 235574, 252290, 242702, 201379,
    188968, 233392, 201032, 177444, 79339, 257316, 101341, 228951, 229566, 137584, 147133, 191147,
    107158, 249097, 137161, 161293, 253153, 222371, 240651, 211659, 219736, 206654, 232768,
    250225, 144266, 70004, 132063, 257293, 174847, 235071, 6050, 199547, 48994, 150789, 49012,
    101469, 97194, 219915, 212676, 57128, 104764, 252797, 137251, 21590, 233709, 186679, 186720,
    257342, 6536, 257352, 227004, 193186, 49310]
private theorem eq54 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 3, -4) (1, 1, 0) c54
  = m54 := by decide +kernel
private noncomputable def c55 : List Nat :=
  [70283, 70297, 77893, 27932, 115036, 22292, 33541, 68776, 127364, 79460, 189719, 31426, 78203,
    28392, 38510, 22812, 72647, 78334, 18085, 50409, 44373, 140243, 64026, 72659, 24100, 65009,
    24156, 141779, 136060, 72429, 65064, 115148, 73264, 195360, 167, 18199, 203019, 174287,
    180782, 121122, 207100, 3675, 184970, 61080, 66428, 60546, 64464, 174062, 203467, 106065,
    74075, 10619, 115876, 136391, 171130, 250303, 246434, 152745, 62690, 191188, 111138, 94192]
private theorem eq55 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, 7, -8) (1, 1, 0) c55
  = m55 := by decide +kernel
private theorem sp55 : fastSparse 18 24 m55 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c56 : List Nat :=
  [70283, 31755, 27932, 77893, 39800, 33541, 127364, 22321, 50401, 17014, 167, 25432, 72659,
    65009, 184970, 164195, 24162, 6980, 102067, 18199, 24505, 81208, 198884, 74075, 10619, 71667,
    26933, 189651, 228345, 139278, 62690]
private theorem eq56 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, 5, -8) (1, 1, 0) c56
  = m56 := by decide +kernel
private theorem sp56 : fastSparse 18 24 m56 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c57 : List Nat := [6789]
private theorem eq57 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, 7, -8) (1, 1, 0) c57
  = m57 := by decide +kernel
private theorem sp57 : fastSparse 18 24 m57 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c58 : List Nat := [6789]
private theorem eq58 : m54 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, 5, -8) (1, 1, 0) c58
  = m58 := by decide +kernel
private theorem sp58 : fastSparse 18 24 m58 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c59 : List Nat :=
  [31755, 25023, 22239, 167127, 22493, 68972, 127364, 28430, 163988, 22644, 124867, 95799, 70667,
    127125, 17014, 22607, 149845, 25059, 102067, 80698, 91557, 40419, 448, 102095, 50475, 44313,
    197515, 70594, 25164, 28392, 6980, 118680, 65028, 17316, 68845, 72918, 229766, 64333, 8300,
    1167, 26380, 40459, 45046, 756, 41247, 108777, 25923, 1385, 51053, 96196, 108802, 995, 188650,
    164209, 24162, 34313, 45691, 332, 24314, 7629, 172810, 34565, 100390, 69085, 8365, 23282,
    190057, 77040, 183043, 45397, 107770, 25432, 101951, 60220, 24497, 1107, 164260, 45097,
    129318, 73104, 34347, 84461, 25715, 175826, 184956, 174303, 92156, 26517, 194065, 164567,
    121016, 34984, 38561, 107664, 60010, 175272, 61421, 137851, 167925, 170322, 180942, 192387,
    84886, 142288, 10118, 146568, 109005, 40576, 35834, 193268, 157337, 242810, 20317, 39118,
    92934, 229112, 40799, 90155, 42540, 40807, 91025, 178334, 174614, 115235, 149345, 19754,
    87801, 134718, 176410, 170737, 247482, 52604, 134374, 101111, 129979, 137629, 80948, 241508,
    92613, 82254, 53687, 109273, 136651, 142306, 43670, 53797, 92426, 92443, 3283, 79054, 53863,
    127646, 53905, 31015, 3825, 96805, 130063, 234848, 10272, 44033, 29006, 118749, 149440, 54018,
    194117, 11462, 121545, 88205, 82449, 35581, 90774, 185071, 195049, 54545, 26933, 127931, 4070,
    39973, 109546, 80077, 88317, 20861, 20864, 235970, 139061, 131142, 201181, 242702, 217864,
    213721, 159650, 253885, 177444, 234131, 240565, 211491, 110941, 253076, 215771, 191147,
    153314, 56523, 222371, 240651, 219736, 216596, 111261, 204873, 188464, 139453, 62889, 199468,
    232768, 75488, 250225, 202563, 70004, 80474, 257293, 226790, 94455, 178877, 98505, 235071,
    6051, 48994, 37493, 212676, 57128, 104764, 137251, 33882, 223259, 257257, 104925, 184397,
    127084, 101502, 154019, 225023, 63365, 6536, 210572, 233752, 232618, 49310]
private theorem eq59 : m43 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, 1, -4) (1, 1, 0) c59
  = m59 := by decide +kernel
private noncomputable def c60 : List Nat :=
  [6886, 169390, 39800, 22321, 24017, 59222, 167729, 63802, 44541, 76911, 61264, 50305, 78546,
    97889, 113307, 106616, 86350, 96225, 91520, 170018, 119189, 99312, 29710, 184489, 138027,
    125569, 91905, 146646, 68419, 65332, 113591, 187811, 136617, 86631, 134388, 91004, 59418,
    66006, 200876, 7226, 51413, 59717, 64216, 92233, 112356, 73203, 66428, 98769, 101670, 87821,
    70386, 86697, 52745, 141950, 202037, 136838, 42759, 256341, 113951, 10606, 71667, 3613, 93474,
    20960, 201379, 99906, 147133, 140775, 215850, 137161, 144266, 80561, 202620, 228996, 104750,
    186679, 227004, 129169]
private theorem eq60 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, 3, -8) (1, 1, 0) c60
  = m60 := by decide +kernel
private theorem sp60 : fastSparse 18 24 m60 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c61 : List Nat :=
  [70295, 169390, 39788, 22321, 24017, 168386, 124863, 44116, 124845, 301, 61264, 44511, 78546,
    194732, 22735, 225268, 29536, 22807, 173693, 170147, 59418, 134430, 125106, 25459, 79466,
    99312, 51413, 146824, 212318, 125569, 91905, 127414, 66006, 68419, 29411, 184489, 136615,
    159589, 283, 118261, 31332, 84602, 65332, 86350, 79910, 187811, 125468, 147882, 98176, 209320,
    183675, 167973, 184497, 176872, 96658, 39049, 67020, 167396, 217405, 39171, 127726, 71667,
    211320, 135261, 143442, 42889, 140775, 215854, 211665, 252155, 15005, 41679, 209016, 203606,
    139729]
private theorem eq61 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, 1, -8) (1, 1, 0) c61
  = m61 := by decide +kernel
private theorem sp61 : fastSparse 18 24 m61 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c62 : List Nat := [6789]
private theorem eq62 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, 3, -8) (1, 1, 0) c62
  = m62 := by decide +kernel
private theorem sp62 : fastSparse 18 24 m62 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c63 : List Nat :=
  [70295, 169390, 39810, 168386, 124863, 43921, 120795, 44116, 76864, 124845, 44511, 194732, 301,
    78546, 22735, 120503, 50796, 225268, 170147, 22807, 60110, 68786, 134430, 125106, 170077,
    128629, 25459, 79466, 173693, 45710, 92233, 212318, 125583, 91905, 44400, 127414, 66006,
    42383, 84602, 60058, 90706, 29411, 34643, 151916, 136615, 34745, 209320, 193478, 283, 170018,
    118261, 68419, 1065, 175841, 65332, 79910, 187811, 100444, 175919, 183675, 9886, 101670,
    167973, 134388, 47416, 159589, 52745, 96658, 20196, 39049, 46258, 167396, 217405, 170623,
    39171, 60576, 211247, 67053, 93014, 10606, 9581, 39280, 135261, 147133, 140775, 211665,
    191282, 249177, 139499, 15005, 202620, 209016, 139729, 193186]
private theorem eq63 : m59 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, 1, -8) (1, 1, 0) c63
  = m63 := by decide +kernel
private theorem sp63 : fastSparse 18 24 m63 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c64 : List Nat :=
  [31755, 67959, 6811, 23968, 70295, 16838, 23953, 197482, 6905, 28430, 127364, 31771, 44313, 283,
    124867, 163988, 6980, 301, 167185, 76887, 127414, 17029, 120328, 448, 124845, 50486, 68076,
    395, 158461, 102091, 129347, 120591, 29411, 184173, 17367, 164103, 50583, 64142, 100390,
    50921, 150982, 124975, 203138, 651, 7279, 91557, 225268, 170085, 172740, 25582, 364, 7840,
    73082, 91800, 184649, 78556, 66006, 26380, 118261, 8267, 1107, 65028, 194732, 134119, 128762,
    128770, 80698, 24523, 173693, 164162, 59892, 8370, 41166, 43522, 8101, 41224, 86350, 25923,
    84461, 51428, 113047, 170147, 1167, 60765, 164209, 25715, 192252, 59717, 42358, 59791, 65159,
    95973, 18220, 173972, 172810, 7779, 69010, 118428, 108769, 22902, 28936, 8365, 51049, 33687,
    60277, 25459, 89694, 184898, 9779, 78748, 65960, 61421, 92040, 78922, 18557, 99483, 174614,
    209320, 170434, 73345, 121900, 91905, 9218, 24497, 73768, 213202, 125468, 102378, 122267,
    2133, 113893, 113612, 167925, 183675, 194065, 34984, 33731, 200168, 24211, 162958, 217361,
    92124, 2281, 164545, 45450, 92243, 164472, 174456, 92260, 46660, 164587, 160086, 147614,
    47442, 226635, 120443, 121448, 73965, 20266, 10230, 35834, 44033, 93334, 88205, 39214, 24458,
    243714, 39220, 107388, 127520, 32428, 188335, 42246, 9248, 227435, 138111, 84678, 81533,
    78714, 223588, 149899, 9315, 45568, 78102, 82283, 243792, 114416, 193701, 82298, 87877, 10065,
    11850, 242774, 52263, 204073, 179524, 214597, 92426, 79054, 90948, 29868, 74329, 92934,
    121545, 87994, 167902, 54174, 164893, 115767, 61196, 138239, 93376, 176296, 52372, 113493,
    122180, 77428, 93117, 92535, 93123, 119949, 125422, 82638, 10821, 127582, 137859, 46701,
    162766, 235504, 86452, 151751, 8977, 25823, 80936, 77261, 185010, 101670, 78949, 54350,
    192408, 194743, 84886, 82184, 184497, 47384, 82223, 130006, 142288, 113396, 53687, 69311,
    47475, 96311, 179755, 160429, 41466, 96805, 113886, 224166, 107326, 61177, 256243, 201912,
    103050, 2514, 88151, 91471, 250926, 82449, 256341, 234122, 147824, 129752, 47633, 82095,
    93425, 176760, 195593, 185266, 91025, 147845, 158656, 47968, 141545, 5189, 131399, 80212,
    93694, 213721, 159650, 5262, 56025, 48118, 36888, 250204, 252621, 48178, 99879, 212563,
    215997, 229566, 191050, 131543, 252018, 56379, 162824, 236839, 244661, 215769, 140775, 247511,
    250894, 37140, 56461, 208981, 123199, 111091, 194392, 245993, 221731, 62760, 123547, 257365,
    211665, 202517, 14538, 100237, 216596, 256659, 239985, 146067, 205644, 131977, 139499, 208149,
    70012, 80474, 211720, 206382, 226790, 216969, 112991, 188261, 250103, 196264, 246690, 166116,
    94463, 226028, 178877, 257387, 250252, 205658, 163235, 178921, 37453, 228996, 215395, 132447,
    239554, 94739, 94765, 15299, 191454, 250125, 37639, 174362, 126368, 128350, 239477, 161648,
    33882, 6459, 257257, 153823, 205083, 233709, 206936, 240734, 124015, 257395, 184397, 182811,
    172112, 112821, 49156, 166470, 256491, 250264, 113713, 233752, 180672, 124153, 6725, 257412,
    57623, 159329, 173508, 205264, 135650, 144874, 254230, 196568, 178031, 135681, 186923, 178084,
    49765, 215638, 141035, 257427, 83821, 215654, 146232, 135731, 228744, 186976, 179920, 158282,
    231618, 95460, 245033, 135780, 163911, 252328, 140157, 39708, 220218, 172552, 89367, 16558,
    187635, 38267, 58746, 203629]
private theorem eq64 : m0 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -1, -2) (1, 1, 0) c64
  = m64 := by decide +kernel
private noncomputable def c65 : List Nat :=
  [0, 39788, 22210, 22321, 95829, 25023, 95799, 118214, 31212, 22686, 312, 7104, 97889, 59232,
    28392, 149845, 40989, 17014, 91592, 76911, 17076, 70950, 22671, 225597, 28039, 28049, 59372,
    50899, 59418, 72453, 188753, 29536, 70594, 40419, 102067, 73104, 8415, 31332, 91617, 168901,
    216243, 41123, 64126, 137815, 86491, 214386, 147882, 45798, 25661, 79951, 121916, 45604,
    40539, 38561, 30938, 45115, 71053, 129366, 120824, 79910, 146839, 190037, 26469, 170322,
    195476, 118296, 72762, 34347, 60422, 45296, 73182, 174303, 101640, 216915, 183165, 137432,
    185254, 84764, 102598, 66606, 92556, 45124, 218678, 172855, 178416, 212320, 220621, 46783,
    9893, 176859, 20045, 81853, 79654, 61743, 185036, 176872, 154739, 73903, 47062, 100511, 69591,
    31015, 67020, 130063, 66209, 19384, 52969, 114582, 183572, 11462, 39143, 134609, 130126,
    159164, 152113, 71667, 3593, 32346, 208838, 12082, 77474, 141312, 39318, 52384, 122247, 29769,
    75124, 228917, 203371, 224544, 224350, 242477, 207837, 256870, 236544, 234131, 219688, 42981,
    93944, 110941, 5511, 153251, 202470, 21386, 14286, 79396, 215854, 131731, 252082, 139385,
    128200, 48472, 5631, 32988, 5757, 111153, 197934, 161385, 123588, 227042, 227995, 94241,
    144247, 149626, 106964, 244902, 243173, 126318, 205011, 153758, 205029, 161634, 6429, 253764,
    72224, 111596, 132765, 256898, 124068, 27703, 15599]
private theorem eq65 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -1, -4) (1, 1, 0) c65
  = m65 := by decide +kernel
private noncomputable def c66 : List Nat :=
  [63794, 59130, 63732, 27932, 167790, 34231, 193200, 81138, 77893, 120524, 127337, 17796, 44694,
    60127, 44671, 170018, 41015, 34559, 38946, 100847, 72669, 61278, 77007, 91640, 120871, 1385,
    22515, 64333, 1981, 9735, 98176, 106734, 51480, 43442, 125104, 73148, 51413, 19134, 45418,
    120431, 115727, 11261, 100884, 203200, 99073, 88317, 17960, 64273, 78810, 174434, 91697,
    26386, 102222, 142109, 173734, 189612, 107065, 11113, 214412, 52701, 88081, 183807, 32583,
    3283, 42759, 61866, 90117, 155218, 128851, 53442, 142075, 183419, 171688, 222371, 171809,
    244415, 177759, 104467, 48917, 29061, 235087, 41679, 173852, 6309, 256703, 57339, 223276]
private theorem eq66 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -1, -8) (1, 1, 0) c66
  = m66 := by decide +kernel
private theorem sp66 : fastSparse 18 24 m66 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c67 : List Nat :=
  [22284, 63732, 59130, 39814, 124863, 168386, 6876, 31245, 22493, 44137, 167790, 168359, 120524,
    33601, 183039, 25169, 86048, 28471, 127337, 77007, 129261, 170096, 167765, 70667, 120871,
    22515, 60110, 17927, 64333, 44694, 804, 19134, 41249, 170018, 125104, 73148, 100404, 41015,
    22858, 51413, 195333, 182254, 106734, 11113, 88081, 72669, 164015, 17316, 183223, 60220,
    188650, 1385, 91697, 86161, 229764, 188299, 102222, 169060, 121274, 73508, 101994, 120431,
    107770, 107216, 87801, 84913, 165018, 130032, 18712, 203200, 142075, 186004, 36734, 55999,
    156841, 224688, 222228, 178830, 179605, 144295, 214587, 29061, 15056, 41675, 246760, 6276,
    231531, 57421, 223276]
private theorem eq67 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -3, -8) (1, 1, 0) c67
  = m67 := by decide +kernel
private theorem sp67 : fastSparse 18 24 m67 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c68 : List Nat :=
  [187313, 22239, 124863, 39814, 168386, 68972, 25101, 40250, 167790, 40525, 193200, 70667, 25059,
    17316, 212449, 24314, 78675, 44671, 474, 22807, 44356, 91640, 17927, 60127, 229278, 25251,
    101951, 118284, 188650, 7413, 64333, 45710, 17960, 84602, 64281, 125104, 90706, 45171, 120871,
    17549, 804, 77184, 100976, 157280, 73516, 9735, 92057, 142109, 90155, 65930, 31506, 164260,
    1385, 229764, 29993, 19754, 87793, 65461, 52701, 102851, 183807, 11261, 3829, 61866, 53073,
    229114, 155218, 100886, 10640, 3660, 142075, 143442, 227300, 42889, 21234, 174098, 14176,
    104128, 238625, 222371, 219736, 21491, 144295, 171809, 94420, 240176, 15005, 98505, 41679,
    6536, 106314]
private theorem eq68 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -1, -8) (1, 1, 0) c68
  = m68 := by decide +kernel
private theorem sp68 : fastSparse 18 24 m68 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c69 : List Nat :=
  [22284, 187313, 59130, 22239, 126866, 39814, 124863, 168386, 22493, 44137, 40525, 31245, 167790,
    474, 120516, 28471, 168359, 86048, 77007, 22515, 60127, 125039, 121318, 70667, 44356, 25251,
    183039, 120871, 60110, 64333, 44694, 51984, 19134, 17316, 31506, 188650, 100404, 86161, 804,
    45696, 41249, 167765, 25674, 11113, 96658, 22807, 164015, 17960, 200876, 60220, 90706, 69405,
    229764, 188299, 195333, 169060, 121266, 73508, 101994, 29993, 19754, 107216, 87801, 130032,
    102851, 3829, 217405, 24750, 18712, 108191, 3660, 99800, 143442, 42889, 238625, 252681, 21491,
    178830, 249166, 144295, 240176, 6276, 257455]
private theorem eq69 : m65 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -3, -8) (1, 1, 0) c69
  = m69 := by decide +kernel
private theorem sp69 : fastSparse 18 24 m69 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c70 : List Nat :=
  [0, 22284, 59130, 95829, 126866, 22210, 22231, 39814, 22321, 97485, 31212, 124863, 168386,
    22493, 31245, 44137, 50394, 17014, 188254, 28471, 91592, 120503, 314, 25169, 167790, 33601,
    50475, 50899, 29372, 474, 76909, 120633, 229764, 120516, 59372, 72453, 70667, 183039, 86048,
    102077, 77007, 95919, 115156, 64333, 149845, 25251, 72444, 73104, 60110, 188753, 192228,
    125039, 29536, 164015, 17316, 59418, 22426, 71053, 129261, 120871, 100404, 22858, 168901,
    169464, 51984, 99356, 45796, 44356, 50871, 137815, 91617, 188299, 44694, 195333, 79910,
    190037, 34965, 19134, 35316, 41249, 170322, 60993, 163108, 60036, 41123, 188650, 34347, 25201,
    86161, 18113, 45296, 45696, 169060, 73508, 214386, 101642, 167765, 25674, 107770, 11113,
    26992, 31332, 200876, 60220, 1074, 45124, 45204, 91697, 69405, 862, 188307, 2147, 136615,
    26469, 164700, 92057, 101994, 217343, 149347, 121916, 107216, 147921, 79654, 216915, 213174,
    138469, 41411, 176872, 130032, 61749, 154743, 150073, 20221, 42705, 114599, 142204, 180012,
    18712, 108675, 107113, 203920, 134824, 3593, 92507, 128650, 78381, 208838, 157398, 3660,
    53463, 12082, 92556, 52384, 32758, 71715, 228917, 5155, 36734, 239335, 135307, 143484, 234131,
    56433, 202470, 143992, 224688, 139385, 48472, 161385, 178830, 144247, 144295, 232559, 214587,
    126318, 6276, 231531, 111596, 216015, 196386, 177919]
private theorem eq70 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -3, -4) (1, 1, 0) c70
  = m70 := by decide +kernel
private noncomputable def c71 : List Nat :=
  [39788, 95799, 17289, 120538, 97889, 84630, 22515, 167818, 38561, 105828, 211162, 102222, 79951,
    40419, 28049, 17076, 29532, 8415, 146839, 88081, 10583, 142075, 63732, 221316, 72762, 129366,
    1385, 141210, 9096, 217097, 107259, 195476, 193246, 188602, 55999, 14286, 212579, 252082,
    5757, 29061, 15029, 15056, 246760, 256898]
private theorem eq71 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -5, -8) (1, 1, 0) c71
  = m71 := by decide +kernel
private theorem sp71 : fastSparse 18 24 m71 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c72 : List Nat :=
  [39788, 50418, 120538, 97889, 87407, 25697, 84630, 167818, 22515, 50597, 16888, 137409, 105828,
    211162, 140244, 64065, 27983, 44717, 146839, 102236, 63732, 17076, 586, 158915, 9096, 66718,
    25777, 212466, 107259, 101026, 29801, 175942, 82168, 82240, 92631, 193246, 115393, 100472,
    81894, 170582, 99614, 54533, 14286, 30446, 14554, 191275, 230537, 15056, 246760, 104632,
    253530, 249779, 95058]
private theorem eq72 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-1, -7, -8) (1, 1, 0) c72
  = m72 := by decide +kernel
private theorem sp72 : fastSparse 18 24 m72 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c73 : List Nat :=
  [39788, 95799, 17289, 7007, 141260, 40419, 38561, 105828, 79951, 66802, 28049, 17076, 72762,
    86032, 31506, 896, 90706, 146839, 2932, 134430, 22955, 586, 158915, 8415, 211162, 2196, 9867,
    183165, 142380, 81894, 99614, 3829, 224407, 228936, 143442, 42889, 219688, 153251, 153268,
    14286, 30446, 79396, 212579, 5757, 249166, 186463, 249779]
private theorem eq73 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -5, -8) (1, 1, 0) c73
  = m73 := by decide +kernel
private theorem sp73 : fastSparse 18 24 m73 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c74 : List Nat :=
  [44124, 50418, 17289, 64027, 120538, 7007, 97889, 84630, 30880, 68796, 87407, 38561, 84496,
    1123, 34230, 50597, 141260, 86032, 31506, 27983, 896, 187708, 102236, 66802, 22955, 158915,
    203857, 66718, 178334, 2196, 175942, 82168, 183165, 142380, 81894, 106014, 224407, 54533,
    99751, 217833, 228936, 143442, 236204, 161064, 153268, 30446, 171869, 234651, 249779]
private theorem eq74 : m70 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -7, -8) (1, 1, 0) c74
  = m74 := by decide +kernel
private theorem sp74 : fastSparse 18 24 m74 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c75 : List Nat :=
  [0, 169390, 44116, 22239, 95829, 68972, 95799, 39814, 118214, 124863, 22607, 168386, 22493,
    25059, 40525, 59232, 70667, 17014, 17316, 149845, 22735, 28049, 40989, 70594, 40419, 22671,
    120503, 7104, 65858, 474, 50475, 18898, 229764, 68786, 25251, 64333, 102067, 134430, 73104,
    78675, 188753, 229278, 45397, 44356, 118284, 24314, 995, 91640, 189852, 46500, 22807, 101951,
    38561, 30938, 164260, 1065, 45171, 120871, 119843, 45796, 480, 212457, 25432, 40539, 31506,
    71053, 188650, 90706, 756, 44671, 79910, 100444, 113329, 45710, 174303, 79951, 60993, 79803,
    151213, 96196, 108800, 72762, 25879, 18043, 84602, 22955, 34347, 1939, 141872, 51984, 190037,
    101640, 212318, 92156, 170322, 96658, 215979, 100511, 98357, 182439, 90155, 60220, 41247,
    175919, 136615, 178334, 2196, 180942, 175590, 149347, 29993, 19754, 87801, 134718, 74192,
    9893, 65461, 101111, 20045, 52209, 66447, 79654, 102768, 183165, 142380, 102851, 151228,
    31015, 52851, 3829, 168008, 167396, 217405, 10383, 119384, 53073, 107353, 229114, 24750,
    60576, 211247, 12027, 99751, 127469, 3660, 47649, 20454, 122225, 12082, 99800, 228919, 143442,
    143456, 217864, 227300, 246251, 234131, 216143, 219688, 42981, 174098, 110941, 253076, 14176,
    153255, 30419, 244355, 238625, 131778, 222371, 240651, 219736, 204873, 191282, 249166, 257463,
    249177, 94420, 240176, 15005, 117302, 208287, 153758, 209044, 169232, 111596, 181875, 238497,
    6536, 232610]
private theorem eq75 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -1, -4) (1, 1, 0) c75
  = m75 := by decide +kernel
private noncomputable def c76 : List Nat :=
  [25023, 39788, 22321, 31212, 97487, 25101, 40250, 127105, 91512, 72453, 193200, 59418, 29536,
    17549, 332, 31332, 64281, 129368, 7413, 146824, 312, 68845, 120824, 1385, 197515, 107171,
    179430, 45691, 26469, 142109, 96344, 127337, 17960, 41123, 34565, 24537, 218678, 214386,
    129436, 107721, 107729, 81849, 52701, 176872, 47150, 183572, 29006, 61866, 226623, 185254,
    10644, 71667, 224544, 224350, 256870, 21234, 237256, 48472, 111261, 230846, 106964, 127084]
private theorem eq76 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -1, -8) (1, 1, 0) c76
  = m76 := by decide +kernel
private theorem sp76 : fastSparse 18 24 m76 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c77 : List Nat :=
  [25023, 59130, 22321, 31212, 39788, 22284, 72453, 120516, 76909, 150458, 28039, 31332, 28471,
    107171, 44702, 29536, 30880, 84496, 34230, 60110, 167765, 312, 59418, 86048, 168901, 146824,
    214386, 134325, 17960, 24529, 188299, 862, 169060, 26469, 107721, 107729, 81849, 176872,
    154743, 134609, 35130, 224407, 18712, 24477, 71667, 208838, 217047, 256870, 14286, 139385,
    48472, 212219, 230846, 106964, 249779]
private theorem eq77 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -3, -8) (1, 1, 0) c77
  = m77 := by decide +kernel
private theorem sp77 : fastSparse 18 24 m77 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c78 : List Nat :=
  [39788, 97487, 43921, 40250, 25101, 127105, 25166, 91512, 193200, 17549, 30880, 127337, 68845,
    50796, 7413, 312, 33986, 44400, 64281, 896, 69085, 60110, 188299, 170314, 26517, 42472, 332,
    68419, 42383, 170077, 120824, 197515, 34313, 179430, 45691, 151916, 142109, 19150, 134325,
    96344, 17960, 84496, 125106, 45204, 34565, 24537, 1385, 218678, 187811, 214386, 34745, 129436,
    107721, 107729, 219152, 155348, 173060, 31005, 47416, 136651, 226623, 140513, 93014, 10644,
    4070, 39280, 224350, 131491, 256951, 200843, 135539, 156100, 249231, 21631, 127084, 139729,
    63365, 21683]
private theorem eq78 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -1, -8) (1, 1, 0) c78
  = m78 := by decide +kernel
private theorem sp78 : fastSparse 18 24 m78 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c79 : List Nat :=
  [59130, 22284, 6818, 25101, 72453, 127105, 120516, 68845, 25166, 76909, 30880, 150458, 107171,
    207347, 44400, 84496, 64281, 72444, 18337, 896, 17617, 124915, 167761, 332, 86032, 170073,
    1385, 60110, 188299, 44702, 187811, 34745, 42472, 134325, 96344, 86048, 125106, 34565, 25201,
    862, 169060, 2966, 129436, 174645, 102236, 155348, 47416, 20221, 109361, 35130, 179271,
    224407, 71623, 115777, 24477, 10640, 35694, 217047, 77711, 252044, 203432, 30446, 135539,
    249789, 126473, 249217, 127084, 139729, 63365]
private theorem eq79 : m75 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -3, -8) (1, 1, 0) c79
  = m79 := by decide +kernel
private theorem sp79 : fastSparse 18 24 m79 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c80 : List Nat :=
  [169390, 22284, 22239, 44124, 59130, 95829, 39814, 95799, 97485, 118214, 124863, 44137, 22493,
    168386, 25139, 149845, 25059, 474, 120503, 97629, 120516, 44253, 68786, 22807, 91592, 25251,
    183039, 86032, 70667, 150458, 134430, 86048, 72453, 68317, 33578, 30880, 50475, 229764, 31281,
    68024, 175248, 76909, 17723, 71053, 34230, 28471, 107171, 125039, 147539, 72444, 50871, 90706,
    84339, 45397, 44356, 17316, 38561, 24314, 84496, 18337, 25201, 120871, 91617, 64333, 101951,
    41123, 118284, 60220, 31506, 231718, 756, 51364, 44702, 136745, 66718, 60036, 72762, 1103,
    188650, 896, 1065, 182965, 158915, 60110, 188299, 168901, 862, 188307, 51984, 146838, 45796,
    167765, 79951, 174645, 149347, 29993, 79803, 109361, 182439, 22955, 97508, 79910, 113329,
    26469, 134325, 102236, 45471, 78799, 70775, 241182, 3077, 35459, 20221, 3829, 168008, 109491,
    115777, 24477, 108800, 45696, 169060, 187708, 136615, 174303, 178334, 164700, 2196, 19754,
    241190, 73234, 68494, 208794, 179237, 87801, 52209, 66447, 61701, 183165, 3101, 41411, 142380,
    176872, 154743, 136651, 137432, 92741, 79011, 11878, 96658, 215979, 81894, 146978, 23492,
    3308, 53905, 42705, 175705, 217405, 35130, 179271, 224407, 71623, 244601, 24750, 18712,
    211247, 74075, 127142, 158595, 99751, 127942, 127965, 3660, 47649, 86806, 81294, 125871,
    228936, 143442, 239335, 234131, 216143, 153268, 191172, 203432, 30446, 244355, 139385, 67462,
    254211, 48472, 131778, 62813, 249166, 131934, 56802, 214587, 94420, 56998, 15005, 196322,
    106964, 101430, 37477, 117291, 200843, 250130, 189672, 249779, 126473, 249217, 77810, 233170,
    105271, 250182, 135712, 41825, 16125, 111973, 250019, 76536, 158345, 89484]
private theorem eq80 : m64 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-3, -3, -4) (1, 1, 0) c80
  = m80 := by decide +kernel
private noncomputable def c81 : List Nat :=
  [0, 22321, 31208, 6818, 126866, 50418, 87407, 50597, 17014, 314, 77003, 70594, 102067, 59372,
    33601, 29536, 29372, 96196, 129253, 203857, 190037, 101640, 45782, 170322, 28049, 45204,
    41247, 73104, 34347, 100404, 95919, 195333, 107729, 107216, 81853, 102531, 54533, 208838,
    12082, 36734, 14286, 242085]
private theorem eq81 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -5, -8) (1, 1, 0) c81
  = m81 := by decide +kernel
private theorem sp81 : fastSparse 18 24 m81 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c82 : List Nat :=
  [0, 22321, 31208, 6818, 22210, 50296, 64027, 50418, 17014, 87407, 50597, 314, 77003, 120633,
    225218, 102067, 1123, 115156, 29536, 42472, 163108, 33601, 129261, 190037, 170322, 7165,
    59372, 7106, 50959, 27983, 45204, 73104, 137815, 34347, 100404, 127167, 69174, 195333, 203859,
    192499, 107216, 82168, 11113, 102531, 138469, 54533, 203920, 92507, 128650, 208838, 24809,
    36734, 143484, 139287, 239077]
private theorem eq82 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-5, -7, -8) (1, 1, 0) c82
  = m82 := by decide +kernel
private theorem sp82 : fastSparse 18 24 m82 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c83 : List Nat :=
  [6818, 50365, 87407, 50418, 70594, 68845, 50597, 44400, 40525, 91748, 332, 24077, 212457, 1123,
    65989, 69174, 29536, 174307, 34749, 170322, 42472, 22571, 167211, 28049, 96196, 17617, 34565,
    73104, 34347, 127167, 34294, 119851, 96099, 203859, 190039, 101640, 45782, 240300, 196877,
    7165, 995, 125106, 41247, 7374, 197546, 134069, 187811, 129436, 47416, 102768, 10105, 209873,
    107353, 229112, 128851, 121594, 38852, 171670, 210031, 181875, 94950, 139729, 6536, 233825]
private theorem eq83 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -5, -8) (1, 1, 0) c83
  = m83 := by decide +kernel
private theorem sp83 : fastSparse 18 24 m83 maskTab R03.flagTab = true := by decide +kernel
private noncomputable def c84 : List Nat :=
  [6818, 180711, 64027, 50296, 87407, 68845, 50418, 44400, 50597, 7431, 225218, 24077, 77003,
    127354, 22888, 189852, 212457, 1123, 65989, 115156, 29536, 34749, 42472, 163108, 22571, 33601,
    17617, 129261, 34294, 197546, 134069, 190039, 174307, 45782, 138469, 67012, 234101, 7165,
    7106, 125106, 91838, 127167, 7374, 69174, 195333, 184726, 203859, 187811, 192499, 129436,
    107216, 82168, 47416, 102768, 209873, 107353, 229112, 54533, 114236, 121594, 24809, 39301,
    143484, 171670, 242631, 242085, 208166, 210031, 57293, 139729, 137366]
private theorem eq84 : m80 ||| fastAccum 5865 maskTab 15 pool (1, 2, 4) (-7, -7, -8) (1, 1, 0) c84
  = m84 := by decide +kernel
private theorem sp84 : fastSparse 18 24 m84 maskTab R03.flagTab = true := by decide +kernel

private theorem done3 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,7,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq3
    sp3
private theorem done4 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,5,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq4
    sp4
private theorem done5 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,7,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq5
    sp5
private theorem done6 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,5,-8) (1,1,0) R03.union m2 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq6
    sp6
private theorem done2 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,3,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq2 done3 done4 done5
    done6
private theorem done8 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,3,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq8
    sp8
private theorem done9 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,1,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq9
    sp9
private theorem done10 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,3,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq10
    sp10
private theorem done11 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,1,-8) (1,1,0) R03.union m7 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq11
    sp11
private theorem done7 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,1,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq7 done8 done9 done10
    done11
private theorem done13 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,7,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq13
    sp13
private theorem done14 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,5,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq14
    sp14
private theorem done15 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,7,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq15
    sp15
private theorem done16 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,5,-8) (1,1,0) R03.union m12 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq16
    sp16
private theorem done12 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,3,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq12 done13 done14
    done15 done16
private theorem done18 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,3,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq18
    sp18
private theorem done19 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,1,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq19
    sp19
private theorem done20 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,3,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq20
    sp20
private theorem done21 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,1,-8) (1,1,0) R03.union m17 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq21
    sp21
private theorem done17 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,1,-4) (1,1,0) R03.union m1 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq17 done18 done19
    done20 done21
private theorem done1 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq1 done2 done7 done12
    done17
private theorem done24 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,-1,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq24
    sp24
private theorem done25 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,-3,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq25
    sp25
private theorem done26 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,-1,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq26
    sp26
private theorem done27 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,-3,-8) (1,1,0) R03.union m23 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq27
    sp27
private theorem done23 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-1,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq23 done24 done25
    done26 done27
private theorem done29 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,-5,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq29
    sp29
private theorem done30 : Certified 17 23 dirs17 dirs23 (1,2,4) (7,-7,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq30
    sp30
private theorem done31 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,-5,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq31
    sp31
private theorem done32 : Certified 17 23 dirs17 dirs23 (1,2,4) (5,-7,-8) (1,1,0) R03.union m28 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq32
    sp32
private theorem done28 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-3,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq28 done29 done30
    done31 done32
private theorem done34 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-1,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq34
    sp34
private theorem done35 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-3,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq35
    sp35
private theorem done36 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-1,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq36
    sp36
private theorem done37 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-3,-8) (1,1,0) R03.union m33 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq37
    sp37
private theorem done33 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-1,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq33 done34 done35
    done36 done37
private theorem done39 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-5,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq39
    sp39
private theorem done40 : Certified 17 23 dirs17 dirs23 (1,2,4) (3,-7,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq40
    sp40
private theorem done41 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-5,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq41
    sp41
private theorem done42 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-7,-8) (1,1,0) R03.union m38 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq42
    sp42
private theorem done38 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-3,-4) (1,1,0) R03.union m22 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq38 done39 done40
    done41 done42
private theorem done22 : Certified 17 23 dirs17 dirs23 (1,2,4) (1,-1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq22 done23 done28
    done33 done38
private theorem done45 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,7,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq45
    sp45
private theorem done46 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,5,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq46
    sp46
private theorem done47 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,7,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq47
    sp47
private theorem done48 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,5,-8) (1,1,0) R03.union m44 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq48
    sp48
private theorem done44 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,3,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq44 done45 done46
    done47 done48
private theorem done50 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,3,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq50
    sp50
private theorem done51 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,1,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq51
    sp51
private theorem done52 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,3,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq52
    sp52
private theorem done53 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,1,-8) (1,1,0) R03.union m49 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq53
    sp53
private theorem done49 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,1,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq49 done50 done51
    done52 done53
private theorem done55 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,7,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq55
    sp55
private theorem done56 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,5,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq56
    sp56
private theorem done57 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,7,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq57
    sp57
private theorem done58 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,5,-8) (1,1,0) R03.union m54 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq58
    sp58
private theorem done54 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,3,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq54 done55 done56
    done57 done58
private theorem done60 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,3,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq60
    sp60
private theorem done61 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,1,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq61
    sp61
private theorem done62 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,3,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq62
    sp62
private theorem done63 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,1,-8) (1,1,0) R03.union m59 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq63
    sp63
private theorem done59 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,1,-4) (1,1,0) R03.union m43 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq59 done60 done61
    done62 done63
private theorem done43 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq43 done44 done49
    done54 done59
private theorem done66 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-1,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq66
    sp66
private theorem done67 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-3,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq67
    sp67
private theorem done68 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-1,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq68
    sp68
private theorem done69 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-3,-8) (1,1,0) R03.union m65 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq69
    sp69
private theorem done65 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-1,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq65 done66 done67
    done68 done69
private theorem done71 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-5,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq71
    sp71
private theorem done72 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-7,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq72
    sp72
private theorem done73 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-5,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq73
    sp73
private theorem done74 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-7,-8) (1,1,0) R03.union m70 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq74
    sp74
private theorem done70 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-3,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq70 done71 done72
    done73 done74
private theorem done76 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-1,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq76
    sp76
private theorem done77 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-3,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq77
    sp77
private theorem done78 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-1,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq78
    sp78
private theorem done79 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-3,-8) (1,1,0) R03.union m75 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq79
    sp79
private theorem done75 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-1,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq75 done76 done77
    done78 done79
private theorem done81 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-5,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq81
    sp81
private theorem done82 : Certified 17 23 dirs17 dirs23 (1,2,4) (-5,-7,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq82
    sp82
private theorem done83 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-5,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq83
    sp83
private theorem done84 : Certified 17 23 dirs17 dirs23 (1,2,4) (-7,-7,-8) (1,1,0) R03.union m80 :=
  fastTerminal (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok R03.flagTab_ok eq84
    sp84
private theorem done80 : Certified 17 23 dirs17 dirs23 (1,2,4) (-3,-3,-4) (1,1,0) R03.union m64 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq80 done81 done82
    done83 done84
private theorem done64 : Certified 17 23 dirs17 dirs23 (1,2,4) (-1,-1,-2) (1,1,0) R03.union m0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq64 done65 done70
    done75 done80
private theorem done0 : Certified 17 23 dirs17 dirs23 (1,2,4) (0,0,-1) (1,1,0) R03.union 0 :=
  fastBranch (H := 5865) (P := 18) (Q := 24) rfl rfl rfl maskTab_ok pool_ok eq0 done1 done22
    done43 done64

theorem complete : Certified 17 23 dirs17 dirs23 (1,2,4) (0,0,-1) (1,1,0) R03.union 0 :=
  done0

end Sun273568.Quad.Geo2.R03.NegZ
